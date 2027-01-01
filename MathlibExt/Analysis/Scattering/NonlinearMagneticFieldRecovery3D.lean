/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D

/-!
# Full Nonlinear 3D Magnetic Field & Potential Recovery (Sun 1993 / NSU 1995)

This module closes the final remaining hypothesis of Track D (`MAG-SCHROD-3D`):
given **ONLY** equal realizable weak `H¹(Q_L; ℂ)` nonlinear magnetic Dirichlet-to-Neumann maps
`weakMagSchrodDtN (A₁, q₁) = weakMagSchrodDtN (A₂, q₂)` for smooth compactly supported magnetic
potentials `A₁, A₂` and continuous coercive electric potentials `q₁, q₂` on `Q_L` — with **ZERO**
a priori assumption that `curl3D A₁ = curl3D A₂` — we recover BOTH:
1. the full magnetic field `curl3D A₁ = curl3D A₂` on `closedBox3 L` (via singularity-free
   polar-coordinate Cauchy transforms `i μ · ∇ψ = μ · A` and Sun's 1993 exact 2D Green's theorem
   miracle identity `∫ e^{-i ⟪ξ, x⟫} (μ · A) e^ψ = ∫ e^{-i ⟪ξ, x⟫} (μ · A)`), AND
2. the full electric potential `q₁ = q₂` on `closedBox3 L` (by chaining into
   `NonlinearNonzeroFieldMagneticCalderon3D.nonlinear_nonzeroField_magSchrod_uniqueness_3D`).
-/

@[expose] public section

open MeasureTheory Complex Real Filter Topology Set Laplacian
open scoped RealInnerProductSpace ComplexConjugate BigOperators
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann (e3)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D

namespace MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D

private lemma mfr_norm_5sum_sq (a0 a1 a2 a3 a4 : ℂ) :
    ‖a0 + a1 - (a2 + a3 + a4)‖ ^ 2 ≤
      5 * (‖a0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2 + ‖a3‖ ^ 2 + ‖a4‖ ^ 2) := by
  have ht : ‖a0 + a1 - (a2 + a3 + a4)‖ ≤ ‖a0‖ + ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ := by
    have h1 := norm_sub_le (a0 + a1) (a2 + a3 + a4)
    have h2 := norm_add_le a0 a1
    have h3 := norm_add_le (a2 + a3) a4
    have h4 := norm_add_le a2 a3
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖a0‖ - ‖a1‖), sq_nonneg (‖a0‖ - ‖a2‖), sq_nonneg (‖a0‖ - ‖a3‖),
    sq_nonneg (‖a0‖ - ‖a4‖), sq_nonneg (‖a1‖ - ‖a2‖), sq_nonneg (‖a1‖ - ‖a3‖),
    sq_nonneg (‖a1‖ - ‖a4‖), sq_nonneg (‖a2‖ - ‖a3‖), sq_nonneg (‖a2‖ - ‖a4‖),
    sq_nonneg (‖a3‖ - ‖a4‖)]

private lemma mfr_neg_laplacian_faddeevRemTrunc {ζ : ComplexVec3} (hcdot : cdot ζ ζ = 0)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ) (r : L2Torus3) (S : Finset (Fin 3 → ℤ))
    (x : R3) :
    -laplacian (faddeevRemTrunc b L_tor r S) x -
        2 * Complex.I *
          (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j (faddeevRemTrunc b L_tor r S) x) =
      ∑ n ∈ S, (faddeevEigG ζ b L_tor n *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x := by
  have h1 := neg_laplacian_faddeevQuasi3D hcdot b L_tor r S x
  have hpw_ne : cgoPlaneWave ζ x ≠ 0 := Complex.exp_ne_zero _
  have hrS_cd : ContDiff ℝ 2 (faddeevRemTrunc b L_tor r S) :=
    (contDiff_faddeevRemTrunc b L_tor r S).of_le (by simp)
  have h2 := magSchrodOpC_cgo_exp_phase hcdot b (fun _ => 0) 0 (fun _ => 0)
    (contDiff_const : ContDiff ℝ 2 (fun _ : R3 => (0 : ℂ))) hrS_cd x
  have h0d : ∀ j : Fin 3, dirDeriv b j (fun _ : R3 => (0 : ℂ)) x = 0 := fun j => by
    unfold dirDeriv; rw [fderiv_const_apply]; simp
  have h0lap : laplacian (fun _ : R3 => (0 : ℂ)) x = 0 := by
    rw [laplacian_eq_sum_dirDeriv2 b _ x]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold dirDeriv2; rw [iteratedFDeriv_const_of_ne (by norm_num)]; rfl
  have h0div : ∀ j : Fin 3, dirDerivR e3 j (fun _ : R3 => (0 : ℝ)) x = 0 := fun j => by
    unfold dirDerivR; rw [fderiv_const_apply]; simp
  simp only [Complex.exp_zero, mul_one, PiLp.zero_apply, inner_zero_right, Complex.ofReal_zero,
    zero_mul, mul_zero, sub_zero, add_zero, magSchrodOpC, magEffPot, h0d, h0lap, h0div,
    Finset.sum_const_zero, norm_zero, zero_pow, Ne, OfNat.ofNat_ne_zero, not_false_eq_true,
    neg_zero] at h2
  have hq_eq : faddeevQuasi3D ζ b L_tor r S =
      fun y => cgoPlaneWave ζ y * (1 + faddeevRemTrunc b L_tor r S y) := rfl
  rw [hq_eq, h2] at h1
  exact mul_left_cancel₀ hpw_ne h1

private lemma mfr_cont_finset_sum {α β γ : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset γ) {f : γ → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mfr_setIntegral_prod_symm {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {s : Set α} {t : Set β} (f : α × β → E)
    (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    ∫ p in s ×ˢ t, f p ∂(μ.prod ν) = ∫ y in t, ∫ x in s, f (x, y) ∂μ ∂ν := by
  have hf' : Integrable f ((μ.restrict s).prod (ν.restrict t)) := by
    rwa [Measure.prod_restrict]
  rw [← Measure.prod_restrict]
  exact MeasureTheory.integral_prod_symm f hf'

private lemma mfr_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨y, hy, rfl⟩
  have hj := hy j trivial
  have hcoord : (boxCoordEquiv b3 y) j = y j := by
    rw [boxCoordEquiv_apply]
    have h := b3.repr_apply_apply (b3.repr.symm (WithLp.toLp 2 y)) j
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    simpa [b3, EuclideanSpace.basisFun_inner, EuclideanSpace.inner_single_left] using h.symm
  rw [hcoord]; exact hj

private lemma mfr_zero_mem_closedBox3 {L : ℝ} (hL : 0 < L) : (0 : R3) ∈ closedBox3 L :=
  ⟨0, fun _ _ => ⟨by simp; linarith, by simp; linarith⟩, by rw [boxCoordEquiv_apply]; simp⟩

private lemma mfr_sum_norm_sq_dirDeriv_eq (b₁ b₂ : OrthonormalBasis (Fin 3) ℝ R3)
    {f : R3 → ℂ} {x : R3} :
    ∑ j : Fin 3, ‖dirDeriv b₁ j f x‖ ^ 2 = ∑ j : Fin 3, ‖dirDeriv b₂ j f x‖ ^ 2 := by
  let L := fderiv ℝ f x
  let Lr : R3 →L[ℝ] ℝ := Complex.reCLM.comp L
  let Li : R3 →L[ℝ] ℝ := Complex.imCLM.comp L
  let vr : R3 := (InnerProductSpace.toDual ℝ R3).symm Lr
  let vi : R3 := (InnerProductSpace.toDual ℝ R3).symm Li
  have hnorm_b : ∀ (b : OrthonormalBasis (Fin 3) ℝ R3),
      ∑ j : Fin 3, ‖dirDeriv b j f x‖ ^ 2 = ‖vr‖ ^ 2 + ‖vi‖ ^ 2 := fun b => by
    have h1 : ∀ j : Fin 3, ‖dirDeriv b j f x‖ ^ 2 =
        ‖⟪b j, vr⟫‖ ^ 2 + ‖⟪b j, vi⟫‖ ^ 2 := fun j => by
      have hre : (dirDeriv b j f x).re = ⟪vr, b j⟫ := by
        change Lr (b j) = _; simp [vr]
      have him : (dirDeriv b j f x).im = ⟪vi, b j⟫ := by
        change Li (b j) = _; simp [vi]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, real_inner_comm vr,
        real_inner_comm vi, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
    simp_rw [h1, Finset.sum_add_distrib, b.sum_sq_norm_inner_right]
  rw [hnorm_b b₁, hnorm_b b₂]

lemma sum_norm_sq_dirDeriv_eq_of_orthonormalBasis (b₁ b₂ : OrthonormalBasis (Fin 3) ℝ R3)
    {f : R3 → ℂ} {x : R3} (_hf : DifferentiableAt ℝ f x) :
    ∑ j : Fin 3, ‖dirDeriv b₁ j f x‖ ^ 2 = ∑ j : Fin 3, ‖dirDeriv b₂ j f x‖ ^ 2 :=
  mfr_sum_norm_sq_dirDeriv_eq b₁ b₂

lemma mfr_dirDeriv2_eq_dirDeriv_dirDeriv (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x : R3) :
    dirDeriv2 b j f x = dirDeriv b j (dirDeriv b j f) x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd_fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hf1.differentiable (by norm_num) x).hasFDerivAt
  have heval : HasFDerivAt (dirDeriv b j f)
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp x hd_fd
  have h1 : dirDeriv b j (dirDeriv b j f) x = (fderiv ℝ (fderiv ℝ f) x) (b j) (b j) := by
    change fderiv ℝ (dirDeriv b j f) x (b j) = _
    rw [heval.fderiv]; rfl
  rw [h1]; unfold dirDeriv2; rw [iteratedFDeriv_two_apply]; simp

private lemma mfr_integrableOn_boxSet_of_continuous (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L_tor : ℝ} (hL : 0 < L_tor) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSet b L_tor) volume := by
  have hsub : boxSet b L_tor ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L_tor / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (L_tor / 2)) ^ 2 := by
      rw [← b.sum_sq_norm_inner_right x]
      have hcoord : ∀ j : Fin 3, ‖⟪b j, x⟫‖ ^ 2 ≤ (L_tor / 2) ^ 2 := fun j => by
        have hj := hx j; rw [Real.norm_eq_abs, sq_abs]
        have hab : |⟪b j, x⟫| ≤ L_tor / 2 := abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
        nlinarith [abs_le.mp hab]
      have hsum : ∑ j : Fin 3, ‖⟪b j, x⟫‖ ^ 2 ≤ ∑ _j : Fin 3, (L_tor / 2) ^ 2 :=
        Finset.sum_le_sum fun j _ => hcoord j
      have h3 : (∑ _j : Fin 3, (L_tor / 2) ^ 2) = 3 * (L_tor / 2) ^ 2 := by simp
      have hr : (Real.sqrt 3 * (L_tor / 2)) ^ 2 = 3 * (L_tor / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hnn : 0 ≤ Real.sqrt 3 * (L_tor / 2) := by positivity
    nlinarith [norm_nonneg x]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _)).mono_set hsub

private lemma mfr_norm_mul_add_sq_le {a b c : ℂ} {A B : ℝ}
    (ha : ‖a‖ ^ 2 ≤ A) (hb : ‖b‖ ^ 2 ≤ B) (hA : 0 ≤ A) :
    ‖a * b + c‖ ^ 2 ≤ 2 * (A * B + ‖c‖ ^ 2) := by
  have htri : ‖a * b + c‖ ≤ ‖a * b‖ + ‖c‖ := norm_add_le (a * b) c
  have hsq : ‖a * b + c‖ ^ 2 ≤ 2 * ‖a * b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a * b‖ - ‖c‖), norm_nonneg (a * b + c)]
  rw [norm_mul, mul_pow] at hsq
  have hprod : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ A * B := mul_le_mul ha hb (sq_nonneg _) hA
  linarith

private lemma mfr_norm_add_I_mul_real_le (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ≤ |a| + |b| := by
  have htri := norm_add_le (a : ℂ) (Complex.I * (b : ℂ))
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at htri
  exact htri

/-! ## Section 1: Polar-Coordinate Cauchy Transform & Sun's (1993) Exact 2D Miracle Identity -/

section SunMiracle2D

/-- Real-part directional derivative `∂₁ f(z) = D_ℝ f(z)(1)` on `ℂ`. -/
noncomputable def d1C (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z (1 : ℂ)

/-- Imaginary-part directional derivative `∂₂ f(z) = D_ℝ f(z)(i)` on `ℂ`. -/
noncomputable def d2C (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z Complex.I

/-- Wirtinger operator `(∂₁ - i ∂₂) f` on `ℂ` (equals `2 ∂_z f`). -/
noncomputable def dbarConjC (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  d1C f z - Complex.I * d2C f z

/-- Singularity-free polar-coordinate Cauchy transform on radius `R`:
`polarCauchyCR g R z = (i / (2π)) ∫_0^R ∫_{-π}^π e^{iθ} g(z + r e^{iθ}) dθ dr`. -/
noncomputable def polarCauchyCR (g : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  (Complex.I / (2 * Real.pi : ℂ)) *
    ∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (θ : ℂ)) * g (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))

/-- Global polar-coordinate Cauchy transform over `polarCoord.target = (0, ∞) × (-π, π)`:
`polarCauchyC g z = (i / (2π)) ∫_{(r,θ) ∈ (0,∞)×(-π,π)} e^{iθ} g(z + r e^{iθ})`. -/
noncomputable def polarCauchyC (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Complex.I / (2 * Real.pi : ℂ)) *
    ∫ p in polarCoord.target,
      Complex.exp (Complex.I * (p.2 : ℂ)) * g (z + Complex.polarCoord.symm p)

private lemma polar_symm_eq_exp (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Radial polar chain rule on `ℂ`:
`∂_r f(z + r e^{iθ}) = cos θ · ∂₁f + sin θ · ∂₂f`. -/
lemma hasDerivAt_polarC_r {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (z : ℂ) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => f (z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      ((Real.cos θ : ℂ) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
       (Real.sin θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) r := by
  let γ : ℝ → ℂ := fun t => z + (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hγ : HasDerivAt γ (Complex.exp (Complex.I * (θ : ℂ))) r := by
    simpa [γ] using
      (Complex.ofRealCLM.hasDerivAt.mul_const (Complex.exp (Complex.I * (θ : ℂ)))).const_add z
  have hcomp := (hf.differentiable (by norm_num) (γ r)).hasFDerivAt.comp_hasDerivAt r hγ
  have hdecomp : Complex.exp (Complex.I * (θ : ℂ)) =
      Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Complex.real_smul]
  have hval : fderiv ℝ f (γ r) (Complex.exp (Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) * d1C f (γ r) + (Real.sin θ : ℂ) * d2C f (γ r) := by
    rw [hdecomp, map_add, map_smul, map_smul]
    simp [d1C, d2C, Complex.real_smul]
  simpa [γ, Function.comp_def, hval] using hcomp

/-- Angular polar chain rule on `ℂ`:
`∂_θ f(z + r e^{iθ}) = r (-sin θ · ∂₁f + cos θ · ∂₂f)`. -/
lemma hasDerivAt_polarC_theta {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (z : ℂ) (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => f (z + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
      ((r : ℂ) * ((-(Real.sin θ : ℂ)) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
       (Real.cos θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) θ := by
  let γ : ℝ → ℂ := fun t => z + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  have he : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hγ : HasDerivAt γ ((r : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ :=
    (he.const_mul (r : ℂ)).const_add z
  have hcomp := (hf.differentiable (by norm_num) (γ θ)).hasFDerivAt.comp_hasDerivAt θ hγ
  have hdecomp : (r : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) =
      (-(r * Real.sin θ)) • (1 : ℂ) + (r * Real.cos θ) • Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.real_smul, mul_one, Complex.ofReal_neg, Complex.ofReal_mul]
    linear_combination ((r : ℂ) * (Real.sin θ : ℂ)) * Complex.I_mul_I
  have hval : fderiv ℝ f (γ θ) ((r : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) =
      (r : ℂ) * ((-(Real.sin θ : ℂ)) * d1C f (γ θ) + (Real.cos θ : ℂ) * d2C f (γ θ)) := by
    rw [hdecomp, map_add, map_smul, map_smul]
    simp [d1C, d2C, Complex.real_smul]; ring
  simpa [γ, Function.comp_def, hval] using hcomp

/-- Core polar Wirtinger identity on `ℂ`:
`r * e^{iθ} * (∂₁ - i ∂₂) f(z + r e^{iθ}) = r ∂_r F - i ∂_θ F`. -/
lemma polarC_wirtinger_identity (f : ℂ → ℂ) (z : ℂ) (r θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      dbarConjC f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
    (r : ℂ) * ((Real.cos θ : ℂ) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
       (Real.sin θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
    Complex.I * ((r : ℂ) *
      ((-(Real.sin θ : ℂ)) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
       (Real.cos θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  unfold dbarConjC
  conv_lhs => arg 1; arg 2; rw [hexp]
  linear_combination
    (-(r : ℂ) * (Real.sin θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
      Complex.I_mul_I

/-- For ANY `C¹` function `f : ℂ → ℂ`, the angular average of `e^{iθ} (∂₁ - i ∂₂) f(z + r e^{iθ})`
equals the angular average of `∂_r f(z + r e^{iθ})` (the `1/r` angular derivative integrates to `0`
by `2π`-periodicity!). -/
lemma integral_polarC_wirtinger_eq_radial {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (z : ℂ) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (θ : ℂ)) *
        dbarConjC f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
    ∫ θ in (-Real.pi)..Real.pi,
      ((Real.cos θ : ℂ) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
       (Real.sin θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
  have hd1c : Continuous (d1C f) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hd2c : Continuous (d2C f) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  by_cases hr : r = 0
  · subst hr
    have hcos_zero : ∫ θ in (-Real.pi)..Real.pi, (Real.cos θ : ℂ) = 0 := by
      have hR : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ = 0 := by
        rw [integral_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi]; ring
      have hc := Complex.ofRealCLM.intervalIntegral_comp_comm
        (Real.continuous_cos.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
      change (∫ θ in (-Real.pi)..Real.pi, (Real.cos θ : ℂ)) =
        ((∫ θ in (-Real.pi)..Real.pi, Real.cos θ : ℝ) : ℂ) at hc
      rw [hc, hR, Complex.ofReal_zero]
    have hsin_zero : ∫ θ in (-Real.pi)..Real.pi, (Real.sin θ : ℂ) = 0 := by
      have hR : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ = 0 := by
        rw [integral_sin, Real.cos_pi, Real.cos_neg, Real.cos_pi]; ring
      have hs := Complex.ofRealCLM.intervalIntegral_comp_comm
        (Real.continuous_sin.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
      change (∫ θ in (-Real.pi)..Real.pi, (Real.sin θ : ℂ)) =
        ((∫ θ in (-Real.pi)..Real.pi, Real.sin θ : ℝ) : ℂ) at hs
      rw [hs, hR, Complex.ofReal_zero]
    have hci : IntervalIntegrable (fun θ : ℝ => (Real.cos θ : ℂ)) volume (-Real.pi) Real.pi :=
      (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable _ _
    have hsi : IntervalIntegrable (fun θ : ℝ => (Real.sin θ : ℂ)) volume (-Real.pi) Real.pi :=
      (Complex.continuous_ofReal.comp Real.continuous_sin).intervalIntegrable _ _
    have hexp_zero : ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (θ : ℂ)) = 0 := by
      have heq : (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ))) =
          fun θ => (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := funext fun θ => by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      rw [heq, intervalIntegral.integral_add hci (hsi.const_mul Complex.I),
        intervalIntegral.integral_const_mul, hcos_zero, hsin_zero, mul_zero, add_zero]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [intervalIntegral.integral_mul_const, hexp_zero, zero_mul,
      intervalIntegral.integral_add (hci.mul_const (d1C f z)) (hsi.mul_const (d2C f z)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      hcos_zero, hsin_zero, zero_mul, zero_mul, add_zero]
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    apply mul_left_cancel₀ hrC
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hγc : Continuous (fun θ : ℝ => z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
      continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    have hper : ∫ θ in (-Real.pi)..Real.pi,
        (r : ℂ) * ((-(Real.sin θ : ℂ)) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
         (Real.cos θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = 0 := by
      have hcont : Continuous (fun θ : ℝ =>
          (r : ℂ) * ((-(Real.sin θ : ℂ)) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
           (Real.cos θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) :=
        continuous_const.mul
          ((((Complex.continuous_ofReal.comp Real.continuous_sin).neg).mul (hd1c.comp hγc)).add
            ((Complex.continuous_ofReal.comp Real.continuous_cos).mul (hd2c.comp hγc)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ => hasDerivAt_polarC_theta hf z r θ) (hcont.intervalIntegrable _ _)]
      have hexp_per : Complex.exp (Complex.I * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨1, ?_⟩; push_cast; ring
      rw [hexp_per, sub_self]
    have hcongr : (fun θ : ℝ =>
        (r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) *
          dbarConjC f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
        fun θ =>
          (r : ℂ) * ((Real.cos θ : ℂ) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
            (Real.sin θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) -
          Complex.I * ((r : ℂ) *
            ((-(Real.sin θ : ℂ)) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
             (Real.cos θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
      funext θ; rw [← mul_assoc]; exact polarC_wirtinger_identity f z r θ
    have hi1 : IntervalIntegrable (fun θ : ℝ =>
        (r : ℂ) * ((Real.cos θ : ℂ) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
          (Real.sin θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) volume
        (-Real.pi) Real.pi :=
      (continuous_const.mul
        (((Complex.continuous_ofReal.comp Real.continuous_cos).mul (hd1c.comp hγc)).add
          ((Complex.continuous_ofReal.comp Real.continuous_sin).mul
            (hd2c.comp hγc)))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ =>
        Complex.I * ((r : ℂ) *
          ((-(Real.sin θ : ℂ)) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
           (Real.cos θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))) volume
        (-Real.pi) Real.pi :=
      (continuous_const.mul (continuous_const.mul
        ((((Complex.continuous_ofReal.comp Real.continuous_sin).neg).mul (hd1c.comp hγc)).add
          ((Complex.continuous_ofReal.comp Real.continuous_cos).mul
            (hd2c.comp hγc))))).intervalIntegrable _ _
    have h2zero : ∫ θ in (-Real.pi)..Real.pi,
        Complex.I * ((r : ℂ) *
          ((-(Real.sin θ : ℂ)) * d1C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
           (Real.cos θ : ℂ) * d2C f (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) = 0 := by
      rw [intervalIntegral.integral_const_mul, hper, mul_zero]
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, h2zero, sub_zero]

/-- **Singularity-Free Exact Disk Divergence Identity on `ℂ`:**
For ANY `C¹` function `h : ℂ → ℂ` and `R ≥ 0`,
`∫_0^R ∫_{-π}^π r * (∂₁ - i ∂₂) h(r e^{iθ}) dθ dr = R * ∫_{-π}^π e^{-iθ} h(R e^{iθ}) dθ`. -/
lemma disk_wirtinger_divergenceC {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h) {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi,
      (r : ℂ) * dbarConjC h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
    (R : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (θ : ℂ)) * h ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  have hd1c : Continuous (d1C h) := (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hd2c : Continuous (d2C h) := (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const
  let γ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
  let A : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (-Complex.I * (p.2 : ℂ)) *
      (h (γ p) + (p.1 : ℂ) * ((Real.cos p.2 : ℂ) * d1C h (γ p) + (Real.sin p.2 : ℂ) * d2C h (γ p)))
  let B : ℝ × ℝ → ℂ := fun p =>
    -Complex.exp (-Complex.I * (p.2 : ℂ)) * h (γ p) -
    Complex.I * Complex.exp (-Complex.I * (p.2 : ℂ)) * ((p.1 : ℂ) *
      ((-(Real.sin p.2 : ℂ)) * d1C h (γ p) + (Real.cos p.2 : ℂ) * d2C h (γ p)))
  have hpt : ∀ r θ : ℝ, (r : ℂ) * dbarConjC h (γ (r, θ)) = A (r, θ) + B (r, θ) := fun r θ => by
    have hcancel := polarC_wirtinger_identity h 0 r θ
    simp only [zero_add] at hcancel
    have hexp_inv : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hmul := congrArg (fun w => Complex.exp (-Complex.I * (θ : ℂ)) * w) hcancel
    have hlhs : Complex.exp (-Complex.I * (θ : ℂ)) *
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * dbarConjC h (γ (r, θ))) =
        (r : ℂ) * dbarConjC h (γ (r, θ)) := by
      calc Complex.exp (-Complex.I * (θ : ℂ)) *
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * dbarConjC h (γ (r, θ)))
          = (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) *
            ((r : ℂ) * dbarConjC h (γ (r, θ))) := by ring
        _ = (r : ℂ) * dbarConjC h (γ (r, θ)) := by rw [hexp_inv, one_mul]
    rw [← hlhs, hmul]; dsimp only [A, B, γ]; ring
  have hγ_cont : Continuous γ :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hexp_cont : Continuous (fun p : ℝ × ℝ => Complex.exp (-Complex.I * (p.2 : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hA_cont : Continuous A :=
    hexp_cont.mul ((hh.continuous.comp hγ_cont).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).mul
            (hd1c.comp hγ_cont)).add
          ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul
            (hd2c.comp hγ_cont)))))
  have hB_cont : Continuous B :=
    ((hexp_cont.neg).mul (hh.continuous.comp hγ_cont)).sub
      ((continuous_const.mul hexp_cont).mul
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          ((((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).neg).mul
              (hd1c.comp hγ_cont)).add
            ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).mul
              (hd2c.comp hγ_cont)))))
  have hB_zero : ∀ r : ℝ, ∫ θ in (-Real.pi)..Real.pi, B (r, θ) = 0 := fun r => by
    have hderiv : ∀ θ : ℝ, HasDerivAt
        (fun t : ℝ => -Complex.I * Complex.exp (-Complex.I * (t : ℂ)) * h (γ (r, t)))
        (B (r, θ)) θ := fun θ => by
      have he : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (t : ℂ)))
          (-Complex.I * Complex.exp (-Complex.I * (θ : ℂ))) θ := by
        have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (t : ℂ)) (-Complex.I) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-Complex.I)
        simpa [mul_comm] using h1.cexp
      have hH : HasDerivAt (fun t : ℝ => h (γ (r, t)))
          ((r : ℂ) * ((-(Real.sin θ : ℂ)) * d1C h (γ (r, θ)) +
            (Real.cos θ : ℂ) * d2C h (γ (r, θ)))) θ := by
        simpa [γ] using hasDerivAt_polarC_theta hh 0 r θ
      have hprod := (he.const_mul (-Complex.I)).mul hH
      have hval : (-Complex.I * (-Complex.I * Complex.exp (-Complex.I * (θ : ℂ)))) * h (γ (r, θ)) +
          (-Complex.I * Complex.exp (-Complex.I * (θ : ℂ))) *
            ((r : ℂ) * ((-(Real.sin θ : ℂ)) * d1C h (γ (r, θ)) +
              (Real.cos θ : ℂ) * d2C h (γ (r, θ)))) = B (r, θ) := by
        dsimp only [B]
        linear_combination (Complex.exp (-Complex.I * (θ : ℂ)) * h (γ (r, θ))) * Complex.I_mul_I
      rw [hval] at hprod; exact hprod
    have hBi : IntervalIntegrable (fun θ => B (r, θ)) volume (-Real.pi) Real.pi :=
      (hB_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) hBi]
    have hexp_m : Complex.exp (-Complex.I * (Real.pi : ℂ)) =
        Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨-1, ?_⟩; push_cast; ring
    have hexp_p : Complex.exp (Complex.I * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨1, ?_⟩; push_cast; ring
    simp only [γ]; rw [hexp_m, hexp_p, sub_self]
  have hinner : ∀ r : ℝ,
      ∫ θ in (-Real.pi)..Real.pi, (r : ℂ) * dbarConjC h (γ (r, θ)) =
      ∫ θ in (-Real.pi)..Real.pi, A (r, θ) := fun r => by
    have hAi : IntervalIntegrable (fun θ => A (r, θ)) volume (-Real.pi) Real.pi :=
      (hA_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hBi : IntervalIntegrable (fun θ => B (r, θ)) volume (-Real.pi) Real.pi :=
      (hB_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    simp_rw [hpt r]
    rw [intervalIntegral.integral_add hAi hBi, hB_zero r, add_zero]
  change ∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, (r : ℂ) * dbarConjC h (γ (r, θ)) = _
  simp_rw [hinner]
  have hfub : ∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi, A (r, θ) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..R, A (r, θ) := by
    have hI1 : IntegrableOn A (Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi) (volume.prod volume) :=
      (hA_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self
          Set.Ioc_subset_Icc_self)
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hpi]
    rw [← MeasureTheory.setIntegral_prod A hI1, mfr_setIntegral_prod_symm A hI1]
  rw [hfub]
  have hradial : ∀ θ : ℝ,
      ∫ r in (0 : ℝ)..R, A (r, θ) =
      (R : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * h (γ (R, θ))) := fun θ => by
    have hderiv : ∀ r : ℝ, HasDerivAt
        (fun t : ℝ => (t : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * h (γ (t, θ))))
        (A (r, θ)) r := fun r => by
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) r := Complex.ofRealCLM.hasDerivAt
      have hH : HasDerivAt (fun t : ℝ => h (γ (t, θ)))
          ((Real.cos θ : ℂ) * d1C h (γ (r, θ)) + (Real.sin θ : ℂ) * d2C h (γ (r, θ))) r := by
        simpa [γ] using hasDerivAt_polarC_r hh 0 r θ
      have hprod := ht.mul (hH.const_mul (Complex.exp (-Complex.I * (θ : ℂ))))
      have hval : 1 * (Complex.exp (-Complex.I * (θ : ℂ)) * h (γ (r, θ))) +
          (r : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) *
            ((Real.cos θ : ℂ) * d1C h (γ (r, θ)) + (Real.sin θ : ℂ) * d2C h (γ (r, θ)))) =
          A (r, θ) := by dsimp only [A]; ring
      rw [hval] at hprod; exact hprod
    have hAi : IntervalIntegrable (fun r => A (r, θ)) volume 0 R :=
      (hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r) hAi]
    simp
  simp_rw [hradial]
  rw [intervalIntegral.integral_const_mul]

/-- For compactly supported `g : ℂ → ℂ` vanishing outside `‖w‖ ≤ R₀` (`0 ≤ R₀`),
`polarCauchyC g z = polarCauchyCR g R z` for EVERY `R ≥ ‖z‖ + R₀`! -/
lemma polarCauchyC_eq_polarCauchyCR {g : ℂ → ℂ} {R₀ R : ℝ}
    (hR₀ : 0 ≤ R₀) (hg_cont : Continuous g) (hg_supp : ∀ w : ℂ, R₀ < ‖w‖ → g w = 0)
    {z : ℂ} (hR : ‖z‖ + R₀ ≤ R) :
    polarCauchyC g z = polarCauchyCR g R z := by
  have hR_nn : 0 ≤ R := le_trans (add_nonneg (norm_nonneg z) hR₀) hR
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  unfold polarCauchyC polarCauchyCR
  congr 1
  let F : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (Complex.I * (p.2 : ℂ)) * g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
  have hF_eq : ∀ p : ℝ × ℝ,
      Complex.exp (Complex.I * (p.2 : ℂ)) * g (z + Complex.polarCoord.symm p) = F p :=
    fun p => by rw [polar_symm_eq_exp]
  simp_rw [hF_eq]
  have hF_zero : ∀ p : ℝ × ℝ, R < p.1 → F p = 0 := fun p hp => by
    have hr_pos : 0 < p.1 := lt_of_le_of_lt hR_nn hp
    have hnorm_e : ‖(p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))‖ = p.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        mul_comm Complex.I (p.2 : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hgt : R₀ < ‖z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))‖ := by
      have htri := norm_sub_le (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) z
      rw [add_sub_cancel_left, hnorm_e] at htri
      linarith
    dsimp only [F]; rw [hg_supp _ hgt, mul_zero]
  have hsub : Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono (fun _ hx => hx.1) Subset.rfl
  have hzero_diff : ∀ p ∈ polarCoord.target \ (Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi),
      F p = 0 := fun p ⟨hp_t, hp_not⟩ => by
    rw [polarCoord_target] at hp_t
    have hgt : R < p.1 := by
      by_contra hle; push Not at hle
      exact hp_not ⟨⟨hp_t.1, hle⟩, hp_t.2⟩
    exact hF_zero p hgt
  have hset_eq : ∫ p in polarCoord.target, F p =
      ∫ p in Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi, F p :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      polarCoord.open_target.measurableSet.nullMeasurableSet hsub
      (Eventually.of_forall hzero_diff)
  have hF_cont : Continuous F :=
    (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
      (hg_cont.comp (continuous_const.add
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))))
  have hI_ioc : IntegrableOn F (Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi) (volume.prod volume) :=
    (hF_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hae_set : (Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume.prod volume]
      Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi :=
    MeasureTheory.Measure.set_prod_ae_eq
      (by rfl : (Set.Ioc 0 R : Set ℝ) =ᵐ[volume] Set.Ioc 0 R) Ioo_ae_eq_Ioc
  rw [hset_eq, Measure.volume_eq_prod, setIntegral_congr_set hae_set,
    MeasureTheory.setIntegral_prod F hI_ioc]
  simp_rw [intervalIntegral.integral_of_le hR_nn, intervalIntegral.integral_of_le hpi]
  rfl

end SunMiracle2D

/-! ## Section 1b: Exact PDE, Far-Field Expansion & Sun's (1993) 2D Miracle Identity -/

section SunMiracle2DCore

/-- Smoothness and exact derivative of `polarCauchyC g` for compactly supported `C¹` `g : ℂ → ℂ`:
`polarCauchyC g` is `C¹` everywhere on `ℂ` and satisfies `i * (∂₁ - i ∂₂) (polarCauchyC g) z = g z`
pointwise for ALL `z : ℂ`! -/
theorem polarCauchyC_contDiff_and_pde {g : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hg : ContDiff ℝ 1 g) (hg_supp : ∀ w : ℂ, R₀ < ‖w‖ → g w = 0) :
    ContDiff ℝ 1 (polarCauchyC g) ∧
    ∀ z : ℂ, Complex.I * dbarConjC (polarCauchyC g) z = g z := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  -- Local representation on `ball z₀ 1` as a compact-domain integral over `[0, R] × [-π, π]`:
  have hloc : ∀ z₀ : ℂ, ∃ R : ℝ, 0 < R ∧
      (∀ z ∈ Metric.ball z₀ 1, polarCauchyC g z =
        (Complex.I / (2 * Real.pi : ℂ)) *
          ∫ p in Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi,
            Complex.exp (Complex.I * (p.2 : ℂ)) *
              g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) ∧
      (∀ z ∈ Metric.ball z₀ 1, ∀ θ : ℝ,
        g (z + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0) := fun z₀ => by
    refine ⟨‖z₀‖ + R₀ + 2, by positivity, fun z hz => ?_, fun z hz θ => ?_⟩
    · have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h2 := norm_add_le (z - z₀) z₀
        rw [sub_add_cancel] at h2; linarith
      have hR_ge : ‖z‖ + R₀ ≤ ‖z₀‖ + R₀ + 2 := by linarith
      rw [polarCauchyC_eq_polarCauchyCR hR₀ hg.continuous hg_supp hR_ge]
      unfold polarCauchyCR; congr 1
      let F : ℝ × ℝ → ℂ := fun p =>
        Complex.exp (Complex.I * (p.2 : ℂ)) *
          g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
      have hF_cont : Continuous F :=
        (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
          (hg.continuous.comp (continuous_const.add
            ((Complex.continuous_ofReal.comp continuous_fst).mul
              (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))))
      have hI : IntegrableOn F (Set.Ioc 0 (‖z₀‖ + R₀ + 2) ×ˢ Set.Ioc (-Real.pi) Real.pi)
          (volume.prod volume) :=
        (hF_cont.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ ‖z₀‖ + R₀ + 2),
        intervalIntegral.integral_of_le hpi]
      exact (MeasureTheory.setIntegral_prod F hI).symm
    · have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h2 := norm_add_le (z - z₀) z₀
        rw [sub_add_cancel] at h2; linarith
      have hnorm_e : ‖((‖z₀‖ + R₀ + 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ =
          ‖z₀‖ + R₀ + 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hgt : R₀ < ‖z + ((‖z₀‖ + R₀ + 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
        have htri := norm_sub_le
          (z + ((‖z₀‖ + R₀ + 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) z
        rw [add_sub_cancel_left, hnorm_e] at htri; linarith
      exact hg_supp _ hgt
  -- Compute `HasFDerivAt (polarCauchyC g)` at every `z₀` via `hasFDerivAt_integral_of_contDiffOn`:
  have hderiv_all : ∀ z₀ : ℂ, ∃ R : ℝ, 0 < R ∧
      (∀ θ : ℝ, g (z₀ + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0) ∧
      HasFDerivAt (polarCauchyC g)
        ((Complex.I / (2 * Real.pi : ℂ)) •
          ∫ p in Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi,
            Complex.exp (Complex.I * (p.2 : ℂ)) •
              fderiv ℝ g (z₀ + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) z₀ := fun z₀ => by
    obtain ⟨R, hR_pos, hEq, hZero⟩ := hloc z₀
    refine ⟨R, hR_pos, hZero z₀ (Metric.mem_ball_self zero_lt_one), ?_⟩
    let s : Set (ℝ × ℝ) := Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi
    let k : Set (ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi
    let K : ℂ → ℝ × ℝ → ℂ := fun z p =>
      Complex.exp (Complex.I * (p.2 : ℂ)) *
        g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
    have hK_cd : ContDiff ℝ 1 K.uncurry := by
      have h1 : ContDiff ℝ 1 (fun q : ℂ × (ℝ × ℝ) => Complex.exp (Complex.I * (q.2.2 : ℂ))) :=
        Complex.contDiff_exp.comp (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)))
      have h2 : ContDiff ℝ 1 (fun q : ℂ × (ℝ × ℝ) =>
          q.1 + (q.2.1 : ℂ) * Complex.exp (Complex.I * (q.2.2 : ℂ))) :=
        contDiff_fst.add ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul h1)
      exact h1.mul (hg.comp h2)
    have hs_fin : (volume.prod volume) s ≠ ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hfd_int := hasFDerivAt_integral_of_contDiffOn
      (μ := volume.prod volume) (f := K) (x₀ := z₀)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      (isCompact_Icc.prod isCompact_Icc) hs_fin
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      hK_cd.contDiffOn
    have hfd_pt : ∀ p : ℝ × ℝ,
        fderiv ℝ (fun z => K z p) z₀ =
          Complex.exp (Complex.I * (p.2 : ℂ)) •
            fderiv ℝ g (z₀ + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) := fun p => by
      have hshift : HasFDerivAt (fun z : ℂ => z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
          (ContinuousLinearMap.id ℝ ℂ) z₀ :=
        (hasFDerivAt_id z₀).add_const _
      have hg_fd := (hg.differentiable (by norm_num) _).hasFDerivAt.comp z₀ hshift
      have hmul_fd := hg_fd.const_smul (Complex.exp (Complex.I * (p.2 : ℂ)))
      have hfun : (fun z => K z p) =
          (Complex.exp (Complex.I * (p.2 : ℂ))) •
            (g ∘ fun z => z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) := rfl
      rw [hfun, hmul_fd.fderiv, ContinuousLinearMap.comp_id]
    simp_rw [hfd_pt] at hfd_int
    have hscaled := hfd_int.const_smul (Complex.I / (2 * Real.pi : ℂ))
    have hev : polarCauchyC g =ᶠ[𝓝 z₀]
        fun z => (Complex.I / (2 * Real.pi : ℂ)) • ∫ p in s, K z p := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
      simpa [smul_eq_mul, s, K] using hEq z hz
    exact hscaled.congr_of_eventuallyEq hev
  constructor
  · -- `ContDiff ℝ 1 (polarCauchyC g)`: differentiable everywhere + continuous `fderiv`!
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun z => (hderiv_all z).choose_spec.2.2.differentiableAt, ?_⟩
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨R, hR_pos, hEq, _⟩ := hloc z₀
    let s : Set (ℝ × ℝ) := Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi
    have hfd_loc : ∀ z ∈ Metric.ball z₀ 1,
        fderiv ℝ (polarCauchyC g) z = (Complex.I / (2 * Real.pi : ℂ)) •
          ∫ p in s, Complex.exp (Complex.I * (p.2 : ℂ)) •
            fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) := fun z hz => by
      let K : ℂ → ℝ × ℝ → ℂ := fun w p =>
        Complex.exp (Complex.I * (p.2 : ℂ)) *
          g (w + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
      have hK_cd : ContDiff ℝ 1 K.uncurry := by
        have h1 : ContDiff ℝ 1 (fun q : ℂ × (ℝ × ℝ) => Complex.exp (Complex.I * (q.2.2 : ℂ))) :=
          Complex.contDiff_exp.comp (contDiff_const.mul
            (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)))
        have h2 : ContDiff ℝ 1 (fun q : ℂ × (ℝ × ℝ) =>
            q.1 + (q.2.1 : ℂ) * Complex.exp (Complex.I * (q.2.2 : ℂ))) :=
          contDiff_fst.add
            ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul h1)
        exact h1.mul (hg.comp h2)
      have hs_fin : (volume.prod volume) s ≠ ⊤ := by
        rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      have hfd_int := hasFDerivAt_integral_of_contDiffOn
        (μ := volume.prod volume) (f := K) (x₀ := z)
        (Metric.isOpen_ball.mem_nhds hz) (isCompact_Icc.prod isCompact_Icc) hs_fin
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self) hK_cd.contDiffOn
      have hfd_pt : ∀ p : ℝ × ℝ, fderiv ℝ (fun w => K w p) z =
          Complex.exp (Complex.I * (p.2 : ℂ)) •
            fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) := fun p => by
        have hshift : HasFDerivAt (fun w : ℂ => w + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
            (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).add_const _
        have hmul_fd := ((hg.differentiable (by norm_num) _).hasFDerivAt.comp z hshift).const_smul
          (Complex.exp (Complex.I * (p.2 : ℂ)))
        have hfun : (fun w => K w p) =
            (Complex.exp (Complex.I * (p.2 : ℂ))) •
              (g ∘ fun w => w + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) := rfl
        rw [hfun, hmul_fd.fderiv, ContinuousLinearMap.comp_id]
      simp_rw [hfd_pt] at hfd_int
      have hev : polarCauchyC g =ᶠ[𝓝 z]
          fun w => (Complex.I / (2 * Real.pi : ℂ)) • ∫ p in s, K w p := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        simpa [smul_eq_mul, s, K] using hEq w hw
      exact ((hfd_int.const_smul (Complex.I / (2 * Real.pi : ℂ))).congr_of_eventuallyEq hev).fderiv
    have hcont_rhs : Continuous (fun z : ℂ => (Complex.I / (2 * Real.pi : ℂ)) •
        ∫ p in s, Complex.exp (Complex.I * (p.2 : ℂ)) •
          fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) := by
      have hJ_cont : Continuous (fun q : ℂ × (ℝ × ℝ) =>
          Complex.exp (Complex.I * (q.2.2 : ℂ)) •
            fderiv ℝ g (q.1 + (q.2.1 : ℂ) * Complex.exp (Complex.I * (q.2.2 : ℂ)))) := by
        have hq2 : Continuous (fun q : ℂ × (ℝ × ℝ) => q.2) := continuous_snd
        have he : Continuous (fun q : ℂ × (ℝ × ℝ) => Complex.exp (Complex.I * (q.2.2 : ℂ))) :=
          Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.comp hq2)))
        have harg : Continuous (fun q : ℂ × (ℝ × ℝ) =>
            q.1 + (q.2.1 : ℂ) * Complex.exp (Complex.I * (q.2.2 : ℂ))) :=
          (continuous_fst : Continuous fun q : ℂ × (ℝ × ℝ) => q.1).add
            ((Complex.continuous_ofReal.comp (continuous_fst.comp hq2)).mul he)
        exact he.smul ((hg.continuous_fderiv (by norm_num)).comp harg)
      have hinner_c : Continuous (fun z : ℂ =>
          ∫ p in s, Complex.exp (Complex.I * (p.2 : ℂ)) •
            fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) := by
        rw [continuous_iff_continuousAt]
        intro w₀
        have hcpt : IsCompact
            (Metric.closedBall w₀ 1 ×ˢ (Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi)) :=
          (isCompact_closedBall w₀ 1).prod (isCompact_Icc.prod isCompact_Icc)
        obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hJ_cont.continuousOn
        have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict s) :=
          ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
                Real.volume_Ioc, Real.volume_Ioc]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
        exact continuousAt_of_dominated
          (Eventually.of_forall fun w =>
            (hJ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Filter.eventually_of_mem (Metric.closedBall_mem_nhds w₀ zero_lt_one) fun w hw =>
            ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp =>
              hM (w, p) ⟨hw, Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩)
          (integrable_const M)
          (Eventually.of_forall fun p =>
            (hJ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
      exact hinner_c.const_smul (Complex.I / (2 * Real.pi : ℂ))
    exact hcont_rhs.continuousAt.congr
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
        fun z hz => (hfd_loc z hz).symm)
  · -- Exact pointwise PDE `i * dbarConjC (polarCauchyC g) z = g z`!
    intro z
    obtain ⟨R, hR_pos, hZero, hfd⟩ := hderiv_all z
    let s : Set (ℝ × ℝ) := Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi
    have hJ_int : IntegrableOn (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * (p.2 : ℂ)) •
          fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) s
        (volume.prod volume) := by
      have he : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
      have harg : Continuous (fun p : ℝ × ℝ =>
          z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) :=
        continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul he)
      have hc : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * (p.2 : ℂ)) •
            fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) :=
        he.smul ((hg.continuous_fderiv (by norm_num)).comp harg)
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have heval : ∀ v : ℂ, fderiv ℝ (polarCauchyC g) z v =
        (Complex.I / (2 * Real.pi : ℂ)) *
          ∫ p in s, Complex.exp (Complex.I * (p.2 : ℂ)) *
            fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) v := fun v => by
      rw [hfd.fderiv]
      simp only [smul_apply, smul_eq_mul]
      congr 1
      have hcomm := (ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hJ_int
      exact hcomm.symm.trans (setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
        fun p _ => by simp [smul_eq_mul])
    have hdbar_eq : dbarConjC (polarCauchyC g) z =
        (Complex.I / (2 * Real.pi : ℂ)) *
          ∫ p in s, Complex.exp (Complex.I * (p.2 : ℂ)) *
            dbarConjC g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) := by
      unfold dbarConjC d1C d2C
      rw [heval 1, heval Complex.I]
      have h1i : IntegrableOn (fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * (p.2 : ℂ)) *
            fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) 1)
          s (volume.prod volume) := by
        have h := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp hJ_int
        simpa [IntegrableOn, smul_eq_mul] using h
      have h2i : IntegrableOn (fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * (p.2 : ℂ)) *
            fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) Complex.I)
          s (volume.prod volume) := by
        have h := (ContinuousLinearMap.apply ℝ ℂ Complex.I).integrable_comp hJ_int
        simpa [IntegrableOn, smul_eq_mul] using h
      have hpull : Complex.I * ((Complex.I / (2 * Real.pi : ℂ)) *
          ∫ p in s, Complex.exp (Complex.I * (p.2 : ℂ)) *
            fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) Complex.I) =
          (Complex.I / (2 * Real.pi : ℂ)) *
            (Complex.I * ∫ p in s, Complex.exp (Complex.I * (p.2 : ℂ)) *
              fderiv ℝ g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) Complex.I) := by
        ring
      rw [hpull, ← mul_sub, ← integral_const_mul, Measure.volume_eq_prod,
        ← integral_sub h1i (h2i.const_mul Complex.I)]
      congr 1; refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ => ?_
      ring
    -- Apply Fubini + `integral_polarC_wirtinger_eq_radial` + Fubini + 1D radial FTC!
    have hD_cont : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * (p.2 : ℂ)) *
          dbarConjC g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) := by
      have he : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
      have harg : Continuous (fun p : ℝ × ℝ =>
          z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) :=
        continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul he)
      have hd1c : Continuous (d1C g) :=
        (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hd2c : Continuous (d2C g) :=
        (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
      exact he.mul ((hd1c.comp harg).sub (continuous_const.mul (hd2c.comp harg)))
    have hD_int : IntegrableOn (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * (p.2 : ℂ)) *
          dbarConjC g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))))
          s (volume.prod volume) :=
      (hD_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hR_cont : Continuous (fun p : ℝ × ℝ =>
        (Real.cos p.2 : ℂ) * d1C g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) +
        (Real.sin p.2 : ℂ) * d2C g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) := by
      have he : Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
      have harg : Continuous (fun p : ℝ × ℝ =>
          z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) :=
        continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul he)
      have hd1c : Continuous (d1C g) :=
        (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hd2c : Continuous (d2C g) :=
        (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
      exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).mul
          (hd1c.comp harg)).add
        ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul
          (hd2c.comp harg))
    have hR_int : IntegrableOn (fun p : ℝ × ℝ =>
        (Real.cos p.2 : ℂ) * d1C g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) +
        (Real.sin p.2 : ℂ) * d2C g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))) s
        (volume.prod volume) :=
      (hR_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hint_val : ∫ p in s, Complex.exp (Complex.I * (p.2 : ℂ)) *
        dbarConjC g (z + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) =
        -(2 * Real.pi : ℂ) * g z := by
      dsimp only [s]
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hD_int]
      simp_rw [← intervalIntegral.integral_of_le hpi, ← intervalIntegral.integral_of_le hR_pos.le]
      simp_rw [integral_polarC_wirtinger_eq_radial hg z]
      simp_rw [intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_of_le hpi]
      rw [← MeasureTheory.setIntegral_prod _ hR_int, mfr_setIntegral_prod_symm _ hR_int]
      simp_rw [← intervalIntegral.integral_of_le hR_pos.le, ← intervalIntegral.integral_of_le hpi]
      have hftc : ∀ θ : ℝ, ∫ r in (0 : ℝ)..R,
          ((Real.cos θ : ℂ) * d1C g (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
           (Real.sin θ : ℂ) * d2C g (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
          -g z := fun θ => by
        have hi : IntervalIntegrable (fun r : ℝ =>
            (Real.cos θ : ℂ) * d1C g (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
            (Real.sin θ : ℂ) * d2C g (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
            volume 0 R :=
          (hR_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ => hasDerivAt_polarC_r hg z r θ) hi, hZero θ]
        simp
      simp_rw [hftc, intervalIntegral.integral_const, Complex.real_smul]
      push_cast; ring
    rw [hdbar_eq, hint_val]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    calc Complex.I * (Complex.I / (2 * Real.pi : ℂ) * (-(2 * Real.pi : ℂ) * g z))
        = -(Complex.I * Complex.I) * ((2 * Real.pi : ℂ) / (2 * Real.pi : ℂ)) * g z := by ring
      _ = g z := by rw [Complex.I_mul_I, div_self h2pi]; ring

/-- **Cartesian Cauchy Kernel Formula Outside the Support (`‖z‖ > R₀`):**
For compactly supported continuous `g : ℂ → ℂ` vanishing outside `‖w‖ ≤ R₀` and ANY `z : ℂ` with
`R₀ < ‖z‖`,
`polarCauchyC g z = -(i / (2π)) * ∫ w : ℂ, g w / conj (z - w)`. -/
lemma polarCauchyC_eq_cartesian_outside {g : ℂ → ℂ} {R₀ : ℝ} (_hR₀ : 0 ≤ R₀)
    (_hg_cont : Continuous g) (_hg_supp : ∀ w : ℂ, R₀ < ‖w‖ → g w = 0)
    {z : ℂ} (_hz : R₀ < ‖z‖) :
    polarCauchyC g z = -(Complex.I / (2 * Real.pi : ℂ)) *
      ∫ w : ℂ, g w / starRingEnd ℂ (z - w) := by
  unfold polarCauchyC
  have hpol := Complex.integral_comp_polarCoord_symm
    (fun u : ℂ => g (z + u) / starRingEnd ℂ u)
  -- For `p ∈ polarCoord.target`, `p.1 • (g(z + r e^{iθ}) / (r e^{-iθ})) = e^{iθ} g(z + r e^{iθ})`.
  have hcongr : ∫ p in polarCoord.target,
        Complex.exp (Complex.I * (p.2 : ℂ)) * g (z + Complex.polarCoord.symm p) =
      ∫ p in polarCoord.target,
        p.1 • (g (z + Complex.polarCoord.symm p) / starRingEnd ℂ (Complex.polarCoord.symm p)) := by
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [polarCoord_target] at hp
    have hr_pos : 0 < p.1 := hp.1
    have hrC : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hconj : starRingEnd ℂ (Complex.polarCoord.symm p) =
        (p.1 : ℂ) * Complex.exp (-Complex.I * (p.2 : ℂ)) := by
      rw [polar_symm_eq_exp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [map_mul]
    have hinv : (Complex.exp (-Complex.I * (p.2 : ℂ)))⁻¹ = Complex.exp (Complex.I * (p.2 : ℂ)) := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [Complex.real_smul, hconj, div_eq_mul_inv, mul_inv, hinv]
    field_simp [hrC]
  rw [hcongr, hpol]
  -- Translate `u ↦ w = z + u` (`u = w - z = -(z - w)`):
  have hshift : ∫ u : ℂ, g (z + u) / starRingEnd ℂ u =
      -(∫ w : ℂ, g w / starRingEnd ℂ (z - w)) := by
    have htr := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun w : ℂ => g w / starRingEnd ℂ (w - z)) z
    have h1 : (fun u : ℂ => g (z + u) / starRingEnd ℂ u) =
        fun u : ℂ => g (z + u) / starRingEnd ℂ ((z + u) - z) := funext fun u => by simp
    have h2 : (fun w : ℂ => g w / starRingEnd ℂ (w - z)) =
        fun w : ℂ => -(g w / starRingEnd ℂ (z - w)) := funext fun w => by
      have hs : w - z = -(z - w) := by ring
      rw [hs, map_neg, div_neg]
    rw [h1, htr, h2, integral_neg]
  rw [hshift]; ring

/-- **Explicit `O(1 / ‖z‖²)` Far-Field Asymptotic of `polarCauchyC g`:**
For compactly supported continuous `g` vanishing outside `‖w‖ ≤ R₀` (`0 < R₀`) with `‖g w‖ ≤ M`,
for EVERY `z : ℂ` with `2 * R₀ ≤ ‖z‖`:
`‖polarCauchyC g z + (i / (2π * conj z)) * ∫ w, g w‖ ≤ (M * R₀ * (2 * R₀)^2) / (π * ‖z‖^2)`! -/
lemma polarCauchyC_farfield_bound {g : ℂ → ℂ} {R₀ M : ℝ} (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    (hg_cont : Continuous g) (hg_supp : ∀ w : ℂ, R₀ < ‖w‖ → g w = 0)
    (hg_bd : ∀ w : ℂ, ‖g w‖ ≤ M) {z : ℂ} (hz : 2 * R₀ ≤ ‖z‖) :
    ‖polarCauchyC g z + (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * ∫ w : ℂ, g w‖ ≤
      (M * R₀ * (volume (Metric.closedBall (0 : ℂ) R₀)).toReal) / (Real.pi * ‖z‖ ^ 2) := by
  have hz_gt : R₀ < ‖z‖ := by linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hcz_ne : starRingEnd ℂ z ≠ 0 := by simp [hz_ne]
  rw [polarCauchyC_eq_cartesian_outside hR₀.le hg_cont hg_supp hz_gt]
  have hball_eq : ∀ f : ℂ → ℂ, (∀ w, R₀ < ‖w‖ → f w = 0) →
      ∫ w : ℂ, f w = ∫ w in Metric.closedBall (0 : ℂ) R₀, f w := fun f hf => by
    rw [← integral_indicator measurableSet_closedBall]
    congr 1; funext w
    by_cases hw : w ∈ Metric.closedBall (0 : ℂ) R₀
    · rw [Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem hw]; apply hf
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have h1 : ∫ w : ℂ, g w / starRingEnd ℂ (z - w) =
      ∫ w in Metric.closedBall (0 : ℂ) R₀, g w / starRingEnd ℂ (z - w) :=
    hball_eq _ fun w hw => by rw [hg_supp w hw, zero_div]
  have h2 : ∫ w : ℂ, g w = ∫ w in Metric.closedBall (0 : ℂ) R₀, g w := hball_eq g hg_supp
  rw [h1, h2]
  have hfact : -(Complex.I / (2 * Real.pi : ℂ)) *
        (∫ w in Metric.closedBall (0 : ℂ) R₀, g w / starRingEnd ℂ (z - w)) +
      (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) *
        (∫ w in Metric.closedBall (0 : ℂ) R₀, g w) =
      -(Complex.I / (2 * Real.pi : ℂ)) *
        ((∫ w in Metric.closedBall (0 : ℂ) R₀, g w / starRingEnd ℂ (z - w)) -
         (∫ w in Metric.closedBall (0 : ℂ) R₀, g w / starRingEnd ℂ z)) := by
    rw [integral_div]; ring
  rw [hfact, norm_mul, norm_neg, norm_div, Complex.norm_I, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hint1 : IntegrableOn (fun w : ℂ => g w / starRingEnd ℂ (z - w))
      (Metric.closedBall (0 : ℂ) R₀) volume := by
    have hcont : ContinuousOn (fun w : ℂ => g w / starRingEnd ℂ (z - w))
        (Metric.closedBall (0 : ℂ) R₀) :=
      hg_cont.continuousOn.div
        (Complex.continuous_conj.comp (continuous_const.sub continuous_id)).continuousOn
        fun w hw => by
          have hw_le : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
          have hsub_pos : 0 < ‖z - w‖ := by
            have := norm_sub_norm_le z w; linarith
          exact (map_ne_zero (starRingEnd ℂ)).mpr (norm_ne_zero_iff.mp hsub_pos.ne')
    exact hcont.integrableOn_compact (isCompact_closedBall 0 R₀)
  have hint2 : IntegrableOn (fun w : ℂ => g w / starRingEnd ℂ z)
      (Metric.closedBall (0 : ℂ) R₀) volume :=
    (hg_cont.div_const _).continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)
  rw [← integral_sub hint1 hint2]
  have hpt : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀,
      ‖g w / starRingEnd ℂ (z - w) - g w / starRingEnd ℂ z‖ ≤ 2 * M * R₀ / ‖z‖ ^ 2 := fun w hw => by
    have hw_le : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hzw_lb : ‖z‖ / 2 ≤ ‖z - w‖ := by
      have := norm_sub_norm_le z w; linarith
    have hzw_pos : 0 < ‖z - w‖ := by linarith
    have hczw_ne : starRingEnd ℂ (z - w) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr (norm_ne_zero_iff.mp hzw_pos.ne')
    have halg : g w / starRingEnd ℂ (z - w) - g w / starRingEnd ℂ z =
        g w * starRingEnd ℂ w / (starRingEnd ℂ (z - w) * starRingEnd ℂ z) := by
      field_simp [hczw_ne, hcz_ne]
      rw [map_sub]; ring
    rw [halg, norm_div, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj]
    have hnum : ‖g w‖ * ‖w‖ ≤ M * R₀ := mul_le_mul (hg_bd w) hw_le (norm_nonneg w) hM
    have hden : ‖z‖ ^ 2 / 2 ≤ ‖z - w‖ * ‖z‖ := by
      have := mul_le_mul_of_nonneg_right hzw_lb hz_pos.le; linarith
    calc ‖g w‖ * ‖w‖ / (‖z - w‖ * ‖z‖)
        ≤ (M * R₀) / (‖z‖ ^ 2 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * M * R₀ / ‖z‖ ^ 2 := by field_simp [hz_pos.ne']
  have hnorm_int := norm_setIntegral_le_of_norm_le_const
    (measure_closedBall_lt_top (μ := volume)) hpt
  have hmul := mul_le_mul_of_nonneg_left hnorm_int
    (by positivity : 0 ≤ 1 / (2 * Real.pi))
  refine hmul.trans_eq ?_
  rw [Measure.real_def]
  field_simp [Real.pi_pos.ne', hz_pos.ne']

/-- **Sun's (1993) Exact 2D Miracle Identity (Zero Smallness Required!):**
For ANY compactly supported `C¹` function `g : ℂ → ℂ`, let `ψ := polarCauchyC g` (solving
`i (∂₁ - i ∂₂) ψ = g` everywhere on `ℂ`). Then:
`∫ z : ℂ, g z * Complex.exp (ψ z) = ∫ z : ℂ, g z`! -/
theorem sun_miracle_identity_2D {g : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hg : ContDiff ℝ 1 g) (hg_supp : ∀ w : ℂ, R₀ < ‖w‖ → g w = 0) :
    ∫ z : ℂ, g z * Complex.exp (polarCauchyC g z) = ∫ z : ℂ, g z := by
  obtain ⟨hψ_cd, hψ_pde⟩ := polarCauchyC_contDiff_and_pde hR₀.le hg hg_supp
  set ψ := polarCauchyC g
  set I0 : ℂ := ∫ w : ℂ, g w
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  set M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right M0 0
  have hg_bd : ∀ w : ℂ, ‖g w‖ ≤ M := fun w => by
    by_cases hw : w ∈ Metric.closedBall (0 : ℂ) R₀
    · exact (hM0 w hw).trans (le_max_left M0 0)
    · have hgt : R₀ < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      rw [hg_supp w hgt, norm_zero]; exact hM_nn
  -- Define `h(z) := exp (ψ z) - 1`; then `dbarConjC h z = -i * g z * exp (ψ z)` everywhere!
  let h : ℂ → ℂ := fun z => Complex.exp (ψ z) - 1
  have hh_cd : ContDiff ℝ 1 h := (Complex.contDiff_exp.comp hψ_cd).sub contDiff_const
  have hh_dbar : ∀ z : ℂ, dbarConjC h z = -Complex.I * (g z * Complex.exp (ψ z)) := fun z => by
    have hfd_h : HasFDerivAt h
        ((((1 : ℂ →L[ℂ] ℂ).smulRight (Complex.exp (ψ z))).restrictScalars ℝ).comp
          (fderiv ℝ ψ z)) z :=
      (((Complex.hasDerivAt_exp (ψ z)).hasFDerivAt.restrictScalars ℝ).comp z
        (hψ_cd.differentiable (by norm_num) z).hasFDerivAt).sub_const (1 : ℂ)
    have hd1 : d1C h z = Complex.exp (ψ z) * d1C ψ z := by
      unfold d1C; rw [hfd_h.fderiv]; simp [mul_comm]
    have hd2 : d2C h z = Complex.exp (ψ z) * d2C ψ z := by
      unfold d2C; rw [hfd_h.fderiv]; simp [mul_comm]
    have hpde := hψ_pde z
    unfold dbarConjC at hpde ⊢
    rw [hd1, hd2]
    linear_combination (-Complex.I * Complex.exp (ψ z)) * hpde +
      (Complex.exp (ψ z) * (d1C ψ z - Complex.I * d2C ψ z)) * Complex.I_mul_I
  -- For EVERY `R ≥ 2 * R₀`, evaluate `∫_{D_R} dbarConjC h = -i * ∫ g * exp ψ` via disk divergence!
  have hLHS_eq : ∀ R : ℝ, R₀ ≤ R →
      (R : ℂ) * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (θ : ℂ)) * h ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      -Complex.I * ∫ z : ℂ, g z * Complex.exp (ψ z) := fun R hR => by
    have hR_nn : 0 ≤ R := hR₀.le.trans hR
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← disk_wirtinger_divergenceC hh_cd hR_nn]
    let F : ℝ × ℝ → ℂ := fun p =>
      p.1 • (-Complex.I * (g (Complex.polarCoord.symm p) *
        Complex.exp (ψ (Complex.polarCoord.symm p))))
    have hF_eq : ∀ r θ : ℝ,
        (r : ℂ) * dbarConjC h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = F (r, θ) :=
      fun r θ => by
        dsimp only [F]; rw [← polar_symm_eq_exp, hh_dbar, Complex.real_smul]
    have hF_cont : Continuous F := by
      have hsymm : Continuous Complex.polarCoord.symm := by
        have h : Complex.polarCoord.symm = fun p : ℝ × ℝ =>
            (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) :=
          funext fun p => polar_symm_eq_exp p.1 p.2
        rw [h]
        exact (Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
      exact continuous_fst.smul (continuous_const.mul
        ((hg.continuous.comp hsymm).mul
          (Complex.continuous_exp.comp (hψ_cd.continuous.comp hsymm))))
    have hI_ioc : IntegrableOn F (Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi) (volume.prod volume) :=
      (hF_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    simp_rw [hF_eq, intervalIntegral.integral_of_le hR_nn, intervalIntegral.integral_of_le hpi]
    rw [← MeasureTheory.setIntegral_prod F hI_ioc]
    have hae_set : (Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume.prod volume]
        Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi :=
      MeasureTheory.Measure.set_prod_ae_eq
      (by rfl : (Set.Ioc 0 R : Set ℝ) =ᵐ[volume] Set.Ioc 0 R) Ioo_ae_eq_Ioc
    rw [← setIntegral_congr_set hae_set]
    have hsub : Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rw [polarCoord_target]; exact Set.prod_mono (fun _ hx => hx.1) Subset.rfl
    have hzero_diff : ∀ p ∈ polarCoord.target \ (Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi),
        F p = 0 := fun p ⟨hp_t, hp_not⟩ => by
      rw [polarCoord_target] at hp_t
      have hgt : R < p.1 := by
        by_contra hle; push Not at hle; exact hp_not ⟨⟨hp_t.1, hle⟩, hp_t.2⟩
      have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [polar_symm_eq_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hp_t.1, mul_comm Complex.I (p.2 : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hgt0 : R₀ < ‖Complex.polarCoord.symm p‖ := by linarith
      dsimp only [F]; rw [hg_supp _ hgt0, zero_mul, mul_zero, smul_zero]
    rw [← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      polarCoord.open_target.measurableSet.nullMeasurableSet hsub
      (Eventually.of_forall hzero_diff)]
    dsimp only [F]
    rw [← Measure.volume_eq_prod, Complex.integral_comp_polarCoord_symm
      (fun z : ℂ => -Complex.I * (g z * Complex.exp (ψ z))), integral_const_mul]
  -- Show the boundary integral converges to `-i * I0` as `R → ∞`!
  set C_ff : ℝ := (M * R₀ * (volume (Metric.closedBall (0 : ℂ) R₀)).toReal) / Real.pi
  have hCff_nn : 0 ≤ C_ff := by dsimp only [C_ff]; positivity
  set C_lin : ℝ := ‖I0‖ / (2 * Real.pi)
  have hClin_nn : 0 ≤ C_lin := by dsimp only [C_lin]; positivity
  have hbd_tail : ∀ R : ℝ, max (2 * R₀) (2 * (C_lin + C_ff + 1)) ≤ R →
      ‖(-Complex.I * ∫ z : ℂ, g z * Complex.exp (ψ z)) - (-Complex.I * I0)‖ ≤
        (2 * Real.pi * (C_ff + (C_lin + C_ff) ^ 2 * Real.exp 1)) / R := fun R hR => by
    have hR2 : 2 * R₀ ≤ R := le_trans (le_max_left _ _) hR
    have hRbig : 2 * (C_lin + C_ff + 1) ≤ R := le_trans (le_max_right _ _) hR
    have hR_pos : 0 < R := by linarith
    have hR_ge1 : 1 ≤ R := by linarith
    rw [← hLHS_eq R (by linarith)]
    -- Rewrite `-i * I0 = R * ∫_{-π}^π (-i / (2π R)) * I0 dθ`:
    have hI0_int : -Complex.I * I0 =
        (R : ℂ) * ∫ _θ in (-Real.pi)..Real.pi, (-(Complex.I / (2 * Real.pi * (R : ℂ))) * I0) := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
      push_cast; field_simp [h2pi, hRC]; ring
    rw [hI0_int, ← mul_sub]
    have hhi : IntervalIntegrable (fun θ : ℝ =>
        Complex.exp (-Complex.I * (θ : ℂ)) * h ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        volume (-Real.pi) Real.pi :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (hh_cd.continuous.comp (continuous_const.mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hhi intervalIntegrable_const, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR_pos]
    -- Pointwise bound on the integrand on `[-π, π]`: `≤ (C_ff + (C_lin + C_ff)^2 * exp 1) / R^2`!
    have hpt : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
        ‖Complex.exp (-Complex.I * (θ : ℂ)) * h ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          (-(Complex.I / (2 * Real.pi * (R : ℂ))) * I0)‖ ≤
          (C_ff + (C_lin + C_ff) ^ 2 * Real.exp 1) / R ^ 2 := fun θ _ => by
      set z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hz_norm : ‖z‖ = R := by
        dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hff := polarCauchyC_farfield_bound hR₀ hM_nn hg.continuous hg_supp hg_bd
        (by rw [hz_norm]; exact hR2)
      rw [hz_norm] at hff
      have hff' : ‖ψ z + (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0‖ ≤ C_ff / R ^ 2 := by
        dsimp only [ψ, I0, C_ff] at hff ⊢
        refine hff.trans_eq ?_; ring
      have hcz : starRingEnd ℂ z = (R : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
        dsimp only [z]; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp [map_mul]
      have hψ_le : ‖ψ z‖ ≤ (C_lin + C_ff) / R := by
        have htri := norm_sub_le (ψ z + (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0)
          ((Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0)
        rw [add_sub_cancel_right] at htri
        have h2norm : ‖(Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0‖ = C_lin / R := by
          rw [norm_mul, norm_div, Complex.norm_I, norm_mul, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_conj,
            hz_norm]
          dsimp only [C_lin]; field_simp [Real.pi_pos.ne', hR_pos.ne']
        have hCff_R : C_ff / R ^ 2 ≤ C_ff / R := by
          apply div_le_div_of_nonneg_left hCff_nn hR_pos
          nlinarith
        calc ‖ψ z‖ ≤ ‖ψ z + (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0‖ +
              ‖(Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0‖ := by
              have h := norm_add_le (ψ z + (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0)
                (-((Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0))
              rw [add_neg_cancel_right, norm_neg] at h; exact h
          _ ≤ C_ff / R ^ 2 + C_lin / R := by rw [h2norm]; linarith
          _ ≤ C_ff / R + C_lin / R := by linarith
          _ = (C_lin + C_ff) / R := by ring
      have hψ_le1 : ‖ψ z‖ ≤ 1 := by
        refine hψ_le.trans ?_
        rw [div_le_one hR_pos]; linarith
      -- Elementary Taylor bound `‖exp w - 1 - w‖ ≤ ‖w‖^2 * exp 1` for `‖w‖ ≤ 1`:
      have hexp_rem : ‖Complex.exp (ψ z) - 1 - ψ z‖ ≤ ‖ψ z‖ ^ 2 * Real.exp 1 :=
        (Complex.norm_exp_sub_one_sub_id_le hψ_le1).trans
          (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp zero_le_one))
      have he_norm : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hsplit : Complex.exp (-Complex.I * (θ : ℂ)) * h z -
            (-(Complex.I / (2 * Real.pi * (R : ℂ))) * I0) =
          Complex.exp (-Complex.I * (θ : ℂ)) * (Complex.exp (ψ z) - 1 - ψ z) +
          Complex.exp (-Complex.I * (θ : ℂ)) *
            (ψ z + (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0) := by
        have he_inv : Complex.exp (-Complex.I * (θ : ℂ)) *
            (Complex.exp (-Complex.I * (θ : ℂ)))⁻¹ = 1 :=
          mul_inv_cancel₀ (Complex.exp_ne_zero _)
        dsimp only [h]; rw [hcz]
        have h1 : Complex.exp (-Complex.I * (θ : ℂ)) *
            (Complex.I / (2 * Real.pi * ((R : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) * I0) =
            Complex.I / (2 * Real.pi * (R : ℂ)) * I0 := by
          have hne := Complex.exp_ne_zero (-Complex.I * (θ : ℂ))
          field_simp [hne]
        linear_combination -h1
      rw [hsplit]
      have htri := norm_add_le
        (Complex.exp (-Complex.I * (θ : ℂ)) * (Complex.exp (ψ z) - 1 - ψ z))
        (Complex.exp (-Complex.I * (θ : ℂ)) *
          (ψ z + (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0))
      rw [norm_mul, norm_mul, he_norm, one_mul, one_mul] at htri
      have hψ2 : ‖ψ z‖ ^ 2 ≤ ((C_lin + C_ff) / R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hψ_le 2
      have hrem_bd : ‖Complex.exp (ψ z) - 1 - ψ z‖ ≤ (C_lin + C_ff) ^ 2 * Real.exp 1 / R ^ 2 := by
        calc ‖Complex.exp (ψ z) - 1 - ψ z‖ ≤ ‖ψ z‖ ^ 2 * Real.exp 1 := hexp_rem
          _ ≤ ((C_lin + C_ff) / R) ^ 2 * Real.exp 1 :=
              mul_le_mul_of_nonneg_right hψ2 (Real.exp_pos 1).le
          _ = (C_lin + C_ff) ^ 2 * Real.exp 1 / R ^ 2 := by ring
      calc ‖Complex.exp (-Complex.I * (θ : ℂ)) * (Complex.exp (ψ z) - 1 - ψ z) +
              Complex.exp (-Complex.I * (θ : ℂ)) *
                (ψ z + (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0)‖
          ≤ ‖Complex.exp (ψ z) - 1 - ψ z‖ +
              ‖ψ z + (Complex.I / (2 * Real.pi * starRingEnd ℂ z)) * I0‖ := htri
        _ ≤ (C_lin + C_ff) ^ 2 * Real.exp 1 / R ^ 2 + C_ff / R ^ 2 := add_le_add hrem_bd hff'
        _ = (C_ff + (C_lin + C_ff) ^ 2 * Real.exp 1) / R ^ 2 := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hmul := mul_le_mul_of_nonneg_left hint_bd hR_pos.le
    refine hmul.trans_eq ?_
    have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos (by positivity)]
    rw [hlen]; field_simp [hR_pos.ne']
  -- Sending `R → ∞` forces `-i * ∫ g * exp ψ = -i * I0`, hence `∫ g * exp ψ = ∫ g`!
  have hzero : ‖(-Complex.I * ∫ z : ℂ, g z * Complex.exp (ψ z)) - (-Complex.I * I0)‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos; push Not at hpos
    set d := ‖(-Complex.I * ∫ z : ℂ, g z * Complex.exp (ψ z)) - (-Complex.I * I0)‖
    set K := 2 * Real.pi * (C_ff + (C_lin + C_ff) ^ 2 * Real.exp 1)
    set R := max (max (2 * R₀) (2 * (C_lin + C_ff + 1))) (2 * K / d + 1)
    have hR_pos : 0 < R := by
      have : 0 < 2 * R₀ := by positivity
      exact lt_of_lt_of_le this (le_trans (le_max_left _ _) (le_max_left _ _))
    have hle := hbd_tail R (le_max_left _ _)
    have hK_lt : K / R < d := by
      rw [div_lt_iff₀ hR_pos]
      have hge : 2 * K / d + 1 ≤ R := le_max_right _ _
      have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
      have hmul := mul_le_mul_of_nonneg_right hge hpos.le
      have hsimp : (2 * K / d + 1) * d = 2 * K + d := by field_simp [hpos.ne']
      linarith
    linarith
  have heq : -Complex.I * ∫ z : ℂ, g z * Complex.exp (ψ z) = -Complex.I * I0 :=
    sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) heq

end SunMiracle2DCore

/-! ## Section 2: 3D Polar Cauchy Transform, Sun's (1993) 3D Miracle Identity & Curl Recovery -/

section SunMiracle3D

/-- 3D polar-coordinate Cauchy transform along an orthonormal pair `(b₁, b₂)` in `ℝ³`:
`polarCauchy3D b₁ b₂ f x = polarCauchyC (fun z => f (x + z.re • b₁ + z.im • b₂)) 0`
(equivalently, evaluated at the slice coordinate `z = ⟪x, b₁⟫ + i ⟪x, b₂⟫` on the plane
`x_⊥ + ℝ b₁ + ℝ b₂`). -/
noncomputable def polarCauchy3D (b₁ b₂ : R3) (f : R3 → ℂ) (x : R3) : ℂ :=
  (Complex.I / (2 * Real.pi : ℂ)) *
    ∫ p in polarCoord.target,
      Complex.exp (Complex.I * (p.2 : ℂ)) *
        f (x + (p.1 * Real.cos p.2) • b₁ + (p.1 * Real.sin p.2) • b₂)

/-- Slice map embedding `ℂ × ℝ → R3` via an orthonormal frame `(b₁, b₂, b₃)`:
`(z, t) ↦ z.re • b₁ + z.im • b₂ + t • b₃`. -/
noncomputable def frameMap3D (b₁ b₂ b₃ : R3) (p : ℂ × ℝ) : R3 :=
  p.1.re • b₁ + p.1.im • b₂ + p.2 • b₃

/-- On each 2D slice `t : ℝ`, `polarCauchy3D b₁ b₂ f (frameMap3D b₁ b₂ b₃ (z, t))` equals the 2D
`polarCauchyC` of the slice function `z ↦ f (frameMap3D b₁ b₂ b₃ (z, t))`! -/
lemma polarCauchy3D_slice_eq (b₁ b₂ b₃ : R3) (f : R3 → ℂ) (z : ℂ) (t : ℝ) :
    polarCauchy3D b₁ b₂ f (frameMap3D b₁ b₂ b₃ (z, t)) =
      polarCauchyC (fun w : ℂ => f (frameMap3D b₁ b₂ b₃ (w, t))) z := by
  unfold polarCauchy3D polarCauchyC
  congr 1
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ => ?_
  congr 2
  have hre : (z + Complex.polarCoord.symm p).re = z.re + p.1 * Real.cos p.2 := by
    rw [Complex.add_re, Complex.polarCoord_symm_apply, Complex.mul_re]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have him : (z + Complex.polarCoord.symm p).im = z.im + p.1 * Real.sin p.2 := by
    rw [Complex.add_im, Complex.polarCoord_symm_apply, Complex.mul_im]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  unfold frameMap3D
  rw [hre, him, add_smul, add_smul]
  abel

/-- For any orthonormal basis `B : OrthonormalBasis (Fin 3) ℝ R3`, the map
`p : ℂ × ℝ ↦ frameMap3D (B 0) (B 1) (B 2) p` is measure-preserving between
`volume.prod volume` on `ℂ × ℝ` and `volume` on `R3`! -/
lemma measurePreserving_frameMap3D (B : OrthonormalBasis (Fin 3) ℝ R3) :
    MeasurePreserving (frameMap3D (B 0) (B 1) (B 2)) (volume.prod volume) volume := by
  -- Factor `frameMap3D (B 0) (B 1) (B 2)` as `B.repr.symm ∘ toLp ∘ (ℂ × ℝ ≃ᵐ (Fin 3 → ℝ))`:
  let e1 : ℂ × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
    Complex.measurableEquivRealProd.prodCongr (MeasurableEquiv.refl ℝ)
  have hmp1 : MeasurePreserving e1 (volume.prod volume) ((volume.prod volume).prod volume) :=
    Complex.volume_preserving_equiv_real_prod.prod (MeasurePreserving.id volume)
  have hmp2a : MeasurePreserving (Prod.swap : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ))
      ((volume.prod volume).prod volume) (volume : Measure (ℝ × ℝ × ℝ)) := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume.prod volume : Measure (ℝ × ℝ)))
        (ν := (volume : Measure ℝ)))
  let e2b : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm
  have hmp2b : MeasurePreserving e2b (volume : Measure (ℝ × ℝ × ℝ))
      (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)
  let e2c : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have hmp2c : MeasurePreserving e2c (volume : Measure (ℝ × (Fin 2 → ℝ)))
      (volume : Measure (Fin 3 → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
  have hmp3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure R3) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hmp4 : MeasurePreserving B.repr.symm volume volume := B.measurePreserving_repr_symm
  have hcomp : B.repr.symm ∘ MeasurableEquiv.toLp 2 (Fin 3 → ℝ) ∘ e2c ∘ e2b ∘ Prod.swap ∘ e1 =
      frameMap3D (B 0) (B 1) (B 2) := by
    funext ⟨z, t⟩
    apply B.repr.injective
    have hv : MeasurableEquiv.toLp 2 (Fin 3 → ℝ) (e2c (e2b (Prod.swap (e1 (z, t))))) =
        WithLp.toLp 2 ![z.re, z.im, t] := by
      ext i; fin_cases i <;> rfl
    simp only [Function.comp_apply, hv, LinearIsometryEquiv.apply_symm_apply]
    ext i
    simp only [frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
    fin_cases i <;> simp
  rw [← hcomp]
  exact hmp4.comp (hmp3.comp (hmp2c.comp (hmp2b.comp (hmp2a.comp hmp1))))

/-- **Sun's (1993) Exact 3D Miracle Identity (Zero Smallness Required!):**
For ANY compactly supported `C¹` function `f : R3 → ℂ` vanishing outside `boxSetND e3 L`, ANY
frequency `ξ : R3`, and ANY orthonormal frame `(b₁, b₂, b₃)` with `⟪ξ, b₁⟫ = 0` and `⟪ξ, b₂⟫ = 0`:
`∫ x in boxSetND e3 L, e^{-i ⟪ξ, x⟫} * f x * exp (polarCauchy3D b₁ b₂ f x) =`
`  ∫ x in boxSetND e3 L, e^{-i ⟪ξ, x⟫} * f x`! -/
theorem sun_miracle_identity_3D {L : ℝ} (hL : 0 < L)
    {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) (hf_supp : ∀ x : R3, x ∉ boxSetND e3 L → f x = 0)
    (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3)
    (hξ1 : ⟪ξ, B 0⟫ = 0) (hξ2 : ⟪ξ, B 1⟫ = 0) :
    ∫ x in boxSetND e3 L,
      Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * f x *
        Complex.exp (polarCauchy3D (B 0) (B 1) f x) =
    ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * f x := by
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  -- Extend both box integrals to all of `R3` (since `f` vanishes outside `boxSetND e3 L`!):
  have hbox_to_R3 : ∀ F : R3 → ℂ, (∀ x, x ∉ boxSetND e3 L → F x = 0) →
      ∫ x in boxSetND e3 L, F x = ∫ x : R3, F x := fun F hF => by
    rw [← integral_indicator hX]
    congr 1; funext x
    by_cases hx : x ∈ boxSetND e3 L
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hF x hx]
  rw [hbox_to_R3 _ fun x hx => by rw [hf_supp x hx, mul_zero, zero_mul],
    hbox_to_R3 _ fun x hx => by rw [hf_supp x hx, mul_zero]]
  -- Change coordinates to `(z, t) ∈ ℂ × ℝ` via `frameMap3D (B 0) (B 1) (B 2)`!
  have hmp := measurePreserving_frameMap3D B
  have hemb : MeasurableEmbedding (frameMap3D (B 0) (B 1) (B 2)) := by
    let e : ℂ × ℝ ≃ᵐ R3 :=
      (Complex.measurableEquivRealProd.prodCongr (MeasurableEquiv.refl ℝ)).trans
        ((Homeomorph.toMeasurableEquiv
          { toFun := fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]
            invFun := fun v : Fin 3 → ℝ => ((v 0, v 1), v 2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun v => by ext i; fin_cases i <;> rfl
            continuous_toFun := continuous_pi fun i => by fin_cases i <;> fun_prop
            continuous_invFun := by fun_prop }).trans
          ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).trans B.repr.symm.toMeasurableEquiv))
    have heq : (e : ℂ × ℝ → R3) = frameMap3D (B 0) (B 1) (B 2) := by
      funext ⟨z, t⟩; apply B.repr.injective; ext i
      change (B.repr (B.repr.symm (WithLp.toLp 2 ![z.re, z.im, t]))) i =
        (B.repr (frameMap3D (B 0) (B 1) (B 2) (z, t))) i
      rw [LinearIsometryEquiv.apply_symm_apply]
      simp only [frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self,
        PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
      fin_cases i <;> simp
    rw [← heq]; exact e.measurableEmbedding
  rw [← hmp.integral_comp hemb, ← hmp.integral_comp hemb]
  -- Radius bound: `‖x‖ ≤ √3 * L / 2` for `x ∈ boxSetND e3 L`!
  set R₀ : ℝ := Real.sqrt 3 * (L / 2) + 1
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hsupp_slice : ∀ (t : ℝ) (w : ℂ), R₀ < ‖w‖ → f (frameMap3D (B 0) (B 1) (B 2) (w, t)) = 0 := by
    intro t w hw
    apply hf_supp
    intro hmem
    have hnorm := norm_le_sqrt3_half_L_of_mem hL hmem
    have hwnorm : ‖w‖ ≤ ‖frameMap3D (B 0) (B 1) (B 2) (w, t)‖ := by
      have hsq : ‖frameMap3D (B 0) (B 1) (B 2) (w, t)‖ ^ 2 = w.re ^ 2 + w.im ^ 2 + t ^ 2 := by
        rw [← B.repr.norm_map, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self,
          PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
          Real.norm_eq_abs, sq_abs]
        simp
      have hwsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [norm_nonneg w, norm_nonneg (frameMap3D (B 0) (B 1) (B 2) (w, t)), sq_nonneg t]
    dsimp only [R₀] at hw; linarith
  have hsupp_t : ∀ (t : ℝ) (w : ℂ), R₀ < |t| → f (frameMap3D (B 0) (B 1) (B 2) (w, t)) = 0 := by
    intro t w ht
    apply hf_supp
    intro hmem
    have hnorm := norm_le_sqrt3_half_L_of_mem hL hmem
    have htnorm : |t| ≤ ‖frameMap3D (B 0) (B 1) (B 2) (w, t)‖ := by
      have hsq : ‖frameMap3D (B 0) (B 1) (B 2) (w, t)‖ ^ 2 = w.re ^ 2 + w.im ^ 2 + t ^ 2 := by
        rw [← B.repr.norm_map, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self,
          PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
          Real.norm_eq_abs, sq_abs]
        simp
      nlinarith [abs_nonneg t, sq_abs t, norm_nonneg (frameMap3D (B 0) (B 1) (B 2) (w, t)),
        sq_nonneg w.re, sq_nonneg w.im]
    dsimp only [R₀] at ht; linarith
  -- Orthogonality: `⟪-ξ, frameMap3D (B 0) (B 1) (B 2) (z, t)⟫ = -t * ⟪ξ, B 2⟫` (no `z`!).
  have hphase : ∀ (z : ℂ) (t : ℝ),
      ⟪-ξ, frameMap3D (B 0) (B 1) (B 2) (z, t)⟫ = -(t * ⟪ξ, B 2⟫) := fun z t => by
    unfold frameMap3D
    rw [inner_neg_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hξ1, hξ2]
    ring
  -- Continuity & integrability on `ℂ × ℝ` (supported in `closedBall 0 R₀ × Icc (-R₀) R₀`).
  have hfm_cont : Continuous (frameMap3D (B 0) (B 1) (B 2)) :=
    (((Complex.continuous_re.comp continuous_fst).smul continuous_const).add
      ((Complex.continuous_im.comp continuous_fst).smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hψ_cont : Continuous
      (fun p : ℂ × ℝ => polarCauchy3D (B 0) (B 1) f (frameMap3D (B 0) (B 1) (B 2) p)) := by
    -- On `B_R(0)`, `polarCauchy3D` equals a compact-domain integral over `[0, 2 R + R₀] × [-π, π]`!
    rw [continuous_iff_continuousAt]
    intro p₀
    set R : ℝ := ‖p₀.1‖ + R₀ + 2
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    let s : Set (ℝ × ℝ) := Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi
    have hloc_eq : ∀ p ∈ Metric.ball p₀ 1,
        polarCauchy3D (B 0) (B 1) f (frameMap3D (B 0) (B 1) (B 2) p) =
          (Complex.I / (2 * Real.pi : ℂ)) *
            ∫ q in s, Complex.exp (Complex.I * (q.2 : ℂ)) *
              f (frameMap3D (B 0) (B 1) (B 2)
                (p.1 + (q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ)), p.2)) := fun p hp => by
      rw [polarCauchy3D_slice_eq]
      have hp1 : ‖p.1‖ ≤ ‖p₀.1‖ + 1 := by
        have h1 : ‖p - p₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
        have h2 : ‖p.1 - p₀.1‖ ≤ ‖p - p₀‖ := le_max_left _ _
        have h3 := norm_add_le (p.1 - p₀.1) p₀.1
        rw [sub_add_cancel] at h3; linarith
      have hsc : Continuous (fun w : ℂ => f (frameMap3D (B 0) (B 1) (B 2) (w, p.2))) :=
        hf.continuous.comp (hfm_cont.comp (continuous_id.prodMk continuous_const))
      have hR_ge : ‖p.1‖ + R₀ ≤ R := by linarith [show R = ‖p₀.1‖ + R₀ + 2 from rfl]
      rw [polarCauchyC_eq_polarCauchyCR (R := R) hR₀_pos.le hsc (hsupp_slice p.2) hR_ge]
      unfold polarCauchyCR; congr 1
      have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      let K : ℝ × ℝ → ℂ := fun q => Complex.exp (Complex.I * (q.2 : ℂ)) *
        f (frameMap3D (B 0) (B 1) (B 2)
          (p.1 + (q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ)), p.2))
      have hK_c : Continuous K :=
        (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
          (hsc.comp (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))))
      have hKi : IntegrableOn K s (volume.prod volume) :=
        (hK_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      simp_rw [intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_of_le hpi]
      rw [Measure.volume_eq_prod]
      exact (MeasureTheory.setIntegral_prod K hKi).symm
    have hK2_c : Continuous (fun pq : (ℂ × ℝ) × (ℝ × ℝ) =>
        Complex.exp (Complex.I * (pq.2.2 : ℂ)) *
          f (frameMap3D (B 0) (B 1) (B 2)
            (pq.1.1 + (pq.2.1 : ℂ) * Complex.exp (Complex.I * (pq.2.2 : ℂ)), pq.1.2))) := by
      have hpq1 : Continuous (fun pq : (ℂ × ℝ) × (ℝ × ℝ) => pq.1) := continuous_fst
      have hpq2 : Continuous (fun pq : (ℂ × ℝ) × (ℝ × ℝ) => pq.2) := continuous_snd
      have he : Continuous (fun pq : (ℂ × ℝ) × (ℝ × ℝ) =>
          Complex.exp (Complex.I * (pq.2.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.comp hpq2)))
      have h1 : Continuous (fun pq : (ℂ × ℝ) × (ℝ × ℝ) =>
          pq.1.1 + (pq.2.1 : ℂ) * Complex.exp (Complex.I * (pq.2.2 : ℂ))) :=
        (continuous_fst.comp hpq1).add
          ((Complex.continuous_ofReal.comp (continuous_fst.comp hpq2)).mul he)
      exact he.mul (hf.continuous.comp (hfm_cont.comp (h1.prodMk (continuous_snd.comp hpq1))))
    have hcpt : IsCompact (Metric.closedBall p₀ 1 ×ˢ (Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi)) :=
      (isCompact_closedBall p₀ 1).prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hK2_c.continuousOn
    have : IsFiniteMeasure ((volume.prod volume).restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hca : ContinuousAt (fun p : ℂ × ℝ => (Complex.I / (2 * Real.pi : ℂ)) *
        ∫ q in s, Complex.exp (Complex.I * (q.2 : ℂ)) *
          f (frameMap3D (B 0) (B 1) (B 2)
            (p.1 + (q.1 : ℂ) * Complex.exp (Complex.I * (q.2 : ℂ)), p.2))) p₀ :=
      continuousAt_const.mul (continuousAt_of_dominated
        (Eventually.of_forall fun p =>
          (hK2_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.closedBall_mem_nhds p₀ zero_lt_one) fun p hp =>
          ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq =>
            hM (p, q) ⟨hp, Set.Ioc_subset_Icc_self hq.1, Set.Ioc_subset_Icc_self hq.2⟩)
        (integrable_const M)
        (Eventually.of_forall fun q =>
          (hK2_c.comp (continuous_id.prodMk continuous_const)).continuousAt))
    exact hca.congr (Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      fun p hp => (hloc_eq p hp).symm)
  let K_cpt : Set (ℂ × ℝ) := Metric.closedBall (0 : ℂ) R₀ ×ˢ Set.Icc (-R₀) R₀
  have hK_cpt : IsCompact K_cpt := (isCompact_closedBall 0 R₀).prod isCompact_Icc
  have hInt_of_cont : ∀ (F : ℂ × ℝ → ℂ), Continuous F →
      (∀ p : ℂ × ℝ, p ∉ K_cpt → F p = 0) → Integrable F (volume.prod volume) := fun F hFc hFs => by
    have hind : F = K_cpt.indicator F := funext fun p => by
      by_cases hp : p ∈ K_cpt
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem hp, hFs p hp]
    rw [hind]
    exact (hFc.continuousOn.integrableOn_compact hK_cpt).integrable_indicator
      hK_cpt.isClosed.measurableSet
  have hnotK : ∀ p : ℂ × ℝ, p ∉ K_cpt → f (frameMap3D (B 0) (B 1) (B 2) p) = 0 := fun p hp => by
    by_cases hw : R₀ < ‖p.1‖
    · exact hsupp_slice p.2 p.1 hw
    · push Not at hw
      have ht : R₀ < |p.2| := by
        by_contra hle; push Not at hle
        exact hp ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw, abs_le.mp hle⟩
      exact hsupp_t p.2 p.1 ht
  have hI1 : Integrable (fun p : ℂ × ℝ =>
      Complex.exp (Complex.I * (⟪-ξ, frameMap3D (B 0) (B 1) (B 2) p⟫ : ℂ)) *
        f (frameMap3D (B 0) (B 1) (B 2) p) *
        Complex.exp (polarCauchy3D (B 0) (B 1) f (frameMap3D (B 0) (B 1) (B 2) p)))
      (volume.prod volume) :=
    hInt_of_cont _
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner hfm_cont)))).mul (hf.continuous.comp hfm_cont)).mul
        (Complex.continuous_exp.comp hψ_cont))
      fun p hp => by rw [hnotK p hp, mul_zero, zero_mul]
  have hI2 : Integrable (fun p : ℂ × ℝ =>
      Complex.exp (Complex.I * (⟪-ξ, frameMap3D (B 0) (B 1) (B 2) p⟫ : ℂ)) *
        f (frameMap3D (B 0) (B 1) (B 2) p)) (volume.prod volume) :=
    hInt_of_cont _
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner hfm_cont)))).mul (hf.continuous.comp hfm_cont))
      fun p hp => by rw [hnotK p hp, mul_zero]
  -- Fubini (`integral_prod_symm`) puts `t` outside and `z` inside, then `sun_miracle_identity_2D`.
  rw [MeasureTheory.integral_prod_symm _ hI1, MeasureTheory.integral_prod_symm _ hI2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hslice_cd : ContDiff ℝ 1 (fun z : ℂ => f (frameMap3D (B 0) (B 1) (B 2) (z, t))) := by
    have hmap_cd : ContDiff ℝ 1 (fun z : ℂ => frameMap3D (B 0) (B 1) (B 2) (z, t)) :=
      (((Complex.reCLM.contDiff).smul (contDiff_const : ContDiff ℝ 1 fun _ : ℂ => B 0)).add
        ((Complex.imCLM.contDiff).smul (contDiff_const : ContDiff ℝ 1 fun _ : ℂ => B 1))).add
          (contDiff_const : ContDiff ℝ 1 fun _ : ℂ => t • B 2)
    exact hf.comp hmap_cd
  have h2d := sun_miracle_identity_2D hR₀_pos hslice_cd (hsupp_slice t)
  simp_rw [hphase, polarCauchy3D_slice_eq, mul_assoc, integral_const_mul, h2d]

end SunMiracle3D

/-! ## Section 2b: Full Curl Recovery From Sun's Nonlinear Integral Identity -/

section CurlRecoveryFromSun

/-- **Algebraic Curl-Fourier Recovery From Sun's Nonlinear Integral Identity:**
If `A : R3 → EuclideanSpace ℝ (Fin 3)` is `C¹` and vanishes outside `boxSetND e3 L` (hence on
`∂Q_L`), and for EVERY `ξ : R3` and EVERY orthonormal basis `B : OrthonormalBasis (Fin 3) ℝ R3`
with `⟪ξ, B 0⟫ = 0` and `⟪ξ, B 1⟫ = 0`, the nonlinear Sun integral vanishes:
`∫_{Q_L} e^{-i ⟪ξ, x⟫} (μ · A(x)) exp(polarCauchy3D (B 0) (B 1) (μ · A) x) dx = 0`
(where `μ · A(x) := ⟪A x, B 0⟫ - i ⟪A x, B 1⟫`), then `curl3D A x = 0` on `closedBox3 L`!

Notice the parity trick: flipping `(B 0, B 1, B 2) ↦ (B 0, -B 1, -B 2)` keeps `B` orthonormal and
orthogonal to `ξ`, flips `μ · A = ⟪A, B 0⟫ - i ⟪A, B 1⟫` to `⟪A, B 0⟫ + i ⟪A, B 1⟫`, and adding
the two linear Sun identities isolates `∫_{Q_L} e^{-i ⟪ξ, x⟫} ⟪A x, B 0⟫ dx = 0` for EVERY unit
vector `B 0 ⊥ ξ`! Then `i ξ × Â(ξ) = (curl3D A)^(ξ) = 0` for all `ξ`, whence `curl3D A = 0`! -/
theorem curl3D_eq_zero_of_sun_integral_zero {L : ℝ} (hL : 0 < L)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_supp : ∀ x : R3, x ∉ boxSetND e3 L → A x = 0)
    (hsun : ∀ (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3),
      ⟪ξ, B 0⟫ = 0 → ⟪ξ, B 1⟫ = 0 →
      let μA : R3 → ℂ := fun x => (⟪A x, B 0⟫ : ℂ) - Complex.I * (⟪A x, B 1⟫ : ℂ)
      ∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μA x *
          Complex.exp (polarCauchy3D (B 0) (B 1) μA x) = 0) :
    ∀ x ∈ closedBox3 L, curl3D A x = 0 := by
  have hA_bdry : ∀ j : Fin 3, VanishesBoxBdryR L (fun x => A x j) := fun j k y hy => by
    -- Every face point `boxPoint b3 k (±L/2) y` lies outside the open/half-open `boxSetND e3 L`?
    -- Wait: `+L/2` IS in `boxSetND e3 L = Ioc (-L/2) (L/2)`, so `hA_supp` gives `-L/2` directly,
    -- and by continuity from the exterior `(L/2 + 1/n)` gives `+L/2` too!
    have hcont_j : Continuous (fun x => A x j) := (hA_c1 j).continuous
    have hlim_zero : ∀ p : R3, (∀ ε > 0, ∃ q : R3, ‖q - p‖ < ε ∧ q ∉ boxSetND e3 L) →
        A p j = 0 := fun p hex => by
      have hseq : ∀ n : ℕ, ∃ q : R3, ‖q - p‖ < 1 / ((n : ℝ) + 1) ∧ q ∉ boxSetND e3 L :=
        fun n => hex (1 / ((n : ℝ) + 1)) (by positivity)
      choose q hq_dist hq_out using hseq
      have hqt : Tendsto q atTop (𝓝 p) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_eq_norm]
        refine (hq_dist n).trans_le ?_
        have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
      have hft : Tendsto (fun n => A (q n) j) atTop (𝓝 (A p j)) :=
        (hcont_j.tendsto p).comp hqt
      have hfz : (fun n => A (q n) j) = fun _ => 0 := funext fun n => by
        rw [hA_supp (q n) (hq_out n)]; rfl
      rw [hfz] at hft
      exact tendsto_nhds_unique hft tendsto_const_nhds
    constructor
    · apply hlim_zero
      intro ε hε
      refine ⟨boxPoint b3 k (L / 2 + ε / 2) y, ?_, ?_⟩
      · have hdiff : boxPoint b3 k (L / 2 + ε / 2) y - boxPoint b3 k (L / 2) y =
            (ε / 2) • b3 k := by
          apply b3.repr.injective; ext m
          simp only [map_sub, map_smul, b3.repr_apply_apply, OrthonormalBasis.repr_self,
            PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
          by_cases hm : m = k
          · subst hm
            rw [boxPoint_inner_same, boxPoint_inner_same]
            simp
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hm
            rw [boxPoint_inner_succAbove, boxPoint_inner_succAbove]
            simp [Fin.succAbove_ne k i]
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), b3.orthonormal.1 k,
          mul_one]; linarith
      · intro hmem
        have hle := (hmem k).2
        have hi : ⟪e3 k, boxPoint b3 k (L / 2 + ε / 2) y⟫ = L / 2 + ε / 2 :=
          boxPoint_inner_same b3 k (L / 2 + ε / 2) y
        linarith
    · apply hlim_zero
      intro ε hε
      refine ⟨boxPoint b3 k (-L / 2) y, by simpa using hε, fun hmem => ?_⟩
      have hlt := (hmem k).1
      have hi : ⟪e3 k, boxPoint b3 k (-L / 2) y⟫ = -L / 2 :=
        boxPoint_inner_same b3 k (-L / 2) y
      linarith
  -- Step 1: For EVERY `ξ : R3` and EVERY orthonormal basis `B` with `⟪ξ, B 0⟫ = ⟪ξ, B 1⟫ = 0`,
  -- `boxFourier3D L (fun x => ⟪A x, B 0⟫) ξ = 0`!
  have horth_fourier_zero : ∀ (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3),
      ⟪ξ, B 0⟫ = 0 → ⟪ξ, B 1⟫ = 0 →
      boxFourier3D L (fun x => ⟪A x, B 0⟫) ξ = 0 := fun ξ B hξ0 hξ1 => by
    have hdot_cd : ∀ v : R3, ContDiff ℝ 1 (fun x : R3 => ⟪A x, v⟫) := fun v => by
      have heq : (fun x : R3 => ⟪A x, v⟫) =
          fun x => A x 0 * v 0 + A x 1 * v 1 + A x 2 * v 2 := funext fun x => by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]; ring
      rw [heq]
      exact (((hA_c1 0).mul contDiff_const).add ((hA_c1 1).mul contDiff_const)).add
        ((hA_c1 2).mul contDiff_const)
    have hlin : ∀ (B' : OrthonormalBasis (Fin 3) ℝ R3), ⟪ξ, B' 0⟫ = 0 → ⟪ξ, B' 1⟫ = 0 →
        boxFourier3D L (fun x => ⟪A x, B' 0⟫) ξ -
          Complex.I * boxFourier3D L (fun x => ⟪A x, B' 1⟫) ξ = 0 := fun B' h0' h1' => by
      let μA : R3 → ℂ := fun x => (⟪A x, B' 0⟫ : ℂ) - Complex.I * (⟪A x, B' 1⟫ : ℂ)
      have hμ_cd : ContDiff ℝ 1 μA :=
        (Complex.ofRealCLM.contDiff.comp (hdot_cd (B' 0))).sub
          (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hdot_cd (B' 1))))
      have hμ_supp : ∀ x, x ∉ boxSetND e3 L → μA x = 0 := fun x hx => by
        dsimp only [μA]; rw [hA_supp x hx]; simp
      have hmir := sun_miracle_identity_3D hL hμ_cd hμ_supp ξ B' h0' h1'
      have h0 := hsun ξ B' h0' h1'
      have hlin_int : ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μA x = 0 :=
        hmir.symm.trans h0
      have hi0 : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B' 0⟫ : ℂ))
          (boxSetND e3 L) volume :=
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp
            (hdot_cd (B' 0)).continuous)).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      have hi1 : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B' 1⟫ : ℂ))
          (boxSetND e3 L) volume :=
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp
            (hdot_cd (B' 1)).continuous)).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      have hsplit : (fun x : R3 => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μA x) =
          fun x => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B' 0⟫ : ℂ) -
            Complex.I * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B' 1⟫ : ℂ)) :=
        funext fun x => by dsimp only [μA]; ring
      unfold boxFourier3D
      rw [← integral_const_mul, ← integral_sub hi0 (hi1.const_mul Complex.I), ← hsplit]
      exact hlin_int
    -- Flip basis `B_flip = (B 0, -B 1, -B 2)` to cancel the `-i * boxFourier3D (⟪A, B 1⟫)` term!
    let signFn : Fin 3 → ℝ := fun i => if i = 0 then 1 else -1
    have hBf_on : Orthonormal ℝ (fun i : Fin 3 => signFn i • B i) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
      by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [signFn]
      · simp [hij]
    let B_flip : OrthonormalBasis (Fin 3) ℝ R3 :=
      OrthonormalBasis.mk hBf_on
        (by
          have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
          exact (hBf_on.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge)
    have hBf0 : B_flip 0 = B 0 := by simp [B_flip, signFn]
    have hBf1 : B_flip 1 = -(B 1) := by simp [B_flip, signFn]
    have hplus := hlin B hξ0 hξ1
    have hminus := hlin B_flip (by rw [hBf0]; exact hξ0)
      (by rw [hBf1, inner_neg_right, hξ1, neg_zero])
    have hflip_bf : boxFourier3D L (fun x => ⟪A x, B_flip 1⟫) ξ =
        -boxFourier3D L (fun x => ⟪A x, B 1⟫) ξ := by
      unfold boxFourier3D
      rw [← integral_neg]
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
      dsimp only; rw [hBf1, inner_neg_right, Complex.ofReal_neg]; ring
    rw [hBf0, hflip_bf] at hminus
    have h2 : (2 : ℂ) * boxFourier3D L (fun x => ⟪A x, B 0⟫) ξ = 0 := by
      linear_combination hplus + hminus
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Step 2: Any unit `e₀ ⊥ ξ` extends to an orthonormal basis `B` with `B 0 = e₀, ⟪ξ, B 1⟫ = 0`.
  -- Therefore `boxFourier3D L (fun x => ⟪A x, v⟫) ξ = 0` for EVERY `v ⊥ ξ`, hence
  -- `boxFourier3D L (curl3D A · k) (-ξ) = 0` for EVERY `ξ : R3` and `k : Fin 3`!
  have hcurl_bf_zero : ∀ (k : Fin 3) (ξ : R3),
      boxFourier3D L (fun x => curl3D A x k) (-ξ) = 0 := fun k ξ => by
    let v : R3 := match k with
      | 0 => WithLp.toLp 2 ![0, -ξ 2, ξ 1]
      | 1 => WithLp.toLp 2 ![ξ 2, 0, -ξ 0]
      | 2 => WithLp.toLp 2 ![-ξ 1, ξ 0, 0]
    have hv_orth : ⟪ξ, v⟫ = 0 := by
      fin_cases k
      · dsimp only [v]; rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]; ring
      · dsimp only [v]; rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]; ring
      · dsimp only [v]; rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]; ring
    -- First show `boxFourier3D L (fun x => ⟪A x, v⟫) (-ξ) = 0`:
    have hv_bf_zero : boxFourier3D L (fun x => ⟪A x, v⟫) (-ξ) = 0 := by
      by_cases hv0 : v = 0
      · unfold boxFourier3D; simp [hv0]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let b0 : R3 := ‖v‖⁻¹ • v
        have hb0_norm : ‖b0‖ = 1 := by
          dsimp only [b0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
            inv_mul_cancel₀ hv_pos.ne']
        have hb0_orth : ⟪-ξ, b0⟫ = 0 := by
          dsimp only [b0]; rw [inner_neg_left, inner_smul_right, hv_orth, mul_zero, neg_zero]
        -- Build `b2 := ‖ξ‖⁻¹ • ξ` (or any unit `⊥ b0` if `ξ = 0`, here `v ≠ 0` implies `ξ ≠ 0`!),
        -- and `b1 := b2 × b0` (explicit 3D cross product, orthonormal to `b0` and `b2`!):
        have hξ_ne : ξ ≠ 0 := by
          intro hξ0; apply hv0; subst hξ0
          fin_cases k <;> (ext j; fin_cases j <;> simp [v])
        have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
        let b2 : R3 := ‖ξ‖⁻¹ • ξ
        have hb2_norm : ‖b2‖ = 1 := by
          dsimp only [b2]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos),
            inv_mul_cancel₀ hξ_pos.ne']
        have hb02 : ⟪b0, b2⟫ = 0 := by
          dsimp only [b0, b2]; rw [inner_smul_left, inner_smul_right, real_inner_comm, hv_orth]
          ring
        let b1 : R3 := WithLp.toLp 2 ![
          b2 1 * b0 2 - b2 2 * b0 1,
          b2 2 * b0 0 - b2 0 * b0 2,
          b2 0 * b0 1 - b2 1 * b0 0]
        have hb0_sq : b0 0 ^ 2 + b0 1 ^ 2 + b0 2 ^ 2 = 1 := by
          have h := congrArg (· ^ 2) hb0_norm
          rw [EuclideanSpace.norm_sq_eq] at h
          simpa [Fin.sum_univ_three, Real.norm_eq_abs] using h
        have hb2_sq : b2 0 ^ 2 + b2 1 ^ 2 + b2 2 ^ 2 = 1 := by
          have h := congrArg (· ^ 2) hb2_norm
          rw [EuclideanSpace.norm_sq_eq] at h
          simpa [Fin.sum_univ_three, Real.norm_eq_abs] using h
        have hb02_dot : b0 0 * b2 0 + b0 1 * b2 1 + b0 2 * b2 2 = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct] at hb02
          simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hb02
        have hb1_norm : ‖b1‖ = 1 := by
          have hsq : ‖b1‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [b1, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            nlinarith [hb0_sq, hb2_sq, hb02_dot,
              sq_nonneg (b0 0 * b2 0 + b0 1 * b2 1 + b0 2 * b2 2)]
          nlinarith [norm_nonneg b1]
        have hb01 : ⟪b0, b1⟫ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [b1, dotProduct, Fin.sum_univ_three]; ring
        have hb12 : ⟪b1, b2⟫ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [b1, dotProduct, Fin.sum_univ_three]; ring
        have hB_on : Orthonormal ℝ (![b0, b1, b2] : Fin 3 → R3) := by
          rw [orthonormal_iff_ite]
          intro i j
          match i, j with
          | 0, 0 =>
            change ⟪b0, b0⟫ = 1
            rw [real_inner_self_eq_norm_sq, hb0_norm, one_pow]
          | 0, 1 => exact hb01
          | 0, 2 => exact hb02
          | 1, 0 => change ⟪b1, b0⟫ = 0; rw [real_inner_comm]; exact hb01
          | 1, 1 =>
            change ⟪b1, b1⟫ = 1
            rw [real_inner_self_eq_norm_sq, hb1_norm, one_pow]
          | 1, 2 => exact hb12
          | 2, 0 => change ⟪b2, b0⟫ = 0; rw [real_inner_comm]; exact hb02
          | 2, 1 => change ⟪b2, b1⟫ = 0; rw [real_inner_comm]; exact hb12
          | 2, 2 =>
            change ⟪b2, b2⟫ = 1
            rw [real_inner_self_eq_norm_sq, hb2_norm, one_pow]
        let B : OrthonormalBasis (Fin 3) ℝ R3 :=
          OrthonormalBasis.mk hB_on
            (by
              have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
              exact (hB_on.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge)
        have hB0 : B 0 = b0 := by rw [OrthonormalBasis.coe_mk]; rfl
        have hB1 : B 1 = b1 := by rw [OrthonormalBasis.coe_mk]; rfl
        have hB1_orth : ⟪-ξ, B 1⟫ = 0 := by
          have hξ_eq : ξ = ‖ξ‖ • b2 := by
            dsimp only [b2]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
          rw [hB1, hξ_eq, inner_neg_left, inner_smul_left, real_inner_comm, hb12]; simp
        have hbf0 := horth_fourier_zero (-ξ) B (by rw [hB0]; exact hb0_orth) hB1_orth
        have hscale : boxFourier3D L (fun x => ⟪A x, v⟫) (-ξ) =
            (‖v‖ : ℂ) * boxFourier3D L (fun x => ⟪A x, B 0⟫) (-ξ) := by
          unfold boxFourier3D; rw [← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
          have hv_eq : v = ‖v‖ • B 0 := by
            rw [hB0]; dsimp only [b0]
            rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
          dsimp only
          conv_lhs => rw [hv_eq, inner_smul_right]
          push_cast; ring
        rw [hscale, hbf0, mul_zero]
    -- Now use `boxFourier3D L (curl3D A · k) (-ξ) = (-I) * boxFourier3D L (⟪A, v⟫) (-ξ)`!
    have hlin_bf : ∀ (a b : ℝ) (f g : R3 → ℝ), Continuous f → Continuous g →
        boxFourier3D L (fun x => a * f x + b * g x) (-ξ) =
          (a : ℂ) * boxFourier3D L f (-ξ) + (b : ℂ) * boxFourier3D L g (-ξ) :=
        fun a b f g hf hg => by
      unfold boxFourier3D
      have hif : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (f x : ℂ))
          (boxSetND e3 L) volume :=
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp hf)).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      have hig : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (g x : ℂ))
          (boxSetND e3 L) volume :=
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp hg)).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      have heq : (fun x : R3 =>
          Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * ((a * f x + b * g x : ℝ) : ℂ)) =
          fun x => (a : ℂ) * (Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (f x : ℂ)) +
            (b : ℂ) * (Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (g x : ℂ)) :=
        funext fun x => by push_cast; ring
      rw [heq, integral_add (hif.const_mul _) (hig.const_mul _), integral_const_mul,
        integral_const_mul]
    have hsub_bf : ∀ (f g : R3 → ℝ), Continuous f → Continuous g →
        boxFourier3D L (fun x => f x - g x) (-ξ) =
          boxFourier3D L f (-ξ) - boxFourier3D L g (-ξ) := fun f g hf hg => by
      have h := hlin_bf 1 (-1) f g hf hg
      have heq : (fun x => (1 : ℝ) * f x + (-1 : ℝ) * g x) = fun x => f x - g x :=
        funext fun x => by ring
      rw [heq] at h; push_cast at h; linear_combination h
    have hcurl_eq : boxFourier3D L (fun x => curl3D A x k) (-ξ) =
        (-Complex.I) * boxFourier3D L (fun x => ⟪A x, v⟫) (-ξ) := by
      fin_cases k
      · change boxFourier3D L (fun x => dirDerivR b3 1 (fun y => A y 2) x -
            dirDerivR b3 2 (fun y => A y 1) x) (-ξ) = _
        rw [hsub_bf _ _ (continuous_dirDerivR b3 1 (hA_c1 2)) (continuous_dirDerivR b3 2 (hA_c1 1)),
          boxFourier3D_dirDerivR_eq hL (hA_c1 2) (hA_bdry 2) 1 ξ,
          boxFourier3D_dirDerivR_eq hL (hA_c1 1) (hA_bdry 1) 2 ξ]
        have hdot : (fun x => ⟪A x, v⟫) = fun x => (-ξ 2) * A x 1 + (ξ 1) * A x 2 :=
          funext fun x => by
            dsimp only [v]; rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, Fin.sum_univ_three]
        rw [hdot, hlin_bf _ _ _ _ (hA_c1 1).continuous (hA_c1 2).continuous]; push_cast; ring
      · change boxFourier3D L (fun x => dirDerivR b3 2 (fun y => A y 0) x -
            dirDerivR b3 0 (fun y => A y 2) x) (-ξ) = _
        rw [hsub_bf _ _ (continuous_dirDerivR b3 2 (hA_c1 0)) (continuous_dirDerivR b3 0 (hA_c1 2)),
          boxFourier3D_dirDerivR_eq hL (hA_c1 0) (hA_bdry 0) 2 ξ,
          boxFourier3D_dirDerivR_eq hL (hA_c1 2) (hA_bdry 2) 0 ξ]
        have hdot : (fun x => ⟪A x, v⟫) = fun x => (ξ 2) * A x 0 + (-ξ 0) * A x 2 :=
          funext fun x => by
            dsimp only [v]; rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, Fin.sum_univ_three]
        rw [hdot, hlin_bf _ _ _ _ (hA_c1 0).continuous (hA_c1 2).continuous]; push_cast; ring
      · change boxFourier3D L (fun x => dirDerivR b3 0 (fun y => A y 1) x -
            dirDerivR b3 1 (fun y => A y 0) x) (-ξ) = _
        rw [hsub_bf _ _ (continuous_dirDerivR b3 0 (hA_c1 1)) (continuous_dirDerivR b3 1 (hA_c1 0)),
          boxFourier3D_dirDerivR_eq hL (hA_c1 1) (hA_bdry 1) 0 ξ,
          boxFourier3D_dirDerivR_eq hL (hA_c1 0) (hA_bdry 0) 1 ξ]
        have hdot : (fun x => ⟪A x, v⟫) = fun x => (-ξ 1) * A x 0 + (ξ 0) * A x 1 :=
          funext fun x => by
            dsimp only [v]; rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, Fin.sum_univ_three]
        rw [hdot, hlin_bf _ _ _ _ (hA_c1 0).continuous (hA_c1 1).continuous]; push_cast; ring
    rw [hcurl_eq, hv_bf_zero, mul_zero]
  -- Step 3: Apply `eq_zero_on_closedBox3_of_boxFourier_eq_zero` to each component!
  intro x hx
  ext k
  have hc_cont : Continuous (fun y => curl3D A y k) := by
    fin_cases k
    · exact (continuous_dirDerivR b3 1 (hA_c1 2)).sub (continuous_dirDerivR b3 2 (hA_c1 1))
    · exact (continuous_dirDerivR b3 2 (hA_c1 0)).sub (continuous_dirDerivR b3 0 (hA_c1 2))
    · exact (continuous_dirDerivR b3 0 (hA_c1 1)).sub (continuous_dirDerivR b3 1 (hA_c1 0))
  exact eq_zero_on_closedBox3_of_boxFourier_eq_zero hL hc_cont (hcurl_bf_zero k) x hx

end CurlRecoveryFromSun

/-!
## Section 5A: 3D Polar Cauchy Transform — Global `C²` Regularity, Derivatives, Bounds, & PDE
-/

section PolarCauchy3DRegularity

/-- Fixed-radius 3D polar Cauchy integral along the 2D plane spanned by `(b₁, b₂)`. -/
noncomputable def polarCauchy3DR (b₁ b₂ : R3) (R : ℝ) (f : R3 → ℂ) (x : R3) : ℂ :=
  (Complex.I / (2 * Real.pi)) *
    ∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (θ : ℂ)) *
        f (x + (r * Real.cos θ) • b₁ + (r * Real.sin θ) • b₂)

/-- Every point of `closedBox3 L` satisfies `‖x‖ ≤ √3 * L / 2`. -/
lemma norm_le_of_mem_closedBox3 {L : ℝ} (hL : 0 < L) {x : R3} (hx : x ∈ closedBox3 L) :
    ‖x‖ ≤ Real.sqrt 3 * L / 2 := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * L / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin 3, ‖x j‖ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
      have hj := mfr_mem_closedBox3_coord hx j
      rw [Real.norm_eq_abs, sq_abs]
      have habs : |x j| ≤ L / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
      nlinarith [abs_nonneg (x j)]
    have hsum : ∑ j : Fin 3, ‖x j‖ ^ 2 ≤ ∑ _j : Fin 3, (L / 2) ^ 2 :=
      Finset.sum_le_sum fun j _ => hcoord j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hrhs : (Real.sqrt 3 * L / 2) ^ 2 = (3 : ℝ) * (L / 2) ^ 2 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [show (Real.sqrt 3 * L / 2) ^ 2 = (Real.sqrt 3) ^ 2 * (L / 2) ^ 2 by ring]
    linarith
  have h3pos : 0 ≤ Real.sqrt 3 * L / 2 := by positivity
  nlinarith [norm_nonneg x]

/-- If `f` vanishes outside `boxSetND e3 L`, then `f y = 0` whenever `‖y‖ > √3 * L / 2`. -/
lemma eq_zero_of_norm_gt_box {L : ℝ} (hL : 0 < L) {f : R3 → ℂ}
    (hf_supp : ∀ x, x ∉ boxSetND e3 L → f x = 0) {y : R3} (hy : Real.sqrt 3 * L / 2 < ‖y‖) :
    f y = 0 := by
  apply hf_supp
  intro hmem
  have hcl : y ∈ closedBox3 L := boxSetND_subset_closedBox3 L hmem
  linarith [norm_le_of_mem_closedBox3 hL hcl]

/-- On any ball `Metric.ball x₀ 1`, `polarCauchy3D (B 0) (B 1) f` coincides with the fixed-radius
integral `polarCauchy3DR (B 0) (B 1) R f` for `R ≥ ‖x₀‖ + 1 + √3 * L / 2`. -/
lemma polarCauchy3D_eq_polarCauchy3DR {L R : ℝ} (hL : 0 < L)
    (B : OrthonormalBasis (Fin 3) ℝ R3) {f : R3 → ℂ} (hf_cont : Continuous f)
    (hf_supp : ∀ x, x ∉ boxSetND e3 L → f x = 0)
    {x : R3} (hR : ‖x‖ + Real.sqrt 3 * L / 2 < R) :
    polarCauchy3D (B 0) (B 1) f x = polarCauchy3DR (B 0) (B 1) R f x := by
  set R₀ : ℝ := Real.sqrt 3 * L / 2
  have hR₀_pos : 0 < R₀ := by positivity
  set z : ℂ := ⟨⟪x, B 0⟫, ⟪x, B 1⟫⟩
  set t : ℝ := ⟪x, B 2⟫
  have hx_eq : x = frameMap3D (B 0) (B 1) (B 2) (z, t) := by
    unfold frameMap3D
    have hrep := (B.sum_repr' x).symm
    rw [Fin.sum_univ_three] at hrep
    simpa [z, t, real_inner_comm, add_assoc] using hrep
  have hz_le : ‖z‖ ≤ ‖x‖ := by
    have hsq : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hpy : ‖x‖ ^ 2 = ∑ j : Fin 3, ⟪x, B j⟫ ^ 2 := by
        have h := B.repr.norm_map x
        rw [← h, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [B.repr_apply_apply, real_inner_comm]
      rw [hpy, Fin.sum_univ_three]
      dsimp only [z]
      nlinarith [sq_nonneg ⟪x, B 2⟫]
    nlinarith [norm_nonneg z, norm_nonneg x]
  set g : ℂ → ℂ := fun w => f (frameMap3D (B 0) (B 1) (B 2) (w, t))
  have hg_cont : Continuous g := by
    have hfm : Continuous (fun w : ℂ => frameMap3D (B 0) (B 1) (B 2) (w, t)) := by
      unfold frameMap3D
      exact ((Complex.continuous_re.smul (continuous_const : Continuous fun _ : ℂ => B 0)).add
        (Complex.continuous_im.smul (continuous_const : Continuous fun _ : ℂ => B 1))).add
          (continuous_const : Continuous fun _ : ℂ => t • B 2)
    exact hf_cont.comp hfm
  have hg_supp : ∀ w : ℂ, R₀ < ‖w‖ → g w = 0 := fun w hw => by
    apply eq_zero_of_norm_gt_box hL hf_supp
    have hnorm : ‖frameMap3D (B 0) (B 1) (B 2) (w, t)‖ ^ 2 = ‖w‖ ^ 2 + t ^ 2 := by
      have h1 : ‖frameMap3D (B 0) (B 1) (B 2) (w, t)‖ =
          ‖B.repr (frameMap3D (B 0) (B 1) (B 2) (w, t))‖ := (B.repr.norm_map _).symm
      rw [h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : B.repr (frameMap3D (B 0) (B 1) (B 2) (w, t)) 0 = w.re := by
        simp only [frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self, PiLp.add_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]; simp
      have h1' : B.repr (frameMap3D (B 0) (B 1) (B 2) (w, t)) 1 = w.im := by
        simp only [frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self, PiLp.add_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]; simp
      have h2' : B.repr (frameMap3D (B 0) (B 1) (B 2) (w, t)) 2 = t := by
        simp only [frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self, PiLp.add_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]; simp
      rw [h0, h1', h2', Complex.sq_norm, Complex.normSq_apply]
      simp [Real.norm_eq_abs]; ring
    have hw_sq : R₀ ^ 2 < ‖frameMap3D (B 0) (B 1) (B 2) (w, t)‖ ^ 2 := by
      nlinarith [hnorm, sq_nonneg t, norm_nonneg w]
    dsimp only [R₀] at hw_sq ⊢
    have hnn : 0 ≤ Real.sqrt 3 * L / 2 := by positivity
    nlinarith [norm_nonneg (frameMap3D (B 0) (B 1) (B 2) (w, t))]
  have hslice := polarCauchy3D_slice_eq (B 0) (B 1) (B 2) f z t
  rw [← hx_eq] at hslice
  have hR_le : ‖z‖ + R₀ ≤ R := by linarith
  rw [hslice, polarCauchyC_eq_polarCauchyCR hR₀_pos.le hg_cont hg_supp hR_le]
  unfold polarCauchyCR polarCauchy3DR
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  dsimp only [g]
  congr 1
  rw [hx_eq]
  unfold frameMap3D
  have hre : (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = z.re + r * Real.cos θ := by
    rw [Complex.add_re, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.mul_re]
  have him : (z + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = z.im + r * Real.sin θ := by
    rw [Complex.add_im, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.mul_im]
  rw [hre, him, add_smul, add_smul]
  abel

/-- Explicit `L^∞` bound on `closedBox3 L` for `polarCauchy3D`:
`‖polarCauchy3D (B 0) (B 1) f x‖ ≤ 2 * L * M` whenever `‖f‖ ≤ M` on `closedBox3 L` and `f` is
supported in `boxSetND e3 L`! -/
lemma norm_polarCauchy3D_le {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (B : OrthonormalBasis (Fin 3) ℝ R3) {f : R3 → ℂ} (hf_cont : Continuous f)
    (hf_supp : ∀ x, x ∉ boxSetND e3 L → f x = 0)
    (hf_bd : ∀ x ∈ closedBox3 L, ‖f x‖ ≤ M)
    {x : R3} (hx : x ∈ closedBox3 L) :
    ‖polarCauchy3D (B 0) (B 1) f x‖ ≤ 2 * L * M := by
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hR_gt : ‖x‖ + Real.sqrt 3 * L / 2 < 2 * L := by
    have hx_le := norm_le_of_mem_closedBox3 hL hx
    nlinarith
  rw [polarCauchy3D_eq_polarCauchy3DR hL B hf_cont hf_supp hR_gt]
  unfold polarCauchy3DR
  rw [norm_mul]
  have hconst : ‖Complex.I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hconst]
  have hf_all : ∀ y : R3, ‖f y‖ ≤ M := fun y => by
    by_cases hy : y ∈ boxSetND e3 L
    · exact hf_bd y (boxSetND_subset_closedBox3 L hy)
    · rw [hf_supp y hy, norm_zero]; exact hM
  have hinner : ∀ r ∈ Set.uIoc (0 : ℝ) (2 * L),
      ‖∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (θ : ℂ)) *
          f (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1)‖ ≤ 2 * Real.pi * M := by
    intro r _
    have hpt : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
        ‖Complex.exp (Complex.I * (θ : ℂ)) *
          f (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1)‖ ≤ M := fun θ _ => by
      rw [norm_mul, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hf_all _
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hlen] at hbd; linarith
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const hinner
  have hlenR : |2 * L - 0| = 2 * L := by rw [sub_zero, abs_of_pos (by positivity)]
  rw [hlenR] at houter
  calc (1 / (2 * Real.pi)) *
        ‖∫ r in (0 : ℝ)..(2 * L), ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (θ : ℂ)) *
            f (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1)‖
      ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * M * (2 * L)) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = 2 * L * M := by field_simp [Real.pi_pos.ne']

/-- Linearity of `polarCauchy3D` under subtraction of compactly supported continuous functions. -/
lemma polarCauchy3D_sub {L : ℝ} (hL : 0 < L) (B : OrthonormalBasis (Fin 3) ℝ R3)
    {f₁ f₂ : R3 → ℂ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hs₁ : ∀ x, x ∉ boxSetND e3 L → f₁ x = 0) (hs₂ : ∀ x, x ∉ boxSetND e3 L → f₂ x = 0)
    (x : R3) :
    polarCauchy3D (B 0) (B 1) (fun y => f₁ y - f₂ y) x =
      polarCauchy3D (B 0) (B 1) f₁ x - polarCauchy3D (B 0) (B 1) f₂ x := by
  set R : ℝ := ‖x‖ + Real.sqrt 3 * L / 2 + 1
  have hR : ‖x‖ + Real.sqrt 3 * L / 2 < R := by dsimp only [R]; linarith
  have hs_sub : ∀ y, y ∉ boxSetND e3 L → f₁ y - f₂ y = 0 := fun y hy => by
    rw [hs₁ y hy, hs₂ y hy, sub_self]
  have hsub_c : Continuous (fun y => f₁ y - f₂ y) := hf₁.sub hf₂
  rw [polarCauchy3D_eq_polarCauchy3DR hL B hsub_c hs_sub hR,
    polarCauchy3D_eq_polarCauchy3DR hL B hf₁ hs₁ hR,
    polarCauchy3D_eq_polarCauchy3DR hL B hf₂ hs₂ hR]
  unfold polarCauchy3DR
  rw [← mul_sub]
  congr 1
  have hcont_fn : ∀ (g : R3 → ℂ), Continuous g →
      Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.2 : ℂ)) *
        g (x + (p.1 * Real.cos p.2) • B 0 + (p.1 * Real.sin p.2) • B 1)) := fun g hg => by
    have h1 : Continuous (fun p : ℝ × ℝ =>
        x + (p.1 * Real.cos p.2) • B 0 + (p.1 * Real.sin p.2) • B 1) :=
      (continuous_const.add
        ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).smul continuous_const)).add
        ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).smul continuous_const)
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul (hg.comp h1)
  have hinner_eq : ∀ r : ℝ,
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (θ : ℂ)) *
        (f₁ (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1) -
          f₂ (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1))) =
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (θ : ℂ)) *
        f₁ (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1)) -
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (θ : ℂ)) *
        f₂ (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1)) := fun r => by
    have hrew : (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)) *
        (f₁ (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1) -
          f₂ (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1))) =
        fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)) *
          f₁ (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1) -
          Complex.exp (Complex.I * (θ : ℂ)) *
          f₂ (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1) :=
      funext fun θ => mul_sub _ _ _
    rw [hrew]
    exact intervalIntegral.integral_sub
      (((hcont_fn f₁ hf₁).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (((hcont_fn f₂ hf₂).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hinner_eq]
  have hint_r : ∀ (g : R3 → ℂ), Continuous g →
      IntervalIntegrable (fun r : ℝ => ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (θ : ℂ)) *
          g (x + (r * Real.cos θ) • B 0 + (r * Real.sin θ) • B 1)) volume 0 R := fun g hg =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hcont_fn g hg) (-Real.pi) Real.pi).intervalIntegrable 0 R
  exact intervalIntegral.integral_sub (hint_r f₁ hf₁) (hint_r f₂ hf₂)

/-- Negation of `polarCauchy3D`: `polarCauchy3D (B 0) (B 1) (-f) = -polarCauchy3D (B 0) (B 1) f`. -/
lemma polarCauchy3D_neg (b₁ b₂ : R3) (f : R3 → ℂ) (x : R3) :
    polarCauchy3D b₁ b₂ (fun y => -f y) x = -polarCauchy3D b₁ b₂ f x := by
  unfold polarCauchy3D
  simp_rw [mul_neg, MeasureTheory.integral_neg, mul_neg]

private lemma polarCauchy3D_pde_of_contDiff1 {L : ℝ} (hL : 0 < L)
    (B : OrthonormalBasis (Fin 3) ℝ R3) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hf_supp : ∀ x, x ∉ boxSetND e3 L → f x = 0)
    (hcd1 : ContDiff ℝ 1 (polarCauchy3D (B 0) (B 1) f)) :
    ∀ x : R3, Complex.I * (dirDeriv B 0 (polarCauchy3D (B 0) (B 1) f) x -
      Complex.I * dirDeriv B 1 (polarCauchy3D (B 0) (B 1) f) x) = f x := by
  intro x
  set ψ : R3 → ℂ := polarCauchy3D (B 0) (B 1) f
  set R₀ : ℝ := Real.sqrt 3 * L / 2
  set z : ℂ := ⟨⟪x, B 0⟫, ⟪x, B 1⟫⟩
  set t : ℝ := ⟪x, B 2⟫
  have hx_eq : x = frameMap3D (B 0) (B 1) (B 2) (z, t) := by
    unfold frameMap3D
    have hrep := (B.sum_repr' x).symm
    rw [Fin.sum_univ_three] at hrep
    simpa [z, t, add_assoc, real_inner_comm] using hrep
  let fm : ℂ → R3 := fun w => frameMap3D (B 0) (B 1) (B 2) (w, t)
  have hfm_cd : ContDiff ℝ ⊤ fm := by
    unfold fm frameMap3D
    exact ((Complex.reCLM.contDiff.smul contDiff_const).add
      (Complex.imCLM.contDiff.smul contDiff_const)).add
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℂ => t • B 2))
  have hfm_fderiv : ∀ (w u : ℂ), fderiv ℝ fm w u = u.re • B 0 + u.im • B 1 := fun w u => by
    have h1 : HasFDerivAt fm ((Complex.reCLM.smulRight (B 0)) +
        (Complex.imCLM.smulRight (B 1))) w := by
      unfold fm frameMap3D
      have ha : HasFDerivAt (fun y : ℂ => y.re • B 0) (Complex.reCLM.smulRight (B 0)) w :=
        Complex.reCLM.hasFDerivAt.smul_const (B 0)
      have hb : HasFDerivAt (fun y : ℂ => y.im • B 1) (Complex.imCLM.smulRight (B 1)) w :=
        Complex.imCLM.hasFDerivAt.smul_const (B 1)
      simpa using (ha.add hb).add_const (t • B 2)
    rw [h1.fderiv]; simp
  set g : ℂ → ℂ := fun w => f (fm w)
  have hg_cd : ContDiff ℝ 1 g := hf.comp (hfm_cd.of_le (by simp))
  have hg_supp : ∀ w : ℂ, R₀ < ‖w‖ → g w = 0 := fun w hw => by
    apply eq_zero_of_norm_gt_box hL hf_supp
    have hnorm : ‖fm w‖ ^ 2 = ‖w‖ ^ 2 + t ^ 2 := by
      have h1 : ‖fm w‖ = ‖B.repr (fm w)‖ := (B.repr.norm_map _).symm
      rw [h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : B.repr (fm w) 0 = w.re := by
        simp only [fm, frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self, PiLp.add_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]; simp
      have h1' : B.repr (fm w) 1 = w.im := by
        simp only [fm, frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self, PiLp.add_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]; simp
      have h2' : B.repr (fm w) 2 = t := by
        simp only [fm, frameMap3D, map_add, map_smul, OrthonormalBasis.repr_self, PiLp.add_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]; simp
      rw [h0, h1', h2', Complex.sq_norm, Complex.normSq_apply]
      simp [Real.norm_eq_abs]; ring
    have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
    have hw_sq : R₀ ^ 2 < ‖fm w‖ ^ 2 := by nlinarith [hnorm, sq_nonneg t, norm_nonneg w, hR₀_pos]
    dsimp only [R₀] at hw_sq hR₀_pos ⊢
    nlinarith [norm_nonneg (fm w), hR₀_pos]
  have hpde2D := (polarCauchyC_contDiff_and_pde (by positivity : 0 ≤ R₀) hg_cd hg_supp).2 z
  have hcomp_eq : polarCauchyC g = ψ ∘ fm := funext fun w =>
    (polarCauchy3D_slice_eq (B 0) (B 1) (B 2) f w t).symm
  have hd1 : d1C (polarCauchyC g) z = dirDeriv B 0 ψ x := by
    unfold d1C dirDeriv
    rw [hcomp_eq]
    have hfd := (hcd1.differentiable (by norm_num) (fm z)).hasFDerivAt.comp z
      ((hfm_cd.differentiable (by simp) z).hasFDerivAt)
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, hfm_fderiv z 1]
    simp [hx_eq, fm]
  have hd2 : d2C (polarCauchyC g) z = dirDeriv B 1 ψ x := by
    unfold d2C dirDeriv
    rw [hcomp_eq]
    have hfd := (hcd1.differentiable (by norm_num) (fm z)).hasFDerivAt.comp z
      ((hfm_cd.differentiable (by simp) z).hasFDerivAt)
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, hfm_fderiv z Complex.I]
    simp [hx_eq, fm]
  have hbar : dbarConjC (polarCauchyC g) z = dirDeriv B 0 ψ x - Complex.I * dirDeriv B 1 ψ x := by
    unfold dbarConjC; rw [hd1, hd2]
  rw [← hbar, hpde2D]; dsimp only [g, fm]; rw [← hx_eq]

/-- **Differentiation Under the Integral Sign & `C¹` Regularity for `polarCauchy3D`:**
For any `C¹` function `f : R3 → ℂ` supported in `boxSetND e3 L`:
1. `ContDiff ℝ 1 (polarCauchy3D (B 0) (B 1) f)`,
2. For EVERY direction `v : R3` and `x : R3`,
   `fderiv ℝ (polarCauchy3D (B 0) (B 1) f) x v =`
   `polarCauchy3D (B 0) (B 1) (fun y => fderiv ℝ f y v) x`,
3. Pointwise exact 3D transport PDE:
   `I * (dirDeriv B 0 ψ x - I * dirDeriv B 1 ψ x) = f x` for ALL `x : R3`! -/
theorem polarCauchy3D_contDiff1_fderiv_and_pde {L : ℝ} (hL : 0 < L)
    (B : OrthonormalBasis (Fin 3) ℝ R3) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hf_supp : ∀ x, x ∉ boxSetND e3 L → f x = 0) :
    let ψ := polarCauchy3D (B 0) (B 1) f
    ContDiff ℝ 1 ψ ∧
    (∀ (v x : R3), fderiv ℝ ψ x v = polarCauchy3D (B 0) (B 1) (fun y => fderiv ℝ f y v) x) ∧
    (∀ x : R3, Complex.I * (dirDeriv B 0 ψ x - Complex.I * dirDeriv B 1 ψ x) = f x) := by
  intro ψ
  have hfd_supp : ∀ (v x : R3), x ∉ boxSetND e3 L → fderiv ℝ f x v = 0 := fun v x hx => by
    -- Actually `fderiv ℝ f x` vanishes on the open set `{y | ‖y‖ > √3 L / 2}`, and at `x ∉ box`
    -- we prove `f = 0` on `boxSetNDᶜ`; wait: on boundary of box `f` may have zero deriv by cont!
    -- Wait: let's prove `fderiv ℝ f y = 0` for `‖y‖ > √3 L / 2` directly where it's OPEN!
    by_contra hne
    -- Wait: a `C¹` function supported in `boxSetND e3 L` has `f = 0` on `closedBox3ᶜ` (OPEN!),
    -- and every point of `∂(closedBox3 L)` is a limit of points in `closedBox3ᶜ`!
    -- Even better: `∀ x ∉ boxSetND e3 L`, `x` is a limit of points in `closedBox3ᶜ`!
    have hlim : ∃ seq : ℕ → R3, Tendsto seq atTop (𝓝 x) ∧ ∀ n, seq n ∉ closedBox3 L := by
      by_cases hcl : x ∈ closedBox3 L
      · -- `x ∈ closedBox3 L \ boxSetND e3 L`, so some coordinate has `x j = -L/2`!
        have hex_j : ∃ j : Fin 3, x j = -L / 2 := by
          by_contra hall; push Not at hall; apply hx
          intro j
          have hmem := mfr_mem_closedBox3_coord hcl j
          have hne_j := hall j
          have hcoord : ⟪e3 j, x⟫ = x j := by simp [e3, EuclideanSpace.inner_single_left]
          rw [hcoord]
          exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne_j), hmem.2⟩
        obtain ⟨j, hj⟩ := hex_j
        refine ⟨fun n => x - (1 / ((n : ℝ) + 1)) • e3 j, ?_, fun n hmem => ?_⟩
        · have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e3 j) atTop (𝓝 (0 : R3)) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 j)
          simpa using tendsto_const_nhds.sub h0
        · have hlt := (mfr_mem_closedBox3_coord hmem j).1
          have hval : (x - (1 / ((n : ℝ) + 1)) • e3 j) j = -L / 2 - 1 / ((n : ℝ) + 1) := by
            simp [hj, e3, EuclideanSpace.basisFun_apply]
          rw [hval] at hlt
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      · exact ⟨fun _ => x, tendsto_const_nhds, fun _ => hcl⟩
    obtain ⟨seq, hseq_lim, hseq_out⟩ := hlim
    have hzero_out : ∀ y, y ∉ closedBox3 L → fderiv ℝ f y = 0 := fun y hy => by
      have hopen : IsOpen (closedBox3 L)ᶜ := (isCompact_closedBox3 L).isClosed.isOpen_compl
      have hev : f =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        exact hf_supp z (fun hmem => hz (boxSetND_subset_closedBox3 L hmem))
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hzero_seq : ∀ n, fderiv ℝ f (seq n) v = 0 := fun n => by
      rw [hzero_out (seq n) (hseq_out n)]; rfl
    have hcont_df : Continuous (fun y : R3 => fderiv ℝ f y v) :=
      (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have htend : Tendsto (fun n => fderiv ℝ f (seq n) v) atTop (𝓝 (fderiv ℝ f x v)) :=
      (hcont_df.tendsto x).comp hseq_lim
    have htend0 : Tendsto (fun n => fderiv ℝ f (seq n) v) atTop (𝓝 (0 : ℂ)) := by
      simp_rw [hzero_seq]; exact tendsto_const_nhds
    exact hne (tendsto_nhds_unique htend htend0)
  -- Local `HasFDerivAt` on `Metric.ball x₀ 1` using `hasFDerivAt_integral_of_contDiffOn`:
  have hfderiv_loc : ∀ x₀ : R3, HasFDerivAt ψ
      ({ toLinearMap :=
          { toFun := fun v => polarCauchy3D (B 0) (B 1) (fun y => fderiv ℝ f y v) x₀
            map_add' := fun v₁ v₂ => by
              have hlin : (fun y => fderiv ℝ f y (v₁ + v₂)) =
                  fun y => fderiv ℝ f y v₁ + fderiv ℝ f y v₂ := funext fun y => map_add _ _ _
              have hadd : ∀ (g₁ g₂ : R3 → ℂ), Continuous g₁ → Continuous g₂ →
                  (∀ y, y ∉ boxSetND e3 L → g₁ y = 0) → (∀ y, y ∉ boxSetND e3 L → g₂ y = 0) →
                  polarCauchy3D (B 0) (B 1) (fun y => g₁ y + g₂ y) x₀ =
                  polarCauchy3D (B 0) (B 1) g₁ x₀ + polarCauchy3D (B 0) (B 1) g₂ x₀ :=
                fun g₁ g₂ hg₁ hg₂ hs₁ hs₂ => by
                  have h := polarCauchy3D_sub hL B hg₁ (hg₂.neg : Continuous fun y => -g₂ y) hs₁
                    (fun y hy => by simp [hs₂ y hy]) x₀
                  have heq : (fun y => g₁ y - (-g₂) y) = fun y => g₁ y + g₂ y :=
                    funext fun y => sub_neg_eq_add _ _
                  have hneg : polarCauchy3D (B 0) (B 1) (-g₂) x₀ =
                      -polarCauchy3D (B 0) (B 1) g₂ x₀ := polarCauchy3D_neg (B 0) (B 1) g₂ x₀
                  rw [heq, hneg, sub_neg_eq_add] at h; exact h
              rw [hlin]
              exact hadd _ _ ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
                ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
                (hfd_supp v₁) (hfd_supp v₂)
            map_smul' := fun c v => by
              have hsm : (fun y => fderiv ℝ f y (c • v)) = fun y => (c : ℂ) * fderiv ℝ f y v :=
                funext fun y => by rw [map_smul, Complex.real_smul]
              rw [hsm]; dsimp only [RingHom.id_apply]
              unfold polarCauchy3D
              have hrew : (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.2 : ℂ)) *
                  ((c : ℂ) * fderiv ℝ f (x₀ + (p.1 * Real.cos p.2) • B 0 +
                    (p.1 * Real.sin p.2) • B 1) v)) =
                  fun p => (c : ℂ) * (Complex.exp (Complex.I * (p.2 : ℂ)) *
                    fderiv ℝ f (x₀ + (p.1 * Real.cos p.2) • B 0 +
                      (p.1 * Real.sin p.2) • B 1) v) := funext fun _ => by ring
              rw [hrew, MeasureTheory.integral_const_mul, Complex.real_smul]; ring }
         cont := LinearMap.continuous_of_finiteDimensional
           ({ toFun := fun v => polarCauchy3D (B 0) (B 1) (fun y => fderiv ℝ f y v) x₀
              map_add' := fun v₁ v₂ => by
                have hlin : (fun y => fderiv ℝ f y (v₁ + v₂)) =
                    fun y => fderiv ℝ f y v₁ + fderiv ℝ f y v₂ := funext fun y => map_add _ _ _
                have hadd : ∀ (g₁ g₂ : R3 → ℂ), Continuous g₁ → Continuous g₂ →
                    (∀ y, y ∉ boxSetND e3 L → g₁ y = 0) →
                    (∀ y, y ∉ boxSetND e3 L → g₂ y = 0) →
                    polarCauchy3D (B 0) (B 1) (fun y => g₁ y + g₂ y) x₀ =
                      polarCauchy3D (B 0) (B 1) g₁ x₀ + polarCauchy3D (B 0) (B 1) g₂ x₀ :=
                  fun g₁ g₂ hg₁ hg₂ hs₁ hs₂ => by
                    have h := polarCauchy3D_sub hL B hg₁ (hg₂.neg : Continuous fun y => -g₂ y) hs₁
                      (fun y hy => by simp [hs₂ y hy]) x₀
                    have heq : (fun y => g₁ y - (-g₂) y) = fun y => g₁ y + g₂ y :=
                      funext fun y => sub_neg_eq_add _ _
                    have hneg : polarCauchy3D (B 0) (B 1) (-g₂) x₀ =
                        -polarCauchy3D (B 0) (B 1) g₂ x₀ := polarCauchy3D_neg (B 0) (B 1) g₂ x₀
                    rw [heq, hneg, sub_neg_eq_add] at h; exact h
                rw [hlin]
                exact hadd _ _ ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
                  ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
                  (hfd_supp v₁) (hfd_supp v₂)
              map_smul' := fun c v => by
                have hsm : (fun y => fderiv ℝ f y (c • v)) =
                    fun y => (c : ℂ) * fderiv ℝ f y v :=
                  funext fun y => by rw [map_smul, Complex.real_smul]
                rw [hsm]; dsimp only [RingHom.id_apply]
                unfold polarCauchy3D
                have hrew : (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.2 : ℂ)) *
                    ((c : ℂ) * fderiv ℝ f (x₀ + (p.1 * Real.cos p.2) • B 0 +
                      (p.1 * Real.sin p.2) • B 1) v)) =
                    fun p => (c : ℂ) * (Complex.exp (Complex.I * (p.2 : ℂ)) *
                      fderiv ℝ f (x₀ + (p.1 * Real.cos p.2) • B 0 +
                        (p.1 * Real.sin p.2) • B 1) v) := funext fun _ => by ring
                rw [hrew, MeasureTheory.integral_const_mul, Complex.real_smul]; ring }
             : R3 →ₗ[ℝ] ℂ) } : R3 →L[ℝ] ℂ) x₀ := by
    intro x₀
    set R : ℝ := ‖x₀‖ + 2 + Real.sqrt 3 * L / 2
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hR_ball : ∀ x ∈ Metric.ball x₀ 1, ‖x‖ + Real.sqrt 3 * L / 2 < R := fun x hx => by
      have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hnorm : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
        simpa [sub_add_cancel, add_comm] using norm_add_le (x - x₀) x₀
      dsimp only [R]; linarith
    have hev : ψ =ᶠ[𝓝 x₀] polarCauchy3DR (B 0) (B 1) R f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with x hx
      exact polarCauchy3D_eq_polarCauchy3DR hL B hf.continuous hf_supp (hR_ball x hx)
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    set s : Set (ℝ × ℝ) := Set.Ioc 0 R ×ˢ Set.Ioc (-Real.pi) Real.pi
    have hs_meas : MeasurableSet s := measurableSet_Ioc.prod measurableSet_Ioc
    let F : R3 → ℝ × ℝ → ℂ := fun x p =>
      Complex.exp (Complex.I * (p.2 : ℂ)) *
        f (x + (p.1 * Real.cos p.2) • B 0 + (p.1 * Real.sin p.2) • B 1)
    let F' : R3 → ℝ × ℝ → R3 →L[ℝ] ℂ := fun x p =>
      (Complex.exp (Complex.I * (p.2 : ℂ))) •
        fderiv ℝ f (x + (p.1 * Real.cos p.2) • B 0 + (p.1 * Real.sin p.2) • B 1)
    have hF_deriv : ∀ (x : R3) (p : ℝ × ℝ), HasFDerivAt (fun y => F y p) (F' x p) x := fun x p => by
      have hshift : HasFDerivAt
          (fun y : R3 => y + (p.1 * Real.cos p.2) • B 0 + (p.1 * Real.sin p.2) • B 1)
          (ContinuousLinearMap.id ℝ R3) x := by
        simpa using ((hasFDerivAt_id x).add_const ((p.1 * Real.cos p.2) • B 0)).add_const
          ((p.1 * Real.sin p.2) • B 1)
      have hf_at := (hf.differentiable (by norm_num) _).hasFDerivAt.comp x hshift
      simpa [F, F', smul_eq_mul] using hf_at.const_mul (Complex.exp (Complex.I * (p.2 : ℂ)))
    have hF_meas : ∀ x : R3, AEStronglyMeasurable (F x) ((volume.prod volume).restrict s) := by
      intro x
      have hc : Continuous (F x) := by
        have h1 : Continuous (fun p : ℝ × ℝ =>
            x + (p.1 * Real.cos p.2) • B 0 + (p.1 * Real.sin p.2) • B 1) :=
          (continuous_const.add
            ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).smul
              continuous_const)).add
            ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).smul continuous_const)
        exact (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
          (hf.continuous.comp h1)
      exact hc.aestronglyMeasurable
    have hF_int : Integrable (F x₀) ((volume.prod volume).restrict s) := by
      have hc : Continuous (F x₀) := by
        have h1 : Continuous (fun p : ℝ × ℝ =>
            x₀ + (p.1 * Real.cos p.2) • B 0 + (p.1 * Real.sin p.2) • B 1) :=
          (continuous_const.add
            ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).smul
              continuous_const)).add
            ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).smul continuous_const)
        exact (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
          (hf.continuous.comp h1)
      exact (hc.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hF'_cont : Continuous (fun q : R3 × (ℝ × ℝ) => F' q.1 q.2) := by
      have harg : Continuous (fun q : R3 × (ℝ × ℝ) =>
          q.1 + (q.2.1 * Real.cos q.2.2) • B 0 + (q.2.1 * Real.sin q.2.2) • B 1) :=
        (continuous_fst.add
          (((continuous_fst.comp continuous_snd).mul
            (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))).smul
              continuous_const)).add
          (((continuous_fst.comp continuous_snd).mul
            (Real.continuous_sin.comp (continuous_snd.comp continuous_snd))).smul continuous_const)
      have hexp : Continuous (fun q : R3 × (ℝ × ℝ) => Complex.exp (Complex.I * (q.2.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)))
      exact hexp.smul ((hf.continuous_fderiv (by norm_num)).comp harg)
    have hcpt : IsCompact
        (Metric.closedBall x₀ 1 ×ˢ (Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi)) :=
      (isCompact_closedBall x₀ 1).prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hF'_meas : AEStronglyMeasurable (F' x₀) ((volume.prod volume).restrict s) :=
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hbound_int : Integrable (fun _ : ℝ × ℝ => max C 0) ((volume.prod volume).restrict s) :=
      integrableOn_const (by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    have hbound : ∀ᵐ p ∂((volume.prod volume).restrict s),
        ∀ x ∈ Metric.ball x₀ 1, ‖F' x p‖ ≤ max C 0 := by
      filter_upwards [ae_restrict_mem hs_meas] with p hp x hx
      refine (hC (x, p) ⟨Metric.ball_subset_closedBall hx,
        ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩⟩).trans (le_max_left C 0)
    have hderiv_raw := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀
      zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int
      (Eventually.of_forall fun p x _ => hF_deriv x p)
    have hrew_int : ∀ x : R3, polarCauchy3DR (B 0) (B 1) R f x =
        (Complex.I / (2 * Real.pi)) * ∫ p in s, F x p ∂(volume.prod volume) := fun x => by
      unfold polarCauchy3DR
      congr 1
      have hF_int_x : IntegrableOn (F x) s (volume.prod volume) := by
        have hc : Continuous (F x) := by
          have h1 : Continuous (fun p : ℝ × ℝ =>
              x + (p.1 * Real.cos p.2) • B 0 + (p.1 * Real.sin p.2) • B 1) :=
            (continuous_const.add
              ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).smul
                continuous_const)).add
              ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).smul continuous_const)
          exact (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
            (hf.continuous.comp h1)
        exact (hc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [MeasureTheory.setIntegral_prod _ hF_int_x]
      rw [intervalIntegral.integral_of_le hR_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hderiv_mul :=
      (hderiv_raw.const_mul (Complex.I / (2 * (Real.pi : ℂ)))).congr_of_eventuallyEq
      (Eventually.of_forall hrew_int)
    convert hderiv_mul using 1
    ext v
    change polarCauchy3D (B 0) (B 1) (fun y => fderiv ℝ f y v) x₀ =
      (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p in s, F' x₀ p ∂(volume.prod volume)) v
    rw [polarCauchy3D_eq_polarCauchy3DR hL B
      ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hfd_supp v)
      (hR_ball x₀ (Metric.mem_ball_self zero_lt_one))]
    unfold polarCauchy3DR
    congr 1
    have hF'_int : IntegrableOn (F' x₀) s (volume.prod volume) :=
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have happ := (ContinuousLinearMap.apply ℝ ℂ v).integral_comp_comm hF'_int
    change _ = ((ContinuousLinearMap.apply ℝ ℂ v) (∫ p in s, F' x₀ p ∂(volume.prod volume)))
    rw [← happ]
    have hGv_int : IntegrableOn (fun p : ℝ × ℝ => (F' x₀ p) v) s (volume.prod volume) :=
      (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hF'_int
    change _ = ∫ p in s, (F' x₀ p) v ∂(volume.prod volume)
    rw [MeasureTheory.setIntegral_prod _ hGv_int, intervalIntegral.integral_of_le hR_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    simp [F', smul_eq_mul]
  have hfderiv_eq : ∀ (v x : R3),
      fderiv ℝ ψ x v = polarCauchy3D (B 0) (B 1) (fun y => fderiv ℝ f y v) x := fun v x => by
    rw [(hfderiv_loc x).fderiv]; rfl
  have hcont_fderiv : Continuous (fderiv ℝ ψ) := by
    -- By continuity of each basis component `x ↦ fderiv ℝ ψ x (e3 j)` on finite-dimensional `R3`:
    have hcomp : ∀ v : R3, Continuous (fun x : R3 => fderiv ℝ ψ x v) := fun v => by
      simp_rw [hfderiv_eq v]
      rw [continuous_iff_continuousAt]
      intro x₀
      set R : ℝ := ‖x₀‖ + 2 + Real.sqrt 3 * L / 2
      have hR_ball : ∀ x ∈ Metric.ball x₀ 1, ‖x‖ + Real.sqrt 3 * L / 2 < R := fun x hx => by
        have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hnorm : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
          simpa [sub_add_cancel, add_comm] using norm_add_le (x - x₀) x₀
        dsimp only [R]; linarith
      have hg_cont : Continuous (fun y : R3 => fderiv ℝ f y v) :=
        (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hev : (fun x => polarCauchy3D (B 0) (B 1) (fun y => fderiv ℝ f y v) x) =ᶠ[𝓝 x₀]
          polarCauchy3DR (B 0) (B 1) R (fun y => fderiv ℝ f y v) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with x hx
        exact polarCauchy3D_eq_polarCauchy3DR hL B hg_cont (hfd_supp v) (hR_ball x hx)
      refine ContinuousAt.congr ?_ hev.symm
      unfold polarCauchy3DR
      have hinner_cont : Continuous (fun q : R3 × ℝ => ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (θ : ℂ)) *
            fderiv ℝ f (q.1 + (q.2 * Real.cos θ) • B 0 + (q.2 * Real.sin θ) • B 1) v) := by
        have hjoint : Continuous (fun q : (R3 × ℝ) × ℝ =>
            Complex.exp (Complex.I * (q.2 : ℂ)) *
              fderiv ℝ f (q.1.1 + (q.1.2 * Real.cos q.2) • B 0 +
                (q.1.2 * Real.sin q.2) • B 1) v) := by
          have harg : Continuous (fun q : (R3 × ℝ) × ℝ =>
              q.1.1 + (q.1.2 * Real.cos q.2) • B 0 + (q.1.2 * Real.sin q.2) • B 1) :=
            ((continuous_fst.comp continuous_fst).add
              (((continuous_snd.comp continuous_fst).mul
                (Real.continuous_cos.comp continuous_snd)).smul continuous_const)).add
              (((continuous_snd.comp continuous_fst).mul
                (Real.continuous_sin.comp continuous_snd)).smul continuous_const)
          exact (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
            (hg_cont.comp harg)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hjoint (-Real.pi) Real.pi
      exact (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hinner_cont 0 R)).continuousAt
    -- Reconstruct `fderiv ℝ ψ x` from its evaluations on the finite basis `e3`:
    have heq : fderiv ℝ ψ = fun x => ∑ j : Fin 3,
        (innerSL ℝ (e3 j)).smulRight (fderiv ℝ ψ x (e3 j)) := funext fun x => by
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
      conv_lhs => rw [← e3.sum_repr' v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, real_inner_comm]
    rw [heq]
    exact mfr_cont_finset_sum _ fun j _ =>
      (ContinuousLinearMap.smulRightL ℝ R3 ℂ (innerSL ℝ (e3 j))).continuous.comp (hcomp (e3 j))
  have hcd1 : ContDiff ℝ 1 ψ :=
    contDiff_one_iff_fderiv.mpr ⟨fun x => (hfderiv_loc x).differentiableAt, hcont_fderiv⟩
  exact ⟨hcd1, hfderiv_eq, polarCauchy3D_pde_of_contDiff1 hL B hf hf_supp hcd1⟩

/-- **`C²` Regularity & Commutation of Second Derivatives for `polarCauchy3D`:**
If `f : R3 → ℂ` is `C²` and supported in `boxSetND e3 L`, then `ψ = polarCauchy3D (B 0) (B 1) f`
is `C²` globally, `dirDeriv b j ψ = polarCauchy3D (B 0) (B 1) (dirDeriv b j f)`, and
`dirDeriv b j (dirDeriv b j ψ) = polarCauchy3D (B 0) (B 1) (dirDeriv b j (dirDeriv b j f))`! -/
theorem polarCauchy3D_contDiff2 {L : ℝ} (hL : 0 < L)
    (B b : OrthonormalBasis (Fin 3) ℝ R3) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hf_supp : ∀ x, x ∉ boxSetND e3 L → f x = 0) :
    let ψ := polarCauchy3D (B 0) (B 1) f
    ContDiff ℝ 2 ψ ∧
    (∀ j x, dirDeriv b j ψ x = polarCauchy3D (B 0) (B 1) (dirDeriv b j f) x) ∧
    (∀ j x, dirDeriv b j (dirDeriv b j ψ) x =
      polarCauchy3D (B 0) (B 1) (dirDeriv b j (dirDeriv b j f)) x) := by
  intro ψ
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨hcd1, hfd1, _⟩ := polarCauchy3D_contDiff1_fderiv_and_pde hL B hf1 hf_supp
  have hdir1 : ∀ (v : R3), (fun x => fderiv ℝ ψ x v) =
      polarCauchy3D (B 0) (B 1) (fun y => fderiv ℝ f y v) := fun v => funext (hfd1 v)
  have hdv_cd1 : ∀ v : R3, ContDiff ℝ 1 (fun y => fderiv ℝ f y v) := fun v =>
    (hf.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiff_const
  have hdv_supp : ∀ (v x : R3), x ∉ boxSetND e3 L → fderiv ℝ f x v = 0 := fun v x hx => by
    have hlim : ∃ seq : ℕ → R3, Tendsto seq atTop (𝓝 x) ∧ ∀ n, seq n ∉ closedBox3 L := by
      by_cases hcl : x ∈ closedBox3 L
      · have hex_j : ∃ j : Fin 3, x j = -L / 2 := by
          by_contra hall; push Not at hall; apply hx
          intro j
          have hmem := mfr_mem_closedBox3_coord hcl j
          have hcoord : ⟪e3 j, x⟫ = x j := by simp [e3, EuclideanSpace.inner_single_left]
          rw [hcoord]
          exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm (hall j)), hmem.2⟩
        obtain ⟨j, hj⟩ := hex_j
        refine ⟨fun n => x - (1 / ((n : ℝ) + 1)) • e3 j, ?_, fun n hmem => ?_⟩
        · have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e3 j) atTop (𝓝 (0 : R3)) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 j)
          simpa using tendsto_const_nhds.sub h0
        · have hlt := (mfr_mem_closedBox3_coord hmem j).1
          have hval : (x - (1 / ((n : ℝ) + 1)) • e3 j) j = -L / 2 - 1 / ((n : ℝ) + 1) := by
            simp [hj, e3, EuclideanSpace.basisFun_apply]
          rw [hval] at hlt
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      · exact ⟨fun _ => x, tendsto_const_nhds, fun _ => hcl⟩
    obtain ⟨seq, hseq_lim, hseq_out⟩ := hlim
    have hzero_out : ∀ y, y ∉ closedBox3 L → fderiv ℝ f y = 0 := fun y hy => by
      have hopen : IsOpen (closedBox3 L)ᶜ := (isCompact_closedBox3 L).isClosed.isOpen_compl
      have hev : f =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        exact hf_supp z (fun hmem => hz (boxSetND_subset_closedBox3 L hmem))
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hzero_seq : ∀ n, fderiv ℝ f (seq n) v = 0 := fun n => by
      rw [hzero_out (seq n) (hseq_out n)]; rfl
    have ht0 : Tendsto (fun n => fderiv ℝ f (seq n) v) atTop (𝓝 (0 : ℂ)) := by
      simp_rw [hzero_seq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (((hdv_cd1 v).continuous.tendsto x).comp hseq_lim) ht0
  have hcomp_cd1 : ∀ v : R3, ContDiff ℝ 1 (fun x => fderiv ℝ ψ x v) := fun v => by
    rw [hdir1 v]
    exact (polarCauchy3D_contDiff1_fderiv_and_pde hL B (hdv_cd1 v) (hdv_supp v)).1
  have hfderiv_cd1 : ContDiff ℝ 1 (fderiv ℝ ψ) := by
    have heq : fderiv ℝ ψ = fun x => ∑ j : Fin 3,
        (innerSL ℝ (e3 j)).smulRight (fderiv ℝ ψ x (e3 j)) := funext fun x => by
      ext v
      simp only [FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
      conv_lhs => rw [← e3.sum_repr' v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, real_inner_comm]
    rw [heq]
    exact ContDiff.sum fun j _ =>
      (ContinuousLinearMap.smulRightL ℝ R3 ℂ (innerSL ℝ (e3 j))).contDiff.comp (hcomp_cd1 (e3 j))
  have hcd2 : ContDiff ℝ 2 ψ := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
    exact ⟨hcd1.differentiable (by norm_num), by simp, hfderiv_cd1⟩
  have hdir_b : ∀ j x, dirDeriv b j ψ x = polarCauchy3D (B 0) (B 1) (dirDeriv b j f) x :=
    fun j x => hfd1 (b j) x
  have hdir2_b : ∀ j x, dirDeriv b j (dirDeriv b j ψ) x =
      polarCauchy3D (B 0) (B 1) (dirDeriv b j (dirDeriv b j f)) x := fun j x => by
    have hfun : dirDeriv b j ψ = polarCauchy3D (B 0) (B 1) (dirDeriv b j f) :=
      funext (hdir_b j)
    rw [hfun]
    exact (polarCauchy3D_contDiff1_fderiv_and_pde hL B (hdv_cd1 (b j)) (hdv_supp (b j))).2.1
      (b j) x
  exact ⟨hcd2, hdir_b, hdir2_b⟩

end PolarCauchy3DRegularity

/-!
## Section 5B: General `C²`-Phase Magnetic Faddeev CGO Quasimodes (Zero `δ_M` Floor!)
-/

section GeneralPhaseFaddeevCGO

/-- Helper: `L²(Q_L)` norm bound for `faddeevRemTrunc` and its directional derivatives along `b`. -/
private lemma generalPhase_rem_L2_and_grad_bounds
    {L s M_pot : ℝ} (hL : 0 < L) (_hs : 0 < s) (_hMp : 0 ≤ M_pot)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    (hcdot : cdot ζ ζ = 0) (hadm : FaddeevAdmissible ζ b s)
    (f : L2Torus3) (hf_le : ‖f‖ ≤ 4 * M_pot) (S : Finset (Fin 3 → ℤ)) :
    let L_tor := 2 * L
    let r := faddeevTorusOpG ζ b hadm (by positivity : 0 < L_tor) f
    (∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤ L_tor ^ 3 * ‖r‖ ^ 2) ∧
    (∑ j : Fin 3, ∫ x in boxSetND e3 L,
        ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 ≤
      3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2) := by
  intro L_tor r
  have hL_tor : 0 < L_tor := by dsimp only [L_tor]; positivity
  have hsub_ae : (boxSetND e3 L : Set R3) ≤ᵐ[volume] boxSet b L_tor :=
    Eventually.of_forall fun _ hx => boxSetND_subset_boxSet_two_L b hL hx
  have hrepr_r : ∀ n : Fin 3 → ℤ,
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n =
        (faddeevEigG ζ b L_tor n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n :=
    fun n => faddeevTorusOpG_repr hadm hL_tor f n
  have hrS_L2 : ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤
      L_tor ^ 3 * ‖r‖ ^ 2 := by
    have hcont : Continuous (fun x : R3 => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) :=
      (contDiff_faddeevRemTrunc b L_tor r S).continuous.norm.pow 2
    have hbox_int : IntegrableOn (fun x => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)
        (boxSet b L_tor) volume :=
      mfr_integrableOn_boxSet_of_continuous b hL_tor hcont
    calc ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2
        ≤ ∫ x in boxSet b L_tor, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 :=
          setIntegral_mono_set hbox_int (Eventually.of_forall fun _ => sq_nonneg _) hsub_ae
      _ = L_tor ^ 3 * ∑ n ∈ S, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 :=
          integral_boxSet_norm_sq_sum_shiftedMode b hL_tor _ S
      _ ≤ L_tor ^ 3 * ‖r‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sq_norm_mFourierBasis_repr_le r S) (by positivity)
  have hgrad_j : ∀ j : Fin 3,
      ∫ x in boxSetND e3 L, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 ≤
        L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 := fun j => by
    have hfun : (fun x => ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) =
        fun x => ‖∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
          shiftedMode b L_tor n x‖ ^ 2 :=
      funext fun x => by rw [dirDeriv_faddeevRemTrunc]
    rw [hfun]
    have hcont : Continuous (fun x => ‖∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x‖ ^ 2) :=
      (mfr_cont_finset_sum S fun n _ =>
        continuous_const.mul (contDiff_shiftedMode b L_tor n).continuous).norm.pow 2
    have hbox_int : IntegrableOn (fun x => ‖∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x‖ ^ 2)
        (boxSet b L_tor) volume :=
      mfr_integrableOn_boxSet_of_continuous b hL_tor hcont
    have hstep1 : ∫ x in boxSetND e3 L, ‖∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x‖ ^ 2 ≤
        L_tor ^ 3 * ∑ n ∈ S, ‖Complex.I * (shiftedFreq L_tor n j : ℂ) *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 := by
      calc _ ≤ ∫ x in boxSet b L_tor, ‖∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
              (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x‖ ^ 2 :=
            setIntegral_mono_set hbox_int (Eventually.of_forall fun _ => sq_nonneg _) hsub_ae
        _ = L_tor ^ 3 * ∑ n ∈ S, ‖Complex.I * (shiftedFreq L_tor n j : ℂ) *
              (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 :=
            integral_boxSet_norm_sq_sum_shiftedMode b hL_tor _ S
    have hterm_n : ∀ n ∈ S, ‖Complex.I * (shiftedFreq L_tor n j : ℂ) *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 ≤
        (L_tor + 1 / (2 * s)) ^ 2 * ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2 := by
      intro n _
      rw [hrepr_r n]
      have heig := norm_faddeevGradEig_le hcdot hadm hL_tor j n
      have hrew : Complex.I * (shiftedFreq L_tor n j : ℂ) *
          ((faddeevEigG ζ b L_tor n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n) =
          (Complex.I * (shiftedFreq L_tor n j : ℂ) * (faddeevEigG ζ b L_tor n)⁻¹) *
            (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n := by ring
      rw [hrew, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) heig 2) (sq_nonneg _)
    have hsum_le : ∑ n ∈ S, ‖Complex.I * (shiftedFreq L_tor n j : ℂ) *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 ≤
        (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 := by
      calc _ ≤ ∑ n ∈ S, (L_tor + 1 / (2 * s)) ^ 2 *
              ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2 :=
            Finset.sum_le_sum hterm_n
        _ = (L_tor + 1 / (2 * s)) ^ 2 *
              ∑ n ∈ S, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (L_tor + 1 / (2 * s)) ^ 2 * ‖f‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_sq_norm_mFourierBasis_repr_le f S) (sq_nonneg _)
        _ ≤ (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf_le 2) (sq_nonneg _)
    exact hstep1.trans (by
      calc L_tor ^ 3 * _ ≤ L_tor ^ 3 * ((L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = _ := by ring)
  refine ⟨hrS_L2, ?_⟩
  calc ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2
      ≤ ∑ _j : Fin 3, L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 :=
        Finset.sum_le_sum fun j _ => hgrad_j j
    _ = 3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma generalPhase_magFaddeevQuasi3D_H1_bound
    {L M_ψ M_dψ M_pot s β : ℝ} (hL : 0 < L) (_hMψ : 0 ≤ M_ψ) (_hMdψ : 0 ≤ M_dψ)
    (_hMp : 0 ≤ M_pot) (_hs : 0 < s)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    (hcdot : cdot ζ ζ = 0) (him : ζ.im = β • b 2)
    {ψ : R3 → ℂ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ x ∈ closedBox3 L, ‖ψ x‖ ≤ M_ψ)
    (hdψ_bd : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j ψ x‖ ≤ M_dψ)
    (r : L2Torus3) (hr_bd : ‖r‖ ≤ 4 * L * M_pot / (Real.pi * s))
    (S : Finset (Fin 3 → ℤ))
    (hrem_1 : ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b (2 * L) r S x‖ ^ 2 ≤ (2 * L) ^ 3 * ‖r‖ ^ 2)
    (hrem_2 : ∑ j : Fin 3, ∫ x in boxSetND e3 L,
        ‖dirDeriv b j (faddeevRemTrunc b (2 * L) r S) x‖ ^ 2 ≤
      3 * (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2) :
    let L_tor := 2 * L
    let E_β := Real.exp (Real.sqrt 3 * (L / 2) * |β|)
    let E_ψ := Real.exp M_ψ
    let vS : R3 → ℂ := fun x => cgoPlaneWave ζ x * Complex.exp (ψ x) *
      (1 + faddeevRemTrunc b L_tor r S x)
    Real.sqrt (∫ x in boxSetND e3 L,
        ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤
      Real.sqrt (2 * E_β ^ 2 * E_ψ ^ 2 *
        ((1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) *
          (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2) +
          3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2)) := by
  intro L_tor E_β E_ψ vS
  have hX := measurableSet_boxSetND e3 L
  have hvol_box : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL,
      ENNReal.toReal_ofReal (by positivity)]
  have hrS_cd : ContDiff ℝ 2 (faddeevRemTrunc b L_tor r S) :=
    (contDiff_faddeevRemTrunc b L_tor r S).of_le (by simp)
  have hvS_cd : ContDiff ℝ 2 vS :=
    (((contDiff_cgoPlaneWave ζ).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ_cd)).mul
      (contDiff_const.add hrS_cd)
  have hpt : ∀ x ∈ boxSetND e3 L,
      ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2 ≤
        2 * E_β ^ 2 * E_ψ ^ 2 *
          ((1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
            ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := by
    intro x hx
    have hcl := boxSetND_subset_closedBox3 L hx
    have hpw : ‖cgoPlaneWave ζ x‖ ^ 2 ≤ E_β ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_cgoPlaneWave_le_on_boxSetND hL him hx) 2
    have heψ : ‖Complex.exp (ψ x)‖ ^ 2 ≤ E_ψ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ_bd x hcl))
    have h1r : ‖(1 : ℂ) + faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤
        2 * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) := by
      have htri := norm_add_le (1 : ℂ) (faddeevRemTrunc b L_tor r S x)
      rw [norm_one] at htri
      nlinarith [sq_nonneg (1 - ‖faddeevRemTrunc b L_tor r S x‖),
        norm_nonneg (faddeevRemTrunc b L_tor r S x),
        norm_nonneg ((1 : ℂ) + faddeevRemTrunc b L_tor r S x)]
    have hv_sq : ‖vS x‖ ^ 2 ≤
        2 * E_β ^ 2 * E_ψ ^ 2 * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) := by
      dsimp only [vS]; rw [norm_mul, norm_mul, mul_pow, mul_pow]
      calc ‖cgoPlaneWave ζ x‖ ^ 2 * ‖Complex.exp (ψ x)‖ ^ 2 *
            ‖1 + faddeevRemTrunc b L_tor r S x‖ ^ 2
          ≤ E_β ^ 2 * E_ψ ^ 2 * (2 * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)) :=
            mul_le_mul (mul_le_mul hpw heψ (sq_nonneg _) (sq_nonneg _)) h1r
              (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hgrad_inv : ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2 =
        ∑ j : Fin 3, ‖dirDeriv b j vS x‖ ^ 2 :=
      sum_norm_sq_dirDeriv_eq_of_orthonormalBasis e3 b (hvS_cd.differentiable (by norm_num) x)
    rw [hgrad_inv]
    have hdv_j : ∀ j : Fin 3, ‖dirDeriv b j vS x‖ ^ 2 ≤
        2 * E_β ^ 2 * E_ψ ^ 2 *
          ((4 * ‖evalR ζ (b j)‖ ^ 2 + 4 * M_dψ ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
            ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := fun j => by
      have hder : dirDeriv b j vS x = cgoPlaneWave ζ x * Complex.exp (ψ x) *
          ((Complex.I * evalR ζ (b j) + dirDeriv b j ψ x) *
            (1 + faddeevRemTrunc b L_tor r S x) +
            dirDeriv b j (faddeevRemTrunc b L_tor r S) x) := by
        unfold dirDeriv vS
        have h1 := ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt
        have h2 := ((Complex.hasDerivAt_exp (ψ x)).hasFDerivAt.restrictScalars ℝ).comp x
          ((hψ_cd.differentiable (by norm_num) x).hasFDerivAt)
        have h3 := (hasFDerivAt_const (1 : ℂ) x).add
          ((hrS_cd.differentiable (by norm_num) x).hasFDerivAt)
        change fderiv ℝ (cgoPlaneWave ζ * (Complex.exp ∘ ψ) *
          ((fun _ => (1 : ℂ)) + faddeevRemTrunc b L_tor r S)) x
          (b j) = _
        rw [((h1.mul h2).mul h3).fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
          Pi.mul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul, zero_add]
        have hd_pw : (fderiv ℝ (cgoPlaneWave ζ) x) (b j) =
            Complex.I * evalR ζ (b j) * cgoPlaneWave ζ x :=
          dirDeriv_cgoPlaneWave ζ b j x
        rw [hd_pw]; ring
      rw [hder, norm_mul, norm_mul, mul_pow, mul_pow]
      have hinner_sq : ‖(Complex.I * evalR ζ (b j) + dirDeriv b j ψ x) *
            (1 + faddeevRemTrunc b L_tor r S x) +
            dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 ≤
          2 * ((4 * ‖evalR ζ (b j)‖ ^ 2 + 4 * M_dψ ^ 2) *
              (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
            ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := by
        have ha : ‖Complex.I * evalR ζ (b j) + dirDeriv b j ψ x‖ ^ 2 ≤
            2 * (‖evalR ζ (b j)‖ ^ 2 + M_dψ ^ 2) := by
          have htri := (norm_add_le (Complex.I * evalR ζ (b j)) (dirDeriv b j ψ x)).trans
            (add_le_add le_rfl (hdψ_bd j x hcl))
          rw [norm_mul, Complex.norm_I, one_mul] at htri
          nlinarith [sq_nonneg (‖evalR ζ (b j)‖ - M_dψ), norm_nonneg (evalR ζ (b j)),
            norm_nonneg (Complex.I * evalR ζ (b j) + dirDeriv b j ψ x)]
        have hbd := mfr_norm_mul_add_sq_le ha h1r (by positivity)
          (c := dirDeriv b j (faddeevRemTrunc b L_tor r S) x)
        linarith
      calc ‖cgoPlaneWave ζ x‖ ^ 2 * ‖Complex.exp (ψ x)‖ ^ 2 * _
          ≤ E_β ^ 2 * E_ψ ^ 2 * _ :=
            mul_le_mul (mul_le_mul hpw heψ (sq_nonneg _) (sq_nonneg _)) hinner_sq
              (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hsum_eval : ∑ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2 = 2 * |β| ^ 2 := by
      have hre_norm : ‖ζ.re‖ ^ 2 = |β| ^ 2 := by
        have h0 := congrArg Complex.re hcdot
        unfold cdot at h0
        simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
          add_zero] at h0
        have him_sq : ‖ζ.im‖ ^ 2 = |β| ^ 2 := by
          rw [him, norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
        linarith [real_inner_self_eq_norm_sq ζ.re, real_inner_self_eq_norm_sq ζ.im]
      have hpy : ∀ v : R3, ∑ j : Fin 3, ⟪v, b j⟫ ^ 2 = ‖v‖ ^ 2 := fun v => by
        have h := b.repr.norm_map v
        rw [← h, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [b.repr_apply_apply, real_inner_comm]
      have hev_sq : ∀ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2 = ⟪ζ.re, b j⟫ ^ 2 + ⟪ζ.im, b j⟫ ^ 2 :=
        fun j => by
          unfold evalR
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp; ring
      simp_rw [hev_sq, Finset.sum_add_distrib, hpy]
      have him_sq : ‖ζ.im‖ ^ 2 = |β| ^ 2 := by
        rw [him, norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
      linarith
    have hsum_dv : ∑ j : Fin 3, ‖dirDeriv b j vS x‖ ^ 2 ≤
        2 * E_β ^ 2 * E_ψ ^ 2 *
          ((8 * |β| ^ 2 + 12 * M_dψ ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
            ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := by
      calc ∑ j : Fin 3, ‖dirDeriv b j vS x‖ ^ 2
          ≤ ∑ j : Fin 3, 2 * E_β ^ 2 * E_ψ ^ 2 *
              ((4 * ‖evalR ζ (b j)‖ ^ 2 + 4 * M_dψ ^ 2) *
                  (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
                ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hdv_j j
        _ = 2 * E_β ^ 2 * E_ψ ^ 2 *
              ((4 * (∑ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2) + 12 * M_dψ ^ 2) *
                  (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
                ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = _ := by rw [hsum_eval]; ring
    have halg : ∀ (a b' d u v : ℝ),
        a * (1 + u) + a * ((b' + d) * (1 + u) + v) = a * ((1 + b' + d) * (1 + u) + v) :=
      fun _ _ _ _ _ => by ring
    exact (add_le_add hv_sq hsum_dv).trans_eq (halg _ _ _ _ _)
  refine Real.sqrt_le_sqrt ?_
  have hlhs_c : Continuous (fun x => ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) :=
    (hvS_cd.continuous.norm.pow 2).add (mfr_cont_finset_sum _ fun j _ =>
      ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
        (hvS_cd.continuous_fderiv (by norm_num))).norm.pow 2)
  have hrhs_c : Continuous (fun x => 2 * E_β ^ 2 * E_ψ ^ 2 *
      ((1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
        ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2)) :=
    continuous_const.mul
      ((continuous_const.mul (continuous_const.add (hrS_cd.continuous.norm.pow 2))).add
        (mfr_cont_finset_sum _ fun j _ =>
          ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
            (hrS_cd.continuous_fderiv (by norm_num))).norm.pow 2))
  have hint_l : IntegrableOn (fun x => ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2)
      (boxSetND e3 L) volume :=
    (hlhs_c.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hint_r : IntegrableOn (fun x => 2 * E_β ^ 2 * E_ψ ^ 2 *
      ((1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
        ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2))
      (boxSetND e3 L) volume :=
    (hrhs_c.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hint_1 : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND e3 L) volume :=
    integrableOn_const (by rw [volume_boxSetND e3 hL]; exact ENNReal.ofReal_ne_top)
  have hint_rS : IntegrableOn (fun x => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)
      (boxSetND e3 L) volume :=
    ((hrS_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
  have hint_dr : ∀ j : Fin 3, IntegrableOn
      (fun x => ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) (boxSetND e3 L) volume :=
    fun j => ((((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
      (hrS_cd.continuous_fderiv (by norm_num))).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
  have hsum_dr_eq : ∫ x in boxSetND e3 L,
        ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 =
      ∑ j : Fin 3, ∫ x in boxSetND e3 L,
        ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 := by
    have h01 : IntegrableOn (fun x => ‖dirDeriv b 0 (faddeevRemTrunc b L_tor r S) x‖ ^ 2 +
        ‖dirDeriv b 1 (faddeevRemTrunc b L_tor r S) x‖ ^ 2) (boxSetND e3 L) volume :=
      (hint_dr 0).add (hint_dr 1)
    simp_rw [Fin.sum_univ_three]
    rw [integral_add h01 (hint_dr 2), integral_add (hint_dr 0) (hint_dr 1)]
  have hmono := setIntegral_mono_on hint_l hint_r hX hpt
  have h1r_int : IntegrableOn (fun x => (1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) *
      (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)) (boxSetND e3 L) volume :=
    (hint_1.add hint_rS).const_mul _
  have hsum_int : IntegrableOn (fun x =>
      ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) (boxSetND e3 L) volume :=
    ((mfr_cont_finset_sum _ fun j _ =>
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (hrS_cd.continuous_fderiv (by norm_num))).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
  rw [integral_const_mul, integral_add h1r_int hsum_int, integral_const_mul,
    integral_add hint_1 hint_rS, hvol_box, hsum_dr_eq] at hmono
  have hrS_sq : ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤
      L_tor ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2 :=
    hrem_1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hr_bd 2) (by positivity))
  have hlin : (1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) *
        (L ^ 3 + ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
        ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 ≤
      (1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) *
        (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2) +
        3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrS_sq) (by positivity))
      hrem_2
  exact hmono.trans (mul_le_mul_of_nonneg_left hlin (by positivity))

/-- **General `C²`-Phase Magnetic Faddeev Quasimode Theorem (ZERO `δ_M` Residual Floor!):**
For ANY `C²` complex phase `ψ : R3 → ℂ` with explicit bounds `‖ψ‖ ≤ M_ψ`, `‖dirDeriv b j ψ‖ ≤ M_dψ`,
`‖laplacian ψ‖ ≤ M_ddψ` on `closedBox3 L` and transport residual
`T_rem(x) := 2 * (σ * ∑_j ζ_j ⟪b j, A x⟫ - i ∑_j ζ_j ∂_{b_j} ψ x)` bounded by `M_Trem` on
`closedBox3 L`: whenever the drift + effective-potential contraction holds, there exists
`r ∈ L2Torus3` with `‖r‖ = O(1/s)`, uniform-in-`S` `O(1/s)` remainder `L²` norm, uniform-in-`S`
`O(1)` remainder gradient `L²` norm, uniform-in-`S` `H¹` bound `W_mag`, and `L²(Q_L)` PDE residual
**tending to `0` as `S → ∞`** (ZERO truncation floor)! -/
theorem generalPhase_magFaddeevQuasi3D
    {L M_A M_q M_div M_ψ M_dψ M_ddψ M_Trem s β σ : ℝ}
    (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hMdiv : 0 ≤ M_div)
    (hMψ : 0 ≤ M_ψ) (hMdψ : 0 ≤ M_dψ) (hMddψ : 0 ≤ M_ddψ) (hMT : 0 ≤ M_Trem)
    (hσ : |σ| ≤ 1)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_cont : Continuous A) (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    (hdiv_bd : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A y j) x| ≤ M_div)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    (hcdot : cdot ζ ζ = 0) (hs : 0 < s) (him : ζ.im = β • b 2) (hsβ : s ≤ |β|)
    {ψ : R3 → ℂ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_bd : ∀ x ∈ closedBox3 L, ‖ψ x‖ ≤ M_ψ)
    (hdψ_bd : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j ψ x‖ ≤ M_dψ)
    (hddψ_bd : ∀ x ∈ closedBox3 L, ‖laplacian ψ x‖ ≤ M_ddψ)
    (hTrem_bd : ∀ x ∈ closedBox3 L,
      ‖2 * ((σ : ℂ) * (∑ j : Fin 3, evalR ζ (b j) * (⟪b j, A x⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j ψ x))‖ ≤ M_Trem)
    (hsmall :
      let M_drift : ℝ := 6 * (M_dψ + M_A)
      let M_pot : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A * M_dψ + M_A ^ 2 + M_q + M_div + M_Trem
      M_drift * (2 * L + 1 / (2 * s)) + M_pot * (2 * L / (2 * Real.pi * s)) ≤ 3 / 4) :
    let L_tor := 2 * L
    let M_pot : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A * M_dψ + M_A ^ 2 + M_q + M_div + M_Trem
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * |β|)
    let E_ψ : ℝ := Real.exp M_ψ
    let W_mag : ℝ := Real.sqrt (2 * E_β ^ 2 * E_ψ ^ 2 *
      ((1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) *
          (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2) +
        3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2))
    ∃ r : L2Torus3,
      (‖r‖ ≤ 4 * L * M_pot / (Real.pi * s)) ∧
      (∀ S : Finset (Fin 3 → ℤ),
        ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤ L_tor ^ 3 * ‖r‖ ^ 2) ∧
      (∀ S : Finset (Fin 3 → ℤ),
        ∑ j : Fin 3, ∫ x in boxSetND e3 L,
          ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 ≤
            3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2) ∧
      (∀ S : Finset (Fin 3 → ℤ),
        let vS : R3 → ℂ := fun x => cgoPlaneWave ζ x * Complex.exp (ψ x) *
          (1 + faddeevRemTrunc b L_tor r S x)
        Real.sqrt (∫ x in boxSetND e3 L,
          ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤ W_mag) ∧
      (∃ B_S : Finset (Fin 3 → ℤ) → ℝ, Tendsto B_S atTop (𝓝 0) ∧
        ∀ S : Finset (Fin 3 → ℤ),
          let vS : R3 → ℂ := fun x => cgoPlaneWave ζ x * Complex.exp (ψ x) *
            (1 + faddeevRemTrunc b L_tor r S x)
          Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A σ q vS x‖ ^ 2) ≤ B_S S) := by
  intro L_tor M_pot E_β E_ψ W_mag
  have hL_tor : 0 < L_tor := by dsimp only [L_tor]; positivity
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hsub_cl : ∀ x ∈ boxSetND e3 L, x ∈ closedBox3 L :=
    fun _ hx => boxSetND_subset_closedBox3 L hx
  have hsub_box : boxSetND e3 L ⊆ boxSet b L_tor := boxSetND_subset_boxSet_two_L b hL
  have hadm : FaddeevAdmissible ζ b s := ⟨hs, β, him, hsβ⟩
  have hMp_nn : 0 ≤ M_pot := by dsimp only [M_pot]; positivity
  let driftFun : Fin 3 → R3 → ℂ := fun j x =>
    2 * (dirDeriv b j ψ x + Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ))
  let tRemFun : R3 → ℂ := fun x =>
    2 * ((σ : ℂ) * (∑ j : Fin 3, evalR ζ (b j) * (⟪b j, A x⟫ : ℂ)) -
      Complex.I * (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j ψ x))
  let potFun : R3 → ℂ := fun x => magEffPot b A σ q ψ x + tRemFun x
  have hd_c : ∀ j : Fin 3, Continuous (dirDeriv b j ψ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
      (hψ_cd.continuous_fderiv (by norm_num))
  have hdrift_c : ∀ j : Fin 3, Continuous (driftFun j) := fun j =>
    continuous_const.mul ((hd_c j).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner hA_cont))))
  have hdrift_bd : ∀ j : Fin 3, ∀ x ∈ boxSetND e3 L, ‖driftFun j x‖ ≤ 2 * (M_dψ + M_A) :=
    fun j x hx => by
      dsimp only [driftFun]; rw [norm_mul, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) zero_le_two
      have h1 := hdψ_bd j x (hsub_cl x hx)
      have h2 : ‖Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ)‖ ≤ M_A := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hi := abs_real_inner_le_norm (b j) (A x)
        rw [b.orthonormal.1 j, one_mul] at hi
        calc |σ| * |⟪b j, A x⟫| ≤ 1 * M_A :=
            mul_le_mul hσ (hi.trans (hA_bd x (hsub_cl x hx))) (abs_nonneg _) zero_le_one
          _ = M_A := one_mul _
      linarith
  let driftInf : Fin 3 → LInfR3 (boxSetND e3 L) := fun j =>
    MemLp.toLp (fun x => (boxSetND e3 L).indicator (driftFun j) x)
      (MemLp.of_bound ((hdrift_c j).aestronglyMeasurable.indicator hX) (2 * (M_dψ + M_A))
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · rw [Set.indicator_of_mem hx]; exact hdrift_bd j x hx
          · rw [Set.indicator_of_notMem hx, norm_zero]; positivity))
  have hpot_c : Continuous potFun := by
    have hlap_c : Continuous (laplacian ψ) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b ψ)]
      exact mfr_cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hψ_cd
    have hdiv_c : Continuous (fun x => ∑ j : Fin 3, (dirDerivR e3 j (fun y => A y j) x : ℂ)) :=
      mfr_cont_finset_sum _ fun j _ =>
        Complex.continuous_ofReal.comp (continuous_dirDerivR e3 j (hA_c1 j))
    have heff_c : Continuous (magEffPot b A σ q ψ) :=
      (((hlap_c.neg.sub (mfr_cont_finset_sum _ fun j _ => (hd_c j).pow 2)).sub
        (continuous_const.mul (mfr_cont_finset_sum _ fun j _ =>
          (Complex.continuous_ofReal.comp (continuous_const.inner hA_cont)).mul (hd_c j)))).add
        (Complex.continuous_ofReal.comp ((hA_cont.norm.pow 2).add hq_cont))).sub
        (continuous_const.mul hdiv_c)
    have htrem_c : Continuous tRemFun :=
      continuous_const.mul
        ((continuous_const.mul (mfr_cont_finset_sum _ fun j _ =>
            continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner hA_cont)))).sub
          (continuous_const.mul (mfr_cont_finset_sum _ fun j _ =>
            continuous_const.mul (hd_c j))))
    exact heff_c.add htrem_c
  have hpot_bd : ∀ x ∈ boxSetND e3 L, ‖potFun x‖ ≤ M_pot := fun x hx => by
    have hcl := hsub_cl x hx
    have h1 : ‖-laplacian ψ x‖ ≤ M_ddψ := by rw [norm_neg]; exact hddψ_bd x hcl
    have h2 : ‖∑ j : Fin 3, (dirDeriv b j ψ x) ^ 2‖ ≤ 3 * M_dψ ^ 2 := by
      calc ‖∑ j : Fin 3, (dirDeriv b j ψ x) ^ 2‖
          ≤ ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2 :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_pow _ 2)
        _ ≤ ∑ _j : Fin 3, M_dψ ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hdψ_bd j x hcl) 2
        _ = 3 * M_dψ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h3 : ‖2 * Complex.I * (σ : ℂ) *
        ∑ j : Fin 3, (⟪b j, A x⟫ : ℂ) * dirDeriv b j ψ x‖ ≤ 6 * M_A * M_dψ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      have hsum : ‖∑ j : Fin 3, (⟪b j, A x⟫ : ℂ) * dirDeriv b j ψ x‖ ≤ 3 * M_A * M_dψ := by
        calc _ ≤ ∑ j : Fin 3, |⟪b j, A x⟫| * ‖dirDeriv b j ψ x‖ :=
              (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
          _ ≤ ∑ _j : Fin 3, M_A * M_dψ := Finset.sum_le_sum fun j _ => by
              have hi := abs_real_inner_le_norm (b j) (A x)
              rw [b.orthonormal.1 j, one_mul] at hi
              exact mul_le_mul (hi.trans (hA_bd x hcl)) (hdψ_bd j x hcl) (norm_nonneg _) hMA
          _ = 3 * M_A * M_dψ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc 2 * |σ| * ‖∑ j : Fin 3, (⟪b j, A x⟫ : ℂ) * dirDeriv b j ψ x‖
          ≤ 2 * 1 * (3 * M_A * M_dψ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hσ zero_le_two) hsum (norm_nonneg _)
              (by norm_num)
        _ = 6 * M_A * M_dψ := by ring
    have h4 : ‖((‖A x‖ ^ 2 + q x : ℝ) : ℂ)‖ ≤ M_A ^ 2 + M_q := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add
        (by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hA_bd x hcl) 2)
        (hq_bd x hcl))
    have h5 : ‖Complex.I * (σ : ℂ) *
        ∑ j : Fin 3, (dirDerivR e3 j (fun y => A y j) x : ℂ)‖ ≤ M_div := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      calc |σ| * |∑ j : Fin 3, dirDerivR e3 j (fun y => A y j) x|
          ≤ 1 * M_div := mul_le_mul hσ (hdiv_bd x hcl) (abs_nonneg _) zero_le_one
        _ = M_div := one_mul _
    have h6 := hTrem_bd x hcl
    dsimp only [potFun, magEffPot, tRemFun, M_pot]
    have htri := (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)) h6)
    linarith
  let potInf : LInfR3 (boxSetND e3 L) :=
    MemLp.toLp (fun x => (boxSetND e3 L).indicator potFun x)
      (MemLp.of_bound (hpot_c.aestronglyMeasurable.indicator hX) M_pot
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · rw [Set.indicator_of_mem hx]; exact hpot_bd x hx
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact hMp_nn))
  have hpotInf_norm : ‖potInf‖ ≤ M_pot := by
    dsimp only [potInf]
    rw [Lp.norm_toLp, eLpNorm_exponent_top (hpot_c.aestronglyMeasurable.indicator hX)]
    have hle := eLpNormEssSup_le_of_ae_bound (μ := volume.restrict (boxSetND e3 L))
      (f := (boxSetND e3 L).indicator potFun) (C := M_pot) (Eventually.of_forall fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx]; exact hpot_bd x hx
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact hMp_nn)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (le_of_eq (ENNReal.toReal_ofReal hMp_nn))
  have hdriftInf_sum : ∑ j : Fin 3, ‖driftInf j‖ ≤ 6 * (M_dψ + M_A) := by
    have hdj : ∀ j : Fin 3, ‖driftInf j‖ ≤ 2 * (M_dψ + M_A) := fun j => by
      dsimp only [driftInf]
      rw [Lp.norm_toLp, eLpNorm_exponent_top ((hdrift_c j).aestronglyMeasurable.indicator hX)]
      have hle := eLpNormEssSup_le_of_ae_bound (μ := volume.restrict (boxSetND e3 L))
        (f := (boxSetND e3 L).indicator (driftFun j)) (C := 2 * (M_dψ + M_A))
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · rw [Set.indicator_of_mem hx]; exact hdrift_bd j x hx
          · rw [Set.indicator_of_notMem hx, norm_zero]; positivity)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
        (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
    calc ∑ j : Fin 3, ‖driftInf j‖ ≤ ∑ _j : Fin 3, 2 * (M_dψ + M_A) :=
          Finset.sum_le_sum fun j _ => hdj j
      _ = 6 * (M_dψ + M_A) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcontr_cond : (∑ j : Fin 3, ‖driftInf j‖) * (L_tor + 1 / (2 * s)) +
      ‖potInf‖ * (L_tor / (2 * Real.pi * s)) ≤ 3 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hdriftInf_sum (by positivity : 0 ≤ L_tor + 1 / (2 * s))
    have h2 := mul_le_mul_of_nonneg_right hpotInf_norm
      (by positivity : 0 ≤ L_tor / (2 * Real.pi * s))
    dsimp only [L_tor, M_pot] at h1 h2 hsmall ⊢; linarith
  obtain ⟨f, hf_eq, hf_norm, hr_norm⟩ :=
    exists_magFaddeev_fixedPoint hX driftInf potInf hcdot hadm hL_tor hcontr_cond
  set r : L2Torus3 := faddeevTorusOpG ζ b hadm hL_tor f
  have hr_bd : ‖r‖ ≤ 4 * L * M_pot / (Real.pi * s) := by
    calc ‖r‖ ≤ 2 * L_tor * ‖potInf‖ / (Real.pi * s) := hr_norm
      _ ≤ 2 * L_tor * M_pot / (Real.pi * s) := by gcongr
      _ = 4 * L * M_pot / (Real.pi * s) := by dsimp only [L_tor]; ring
  have hf_le : ‖f‖ ≤ 4 * M_pot :=
    hf_norm.trans (mul_le_mul_of_nonneg_left hpotInf_norm (by norm_num))
  have hrem_bds := fun S => generalPhase_rem_L2_and_grad_bounds hL hs hMp_nn hcdot hadm f hf_le S
  -- Uniform-in-`S` `H¹` bound `W_mag`:
  have hvS_H1 : ∀ S : Finset (Fin 3 → ℤ),
      let vS : R3 → ℂ := fun x => cgoPlaneWave ζ x * Complex.exp (ψ x) *
        (1 + faddeevRemTrunc b L_tor r S x)
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤ W_mag := fun S =>
    generalPhase_magFaddeevQuasi3D_H1_bound hL hMψ hMdψ hMp_nn hs hcdot him hψ_cd hψ_bd hdψ_bd r
      hr_bd S (hrem_bds S).1 (hrem_bds S).2
  -- Pure Fourier tail residual `B_S S → 0` as `S → ∞`:
  let gGrad : Fin 3 → L2Torus3 := fun j => faddeevGradOpG ζ b j hcdot hadm hL_tor f
  let PS : L2Torus3 → Finset (Fin 3 → ℤ) → L2Torus3 := fun g S =>
    ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) •
      UnitAddTorus.mFourierBasis (d := Fin 3) n
  let B_S : Finset (Fin 3 → ℤ) → ℝ := fun S =>
    Real.sqrt (L_tor ^ 3 * 5 * E_β ^ 2 * E_ψ ^ 2 *
      (‖PS f S - f‖ ^ 2 + M_pot ^ 2 * ‖PS r S - r‖ ^ 2 +
        (2 * (M_dψ + M_A)) ^ 2 * ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2))
  have hPS_tend : ∀ g : L2Torus3, Tendsto (fun S => ‖PS g S - g‖ ^ 2) atTop (𝓝 0) := fun g => by
    have hsum := (UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr g
    have h0 : Tendsto (fun S => ‖PS g S - g‖) atTop (𝓝 0) := by
      simpa [PS, dist_eq_norm] using tendsto_iff_norm_sub_tendsto_zero.mp hsum
    simpa using h0.pow 2
  have hBS_tend : Tendsto B_S atTop (𝓝 0) := by
    have hinner : Tendsto (fun S => L_tor ^ 3 * 5 * E_β ^ 2 * E_ψ ^ 2 *
        (‖PS f S - f‖ ^ 2 + M_pot ^ 2 * ‖PS r S - r‖ ^ 2 +
          (2 * (M_dψ + M_A)) ^ 2 * ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2))
        atTop (𝓝 0) := by
      have h1 := hPS_tend f
      have h2 := (hPS_tend r).const_mul (M_pot ^ 2)
      have h3 : Tendsto (fun S => ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2) atTop (𝓝 0) := by
        simp only [Fin.sum_univ_three]
        simpa using ((hPS_tend (gGrad 0)).add (hPS_tend (gGrad 1))).add (hPS_tend (gGrad 2))
      have h4 := h3.const_mul ((2 * (M_dψ + M_A)) ^ 2)
      simpa using ((h1.add h2).add h4).const_mul (L_tor ^ 3 * 5 * E_β ^ 2 * E_ψ ^ 2)
    simpa using hinner.sqrt
  have hres_bd : ∀ S : Finset (Fin 3 → ℤ),
      let vS : R3 → ℂ := fun x => cgoPlaneWave ζ x * Complex.exp (ψ x) *
        (1 + faddeevRemTrunc b L_tor r S x)
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A σ q vS x‖ ^ 2) ≤ B_S S := by
    intro S vS
    set rS := faddeevRemTrunc b L_tor r S
    have hrS_cd : ContDiff ℝ 2 rS := (contDiff_faddeevRemTrunc b L_tor r S).of_le (by simp)
    have hop_eq : ∀ x : R3, magSchrodOpC A σ q vS x =
        cgoPlaneWave ζ x * Complex.exp (ψ x) *
          ((-laplacian rS x - 2 * Complex.I * ∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j rS x) -
            ∑ j : Fin 3, driftFun j x * dirDeriv b j rS x + potFun x * (1 + rS x)) := fun x => by
      have h := magSchrodOpC_cgo_exp_phase hcdot b A σ q hψ_cd hrS_cd x
      dsimp only [vS, rS, driftFun, potFun, tRemFun] at h ⊢
      rw [h]; congr 1
      have hsum_d : 2 * ∑ j : Fin 3,
            (dirDeriv b j ψ x + Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ)) * dirDeriv b j rS x =
          ∑ j : Fin 3,
            2 * (dirDeriv b j ψ x + Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ)) *
              dirDeriv b j rS x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_d]; ring
    -- Pullback `∫_{Q_L} ‖magSchrodOpC A σ q vS‖²` to `UnitAddTorus (Fin 3)` exactly as in Rung 3:
    refine Real.sqrt_le_sqrt ?_
    have hop_c : Continuous (fun x => magSchrodOpC A σ q vS x) := by
      rw [funext hop_eq]
      have hlap_rS : Continuous (laplacian rS) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b rS)]
        exact mfr_cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hrS_cd
      have hdrS_c : ∀ j : Fin 3, Continuous (dirDeriv b j rS) := fun j =>
        (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
          (hrS_cd.continuous_fderiv (by norm_num))
      exact (((contDiff_cgoPlaneWave ζ).continuous.mul
        (Complex.continuous_exp.comp hψ_cd.continuous)).mul
        (((hlap_rS.neg.sub (continuous_const.mul (mfr_cont_finset_sum _ fun j _ =>
          continuous_const.mul (hdrS_c j)))).sub
          (mfr_cont_finset_sum _ fun j _ => (hdrift_c j).mul (hdrS_c j))).add
          (hpot_c.mul (continuous_const.add hrS_cd.continuous))))
    have hind_eq : ∫ x in boxSetND e3 L, ‖magSchrodOpC A σ q vS x‖ ^ 2 =
        ∫ x in boxSet b L_tor,
          (boxSetND e3 L).indicator (fun x => ‖magSchrodOpC A σ q vS x‖ ^ 2) x := by
      rw [setIntegral_indicator hX, Set.inter_eq_right.mpr hsub_box]
    have hmeas_ind : AEStronglyMeasurable
        ((boxSetND e3 L).indicator (fun x => ‖magSchrodOpC A σ q vS x‖ ^ 2))
        ((volume : Measure R3).restrict (boxSet b L_tor)) :=
      (hop_c.norm.pow 2).aestronglyMeasurable.indicator hX
    have htor_eq := integral_torusToBox b hL_tor hmeas_ind
    have hPS_ae : ∀ g : L2Torus3,
        (PS g S : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
          fun τ => ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) *
            UnitAddTorus.mFourier n τ := fun g => by
      have h1 := nnz_Lp_coeFn_finset_sum S (fun n =>
        ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) •
          UnitAddTorus.mFourierBasis (d := Fin 3) n)
      have h2 : ∀ n ∈ S,
          ((((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) •
            UnitAddTorus.mFourierBasis (d := Fin 3) n : L2Torus3) :
              UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
            fun τ => ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) *
              UnitAddTorus.mFourier n τ := fun n _ => by
        filter_upwards [Lp.coeFn_smul ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n)
            (UnitAddTorus.mFourierBasis (d := Fin 3) n),
          UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n] with τ ha hb
        rw [ha, Pi.smul_apply, smul_eq_mul, UnitAddTorus.coe_mFourierBasis, hb]
      filter_upwards [h1, (ae_ball_iff S.countable_toSet).mpr h2] with τ ha hb
      rw [ha]; exact Finset.sum_congr rfl fun n hn => hb n hn
    have hrepr_r : ∀ n : Fin 3 → ℤ,
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n =
          (faddeevEigG ζ b L_tor n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n :=
      fun n => faddeevTorusOpG_repr hadm hL_tor f n
    have hlam_ne : ∀ n : Fin 3 → ℤ, faddeevEigG ζ b L_tor n ≠ 0 := fun n => by
      have hge := norm_faddeevEigG_ge hadm hL_tor n
      exact norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hge).ne'
    have hpull_ae : ∀ (F : R3 → ℂ) (FInf : LInfR3 (boxSetND e3 L)),
        (FInf : R3 → ℂ) =ᵐ[volume.restrict (boxSetND e3 L)] F →
        ∀ᵐ τ ∂torusMeasure3, torusToBox b L_tor τ ∈ boxSetND e3 L →
          torusContrastFun 1 FInf b L_tor τ = F (torusToBox b L_tor τ) := by
      intro F FInf hFae
      have hbox : ∀ᵐ x ∂((volume : Measure R3).restrict (boxSet b L_tor)),
          x ∈ boxSetND e3 L → (FInf : R3 → ℂ) x = F x := by
        rw [ae_restrict_iff' (measurableSet_boxSet b L_tor)]
        have h1 := (ae_restrict_iff' hX).mp hFae
        filter_upwards [h1] with x hx _ hmem; exact hx hmem
      have hmap : ∀ᵐ x ∂(Measure.map (torusToBox b L_tor) torusMeasure3),
          x ∈ boxSetND e3 L → (FInf : R3 → ℂ) x = F x := by
        rw [map_torusToBox_eq b hL_tor]; exact Measure.ae_smul_measure hbox _
      filter_upwards [ae_of_ae_map (measurable_torusToBox b L_tor).aemeasurable hmap] with τ hτ hm
      unfold torusContrastFun; rw [Set.indicator_of_mem hm, hτ hm]; simp
    have hdrift_tor_ae : ∀ j : Fin 3, ∀ᵐ τ ∂torusMeasure3,
        torusToBox b L_tor τ ∈ boxSetND e3 L →
          (((torusContrastMulCLM 1 hX (driftInf j) b hL_tor) (gGrad j) : L2Torus3) :
              UnitAddTorus (Fin 3) → ℂ) τ =
            driftFun j (torusToBox b L_tor τ) * gGrad j τ := by
      intro j
      have h1 := torusContrastMulCLM_coeFn 1 hX (driftInf j) b hL_tor (gGrad j)
      have h2 := hpull_ae (driftFun j) (driftInf j) (by
        filter_upwards [MemLp.coeFn_toLp (f := fun x => (boxSetND e3 L).indicator (driftFun j) x) _,
          ae_restrict_mem hX] with x hx hmem; rw [hx, Set.indicator_of_mem hmem])
      filter_upwards [h1, h2] with τ ha hb hm
      rw [ha, hb hm]
    have hpot_tor_ae : ∀ᵐ τ ∂torusMeasure3,
        torusToBox b L_tor τ ∈ boxSetND e3 L →
          (((torusContrastMulCLM 1 hX (-potInf) b hL_tor r +
              torusSource 1 hX (-potInf) b hL_tor : L2Torus3) : UnitAddTorus (Fin 3) → ℂ)) τ =
            -potFun (torusToBox b L_tor τ) *
              (conj (halfPhase b L_tor (torusToBox b L_tor τ)) + r τ) := by
      have h1 := Lp.coeFn_add (torusContrastMulCLM 1 hX (-potInf) b hL_tor r)
        (torusSource 1 hX (-potInf) b hL_tor)
      have h2 := torusContrastMulCLM_coeFn 1 hX (-potInf) b hL_tor r
      have h3 : (torusSource 1 hX (-potInf) b hL_tor : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
          fun τ => conj (halfPhase b L_tor (torusToBox b L_tor τ)) *
            torusContrastFun 1 (-potInf) b L_tor τ := by
        unfold torusSource; exact MemLp.coeFn_toLp _
      have h6 := hpull_ae (fun x => -potFun x) (-potInf) (by
        filter_upwards [Lp.coeFn_neg potInf,
          MemLp.coeFn_toLp (f := fun x => (boxSetND e3 L).indicator potFun x) _,
          ae_restrict_mem hX] with x hneg hx hmem
        simp only [Pi.neg_apply] at hneg; rw [hneg, hx, Set.indicator_of_mem hmem])
      filter_upwards [h1, h2, h3, h6] with τ ha hb hc hd hm
      rw [ha, Pi.add_apply, hb, hc, hd hm]; ring
    have hf_ae : (f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
        fun τ => (∑ j : Fin 3,
            (torusContrastMulCLM 1 hX (driftInf j) b hL_tor (gGrad j) : L2Torus3) τ) +
          ((torusContrastMulCLM 1 hX (-potInf) b hL_tor r +
            torusSource 1 hX (-potInf) b hL_tor : L2Torus3) τ) := by
      have hdecomp : f = (∑ j : Fin 3, torusContrastMulCLM 1 hX (driftInf j) b hL_tor (gGrad j)) +
          (torusContrastMulCLM 1 hX (-potInf) b hL_tor r +
            torusSource 1 hX (-potInf) b hL_tor) := by
        conv_lhs => rw [hf_eq]
        unfold magFaddeevIterOp
        simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.comp_apply, gGrad, r]
        exact add_assoc _ _ _
      rw [hdecomp]
      filter_upwards [Lp.coeFn_add
          (∑ j : Fin 3, torusContrastMulCLM 1 hX (driftInf j) b hL_tor (gGrad j))
          (torusContrastMulCLM 1 hX (-potInf) b hL_tor r + torusSource 1 hX (-potInf) b hL_tor),
        nnz_Lp_coeFn_finset_sum Finset.univ
          (fun j : Fin 3 => torusContrastMulCLM 1 hX (driftInf j) b hL_tor (gGrad j))] with τ ha hb
      rw [ha, Pi.add_apply, hb]
    have hpt_torus : ∀ᵐ τ ∂torusMeasure3,
        (boxSetND e3 L).indicator (fun x => ‖magSchrodOpC A σ q vS x‖ ^ 2) (torusToBox b L_tor τ) ≤
          5 * E_β ^ 2 * E_ψ ^ 2 *
            (‖(PS f S - f : L2Torus3) τ‖ ^ 2 + M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2 +
              (2 * (M_dψ + M_A)) ^ 2 *
                ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) := by
      filter_upwards [hf_ae, hdrift_tor_ae 0, hdrift_tor_ae 1, hdrift_tor_ae 2, hpot_tor_ae,
        hPS_ae f, hPS_ae r, hPS_ae (gGrad 0), hPS_ae (gGrad 1), hPS_ae (gGrad 2),
        Lp.coeFn_sub (PS f S) f, Lp.coeFn_sub (PS r S) r,
        Lp.coeFn_sub (PS (gGrad 0) S) (gGrad 0), Lp.coeFn_sub (PS (gGrad 1) S) (gGrad 1),
        Lp.coeFn_sub (PS (gGrad 2) S) (gGrad 2)] with
        τ hfτ hd0 hd1 hd2 hpτ hPfτ hPrτ hPg0 hPg1 hPg2 hsf hsr hsg0 hsg1 hsg2
      by_cases hmem : torusToBox b L_tor τ ∈ boxSetND e3 L
      · rw [Set.indicator_of_mem hmem]
        set x := torusToBox b L_tor τ
        have hpw : ‖cgoPlaneWave ζ x‖ ^ 2 ≤ E_β ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_cgoPlaneWave_le_on_boxSetND hL him hmem) 2
        have heψ : ‖Complex.exp (ψ x)‖ ^ 2 ≤ E_ψ ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ_bd x (hsub_cl x hmem)))
        have hhp_mul : halfPhase b L_tor x * conj (halfPhase b L_tor x) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_halfPhase]; norm_num
        have hlap_val : -laplacian rS x -
            2 * Complex.I * (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j rS x) =
            halfPhase b L_tor x * (PS f S : UnitAddTorus (Fin 3) → ℂ) τ := by
          rw [mfr_neg_laplacian_faddeevRemTrunc hcdot b L_tor r S x, hPfτ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [hrepr_r n, ← mul_assoc, mul_inv_cancel₀ (hlam_ne n), one_mul,
            ← halfPhase_mul_mFourier_eq_shiftedMode b hL_tor n τ]; ring
        have hrem_val : rS x = halfPhase b L_tor x * (PS r S : UnitAddTorus (Fin 3) → ℂ) τ := by
          dsimp only [rS, faddeevRemTrunc]; rw [hPrτ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← halfPhase_mul_mFourier_eq_shiftedMode b hL_tor n τ]; ring
        have hgrad_val : ∀ j : Fin 3, dirDeriv b j rS x =
            halfPhase b L_tor x * (PS (gGrad j) S : UnitAddTorus (Fin 3) → ℂ) τ := fun j => by
          rw [show dirDeriv b j rS x = ∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
              (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x from
            dirDeriv_faddeevRemTrunc b L_tor r S j x]
          have hPg_all : ∀ k : Fin 3, (PS (gGrad k) S : UnitAddTorus (Fin 3) → ℂ) τ =
              ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr (gGrad k) n) *
                UnitAddTorus.mFourier n τ :=
            fun k => by match k with | 0 => exact hPg0 | 1 => exact hPg1 | 2 => exact hPg2
          have hPj : (PS (gGrad j) S : UnitAddTorus (Fin 3) → ℂ) τ =
              ∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) * (faddeevEigG ζ b L_tor n)⁻¹ *
                (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n) *
                  UnitAddTorus.mFourier n τ := by
            rw [hPg_all j]
            exact Finset.sum_congr rfl fun n _ => by rw [faddeevGradOpG_repr]
          rw [hPj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [hrepr_r n, ← halfPhase_mul_mFourier_eq_shiftedMode b hL_tor n τ]; ring
        have hf_val : halfPhase b L_tor x * (f : UnitAddTorus (Fin 3) → ℂ) τ =
            halfPhase b L_tor x * (∑ j : Fin 3, driftFun j x * gGrad j τ) -
              potFun x * (1 + halfPhase b L_tor x * r τ) := by
          rw [hfτ, Fin.sum_univ_three, hd0 hmem, hd1 hmem, hd2 hmem, hpτ hmem]
          simp only [Fin.sum_univ_three]
          linear_combination -potFun x * hhp_mul
        have hcore : (-laplacian rS x -
              2 * Complex.I * ∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j rS x) -
              ∑ j : Fin 3, driftFun j x * dirDeriv b j rS x + potFun x * (1 + rS x) =
            halfPhase b L_tor x * ((PS f S - f : L2Torus3) τ +
              potFun x * (PS r S - r : L2Torus3) τ -
              ∑ j : Fin 3, driftFun j x * (PS (gGrad j) S - gGrad j : L2Torus3) τ) := by
          rw [hlap_val, hrem_val, Fin.sum_univ_three, Fin.sum_univ_three,
            hgrad_val 0, hgrad_val 1, hgrad_val 2, hsf, hsr, hsg0, hsg1, hsg2]
          simp only [Fin.sum_univ_three] at hf_val
          simp only [Pi.sub_apply]
          linear_combination hf_val
        rw [hop_eq x, hcore, norm_mul, norm_mul, norm_mul, norm_halfPhase, one_mul,
          mul_pow, mul_pow]
        have hbr : ‖(PS f S - f : L2Torus3) τ + potFun x * (PS r S - r : L2Torus3) τ -
              ∑ j : Fin 3, driftFun j x * (PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2 ≤
            5 * (‖(PS f S - f : L2Torus3) τ‖ ^ 2 + M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2 +
              (2 * (M_dψ + M_A)) ^ 2 *
                ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) := by
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          have h5' := mfr_norm_5sum_sq ((PS f S - f : L2Torus3) τ)
            (potFun x * (PS r S - r : L2Torus3) τ)
            (driftFun 0 x * (PS (gGrad 0) S - gGrad 0 : L2Torus3) τ)
            (driftFun 1 x * (PS (gGrad 1) S - gGrad 1 : L2Torus3) τ)
            (driftFun 2 x * (PS (gGrad 2) S - gGrad 2 : L2Torus3) τ)
          have hp2 : ‖potFun x * (PS r S - r : L2Torus3) τ‖ ^ 2 ≤
              M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2 := by
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hpot_bd x hmem) 2) (sq_nonneg _)
          have hd_sq : ∀ j : Fin 3, ‖driftFun j x * (PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2 ≤
              (2 * (M_dψ + M_A)) ^ 2 * ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2 := fun j => by
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hdrift_bd j x hmem) 2) (sq_nonneg _)
          linarith [h5', hp2, hd_sq 0, hd_sq 1, hd_sq 2]
        calc ‖cgoPlaneWave ζ x‖ ^ 2 * ‖Complex.exp (ψ x)‖ ^ 2 * _
            ≤ E_β ^ 2 * E_ψ ^ 2 * _ :=
              mul_le_mul (mul_le_mul hpw heψ (sq_nonneg _) (sq_nonneg _)) hbr
                (sq_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [Set.indicator_of_notMem hmem]; positivity
    have hint_tor_l : Integrable (fun τ => (boxSetND e3 L).indicator
        (fun x => ‖magSchrodOpC A σ q vS x‖ ^ 2) (torusToBox b L_tor τ)) torusMeasure3 := by
      have hbox_i : IntegrableOn
          ((boxSetND e3 L).indicator (fun x => ‖magSchrodOpC A σ q vS x‖ ^ 2))
          (boxSet b L_tor) volume := by
        rw [IntegrableOn, integrable_indicator_iff hX, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub_box]
        exact ((hop_c.norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      have hmap_i : Integrable
          ((boxSetND e3 L).indicator (fun x => ‖magSchrodOpC A σ q vS x‖ ^ 2))
          (Measure.map (torusToBox b L_tor) torusMeasure3) := by
        rw [map_torusToBox_eq b hL_tor]; exact hbox_i.smul_measure ENNReal.ofReal_ne_top
      exact (integrable_map_measure hmap_i.aestronglyMeasurable
        (measurable_torusToBox b L_tor).aemeasurable).mp hmap_i
    have hL2_sq : ∀ g : L2Torus3, Integrable (fun τ => ‖(g : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2)
        torusMeasure3 ∧ ∫ τ, ‖(g : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 ∂torusMeasure3 = ‖g‖ ^ 2 :=
      fun g => ⟨(Lp.memLp g).norm.integrable_sq, by
        have h1 : ((∫ τ, ‖g τ‖ ^ 2 ∂torusMeasure3 : ℝ) : ℂ) = inner ℂ g g := by
          have hcast : ∫ τ, ((‖g τ‖ ^ 2 : ℝ) : ℂ) ∂torusMeasure3 =
              ((∫ τ, ‖g τ‖ ^ 2 ∂torusMeasure3 : ℝ) : ℂ) := integral_ofReal
          rw [MeasureTheory.L2.inner_def, ← hcast]
          refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          dsimp only; rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : (inner ℂ g g).re = ‖g‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
            Complex.ofReal_re]
        simpa only [Complex.ofReal_re, h2] using congrArg Complex.re h1⟩
    have hint_tor_r : Integrable (fun τ => 5 * E_β ^ 2 * E_ψ ^ 2 *
        (‖(PS f S - f : L2Torus3) τ‖ ^ 2 + M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2 +
          (2 * (M_dψ + M_A)) ^ 2 *
            ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2)) torusMeasure3 := by
      have hsum_i : Integrable (fun τ =>
          ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) torusMeasure3 := by
        simp_rw [Fin.sum_univ_three]
        exact ((hL2_sq (PS (gGrad 0) S - gGrad 0)).1.add
          (hL2_sq (PS (gGrad 1) S - gGrad 1)).1).add (hL2_sq (PS (gGrad 2) S - gGrad 2)).1
      exact (((hL2_sq (PS f S - f)).1.add
        ((hL2_sq (PS r S - r)).1.const_mul (M_pot ^ 2))).add
        (hsum_i.const_mul ((2 * (M_dψ + M_A)) ^ 2))).const_mul (5 * E_β ^ 2 * E_ψ ^ 2)
    have hmono := integral_mono_ae hint_tor_l hint_tor_r hpt_torus
    have heval_r : ∫ τ, 5 * E_β ^ 2 * E_ψ ^ 2 *
        (‖(PS f S - f : L2Torus3) τ‖ ^ 2 + M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2 +
          (2 * (M_dψ + M_A)) ^ 2 *
            ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) ∂torusMeasure3 =
        5 * E_β ^ 2 * E_ψ ^ 2 *
          (‖PS f S - f‖ ^ 2 + M_pot ^ 2 * ‖PS r S - r‖ ^ 2 +
            (2 * (M_dψ + M_A)) ^ 2 * ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2) := by
      have h01 : Integrable (fun τ => ‖(PS (gGrad 0) S - gGrad 0 : L2Torus3) τ‖ ^ 2 +
          ‖(PS (gGrad 1) S - gGrad 1 : L2Torus3) τ‖ ^ 2) torusMeasure3 :=
        (hL2_sq (PS (gGrad 0) S - gGrad 0)).1.add (hL2_sq (PS (gGrad 1) S - gGrad 1)).1
      have hsum_i : Integrable (fun τ =>
          ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) torusMeasure3 := by
        simp_rw [Fin.sum_univ_three]; exact h01.add (hL2_sq (PS (gGrad 2) S - gGrad 2)).1
      have hI_p : Integrable (fun τ =>
          M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2) torusMeasure3 :=
        (hL2_sq (PS r S - r)).1.const_mul _
      have hI_fp : Integrable (fun τ => ‖(PS f S - f : L2Torus3) τ‖ ^ 2 +
          M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2) torusMeasure3 :=
        (hL2_sq (PS f S - f)).1.add hI_p
      have hI_g : Integrable (fun τ => (2 * (M_dψ + M_A)) ^ 2 *
          ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) torusMeasure3 :=
        hsum_i.const_mul _
      rw [integral_const_mul, integral_add hI_fp hI_g,
        integral_add (hL2_sq (PS f S - f)).1 hI_p,
        integral_const_mul, integral_const_mul,
        (hL2_sq (PS f S - f)).2, (hL2_sq (PS r S - r)).2]
      have hsum_eval : ∫ τ, ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2
            ∂torusMeasure3 = ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2 := by
        simp_rw [Fin.sum_univ_three]
        rw [integral_add h01 (hL2_sq (PS (gGrad 2) S - gGrad 2)).1,
          integral_add (hL2_sq (PS (gGrad 0) S - gGrad 0)).1 (hL2_sq (PS (gGrad 1) S - gGrad 1)).1,
          (hL2_sq (PS (gGrad 0) S - gGrad 0)).2, (hL2_sq (PS (gGrad 1) S - gGrad 1)).2,
          (hL2_sq (PS (gGrad 2) S - gGrad 2)).2]
      rw [hsum_eval]
    rw [heval_r] at hmono
    have hL3 : L_tor ^ 3 ≠ 0 := (pow_pos hL_tor 3).ne'
    rw [hind_eq]
    calc ∫ x in boxSet b L_tor,
          (boxSetND e3 L).indicator (fun x => ‖magSchrodOpC A σ q vS x‖ ^ 2) x
        = L_tor ^ 3 * ((L_tor ^ 3)⁻¹ *
            ∫ x in boxSet b L_tor,
              (boxSetND e3 L).indicator (fun x => ‖magSchrodOpC A σ q vS x‖ ^ 2) x) := by
          field_simp [hL3]
      _ = L_tor ^ 3 * ∫ τ, (boxSetND e3 L).indicator
            (fun x => ‖magSchrodOpC A σ q vS x‖ ^ 2) (torusToBox b L_tor τ) ∂torusMeasure3 := by
          congr 1; rw [← smul_eq_mul, ← htor_eq]
      _ ≤ L_tor ^ 3 * (5 * E_β ^ 2 * E_ψ ^ 2 *
          (‖PS f S - f‖ ^ 2 + M_pot ^ 2 * ‖PS r S - r‖ ^ 2 +
            (2 * (M_dψ + M_A)) ^ 2 * ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring
  exact ⟨r, hr_bd, fun S => (hrem_bds S).1, fun S => (hrem_bds S).2, hvS_H1,
    ⟨B_S, hBS_tend, hres_bd⟩⟩

end GeneralPhaseFaddeevCGO

/-!
## Section 5C: Distinct-`A` Complex Alessandrini Bound & `O(s)` Asymptotic to Sun's Integral
-/

section DistinctAAlessandriniAndSunLimit

/-- Helper: general distinct-`A` real `H¹` Alessandrini identity with separate bounds
`M_A1, M_A2`. -/
lemma weakMagSchrod_alessandrini_sep_H1 {L M_A1 M_A2 M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (g h : H1CBox3 L) :
    weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h -
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h =
    magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b
        (weakMagSchrodLift hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g)
        (weakMagSchrodLift hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 h) -
      magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b
        (weakMagSchrodLift hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g)
        (weakMagSchrodLift hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 h) := by
  set u₁ := weakMagSchrodLift hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g
  set u₂ := weakMagSchrodLift hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 h
  have hs1 := (exists_unique_weakMagSchrodLift hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b
    hq₁_m hcoerc1 g).choose_spec.1
  have hs2 := (exists_unique_weakMagSchrodLift hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b
    hq₂_m hcoerc2 h).choose_spec.1
  let v1 : H10CBox3 L hL := WithLp.toLp 2
    (⟨u₁.ofLp.1 - g.ofLp.1, hs1.1.1⟩, ⟨u₁.ofLp.2 - g.ofLp.2, hs1.1.2⟩)
  let v2 : H10CBox3 L hL := WithLp.toLp 2
    (⟨u₂.ofLp.1 - h.ofLp.1, hs2.1.1⟩, ⟨u₂.ofLp.2 - h.ofLp.2, hs2.1.2⟩)
  have hu1_eq : u₁ = g + h10CToH1C L hL v1 := by
    apply WithLp.ofLp_injective
    exact Prod.ext (add_sub_cancel g.ofLp.1 u₁.ofLp.1).symm
      (add_sub_cancel g.ofLp.2 u₁.ofLp.2).symm
  have hu2_eq : u₂ = h + h10CToH1C L hL v2 := by
    apply WithLp.ofLp_injective
    exact Prod.ext (add_sub_cancel h.ofLp.1 u₂.ofLp.1).symm
      (add_sub_cancel h.ofLp.2 u₂.ofLp.2).symm
  have hB1 : weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
      magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ u₂ := by
    unfold weakMagSchrodDtN
    change magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ h = _
    have hlin := (magSchrodBilinCLM hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁).map_add h
      (h10CToH1C L hL v2)
    change magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ (h + h10CToH1C L hL v2) =
      magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ h +
      magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ (h10CToH1C L hL v2) at hlin
    have h0_1 : magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ (h10CToH1C L hL v2) = 0 :=
      hs1.2 v2
    rw [hu2_eq, hlin, h0_1, add_zero]
  have hB2 : weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h =
      magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₁ u₂ := by
    rw [weakMagSchrodDtN_eq_energy, magSchrodForm_symm, ← weakMagSchrodDtN_eq_energy]
    unfold weakMagSchrodDtN
    change magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂ g = _
    have hlin := (magSchrodBilinCLM hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂).map_add g
      (h10CToH1C L hL v1)
    change magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂ (g + h10CToH1C L hL v1) =
      magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂ g +
      magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂ (h10CToH1C L hL v1) at hlin
    have h0_2 : magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂ (h10CToH1C L hL v1) = 0 :=
      hs2.2 v1
    rw [magSchrodForm_symm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₁ u₂, hu1_eq, hlin, h0_2, add_zero]
  rw [hB1, hB2]

/-- Evaluate the complexified magnetic Schrödinger form on embedded `C¹` complex functions:
`B_{A,q}(g, h) + i B_{A,q}(g, i h) = ∫_{Q_L} (⟨(-i ∇ + A) w₁, (-i ∇ + A) w₂⟩ + q w₁ w̄₂) dx`. -/
lemma magSchrodForm_embH1Mag_cplx {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {w₁ w₂ : R3 → ℂ} (hw₁ : ContDiff ℝ 1 w₁) (hw₂ : ContDiff ℝ 1 w₂) :
    let g := embH1Mag L hL (fun x => (w₁ x).re) (fun x => (w₁ x).im)
      (Complex.reCLM.contDiff.comp hw₁) (Complex.imCLM.contDiff.comp hw₁)
    let h := embH1Mag L hL (fun x => (w₂ x).re) (fun x => (w₂ x).im)
      (Complex.reCLM.contDiff.comp hw₂) (Complex.imCLM.contDiff.comp hw₂)
    ((magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g h : ℝ) : ℂ) +
      Complex.I * ((magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g (mulI_H1C L h) : ℝ) : ℂ) =
    ∫ x in boxSetND e3 L,
      (∑ j : Fin 3, (-Complex.I * dirDeriv e3 j w₁ x + (A x j : ℂ) * w₁ x) *
        (Complex.I * conj (dirDeriv e3 j w₂ x) + (A x j : ℂ) * conj (w₂ x))) +
      (q x : ℂ) * w₁ x * conj (w₂ x) := by
  intro g h
  have hgrad_re : ∀ {w : R3 → ℂ} (_ : ContDiff ℝ 1 w) (x : R3) (j : Fin 3),
      gradVec (fun y => (w y).re) x j = (dirDeriv e3 j w x).re := fun {w} hw x j => by
    unfold gradVec dirDeriv
    have hfd := Complex.reCLM.hasFDerivAt.comp x ((hw.differentiable (by norm_num) x).hasFDerivAt)
    change (fderiv ℝ (Complex.reCLM ∘ w) x) (EuclideanSpace.single j 1) = _
    rw [hfd.fderiv]
    have hb : (EuclideanSpace.single j (1 : ℝ) : R3) = e3 j := by
      ext k; simp [e3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    rw [hb]; rfl
  have hgrad_im : ∀ {w : R3 → ℂ} (_ : ContDiff ℝ 1 w) (x : R3) (j : Fin 3),
      gradVec (fun y => (w y).im) x j = (dirDeriv e3 j w x).im := fun {w} hw x j => by
    unfold gradVec dirDeriv
    have hfd := Complex.imCLM.hasFDerivAt.comp x ((hw.differentiable (by norm_num) x).hasFDerivAt)
    change (fderiv ℝ (Complex.imCLM ∘ w) x) (EuclideanSpace.single j 1) = _
    rw [hfd.fderiv]
    have hb : (EuclideanSpace.single j (1 : ℝ) : R3) = e3 j := by
      ext k; simp [e3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    rw [hb]; rfl
  have hform_ae : ∀ (u v : H1CBox3 L) (ur ui vr vi : R3 → ℝ) (gur gui gvr gvi : R3 → Fin 3 → ℝ),
      (∀ᵐ x ∂(μBox3 L), h1ValLp L u.ofLp.1 x = ur x) →
      (∀ᵐ x ∂(μBox3 L), h1ValLp L u.ofLp.2 x = ui x) →
      (∀ᵐ x ∂(μBox3 L), h1GradLp L u.ofLp.1 x = WithLp.toLp 2 (gur x)) →
      (∀ᵐ x ∂(μBox3 L), h1GradLp L u.ofLp.2 x = WithLp.toLp 2 (gui x)) →
      (∀ᵐ x ∂(μBox3 L), h1ValLp L v.ofLp.1 x = vr x) →
      (∀ᵐ x ∂(μBox3 L), h1ValLp L v.ofLp.2 x = vi x) →
      (∀ᵐ x ∂(μBox3 L), h1GradLp L v.ofLp.1 x = WithLp.toLp 2 (gvr x)) →
      (∀ᵐ x ∂(μBox3 L), h1GradLp L v.ofLp.2 x = WithLp.toLp 2 (gvi x)) →
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v =
      ∫ x in boxSetND e3 L,
        (∑ j : Fin 3, ((gui x j + ur x * A x j) * (gvi x j + vr x * A x j) +
          (-gur x j + ui x * A x j) * (-gvr x j + vi x * A x j))) +
        q x * (ur x * vr x + ui x * vi x) := by
    intro u v ur ui vr vi gur gui gvr gvi hu1 hu2 hgu1 hgu2 hv1 hv2 hgv1 hgv2
    unfold magSchrodForm
    simp only [MeasureTheory.L2.inner_def]
    have hi1 := L2.integrable_inner (𝕜 := ℝ) (magCovReLp hMA hA_cont hA_bd u)
      (magCovReLp hMA hA_cont hA_bd v)
    have hi2 := L2.integrable_inner (𝕜 := ℝ) (magCovImLp hMA hA_cont hA_bd u)
      (magCovImLp hMA hA_cont hA_bd v)
    have hi3 := L2.integrable_inner (𝕜 := ℝ) (h1ValLp L u.ofLp.1)
      (mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1))
    have hi4 := L2.integrable_inner (𝕜 := ℝ) (h1ValLp L u.ofLp.2)
      (mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2))
    have hi12 : Integrable (fun x =>
        ⟪(magCovReLp hMA hA_cont hA_bd u) x, (magCovReLp hMA hA_cont hA_bd v) x⟫ +
        ⟪(magCovImLp hMA hA_cont hA_bd u) x, (magCovImLp hMA hA_cont hA_bd v) x⟫) (μBox3 L) :=
      hi1.add hi2
    have hi123 : Integrable (fun x =>
        ⟪(magCovReLp hMA hA_cont hA_bd u) x, (magCovReLp hMA hA_cont hA_bd v) x⟫ +
        ⟪(magCovImLp hMA hA_cont hA_bd u) x, (magCovImLp hMA hA_cont hA_bd v) x⟫ +
        ⟪(h1ValLp L u.ofLp.1) x, (mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)) x⟫)
        (μBox3 L) := hi12.add hi3
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_add hi123 hi4]
    refine integral_congr_ae ?_
    have hre_ae : ∀ (w : H1CBox3 L) (wr : R3 → ℝ) (gwi : R3 → Fin 3 → ℝ),
        (∀ᵐ x ∂(μBox3 L), h1ValLp L w.ofLp.1 x = wr x) →
        (∀ᵐ x ∂(μBox3 L), h1GradLp L w.ofLp.2 x = WithLp.toLp 2 (gwi x)) →
        ∀ᵐ x ∂(μBox3 L), (magCovReLp hMA hA_cont hA_bd w) x =
          WithLp.toLp 2 (gwi x) + wr x • A x := fun w wr gwi h1 h2 => by
      filter_upwards [Lp.coeFn_add (h1GradLp L w.ofLp.2)
          (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L w.ofLp.1)),
        mulVecFieldLp_coeFn hMA hA_cont hA_bd (h1ValLp L w.ofLp.1), h1, h2] with x ha hm hv hg
      change (h1GradLp L w.ofLp.2 + mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L w.ofLp.1)) x = _
      rw [ha, Pi.add_apply, hm, hv, hg]
    have him_ae : ∀ (w : H1CBox3 L) (wi : R3 → ℝ) (gwr : R3 → Fin 3 → ℝ),
        (∀ᵐ x ∂(μBox3 L), h1ValLp L w.ofLp.2 x = wi x) →
        (∀ᵐ x ∂(μBox3 L), h1GradLp L w.ofLp.1 x = WithLp.toLp 2 (gwr x)) →
        ∀ᵐ x ∂(μBox3 L), (magCovImLp hMA hA_cont hA_bd w) x =
          -WithLp.toLp 2 (gwr x) + wi x • A x := fun w wi gwr h1 h2 => by
      filter_upwards [Lp.coeFn_add (-(h1GradLp L w.ofLp.1))
          (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L w.ofLp.2)),
        Lp.coeFn_neg (h1GradLp L w.ofLp.1),
        mulVecFieldLp_coeFn hMA hA_cont hA_bd (h1ValLp L w.ofLp.2), h1, h2] with x ha hn hm hv hg
      change (-(h1GradLp L w.ofLp.1) + mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L w.ofLp.2)) x = _
      rw [ha, Pi.add_apply, hn, Pi.neg_apply, hm, hv, hg]
    filter_upwards [hre_ae u ur gui hu1 hgu2, him_ae u ui gur hu2 hgu1,
      hre_ae v vr gvi hv1 hgv2, him_ae v vi gvr hv2 hgv1, hu1, hu2, hv1, hv2,
      mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L v.ofLp.1),
      mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)] with
        x hru hiu hrv hiv hu1x hu2x hv1x hv2x hqv1 hqv2
    rw [hru, hiu, hrv, hiv, hqv1, hqv2, hu1x, hu2x, hv1x, hv2x]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_add_distrib]
    have hsum : ∑ j : Fin 3,
        ((gvi x j + vr x * A x j) * (gui x j + ur x * A x j) +
         (-gvr x j + vi x * A x j) * (-gur x j + ui x * A x j)) =
        ∑ j : Fin 3,
        ((gui x j + ur x * A x j) * (gvi x j + vr x * A x j) +
         (-gur x j + ui x * A x j) * (-gvr x j + vi x * A x j)) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; ring
  have hg_v1 := h1ValLp_embH1_coeFn L hL (fun x => (w₁ x).re) (Complex.reCLM.contDiff.comp hw₁)
  have hg_v2 := h1ValLp_embH1_coeFn L hL (fun x => (w₁ x).im) (Complex.imCLM.contDiff.comp hw₁)
  have hg_g1 : ∀ᵐ x ∂(μBox3 L), h1GradLp L g.ofLp.1 x =
      WithLp.toLp 2 (fun j => (dirDeriv e3 j w₁ x).re) :=
    (h1GradLp_embH1_coeFn L hL (fun x => (w₁ x).re) (Complex.reCLM.contDiff.comp hw₁)).mono
      fun x hx => by
        change h1GradLp L (embH1 L hL (fun x => (w₁ x).re)
          (Complex.reCLM.contDiff.comp hw₁)) x = _
        rw [hx]; ext j; exact hgrad_re hw₁ x j
  have hg_g2 : ∀ᵐ x ∂(μBox3 L), h1GradLp L g.ofLp.2 x =
      WithLp.toLp 2 (fun j => (dirDeriv e3 j w₁ x).im) :=
    (h1GradLp_embH1_coeFn L hL (fun x => (w₁ x).im) (Complex.imCLM.contDiff.comp hw₁)).mono
      fun x hx => by
        change h1GradLp L (embH1 L hL (fun x => (w₁ x).im)
          (Complex.imCLM.contDiff.comp hw₁)) x = _
        rw [hx]; ext j; exact hgrad_im hw₁ x j
  have hh_v1 := h1ValLp_embH1_coeFn L hL (fun x => (w₂ x).re) (Complex.reCLM.contDiff.comp hw₂)
  have hh_v2 := h1ValLp_embH1_coeFn L hL (fun x => (w₂ x).im) (Complex.imCLM.contDiff.comp hw₂)
  have hh_g1 : ∀ᵐ x ∂(μBox3 L), h1GradLp L h.ofLp.1 x =
      WithLp.toLp 2 (fun j => (dirDeriv e3 j w₂ x).re) :=
    (h1GradLp_embH1_coeFn L hL (fun x => (w₂ x).re) (Complex.reCLM.contDiff.comp hw₂)).mono
      fun x hx => by
        change h1GradLp L (embH1 L hL (fun x => (w₂ x).re)
          (Complex.reCLM.contDiff.comp hw₂)) x = _
        rw [hx]; ext j; exact hgrad_re hw₂ x j
  have hh_g2 : ∀ᵐ x ∂(μBox3 L), h1GradLp L h.ofLp.2 x =
      WithLp.toLp 2 (fun j => (dirDeriv e3 j w₂ x).im) :=
    (h1GradLp_embH1_coeFn L hL (fun x => (w₂ x).im) (Complex.imCLM.contDiff.comp hw₂)).mono
      fun x hx => by
        change h1GradLp L (embH1 L hL (fun x => (w₂ x).im)
          (Complex.imCLM.contDiff.comp hw₂)) x = _
        rw [hx]; ext j; exact hgrad_im hw₂ x j
  have hih_v1 : ∀ᵐ x ∂(μBox3 L), h1ValLp L (mulI_H1C L h).ofLp.1 x = -(w₂ x).im := by
    have heq : h1ValLp L (mulI_H1C L h).ofLp.1 = -h1ValLp L h.ofLp.2 := map_neg (h1ValLp L) h.ofLp.2
    filter_upwards [Lp.coeFn_neg (h1ValLp L h.ofLp.2), hh_v2] with x hn hv
    rw [heq, hn, Pi.neg_apply]
    change -(h1ValLp L (embH1 L hL (fun x => (w₂ x).im)
      (Complex.imCLM.contDiff.comp hw₂)) x) = _
    rw [hv]
  have hih_g1 : ∀ᵐ x ∂(μBox3 L), h1GradLp L (mulI_H1C L h).ofLp.1 x =
      WithLp.toLp 2 (fun j => -(dirDeriv e3 j w₂ x).im) := by
    have heq : h1GradLp L (mulI_H1C L h).ofLp.1 = -h1GradLp L h.ofLp.2 :=
      map_neg (h1GradLp L) h.ofLp.2
    filter_upwards [Lp.coeFn_neg (h1GradLp L h.ofLp.2), hh_g2] with x hn hg
    rw [heq, hn, Pi.neg_apply, hg]; ext j; simp
  have hre_val := hform_ae g h (fun x => (w₁ x).re) (fun x => (w₁ x).im)
    (fun x => (w₂ x).re) (fun x => (w₂ x).im)
    (fun x j => (dirDeriv e3 j w₁ x).re) (fun x j => (dirDeriv e3 j w₁ x).im)
    (fun x j => (dirDeriv e3 j w₂ x).re) (fun x j => (dirDeriv e3 j w₂ x).im)
    hg_v1 hg_v2 hg_g1 hg_g2 hh_v1 hh_v2 hh_g1 hh_g2
  have him_val := hform_ae g (mulI_H1C L h) (fun x => (w₁ x).re) (fun x => (w₁ x).im)
    (fun x => -(w₂ x).im) (fun x => (w₂ x).re)
    (fun x j => (dirDeriv e3 j w₁ x).re) (fun x j => (dirDeriv e3 j w₁ x).im)
    (fun x j => -(dirDeriv e3 j w₂ x).im) (fun x j => (dirDeriv e3 j w₂ x).re)
    hg_v1 hg_v2 hg_g1 hg_g2 hih_v1 hh_v1 hih_g1 hh_g1
  have hint_c : Continuous (fun x : R3 =>
      (∑ j : Fin 3, (-Complex.I * dirDeriv e3 j w₁ x + (A x j : ℂ) * w₁ x) *
        (Complex.I * conj (dirDeriv e3 j w₂ x) + (A x j : ℂ) * conj (w₂ x))) +
      (q x : ℂ) * w₁ x * conj (w₂ x)) := by
    have hd1 : ∀ j : Fin 3, Continuous (dirDeriv e3 j w₁) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp (hw₁.continuous_fderiv (by norm_num))
    have hd2 : ∀ j : Fin 3, Continuous (dirDeriv e3 j w₂) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp (hw₂.continuous_fderiv (by norm_num))
    have hAj : ∀ j : Fin 3, Continuous (fun x => (A x j : ℂ)) := fun j =>
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp hA_cont)
    exact (mfr_cont_finset_sum _ fun j _ =>
      ((continuous_const.mul (hd1 j)).add ((hAj j).mul hw₁.continuous)).mul
      ((continuous_const.mul (Complex.continuous_conj.comp (hd2 j))).add
        ((hAj j).mul (Complex.continuous_conj.comp hw₂.continuous)))).add
      (((Complex.continuous_ofReal.comp hq_cont).mul hw₁.continuous).mul
        (Complex.continuous_conj.comp hw₂.continuous))
  have hint : IntegrableOn (fun x : R3 =>
      (∑ j : Fin 3, (-Complex.I * dirDeriv e3 j w₁ x + (A x j : ℂ) * w₁ x) *
        (Complex.I * conj (dirDeriv e3 j w₂ x) + (A x j : ℂ) * conj (w₂ x))) +
      (q x : ℂ) * w₁ x * conj (w₂ x)) (boxSetND e3 L) volume :=
    (hint_c.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [hre_val, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    rw [Complex.reCLM_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add]
    rw [him_val, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    rw [Complex.imCLM_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · ring

/-- **General Distinct-`A` Nonlinear Complex Alessandrini-Quasimode Bound (NO Equal-Curl!):**
Given ONLY equal realizable weak `H¹` magnetic DtN maps
`weakMagSchrodDtN (A₁, q₁) = weakMagSchrodDtN (A₂, q₂)`
for ANY two `C¹` magnetic potentials `A₁, A₂` and continuous coercive `q₁, q₂`, and ANY two `C²`
complex quasimodes `w₁, w₂`:
`‖∫_{Q_L} (∑_j (-i ΔA_j ∂_j w₁ w̄₂ + i ΔA_j w₁ ∂_j w̄₂) + (|A₁|² - |A₂|² + q₁ - q₂) w₁ w̄₂) dx‖`
`≤ 2 * (M_B1 + M_B2) * (E₁ ‖h‖ + ‖g‖ E₂ + E₁ E₂)`! -/
theorem weakMagSchrod_general_complex_alessandrini_quasimode_3D
    {L M_A1 M_A2 M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : ∀ g h : H1CBox3 L,
      weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h)
    {w₁ w₂ : R3 → ℂ} (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂) :
    let w1r : R3 → ℝ := fun x => (w₁ x).re
    let w1i : R3 → ℝ := fun x => (w₁ x).im
    let w2r : R3 → ℝ := fun x => (w₂ x).re
    let w2i : R3 → ℝ := fun x => (w₂ x).im
    let g := embH1Mag L hL w1r w1i ((Complex.reCLM.contDiff.comp hw₁).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw₁).of_le (by norm_num))
    let h := embH1Mag L hL w2r w2i ((Complex.reCLM.contDiff.comp hw₂).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw₂).of_le (by norm_num))
    let E₁ := (1 / magCoercConst L M_A1 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ w₁ x‖ ^ 2)
    let E₂ := (1 / magCoercConst L M_A2 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ 1 q₂ w₂ x‖ ^ 2)
    let M_B := (2 * (1 + M_A1) ^ 2 + M_q + 1) + (2 * (1 + M_A2) ^ 2 + M_q + 1)
    ‖∫ x in boxSetND e3 L,
      (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j w₁ x * conj (w₂ x) +
        Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * w₁ x * conj (dirDeriv e3 j w₂ x))) +
      (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * w₁ x * conj (w₂ x))‖ ≤
      2 * M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
  intro w1r w1i w2r w2i g h E₁ E₂ M_B
  have hw1r : ContDiff ℝ 2 w1r := Complex.reCLM.contDiff.comp hw₁
  have hw1i : ContDiff ℝ 2 w1i := Complex.imCLM.contDiff.comp hw₁
  have hw2r : ContDiff ℝ 2 w2r := Complex.reCLM.contDiff.comp hw₂
  have hw2i : ContDiff ℝ 2 w2i := Complex.imCLM.contDiff.comp hw₂
  set u₁ := weakMagSchrodLift hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g
  set u₂ := weakMagSchrodLift hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 h
  have hE1 : ‖g - u₁‖ ≤ E₁ := by
    have hraw := weakMagSchrod_quasimode_H1_error hL hMA1 hMq hA₁_cd hA₁_c hA₁_b hq₁_c hq₁_b
      hq₁_m hcoerc1 hw1r hw1i
    have hpt : ∀ x : R3, (magSchrodOpRe A₁ q₁ w1r w1i x) ^ 2 +
        (magSchrodOpIm A₁ q₁ w1r w1i x) ^ 2 = ‖magSchrodOpC A₁ 1 q₁ w₁ x‖ ^ 2 := fun x =>
      magSchrodOpRe_Im_norm_sq_eq hA₁_cd hw₁ x
    simp_rw [hpt] at hraw; exact hraw
  have hE2 : ‖h - u₂‖ ≤ E₂ := by
    have hraw := weakMagSchrod_quasimode_H1_error hL hMA2 hMq hA₂_cd hA₂_c hA₂_b hq₂_c hq₂_b
      hq₂_m hcoerc2 hw2r hw2i
    have hpt : ∀ x : R3, (magSchrodOpRe A₂ q₂ w2r w2i x) ^ 2 +
        (magSchrodOpIm A₂ q₂ w2r w2i x) ^ 2 = ‖magSchrodOpC A₂ 1 q₂ w₂ x‖ ^ 2 := fun x =>
      magSchrodOpRe_Im_norm_sq_eq hA₂_cd hw₂ x
    simp_rw [hpt] at hraw; exact hraw
  set D : H1CBox3 L →L[ℝ] H1CBox3 L →L[ℝ] ℝ :=
    magSchrodBilinCLM hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b -
    magSchrodBilinCLM hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b
  have hD_bd : ∀ a b : H1CBox3 L, |D a b| ≤ M_B * ‖a‖ * ‖b‖ := fun a b => by
    change |magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a b -
      magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b a b| ≤ M_B * ‖a‖ * ‖b‖
    have h1 := magSchrodForm_bound hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a b
    have h2 := magSchrodForm_bound hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b a b
    have htri := abs_sub (magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a b)
      (magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b a b)
    dsimp only [M_B]; linarith
  have hD_u : D u₁ u₂ = 0 := by
    have ha := weakMagSchrod_alessandrini_sep_H1 hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 g h
    rw [heq g h, sub_self] at ha
    exact ha.symm
  have hD_ui : D u₁ (mulI_H1C L u₂) = 0 := by
    have ha := weakMagSchrod_alessandrini_sep_H1 hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 g (mulI_H1C L h)
    rw [heq g (mulI_H1C L h), sub_self,
      weakMagSchrodLift_mulI hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 h] at ha
    exact ha.symm
  have hreal_bound : ∀ (v₂ w₂' : H1CBox3 L), D u₁ v₂ = 0 → ‖w₂' - v₂‖ ≤ E₂ → ‖w₂'‖ = ‖h‖ →
      |D g w₂'| ≤ M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
    intro v₂ w₂' hDv hEv hnw
    have hdecomp : D g w₂' = D (g - u₁) w₂' + D g (w₂' - v₂) - D (g - u₁) (w₂' - v₂) + D u₁ v₂ := by
      simp only [map_sub, sub_apply]; ring
    rw [hdecomp, hDv, add_zero]
    have h1 : |D (g - u₁) w₂'| ≤ M_B * E₁ * ‖h‖ := by
      refine (hD_bd (g - u₁) w₂').trans ?_
      rw [hnw]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE1 (by dsimp only [M_B]; positivity)) (norm_nonneg h)
    have h2 : |D g (w₂' - v₂)| ≤ M_B * ‖g‖ * E₂ :=
      (hD_bd g (w₂' - v₂)).trans
        (mul_le_mul_of_nonneg_left hEv
          (mul_nonneg (by dsimp only [M_B]; positivity) (norm_nonneg g)))
    have h3 : |D (g - u₁) (w₂' - v₂)| ≤ M_B * E₁ * E₂ := by
      have hMB_nn : 0 ≤ M_B := by dsimp only [M_B]; positivity
      have hE1_nn : 0 ≤ E₁ := le_trans (norm_nonneg _) hE1
      exact (hD_bd (g - u₁) (w₂' - v₂)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hMB_nn) hEv (norm_nonneg _)
          (mul_nonneg hMB_nn hE1_nn))
    have ht1 := abs_sub (D (g - u₁) w₂' + D g (w₂' - v₂)) (D (g - u₁) (w₂' - v₂))
    have ht2 := abs_add_le (D (g - u₁) w₂') (D g (w₂' - v₂))
    linarith
  have hmulI_norm : ∀ z : H1CBox3 L, ‖mulI_H1C L z‖ = ‖z‖ := fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1C_norm_sq, h1C_norm_sq]
    change ‖-z.ofLp.2‖ ^ 2 + ‖z.ofLp.1‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2
    rw [norm_neg]; ring
  have hD_re_le : |D g h| ≤ M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) :=
    hreal_bound u₂ h hD_u hE2 rfl
  have hD_im_le : |D g (mulI_H1C L h)| ≤ M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
    refine hreal_bound (mulI_H1C L u₂) (mulI_H1C L h) hD_ui ?_ (hmulI_norm h)
    rw [← (mulI_H1C L).map_sub, hmulI_norm]; exact hE2
  have hcplx_eq : ((D g h : ℝ) : ℂ) + Complex.I * ((D g (mulI_H1C L h) : ℝ) : ℂ) =
      ∫ x in boxSetND e3 L,
        (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j w₁ x * conj (w₂ x) +
          Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * w₁ x * conj (dirDeriv e3 j w₂ x))) +
        (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * w₁ x * conj (w₂ x)) := by
    have h1 := magSchrodForm_embH1Mag_cplx hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b
      (hw₁.of_le (by norm_num)) (hw₂.of_le (by norm_num))
    have h2 := magSchrodForm_embH1Mag_cplx hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b
      (hw₁.of_le (by norm_num)) (hw₂.of_le (by norm_num))
    have hsub_lhs : ((D g h : ℝ) : ℂ) + Complex.I * ((D g (mulI_H1C L h) : ℝ) : ℂ) =
        (((magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b g h : ℝ) : ℂ) +
          Complex.I * ((magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b g (mulI_H1C L h) : ℝ) : ℂ)) -
        (((magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b g h : ℝ) : ℂ) +
          Complex.I *
            ((magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b g (mulI_H1C L h) : ℝ) : ℂ)) := by
      change ((magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b g h -
          magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b g h : ℝ) : ℂ) +
        Complex.I * ((magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b g (mulI_H1C L h) -
          magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b g (mulI_H1C L h) : ℝ) : ℂ) = _
      push_cast; ring
    rw [hsub_lhs, h1, h2]
    have hint_k : ∀ {A : R3 → EuclideanSpace ℝ (Fin 3)} {q : R3 → ℝ},
        Continuous A → Continuous q →
        IntegrableOn (fun x : R3 =>
          (∑ j : Fin 3, (-Complex.I * dirDeriv e3 j w₁ x + (A x j : ℂ) * w₁ x) *
            (Complex.I * conj (dirDeriv e3 j w₂ x) + (A x j : ℂ) * conj (w₂ x))) +
          (q x : ℂ) * w₁ x * conj (w₂ x)) (boxSetND e3 L) volume := fun {A q} hAc hqc => by
      have hd1 : ∀ j : Fin 3, Continuous (dirDeriv e3 j w₁) := fun j =>
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hw₁.continuous_fderiv (by norm_num))
      have hd2 : ∀ j : Fin 3, Continuous (dirDeriv e3 j w₂) := fun j =>
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hw₂.continuous_fderiv (by norm_num))
      have hAj : ∀ j : Fin 3, Continuous (fun x => (A x j : ℂ)) := fun j =>
        Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp hAc)
      have hc : Continuous (fun x : R3 =>
          (∑ j : Fin 3, (-Complex.I * dirDeriv e3 j w₁ x + (A x j : ℂ) * w₁ x) *
            (Complex.I * conj (dirDeriv e3 j w₂ x) + (A x j : ℂ) * conj (w₂ x))) +
          (q x : ℂ) * w₁ x * conj (w₂ x)) :=
        (mfr_cont_finset_sum _ fun j _ =>
          ((continuous_const.mul (hd1 j)).add ((hAj j).mul hw₁.continuous)).mul
          ((continuous_const.mul (Complex.continuous_conj.comp (hd2 j))).add
            ((hAj j).mul (Complex.continuous_conj.comp hw₂.continuous)))).add
          (((Complex.continuous_ofReal.comp hqc).mul hw₁.continuous).mul
            (Complex.continuous_conj.comp hw₂.continuous))
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    rw [← integral_sub (hint_k hA₁_c hq₁_c) (hint_k hA₂_c hq₂_c)]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    have hnormA : ∀ A : R3 → EuclideanSpace ℝ (Fin 3),
        ((‖A x‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin 3, ((A x j : ℂ) * (A x j : ℂ)) := fun A => by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Real.norm_eq_abs, sq]
    rw [show ((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) =
        ((‖A₁ x‖ ^ 2 : ℝ) : ℂ) - ((‖A₂ x‖ ^ 2 : ℝ) : ℂ) + (q₁ x : ℂ) - (q₂ x : ℂ) by
        push_cast; ring]
    rw [hnormA A₁, hnormA A₂]
    have hsum_sub :
        (∑ j : Fin 3, (-Complex.I * dirDeriv e3 j w₁ x + (A₁ x j : ℂ) * w₁ x) *
          (Complex.I * conj (dirDeriv e3 j w₂ x) + (A₁ x j : ℂ) * conj (w₂ x))) -
        (∑ j : Fin 3, (-Complex.I * dirDeriv e3 j w₁ x + (A₂ x j : ℂ) * w₁ x) *
          (Complex.I * conj (dirDeriv e3 j w₂ x) + (A₂ x j : ℂ) * conj (w₂ x))) =
        (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j w₁ x * conj (w₂ x) +
          Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * w₁ x * conj (dirDeriv e3 j w₂ x))) +
        ((∑ j : Fin 3, (A₁ x j : ℂ) * (A₁ x j : ℂ)) - (∑ j : Fin 3, (A₂ x j : ℂ) * (A₂ x j : ℂ))) *
          w₁ x * conj (w₂ x) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    linear_combination hsum_sub
  rw [← hcplx_eq]
  have htri := mfr_norm_add_I_mul_real_le (D g h) (D g (mulI_H1C L h))
  linarith

end DistinctAAlessandriniAndSunLimit

/-!
## Section 5D: `O(s)` Polar-Cauchy CGO Asymptotic → Sun's Integral = 0 → `curl3D A₁ = curl3D A₂`
-/

section PolarCauchyCGOSunLimitAndRecovery

/-- Cyclic basis permutation `permBasis3 B` putting `B 2` at index `0`, `B 0` at index `1`,
and `B 1` at index `2` (so `ζ.im = (-σ * β) • (permBasis3 B 2)` satisfies `FaddeevAdmissible`). -/
noncomputable def permBasis3 (B : OrthonormalBasis (Fin 3) ℝ R3) :
    OrthonormalBasis (Fin 3) ℝ R3 :=
  B.reindex (Equiv.swap (0 : Fin 3) 2 |>.trans (Equiv.swap 1 2))

lemma permBasis3_apply (B : OrthonormalBasis (Fin 3) ℝ R3) :
    permBasis3 B 0 = B 2 ∧ permBasis3 B 1 = B 0 ∧ permBasis3 B 2 = B 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [permBasis3, Equiv.swap_apply_def]

lemma mfr_muA_c2_bounds {L M_A M_dA M_ddA : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A)
    (B : OrthonormalBasis (Fin 3) ℝ R3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j))
    (hA_s : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    (hA_b : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    (hdA_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A y j) x| ≤ M_dA)
    (hddA_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A y j)) x| ≤ M_ddA) :
    let μA : R3 → ℂ := fun x => (⟪A x, B 0⟫ : ℂ) - Complex.I * (⟪A x, B 1⟫ : ℂ)
    ContDiff ℝ 2 μA ∧ (∀ x, x ∉ boxSetND e3 L → μA x = 0) ∧
    (∀ x ∈ closedBox3 L, ‖μA x‖ ≤ Real.sqrt 2 * M_A) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j μA x‖ ≤ 3 * Real.sqrt 2 * M_dA) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L,
      ‖dirDeriv b j (dirDeriv b j μA) x‖ ≤ 9 * Real.sqrt 2 * M_ddA) := by
  intro μA
  have hMdA : 0 ≤ M_dA := le_trans (abs_nonneg _) (hdA_b 0 0 0 (mfr_zero_mem_closedBox3 hL))
  have hMddA : 0 ≤ M_ddA := le_trans (abs_nonneg _) (hddA_b 0 0 0 0 (mfr_zero_mem_closedBox3 hL))
  have hdot_cd : ∀ v : R3, ContDiff ℝ 2 (fun x => ⟪A x, v⟫) := fun v => by
    have heq : (fun x => ⟪A x, v⟫) = fun x => ∑ j : Fin 3, A x j * v j := funext fun x => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    rw [heq]; exact ContDiff.sum fun j _ => (hA_cd j).mul contDiff_const
  have hμ_cd : ContDiff ℝ 2 μA :=
    (Complex.ofRealCLM.contDiff.comp (hdot_cd (B 0))).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hdot_cd (B 1))))
  have hμ_supp : ∀ x, x ∉ boxSetND e3 L → μA x = 0 := fun x hx => by
    dsimp only [μA]; rw [hA_s x hx]; simp
  have hμ_bd : ∀ x ∈ closedBox3 L, ‖μA x‖ ≤ Real.sqrt 2 * M_A := fun x hx => by
    have hsq : ‖μA x‖ ^ 2 = ⟪A x, B 0⟫ ^ 2 + ⟪A x, B 1⟫ ^ 2 := by
      dsimp only [μA]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h0 : |⟪A x, B 0⟫| ≤ M_A := by
      have h := abs_real_inner_le_norm (A x) (B 0); rw [B.orthonormal.1 0, mul_one] at h
      exact h.trans (hA_b x hx)
    have h1 : |⟪A x, B 1⟫| ≤ M_A := by
      have h := abs_real_inner_le_norm (A x) (B 1); rw [B.orthonormal.1 1, mul_one] at h
      exact h.trans (hA_b x hx)
    have hsq_le : ‖μA x‖ ^ 2 ≤ (Real.sqrt 2 * M_A) ^ 2 := by
      rw [hsq, mul_pow, Real.sq_sqrt (by norm_num)]
      have h0' : ⟪A x, B 0⟫ ^ 2 ≤ M_A ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪A x, B 0⟫]
      have h1' : ⟪A x, B 1⟫ ^ 2 ≤ M_A ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪A x, B 1⟫]
      linarith
    have hnn : 0 ≤ Real.sqrt 2 * M_A := by positivity
    nlinarith [norm_nonneg (μA x)]
  have hdir_dot : ∀ (v w : R3) (x : R3),
      fderiv ℝ (fun y => ⟪A y, v⟫) x w =
        ∑ k : Fin 3, w k * ∑ j : Fin 3, dirDerivR e3 k (fun y => A y j) x * v j := fun v w x => by
    have heq : (fun y => ⟪A y, v⟫) = fun y => ∑ j : Fin 3, v j * A y j := funext fun y => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    rw [heq]
    have hfd : HasFDerivAt (fun y => ∑ j : Fin 3, v j * A y j)
        (∑ j : Fin 3, v j • fderiv ℝ (fun y => A y j) x) x := by
      have h := HasFDerivAt.fun_sum (u := Finset.univ)
        (A := fun j y => v j * A y j) (A' := fun j => v j • fderiv ℝ (fun y => A y j) x)
        fun j _ => ((hA_cd j).differentiable (by norm_num) x).hasFDerivAt.const_mul (v j)
      simpa using h
    rw [hfd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    have hw_exp : ∀ j : Fin 3, fderiv ℝ (fun y => A y j) x w =
        ∑ k : Fin 3, w k * dirDerivR e3 k (fun y => A y j) x := fun j => by
      conv_lhs => rw [← e3.sum_repr' w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]; congr 1
      simp [e3, EuclideanSpace.inner_single_left]
    simp_rw [hw_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by
      refine Finset.sum_congr rfl fun j _ => by ring
  have hdir_dot_bd : ∀ (v w : R3), ‖v‖ = 1 → ‖w‖ = 1 → ∀ x ∈ closedBox3 L,
      |fderiv ℝ (fun y => ⟪A y, v⟫) x w| ≤ 3 * M_dA := fun v w hv hw x hx => by
    rw [hdir_dot v w x]
    have hvw : ∀ k j : Fin 3, |w k| ≤ 1 ∧ |v j| ≤ 1 := fun k j =>
      ⟨by have h := PiLp.norm_apply_le w k; rw [Real.norm_eq_abs, hw] at h; exact h,
       by have h := PiLp.norm_apply_le v j; rw [Real.norm_eq_abs, hv] at h; exact h⟩
    have hterm : ∀ k : Fin 3, |w k * ∑ j : Fin 3, dirDerivR e3 k (fun y => A y j) x * v j| ≤
        |w k| * (∑ j : Fin 3, M_dA * |v j|) := fun k => by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdA_b j k x hx) (abs_nonneg _)
    have hcs_v : ∑ j : Fin 3, |v j| ≤ Real.sqrt 3 := by
      have hsq : (∑ j : Fin 3, |v j|) ^ 2 ≤ 3 * ∑ j : Fin 3, |v j| ^ 2 := by
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 0| - |v 2|), sq_nonneg (|v 1| - |v 2|)]
      have hv2 : ∑ j : Fin 3, |v j| ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq v; rw [hv, one_pow] at h
        simpa [Real.norm_eq_abs] using h.symm
      rw [hv2, mul_one] at hsq
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3,
        Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (v j))]
    have hcs_w : ∑ k : Fin 3, |w k| ≤ Real.sqrt 3 := by
      have hsq : (∑ k : Fin 3, |w k|) ^ 2 ≤ 3 * ∑ k : Fin 3, |w k| ^ 2 := by
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (|w 0| - |w 1|), sq_nonneg (|w 0| - |w 2|), sq_nonneg (|w 1| - |w 2|)]
      have hw2 : ∑ k : Fin 3, |w k| ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq w; rw [hw, one_pow] at h
        simpa [Real.norm_eq_abs] using h.symm
      rw [hw2, mul_one] at hsq
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3,
        Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (w k))]
    calc |∑ k : Fin 3, w k * ∑ j : Fin 3, dirDerivR e3 k (fun y => A y j) x * v j|
        ≤ ∑ k : Fin 3, |w k| * (∑ j : Fin 3, M_dA * |v j|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hterm k)
      _ = (∑ k : Fin 3, |w k|) * (M_dA * ∑ j : Fin 3, |v j|) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Real.sqrt 3 * (M_dA * Real.sqrt 3) :=
          mul_le_mul hcs_w (mul_le_mul_of_nonneg_left hcs_v hMdA)
            (mul_nonneg hMdA (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Real.sqrt_nonneg 3)
      _ = 3 * M_dA := by
          calc Real.sqrt 3 * (M_dA * Real.sqrt 3)
              = M_dA * (Real.sqrt 3 * Real.sqrt 3) := by ring
            _ = M_dA * 3 := by rw [Real.mul_self_sqrt (by norm_num)]
            _ = 3 * M_dA := by ring
  have hdir_μ : ∀ j x, dirDeriv b j μA x =
      ((fderiv ℝ (fun y => ⟪A y, B 0⟫) x (b j) : ℝ) : ℂ) -
      Complex.I * ((fderiv ℝ (fun y => ⟪A y, B 1⟫) x (b j) : ℝ) : ℂ) := fun j x => by
    unfold dirDeriv μA
    have h0 := (Complex.ofRealCLM.hasFDerivAt.comp x
      ((hdot_cd (B 0)).differentiable (by norm_num) x).hasFDerivAt)
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x
      ((hdot_cd (B 1)).differentiable (by norm_num) x).hasFDerivAt).const_mul Complex.I
    change fderiv ℝ ((Complex.ofRealCLM ∘ fun y => ⟪A y, B 0⟫) -
      fun y => Complex.I * (Complex.ofRealCLM ∘ fun y => ⟪A y, B 1⟫) y) x (b j) = _
    rw [(h0.sub h1).fderiv]
    simp [sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hdμ_bd : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j μA x‖ ≤ 3 * Real.sqrt 2 * M_dA := by
    intro j x hx
    rw [hdir_μ j x]
    have hsq : ‖((fderiv ℝ (fun y => ⟪A y, B 0⟫) x (b j) : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ (fun y => ⟪A y, B 1⟫) x (b j) : ℝ) : ℂ)‖ ^ 2 =
        (fderiv ℝ (fun y => ⟪A y, B 0⟫) x (b j)) ^ 2 +
        (fderiv ℝ (fun y => ⟪A y, B 1⟫) x (b j)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h0 := hdir_dot_bd (B 0) (b j) (B.orthonormal.1 0) (b.orthonormal.1 j) x hx
    have h1 := hdir_dot_bd (B 1) (b j) (B.orthonormal.1 1) (b.orthonormal.1 j) x hx
    have hsq_le : ‖((fderiv ℝ (fun y => ⟪A y, B 0⟫) x (b j) : ℝ) : ℂ) -
        Complex.I * ((fderiv ℝ (fun y => ⟪A y, B 1⟫) x (b j) : ℝ) : ℂ)‖ ^ 2 ≤
        (3 * Real.sqrt 2 * M_dA) ^ 2 := by
      rw [hsq]
      have h0' : (fderiv ℝ (fun y => ⟪A y, B 0⟫) x (b j)) ^ 2 ≤ (3 * M_dA) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (fderiv ℝ (fun y => ⟪A y, B 0⟫) x (b j))]
      have h1' : (fderiv ℝ (fun y => ⟪A y, B 1⟫) x (b j)) ^ 2 ≤ (3 * M_dA) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (fderiv ℝ (fun y => ⟪A y, B 1⟫) x (b j))]
      have h2 : (3 * Real.sqrt 2 * M_dA) ^ 2 = 2 * (3 * M_dA) ^ 2 := by
        have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [show (3 * Real.sqrt 2 * M_dA) ^ 2 = (Real.sqrt 2) ^ 2 * (3 * M_dA) ^ 2 by ring]
      linarith
    have hnn : 0 ≤ 3 * Real.sqrt 2 * M_dA := by positivity
    nlinarith [norm_nonneg (((fderiv ℝ (fun y => ⟪A y, B 0⟫) x (b j) : ℝ) : ℂ) -
      Complex.I * ((fderiv ℝ (fun y => ⟪A y, B 1⟫) x (b j) : ℝ) : ℂ))]
  have hddμ_bd : ∀ j : Fin 3, ∀ x ∈ closedBox3 L,
      ‖dirDeriv b j (dirDeriv b j μA) x‖ ≤ 9 * Real.sqrt 2 * M_ddA := by
    intro j x hx
    have hdir2_dot : ∀ (v : R3), ‖v‖ = 1 →
        |fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, v⟫) y (b j)) x (b j)| ≤ 9 * M_ddA := by
      intro v hv
      have heq1 : (fun y => fderiv ℝ (fun z => ⟪A z, v⟫) y (b j)) =
          fun y => ∑ k : Fin 3, ∑ l : Fin 3,
            (b j k * v l) * dirDerivR e3 k (fun z => A z l) y := funext fun y => by
        rw [hdir_dot v (b j) y]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [heq1]
      have hcd1_kl : ∀ k l : Fin 3, ContDiff ℝ 1 (dirDerivR e3 k (fun z => A z l)) := fun k l =>
        (ContinuousLinearMap.apply ℝ ℝ (e3 k)).contDiff.comp
          ((hA_cd l).fderiv_right (m := 1) (by norm_num))
      have hfd : HasFDerivAt
          (fun y => ∑ k : Fin 3, ∑ l : Fin 3, (b j k * v l) * dirDerivR e3 k (fun z => A z l) y)
          (∑ k : Fin 3, ∑ l : Fin 3, (b j k * v l) •
            fderiv ℝ (dirDerivR e3 k (fun z => A z l)) x) x := by
        have h := HasFDerivAt.fun_sum (u := Finset.univ)
          (A := fun k y => ∑ l : Fin 3, (b j k * v l) * dirDerivR e3 k (fun z => A z l) y)
          (A' := fun k => ∑ l : Fin 3, (b j k * v l) •
            fderiv ℝ (dirDerivR e3 k (fun z => A z l)) x) fun k _ => by
          simpa using HasFDerivAt.fun_sum (u := Finset.univ)
            (A := fun l y => (b j k * v l) * dirDerivR e3 k (fun z => A z l) y)
            (A' := fun l => (b j k * v l) • fderiv ℝ (dirDerivR e3 k (fun z => A z l)) x)
            fun l _ => ((hcd1_kl k l).differentiable (by norm_num) x).hasFDerivAt.const_mul _
        simpa using h
      rw [hfd.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      have hexp_m : ∀ k l : Fin 3,
          fderiv ℝ (dirDerivR e3 k (fun z => A z l)) x (b j) =
            ∑ m : Fin 3, b j m * dirDerivR e3 m (dirDerivR e3 k (fun z => A z l)) x := fun k l => by
        conv_lhs => rw [← e3.sum_repr' (b j)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_smul, smul_eq_mul]; congr 1
        simp [e3, EuclideanSpace.inner_single_left]
      simp_rw [hexp_m]
      have hcs : ∀ u : R3, ‖u‖ = 1 → ∑ k : Fin 3, |u k| ≤ Real.sqrt 3 := fun u hu => by
        have hsq : (∑ k : Fin 3, |u k|) ^ 2 ≤ 3 * ∑ k : Fin 3, |u k| ^ 2 := by
          simp only [Fin.sum_univ_three]
          nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 0| - |u 2|),
            sq_nonneg (|u 1| - |u 2|)]
        have hu2 : ∑ k : Fin 3, |u k| ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h
          simpa [Real.norm_eq_abs] using h.symm
        rw [hu2, mul_one] at hsq
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3,
          Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (u k))]
      have hbj := hcs (b j) (b.orthonormal.1 j)
      have hv1 := hcs v hv
      have h3le : Real.sqrt 3 * (Real.sqrt 3 * Real.sqrt 3) ≤ 9 := by
        have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hlt : Real.sqrt 3 ≤ 3 := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        nlinarith
      have hinner : ∀ k l : Fin 3,
          |(b j k * v l) * ∑ m : Fin 3, b j m *
            dirDerivR e3 m (dirDerivR e3 k (fun z => A z l)) x| ≤
            |b j k| * |v l| * (Real.sqrt 3 * M_ddA) := fun k l => by
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        calc |∑ m : Fin 3, b j m * dirDerivR e3 m (dirDerivR e3 k (fun z => A z l)) x|
            ≤ ∑ m : Fin 3, |b j m| * M_ddA := (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun m _ => by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hddA_b l k m x hx) (abs_nonneg _))
          _ = (∑ m : Fin 3, |b j m|) * M_ddA := (Finset.sum_mul _ _ _).symm
          _ ≤ Real.sqrt 3 * M_ddA := mul_le_mul_of_nonneg_right hbj hMddA
      calc |∑ k : Fin 3, ∑ l : Fin 3, (b j k * v l) *
              ∑ m : Fin 3, b j m * dirDerivR e3 m (dirDerivR e3 k (fun z => A z l)) x|
          ≤ ∑ k : Fin 3, ∑ l : Fin 3, |b j k| * |v l| * (Real.sqrt 3 * M_ddA) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hinner k l))
        _ = (∑ k : Fin 3, |b j k|) * ((∑ l : Fin 3, |v l|) * (Real.sqrt 3 * M_ddA)) := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ Real.sqrt 3 * (Real.sqrt 3 * (Real.sqrt 3 * M_ddA)) :=
            mul_le_mul hbj (mul_le_mul hv1 le_rfl (by positivity) (Real.sqrt_nonneg 3))
              (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
              (Real.sqrt_nonneg 3)
        _ = (Real.sqrt 3 * (Real.sqrt 3 * Real.sqrt 3)) * M_ddA := by ring
        _ ≤ 9 * M_ddA := mul_le_mul_of_nonneg_right h3le hMddA
    have hdir2_μ : dirDeriv b j (dirDeriv b j μA) x =
        ((fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 0⟫) y (b j)) x (b j) : ℝ) : ℂ) -
        Complex.I *
          ((fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 1⟫) y (b j)) x (b j) : ℝ) : ℂ) := by
      unfold dirDeriv
      have heq : (fun y => fderiv ℝ μA y (b j)) = fun y =>
          ((fderiv ℝ (fun z => ⟪A z, B 0⟫) y (b j) : ℝ) : ℂ) -
          Complex.I * ((fderiv ℝ (fun z => ⟪A z, B 1⟫) y (b j) : ℝ) : ℂ) := funext (hdir_μ j)
      rw [heq]
      have hcd1 : ∀ v : R3, ContDiff ℝ 1 (fun y => fderiv ℝ (fun z => ⟪A z, v⟫) y (b j)) :=
        fun v => (ContinuousLinearMap.apply ℝ ℝ (b j)).contDiff.comp
          ((hdot_cd v).fderiv_right (m := 1) (by norm_num))
      have h0 := Complex.ofRealCLM.hasFDerivAt.comp x
        ((hcd1 (B 0)).differentiable (by norm_num) x).hasFDerivAt
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x
        ((hcd1 (B 1)).differentiable (by norm_num) x).hasFDerivAt).const_mul Complex.I
      change fderiv ℝ ((Complex.ofRealCLM ∘ fun y => fderiv ℝ (fun z => ⟪A z, B 0⟫) y (b j)) -
        fun y => Complex.I *
          (Complex.ofRealCLM ∘ fun y => fderiv ℝ (fun z => ⟪A z, B 1⟫) y (b j)) y) x (b j) = _
      rw [(h0.sub h1).fderiv]
      simp [sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rw [hdir2_μ]
    have hsq : ‖((fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 0⟫) y (b j)) x (b j) : ℝ) : ℂ) -
        Complex.I *
          ((fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 1⟫) y (b j)) x (b j) : ℝ) : ℂ)‖ ^ 2 =
        (fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 0⟫) y (b j)) x (b j)) ^ 2 +
        (fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 1⟫) y (b j)) x (b j)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h0 := hdir2_dot (B 0) (B.orthonormal.1 0)
    have h1 := hdir2_dot (B 1) (B.orthonormal.1 1)
    have hsq_le : ‖((fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 0⟫) y (b j)) x (b j) : ℝ) : ℂ) -
        Complex.I *
          ((fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 1⟫) y (b j)) x (b j) : ℝ) : ℂ)‖ ^ 2 ≤
        (9 * Real.sqrt 2 * M_ddA) ^ 2 := by
      rw [hsq]
      have h0' : (fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 0⟫) y (b j)) x (b j)) ^ 2 ≤
          (9 * M_ddA) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 0⟫) y (b j)) x (b j))]
      have h1' : (fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 1⟫) y (b j)) x (b j)) ^ 2 ≤
          (9 * M_ddA) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 1⟫) y (b j)) x (b j))]
      have h2 : (9 * Real.sqrt 2 * M_ddA) ^ 2 = 2 * (9 * M_ddA) ^ 2 := by
        have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [show (9 * Real.sqrt 2 * M_ddA) ^ 2 = (Real.sqrt 2) ^ 2 * (9 * M_ddA) ^ 2 by ring]
      linarith
    have hnn : 0 ≤ 9 * Real.sqrt 2 * M_ddA := by positivity
    nlinarith [norm_nonneg
      (((fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 0⟫) y (b j)) x (b j) : ℝ) : ℂ) -
      Complex.I * ((fderiv ℝ (fun y => fderiv ℝ (fun z => ⟪A z, B 1⟫) y (b j)) x (b j) : ℝ) : ℂ))]
  exact ⟨hμ_cd, hμ_supp, hμ_bd, hdμ_bd, hddμ_bd⟩

lemma mfr_dirDeriv_vanish_outside_box {L : ℝ}
    (b : OrthonormalBasis (Fin 3) ℝ R3) {g : R3 → ℂ} (hg : ContDiff ℝ 1 g)
    (hgs : ∀ x, x ∉ boxSetND e3 L → g x = 0) (j : Fin 3) (x : R3)
    (hx : x ∉ boxSetND e3 L) : dirDeriv b j g x = 0 := by
  have hlim : ∃ seq : ℕ → R3, Tendsto seq atTop (𝓝 x) ∧ ∀ n, seq n ∉ closedBox3 L := by
    by_cases hcl : x ∈ closedBox3 L
    · have hex_k : ∃ k : Fin 3, x k = -L / 2 := by
        by_contra hall; push Not at hall; apply hx; intro k
        have hmem := mfr_mem_closedBox3_coord hcl k
        have hc : ⟪e3 k, x⟫ = x k := by simp [e3, EuclideanSpace.inner_single_left]
        rw [hc]; exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm (hall k)), hmem.2⟩
      obtain ⟨k, hk⟩ := hex_k
      refine ⟨fun n => x - (1 / ((n : ℝ) + 1)) • e3 k, ?_, fun n hm => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e3 k) atTop (𝓝 (0 : R3)) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 k)
        simpa using tendsto_const_nhds.sub h0
      · have hlt := (mfr_mem_closedBox3_coord hm k).1
        have hv : (x - (1 / ((n : ℝ) + 1)) • e3 k) k = -L / 2 - 1 / ((n : ℝ) + 1) := by
          simp [hk, e3, EuclideanSpace.basisFun_apply]
        rw [hv] at hlt; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · exact ⟨fun _ => x, tendsto_const_nhds, fun _ => hcl⟩
  obtain ⟨seq, hseq_lim, hseq_out⟩ := hlim
  have hzo : ∀ y, y ∉ closedBox3 L → dirDeriv b j g y = 0 := fun y hy => by
    have hopen : IsOpen (closedBox3 L)ᶜ := (isCompact_closedBox3 L).isClosed.isOpen_compl
    have hev : g =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact hgs z (fun hm => hz (boxSetND_subset_closedBox3 L hm))
    unfold dirDeriv; rw [hev.fderiv_eq, fderiv_const_apply]; rfl
  have hc : Continuous (dirDeriv b j g) :=
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hg.continuous_fderiv (by norm_num))
  have ht0 : Tendsto (fun n => dirDeriv b j g (seq n)) atTop (𝓝 (0 : ℂ)) := by
    simp_rw [fun n => hzo (seq n) (hseq_out n)]; exact tendsto_const_nhds
  exact tendsto_nhds_unique ((hc.tendsto x).comp hseq_lim) ht0

lemma mfr_box3_L1_le_L2 {L B_f : ℝ} (hL : 0 < L) {f : R3 → ℝ}
    (hf_c : Continuous f) (_hf_nn : ∀ x, 0 ≤ f x) (hBf : 0 ≤ B_f)
    (hsq : ∫ x in boxSetND e3 L, f x ^ 2 ≤ B_f ^ 2) :
    ∫ x in boxSetND e3 L, f x ≤ L ^ (3 / 2 : ℝ) * B_f := by
  have hX := measurableSet_boxSetND e3 L
  have hvol : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL,
      ENNReal.toReal_ofReal (by positivity)]
  have h1_i : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND e3 L) volume :=
    integrableOn_const (by rw [volume_boxSetND e3 hL]; exact ENNReal.ofReal_ne_top)
  have hf2_i : IntegrableOn (fun x => f x ^ 2) (boxSetND e3 L) volume :=
    ((hf_c.pow 2).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hf_i : IntegrableOn f (boxSetND e3 L) volume :=
    (hf_c.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  by_cases hB0 : B_f = 0
  · have hzero : ∫ x in boxSetND e3 L, f x ^ 2 = 0 :=
      le_antisymm (by rw [hB0, zero_pow two_ne_zero] at hsq; exact hsq)
        (setIntegral_nonneg hX fun x _ => sq_nonneg _)
    have hae : ∀ᵐ x ∂(volume.restrict (boxSetND e3 L)), f x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hf2_i).mp hzero
    have hae0 : ∀ᵐ x ∂(volume.restrict (boxSetND e3 L)), f x = 0 :=
      hae.mono fun x hx => sq_eq_zero_iff.mp hx
    rw [integral_congr_ae hae0, integral_zero, hB0, mul_zero]
  · have hB_pos : 0 < B_f := lt_of_le_of_ne hBf (Ne.symm hB0)
    set t : ℝ := B_f / L ^ (3 / 2 : ℝ)
    have ht_pos : 0 < t := div_pos hB_pos (Real.rpow_pos_of_pos hL _)
    have hpt : ∀ x ∈ boxSetND e3 L, f x ≤ (t / 2) * 1 + (1 / (2 * t)) * f x ^ 2 := fun x _ => by
      have hsq' : 0 ≤ (f x - t) ^ 2 := sq_nonneg _
      have hmul : 2 * t * f x ≤ t ^ 2 + f x ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * t)
      have hlhs : 2 * t * f x / (2 * t) = f x := by field_simp [ht_pos.ne']
      have hrhs : (t ^ 2 + f x ^ 2) / (2 * t) = (t / 2) * 1 + (1 / (2 * t)) * f x ^ 2 := by
        field_simp [ht_pos.ne']
      rw [hlhs, hrhs] at hdiv; exact hdiv
    have hsum_i : IntegrableOn (fun x => (t / 2) * 1 + (1 / (2 * t)) * f x ^ 2)
        (boxSetND e3 L) volume :=
      (h1_i.const_mul (t / 2)).add (hf2_i.const_mul (1 / (2 * t)))
    have hmono := setIntegral_mono_on hf_i hsum_i hX hpt
    rw [integral_add (h1_i.const_mul _) (hf2_i.const_mul _), integral_const_mul,
      integral_const_mul, hvol] at hmono
    have hle := hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity)))
    refine hle.trans_eq ?_
    have hL3 : L ^ (3 : ℕ) = L ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hL, show (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hL32_ne : L ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    dsimp only [t]; rw [hL3]; field_simp [hL32_ne, hB_pos.ne']; ring

lemma mfr_box3_prod_L1_le_L2 {L Bf Bg : ℝ} {f g : R3 → ℝ}
    (hf_c : Continuous f) (hg_c : Continuous g)
    (_hf_nn : ∀ x, 0 ≤ f x) (_hg_nn : ∀ x, 0 ≤ g x) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hfs : ∫ x in boxSetND e3 L, f x ^ 2 ≤ Bf ^ 2)
    (hgs : ∫ x in boxSetND e3 L, g x ^ 2 ≤ Bg ^ 2) :
    ∫ x in boxSetND e3 L, f x * g x ≤ Bf * Bg := by
  have hX := measurableSet_boxSetND e3 L
  have hf2_i : IntegrableOn (fun x => f x ^ 2) (boxSetND e3 L) volume :=
    ((hf_c.pow 2).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hg2_i : IntegrableOn (fun x => g x ^ 2) (boxSetND e3 L) volume :=
    ((hg_c.pow 2).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hfg_i : IntegrableOn (fun x => f x * g x) (boxSetND e3 L) volume :=
    ((hf_c.mul hg_c).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  by_cases hB0 : Bf = 0 ∨ Bg = 0
  · rcases hB0 with h0 | h0
    · have hz : ∫ x in boxSetND e3 L, f x ^ 2 = 0 :=
        le_antisymm (by rw [h0, zero_pow two_ne_zero] at hfs; exact hfs)
          (setIntegral_nonneg hX fun _ _ => sq_nonneg _)
      have hae : (fun x => f x * g x) =ᵐ[volume.restrict (boxSetND e3 L)] (fun _ => (0 : ℝ)) :=
        ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
          hf2_i).mp hz).mono fun x hx => by
            change f x * g x = 0; rw [sq_eq_zero_iff.mp hx, zero_mul]
      rw [integral_congr_ae hae, integral_zero, h0, zero_mul]
    · have hz : ∫ x in boxSetND e3 L, g x ^ 2 = 0 :=
        le_antisymm (by rw [h0, zero_pow two_ne_zero] at hgs; exact hgs)
          (setIntegral_nonneg hX fun _ _ => sq_nonneg _)
      have hae : (fun x => f x * g x) =ᵐ[volume.restrict (boxSetND e3 L)] (fun _ => (0 : ℝ)) :=
        ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
          hg2_i).mp hz).mono fun x hx => by
            change f x * g x = 0; rw [sq_eq_zero_iff.mp hx, mul_zero]
      rw [integral_congr_ae hae, integral_zero, h0, mul_zero]
  · push Not at hB0
    have hBf_pos : 0 < Bf := lt_of_le_of_ne hBf (Ne.symm hB0.1)
    have hBg_pos : 0 < Bg := lt_of_le_of_ne hBg (Ne.symm hB0.2)
    have hpt : ∀ x ∈ boxSetND e3 L,
        f x * g x ≤ (Bg / (2 * Bf)) * f x ^ 2 + (Bf / (2 * Bg)) * g x ^ 2 := fun x _ => by
      have hsq : 0 ≤ (Bg * f x - Bf * g x) ^ 2 := sq_nonneg _
      have hmul : 2 * Bf * Bg * (f x * g x) ≤ Bg ^ 2 * f x ^ 2 + Bf ^ 2 * g x ^ 2 := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * Bf * Bg)
      have hl : 2 * Bf * Bg * (f x * g x) / (2 * Bf * Bg) = f x * g x := by
        field_simp [hBf_pos.ne', hBg_pos.ne']
      have hr : (Bg ^ 2 * f x ^ 2 + Bf ^ 2 * g x ^ 2) / (2 * Bf * Bg) =
          (Bg / (2 * Bf)) * f x ^ 2 + (Bf / (2 * Bg)) * g x ^ 2 := by
        field_simp [hBf_pos.ne', hBg_pos.ne']
      rw [hl, hr] at hdiv; exact hdiv
    have hsum_i : IntegrableOn (fun x => (Bg / (2 * Bf)) * f x ^ 2 + (Bf / (2 * Bg)) * g x ^ 2)
        (boxSetND e3 L) volume :=
      (hf2_i.const_mul _).add (hg2_i.const_mul _)
    have hmono := setIntegral_mono_on hfg_i hsum_i hX hpt
    rw [integral_add (hf2_i.const_mul _) (hg2_i.const_mul _), integral_const_mul,
      integral_const_mul] at hmono
    refine (hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hfs (by positivity))
      (mul_le_mul_of_nonneg_left hgs (by positivity)))).trans_eq ?_
    field_simp [hBf_pos.ne', hBg_pos.ne']; ring

lemma mfr_grad_e3_L2_le {L B_g : ℝ} (b : OrthonormalBasis (Fin 3) ℝ R3)
    {rS : R3 → ℂ} (hrS_cd : ContDiff ℝ 2 rS)
    (hbd : ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv b j rS x‖ ^ 2 ≤ B_g) :
    ∫ x in boxSetND e3 L, (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j rS x‖ ^ 2)) ^ 2 ≤ B_g := by
  have hpt : ∀ x : R3, (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j rS x‖ ^ 2)) ^ 2 =
      ∑ j : Fin 3, ‖dirDeriv b j rS x‖ ^ 2 := fun x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mfr_sum_norm_sq_dirDeriv_eq e3 b
  simp_rw [hpt]
  have hj_i : ∀ j : Fin 3, IntegrableOn (fun x => ‖dirDeriv b j rS x‖ ^ 2)
      (boxSetND e3 L) volume := fun j =>
    ((((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
      (hrS_cd.continuous_fderiv (by norm_num))).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
  have h01 : IntegrableOn (fun x => ‖dirDeriv b 0 rS x‖ ^ 2 + ‖dirDeriv b 1 rS x‖ ^ 2)
      (boxSetND e3 L) volume := (hj_i 0).add (hj_i 1)
  have hsum_eq : ∫ x in boxSetND e3 L, ∑ j : Fin 3, ‖dirDeriv b j rS x‖ ^ 2 =
      ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv b j rS x‖ ^ 2 := by
    simp_rw [Fin.sum_univ_three]
    rw [integral_add h01 (hj_i 2), integral_add (hj_i 0) (hj_i 1)]
  rw [hsum_eq]; exact hbd

private lemma mfr_cgo_pair_transport_bounds
    {L M_A1 M_A2 M_dψ s β : ℝ} (hMA1 : 0 ≤ M_A1) (_hMA2 : 0 ≤ M_A2) (hMdψ : 0 ≤ M_dψ)
    (B : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3} (hξ0 : ⟪ξ, B 0⟫ = 0) (hξ1 : ⟪ξ, B 1⟫ = 0)
    (hs_pos : 0 < s) (hβ_sq : β ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4)
    (hβ_ge_s : s ≤ β) (hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s))
    (hs_ge_xi2 : ‖ξ‖ ^ 2 + 1 ≤ s)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} {ψ₁ ψ₂ : R3 → ℂ}
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdψ1_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₁ x‖ ≤ M_dψ)
    (hdψ2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₂ x‖ ≤ M_dψ)
    (hψ1_pde : ∀ x : R3, Complex.I * (dirDeriv B 0 ψ₁ x - Complex.I * dirDeriv B 1 ψ₁ x) =
      (⟪A₁ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x, B 1⟫ : ℂ))
    (hψ2_pde : ∀ x : R3, Complex.I * (dirDeriv B 0 ψ₂ x - Complex.I * dirDeriv B 1 ψ₂ x) =
      -((⟪A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₂ x, B 1⟫ : ℂ))) :
    let b := permBasis3 B
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
    let M_Trem : ℝ := 2 * (‖ξ‖ + 1) * (max M_A1 M_A2 + M_dψ)
    cdot ζ₁ ζ₁ = 0 ∧ cdot ζ₂ ζ₂ = 0 ∧
    (∀ x ∈ closedBox3 L,
      ‖2 * (((1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₁ (b j) * (⟪b j, A₁ x⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₁ (b j) * dirDeriv b j ψ₁ x))‖ ≤ M_Trem) ∧
    (∀ x ∈ closedBox3 L,
      ‖2 * (((-1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₂ (b j) * (⟪b j, A₂ x⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₂ (b j) * dirDeriv b j ψ₂ x))‖ ≤ M_Trem) := by
  intro b ζ₁ ζ₂ M_Trem
  obtain ⟨hb0, hb1, hb2⟩ := permBasis3_apply B
  set M_Amax : ℝ := max M_A1 M_A2
  set μA₁ : R3 → ℂ := fun x => (⟪A₁ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x, B 1⟫ : ℂ)
  set μA₂ : R3 → ℂ := fun x => (⟪A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₂ x, B 1⟫ : ℂ)
  have hβ_pos : 0 < β := lt_of_lt_of_le hs_pos hβ_ge_s
  have hcdot1 : cdot ζ₁ ζ₁ = 0 := by
    unfold cdot; dsimp only [ζ₁]
    have horth : ⟪-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟫ = 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        hξ1, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]; simp
    have hre_sq : ⟪-(1 / 2 : ℝ) • ξ + s • B 0, -(1 / 2 : ℝ) • ξ + s • B 0⟫ = β ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_add_sq_real, inner_smul_left, inner_smul_right, hξ0,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, B.orthonormal.1 0, mul_one,
        hβ_sq]
      have habs1 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs1, abs_of_pos hs_pos]; ring
    have horth' : ⟪(-β) • B 1, -(1 / 2 : ℝ) • ξ + s • B 0⟫ = 0 := by
      rw [real_inner_comm]; exact horth
    have him_sq : ⟪(-β) • B 1, (-β) • B 1⟫ = β ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβ_pos,
        B.orthonormal.1 1, mul_one]
    rw [horth, horth', hre_sq, him_sq]; simp
  have hcdot2 : cdot ζ₂ ζ₂ = 0 := by
    unfold cdot; dsimp only [ζ₂]
    have horth : ⟪-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟫ = 0 := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        hξ1, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]; simp
    have horth' : ⟪β • B 1, -(1 / 2 : ℝ) • ξ - s • B 0⟫ = 0 := by
      rw [real_inner_comm]; exact horth
    have hre_sq : ⟪-(1 / 2 : ℝ) • ξ - s • B 0, -(1 / 2 : ℝ) • ξ - s • B 0⟫ = β ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, inner_smul_left, inner_smul_right, hξ0,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, B.orthonormal.1 0, mul_one,
        hβ_sq]
      have habs1 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs1, abs_of_pos hs_pos]; ring
    have him_sq : ⟪β • B 1, β • B 1⟫ = β ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hβ_pos,
        B.orthonormal.1 1, mul_one]
    rw [horth, horth', hre_sq, him_sq]; simp
  -- Transport residuals `T_rem1`, `T_rem2` vanish at `O(s)` and are `≤ M_Trem`!
  have heval1 : evalR ζ₁ (b 0) = (-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) ∧
      evalR ζ₁ (b 1) = (s : ℂ) ∧ evalR ζ₁ (b 2) = -Complex.I * (β : ℂ) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold evalR; dsimp only [ζ₁]; rw [hb0]
      simp [inner_add_left, inner_smul_left, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
        B.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]
    · unfold evalR; dsimp only [ζ₁]; rw [hb1]
      simp [inner_add_left, inner_smul_left, hξ0,
        B.orthonormal.1 0, B.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
    · unfold evalR; dsimp only [ζ₁]; rw [hb2]
      simp [inner_add_left, inner_smul_left, hξ1,
        B.orthonormal.1 1, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
  have heval2 : evalR ζ₂ (b 0) = (-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) ∧
      evalR ζ₂ (b 1) = -(s : ℂ) ∧ evalR ζ₂ (b 2) = Complex.I * (β : ℂ) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold evalR; dsimp only [ζ₂]; rw [hb0]
      simp [inner_sub_left, inner_smul_left, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
        B.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]
    · unfold evalR; dsimp only [ζ₂]; rw [hb1]
      simp [inner_sub_left, inner_smul_left, hξ0,
        B.orthonormal.1 0, B.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
    · unfold evalR; dsimp only [ζ₂]; rw [hb2]
      simp [inner_sub_left, inner_smul_left, hξ1,
        B.orthonormal.1 1, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
  have hTrem1 : ∀ x ∈ closedBox3 L,
      ‖2 * (((1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₁ (b j) * (⟪b j, A₁ x⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₁ (b j) * dirDeriv b j ψ₁ x))‖ ≤ M_Trem := by
    intro x hx
    rw [Fin.sum_univ_three, Fin.sum_univ_three, heval1.1, heval1.2.1, heval1.2.2]
    have hpde := hψ1_pde x
    have hd_b1 : dirDeriv b 1 ψ₁ x = dirDeriv B 0 ψ₁ x := by unfold dirDeriv; rw [hb1]
    have hd_b2 : dirDeriv b 2 ψ₁ x = dirDeriv B 1 ψ₁ x := by unfold dirDeriv; rw [hb2]
    have hA_b1 : ⟪b 1, A₁ x⟫ = ⟪A₁ x, B 0⟫ := by rw [hb1, real_inner_comm]
    have hA_b2 : ⟪b 2, A₁ x⟫ = ⟪A₁ x, B 1⟫ := by rw [hb2, real_inner_comm]
    rw [hd_b1, hd_b2, hA_b1, hA_b2]
    have hcancel : ((1 : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * (⟪b 0, A₁ x⟫ : ℂ) +
          (s : ℂ) * (⟪A₁ x, B 0⟫ : ℂ) + -Complex.I * (β : ℂ) * (⟪A₁ x, B 1⟫ : ℂ)) -
        Complex.I * ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * dirDeriv b 0 ψ₁ x +
          (s : ℂ) * dirDeriv B 0 ψ₁ x + -Complex.I * (β : ℂ) * dirDeriv B 1 ψ₁ x) =
        (-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * ((⟪b 0, A₁ x⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ x) +
        (-Complex.I * ((β - s : ℝ) : ℂ)) * ((⟪A₁ x, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ x) := by
      have hp : (s : ℂ) * (Complex.I *
          (dirDeriv B 0 ψ₁ x - Complex.I * dirDeriv B 1 ψ₁ x) - μA₁ x) = 0 := by
        rw [hpde, sub_self, mul_zero]
      dsimp only [μA₁] at hp; push_cast at hp ⊢
      linear_combination -hp
    rw [hcancel, norm_mul, Complex.norm_ofNat]
    have hξ2_le : |⟪ξ, B 2⟫| ≤ ‖ξ‖ := by
      have h := abs_real_inner_le_norm ξ (B 2); rw [B.orthonormal.1 2, mul_one] at h; exact h
    have hβs_le : |β - s| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      have h := hβ_sub_s
      have h1 : ‖ξ‖ ^ 2 / (8 * s) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < 8 * s)]; linarith
      exact h.trans h1
    have ht1 : ‖(-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) *
        ((⟪b 0, A₁ x⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ x)‖ ≤
        (‖ξ‖ / 2) * (M_Amax + M_dψ) := by
      rw [norm_mul, show (-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) =
          ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hcoef : |-(1 / 2 : ℝ)| * |⟪ξ, B 2⟫| ≤ ‖ξ‖ / 2 := by
        have h12 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [h12]; linarith
      have hfac : ‖(⟪b 0, A₁ x⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ x‖ ≤ M_Amax + M_dψ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (b 0) (A₁ x); rw [b.orthonormal.1 0, one_mul] at h
          exact h.trans ((hA₁_b x hx).trans (le_max_left _ _))
        · rw [norm_mul, Complex.norm_I, one_mul]; exact hdψ1_b 0 x hx
      exact mul_le_mul hcoef hfac (norm_nonneg _) (by positivity)
    have ht2 : ‖-Complex.I * ((β - s : ℝ) : ℂ) *
        ((⟪A₁ x, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ x)‖ ≤
        1 * (M_Amax + M_dψ) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hfac : ‖(⟪A₁ x, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ x‖ ≤ M_Amax + M_dψ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (A₁ x) (B 1); rw [B.orthonormal.1 1, mul_one] at h
          exact h.trans ((hA₁_b x hx).trans (le_max_left _ _))
        · rw [norm_mul, Complex.norm_I, one_mul, ← hd_b2]; exact hdψ1_b 2 x hx
      exact mul_le_mul hβs_le hfac (norm_nonneg _) zero_le_one
    have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    dsimp only [M_Trem]
    calc (2 : ℝ) * ‖(-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) *
            ((⟪b 0, A₁ x⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ x) +
          -Complex.I * ((β - s : ℝ) : ℂ) *
            ((⟪A₁ x, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ x)‖
        ≤ 2 * ((‖ξ‖ / 2) * (M_Amax + M_dψ) + 1 * (M_Amax + M_dψ)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (‖ξ‖ + 2) * (M_Amax + M_dψ) := by ring
      _ ≤ 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ) :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg ξ])
            (by dsimp only [M_Amax]; positivity)
  have hTrem2 : ∀ x ∈ closedBox3 L,
      ‖2 * (((-1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₂ (b j) * (⟪b j, A₂ x⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₂ (b j) * dirDeriv b j ψ₂ x))‖ ≤ M_Trem := by
    intro x hx
    rw [Fin.sum_univ_three, Fin.sum_univ_three, heval2.1, heval2.2.1, heval2.2.2]
    have hpde := hψ2_pde x
    have hd_b1 : dirDeriv b 1 ψ₂ x = dirDeriv B 0 ψ₂ x := by unfold dirDeriv; rw [hb1]
    have hd_b2 : dirDeriv b 2 ψ₂ x = dirDeriv B 1 ψ₂ x := by unfold dirDeriv; rw [hb2]
    have hA_b1 : ⟪b 1, A₂ x⟫ = ⟪A₂ x, B 0⟫ := by rw [hb1, real_inner_comm]
    have hA_b2 : ⟪b 2, A₂ x⟫ = ⟪A₂ x, B 1⟫ := by rw [hb2, real_inner_comm]
    rw [hd_b1, hd_b2, hA_b1, hA_b2]
    have hcancel : ((-1 : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * (⟪b 0, A₂ x⟫ : ℂ) +
          -(s : ℂ) * (⟪A₂ x, B 0⟫ : ℂ) + Complex.I * (β : ℂ) * (⟪A₂ x, B 1⟫ : ℂ)) -
        Complex.I * ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * dirDeriv b 0 ψ₂ x +
          -(s : ℂ) * dirDeriv B 0 ψ₂ x + Complex.I * (β : ℂ) * dirDeriv B 1 ψ₂ x) =
        ((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * ((⟪b 0, A₂ x⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ x) +
        (-Complex.I * ((β - s : ℝ) : ℂ)) * ((⟪A₂ x, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ x) := by
      have hp : (s : ℂ) * (Complex.I *
          (dirDeriv B 0 ψ₂ x - Complex.I * dirDeriv B 1 ψ₂ x) + μA₂ x) = 0 := by
        rw [hpde]; ring
      dsimp only [μA₂] at hp; push_cast at hp ⊢
      linear_combination hp
    rw [hcancel, norm_mul, Complex.norm_ofNat]
    have hξ2_le : |⟪ξ, B 2⟫| ≤ ‖ξ‖ := by
      have h := abs_real_inner_le_norm ξ (B 2); rw [B.orthonormal.1 2, mul_one] at h; exact h
    have hβs_le : |β - s| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      exact hβ_sub_s.trans (by rw [div_le_one (by positivity : (0 : ℝ) < 8 * s)]; linarith)
    have ht1 : ‖((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) *
        ((⟪b 0, A₂ x⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ x)‖ ≤
        (‖ξ‖ / 2) * (M_Amax + M_dψ) := by
      rw [norm_mul, show ((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) =
          (((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hcoef : |(1 / 2 : ℝ)| * |⟪ξ, B 2⟫| ≤ ‖ξ‖ / 2 := by
        have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [h12]; linarith
      have hfac : ‖(⟪b 0, A₂ x⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ x‖ ≤ M_Amax + M_dψ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (b 0) (A₂ x); rw [b.orthonormal.1 0, one_mul] at h
          exact h.trans ((hA₂_b x hx).trans (le_max_right _ _))
        · rw [norm_mul, Complex.norm_I, one_mul]; exact hdψ2_b 0 x hx
      exact mul_le_mul hcoef hfac (norm_nonneg _) (by positivity)
    have ht2 : ‖-Complex.I * ((β - s : ℝ) : ℂ) *
        ((⟪A₂ x, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ x)‖ ≤
        1 * (M_Amax + M_dψ) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hfac : ‖(⟪A₂ x, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ x‖ ≤ M_Amax + M_dψ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (A₂ x) (B 1); rw [B.orthonormal.1 1, mul_one] at h
          exact h.trans ((hA₂_b x hx).trans (le_max_right _ _))
        · rw [norm_mul, Complex.norm_I, one_mul, ← hd_b2]; exact hdψ2_b 2 x hx
      exact mul_le_mul hβs_le hfac (norm_nonneg _) zero_le_one
    have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    dsimp only [M_Trem]
    calc (2 : ℝ) * ‖((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) *
            ((⟪b 0, A₂ x⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ x) +
          -Complex.I * ((β - s : ℝ) : ℂ) *
            ((⟪A₂ x, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ x)‖
        ≤ 2 * ((‖ξ‖ / 2) * (M_Amax + M_dψ) + 1 * (M_Amax + M_dψ)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (‖ξ‖ + 2) * (M_Amax + M_dψ) := by ring
      _ ≤ 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ) :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg ξ])
            (by dsimp only [M_Amax]; positivity)
  exact ⟨hcdot1, hcdot2, hTrem1, hTrem2⟩

private noncomputable def mfrRemFun (B : OrthonormalBasis (Fin 3) ℝ R3) (ξ : R3) (s β : ℝ)
    (A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)) (q₁ q₂ : R3 → ℝ)
    (ψ₁ ψ₂ r1S r2S : R3 → ℂ) (x : R3) : ℂ :=
  let ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun y => A₁ y - A₂ y
  let μΔA : R3 → ℂ := fun y => (⟪ΔA y, B 0⟫ : ℂ) - Complex.I * (⟪ΔA y, B 1⟫ : ℂ)
  Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * Complex.exp (ψ₁ x + ψ₂ x) * (
    2 * (s : ℂ) * μΔA x * (r1S x + r2S x + r1S x * r2S x) +
    (-2 * Complex.I * ((β - s : ℝ) : ℂ) * (⟪ΔA x, B 1⟫ : ℂ)) * (1 + r1S x) * (1 + r2S x) +
    (∑ j : Fin 3, ((ΔA x j : ℂ) *
      (-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x))) *
      (1 + r1S x) * (1 + r2S x) +
    (∑ j : Fin 3, (-Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r1S x)) * (1 + r2S x) +
    (∑ j : Fin 3, (Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r2S x)) * (1 + r1S x) +
    ((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * (1 + r1S x) * (1 + r2S x))

private lemma mfr_cgo_sun_pt_decomp (B : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3} {s β : ℝ}
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} {q₁ q₂ : R3 → ℝ}
    {ψ₁ ψ₂ r1S r2S : R3 → ℂ}
    (hψ1_cd : ContDiff ℝ 2 ψ₁) (hψ2_cd : ContDiff ℝ 2 ψ₂)
    (hψ_sum : ∀ x : R3, ψ₁ x + ψ₂ x = polarCauchy3D (B 0) (B 1)
      (fun y => (⟪A₁ y - A₂ y, B 0⟫ : ℂ) - Complex.I * (⟪A₁ y - A₂ y, B 1⟫ : ℂ)) x)
    (hr1S_cd : ContDiff ℝ 2 r1S) (hr2S_cd : ContDiff ℝ 2 r2S) :
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
    let v1S : R3 → ℂ := fun x => cgoPlaneWave ζ₁ x * Complex.exp (ψ₁ x) * (1 + r1S x)
    let w2S : R3 → ℂ := fun x => conj (cgoPlaneWave ζ₂ x * Complex.exp (ψ₂ x) * (1 + r2S x))
    let ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
    let μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
    ∀ x : R3,
      (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x * conj (w2S x) +
        Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
      (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x)) =
      2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μΔA x *
        Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)) +
      mfrRemFun B ξ s β A₁ A₂ q₁ q₂ ψ₁ ψ₂ r1S r2S x := by
  intro ζ₁ ζ₂ v1S w2S ΔA μΔA
  set v2S : R3 → ℂ := fun x => cgoPlaneWave ζ₂ x * Complex.exp (ψ₂ x) * (1 + r2S x)
  have hv2S_cd : ContDiff ℝ 2 v2S :=
    (((contDiff_cgoPlaneWave ζ₂).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ2_cd)).mul
      (contDiff_const.add hr2S_cd)
  -- Now compare the integral against `2 * s * I_sun`!
  have hprod_pw : ∀ x : R3, cgoPlaneWave ζ₁ x * cgoPlaneWave ζ₂ x =
      Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) := fun x => by
    unfold cgoPlaneWave
    rw [← Complex.exp_add]
    congr 1
    have hsum_ev : evalR ζ₁ x + evalR ζ₂ x = (⟪-ξ, x⟫ : ℂ) := by
      unfold evalR; dsimp only [ζ₁, ζ₂]
      simp only [inner_add_left, inner_sub_left, inner_smul_left, neg_smul, inner_neg_left,
        conj_trivial, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg]
      push_cast; ring
    linear_combination Complex.I * hsum_ev
  have hdv_formula : ∀ (ζ : ComplexVec3) (ψ r : R3 → ℂ),
      ContDiff ℝ 2 ψ → ContDiff ℝ 2 r → ∀ j x,
      dirDeriv e3 j (fun y => cgoPlaneWave ζ y * Complex.exp (ψ y) * (1 + r y)) x =
        cgoPlaneWave ζ x * Complex.exp (ψ x) *
          ((Complex.I * evalR ζ (e3 j) + dirDeriv e3 j ψ x) * (1 + r x) + dirDeriv e3 j r x) := by
    intro ζ ψ r hψ hr j x
    unfold dirDeriv
    have h1 := ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt
    have h2 := ((Complex.hasDerivAt_exp (ψ x)).hasFDerivAt.restrictScalars ℝ).comp x
      ((hψ.differentiable (by norm_num) x).hasFDerivAt)
    have h3 := (hasFDerivAt_const (1 : ℂ) x).add ((hr.differentiable (by norm_num) x).hasFDerivAt)
    change fderiv ℝ (cgoPlaneWave ζ * (Complex.exp ∘ ψ) * ((fun _ => (1 : ℂ)) + r)) x (e3 j) = _
    rw [((h1.mul h2).mul h3).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Pi.mul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul, zero_add]
    have hd_pw := dirDeriv_cgoPlaneWave ζ e3 j x
    unfold dirDeriv at hd_pw; rw [hd_pw]; ring
  have hpt_decomp : ∀ x : R3,
      (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x * conj (w2S x) +
        Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
      (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x)) =
      2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μΔA x *
        Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)) +
      mfrRemFun B ξ s β A₁ A₂ q₁ q₂ ψ₁ ψ₂ r1S r2S x := by
    intro x
    have hcw2 : conj (w2S x) = v2S x := Complex.conj_conj _
    have hcdw2 : ∀ j : Fin 3, conj (dirDeriv e3 j w2S x) = dirDeriv e3 j v2S x := fun j => by
      unfold dirDeriv w2S
      have hfd := Complex.conjCLE.hasFDerivAt.comp x
        ((hv2S_cd.differentiable (by norm_num) x).hasFDerivAt)
      change conj (fderiv ℝ (Complex.conjCLE ∘ v2S) x (e3 j)) = _
      rw [hfd.fderiv]; exact Complex.conj_conj _
    simp_rw [hcw2, hcdw2]
    have hlead : ∑ j : Fin 3, (ΔA x j : ℂ) * (evalR ζ₁ (e3 j) - evalR ζ₂ (e3 j)) =
        2 * (s : ℂ) * μΔA x - 2 * Complex.I * ((β - s : ℝ) : ℂ) * (⟪ΔA x, B 1⟫ : ℂ) := by
      have hdiff : ∀ j : Fin 3, evalR ζ₁ (e3 j) - evalR ζ₂ (e3 j) =
          (2 * s * B 0 j : ℂ) - Complex.I * (2 * β * B 1 j : ℂ) := fun j => by
        unfold evalR; dsimp only [ζ₁, ζ₂]
        simp only [inner_add_left, inner_sub_left, inner_smul_left, neg_smul, inner_neg_left,
          conj_trivial, e3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
        push_cast; ring
      simp_rw [hdiff]
      have hdot : ∀ v : R3, ∑ j : Fin 3, (ΔA x j : ℂ) * (v j : ℂ) = (⟪ΔA x, v⟫ : ℂ) := fun v => by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, star_trivial]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hsum : ∑ j : Fin 3, (ΔA x j : ℂ) *
          ((2 * s * B 0 j : ℂ) - Complex.I * (2 * β * B 1 j : ℂ)) =
          2 * (s : ℂ) * (∑ j : Fin 3, (ΔA x j : ℂ) * (B 0 j : ℂ)) -
          2 * Complex.I * (β : ℂ) * (∑ j : Fin 3, (ΔA x j : ℂ) * (B 1 j : ℂ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, hdot (B 0), hdot (B 1)]
      dsimp only [μΔA]; push_cast; ring
    have hd1 := fun j => hdv_formula ζ₁ ψ₁ r1S hψ1_cd hr1S_cd j x
    have hd2 := fun j => hdv_formula ζ₂ ψ₂ r2S hψ2_cd hr2S_cd j x
    have hv12 : v1S x * v2S x =
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * Complex.exp (ψ₁ x + ψ₂ x) *
          ((1 + r1S x) * (1 + r2S x)) := by
      dsimp only [v1S, v2S]
      rw [Complex.exp_add]
      linear_combination (Complex.exp (ψ₁ x) * Complex.exp (ψ₂ x) * ((1 + r1S x) * (1 + r2S x))) *
        hprod_pw x
    have hsum_j : ∑ j : Fin 3,
          (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x * v2S x +
            Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * dirDeriv e3 j v2S x) =
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * Complex.exp (ψ₁ x + ψ₂ x) *
          ((∑ j : Fin 3, (ΔA x j : ℂ) * (evalR ζ₁ (e3 j) - evalR ζ₂ (e3 j))) *
              ((1 + r1S x) * (1 + r2S x)) +
            (∑ j : Fin 3, (ΔA x j : ℂ) *
              (-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x)) *
              ((1 + r1S x) * (1 + r2S x)) +
            (∑ j : Fin 3, (-Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r1S x)) * (1 + r2S x) +
            (∑ j : Fin 3, (Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r2S x)) * (1 + r1S x)) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change -Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j v1S x * v2S x +
          Complex.I * (ΔA x j : ℂ) * v1S x * dirDeriv e3 j v2S x = _
      rw [hd1 j, hd2 j]
      dsimp only [v1S, v2S]
      rw [Complex.exp_add]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hpw := hprod_pw x
      linear_combination
        ((ΔA x j : ℂ) * Complex.exp (ψ₁ x) * Complex.exp (ψ₂ x) *
          ((-Complex.I * ((Complex.I * evalR ζ₁ (e3 j) + dirDeriv e3 j ψ₁ x) * (1 + r1S x) +
              dirDeriv e3 j r1S x) * (1 + r2S x)) +
            (Complex.I * (1 + r1S x) * ((Complex.I * evalR ζ₂ (e3 j) + dirDeriv e3 j ψ₂ x) *
              (1 + r2S x) + dirDeriv e3 j r2S x)))) * hpw +
        ((ΔA x j : ℂ) * Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * Complex.exp (ψ₁ x) *
          Complex.exp (ψ₂ x) * (1 + r1S x) * (1 + r2S x) *
            (evalR ζ₂ (e3 j) - evalR ζ₁ (e3 j))) * hI2
    rw [hsum_j, hlead,
      mul_assoc (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ)), hv12, ← hψ_sum x]
    dsimp only [mfrRemFun]; ring
  exact hpt_decomp

private lemma mfr_cgo_sun_rem_pt_bound
    {L M_A1 M_A2 M_q M_ψ1 M_ψ2 M_dψ s β : ℝ}
    (hMA1 : 0 ≤ M_A1) (_hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q) (hMdψ : 0 ≤ M_dψ)
    (B : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3}
    (hs_ge1 : 1 ≤ s) (hs_pos : 0 < s) (hβ_ge_s : s ≤ β) (hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s))
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} {q₁ q₂ : R3 → ℝ}
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    {ψ₁ ψ₂ r1S r2S : R3 → ℂ}
    (hψ1_cd : ContDiff ℝ 2 ψ₁) (hψ2_cd : ContDiff ℝ 2 ψ₂)
    (hψ1_b : ∀ x ∈ closedBox3 L, ‖ψ₁ x‖ ≤ M_ψ1) (hψ2_b : ∀ x ∈ closedBox3 L, ‖ψ₂ x‖ ≤ M_ψ2)
    (hdψ1_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₁ x‖ ≤ M_dψ)
    (hdψ2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₂ x‖ ≤ M_dψ) :
    let M_Amax : ℝ := max M_A1 M_A2
    let E_ψ1 : ℝ := Real.exp M_ψ1
    let E_ψ2 : ℝ := Real.exp M_ψ2
    let g1 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S x‖ ^ 2)
    let g2 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S x‖ ^ 2)
    ∀ x ∈ boxSetND e3 L, ‖mfrRemFun B ξ s β A₁ A₂ q₁ q₂ ψ₁ ψ₂ r1S r2S x‖ ≤
      E_ψ1 * E_ψ2 * (
        4 * s * M_Amax * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        (‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
          (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)) *
          (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        2 * M_Amax * (g1 x * (1 + ‖r2S x‖) + g2 x * (1 + ‖r1S x‖))) := by
  intro M_Amax E_ψ1 E_ψ2 g1 g2
  set b := permBasis3 B
  set ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
  set μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
  have hpt_rem : ∀ x ∈ boxSetND e3 L, ‖mfrRemFun B ξ s β A₁ A₂ q₁ q₂ ψ₁ ψ₂ r1S r2S x‖ ≤
      E_ψ1 * E_ψ2 * (
        4 * s * M_Amax * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        (‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
          (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)) *
          (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        2 * M_Amax * (g1 x * (1 + ‖r2S x‖) + g2 x * (1 + ‖r1S x‖))) := by
    intro x hx
    have hcl := boxSetND_subset_closedBox3 L hx
    have hΔA_le : ‖ΔA x‖ ≤ 2 * M_Amax := by
      dsimp only [ΔA, M_Amax]
      calc ‖A₁ x - A₂ x‖ ≤ ‖A₁ x‖ + ‖A₂ x‖ := norm_sub_le _ _
        _ ≤ max M_A1 M_A2 + max M_A1 M_A2 := add_le_add
            ((hA₁_b x hcl).trans (le_max_left _ _)) ((hA₂_b x hcl).trans (le_max_right _ _))
        _ = 2 * max M_A1 M_A2 := by ring
    have hμΔ_le : ‖μΔA x‖ ≤ 2 * M_Amax := by
      have hsq : ‖μΔA x‖ ^ 2 = ⟪ΔA x, B 0⟫ ^ 2 + ⟪ΔA x, B 1⟫ ^ 2 := by
        dsimp only [μΔA]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hpy : ⟪ΔA x, B 0⟫ ^ 2 + ⟪ΔA x, B 1⟫ ^ 2 ≤ ‖ΔA x‖ ^ 2 := by
        have h := B.repr.norm_map (ΔA x)
        rw [← h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have h0 : ‖B.repr (ΔA x) 0‖ ^ 2 = ⟪ΔA x, B 0⟫ ^ 2 := by
          simp [B.repr_apply_apply, real_inner_comm]
        have h1 : ‖B.repr (ΔA x) 1‖ ^ 2 = ⟪ΔA x, B 1⟫ ^ 2 := by
          simp [B.repr_apply_apply, real_inner_comm]
        rw [h0, h1]; linarith [sq_nonneg ‖B.repr (ΔA x) 2‖]
      nlinarith [norm_nonneg (μΔA x), norm_nonneg (ΔA x), hΔA_le]
    have h12 : ‖1 + r1S x‖ * ‖1 + r2S x‖ ≤ 1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖ := by
      have h1 := norm_add_le (1 : ℂ) (r1S x)
      have h2 := norm_add_le (1 : ℂ) (r2S x)
      rw [norm_one] at h1 h2
      nlinarith [norm_nonneg (1 + r1S x), norm_nonneg (1 + r2S x)]
    have hexp_le : ‖Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * Complex.exp (ψ₁ x + ψ₂ x)‖ ≤
        E_ψ1 * E_ψ2 := by
      rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.exp_add, norm_mul, Complex.norm_exp, Complex.norm_exp]
      exact mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ1_b x hcl)))
        (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ2_b x hcl)))
        (Real.exp_pos _).le (Real.exp_pos _).le
    have hcs_vec : ∀ (w : Fin 3 → ℂ), ‖∑ j : Fin 3, (ΔA x j : ℂ) * w j‖ ≤
        2 * M_Amax * Real.sqrt (∑ j : Fin 3, ‖w j‖ ^ 2) := fun w => by
      have htri : ‖∑ j : Fin 3, (ΔA x j : ℂ) * w j‖ ≤ ∑ j : Fin 3, |ΔA x j| * ‖w j‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin 3 => |ΔA x j|)
        (fun j : Fin 3 => ‖w j‖)
      have hA2 : Real.sqrt (∑ j : Fin 3, |ΔA x j| ^ 2) = ‖ΔA x‖ := by
        have h := EuclideanSpace.norm_sq_eq (ΔA x)
        rw [show ∑ j : Fin 3, |ΔA x j| ^ 2 = ‖ΔA x‖ ^ 2 by simpa [Real.norm_eq_abs] using h.symm]
        exact Real.sqrt_sq (norm_nonneg _)
      rw [hA2] at hcs
      exact htri.trans (hcs.trans (mul_le_mul_of_nonneg_right hΔA_le (Real.sqrt_nonneg _)))
    have hdψ_cs : Real.sqrt (∑ j : Fin 3, ‖-Complex.I * dirDeriv e3 j ψ₁ x +
        Complex.I * dirDeriv e3 j ψ₂ x‖ ^ 2) ≤ 2 * Real.sqrt 3 * M_dψ := by
      have hinv1 := sum_norm_sq_dirDeriv_eq_of_orthonormalBasis e3 b
        (hψ1_cd.differentiable (by norm_num) x)
      have hinv2 := sum_norm_sq_dirDeriv_eq_of_orthonormalBasis e3 b
        (hψ2_cd.differentiable (by norm_num) x)
      have hle : ∑ j : Fin 3,
          ‖-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x‖ ^ 2 ≤
          2 * ∑ j : Fin 3, ‖dirDeriv e3 j ψ₁ x‖ ^ 2 +
            2 * ∑ j : Fin 3, ‖dirDeriv e3 j ψ₂ x‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have ht := norm_add_le (-Complex.I * dirDeriv e3 j ψ₁ x) (Complex.I * dirDeriv e3 j ψ₂ x)
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul] at ht
        nlinarith [sq_nonneg (‖dirDeriv e3 j ψ₁ x‖ - ‖dirDeriv e3 j ψ₂ x‖),
          norm_nonneg (-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x)]
      have hb1' : ∑ j : Fin 3, ‖dirDeriv b j ψ₁ x‖ ^ 2 ≤ 3 * M_dψ ^ 2 := by
        calc _ ≤ ∑ _j : Fin 3, M_dψ ^ 2 := Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hdψ1_b j x hcl) 2
          _ = 3 * M_dψ ^ 2 := by simp [Finset.sum_const]
      have hb2' : ∑ j : Fin 3, ‖dirDeriv b j ψ₂ x‖ ^ 2 ≤ 3 * M_dψ ^ 2 := by
        calc _ ≤ ∑ _j : Fin 3, M_dψ ^ 2 := Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hdψ2_b j x hcl) 2
          _ = 3 * M_dψ ^ 2 := by simp [Finset.sum_const]
      rw [hinv1, hinv2] at hle
      have hsq : ∑ j : Fin 3,
          ‖-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x‖ ^ 2 ≤
          (2 * Real.sqrt 3 * M_dψ) ^ 2 := by
        have h3 : (2 * Real.sqrt 3 * M_dψ) ^ 2 = 12 * M_dψ ^ 2 := by
          calc (2 * Real.sqrt 3 * M_dψ) ^ 2 = 4 * (Real.sqrt 3) ^ 2 * M_dψ ^ 2 := by ring
            _ = 4 * 3 * M_dψ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
            _ = 12 * M_dψ ^ 2 := by ring
        linarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    -- Combine the 6 terms of `remFun x`:
    dsimp only [mfrRemFun]
    rw [norm_mul]
    refine mul_le_mul hexp_le ?_ (norm_nonneg _) (by positivity)
    have ht1 : ‖2 * (s : ℂ) * μΔA x * (r1S x + r2S x + r1S x * r2S x)‖ ≤
        4 * s * M_Amax * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_pos]
      have hrr : ‖r1S x + r2S x + r1S x * r2S x‖ ≤ ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖ := by
        have h1 := norm_add_le (r1S x + r2S x) (r1S x * r2S x)
        have h2 := norm_add_le (r1S x) (r2S x)
        rw [norm_mul] at h1; linarith
      calc 2 * s * ‖μΔA x‖ * ‖r1S x + r2S x + r1S x * r2S x‖
          ≤ (2 * s * (2 * M_Amax)) * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hμΔ_le (by positivity)) hrr
              (norm_nonneg _) (by dsimp only [M_Amax]; positivity)
        _ = _ := by ring
    have ht2 : ‖-2 * Complex.I * ((β - s : ℝ) : ℂ) * (⟪ΔA x, B 1⟫ : ℂ) *
        (1 + r1S x) * (1 + r2S x)‖ ≤
        ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) * (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ β - s)]
      have hi : |⟪ΔA x, B 1⟫| ≤ 2 * M_Amax := by
        have h := abs_real_inner_le_norm (ΔA x) (B 1); rw [B.orthonormal.1 1, mul_one] at h
        exact h.trans hΔA_le
      have h2β : 2 * (β - s) ≤ ‖ξ‖ ^ 2 / 4 := by
        have h1 := hβ_sub_s
        have h2 : ‖ξ‖ ^ 2 / (8 * s) ≤ ‖ξ‖ ^ 2 / 8 := by
          have : (0 : ℝ) < 8 := by norm_num
          exact div_le_div_of_nonneg_left (sq_nonneg _) this (by linarith)
        linarith
      rw [mul_assoc (2 * (β - s) * |⟪ΔA x, B 1⟫|)]
      exact mul_le_mul (mul_le_mul h2β hi (abs_nonneg _) (by positivity)) h12
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by dsimp only [M_Amax]; positivity)
    have ht3 : ‖(∑ j : Fin 3, (ΔA x j : ℂ) * (-Complex.I * dirDeriv e3 j ψ₁ x +
          Complex.I * dirDeriv e3 j ψ₂ x)) * (1 + r1S x) * (1 + r2S x)‖ ≤
        2 * M_Amax * (‖ξ‖ + 4 * M_dψ) * (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) := by
      rw [norm_mul, norm_mul, mul_assoc]
      have h1 : ‖∑ j : Fin 3, (ΔA x j : ℂ) * (-Complex.I * dirDeriv e3 j ψ₁ x +
          Complex.I * dirDeriv e3 j ψ₂ x)‖ ≤ 2 * M_Amax * (2 * Real.sqrt 3 * M_dψ) :=
        (hcs_vec _).trans (mul_le_mul_of_nonneg_left hdψ_cs (by dsimp only [M_Amax]; positivity))
      have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      have hle2 : 2 * M_Amax * (2 * Real.sqrt 3 * M_dψ) ≤ 2 * M_Amax * (‖ξ‖ + 4 * M_dψ) :=
        mul_le_mul_of_nonneg_left (by
          have hM : 0 ≤ M_dψ := hMdψ
          nlinarith [norm_nonneg ξ]) (by dsimp only [M_Amax]; positivity)
      exact mul_le_mul (h1.trans hle2) h12 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by dsimp only [M_Amax]; positivity)
    have ht4 : ‖(∑ j : Fin 3, -Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r1S x) * (1 + r2S x)‖ ≤
        2 * M_Amax * (g1 x * (1 + ‖r2S x‖)) := by
      rw [norm_mul]
      have hsum_rew : ∑ j : Fin 3, -Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r1S x =
          ∑ j : Fin 3, (ΔA x j : ℂ) * (-Complex.I * dirDeriv e3 j r1S x) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_rew]
      have h1 := hcs_vec (fun j => -Complex.I * dirDeriv e3 j r1S x)
      have hnorm_g1 : Real.sqrt (∑ j : Fin 3, ‖-Complex.I * dirDeriv e3 j r1S x‖ ^ 2) = g1 x := by
        dsimp only [g1]; congr 1; refine Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      rw [hnorm_g1] at h1
      have h2 : ‖1 + r2S x‖ ≤ 1 + ‖r2S x‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) (r2S x)
      calc _ ≤ (2 * M_Amax * g1 x) * (1 + ‖r2S x‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by dsimp only [M_Amax]; positivity)
        _ = _ := by ring
    have ht5 : ‖(∑ j : Fin 3, Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r2S x) * (1 + r1S x)‖ ≤
        2 * M_Amax * (g2 x * (1 + ‖r1S x‖)) := by
      rw [norm_mul]
      have hsum_rew : ∑ j : Fin 3, Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r2S x =
          ∑ j : Fin 3, (ΔA x j : ℂ) * (Complex.I * dirDeriv e3 j r2S x) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_rew]
      have h1 := hcs_vec (fun j => Complex.I * dirDeriv e3 j r2S x)
      have hnorm_g2 : Real.sqrt (∑ j : Fin 3, ‖Complex.I * dirDeriv e3 j r2S x‖ ^ 2) = g2 x := by
        dsimp only [g2]; congr 1; refine Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, Complex.norm_I, one_mul]
      rw [hnorm_g2] at h1
      have h2 : ‖1 + r1S x‖ ≤ 1 + ‖r1S x‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) (r1S x)
      calc _ ≤ (2 * M_Amax * g2 x) * (1 + ‖r1S x‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by dsimp only [M_Amax]; positivity)
        _ = _ := by ring
    have ht6 : ‖((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * (1 + r1S x) * (1 + r2S x)‖ ≤
        (2 * M_Amax ^ 2 + 2 * M_q) * (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) := by
      rw [norm_mul, norm_mul, mul_assoc, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x| ≤ 2 * M_Amax ^ 2 + 2 * M_q := by
        have ha1 : ‖A₁ x‖ ^ 2 ≤ M_Amax ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hA₁_b x hcl).trans (le_max_left _ _)) 2
        have ha2 : ‖A₂ x‖ ^ 2 ≤ M_Amax ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hA₂_b x hcl).trans (le_max_right _ _)) 2
        have hq1 := abs_le.mp (hq₁_b x hcl)
        have hq2 := abs_le.mp (hq₂_b x hcl)
        rw [abs_le]; constructor <;> linarith [sq_nonneg ‖A₁ x‖, sq_nonneg ‖A₂ x‖]
      exact mul_le_mul h1 h12 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by dsimp only [M_Amax]; positivity)
    have htri := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)) ht5)) ht6)
    linarith
  exact hpt_rem

private lemma mfr_cgo_sun_rem_integral_le
    {L M_A1 M_A2 M_q M_ψ1 M_ψ2 M_dψ R0 G0 s β : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    (_hMψ1 : 0 ≤ M_ψ1) (_hMψ2 : 0 ≤ M_ψ2) (hMdψ : 0 ≤ M_dψ)
    (hR0_nn : 0 ≤ R0) (hG0_nn : 0 ≤ G0) (B : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3}
    (hs_ge1 : 1 ≤ s) (hs_pos : 0 < s) (hβ_ge_s : s ≤ β) (hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s))
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} {q₁ q₂ : R3 → ℝ}
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    {ψ₁ ψ₂ r1S r2S : R3 → ℂ}
    (hψ1_cd : ContDiff ℝ 2 ψ₁) (hψ2_cd : ContDiff ℝ 2 ψ₂)
    (hψ1_b : ∀ x ∈ closedBox3 L, ‖ψ₁ x‖ ≤ M_ψ1) (hψ2_b : ∀ x ∈ closedBox3 L, ‖ψ₂ x‖ ≤ M_ψ2)
    (hdψ1_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₁ x‖ ≤ M_dψ)
    (hdψ2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₂ x‖ ≤ M_dψ)
    (hψ_sum : ∀ x : R3, ψ₁ x + ψ₂ x = polarCauchy3D (B 0) (B 1)
      (fun y => (⟪A₁ y - A₂ y, B 0⟫ : ℂ) - Complex.I * (⟪A₁ y - A₂ y, B 1⟫ : ℂ)) x)
    (hr1S_cd : ContDiff ℝ 2 r1S) (hr2S_cd : ContDiff ℝ 2 r2S)
    (hr1_L2 : ∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2 ≤ (R0 / s) ^ 2)
    (hr2_L2 : ∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2 ≤ (R0 / s) ^ 2)
    (hgr1_L2 : ∫ x in boxSetND e3 L,
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S x‖ ^ 2)) ^ 2 ≤ G0 ^ 2)
    (hgr2_L2 : ∫ x in boxSetND e3 L,
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S x‖ ^ 2)) ^ 2 ≤ G0 ^ 2) :
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
    let v1S : R3 → ℂ := fun x => cgoPlaneWave ζ₁ x * Complex.exp (ψ₁ x) * (1 + r1S x)
    let w2S : R3 → ℂ := fun x => conj (cgoPlaneWave ζ₂ x * Complex.exp (ψ₂ x) * (1 + r2S x))
    let ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
    let μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
    let M_Amax : ℝ := max M_A1 M_A2
    let E_ψ1 : ℝ := Real.exp M_ψ1
    let E_ψ2 : ℝ := Real.exp M_ψ2
    let C_b : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
      (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
    let C_rem : ℝ := E_ψ1 * E_ψ2 * (
      4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0 + L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      C_b * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      2 * M_Amax * G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0)) + 1
    ∃ remFun : R3 → ℂ,
      (∀ x : R3,
        (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          dirDeriv e3 j v1S x * conj (w2S x) +
          Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
        (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x)) =
        2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μΔA x *
          Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)) + remFun x) ∧
      ‖∫ x in boxSetND e3 L, remFun x‖ ≤ 2 * C_rem := by
  intro ζ₁ ζ₂ v1S w2S ΔA μΔA M_Amax E_ψ1 E_ψ2 C_b C_rem
  set remFun : R3 → ℂ := mfrRemFun B ξ s β A₁ A₂ q₁ q₂ ψ₁ ψ₂ r1S r2S
  have hpt_decomp := mfr_cgo_sun_pt_decomp B (ξ := ξ) (s := s) (β := β) (q₁ := q₁) (q₂ := q₂)
    hψ1_cd hψ2_cd hψ_sum hr1S_cd hr2S_cd
  have hrem_int_bd : ‖∫ x in boxSetND e3 L, remFun x‖ ≤ 2 * C_rem := by
    have hX := measurableSet_boxSetND e3 L
    have hvol : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    have hL32 : Real.sqrt (L ^ 3) = L ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 3, ← Real.rpow_mul hL.le]; norm_num
    set g1 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S x‖ ^ 2)
    set g2 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S x‖ ^ 2)
    have hpt_rem := mfr_cgo_sun_rem_pt_bound hMA1 hMA2 hMq hMdψ B hs_ge1 hs_pos hβ_ge_s hβ_sub_s
      hA₁_b hA₂_b hq₁_b hq₂_b hψ1_cd hψ2_cd hψ1_b hψ2_b hdψ1_b hdψ2_b (r1S := r1S) (r2S := r2S)
    -- Integrate `hpt_rem` over `boxSetND e3 L` using `hL2_L1` and `hL2_prod`:
    have hr1_L1 := mfr_box3_L1_le_L2 hL hr1S_cd.continuous.norm (fun _ => norm_nonneg _)
      (div_nonneg hR0_nn hs_pos.le) hr1_L2
    have hr2_L1 := mfr_box3_L1_le_L2 hL hr2S_cd.continuous.norm (fun _ => norm_nonneg _)
      (div_nonneg hR0_nn hs_pos.le) hr2_L2
    have hr12_L1 := mfr_box3_prod_L1_le_L2 hr1S_cd.continuous.norm hr2S_cd.continuous.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (div_nonneg hR0_nn hs_pos.le)
      (div_nonneg hR0_nn hs_pos.le) hr1_L2 hr2_L2
    have hg1_c : Continuous g1 := Real.continuous_sqrt.comp (mfr_cont_finset_sum _ fun j _ =>
      ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
        (hr1S_cd.continuous_fderiv (by norm_num))).norm.pow 2)
    have hg2_c : Continuous g2 := Real.continuous_sqrt.comp (mfr_cont_finset_sum _ fun j _ =>
      ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
        (hr2S_cd.continuous_fderiv (by norm_num))).norm.pow 2)
    have hg1_L1 := mfr_box3_L1_le_L2 hL hg1_c (fun _ => Real.sqrt_nonneg _) hG0_nn hgr1_L2
    have hg2_L1 := mfr_box3_L1_le_L2 hL hg2_c (fun _ => Real.sqrt_nonneg _) hG0_nn hgr2_L2
    have hg1r2_L1 := mfr_box3_prod_L1_le_L2 hg1_c hr2S_cd.continuous.norm
      (fun _ => Real.sqrt_nonneg _)
      (fun _ => norm_nonneg _) hG0_nn (div_nonneg hR0_nn hs_pos.le) hgr1_L2 hr2_L2
    have hg2r1_L1 := mfr_box3_prod_L1_le_L2 hg2_c hr1S_cd.continuous.norm
      (fun _ => Real.sqrt_nonneg _)
      (fun _ => norm_nonneg _) hG0_nn (div_nonneg hR0_nn hs_pos.le) hgr2_L2 hr1_L2
    have hrem_c : Continuous remFun := by
      dsimp only [remFun, mfrRemFun]
      have hd1 : ∀ j : Fin 3, Continuous (dirDeriv e3 j ψ₁) := fun j =>
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hψ1_cd.continuous_fderiv (by norm_num))
      have hd2 : ∀ j : Fin 3, Continuous (dirDeriv e3 j ψ₂) := fun j =>
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hψ2_cd.continuous_fderiv (by norm_num))
      have hdr1 : ∀ j : Fin 3, Continuous (dirDeriv e3 j r1S) := fun j =>
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hr1S_cd.continuous_fderiv (by norm_num))
      have hdr2 : ∀ j : Fin 3, Continuous (dirDeriv e3 j r2S) := fun j =>
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hr2S_cd.continuous_fderiv (by norm_num))
      have hΔAc : Continuous ΔA := hA₁_c.sub hA₂_c
      have hΔAj : ∀ j : Fin 3, Continuous (fun x => (ΔA x j : ℂ)) := fun j =>
        Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp hΔAc)
      have hμΔc : Continuous μΔA :=
        (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)))
      refine ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul
        (Complex.continuous_exp.comp (hψ1_cd.continuous.add hψ2_cd.continuous))).mul ?_
      refine ((((((continuous_const.mul hμΔc).mul
        ((hr1S_cd.continuous.add hr2S_cd.continuous).add
          (hr1S_cd.continuous.mul hr2S_cd.continuous))).add
        (((continuous_const.mul (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const))).mul
          (continuous_const.add hr1S_cd.continuous)).mul
            (continuous_const.add hr2S_cd.continuous))).add
        (((mfr_cont_finset_sum _ fun j _ => (hΔAj j).mul ((continuous_const.mul (hd1 j)).add
          (continuous_const.mul (hd2 j)))).mul (continuous_const.add hr1S_cd.continuous)).mul
          (continuous_const.add hr2S_cd.continuous))).add
        ((mfr_cont_finset_sum _ fun j _ => (continuous_const.mul (hΔAj j)).mul (hdr1 j)).mul
          (continuous_const.add hr2S_cd.continuous))).add
        ((mfr_cont_finset_sum _ fun j _ => (continuous_const.mul (hΔAj j)).mul (hdr2 j)).mul
          (continuous_const.add hr1S_cd.continuous))).add
        (((Complex.continuous_ofReal.comp
          ((((hA₁_c.norm.pow 2).sub (hA₂_c.norm.pow 2)).add hq₁_c).sub hq₂_c)).mul
          (continuous_const.add hr1S_cd.continuous)).mul (continuous_const.add hr2S_cd.continuous))
    have hi_norm := norm_integral_le_integral_norm (f := remFun)
      (μ := volume.restrict (boxSetND e3 L))
    have hrem_i : IntegrableOn (fun x => ‖remFun x‖) (boxSetND e3 L) volume :=
      (hrem_c.norm.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    -- Bound the integral of the RHS directly using `setIntegral_mono_on` and linearity!
    set C_a : ℝ := 4 * s * M_Amax
    have h1_i : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND e3 L) volume :=
      integrableOn_const (by rw [volume_boxSetND e3 hL]; exact ENNReal.ofReal_ne_top)
    have hr1_i : IntegrableOn (fun x => ‖r1S x‖) (boxSetND e3 L) volume :=
      (hr1S_cd.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hr2_i : IntegrableOn (fun x => ‖r2S x‖) (boxSetND e3 L) volume :=
      (hr2S_cd.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hr12_i : IntegrableOn (fun x => ‖r1S x‖ * ‖r2S x‖) (boxSetND e3 L) volume :=
      ((hr1S_cd.continuous.norm.mul hr2S_cd.continuous.norm).continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
    have hg1_i : IntegrableOn g1 (boxSetND e3 L) volume :=
      (hg1_c.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hg2_i : IntegrableOn g2 (boxSetND e3 L) volume :=
      (hg2_c.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hg1r2_i : IntegrableOn (fun x => g1 x * ‖r2S x‖) (boxSetND e3 L) volume :=
      ((hg1_c.mul hr2S_cd.continuous.norm).continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
    have hg2r1_i : IntegrableOn (fun x => g2 x * ‖r1S x‖) (boxSetND e3 L) volume :=
      ((hg2_c.mul hr1S_cd.continuous.norm).continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
    have hrhs_i : IntegrableOn (fun x => E_ψ1 * E_ψ2 * (
        C_a * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        C_b * (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        2 * M_Amax * (g1 x * (1 + ‖r2S x‖) + g2 x * (1 + ‖r1S x‖)))) (boxSetND e3 L) volume := by
      have h1 : IntegrableOn (fun x => g1 x * (1 + ‖r2S x‖)) (boxSetND e3 L) volume := by
        have : (fun x => g1 x * (1 + ‖r2S x‖)) = fun x => g1 x + g1 x * ‖r2S x‖ :=
          funext fun x => by ring
        rw [this]; exact hg1_i.add hg1r2_i
      have h2 : IntegrableOn (fun x => g2 x * (1 + ‖r1S x‖)) (boxSetND e3 L) volume := by
        have : (fun x => g2 x * (1 + ‖r1S x‖)) = fun x => g2 x + g2 x * ‖r1S x‖ :=
          funext fun x => by ring
        rw [this]; exact hg2_i.add hg2r1_i
      exact (((((hr1_i.add hr2_i).add hr12_i).const_mul C_a).add
        ((((h1_i.add hr1_i).add hr2_i).add hr12_i).const_mul C_b)).add
        ((h1.add h2).const_mul (2 * M_Amax))).const_mul (E_ψ1 * E_ψ2)
    have hmono := setIntegral_mono_on hrem_i hrhs_i hX hpt_rem
    have heval : ∫ x in boxSetND e3 L, E_ψ1 * E_ψ2 * (
        C_a * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        C_b * (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        2 * M_Amax * (g1 x * (1 + ‖r2S x‖) + g2 x * (1 + ‖r1S x‖))) ≤ 2 * C_rem := by
      have hrew1 : ∀ x : R3, g1 x * (1 + ‖r2S x‖) = g1 x + g1 x * ‖r2S x‖ := fun _ => by ring
      have hrew2 : ∀ x : R3, g2 x * (1 + ‖r1S x‖) = g2 x + g2 x * ‖r1S x‖ := fun _ => by ring
      have hr12_s : IntegrableOn (fun x => ‖r1S x‖ + ‖r2S x‖) (boxSetND e3 L) volume :=
        hr1_i.add hr2_i
      have hr12_all : IntegrableOn (fun x => ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖)
          (boxSetND e3 L) volume := hr12_s.add hr12_i
      have h1r1 : IntegrableOn (fun x => 1 + ‖r1S x‖) (boxSetND e3 L) volume := h1_i.add hr1_i
      have h1r12 : IntegrableOn (fun x => 1 + ‖r1S x‖ + ‖r2S x‖) (boxSetND e3 L) volume :=
        h1r1.add hr2_i
      have h1r12_all : IntegrableOn (fun x => 1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖)
          (boxSetND e3 L) volume := h1r12.add hr12_i
      have hg1_tot : IntegrableOn (fun x => g1 x + g1 x * ‖r2S x‖) (boxSetND e3 L) volume :=
        hg1_i.add hg1r2_i
      have hg2_tot : IntegrableOn (fun x => g2 x + g2 x * ‖r1S x‖) (boxSetND e3 L) volume :=
        hg2_i.add hg2r1_i
      have hg_all : IntegrableOn
          (fun x => g1 x + g1 x * ‖r2S x‖ + (g2 x + g2 x * ‖r1S x‖))
          (boxSetND e3 L) volume := hg1_tot.add hg2_tot
      have hCa_i : IntegrableOn
          (fun x => C_a * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖))
          (boxSetND e3 L) volume := hr12_all.const_mul C_a
      have hCb_i : IntegrableOn
          (fun x => C_b * (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖))
          (boxSetND e3 L) volume := h1r12_all.const_mul C_b
      have hCab_i : IntegrableOn
          (fun x => C_a * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
            C_b * (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖))
          (boxSetND e3 L) volume := hCa_i.add hCb_i
      have hCg_i : IntegrableOn
          (fun x => 2 * M_Amax * (g1 x + g1 x * ‖r2S x‖ + (g2 x + g2 x * ‖r1S x‖)))
          (boxSetND e3 L) volume := hg_all.const_mul (2 * M_Amax)
      simp_rw [hrew1, hrew2]
      rw [integral_const_mul, integral_add hCab_i hCg_i, integral_add hCa_i hCb_i,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add hr12_s hr12_i, integral_add hr1_i hr2_i,
        integral_add h1r12 hr12_i, integral_add h1r1 hr2_i, integral_add h1_i hr1_i,
        integral_add hg1_tot hg2_tot, integral_add hg1_i hg1r2_i, integral_add hg2_i hg2r1_i, hvol]
      -- Simplify `R0 / s ≤ R0` (since `1 ≤ s`) and `s * (R0 / s) = R0`!
      have hR0s : R0 / s ≤ R0 := div_le_self hR0_nn hs_ge1
      have hR0s2 : (R0 / s) * (R0 / s) ≤ R0 ^ 2 / s := by
        have h1 : (R0 / s) * (R0 / s) = (R0 ^ 2 / s) / s := by ring
        rw [h1]; exact div_le_self (by positivity) hs_ge1
      have hs_R0 : s * (L ^ (3 / 2 : ℝ) * (R0 / s)) = L ^ (3 / 2 : ℝ) * R0 := by
        field_simp [hs_pos.ne']
      have hs_R02 : s * ((R0 / s) * (R0 / s)) ≤ R0 ^ 2 := by
        have h1 : s * ((R0 / s) * (R0 / s)) = R0 ^ 2 / s := by field_simp [hs_pos.ne']
        rw [h1]; exact div_le_self (sq_nonneg R0) hs_ge1
      have hCa_nn : 0 ≤ C_a := by dsimp only [C_a, M_Amax]; positivity
      have hCb_nn : 0 ≤ C_b := by dsimp only [C_b, M_Amax]; positivity
      have h1 : C_a * ((∫ x in boxSetND e3 L, ‖r1S x‖) + (∫ x in boxSetND e3 L, ‖r2S x‖) +
            (∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖)) ≤
          4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0 + L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) := by
        have hi := add_le_add (add_le_add hr1_L1 hr2_L1) hr12_L1
        have hm := mul_le_mul_of_nonneg_left hi hCa_nn
        refine hm.trans ?_
        dsimp only [C_a]
        have heq : 4 * s * M_Amax * (L ^ (3 / 2 : ℝ) * (R0 / s) + L ^ (3 / 2 : ℝ) * (R0 / s) +
            R0 / s * (R0 / s)) =
            4 * M_Amax * (s * (L ^ (3 / 2 : ℝ) * (R0 / s)) + s * (L ^ (3 / 2 : ℝ) * (R0 / s)) +
              s * (R0 / s * (R0 / s))) := by ring
        rw [heq, hs_R0]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hs_R02)
          (by dsimp only [M_Amax]; positivity)
      have h2 : C_b * (L ^ 3 + (∫ x in boxSetND e3 L, ‖r1S x‖) + (∫ x in boxSetND e3 L, ‖r2S x‖) +
            (∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖)) ≤
          C_b * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hCb_nn
        have h1' : L ^ (3 / 2 : ℝ) * (R0 / s) ≤ L ^ (3 / 2 : ℝ) * R0 :=
          mul_le_mul_of_nonneg_left hR0s (Real.rpow_pos_of_pos hL _).le
        have h2' : R0 / s * (R0 / s) ≤ R0 ^ 2 :=
          hR0s2.trans (div_le_self (sq_nonneg R0) hs_ge1)
        linarith [hr1_L1, hr2_L1, hr12_L1]
      have h3 : 2 * M_Amax * (((∫ x in boxSetND e3 L, g1 x) +
            (∫ x in boxSetND e3 L, g1 x * ‖r2S x‖)) +
            ((∫ x in boxSetND e3 L, g2 x) + (∫ x in boxSetND e3 L, g2 x * ‖r1S x‖))) ≤
          2 * M_Amax * G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0) := by
        have h1' : G0 * (R0 / s) ≤ G0 * R0 := mul_le_mul_of_nonneg_left hR0s hG0_nn
        have hi : ((∫ x in boxSetND e3 L, g1 x) + (∫ x in boxSetND e3 L, g1 x * ‖r2S x‖)) +
            ((∫ x in boxSetND e3 L, g2 x) + (∫ x in boxSetND e3 L, g2 x * ‖r1S x‖)) ≤
            G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0) := by
          linarith [hg1_L1, hg2_L1, hg1r2_L1, hg2r1_L1]
        calc _ ≤ 2 * M_Amax * (G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0)) :=
              mul_le_mul_of_nonneg_left hi (by dsimp only [M_Amax]; positivity)
          _ = _ := by ring
      have htot := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3)
        (mul_nonneg (Real.exp_pos M_ψ1).le (Real.exp_pos M_ψ2).le)
      have hC_ge0 : 0 ≤ C_rem := by
        have hE : 0 ≤ E_ψ1 * E_ψ2 := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        have hL3 : 0 ≤ L ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hL _).le
        have hMA : 0 ≤ M_Amax := le_max_of_le_left hMA1
        have hinner : 0 ≤ 4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0 + L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
            C_b * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
            2 * M_Amax * G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0) := by positivity
        exact add_nonneg (mul_nonneg hE hinner) zero_le_one
      have hle_C : E_ψ1 * E_ψ2 * (
          4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0 + L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
          C_b * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
          2 * M_Amax * G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0)) ≤ C_rem := by
        dsimp only [C_rem]; linarith
      linarith
    exact hi_norm.trans (hmono.trans heval)
  exact ⟨remFun, hpt_decomp, hrem_int_bd⟩

private lemma mfr_norm_embH1Mag_eq {L : ℝ} (hL : 0 < L) {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) :
    ‖embH1Mag L hL (fun x => (w x).re) (fun x => (w x).im)
        (Complex.reCLM.contDiff.comp hw) (Complex.imCLM.contDiff.comp hw)‖ =
      Real.sqrt (∫ x in boxSetND e3 L, ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2) := by
  have hre1 : ContDiff ℝ 1 (fun x => (w x).re) := Complex.reCLM.contDiff.comp hw
  have him1 : ContDiff ℝ 1 (fun x => (w x).im) := Complex.imCLM.contDiff.comp hw
  set gre := embH1 L hL (fun x => (w x).re) hre1
  set gim := embH1 L hL (fun x => (w x).im) him1
  have hsq_emb : ‖embH1Mag L hL (fun x => (w x).re) (fun x => (w x).im) hre1 him1‖ ^ 2 =
      ‖gre‖ ^ 2 + ‖gim‖ ^ 2 := by
    unfold embH1Mag; rw [h1C_norm_sq]
  have hsum_eq : ‖gre‖ ^ 2 + ‖gim‖ ^ 2 =
      ∫ x in boxSetND e3 L, ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2 := by
    rw [h1_norm_sq_eq L gre, h1_norm_sq_eq L gim, h1ValNormSq_embH1 hL hre1,
      h1ValNormSq_embH1 hL him1, h1GradNormSq_embH1 hL hre1, h1GradNormSq_embH1 hL him1]
    have hc_vr : Continuous (fun x => ((w x).re) ^ 2) := hre1.continuous.pow 2
    have hc_vi : Continuous (fun x => ((w x).im) ^ 2) := him1.continuous.pow 2
    have hc_gr : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (w y).re) x j) ^ 2) :=
      mfr_cont_finset_sum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (hre1.continuous_fderiv (by simp))).pow 2
    have hc_gi : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (w y).im) x j) ^ 2) :=
      mfr_cont_finset_sum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (him1.continuous_fderiv (by simp))).pow 2
    have heq_b3 : boxSetND b3 L = boxSetND e3 L := rfl
    rw [heq_b3]
    have hc_r : Continuous (fun x => ((w x).re) ^ 2 +
        ∑ j : Fin 3, (gradVec (fun y => (w y).re) x j) ^ 2) := hc_vr.add hc_gr
    have hc_i : Continuous (fun x => ((w x).im) ^ 2 +
        ∑ j : Fin 3, (gradVec (fun y => (w y).im) x j) ^ 2) := hc_vi.add hc_gi
    rw [← integral_add (integrableOn_boxSetND_of_continuousR e3 L hc_vr)
      (integrableOn_boxSetND_of_continuousR e3 L hc_gr),
      ← integral_add (integrableOn_boxSetND_of_continuousR e3 L hc_vi)
      (integrableOn_boxSetND_of_continuousR e3 L hc_gi),
      ← integral_add (integrableOn_boxSetND_of_continuousR e3 L hc_r)
      (integrableOn_boxSetND_of_continuousR e3 L hc_i)]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    have hnorm_w : ‖w x‖ ^ 2 = ((w x).re) ^ 2 + ((w x).im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnorm_dw : ∀ j : Fin 3,
        ‖dirDeriv e3 j w x‖ ^ 2 =
          (gradVec (fun y => (w y).re) x j) ^ 2 + (gradVec (fun y => (w y).im) x j) ^ 2 := by
      intro j
      have hre_d : gradVec (fun y => (w y).re) x j = (dirDeriv e3 j w x).re := by
        unfold gradVec dirDeriv
        have h1 := (Complex.reCLM.hasFDerivAt.comp x
          (hw.differentiable (by simp) x).hasFDerivAt).fderiv
        change fderiv ℝ (⇑Complex.reCLM ∘ w) x (EuclideanSpace.single j 1) = _
        rw [h1, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
        simp only [e3, EuclideanSpace.basisFun_apply]
      have him_d : gradVec (fun y => (w y).im) x j = (dirDeriv e3 j w x).im := by
        unfold gradVec dirDeriv
        have h1 := (Complex.imCLM.hasFDerivAt.comp x
          (hw.differentiable (by simp) x).hasFDerivAt).fderiv
        change fderiv ℝ (⇑Complex.imCLM ∘ w) x (EuclideanSpace.single j 1) = _
        rw [h1, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
        simp only [e3, EuclideanSpace.basisFun_apply]
      rw [hre_d, him_d, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp_rw [hnorm_w, hnorm_dw, Finset.sum_add_distrib]; ring
  rw [← hsum_eq, ← hsq_emb, Real.sqrt_sq (norm_nonneg _)]

private lemma mfr_conj_H1_norm_sq {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) (x : R3) :
    ‖conj (w x)‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j (fun y => conj (w y)) x‖ ^ 2 =
      ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2 := by
  have h0 : ‖conj (w x)‖ = ‖w x‖ := Complex.norm_conj (w x)
  have hj : ∀ j : Fin 3,
      ‖dirDeriv e3 j (fun y => conj (w y)) x‖ = ‖dirDeriv e3 j w x‖ := fun j => by
    unfold dirDeriv
    have h1 := ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp x
      (hw.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change ‖fderiv ℝ (⇑Complex.conjCLE.toContinuousLinearMap ∘ w) x (e3 j)‖ = _
    rw [h1, ContinuousLinearMap.comp_apply]; exact Complex.norm_conj _
  simp_rw [h0, hj]

private noncomputable def mfrSunCrem (L M_A1 M_A2 M_q M_ψ1 M_ψ2 M_dψ M_pot : ℝ) (ξ : R3) : ℝ :=
  let L_tor := 2 * L
  let M_Amax := max M_A1 M_A2
  let E_ψ1 := Real.exp M_ψ1
  let E_ψ2 := Real.exp M_ψ2
  let R0 : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L * M_pot / Real.pi)
  let G0 : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot) ^ 2)
  let C_b : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
    (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
  E_ψ1 * E_ψ2 * (
    4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0 + L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
    C_b * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
    2 * M_Amax * G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0)) + 1

private lemma mfr_cgo_sun_aless_to_contradiction
    {L M_A1 M_A2 M_q q_min M_ψ1 M_ψ2 M_dψ M_pot1 M_pot2 M_pot W1 W2 s β : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    (hMψ1 : 0 ≤ M_ψ1) (hMψ2 : 0 ≤ M_ψ2) (hMdψ : 0 ≤ M_dψ)
    (hMp_nn : 0 ≤ M_pot) (hMp1_nn : 0 ≤ M_pot1) (hMp2_nn : 0 ≤ M_pot2)
    (hmp1 : M_pot1 ≤ M_pot) (hmp2 : M_pot2 ≤ M_pot)
    (hW1_nn : 0 ≤ W1)
    (hs_ge1 : 1 ≤ s) (hs_pos : 0 < s) (hβ_ge_s : s ≤ β)
    (B : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3}
    (hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s))
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : ∀ g h : H1CBox3 L,
      weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h)
    {ψ₁ ψ₂ : R3 → ℂ} (hψ1_cd : ContDiff ℝ 2 ψ₁) (hψ2_cd : ContDiff ℝ 2 ψ₂)
    (hψ1_b : ∀ x ∈ closedBox3 L, ‖ψ₁ x‖ ≤ M_ψ1) (hψ2_b : ∀ x ∈ closedBox3 L, ‖ψ₂ x‖ ≤ M_ψ2)
    (hdψ1_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₁ x‖ ≤ M_dψ)
    (hdψ2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₂ x‖ ≤ M_dψ)
    (hψ_sum : ∀ x : R3, ψ₁ x + ψ₂ x = polarCauchy3D (B 0) (B 1)
      (fun y => (⟪A₁ y - A₂ y, B 0⟫ : ℂ) - Complex.I * (⟪A₁ y - A₂ y, B 1⟫ : ℂ)) x)
    (r₁ r₂ : L2Torus3) (B1_S B2_S : Finset (Fin 3 → ℤ) → ℝ)
    (hr1_bd : ‖r₁‖ ≤ 4 * L * M_pot1 / (Real.pi * s))
    (hr2_bd : ‖r₂‖ ≤ 4 * L * M_pot2 / (Real.pi * s))
    (hr1S_L2 : ∀ S, ∫ x in boxSetND e3 L, ‖faddeevRemTrunc (permBasis3 B) (2 * L) r₁ S x‖ ^ 2 ≤
      (2 * L) ^ 3 * ‖r₁‖ ^ 2)
    (hr2S_L2 : ∀ S, ∫ x in boxSetND e3 L, ‖faddeevRemTrunc (permBasis3 B) (2 * L) r₂ S x‖ ^ 2 ≤
      (2 * L) ^ 3 * ‖r₂‖ ^ 2)
    (hdr1S_L2 : ∀ S, ∑ j : Fin 3, ∫ x in boxSetND e3 L,
      ‖dirDeriv (permBasis3 B) j (faddeevRemTrunc (permBasis3 B) (2 * L) r₁ S) x‖ ^ 2 ≤
        3 * (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot1) ^ 2)
    (hdr2S_L2 : ∀ S, ∑ j : Fin 3, ∫ x in boxSetND e3 L,
      ‖dirDeriv (permBasis3 B) j (faddeevRemTrunc (permBasis3 B) (2 * L) r₂ S) x‖ ^ 2 ≤
        3 * (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot2) ^ 2)
    (hv1S_H1 : ∀ S,
      let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
      let v1S : R3 → ℂ := fun x => cgoPlaneWave ζ₁ x * Complex.exp (ψ₁ x) *
        (1 + faddeevRemTrunc (permBasis3 B) (2 * L) r₁ S x)
      Real.sqrt (∫ x in boxSetND e3 L, ‖v1S x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j v1S x‖ ^ 2) ≤ W1)
    (hv2S_H1 : ∀ S,
      let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
      let v2S : R3 → ℂ := fun x => cgoPlaneWave ζ₂ x * Complex.exp (ψ₂ x) *
        (1 + faddeevRemTrunc (permBasis3 B) (2 * L) r₂ S x)
      Real.sqrt (∫ x in boxSetND e3 L, ‖v2S x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j v2S x‖ ^ 2) ≤ W2)
    (hB1_tend : Tendsto B1_S atTop (𝓝 0)) (hB2_tend : Tendsto B2_S atTop (𝓝 0))
    (hres1 : ∀ S,
      let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
      let v1S : R3 → ℂ := fun x => cgoPlaneWave ζ₁ x * Complex.exp (ψ₁ x) *
        (1 + faddeevRemTrunc (permBasis3 B) (2 * L) r₁ S x)
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ v1S x‖ ^ 2) ≤ B1_S S)
    (hres2 : ∀ S,
      let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
      let v2S : R3 → ℂ := fun x => cgoPlaneWave ζ₂ x * Complex.exp (ψ₂ x) *
        (1 + faddeevRemTrunc (permBasis3 B) (2 * L) r₂ S x)
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ (-1) q₂ v2S x‖ ^ 2) ≤ B2_S S)
    (hpos : 0 < ‖∫ x in boxSetND e3 L,
      Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
        ((⟪A₁ x - A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x - A₂ x, B 1⟫ : ℂ)) *
        Complex.exp (polarCauchy3D (B 0) (B 1)
          (fun y => (⟪A₁ y - A₂ y, B 0⟫ : ℂ) - Complex.I * (⟪A₁ y - A₂ y, B 1⟫ : ℂ)) x)‖)
    (hs_big :
      let I_sun : ℂ := ∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          ((⟪A₁ x - A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x - A₂ x, B 1⟫ : ℂ)) *
          Complex.exp (polarCauchy3D (B 0) (B 1)
            (fun y => (⟪A₁ y - A₂ y, B 0⟫ : ℂ) - Complex.I * (⟪A₁ y - A₂ y, B 1⟫ : ℂ)) x)
      2 * mfrSunCrem L M_A1 M_A2 M_q M_ψ1 M_ψ2 M_dψ M_pot ξ / ‖I_sun‖ + 1 ≤ s) : False := by
  set b := permBasis3 B
  set L_tor := 2 * L
  set M_Amax := max M_A1 M_A2
  set E_ψ1 := Real.exp M_ψ1
  set E_ψ2 := Real.exp M_ψ2
  set ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
  set μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
  set ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
  set ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
  set R0 : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L * M_pot / Real.pi)
  set G0 : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot) ^ 2)
  set C_b : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
    (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
  set C_rem : ℝ := E_ψ1 * E_ψ2 * (
    4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0 + L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
    C_b * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
    2 * M_Amax * G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0)) + 1
  set I_sun : ℂ := ∫ x in boxSetND e3 L,
    Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μΔA x *
      Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)
  set M_B : ℝ := (2 * (1 + M_A1) ^ 2 + M_q + 1) + (2 * (1 + M_A2) ^ 2 + M_q + 1)
  set c1 : ℝ := 1 / magCoercConst L M_A1 q_min
  set c2 : ℝ := 1 / magCoercConst L M_A2 q_min
  have hS_tend : Tendsto (fun S => 2 * M_B * (c1 * B1_S S * W2 + W1 * (c2 * B2_S S) +
      (c1 * B1_S S) * (c2 * B2_S S))) atTop (𝓝 0) := by
    have h1 := ((hB1_tend.const_mul c1).mul_const W2)
    have h2 := (hB2_tend.const_mul c2).const_mul W1
    have h3 := (hB1_tend.const_mul c1).mul (hB2_tend.const_mul c2)
    simpa using ((h1.add h2).add h3).const_mul (2 * M_B)
  have hS_small : ∃ S : Finset (Fin 3 → ℤ),
      2 * M_B * (c1 * B1_S S * W2 + W1 * (c2 * B2_S S) + (c1 * B1_S S) * (c2 * B2_S S)) < 1 := by
    have hev := (Metric.tendsto_atTop.mp hS_tend) 1 zero_lt_one
    obtain ⟨S, hS⟩ := hev
    refine ⟨S, ?_⟩
    have h := hS S le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  obtain ⟨S, hS_err⟩ := hS_small
  set r1S := faddeevRemTrunc b L_tor r₁ S
  set r2S := faddeevRemTrunc b L_tor r₂ S
  set v1S : R3 → ℂ := fun x => cgoPlaneWave ζ₁ x * Complex.exp (ψ₁ x) * (1 + r1S x)
  set v2S : R3 → ℂ := fun x => cgoPlaneWave ζ₂ x * Complex.exp (ψ₂ x) * (1 + r2S x)
  set w2S : R3 → ℂ := fun x => conj (v2S x)
  have hr1S_cd : ContDiff ℝ 2 r1S := (contDiff_faddeevRemTrunc b L_tor r₁ S).of_le (by simp)
  have hr2S_cd : ContDiff ℝ 2 r2S := (contDiff_faddeevRemTrunc b L_tor r₂ S).of_le (by simp)
  have hv1S_cd : ContDiff ℝ 2 v1S :=
    (((contDiff_cgoPlaneWave ζ₁).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ1_cd)).mul
      (contDiff_const.add hr1S_cd)
  have hv2S_cd : ContDiff ℝ 2 v2S :=
    (((contDiff_cgoPlaneWave ζ₂).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ2_cd)).mul
      (contDiff_const.add hr2S_cd)
  have hw2S_cd : ContDiff ℝ 2 w2S := Complex.conjCLE.contDiff.comp hv2S_cd
  have haless := weakMagSchrod_general_complex_alessandrini_quasimode_3D hL hMA1 hMA2 hMq
    (fun j => (hA₁_cd j).of_le (by norm_num)) (fun j => (hA₂_cd j).of_le (by norm_num))
    hA₁_c hA₂_c hA₁_b hA₂_b hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 heq
    hv1S_cd hw2S_cd
  have hg_norm : ‖embH1Mag L hL (fun x => (v1S x).re) (fun x => (v1S x).im)
      ((Complex.reCLM.contDiff.comp hv1S_cd).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hv1S_cd).of_le (by norm_num))‖ ≤ W1 := by
    rw [mfr_norm_embH1Mag_eq hL (hv1S_cd.of_le (by norm_num))]; exact hv1S_H1 S
  have hh_norm : ‖embH1Mag L hL (fun x => (w2S x).re) (fun x => (w2S x).im)
      ((Complex.reCLM.contDiff.comp hw2S_cd).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw2S_cd).of_le (by norm_num))‖ ≤ W2 := by
    rw [mfr_norm_embH1Mag_eq hL (hw2S_cd.of_le (by norm_num))]
    simp_rw [w2S, mfr_conj_H1_norm_sq (hv2S_cd.of_le (by norm_num))]
    exact hv2S_H1 S
  have hE2_eq : Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ 1 q₂ w2S x‖ ^ 2) =
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ (-1) q₂ v2S x‖ ^ 2) := by
    congr 1; refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    change ‖magSchrodOpC A₂ 1 q₂ (fun y => conj (v2S y)) x‖ ^ 2 = _
    rw [magSchrodOpC_conj hv2S_cd x, Complex.norm_conj]
  have haless_lt1 : ‖∫ x in boxSetND e3 L,
      (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x * conj (w2S x) +
        Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
      (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x))‖ ≤ 1 := by
    have hc1_nn : 0 ≤ c1 := div_nonneg zero_le_one (magCoercConst_pos hL hcoerc1).le
    have hc2_nn : 0 ≤ c2 := div_nonneg zero_le_one (magCoercConst_pos hL hcoerc2).le
    have hE1_le : c1 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ v1S x‖ ^ 2) ≤
        c1 * B1_S S := mul_le_mul_of_nonneg_left (hres1 S) hc1_nn
    have hE2_le : c2 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ 1 q₂ w2S x‖ ^ 2) ≤
        c2 * B2_S S := by rw [hE2_eq]; exact mul_le_mul_of_nonneg_left (hres2 S) hc2_nn
    have hMB_nn : 0 ≤ M_B := by dsimp only [M_B]; positivity
    have h1 := mul_le_mul hE1_le hh_norm (norm_nonneg _)
      (mul_nonneg hc1_nn (Real.sqrt_nonneg _ |>.trans (hres1 S)))
    have h2 := mul_le_mul hg_norm hE2_le (mul_nonneg hc2_nn (Real.sqrt_nonneg _)) hW1_nn
    have h3 := mul_le_mul hE1_le hE2_le (mul_nonneg hc2_nn (Real.sqrt_nonneg _))
      (mul_nonneg hc1_nn ((Real.sqrt_nonneg _).trans (hres1 S)))
    have hrhs_le : 2 * M_B *
        (c1 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ v1S x‖ ^ 2) *
          ‖embH1Mag L hL (fun x => (w2S x).re) (fun x => (w2S x).im)
            ((Complex.reCLM.contDiff.comp hw2S_cd).of_le (by norm_num))
            ((Complex.imCLM.contDiff.comp hw2S_cd).of_le (by norm_num))‖ +
          ‖embH1Mag L hL (fun x => (v1S x).re) (fun x => (v1S x).im)
            ((Complex.reCLM.contDiff.comp hv1S_cd).of_le (by norm_num))
            ((Complex.imCLM.contDiff.comp hv1S_cd).of_le (by norm_num))‖ *
          (c2 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ 1 q₂ w2S x‖ ^ 2)) +
          (c1 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ v1S x‖ ^ 2)) *
          (c2 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ 1 q₂ w2S x‖ ^ 2))) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3)
        (by positivity)).trans hS_err.le
    exact haless.trans hrhs_le
  have hR0_nn : 0 ≤ R0 := by dsimp only [R0]; positivity
  have hG0_nn : 0 ≤ G0 := Real.sqrt_nonneg _
  have hr1_L2 : ∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2 ≤ (R0 / s) ^ 2 := by
    have h1 : ‖r₁‖ ≤ 4 * L * M_pot / (Real.pi * s) := hr1_bd.trans (by gcongr)
    have h2 := (hr1S_L2 S).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity))
    refine h2.trans_eq ?_
    symm; dsimp only [R0]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hr2_L2 : ∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2 ≤ (R0 / s) ^ 2 := by
    have h1 : ‖r₂‖ ≤ 4 * L * M_pot / (Real.pi * s) := hr2_bd.trans (by gcongr)
    have h2 := (hr2S_L2 S).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity))
    refine h2.trans_eq ?_
    symm; dsimp only [R0]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h12_s : L_tor + 1 / (2 * s) ≤ L_tor + 1 := by
    have : 1 / (2 * s) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hgr1_L2 : ∫ x in boxSetND e3 L,
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S x‖ ^ 2)) ^ 2 ≤ G0 ^ 2 :=
    mfr_grad_e3_L2_le b hr1S_cd (by
      rw [Real.sq_sqrt (by positivity)]; exact (hdr1S_L2 S).trans (by gcongr))
  have hgr2_L2 : ∫ x in boxSetND e3 L,
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S x‖ ^ 2)) ^ 2 ≤ G0 ^ 2 :=
    mfr_grad_e3_L2_le b hr2S_cd (by
      rw [Real.sq_sqrt (by positivity)]; exact (hdr2S_L2 S).trans (by gcongr))
  obtain ⟨remFun, hpt_decomp, hrem_int_bd⟩ :=
    mfr_cgo_sun_rem_integral_le hL hMA1 hMA2 hMq hMψ1 hMψ2 hMdψ hR0_nn hG0_nn B
      hs_ge1 hs_pos hβ_ge_s hβ_sub_s
      hA₁_c hA₂_c hA₁_b hA₂_b hq₁_c hq₂_c hq₁_b hq₂_b hψ1_cd hψ2_cd hψ1_b hψ2_b hdψ1_b hdψ2_b
      hψ_sum hr1S_cd hr2S_cd hr1_L2 hr2_L2 hgr1_L2 hgr2_L2
  have hmain_int : ∫ x in boxSetND e3 L,
      (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x * conj (w2S x) +
        Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
      (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x)) =
      2 * (s : ℂ) * I_sun + ∫ x in boxSetND e3 L, remFun x := by
    have hsun_i : IntegrableOn (fun x => 2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
        μΔA x * Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x))) (boxSetND e3 L) volume := by
      have hΔAc : Continuous ΔA := hA₁_c.sub hA₂_c
      have hμΔc : Continuous μΔA :=
        (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)))
      have hψΔc : Continuous (polarCauchy3D (B 0) (B 1) μΔA) := by
        rw [show polarCauchy3D (B 0) (B 1) μΔA = fun x => ψ₁ x + ψ₂ x from
          funext fun x => (hψ_sum x).symm]
        exact hψ1_cd.continuous.add hψ2_cd.continuous
      have hc : Continuous (fun x => 2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          μΔA x * Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x))) :=
        continuous_const.mul (((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul hμΔc).mul
          (Complex.continuous_exp.comp hψΔc))
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hrem_i' : IntegrableOn remFun (boxSetND e3 L) volume := by
      have hmain_c : Continuous (fun x => (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          dirDeriv e3 j v1S x * conj (w2S x) + Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          v1S x * conj (dirDeriv e3 j w2S x))) +
          (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x))) := by
        have hd1 : ∀ j : Fin 3, Continuous (dirDeriv e3 j v1S) := fun j =>
          (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
            (hv1S_cd.continuous_fderiv (by norm_num))
        have hd2 : ∀ j : Fin 3, Continuous (dirDeriv e3 j w2S) := fun j =>
          (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
            (hw2S_cd.continuous_fderiv (by norm_num))
        have hΔAj : ∀ j : Fin 3, Continuous (fun x => ((A₁ x j - A₂ x j : ℝ) : ℂ)) := fun j =>
          Complex.continuous_ofReal.comp (((EuclideanSpace.proj j).continuous.comp hA₁_c).sub
            ((EuclideanSpace.proj j).continuous.comp hA₂_c))
        exact (mfr_cont_finset_sum _ fun j _ =>
          ((((continuous_const.mul (hΔAj j)).mul (hd1 j)).mul
            (Complex.continuous_conj.comp hw2S_cd.continuous)).add
          (((continuous_const.mul (hΔAj j)).mul hv1S_cd.continuous).mul
            (Complex.continuous_conj.comp (hd2 j))))).add
          (((Complex.continuous_ofReal.comp
            ((((hA₁_c.norm.pow 2).sub (hA₂_c.norm.pow 2)).add hq₁_c).sub hq₂_c)).mul
              hv1S_cd.continuous).mul
            (Complex.continuous_conj.comp hw2S_cd.continuous))
      have hmi : IntegrableOn (fun x => (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          dirDeriv e3 j v1S x * conj (w2S x) + Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          v1S x * conj (dirDeriv e3 j w2S x))) +
          (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x)))
          (boxSetND e3 L) volume :=
        (hmain_c.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
          (boxSetND_subset_closedBox3 L)
      have heq_r : remFun = fun x => ((∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          dirDeriv e3 j v1S x * conj (w2S x) + Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          v1S x * conj (dirDeriv e3 j w2S x))) +
          (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x))) -
          2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μΔA x *
            Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)) :=
        funext fun x => eq_sub_of_add_eq' (hpt_decomp x).symm
      rw [heq_r]; exact hmi.sub hsun_i
    rw [setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => hpt_decomp x,
      integral_add hsun_i hrem_i', integral_const_mul]
  rw [hmain_int] at haless_lt1
  have h2sI : 2 * s * ‖I_sun‖ ≤ 1 + 2 * C_rem := by
    have htri := norm_sub_le (2 * (s : ℂ) * I_sun + ∫ x in boxSetND e3 L, remFun x)
      (∫ x in boxSetND e3 L, remFun x)
    rw [add_sub_cancel_right, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs_pos] at htri
    have hrem_le : ‖∫ x in boxSetND e3 L, remFun x‖ ≤ 2 * C_rem := hrem_int_bd
    exact htri.trans (add_le_add haless_lt1 hrem_le)
  have hmul_s : 2 * C_rem + ‖I_sun‖ ≤ s * ‖I_sun‖ := by
    have hs_big' : 2 * C_rem / ‖I_sun‖ + 1 ≤ s := by simpa [mfrSunCrem, C_rem] using hs_big
    have h1 := mul_le_mul_of_nonneg_right hs_big' hpos.le
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at h1; exact h1
  have hCrem_ge1 : 1 ≤ C_rem := by
    have hL32 : 0 ≤ L ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hL _).le
    have hMA : 0 ≤ M_Amax := by dsimp only [M_Amax]; positivity
    have hCb : 0 ≤ C_b := by dsimp only [C_b, M_Amax]; positivity
    dsimp only [C_rem]
    exact le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity))
  linarith

private lemma mfr_polarCauchy3D_psi_bounds
    {L M_A1 M_A2 M_dA M_ddA : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA)
    (B : OrthonormalBasis (Fin 3) ℝ R3)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_supp : ∀ x, x ∉ boxSetND e3 L → A₁ x = 0)
    (hA₂_supp : ∀ x, x ∉ boxSetND e3 L → A₂ x = 0)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₂ y j)) x| ≤ M_ddA) :
    let b := permBasis3 B
    let μA₁ : R3 → ℂ := fun x => (⟪A₁ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x, B 1⟫ : ℂ)
    let μA₂ : R3 → ℂ := fun x => (⟪A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₂ x, B 1⟫ : ℂ)
    let ψ₁ : R3 → ℂ := polarCauchy3D (B 0) (B 1) μA₁
    let ψ₂ : R3 → ℂ := polarCauchy3D (B 0) (B 1) (fun x => -μA₂ x)
    ContDiff ℝ 2 ψ₁ ∧ ContDiff ℝ 2 ψ₂ ∧
    (∀ x : R3, Complex.I * (dirDeriv B 0 ψ₁ x - Complex.I * dirDeriv B 1 ψ₁ x) = μA₁ x) ∧
    (∀ x : R3, Complex.I * (dirDeriv B 0 ψ₂ x - Complex.I * dirDeriv B 1 ψ₂ x) = -μA₂ x) ∧
    (∀ x : R3, ψ₁ x + ψ₂ x = polarCauchy3D (B 0) (B 1)
      (fun y => (⟪A₁ y - A₂ y, B 0⟫ : ℂ) - Complex.I * (⟪A₁ y - A₂ y, B 1⟫ : ℂ)) x) ∧
    (∀ x ∈ closedBox3 L, ‖ψ₁ x‖ ≤ 2 * Real.sqrt 2 * L * M_A1) ∧
    (∀ x ∈ closedBox3 L, ‖ψ₂ x‖ ≤ 2 * Real.sqrt 2 * L * M_A2) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j ψ₁ x‖ ≤ 6 * Real.sqrt 2 * L * M_dA) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j ψ₂ x‖ ≤ 6 * Real.sqrt 2 * L * M_dA) ∧
    (∀ x ∈ closedBox3 L, ‖laplacian ψ₁ x‖ ≤ 54 * Real.sqrt 2 * L * M_ddA) ∧
    (∀ x ∈ closedBox3 L, ‖laplacian ψ₂ x‖ ≤ 54 * Real.sqrt 2 * L * M_ddA) := by
  intro b μA₁ μA₂ ψ₁ ψ₂
  set ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
  set μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
  obtain ⟨hμ1_cd, hμ1_supp, hμ1_bd, hdμ1_bd, hddμ1_bd⟩ :=
    mfr_muA_c2_bounds hL hMA1 B b hA₁_cd hA₁_supp hA₁_b hdA₁_b hddA₁_b
  obtain ⟨hμ2_cd, hμ2_supp, hμ2_bd, hdμ2_bd, hddμ2_bd⟩ :=
    mfr_muA_c2_bounds hL hMA2 B b hA₂_cd hA₂_supp hA₂_b hdA₂_b hddA₂_b
  -- `C²` regularity, `L^∞` bounds, and exact 3D transport PDE for `ψ₁` and `ψ₂`:
  obtain ⟨hψ1_cd, hdψ1_eq, hddψ1_eq⟩ := polarCauchy3D_contDiff2 hL B b hμ1_cd hμ1_supp
  obtain ⟨_, _, hψ1_pde⟩ := polarCauchy3D_contDiff1_fderiv_and_pde hL B
    (hμ1_cd.of_le (by norm_num)) hμ1_supp
  obtain ⟨hψ2_cd, hdψ2_eq, hddψ2_eq⟩ := polarCauchy3D_contDiff2 hL B b hμ2_cd.neg
    (fun x hx => by simp [hμ2_supp x hx])
  obtain ⟨_, _, hψ2_pde⟩ := polarCauchy3D_contDiff1_fderiv_and_pde hL B
    (hμ2_cd.neg.of_le (by norm_num)) (fun x hx => by simp [hμ2_supp x hx])
  have hψ_sum : ∀ x : R3, ψ₁ x + ψ₂ x = polarCauchy3D (B 0) (B 1) μΔA x := fun x => by
    have hμΔ_eq : μΔA = fun y => μA₁ y - μA₂ y := funext fun y => by
      dsimp only [μΔA, μA₁, μA₂, ΔA]
      simp only [inner_sub_left, Complex.ofReal_sub]; ring
    rw [hμΔ_eq, polarCauchy3D_sub hL B hμ1_cd.continuous hμ2_cd.continuous hμ1_supp hμ2_supp x]
    dsimp only [ψ₁, ψ₂]; rw [polarCauchy3D_neg]; ring
  -- Explicit `s`-independent bounds on `ψ₁, ψ₂` and their derivatives on `closedBox3 L`:
  set M_ψ1 : ℝ := 2 * Real.sqrt 2 * L * M_A1
  set M_ψ2 : ℝ := 2 * Real.sqrt 2 * L * M_A2
  set M_dψ : ℝ := 6 * Real.sqrt 2 * L * M_dA
  set M_ddψ : ℝ := 54 * Real.sqrt 2 * L * M_ddA
  have hψ1_b : ∀ x ∈ closedBox3 L, ‖ψ₁ x‖ ≤ M_ψ1 := fun x hx => by
    have h := norm_polarCauchy3D_le (M := Real.sqrt 2 * M_A1) hL (by positivity) B
      hμ1_cd.continuous hμ1_supp hμ1_bd hx
    dsimp only [M_ψ1]; linarith
  have hψ2_b : ∀ x ∈ closedBox3 L, ‖ψ₂ x‖ ≤ M_ψ2 := fun x hx => by
    have h := norm_polarCauchy3D_le (M := Real.sqrt 2 * M_A2) hL (by positivity) B
      hμ2_cd.neg.continuous (fun y hy => by simp [hμ2_supp y hy])
      (fun y hy => by change ‖-μA₂ y‖ ≤ _; rw [norm_neg]; exact hμ2_bd y hy) hx
    dsimp only [M_ψ2]; linarith
  have hdψ1_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j ψ₁ x‖ ≤ M_dψ := fun j x hx => by
    rw [hdψ1_eq j x]
    have h := norm_polarCauchy3D_le (M := 3 * Real.sqrt 2 * M_dA) hL (by positivity) B
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (hμ1_cd.continuous_fderiv (by norm_num)))
      (mfr_dirDeriv_vanish_outside_box b (hμ1_cd.of_le (by norm_num)) hμ1_supp j) (hdμ1_bd j) hx
    have heq : 2 * L * (3 * Real.sqrt 2 * M_dA) = M_dψ := by dsimp only [M_dψ]; ring
    exact h.trans_eq heq
  have hdψ2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j ψ₂ x‖ ≤ M_dψ := fun j x hx => by
    rw [hdψ2_eq j x]
    have hneg_d : ∀ y, dirDeriv b j (fun z => -μA₂ z) y = -dirDeriv b j μA₂ y := fun y => by
      unfold dirDeriv
      have hf : (fun z => -μA₂ z) = -μA₂ := rfl
      rw [hf, fderiv_neg]; rfl
    have h := norm_polarCauchy3D_le (M := 3 * Real.sqrt 2 * M_dA) hL (by positivity) B
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (hμ2_cd.neg.continuous_fderiv (by norm_num)))
      (mfr_dirDeriv_vanish_outside_box b (hμ2_cd.neg.of_le (by norm_num))
        (fun y hy => by simp [hμ2_supp y hy]) j)
      (fun y hy => by
        change ‖dirDeriv b j (fun z => -μA₂ z) y‖ ≤ _
        rw [hneg_d y, norm_neg]; exact hdμ2_bd j y hy) hx
    have heq : 2 * L * (3 * Real.sqrt 2 * M_dA) = M_dψ := by dsimp only [M_dψ]; ring
    exact h.trans_eq heq
  have hddψ1_b : ∀ x ∈ closedBox3 L, ‖laplacian ψ₁ x‖ ≤ M_ddψ := fun x hx => by
    rw [laplacian_eq_sum_dirDeriv2 b ψ₁ x]
    have hsum_eq : ∑ j : Fin 3, dirDeriv2 b j ψ₁ x =
        ∑ j : Fin 3, dirDeriv b j (dirDeriv b j ψ₁) x :=
      Finset.sum_congr rfl fun j _ => mfr_dirDeriv2_eq_dirDeriv_dirDeriv b j hψ1_cd x
    rw [hsum_eq]
    have hterm : ∀ j : Fin 3, ‖dirDeriv b j (dirDeriv b j ψ₁) x‖ ≤ 18 * Real.sqrt 2 * L * M_ddA :=
      fun j => by
        rw [hddψ1_eq j x]
        have hd1 : ContDiff ℝ 1 (dirDeriv b j μA₁) :=
          (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp
            (hμ1_cd.fderiv_right (m := 1) (by norm_num))
        have h := norm_polarCauchy3D_le (M := 9 * Real.sqrt 2 * M_ddA) hL (by positivity) B
          ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
            (hd1.continuous_fderiv (by norm_num)))
          (mfr_dirDeriv_vanish_outside_box b hd1
            (mfr_dirDeriv_vanish_outside_box b (hμ1_cd.of_le (by norm_num)) hμ1_supp j) j)
          (hddμ1_bd j) hx
        exact h.trans_eq (by ring)
    calc ‖∑ j : Fin 3, dirDeriv b j (dirDeriv b j ψ₁) x‖
        ≤ ∑ _j : Fin 3, 18 * Real.sqrt 2 * L * M_ddA :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
      _ = M_ddψ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_ddψ]
          ring
  have hddψ2_b : ∀ x ∈ closedBox3 L, ‖laplacian ψ₂ x‖ ≤ M_ddψ := fun x hx => by
    rw [laplacian_eq_sum_dirDeriv2 b ψ₂ x]
    have hsum_eq : ∑ j : Fin 3, dirDeriv2 b j ψ₂ x =
        ∑ j : Fin 3, dirDeriv b j (dirDeriv b j ψ₂) x :=
      Finset.sum_congr rfl fun j _ => mfr_dirDeriv2_eq_dirDeriv_dirDeriv b j hψ2_cd x
    rw [hsum_eq]
    have hterm : ∀ j : Fin 3, ‖dirDeriv b j (dirDeriv b j ψ₂) x‖ ≤ 18 * Real.sqrt 2 * L * M_ddA :=
      fun j => by
        rw [hddψ2_eq j x]
        have hd1 : ContDiff ℝ 1 (dirDeriv b j (fun z => -μA₂ z)) :=
          (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp
            (hμ2_cd.neg.fderiv_right (m := 1) (by norm_num))
        have hneg2 : ∀ y, dirDeriv b j (dirDeriv b j (fun z => -μA₂ z)) y =
            -dirDeriv b j (dirDeriv b j μA₂) y := fun y => by
          have h1 : dirDeriv b j (fun z => -μA₂ z) = -dirDeriv b j μA₂ := funext fun z => by
            unfold dirDeriv
            have hf : (fun w => -μA₂ w) = -μA₂ := rfl
            rw [hf, fderiv_neg]; rfl
          rw [h1]; unfold dirDeriv; rw [fderiv_neg]; rfl
        have h := norm_polarCauchy3D_le (M := 9 * Real.sqrt 2 * M_ddA) hL (by positivity) B
          ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
            (hd1.continuous_fderiv (by norm_num)))
          (mfr_dirDeriv_vanish_outside_box b hd1
            (mfr_dirDeriv_vanish_outside_box b (hμ2_cd.neg.of_le (by norm_num))
            (fun y hy => by simp [hμ2_supp y hy]) j) j)
          (fun y hy => by
            change ‖dirDeriv b j (dirDeriv b j (fun z => -μA₂ z)) y‖ ≤ _
            rw [hneg2 y, norm_neg]; exact hddμ2_bd j y hy) hx
        exact h.trans_eq (by ring)
    calc ‖∑ j : Fin 3, dirDeriv b j (dirDeriv b j ψ₂) x‖
        ≤ ∑ _j : Fin 3, 18 * Real.sqrt 2 * L * M_ddA :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
      _ = M_ddψ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_ddψ]
          ring
  exact ⟨hψ1_cd, hψ2_cd, hψ1_pde, hψ2_pde, hψ_sum, hψ1_b, hψ2_b, hdψ1_b, hdψ2_b, hddψ1_b, hddψ2_b⟩

/-- **Leading `O(s)` CGO Asymptotic to Sun's Nonlinear Magnetic Integral:**
Under `weakMagSchrodDtN (A₁, q₁) = weakMagSchrodDtN (A₂, q₂)` for compactly supported `C²`
magnetic potentials `A₁, A₂` satisfying the explicit `C¹` smallness bound
`6 * (6 * √2 * L * M_dA + M_A) * (2 * L) < 1 / 2` and continuous coercive `q₁, q₂`, for EVERY
frequency `ξ : R3` and EVERY orthonormal basis `B` with `⟪ξ, B 0⟫ = 0` and `⟪ξ, B 1⟫ = 0`:
`∫_{Q_L} e^{i ⟪-ξ, x⟫} (μ · ΔA(x)) e^{polarCauchy3D (B 0) (B 1) (μ · ΔA) x} dx = 0`! -/
theorem polarCauchy_cgo_sun_integral_eq_zero
    {L M_A1 M_A2 M_dA M_ddA M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_supp : ∀ x, x ∉ boxSetND e3 L → A₁ x = 0)
    (hA₂_supp : ∀ x, x ∉ boxSetND e3 L → A₂ x = 0)
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₂ y j)) x| ≤ M_ddA)
    (hsmall1 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A1) * (2 * L) < 1 / 2)
    (hsmall2 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A2) * (2 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : ∀ g h : H1CBox3 L,
      weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h)
    (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3) (hξ0 : ⟪ξ, B 0⟫ = 0) (hξ1 : ⟪ξ, B 1⟫ = 0) :
    let ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
    let μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
    ∫ x in boxSetND e3 L,
      Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μΔA x *
        Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x) = 0 := by
  intro ΔA μΔA
  set b := permBasis3 B
  obtain ⟨hb0, hb1, hb2⟩ := permBasis3_apply B
  set μA₁ : R3 → ℂ := fun x => (⟪A₁ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x, B 1⟫ : ℂ)
  set μA₂ : R3 → ℂ := fun x => (⟪A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₂ x, B 1⟫ : ℂ)
  set ψ₁ : R3 → ℂ := polarCauchy3D (B 0) (B 1) μA₁
  set ψ₂ : R3 → ℂ := polarCauchy3D (B 0) (B 1) (fun x => -μA₂ x)
  obtain ⟨hψ1_cd, hψ2_cd, hψ1_pde, hψ2_pde, hψ_sum, hψ1_b, hψ2_b, hdψ1_b, hdψ2_b, hddψ1_b,
      hddψ2_b⟩ :=
    mfr_polarCauchy3D_psi_bounds hL hMA1 hMA2 hMdA hMddA B
      hA₁_cd hA₂_cd hA₁_supp hA₂_supp hA₁_b hA₂_b hdA₁_b hdA₂_b hddA₁_b hddA₂_b
  set M_ψ1 : ℝ := 2 * Real.sqrt 2 * L * M_A1
  set M_ψ2 : ℝ := 2 * Real.sqrt 2 * L * M_A2
  set M_dψ : ℝ := 6 * Real.sqrt 2 * L * M_dA
  set M_ddψ : ℝ := 54 * Real.sqrt 2 * L * M_ddA
  set M_div : ℝ := 3 * M_dA
  -- Now prove `‖I_sun‖ ≤ C(ξ) / s` for ALL sufficiently large `s`, hence `I_sun = 0`!
  set I_sun : ℂ := ∫ x in boxSetND e3 L,
    Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μΔA x *
      Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)
  apply norm_le_zero_iff.mp
  by_contra hpos
  push Not at hpos
  set M_Amax : ℝ := max M_A1 M_A2
  set M_Trem : ℝ := 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ)
  set M_pot : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div + M_Trem
  have hMT_nn : 0 ≤ M_Trem := by dsimp only [M_Trem, M_Amax, M_dψ]; positivity
  have hMp_nn : 0 ≤ M_pot := by dsimp only [M_pot, M_Amax, M_dψ, M_ddψ, M_div]; positivity
  -- Choose `s` large enough so contraction holds for BOTH pairs AND `C(ξ)/s < ‖I_sun‖`!
  set C_rem : ℝ := mfrSunCrem L M_A1 M_A2 M_q M_ψ1 M_ψ2 M_dψ M_pot ξ
  have hs_ex : ∃ s : ℝ, 1 ≤ s ∧ ‖ξ‖ ^ 2 + 1 ≤ s ∧
      4 * (6 * (M_dψ + M_Amax) / 2 + M_pot * (L / Real.pi)) + 1 ≤ s ∧
      2 * C_rem / ‖I_sun‖ + 1 ≤ s :=
    ⟨max (max 1 (‖ξ‖ ^ 2 + 1))
      (max (4 * (6 * (M_dψ + M_Amax) / 2 + M_pot * (L / Real.pi)) + 1) (2 * C_rem / ‖I_sun‖ + 1)),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  obtain ⟨s, hs_ge1, hs_ge_xi2, hs1, hs_big⟩ := hs_ex
  have hs_pos : 0 < s := by linarith
  have hs_contr : 6 * (M_dψ + M_Amax) * (1 / (2 * s)) +
      M_pot * (2 * L / (2 * Real.pi * s)) ≤ 1 / 4 := by
    have hnum : 6 * (M_dψ + M_Amax) / 2 + M_pot * (L / Real.pi) ≤ s / 4 := by linarith
    have heq : 6 * (M_dψ + M_Amax) * (1 / (2 * s)) + M_pot * (2 * L / (2 * Real.pi * s)) =
        (6 * (M_dψ + M_Amax) / 2 + M_pot * (L / Real.pi)) / s := by
      field_simp [hs_pos.ne', Real.pi_pos.ne']
    rw [heq, div_le_iff₀ hs_pos]; linarith
  have hβ_ex : ∃ β : ℝ, β ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 ∧ s ≤ β :=
    ⟨Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4), Real.sq_sqrt (by positivity),
      (Real.sqrt_sq hs_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ ‖ξ‖ ^ 2 / 4 by positivity]))⟩
  obtain ⟨β, hβ_sq, hβ_ge_s⟩ := hβ_ex
  have hβ_pos : 0 < β := lt_of_lt_of_le hs_pos hβ_ge_s
  have hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s) := by
    have hprod : (β - s) * (β + s) = ‖ξ‖ ^ 2 / 4 := by
      calc (β - s) * (β + s) = β ^ 2 - s ^ 2 := by ring
        _ = ‖ξ‖ ^ 2 / 4 := by rw [hβ_sq]; ring
    have hge : 2 * s ≤ β + s := by linarith
    have hnn : 0 ≤ β - s := by linarith
    have hle : (β - s) * (2 * s) ≤ ‖ξ‖ ^ 2 / 4 :=
      (mul_le_mul_of_nonneg_left hge hnn).trans_eq hprod
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * s)]
    calc (β - s) * (8 * s) = 4 * ((β - s) * (2 * s)) := by ring
      _ ≤ 4 * (‖ξ‖ ^ 2 / 4) := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = ‖ξ‖ ^ 2 := by ring
  -- Construct `ζ₁` (`σ = +1`) and `ζ₂` (`σ = -1`) with `ζ₁ + ζ₂ = (-ξ, 0)`:
  let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
  let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
  obtain ⟨hcdot1, hcdot2, hTrem1, hTrem2⟩ :=
    mfr_cgo_pair_transport_bounds hMA1 hMA2 (by dsimp only [M_dψ]; positivity)
      B hξ0 hξ1 hs_pos hβ_sq hβ_ge_s hβ_sub_s hs_ge_xi2 hA₁_b hA₂_b hdψ1_b hdψ2_b
      hψ1_pde hψ2_pde
  -- Apply `generalPhase_magFaddeevQuasi3D` to `(A₁, q₁, σ = 1)` and `(A₂, q₂, σ = -1)`!
  have hdiv1 : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A₁ y j) x| ≤ M_div :=
    fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc ∑ j : Fin 3, |dirDerivR e3 j (fun y => A₁ y j) x| ≤ ∑ _j : Fin 3, M_dA :=
            Finset.sum_le_sum fun j _ => hdA₁_b j j x hx
        _ = M_div := by simp [M_div])
  have hdiv2 : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A₂ y j) x| ≤ M_div :=
    fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc ∑ j : Fin 3, |dirDerivR e3 j (fun y => A₂ y j) x| ≤ ∑ _j : Fin 3, M_dA :=
            Finset.sum_le_sum fun j _ => hdA₂_b j j x hx
        _ = M_div := by simp [M_div])
  have hcontr1 : 6 * (M_dψ + M_A1) * (2 * L + 1 / (2 * s)) +
      (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem) *
        (2 * L / (2 * Real.pi * s)) ≤ 3 / 4 := by
    have hleA : M_A1 ≤ M_Amax := le_max_left _ _
    have hmp : M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem ≤
        M_pot := by
      have hMdψ_nn : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
      have hA_le : M_A1 ≤ M_Amax := hleA
      dsimp only [M_pot]; gcongr
    have h1 : 6 * (M_dψ + M_A1) * (2 * L) < 1 / 2 := by dsimp only [M_dψ]; exact hsmall1
    have h2 : 6 * (M_dψ + M_A1) * (1 / (2 * s)) ≤ 6 * (M_dψ + M_Amax) * (1 / (2 * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem) *
        (2 * L / (2 * Real.pi * s)) ≤ M_pot * (2 * L / (2 * Real.pi * s)) :=
      mul_le_mul_of_nonneg_right hmp (by positivity)
    linarith [show 6 * (M_dψ + M_A1) * (2 * L + 1 / (2 * s)) =
      6 * (M_dψ + M_A1) * (2 * L) + 6 * (M_dψ + M_A1) * (1 / (2 * s)) by ring]
  have hcontr2 : 6 * (M_dψ + M_A2) * (2 * L + 1 / (2 * s)) +
      (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem) *
        (2 * L / (2 * Real.pi * s)) ≤ 3 / 4 := by
    have hleA : M_A2 ≤ M_Amax := le_max_right _ _
    have hmp : M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem ≤
        M_pot := by
      have hMdψ_nn : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
      have hA_le : M_A2 ≤ M_Amax := hleA
      dsimp only [M_pot]; gcongr
    have h1 : 6 * (M_dψ + M_A2) * (2 * L) < 1 / 2 := by dsimp only [M_dψ]; exact hsmall2
    have h2 : 6 * (M_dψ + M_A2) * (1 / (2 * s)) ≤ 6 * (M_dψ + M_Amax) * (1 / (2 * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem) *
        (2 * L / (2 * Real.pi * s)) ≤ M_pot * (2 * L / (2 * Real.pi * s)) :=
      mul_le_mul_of_nonneg_right hmp (by positivity)
    linarith [show 6 * (M_dψ + M_A2) * (2 * L + 1 / (2 * s)) =
      6 * (M_dψ + M_A2) * (2 * L) + 6 * (M_dψ + M_A2) * (1 / (2 * s)) by ring]
  obtain ⟨r₁, hr1_bd, hr1S_L2, hdr1S_L2, hv1S_H1, B1_S, hB1_tend, hres1⟩ :=
    generalPhase_magFaddeevQuasi3D hL hMA1 hMq (by dsimp only [M_div]; positivity)
      (by dsimp only [M_ψ1]; positivity) (by dsimp only [M_dψ]; positivity)
      (by dsimp only [M_ddψ]; positivity) hMT_nn (by norm_num : |(1 : ℝ)| ≤ 1)
      (fun j => (hA₁_cd j).of_le (by norm_num)) hA₁_c hA₁_b hdiv1 hq₁_c hq₁_b
      hcdot1 hs_pos (show ζ₁.im = (-β) • b 2 by dsimp only [ζ₁]; rw [hb2])
      (by rw [abs_neg, abs_of_pos hβ_pos]; exact hβ_ge_s) hψ1_cd hψ1_b hdψ1_b hddψ1_b hTrem1 hcontr1
  obtain ⟨r₂, hr2_bd, hr2S_L2, hdr2S_L2, hv2S_H1, B2_S, hB2_tend, hres2⟩ :=
    generalPhase_magFaddeevQuasi3D hL hMA2 hMq (by dsimp only [M_div]; positivity)
      (by dsimp only [M_ψ2]; positivity) (by dsimp only [M_dψ]; positivity)
      (by dsimp only [M_ddψ]; positivity) hMT_nn (by norm_num : |(-1 : ℝ)| ≤ 1)
      (fun j => (hA₂_cd j).of_le (by norm_num)) hA₂_c hA₂_b hdiv2 hq₂_c hq₂_b
      hcdot2 hs_pos (show ζ₂.im = β • b 2 by dsimp only [ζ₂]; rw [hb2])
      (by rw [abs_of_pos hβ_pos]; exact hβ_ge_s) hψ2_cd hψ2_b hdψ2_b hddψ2_b hTrem2 hcontr2
  have hmp1 : M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem ≤
      M_pot := by
    have hMdψ_nn : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
    have hA_le : M_A1 ≤ M_Amax := le_max_left M_A1 M_A2
    dsimp only [M_pot]; gcongr
  have hmp2 : M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem ≤
      M_pot := by
    have hMdψ_nn : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
    have hA_le : M_A2 ≤ M_Amax := le_max_right M_A1 M_A2
    dsimp only [M_pot]; gcongr
  exact mfr_cgo_sun_aless_to_contradiction hL hMA1 hMA2 hMq
    (by dsimp only [M_ψ1]; positivity) (by dsimp only [M_ψ2]; positivity)
    (by dsimp only [M_dψ]; positivity)
    (by dsimp only [M_pot, M_Amax, M_dψ, M_ddψ, M_div]; positivity)
    (by dsimp only [M_dψ, M_ddψ, M_div]; positivity)
    (by dsimp only [M_dψ, M_ddψ, M_div]; positivity)
    hmp1 hmp2 (Real.sqrt_nonneg _) hs_ge1 hs_pos hβ_ge_s B hβ_sub_s
    hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_b hA₂_b hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 heq
    hψ1_cd hψ2_cd hψ1_b hψ2_b hdψ1_b hdψ2_b hψ_sum r₁ r₂ B1_S B2_S hr1_bd hr2_bd
    hr1S_L2 hr2S_L2 hdr1S_L2 hdr2S_L2 hv1S_H1 hv2S_H1 hB1_tend hB2_tend hres1 hres2 hpos hs_big
end PolarCauchyCGOSunLimitAndRecovery

/-!
## Section 6: Full Sun (1993) / NSU (1995) Nonlinear Recovery of `(curl A, q)` & Explicit Witnesses
-/

section FullNonlinearMagneticRecovery

/-- **Stage 1 Headline Theorem — Nonlinear 3D Magnetic Field Recovery (`curl A₁ = curl A₂`):**
Given ONLY equal realizable weak `H¹(Q_L; ℂ)` nonlinear magnetic Schrödinger DtN maps
`weakMagSchrodDtN (A₁, q₁) = weakMagSchrodDtN (A₂, q₂)` for compactly supported `C²` magnetic
potentials `(A₁, A₂)` satisfying the explicit `C¹` smallness condition
`6 * (6 * √2 * L * M_dA + M_A) * (2 * L) < 1 / 2` and continuous coercive electric potentials
`(q₁, q₂)` — with **NO** a priori assumption that `curl3D A₁ = curl3D A₂`,
**NO** `HasMagFourierBound`,
and **NO** equal-potential assumption:
1. **`∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x`** (the magnetic field `B = ∇ × A` is uniquely
   determined everywhere on `closedBox3 L`!), AND
2. **`∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧ ∀ x, A₂ x = A₁ x + ∇φ x`** (the two
   magnetic potentials are exact `U(1)` gauge equivalents via a boundary-vanishing `C²` gauge!). -/
theorem nonlinear_magField_recovery_3D
    {L M_A1 M_A2 M_dA M_ddA M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_supp : ∀ x, x ∉ boxSetND e3 L → A₁ x = 0)
    (hA₂_supp : ∀ x, x ∉ boxSetND e3 L → A₂ x = 0)
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₂ y j)) x| ≤ M_ddA)
    (hsmall1 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A1) * (2 * L) < 1 / 2)
    (hsmall2 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A2) * (2 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : ∀ g h : H1CBox3 L,
      weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h) :
    (∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x) ∧
    (∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) := by
  set ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
  have hΔA_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => ΔA x j) := fun j =>
    ((hA₁_cd j).sub (hA₂_cd j)).of_le (by norm_num)
  have hΔA_supp : ∀ x, x ∉ boxSetND e3 L → ΔA x = 0 := fun x hx => by
    dsimp only [ΔA]; rw [hA₁_supp x hx, hA₂_supp x hx, sub_self]
  have hsun := polarCauchy_cgo_sun_integral_eq_zero hL hMA1 hMA2 hMdA hMddA hMq
    hA₁_cd hA₂_cd hA₁_supp hA₂_supp hA₁_c hA₂_c hA₁_b hA₂_b hdA₁_b hdA₂_b
    hddA₁_b hddA₂_b hsmall1 hsmall2 hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m
    hcoerc1 hcoerc2 heq
  have hcurl_zero : ∀ x ∈ closedBox3 L, curl3D ΔA x = 0 :=
    curl3D_eq_zero_of_sun_integral_zero hL hΔA_c1 hΔA_supp hsun
  have hcurl_eq : ∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x := fun x hx => by
    have h0 := hcurl_zero x hx
    ext k
    have hk := congrFun h0 k
    have hsub_d : ∀ (p q : Fin 3), dirDerivR b3 p (fun y => ΔA y q) x =
        dirDerivR b3 p (fun y => A₁ y q) x - dirDerivR b3 p (fun y => A₂ y q) x := fun p q => by
      unfold dirDerivR
      have hfun : (fun y => ΔA y q) = (fun y => A₁ y q) - (fun y => A₂ y q) := rfl
      rw [hfun]
      have h1 := ((hA₁_cd q).differentiable (by norm_num) x).hasFDerivAt
      have h2 := ((hA₂_cd q).differentiable (by norm_num) x).hasFDerivAt
      rw [(h1.sub h2).fderiv]; simp
    fin_cases k <;>
      · simp only [curl3D, Pi.zero_apply, hsub_d] at hk ⊢
        linarith
  have hA_eq_out : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = A₂ x := by
    intro x hx
    have hlim : ∃ seq : ℕ → R3, Tendsto seq atTop (𝓝 x) ∧ ∀ n, seq n ∉ boxSetND e3 L := by
      by_cases hmem : x ∈ boxSetND e3 L
      · -- `x ∈ boxSetND e3 L` means `x j ∈ (-L/2, L/2]`, and `hx` means some `|x j| ≥ L/2`,
        -- hence `x j = L/2`! Shift outward by `+(1/(n+1)) e_j`!
        have hex_j : ∃ j : Fin 3, x j = L / 2 := by
          by_contra hall; push Not at hall; apply hx
          have hcoord : ∀ j : Fin 3, |x j| < L / 2 := fun j => by
            have hj := hmem j
            have hc : ⟪e3 j, x⟫ = x j := by simp [e3, EuclideanSpace.inner_single_left]
            rw [hc] at hj
            rw [abs_lt]; exact ⟨by linarith [hj.1], lt_of_le_of_ne hj.2 (hall j)⟩
          exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
        obtain ⟨j, hj⟩ := hex_j
        refine ⟨fun n => x + (1 / ((n : ℝ) + 1)) • e3 j, ?_, fun n hm => ?_⟩
        · have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e3 j) atTop (𝓝 (0 : R3)) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 j)
          simpa using tendsto_const_nhds.add h0
        · have hle := (hm j).2
          have hc : ⟪e3 j, x + (1 / ((n : ℝ) + 1)) • e3 j⟫ = L / 2 + 1 / ((n : ℝ) + 1) := by
            simp [hj, e3, EuclideanSpace.inner_single_left, inner_add_right, inner_smul_right]
          rw [hc] at hle; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      · exact ⟨fun _ => x, tendsto_const_nhds, fun _ => hmem⟩
    obtain ⟨seq, hseq_lim, hseq_out⟩ := hlim
    have hseq_eq : ∀ n, A₁ (seq n) = A₂ (seq n) := fun n => by
      rw [hA₁_supp (seq n) (hseq_out n), hA₂_supp (seq n) (hseq_out n)]
    have ht1 : Tendsto (fun n => A₁ (seq n)) atTop (𝓝 (A₁ x)) := (hA₁_c.tendsto x).comp hseq_lim
    have ht2 : Tendsto (fun n => A₁ (seq n)) atTop (𝓝 (A₂ x)) := by
      simp_rw [hseq_eq]; exact (hA₂_c.tendsto x).comp hseq_lim
    exact tendsto_nhds_unique ht1 ht2
  let Bdiff : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₂ x - A₁ x
  have hBdiff_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => Bdiff x j) := fun j =>
    (hA₂_cd j).sub (hA₁_cd j)
  have hBdiff_supp : ∀ x : R3,
      ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → Bdiff x = 0 := fun x hx => by
    dsimp only [Bdiff]; rw [hA_eq_out x hx, sub_self]
  have hBdiff_curl : ∀ x ∈ closedBox3 L, curl3D Bdiff x = 0 := fun x hx => by
    have h0 := hcurl_eq x hx
    ext k
    have hk := congrFun h0 k
    have hsub_d : ∀ (p q : Fin 3), dirDerivR b3 p (fun y => Bdiff y q) x =
        dirDerivR b3 p (fun y => A₂ y q) x - dirDerivR b3 p (fun y => A₁ y q) x := fun p q => by
      unfold dirDerivR
      have hfun : (fun y => Bdiff y q) = (fun y => A₂ y q) - (fun y => A₁ y q) := rfl
      rw [hfun]
      have h1 := ((hA₂_cd q).differentiable (by norm_num) x).hasFDerivAt
      have h2 := ((hA₁_cd q).differentiable (by norm_num) x).hasFDerivAt
      rw [(h1.sub h2).fderiv]; simp
    fin_cases k <;>
      · simp only [curl3D, Pi.zero_apply, hsub_d] at hk ⊢
        linarith
  obtain ⟨hφ_cd, hφ_bdry, hφ_eq⟩ :=
    exists_zeroBdry_gauge_of_curl_eq hL hBdiff_cd hBdiff_supp hBdiff_curl
  exact ⟨hcurl_eq, ⟨cubePoincareGauge L Bdiff, hφ_cd, hφ_bdry, fun x => by
    rw [hφ_eq x]; dsimp only [Bdiff]; abel⟩⟩

/-- **Full Sun (1993) / Nakamura–Sun–Uhlmann (1995) Nonlinear 3D Magnetic Schrödinger Uniqueness:**
Given ONLY equal realizable weak `H¹(Q_L; ℂ)` nonlinear magnetic DtN maps
`weakMagSchrodDtN (A₁, q₁) = weakMagSchrodDtN (A₂, q₂)` for compactly supported `C²` magnetic
potentials `(A₁, A₂)` (with `A₁` also satisfying Rung 3's `HasMagFourierBound`, automatically
verified for any compactly supported `C^6` potential by `hasMagFourierBound_of_contDiff_compact`!)
and continuous coercive electric potentials `(q₁, q₂)` — with **ZERO** a priori equal-curl
assumption — BOTH the full magnetic field `B = ∇ × A` AND the electric potential `q` are uniquely
determined everywhere on `closedBox3 L`, and `A₂ = A₁ + ∇φ` for a boundary-vanishing `C²` gauge! -/
theorem nonlinear_full_magSchrod_uniqueness_3D
    {L M_A1 M_A2 M_dA M_ddA M_q q_min ε_A : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA)
    (hMq : 0 ≤ M_q) (hεA : 0 ≤ ε_A)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_supp : ∀ x, x ∉ boxSetND e3 L → A₁ x = 0)
    (hA₂_supp : ∀ x, x ∉ boxSetND e3 L → A₂ x = 0)
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₂ y j)) x| ≤ M_ddA)
    (hsmall1 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A1) * (2 * L) < 1 / 2)
    (hsmall2 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A2) * (2 * L) < 1 / 2)
    (hFour : HasMagFourierBound L A₁ ε_A)
    (hdrift_small : 2 * ((Real.sqrt 2 * (2 * L) / Real.pi) * ε_A + 3 * M_A1) * (2 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : ∀ g h : H1CBox3 L,
      weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h) :
    (∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x) ∧
    (∀ x ∈ closedBox3 L, q₁ x = q₂ x) ∧
    (∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) := by
  -- Stage 1: Recover `curl3D A₁ = curl3D A₂` via polar-Cauchy CGOs + Sun's 1993 miracle identity!
  obtain ⟨hcurl_eq, hgauge⟩ := nonlinear_magField_recovery_3D hL hMA1 hMA2 hMdA hMddA hMq
    hA₁_cd hA₂_cd hA₁_supp hA₂_supp hA₁_c hA₂_c hA₁_b hA₂_b hdA₁_b hdA₂_b
    hddA₁_b hddA₂_b hsmall1 hsmall2 hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m
    hcoerc1 hcoerc2 heq
  -- Stage 2: Chain into Rung 3 (`nonlinear_nonzeroField_magSchrod_uniqueness_3D`) for `q₁ = q₂`!
  have hdiv₁ : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A₁ y j) x| ≤ 3 * M_dA :=
    fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc ∑ j : Fin 3, |dirDerivR e3 j (fun y => A₁ y j) x| ≤ ∑ _j : Fin 3, M_dA :=
            Finset.sum_le_sum fun j _ => hdA₁_b j j x hx
        _ = 3 * M_dA := by simp)
  have hA_eq_out : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = A₂ x := by
    intro x hx
    have hlim : ∃ seq : ℕ → R3, Tendsto seq atTop (𝓝 x) ∧ ∀ n, seq n ∉ boxSetND e3 L := by
      by_cases hmem : x ∈ boxSetND e3 L
      · have hex_j : ∃ j : Fin 3, x j = L / 2 := by
          by_contra hall; push Not at hall; apply hx
          have hcoord : ∀ j : Fin 3, |x j| < L / 2 := fun j => by
            have hj := hmem j
            have hc : ⟪e3 j, x⟫ = x j := by simp [e3, EuclideanSpace.inner_single_left]
            rw [hc] at hj; rw [abs_lt]; exact ⟨by linarith [hj.1], lt_of_le_of_ne hj.2 (hall j)⟩
          exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
        obtain ⟨j, hj⟩ := hex_j
        refine ⟨fun n => x + (1 / ((n : ℝ) + 1)) • e3 j, ?_, fun n hm => ?_⟩
        · have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e3 j) atTop (𝓝 (0 : R3)) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 j)
          simpa using tendsto_const_nhds.add h0
        · have hle := (hm j).2
          have hc : ⟪e3 j, x + (1 / ((n : ℝ) + 1)) • e3 j⟫ = L / 2 + 1 / ((n : ℝ) + 1) := by
            simp [hj, e3, EuclideanSpace.inner_single_left, inner_add_right, inner_smul_right]
          rw [hc] at hle; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      · exact ⟨fun _ => x, tendsto_const_nhds, fun _ => hmem⟩
    obtain ⟨seq, hseq_lim, hseq_out⟩ := hlim
    have hseq_eq : ∀ n, A₁ (seq n) = A₂ (seq n) := fun n => by
      rw [hA₁_supp (seq n) (hseq_out n), hA₂_supp (seq n) (hseq_out n)]
    have ht1 : Tendsto (fun n => A₁ (seq n)) atTop (𝓝 (A₁ x)) := (hA₁_c.tendsto x).comp hseq_lim
    have ht2 : Tendsto (fun n => A₁ (seq n)) atTop (𝓝 (A₂ x)) := by
      simp_rw [hseq_eq]; exact (hA₂_c.tendsto x).comp hseq_lim
    exact tendsto_nhds_unique ht1 ht2
  have hq_eq := (nonlinear_nonzeroField_magSchrod_uniqueness_3D hL hMA1 hMA2 hMq
    (by positivity : 0 ≤ 3 * M_dA) hεA hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_b hA₂_b hdiv₁
    hA_eq_out hcurl_eq hFour hdrift_small hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m
    hcoerc1 hcoerc2 heq).1
  exact ⟨hcurl_eq, hq_eq, hgauge⟩

/-- **Explicit Non-Vacuous Full Magnetic-Field + Electric-Potential Witness on `Q₁`:**
Asserts existence of a compactly supported, componentwise `C²` magnetic potential `A₁` (the statement
guarantees only `C²` regularity) with **NONZERO curl**
(`curl3D A₁ 0 ≠ 0`) satisfying EVERY hypothesis of `nonlinear_full_magSchrod_uniqueness_3D` on `Q₁`,
and proves BOTH:
1. **Magnetic-field separation:** `weakMagSchrodDtN (A₁, 0) ≠ weakMagSchrodDtN (0, 0)` on
   `H1CBox3 1`,
2. **Electric-potential separation at nonzero magnetic field:**
   `weakMagSchrodDtN (A₁, 0) ≠ weakMagSchrodDtN (A₁, witnessBump3D)` on `H1CBox3 1`! -/
theorem concrete_nonlinear_magField_and_pot_witness_3D :
    ∃ (A₁ : R3 → EuclideanSpace ℝ (Fin 3)) (M_A M_dA M_ddA ε_A : ℝ)
      (hMA : 0 ≤ M_A) (_hMdA : 0 ≤ M_dA) (_hMddA : 0 ≤ M_ddA) (_hεA : 0 ≤ ε_A)
      (_hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
      (_hA₁_supp : ∀ x, x ∉ boxSetND e3 1 → A₁ x = 0)
      (hA₁_c : Continuous A₁)
      (hA₁_b : ∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ M_A)
      (_hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 1, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA)
      (_hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 1,
        |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA)
      (_hsmall : 6 * (6 * Real.sqrt 2 * 1 * M_dA + M_A) * (2 * 1) < 1 / 2)
      (_hFour : HasMagFourierBound 1 A₁ ε_A)
      (_hdrift : 2 * ((Real.sqrt 2 * (2 * 1) / Real.pi) * ε_A + 3 * M_A) * (2 * 1) < 1 / 2)
      (hcoerc : M_A ^ 2 - 0 < 6 / (1 : ℝ) ^ 2),
      curl3D A₁ 0 ≠ 0 ∧
      (∃ g h : H1CBox3 1,
        weakMagSchrodDtN (by norm_num : (0 : ℝ) < 1) hMA (by norm_num : (0 : ℝ) ≤ 1)
          hA₁_c hA₁_b continuous_const (fun _ _ => by norm_num) (fun _ _ => le_rfl) hcoerc g h ≠
        weakMagSchrodDtN (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num : (0 : ℝ) ≤ 1)
          (q_min := 0) (A := fun _ => 0) continuous_const (fun _ _ => by simp)
          continuous_const (fun _ _ => by norm_num) (fun _ _ => le_rfl) (by norm_num) g h) ∧
      (∃ g h : H1CBox3 1,
        weakMagSchrodDtN (by norm_num : (0 : ℝ) < 1) hMA (by norm_num : (0 : ℝ) ≤ 1)
          hA₁_c hA₁_b continuous_const (fun _ _ => by norm_num) (fun _ _ => le_rfl) hcoerc g h ≠
        weakMagSchrodDtN (by norm_num : (0 : ℝ) < 1) hMA (by norm_num : (0 : ℝ) ≤ 1)
          hA₁_c hA₁_b witnessBump3D_contDiff.continuous
          (fun x _ => by
            unfold witnessBump3D
            have h0 : 0 ≤ witnessBump1D (x 0) := witnessBump1D.nonneg
            have h1 : 0 ≤ witnessBump1D (x 1) := witnessBump1D.nonneg
            have h2 : 0 ≤ witnessBump1D (x 2) := witnessBump1D.nonneg
            have l0 : witnessBump1D (x 0) ≤ 1 := witnessBump1D.le_one
            have l1 : witnessBump1D (x 1) ≤ 1 := witnessBump1D.le_one
            have l2 : witnessBump1D (x 2) ≤ 1 := witnessBump1D.le_one
            rw [abs_of_nonneg (by positivity)]
            exact (mul_le_mul (mul_le_mul l0 l1 h1 zero_le_one) l2 h2
        (mul_nonneg zero_le_one zero_le_one)).trans_eq
              (by norm_num))
          (fun x _ => by
            unfold witnessBump3D
            exact mul_nonneg (mul_nonneg witnessBump1D.nonneg witnessBump1D.nonneg)
              witnessBump1D.nonneg)
          hcoerc g h) := by
  obtain ⟨ε₀, hε₀_nn, hFour0⟩ := hasMagFourierBound_of_contDiff_compact (by norm_num : (0 : ℝ) < 1)
    witnessRotPot0_contDiff (fun x hx => witnessRotPot0_supp hx)
  have hcb_cpt : IsCompact (closedBox3 1) := isCompact_closedBox3 1
  obtain ⟨M0, hM0⟩ := hcb_cpt.exists_bound_of_continuousOn
    witnessRotPot0_contDiff.continuous.continuousOn
  have hd0_ex : ∀ j k : Fin 3, ∃ C : ℝ, ∀ x ∈ closedBox3 1,
      |dirDerivR e3 k (fun y => witnessRotPot0 y j) x| ≤ C := fun j k => by
    have hj : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 => witnessRotPot0 y j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp witnessRotPot0_contDiff
    have hc : Continuous (dirDerivR e3 k (fun y => witnessRotPot0 y j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e3 k)).continuous.comp (hj.continuous_fderiv (by simp))
    obtain ⟨C, hC⟩ := hcb_cpt.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩
  choose Cd0 hCd0 using hd0_ex
  have hdd0_ex : ∀ j k m : Fin 3, ∃ C : ℝ, ∀ x ∈ closedBox3 1,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => witnessRotPot0 y j)) x| ≤ C := fun j k m => by
    have hj : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 => witnessRotPot0 y j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp witnessRotPot0_contDiff
    have hjk : ContDiff ℝ (⊤ : ℕ∞) (dirDerivR e3 k (fun y => witnessRotPot0 y j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e3 k)).contDiff.comp
        (hj.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hc : Continuous (dirDerivR e3 m (dirDerivR e3 k (fun y => witnessRotPot0 y j))) :=
      (ContinuousLinearMap.apply ℝ ℝ (e3 m)).continuous.comp (hjk.continuous_fderiv (by simp))
    obtain ⟨C, hC⟩ := hcb_cpt.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩
  choose Cdd0 hCdd0 using hdd0_ex
  set M_norm0 : ℝ := max M0 1
  set M_d0 : ℝ := max (Finset.univ.sup' (by simp) fun p : Fin 3 × Fin 3 => Cd0 p.1 p.2) 1
  set M_dd0 : ℝ := max (Finset.univ.sup' (by simp) fun p : Fin 3 × Fin 3 × Fin 3 =>
    Cdd0 p.1 p.2.1 p.2.2) 1
  have hMn0_pos : 0 < M_norm0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMd0_pos : 0 < M_d0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMdd0_pos : 0 < M_dd0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K1 : ℝ := 12 * (6 * Real.sqrt 2 * M_d0 + M_norm0)
  set K2 : ℝ := 4 * ((2 * Real.sqrt 2 / Real.pi) * (ε₀ + 1) + 3 * M_norm0)
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  have hK2_pos : 0 < K2 := by dsimp only [K2]; positivity
  set c : ℝ := min (1 / (M_norm0 + 1)) (min (1 / (4 * K1)) (1 / (4 * K2)))
  have hc_pos : 0 < c := by
    dsimp only [c]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let A₁ : R3 → EuclideanSpace ℝ (Fin 3) := fun x => c • witnessRotPot0 x
  set M_A : ℝ := c * M_norm0
  set M_dA : ℝ := c * M_d0
  set M_ddA : ℝ := c * M_dd0
  set ε_A : ℝ := |c| * ε₀
  have hMA : 0 ≤ M_A := by dsimp only [M_A]; positivity
  have hMdA : 0 ≤ M_dA := by dsimp only [M_dA]; positivity
  have hMddA : 0 ≤ M_ddA := by dsimp only [M_ddA]; positivity
  have hεA : 0 ≤ ε_A := by dsimp only [ε_A]; positivity
  have hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j) := fun j =>
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
      witnessRotPot0_contDiff)).of_le (by simp)
  have hA₁_supp : ∀ x, x ∉ boxSetND e3 1 → A₁ x = 0 := fun x hx => by
    have hout : ¬(|x 0| < 1 / 2 ∧ |x 1| < 1 / 2 ∧ |x 2| < 1 / 2) := by
      intro ⟨h0, h1, h2⟩; apply hx; intro j
      have hc : ⟪e3 j, x⟫ = x j := by simp [e3, EuclideanSpace.inner_single_left]
      rw [hc]
      match j with
      | 0 => exact ⟨by linarith [(abs_lt.mp h0).1], (abs_lt.mp h0).2.le⟩
      | 1 => exact ⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2.le⟩
      | 2 => exact ⟨by linarith [(abs_lt.mp h2).1], (abs_lt.mp h2).2.le⟩
    simp [A₁, witnessRotPot0_supp hout]
  have hA₁_c : Continuous A₁ := witnessRotPot0_contDiff.continuous.const_smul c
  have hA₁_b : ∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ M_A := fun x hx => by
    dsimp only [A₁, M_A]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left ((hM0 x hx).trans (le_max_left _ _)) hc_pos.le
  have hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 1, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA :=
    fun j k x hx => by
      have hsm : dirDerivR e3 k (fun y => A₁ y j) x =
          c * dirDerivR e3 k (fun y => witnessRotPot0 y j) x := by
        unfold dirDerivR
        have hfun : (fun y : R3 => A₁ y j) = fun y => c * witnessRotPot0 y j := funext fun _ => rfl
        rw [hfun]
        have hd : HasFDerivAt (fun y : R3 => witnessRotPot0 y j)
            (fderiv ℝ (fun y : R3 => witnessRotPot0 y j) x) x :=
          (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
            witnessRotPot0_contDiff).differentiable (by simp) x).hasFDerivAt
        rw [(hd.const_mul c).fderiv]; simp
      rw [hsm, abs_mul, abs_of_pos hc_pos]
      have hsup : Cd0 j k ≤ M_d0 := (Finset.le_sup' (f := fun p : Fin 3 × Fin 3 => Cd0 p.1 p.2)
        (Finset.mem_univ (j, k))).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left ((hCd0 j k x hx).trans hsup) hc_pos.le
  have hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 1,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA := fun j k m x hx => by
    have hsm : dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x =
        c * dirDerivR e3 m (dirDerivR e3 k (fun y => witnessRotPot0 y j)) x := by
      have h1 : dirDerivR e3 k (fun y => A₁ y j) =
          fun y => c * dirDerivR e3 k (fun z => witnessRotPot0 z j) y := funext fun y => by
        unfold dirDerivR
        have hfun : (fun z : R3 => A₁ z j) = fun z => c * witnessRotPot0 z j := funext fun _ => rfl
        rw [hfun]
        have hd : HasFDerivAt (fun z : R3 => witnessRotPot0 z j)
            (fderiv ℝ (fun z : R3 => witnessRotPot0 z j) y) y :=
          (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
            witnessRotPot0_contDiff).differentiable (by simp) y).hasFDerivAt
        rw [(hd.const_mul c).fderiv]; simp
      rw [h1]
      have hj : ContDiff ℝ (⊤ : ℕ∞) (fun z : R3 => witnessRotPot0 z j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp witnessRotPot0_contDiff
      have hjk : ContDiff ℝ (⊤ : ℕ∞) (dirDerivR e3 k (fun z => witnessRotPot0 z j)) :=
        (ContinuousLinearMap.apply ℝ ℝ (e3 k)).contDiff.comp
          (hj.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
      have hd := (hjk.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ (fun y => c * dirDerivR e3 k (fun z => witnessRotPot0 z j) y) x (e3 m) =
        c * fderiv ℝ (dirDerivR e3 k (fun z => witnessRotPot0 z j)) x (e3 m)
      rw [(hd.const_mul c).fderiv]; simp
    rw [hsm, abs_mul, abs_of_pos hc_pos]
    have hsup : Cdd0 j k m ≤ M_dd0 :=
      (Finset.le_sup' (f := fun p : Fin 3 × Fin 3 × Fin 3 => Cdd0 p.1 p.2.1 p.2.2)
        (Finset.mem_univ (j, k, m))).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left ((hCdd0 j k m x hx).trans hsup) hc_pos.le
  have hsmall : 6 * (6 * Real.sqrt 2 * 1 * M_dA + M_A) * (2 * 1) < 1 / 2 := by
    have hc1 : c ≤ 1 / (4 * K1) := (min_le_right _ _).trans (min_le_left _ _)
    have heq : 6 * (6 * Real.sqrt 2 * 1 * M_dA + M_A) * (2 * 1) = c * K1 := by
      dsimp only [M_dA, M_A, K1]; ring
    rw [heq]
    calc c * K1 ≤ (1 / (4 * K1)) * K1 := mul_le_mul_of_nonneg_right hc1 hK1_pos.le
      _ = 1 / 4 := by field_simp [hK1_pos.ne']
      _ < 1 / 2 := by norm_num
  have hFour : HasMagFourierBound 1 A₁ ε_A := hasMagFourierBound_smul c hFour0
  have hdrift : 2 * ((Real.sqrt 2 * (2 * 1) / Real.pi) * ε_A + 3 * M_A) * (2 * 1) < 1 / 2 := by
    have hc2 : c ≤ 1 / (4 * K2) := (min_le_right _ _).trans (min_le_right _ _)
    have hle : 2 * ((Real.sqrt 2 * (2 * 1) / Real.pi) * ε_A + 3 * M_A) * (2 * 1) ≤ c * K2 := by
      dsimp only [ε_A, M_A, K2]
      rw [abs_of_pos hc_pos]
      have hcoeff : 0 ≤ Real.sqrt 2 * (2 * 1) / Real.pi := by positivity
      have h1 : (Real.sqrt 2 * (2 * 1) / Real.pi) * (c * ε₀) ≤
          c * ((2 * Real.sqrt 2 / Real.pi) * (ε₀ + 1)) := by
        have : (Real.sqrt 2 * (2 * 1) / Real.pi) * (c * ε₀) =
            c * ((2 * Real.sqrt 2 / Real.pi) * ε₀) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hc_pos.le
      linarith
    calc _ ≤ c * K2 := hle
      _ ≤ (1 / (4 * K2)) * K2 := mul_le_mul_of_nonneg_right hc2 hK2_pos.le
      _ = 1 / 4 := by field_simp [hK2_pos.ne']
      _ < 1 / 2 := by norm_num
  have hMA_le1 : M_A ≤ 1 := by
    dsimp only [M_A]
    have hc0 : c ≤ 1 / (M_norm0 + 1) := min_le_left _ _
    calc c * M_norm0 ≤ (1 / (M_norm0 + 1)) * M_norm0 := mul_le_mul_of_nonneg_right hc0 hMn0_pos.le
      _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  have hcoerc : M_A ^ 2 - 0 < 6 / (1 : ℝ) ^ 2 := by nlinarith [hMA, hMA_le1]
  have hcurl_ne : curl3D A₁ 0 ≠ 0 := by
    intro h0
    have h2 := congrFun h0 2
    have hsmul : curl3D A₁ 0 2 = c * curl3D witnessRotPot0 0 2 := by
      unfold curl3D dirDerivR
      have hdd : ∀ (p q : Fin 3), fderiv ℝ (fun y : R3 => A₁ y q) 0 (b3 p) =
          c * fderiv ℝ (fun y : R3 => witnessRotPot0 y q) 0 (b3 p) := fun p q => by
        have hfun : (fun y : R3 => A₁ y q) = fun y => c * witnessRotPot0 y q := funext fun _ => rfl
        rw [hfun]
        have hd : HasFDerivAt (fun y : R3 => witnessRotPot0 y q)
            (fderiv ℝ (fun y : R3 => witnessRotPot0 y q) 0) 0 :=
          (((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp
            witnessRotPot0_contDiff).differentiable (by simp) 0).hasFDerivAt
        rw [(hd.const_mul c).fderiv]; simp
      rw [hdd 0 1, hdd 1 0]; ring
    rw [hsmul, witnessRotPot0_curl_zero] at h2
    simp only [Pi.zero_apply] at h2; linarith
  have h0_mem : (0 : R3) ∈ closedBox3 1 :=
    boxSetND_subset_closedBox3 1 (fun j => by simp; norm_num)
  refine ⟨A₁, M_A, M_dA, M_ddA, ε_A, hMA, hMdA, hMddA, hεA, hA₁_cd, hA₁_supp, hA₁_c, hA₁_b,
    hdA₁_b, hddA₁_b, hsmall, hFour, hdrift, hcoerc, hcurl_ne, ?_, ?_⟩
  · -- 1. Magnetic-field separation: `weakMagSchrodDtN (A₁, 0) ≠ weakMagSchrodDtN (0, 0)`!
    by_contra hall; push Not at hall
    have hcurl_eq := (nonlinear_magField_recovery_3D (by norm_num : (0 : ℝ) < 1)
      hMA le_rfl hMdA hMddA (by norm_num : (0 : ℝ) ≤ 1)
      hA₁_cd (fun _ => contDiff_const) hA₁_supp (fun _ _ => rfl) hA₁_c continuous_const
      hA₁_b (fun _ _ => by simp) hdA₁_b
      (fun _ _ _ _ => by unfold dirDerivR; rw [fderiv_const_apply]; simp [hMdA])
      hddA₁_b
      (fun _ k m x _ => by
        have h1 : dirDerivR e3 k (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := funext fun _ => by
          unfold dirDerivR; rw [fderiv_const_apply]; rfl
        change |dirDerivR e3 m (dirDerivR e3 k (fun _ : R3 => (0 : ℝ))) x| ≤ M_ddA
        rw [h1]; unfold dirDerivR; rw [fderiv_const_apply]; simp [hMddA])
      hsmall (by
        have h1 : 6 * (6 * Real.sqrt 2 * 1 * M_dA + 0) * (2 * 1) ≤
            6 * (6 * Real.sqrt 2 * 1 * M_dA + M_A) * (2 * 1) := by linarith
        linarith)
      continuous_const continuous_const (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) hcoerc (by norm_num) hall).1 0 h0_mem
    have hcurl0 : curl3D (fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3))) 0 = 0 := by
      ext k; fin_cases k <;> simp [curl3D, dirDerivR, fderiv_const_apply]
    exact hcurl_ne (hcurl_eq.trans hcurl0)
  · -- 2. Electric-potential separation at nonzero magnetic field:
    -- `weakMagSchrodDtN (A₁, 0) ≠ weakMagSchrodDtN (A₁, witnessBump3D)`!
    by_contra hall; push Not at hall
    have hq_eq := (nonlinear_full_magSchrod_uniqueness_3D (by norm_num : (0 : ℝ) < 1)
      hMA hMA hMdA hMddA (by norm_num : (0 : ℝ) ≤ 1) hεA
      hA₁_cd hA₁_cd hA₁_supp hA₁_supp hA₁_c hA₁_c hA₁_b hA₁_b hdA₁_b hdA₁_b
      hddA₁_b hddA₁_b hsmall hsmall hFour hdrift
      continuous_const witnessBump3D_contDiff.continuous
      (fun _ _ => by norm_num)
      (fun x _ => by
        unfold witnessBump3D
        have h0 : 0 ≤ witnessBump1D (x 0) := witnessBump1D.nonneg
        have h1 : 0 ≤ witnessBump1D (x 1) := witnessBump1D.nonneg
        have h2 : 0 ≤ witnessBump1D (x 2) := witnessBump1D.nonneg
        have l0 : witnessBump1D (x 0) ≤ 1 := witnessBump1D.le_one
        have l1 : witnessBump1D (x 1) ≤ 1 := witnessBump1D.le_one
        have l2 : witnessBump1D (x 2) ≤ 1 := witnessBump1D.le_one
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_mul (mul_le_mul l0 l1 h1 zero_le_one) l2 h2
        (mul_nonneg zero_le_one zero_le_one)).trans_eq
          (by norm_num))
      (fun _ _ => le_rfl)
      (fun x _ => by
        unfold witnessBump3D
        exact mul_nonneg (mul_nonneg witnessBump1D.nonneg witnessBump1D.nonneg)
          witnessBump1D.nonneg)
      hcoerc hcoerc hall).2.1 0 h0_mem
    have hb0 : witnessBump1D 0 = 1 := witnessBump1D.one_of_mem_closedBall (by simp [witnessBump1D])
    have hw0 : witnessBump3D 0 = 1 := by
      unfold witnessBump3D; simp only [PiLp.zero_apply, hb0]; norm_num
    linarith

end FullNonlinearMagneticRecovery

end MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D
