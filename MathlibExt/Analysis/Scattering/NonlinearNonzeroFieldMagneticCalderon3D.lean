/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D

/-!
# Nonlinear 3D Magnetic Schrödinger Calderón Uniqueness and Log Stability at Nonzero Magnetic Field

This module extends `NonlinearMagneticSchrodingerCalderon3D` (Track D Rung 2) beyond curl-free
magnetic fields (`curl A = 0`) to genuinely **NONZERO magnetic fields** `B = curl A₁ = curl A₂ ≠ 0`
in 3D, formalizing the Sun (1993) / Nakamura–Sun–Uhlmann (1995) complex geometrical optics
transport-phase method directly in the realizable weak `H¹(Q_L; ℂ)` Sobolev energy space with ZERO
`sorry`, ZERO custom axioms, and ZERO unproved assumptions:

1. **Periodic Shifted-Fourier Transport Phase & Gradient-Resolvent (`faddeevGradOpG`,
   `magTransportPhaseM`, `norm_magTransportCoeff_add_le`):**
   Solves the complex magnetic transport equation `i ζ · ∇ψ_M = σ (ζ · A_M)` pointwise on `ℝ³`
   via finite shifted-Fourier sums with explicit denominator lower bound `‖D_n‖ ≥ π |β| / L_tor`,
   proving exact algebraic `O(‖ξ‖ / s)` cancellation of the paired phase sum `ψ_{1,M} + ψ_{2,M}`
   (independent of `M`!).
2. **Exact Magnetic CGO Contraction on `L2Torus3` (`magSchrodOpC_cgo_exp_phase`,
   `exists_magFaddeev_fixedPoint`, `magFaddeevQuasi3D_uniform_H1_and_residual`):**
   Constructs smooth `C^∞` magnetic CGO quasimodes `v_{M,S} = e^{iζ·x} e^{ψ_M} (1 + r_{M,S})`
   with uniform `H¹(Q_L; ℂ)` bounds, `O(1 / s)` `L²` remainder, and vanishing `L²(Q_L)` PDE
   residual as `S, M → ∞`.
3. **Nonlinear Nonzero-Field Uniqueness & Unconditional `O((log(1/δ))^{-2/7})` Log Stability
   (`nonlinear_nonzeroField_magSchrod_fourier_bound_3D`,
   `nonlinear_nonzeroField_magSchrod_uniqueness_3D`,
   `nonlinear_nonzeroField_magSchrod_log_stability_3D`):**
   From equal (or `δ`-close) realizable nonlinear weak `H¹` magnetic DtN maps `Λ_{A₁,q₁}` and
   `Λ_{A₂,q₂}` with `curl A₁ = curl A₂` (possibly nonzero!), recovers `q₁ = q₂` identically on
   `closedBox3 L` and proves unconditional explicit `O((log(1/δ))^{-2/7})` `H⁻¹(Q_L)` stability
   with ZERO smallness restriction on `q₁, q₂`.
4. **General `C^∞` Compactly Supported Shifted-Fourier Regularity & Genuinely Nonzero-Field
   Non-Vacuity Witness (`hasMagFourierBound_of_contDiff_compact`,
   `concrete_nonzeroField_nonlinear_magSchrod_witness_3D`):**
   Proves EVERY `C^∞` compactly supported `A` in `Q_L` satisfies `HasMagFourierBound L A ε_A`, and
   exhibits an explicit `C^∞` magnetic potential `A₁` on `Q₁` with `curl3D A₁ 0 ≠ 0` satisfying
   ALL hypotheses and separating the nonlinear weak `H¹` magnetic DtN maps of `(A₁, 0)` and
   `(A₁, witnessBump3D)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D

private lemma nnz_cont_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))


open MeasureTheory Set Filter Real Matrix Laplacian
open scoped Topology BigOperators RealInnerProductSpace ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann (e3)
open MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D

private lemma dirDeriv2_eq_dirDeriv_dirDeriv (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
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
  rw [h1]
  unfold dirDeriv2
  rw [iteratedFDeriv_two_apply]
  simp

private lemma nnz_tendsto_finset_sum {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma nnz_norm_5sum_sq (a b₁ c₀ c₁ c₂ : ℂ) :
    ‖a + b₁ - (c₀ + c₁ + c₂)‖ ^ 2 ≤
      5 * (‖a‖ ^ 2 + ‖b₁‖ ^ 2 + ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) := by
  have ht : ‖a + b₁ - (c₀ + c₁ + c₂)‖ ≤ ‖a‖ + ‖b₁‖ + ‖c₀‖ + ‖c₁‖ + ‖c₂‖ := by
    have h1 := norm_sub_le (a + b₁) (c₀ + c₁ + c₂)
    have h2 := norm_add_le a b₁
    have h3 := norm_add_le (c₀ + c₁) c₂
    have h4 := norm_add_le c₀ c₁
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖a‖ - ‖b₁‖), sq_nonneg (‖a‖ - ‖c₀‖), sq_nonneg (‖a‖ - ‖c₁‖),
    sq_nonneg (‖a‖ - ‖c₂‖), sq_nonneg (‖b₁‖ - ‖c₀‖), sq_nonneg (‖b₁‖ - ‖c₁‖),
    sq_nonneg (‖b₁‖ - ‖c₂‖), sq_nonneg (‖c₀‖ - ‖c₁‖), sq_nonneg (‖c₀‖ - ‖c₂‖),
    sq_nonneg (‖c₁‖ - ‖c₂‖)]

private lemma nnz_norm_one_add_sq (z : ℂ) : ‖(1 : ℂ) + z‖ ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by
  have ht := norm_add_le (1 : ℂ) z
  rw [norm_one] at ht
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (1 - ‖z‖)]

private lemma nnz_aless_combine {δ M_q G₁ G₂ E₁ E₂ W C₁ B₁ B₂ val : ℝ}
    (hδ : 0 ≤ δ) (hMq : 0 ≤ M_q) (hG₂ : 0 ≤ G₂)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hW : 0 ≤ W) (hC₁ : 0 < C₁)
    (hg : G₁ ≤ W) (hh : G₂ ≤ W) (he1 : E₁ ≤ C₁ * B₁) (he2 : E₂ ≤ C₁ * B₂)
    (hal : val ≤ 2 * δ * G₁ * G₂ + 2 * M_q * (E₁ * G₂ + G₁ * E₂ + E₁ * E₂)) :
    val ≤ 2 * δ * W ^ 2 + 2 * M_q * (C₁ * W * (B₁ + B₂) + C₁ ^ 2 * (B₁ * B₂)) := by
  have hB₁ : 0 ≤ B₁ := nonneg_of_mul_nonneg_right (hE₁.trans he1) hC₁
  have hB₂ : 0 ≤ B₂ := nonneg_of_mul_nonneg_right (hE₂.trans he2) hC₁
  have hGH : G₁ * G₂ ≤ W ^ 2 := by rw [sq]; exact mul_le_mul hg hh hG₂ hW
  have h1 : E₁ * G₂ ≤ C₁ * B₁ * W := mul_le_mul he1 hh hG₂ (mul_nonneg hC₁.le hB₁)
  have h2 : G₁ * E₂ ≤ W * (C₁ * B₂) := mul_le_mul hg he2 hE₂ hW
  have h3 : E₁ * E₂ ≤ (C₁ * B₁) * (C₁ * B₂) := mul_le_mul he1 he2 hE₂ (mul_nonneg hC₁.le hB₁)
  have hcomb : E₁ * G₂ + G₁ * E₂ + E₁ * E₂ ≤ C₁ * W * (B₁ + B₂) + C₁ ^ 2 * (B₁ * B₂) := by
    linarith
  have hterm1 : 2 * δ * G₁ * G₂ ≤ 2 * δ * W ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGH (by positivity)
  have hterm2 := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 * M_q)
  linarith

/-! ### Section 1.1: Gradient Faddeev Resolvent `∇_j G_{ζ,b}` on `L2Torus3` -/

/-- Pointwise symbol bound for the `j`-th directional gradient of the Faddeev resolvent:
`‖i * k_{n,j} * (faddeevEigG ζ b L_tor n)⁻¹‖ ≤ L_tor + 1 / (2 c)`. -/
lemma norm_faddeevGradEig_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {c L_tor : ℝ} (hcdot : cdot ζ ζ = 0) (h : FaddeevAdmissible ζ b c) (hL : 0 < L_tor)
    (j : Fin 3) (n : Fin 3 → ℤ) :
    ‖Complex.I * (shiftedFreq L_tor n j : ℂ) * (faddeevEigG ζ b L_tor n)⁻¹‖ ≤
      L_tor + 1 / (2 * c) := by
  have hc := h.pos
  have hrat := faddeevEigG_freq_ratio_le hcdot h hL n
  have hcoord : |shiftedFreq L_tor n j| ≤ Real.sqrt (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (fun k _ => sq_nonneg (shiftedFreq L_tor n k)) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv,
    ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right hcoord (norm_nonneg _)).trans hrat

/-- **Frame-general gradient Faddeev resolvent `∂_{b_j} G_{ζ,b}`** on `L2Torus3`, diagonal in the
shifted torus Fourier basis with symbol
`i * shiftedFreq L_tor n j * (faddeevEigG ζ b L_tor n)⁻¹`. -/
noncomputable def faddeevGradOpG (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {c : ℝ} (hcdot : cdot ζ ζ = 0) (h : FaddeevAdmissible ζ b c) {L_tor : ℝ} (hL : 0 < L_tor) :
    L2Torus3 →L[ℂ] L2Torus3 :=
  ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ).comp
    ((l2Z3DiagCLM
        (fun n => Complex.I * (shiftedFreq L_tor n j : ℂ) * (faddeevEigG ζ b L_tor n)⁻¹)
        (by have := h.pos; positivity)
        (norm_faddeevGradEig_le hcdot h hL j)).comp
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- **Operator norm bound:** `‖∂_{b_j} G_{ζ,b}‖ ≤ L_tor + 1 / (2 c)` on `L2Torus3`. -/
theorem norm_faddeevGradOpG_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} (j : Fin 3)
    {c : ℝ} (hcdot : cdot ζ ζ = 0) (h : FaddeevAdmissible ζ b c) {L_tor : ℝ} (hL : 0 < L_tor) :
    ‖faddeevGradOpG ζ b j hcdot h hL‖ ≤ L_tor + 1 / (2 * c) := by
  have hc := h.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  unfold faddeevGradOpG
  let D := l2Z3DiagCLM
    (fun n => Complex.I * (shiftedFreq L_tor n j : ℂ) * (faddeevEigG ζ b L_tor n)⁻¹)
    (C := L_tor + 1 / (2 * c)) (by positivity) (norm_faddeevGradEig_le hcdot h hL j)
  change ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm
      (D ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc ‖D ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f)‖
      ≤ (L_tor + 1 / (2 * c)) * ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f‖ :=
        (D.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_l2Z3DiagCLM_le _ _ _) (norm_nonneg _))
    _ = (L_tor + 1 / (2 * c)) * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Fourier-coefficient diagonalization of `faddeevGradOpG`. -/
theorem faddeevGradOpG_repr {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} (j : Fin 3)
    {c : ℝ} (hcdot : cdot ζ ζ = 0) (h : FaddeevAdmissible ζ b c) {L_tor : ℝ} (hL : 0 < L_tor)
    (f : L2Torus3) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (faddeevGradOpG ζ b j hcdot h hL f) n =
      Complex.I * (shiftedFreq L_tor n j : ℂ) * (faddeevEigG ζ b L_tor n)⁻¹ *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n := by
  unfold faddeevGradOpG
  have hc := h.pos
  let D := l2Z3DiagCLM
    (fun n => Complex.I * (shiftedFreq L_tor n j : ℂ) * (faddeevEigG ζ b L_tor n)⁻¹)
    (C := L_tor + 1 / (2 * c)) (by positivity) (norm_faddeevGradEig_le hcdot h hL j)
  change (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm
        (D ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply, l2Z3DiagCLM_apply]

/-! ### Section 1.2: Torus `∂̄`-Transport Symbol & Finite-Sum Phase `ψ_M` -/

/-- Shifted-Fourier symbol of `i ζ · ∇`:
`transportDenom ζ b L_tor n = ∑_j evalR ζ (b j) * k_{n,j}`. -/
noncomputable def transportDenom (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L_tor : ℝ) (n : Fin 3 → ℤ) : ℂ :=
  ∑ j : Fin 3, evalR ζ (b j) * (shiftedFreq L_tor n j : ℂ)

/-- **Uniform lower bound on the `∂̄`-transport denominator:**
whenever `Im ζ = β • b 2` (`L_tor > 0`), for EVERY `n : Fin 3 → ℤ`,
`π * |β| / L_tor ≤ ‖transportDenom ζ b L_tor n‖` (since `|n 2 + 1/2| ≥ 1/2`!). -/
theorem norm_transportDenom_ge {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {β L_tor : ℝ} (hL : 0 < L_tor) (him : ζ.im = β • b 2) (n : Fin 3 → ℤ) :
    Real.pi * |β| / L_tor ≤ ‖transportDenom ζ b L_tor n‖ := by
  have him_eval : ∀ j : Fin 3, (evalR ζ (b j)).im = if j = 2 then β else 0 := fun j => by
    unfold evalR
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, him, inner_smul_left,
      RCLike.conj_to_real]
    split_ifs with hj
    · subst hj; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 2]; ring
    · rw [b.orthonormal.2 (Ne.symm hj)]; ring
  have him_denom : (transportDenom ζ b L_tor n).im = β * shiftedFreq L_tor n 2 := by
    unfold transportDenom
    rw [Complex.im_sum, Fin.sum_univ_three]
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, him_eval]
    norm_num
  have hhalf : (1 / 2 : ℝ) ≤ |(n 2 : ℝ) + 1 / 2| := by
    rcases le_or_gt (0 : ℤ) (n 2) with h0 | hneg
    · have h0r : (0 : ℝ) ≤ (n 2 : ℝ) := by exact_mod_cast h0
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h1 : (n 2 : ℤ) ≤ -1 := by omega
      have h1r : (n 2 : ℝ) ≤ -1 := by exact_mod_cast h1
      rw [abs_of_neg (by linarith)]; linarith
  have hk2_ge : Real.pi / L_tor ≤ |shiftedFreq L_tor n 2| := by
    unfold shiftedFreq
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hL]
    simp only [↓reduceIte]
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * Real.pi / L_tor)
    have hhalf_eq : 2 * Real.pi / L_tor * (1 / 2) = Real.pi / L_tor := by ring
    linarith
  have hge : Real.pi * |β| / L_tor ≤ |(transportDenom ζ b L_tor n).im| := by
    rw [him_denom, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hk2_ge (abs_nonneg β)
    linarith [show |β| * (Real.pi / L_tor) = Real.pi * |β| / L_tor by ring]
  exact hge.trans (Complex.abs_im_le_norm _)

/-- Upper bound `‖evalR ζ (b j)‖ ≤ √2 * |β|` for null-shell `ζ` (`ζ · ζ = 0`, `Im ζ = β • b 2`). -/
lemma norm_evalR_le_sqrt_two_abs_beta {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {β : ℝ} (hcdot : cdot ζ ζ = 0) (him : ζ.im = β • b 2) (j : Fin 3) :
    ‖evalR ζ (b j)‖ ≤ Real.sqrt 2 * |β| := by
  have hre_norm : ‖ζ.re‖ = |β| := norm_re_eq_abs_beta_of_cdot_zero hcdot him
  have him_norm : ‖ζ.im‖ = |β| := by
    rw [him, norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
  have hsq : ‖evalR ζ (b j)‖ ^ 2 ≤ (Real.sqrt 2 * |β|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num),
      sq_abs]
    have h1 : |⟪ζ.re, b j⟫| ≤ |β| := by
      have := abs_real_inner_le_norm ζ.re (b j)
      rw [hre_norm, b.orthonormal.1 j, mul_one] at this; exact this
    have h2 : |⟪ζ.im, b j⟫| ≤ |β| := by
      have := abs_real_inner_le_norm ζ.im (b j)
      rw [him_norm, b.orthonormal.1 j, mul_one] at this; exact this
    have hsq1 : ⟪ζ.re, b j⟫ ^ 2 ≤ β ^ 2 := by nlinarith [abs_le.mp h1, sq_abs β]
    have hsq2 : ⟪ζ.im, b j⟫ ^ 2 ≤ β ^ 2 := by nlinarith [abs_le.mp h2, sq_abs β]
    simp only [evalR, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero,
      Complex.add_im, Complex.mul_im, one_mul, zero_add]
    linarith
  nlinarith [norm_nonneg (evalR ζ (b j)), mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg β)]

/-- Finite-sum `b`-basis shifted-Fourier truncation of a vector potential given component
coefficients `aHat : Fin 3 → (Fin 3 → ℤ) → ℂ` (`aHat j n` = shifted-Fourier coefficient of
`⟪b j, A x⟫`). -/
noncomputable def magPotTruncM (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ) (M : Finset (Fin 3 → ℤ)) (j : Fin 3) (x : R3) : ℂ :=
  ∑ n ∈ M, aHat j n * shiftedMode b L_tor n x

/-- Finite-sum torus `∂̄`-transport phase `ψ_M` with sign `σ ∈ {+1, -1}` (solving
`i ζ · ∇ψ_M = σ (ζ · A_M)` pointwise everywhere on `ℝ³`!). -/
noncomputable def magTransportCoeff (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L_tor : ℝ) (σ : ℝ) (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  -((σ : ℂ) * (∑ j : Fin 3, evalR ζ (b j) * aHat j n)) / transportDenom ζ b L_tor n

noncomputable def magTransportPhaseM (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L_tor : ℝ) (σ : ℝ) (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ) (M : Finset (Fin 3 → ℤ))
    (x : R3) : ℂ :=
  ∑ n ∈ M, magTransportCoeff ζ b L_tor σ aHat n * shiftedMode b L_tor n x

lemma contDiff_magTransportPhaseM (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L_tor : ℝ) (σ : ℝ) (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ) (M : Finset (Fin 3 → ℤ)) :
    ContDiff ℝ (⊤ : ℕ∞) (magTransportPhaseM ζ b L_tor σ aHat M) :=
  ContDiff.sum fun n _ => contDiff_const.mul (contDiff_shiftedMode b L_tor n)

lemma dirDeriv_magTransportPhaseM (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L_tor : ℝ) (σ : ℝ) (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ) (M : Finset (Fin 3 → ℤ))
    (j : Fin 3) (x : R3) :
    dirDeriv b j (magTransportPhaseM ζ b L_tor σ aHat M) x =
      ∑ n ∈ M, (Complex.I * (shiftedFreq L_tor n j : ℂ) * magTransportCoeff ζ b L_tor σ aHat n) *
        shiftedMode b L_tor n x := by
  unfold magTransportPhaseM dirDeriv
  have hfd : HasFDerivAt
      (fun y => ∑ n ∈ M, magTransportCoeff ζ b L_tor σ aHat n * shiftedMode b L_tor n y)
      (∑ n ∈ M, magTransportCoeff ζ b L_tor σ aHat n •
        fderiv ℝ (shiftedMode b L_tor n) x) x := by
    have h := HasFDerivAt.fun_sum (u := M)
      (A := fun n y => magTransportCoeff ζ b L_tor σ aHat n * shiftedMode b L_tor n y)
      (A' := fun n => magTransportCoeff ζ b L_tor σ aHat n • fderiv ℝ (shiftedMode b L_tor n) x)
      (x := x) fun n _ =>
        ((contDiff_shiftedMode b L_tor n).differentiable (by simp) x).hasFDerivAt.const_smul
          (magTransportCoeff ζ b L_tor σ aHat n)
    simpa [smul_eq_mul] using h
  rw [hfd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_apply, smul_eq_mul]
  have hd : fderiv ℝ (shiftedMode b L_tor n) x (b j) =
      Complex.I * (shiftedFreq L_tor n j : ℂ) * shiftedMode b L_tor n x :=
    dirDeriv_shiftedMode b L_tor n j x
  rw [hd]; ring

lemma dirDeriv2_magTransportPhaseM (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L_tor : ℝ) (σ : ℝ) (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ) (M : Finset (Fin 3 → ℤ))
    (j : Fin 3) (x : R3) :
    dirDeriv b j (dirDeriv b j (magTransportPhaseM ζ b L_tor σ aHat M)) x =
      ∑ n ∈ M, (-((shiftedFreq L_tor n j : ℂ) ^ 2) * magTransportCoeff ζ b L_tor σ aHat n) *
        shiftedMode b L_tor n x := by
  have hfun : dirDeriv b j (magTransportPhaseM ζ b L_tor σ aHat M) =
      fun y => ∑ n ∈ M, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
        magTransportCoeff ζ b L_tor σ aHat n) * shiftedMode b L_tor n y :=
    funext fun y => dirDeriv_magTransportPhaseM ζ b L_tor σ aHat M j y
  rw [hfun]
  unfold dirDeriv
  have hfd : HasFDerivAt
      (fun y => ∑ n ∈ M, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
        magTransportCoeff ζ b L_tor σ aHat n) * shiftedMode b L_tor n y)
      (∑ n ∈ M, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
        magTransportCoeff ζ b L_tor σ aHat n) • fderiv ℝ (shiftedMode b L_tor n) x) x := by
    have h := HasFDerivAt.fun_sum (u := M)
      (A := fun n y => (Complex.I * (shiftedFreq L_tor n j : ℂ) *
        magTransportCoeff ζ b L_tor σ aHat n) * shiftedMode b L_tor n y)
      (A' := fun n => (Complex.I * (shiftedFreq L_tor n j : ℂ) *
        magTransportCoeff ζ b L_tor σ aHat n) • fderiv ℝ (shiftedMode b L_tor n) x)
      (x := x) fun n _ =>
        ((contDiff_shiftedMode b L_tor n).differentiable (by simp) x).hasFDerivAt.const_smul
          (Complex.I * (shiftedFreq L_tor n j : ℂ) * magTransportCoeff ζ b L_tor σ aHat n)
    simpa [smul_eq_mul] using h
  rw [hfd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_apply, smul_eq_mul]
  have hd : fderiv ℝ (shiftedMode b L_tor n) x (b j) =
      Complex.I * (shiftedFreq L_tor n j : ℂ) * shiftedMode b L_tor n x :=
    dirDeriv_shiftedMode b L_tor n j x
  rw [hd]
  have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (shiftedFreq L_tor n j : ℂ) ^ 2 *
    magTransportCoeff ζ b L_tor σ aHat n * shiftedMode b L_tor n x * hi2

/-- **Exact Pointwise Torus `∂̄`-Transport Identity:**
for EVERY `ζ` with `Im ζ = β • b 2` (`β ≠ 0`, `L_tor > 0`) and EVERY finite Fourier set `M`,
`i * ∑_j evalR ζ (b j) * dirDeriv b j ψ_M x = σ * ∑_j evalR ζ (b j) * A_{M, j} x` EVERYWHERE! -/
theorem magTransportPhaseM_solves_transport {ζ : ComplexVec3}
    {b : OrthonormalBasis (Fin 3) ℝ R3} {β L_tor : ℝ} (hL : 0 < L_tor) (hβ : β ≠ 0)
    (him : ζ.im = β • b 2) (σ : ℝ) (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ)
    (M : Finset (Fin 3 → ℤ)) (x : R3) :
    Complex.I * (∑ j : Fin 3, evalR ζ (b j) *
      dirDeriv b j (magTransportPhaseM ζ b L_tor σ aHat M) x) =
    (σ : ℂ) * (∑ j : Fin 3, evalR ζ (b j) * magPotTruncM b L_tor aHat M j x) := by
  have hden_ne : ∀ n : Fin 3 → ℤ, transportDenom ζ b L_tor n ≠ 0 := fun n => by
    have hge := norm_transportDenom_ge hL him n
    have hpos : 0 < Real.pi * |β| / L_tor := by
      have : 0 < |β| := abs_pos.mpr hβ; positivity
    exact norm_ne_zero_iff.mp (lt_of_lt_of_le hpos hge).ne'
  simp_rw [dirDeriv_magTransportPhaseM, Finset.mul_sum]
  unfold magPotTruncM
  simp_rw [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hlhs : ∑ j : Fin 3, Complex.I * (evalR ζ (b j) *
      (Complex.I * (shiftedFreq L_tor n j : ℂ) * magTransportCoeff ζ b L_tor σ aHat n *
        shiftedMode b L_tor n x)) =
      -(transportDenom ζ b L_tor n * magTransportCoeff ζ b L_tor σ aHat n *
        shiftedMode b L_tor n x) := by
    have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hterm : ∀ j : Fin 3, Complex.I * (evalR ζ (b j) *
        (Complex.I * (shiftedFreq L_tor n j : ℂ) * magTransportCoeff ζ b L_tor σ aHat n *
          shiftedMode b L_tor n x)) =
        -(evalR ζ (b j) * (shiftedFreq L_tor n j : ℂ)) *
          (magTransportCoeff ζ b L_tor σ aHat n * shiftedMode b L_tor n x) := fun j => by
      linear_combination evalR ζ (b j) * (shiftedFreq L_tor n j : ℂ) *
        magTransportCoeff ζ b L_tor σ aHat n * shiftedMode b L_tor n x * hi2
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]
    unfold transportDenom; ring
  rw [hlhs]
  unfold magTransportCoeff
  have hd := hden_ne n
  have hrhs : ∑ j : Fin 3, (σ : ℂ) * (evalR ζ (b j) * (aHat j n * shiftedMode b L_tor n x)) =
      (σ : ℂ) * (∑ j : Fin 3, evalR ζ (b j) * aHat j n) * shiftedMode b L_tor n x := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs]
  field_simp [hd]

/-- **Uniform-in-`(M, ξ, s)` Pointwise Coefficient Bound:**
for null-shell `ζ` (`ζ · ζ = 0`, `Im ζ = β • b 2`, `β ≠ 0`) and `|σ| ≤ 1`:
`‖magTransportCoeff ζ b L_tor σ aHat n‖ ≤ (√2 * L_tor / π) * ∑_j ‖aHat j n‖`. -/
theorem norm_magTransportCoeff_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {β L_tor σ : ℝ} (hL : 0 < L_tor) (hβ : β ≠ 0) (hcdot : cdot ζ ζ = 0)
    (him : ζ.im = β • b 2) (hσ : |σ| ≤ 1) (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ) (n : Fin 3 → ℤ) :
    ‖magTransportCoeff ζ b L_tor σ aHat n‖ ≤
      (Real.sqrt 2 * L_tor / Real.pi) * ∑ j : Fin 3, ‖aHat j n‖ := by
  unfold magTransportCoeff
  rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hden := norm_transportDenom_ge hL him n
  have hnum : ‖∑ j : Fin 3, evalR ζ (b j) * aHat j n‖ ≤
      (Real.sqrt 2 * |β|) * ∑ j : Fin 3, ‖aHat j n‖ := by
    calc ‖∑ j : Fin 3, evalR ζ (b j) * aHat j n‖
        ≤ ∑ j : Fin 3, ‖evalR ζ (b j) * aHat j n‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, ‖evalR ζ (b j)‖ * ‖aHat j n‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j : Fin 3, (Real.sqrt 2 * |β|) * ‖aHat j n‖ :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (norm_evalR_le_sqrt_two_abs_beta hcdot him j)
              (norm_nonneg _)
      _ = (Real.sqrt 2 * |β|) * ∑ j : Fin 3, ‖aHat j n‖ := by rw [← Finset.mul_sum]
  have hnum2 : |σ| * ‖∑ j : Fin 3, evalR ζ (b j) * aHat j n‖ ≤
      (Real.sqrt 2 * |β|) * ∑ j : Fin 3, ‖aHat j n‖ := by
    calc |σ| * ‖∑ j : Fin 3, evalR ζ (b j) * aHat j n‖
        ≤ 1 * ((Real.sqrt 2 * |β|) * ∑ j : Fin 3, ‖aHat j n‖) :=
          mul_le_mul hσ hnum (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc |σ| * ‖∑ j : Fin 3, evalR ζ (b j) * aHat j n‖ / ‖transportDenom ζ b L_tor n‖
      ≤ ((Real.sqrt 2 * |β|) * ∑ j : Fin 3, ‖aHat j n‖) / (Real.pi * |β| / L_tor) :=
        div_le_div₀ (by positivity) hnum2 (by positivity) hden
    _ = (Real.sqrt 2 * L_tor / Real.pi) * ∑ j : Fin 3, ‖aHat j n‖ := by
        field_simp [hβ_pos.ne', Real.pi_pos.ne', hL.ne']

/-- **Exact Algebraic `O(‖ξ‖ / s)` Phase Cancellation Between Opposite-Field Conjugate CGOs:**
For `ζ₁ = cgoVec1Neg ξ 0 s` (`σ = +1`, solving `iζ₁·∇ψ₁ = ζ₁·A_M`) and
`ζ₂ = cgoVec2 ξ 0 s` (`σ = -1`, solving `iζ₂·∇ψ₂ = -ζ₂·A_M`), the `O(β²)` terms cancel
**IDENTICALLY**, yielding for EVERY `n : Fin 3 → ℤ`:
`‖c₁(n) + c₂(n)‖ ≤ (L_tor * ‖ξ‖ / (π * s)) * ((√2 * L_tor / π) * ∑_k |k_{n,k}| + 1) *
  ∑_j ‖aHat j n‖`! -/
theorem norm_magTransportCoeff_add_le (ξ : R3) {s L_tor : ℝ} (hs : 0 < s) (hL : 0 < L_tor)
    (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ) (n : Fin 3 → ℤ) :
    let b := cgoFrame ξ
    let ζ₁ := cgoVec1Neg ξ 0 s
    let ζ₂ := cgoVec2 ξ 0 s
    ‖magTransportCoeff ζ₁ b L_tor 1 aHat n + magTransportCoeff ζ₂ b L_tor (-1) aHat n‖ ≤
      (L_tor * ‖ξ‖ / (Real.pi * s)) *
        ((Real.sqrt 2 * L_tor / Real.pi) * (∑ k : Fin 3, |shiftedFreq L_tor n k|) + 1) *
        (∑ j : Fin 3, ‖aHat j n‖) := by
  intro b ζ₁ ζ₂
  set β : ℝ := Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hsβ : s ≤ β := by
    rw [← Real.sqrt_sq hs.le]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])
  have hcdot1 : cdot ζ₁ ζ₁ = 0 := by simpa using cdot_cgoVec1Neg_self ξ 0 s
  have him1 : ζ₁.im = (-β) • b 2 := by
    simp [ζ₁, b, cgoVec1Neg, negVec, cgoVec1, cgoBeta, β, neg_smul]
  have him2 : ζ₂.im = β • b 2 := rfl
  have hD1_ge : Real.pi * β / L_tor ≤ ‖transportDenom ζ₁ b L_tor n‖ := by
    have h := norm_transportDenom_ge hL him1 n
    rwa [abs_neg, abs_of_pos hβ_pos] at h
  have hD2_ge : Real.pi * β / L_tor ≤ ‖transportDenom ζ₂ b L_tor n‖ := by
    have h := norm_transportDenom_ge hL him2 n
    rwa [abs_of_pos hβ_pos] at h
  have hD1_ne : transportDenom ζ₁ b L_tor n ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hD1_ge).ne'
  have hD2_ne : transportDenom ζ₂ b L_tor n ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hD2_ge).ne'
  -- Exact sum identity `evalR ζ₂ (b j) = -evalR ζ₁ (b j) - ⟪ξ, b j⟫`:
  have heval_sum : ∀ j : Fin 3, evalR ζ₂ (b j) = -evalR ζ₁ (b j) - (⟪ξ, b j⟫ : ℂ) := fun j => by
    have hsub := evalR_cgoVec1_sub_cgoVec2 ξ 0 s (b j)
    have hneg : evalR ζ₁ (b j) = -evalR (cgoVec1 ξ 0 s) (b j) := by
      dsimp only [ζ₁, cgoVec1Neg, negVec, evalR]
      simp only [inner_neg_left, Complex.ofReal_neg]; ring
    linear_combination -hsub + hneg
  set N₁ : ℂ := ∑ j : Fin 3, evalR ζ₁ (b j) * aHat j n
  set D₁ : ℂ := transportDenom ζ₁ b L_tor n
  set D₂ : ℂ := transportDenom ζ₂ b L_tor n
  set ξa : ℂ := ∑ j : Fin 3, (⟪ξ, b j⟫ : ℂ) * aHat j n
  set ξk : ℂ := ∑ j : Fin 3, (⟪ξ, b j⟫ : ℂ) * (shiftedFreq L_tor n j : ℂ)
  have hN2 : ∑ j : Fin 3, evalR ζ₂ (b j) * aHat j n = -N₁ - ξa := by
    dsimp only [N₁, ξa]
    simp_rw [heval_sum, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hD2_eq : D₂ = -D₁ - ξk := by
    dsimp only [D₂, D₁, ξk]
    unfold transportDenom
    simp_rw [heval_sum, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hsum_eq : magTransportCoeff ζ₁ b L_tor 1 aHat n + magTransportCoeff ζ₂ b L_tor (-1) aHat n =
      (N₁ / D₁) * (ξk / D₂) - ξa / D₂ := by
    unfold magTransportCoeff
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, neg_neg]
    rw [neg_div]
    change -(N₁ / D₁) + (∑ j : Fin 3, evalR ζ₂ (b j) * aHat j n) / D₂ = _
    rw [hN2]
    field_simp [hD1_ne, hD2_ne]
    linear_combination -N₁ * hD2_eq
  rw [hsum_eq]
  have hN1D1 : ‖N₁ / D₁‖ ≤ (Real.sqrt 2 * L_tor / Real.pi) * ∑ j : Fin 3, ‖aHat j n‖ := by
    have h := norm_magTransportCoeff_le hL (neg_ne_zero.mpr hβ_pos.ne') hcdot1 him1
      (by norm_num : |(1 : ℝ)| ≤ 1) aHat n
    unfold magTransportCoeff at h
    simpa [N₁, D₁] using h
  have hξ_coord : ∀ j : Fin 3, ‖(⟪ξ, b j⟫ : ℂ)‖ ≤ ‖ξ‖ := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := abs_real_inner_le_norm ξ (b j)
    rwa [b.orthonormal.1 j, mul_one] at this
  have hξk : ‖ξk‖ ≤ ‖ξ‖ * ∑ k : Fin 3, |shiftedFreq L_tor n k| := by
    calc ‖ξk‖ ≤ ∑ k : Fin 3, ‖(⟪ξ, b k⟫ : ℂ) * (shiftedFreq L_tor n k : ℂ)‖ := norm_sum_le _ _
      _ = ∑ k : Fin 3, ‖(⟪ξ, b k⟫ : ℂ)‖ * |shiftedFreq L_tor n k| := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [norm_mul]; congr 1; rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ k : Fin 3, ‖ξ‖ * |shiftedFreq L_tor n k| :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hξ_coord k) (abs_nonneg _)
      _ = ‖ξ‖ * ∑ k : Fin 3, |shiftedFreq L_tor n k| := by rw [← Finset.mul_sum]
  have hξa : ‖ξa‖ ≤ ‖ξ‖ * ∑ j : Fin 3, ‖aHat j n‖ := by
    calc ‖ξa‖ ≤ ∑ j : Fin 3, ‖(⟪ξ, b j⟫ : ℂ) * aHat j n‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, ‖(⟪ξ, b j⟫ : ℂ)‖ * ‖aHat j n‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j : Fin 3, ‖ξ‖ * ‖aHat j n‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hξ_coord j) (norm_nonneg _)
      _ = ‖ξ‖ * ∑ j : Fin 3, ‖aHat j n‖ := by rw [← Finset.mul_sum]
  have hD2_inv : ‖D₂‖⁻¹ ≤ L_tor / (Real.pi * s) := by
    have hge_s : Real.pi * s / L_tor ≤ ‖D₂‖ :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsβ Real.pi_pos.le) hL.le).trans hD2_ge
    calc ‖D₂‖⁻¹ ≤ (Real.pi * s / L_tor)⁻¹ := inv_anti₀ (by positivity) hge_s
      _ = L_tor / (Real.pi * s) := by field_simp [hL.ne', Real.pi_pos.ne', hs.ne']
  have hterm1 : ‖(N₁ / D₁) * (ξk / D₂)‖ ≤
      ((Real.sqrt 2 * L_tor / Real.pi) * ∑ j : Fin 3, ‖aHat j n‖) *
        ((‖ξ‖ * ∑ k : Fin 3, |shiftedFreq L_tor n k|) * (L_tor / (Real.pi * s))) := by
    rw [norm_mul, norm_div ξk D₂, div_eq_mul_inv]
    exact mul_le_mul hN1D1
      (mul_le_mul hξk hD2_inv (inv_nonneg.mpr (norm_nonneg _)) (by positivity))
      (by positivity) (by positivity)
  have hterm2 : ‖ξa / D₂‖ ≤ (‖ξ‖ * ∑ j : Fin 3, ‖aHat j n‖) * (L_tor / (Real.pi * s)) := by
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul hξa hD2_inv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  calc ‖(N₁ / D₁) * (ξk / D₂) - ξa / D₂‖
      ≤ ‖(N₁ / D₁) * (ξk / D₂)‖ + ‖ξa / D₂‖ := norm_sub_le _ _
    _ ≤ ((Real.sqrt 2 * L_tor / Real.pi) * ∑ j : Fin 3, ‖aHat j n‖) *
          ((‖ξ‖ * ∑ k : Fin 3, |shiftedFreq L_tor n k|) * (L_tor / (Real.pi * s))) +
        (‖ξ‖ * ∑ j : Fin 3, ‖aHat j n‖) * (L_tor / (Real.pi * s)) := add_le_add hterm1 hterm2
    _ = _ := by ring

/-! ### Section 2.1: Complex Magnetic Schrödinger Operator & Basis Invariance -/

/-- Complex magnetic Schrödinger differential operator with sign `σ ∈ ℝ`:
`magSchrodOpC A σ q v x = -Δv(x) - 2 i σ (A(x) · ∇v(x)) + (‖A(x)‖² + q(x) - i σ div A(x)) v(x)`. -/
noncomputable def magSchrodOpC (A : R3 → EuclideanSpace ℝ (Fin 3)) (σ : ℝ) (q : R3 → ℝ)
    (v : R3 → ℂ) (x : R3) : ℂ :=
  -laplacian v x -
    2 * Complex.I * (σ : ℂ) * (∑ j : Fin 3, (A x j : ℂ) * dirDeriv e3 j v x) +
    ((‖A x‖ ^ 2 + q x : ℝ) : ℂ) * v x -
    Complex.I * (σ : ℂ) * (∑ j : Fin 3, (dirDerivR e3 j (fun y => A y j) x : ℂ)) * v x

/-- Basis invariance of `A · ∇v`: `∑_j A_j (∂_{e_j} v) = ∑_j ⟪b_j, A⟫ (∂_{b_j} v)` for any
orthonormal basis `b` of `R3`. -/
lemma sum_A_dirDeriv_eq_basis (b : OrthonormalBasis (Fin 3) ℝ R3)
    (A : R3 → EuclideanSpace ℝ (Fin 3)) {v : R3 → ℂ} {x : R3} (_hv : DifferentiableAt ℝ v x) :
    ∑ j : Fin 3, (A x j : ℂ) * dirDeriv e3 j v x =
      ∑ j : Fin 3, (⟪b j, A x⟫ : ℂ) * dirDeriv b j v x := by
  have hL : ∀ (c : OrthonormalBasis (Fin 3) ℝ R3),
      ∑ j : Fin 3, (⟪c j, A x⟫ : ℂ) * dirDeriv c j v x = fderiv ℝ v x (A x) := fun c => by
    unfold dirDeriv
    have hexp : A x = ∑ j : Fin 3, ⟪c j, A x⟫ • c j := (c.sum_repr' (A x)).symm
    conv_rhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Complex.real_smul]
  have he3 : ∀ j : Fin 3, ⟪e3 j, A x⟫ = A x j := fun j => by
    simp [e3, EuclideanSpace.inner_single_left]
  simp_rw [← he3, hL e3, hL b]

/-- Exact norm-square identification between `magSchrodOpRe/Im` and `magSchrodOpC A 1 q`:
`(magSchrodOpRe A q wr wi x)² + (magSchrodOpIm A q wr wi x)² = ‖magSchrodOpC A 1 q w x‖²`. -/
theorem magSchrodOpRe_Im_norm_sq_eq {A : R3 → EuclideanSpace ℝ (Fin 3)} {q : R3 → ℝ}
    {w : R3 → ℂ} (hA : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j)) (hw : ContDiff ℝ 2 w)
    (x : R3) :
    (magSchrodOpRe A q (fun y => (w y).re) (fun y => (w y).im) x) ^ 2 +
      (magSchrodOpIm A q (fun y => (w y).re) (fun y => (w y).im) x) ^ 2 =
    ‖magSchrodOpC A 1 q w x‖ ^ 2 := by
  have hd_re : ∀ j : Fin 3, ∀ y : R3,
      dirDerivR e3 j (fun z => (w z).re) y = (dirDeriv e3 j w y).re := fun j y => by
    unfold dirDerivR dirDeriv
    have h1 := (Complex.reCLM.hasFDerivAt.comp y
      (hw.differentiable (by norm_num) y).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.reCLM ∘ w) y (e3 j) = _
    rw [h1, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  have hd_im : ∀ j : Fin 3, ∀ y : R3,
      dirDerivR e3 j (fun z => (w z).im) y = (dirDeriv e3 j w y).im := fun j y => by
    unfold dirDerivR dirDeriv
    have h1 := (Complex.imCLM.hasFDerivAt.comp y
      (hw.differentiable (by norm_num) y).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.imCLM ∘ w) y (e3 j) = _
    rw [h1, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
  have hdd_re : ∀ j : Fin 3,
      dirDerivR e3 j (fun y => dirDerivR e3 j (fun z => (w z).re) y) x =
        (dirDeriv e3 j (dirDeriv e3 j w) x).re := fun j => by
    have hfun : (fun y => dirDerivR e3 j (fun z => (w z).re) y) =
        fun y => (dirDeriv e3 j w y).re := funext (hd_re j)
    rw [hfun]; unfold dirDerivR dirDeriv
    have hdw_cd : ContDiff ℝ 1 (fun y => fderiv ℝ w y (e3 j)) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))
    have h2 := (Complex.reCLM.hasFDerivAt.comp x
      (hdw_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.reCLM ∘ fun y => fderiv ℝ w y (e3 j)) x (e3 j) = _
    rw [h2, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  have hdd_im : ∀ j : Fin 3,
      dirDerivR e3 j (fun y => dirDerivR e3 j (fun z => (w z).im) y) x =
        (dirDeriv e3 j (dirDeriv e3 j w) x).im := fun j => by
    have hfun : (fun y => dirDerivR e3 j (fun z => (w z).im) y) =
        fun y => (dirDeriv e3 j w y).im := funext (hd_im j)
    rw [hfun]; unfold dirDerivR dirDeriv
    have hdw_cd : ContDiff ℝ 1 (fun y => fderiv ℝ w y (e3 j)) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))
    have h2 := (Complex.imCLM.hasFDerivAt.comp x
      (hdw_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.imCLM ∘ fun y => fderiv ℝ w y (e3 j)) x (e3 j) = _
    rw [h2, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
  have hprod_re : ∀ j : Fin 3,
      dirDerivR e3 j (fun y => dirDerivR e3 j (fun z => (w z).re) y - A y j * (w y).im) x =
        (dirDeriv e3 j (dirDeriv e3 j w) x).re -
          (dirDerivR e3 j (fun y => A y j) x * (w x).im + A x j * (dirDeriv e3 j w x).im) := by
    intro j
    have h1 : DifferentiableAt ℝ (fun y => dirDerivR e3 j (fun z => (w z).re) y) x := by
      have hcd : ContDiff ℝ 1 (fun y => dirDerivR e3 j (fun z => (w z).re) y) :=
        (ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp
          ((Complex.reCLM.contDiff.comp hw).fderiv_right (m := 1) (by norm_num))
      exact hcd.differentiable (by norm_num) x
    have h2 : DifferentiableAt ℝ (fun y => A y j) x := (hA j).differentiable (by norm_num) x
    have h3 : DifferentiableAt ℝ (fun y => (w y).im) x :=
      ((Complex.imCLM.contDiff.comp hw).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        (by norm_num) x
    unfold dirDerivR
    have hfd := h1.hasFDerivAt.sub (h2.hasFDerivAt.mul h3.hasFDerivAt)
    change fderiv ℝ ((fun y => dirDerivR e3 j (fun z => (w z).re) y) -
        ((fun y => A y j) * fun y => (w y).im)) x (e3 j) = _
    rw [hfd.fderiv]; simp only [sub_apply, add_apply,
      smul_apply, smul_eq_mul]
    rw [show fderiv ℝ (fun y => dirDerivR e3 j (fun z => (w z).re) y) x (e3 j) =
        (dirDeriv e3 j (dirDeriv e3 j w) x).re from hdd_re j,
      show fderiv ℝ (fun y => (w y).im) x (e3 j) = (dirDeriv e3 j w x).im from hd_im j x]
    ring
  have hprod_im : ∀ j : Fin 3,
      dirDerivR e3 j (fun y => dirDerivR e3 j (fun z => (w z).im) y + A y j * (w y).re) x =
        (dirDeriv e3 j (dirDeriv e3 j w) x).im +
          (dirDerivR e3 j (fun y => A y j) x * (w x).re + A x j * (dirDeriv e3 j w x).re) := by
    intro j
    have h1 : DifferentiableAt ℝ (fun y => dirDerivR e3 j (fun z => (w z).im) y) x := by
      have hcd : ContDiff ℝ 1 (fun y => dirDerivR e3 j (fun z => (w z).im) y) :=
        (ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp
          ((Complex.imCLM.contDiff.comp hw).fderiv_right (m := 1) (by norm_num))
      exact hcd.differentiable (by norm_num) x
    have h2 : DifferentiableAt ℝ (fun y => A y j) x := (hA j).differentiable (by norm_num) x
    have h3 : DifferentiableAt ℝ (fun y => (w y).re) x :=
      ((Complex.reCLM.contDiff.comp hw).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        (by norm_num) x
    unfold dirDerivR
    have hfd := h1.hasFDerivAt.add (h2.hasFDerivAt.mul h3.hasFDerivAt)
    change fderiv ℝ ((fun y => dirDerivR e3 j (fun z => (w z).im) y) +
        ((fun y => A y j) * fun y => (w y).re)) x (e3 j) = _
    rw [hfd.fderiv]; simp only [add_apply, smul_apply,
      smul_eq_mul]
    rw [show fderiv ℝ (fun y => dirDerivR e3 j (fun z => (w z).im) y) x (e3 j) =
        (dirDeriv e3 j (dirDeriv e3 j w) x).im from hdd_im j,
      show fderiv ℝ (fun y => (w y).re) x (e3 j) = (dirDeriv e3 j w x).re from hd_re j x]
    ring
  have hnormA : ‖A x‖ ^ 2 = ∑ j : Fin 3, (A x j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ => by simp
  have hlap : laplacian w x = ∑ j : Fin 3, dirDeriv e3 j (dirDeriv e3 j w) x := by
    rw [laplacian_eq_sum_dirDeriv2 e3 w x]
    exact Finset.sum_congr rfl fun j _ => dirDeriv2_eq_dirDeriv_dirDeriv e3 j hw x
  have hre : magSchrodOpRe A q (fun y => (w y).re) (fun y => (w y).im) x =
      (magSchrodOpC A 1 q w x).re := by
    unfold magSchrodOpRe magSchrodOpC
    simp_rw [hprod_re, hd_im, hlap, hnormA, Complex.ofReal_one, mul_one, Fin.sum_univ_three]
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have him : magSchrodOpIm A q (fun y => (w y).re) (fun y => (w y).im) x =
      (magSchrodOpC A 1 q w x).im := by
    unfold magSchrodOpIm magSchrodOpC
    simp_rw [hprod_im, hd_re, hlap, hnormA, Complex.ofReal_one, mul_one, Fin.sum_univ_three]
    simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.mul_re,
      Complex.add_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre, him, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Conjugate symmetry of `magSchrodOpC`:
`magSchrodOpC A 1 q (conj v) = conj (magSchrodOpC A (-1) q v)`. -/
theorem magSchrodOpC_conj {A : R3 → EuclideanSpace ℝ (Fin 3)} {q : R3 → ℝ} {v : R3 → ℂ}
    (hv : ContDiff ℝ 2 v) (x : R3) :
    magSchrodOpC A 1 q (fun y => conj (v y)) x = conj (magSchrodOpC A (-1) q v x) := by
  have hd : ∀ j : Fin 3, ∀ y : R3,
      dirDeriv e3 j (fun z => conj (v z)) y = conj (dirDeriv e3 j v y) := fun j y => by
    unfold dirDeriv
    have h1 := ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp y
      (hv.differentiable (by norm_num) y).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.conjCLE.toContinuousLinearMap ∘ v) y (e3 j) = _
    rw [h1, ContinuousLinearMap.comp_apply]; rfl
  have hdd : ∀ j : Fin 3,
      dirDeriv e3 j (dirDeriv e3 j (fun z => conj (v z))) x =
        conj (dirDeriv e3 j (dirDeriv e3 j v) x) := fun j => by
    rw [show dirDeriv e3 j (fun z => conj (v z)) = fun y => conj (dirDeriv e3 j v y) from
      funext (hd j)]
    unfold dirDeriv
    have hdv_cd : ContDiff ℝ 1 (fun y => fderiv ℝ v y (e3 j)) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (hv.fderiv_right (m := 1) (by norm_num))
    have h2 := ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp x
      (hdv_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.conjCLE.toContinuousLinearMap ∘
      fun y => fderiv ℝ v y (e3 j)) x (e3 j) = _
    rw [h2, ContinuousLinearMap.comp_apply]; rfl
  have hlap : laplacian (fun y => conj (v y)) x = conj (laplacian v x) := by
    rw [laplacian_eq_sum_dirDeriv2 e3 (fun y => conj (v y)) x, laplacian_eq_sum_dirDeriv2 e3 v x,
      map_sum]
    have hvc : ContDiff ℝ 2 (fun y => conj (v y)) := Complex.conjCLE.contDiff.comp hv
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dirDeriv2_eq_dirDeriv_dirDeriv e3 j hvc x,
      dirDeriv2_eq_dirDeriv_dirDeriv e3 j hv x]
    exact hdd j
  unfold magSchrodOpC
  rw [hlap]
  simp_rw [hd]
  simp only [map_sub, map_add, map_neg, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_one, Complex.ofReal_neg, map_ofNat, map_one]
  ring

/-! ### Section 2.2: Exact Pointwise Magnetic CGO PDE Identity -/

/-- Effective zero-order potential `V_{ψ, A, σ, q}` left after factoring `e^{iζ·x} e^ψ`:
`V = -Δψ - ∑_j (∂_{b_j} ψ)² - 2 i σ ∑_j ⟪b_j, A⟫ ∂_{b_j} ψ + ‖A‖² + q - i σ div A`. -/
noncomputable def magEffPot (b : OrthonormalBasis (Fin 3) ℝ R3)
    (A : R3 → EuclideanSpace ℝ (Fin 3)) (σ : ℝ) (q : R3 → ℝ) (ψ : R3 → ℂ) (x : R3) : ℂ :=
  -laplacian ψ x - (∑ j : Fin 3, (dirDeriv b j ψ x) ^ 2) -
    2 * Complex.I * (σ : ℂ) * (∑ j : Fin 3, (⟪b j, A x⟫ : ℂ) * dirDeriv b j ψ x) +
    ((‖A x‖ ^ 2 + q x : ℝ) : ℂ) -
    Complex.I * (σ : ℂ) * (∑ j : Fin 3, (dirDerivR e3 j (fun y => A y j) x : ℂ))

/-- **Exact Pointwise Magnetic CGO PDE Identity:**
for ANY null-shell `ζ` (`ζ · ζ = 0`), ANY `C²` phase `ψ : R3 → ℂ`, and ANY `C²` amplitude
`r : R3 → ℂ` (`v x = e^{iζ·x} e^{ψ x} (1 + r x)`):
`magSchrodOpC A σ q v x = e^{iζ·x} e^{ψ x} * ((-Δr - 2i ζ·∇r) + 2(σ(ζ·A) - i(ζ·∇ψ))(1 + r)
  - 2(∇ψ + iσA)·∇r + V_{ψ,A,σ,q}(1 + r))`! -/
theorem magSchrodOpC_cgo_exp_phase {ζ : ComplexVec3} (hcdot : cdot ζ ζ = 0)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (A : R3 → EuclideanSpace ℝ (Fin 3)) (σ : ℝ)
    (q : R3 → ℝ) {ψ r : R3 → ℂ} (hψ : ContDiff ℝ 2 ψ) (hr : ContDiff ℝ 2 r) (x : R3) :
    let v : R3 → ℂ := fun y => cgoPlaneWave ζ y * Complex.exp (ψ y) * (1 + r y)
    magSchrodOpC A σ q v x =
      cgoPlaneWave ζ x * Complex.exp (ψ x) *
        ((-laplacian r x - 2 * Complex.I * (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j r x)) +
          2 * ((σ : ℂ) * (∑ j : Fin 3, evalR ζ (b j) * (⟪b j, A x⟫ : ℂ)) -
                Complex.I * (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j ψ x)) * (1 + r x) -
          2 * (∑ j : Fin 3, (dirDeriv b j ψ x + Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ)) *
                dirDeriv b j r x) +
          magEffPot b A σ q ψ x * (1 + r x)) := by
  intro v
  have hv_cd : ContDiff ℝ 2 v :=
    (((contDiff_cgoPlaneWave ζ).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ)).mul
      (contDiff_const.add hr)
  -- Helper: first derivative of `v` along `b j`:
  have hdv : ∀ (j : Fin 3) (y : R3),
      dirDeriv b j v y = cgoPlaneWave ζ y * Complex.exp (ψ y) *
        ((Complex.I * evalR ζ (b j) + dirDeriv b j ψ y) * (1 + r y) + dirDeriv b j r y) := by
    intro j y
    unfold dirDeriv v
    have h1 := ((contDiff_cgoPlaneWave ζ).differentiable (by simp) y).hasFDerivAt
    have h2 := ((Complex.hasDerivAt_exp (ψ y)).hasFDerivAt.restrictScalars ℝ).comp y
      (hψ.differentiable (by norm_num) y).hasFDerivAt
    have h3 := (hasFDerivAt_const (1 : ℂ) y).add (hr.differentiable (by norm_num) y).hasFDerivAt
    have h12 := h1.mul h2
    have h123 := h12.mul h3
    change fderiv ℝ (cgoPlaneWave ζ * (Complex.exp ∘ ψ) * ((fun _ => (1 : ℂ)) + r)) y (b j) = _
    rw [h123.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Pi.mul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul, zero_add]
    have hpw : fderiv ℝ (cgoPlaneWave ζ) y (b j) =
        Complex.I * evalR ζ (b j) * cgoPlaneWave ζ y := dirDeriv_cgoPlaneWave ζ b j y
    rw [hpw]; ring
  -- Helper: second derivative of `v` along `b j`:
  have hddv : ∀ j : Fin 3,
      dirDeriv b j (dirDeriv b j v) x = cgoPlaneWave ζ x * Complex.exp (ψ x) *
        (((Complex.I * evalR ζ (b j) + dirDeriv b j ψ x) ^ 2 +
            dirDeriv b j (dirDeriv b j ψ) x) * (1 + r x) +
          2 * (Complex.I * evalR ζ (b j) + dirDeriv b j ψ x) * dirDeriv b j r x +
          dirDeriv b j (dirDeriv b j r) x) := by
    intro j
    rw [show dirDeriv b j v = fun y => cgoPlaneWave ζ y * Complex.exp (ψ y) *
        ((Complex.I * evalR ζ (b j) + dirDeriv b j ψ y) * (1 + r y) + dirDeriv b j r y) from
      funext (hdv j)]
    unfold dirDeriv
    have hψd_cd : ContDiff ℝ 1 (fun y => dirDeriv b j ψ y) :=
      (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp (hψ.fderiv_right (m := 1) (by norm_num))
    have hrd_cd : ContDiff ℝ 1 (fun y => dirDeriv b j r y) :=
      (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp (hr.fderiv_right (m := 1) (by norm_num))
    have h1 := ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt
    have h2 := ((Complex.hasDerivAt_exp (ψ x)).hasFDerivAt.restrictScalars ℝ).comp x
      (hψ.differentiable (by norm_num) x).hasFDerivAt
    have h12 := h1.mul h2
    have hA := (hasFDerivAt_const (Complex.I * evalR ζ (b j)) x).add
      (hψd_cd.differentiable (by norm_num) x).hasFDerivAt
    have hB := (hasFDerivAt_const (1 : ℂ) x).add (hr.differentiable (by norm_num) x).hasFDerivAt
    have hC := (hrd_cd.differentiable (by norm_num) x).hasFDerivAt
    have hall := h12.mul ((hA.mul hB).add hC)
    change fderiv ℝ (cgoPlaneWave ζ * (Complex.exp ∘ ψ) *
      (((fun _ => Complex.I * evalR ζ (b j)) + fun y => dirDeriv b j ψ y) *
        ((fun _ => (1 : ℂ)) + r) + fun y => dirDeriv b j r y)) x (b j) = _
    rw [hall.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Pi.mul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul, zero_add]
    have hpw : fderiv ℝ (cgoPlaneWave ζ) x (b j) =
        Complex.I * evalR ζ (b j) * cgoPlaneWave ζ x := dirDeriv_cgoPlaneWave ζ b j x
    rw [hpw]; unfold dirDeriv; ring
  -- Null-shell sum `∑_j (i evalR ζ (b j))² = 0`:
  have hnull : ∑ j : Fin 3, (Complex.I * evalR ζ (b j)) ^ 2 = 0 := by
    have h1 : ∀ j : Fin 3, (Complex.I * evalR ζ (b j)) ^ 2 = -(evalR ζ (b j) ^ 2) := fun j => by
      have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination evalR ζ (b j) ^ 2 * hi2
    simp_rw [h1, Finset.sum_neg_distrib]
    have hcdot_b : ∑ j : Fin 3, evalR ζ (b j) ^ 2 = cdot ζ ζ := by
      have hsq : ∀ u w : R3, ∑ j : Fin 3, ⟪u, b j⟫ * ⟪w, b j⟫ = ⟪u, w⟫ := fun u w => by
        simpa [real_inner_comm] using b.sum_inner_mul_inner u w
      have hterm : ∀ j : Fin 3, evalR ζ (b j) ^ 2 =
          ((⟪ζ.re, b j⟫ * ⟪ζ.re, b j⟫ - ⟪ζ.im, b j⟫ * ⟪ζ.im, b j⟫ : ℝ) : ℂ) +
          Complex.I * ((2 * (⟪ζ.re, b j⟫ * ⟪ζ.im, b j⟫) : ℝ) : ℂ) := fun j => by
        unfold evalR
        have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast; linear_combination (⟪ζ.im, b j⟫ : ℂ) ^ 2 * hi2
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hsq]
      unfold cdot; rw [real_inner_comm ζ.im ζ.re]; push_cast; ring
    rw [hcdot_b, hcdot, neg_zero]
  unfold magSchrodOpC magEffPot
  rw [sum_A_dirDeriv_eq_basis b A (hv_cd.differentiable (by norm_num) x),
    laplacian_eq_sum_dirDeriv2 b v x, laplacian_eq_sum_dirDeriv2 b r x,
    laplacian_eq_sum_dirDeriv2 b ψ x]
  simp_rw [dirDeriv2_eq_dirDeriv_dirDeriv b _ hv_cd, dirDeriv2_eq_dirDeriv_dirDeriv b _ hr,
    dirDeriv2_eq_dirDeriv_dirDeriv b _ hψ, hddv, hdv]
  have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [Fin.sum_univ_three] at hnull ⊢
  linear_combination -(cgoPlaneWave ζ x * Complex.exp (ψ x) * (1 + r x)) * hnull -
    (2 * (σ : ℂ) * cgoPlaneWave ζ x * Complex.exp (ψ x) * (1 + r x) *
      (evalR ζ (b 0) * (⟪b 0, A x⟫ : ℂ) + evalR ζ (b 1) * (⟪b 1, A x⟫ : ℂ) +
        evalR ζ (b 2) * (⟪b 2, A x⟫ : ℂ))) * hi2

private lemma neg_laplacian_faddeevRemTrunc {ζ : ComplexVec3} (hcdot : cdot ζ ζ = 0)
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
    rw [dirDeriv2_eq_dirDeriv_dirDeriv b j
      (contDiff_const : ContDiff ℝ 2 (fun _ : R3 => (0 : ℂ))) x]
    have hfn : dirDeriv b j (fun _ : R3 => (0 : ℂ)) = fun _ => 0 := funext fun y => by
      unfold dirDeriv; rw [fderiv_const_apply]; simp
    rw [hfn]; unfold dirDeriv; rw [fderiv_const_apply]; simp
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

/-! ### Section 2.3: Pure `L2Torus3` Magnetic Faddeev Contraction -/

/-- Bounded linear magnetic Faddeev iteration operator on `L2Torus3`:
`magFaddeevIterOp f = ∑_j M_{drift_j}(∂_{b_j} G_{ζ,b} f) + M_{-V}(G_{ζ,b} f)`. -/
noncomputable def magFaddeevIterOp (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    {X : Set R3} (hX : MeasurableSet X) (driftInf : Fin 3 → LInfR3 X) (potInf : LInfR3 X)
    {c L_tor : ℝ} (hcdot : cdot ζ ζ = 0) (h : FaddeevAdmissible ζ b c) (hL : 0 < L_tor) :
    L2Torus3 →L[ℂ] L2Torus3 :=
  (∑ j : Fin 3, (torusContrastMulCLM 1 hX (driftInf j) b hL).comp
      (faddeevGradOpG ζ b j hcdot h hL)) +
    (torusContrastMulCLM 1 hX (-potInf) b hL).comp (faddeevTorusOpG ζ b h hL)

/-- Operator norm bound for `magFaddeevIterOp` on `L2Torus3`:
`‖magFaddeevIterOp‖ ≤ (∑_j ‖driftInf j‖) * (L_tor + 1 / (2 c)) + ‖potInf‖ * (L_tor / (2 π c))`. -/
theorem norm_magFaddeevIterOp_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {X : Set R3} (hX : MeasurableSet X) (driftInf : Fin 3 → LInfR3 X) (potInf : LInfR3 X)
    {c L_tor : ℝ} (hcdot : cdot ζ ζ = 0) (h : FaddeevAdmissible ζ b c) (hL : 0 < L_tor) :
    ‖magFaddeevIterOp ζ b hX driftInf potInf hcdot h hL‖ ≤
      (∑ j : Fin 3, ‖driftInf j‖) * (L_tor + 1 / (2 * c)) +
        ‖potInf‖ * (L_tor / (2 * Real.pi * c)) := by
  have hc := h.pos
  unfold magFaddeevIterOp
  have h1 : ‖∑ j : Fin 3, (torusContrastMulCLM 1 hX (driftInf j) b hL).comp
        (faddeevGradOpG ζ b j hcdot h hL)‖ ≤
      (∑ j : Fin 3, ‖driftInf j‖) * (L_tor + 1 / (2 * c)) := by
    calc ‖∑ j : Fin 3, (torusContrastMulCLM 1 hX (driftInf j) b hL).comp
            (faddeevGradOpG ζ b j hcdot h hL)‖
        ≤ ∑ j : Fin 3, ‖(torusContrastMulCLM 1 hX (driftInf j) b hL).comp
            (faddeevGradOpG ζ b j hcdot h hL)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, ‖torusContrastMulCLM 1 hX (driftInf j) b hL‖ *
            ‖faddeevGradOpG ζ b j hcdot h hL‖ :=
          Finset.sum_le_sum fun j _ => ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ∑ j : Fin 3, ‖driftInf j‖ * (L_tor + 1 / (2 * c)) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul (by simpa using norm_torusContrastMulCLM_le 1 hX (driftInf j) b hL)
              (norm_faddeevGradOpG_le j hcdot h hL) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ j : Fin 3, ‖driftInf j‖) * (L_tor + 1 / (2 * c)) := by rw [← Finset.sum_mul]
  have h2 : ‖(torusContrastMulCLM 1 hX (-potInf) b hL).comp (faddeevTorusOpG ζ b h hL)‖ ≤
      ‖potInf‖ * (L_tor / (2 * Real.pi * c)) := by
    calc ‖(torusContrastMulCLM 1 hX (-potInf) b hL).comp (faddeevTorusOpG ζ b h hL)‖
        ≤ ‖torusContrastMulCLM 1 hX (-potInf) b hL‖ * ‖faddeevTorusOpG ζ b h hL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖potInf‖ * (L_tor / (2 * Real.pi * c)) :=
          mul_le_mul (by simpa [norm_neg] using norm_torusContrastMulCLM_le 1 hX (-potInf) b hL)
            (norm_faddeevTorusOpG_le h hL) (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Existence & Explicit Norm Bound for the Magnetic Faddeev Fixed Point on `L2Torus3`:**
Whenever `(∑_j ‖driftInf j‖) * (L_tor + 1 / (2 c)) + ‖potInf‖ * (L_tor / (2 π c)) ≤ 3 / 4`,
the affine map `f ↦ magFaddeevIterOp f + torusSource 1 hX (-potInf) b hL` has a unique fixed point
`f ∈ L2Torus3` with `‖f‖ ≤ 4 * ‖potInf‖`, so `r = faddeevTorusOpG ζ b h hL f` satisfies
`‖r‖ ≤ 2 * L_tor * ‖potInf‖ / (π * c)` (`O(1 / c)`!)! -/
theorem exists_magFaddeev_fixedPoint {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {X : Set R3} (hX : MeasurableSet X) (driftInf : Fin 3 → LInfR3 X) (potInf : LInfR3 X)
    {c L_tor : ℝ} (hcdot : cdot ζ ζ = 0) (h : FaddeevAdmissible ζ b c) (hL : 0 < L_tor)
    (hsmall : (∑ j : Fin 3, ‖driftInf j‖) * (L_tor + 1 / (2 * c)) +
      ‖potInf‖ * (L_tor / (2 * Real.pi * c)) ≤ 3 / 4) :
    ∃ f : L2Torus3,
      f = magFaddeevIterOp ζ b hX driftInf potInf hcdot h hL f +
        torusSource 1 hX (-potInf) b hL ∧
      ‖f‖ ≤ 4 * ‖potInf‖ ∧
      ‖faddeevTorusOpG ζ b h hL f‖ ≤ 2 * L_tor * ‖potInf‖ / (Real.pi * c) := by
  have hc := h.pos
  set T := magFaddeevIterOp ζ b hX driftInf potInf hcdot h hL
  set src := torusSource 1 hX (-potInf) b hL
  have hT_norm : ‖T‖ ≤ 3 / 4 :=
    (norm_magFaddeevIterOp_le hX driftInf potInf hcdot h hL).trans hsmall
  let Φ : L2Torus3 → L2Torus3 := fun g => T g + src
  have hcontr : ContractingWith (3 / 4 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_⟩
    simp only [Φ, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
    calc ‖T (g₁ - g₂)‖ ≤ ‖T‖ * ‖g₁ - g₂‖ := T.le_opNorm _
      _ ≤ (3 / 4 : ℝ) * ‖g₁ - g₂‖ := mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)
  set f := ContractingWith.fixedPoint Φ hcontr
  have hf_eq : f = T f + src := (ContractingWith.fixedPoint_isFixedPt hcontr).symm
  have hsrc_norm : ‖src‖ ≤ ‖potInf‖ := by
    simpa [src, norm_neg] using norm_torusSource_le 1 hX (-potInf) b hL
  have hf_norm : ‖f‖ ≤ 4 * ‖potInf‖ := by
    have htri : ‖f‖ ≤ (3 / 4 : ℝ) * ‖f‖ + ‖potInf‖ := by
      calc ‖f‖ = ‖T f + src‖ := congrArg norm hf_eq
        _ ≤ ‖T f‖ + ‖src‖ := norm_add_le _ _
        _ ≤ ‖T‖ * ‖f‖ + ‖potInf‖ := add_le_add (T.le_opNorm f) hsrc_norm
        _ ≤ (3 / 4 : ℝ) * ‖f‖ + ‖potInf‖ := by
            have := mul_le_mul_of_nonneg_right hT_norm (norm_nonneg f); linarith
    linarith
  have hr_norm : ‖faddeevTorusOpG ζ b h hL f‖ ≤ 2 * L_tor * ‖potInf‖ / (Real.pi * c) := by
    calc ‖faddeevTorusOpG ζ b h hL f‖
        ≤ ‖faddeevTorusOpG ζ b h hL‖ * ‖f‖ := (faddeevTorusOpG ζ b h hL).le_opNorm f
      _ ≤ (L_tor / (2 * Real.pi * c)) * (4 * ‖potInf‖) :=
          mul_le_mul (norm_faddeevTorusOpG_le h hL) hf_norm (norm_nonneg _) (by positivity)
      _ = 2 * L_tor * ‖potInf‖ / (Real.pi * c) := by
          field_simp [Real.pi_pos.ne', hc.ne']; ring
  exact ⟨f, hf_eq, hf_norm, hr_norm⟩

/-! ### Section 3.1: Weighted `ℓ¹` Shifted-Fourier Regularity of Magnetic Potentials -/

/-- Weighted `ℓ¹` shifted-Fourier regularity for a magnetic potential `A` on `Q_L`:
for every orthonormal frame `b`, there exist shifted-Fourier coefficients `aHat j n` on
`boxSet b (2L)` whose `C²`-weighted `ℓ¹` norm is bounded by `ε_A`, and whose finite truncations
`magPotTruncM b (2L) aHat M j x` converge uniformly on `boxSetND e3 L` to `⟪b j, A x⟫`. -/
def HasMagFourierBound (L : ℝ) (A : R3 → EuclideanSpace ℝ (Fin 3)) (ε_A : ℝ) : Prop :=
  ∀ b : OrthonormalBasis (Fin 3) ℝ R3,
    ∃ aHat : Fin 3 → (Fin 3 → ℤ) → ℂ,
      (∀ M : Finset (Fin 3 → ℤ),
        ∑ n ∈ M, (1 + (∑ k : Fin 3, |shiftedFreq (2 * L) n k|) +
            (∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2)) * (∑ j : Fin 3, ‖aHat j n‖) ≤ ε_A) ∧
      (∀ ε > 0, ∃ M₀ : Finset (Fin 3 → ℤ), ∀ M : Finset (Fin 3 → ℤ), M₀ ⊆ M →
        ∀ j : Fin 3, ∀ x ∈ boxSetND e3 L,
          ‖(⟪b j, A x⟫ : ℂ) - magPotTruncM b (2 * L) aHat M j x‖ ≤ ε)

/-- Explicit uniform `C⁰`, `C¹`, `C²` bounds for `magTransportPhaseM` from the weighted `ℓ¹`
bound on `aHat`. -/
theorem magTransportPhaseM_C2_bounds {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {β L_tor σ ε_A : ℝ} (hL : 0 < L_tor) (hβ : β ≠ 0) (hcdot : cdot ζ ζ = 0)
    (him : ζ.im = β • b 2) (hσ : |σ| ≤ 1)
    {aHat : Fin 3 → (Fin 3 → ℤ) → ℂ} {M : Finset (Fin 3 → ℤ)}
    (hsum : ∑ n ∈ M, (1 + (∑ k : Fin 3, |shiftedFreq L_tor n k|) +
        (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2)) * (∑ j : Fin 3, ‖aHat j n‖) ≤ ε_A)
    (x : R3) :
    let ψ := magTransportPhaseM ζ b L_tor σ aHat M
    let K_L : ℝ := Real.sqrt 2 * L_tor / Real.pi
    ‖ψ x‖ ≤ K_L * ε_A ∧
    (∀ k : Fin 3, ‖dirDeriv b k ψ x‖ ≤ K_L * ε_A) ∧
    (∑ k : Fin 3, ‖dirDeriv b k ψ x‖) ≤ K_L * ε_A ∧
    ‖laplacian ψ x‖ ≤ K_L * ε_A := by
  intro ψ K_L
  have hKL_nn : 0 ≤ K_L := by dsimp only [K_L]; positivity
  have hmode : ∀ n : Fin 3 → ℤ, ‖shiftedMode b L_tor n x‖ = 1 := fun n => by
    unfold shiftedMode
    rw [mul_comm, ← Complex.ofReal_sum, Complex.norm_exp_ofReal_mul_I]
  have hcoeff : ∀ n : Fin 3 → ℤ, ‖magTransportCoeff ζ b L_tor σ aHat n‖ ≤
      K_L * ∑ j : Fin 3, ‖aHat j n‖ := fun n =>
    norm_magTransportCoeff_le hL hβ hcdot him hσ aHat n
  have h0 : ‖ψ x‖ ≤ K_L * ε_A := by
    calc ‖ψ x‖
        ≤ ∑ n ∈ M, ‖magTransportCoeff ζ b L_tor σ aHat n * shiftedMode b L_tor n x‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ M, ‖magTransportCoeff ζ b L_tor σ aHat n‖ := by
          refine Finset.sum_congr rfl fun n _ => by rw [norm_mul, hmode n, mul_one]
      _ ≤ ∑ n ∈ M, K_L * ∑ j : Fin 3, ‖aHat j n‖ :=
          Finset.sum_le_sum fun n _ => hcoeff n
      _ = K_L * ∑ n ∈ M, ∑ j : Fin 3, ‖aHat j n‖ := by rw [← Finset.mul_sum]
      _ ≤ K_L * ε_A := by
          refine mul_le_mul_of_nonneg_left ?_ hKL_nn
          refine (Finset.sum_le_sum fun n _ => ?_).trans hsum
          have hw : (1 : ℝ) ≤ 1 + (∑ k : Fin 3, |shiftedFreq L_tor n k|) +
              (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2) := by
            have h1 : 0 ≤ ∑ k : Fin 3, |shiftedFreq L_tor n k| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            have h2 : 0 ≤ ∑ k : Fin 3, shiftedFreq L_tor n k ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith
          have hs : 0 ≤ ∑ j : Fin 3, ‖aHat j n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
          simpa using mul_le_mul_of_nonneg_right hw hs
  have h1_sum : ∑ k : Fin 3, ‖dirDeriv b k ψ x‖ ≤ K_L * ε_A := by
    have hk_le : ∀ k : Fin 3, ‖dirDeriv b k ψ x‖ ≤
        K_L * ∑ n ∈ M, |shiftedFreq L_tor n k| * ∑ j : Fin 3, ‖aHat j n‖ := fun k => by
      rw [dirDeriv_magTransportPhaseM]
      calc ‖∑ n ∈ M, (Complex.I * (shiftedFreq L_tor n k : ℂ) *
              magTransportCoeff ζ b L_tor σ aHat n) * shiftedMode b L_tor n x‖
          ≤ ∑ n ∈ M, ‖(Complex.I * (shiftedFreq L_tor n k : ℂ) *
              magTransportCoeff ζ b L_tor σ aHat n) * shiftedMode b L_tor n x‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ M, |shiftedFreq L_tor n k| * ‖magTransportCoeff ζ b L_tor σ aHat n‖ := by
            refine Finset.sum_congr rfl fun n _ => by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, hmode n, mul_one]
        _ ≤ ∑ n ∈ M, |shiftedFreq L_tor n k| * (K_L * ∑ j : Fin 3, ‖aHat j n‖) :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hcoeff n) (abs_nonneg _)
        _ = K_L * ∑ n ∈ M, |shiftedFreq L_tor n k| * ∑ j : Fin 3, ‖aHat j n‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    calc ∑ k : Fin 3, ‖dirDeriv b k ψ x‖
        ≤ ∑ k : Fin 3, K_L * ∑ n ∈ M, |shiftedFreq L_tor n k| * ∑ j : Fin 3, ‖aHat j n‖ :=
          Finset.sum_le_sum fun k _ => hk_le k
      _ = K_L * ∑ n ∈ M, (∑ k : Fin 3, |shiftedFreq L_tor n k|) * ∑ j : Fin 3, ‖aHat j n‖ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
      _ ≤ K_L * ε_A := by
          refine mul_le_mul_of_nonneg_left ?_ hKL_nn
          refine (Finset.sum_le_sum fun n _ => ?_).trans hsum
          have hw : (∑ k : Fin 3, |shiftedFreq L_tor n k|) ≤
              1 + (∑ k : Fin 3, |shiftedFreq L_tor n k|) +
                (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2) := by
            have h2 : 0 ≤ ∑ k : Fin 3, shiftedFreq L_tor n k ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith
          exact mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h1_each : ∀ k : Fin 3, ‖dirDeriv b k ψ x‖ ≤ K_L * ε_A := fun k =>
    (Finset.single_le_sum (f := fun m => ‖dirDeriv b m ψ x‖) (fun m _ => norm_nonneg _)
      (Finset.mem_univ k)).trans h1_sum
  have h2 : ‖laplacian ψ x‖ ≤ K_L * ε_A := by
    rw [laplacian_eq_sum_dirDeriv2 b ψ x]
    have hk_le : ∀ k : Fin 3, ‖dirDeriv b k (dirDeriv b k ψ) x‖ ≤
        K_L * ∑ n ∈ M, shiftedFreq L_tor n k ^ 2 * ∑ j : Fin 3, ‖aHat j n‖ := fun k => by
      rw [dirDeriv2_magTransportPhaseM]
      calc ‖∑ n ∈ M, (-((shiftedFreq L_tor n k : ℂ) ^ 2) *
              magTransportCoeff ζ b L_tor σ aHat n) * shiftedMode b L_tor n x‖
          ≤ ∑ n ∈ M, ‖(-((shiftedFreq L_tor n k : ℂ) ^ 2) *
              magTransportCoeff ζ b L_tor σ aHat n) * shiftedMode b L_tor n x‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ M, shiftedFreq L_tor n k ^ 2 * ‖magTransportCoeff ζ b L_tor σ aHat n‖ := by
            refine Finset.sum_congr rfl fun n _ => by
              rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
                sq_abs, hmode n, mul_one]
        _ ≤ ∑ n ∈ M, shiftedFreq L_tor n k ^ 2 * (K_L * ∑ j : Fin 3, ‖aHat j n‖) :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hcoeff n) (sq_nonneg _)
        _ = K_L * ∑ n ∈ M, shiftedFreq L_tor n k ^ 2 * ∑ j : Fin 3, ‖aHat j n‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    have hψ_cd : ContDiff ℝ 2 ψ :=
      (contDiff_magTransportPhaseM ζ b L_tor σ aHat M).of_le (by simp)
    have hlap_eq : ∑ j : Fin 3, dirDeriv2 b j ψ x =
        ∑ k : Fin 3, dirDeriv b k (dirDeriv b k ψ) x :=
      Finset.sum_congr rfl fun k _ => dirDeriv2_eq_dirDeriv_dirDeriv b k hψ_cd x
    rw [hlap_eq]
    calc ‖∑ k : Fin 3, dirDeriv b k (dirDeriv b k ψ) x‖
        ≤ ∑ k : Fin 3, ‖dirDeriv b k (dirDeriv b k ψ) x‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin 3, K_L * ∑ n ∈ M, shiftedFreq L_tor n k ^ 2 * ∑ j : Fin 3, ‖aHat j n‖ :=
          Finset.sum_le_sum fun k _ => hk_le k
      _ = K_L * ∑ n ∈ M, (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2) * ∑ j : Fin 3, ‖aHat j n‖ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
      _ ≤ K_L * ε_A := by
          refine mul_le_mul_of_nonneg_left ?_ hKL_nn
          refine (Finset.sum_le_sum fun n _ => ?_).trans hsum
          have hw : (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2) ≤
              1 + (∑ k : Fin 3, |shiftedFreq L_tor n k|) +
                (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2) := by
            have h1 : 0 ≤ ∑ k : Fin 3, |shiftedFreq L_tor n k| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith
          exact mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  exact ⟨h0, h1_each, h1_sum, h2⟩

/-- **Uniform-in-`M` Phase Cancellation Bound for `ψ_{1,M} + ψ_{2,M}`:**
For EVERY `M`, `ξ ∈ ℝ³`, `s > 0`, and `x ∈ ℝ³`:
`‖ψ_{1,M}(x) + ψ_{2,M}(x)‖ ≤ (L_tor * ‖ξ‖ / (π * s)) * (√2 * L_tor / π + 1) * ε_A`! -/
theorem norm_magTransportPhaseM_add_le (ξ : R3) {s L_tor ε_A : ℝ} (hs : 0 < s) (hL : 0 < L_tor)
    {aHat : Fin 3 → (Fin 3 → ℤ) → ℂ} {M : Finset (Fin 3 → ℤ)}
    (hsum : ∑ n ∈ M, (1 + (∑ k : Fin 3, |shiftedFreq L_tor n k|) +
        (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2)) * (∑ j : Fin 3, ‖aHat j n‖) ≤ ε_A)
    (x : R3) :
    let b := cgoFrame ξ
    let ζ₁ := cgoVec1Neg ξ 0 s
    let ζ₂ := cgoVec2 ξ 0 s
    ‖magTransportPhaseM ζ₁ b L_tor 1 aHat M x + magTransportPhaseM ζ₂ b L_tor (-1) aHat M x‖ ≤
      (L_tor * ‖ξ‖ / (Real.pi * s)) * (Real.sqrt 2 * L_tor / Real.pi + 1) * ε_A := by
  intro b ζ₁ ζ₂
  have hmode : ∀ n : Fin 3 → ℤ, ‖shiftedMode b L_tor n x‖ = 1 := fun n => by
    unfold shiftedMode; rw [mul_comm, ← Complex.ofReal_sum, Complex.norm_exp_ofReal_mul_I]
  unfold magTransportPhaseM
  rw [← Finset.sum_add_distrib]
  have hfac : ∀ n : Fin 3 → ℤ,
      magTransportCoeff ζ₁ b L_tor 1 aHat n * shiftedMode b L_tor n x +
        magTransportCoeff ζ₂ b L_tor (-1) aHat n * shiftedMode b L_tor n x =
      (magTransportCoeff ζ₁ b L_tor 1 aHat n + magTransportCoeff ζ₂ b L_tor (-1) aHat n) *
        shiftedMode b L_tor n x := fun n => by ring
  simp_rw [hfac]
  calc ‖∑ n ∈ M, (magTransportCoeff ζ₁ b L_tor 1 aHat n +
          magTransportCoeff ζ₂ b L_tor (-1) aHat n) * shiftedMode b L_tor n x‖
      ≤ ∑ n ∈ M, ‖(magTransportCoeff ζ₁ b L_tor 1 aHat n +
          magTransportCoeff ζ₂ b L_tor (-1) aHat n) * shiftedMode b L_tor n x‖ := norm_sum_le _ _
    _ = ∑ n ∈ M, ‖magTransportCoeff ζ₁ b L_tor 1 aHat n +
          magTransportCoeff ζ₂ b L_tor (-1) aHat n‖ := by
        refine Finset.sum_congr rfl fun n _ => by rw [norm_mul, hmode n, mul_one]
    _ ≤ ∑ n ∈ M, (L_tor * ‖ξ‖ / (Real.pi * s)) *
          ((Real.sqrt 2 * L_tor / Real.pi) * (∑ k : Fin 3, |shiftedFreq L_tor n k|) + 1) *
          (∑ j : Fin 3, ‖aHat j n‖) :=
        Finset.sum_le_sum fun n _ => norm_magTransportCoeff_add_le ξ hs hL aHat n
    _ ≤ (L_tor * ‖ξ‖ / (Real.pi * s)) * (Real.sqrt 2 * L_tor / Real.pi + 1) *
          ∑ n ∈ M, (1 + (∑ k : Fin 3, |shiftedFreq L_tor n k|) +
            (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2)) * (∑ j : Fin 3, ‖aHat j n‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have h1 : 0 ≤ Real.sqrt 2 * L_tor / Real.pi := by positivity
        have h2 : 0 ≤ ∑ k : Fin 3, |shiftedFreq L_tor n k| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h3 : 0 ≤ ∑ k : Fin 3, shiftedFreq L_tor n k ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h4 : 0 ≤ ∑ j : Fin 3, ‖aHat j n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have h5 : 0 ≤ L_tor * ‖ξ‖ / (Real.pi * s) := by positivity
        have hw : (Real.sqrt 2 * L_tor / Real.pi) * (∑ k : Fin 3, |shiftedFreq L_tor n k|) + 1 ≤
            (Real.sqrt 2 * L_tor / Real.pi + 1) *
              (1 + (∑ k : Fin 3, |shiftedFreq L_tor n k|) +
                (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2)) := by
          nlinarith
        have hm := mul_le_mul_of_nonneg_left hw h5
        have hm2 := mul_le_mul_of_nonneg_right hm h4
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma nnz_integrable_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma nnz_integral_finset_sum {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    have hints : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      nnz_integrable_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s)) hints,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma nnz_Lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} (s : Finset ι)
    (f : ι → Lp E p μ) :
    ((∑ i ∈ s, f i : Lp E p μ) : α → E) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma nnz_integrableOn_boxSet_of_continuous (b : OrthonormalBasis (Fin 3) ℝ R3)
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

/-- Pointwise `H¹` energy bound for the phase-dressed magnetic CGO quasimode
`v x = cgoPlaneWave ζ x * Complex.exp (ψ x) * (1 + rS x)` on `boxSetND e3 L`. -/
private lemma nnz_magCGO_pt_v_bound {L β M_ψ : ℝ} (hL : 0 < L) (_hMψ : 0 ≤ M_ψ)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    (hcdot : cdot ζ ζ = 0) (him : ζ.im = β • b 2)
    {ψ : R3 → ℂ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_0 : ∀ x : R3, ‖ψ x‖ ≤ M_ψ) (hψ_1 : ∀ k : Fin 3, ∀ x : R3, ‖dirDeriv b k ψ x‖ ≤ M_ψ)
    (L_tor : ℝ) (r : L2Torus3) (S : Finset (Fin 3 → ℤ)) {x : R3} (hx : x ∈ boxSetND e3 L) :
    let rS := faddeevRemTrunc b L_tor r S
    let vS : R3 → ℂ := fun y => cgoPlaneWave ζ y * Complex.exp (ψ y) * (1 + rS y)
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * |β|)
    let E_ψ : ℝ := Real.exp M_ψ
    ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2 ≤
      2 * E_β ^ 2 * E_ψ ^ 2 *
        ((1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2) * (1 + ‖rS x‖ ^ 2) +
          ∑ j : Fin 3, ‖dirDeriv b j rS x‖ ^ 2) := by
  intro rS vS E_β E_ψ
  rw [sum_sq_norm_dirDeriv_eq_basis b vS x]
  have hpw : ‖cgoPlaneWave ζ x‖ ≤ E_β := norm_cgoPlaneWave_le_on_boxSetND hL him hx
  have hpw_sq : ‖cgoPlaneWave ζ x‖ ^ 2 ≤ E_β ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpw 2
  have hexp_ψ : ‖Complex.exp (ψ x)‖ ≤ E_ψ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm (ψ x)).trans (hψ_0 x))
  have hexp_ψ_sq : ‖Complex.exp (ψ x)‖ ^ 2 ≤ E_ψ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hexp_ψ 2
  have h1r : ‖(1 : ℂ) + rS x‖ ^ 2 ≤ 2 * (1 + ‖rS x‖ ^ 2) := by
    have ht := norm_add_le (1 : ℂ) (rS x); rw [norm_one] at ht
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
    nlinarith [sq_nonneg (1 - ‖rS x‖)]
  have hbase_sq : ‖cgoPlaneWave ζ x * Complex.exp (ψ x)‖ ^ 2 ≤ E_β ^ 2 * E_ψ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul hpw_sq hexp_ψ_sq (sq_nonneg _) (sq_nonneg _)
  have hv_le : ‖vS x‖ ^ 2 ≤ 2 * E_β ^ 2 * E_ψ ^ 2 * (1 + ‖rS x‖ ^ 2) := by
    dsimp only [vS]; rw [norm_mul, mul_pow]
    calc ‖cgoPlaneWave ζ x * Complex.exp (ψ x)‖ ^ 2 * ‖1 + rS x‖ ^ 2
        ≤ (E_β ^ 2 * E_ψ ^ 2) * (2 * (1 + ‖rS x‖ ^ 2)) :=
          mul_le_mul hbase_sq h1r (sq_nonneg _) (by positivity)
      _ = 2 * E_β ^ 2 * E_ψ ^ 2 * (1 + ‖rS x‖ ^ 2) := by ring
  have heval_sum : ∑ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2 = 2 * |β| ^ 2 := by
    have hre_norm : ‖ζ.re‖ = |β| := norm_re_eq_abs_beta_of_cdot_zero hcdot him
    have him_norm : ‖ζ.im‖ = |β| := by
      rw [him, norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
    have hterm : ∀ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2 = ⟪b j, ζ.re⟫ ^ 2 + ⟪b j, ζ.im⟫ ^ 2 :=
      fun j => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [evalR, real_inner_comm]; ring
    have hparseval : ∀ u : R3, ∑ j : Fin 3, ⟪b j, u⟫ ^ 2 = ‖u‖ ^ 2 := fun u => by
      have hp := b.sum_sq_norm_inner_right u
      simpa only [Real.norm_eq_abs, sq_abs] using hp
    simp_rw [hterm, Finset.sum_add_distrib, hparseval, hre_norm, him_norm]; ring
  have hdv_eq : ∀ j : Fin 3, dirDeriv b j vS x =
      (Complex.I * evalR ζ (b j) + dirDeriv b j ψ x) * vS x +
        (cgoPlaneWave ζ x * Complex.exp (ψ x)) * dirDeriv b j rS x := fun j => by
    unfold dirDeriv vS
    have h1 := ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt
    have h2 := ((Complex.hasDerivAt_exp (ψ x)).hasFDerivAt.restrictScalars ℝ).comp x
      (hψ_cd.differentiable (by norm_num) x).hasFDerivAt
    have h3 := (hasFDerivAt_const (1 : ℂ) x).add
      ((contDiff_faddeevRemTrunc b L_tor r S).differentiable (by simp) x).hasFDerivAt
    have h123 := (h1.mul h2).mul h3
    change fderiv ℝ (cgoPlaneWave ζ * (Complex.exp ∘ ψ) *
      ((fun _ => (1 : ℂ)) + faddeevRemTrunc b L_tor r S)) x (b j) = _
    rw [h123.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Pi.mul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul, zero_add]
    have hpw_d : fderiv ℝ (cgoPlaneWave ζ) x (b j) =
        Complex.I * evalR ζ (b j) * cgoPlaneWave ζ x := dirDeriv_cgoPlaneWave ζ b j x
    rw [hpw_d]; change _ = _; ring
  have h2ab : ∀ a c : ℂ, ‖a + c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := fun a c => by
    have ht := norm_add_le a c
    have h1 : ‖a + c‖ ^ 2 ≤ (‖a‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
    nlinarith [sq_nonneg (‖a‖ - ‖c‖)]
  have hdv_j : ∀ j : Fin 3, ‖dirDeriv b j vS x‖ ^ 2 ≤
      (4 * ‖evalR ζ (b j)‖ ^ 2 + 4 * M_ψ ^ 2) * ‖vS x‖ ^ 2 +
        2 * E_β ^ 2 * E_ψ ^ 2 * ‖dirDeriv b j rS x‖ ^ 2 := fun j => by
    rw [hdv_eq j]
    have hs := h2ab ((Complex.I * evalR ζ (b j) + dirDeriv b j ψ x) * vS x)
      ((cgoPlaneWave ζ x * Complex.exp (ψ x)) * dirDeriv b j rS x)
    rw [show ‖(Complex.I * evalR ζ (b j) + dirDeriv b j ψ x) * vS x‖ =
          ‖Complex.I * evalR ζ (b j) + dirDeriv b j ψ x‖ * ‖vS x‖ from norm_mul _ _,
      show ‖(cgoPlaneWave ζ x * Complex.exp (ψ x)) * dirDeriv b j rS x‖ =
          ‖cgoPlaneWave ζ x * Complex.exp (ψ x)‖ * ‖dirDeriv b j rS x‖ from norm_mul _ _,
      mul_pow, mul_pow] at hs
    have hcoeff_sq : ‖Complex.I * evalR ζ (b j) + dirDeriv b j ψ x‖ ^ 2 ≤
        2 * ‖evalR ζ (b j)‖ ^ 2 + 2 * M_ψ ^ 2 := by
      have h1 := h2ab (Complex.I * evalR ζ (b j)) (dirDeriv b j ψ x)
      rw [norm_mul, Complex.norm_I, one_mul] at h1
      have h2 : ‖dirDeriv b j ψ x‖ ^ 2 ≤ M_ψ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hψ_1 j x) 2
      linarith
    have hA : 2 * (‖Complex.I * evalR ζ (b j) + dirDeriv b j ψ x‖ ^ 2 * ‖vS x‖ ^ 2) ≤
        (4 * ‖evalR ζ (b j)‖ ^ 2 + 4 * M_ψ ^ 2) * ‖vS x‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hcoeff_sq (sq_nonneg ‖vS x‖); linarith
    have hB : 2 * (‖cgoPlaneWave ζ x * Complex.exp (ψ x)‖ ^ 2 * ‖dirDeriv b j rS x‖ ^ 2) ≤
        2 * E_β ^ 2 * E_ψ ^ 2 * ‖dirDeriv b j rS x‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hbase_sq (sq_nonneg ‖dirDeriv b j rS x‖); linarith
    linarith [hs, hA, hB]
  have hdv_sum : ∑ j : Fin 3, ‖dirDeriv b j vS x‖ ^ 2 ≤
      (8 * |β| ^ 2 + 12 * M_ψ ^ 2) * ‖vS x‖ ^ 2 +
        2 * E_β ^ 2 * E_ψ ^ 2 * ∑ j : Fin 3, ‖dirDeriv b j rS x‖ ^ 2 := by
    calc ∑ j : Fin 3, ‖dirDeriv b j vS x‖ ^ 2
        ≤ ∑ j : Fin 3, ((4 * ‖evalR ζ (b j)‖ ^ 2 + 4 * M_ψ ^ 2) * ‖vS x‖ ^ 2 +
            2 * E_β ^ 2 * E_ψ ^ 2 * ‖dirDeriv b j rS x‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hdv_j j
      _ = (4 * (∑ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2) + 12 * M_ψ ^ 2) * ‖vS x‖ ^ 2 +
            2 * E_β ^ 2 * E_ψ ^ 2 * ∑ j : Fin 3, ‖dirDeriv b j rS x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = (8 * |β| ^ 2 + 12 * M_ψ ^ 2) * ‖vS x‖ ^ 2 +
            2 * E_β ^ 2 * E_ψ ^ 2 * ∑ j : Fin 3, ‖dirDeriv b j rS x‖ ^ 2 := by
          rw [heval_sum]; ring
  have hcomb : (1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2) * ‖vS x‖ ^ 2 ≤
      (1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2) * (2 * E_β ^ 2 * E_ψ ^ 2 * (1 + ‖rS x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hv_le (by positivity)
  linarith

/-- **Magnetic CGO Quasimode Theorem (Uniform `H¹(Q_L)` Bound, `O(1/s)` Remainder, and `L²(Q_L)`
PDE Residual Convergence up to `O(δ_M)` Transport Error):**
For ANY `C¹` magnetic potential `A` (`‖A‖ ≤ M_A`, `|div A| ≤ M_div` on `closedBox3 L`), ANY
continuous `q` (`|q| ≤ M_q`), ANY null-shell `ζ` (`ζ · ζ = 0`, `Im ζ = β • b 2`, `0 < s ≤ |β|`),
`|σ| ≤ 1`, and ANY finite-Fourier truncation `(aHat, M)` with weighted `ℓ¹` norm `≤ ε_A` and
uniform approximation error `≤ δ_M` on `Q_L`, whenever the contraction threshold
`M_drift * (2L + 1/(2s)) + M_pot * (L/(π s)) ≤ 3/4` holds, there exists `r ∈ L2Torus3` such that
`v_S x = cgoPlaneWave ζ x * exp (ψ_M x) * (1 + r_S x)` satisfies:
1. `‖r‖ ≤ 4 L M_pot / (π s)`,
2. Uniform-in-`S` `L²(Q_L)` remainder bound `∫_{Q_L} ‖r_S‖² ≤ (2L)³ ‖r‖²`,
3. Uniform-in-`S` `H¹(Q_L)` norm bound `≤ W_mag`,
4. `∃ B_S → 0` with `√(∫_{Q_L} ‖magSchrodOpC A σ q v_S‖²) ≤ B_S S + C_tr * δ_M` for every `S`! -/
private lemma nnz_box_L2_minkowski {L : ℝ} {f g h : R3 → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hsplit : ∀ x, h x = f x + g x) :
    Real.sqrt (∫ x in boxSetND e3 L, ‖h x‖ ^ 2) ≤
      Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) +
        Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := by
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hcs := sq_integral_mul_le_boxSetND e3 L hf.norm hg.norm
  have hI1 : 0 ≤ ∫ x in boxSetND e3 L, ‖f x‖ ^ 2 := setIntegral_nonneg hX fun _ _ => sq_nonneg _
  have hI2 : 0 ≤ ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 := setIntegral_nonneg hX fun _ _ => sq_nonneg _
  have hcross : ∫ x in boxSetND e3 L, ‖f x‖ * ‖g x‖ ≤
      Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := by
    have hnn : 0 ≤ ∫ x in boxSetND e3 L, ‖f x‖ * ‖g x‖ :=
      setIntegral_nonneg hX fun _ _ => by positivity
    rw [← Real.sqrt_mul hI1, ← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hcs
  have hI1' : IntegrableOn (fun x => ‖f x‖ ^ 2) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L (hf.norm.pow 2)
  have hI2' : IntegrableOn (fun x => 2 * (‖f x‖ * ‖g x‖)) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L (continuous_const.mul (hf.norm.mul hg.norm))
  have hI12' : IntegrableOn (fun x => ‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖)) (boxSetND e3 L) volume :=
    hI1'.add hI2'
  have hI3' : IntegrableOn (fun x => ‖g x‖ ^ 2) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L (hg.norm.pow 2)
  have hsq : ∫ x in boxSetND e3 L, ‖h x‖ ^ 2 ≤
      (Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) +
        Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2)) ^ 2 := by
    calc ∫ x in boxSetND e3 L, ‖h x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L, (‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2) := by
          refine setIntegral_mono_on
            (integrableOn_boxSetND_of_continuousR e3 L ((hf.add hg).norm.pow 2 |>.congr
              fun x => by simp [hsplit x]))
            (hI12'.add hI3') hX fun x _ => ?_
          rw [hsplit x]
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2
          linarith
      _ = (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) + 2 * (∫ x in boxSetND e3 L, ‖f x‖ * ‖g x‖) +
            (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := by
          rw [integral_add hI12' hI3', integral_add hI1' hI2', integral_const_mul]
      _ ≤ (Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) +
            Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hI1, Real.sq_sqrt hI2]; linarith
  calc Real.sqrt (∫ x in boxSetND e3 L, ‖h x‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) +
          Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma nnz_magFaddeev_fourierRes_L2_bound
    {L M_A M_ψ M_pot s β σ : ℝ} (hL : 0 < L) (_hMA : 0 ≤ M_A) (_hMψ : 0 ≤ M_ψ) (_hMp : 0 ≤ M_pot)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} {q : R3 → ℝ}
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    (hcdot : cdot ζ ζ = 0) (hadm : FaddeevAdmissible ζ b s) (him : ζ.im = β • b 2)
    {ψ : R3 → ℂ} (hψ_bds : ∀ x : R3, ‖ψ x‖ ≤ M_ψ)
    {driftFun : Fin 3 → R3 → ℂ}
    (hdrift_bd : ∀ j : Fin 3, ∀ x ∈ boxSetND e3 L, ‖driftFun j x‖ ≤ 2 * (M_ψ + M_A))
    (hpot_bd : ∀ x ∈ boxSetND e3 L, ‖magEffPot b A σ q ψ x‖ ≤ M_pot)
    {driftInf : Fin 3 → LInfR3 (boxSetND e3 L)} {potInf : LInfR3 (boxSetND e3 L)}
    {f r : L2Torus3}
    (hrepr_r : ∀ n : Fin 3 → ℤ, (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n =
      (faddeevEigG ζ b (2 * L) n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n)
    (hf_ae : (f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => (∑ j : Fin 3, torusContrastFun 1 (driftInf j) b (2 * L) τ *
          faddeevGradOpG ζ b j hcdot hadm (by positivity : 0 < 2 * L) f τ) +
        torusContrastFun 1 (-potInf) b (2 * L) τ * r τ +
        conj (halfPhase b (2 * L) (torusToBox b (2 * L) τ)) *
          torusContrastFun 1 (-potInf) b (2 * L) τ)
    (hdrift_tor_ae : ∀ j : Fin 3, ∀ᵐ τ ∂torusMeasure3,
      torusToBox b (2 * L) τ ∈ boxSetND e3 L →
        torusContrastFun 1 (driftInf j) b (2 * L) τ = driftFun j (torusToBox b (2 * L) τ))
    (hpot_tor_ae : ∀ᵐ τ ∂torusMeasure3,
      torusToBox b (2 * L) τ ∈ boxSetND e3 L →
        torusContrastFun 1 (-potInf) b (2 * L) τ = -magEffPot b A σ q ψ (torusToBox b (2 * L) τ))
    (S : Finset (Fin 3 → ℤ))
    (hfr_c : Continuous (fun x =>
      cgoPlaneWave ζ x * Complex.exp (ψ x) *
        ((-laplacian (faddeevRemTrunc b (2 * L) r S) x -
            2 * Complex.I *
              (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j (faddeevRemTrunc b (2 * L) r S) x)) -
          (∑ j : Fin 3, driftFun j x * dirDeriv b j (faddeevRemTrunc b (2 * L) r S) x) +
          magEffPot b A σ q ψ x * (1 + faddeevRemTrunc b (2 * L) r S x)))) :
    Real.sqrt (∫ x in boxSetND e3 L,
      ‖cgoPlaneWave ζ x * Complex.exp (ψ x) *
        ((-laplacian (faddeevRemTrunc b (2 * L) r S) x -
            2 * Complex.I *
              (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j (faddeevRemTrunc b (2 * L) r S) x)) -
          (∑ j : Fin 3, driftFun j x * dirDeriv b j (faddeevRemTrunc b (2 * L) r S) x) +
          magEffPot b A σ q ψ x * (1 + faddeevRemTrunc b (2 * L) r S x))‖ ^ 2) ≤
      Real.sqrt (5 * (Real.exp (Real.sqrt 3 * (L / 2) * |β|)) ^ 2 * (Real.exp M_ψ) ^ 2 *
        (2 * L) ^ 3 *
        (‖(∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n) •
            UnitAddTorus.mFourierBasis (d := Fin 3) n) - f‖ ^ 2 +
          M_pot ^ 2 *
            ‖(∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) •
              UnitAddTorus.mFourierBasis (d := Fin 3) n) - r‖ ^ 2 +
          (2 * (M_ψ + M_A)) ^ 2 * ∑ j : Fin 3,
            ‖(∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr
                (faddeevGradOpG ζ b j hcdot hadm (by positivity : 0 < 2 * L) f) n) •
              UnitAddTorus.mFourierBasis (d := Fin 3) n) -
              faddeevGradOpG ζ b j hcdot hadm (by positivity : 0 < 2 * L) f‖ ^ 2)) := by
  set L_tor : ℝ := 2 * L
  have hL_tor : 0 < L_tor := by dsimp only [L_tor]; positivity
  set E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * |β|)
  set E_ψ : ℝ := Real.exp M_ψ
  set rS := faddeevRemTrunc b L_tor r S
  set PS : L2Torus3 → Finset (Fin 3 → ℤ) → L2Torus3 := fun g T =>
    ∑ n ∈ T, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) •
      UnitAddTorus.mFourierBasis (d := Fin 3) n
  set gGrad : Fin 3 → L2Torus3 := fun j => faddeevGradOpG ζ b j hcdot hadm hL_tor f
  set fourierRes : R3 → ℂ := fun x =>
    cgoPlaneWave ζ x * Complex.exp (ψ x) *
      ((-laplacian rS x - 2 * Complex.I * (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j rS x)) -
        (∑ j : Fin 3, driftFun j x * dirDeriv b j rS x) +
        magEffPot b A σ q ψ x * (1 + rS x))
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hsub_box : boxSetND e3 L ⊆ boxSet b L_tor := boxSetND_subset_boxSet_two_L b hL
  refine Real.sqrt_le_sqrt ?_
  have hind_eq : ∫ x in boxSetND e3 L, ‖fourierRes x‖ ^ 2 =
      ∫ x in boxSet b L_tor, (boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2) x := by
    rw [setIntegral_indicator hX, Set.inter_eq_right.mpr hsub_box]
  have hmeas_ind : AEStronglyMeasurable
      ((boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2))
      ((volume : Measure R3).restrict (boxSet b L_tor)) :=
    (hfr_c.norm.pow 2).aestronglyMeasurable.indicator hX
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
  have hpt_torus : ∀ᵐ τ ∂torusMeasure3,
      (boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2) (torusToBox b L_tor τ) ≤
        5 * E_β ^ 2 * E_ψ ^ 2 *
          (‖(PS f S - f : L2Torus3) τ‖ ^ 2 + M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2 +
            (2 * (M_ψ + M_A)) ^ 2 *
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
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ_bds x))
      have hhp_mul : halfPhase b L_tor x * conj (halfPhase b L_tor x) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_halfPhase]; norm_num
      have hlam_ne : ∀ n : Fin 3 → ℤ, faddeevEigG ζ b L_tor n ≠ 0 := fun n => by
        have hge := norm_faddeevEigG_ge hadm hL_tor n
        have hs0 : 0 < s := hadm.1
        exact norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hge).ne'
      have hlap_val : -laplacian rS x -
          2 * Complex.I * (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j rS x) =
          halfPhase b L_tor x * (PS f S : UnitAddTorus (Fin 3) → ℂ) τ := by
        rw [neg_laplacian_faddeevRemTrunc hcdot b L_tor r S x, hPfτ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hrepr_r n, ← mul_assoc, mul_inv_cancel₀ (hlam_ne n), one_mul,
          ← halfPhase_mul_mFourier_eq_shiftedMode b hL_tor n τ]; ring
      have hrem_val : rS x = halfPhase b L_tor x * (PS r S : UnitAddTorus (Fin 3) → ℂ) τ := by
        dsimp only [rS, faddeevRemTrunc]; rw [hPrτ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← halfPhase_mul_mFourier_eq_shiftedMode b hL_tor n τ]; ring
      have hPg_all : ∀ k : Fin 3, (PS (gGrad k) S : UnitAddTorus (Fin 3) → ℂ) τ =
          ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr (gGrad k) n) *
            UnitAddTorus.mFourier n τ :=
        fun k => by match k with | 0 => exact hPg0 | 1 => exact hPg1 | 2 => exact hPg2
      have hgrad_val : ∀ j : Fin 3,
          dirDeriv b j rS x =
            halfPhase b L_tor x * (PS (gGrad j) S : UnitAddTorus (Fin 3) → ℂ) τ := by
        intro j
        rw [show dirDeriv b j rS x = ∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
            (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x from
          dirDeriv_faddeevRemTrunc b L_tor r S j x]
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
            magEffPot b A σ q ψ x * (1 + halfPhase b L_tor x * r τ) := by
        rw [hfτ, hpτ hmem]
        have hd_sum : ∑ j : Fin 3, torusContrastFun 1 (driftInf j) b L_tor τ * gGrad j τ =
            ∑ j : Fin 3, driftFun j x * gGrad j τ := by
          simp only [Fin.sum_univ_three, hd0 hmem, hd1 hmem, hd2 hmem]
        rw [hd_sum]
        linear_combination (-magEffPot b A σ q ψ x) * hhp_mul
      have hres_eq : fourierRes x = cgoPlaneWave ζ x * Complex.exp (ψ x) * halfPhase b L_tor x *
          ((PS f S - f : L2Torus3) τ +
            magEffPot b A σ q ψ x * (PS r S - r : L2Torus3) τ -
            ∑ j : Fin 3, driftFun j x * (PS (gGrad j) S - gGrad j : L2Torus3) τ) := by
        dsimp only [fourierRes]
        rw [hlap_val, hrem_val, hsf, hsr]
        simp_rw [hgrad_val]
        simp only [Fin.sum_univ_three] at hf_val
        simp only [Pi.sub_apply, Fin.sum_univ_three, hsg0, hsg1, hsg2]
        linear_combination (cgoPlaneWave ζ x * Complex.exp (ψ x)) * hf_val
      rw [hres_eq, norm_mul, norm_mul, norm_mul, norm_halfPhase, mul_one, mul_pow, mul_pow]
      have hinner : ‖(PS f S - f : L2Torus3) τ +
            magEffPot b A σ q ψ x * (PS r S - r : L2Torus3) τ -
            ∑ j : Fin 3, driftFun j x * (PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2 ≤
          5 * (‖(PS f S - f : L2Torus3) τ‖ ^ 2 + M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2 +
            (2 * (M_ψ + M_A)) ^ 2 *
              ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) := by
        simp only [Fin.sum_univ_three]
        have h5 := nnz_norm_5sum_sq ((PS f S - f : L2Torus3) τ)
          (magEffPot b A σ q ψ x * (PS r S - r : L2Torus3) τ)
          (driftFun 0 x * (PS (gGrad 0) S - gGrad 0 : L2Torus3) τ)
          (driftFun 1 x * (PS (gGrad 1) S - gGrad 1 : L2Torus3) τ)
          (driftFun 2 x * (PS (gGrad 2) S - gGrad 2 : L2Torus3) τ)
        have hmp : ∀ u v : ℂ, ‖u * v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := fun u v => by
          rw [norm_mul, mul_pow]
        rw [hmp (magEffPot b A σ q ψ x), hmp (driftFun 0 x), hmp (driftFun 1 x),
          hmp (driftFun 2 x)] at h5
        have hp2 : ‖magEffPot b A σ q ψ x‖ ^ 2 ≤ M_pot ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hpot_bd x hmem) 2
        have hd2_j : ∀ j : Fin 3, ‖driftFun j x‖ ^ 2 ≤ (2 * (M_ψ + M_A)) ^ 2 := fun j =>
          pow_le_pow_left₀ (norm_nonneg _) (hdrift_bd j x hmem) 2
        have hm_p := mul_le_mul_of_nonneg_right hp2 (sq_nonneg ‖(PS r S - r : L2Torus3) τ‖)
        have hm_0 := mul_le_mul_of_nonneg_right (hd2_j 0)
          (sq_nonneg ‖(PS (gGrad 0) S - gGrad 0 : L2Torus3) τ‖)
        have hm_1 := mul_le_mul_of_nonneg_right (hd2_j 1)
          (sq_nonneg ‖(PS (gGrad 1) S - gGrad 1 : L2Torus3) τ‖)
        have hm_2 := mul_le_mul_of_nonneg_right (hd2_j 2)
          (sq_nonneg ‖(PS (gGrad 2) S - gGrad 2 : L2Torus3) τ‖)
        linarith
      have hpref_sq : ‖cgoPlaneWave ζ x‖ ^ 2 * ‖Complex.exp (ψ x)‖ ^ 2 ≤ E_β ^ 2 * E_ψ ^ 2 :=
        mul_le_mul hpw heψ (sq_nonneg _) (sq_nonneg _)
      calc ‖cgoPlaneWave ζ x‖ ^ 2 * ‖Complex.exp (ψ x)‖ ^ 2 * _
          ≤ (E_β ^ 2 * E_ψ ^ 2) * (5 * _) :=
            mul_le_mul hpref_sq hinner (sq_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hmem]; positivity
  have hint_lhs : Integrable (fun τ =>
      (boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2)
        (torusToBox b L_tor τ)) torusMeasure3 := by
    have hbox_int : IntegrableOn ((boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2))
        (boxSet b L_tor) volume := by
      rw [IntegrableOn, integrable_indicator_iff hX, IntegrableOn,
        Measure.restrict_restrict_of_subset hsub_box]
      exact integrableOn_boxSetND_of_continuousR e3 L (hfr_c.norm.pow 2)
    have hmap_int : Integrable ((boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2))
        (Measure.map (torusToBox b L_tor) torusMeasure3) := by
      rw [map_torusToBox_eq b hL_tor]; exact hbox_int.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure hmap_int.aestronglyMeasurable
      (measurable_torusToBox b L_tor).aemeasurable).mp hmap_int
  have hint_sq : ∀ g : L2Torus3, Integrable (fun τ => ‖g τ‖ ^ 2) torusMeasure3 := fun g =>
    (Lp.memLp g).norm.integrable_sq
  have hnorm_sq_int : ∀ g : L2Torus3, ∫ τ, ‖g τ‖ ^ 2 ∂torusMeasure3 = ‖g‖ ^ 2 := fun g => by
    have h1 : ((∫ τ, ‖g τ‖ ^ 2 ∂torusMeasure3 : ℝ) : ℂ) = inner ℂ g g := by
      have hcast : ∫ τ, ((‖g τ‖ ^ 2 : ℝ) : ℂ) ∂torusMeasure3 =
          ((∫ τ, ‖g τ‖ ^ 2 ∂torusMeasure3 : ℝ) : ℂ) := integral_ofReal
      rw [MeasureTheory.L2.inner_def, ← hcast]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      dsimp only; rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (inner ℂ g g).re = ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    simpa only [Complex.ofReal_re, h2] using congrArg Complex.re h1
  have hint_sum_g : Integrable (fun τ => ∑ j : Fin 3,
      ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) torusMeasure3 :=
    nnz_integrable_finset_sum _ fun j _ => hint_sq (PS (gGrad j) S - gGrad j)
  have htor_le : ∫ τ, (boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2)
        (torusToBox b L_tor τ) ∂torusMeasure3 ≤
      5 * E_β ^ 2 * E_ψ ^ 2 *
        (‖PS f S - f‖ ^ 2 + M_pot ^ 2 * ‖PS r S - r‖ ^ 2 +
          (2 * (M_ψ + M_A)) ^ 2 * ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2) := by
    have hI_p : Integrable (fun τ => M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2) torusMeasure3 :=
      (hint_sq _).const_mul _
    have hI_fp : Integrable (fun τ => ‖(PS f S - f : L2Torus3) τ‖ ^ 2 +
        M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2) torusMeasure3 := (hint_sq _).add hI_p
    have hI_g : Integrable (fun τ => (2 * (M_ψ + M_A)) ^ 2 *
        ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) torusMeasure3 :=
      hint_sum_g.const_mul _
    calc ∫ τ, (boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2)
            (torusToBox b L_tor τ) ∂torusMeasure3
        ≤ ∫ τ, 5 * E_β ^ 2 * E_ψ ^ 2 *
            (‖(PS f S - f : L2Torus3) τ‖ ^ 2 + M_pot ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2 +
              (2 * (M_ψ + M_A)) ^ 2 *
                ∑ j : Fin 3, ‖(PS (gGrad j) S - gGrad j : L2Torus3) τ‖ ^ 2) ∂torusMeasure3 :=
          integral_mono_ae hint_lhs ((hI_fp.add hI_g).const_mul _) hpt_torus
      _ = 5 * E_β ^ 2 * E_ψ ^ 2 *
            (‖PS f S - f‖ ^ 2 + M_pot ^ 2 * ‖PS r S - r‖ ^ 2 +
              (2 * (M_ψ + M_A)) ^ 2 * ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2) := by
          rw [integral_const_mul, integral_add hI_fp hI_g, integral_add (hint_sq _) hI_p,
            integral_const_mul, integral_const_mul,
            nnz_integral_finset_sum _ fun j _ => hint_sq _,
            hnorm_sq_int, hnorm_sq_int]
          simp_rw [hnorm_sq_int]
  have hL3 : L_tor ^ 3 ≠ 0 := (pow_pos hL_tor 3).ne'
  rw [hind_eq]
  calc ∫ x in boxSet b L_tor, (boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2) x
      = L_tor ^ 3 * ((L_tor ^ 3)⁻¹ *
          ∫ x in boxSet b L_tor, (boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2) x) := by
        field_simp [hL3]
    _ = L_tor ^ 3 * ∫ τ, (boxSetND e3 L).indicator (fun x => ‖fourierRes x‖ ^ 2)
          (torusToBox b L_tor τ) ∂torusMeasure3 := by
        congr 1; rw [← smul_eq_mul, ← htor_eq]
    _ ≤ L_tor ^ 3 * (5 * E_β ^ 2 * E_ψ ^ 2 * _) :=
        mul_le_mul_of_nonneg_left htor_le (by positivity)
    _ = _ := by ring

theorem magFaddeevQuasi3D_uniform_H1_and_residual
    {L M_A M_q M_div ε_A δ_M s β σ : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hMdiv : 0 ≤ M_div) (hεA : 0 ≤ ε_A) (hδM : 0 ≤ δ_M) (hσ : |σ| ≤ 1)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    (hdiv_bd : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A y j) x| ≤ M_div)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    (hcdot : cdot ζ ζ = 0) (hs : 0 < s) (him : ζ.im = β • b 2) (hsβ : s ≤ |β|)
    {aHat : Fin 3 → (Fin 3 → ℤ) → ℂ} {M : Finset (Fin 3 → ℤ)}
    (hsum : ∑ n ∈ M, (1 + (∑ k : Fin 3, |shiftedFreq (2 * L) n k|) +
        (∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2)) * (∑ j : Fin 3, ‖aHat j n‖) ≤ ε_A)
    (happrox : ∀ j : Fin 3, ∀ x ∈ boxSetND e3 L,
      ‖(⟪b j, A x⟫ : ℂ) - magPotTruncM b (2 * L) aHat M j x‖ ≤ δ_M)
    (hsmall :
      let M_ψ : ℝ := (Real.sqrt 2 * (2 * L) / Real.pi) * ε_A
      let M_drift : ℝ := 2 * (M_ψ + 3 * M_A)
      let M_pot : ℝ := M_ψ + M_ψ ^ 2 + 2 * M_A * M_ψ + M_A ^ 2 + M_q + M_div
      M_drift * (2 * L + 1 / (2 * s)) + M_pot * (2 * L / (2 * Real.pi * s)) ≤ 3 / 4) :
    let L_tor := 2 * L
    let ψ := magTransportPhaseM ζ b L_tor σ aHat M
    let M_ψ : ℝ := (Real.sqrt 2 * L_tor / Real.pi) * ε_A
    let M_pot : ℝ := M_ψ + M_ψ ^ 2 + 2 * M_A * M_ψ + M_A ^ 2 + M_q + M_div
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * |β|)
    let E_ψ : ℝ := Real.exp M_ψ
    let W_mag : ℝ := Real.sqrt (2 * E_β ^ 2 * E_ψ ^ 2 *
      ((1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2) *
          (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2) +
        L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2))
    ∃ r : L2Torus3,
      (‖r‖ ≤ 4 * L * M_pot / (Real.pi * s)) ∧
      (∀ S : Finset (Fin 3 → ℤ),
        ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤ L_tor ^ 3 * ‖r‖ ^ 2) ∧
      (∀ S : Finset (Fin 3 → ℤ),
        let vS : R3 → ℂ := fun x => cgoPlaneWave ζ x * Complex.exp (ψ x) *
          (1 + faddeevRemTrunc b L_tor r S x)
        Real.sqrt (∫ x in boxSetND e3 L,
          ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤ W_mag) ∧
      (∃ B_S : Finset (Fin 3 → ℤ) → ℝ, Tendsto B_S atTop (𝓝 0) ∧
        ∀ S : Finset (Fin 3 → ℤ),
          let vS : R3 → ℂ := fun x => cgoPlaneWave ζ x * Complex.exp (ψ x) *
            (1 + faddeevRemTrunc b L_tor r S x)
          Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A σ q vS x‖ ^ 2) ≤
            B_S S + 12 * Real.sqrt 2 * |β| * E_β * E_ψ *
              Real.sqrt (2 * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2)) * δ_M) := by
  intro L_tor ψ M_ψ M_pot E_β E_ψ W_mag
  have hL_tor : 0 < L_tor := by dsimp only [L_tor]; positivity
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hsβ; linarith
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hsub_cl : ∀ x ∈ boxSetND e3 L, x ∈ closedBox3 L :=
    fun _ hx => boxSetND_subset_closedBox3 L hx
  have hsub_box : boxSetND e3 L ⊆ boxSet b L_tor := boxSetND_subset_boxSet_two_L b hL
  have hsub_ae : (boxSetND e3 L : Set R3) ≤ᵐ[volume] boxSet b L_tor :=
    Eventually.of_forall fun _ hx => hsub_box hx
  have hadm : FaddeevAdmissible ζ b s := ⟨hs, β, him, hsβ⟩
  have hMψ_nn : 0 ≤ M_ψ := by dsimp only [M_ψ]; positivity
  have hMpot_nn : 0 ≤ M_pot := by dsimp only [M_pot]; positivity
  have hψ_cd : ContDiff ℝ 2 ψ := (contDiff_magTransportPhaseM ζ b L_tor σ aHat M).of_le (by simp)
  have hψ_bds : ∀ x : R3, ‖ψ x‖ ≤ M_ψ ∧ (∀ k : Fin 3, ‖dirDeriv b k ψ x‖ ≤ M_ψ) ∧
      (∑ k : Fin 3, ‖dirDeriv b k ψ x‖) ≤ M_ψ ∧ ‖laplacian ψ x‖ ≤ M_ψ := fun x =>
    magTransportPhaseM_C2_bounds hL_tor hβ_ne hcdot him hσ hsum x
  -- Construct `driftInf j` and `potInf` in `LInfR3 (boxSetND e3 L)`:
  let driftFun : Fin 3 → R3 → ℂ := fun j x =>
    2 * (dirDeriv b j ψ x + Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ))
  have hdrift_c : ∀ j : Fin 3, Continuous (driftFun j) := fun j =>
    continuous_const.mul
      (((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (hψ_cd.continuous_fderiv (by norm_num))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner hA_cont))))
  have hdrift_bd : ∀ j : Fin 3, ∀ x ∈ boxSetND e3 L, ‖driftFun j x‖ ≤ 2 * (M_ψ + M_A) :=
    fun j x hx => by
      dsimp only [driftFun]
      rw [norm_mul, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) zero_le_two
      have h1 := (hψ_bds x).2.1 j
      have h2 : ‖Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ)‖ ≤ M_A := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hi : |⟪b j, A x⟫| ≤ M_A := by
          have := abs_real_inner_le_norm (b j) (A x)
          rw [b.orthonormal.1 j, one_mul] at this
          exact this.trans (hA_bd x (hsub_cl x hx))
        calc |σ| * |⟪b j, A x⟫| ≤ 1 * M_A := mul_le_mul hσ hi (abs_nonneg _) zero_le_one
          _ = M_A := one_mul _
      linarith
  have hdrift_sum_bd : ∀ x ∈ boxSetND e3 L,
      ∑ j : Fin 3, ‖driftFun j x‖ ≤ 2 * (M_ψ + 3 * M_A) := fun x hx => by
    have h1 : ∀ j : Fin 3, ‖driftFun j x‖ ≤ 2 * ‖dirDeriv b j ψ x‖ + 2 * M_A := fun j => by
      dsimp only [driftFun]; rw [norm_mul, Complex.norm_ofNat]
      have htri := norm_add_le (dirDeriv b j ψ x) (Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ))
      have h2 : ‖Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ)‖ ≤ M_A := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have hi : |⟪b j, A x⟫| ≤ M_A := by
          have := abs_real_inner_le_norm (b j) (A x)
          rw [b.orthonormal.1 j, one_mul] at this
          exact this.trans (hA_bd x (hsub_cl x hx))
        calc |σ| * |⟪b j, A x⟫| ≤ 1 * M_A := mul_le_mul hσ hi (abs_nonneg _) zero_le_one
          _ = M_A := one_mul _
      linarith
    calc ∑ j : Fin 3, ‖driftFun j x‖
        ≤ ∑ j : Fin 3, (2 * ‖dirDeriv b j ψ x‖ + 2 * M_A) := Finset.sum_le_sum fun j _ => h1 j
      _ = 2 * (∑ j : Fin 3, ‖dirDeriv b j ψ x‖) + 6 * M_A := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * M_ψ + 6 * M_A := by linarith [(hψ_bds x).2.2.1]
      _ = 2 * (M_ψ + 3 * M_A) := by ring
  let driftInf : Fin 3 → LInfR3 (boxSetND e3 L) := fun j =>
    MemLp.toLp (fun x => (boxSetND e3 L).indicator (driftFun j) x)
      (MemLp.of_bound ((hdrift_c j).aestronglyMeasurable.indicator hX) (2 * (M_ψ + M_A))
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · rw [Set.indicator_of_mem hx]; exact hdrift_bd j x hx
          · rw [Set.indicator_of_notMem hx, norm_zero]; positivity))
  have hpot_c : Continuous (magEffPot b A σ q ψ) := by
    unfold magEffPot
    have hlap_c : Continuous (laplacian ψ) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b ψ)]
      exact nnz_cont_finset_sum _ fun j _ => continuous_dirDeriv2 b j hψ_cd
    have hd_c : ∀ j : Fin 3, Continuous (dirDeriv b j ψ) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (hψ_cd.continuous_fderiv (by norm_num))
    have hdiv_c : Continuous (fun x => ∑ j : Fin 3, (dirDerivR e3 j (fun y => A y j) x : ℂ)) :=
      nnz_cont_finset_sum _ fun j _ =>
        Complex.continuous_ofReal.comp (continuous_dirDerivR e3 j (hA_c1 j))
    exact (((hlap_c.neg.sub (nnz_cont_finset_sum _ fun j _ => (hd_c j).pow 2)).sub
      (continuous_const.mul (nnz_cont_finset_sum _ fun j _ =>
        (Complex.continuous_ofReal.comp (continuous_const.inner hA_cont)).mul (hd_c j)))).add
      (Complex.continuous_ofReal.comp ((hA_cont.norm.pow 2).add hq_cont))).sub
      (continuous_const.mul hdiv_c)
  have hpot_bd : ∀ x ∈ boxSetND e3 L, ‖magEffPot b A σ q ψ x‖ ≤ M_pot := fun x hx => by
    unfold magEffPot
    have hcl := hsub_cl x hx
    have h1 : ‖-laplacian ψ x‖ ≤ M_ψ := by rw [norm_neg]; exact (hψ_bds x).2.2.2
    have h2 : ‖∑ j : Fin 3, (dirDeriv b j ψ x) ^ 2‖ ≤ M_ψ ^ 2 := by
      calc ‖∑ j : Fin 3, (dirDeriv b j ψ x) ^ 2‖
          ≤ ∑ j : Fin 3, ‖(dirDeriv b j ψ x) ^ 2‖ := norm_sum_le _ _
        _ = ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2 := by simp_rw [norm_pow]
        _ ≤ ∑ j : Fin 3, M_ψ * ‖dirDeriv b j ψ x‖ :=
            Finset.sum_le_sum fun j _ => by
              rw [sq]; exact mul_le_mul_of_nonneg_right ((hψ_bds x).2.1 j) (norm_nonneg _)
        _ = M_ψ * ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ := by rw [← Finset.mul_sum]
        _ ≤ M_ψ * M_ψ := mul_le_mul_of_nonneg_left (hψ_bds x).2.2.1 hMψ_nn
        _ = M_ψ ^ 2 := (sq M_ψ).symm
    have h3 : ‖2 * Complex.I * (σ : ℂ) *
          (∑ j : Fin 3, (⟪b j, A x⟫ : ℂ) * dirDeriv b j ψ x)‖ ≤ 2 * M_A * M_ψ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      have hsum3 : ‖∑ j : Fin 3, (⟪b j, A x⟫ : ℂ) * dirDeriv b j ψ x‖ ≤ M_A * M_ψ := by
        calc ‖∑ j : Fin 3, (⟪b j, A x⟫ : ℂ) * dirDeriv b j ψ x‖
            ≤ ∑ j : Fin 3, ‖(⟪b j, A x⟫ : ℂ) * dirDeriv b j ψ x‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin 3, M_A * ‖dirDeriv b j ψ x‖ :=
              Finset.sum_le_sum fun j _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have hi := abs_real_inner_le_norm (b j) (A x)
                rw [b.orthonormal.1 j, one_mul] at hi
                exact mul_le_mul_of_nonneg_right (hi.trans (hA_bd x hcl)) (norm_nonneg _)
          _ = M_A * ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ := by rw [← Finset.mul_sum]
          _ ≤ M_A * M_ψ := mul_le_mul_of_nonneg_left (hψ_bds x).2.2.1 hMA
      calc 2 * |σ| * ‖∑ j : Fin 3, (⟪b j, A x⟫ : ℂ) * dirDeriv b j ψ x‖
          ≤ 2 * 1 * (M_A * M_ψ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hσ zero_le_two) hsum3 (norm_nonneg _)
              (by positivity)
        _ = 2 * M_A * M_ψ := by ring
    have h4 : ‖((‖A x‖ ^ 2 + q x : ℝ) : ℂ)‖ ≤ M_A ^ 2 + M_q := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |‖A x‖ ^ 2 + q x| ≤ |‖A x‖ ^ 2| + |q x| := abs_add_le _ _
        _ = ‖A x‖ ^ 2 + |q x| := by rw [abs_of_nonneg (sq_nonneg _)]
        _ ≤ M_A ^ 2 + M_q :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hA_bd x hcl) 2) (hq_bd x hcl)
    have h5 : ‖Complex.I * (σ : ℂ) *
          (∑ j : Fin 3, (dirDerivR e3 j (fun y => A y j) x : ℂ))‖ ≤ M_div := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
      calc |σ| * |∑ j : Fin 3, dirDerivR e3 j (fun y => A y j) x|
          ≤ 1 * M_div := mul_le_mul hσ (hdiv_bd x hcl) (abs_nonneg _) zero_le_one
        _ = M_div := one_mul _
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3))
      h4)) h5)).trans_eq (by dsimp only [M_pot]; ring)
  let potInf : LInfR3 (boxSetND e3 L) :=
    MemLp.toLp (fun x => (boxSetND e3 L).indicator (magEffPot b A σ q ψ) x)
      (MemLp.of_bound (hpot_c.aestronglyMeasurable.indicator hX) M_pot
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · rw [Set.indicator_of_mem hx]; exact hpot_bd x hx
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact hMpot_nn))
  have hpotInf_norm : ‖potInf‖ ≤ M_pot := by
    dsimp only [potInf]
    rw [Lp.norm_toLp, eLpNorm_exponent_top (hpot_c.aestronglyMeasurable.indicator hX)]
    have hle := eLpNormEssSup_le_of_ae_bound (μ := volume.restrict (boxSetND e3 L))
      (f := (boxSetND e3 L).indicator (magEffPot b A σ q ψ)) (C := M_pot)
      (Eventually.of_forall fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx]; exact hpot_bd x hx
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact hMpot_nn)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (le_of_eq (ENNReal.toReal_ofReal hMpot_nn))
  -- Careful tighter drift bound: `∑_j ‖driftInf j‖ ≤ 2 * (M_ψ + 3 * M_A)`?
  -- Wait: `‖driftInf j‖ ≤ 2 * (sup_x ‖∂_j ψ‖ + M_A) ≤ 2 * (M_ψ + M_A)` so sum ≤ `6 M_ψ + 6 M_A`!
  -- Wait: tighten `driftFun j` bound using `sup_x ‖dirDeriv b j ψ x‖` OR keep `M_drift_j`!
  -- `‖dirDeriv b j ψ x‖ ≤ K_L * ∑_n |k_{n,j}| ∑_m ‖aHat m n‖`, whose sum over `j` is `≤ M_ψ`!
  have hdriftInf_sum : ∑ j : Fin 3, ‖driftInf j‖ ≤ 2 * (M_ψ + 3 * M_A) := by
    let α : Fin 3 → ℝ := fun j =>
      (Real.sqrt 2 * L_tor / Real.pi) *
        ∑ n ∈ M, |shiftedFreq L_tor n j| * ∑ m : Fin 3, ‖aHat m n‖
    have hα_nn : ∀ j : Fin 3, 0 ≤ α j := fun j => by
      dsimp only [α]; exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    have hα_sum : ∑ j : Fin 3, α j ≤ M_ψ := by
      dsimp only [α, M_ψ]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hrew : ∑ n ∈ M, ∑ j : Fin 3, |shiftedFreq L_tor n j| * ∑ m : Fin 3, ‖aHat m n‖ =
          ∑ n ∈ M, (∑ j : Fin 3, |shiftedFreq L_tor n j|) * ∑ m : Fin 3, ‖aHat m n‖ :=
        Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
      rw [hrew]
      refine (Finset.sum_le_sum fun n _ => ?_).trans hsum
      have hw : ∑ j : Fin 3, |shiftedFreq L_tor n j| ≤
          1 + (∑ k : Fin 3, |shiftedFreq L_tor n k|) +
            (∑ k : Fin 3, shiftedFreq L_tor n k ^ 2) := by
        have h2 : 0 ≤ ∑ k : Fin 3, shiftedFreq L_tor n k ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      exact mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hdj : ∀ j : Fin 3, ‖driftInf j‖ ≤ 2 * (α j + M_A) := fun j => by
      have hpw : ∀ x : R3, ‖(boxSetND e3 L).indicator (driftFun j) x‖ ≤ 2 * (α j + M_A) :=
        fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx]
          dsimp only [driftFun]; rw [norm_mul, Complex.norm_ofNat]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) zero_le_two
          have h1 : ‖dirDeriv b j ψ x‖ ≤ α j := by
            rw [dirDeriv_magTransportPhaseM]
            have hmode : ∀ n : Fin 3 → ℤ, ‖shiftedMode b L_tor n x‖ = 1 := fun n => by
              unfold shiftedMode; rw [mul_comm, ← Complex.ofReal_sum, Complex.norm_exp_ofReal_mul_I]
            calc ‖∑ n ∈ M, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
                    magTransportCoeff ζ b L_tor σ aHat n) * shiftedMode b L_tor n x‖
                ≤ ∑ n ∈ M, |shiftedFreq L_tor n j| * ‖magTransportCoeff ζ b L_tor σ aHat n‖ := by
                  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ => ?_)
                  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                    Real.norm_eq_abs, hmode n, mul_one]
              _ ≤ ∑ n ∈ M, |shiftedFreq L_tor n j| *
                    ((Real.sqrt 2 * L_tor / Real.pi) * ∑ m : Fin 3, ‖aHat m n‖) :=
                  Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
                    (norm_magTransportCoeff_le hL_tor hβ_ne hcdot him hσ aHat n) (abs_nonneg _)
              _ = α j := by
                  dsimp only [α]; rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => by ring
          have h2 : ‖Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ)‖ ≤ M_A := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
            have hi := abs_real_inner_le_norm (b j) (A x)
            rw [b.orthonormal.1 j, one_mul] at hi
            calc |σ| * |⟪b j, A x⟫| ≤ 1 * M_A :=
                mul_le_mul hσ (hi.trans (hA_bd x (hsub_cl x hx))) (abs_nonneg _) zero_le_one
              _ = M_A := one_mul _
          linarith
        · rw [Set.indicator_of_notMem hx, norm_zero]
          exact mul_nonneg zero_le_two (add_nonneg (hα_nn j) hMA)
      dsimp only [driftInf]
      rw [Lp.norm_toLp, eLpNorm_exponent_top ((hdrift_c j).aestronglyMeasurable.indicator hX)]
      have hle := eLpNormEssSup_le_of_ae_bound (μ := volume.restrict (boxSetND e3 L))
        (f := (boxSetND e3 L).indicator (driftFun j)) (C := 2 * (α j + M_A))
        (Eventually.of_forall hpw)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
        (le_of_eq (ENNReal.toReal_ofReal (by linarith [hα_nn j])))
    calc ∑ j : Fin 3, ‖driftInf j‖
        ≤ ∑ j : Fin 3, 2 * (α j + M_A) := Finset.sum_le_sum fun j _ => hdj j
      _ = 2 * (∑ j : Fin 3, α j) + 6 * M_A := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * M_ψ + 6 * M_A := by linarith
      _ = 2 * (M_ψ + 3 * M_A) := by ring
  have hcontr_cond : (∑ j : Fin 3, ‖driftInf j‖) * (L_tor + 1 / (2 * s)) +
      ‖potInf‖ * (L_tor / (2 * Real.pi * s)) ≤ 3 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hdriftInf_sum (by positivity : 0 ≤ L_tor + 1 / (2 * s))
    have h2 := mul_le_mul_of_nonneg_right hpotInf_norm
      (by positivity : 0 ≤ L_tor / (2 * Real.pi * s))
    dsimp only [L_tor, M_ψ, M_pot] at h1 h2 hsmall ⊢
    linarith
  obtain ⟨f, hf_eq, hf_norm, hr_norm⟩ :=
    exists_magFaddeev_fixedPoint hX driftInf potInf hcdot hadm hL_tor hcontr_cond
  set r : L2Torus3 := faddeevTorusOpG ζ b hadm hL_tor f
  have hr_bd : ‖r‖ ≤ 4 * L * M_pot / (Real.pi * s) := by
    calc ‖r‖ ≤ 2 * L_tor * ‖potInf‖ / (Real.pi * s) := hr_norm
      _ ≤ 2 * L_tor * M_pot / (Real.pi * s) := by gcongr
      _ = 4 * L * M_pot / (Real.pi * s) := by dsimp only [L_tor]; ring
  have hf_le : ‖f‖ ≤ 4 * M_pot :=
    hf_norm.trans (mul_le_mul_of_nonneg_left hpotInf_norm (by norm_num))
  have hrepr_r : ∀ n : Fin 3 → ℤ,
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n =
        (faddeevEigG ζ b L_tor n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n :=
    fun n => faddeevTorusOpG_repr hadm hL_tor f n
  have hrS_L2 : ∀ S : Finset (Fin 3 → ℤ),
      ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤ L_tor ^ 3 * ‖r‖ ^ 2 := fun S => by
    have hcont : Continuous (fun x : R3 => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) :=
      (contDiff_faddeevRemTrunc b L_tor r S).continuous.norm.pow 2
    have hbox_int : IntegrableOn (fun x => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)
        (boxSet b L_tor) volume := nnz_integrableOn_boxSet_of_continuous b hL_tor hcont
    calc ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2
        ≤ ∫ x in boxSet b L_tor, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 :=
          setIntegral_mono_set hbox_int (Eventually.of_forall fun _ => sq_nonneg _) hsub_ae
      _ = L_tor ^ 3 * ∑ n ∈ S, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 :=
          integral_boxSet_norm_sq_sum_shiftedMode b hL_tor _ S
      _ ≤ L_tor ^ 3 * ‖r‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sq_norm_mFourierBasis_repr_le r S) (by positivity)
  have hvol_box : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL,
      ENNReal.toReal_ofReal (by positivity)]
  -- Uniform-in-`S` `H¹(Q_L)` bound:
  have hvS_H1 : ∀ S : Finset (Fin 3 → ℤ),
      let vS : R3 → ℂ := fun x => cgoPlaneWave ζ x * Complex.exp (ψ x) *
        (1 + faddeevRemTrunc b L_tor r S x)
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤ W_mag := by
    intro S vS
    have hvS_cd : ContDiff ℝ 2 vS :=
      (((contDiff_cgoPlaneWave ζ).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ_cd)).mul
        (contDiff_const.add ((contDiff_faddeevRemTrunc b L_tor r S).of_le (by simp)))
    have hdrS_L2 : ∑ j : Fin 3,
        ∫ x in boxSetND e3 L, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 ≤
          L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 := by
      have hterm_j : ∀ j : Fin 3,
          ∫ x in boxSetND e3 L, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 ≤
            L_tor ^ 3 * ∑ n ∈ S,
              shiftedFreq L_tor n j ^ 2 *
                ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 := fun j => by
        have hfun : (fun x => ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) =
            fun x => ‖∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
              (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
              shiftedMode b L_tor n x‖ ^ 2 :=
          funext fun x => by rw [dirDeriv_faddeevRemTrunc]
        rw [hfun]
        have hcont : Continuous (fun x => ‖∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
            (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
            shiftedMode b L_tor n x‖ ^ 2) :=
          (nnz_cont_finset_sum S fun n _ =>
            continuous_const.mul (contDiff_shiftedMode b L_tor n).continuous).norm.pow 2
        calc ∫ x in boxSetND e3 L, _
            ≤ ∫ x in boxSet b L_tor, _ :=
              setIntegral_mono_set (nnz_integrableOn_boxSet_of_continuous b hL_tor hcont)
                (Eventually.of_forall fun _ => sq_nonneg _) hsub_ae
          _ = L_tor ^ 3 * ∑ n ∈ S,
                ‖Complex.I * (shiftedFreq L_tor n j : ℂ) *
                  (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 :=
              integral_boxSet_norm_sq_sum_shiftedMode b hL_tor _ S
          _ = L_tor ^ 3 * ∑ n ∈ S,
                shiftedFreq L_tor n j ^ 2 *
                  ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun n _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, mul_pow, sq_abs]
      calc ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2
          ≤ ∑ j : Fin 3, L_tor ^ 3 * ∑ n ∈ S,
              shiftedFreq L_tor n j ^ 2 *
                ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => hterm_j j
        _ = L_tor ^ 3 * ∑ n ∈ S, (∑ j : Fin 3, shiftedFreq L_tor n j ^ 2) *
              ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
        _ ≤ L_tor ^ 3 * ∑ n ∈ S, (L_tor + 1 / (2 * s)) ^ 2 *
              ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
            rw [hrepr_r n, norm_mul, norm_inv, mul_pow, inv_pow]
            have hrat := faddeevEigG_freq_ratio_le hcdot hadm hL_tor n
            have hrat_sq : (∑ j : Fin 3, shiftedFreq L_tor n j ^ 2) /
                ‖faddeevEigG ζ b L_tor n‖ ^ 2 ≤ (L_tor + 1 / (2 * s)) ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hrat 2
              rwa [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
            have hrew : (∑ j : Fin 3, shiftedFreq L_tor n j ^ 2) *
                ((‖faddeevEigG ζ b L_tor n‖ ^ 2)⁻¹ *
                  ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2) =
                ((∑ j : Fin 3, shiftedFreq L_tor n j ^ 2) / ‖faddeevEigG ζ b L_tor n‖ ^ 2) *
                  ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2 := by ring
            rw [hrew]; exact mul_le_mul_of_nonneg_right hrat_sq (sq_nonneg _)
        _ = L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 *
              ∑ n ∈ S, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring
        _ ≤ L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * ‖f‖ ^ 2 := by
            gcongr; exact sum_sq_norm_mFourierBasis_repr_le f S
        _ ≤ L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 := by gcongr
    have hv_cont : Continuous (fun x => ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) :=
      (hvS_cd.continuous.norm.pow 2).add (nnz_cont_finset_sum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hvS_cd.continuous_fderiv (by norm_num))).norm.pow 2)
    have hrS_cont : Continuous (fun x => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) :=
      (contDiff_faddeevRemTrunc b L_tor r S).continuous.norm.pow 2
    have hdrS_cont : ∀ j : Fin 3,
        Continuous (fun x => ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := fun j =>
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        ((contDiff_faddeevRemTrunc b L_tor r S).continuous_fderiv (by simp))).norm.pow 2
    have hterm1_c : Continuous
        (fun x => (1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)) :=
      continuous_const.mul (continuous_const.add hrS_cont)
    have hterm2_c : Continuous
        (fun x => ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) :=
      nnz_cont_finset_sum _ fun j _ => hdrS_cont j
    have hbig_c : Continuous (fun x => 2 * E_β ^ 2 * E_ψ ^ 2 *
        ((1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
          ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2)) :=
      continuous_const.mul (hterm1_c.add hterm2_c)
    refine Real.sqrt_le_sqrt ?_
    calc ∫ x in boxSetND e3 L, (‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2)
        ≤ ∫ x in boxSetND e3 L, 2 * E_β ^ 2 * E_ψ ^ 2 *
            ((1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
              ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) :=
          setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L hv_cont)
            (integrableOn_boxSetND_of_continuousR e3 L hbig_c) hX fun x hx =>
            nnz_magCGO_pt_v_bound hL hMψ_nn hcdot him hψ_cd (fun y => (hψ_bds y).1)
              (fun k y => (hψ_bds y).2.1 k) L_tor r S hx
      _ = 2 * E_β ^ 2 * E_ψ ^ 2 *
            ((1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2) *
                (L ^ 3 + ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
              ∑ j : Fin 3,
                ∫ x in boxSetND e3 L, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := by
          rw [integral_const_mul,
            integral_add (integrableOn_boxSetND_of_continuousR e3 L hterm1_c)
              (integrableOn_boxSetND_of_continuousR e3 L hterm2_c),
            integral_const_mul,
            integral_add (integrableOn_boxSetND_of_continuousR e3 L
              (f := fun _ => (1 : ℝ)) continuous_const)
              (integrableOn_boxSetND_of_continuousR e3 L hrS_cont),
            hvol_box,
            nnz_integral_finset_sum _ fun j _ =>
              integrableOn_boxSetND_of_continuousR e3 L (hdrS_cont j)]
      _ ≤ 2 * E_β ^ 2 * E_ψ ^ 2 *
            ((1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2) *
                (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2) +
              L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2) := by
          have hr2 : ‖r‖ ^ 2 ≤ (4 * L * M_pot / (Real.pi * s)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hr_bd 2
          have h1 : ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤
              L_tor ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2 :=
            (hrS_L2 S).trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
          have hE : 0 ≤ 2 * E_β ^ 2 * E_ψ ^ 2 := by positivity
          have hB : 0 ≤ 1 + 8 * |β| ^ 2 + 12 * M_ψ ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hB) hdrS_L2) hE
  -- PDE residual bound for every `S`: split `magSchrodOpC A σ q vS = fourierErrS + transportErrS`!
  let PS : L2Torus3 → Finset (Fin 3 → ℤ) → L2Torus3 := fun g S =>
    ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) •
      UnitAddTorus.mFourierBasis (d := Fin 3) n
  let gGrad : Fin 3 → L2Torus3 := fun j => faddeevGradOpG ζ b j hcdot hadm hL_tor f
  let B_S : Finset (Fin 3 → ℤ) → ℝ := fun S =>
    Real.sqrt (5 * E_β ^ 2 * E_ψ ^ 2 * L_tor ^ 3 *
      (‖PS f S - f‖ ^ 2 + M_pot ^ 2 * ‖PS r S - r‖ ^ 2 +
        (2 * (M_ψ + M_A)) ^ 2 * ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2))
  have hPS_tendsto : ∀ g : L2Torus3, Tendsto (fun S => ‖PS g S - g‖) atTop (𝓝 0) := fun g =>
    tendsto_iff_norm_sub_tendsto_zero.mp ((UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr g)
  have hBS_tendsto : Tendsto B_S atTop (𝓝 0) := by
    have h1 : Tendsto (fun S => ‖PS f S - f‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hPS_tendsto f).pow 2
    have h2 : Tendsto (fun S => M_pot ^ 2 * ‖PS r S - r‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((hPS_tendsto r).pow 2).const_mul (M_pot ^ 2)
    have h3 : Tendsto (fun S => ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2) atTop (𝓝 0) := by
      simp only [Fin.sum_univ_three]
      simpa using (((hPS_tendsto (gGrad 0)).pow 2).add ((hPS_tendsto (gGrad 1)).pow 2)).add
        ((hPS_tendsto (gGrad 2)).pow 2)
    have h4 : Tendsto (fun S => 5 * E_β ^ 2 * E_ψ ^ 2 * L_tor ^ 3 *
        (‖PS f S - f‖ ^ 2 + M_pot ^ 2 * ‖PS r S - r‖ ^ 2 +
          (2 * (M_ψ + M_A)) ^ 2 * ∑ j : Fin 3, ‖PS (gGrad j) S - gGrad j‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ((h1.add h2).add (h3.const_mul ((2 * (M_ψ + M_A)) ^ 2))).const_mul
        (5 * E_β ^ 2 * E_ψ ^ 2 * L_tor ^ 3)
    have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
    rwa [Real.sqrt_zero] at h5
  -- Residual inequality via Minkowski `√(∫ ‖a + b‖²) ≤ √(∫ ‖a‖²) + √(∫ ‖b‖²)`:
  have hf_ae : (f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => (∑ j : Fin 3, torusContrastFun 1 (driftInf j) b L_tor τ * gGrad j τ) +
        torusContrastFun 1 (-potInf) b L_tor τ * r τ +
        conj (halfPhase b L_tor (torusToBox b L_tor τ)) *
          torusContrastFun 1 (-potInf) b L_tor τ := by
    have hadd1 := Lp.coeFn_add (magFaddeevIterOp ζ b hX driftInf potInf hcdot hadm hL_tor f)
      (torusSource 1 hX (-potInf) b hL_tor)
    have hadd2 := Lp.coeFn_add
      (∑ j : Fin 3, torusContrastMulCLM 1 hX (driftInf j) b hL_tor (gGrad j))
      (torusContrastMulCLM 1 hX (-potInf) b hL_tor r)
    have hsum_j := nnz_Lp_coeFn_finset_sum (Finset.univ : Finset (Fin 3))
      (fun j => torusContrastMulCLM 1 hX (driftInf j) b hL_tor (gGrad j))
    have hmul_j : ∀ j : Fin 3,
        (torusContrastMulCLM 1 hX (driftInf j) b hL_tor (gGrad j) :
            UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
          fun τ => torusContrastFun 1 (driftInf j) b L_tor τ * gGrad j τ := fun j =>
      torusContrastMulCLM_coeFn 1 hX (driftInf j) b hL_tor (gGrad j)
    have hmul_p := torusContrastMulCLM_coeFn 1 hX (-potInf) b hL_tor r
    have hsrc : (torusSource 1 hX (-potInf) b hL_tor : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
        fun τ => conj (halfPhase b L_tor (torusToBox b L_tor τ)) *
          torusContrastFun 1 (-potInf) b L_tor τ := by
      unfold torusSource; exact MemLp.coeFn_toLp _
    filter_upwards [hadd1, hadd2, hsum_j, hmul_j 0, hmul_j 1, hmul_j 2, hmul_p, hsrc] with
      τ h1 h2 hsj hm0 hm1 hm2 hmp hsr
    have hf_τ : (f : UnitAddTorus (Fin 3) → ℂ) τ =
        (magFaddeevIterOp ζ b hX driftInf potInf hcdot hadm hL_tor f +
          torusSource 1 hX (-potInf) b hL_tor : L2Torus3) τ :=
      congrFun (congrArg (fun g : L2Torus3 => (g : UnitAddTorus (Fin 3) → ℂ)) hf_eq) τ
    rw [hf_τ, h1]
    simp only [Pi.add_apply]
    have hiter_eq : (magFaddeevIterOp ζ b hX driftInf potInf hcdot hadm hL_tor f : L2Torus3) =
        (∑ j : Fin 3, torusContrastMulCLM 1 hX (driftInf j) b hL_tor (gGrad j)) +
          torusContrastMulCLM 1 hX (-potInf) b hL_tor r := by
      unfold magFaddeevIterOp
      simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply]; rfl
    rw [hiter_eq, h2]; simp only [Pi.add_apply]
    rw [hsj, hmp, hsr]
    congr 2; simp only [Fin.sum_univ_three, hm0, hm1, hm2]
  have hpull_ae : ∀ (F : R3 → ℂ) (hFc : Continuous F) (FInf : LInfR3 (boxSetND e3 L)),
      (FInf : R3 → ℂ) =ᵐ[volume.restrict (boxSetND e3 L)] F →
      ∀ᵐ τ ∂torusMeasure3, torusToBox b L_tor τ ∈ boxSetND e3 L →
        torusContrastFun 1 FInf b L_tor τ = F (torusToBox b L_tor τ) := by
    intro F _ FInf hFae
    have hbox : ∀ᵐ x ∂((volume : Measure R3).restrict (boxSet b L_tor)),
        x ∈ boxSetND e3 L → (FInf : R3 → ℂ) x = F x := by
      rw [ae_restrict_iff' (measurableSet_boxSet b L_tor)]
      have h1 := (ae_restrict_iff' hX).mp hFae
      filter_upwards [h1] with x hx _ hmem; exact hx hmem
    have hmap : ∀ᵐ x ∂(Measure.map (torusToBox b L_tor) torusMeasure3),
        x ∈ boxSetND e3 L → (FInf : R3 → ℂ) x = F x := by
      rw [map_torusToBox_eq b hL_tor]; exact Measure.ae_smul_measure hbox _
    filter_upwards [ae_of_ae_map (measurable_torusToBox b L_tor).aemeasurable hmap] with τ hτ hmem
    unfold torusContrastFun; rw [Set.indicator_of_mem hmem, hτ hmem]; simp
  have hdrift_tor_ae : ∀ j : Fin 3, ∀ᵐ τ ∂torusMeasure3,
      torusToBox b L_tor τ ∈ boxSetND e3 L →
        torusContrastFun 1 (driftInf j) b L_tor τ = driftFun j (torusToBox b L_tor τ) := fun j =>
    hpull_ae (driftFun j) (hdrift_c j) (driftInf j) (by
      filter_upwards [MemLp.coeFn_toLp (f := fun x => (boxSetND e3 L).indicator (driftFun j) x) _,
        ae_restrict_mem hX] with x hx hmem; rw [hx, Set.indicator_of_mem hmem])
  have hpot_tor_ae : ∀ᵐ τ ∂torusMeasure3,
      torusToBox b L_tor τ ∈ boxSetND e3 L →
        torusContrastFun 1 (-potInf) b L_tor τ = -magEffPot b A σ q ψ (torusToBox b L_tor τ) :=
    hpull_ae (fun x => -magEffPot b A σ q ψ x) hpot_c.neg (-potInf) (by
      filter_upwards [Lp.coeFn_neg potInf,
        MemLp.coeFn_toLp (f := fun x => (boxSetND e3 L).indicator (magEffPot b A σ q ψ) x) _,
        ae_restrict_mem hX] with x hneg hx hmem
      simp only [Pi.neg_apply] at hneg; rw [hneg, hx, Set.indicator_of_mem hmem])
  refine ⟨r, hr_bd, hrS_L2, hvS_H1, B_S, hBS_tendsto, fun S => ?_⟩
  intro vS
  set rS := faddeevRemTrunc b L_tor r S
  have hrS_cd : ContDiff ℝ 2 rS := (contDiff_faddeevRemTrunc b L_tor r S).of_le (by simp)
  -- Split `magSchrodOpC A σ q vS x = fourierRes x + transpRes x`:
  set fourierRes : R3 → ℂ := fun x =>
    cgoPlaneWave ζ x * Complex.exp (ψ x) *
      ((-laplacian rS x - 2 * Complex.I * (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j rS x)) -
        (∑ j : Fin 3, driftFun j x * dirDeriv b j rS x) +
        magEffPot b A σ q ψ x * (1 + rS x))
  set transpRes : R3 → ℂ := fun x =>
    cgoPlaneWave ζ x * Complex.exp (ψ x) *
      (2 * ((σ : ℂ) * (∑ j : Fin 3, evalR ζ (b j) *
        ((⟪b j, A x⟫ : ℂ) - magPotTruncM b L_tor aHat M j x))) * (1 + rS x))
  have hop_split : ∀ x : R3, magSchrodOpC A σ q vS x = fourierRes x + transpRes x := fun x => by
    rw [magSchrodOpC_cgo_exp_phase hcdot b A σ q hψ_cd hrS_cd x]
    have htr := magTransportPhaseM_solves_transport hL_tor hβ_ne him σ aHat M x
    have hsub : (σ : ℂ) * (∑ j : Fin 3, evalR ζ (b j) * (⟪b j, A x⟫ : ℂ)) -
          Complex.I * (∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j ψ x) =
        (σ : ℂ) * (∑ j : Fin 3, evalR ζ (b j) *
          ((⟪b j, A x⟫ : ℂ) - magPotTruncM b L_tor aHat M j x)) := by
      rw [htr, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hdrift_eq : 2 * (∑ j : Fin 3, (dirDeriv b j ψ x + Complex.I * (σ : ℂ) * (⟪b j, A x⟫ : ℂ)) *
          dirDeriv b j rS x) = ∑ j : Fin 3, driftFun j x * dirDeriv b j rS x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp only [driftFun]; ring
    dsimp only [fourierRes, transpRes, rS, ψ]
    rw [hsub, hdrift_eq]; ring
  have htr_c : Continuous transpRes := by
    have htrunc_c : ∀ j : Fin 3, Continuous (magPotTruncM b L_tor aHat M j) := fun j =>
      nnz_cont_finset_sum M fun n _ =>
        continuous_const.mul (contDiff_shiftedMode b L_tor n).continuous
    exact (((contDiff_cgoPlaneWave ζ).continuous.mul
      (Complex.continuous_exp.comp hψ_cd.continuous)).mul
      ((continuous_const.mul (continuous_const.mul (nnz_cont_finset_sum _ fun j _ =>
        continuous_const.mul ((Complex.continuous_ofReal.comp
          (continuous_const.inner hA_cont)).sub (htrunc_c j))))).mul
        (continuous_const.add hrS_cd.continuous)))
  have hfr_c : Continuous fourierRes := by
    have hmain_c : Continuous (fun x => -laplacian rS x -
        2 * Complex.I * ∑ j : Fin 3, evalR ζ (b j) * dirDeriv b j rS x) := by
      rw [funext (neg_laplacian_faddeevRemTrunc hcdot b L_tor r S)]
      exact nnz_cont_finset_sum S fun n _ =>
        continuous_const.mul (contDiff_shiftedMode b L_tor n).continuous
    exact ((contDiff_cgoPlaneWave ζ).continuous.mul
      (Complex.continuous_exp.comp hψ_cd.continuous)).mul
      ((hmain_c.sub (nnz_cont_finset_sum _ fun j _ =>
        (hdrift_c j).mul ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
          (hrS_cd.continuous_fderiv (by norm_num))))).add
        (hpot_c.mul (continuous_const.add hrS_cd.continuous)))
  have hmink : Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A σ q vS x‖ ^ 2) ≤
      Real.sqrt (∫ x in boxSetND e3 L, ‖fourierRes x‖ ^ 2) +
        Real.sqrt (∫ x in boxSetND e3 L, ‖transpRes x‖ ^ 2) :=
    nnz_box_L2_minkowski hfr_c htr_c hop_split
  -- Part A: Bound `√(∫ ‖transpRes‖²) ≤ 12 √2 |β| E_β E_ψ √(2 (L³ + L_tor³ ‖r‖²)) * δ_M`:
  have htransp_bd : Real.sqrt (∫ x in boxSetND e3 L, ‖transpRes x‖ ^ 2) ≤
      12 * Real.sqrt 2 * |β| * E_β * E_ψ * Real.sqrt (2 * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2)) * δ_M := by
    have hpt : ∀ x ∈ boxSetND e3 L, ‖transpRes x‖ ^ 2 ≤
        (12 * Real.sqrt 2 * |β| * E_β * E_ψ * δ_M) ^ 2 * (2 * (1 + ‖rS x‖ ^ 2)) := fun x hx => by
      dsimp only [transpRes]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs]
      have hpw : ‖cgoPlaneWave ζ x‖ ≤ E_β := norm_cgoPlaneWave_le_on_boxSetND hL him hx
      have heψ : ‖Complex.exp (ψ x)‖ ≤ E_ψ := by
        rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ_bds x).1)
      have hsum_le : ‖∑ j : Fin 3, evalR ζ (b j) *
            ((⟪b j, A x⟫ : ℂ) - magPotTruncM b L_tor aHat M j x)‖ ≤
          3 * Real.sqrt 2 * |β| * δ_M := by
        calc ‖∑ j : Fin 3, evalR ζ (b j) *
              ((⟪b j, A x⟫ : ℂ) - magPotTruncM b L_tor aHat M j x)‖
            ≤ ∑ j : Fin 3, ‖evalR ζ (b j)‖ *
                ‖(⟪b j, A x⟫ : ℂ) - magPotTruncM b L_tor aHat M j x‖ :=
              (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
          _ ≤ ∑ _j : Fin 3, (Real.sqrt 2 * |β|) * δ_M :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul (norm_evalR_le_sqrt_two_abs_beta hcdot him j)
                  (happrox j x hx) (norm_nonneg _) (by positivity)
          _ = 3 * Real.sqrt 2 * |β| * δ_M := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hpref : ‖cgoPlaneWave ζ x‖ * ‖Complex.exp (ψ x)‖ *
            (2 * (|σ| * ‖∑ j : Fin 3, evalR ζ (b j) *
              ((⟪b j, A x⟫ : ℂ) - magPotTruncM b L_tor aHat M j x)‖)) ≤
          12 * Real.sqrt 2 * |β| * E_β * E_ψ * δ_M := by
        have h1 : |σ| * ‖∑ j : Fin 3, evalR ζ (b j) *
              ((⟪b j, A x⟫ : ℂ) - magPotTruncM b L_tor aHat M j x)‖ ≤
            3 * Real.sqrt 2 * |β| * δ_M :=
          (mul_le_mul hσ hsum_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h2 : ‖cgoPlaneWave ζ x‖ * ‖Complex.exp (ψ x)‖ ≤ E_β * E_ψ :=
          mul_le_mul hpw heψ (norm_nonneg _) (by positivity)
        have h3 := mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 zero_le_two) (by positivity)
          (by positivity)
        linarith [show E_β * E_ψ * (2 * (3 * Real.sqrt 2 * |β| * δ_M)) =
          6 * Real.sqrt 2 * |β| * E_β * E_ψ * δ_M by ring,
          show 0 ≤ 6 * Real.sqrt 2 * |β| * E_β * E_ψ * δ_M by positivity]
      have h1r : ‖(1 : ℂ) + rS x‖ ^ 2 ≤ 2 * (1 + ‖rS x‖ ^ 2) := nnz_norm_one_add_sq (rS x)
      rw [← mul_assoc, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hpref 2) h1r (sq_nonneg _) (by positivity)
    have hint_le : ∫ x in boxSetND e3 L, ‖transpRes x‖ ^ 2 ≤
        (12 * Real.sqrt 2 * |β| * E_β * E_ψ * δ_M) ^ 2 * (2 * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2)) := by
      calc ∫ x in boxSetND e3 L, ‖transpRes x‖ ^ 2
          ≤ ∫ x in boxSetND e3 L, (12 * Real.sqrt 2 * |β| * E_β * E_ψ * δ_M) ^ 2 *
              (2 * (1 + ‖rS x‖ ^ 2)) :=
            setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L (htr_c.norm.pow 2))
              (integrableOn_boxSetND_of_continuousR e3 L
                (continuous_const.mul (continuous_const.mul
                  (continuous_const.add (hrS_cd.continuous.norm.pow 2))))) hX hpt
        _ = (12 * Real.sqrt 2 * |β| * E_β * E_ψ * δ_M) ^ 2 *
              (2 * (L ^ 3 + ∫ x in boxSetND e3 L, ‖rS x‖ ^ 2)) := by
            have hI1' : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND e3 L) volume :=
              integrableOn_boxSetND_of_continuousR e3 L continuous_const
            have hI2' : IntegrableOn (fun x => ‖rS x‖ ^ 2) (boxSetND e3 L) volume :=
              integrableOn_boxSetND_of_continuousR e3 L (hrS_cd.continuous.norm.pow 2)
            rw [integral_const_mul, integral_const_mul, integral_add hI1' hI2', hvol_box]
        _ ≤ _ := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hrS_L2 S)) zero_le_two) (sq_nonneg _)
    calc Real.sqrt (∫ x in boxSetND e3 L, ‖transpRes x‖ ^ 2)
        ≤ Real.sqrt ((12 * Real.sqrt 2 * |β| * E_β * E_ψ * δ_M) ^ 2 *
            (2 * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2))) := Real.sqrt_le_sqrt hint_le
      _ = 12 * Real.sqrt 2 * |β| * E_β * E_ψ * δ_M *
            Real.sqrt (2 * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ = _ := by ring
  -- Part B: Bound `√(∫ ‖fourierRes‖²) ≤ B_S S` via `nnz_magFaddeev_fourierRes_L2_bound`!
  have hfres_bd : Real.sqrt (∫ x in boxSetND e3 L, ‖fourierRes x‖ ^ 2) ≤ B_S S :=
    nnz_magFaddeev_fourierRes_L2_bound hL hMA hMψ_nn hMpot_nn hcdot hadm him
      (fun x => (hψ_bds x).1) hdrift_bd hpot_bd hrepr_r hf_ae hdrift_tor_ae hpot_tor_ae S hfr_c
  linarith

/-- Elementary complex exponential perturbation bound `‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖`. -/
lemma norm_complex_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hftc : Complex.exp z - 1 = ∫ t in (0 : ℝ)..(1 : ℝ), z * Complex.exp ((t : ℂ) * z) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
        -- Use chain rule directly via `HasDerivAt.comp`:
      have h3 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z))
          (Complex.exp ((t : ℂ) * z) * z) t := h1.cexp
      exact h3.congr_deriv (mul_comm _ _)
    have hint : IntervalIntegrable (fun t : ℝ => z * Complex.exp ((t : ℂ) * z)) volume 0 1 :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa [Complex.ofReal_one, Complex.ofReal_zero] using h.symm
  rw [hftc]
  have hbd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
    calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
      _ = |t| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = t * ‖z‖ := by rw [abs_of_pos ht.1]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z‖ * Real.exp ‖z‖) fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact hbd t ht
  simpa using hle

private lemma nnz_norm_embH1Mag_eq {L : ℝ} (hL : 0 < L) {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) :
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
      nnz_cont_finset_sum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (hre1.continuous_fderiv (by simp))).pow 2
    have hc_gi : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (w y).im) x j) ^ 2) :=
      nnz_cont_finset_sum _ fun j _ =>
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

private lemma nnz_conj_H1_norm_sq {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) (x : R3) :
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

private lemma nnz_fourier_rem_bound
    {L M_q ε_A s M_ψ M_pot : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) (hεA : 0 ≤ ε_A) (hs : 0 < s)
    (_hMψ : 0 ≤ M_ψ) (hMp : 0 ≤ M_pot) (ξ : R3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    {ψ₁ ψ₂ : R3 → ℂ} (hψ1_c : Continuous ψ₁) (hψ2_c : Continuous ψ₂)
    (hψ_sum_bd : ∀ x : R3, ‖ψ₁ x + ψ₂ x‖ ≤ 2 * M_ψ)
    (hψ_add_le : ∀ x : R3, ‖ψ₁ x + ψ₂ x‖ ≤
      ((2 * L) * ‖ξ‖ / (Real.pi * s)) * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A)
    (r₁ r₂ : L2Torus3) (S : Finset (Fin 3 → ℤ))
    (hr1_bd : ‖r₁‖ ≤ 4 * L * M_pot / (Real.pi * s))
    (hr2_bd : ‖r₂‖ ≤ 4 * L * M_pot / (Real.pi * s))
    (hr2_1 : ‖r₂‖ ≤ 1)
    (hr1_L2 : ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b (2 * L) r₁ S x‖ ^ 2 ≤
      (2 * L) ^ 3 * ‖r₁‖ ^ 2)
    (hr2_L2 : ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b (2 * L) r₂ S x‖ ^ 2 ≤
      (2 * L) ^ 3 * ‖r₂‖ ^ 2) :
    ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
        ((q₁ x - q₂ x : ℝ) : ℂ) *
        ((Complex.exp (ψ₁ x + ψ₂ x) - 1) +
          Complex.exp (ψ₁ x + ψ₂ x) *
            (faddeevRemTrunc b (2 * L) r₁ S x + faddeevRemTrunc b (2 * L) r₂ S x +
              faddeevRemTrunc b (2 * L) r₁ S x * faddeevRemTrunc b (2 * L) r₂ S x))‖ ≤
      (4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * (Real.exp M_ψ) ^ 2 * ‖ξ‖ +
        112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) / (Real.pi * s) := by
  set L_tor : ℝ := 2 * L
  set E_ψ : ℝ := Real.exp M_ψ
  set r1S := faddeevRemTrunc b L_tor r₁ S
  set r2S := faddeevRemTrunc b L_tor r₂ S
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hsub_cl : ∀ x ∈ boxSetND e3 L, x ∈ closedBox3 L :=
    fun _ hx => boxSetND_subset_closedBox3 L hx
  have hqdiff_c : Continuous (fun x => ((q₁ x - q₂ x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hq₁_c.sub hq₂_c)
  have hr1S_c : Continuous r1S := (contDiff_faddeevRemTrunc b L_tor r₁ S).continuous
  have hr2S_c : Continuous r2S := (contDiff_faddeevRemTrunc b L_tor r₂ S).continuous
  have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have heψ_c : Continuous (fun x : R3 => Complex.exp (ψ₁ x + ψ₂ x)) :=
    Complex.continuous_exp.comp (hψ1_c.add hψ2_c)
  have hvol : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL,
      ENNReal.toReal_ofReal (by positivity)]
  have hEψ2_eq : E_ψ ^ 2 = Real.exp (2 * M_ψ) := by
    dsimp only [E_ψ]; rw [← Real.exp_nat_mul]; push_cast; ring
  have hphase_err : ∀ x : R3, ‖Complex.exp (ψ₁ x + ψ₂ x) - 1‖ ≤
      (L_tor * ‖ξ‖ / (Real.pi * s)) * (Real.sqrt 2 * L_tor / Real.pi + 1) * ε_A * E_ψ ^ 2 :=
    fun x => by
      have h1 := norm_complex_exp_sub_one_le (ψ₁ x + ψ₂ x)
      have h3 : Real.exp ‖ψ₁ x + ψ₂ x‖ ≤ E_ψ ^ 2 := by
        rw [hEψ2_eq]; exact Real.exp_le_exp.mpr (hψ_sum_bd x)
      exact h1.trans (mul_le_mul (hψ_add_le x) h3 (Real.exp_pos _).le (by positivity))
  have heψ_bd : ∀ x : R3, ‖Complex.exp (ψ₁ x + ψ₂ x)‖ ≤ E_ψ ^ 2 := fun x => by
    rw [Complex.norm_exp, hEψ2_eq]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ_sum_bd x))
  have hcs1 : ∀ (g : R3 → ℂ), Continuous g →
      ∫ x in boxSetND e3 L, ‖g x‖ ≤
        Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := fun g hg => by
    have hcs := sq_integral_mul_le_boxSetND e3 L (f := fun _ => (1 : ℝ)) continuous_const hg.norm
    simp only [one_mul, one_pow, hvol] at hcs
    have hnn : 0 ≤ ∫ x in boxSetND e3 L, ‖g x‖ :=
      setIntegral_nonneg hX fun _ _ => norm_nonneg _
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  have hcs2 : ∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖ ≤
      Real.sqrt (∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2) := by
    have hcs := sq_integral_mul_le_boxSetND e3 L hr1S_c.norm hr2S_c.norm
    have hnn : 0 ≤ ∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖ :=
      setIntegral_nonneg hX fun _ _ => by positivity
    rw [← Real.sqrt_mul (setIntegral_nonneg hX fun _ _ => sq_nonneg _), ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  have hLL : Real.sqrt (L ^ 3) * Real.sqrt (L_tor ^ 3) ≤ 3 * L ^ 3 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : L ^ 3 * L_tor ^ 3 = 8 * (L ^ 3) ^ 2 := by dsimp only [L_tor]; ring
    rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have hsq8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [pow_pos hL 3]
  set P_err : ℝ :=
    (L_tor * ‖ξ‖ / (Real.pi * s)) * (Real.sqrt 2 * L_tor / Real.pi + 1) * ε_A * E_ψ ^ 2
  have hpt : ∀ x ∈ boxSetND e3 L,
      ‖Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) *
        ((Complex.exp (ψ₁ x + ψ₂ x) - 1) +
          Complex.exp (ψ₁ x + ψ₂ x) * (r1S x + r2S x + r1S x * r2S x))‖ ≤
      2 * M_q * (P_err + E_ψ ^ 2 * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖)) := fun x hx => by
    rw [norm_mul, norm_mul]
    have he1 : ‖Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hqd : ‖((q₁ x - q₂ x : ℝ) : ℂ)‖ ≤ 2 * M_q := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hq₁_b x (hsub_cl x hx), hq₂_b x (hsub_cl x hx)])
    have htr : ‖r1S x + r2S x + r1S x * r2S x‖ ≤ ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖ := by
      have h1 := norm_add_le (r1S x + r2S x) (r1S x * r2S x)
      have h2 := norm_add_le (r1S x) (r2S x)
      rw [norm_mul] at h1; linarith
    have hbr : ‖(Complex.exp (ψ₁ x + ψ₂ x) - 1) +
          Complex.exp (ψ₁ x + ψ₂ x) * (r1S x + r2S x + r1S x * r2S x)‖ ≤
        P_err + E_ψ ^ 2 * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) := by
      refine (norm_add_le _ _).trans (add_le_add (hphase_err x) ?_)
      rw [norm_mul]
      exact mul_le_mul (heψ_bd x) htr (norm_nonneg _) (by positivity)
    rw [he1, one_mul]
    exact mul_le_mul hqd hbr (norm_nonneg _) (by positivity)
  have hsqrt_r1 : Real.sqrt (∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2) ≤
      Real.sqrt (L_tor ^ 3) * ‖r₁‖ :=
    (Real.sqrt_le_sqrt hr1_L2).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)])
  have hsqrt_r2 : Real.sqrt (∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2) ≤
      Real.sqrt (L_tor ^ 3) * ‖r₂‖ :=
    (Real.sqrt_le_sqrt hr2_L2).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)])
  have hb1 : ∫ x in boxSetND e3 L, ‖r1S x‖ ≤ 3 * L ^ 3 * ‖r₁‖ :=
    calc ∫ x in boxSetND e3 L, ‖r1S x‖
        ≤ Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2) := hcs1 r1S hr1S_c
      _ ≤ Real.sqrt (L ^ 3) * (Real.sqrt (L_tor ^ 3) * ‖r₁‖) := by gcongr
      _ = (Real.sqrt (L ^ 3) * Real.sqrt (L_tor ^ 3)) * ‖r₁‖ := by ring
      _ ≤ 3 * L ^ 3 * ‖r₁‖ := mul_le_mul_of_nonneg_right hLL (norm_nonneg _)
  have hb2 : ∫ x in boxSetND e3 L, ‖r2S x‖ ≤ 3 * L ^ 3 * ‖r₂‖ :=
    calc ∫ x in boxSetND e3 L, ‖r2S x‖
        ≤ Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2) := hcs1 r2S hr2S_c
      _ ≤ Real.sqrt (L ^ 3) * (Real.sqrt (L_tor ^ 3) * ‖r₂‖) := by gcongr
      _ = (Real.sqrt (L ^ 3) * Real.sqrt (L_tor ^ 3)) * ‖r₂‖ := by ring
      _ ≤ 3 * L ^ 3 * ‖r₂‖ := mul_le_mul_of_nonneg_right hLL (norm_nonneg _)
  have hb3 : ∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖ ≤ L_tor ^ 3 * (‖r₁‖ * ‖r₂‖) :=
    calc ∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖
        ≤ Real.sqrt (∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2) *
            Real.sqrt (∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2) := hcs2
      _ ≤ (Real.sqrt (L_tor ^ 3) * ‖r₁‖) * (Real.sqrt (L_tor ^ 3) * ‖r₂‖) :=
          mul_le_mul hsqrt_r1 hsqrt_r2 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt (L_tor ^ 3)) ^ 2 * (‖r₁‖ * ‖r₂‖) := by ring
      _ = L_tor ^ 3 * (‖r₁‖ * ‖r₂‖) := by rw [Real.sq_sqrt (by positivity)]
  have hI_p : IntegrableOn (fun _ : R3 => P_err) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L continuous_const
  have hI_1 : IntegrableOn (fun x => ‖r1S x‖) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L hr1S_c.norm
  have hI_2 : IntegrableOn (fun x => ‖r2S x‖) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L hr2S_c.norm
  have hI_3 : IntegrableOn (fun x => ‖r1S x‖ * ‖r2S x‖) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L (hr1S_c.norm.mul hr2S_c.norm)
  have hI_12 : IntegrableOn (fun x => ‖r1S x‖ + ‖r2S x‖) (boxSetND e3 L) volume :=
    hI_1.add hI_2
  have hI_123 : IntegrableOn (fun x => ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖)
      (boxSetND e3 L) volume := hI_12.add hI_3
  have hI_sum : IntegrableOn (fun x => E_ψ ^ 2 * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖))
      (boxSetND e3 L) volume := hI_123.const_mul (E_ψ ^ 2)
  have hI_rhs : IntegrableOn (fun x =>
      2 * M_q * (P_err + E_ψ ^ 2 * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖)))
      (boxSetND e3 L) volume := (hI_p.add hI_sum).const_mul (2 * M_q)
  calc ‖∫ x in boxSetND e3 L, _‖
      ≤ ∫ x in boxSetND e3 L, ‖Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          ((q₁ x - q₂ x : ℝ) : ℂ) *
          ((Complex.exp (ψ₁ x + ψ₂ x) - 1) +
            Complex.exp (ψ₁ x + ψ₂ x) * (r1S x + r2S x + r1S x * r2S x))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in boxSetND e3 L, 2 * M_q *
          (P_err + E_ψ ^ 2 * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖)) :=
        setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR e3 L
            ((hexp_c.mul hqdiff_c).mul
              ((heψ_c.sub continuous_const).add
                (heψ_c.mul ((hr1S_c.add hr2S_c).add (hr1S_c.mul hr2S_c))))).norm)
          hI_rhs hX hpt
    _ = 2 * M_q * (P_err * L ^ 3 + E_ψ ^ 2 *
          ((∫ x in boxSetND e3 L, ‖r1S x‖) + (∫ x in boxSetND e3 L, ‖r2S x‖) +
            (∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖))) := by
        have hIP : ∫ _x in boxSetND e3 L, P_err = P_err * L ^ 3 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND e3 hL,
            ENNReal.toReal_ofReal (by positivity), mul_comm]
        rw [integral_const_mul, integral_add hI_p hI_sum, hIP, integral_const_mul,
          integral_add hI_12 hI_3, integral_add hI_1 hI_2]
    _ ≤ 2 * M_q * (P_err * L ^ 3 + E_ψ ^ 2 *
          (3 * L ^ 3 * (4 * L * M_pot / (Real.pi * s)) +
           3 * L ^ 3 * (4 * L * M_pot / (Real.pi * s)) +
           8 * L ^ 3 * (4 * L * M_pot / (Real.pi * s) * 1))) := by
        have hLtor3 : L_tor ^ 3 = 8 * L ^ 3 := by dsimp only [L_tor]; ring
        have hprod : ‖r₁‖ * ‖r₂‖ ≤ 4 * L * M_pot / (Real.pi * s) * 1 :=
          mul_le_mul hr1_bd hr2_1 (norm_nonneg _) (by positivity)
        have hsum_le : (∫ x in boxSetND e3 L, ‖r1S x‖) + (∫ x in boxSetND e3 L, ‖r2S x‖) +
            (∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖) ≤
            3 * L ^ 3 * (4 * L * M_pot / (Real.pi * s)) +
            3 * L ^ 3 * (4 * L * M_pot / (Real.pi * s)) +
            8 * L ^ 3 * (4 * L * M_pot / (Real.pi * s) * 1) := by
          have ha := hb1.trans (mul_le_mul_of_nonneg_left hr1_bd (by positivity))
          have hb := hb2.trans (mul_le_mul_of_nonneg_left hr2_bd (by positivity))
          have hc : ∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖ ≤
              8 * L ^ 3 * (4 * L * M_pot / (Real.pi * s) * 1) := by
            rw [← hLtor3]; exact hb3.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
          linarith
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))) (by positivity)
    _ = (4 * L ^ 4 * M_q * (Real.sqrt 2 * L_tor / Real.pi + 1) * ε_A * E_ψ ^ 2 * ‖ξ‖ +
          112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2) / (Real.pi * s) := by
        dsimp only [P_err, L_tor]; ring

private lemma nnz_fourier_split_step
    {L M_q ε_A s M_ψ M_pot A_bd : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q) (hεA : 0 ≤ ε_A) (hs : 0 < s)
    (hMψ : 0 ≤ M_ψ) (hMp : 0 ≤ M_pot) (ξ : R3)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    {ψ₁ ψ₂ : R3 → ℂ} (hψ1_c : Continuous ψ₁) (hψ2_c : Continuous ψ₂)
    (hψ_sum_bd : ∀ x : R3, ‖ψ₁ x + ψ₂ x‖ ≤ 2 * M_ψ)
    (hψ_add_le : ∀ x : R3, ‖ψ₁ x + ψ₂ x‖ ≤
      ((2 * L) * ‖ξ‖ / (Real.pi * s)) * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A)
    (r₁ r₂ : L2Torus3) (S : Finset (Fin 3 → ℤ))
    (hr1_bd : ‖r₁‖ ≤ 4 * L * M_pot / (Real.pi * s))
    (hr2_bd : ‖r₂‖ ≤ 4 * L * M_pot / (Real.pi * s))
    (hr2_1 : ‖r₂‖ ≤ 1)
    (hr1_L2 : ∫ x in boxSetND e3 L, ‖faddeevRemTrunc (cgoFrame ξ) (2 * L) r₁ S x‖ ^ 2 ≤
      (2 * L) ^ 3 * ‖r₁‖ ^ 2)
    (hr2_L2 : ∫ x in boxSetND e3 L, ‖faddeevRemTrunc (cgoFrame ξ) (2 * L) r₂ S x‖ ^ 2 ≤
      (2 * L) ^ 3 * ‖r₂‖ ^ 2)
    (hal_le : ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) *
      (cgoPlaneWave (cgoVec1Neg ξ 0 s) x * Complex.exp (ψ₁ x) *
        (1 + faddeevRemTrunc (cgoFrame ξ) (2 * L) r₁ S x)) *
      (cgoPlaneWave (cgoVec2 ξ 0 s) x * Complex.exp (ψ₂ x) *
        (1 + faddeevRemTrunc (cgoFrame ξ) (2 * L) r₂ S x))‖ ≤ A_bd) :
    ‖boxFourier3D L (fun x => q₁ x - q₂ x) ξ‖ ≤
      A_bd + (4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A *
          (Real.exp M_ψ) ^ 2 * ‖ξ‖ +
        112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) / (Real.pi * s) := by
  set b := cgoFrame ξ
  set r1S := faddeevRemTrunc b (2 * L) r₁ S
  set r2S := faddeevRemTrunc b (2 * L) r₂ S
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hqdiff_c : Continuous (fun x => ((q₁ x - q₂ x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hq₁_c.sub hq₂_c)
  have hr1S_c : Continuous r1S := (contDiff_faddeevRemTrunc b (2 * L) r₁ S).continuous
  have hr2S_c : Continuous r2S := (contDiff_faddeevRemTrunc b (2 * L) r₂ S).continuous
  have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have heψ_c : Continuous (fun x : R3 => Complex.exp (ψ₁ x + ψ₂ x)) :=
    Complex.continuous_exp.comp (hψ1_c.add hψ2_c)
  have hprod_pw : ∀ x : R3,
      ((q₁ x - q₂ x : ℝ) : ℂ) *
        (cgoPlaneWave (cgoVec1Neg ξ 0 s) x * Complex.exp (ψ₁ x) * (1 + r1S x)) *
        (cgoPlaneWave (cgoVec2 ξ 0 s) x * Complex.exp (ψ₂ x) * (1 + r2S x)) =
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) +
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) *
          ((Complex.exp (ψ₁ x + ψ₂ x) - 1) +
            Complex.exp (ψ₁ x + ψ₂ x) * (r1S x + r2S x + r1S x * r2S x)) := fun x => by
    have hpw_mul : cgoPlaneWave (cgoVec1Neg ξ 0 s) x * cgoPlaneWave (cgoVec2 ξ 0 s) x =
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) := by
      simpa [inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul] using
        cgoPlaneWave_cgoVec1Neg_mul_cgoVec2 ξ 0 s x
    have hexp_add : Complex.exp (ψ₁ x) * Complex.exp (ψ₂ x) = Complex.exp (ψ₁ x + ψ₂ x) :=
      (Complex.exp_add _ _).symm
    linear_combination ((q₁ x - q₂ x : ℝ) : ℂ) * Complex.exp (ψ₁ x) * Complex.exp (ψ₂ x) *
        (1 + r1S x) * (1 + r2S x) * hpw_mul +
      Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) *
        (1 + r1S x) * (1 + r2S x) * hexp_add
  have hint_main : IntegrableOn (fun x =>
      Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ))
      (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousC e3 L (hexp_c.mul hqdiff_c)
  have hint_err : IntegrableOn (fun x =>
      Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) *
        ((Complex.exp (ψ₁ x + ψ₂ x) - 1) +
          Complex.exp (ψ₁ x + ψ₂ x) * (r1S x + r2S x + r1S x * r2S x)))
      (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousC e3 L
      ((hexp_c.mul hqdiff_c).mul
        ((heψ_c.sub continuous_const).add
          (heψ_c.mul ((hr1S_c.add hr2S_c).add (hr1S_c.mul hr2S_c)))))
  have hboxF_eq : boxFourier3D L (fun x => q₁ x - q₂ x) ξ =
      ∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) := rfl
  have hsplit : ∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) *
        (cgoPlaneWave (cgoVec1Neg ξ 0 s) x * Complex.exp (ψ₁ x) * (1 + r1S x)) *
        (cgoPlaneWave (cgoVec2 ξ 0 s) x * Complex.exp (ψ₂ x) * (1 + r2S x)) =
      boxFourier3D L (fun x => q₁ x - q₂ x) ξ +
      ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
        ((q₁ x - q₂ x : ℝ) : ℂ) *
        ((Complex.exp (ψ₁ x + ψ₂ x) - 1) +
          Complex.exp (ψ₁ x + ψ₂ x) * (r1S x + r2S x + r1S x * r2S x)) := by
    rw [hboxF_eq, ← integral_add hint_main hint_err]
    exact setIntegral_congr_fun hX fun x _ => hprod_pw x
  have hrem_int := nnz_fourier_rem_bound hL hMq hεA hs hMψ hMp ξ b hq₁_c hq₂_c hq₁_b hq₂_b
    hψ1_c hψ2_c hψ_sum_bd hψ_add_le r₁ r₂ S hr1_bd hr2_bd hr2_1 hr1_L2 hr2_L2
  have htri : ‖boxFourier3D L (fun x => q₁ x - q₂ x) ξ‖ ≤
      ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) *
        (cgoPlaneWave (cgoVec1Neg ξ 0 s) x * Complex.exp (ψ₁ x) * (1 + r1S x)) *
        (cgoPlaneWave (cgoVec2 ξ 0 s) x * Complex.exp (ψ₂ x) * (1 + r2S x))‖ +
      ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
        ((q₁ x - q₂ x : ℝ) : ℂ) *
        ((Complex.exp (ψ₁ x + ψ₂ x) - 1) +
          Complex.exp (ψ₁ x + ψ₂ x) * (r1S x + r2S x + r1S x * r2S x))‖ := by
    have heq := eq_sub_of_add_eq hsplit.symm
    rw [heq]; exact norm_sub_le _ _
  linarith

/-- **Nonlinear Nonzero-Field Magnetic Calderón Fourier Ball Bound (Sun 1993 / NSU 1995 Regime):**
For ANY two `C²` magnetic potentials `A₁, A₂` agreeing outside `(-L/2, L/2)³` with the SAME
(genuinely NONZERO!) magnetic field `curl3D A₁ = curl3D A₂` on `closedBox3 L`, where `A₁`
satisfies `HasMagFourierBound L A₁ ε_A` and small drift `2(M_ψ + 3 M_A1)(2L + 1/(2s)) +
M_pot (L/(π s)) ≤ 3/4` (ZERO smallness on `q₁, q₂` beyond coercivity!), ANY weak `H¹` nonlinear
magnetic DtN bound `δ ≥ 0`, ANY frequency `ξ ∈ ℝ³`, and ANY `s > 0` with `4 L M_pot / (π s) ≤ 1`:
`‖boxFourier3D L (q₁ - q₂) ξ‖ ≤ 2 δ W_mag² + C_rem(L, M_q, M_ψ, M_pot, ε_A) * (1 + ‖ξ‖) / s`! -/
theorem nonlinear_nonzeroField_magSchrod_fourier_bound_3D
    {L M_A1 M_A2 M_q M_div q_min ε_A δ s : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    (hMdiv : 0 ≤ M_div) (hεA : 0 ≤ ε_A) (hδ : 0 ≤ δ)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdiv₁ : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A₁ y j) x| ≤ M_div)
    (hA_eq_out : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = A₂ x)
    (hcurl_eq : ∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x)
    (hFour : HasMagFourierBound L A₁ ε_A)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ)
    (ξ : R3) (hs : 0 < s)
    (hsmall :
      let M_ψ : ℝ := (Real.sqrt 2 * (2 * L) / Real.pi) * ε_A
      let M_drift : ℝ := 2 * (M_ψ + 3 * M_A1)
      let M_pot : ℝ := M_ψ + M_ψ ^ 2 + 2 * M_A1 * M_ψ + M_A1 ^ 2 + M_q + M_div
      M_drift * (2 * L + 1 / (2 * s)) + M_pot * (2 * L / (2 * Real.pi * s)) ≤ 3 / 4)
    (hs_rem :
      let M_ψ : ℝ := (Real.sqrt 2 * (2 * L) / Real.pi) * ε_A
      let M_pot : ℝ := M_ψ + M_ψ ^ 2 + 2 * M_A1 * M_ψ + M_A1 ^ 2 + M_q + M_div
      4 * L * M_pot / (Real.pi * s) ≤ 1) :
    let L_tor := 2 * L
    let M_ψ : ℝ := (Real.sqrt 2 * L_tor / Real.pi) * ε_A
    let M_pot : ℝ := M_ψ + M_ψ ^ 2 + 2 * M_A1 * M_ψ + M_A1 ^ 2 + M_q + M_div
    let β : ℝ := Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * β)
    let E_ψ : ℝ := Real.exp M_ψ
    let W_mag : ℝ := Real.sqrt (2 * E_β ^ 2 * E_ψ ^ 2 *
      ((1 + 8 * β ^ 2 + 12 * M_ψ ^ 2) * (L ^ 3 + L_tor ^ 3 * 1 ^ 2) +
        L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2))
    ‖boxFourier3D L (fun x => q₁ x - q₂ x) ξ‖ ≤
      2 * δ * W_mag ^ 2 +
        (4 * L ^ 4 * M_q * (Real.sqrt 2 * L_tor / Real.pi + 1) * ε_A * E_ψ ^ 2 * ‖ξ‖ +
          112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2) / (Real.pi * s) := by
  intro L_tor M_ψ M_pot β E_β E_ψ W_mag
  have hL_tor : 0 < L_tor := by dsimp only [L_tor]; positivity
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hsub_cl : ∀ x ∈ boxSetND e3 L, x ∈ closedBox3 L :=
    fun _ hx => boxSetND_subset_closedBox3 L hx
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hsβ : s ≤ β := by
    rw [← Real.sqrt_sq hs.le]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])
  have hMψ_nn : 0 ≤ M_ψ := by dsimp only [M_ψ]; positivity
  have hMpot_nn : 0 ≤ M_pot := by dsimp only [M_pot]; positivity
  have hα1_pos : 0 < magCoercConst L M_A1 q_min := magCoercConst_pos hL hcoerc1
  set C₁ : ℝ := 1 / magCoercConst L M_A1 q_min
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  set b := cgoFrame ξ
  set ζ₁ := cgoVec1Neg ξ 0 s
  set ζ₂ := cgoVec2 ξ 0 s
  have hcdot1 : cdot ζ₁ ζ₁ = 0 := by simpa using cdot_cgoVec1Neg_self ξ 0 s
  have hcdot2 : cdot ζ₂ ζ₂ = 0 := by simpa using cdot_cgoVec2_self ξ 0 s
  have him1 : ζ₁.im = (-β) • b 2 := by
    simp [ζ₁, b, cgoVec1Neg, negVec, cgoVec1, cgoBeta, β, neg_smul]
  have him2 : ζ₂.im = β • b 2 := rfl
  obtain ⟨aHat, haHat_sum, haHat_approx⟩ := hFour b
  -- Show `‖boxFourier3D L (q₁ - q₂) (-ξ)‖ ≤ RHS + η` for EVERY `η > 0` by picking `δ_M` tiny!
  set RHS : ℝ := 2 * δ * W_mag ^ 2 +
    (4 * L ^ 4 * M_q * (Real.sqrt 2 * L_tor / Real.pi + 1) * ε_A * E_ψ ^ 2 * ‖ξ‖ +
      112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2) / (Real.pi * s)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K_tr : ℝ := 12 * Real.sqrt 2 * β * E_β * E_ψ * Real.sqrt (2 * (L ^ 3 + L_tor ^ 3))
  have hKtr_nn : 0 ≤ K_tr := by dsimp only [K_tr]; positivity
  set K_err : ℝ := 2 * M_q * (2 * C₁ * W_mag * K_tr + C₁ ^ 2 * K_tr ^ 2) + 1
  have hKerr_pos : 0 < K_err := by dsimp only [K_err]; positivity
  set δ_M : ℝ := min 1 (η / K_err)
  have hδM_pos : 0 < δ_M := lt_min zero_lt_one (div_pos hη hKerr_pos)
  have hδM_le1 : δ_M ≤ 1 := min_le_left _ _
  have hδM_eta : (2 * M_q * (2 * C₁ * W_mag * (K_tr * δ_M) + C₁ ^ 2 * (K_tr * δ_M) ^ 2)) ≤ η := by
    have hδ2 : δ_M ^ 2 ≤ δ_M := by nlinarith [hδM_pos.le]
    have h1 : 2 * M_q * (2 * C₁ * W_mag * (K_tr * δ_M) + C₁ ^ 2 * (K_tr * δ_M) ^ 2) ≤
        K_err * δ_M := by
      have hsq : C₁ ^ 2 * (K_tr * δ_M) ^ 2 ≤ C₁ ^ 2 * K_tr ^ 2 * δ_M := by
        have heq : C₁ ^ 2 * (K_tr * δ_M) ^ 2 = C₁ ^ 2 * K_tr ^ 2 * δ_M ^ 2 := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have h2 : 2 * C₁ * W_mag * (K_tr * δ_M) + C₁ ^ 2 * (K_tr * δ_M) ^ 2 ≤
          (2 * C₁ * W_mag * K_tr + C₁ ^ 2 * K_tr ^ 2) * δ_M := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * M_q)
      dsimp only [K_err]; nlinarith [hδM_pos.le]
    have h4 : K_err * δ_M ≤ K_err * (η / K_err) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hKerr_pos.le
    rw [mul_div_cancel₀ _ hKerr_pos.ne'] at h4
    linarith
  obtain ⟨M, hM_approx⟩ := haHat_approx δ_M hδM_pos
  have hM_app := hM_approx M Subset.rfl
  have hA₁_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A₁ x j) := fun j =>
    (hA₁_cd j).of_le (by norm_num)
  obtain ⟨r₁, hr1_bd, hr1_L2, hv1_H1, B₁, hB1_lim, hres1⟩ :=
    magFaddeevQuasi3D_uniform_H1_and_residual hL hMA1 hMq hMdiv hεA hδM_pos.le
      (by norm_num : |(1 : ℝ)| ≤ 1) hA₁_c1 hA₁_c hA₁_b hdiv₁ hq₁_c hq₁_b hcdot1 hs him1
      (by rw [abs_neg, abs_of_pos hβ_pos]; exact hsβ) (haHat_sum M) hM_app hsmall
  obtain ⟨r₂, hr2_bd, hr2_L2, hv2_H1, B₂, hB2_lim, hres2⟩ :=
    magFaddeevQuasi3D_uniform_H1_and_residual hL hMA1 hMq hMdiv hεA hδM_pos.le
      (by norm_num : |(-1 : ℝ)| ≤ 1) hA₁_c1 hA₁_c hA₁_b hdiv₁ hq₂_c hq₂_b hcdot2 hs him2
      (by rw [abs_of_pos hβ_pos]; exact hsβ) (haHat_sum M) hM_app hsmall
  have hr1_1 : ‖r₁‖ ≤ 1 := hr1_bd.trans hs_rem
  have hr2_1 : ‖r₂‖ ≤ 1 := hr2_bd.trans hs_rem
  set ψ₁ := magTransportPhaseM ζ₁ b L_tor 1 aHat M
  set ψ₂ := magTransportPhaseM ζ₂ b L_tor (-1) aHat M
  have hψ1_cd : ContDiff ℝ 2 ψ₁ := (contDiff_magTransportPhaseM ζ₁ b L_tor 1 aHat M).of_le (by simp)
  have hψ2_cd : ContDiff ℝ 2 ψ₂ :=
    (contDiff_magTransportPhaseM ζ₂ b L_tor (-1) aHat M).of_le (by simp)
  have hW_mon : ∀ (W_s : ℝ),
      W_s = Real.sqrt (2 * E_β ^ 2 * E_ψ ^ 2 *
        ((1 + 8 * β ^ 2 + 12 * M_ψ ^ 2) *
            (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2) +
          L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2)) → W_s ≤ W_mag := by
    intro W_s hW
    rw [hW]; apply Real.sqrt_le_sqrt
    have hsq : (4 * L * M_pot / (Real.pi * s)) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs_rem 2
    gcongr
  have htr_le : ∀ (r : L2Torus3), ‖r‖ ≤ 1 →
      12 * Real.sqrt 2 * β * E_β * E_ψ * Real.sqrt (2 * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2)) * δ_M ≤
        K_tr * δ_M := fun r hr1 => by
    dsimp only [K_tr]
    have hsq : ‖r‖ ^ 2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg r) hr1 2).trans_eq (one_pow 2)
    have hle : 2 * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2) ≤ 2 * (L ^ 3 + L_tor ^ 3) := by
      have : L_tor ^ 3 * ‖r‖ ^ 2 ≤ L_tor ^ 3 * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have hsq2 := Real.sqrt_le_sqrt hle
    gcongr
  -- Main per-`S` bound:
  have hstep_S : ∀ S : Finset (Fin 3 → ℤ),
      ‖boxFourier3D L (fun x => q₁ x - q₂ x) ξ‖ ≤
        RHS + 2 * M_q *
          (C₁ * W_mag * ((B₁ S + K_tr * δ_M) + (B₂ S + K_tr * δ_M)) +
            C₁ ^ 2 * ((B₁ S + K_tr * δ_M) * (B₂ S + K_tr * δ_M))) := by
    intro S
    set r1S := faddeevRemTrunc b L_tor r₁ S
    set r2S := faddeevRemTrunc b L_tor r₂ S
    set v₁ : R3 → ℂ := fun x => cgoPlaneWave ζ₁ x * Complex.exp (ψ₁ x) * (1 + r1S x)
    set v₂ : R3 → ℂ := fun x => cgoPlaneWave ζ₂ x * Complex.exp (ψ₂ x) * (1 + r2S x)
    set w₂ : R3 → ℂ := fun x => conj (v₂ x)
    have hv1_cd : ContDiff ℝ 2 v₁ :=
      (((contDiff_cgoPlaneWave ζ₁).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ1_cd)).mul
        (contDiff_const.add ((contDiff_faddeevRemTrunc b L_tor r₁ S).of_le (by simp)))
    have hv2_cd : ContDiff ℝ 2 v₂ :=
      (((contDiff_cgoPlaneWave ζ₂).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ2_cd)).mul
        (contDiff_const.add ((contDiff_faddeevRemTrunc b L_tor r₂ S).of_le (by simp)))
    have hw2_cd : ContDiff ℝ 2 w₂ :=
      (Complex.conjCLE.toContinuousLinearMap).contDiff.comp hv2_cd
    have hal := weakMagSchrod_complex_alessandrini_quasimode_3D hL hMA1 hMA2 hMq
      hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_b hA₂_b hA_eq_out hcurl_eq
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn hv1_cd hw2_cd
    dsimp only at hal
    have hconj_eq : (∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * conj (w₂ x)) =
        ∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * v₂ x :=
      setIntegral_congr_fun hX fun x _ => by dsimp only [w₂]; rw [starRingEnd_self_apply]
    have hg_norm : ‖embH1Mag L hL (fun x => (v₁ x).re) (fun x => (v₁ x).im)
          ((Complex.reCLM.contDiff.comp hv1_cd).of_le (by norm_num))
          ((Complex.imCLM.contDiff.comp hv1_cd).of_le (by norm_num))‖ ≤ W_mag := by
      rw [nnz_norm_embH1Mag_eq hL (hv1_cd.of_le (by norm_num))]
      have h1 := hv1_H1 S
      have habs : |-β| = β := by rw [abs_neg, abs_of_pos hβ_pos]
      simp only [habs] at h1
      exact h1.trans (hW_mon _ rfl)
    have hh_norm : ‖embH1Mag L hL (fun x => (w₂ x).re) (fun x => (w₂ x).im)
          ((Complex.reCLM.contDiff.comp hw2_cd).of_le (by norm_num))
          ((Complex.imCLM.contDiff.comp hw2_cd).of_le (by norm_num))‖ ≤ W_mag := by
      rw [nnz_norm_embH1Mag_eq hL (hw2_cd.of_le (by norm_num))]
      have hcongr : (∫ x in boxSetND e3 L,
            ‖w₂ x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w₂ x‖ ^ 2) =
          ∫ x in boxSetND e3 L, ‖v₂ x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j v₂ x‖ ^ 2 :=
        setIntegral_congr_fun hX fun x _ => nnz_conj_H1_norm_sq (hv2_cd.of_le (by norm_num)) x
      rw [hcongr]
      have h2 := hv2_H1 S
      have habs : |β| = β := abs_of_pos hβ_pos
      simp only [habs] at h2
      exact h2.trans (hW_mon _ rfl)
    have hE1_le : (1 / magCoercConst L M_A1 q_min) *
        Real.sqrt (∫ x in boxSetND e3 L,
          (magSchrodOpRe A₁ q₁ (fun x => (v₁ x).re) (fun x => (v₁ x).im) x) ^ 2 +
            (magSchrodOpIm A₁ q₁ (fun x => (v₁ x).re) (fun x => (v₁ x).im) x) ^ 2) ≤
        C₁ * (B₁ S + K_tr * δ_M) := by
      have hcongr : (∫ x in boxSetND e3 L,
          (magSchrodOpRe A₁ q₁ (fun x => (v₁ x).re) (fun x => (v₁ x).im) x) ^ 2 +
            (magSchrodOpIm A₁ q₁ (fun x => (v₁ x).re) (fun x => (v₁ x).im) x) ^ 2) =
          ∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ v₁ x‖ ^ 2 :=
        setIntegral_congr_fun hX fun x _ => magSchrodOpRe_Im_norm_sq_eq hA₁_c1 hv1_cd x
      rw [hcongr]
      have hr := hres1 S
      have habs : |-β| = β := by rw [abs_neg, abs_of_pos hβ_pos]
      simp only [habs] at hr
      have htr := htr_le r₁ hr1_1
      exact mul_le_mul_of_nonneg_left (hr.trans (add_le_add le_rfl htr)) hC₁_nn
    have hE2_le : (1 / magCoercConst L M_A1 q_min) *
        Real.sqrt (∫ x in boxSetND e3 L,
          (magSchrodOpRe A₁ q₂ (fun x => (w₂ x).re) (fun x => (w₂ x).im) x) ^ 2 +
            (magSchrodOpIm A₁ q₂ (fun x => (w₂ x).re) (fun x => (w₂ x).im) x) ^ 2) ≤
        C₁ * (B₂ S + K_tr * δ_M) := by
      have hcongr : (∫ x in boxSetND e3 L,
          (magSchrodOpRe A₁ q₂ (fun x => (w₂ x).re) (fun x => (w₂ x).im) x) ^ 2 +
            (magSchrodOpIm A₁ q₂ (fun x => (w₂ x).re) (fun x => (w₂ x).im) x) ^ 2) =
          ∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ (-1) q₂ v₂ x‖ ^ 2 := by
        refine setIntegral_congr_fun hX fun x _ => ?_
        rw [magSchrodOpRe_Im_norm_sq_eq hA₁_c1 hw2_cd x, magSchrodOpC_conj hv2_cd x,
          Complex.norm_conj]
      rw [hcongr]
      have hr := hres2 S
      have habs : |β| = β := abs_of_pos hβ_pos
      simp only [habs] at hr
      have htr := htr_le r₂ hr2_1
      exact mul_le_mul_of_nonneg_left (hr.trans (add_le_add le_rfl htr)) hC₁_nn
    have hal_le : ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * v₂ x‖ ≤
        2 * δ * W_mag ^ 2 + 2 * M_q *
          (C₁ * W_mag * ((B₁ S + K_tr * δ_M) + (B₂ S + K_tr * δ_M)) +
            C₁ ^ 2 * ((B₁ S + K_tr * δ_M) * (B₂ S + K_tr * δ_M))) := by
      rw [hconj_eq] at hal
      exact nnz_aless_combine hδ hMq (norm_nonneg _)
        (by positivity) (by positivity) (Real.sqrt_nonneg _) (by dsimp only [C₁]; positivity)
        hg_norm hh_norm hE1_le hE2_le hal
    have hψ_sum_bd : ∀ x : R3, ‖ψ₁ x + ψ₂ x‖ ≤ 2 * M_ψ := fun x => by
      have h1 := (magTransportPhaseM_C2_bounds hL_tor (neg_ne_zero.mpr hβ_pos.ne') hcdot1 him1
        (by norm_num : |(1 : ℝ)| ≤ 1) (haHat_sum M) x).1
      have h2 := (magTransportPhaseM_C2_bounds hL_tor hβ_pos.ne' hcdot2 him2
        (by norm_num : |(-1 : ℝ)| ≤ 1) (haHat_sum M) x).1
      exact (norm_add_le _ _).trans (by linarith)
    have hsplit_bd := nnz_fourier_split_step hL hMq hεA hs hMψ_nn hMpot_nn ξ
      hq₁_c hq₂_c hq₁_b hq₂_b hψ1_cd.continuous hψ2_cd.continuous hψ_sum_bd
      (fun x => norm_magTransportPhaseM_add_le ξ hs hL_tor (haHat_sum M) x)
      r₁ r₂ S hr1_bd hr2_bd hr2_1 (hr1_L2 S) (hr2_L2 S) hal_le
    refine hsplit_bd.trans_eq ?_
    dsimp only [RHS, L_tor, E_ψ]; ring
  -- Take `S → atTop`: `B₁ S → 0`, `B₂ S → 0`, leaving `RHS + O(δ_M) ≤ RHS + η`!
  have hlim : Tendsto (fun S : Finset (Fin 3 → ℤ) =>
      RHS + 2 * M_q *
        (C₁ * W_mag * ((B₁ S + K_tr * δ_M) + (B₂ S + K_tr * δ_M)) +
          C₁ ^ 2 * ((B₁ S + K_tr * δ_M) * (B₂ S + K_tr * δ_M))))
      atTop (𝓝 (RHS + 2 * M_q *
        (2 * C₁ * W_mag * (K_tr * δ_M) + C₁ ^ 2 * (K_tr * δ_M) ^ 2))) := by
    have h1 : Tendsto (fun S => B₁ S + K_tr * δ_M) atTop (𝓝 (K_tr * δ_M)) := by
      simpa using hB1_lim.add tendsto_const_nhds
    have h2 : Tendsto (fun S => B₂ S + K_tr * δ_M) atTop (𝓝 (K_tr * δ_M)) := by
      simpa using hB2_lim.add tendsto_const_nhds
    have h3 : Tendsto (fun S => C₁ * W_mag * ((B₁ S + K_tr * δ_M) + (B₂ S + K_tr * δ_M)) +
        C₁ ^ 2 * ((B₁ S + K_tr * δ_M) * (B₂ S + K_tr * δ_M)))
        atTop (𝓝 (2 * C₁ * W_mag * (K_tr * δ_M) + C₁ ^ 2 * (K_tr * δ_M) ^ 2)) := by
      have ha := (h1.add h2).const_mul (C₁ * W_mag)
      have hb := (h1.mul h2).const_mul (C₁ ^ 2)
      convert ha.add hb using 2; ring
    exact tendsto_const_nhds.add (h3.const_mul (2 * M_q))
  have hle_lim := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hstep_S
  exact hle_lim.trans (add_le_add le_rfl hδM_eta)

/-- **Nonlinear Nonzero-Field Magnetic Calderón Uniqueness in 3D (Sun 1993 / NSU 1995):**
For ANY two `C²` magnetic potentials `A₁, A₂` agreeing outside `(-L/2, L/2)³` with the SAME
(genuinely NONZERO!) magnetic field `curl3D A₁ = curl3D A₂`, where `A₁` has small Fourier drift
`2(M_ψ + 3 M_A1) * (2L) < 1/2` (ZERO smallness on `q₁, q₂`!), if `Λ_{A₁, q₁} = Λ_{A₂, q₂}`, then:
1. `q₁ x = q₂ x` for EVERY `x ∈ closedBox3 L`, AND
2. There exists a `C²` gauge `φ : R3 → ℝ` vanishing on `∂Q_L` with `A₂ = A₁ + ∇φ` everywhere! -/
theorem nonlinear_nonzeroField_magSchrod_uniqueness_3D
    {L M_A1 M_A2 M_q M_div q_min ε_A : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    (hMdiv : 0 ≤ M_div) (hεA : 0 ≤ ε_A)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdiv₁ : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A₁ y j) x| ≤ M_div)
    (hA_eq_out : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = A₂ x)
    (hcurl_eq : ∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x)
    (hFour : HasMagFourierBound L A₁ ε_A)
    (hdrift_small : 2 * ((Real.sqrt 2 * (2 * L) / Real.pi) * ε_A + 3 * M_A1) * (2 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : ∀ g h : H1CBox3 L,
      weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h) :
    (∀ x ∈ closedBox3 L, q₁ x = q₂ x) ∧
    (∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) := by
  have hdtn0 : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 0 := fun g h => by
    rw [heq g h, sub_self, abs_zero]; simp
  set L_tor : ℝ := 2 * L
  set M_ψ : ℝ := (Real.sqrt 2 * L_tor / Real.pi) * ε_A
  set M_drift : ℝ := 2 * (M_ψ + 3 * M_A1)
  set M_pot : ℝ := M_ψ + M_ψ ^ 2 + 2 * M_A1 * M_ψ + M_A1 ^ 2 + M_q + M_div
  set E_ψ : ℝ := Real.exp M_ψ
  have hMd_nn : 0 ≤ M_drift := by dsimp only [M_drift, M_ψ, L_tor]; positivity
  have hMp_nn : 0 ≤ M_pot := by dsimp only [M_pot, M_ψ, L_tor]; positivity
  have hfq0 : ∀ ξ : R3, boxFourier3D L (fun x => q₁ x - q₂ x) (-ξ) = 0 := fun ξ => by
    apply norm_le_zero_iff.mp
    by_contra hpos
    push Not at hpos
    set c : ℝ := ‖boxFourier3D L (fun x => q₁ x - q₂ x) (-ξ)‖
    set num_ξ : ℝ :=
      4 * L ^ 4 * M_q * (Real.sqrt 2 * L_tor / Real.pi + 1) * ε_A * E_ψ ^ 2 * ‖ξ‖ +
        112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2
    set s₀ : ℝ := max (4 * M_drift + 8 * L * M_pot / Real.pi + 1) (2 * num_ξ / (Real.pi * c) + 1)
    have hs_pos : 0 < s₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hs1 : 4 * M_drift + 8 * L * M_pot / Real.pi + 1 ≤ s₀ := le_max_left _ _
    have hs2 : 2 * num_ξ / (Real.pi * c) + 1 ≤ s₀ := le_max_right _ _
    have hsmall_s :
        M_drift * (2 * L + 1 / (2 * s₀)) + M_pot * (2 * L / (2 * Real.pi * s₀)) ≤ 3 / 4 := by
      have ha : M_drift * (1 / (2 * s₀)) ≤ 1 / 8 := by
        have h1 : M_drift / (2 * s₀) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 0 ≤ 8 * L * M_pot / Real.pi := by positivity
          linarith
        simpa [div_eq_mul_inv] using h1
      have hb : M_pot * (2 * L / (2 * Real.pi * s₀)) ≤ 1 / 8 := by
        have hrew : M_pot * (2 * L / (2 * Real.pi * s₀)) = (L * M_pot) / (Real.pi * s₀) := by
          field_simp [Real.pi_pos.ne', hs_pos.ne']
        rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 8 * L * M_pot / Real.pi ≤ s₀ := by linarith
        have hmul := (div_le_iff₀ Real.pi_pos).mp this
        linarith
      have hsplit :
          M_drift * (2 * L + 1 / (2 * s₀)) = M_drift * (2 * L) + M_drift * (1 / (2 * s₀)) := by
        ring
      dsimp only [M_drift, M_ψ, L_tor] at hdrift_small hsplit ha ⊢
      linarith
    have hs_rem : 4 * L * M_pot / (Real.pi * s₀) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 8 * L * M_pot / Real.pi ≤ s₀ := by linarith
      have hmul := (div_le_iff₀ Real.pi_pos).mp this
      have : 0 ≤ L * M_pot := by positivity
      linarith
    have hfb := nonlinear_nonzeroField_magSchrod_fourier_bound_3D hL hMA1 hMA2 hMq hMdiv hεA le_rfl
      hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_b hA₂_b hdiv₁ hA_eq_out hcurl_eq hFour
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn0 (-ξ) hs_pos hsmall_s hs_rem
    simp only [mul_zero, zero_mul, zero_add, norm_neg] at hfb
    have hlt : num_ξ / (Real.pi * s₀) < c := by
      rw [div_lt_iff₀ (by positivity)]
      have hge : 2 * num_ξ / (Real.pi * c) < s₀ := by linarith
      have hmul := (div_lt_iff₀ (by positivity : 0 < Real.pi * c)).mp hge
      have hnn : 0 ≤ num_ξ := by dsimp only [num_ξ, L_tor, E_ψ]; positivity
      linarith
    dsimp only [c, num_ξ, L_tor, M_ψ, M_pot, E_ψ] at hlt hfb ⊢
    linarith
  have hq_eq : ∀ x ∈ closedBox3 L, q₁ x = q₂ x := fun x hx =>
    sub_eq_zero.mp (eq_zero_on_closedBox3_of_boxFourier_eq_zero hL (hq₁_c.sub hq₂_c) hfq0 x hx)
  let B : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₂ x - A₁ x
  have hB_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => B x j) := fun j => (hA₂_cd j).sub (hA₁_cd j)
  have hB_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → B x = 0 :=
    fun x hx => by dsimp only [B]; rw [hA_eq_out x hx, sub_self]
  have hcurl_B : ∀ x ∈ closedBox3 L, curl3D B x = 0 := fun x hx => by
    have hlin : ∀ (j k : Fin 3), dirDerivR b3 j (fun y => B y k) x =
        dirDerivR b3 j (fun y => A₂ y k) x - dirDerivR b3 j (fun y => A₁ y k) x := fun j k => by
      unfold dirDerivR
      have hfd := ((hA₂_cd k).differentiable (by norm_num) x).hasFDerivAt.sub
        ((hA₁_cd k).differentiable (by norm_num) x).hasFDerivAt
      have hfun : (fun y => B y k) = (fun y => A₂ y k) - (fun y => A₁ y k) := rfl
      rw [hfun, hfd.fderiv]; simp
    have heq_c := hcurl_eq x hx
    ext i
    have hi := congrFun heq_c i
    fin_cases i <;> simp only [curl3D, hlin, Pi.zero_apply] at hi ⊢ <;> linarith
  obtain ⟨hφ_cd, hφ_bdry, hφ_grad⟩ := exists_zeroBdry_gauge_of_curl_eq hL hB_cd hB_supp hcurl_B
  refine ⟨hq_eq, cubePoincareGauge L B, hφ_cd, hφ_bdry, fun x => ?_⟩
  rw [hφ_grad x]; dsimp only [B]; exact (add_sub_cancel (A₁ x) (A₂ x)).symm

private lemma nnz_log_stability_combine
    {L M_q ε_A M_ψ M_pot D_L t s R_cut ε_R K_W K_ph C_asym C_nz : ℝ}
    (_hL : 0 < L) (_hMq : 0 ≤ M_q) (_hεA : 0 ≤ ε_A) (_hMp : 0 ≤ M_pot)
    (hDL_pos : 0 < D_L) (ht_ge_one : 1 ≤ t) (hs_ge_one : 1 ≤ s)
    (hKW_nn : 0 ≤ K_W)
    (hs_eq : s = t / D_L)
    (hR_eq : R_cut = s ^ (2 / 7 : ℝ))
    (hεR_eq : ε_R = K_W * s ^ 2 * Real.exp (-t / 2) +
      (4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * (Real.exp M_ψ) ^ 2 +
        112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) * R_cut / (Real.pi * s))
    (hKph : K_ph = (4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A *
        (Real.exp M_ψ) ^ 2 + 112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) /
      Real.pi ^ (5 / 2 : ℝ))
    (hCasym : C_asym = (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) +
      (K_ph + 2 * M_q * Real.sqrt (L ^ 3)) * D_L ^ (2 / 7 : ℝ))
    (hCnz : C_asym ≤ C_nz) :
    ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_q * Real.sqrt (L ^ 3) / R_cut ≤
      C_nz * t ^ (-(2 / 7 : ℝ)) := by
  have ht_pos : 0 < t := by linarith
  have hs_pos : 0 < s := by linarith
  have hR_pos : 0 < R_cut := by rw [hR_eq]; exact Real.rpow_pos_of_pos hs_pos _
  have hRpi : (R_cut / Real.pi) ^ (3 / 2 : ℝ) = s ^ (3 / 7 : ℝ) / Real.pi ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hR_pos.le Real.pi_pos.le]; congr 1
    rw [hR_eq, ← Real.rpow_mul hs_pos.le]; norm_num
  have hs_inv_rpow : s ^ (-(2 / 7 : ℝ)) = D_L ^ (2 / 7 : ℝ) * t ^ (-(2 / 7 : ℝ)) := by
    rw [hs_eq, Real.div_rpow ht_pos.le hDL_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hDL_pos.le, neg_neg, mul_comm]
  have hR_inv : R_cut⁻¹ = s ^ (-(2 / 7 : ℝ)) := by
    rw [hR_eq, ← Real.rpow_neg hs_pos.le]
  have hterm_exp : K_W * s ^ 2 * Real.exp (-t / 2) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
      (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(2 / 7 : ℝ)) := by
    have hs_pow : s ^ 2 * s ^ (3 / 7 : ℝ) ≤ s ^ 3 := by
      have h1 : s ^ (3 / 7 : ℝ) ≤ s := by
        calc s ^ (3 / 7 : ℝ) ≤ s ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hs_ge_one (by norm_num)
          _ = s := Real.rpow_one s
      calc s ^ 2 * s ^ (3 / 7 : ℝ) ≤ s ^ 2 * s := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
        _ = s ^ 3 := by ring
    have ht_exp : t ^ 3 * Real.exp (-t / 2) ≤ 384 * t ^ (-(2 / 7 : ℝ)) := by
      have h4 := Real.pow_div_factorial_le_exp (t / 2) (by positivity) 4
      have he_lb : t ^ 4 / 384 ≤ Real.exp (t / 2) := by
        have hrew : (t / 2) ^ 4 / (Nat.factorial 4 : ℝ) = t ^ 4 / 384 := by
          norm_num [Nat.factorial]; ring
        linarith
      have hexp_inv : Real.exp (-t / 2) ≤ 384 / t ^ 4 := by
        have hneg : Real.exp (-t / 2) = (Real.exp (t / 2))⁻¹ := by
          rw [show (-t / 2 : ℝ) = -(t / 2) by ring, Real.exp_neg]
        rw [hneg]
        have hinv := inv_anti₀ (by positivity : 0 < t ^ 4 / 384) he_lb
        rwa [inv_div] at hinv
      have hinv_le : t⁻¹ ≤ t ^ (-(2 / 7 : ℝ)) := by
        rw [← Real.rpow_neg_one t]
        exact Real.rpow_le_rpow_of_exponent_le ht_ge_one (by norm_num)
      calc t ^ 3 * Real.exp (-t / 2) ≤ t ^ 3 * (384 / t ^ 4) :=
            mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = 384 * t⁻¹ := by field_simp [ht_pos.ne']
        _ ≤ 384 * t ^ (-(2 / 7 : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    rw [hRpi]
    calc K_W * s ^ 2 * Real.exp (-t / 2) * (s ^ (3 / 7 : ℝ) / Real.pi ^ (3 / 2 : ℝ))
        = (K_W / Real.pi ^ (3 / 2 : ℝ)) * ((s ^ 2 * s ^ (3 / 7 : ℝ)) * Real.exp (-t / 2)) := by
          ring
      _ ≤ (K_W / Real.pi ^ (3 / 2 : ℝ)) * (s ^ 3 * Real.exp (-t / 2)) := by gcongr
      _ = (K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * (t ^ 3 * Real.exp (-t / 2)) := by
          rw [hs_eq]; field_simp [hDL_pos.ne', Real.pi_pos.ne']
      _ ≤ (K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * (384 * t ^ (-(2 / 7 : ℝ))) := by gcongr
      _ = (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(2 / 7 : ℝ)) := by ring
  have hterm_cgo : ((4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A *
        (Real.exp M_ψ) ^ 2 + 112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) * R_cut /
        (Real.pi * s)) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
      K_ph * D_L ^ (2 / 7 : ℝ) * t ^ (-(2 / 7 : ℝ)) := by
    rw [hRpi]
    have hpi52 : Real.pi * Real.pi ^ (3 / 2 : ℝ) = Real.pi ^ (5 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one Real.pi]; rw [← Real.rpow_add Real.pi_pos]; norm_num
    have hs_pow : R_cut * s ^ (3 / 7 : ℝ) / s = s ^ (-(2 / 7 : ℝ)) := by
      rw [hR_eq, ← Real.rpow_add hs_pos]
      nth_rw 2 [← Real.rpow_one s]
      rw [← Real.rpow_sub hs_pos]; norm_num
    calc ((4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * (Real.exp M_ψ) ^ 2 +
            112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) * R_cut / (Real.pi * s)) *
          (s ^ (3 / 7 : ℝ) / Real.pi ^ (3 / 2 : ℝ))
        = ((4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * (Real.exp M_ψ) ^ 2 +
            112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) / (Real.pi * Real.pi ^ (3 / 2 : ℝ))) *
          (R_cut * s ^ (3 / 7 : ℝ) / s) := by ring
      _ = K_ph * s ^ (-(2 / 7 : ℝ)) := by rw [hpi52, hs_pow, ← hKph]
      _ = _ := by rw [hs_inv_rpow]; ring
  have hterm_tail : 2 * M_q * Real.sqrt (L ^ 3) / R_cut =
      (2 * M_q * Real.sqrt (L ^ 3)) * D_L ^ (2 / 7 : ℝ) * t ^ (-(2 / 7 : ℝ)) := by
    rw [div_eq_mul_inv, hR_inv, hs_inv_rpow]; ring
  have hexp_split : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
      K_W * s ^ 2 * Real.exp (-t / 2) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) +
        ((4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * (Real.exp M_ψ) ^ 2 +
          112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) * R_cut / (Real.pi * s)) *
        (R_cut / Real.pi) ^ (3 / 2 : ℝ) := by rw [hεR_eq]; ring
  rw [hexp_split, hterm_cgo, hterm_tail]
  have hle_asym :
      (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(2 / 7 : ℝ)) +
        K_ph * D_L ^ (2 / 7 : ℝ) * t ^ (-(2 / 7 : ℝ)) +
        (2 * M_q * Real.sqrt (L ^ 3)) * D_L ^ (2 / 7 : ℝ) * t ^ (-(2 / 7 : ℝ)) =
      C_asym * t ^ (-(2 / 7 : ℝ)) := by rw [hCasym]; ring
  have h1 : C_asym * t ^ (-(2 / 7 : ℝ)) ≤ C_nz * t ^ (-(2 / 7 : ℝ)) :=
    mul_le_mul_of_nonneg_right hCnz (Real.rpow_nonneg ht_pos.le _)
  linarith

private lemma nnz_log_stab_fourier_simplify
    {L M_q ε_A M_ψ M_pot δ t s R_cut normξ val : ℝ}
    (hL : 0 < L) (hMq : 0 ≤ M_q) (hεA : 0 ≤ ε_A) (hMp : 0 ≤ M_pot)
    (hδ_pos : 0 < δ) (ht_eq : t = Real.log (1 / δ))
    (hs_eq : s = t / (3 * Real.sqrt 3 * L)) (hs_ge_one : 1 ≤ s)
    (hR_ge_one : 1 ≤ R_cut) (hR_le_s : R_cut ≤ s) (hξ_nn : 0 ≤ normξ) (hξ : normξ ≤ R_cut)
    (hfb : val ≤
      2 * δ * (Real.sqrt (2 * (Real.exp (Real.sqrt 3 * (L / 2) *
          Real.sqrt (s ^ 2 + normξ ^ 2 / 4))) ^ 2 * (Real.exp M_ψ) ^ 2 *
        ((1 + 8 * (Real.sqrt (s ^ 2 + normξ ^ 2 / 4)) ^ 2 + 12 * M_ψ ^ 2) *
            (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
          (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2))) ^ 2 +
      (4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * (Real.exp M_ψ) ^ 2 * normξ +
        112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) / (Real.pi * s)) :
    val ≤
      (4 * (Real.exp M_ψ) ^ 2 *
        ((19 + 12 * M_ψ ^ 2) * (9 * L ^ 3) +
          8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (4 * M_pot) ^ 2)) * s ^ 2 * Real.exp (-t / 2) +
      (4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * (Real.exp M_ψ) ^ 2 +
        112 * L ^ 4 * M_q * M_pot * (Real.exp M_ψ) ^ 2) * R_cut / (Real.pi * s) := by
  have hs_pos : 0 < s := by linarith
  set E_ψ : ℝ := Real.exp M_ψ
  set β : ℝ := Real.sqrt (s ^ 2 + normξ ^ 2 / 4)
  have hβ_le : β ≤ (3 / 2 : ℝ) * s := by
    have hξ_s : normξ ≤ s := hξ.trans hR_le_s
    have hξ2 : normξ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hξ_nn hξ_s 2
    have hsq : s ^ 2 + normξ ^ 2 / 4 ≤ ((3 / 2 : ℝ) * s) ^ 2 := by
      have h94 : ((3 / 2 : ℝ) * s) ^ 2 = (9 / 4 : ℝ) * s ^ 2 := by ring
      linarith [sq_nonneg s]
    calc β = Real.sqrt (s ^ 2 + normξ ^ 2 / 4) := rfl
      _ ≤ Real.sqrt (((3 / 2 : ℝ) * s) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (3 / 2 : ℝ) * s := Real.sqrt_sq (by positivity)
  have hEβ2 : (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 ≤ Real.exp (t / 2) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have harg : (2 : ℕ) * (Real.sqrt 3 * (L / 2) * β) = Real.sqrt 3 * L * β := by
      push_cast; ring
    rw [harg]
    have h1 := mul_le_mul_of_nonneg_left hβ_le (by positivity : 0 ≤ Real.sqrt 3 * L)
    have h2 : Real.sqrt 3 * L * ((3 / 2 : ℝ) * s) = t / 2 := by
      rw [hs_eq]
      field_simp [hL.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    linarith
  have hδE : δ * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 ≤ Real.exp (-t / 2) := by
    have hδ_eq : δ = Real.exp (-t) := by
      rw [ht_eq, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
    calc δ * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2
        ≤ δ * Real.exp (t / 2) := mul_le_mul_of_nonneg_left hEβ2 hδ_pos.le
      _ = Real.exp (-t) * Real.exp (t / 2) := by rw [hδ_eq]
      _ = Real.exp (-t / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hpoly : (1 + 8 * β ^ 2 + 12 * M_ψ ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
        (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 ≤
      ((19 + 12 * M_ψ ^ 2) * (9 * L ^ 3) + 8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (4 * M_pot) ^ 2) *
        s ^ 2 := by
    have hβ2 : β ^ 2 ≤ (9 / 4 : ℝ) * s ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hβ_le 2; linarith
    have hs2_ge : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs_ge_one
    have h1s : 1 / (2 * s) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsq2 : (2 * L + 1 / (2 * s)) ^ 2 ≤ (2 * L + 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hA : (1 + 8 * β ^ 2 + 12 * M_ψ ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) ≤
        (19 + 12 * M_ψ ^ 2) * (9 * L ^ 3) * s ^ 2 := by
      have h18 : 1 + 8 * β ^ 2 + 12 * M_ψ ^ 2 ≤ (19 + 12 * M_ψ ^ 2) * s ^ 2 := by
        have h12 : 12 * M_ψ ^ 2 ≤ 12 * M_ψ ^ 2 * s ^ 2 := by
          simpa using mul_le_mul_of_nonneg_left hs2_ge (by positivity : 0 ≤ 12 * M_ψ ^ 2)
        linarith
      have hL9 : L ^ 3 + (2 * L) ^ 3 * 1 ^ 2 = 9 * L ^ 3 := by ring
      rw [hL9]
      have := mul_le_mul_of_nonneg_right h18 (by positivity : 0 ≤ 9 * L ^ 3)
      linarith
    have hB : (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 ≤
        8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (4 * M_pot) ^ 2 * s ^ 2 := by
      have hB1 : (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 ≤
          8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (4 * M_pot) ^ 2 := by
        have heq1 : (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2 =
            8 * L ^ 3 * (4 * M_pot) ^ 2 * (2 * L + 1 / (2 * s)) ^ 2 := by ring
        have heq2 : 8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (4 * M_pot) ^ 2 =
            8 * L ^ 3 * (4 * M_pot) ^ 2 * (2 * L + 1 / 2) ^ 2 := by ring
        rw [heq1, heq2]; exact mul_le_mul_of_nonneg_left hsq2 (by positivity)
      have hB2 := mul_le_mul_of_nonneg_left hs2_ge
        (by positivity : 0 ≤ 8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (4 * M_pot) ^ 2)
      linarith
    linarith
  have hWsq : (Real.sqrt (2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 * E_ψ ^ 2 *
        ((1 + 8 * β ^ 2 + 12 * M_ψ ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
          (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2))) ^ 2 =
      2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 * E_ψ ^ 2 *
        ((1 + 8 * β ^ 2 + 12 * M_ψ ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
          (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2) :=
    Real.sq_sqrt (by positivity)
  change val ≤ 2 * δ * (Real.sqrt (2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 * E_ψ ^ 2 *
        ((1 + 8 * β ^ 2 + 12 * M_ψ ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
          (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2))) ^ 2 +
      (4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * E_ψ ^ 2 * normξ +
        112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2) / (Real.pi * s) at hfb
  rw [hWsq] at hfb
  have hterm1 : 2 * δ * (2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 * E_ψ ^ 2 *
        ((1 + 8 * β ^ 2 + 12 * M_ψ ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
          (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2)) ≤
      (4 * E_ψ ^ 2 *
        ((19 + 12 * M_ψ ^ 2) * (9 * L ^ 3) +
          8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (4 * M_pot) ^ 2)) * s ^ 2 * Real.exp (-t / 2) := by
    calc _ = 4 * E_ψ ^ 2 *
          ((1 + 8 * β ^ 2 + 12 * M_ψ ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
            (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2) *
          (δ * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2) := by ring
      _ ≤ 4 * E_ψ ^ 2 *
          (((19 + 12 * M_ψ ^ 2) * (9 * L ^ 3) +
            8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (4 * M_pot) ^ 2) * s ^ 2) *
          Real.exp (-t / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by positivity)) hδE
            (by positivity) (by positivity)
      _ = _ := by ring
  have hterm2 : (4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * E_ψ ^ 2 * normξ +
        112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2) / (Real.pi * s) ≤
      (4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * E_ψ ^ 2 +
        112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2) * R_cut / (Real.pi * s) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have ha : 4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * E_ψ ^ 2 * normξ ≤
        4 * L ^ 4 * M_q * (Real.sqrt 2 * (2 * L) / Real.pi + 1) * ε_A * E_ψ ^ 2 * R_cut :=
      mul_le_mul_of_nonneg_left hξ (by positivity)
    have hb : 112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2 * 1 ≤
        112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2 * R_cut :=
      mul_le_mul_of_nonneg_left hR_ge_one (by positivity)
    linarith
  linarith

/-- **Unconditional Explicit `O((log(1/δ))^{-2/7})` Logarithmic `H⁻¹(Q_L)` Stability for
Nonlinear Nonzero-Field Magnetic Calderón in 3D (Sun 1993 / NSU 1995 Regime):**
For ANY `0 < δ ≤ 1 / 4`, ANY two `C²` magnetic potentials `A₁, A₂` agreeing outside `(-L/2, L/2)³`
with the SAME (genuinely NONZERO!) magnetic field `curl3D A₁ = curl3D A₂` and small Fourier drift
`2(M_ψ + 3 M_A1)(2L) < 1/2`, ANY two continuous coercive electric potentials `q₁, q₂` (ZERO
smallness on `q₁, q₂`!), weak `H¹` DtN bound `≤ δ`, and EVERY `C²` test function `φ` supported in
`Q_L`:
`|∫_{Q_L} (q₁ - q₂) φ| ≤ C_nz(L, M_A1, M_q, M_div, ε_A) * (log(1/δ))^{-2/7} * ‖φ‖_{H¹(Q_L)}`! -/
theorem nonlinear_nonzeroField_magSchrod_log_stability_3D
    {L M_A1 M_A2 M_q M_div q_min ε_A δ : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    (hMdiv : 0 ≤ M_div) (hεA : 0 ≤ ε_A) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdiv₁ : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A₁ y j) x| ≤ M_div)
    (hA_eq_out : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = A₂ x)
    (hcurl_eq : ∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x)
    (hFour : HasMagFourierBound L A₁ ε_A)
    (hdrift_small : 2 * ((Real.sqrt 2 * (2 * L) / Real.pi) * ε_A + 3 * M_A1) * (2 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND e3 L → φ x = 0) :
    let L_tor := 2 * L
    let M_ψ : ℝ := (Real.sqrt 2 * L_tor / Real.pi) * ε_A
    let M_drift : ℝ := 2 * (M_ψ + 3 * M_A1)
    let M_pot : ℝ := M_ψ + M_ψ ^ 2 + 2 * M_A1 * M_ψ + M_A1 ^ 2 + M_q + M_div
    let E_ψ : ℝ := Real.exp M_ψ
    let D_L : ℝ := 3 * Real.sqrt 3 * L
    let t₀ : ℝ := D_L * (4 * M_drift + 8 * L * M_pot / Real.pi + 1)
    let K_W : ℝ := 4 * E_ψ ^ 2 *
      ((19 + 12 * M_ψ ^ 2) * (9 * L ^ 3) + 8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (4 * M_pot) ^ 2)
    let K_ph : ℝ :=
      (4 * L ^ 4 * M_q * (Real.sqrt 2 * L_tor / Real.pi + 1) * ε_A * E_ψ ^ 2 +
        112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2) / Real.pi ^ (5 / 2 : ℝ)
    let C_asym : ℝ :=
      (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) +
        (K_ph + 2 * M_q * Real.sqrt (L ^ 3)) * D_L ^ (2 / 7 : ℝ)
    let C_nz : ℝ := max C_asym (2 * M_q * Real.sqrt (L ^ 3) * t₀ ^ (2 / 7 : ℝ))
    |∫ x in boxSetND e3 L, (q₁ x - q₂ x) * φ x| ≤
      C_nz * (Real.log (1 / δ)) ^ (-(2 / 7 : ℝ)) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro L_tor M_ψ M_drift M_pot E_ψ D_L t₀ K_W K_ph C_asym C_nz
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hsub_cl : ∀ x ∈ boxSetND e3 L, x ∈ closedBox3 L :=
    fun _ hx => boxSetND_subset_closedBox3 L hx
  set t : ℝ := Real.log (1 / δ)
  have ht_ge_one : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := by linarith
  have hDL_pos : 0 < D_L := by dsimp only [D_L]; positivity
  have hMψ_nn : 0 ≤ M_ψ := by dsimp only [M_ψ, L_tor]; positivity
  have hMd_nn : 0 ≤ M_drift := by dsimp only [M_drift]; positivity
  have hMp_nn : 0 ≤ M_pot := by dsimp only [M_pot]; positivity
  have hφ_norm_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  by_cases ht_big : t₀ ≤ t
  · -- Asymptotic regime `t ≥ t₀`: set `s = t / D_L ≥ 1`, `R_cut = s^{2/7}`!
    set s : ℝ := t / D_L
    have hs_ge_t0 : 4 * M_drift + 8 * L * M_pot / Real.pi + 1 ≤ s := by
      rw [le_div_iff₀ hDL_pos]; dsimp only [t₀] at ht_big; linarith
    have hs_ge_one : 1 ≤ s := by
      have : 0 ≤ 4 * M_drift + 8 * L * M_pot / Real.pi := by positivity
      linarith
    have hs_pos : 0 < s := by linarith
    have hsmall_s :
        M_drift * (2 * L + 1 / (2 * s)) + M_pot * (2 * L / (2 * Real.pi * s)) ≤ 3 / 4 := by
      have ha : M_drift * (1 / (2 * s)) ≤ 1 / 8 := by
        have h1 : M_drift / (2 * s) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : 0 ≤ 8 * L * M_pot / Real.pi := by positivity
          linarith
        simpa [div_eq_mul_inv] using h1
      have hb : M_pot * (2 * L / (2 * Real.pi * s)) ≤ 1 / 8 := by
        have hrew : M_pot * (2 * L / (2 * Real.pi * s)) = (L * M_pot) / (Real.pi * s) := by
          field_simp [Real.pi_pos.ne', hs_pos.ne']
        rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 8 * L * M_pot / Real.pi ≤ s := by linarith
        have hmul := (div_le_iff₀ Real.pi_pos).mp this
        linarith
      have hsplit :
          M_drift * (2 * L + 1 / (2 * s)) = M_drift * (2 * L) + M_drift * (1 / (2 * s)) := by
        ring
      dsimp only [M_drift, M_ψ, L_tor] at hdrift_small hsplit ha ⊢
      linarith
    have hs_rem : 4 * L * M_pot / (Real.pi * s) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 8 * L * M_pot / Real.pi ≤ s := by linarith
      have hmul := (div_le_iff₀ Real.pi_pos).mp this
      have : 0 ≤ L * M_pot := by positivity
      linarith
    set R_cut : ℝ := s ^ (2 / 7 : ℝ)
    have hR_ge_one : 1 ≤ R_cut := Real.one_le_rpow hs_ge_one (by norm_num)
    have hR_pos : 0 < R_cut := by linarith
    have hR_le_s : R_cut ≤ s := by
      calc R_cut = s ^ (2 / 7 : ℝ) := rfl
        _ ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs_ge_one (by norm_num)
        _ = s := Real.rpow_one s
    set ε_R : ℝ := K_W * s ^ 2 * Real.exp (-t / 2) +
      (4 * L ^ 4 * M_q * (Real.sqrt 2 * L_tor / Real.pi + 1) * ε_A * E_ψ ^ 2 +
        112 * L ^ 4 * M_q * M_pot * E_ψ ^ 2) * R_cut / (Real.pi * s)
    have hε_nn : 0 ≤ ε_R := by dsimp only [ε_R, K_W, E_ψ, L_tor]; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun x => q₁ x - q₂ x) (-ξ)‖ ≤ ε_R := fun ξ hξ => by
      have hfb := nonlinear_nonzeroField_magSchrod_fourier_bound_3D hL hMA1 hMA2 hMq hMdiv hεA
        hδ_pos.le hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_b hA₂_b hdiv₁ hA_eq_out hcurl_eq hFour
        hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn (-ξ) hs_pos hsmall_s hs_rem
      dsimp only at hfb
      rw [norm_neg] at hfb
      exact nnz_log_stab_fourier_simplify hL hMq hεA hMp_nn hδ_pos rfl rfl hs_ge_one hR_ge_one
        hR_le_s (norm_nonneg ξ) hξ hfb
    have hqdiff_bd : ∀ x ∈ closedBox3 L, |q₁ x - q₂ x| ≤ 2 * M_q := fun x hx =>
      (abs_sub _ _).trans (by linarith [hq₁_b x hx, hq₂_b x hx])
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_q)
      hR_pos hε_nn (hq₁_c.sub hq₂_c) hqdiff_bd hlow hφ hφ_supp
    have hcomb : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_q * Real.sqrt (L ^ 3) / R_cut ≤
        C_nz * t ^ (-(2 / 7 : ℝ)) :=
      nnz_log_stability_combine (M_ψ := M_ψ) (K_W := K_W) (K_ph := K_ph) (C_asym := C_asym)
        hL hMq hεA hMp_nn hDL_pos ht_ge_one hs_ge_one
        (by dsimp only [K_W, E_ψ]; positivity) rfl rfl
        (by dsimp only [ε_R, L_tor, E_ψ])
        (by dsimp only [K_ph, L_tor, E_ψ])
        (by dsimp only [C_asym]) (le_max_left _ _)
    exact hstab.trans (mul_le_mul_of_nonneg_right hcomb hφ_norm_nn)
  · -- Pre-asymptotic regime `1 ≤ t < t₀`: direct Cauchy-Schwarz on `Q_L`!
    push Not at ht_big
    have hcs_raw := sq_integral_mul_le_boxSetND e3 L (f := fun _ => (1 : ℝ)) continuous_const
      hφ.continuous.abs
    have hvol : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    simp only [one_mul, one_pow, hvol, sq_abs] at hcs_raw
    have hφ_L1 : ∫ x in boxSetND e3 L, |φ x| ≤
        Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
      have hφ_L2 : ∫ x in boxSetND e3 L, φ x ^ 2 ≤
          ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ ^ 2 := by
        rw [h1_norm_sq_eq L (embH1 L hL φ (hφ.of_le (by norm_num))),
          h1ValNormSq_embH1 hL (hφ.of_le (by norm_num))]
        have heq_b3 : boxSetND b3 L = boxSetND e3 L := rfl
        rw [heq_b3]
        unfold h1GradNormSq
        linarith [sq_nonneg ‖h1GradLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖]
      have hnn : 0 ≤ ∫ x in boxSetND e3 L, |φ x| :=
        setIntegral_nonneg hX fun _ _ => abs_nonneg _
      have hsq : (∫ x in boxSetND e3 L, |φ x|) ^ 2 ≤
          (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact hcs_raw.trans (mul_le_mul_of_nonneg_left hφ_L2 (by positivity))
      have hφ_norm_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
      calc ∫ x in boxSetND e3 L, |φ x|
          = Real.sqrt ((∫ x in boxSetND e3 L, |φ x|) ^ 2) := (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt ((Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = _ := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg (L ^ 3)) hφ_norm_nn)
    have hpt : ∀ x ∈ boxSetND e3 L, |(q₁ x - q₂ x) * φ x| ≤ 2 * M_q * |φ x| := fun x hx => by
      rw [abs_mul]
      have hqd : |q₁ x - q₂ x| ≤ 2 * M_q :=
        (abs_sub _ _).trans (by linarith [hq₁_b x (hsub_cl x hx), hq₂_b x (hsub_cl x hx)])
      exact mul_le_mul_of_nonneg_right hqd (abs_nonneg _)
    have hdirect : |∫ x in boxSetND e3 L, (q₁ x - q₂ x) * φ x| ≤
        2 * M_q * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
      calc |∫ x in boxSetND e3 L, (q₁ x - q₂ x) * φ x|
          ≤ ∫ x in boxSetND e3 L, |(q₁ x - q₂ x) * φ x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in boxSetND e3 L, 2 * M_q * |φ x| :=
            setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR e3 L ((hq₁_c.sub hq₂_c).mul hφ.continuous).abs)
              (integrableOn_boxSetND_of_continuousR e3 L (continuous_const.mul hφ.continuous.abs))
              hX hpt
        _ = 2 * M_q * ∫ x in boxSetND e3 L, |φ x| := integral_const_mul _ _
        _ ≤ 2 * M_q * (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) :=
            mul_le_mul_of_nonneg_left hφ_L1 (by positivity)
        _ = _ := by ring
    have ht_ratio : 1 ≤ t₀ ^ (2 / 7 : ℝ) * t ^ (-(2 / 7 : ℝ)) := by
      have hpow : t ^ (2 / 7 : ℝ) ≤ t₀ ^ (2 / 7 : ℝ) :=
        Real.rpow_le_rpow ht_pos.le ht_big.le (by norm_num)
      rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ht_pos _)]
      exact hpow
    have hcoeff : 2 * M_q * Real.sqrt (L ^ 3) ≤ C_nz * t ^ (-(2 / 7 : ℝ)) := by
      calc 2 * M_q * Real.sqrt (L ^ 3)
          = (2 * M_q * Real.sqrt (L ^ 3)) * 1 := (mul_one _).symm
        _ ≤ (2 * M_q * Real.sqrt (L ^ 3)) * (t₀ ^ (2 / 7 : ℝ) * t ^ (-(2 / 7 : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_ratio (by positivity)
        _ = (2 * M_q * Real.sqrt (L ^ 3) * t₀ ^ (2 / 7 : ℝ)) * t ^ (-(2 / 7 : ℝ)) := by ring
        _ ≤ C_nz * t ^ (-(2 / 7 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)
    exact hdirect.trans (mul_le_mul_of_nonneg_right hcoeff hφ_norm_nn)

/-! ### Section 5.1: Scaling and Elementary Lattice Summability Bounds -/

/-- Linear scaling of `HasMagFourierBound`: scaling `A` by `c : ℝ` scales the weighted `ℓ¹`
shifted-Fourier bound by `|c|`. -/
theorem hasMagFourierBound_smul {L ε_A : ℝ} (c : ℝ)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA : HasMagFourierBound L A ε_A) :
    HasMagFourierBound L (fun x => c • A x) (|c| * ε_A) := by
  intro b
  obtain ⟨aHat, hsum, hconv⟩ := hA b
  refine ⟨fun j n => (c : ℂ) * aHat j n, ?_, ?_⟩
  · intro M
    have hrew : ∀ n : Fin 3 → ℤ,
        (1 + (∑ k : Fin 3, |shiftedFreq (2 * L) n k|) +
          (∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2)) *
          (∑ j : Fin 3, ‖(c : ℂ) * aHat j n‖) =
        |c| * ((1 + (∑ k : Fin 3, |shiftedFreq (2 * L) n k|) +
          (∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2)) * (∑ j : Fin 3, ‖aHat j n‖)) := fun n => by
      have hs : ∑ j : Fin 3, ‖(c : ℂ) * aHat j n‖ = |c| * ∑ j : Fin 3, ‖aHat j n‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hs]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum M) (abs_nonneg c)
  · intro ε hε
    by_cases hc : c = 0
    · refine ⟨∅, fun M _ j x _ => ?_⟩
      subst hc
      have h0 : magPotTruncM b (2 * L) (fun j n => ((0 : ℝ) : ℂ) * aHat j n) M j x = 0 := by
        unfold magPotTruncM; simp
      rw [h0]
      simp only [zero_smul, inner_zero_right, Complex.ofReal_zero, sub_zero, norm_zero]
      exact hε.le
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      obtain ⟨M₀, hM₀⟩ := hconv (ε / |c|) (div_pos hε hc_pos)
      refine ⟨M₀, fun M hM j x hx => ?_⟩
      have htr : magPotTruncM b (2 * L) (fun j n => (c : ℂ) * aHat j n) M j x =
          (c : ℂ) * magPotTruncM b (2 * L) aHat M j x := by
        unfold magPotTruncM
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [htr, inner_smul_right, Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc |c| * ‖(⟪b j, A x⟫ : ℂ) - magPotTruncM b (2 * L) aHat M j x‖
          ≤ |c| * (ε / |c|) := mul_le_mul_of_nonneg_left (hM₀ M hM j x hx) hc_pos.le
        _ = ε := mul_div_cancel₀ ε hc_pos.ne'

private lemma sum_inv_succ_sq_le_two (N : ℕ) :
    ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ r =>
      have htel : ∀ n : ℕ,
          ∑ m ∈ Finset.range (n + 1), (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
            2 - (((n + 1 : ℕ) : ℝ))⁻¹ := by
        intro n
        induction n with
        | zero => norm_num
        | succ p ihp =>
          rw [Finset.sum_range_succ]
          have hp1 : (0 : ℝ) < (p + 1 : ℕ) := by positivity
          have hp2 : (0 : ℝ) < (p + 2 : ℕ) := by positivity
          have hstep : (((p + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
              (((p + 1 : ℕ) : ℝ))⁻¹ - (((p + 2 : ℕ) : ℝ))⁻¹ := by
            have hdiff : (((p + 1 : ℕ) : ℝ))⁻¹ - (((p + 2 : ℕ) : ℝ))⁻¹ =
                (((p + 1 : ℕ) : ℝ) * ((p + 2 : ℕ) : ℝ))⁻¹ := by
              field_simp [hp1.ne', hp2.ne']
              push_cast; ring
            rw [hdiff]
            refine inv_anti₀ (mul_pos hp1 hp2) ?_
            have hle : ((p + 1 : ℕ) : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
            nlinarith
          have hcast : ((p + 1 + 1 : ℕ) : ℝ) = ((p + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast] at hstep ⊢
          linarith
      have hle := htel (r + 1)
      have hpos : (0 : ℝ) ≤ (((r + 1 + 1 : ℕ) : ℝ))⁻¹ := by positivity
      linarith

private lemma inv_max_one_abs_sq_sum_le (F : Finset ℤ) :
    ∑ k ∈ F, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ ≤ 5 := by
  have hnn : ∀ k : ℤ, 0 ≤ ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ := fun _ => by positivity
  let N : ℕ := F.sup (fun k => k.natAbs) + 1
  have hsub : F ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc]
    have habs : k.natAbs ≤ F.sup (fun m => m.natAbs) :=
      Finset.le_sup (f := fun m : ℤ => m.natAbs) hk
    have hlt : (k.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast habs.trans (Nat.le_succ _)
    have h1 : -((k.natAbs : ℤ)) ≤ k := by rcases Int.natAbs_eq k with h | h <;> omega
    have h2 : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
    constructor <;> omega
  calc ∑ k ∈ F, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _
    _ ≤ 1 + 2 * ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have hpart : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆
            insert (0 : ℤ) ((Finset.range N).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ)) ∪
              (Finset.range N).image (fun m : ℕ => -((m + 1 : ℕ) : ℤ))) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image]
          by_cases hk0 : k = 0
          · exact Or.inl hk0
          · right
            by_cases hkp : 0 < k
            · left
              refine ⟨(k - 1).toNat, ?_, ?_⟩
              · rw [Finset.mem_range]; omega
              · omega
            · right
              refine ⟨(-k - 1).toNat, ?_, ?_⟩
              · rw [Finset.mem_range]; omega
              · omega
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k : ℤ => ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹) hpart fun k _ _ => hnn k
        have h2 : ∑ k ∈ insert (0 : ℤ)
              ((Finset.range N).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ)) ∪
                (Finset.range N).image (fun m : ℕ => -((m + 1 : ℕ) : ℤ))),
              ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ ≤
            ((max (1 : ℝ) |((0 : ℤ) : ℝ)|) ^ 2)⁻¹ +
              (∑ k ∈ (Finset.range N).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ)),
                ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ +
              ∑ k ∈ (Finset.range N).image (fun m : ℕ => -((m + 1 : ℕ) : ℤ)),
                ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹) := by
          have hins : ∀ (a : ℤ) (s : Finset ℤ),
              ∑ k ∈ insert a s, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ ≤
                ((max (1 : ℝ) |(a : ℝ)|) ^ 2)⁻¹ + ∑ k ∈ s, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ := by
            intro a s
            by_cases ha : a ∈ s
            · rw [Finset.insert_eq_of_mem ha]; linarith [hnn a]
            · rw [Finset.sum_insert ha]
          have hunion : ∀ s₁ s₂ : Finset ℤ,
              ∑ k ∈ s₁ ∪ s₂, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ ≤
                (∑ k ∈ s₁, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹) +
                  ∑ k ∈ s₂, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ := fun s₁ s₂ => by
            have hui := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂)
              (f := fun k : ℤ => ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹)
            have hi : 0 ≤ ∑ k ∈ s₁ ∩ s₂, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ :=
              Finset.sum_nonneg fun k _ => hnn k
            linarith
          refine (hins 0 _).trans ?_
          exact add_le_add le_rfl (hunion _ _)
        have h0val : ((max (1 : ℝ) |((0 : ℤ) : ℝ)|) ^ 2)⁻¹ = 1 := by norm_num
        have hpos_sum :
            ∑ k ∈ (Finset.range N).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ)),
              ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ ≤
            ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine (Finset.sum_image_le_of_nonneg fun _ _ => hnn _).trans_eq ?_
          refine Finset.sum_congr rfl fun m _ => ?_
          have hge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right hge]
        have hneg_sum :
            ∑ k ∈ (Finset.range N).image (fun m : ℕ => -((m + 1 : ℕ) : ℤ)),
              ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ ≤
            ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          refine (Finset.sum_image_le_of_nonneg fun _ _ => hnn _).trans_eq ?_
          refine Finset.sum_congr rfl fun m _ => ?_
          have hge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (by positivity),
            max_eq_right hge]
        linarith
    _ ≤ 1 + 2 * 2 := by linarith [sum_inv_succ_sq_le_two N]
    _ = 5 := by norm_num

private lemma inv_max_one_abs_sq_prod3_sum_le (M : Finset (Fin 3 → ℤ)) :
    ∑ n ∈ M, ∏ j : Fin 3, ((max (1 : ℝ) |(n j : ℝ)|) ^ 2)⁻¹ ≤ 125 := by
  let F : Fin 3 → Finset ℤ := fun j => M.image (fun n => n j)
  have hsub : M ⊆ Fintype.piFinset F := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro j
    exact Finset.mem_image_of_mem (fun m : Fin 3 → ℤ => m j) hn
  calc ∑ n ∈ M, ∏ j : Fin 3, ((max (1 : ℝ) |(n j : ℝ)|) ^ 2)⁻¹
      ≤ ∑ n ∈ Fintype.piFinset F, ∏ j : Fin 3, ((max (1 : ℝ) |(n j : ℝ)|) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => by positivity
    _ = ∏ j : Fin 3, ∑ k ∈ F j, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ := by
        rw [Finset.prod_univ_sum]
    _ ≤ 125 := by
        rw [Fin.prod_univ_three]
        have h0 := inv_max_one_abs_sq_sum_le (F 0)
        have h1 := inv_max_one_abs_sq_sum_le (F 1)
        have h2 := inv_max_one_abs_sq_sum_le (F 2)
        have n1 : 0 ≤ ∑ k ∈ F 1, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ :=
          Finset.sum_nonneg fun _ _ => by positivity
        have n2 : 0 ≤ ∑ k ∈ F 2, ((max (1 : ℝ) |(k : ℝ)|) ^ 2)⁻¹ :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h01 := mul_le_mul h0 h1 n1 (by norm_num)
        have h012 := mul_le_mul h01 h2 n2 (by norm_num)
        linarith

/-! ### Section 5.2: Iterated Directional Derivatives and Frame-Independent Bounds -/

/-- `k`-fold directional derivative of `f : R3 → ℂ` along `b j`. -/
noncomputable def iterDirDeriv (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3) :
    ℕ → (R3 → ℂ) → (R3 → ℂ)
  | 0, f => f
  | k + 1, f => dirDeriv b j (iterDirDeriv b j k f)

private lemma contDiff_dirDeriv_top (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {f : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (dirDeriv b j f) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp hfd

private lemma contDiff_iterDirDeriv_top (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    (k : ℕ) {f : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (iterDirDeriv b j k f) := by
  induction k with
  | zero => exact hf
  | succ m ih => exact contDiff_dirDeriv_top b j ih

private lemma iterDirDeriv_eq_zero_of_open_zero (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {U : Set R3} (hU : IsOpen U) (k : ℕ) {f : R3 → ℂ}
    (hf0 : ∀ x ∈ U, f x = 0) :
    ∀ x ∈ U, iterDirDeriv b j k f x = 0 := by
  induction k with
  | zero => exact hf0
  | succ m ih =>
    intro x hx
    have hloc : iterDirDeriv b j m f =ᶠ[𝓝 x] 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih y hy
    unfold iterDirDeriv dirDeriv
    have h0 : (0 : R3 → ℂ) = fun _ => 0 := rfl
    rw [hloc.fderiv_eq, h0, fderiv_const_apply, zero_apply]

private lemma iteratedFDeriv_congr_dim {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : R3 → ℂ) (x : R3)
    (v : Fin n₂ → R3) :
    iteratedFDeriv ℝ n₁ f x (fun i => v (i.cast h)) = iteratedFDeriv ℝ n₂ f x v := by
  subst h; rfl

private lemma iterDirDeriv_iteratedFDeriv (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {f : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ (k r : ℕ) (v : Fin r → R3), (∀ i, ‖v i‖ = 1) →
      ∃ w : Fin (k + r) → R3, (∀ i, ‖w i‖ = 1) ∧
        ∀ x, iterDirDeriv b j k (fun y => iteratedFDeriv ℝ r f y v) x =
          iteratedFDeriv ℝ (k + r) f x w := by
  intro k
  induction k with
  | zero =>
    intro r v hv
    refine ⟨fun i => v (i.cast (zero_add r)), fun i => hv _, fun x => ?_⟩
    simp only [iterDirDeriv]
    exact (iteratedFDeriv_congr_dim (zero_add r) f x v).symm
  | succ m ih =>
    intro r v hv
    obtain ⟨w, hw_norm, hw_eq⟩ := ih r v hv
    have hfun : iterDirDeriv b j m (fun y => iteratedFDeriv ℝ r f y v) =
        fun y => iteratedFDeriv ℝ (m + r) f y w := funext hw_eq
    have heq_idx : (m + 1) + r = (m + r) + 1 := by omega
    let w' : Fin ((m + r) + 1) → R3 := Fin.cons (b j) w
    have hw'_norm : ∀ i : Fin ((m + r) + 1), ‖w' i‖ = 1 := fun i => by
      refine Fin.cases ?_ (fun t => ?_) i
      · simp [w', b.orthonormal.1 j]
      · simp [w', hw_norm t]
    refine ⟨fun i => w' (i.cast heq_idx), fun i => hw'_norm _, fun x => ?_⟩
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + r) f) x :=
      ((hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x)
    have hstep : dirDeriv b j (fun y => iteratedFDeriv ℝ (m + r) f y w) x =
        iteratedFDeriv ℝ ((m + r) + 1) f x w' := by
      unfold dirDeriv
      have hsucc := hdiff.iteratedFDeriv_succ_apply_left' (m := w')
      simpa [w'] using hsucc.symm
    have hlhs : iterDirDeriv b j (m + 1) (fun y => iteratedFDeriv ℝ r f y v) x =
        iteratedFDeriv ℝ ((m + r) + 1) f x w' := by
      change dirDeriv b j (iterDirDeriv b j m (fun y => iteratedFDeriv ℝ r f y v)) x = _
      rw [hfun, hstep]
    rw [hlhs]
    exact (iteratedFDeriv_congr_dim heq_idx f x w').symm

private lemma norm_iterDirDeriv3_le (b : OrthonormalBasis (Fin 3) ℝ R3)
    {f : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k₀ k₁ k₂ : ℕ) (x : R3) :
    ‖iterDirDeriv b 0 k₀ (iterDirDeriv b 1 k₁ (iterDirDeriv b 2 k₂ f)) x‖ ≤
      ‖iteratedFDeriv ℝ (k₀ + (k₁ + k₂)) f x‖ := by
  have hf0 : f = fun y => iteratedFDeriv ℝ 0 f y Fin.elim0 := funext fun y => by
    simp [iteratedFDeriv_zero_apply]
  obtain ⟨w₂, hw₂_n, hw₂_eq⟩ := iterDirDeriv_iteratedFDeriv b 2 hf k₂ 0 Fin.elim0
    (fun i => Fin.elim0 i)
  have hf2 : iterDirDeriv b 2 k₂ f = fun y => iteratedFDeriv ℝ (k₂ + 0) f y w₂ := by
    rw [hf0]; exact funext hw₂_eq
  obtain ⟨w₁, hw₁_n, hw₁_eq⟩ := iterDirDeriv_iteratedFDeriv b 1 hf k₁ (k₂ + 0) w₂ hw₂_n
  have hf1 : iterDirDeriv b 1 k₁ (iterDirDeriv b 2 k₂ f) =
      fun y => iteratedFDeriv ℝ (k₁ + (k₂ + 0)) f y w₁ := by
    rw [hf2]; exact funext hw₁_eq
  obtain ⟨w₀, hw₀_n, hw₀_eq⟩ := iterDirDeriv_iteratedFDeriv b 0 hf k₀ (k₁ + (k₂ + 0)) w₁ hw₁_n
  have hval : iterDirDeriv b 0 k₀ (iterDirDeriv b 1 k₁ (iterDirDeriv b 2 k₂ f)) x =
      iteratedFDeriv ℝ (k₀ + (k₁ + (k₂ + 0))) f x w₀ := by
    rw [hf1]; exact hw₀_eq x
  rw [hval]
  have hle := (iteratedFDeriv ℝ (k₀ + (k₁ + (k₂ + 0))) f x).le_opNorm w₀
  have hprod : ∏ i : Fin (k₀ + (k₁ + (k₂ + 0))), ‖w₀ i‖ = 1 :=
    Finset.prod_eq_one fun i _ => hw₀_n i
  rw [hprod, mul_one] at hle
  have hdim : k₀ + (k₁ + (k₂ + 0)) = k₀ + (k₁ + k₂) := by omega
  refine hle.trans_eq ?_
  rw [hdim]

private lemma norm_iteratedFDeriv_inner_comp_le {u : R3} (hu : ‖u‖ = 1)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (r : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ r (fun y => (⟪u, A y⟫ : ℂ)) x‖ ≤ ‖iteratedFDeriv ℝ r A x‖ := by
  let L_u : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ u)
  have hfun : (fun y => (⟪u, A y⟫ : ℂ)) = L_u ∘ A := funext fun y => rfl
  rw [hfun, L_u.iteratedFDeriv_comp_left (hA.contDiffAt) (by simp)]
  have hLu_norm : ‖L_u‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [L_u, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
      Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = ‖v‖ := by rw [hu, one_mul]
  calc ‖L_u.compContinuousMultilinearMap (iteratedFDeriv ℝ r A x)‖
      ≤ ‖L_u‖ * ‖iteratedFDeriv ℝ r A x‖ := L_u.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ r A x‖ := mul_le_mul_of_nonneg_right hLu_norm (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ r A x‖ := one_mul _

/-! ### Section 5.3: Axis-Aligned Shifted-Fourier IBP and Torus Uniform Convergence -/

private lemma ibp_shiftedMode_step (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (j : Fin 3) (n : Fin 3 → ℤ) {f : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf0 : ∀ x : R3, (3 / 4 : ℝ) * L ^ 2 < ‖x‖ ^ 2 → f x = 0) :
    (Complex.I * (shiftedFreq (2 * L) n j : ℂ)) *
        ∫ x in boxSetND b (2 * L), f x * star (shiftedMode b (2 * L) n x) =
      ∫ x in boxSetND b (2 * L), dirDeriv b j f x * star (shiftedMode b (2 * L) n x) := by
  have hL_tor : 0 < 2 * L := by positivity
  have hstar_eq : ∀ x : R3, star (shiftedMode b (2 * L) n x) =
      Complex.exp (-Complex.I * ∑ k : Fin 3, (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, x⟫ : ℂ)) := by
    intro x
    unfold shiftedMode
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_sum, neg_mul]
    push_cast; ring
  have hstar_cont : Continuous (fun x => star (shiftedMode b (2 * L) n x)) := by
    have hlin : Continuous (fun x : R3 =>
        -Complex.I * ∑ k : Fin 3, (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, x⟫ : ℂ)) :=
      continuous_const.mul (nnz_cont_finset_sum _ fun k _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))
    have hfn : (fun x => star (shiftedMode b (2 * L) n x)) = Complex.exp ∘
        (fun x => -Complex.I * ∑ k : Fin 3, (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, x⟫ : ℂ)) :=
      funext hstar_eq
    rw [hfn]; exact Complex.continuous_exp.comp hlin
  have hcf : Continuous (fun x => f x * star (shiftedMode b (2 * L) n x)) :=
    hf.continuous.mul hstar_cont
  have hcdf : Continuous (fun x => dirDeriv b j f x * star (shiftedMode b (2 * L) n x)) :=
    (contDiff_dirDeriv_top b j hf).continuous.mul hstar_cont
  rw [integral_boxSetND_eq_iterated b hL_tor j hcf,
    integral_boxSetND_eq_iterated b hL_tor j hcdf, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 (2 * L)) fun y _ => ?_
  have hhalf_lo : -(2 * L) / 2 = -L := by ring
  have hhalf_hi : (2 * L) / 2 = L := by ring
  rw [hhalf_lo, hhalf_hi, ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℂ := fun t => f (boxPoint b j t y) * star (shiftedMode b (2 * L) n (boxPoint b j t y))
  have hstar_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => star (shiftedMode b (2 * L) n (boxPoint b j s y)))
        ((-Complex.I * (shiftedFreq (2 * L) n j : ℂ)) *
          star (shiftedMode b (2 * L) n (boxPoint b j t y))) t := fun t => by
    have harg : ∀ s : ℝ, -Complex.I * ∑ k : Fin 3,
          (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, boxPoint b j s y⟫ : ℂ) =
        (-Complex.I * (shiftedFreq (2 * L) n j : ℂ)) * (s : ℂ) +
          (-Complex.I * ∑ k ∈ Finset.univ.erase j,
            (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, boxPoint b j 0 y⟫ : ℂ)) := fun s => by
      have hsplit : ∑ k : Fin 3, (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, boxPoint b j s y⟫ : ℂ) =
          (shiftedFreq (2 * L) n j : ℂ) * (⟪b j, boxPoint b j s y⟫ : ℂ) +
            ∑ k ∈ Finset.univ.erase j,
              (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, boxPoint b j s y⟫ : ℂ) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      rw [hsplit]
      have hkj : ⟪b j, boxPoint b j s y⟫ = s := boxPoint_inner_same b j s y
      have hkne : ∀ k ∈ Finset.univ.erase j, ⟪b k, boxPoint b j s y⟫ = ⟪b k, boxPoint b j 0 y⟫ := by
        intro k hk
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hk)
        rw [boxPoint_inner_succAbove, boxPoint_inner_succAbove]
      rw [hkj, Finset.sum_congr rfl fun k hk => by rw [hkne k hk]]
      ring
    have hfun : (fun s : ℝ => star (shiftedMode b (2 * L) n (boxPoint b j s y))) =
        fun s : ℝ => Complex.exp ((-Complex.I * (shiftedFreq (2 * L) n j : ℂ)) * (s : ℂ) +
          (-Complex.I * ∑ k ∈ Finset.univ.erase j,
            (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, boxPoint b j 0 y⟫ : ℂ))) :=
      funext fun s => by rw [hstar_eq, harg s]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => (-Complex.I * (shiftedFreq (2 * L) n j : ℂ)) * (s : ℂ) +
        (-Complex.I * ∑ k ∈ Finset.univ.erase j,
          (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, boxPoint b j 0 y⟫ : ℂ)))
        (-Complex.I * (shiftedFreq (2 * L) n j : ℂ)) t := by
      have hid := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (-Complex.I * (shiftedFreq (2 * L) n j : ℂ))
      simpa using hid.add_const (-Complex.I * ∑ k ∈ Finset.univ.erase j,
        (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, boxPoint b j 0 y⟫ : ℂ))
    exact h1.cexp.congr_deriv (by rw [hstar_eq, harg t]; ring)
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (dirDeriv b j f (boxPoint b j t y) *
          star (shiftedMode b (2 * L) n (boxPoint b j t y)) -
        (Complex.I * (shiftedFreq (2 * L) n j : ℂ)) *
          (f (boxPoint b j t y) * star (shiftedMode b (2 * L) n (boxPoint b j t y)))) t := by
    intro t
    have hf_d := hasDerivAt_comp_boxPoint b j (hf.of_le (by norm_num)) y t
    have hprod := hf_d.mul (hstar_deriv t)
    refine hprod.congr_deriv ?_; ring
  have hbp_cont : Continuous (fun t : ℝ => boxPoint b j t y) := by
    unfold boxPoint
    refine b.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp ?_)
    refine continuous_pi fun k => ?_
    by_cases hkj : k = j
    · subst hkj
      simp_rw [Fin.insertNth_apply_same]
      exact continuous_id
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
      simp_rw [Fin.insertNth_apply_succAbove]
      exact continuous_const
  have hint1 : IntervalIntegrable (fun t => dirDeriv b j f (boxPoint b j t y) *
      star (shiftedMode b (2 * L) n (boxPoint b j t y))) volume (-L) L :=
    (hcdf.comp hbp_cont).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => (Complex.I * (shiftedFreq (2 * L) n j : ℂ)) *
      (f (boxPoint b j t y) * star (shiftedMode b (2 * L) n (boxPoint b j t y)))) volume (-L) L :=
    (continuous_const.mul (hcf.comp hbp_cont)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t)
    (hint1.sub hint2)
  have hbd_zero : ∀ t : ℝ, |t| = L → f (boxPoint b j t y) = 0 := fun t ht => by
    apply hf0
    have hcoord : ⟪b j, boxPoint b j t y⟫ = t := boxPoint_inner_same b j t y
    have hle : |t| ≤ ‖boxPoint b j t y‖ := by
      calc |t| = |⟪b j, boxPoint b j t y⟫| := by rw [hcoord]
        _ ≤ ‖b j‖ * ‖boxPoint b j t y‖ := abs_real_inner_le_norm _ _
        _ = ‖boxPoint b j t y‖ := by rw [b.orthonormal.1 j, one_mul]
    rw [ht] at hle
    have hsq : L ^ 2 ≤ ‖boxPoint b j t y‖ ^ 2 := pow_le_pow_left₀ hL.le hle 2
    nlinarith [sq_pos_of_pos hL]
  have hgL : g L = 0 := by simp [g, hbd_zero L (abs_of_pos hL)]
  have hgNegL : g (-L) = 0 := by simp [g, hbd_zero (-L) (by rw [abs_neg, abs_of_pos hL])]
  rw [hgL, hgNegL, sub_zero, intervalIntegral.integral_sub hint1 hint2] at hftc
  exact (sub_eq_zero.mp hftc).symm

private lemma ibp_shiftedMode_iter (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (j : Fin 3) (n : Fin 3 → ℤ) (k : ℕ) {f : R3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf0 : ∀ x : R3, (3 / 4 : ℝ) * L ^ 2 < ‖x‖ ^ 2 → f x = 0) :
    (Complex.I * (shiftedFreq (2 * L) n j : ℂ)) ^ k *
        ∫ x in boxSetND b (2 * L), f x * star (shiftedMode b (2 * L) n x) =
      ∫ x in boxSetND b (2 * L),
        iterDirDeriv b j k f x * star (shiftedMode b (2 * L) n x) := by
  induction k with
  | zero => simp [iterDirDeriv]
  | succ m ih =>
    have hU : IsOpen {x : R3 | (3 / 4 : ℝ) * L ^ 2 < ‖x‖ ^ 2} :=
      isOpen_lt continuous_const (continuous_norm.pow 2)
    have hcd_m : ContDiff ℝ (⊤ : ℕ∞) (iterDirDeriv b j m f) := contDiff_iterDirDeriv_top b j m hf
    have h0_m : ∀ x : R3, (3 / 4 : ℝ) * L ^ 2 < ‖x‖ ^ 2 → iterDirDeriv b j m f x = 0 :=
      iterDirDeriv_eq_zero_of_open_zero b j hU m hf0
    rw [pow_succ', mul_assoc, ih]
    exact ibp_shiftedMode_step b hL j n hcd_m h0_m

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Continuous periodic lift of a compactly supported `h : R3 → ℂ` (twisted by
`exp(-i π u₂)`) to `UnitAddTorus (Fin 3)`. -/
private noncomputable def twistedTorusFun (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (h : R3 → ℂ) (τ : UnitAddTorus (Fin 3)) : ℂ :=
  let u := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1
  Complex.exp (-Complex.I * (Real.pi * (u 2 : ℂ))) * h (torusToBox b (2 * L) τ)

private lemma continuous_twistedTorusFun (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    {h : R3 → ℂ} (hh : Continuous h)
    (hh0 : ∀ x : R3, (3 / 4 : ℝ) * L ^ 2 < ‖x‖ ^ 2 → h x = 0) :
    Continuous (twistedTorusFun b L h) := by
  let q : (Fin 3 → ℝ) → UnitAddTorus (Fin 3) := fun u k => (u k : UnitAddCircle)
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk
  rw [← hq.continuous_comp_iff, continuous_iff_continuousAt]
  intro u₀
  let rep : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u =>
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) (q u)).1
  have hrep_mem : ∀ u k, rep u k ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := fun u k =>
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) (q u)).2 k
  have hrep_eq : ∀ u k, ((rep u k : ℝ) : UnitAddCircle) = (u k : UnitAddCircle) := fun u k => by
    have hinv :=
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ))).symm_apply_apply
      (q u)
    exact congrFun hinv k
  have hrep_of_Ioc : ∀ (v : Fin 3 → ℝ), (∀ k, v k ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)) →
      rep v = v := fun v hv => by
    let v' : {x : Fin 3 → ℝ // ∀ k, x k ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)} := ⟨v, hv⟩
    have hinv :=
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ))).apply_symm_apply
      v'
    exact congrArg Subtype.val hinv
  have hrep_int : ∀ u k, ∃ m : ℤ, u k - rep u k = (m : ℝ) := fun u k => by
    have heq := (QuotientAddGroup.eq).mp (hrep_eq u k)
    rw [AddSubgroup.mem_zmultiples_iff] at heq
    obtain ⟨m, hm⟩ := heq
    refine ⟨m, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hm ⊢
    linarith
  have hzero_of_abs : ∀ u : Fin 3 → ℝ, (∃ k : Fin 3, 7 / 16 < |rep u k|) →
      (twistedTorusFun b L h ∘ q) u = 0 := by
    intro u ⟨k, hk⟩
    simp only [Function.comp_apply, twistedTorusFun]
    have hcoord : ⟪b k, torusToBox b (2 * L) (q u)⟫ = (2 * L) * rep u k := by
      unfold torusToBox
      rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    have hnorm_lb : (7 / 8 : ℝ) * L < ‖torusToBox b (2 * L) (q u)‖ := by
      have h1 : (2 * L) * |rep u k| ≤ ‖torusToBox b (2 * L) (q u)‖ := by
        calc (2 * L) * |rep u k| = |2 * L * rep u k| := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * L)]
          _ = |⟪b k, torusToBox b (2 * L) (q u)⟫| := by rw [hcoord]
          _ ≤ ‖b k‖ * ‖torusToBox b (2 * L) (q u)‖ := abs_real_inner_le_norm _ _
          _ = ‖torusToBox b (2 * L) (q u)‖ := by rw [b.orthonormal.1 k, one_mul]
      nlinarith
    have hsq : (3 / 4 : ℝ) * L ^ 2 < ‖torusToBox b (2 * L) (q u)‖ ^ 2 := by
      have h78 : ((7 / 8 : ℝ) * L) ^ 2 < ‖torusToBox b (2 * L) (q u)‖ ^ 2 :=
        pow_lt_pow_left₀ hnorm_lb (by positivity) (by norm_num)
      nlinarith [sq_pos_of_pos hL]
    rw [hh0 _ hsq, mul_zero]
  by_cases hfar : ∃ k : Fin 3, 15 / 32 ≤ |rep u₀ k|
  · -- Near the boundary of `(-1/2, 1/2]³`: function is identically 0 on an open neighborhood!
    obtain ⟨k, hk⟩ := hfar
    obtain ⟨m, hm⟩ := hrep_int u₀ k
    have hmem0 := hrep_mem u₀ k
    let V : Set (Fin 3 → ℝ) := {u | |u k - u₀ k| < 1 / 32}
    have hV_open : IsOpen V := isOpen_lt (((continuous_apply k).sub continuous_const).abs)
      continuous_const
    have hu₀_V : u₀ ∈ V := by simp [V]
    have hloc : (twistedTorusFun b L h ∘ q) =ᶠ[𝓝 u₀] 0 := by
      filter_upwards [hV_open.mem_nhds hu₀_V] with u hu
      apply hzero_of_abs u
      refine ⟨k, ?_⟩
      obtain ⟨m', hm'⟩ := hrep_int u k
      have hdiff : |((m' - m : ℤ) : ℝ) + (rep u k - rep u₀ k)| < 1 / 32 := by
        have heq : ((m' - m : ℤ) : ℝ) + (rep u k - rep u₀ k) = u k - u₀ k := by
          push_cast; linarith
        rw [heq]; exact hu
      have hru := hrep_mem u k
      -- Since `|rep u₀ k| ∈ [15/32, 1/2]` and `u k - u₀ k ∈ (-1/32, 1/32)`, `|rep u k| > 7/16`:
      by_contra hle
      push Not at hle
      have hru_lo : -(7 / 16 : ℝ) ≤ rep u k := (abs_le.mp hle).1
      have hru_hi : rep u k ≤ 7 / 16 := (abs_le.mp hle).2
      have hdist : ∀ z : ℤ, 1 / 32 ≤ |(z : ℝ) + (rep u k - rep u₀ k)| := fun z => by
        rcases le_abs.mp hk with hk_pos | hk_neg
        · have hr0_hi : rep u₀ k ≤ 1 / 2 := by linarith [hmem0.2]
          by_cases hz0 : z = 0
          · subst hz0; simp only [Int.cast_zero, zero_add]
            rw [abs_of_neg (by linarith)]; linarith
          · by_cases hzp : 1 ≤ z
            · have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzp
              rw [abs_of_nonneg (by linarith)]; linarith
            · have hzm : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
              rw [abs_of_neg (by linarith)]; linarith
        · have hr0_lo : -(1 / 2 : ℝ) < rep u₀ k := by linarith [hmem0.1]
          by_cases hz0 : z = 0
          · subst hz0; simp only [Int.cast_zero, zero_add]
            rw [abs_of_nonneg (by linarith)]; linarith
          · by_cases hzp : 1 ≤ z
            · have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzp
              rw [abs_of_nonneg (by linarith)]; linarith
            · have hzm : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
              rw [abs_of_neg (by linarith)]; linarith
      linarith [hdist (m' - m)]
    exact continuousAt_const.congr hloc.symm
  · -- Strictly inside `(-15/32, 15/32)³`: `rep u = u - m` locally!
    push Not at hfar
    have hm_ex : ∀ k : Fin 3, ∃ m : ℤ, u₀ k - rep u₀ k = (m : ℝ) := fun k => hrep_int u₀ k
    choose m hm using hm_ex
    let U : Set (Fin 3 → ℝ) := {u | ∀ k : Fin 3, |u k - u₀ k| < 1 / 32}
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋂ k : Fin 3, {u : Fin 3 → ℝ | |u k - u₀ k| < 1 / 32} := by
        ext u; simp [U]
      rw [hU_eq]
      exact isOpen_iInter_of_finite fun k =>
        isOpen_lt (((continuous_apply k).sub continuous_const).abs) continuous_const
    have hu₀_U : u₀ ∈ U := fun k => by simp
    let g_loc : (Fin 3 → ℝ) → ℂ := fun u =>
      Complex.exp (-Complex.I * (Real.pi * ((u 2 - (m 2 : ℝ) : ℝ) : ℂ))) *
        h (b.repr.symm (WithLp.toLp 2 (fun k => (2 * L) * (u k - (m k : ℝ)))))
    have hg_cont : Continuous g_loc := by
      have hcoord : Continuous (fun u : Fin 3 → ℝ =>
          b.repr.symm (WithLp.toLp 2 (fun k => (2 * L) * (u k - (m k : ℝ))))) :=
        b.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun k => continuous_const.mul ((continuous_apply k).sub continuous_const)))
      have hexp : Continuous (fun u : Fin 3 → ℝ =>
          Complex.exp (-Complex.I * (Real.pi * ((u 2 - (m 2 : ℝ) : ℝ) : ℂ)))) :=
        Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul
          (Complex.continuous_ofReal.comp ((continuous_apply 2).sub continuous_const))))
      exact hexp.mul (hh.comp hcoord)
    have hloc : (twistedTorusFun b L h ∘ q) =ᶠ[𝓝 u₀] g_loc := by
      filter_upwards [hU_open.mem_nhds hu₀_U] with u hu
      have hshift_mem : ∀ k : Fin 3,
          u k - (m k : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := fun k => by
        have h1 := abs_lt.mp (hfar k)
        have h2 := abs_lt.mp (hu k)
        have h3 := hm k
        constructor <;> linarith
      have hq_shift : q (fun k => u k - (m k : ℝ)) = q u := by
        funext k
        simp only [q]
        rw [QuotientAddGroup.eq]
        rw [AddSubgroup.mem_zmultiples_iff]
        refine ⟨m k, ?_⟩
        simp only [zsmul_eq_mul, mul_one]; ring
      have hrep_u : rep u = fun k => u k - (m k : ℝ) := by
        have h1 : rep u = rep (fun k => u k - (m k : ℝ)) := by simp only [rep, hq_shift]
        rw [h1, hrep_of_Ioc _ hshift_mem]
      simp only [Function.comp_apply, twistedTorusFun, g_loc]
      change Complex.exp (-Complex.I * (Real.pi * ((rep u 2 : ℝ) : ℂ))) *
          h (b.repr.symm (WithLp.toLp 2 (fun k => (2 * L) * rep u k))) = _
      rw [hrep_u]
    exact hg_cont.continuousAt.congr hloc.symm

private lemma mFourierCoeff_twistedTorusFun (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L : ℝ} (hL : 0 < L) {h : R3 → ℂ} (hh : Continuous h) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (twistedTorusFun b L h) n =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
        ∫ x in boxSetND b (2 * L), h x * star (shiftedMode b (2 * L) n x) := by
  have hL_tor : 0 < 2 * L := by positivity
  have hmode_rel : ∀ τ : UnitAddTorus (Fin 3),
      UnitAddTorus.mFourier (-n) τ • twistedTorusFun b L h τ =
        h (torusToBox b (2 * L) τ) * star (shiftedMode b (2 * L) n (torusToBox b (2 * L) τ)) := by
    intro τ
    let u := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1
    have hτ_eq : ∀ k : Fin 3, τ k = (u k : UnitAddCircle) := fun k => by
      have hinv :=
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ))).symm_apply_apply
        τ
      exact (congrFun hinv k).symm
    have hcoord : ∀ k : Fin 3, ⟪b k, torusToBox b (2 * L) τ⟫ = (2 * L) * u k := fun k => by
      unfold torusToBox
      rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    have hmf : UnitAddTorus.mFourier (-n) τ =
        Complex.exp (-2 * Real.pi * Complex.I * ∑ k : Fin 3, (n k : ℂ) * (u k : ℂ)) := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, hτ_eq,
        fourier_coe_apply, Int.cast_neg, Complex.ofReal_one, div_one]
      rw [← Complex.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hstar : star (shiftedMode b (2 * L) n (torusToBox b (2 * L) τ)) =
        Complex.exp (-Complex.I * (2 * Real.pi * ∑ k : Fin 3, (n k : ℂ) * (u k : ℂ) +
          Real.pi * (u 2 : ℂ))) := by
      unfold shiftedMode
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, hcoord, Fin.sum_univ_three, shiftedFreq]
      push_cast
      simp only [map_add, map_mul, map_div₀, map_ofNat, map_intCast, map_zero, map_one,
        Complex.conj_ofReal]
      field_simp [hL.ne']
      ring
    simp only [smul_eq_mul, twistedTorusFun, hmf, hstar]
    have hexp_mul :
        Complex.exp (-2 * Real.pi * Complex.I * ∑ k : Fin 3, (n k : ℂ) * (u k : ℂ)) *
          Complex.exp (-Complex.I * (Real.pi * (u 2 : ℂ))) =
        Complex.exp (-Complex.I * (2 * Real.pi * ∑ k : Fin 3, (n k : ℂ) * (u k : ℂ) +
          Real.pi * (u 2 : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination h (torusToBox b (2 * L) τ) * hexp_mul
  unfold UnitAddTorus.mFourierCoeff
  simp_rw [hmode_rel]
  have hstar_cont : Continuous (fun x => star (shiftedMode b (2 * L) n x)) := by
    have hst : (fun x => star (shiftedMode b (2 * L) n x)) = fun x =>
        Complex.exp (-Complex.I * ∑ k : Fin 3, (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, x⟫ : ℂ)) :=
      funext fun x => by
        unfold shiftedMode; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_sum, neg_mul]
        push_cast; ring
    rw [hst]
    exact Complex.continuous_exp.comp (continuous_const.mul (nnz_cont_finset_sum _ fun k _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))))
  have hae : AEStronglyMeasurable
      (fun x => h x * star (shiftedMode b (2 * L) n x))
      ((volume : Measure R3).restrict (boxSet b (2 * L))) :=
    (hh.mul hstar_cont).aestronglyMeasurable
  have hch := integral_torusToBox b hL_tor hae
  have hbox_eq : boxSet b (2 * L) = boxSetND b (2 * L) := rfl
  rw [Complex.real_smul, hbox_eq, Complex.ofReal_inv] at hch
  exact hch

/-- **General Shifted-Fourier Regularity Theorem for `C^∞` Compactly Supported Magnetic
Potentials in `Q_L`:**
EVERY `C^∞` magnetic potential `A : R3 → EuclideanSpace ℝ (Fin 3)` vanishing outside `(-L/2, L/2)³`
satisfies `HasMagFourierBound L A ε_A` for an explicit frame-independent finite bound `ε_A ≥ 0`! -/
theorem hasMagFourierBound_of_contDiff_compact {L : ℝ} (hL : 0 < L)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ContDiff ℝ (⊤ : ℕ∞) A)
    (hA_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A x = 0) :
    ∃ ε_A : ℝ, 0 ≤ ε_A ∧ HasMagFourierBound L A ε_A := by
  have hL_tor : 0 < 2 * L := by positivity
  -- Global uniform bound on `‖iteratedFDeriv ℝ r A x‖` for all `r ≤ 12` and all `x : R3`:
  have hU_open : IsOpen {x : R3 | (3 / 4 : ℝ) * L ^ 2 < ‖x‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have hA_zero_far : ∀ x : R3, (3 / 4 : ℝ) * L ^ 2 < ‖x‖ ^ 2 → A x = 0 := fun x hx => by
    apply hA_supp x
    intro ⟨h0, h1, h2⟩
    have hn2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    have s0 : x 0 ^ 2 < (L / 2) ^ 2 := by nlinarith [abs_lt.mp h0]
    have s1 : x 1 ^ 2 < (L / 2) ^ 2 := by nlinarith [abs_lt.mp h1]
    have s2 : x 2 ^ 2 < (L / 2) ^ 2 := by nlinarith [abs_lt.mp h2]
    linarith
  have hcb_cpt : IsCompact (Metric.closedBall (0 : R3) L) := isCompact_closedBall 0 L
  have hr_bd : ∀ r : Fin 13, ∃ M_r : ℝ, 0 ≤ M_r ∧ ∀ x : R3, ‖iteratedFDeriv ℝ r.1 A x‖ ≤ M_r := by
    intro r
    have hcont : Continuous (fun x : R3 => iteratedFDeriv ℝ r.1 A x) :=
      hA_cd.continuous_iteratedFDeriv (by simp)
    obtain ⟨M, hM⟩ := hcb_cpt.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right M 0, fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ L
    · exact (hM x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans
        (le_max_left M 0)
    · push Not at hx
      have hfar : (3 / 4 : ℝ) * L ^ 2 < ‖x‖ ^ 2 := by
        have hsq : L ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx hL.le (by norm_num)
        nlinarith [sq_pos_of_pos hL]
      have hloc : A =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU_open.mem_nhds hfar] with y hy
        exact hA_zero_far y hy
      have h0 : iteratedFDeriv ℝ r.1 A x = 0 := by
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hloc r.1).self_of_nhds]
        cases hr : r.1 with
        | zero => ext v; simp
        | succ m =>
          change iteratedFDeriv ℝ (m + 1) (fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3))) x = 0
          rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; rfl
      rw [h0, norm_zero]
      exact le_max_right M 0
  choose M_r hM_r_nn hM_r_bd using hr_bd
  set M_A : ℝ := ∑ r : Fin 13, M_r r
  have hMA_nn : 0 ≤ M_A := Finset.sum_nonneg fun r _ => hM_r_nn r
  have hMA_all : ∀ r : ℕ, r ≤ 12 → ∀ x : R3, ‖iteratedFDeriv ℝ r A x‖ ≤ M_A := fun r hr x => by
    have hlt : r < 13 := by omega
    exact (hM_r_bd ⟨r, hlt⟩ x).trans
      (Finset.single_le_sum (f := M_r) (fun i _ => hM_r_nn i) (Finset.mem_univ (⟨r, hlt⟩ : Fin 13)))
  set K_freq : ℝ := (max 1 (2 * L / Real.pi)) ^ 12
  set C_w : ℝ := 1 + 6 * (Real.pi / L) + 12 * (Real.pi / L) ^ 2
  set ε_A : ℝ := 375 * C_w * M_A * K_freq
  refine ⟨ε_A, by positivity, ?_⟩
  intro b
  -- Define shifted-Fourier coefficients via `twistedTorusFun`:
  let hComp : Fin 3 → R3 → ℂ := fun j x => (⟪b j, A x⟫ : ℂ)
  have hh_cd : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (hComp j) := fun j =>
    Complex.ofRealCLM.contDiff.comp ((innerSL ℝ (b j)).contDiff.comp hA_cd)
  have hh_zero : ∀ j : Fin 3, ∀ x : R3, (3 / 4 : ℝ) * L ^ 2 < ‖x‖ ^ 2 → hComp j x = 0 :=
    fun j x hx => by simp [hComp, hA_zero_far x hx]
  let gCM : Fin 3 → C(UnitAddTorus (Fin 3), ℂ) := fun j =>
    ⟨twistedTorusFun b L (hComp j),
      continuous_twistedTorusFun b hL (hh_cd j).continuous (hh_zero j)⟩
  let aHat : Fin 3 → (Fin 3 → ℤ) → ℂ := fun j n => UnitAddTorus.mFourierCoeff (gCM j) n
  -- Pointwise decay of `‖aHat j n‖` via iterated IBP (order 4 on every nonzero index):
  have haHat_decay : ∀ (j : Fin 3) (n : Fin 3 → ℤ),
      ‖aHat j n‖ ≤ M_A * K_freq * ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 4)⁻¹ := by
    intro j n
    let d : Fin 3 → ℕ := fun k => if n k = 0 then 0 else 4
    have hd_sum : d 0 + (d 1 + d 2) ≤ 12 := by
      have h0 : d 0 ≤ 4 := by dsimp only [d]; split_ifs <;> norm_num
      have h1 : d 1 ≤ 4 := by dsimp only [d]; split_ifs <;> norm_num
      have h2 : d 2 ≤ 4 := by dsimp only [d]; split_ifs <;> norm_num
      omega
    have hcoeff_eq : aHat j n = (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
        ∫ x in boxSetND b (2 * L), hComp j x * star (shiftedMode b (2 * L) n x) :=
      mFourierCoeff_twistedTorusFun b hL (hh_cd j).continuous n
    have hibp2 := ibp_shiftedMode_iter b hL 2 n (d 2) (hh_cd j) (hh_zero j)
    have hibp1 := ibp_shiftedMode_iter b hL 1 n (d 1)
      (contDiff_iterDirDeriv_top b 2 (d 2) (hh_cd j))
      (iterDirDeriv_eq_zero_of_open_zero b 2 hU_open (d 2) (hh_zero j))
    have hibp0 := ibp_shiftedMode_iter b hL 0 n (d 0)
      (contDiff_iterDirDeriv_top b 1 (d 1) (contDiff_iterDirDeriv_top b 2 (d 2) (hh_cd j)))
      (iterDirDeriv_eq_zero_of_open_zero b 1 hU_open (d 1)
        (iterDirDeriv_eq_zero_of_open_zero b 2 hU_open (d 2) (hh_zero j)))
    have hibp_all :
        ((Complex.I * (shiftedFreq (2 * L) n 0 : ℂ)) ^ d 0 *
          (Complex.I * (shiftedFreq (2 * L) n 1 : ℂ)) ^ d 1 *
          (Complex.I * (shiftedFreq (2 * L) n 2 : ℂ)) ^ d 2) *
          ∫ x in boxSetND b (2 * L), hComp j x * star (shiftedMode b (2 * L) n x) =
        ∫ x in boxSetND b (2 * L),
          iterDirDeriv b 0 (d 0) (iterDirDeriv b 1 (d 1) (iterDirDeriv b 2 (d 2) (hComp j))) x *
            star (shiftedMode b (2 * L) n x) := by
      calc _ = (Complex.I * (shiftedFreq (2 * L) n 0 : ℂ)) ^ d 0 *
              ((Complex.I * (shiftedFreq (2 * L) n 1 : ℂ)) ^ d 1 *
                ((Complex.I * (shiftedFreq (2 * L) n 2 : ℂ)) ^ d 2 *
                  ∫ x in boxSetND b (2 * L), hComp j x * star (shiftedMode b (2 * L) n x))) := by
            ring
        _ = (Complex.I * (shiftedFreq (2 * L) n 0 : ℂ)) ^ d 0 *
              ((Complex.I * (shiftedFreq (2 * L) n 1 : ℂ)) ^ d 1 *
                ∫ x in boxSetND b (2 * L),
                  iterDirDeriv b 2 (d 2) (hComp j) x * star (shiftedMode b (2 * L) n x)) := by
            rw [hibp2]
        _ = (Complex.I * (shiftedFreq (2 * L) n 0 : ℂ)) ^ d 0 *
              ∫ x in boxSetND b (2 * L),
                iterDirDeriv b 1 (d 1) (iterDirDeriv b 2 (d 2) (hComp j)) x *
                  star (shiftedMode b (2 * L) n x) := by
            rw [hibp1]
        _ = _ := hibp0
    have hint_norm :
        ‖∫ x in boxSetND b (2 * L),
          iterDirDeriv b 0 (d 0) (iterDirDeriv b 1 (d 1) (iterDirDeriv b 2 (d 2) (hComp j))) x *
            star (shiftedMode b (2 * L) n x)‖ ≤ M_A * (2 * L) ^ 3 := by
      have hpt : ∀ x : R3,
          ‖iterDirDeriv b 0 (d 0) (iterDirDeriv b 1 (d 1) (iterDirDeriv b 2 (d 2) (hComp j))) x *
              star (shiftedMode b (2 * L) n x)‖ ≤ M_A := fun x => by
        rw [norm_mul, norm_star]
        have hm1 : ‖shiftedMode b (2 * L) n x‖ = 1 := by
          unfold shiftedMode; rw [mul_comm, ← Complex.ofReal_sum, Complex.norm_exp_ofReal_mul_I]
        rw [hm1, mul_one]
        calc _ ≤ ‖iteratedFDeriv ℝ (d 0 + (d 1 + d 2)) (hComp j) x‖ :=
              norm_iterDirDeriv3_le b (hh_cd j) (d 0) (d 1) (d 2) x
          _ ≤ ‖iteratedFDeriv ℝ (d 0 + (d 1 + d 2)) A x‖ :=
              norm_iteratedFDeriv_inner_comp_le (b.orthonormal.1 j) hA_cd _ x
          _ ≤ M_A := hMA_all _ hd_sum x
      have hvol : (volume (boxSetND b (2 * L))).toReal = (2 * L) ^ 3 := by
        rw [volume_boxSetND b hL_tor, ENNReal.toReal_ofReal (by positivity)]
      calc _ ≤ ∫ _x in boxSetND b (2 * L), M_A := by
            refine (norm_integral_le_integral_norm _).trans ?_
            refine setIntegral_mono_on ?_ ?_ (measurableSet_boxSetND b (2 * L)) (fun x _ => hpt x)
            · have hcd_tot := contDiff_iterDirDeriv_top b 0 (d 0)
                (contDiff_iterDirDeriv_top b 1 (d 1)
                  (contDiff_iterDirDeriv_top b 2 (d 2) (hh_cd j)))
              have hst : Continuous (fun x => star (shiftedMode b (2 * L) n x)) := by
                have hst_eq : (fun x => star (shiftedMode b (2 * L) n x)) = fun x =>
                    Complex.exp (-Complex.I *
                      ∑ k : Fin 3, (shiftedFreq (2 * L) n k : ℂ) * (⟪b k, x⟫ : ℂ)) :=
                  funext fun x => by
                    unfold shiftedMode; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
                    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_sum, neg_mul]
                    push_cast; ring
                rw [hst_eq]
                exact Complex.continuous_exp.comp (continuous_const.mul
                  (nnz_cont_finset_sum _ fun k _ =>
                    continuous_const.mul (Complex.continuous_ofReal.comp
                      (continuous_const.inner continuous_id))))
              exact integrableOn_boxSetND_of_continuousR b (2 * L) (hcd_tot.continuous.mul hst).norm
            · exact integrableOn_boxSetND_of_continuousR b (2 * L) continuous_const
        _ = M_A * (2 * L) ^ 3 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, mul_comm]
    have hprod_lb : ∀ k : Fin 3,
        (max (1 : ℝ) |(n k : ℝ)|) ^ 4 / (max 1 (2 * L / Real.pi)) ^ 4 ≤
          |shiftedFreq (2 * L) n k| ^ d k := fun k => by
      dsimp only [d]
      split_ifs with hnk
      · rw [hnk]; simp only [Int.cast_zero, abs_zero, pow_zero]
        have h1 : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
        rw [h1, one_pow]
        have hm1 : (1 : ℝ) ≤ max 1 (2 * L / Real.pi) := le_max_left _ _
        have hm4 : (1 : ℝ) ≤ (max 1 (2 * L / Real.pi)) ^ 4 := one_le_pow₀ hm1
        exact div_le_one_of_le₀ hm4 (by positivity)
      · have hnk_ge1 : (1 : ℝ) ≤ |(n k : ℝ)| := by
          have : (1 : ℤ) ≤ |n k| := Int.one_le_abs hnk
          exact_mod_cast this
        rw [max_eq_right hnk_ge1]
        have hfreq_lb : (Real.pi / (2 * L)) * |(n k : ℝ)| ≤ |shiftedFreq (2 * L) n k| := by
          by_cases hk2 : k = 2
          · subst hk2
            simp only [shiftedFreq, ↓reduceIte]
            have heq : 2 * Real.pi / (2 * L) * ((n 2 : ℝ) + 1 / 2) =
                (Real.pi / L) * ((n 2 : ℝ) + 1 / 2) := by field_simp [hL.ne']
            rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
            have hhalf : (1 / 2 : ℝ) * |(n 2 : ℝ)| ≤ |(n 2 : ℝ) + 1 / 2| := by
              have htri := abs_sub_abs_le_abs_sub (-(n 2 : ℝ)) (1 / 2 : ℝ)
              have hrew : -(n 2 : ℝ) - 1 / 2 = -((n 2 : ℝ) + 1 / 2) := by ring
              rw [hrew, abs_neg, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
              linarith
            calc (Real.pi / (2 * L)) * |(n 2 : ℝ)|
                = (Real.pi / L) * ((1 / 2 : ℝ) * |(n 2 : ℝ)|) := by ring
              _ ≤ (Real.pi / L) * |(n 2 : ℝ) + 1 / 2| :=
                  mul_le_mul_of_nonneg_left hhalf (by positivity)
          · simp only [shiftedFreq, hk2, ↓reduceIte, add_zero]
            have heq : 2 * Real.pi / (2 * L) * (n k : ℝ) = (Real.pi / L) * (n k : ℝ) := by
              field_simp [hL.ne']
            rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
            have : Real.pi / (2 * L) ≤ Real.pi / L := by
              rw [div_le_div_iff₀ (by positivity) hL]; nlinarith [Real.pi_pos]
            exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
        have hstep : |(n k : ℝ)| / max 1 (2 * L / Real.pi) ≤ |shiftedFreq (2 * L) n k| := by
          have h1 : (2 * L / Real.pi) ≤ max 1 (2 * L / Real.pi) := le_max_right _ _
          have h2 : |(n k : ℝ)| / max 1 (2 * L / Real.pi) ≤
              |(n k : ℝ)| / (2 * L / Real.pi) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h1
          have h3 : |(n k : ℝ)| / (2 * L / Real.pi) = (Real.pi / (2 * L)) * |(n k : ℝ)| := by
            field_simp [hL.ne', Real.pi_pos.ne']
          linarith
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hstep 4
    have hprod_norm :
        ‖(Complex.I * (shiftedFreq (2 * L) n 0 : ℂ)) ^ d 0 *
          (Complex.I * (shiftedFreq (2 * L) n 1 : ℂ)) ^ d 1 *
          (Complex.I * (shiftedFreq (2 * L) n 2 : ℂ)) ^ d 2‖ =
        |shiftedFreq (2 * L) n 0| ^ d 0 * |shiftedFreq (2 * L) n 1| ^ d 1 *
          |shiftedFreq (2 * L) n 2| ^ d 2 := by
      simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul_le :
        (|shiftedFreq (2 * L) n 0| ^ d 0 * |shiftedFreq (2 * L) n 1| ^ d 1 *
          |shiftedFreq (2 * L) n 2| ^ d 2) * ‖aHat j n‖ ≤ M_A := by
      rw [hcoeff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos hL_tor 3)]
      have h1 : ‖((Complex.I * (shiftedFreq (2 * L) n 0 : ℂ)) ^ d 0 *
            (Complex.I * (shiftedFreq (2 * L) n 1 : ℂ)) ^ d 1 *
            (Complex.I * (shiftedFreq (2 * L) n 2 : ℂ)) ^ d 2) *
            ∫ x in boxSetND b (2 * L), hComp j x * star (shiftedMode b (2 * L) n x)‖ ≤
          M_A * (2 * L) ^ 3 := by rw [hibp_all]; exact hint_norm
      rw [norm_mul, hprod_norm] at h1
      have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hL_tor.le 3))
      have hL3 : ((2 * L) ^ 3)⁻¹ * (M_A * (2 * L) ^ 3) = M_A := by
        field_simp [hL_tor.ne']
      linarith
    have hP_pos : ∀ k : Fin 3, 0 < (max (1 : ℝ) |(n k : ℝ)|) ^ 4 := fun k => by
      have : (0 : ℝ) < max 1 |(n k : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    have hK_pos : 0 < max 1 (2 * L / Real.pi) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlb3 : ((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 4 *
          (max (1 : ℝ) |(n 2 : ℝ)|) ^ 4) / K_freq ≤
        |shiftedFreq (2 * L) n 0| ^ d 0 * |shiftedFreq (2 * L) n 1| ^ d 1 *
          |shiftedFreq (2 * L) n 2| ^ d 2 := by
      have h0 := hprod_lb 0; have h1 := hprod_lb 1; have h2 := hprod_lb 2
      have h12 := mul_le_mul h0 h1 (by positivity) (by positivity)
      have h123 := mul_le_mul h12 h2 (by positivity) (by positivity)
      have heq : ((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4 / (max 1 (2 * L / Real.pi)) ^ 4) *
            ((max (1 : ℝ) |(n 1 : ℝ)|) ^ 4 / (max 1 (2 * L / Real.pi)) ^ 4) *
            ((max (1 : ℝ) |(n 2 : ℝ)|) ^ 4 / (max 1 (2 * L / Real.pi)) ^ 4) =
          ((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 4 *
            (max (1 : ℝ) |(n 2 : ℝ)|) ^ 4) / K_freq := by
        dsimp only [K_freq]; field_simp [hK_pos.ne']
      linarith
    have hstep2 : (((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 4 *
          (max (1 : ℝ) |(n 2 : ℝ)|) ^ 4) / K_freq) * ‖aHat j n‖ ≤ M_A :=
      (mul_le_mul_of_nonneg_right hlb3 (norm_nonneg _)).trans hmul_le
    rw [Fin.prod_univ_three]
    have hP0 := hP_pos 0; have hP1 := hP_pos 1; have hP2 := hP_pos 2
    have hKf_pos : 0 < K_freq := by dsimp only [K_freq]; positivity
    have hmulK : ((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 4 *
        (max (1 : ℝ) |(n 2 : ℝ)|) ^ 4) * ‖aHat j n‖ ≤ M_A * K_freq := by
      have := mul_le_mul_of_nonneg_right hstep2 hKf_pos.le
      have hrew : ((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 4 *
          (max (1 : ℝ) |(n 2 : ℝ)|) ^ 4) / K_freq * ‖aHat j n‖ * K_freq =
          ((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 4 *
            (max (1 : ℝ) |(n 2 : ℝ)|) ^ 4) * ‖aHat j n‖ := by
        field_simp [hKf_pos.ne']
      linarith
    have hdivP := mul_le_mul_of_nonneg_right hmulK
      (by positivity : 0 ≤ (((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4)⁻¹ *
        ((max (1 : ℝ) |(n 1 : ℝ)|) ^ 4)⁻¹ * ((max (1 : ℝ) |(n 2 : ℝ)|) ^ 4)⁻¹))
    have hcancel : ((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 4 *
        (max (1 : ℝ) |(n 2 : ℝ)|) ^ 4) * ‖aHat j n‖ *
        (((max (1 : ℝ) |(n 0 : ℝ)|) ^ 4)⁻¹ * ((max (1 : ℝ) |(n 1 : ℝ)|) ^ 4)⁻¹ *
          ((max (1 : ℝ) |(n 2 : ℝ)|) ^ 4)⁻¹) = ‖aHat j n‖ := by
      field_simp [hP0.ne', hP1.ne', hP2.ne']
    linarith
  -- Weight bound `1 + ∑ |ω k| + ∑ ω k^2 ≤ C_w * ∏ (max 1 |n k|)^2`:
  have hweight_le : ∀ n : Fin 3 → ℤ,
      1 + (∑ k : Fin 3, |shiftedFreq (2 * L) n k|) +
        (∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2) ≤
      C_w * ∏ k : Fin 3, (max (1 : ℝ) |(n k : ℝ)|) ^ 2 := fun n => by
    have hfreq_ub : ∀ k : Fin 3,
        |shiftedFreq (2 * L) n k| ≤ (2 * Real.pi / L) * max 1 |(n k : ℝ)| := fun k => by
      have hm1 : (1 : ℝ) ≤ max 1 |(n k : ℝ)| := le_max_left _ _
      have hma : |(n k : ℝ)| ≤ max 1 |(n k : ℝ)| := le_max_right _ _
      by_cases hk2 : k = 2
      · subst hk2
        simp only [shiftedFreq, ↓reduceIte]
        have heq : 2 * Real.pi / (2 * L) * ((n 2 : ℝ) + 1 / 2) =
            (Real.pi / L) * ((n 2 : ℝ) + 1 / 2) := by field_simp [hL.ne']
        rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
        have htri : |(n 2 : ℝ) + 1 / 2| ≤ |(n 2 : ℝ)| + 1 / 2 := by
          have := abs_add_le (n 2 : ℝ) (1 / 2 : ℝ)
          rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
        have h2p : 2 * Real.pi / L = 2 * (Real.pi / L) := by ring
        nlinarith [div_pos Real.pi_pos hL]
      · simp only [shiftedFreq, hk2, ↓reduceIte, add_zero]
        have heq : 2 * Real.pi / (2 * L) * (n k : ℝ) = (Real.pi / L) * (n k : ℝ) := by
          field_simp [hL.ne']
        rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
        have h2p : 2 * Real.pi / L = 2 * (Real.pi / L) := by ring
        nlinarith [div_pos Real.pi_pos hL]
    have hP_ge1 : ∀ k : Fin 3, (1 : ℝ) ≤ (max (1 : ℝ) |(n k : ℝ)|) ^ 2 := fun k =>
      one_le_pow₀ (le_max_left _ _)
    have hP2_le_prod : ∀ k : Fin 3,
        (max (1 : ℝ) |(n k : ℝ)|) ^ 2 ≤ ∏ m : Fin 3, (max (1 : ℝ) |(n m : ℝ)|) ^ 2 := fun k => by
      rw [Fin.prod_univ_three]
      have h0 := hP_ge1 0; have h1 := hP_ge1 1; have h2 := hP_ge1 2
      have h01 : 1 ≤ (max (1 : ℝ) |(n 0 : ℝ)|) ^ 2 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 2 :=
        one_le_mul_of_one_le_of_one_le h0 h1
      have h12 : 1 ≤ (max (1 : ℝ) |(n 1 : ℝ)|) ^ 2 * (max (1 : ℝ) |(n 2 : ℝ)|) ^ 2 :=
        one_le_mul_of_one_le_of_one_le h1 h2
      fin_cases k <;> dsimp only
      · calc (max (1 : ℝ) |(n 0 : ℝ)|) ^ 2
            ≤ (max (1 : ℝ) |(n 0 : ℝ)|) ^ 2 *
                ((max (1 : ℝ) |(n 1 : ℝ)|) ^ 2 * (max (1 : ℝ) |(n 2 : ℝ)|) ^ 2) :=
              le_mul_of_one_le_right (by linarith) h12
          _ = _ := by ring
      · calc (max (1 : ℝ) |(n 1 : ℝ)|) ^ 2
            ≤ (max (1 : ℝ) |(n 0 : ℝ)|) ^ 2 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 2 :=
              le_mul_of_one_le_left (by linarith) h0
          _ ≤ (max (1 : ℝ) |(n 0 : ℝ)|) ^ 2 * (max (1 : ℝ) |(n 1 : ℝ)|) ^ 2 *
                (max (1 : ℝ) |(n 2 : ℝ)|) ^ 2 := le_mul_of_one_le_right (by linarith) h2
          _ = _ := by ring
      · exact le_mul_of_one_le_left (by positivity) h01
    have hP_le_prod : ∀ k : Fin 3,
        max (1 : ℝ) |(n k : ℝ)| ≤ ∏ m : Fin 3, (max (1 : ℝ) |(n m : ℝ)|) ^ 2 := fun k => by
      have h1 : max (1 : ℝ) |(n k : ℝ)| ≤ (max (1 : ℝ) |(n k : ℝ)|) ^ 2 := by
        have := le_max_left (1 : ℝ) |(n k : ℝ)|; nlinarith
      exact h1.trans (hP2_le_prod k)
    have hprod_ge1 : (1 : ℝ) ≤ ∏ m : Fin 3, (max (1 : ℝ) |(n m : ℝ)|) ^ 2 :=
      (hP_ge1 0).trans (hP2_le_prod 0)
    have hs1 : ∑ k : Fin 3, |shiftedFreq (2 * L) n k| ≤
        (6 * (Real.pi / L)) * ∏ m : Fin 3, (max (1 : ℝ) |(n m : ℝ)|) ^ 2 := by
      calc ∑ k : Fin 3, |shiftedFreq (2 * L) n k|
          ≤ ∑ k : Fin 3, (2 * Real.pi / L) * max 1 |(n k : ℝ)| :=
            Finset.sum_le_sum fun k _ => hfreq_ub k
        _ ≤ ∑ _k : Fin 3, (2 * Real.pi / L) * ∏ m : Fin 3, (max (1 : ℝ) |(n m : ℝ)|) ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hP_le_prod k) (by positivity)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul];
                    push_cast; ring
    have hs2 : ∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2 ≤
        (12 * (Real.pi / L) ^ 2) * ∏ m : Fin 3, (max (1 : ℝ) |(n m : ℝ)|) ^ 2 := by
      calc ∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2
          = ∑ k : Fin 3, |shiftedFreq (2 * L) n k| ^ 2 :=
            Finset.sum_congr rfl fun k _ => (sq_abs _).symm
        _ ≤ ∑ k : Fin 3, ((2 * Real.pi / L) * max 1 |(n k : ℝ)|) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (abs_nonneg _) (hfreq_ub k) 2
        _ ≤ ∑ _k : Fin 3, (2 * Real.pi / L) ^ 2 *
              ∏ m : Fin 3, (max (1 : ℝ) |(n m : ℝ)|) ^ 2 :=
            Finset.sum_le_sum fun k _ => by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hP2_le_prod k) (by positivity)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul];
                    push_cast; ring
    dsimp only [C_w]; linarith
  refine ⟨aHat, ?_, ?_⟩
  · -- Part 1: Weighted `ℓ¹` sum bound `≤ ε_A`:
    intro M
    have hterm : ∀ n : Fin 3 → ℤ,
        (1 + (∑ k : Fin 3, |shiftedFreq (2 * L) n k|) +
          (∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2)) * (∑ j : Fin 3, ‖aHat j n‖) ≤
        (3 * C_w * M_A * K_freq) * ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 2)⁻¹ := fun n => by
      have hjsum : ∑ j : Fin 3, ‖aHat j n‖ ≤
          3 * M_A * K_freq * ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 4)⁻¹ := by
        calc ∑ j : Fin 3, ‖aHat j n‖
            ≤ ∑ _j : Fin 3, M_A * K_freq * ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 4)⁻¹ :=
              Finset.sum_le_sum fun j _ => haHat_decay j n
          _ = _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have h1 := mul_le_mul (hweight_le n) hjsum (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (by positivity)
      have hprod_cancel :
          (∏ k : Fin 3, (max (1 : ℝ) |(n k : ℝ)|) ^ 2) *
            (∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 4)⁻¹) =
          ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 2)⁻¹ := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hpos : 0 < max (1 : ℝ) |(n k : ℝ)| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        field_simp [hpos.ne']
      calc _ ≤ (C_w * ∏ k : Fin 3, (max (1 : ℝ) |(n k : ℝ)|) ^ 2) *
              (3 * M_A * K_freq * ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 4)⁻¹) := h1
        _ = (3 * C_w * M_A * K_freq) *
              ((∏ k : Fin 3, (max (1 : ℝ) |(n k : ℝ)|) ^ 2) *
                (∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 4)⁻¹)) := by ring
        _ = _ := by rw [hprod_cancel]
    calc ∑ n ∈ M, (1 + (∑ k : Fin 3, |shiftedFreq (2 * L) n k|) +
            (∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2)) * (∑ j : Fin 3, ‖aHat j n‖)
        ≤ ∑ n ∈ M, (3 * C_w * M_A * K_freq) *
            ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = (3 * C_w * M_A * K_freq) *
            ∑ n ∈ M, ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ (3 * C_w * M_A * K_freq) * 125 :=
          mul_le_mul_of_nonneg_left (inv_max_one_abs_sq_prod3_sum_le M) (by positivity)
      _ = ε_A := by dsimp only [ε_A]; ring
  · -- Part 2: Uniform convergence on `boxSetND e3 L` via `hasSum_mFourier_series_of_summable`!
    intro ε hε
    have hsumm : ∀ j : Fin 3, Summable (UnitAddTorus.mFourierCoeff (gCM j)) := fun j => by
      refine Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) (c := 125 * M_A * K_freq)
        fun M => ?_)
      calc ∑ n ∈ M, ‖aHat j n‖
          ≤ ∑ n ∈ M, M_A * K_freq * ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 4)⁻¹ :=
            Finset.sum_le_sum fun n _ => haHat_decay j n
        _ ≤ ∑ n ∈ M, M_A * K_freq * ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinv_k : ∀ k : Fin 3,
                ((max (1 : ℝ) |(n k : ℝ)|) ^ 4)⁻¹ ≤ ((max (1 : ℝ) |(n k : ℝ)|) ^ 2)⁻¹ := fun k => by
              have hm1 : (1 : ℝ) ≤ max 1 |(n k : ℝ)| := le_max_left _ _
              have hle : (max (1 : ℝ) |(n k : ℝ)|) ^ 2 ≤ (max (1 : ℝ) |(n k : ℝ)|) ^ 4 := by
                have hm2 : (1 : ℝ) ≤ (max (1 : ℝ) |(n k : ℝ)|) ^ 2 := one_le_pow₀ hm1
                have h4 : (max (1 : ℝ) |(n k : ℝ)|) ^ 4 =
                    (max (1 : ℝ) |(n k : ℝ)|) ^ 2 * (max (1 : ℝ) |(n k : ℝ)|) ^ 2 := by ring
                rw [h4]; exact le_mul_of_one_le_right (by positivity) hm2
              exact inv_anti₀ (by positivity) hle
            rw [Fin.prod_univ_three, Fin.prod_univ_three]
            exact mul_le_mul (mul_le_mul (hinv_k 0) (hinv_k 1) (by positivity) (by positivity))
              (hinv_k 2) (by positivity) (by positivity)
        _ = M_A * K_freq * ∑ n ∈ M, ∏ k : Fin 3, ((max (1 : ℝ) |(n k : ℝ)|) ^ 2)⁻¹ := by
            rw [← Finset.mul_sum]
        _ ≤ M_A * K_freq * 125 :=
            mul_le_mul_of_nonneg_left (inv_max_one_abs_sq_prod3_sum_le M) (by positivity)
        _ = 125 * M_A * K_freq := by ring
    have hM_each : ∀ j : Fin 3, ∃ M₀ : Finset (Fin 3 → ℤ),
        ∀ M : Finset (Fin 3 → ℤ), M₀ ⊆ M →
          ‖gCM j - ∑ n ∈ M, aHat j n • UnitAddTorus.mFourier n‖ ≤ ε := fun j => by
      have hhs := UnitAddTorus.hasSum_mFourier_series_of_summable (hsumm j)
      change Tendsto _ atTop _ at hhs
      rw [Metric.tendsto_atTop] at hhs
      obtain ⟨M₀, hM₀⟩ := hhs ε hε
      refine ⟨M₀, fun M hM => ?_⟩
      have hdist := (hM₀ M hM).le
      rwa [dist_eq_norm, norm_sub_rev] at hdist
    choose M₀_j hM₀_j using hM_each
    refine ⟨M₀_j 0 ∪ (M₀_j 1 ∪ M₀_j 2), fun M hM j x hx => ?_⟩
    have hMj : M₀_j j ⊆ M := by
      fin_cases j
      · exact Finset.subset_union_left.trans hM
      · exact (Finset.subset_union_left.trans Finset.subset_union_right).trans hM
      · exact (Finset.subset_union_right.trans Finset.subset_union_right).trans hM
    let u : Fin 3 → ℝ := fun k => ⟪b k, x⟫ / (2 * L)
    have hu_mem : ∀ k : Fin 3, u k ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := fun k => by
      have hx2 : ‖x‖ ^ 2 ≤ (3 / 4 : ℝ) * L ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hcoord : ∀ m : Fin 3, |x m| ≤ L / 2 := fun m => by
          have hm := hx m; simp only [e3, EuclideanSpace.basisFun_inner] at hm
          exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
        have s0 : x 0 ^ 2 ≤ (L / 2) ^ 2 := by nlinarith [abs_le.mp (hcoord 0)]
        have s1 : x 1 ^ 2 ≤ (L / 2) ^ 2 := by nlinarith [abs_le.mp (hcoord 1)]
        have s2 : x 2 ^ 2 ≤ (L / 2) ^ 2 := by nlinarith [abs_le.mp (hcoord 2)]
        linarith
      have hx_norm : ‖x‖ < L := by
        have hlt : ‖x‖ ^ 2 < L ^ 2 := by nlinarith [sq_pos_of_pos hL]
        nlinarith [norm_nonneg x]
      have habs : |⟪b k, x⟫| < L := by
        calc |⟪b k, x⟫| ≤ ‖b k‖ * ‖x‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [b.orthonormal.1 k, one_mul]
          _ < L := hx_norm
      have hlt := abs_lt.mp habs
      dsimp only [u]
      constructor
      · rw [lt_div_iff₀ hL_tor]; linarith
      · rw [div_le_iff₀ hL_tor]; linarith
    let τ : UnitAddTorus (Fin 3) := fun k => (u k : UnitAddCircle)
    have hrep_τ : (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 = u := by
      let u' : {v : Fin 3 → ℝ // ∀ k, v k ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)} := ⟨u, hu_mem⟩
      exact congrArg Subtype.val
        ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ))).apply_symm_apply u')
    have htb_τ : torusToBox b (2 * L) τ = x := by
      unfold torusToBox
      rw [hrep_τ]
      apply b.repr.injective
      ext k
      rw [LinearIsometryEquiv.apply_symm_apply, b.repr_apply_apply]
      dsimp only [u]; field_simp [hL_tor.ne']
    have hmode_τ : ∀ n : Fin 3 → ℤ,
        shiftedMode b (2 * L) n x =
          Complex.exp (Complex.I * (Real.pi * (u 2 : ℂ))) * UnitAddTorus.mFourier n τ := fun n => by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, τ, fourier_coe_apply,
        Complex.ofReal_one, div_one]
      rw [← Complex.exp_sum, ← Complex.exp_add]
      unfold shiftedMode
      congr 1
      simp only [Fin.sum_univ_three, shiftedFreq, u]
      push_cast
      field_simp [hL.ne']
      ring
    have hg_τ : gCM j τ = Complex.exp (-Complex.I * (Real.pi * (u 2 : ℂ))) * (⟪b j, A x⟫ : ℂ) := by
      change twistedTorusFun b L (hComp j) τ = _
      unfold twistedTorusFun
      rw [hrep_τ, htb_τ]
    have hdiff_eq : (⟪b j, A x⟫ : ℂ) - magPotTruncM b (2 * L) aHat M j x =
        Complex.exp (Complex.I * (Real.pi * (u 2 : ℂ))) *
          (gCM j - ∑ n ∈ M, aHat j n • UnitAddTorus.mFourier n) τ := by
      simp only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, hg_τ, magPotTruncM, hmode_τ]
      have hexp_c : Complex.exp (Complex.I * (Real.pi * (u 2 : ℂ))) *
            (Complex.exp (-Complex.I * (Real.pi * (u 2 : ℂ))) * (⟪b j, A x⟫ : ℂ)) =
          (⟪b j, A x⟫ : ℂ) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : Complex.I * (Real.pi * (u 2 : ℂ)) +
            -Complex.I * (Real.pi * (u 2 : ℂ)) = 0 := by ring
        rw [h0, Complex.exp_zero, one_mul]
      rw [mul_sub, hexp_c, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hdiff_eq, norm_mul]
    have hexp1 : ‖Complex.exp (Complex.I * (Real.pi * (u 2 : ℂ)))‖ = 1 := by
      rw [show Complex.I * (Real.pi * (u 2 : ℂ)) = ((Real.pi * u 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, one_mul]
    exact (ContinuousMap.norm_coe_le_norm _ τ).trans (hM₀_j j M hMj)

/-! ### Section 5.4: Non-Vacuity Witness with Genuinely Nonzero Magnetic Field (`curl A₁ ≠ 0`) -/

/-- Divergence of a 3D magnetic potential along the standard basis `e3`. -/
noncomputable def div3D (A : R3 → EuclideanSpace ℝ (Fin 3)) (x : R3) : ℝ :=
  ∑ j : Fin 3, dirDerivR e3 j (fun y => A y j) x

/-- Unscaled smooth compactly supported rotational magnetic potential
`A₀(x) = (-x₁ ψ(x), x₀ ψ(x), 0)` on `Q₁`, satisfying `(curl3D A₀ 0) 2 = 2 ≠ 0`. -/
noncomputable def witnessRotPot0 (x : R3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(x 1) * witnessBump3D x, (x 0) * witnessBump3D x, 0]

lemma witnessRotPot0_contDiff : ContDiff ℝ (⊤ : ℕ∞) witnessRotPot0 := by
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => -(x 1) * witnessBump3D x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg).mul witnessBump3D_contDiff
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => (x 0) * witnessBump3D x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.mul witnessBump3D_contDiff
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : R3 => (0 : ℝ)) := contDiff_const
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 =>
      (![-(x 1) * witnessBump3D x, (x 0) * witnessBump3D x, 0] : Fin 3 → ℝ)) :=
    contDiff_pi.mpr fun i => by fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

lemma witnessRotPot0_supp {x : R3}
    (hx : ¬(|x 0| < 1 / 2 ∧ |x 1| < 1 / 2 ∧ |x 2| < 1 / 2)) :
    witnessRotPot0 x = 0 := by
  have hb0 : witnessBump3D x = 0 :=
    witnessBump3D_eq_zero_of_outside fun ⟨h0, h1, h2⟩ => hx ⟨by linarith, by linarith, by linarith⟩
  ext j
  fin_cases j <;> simp [witnessRotPot0, hb0]

lemma witnessRotPot0_curl_zero : curl3D witnessRotPot0 0 2 = 2 := by
  have hbump_one : ∀ t : ℝ, |t| ≤ 1 / 8 → witnessBump1D t = 1 := fun t ht =>
    witnessBump1D.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right,
      Real.norm_eq_abs, witnessBump1D] using ht)
  have hb0 : witnessBump1D 0 = 1 := hbump_one 0 (by norm_num)
  have hd01 : dirDerivR b3 0 (fun y => witnessRotPot0 y 1) 0 = 1 := by
    unfold dirDerivR
    have hloc : (fun y : R3 => witnessRotPot0 y 1) =ᶠ[𝓝 (0 : R3)] (fun y : R3 => y 0) := by
      have hopen : IsOpen {y : R3 | |y 0| < 1 / 8 ∧ |y 1| < 1 / 8 ∧ |y 2| < 1 / 8} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs continuous_const).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const
            ).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const))
      have h0mem : (0 : R3) ∈ {y : R3 | |y 0| < 1 / 8 ∧ |y 1| < 1 / 8 ∧ |y 2| < 1 / 8} := by
        change |(0 : R3) 0| < 1 / 8 ∧ |(0 : R3) 1| < 1 / 8 ∧ |(0 : R3) 2| < 1 / 8
        simp only [PiLp.zero_apply, abs_zero]; norm_num
      filter_upwards [hopen.mem_nhds h0mem] with y ⟨h0, h1, h2⟩
      simp only [witnessRotPot0, Matrix.cons_val_one, Matrix.cons_val_zero, witnessBump3D,
        hbump_one _ h0.le, hbump_one _ h1.le, hbump_one _ h2.le, mul_one]
    rw [hloc.fderiv_eq]
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := (0 : R3))
    change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) 0 (b3 0) = 1
    rw [hproj.fderiv]
    simp [b3, EuclideanSpace.basisFun_apply]
  have hd10 : dirDerivR b3 1 (fun y => witnessRotPot0 y 0) 0 = -1 := by
    unfold dirDerivR
    have hloc : (fun y : R3 => witnessRotPot0 y 0) =ᶠ[𝓝 (0 : R3)] (fun y : R3 => -(y 1)) := by
      have hopen : IsOpen {y : R3 | |y 0| < 1 / 8 ∧ |y 1| < 1 / 8 ∧ |y 2| < 1 / 8} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs continuous_const).inter
          ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs continuous_const
            ).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const))
      have h0mem : (0 : R3) ∈ {y : R3 | |y 0| < 1 / 8 ∧ |y 1| < 1 / 8 ∧ |y 2| < 1 / 8} := by
        change |(0 : R3) 0| < 1 / 8 ∧ |(0 : R3) 1| < 1 / 8 ∧ |(0 : R3) 2| < 1 / 8
        simp only [PiLp.zero_apply, abs_zero]; norm_num
      filter_upwards [hopen.mem_nhds h0mem] with y ⟨h0, h1, h2⟩
      simp only [witnessRotPot0, Matrix.cons_val_zero, witnessBump3D,
        hbump_one _ h0.le, hbump_one _ h1.le, hbump_one _ h2.le, mul_one]
    rw [hloc.fderiv_eq]
    have hproj := (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).hasFDerivAt (x := (0 : R3))
    change fderiv ℝ (⇑(-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))) 0 (b3 1) = -1
    rw [hproj.fderiv]
    simp [b3, EuclideanSpace.basisFun_apply]
  simp only [curl3D, hd01, hd10]; norm_num

/-- **Non-Vacuity Witness for Nonlinear Magnetic Calderón at Genuinely Nonzero Magnetic Field
(`B = curl A₁ ≠ 0`) in 3D (`L = 1`):**
Constructs an explicit `C^∞` compactly supported magnetic potential `A₁` on `Q₁` together with
explicit constants `M_div, ε_A ≥ 0` proving ALL of the following simultaneously:
1. **Genuinely nonzero magnetic field:** `curl3D A₁ 0 ≠ 0` (explicitly `(curl3D A₁ 0) 2 > 0`);
2. **All hypotheses of `nonlinear_nonzeroField_magSchrod_uniqueness_3D` and
   `nonlinear_nonzeroField_magSchrod_log_stability_3D` hold simultaneously** (`‖A₁‖ ≤ 1 / 32`,
   `|div3D A₁| ≤ M_div`, `HasMagFourierBound 1 A₁ ε_A`, and the explicit drift smallness condition
   `2 * ((Real.sqrt 2 * (2 * 1) / Real.pi) * ε_A + 3 * (1 / 32)) * (2 * 1) < 1 / 2`);
3. **Nontrivial DtN separation at nonzero magnetic field:** `(A₁, 0)` and `(A₁, witnessBump3D)`
   produce **DISTINCT** nonlinear weak `H¹` magnetic DtN maps! -/
theorem concrete_nonzeroField_nonlinear_magSchrod_witness_3D :
    ∃ (A₁ : R3 → EuclideanSpace ℝ (Fin 3))
      (M_div ε_A : ℝ)
      (hA₁_c : Continuous A₁)
      (hA₁_b : ∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ 1 / 32),
      0 ≤ M_div ∧
      0 ≤ ε_A ∧
      (∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j)) ∧
      (∀ x ∈ closedBox3 1, |div3D A₁ x| ≤ M_div) ∧
      (∀ x : R3, ¬(|x 0| < 1 / 2 ∧ |x 1| < 1 / 2 ∧ |x 2| < 1 / 2) → A₁ x = 0) ∧
      HasMagFourierBound 1 A₁ ε_A ∧
      curl3D A₁ 0 ≠ 0 ∧
      2 * ((Real.sqrt 2 * (2 * 1) / Real.pi) * ε_A + 3 * (1 / 32)) * (2 * 1) < 1 / 2 ∧
      (∃ g h : H1CBox3 1,
        weakMagSchrodDtN (q_min := 0) (by norm_num : (0 : ℝ) < 1)
          (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num : (0 : ℝ) ≤ 1) hA₁_c hA₁_b
          continuous_const (fun _ _ => by norm_num) (fun _ _ => le_rfl) (by norm_num) g h ≠
        weakMagSchrodDtN (q_min := 0) (by norm_num : (0 : ℝ) < 1)
          (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num : (0 : ℝ) ≤ 1) hA₁_c hA₁_b
          witnessBump3D_contDiff.continuous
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
          (by norm_num) g h) := by
  obtain ⟨ε₀, hε₀_nn, hFour0⟩ := hasMagFourierBound_of_contDiff_compact (by norm_num : (0 : ℝ) < 1)
    witnessRotPot0_contDiff (fun x hx => witnessRotPot0_supp hx)
  have hcb_cpt : IsCompact (closedBox3 1) := isCompact_closedBox3 1
  obtain ⟨M0, hM0⟩ := hcb_cpt.exists_bound_of_continuousOn
    witnessRotPot0_contDiff.continuous.continuousOn
  set M_norm : ℝ := max M0 0
  have hdiv0_cont : Continuous (div3D witnessRotPot0) := by
    unfold div3D
    refine nnz_cont_finset_sum _ fun j _ => ?_
    have hj : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => witnessRotPot0 x j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp witnessRotPot0_contDiff
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
      (hj.continuous_fderiv (by simp))
  obtain ⟨Md0, hMd0⟩ := hcb_cpt.exists_bound_of_continuousOn hdiv0_cont.continuousOn
  set M_div0 : ℝ := max Md0 0
  set K_drift : ℝ := 8 * Real.sqrt 2 / Real.pi
  set c : ℝ := min (1 / (32 * (M_norm + 1))) (1 / (64 * K_drift * (ε₀ + 1)))
  have hc_pos : 0 < c := by
    dsimp only [c, K_drift, M_norm]
    exact lt_min (by positivity) (by positivity)
  let A₁ : R3 → EuclideanSpace ℝ (Fin 3) := fun x => c • witnessRotPot0 x
  set ε_A : ℝ := |c| * ε₀
  set M_div : ℝ := c * M_div0
  have hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j) := fun j =>
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
      witnessRotPot0_contDiff)).of_le (by simp)
  have hA₁_c : Continuous A₁ := witnessRotPot0_contDiff.continuous.const_smul c
  have hA₁_b : ∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ 1 / 32 := fun x hx => by
    dsimp only [A₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hc1 : c ≤ 1 / (32 * (M_norm + 1)) := min_le_left _ _
    have hx_le : ‖witnessRotPot0 x‖ ≤ M_norm := (hM0 x hx).trans (le_max_left M0 0)
    have hMn_nn : 0 ≤ M_norm := le_max_right M0 0
    calc c * ‖witnessRotPot0 x‖ ≤ (1 / (32 * (M_norm + 1))) * M_norm :=
          mul_le_mul hc1 hx_le (norm_nonneg _) (by positivity)
      _ = (1 / 32) * (M_norm / (M_norm + 1)) := by field_simp [(by linarith : M_norm + 1 ≠ 0)]
      _ ≤ (1 / 32) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [div_le_one (by linarith)]; linarith
      _ = 1 / 32 := mul_one _
  have hdiv₁ : ∀ x ∈ closedBox3 1, |div3D A₁ x| ≤ M_div := fun x hx => by
    have hdiv_smul : div3D A₁ x = c * div3D witnessRotPot0 x := by
      unfold div3D
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold dirDerivR
      change fderiv ℝ (fun y : R3 => c * ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ witnessRotPot0) y)
          x (b3 j) =
        c * fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ witnessRotPot0) x (b3 j)
      have hd := (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        witnessRotPot0_contDiff).differentiable (by simp) x).hasFDerivAt
      rw [(hd.const_mul c).fderiv]; simp
    rw [hdiv_smul, abs_mul, abs_of_pos hc_pos]
    have hx_le : |div3D witnessRotPot0 x| ≤ M_div0 := by
      have := hMd0 x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left Md0 0)
    exact mul_le_mul_of_nonneg_left hx_le hc_pos.le
  have hA₁_supp : ∀ x : R3, ¬(|x 0| < 1 / 2 ∧ |x 1| < 1 / 2 ∧ |x 2| < 1 / 2) → A₁ x = 0 :=
    fun x hx => by simp [A₁, witnessRotPot0_supp hx]
  have hFour : HasMagFourierBound 1 A₁ ε_A := hasMagFourierBound_smul c hFour0
  have hcurl_ne : curl3D A₁ 0 ≠ 0 := by
    intro h0
    have h2 := congrFun h0 2
    have hsmul : curl3D A₁ 0 2 = c * curl3D witnessRotPot0 0 2 := by
      unfold curl3D dirDerivR
      have hdd : ∀ (p q : Fin 3),
          fderiv ℝ (fun y : R3 => A₁ y q) 0 (b3 p) =
            c * fderiv ℝ (fun y : R3 => witnessRotPot0 y q) 0 (b3 p) := fun p q => by
        change fderiv ℝ (fun y : R3 => c * ((EuclideanSpace.proj (𝕜 := ℝ) q) ∘ witnessRotPot0) y)
            0 (b3 p) =
          c * fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) q) ∘ witnessRotPot0) 0 (b3 p)
        have hd := (((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp
          witnessRotPot0_contDiff).differentiable (by simp) 0).hasFDerivAt
        rw [(hd.const_mul c).fderiv]; simp
      rw [hdd 0 1, hdd 1 0]; ring
    rw [hsmul, witnessRotPot0_curl_zero] at h2
    simp only [Pi.zero_apply] at h2
    linarith
  have hdrift :
      2 * ((Real.sqrt 2 * (2 * 1) / Real.pi) * ε_A + 3 * (1 / 32)) * (2 * 1) < 1 / 2 := by
    have hc2 : c ≤ 1 / (64 * K_drift * (ε₀ + 1)) := min_le_right _ _
    have hrew : 2 * ((Real.sqrt 2 * (2 * 1) / Real.pi) * ε_A + 3 * (1 / 32)) * (2 * 1) =
        K_drift * ε_A + 3 / 8 := by dsimp only [K_drift]; ring
    rw [hrew]
    have hK_pos : 0 < K_drift := by dsimp only [K_drift]; positivity
    have h1 : K_drift * ε_A ≤ 1 / 64 := by
      dsimp only [ε_A]
      rw [abs_of_pos hc_pos]
      calc K_drift * (c * ε₀)
          ≤ K_drift * ((1 / (64 * K_drift * (ε₀ + 1))) * ε₀) := by gcongr
        _ = (ε₀ / (ε₀ + 1)) * (1 / 64) := by
            field_simp [hK_pos.ne', (by linarith : ε₀ + 1 ≠ 0)]
        _ ≤ 1 * (1 / 64) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            rw [div_le_one (by linarith)]; linarith
        _ = 1 / 64 := one_mul _
    linarith
  refine ⟨A₁, M_div, ε_A, hA₁_c, hA₁_b, by dsimp only [M_div, M_div0]; positivity,
    by dsimp only [ε_A]; positivity, hA₁_cd, hdiv₁, hA₁_supp, hFour, hcurl_ne, hdrift, ?_⟩
  -- Distinct nonlinear DtN maps for `(A₁, 0)` vs `(A₁, witnessBump3D)` via uniqueness!
  by_contra hall
  push Not at hall
  have huniq := (nonlinear_nonzeroField_magSchrod_uniqueness_3D (q_min := 0)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1 / 32)
    (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num : (0 : ℝ) ≤ 1)
    (by dsimp only [M_div, M_div0]; positivity) (by dsimp only [ε_A]; positivity)
    hA₁_cd hA₁_cd hA₁_c hA₁_c hA₁_b hA₁_b hdiv₁
    (fun _ _ => rfl) (fun _ _ => rfl) hFour hdrift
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
    (by norm_num) (by norm_num) hall).1
  have h0_mem : (0 : R3) ∈ closedBox3 1 :=
      boxSetND_subset_closedBox3 1 (fun j => by simp; norm_num)
  have h0_eq := huniq 0 h0_mem
  have hb0 : witnessBump1D 0 = 1 := witnessBump1D.one_of_mem_closedBall (by simp [witnessBump1D])
  have hw0 : witnessBump3D 0 = 1 := by
    unfold witnessBump3D; simp only [PiLp.zero_apply, hb0]; norm_num
  linarith

end MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D
