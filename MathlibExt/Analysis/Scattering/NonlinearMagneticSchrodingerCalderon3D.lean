/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
public import MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D

/-!
# Nonlinear Magnetic Schrödinger Calderón Problem in 3D: Exact `U(1)` Gauge Reduction,
# Uniqueness, and Unconditional `O((log(1/δ))^{-2/5})` Logarithmic `H⁻¹` Stability

This module upgrades `MagneticSchrodingerCalderon3D` from the linearized regime around `(0, 0)` to
the **fully nonlinear** realizable weak `H¹(Q_L; ℂ)` magnetic Schrödinger Dirichlet-to-Neumann map
`Λ_{A, q}` on the 3D cube `Q_L = (-L/2, L/2)³`:

1. **Exact 3D Cube Poincaré Lemma (`cubePoincareGauge`, `exists_zeroBdry_gauge_of_curl_eq`):**
   Every `C²` curl-free vector field `B` vanishing outside `Q_L` is `B = ∇φ` for an explicit `C²`
   gauge `φ : R3 → ℝ` vanishing on `∂Q_L`, constructed via path integration from the lower face
   `x₂ = -L/2`.
2. **Exact Nonlinear `U(1)` Gauge Reduction (`weakMagSchrodDtN_eq_of_curl_eq`):**
   If two `C²` magnetic potentials `A₁, A₂` agree outside `Q_L` and generate the same magnetic
   field `curl3D A₁ = curl3D A₂` on `closedBox3 L`, then `Λ_{A₂, q} = Λ_{A₁, q}` identically on
   all smooth (`C²`) complex boundary traces (including corner traces!).
3. **Magnetic Lax–Milgram Quasimode Error & Complex Alessandrini Identity
   (`weakMagSchrod_quasimode_H1_error`, `weakMagSchrod_complex_alessandrini_quasimode_3D`,
   `weakMagSchrod_curlFree_complex_alessandrini_quasimode_3D`):**
   Zero smallness on `A₁, A₂, q₁, q₂` beyond coercivity `M_Aj² - q_min < 6 / L²`.
4. **General-Potential Scalar Faddeev CGO Quasimodes
   (`faddeevQuasi3D_scalar_uniform_H1_and_residual`):**
   Uniform-in-`S` `H¹(Q_L)` norm bound and `L²(Q_L)` PDE residual convergence for arbitrary
   continuous bounded real electric potentials `q` (no Liouville conductivity restriction).
5. **Nonlinear Curl-Free Magnetic Calderón Recovery
   (`nonlinear_curlFree_magSchrod_fourier_bound_3D`,
   `nonlinear_curlFree_magSchrod_uniqueness_3D`, `nonlinear_curlFree_magSchrod_log_stability_3D`):**
   - Exact nonlinear uniqueness `q₁ = q₂` on `closedBox3 L` AND exact `U(1)` gauge equivalence
     `A₂ = A₁ + ∇φ` (`φ|_{∂Q_L} = 0`).
   - Unconditional explicit `O((log(1/δ))^{-2/5})` logarithmic `H⁻¹(Q_L)` stability for `q₁ - q₂`
     across all `0 < δ ≤ 1/4`, with closed-form constant `C_nl(L, M_q)` independent of `M_A1, M_A2`.
6. **Non-Vacuity Witness (`concrete_curlFree_nonlinear_magSchrod_witness_3D`):**
   Explicit nonzero `C²` curl-free magnetic potential `A₁ = ∇(c · ψ)` (`A₁ ≠ 0`, `curl3D A₁ = 0`)
   proving both exact nonlinear `U(1)` gauge invariance and distinct DtN maps for `q₁ ≠ q₂`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D

open MeasureTheory Set Filter Real Matrix
open scoped Topology BigOperators RealInnerProductSpace ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann (e3)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open Laplacian

private lemma real_inner_mul (a b : ℝ) : inner ℝ a b = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma boxSetND_subset_closedBall3 (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) :
    boxSetND b L ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (|L| / 2)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (|L| / 2)) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right x]
    have hcoord : ∀ j : Fin 3, ‖⟪b j, x⟫‖ ^ 2 ≤ (|L| / 2) ^ 2 := fun j => by
      have hj := hx j
      rw [Real.norm_eq_abs, sq_abs]
      have hL0 : 0 ≤ L := by linarith [hj.1, hj.2]
      rw [abs_of_nonneg hL0]
      nlinarith [hj.1, hj.2]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hcoord j
    have h3 : (∑ _j : Fin 3, (|L| / 2) ^ 2) = 3 * (|L| / 2) ^ 2 := by simp
    have hr : (Real.sqrt 3 * (|L| / 2)) ^ 2 = 3 * (|L| / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hnn : 0 ≤ Real.sqrt 3 * (|L| / 2) := by positivity
  nlinarith [norm_nonneg x]

lemma integrableOn_boxSetND_of_continuousR (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _)).mono_set
    (boxSetND_subset_closedBall3 b L)

lemma integrableOn_boxSetND_of_continuousC (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L : ℝ) {f : R3 → ℂ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) _)).mono_set
    (boxSetND_subset_closedBall3 b L)

lemma sq_integral_mul_le_boxSetND (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    {f g : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in boxSetND b L, f x * g x) ^ 2 ≤
      (∫ x in boxSetND b L, f x ^ 2) * (∫ x in boxSetND b L, g x ^ 2) := by
  have hff := integrableOn_boxSetND_of_continuousR b L (hf.pow 2)
  have hgg := integrableOn_boxSetND_of_continuousR b L (hg.pow 2)
  have hfg := integrableOn_boxSetND_of_continuousR b L (hf.mul hg)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x in boxSetND b L, f x ^ 2) +
      2 * t * (∫ x in boxSetND b L, f x * g x) + (∫ x in boxSetND b L, g x ^ 2) := fun t => by
    have hnn : 0 ≤ ∫ x in boxSetND b L, (t * f x + g x) ^ 2 :=
      setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
    have hexp : ∫ x in boxSetND b L, (t * f x + g x) ^ 2 =
        t ^ 2 * (∫ x in boxSetND b L, f x ^ 2) +
          2 * t * (∫ x in boxSetND b L, f x * g x) + (∫ x in boxSetND b L, g x ^ 2) := by
      have hpt : (fun x => (t * f x + g x) ^ 2) = fun x =>
          (t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x)) + g x ^ 2 := funext fun x => by ring
      have hff' : IntegrableOn (fun x => t ^ 2 * f x ^ 2) (boxSetND b L) volume :=
        hff.const_mul (t ^ 2)
      have hfg' : IntegrableOn (fun x => (2 * t) * (f x * g x)) (boxSetND b L) volume :=
        hfg.const_mul (2 * t)
      have hsum' : IntegrableOn (fun x => t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x))
          (boxSetND b L) volume := hff'.add hfg'
      have hgg' : IntegrableOn (fun x => g x ^ 2) (boxSetND b L) volume := hgg
      rw [hpt, integral_add hsum' hgg', integral_add hff' hfg',
        integral_const_mul, integral_const_mul]
    linarith
  set A := ∫ x in boxSetND b L, f x ^ 2
  set B := ∫ x in boxSetND b L, f x * g x
  set C := ∫ x in boxSetND b L, g x ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * B + C := fun t => by
      have h := hquad t; rw [hA0, mul_zero, zero_add] at h; exact h
    have hB0 : B = 0 := by
      by_contra hne
      have h := hlin (-(C + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hne
      have heq : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [h2B]; ring
      linarith
    rw [hB0, zero_pow two_ne_zero, hA0, zero_mul]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h := hquad (-B / A)
    have hmul : A * ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']; ring
    have hnn : 0 ≤ A * C - B ^ 2 := by rw [← hmul]; exact mul_nonneg hA h
    linarith

private lemma mem_closedBox3_of_abs_le {L : ℝ} {x : R3}
    (hx : ∀ i : Fin 3, |x i| ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun i => x i, fun i _ =>
    ⟨by linarith [(abs_le.mp (hx i)).1], (abs_le.mp (hx i)).2⟩, ?_⟩
  apply b3.repr.injective; ext i
  simp [boxCoordEquiv, b3]

/-- Convenience constructor for points in `R3 = EuclideanSpace ℝ (Fin 3)`. -/
def mkR3 (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

private lemma mkR3_apply_0 (x y z : ℝ) : mkR3 x y z 0 = x := rfl
private lemma mkR3_apply_1 (x y z : ℝ) : mkR3 x y z 1 = y := rfl
private lemma mkR3_apply_2 (x y z : ℝ) : mkR3 x y z 2 = z := rfl

private lemma mkR3_eta (x : R3) : mkR3 (x 0) (x 1) (x 2) = x := by
  ext j; fin_cases j <;> rfl

private lemma mkR3_add_smul_b3_0 (x : R3) (s : ℝ) :
    x + s • b3 0 = mkR3 (x 0 + s) (x 1) (x 2) := by
  ext j; fin_cases j <;> simp [mkR3, b3, EuclideanSpace.basisFun_apply]

private lemma mkR3_add_smul_b3_1 (x : R3) (s : ℝ) :
    x + s • b3 1 = mkR3 (x 0) (x 1 + s) (x 2) := by
  ext j; fin_cases j <;> simp [mkR3, b3, EuclideanSpace.basisFun_apply]

private lemma mkR3_add_smul_b3_2 (x : R3) (s : ℝ) :
    x + s • b3 2 = mkR3 (x 0) (x 1) (x 2 + s) := by
  ext j; fin_cases j <;> simp [mkR3, b3, EuclideanSpace.basisFun_apply]

private lemma continuous_mkR3_coord2 (x y : ℝ) : Continuous (fun t : ℝ => mkR3 x y t) := by
  have h : (fun t : ℝ => mkR3 x y t) = fun t => mkR3 x y 0 + t • b3 2 :=
    funext fun t => by ext j; fin_cases j <;> simp [mkR3, b3, EuclideanSpace.basisFun_apply]
  rw [h]; exact continuous_const.add (continuous_id.smul continuous_const)

private lemma continuous_mkR3_02 (y : ℝ) :
    Continuous (fun p : ℝ × ℝ => mkR3 p.1 y p.2) := by
  have h : (fun p : ℝ × ℝ => mkR3 p.1 y p.2) =
      fun p => mkR3 0 y 0 + p.1 • b3 0 + p.2 • b3 2 :=
    funext fun p => by ext j; fin_cases j <;> simp [mkR3, b3, EuclideanSpace.basisFun_apply]
  rw [h]
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

private lemma continuous_mkR3_12 (x : ℝ) :
    Continuous (fun p : ℝ × ℝ => mkR3 x p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => mkR3 x p.1 p.2) =
      fun p => mkR3 x 0 0 + p.1 • b3 1 + p.2 • b3 2 :=
    funext fun p => by ext j; fin_cases j <;> simp [mkR3, b3, EuclideanSpace.basisFun_apply]
  rw [h]
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

/-- Parametric differentiation under the interval integral for jointly continuous `F, F'`
(elementary Fubini + FTC proof, zero dominated-convergence overhead). -/
private lemma hasDerivAt_intervalIntegral_joint {a b t₀ : ℝ} {F F' : ℝ → ℝ → ℝ}
    (hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF'c : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ s x, HasDerivAt (fun τ => F τ x) (F' s x) s) :
    HasDerivAt (fun τ => ∫ x in a..b, F τ x) (∫ x in a..b, F' t₀ x) t₀ := by
  have h_swap_le : ∀ {u v c d : ℝ}, u ≤ v → c ≤ d →
      (∫ x in c..d, ∫ s in u..v, F' s x) = ∫ s in u..v, ∫ x in c..d, F' s x := by
    intro u v c d huv hcd
    rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le huv]
    simp_rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hcd]
    have hint : Integrable (fun p : ℝ × ℝ => F' p.2 p.1)
        ((volume.restrict (Set.Ioc c d)).prod (volume.restrict (Set.Ioc u v))) := by
      rw [Measure.prod_restrict]
      exact ((hF'c.comp continuous_swap).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint
  have h_swap : ∀ (s₁ s₂ : ℝ),
      (∫ x in a..b, ∫ s in s₁..s₂, F' s x) = ∫ s in s₁..s₂, ∫ x in a..b, F' s x := by
    intro s₁ s₂
    rcases le_total a b with hab | hba <;> rcases le_total s₁ s₂ with hs | hs
    · exact h_swap_le hs hab
    · rw [intervalIntegral.integral_symm s₂ s₁]
      simp_rw [intervalIntegral.integral_symm s₂ s₁, intervalIntegral.integral_neg]
      rw [h_swap_le hs hab]
    · rw [intervalIntegral.integral_symm b a]
      simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_neg]
      rw [h_swap_le hs hba]
    · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm s₂ s₁]
      simp_rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm s₂ s₁,
        intervalIntegral.integral_neg, neg_neg]
      rw [h_swap_le hs hba]
  have hG_c : Continuous (fun s => ∫ x in a..b, F' s x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF'c a b
  have hfun : (fun τ => ∫ x in a..b, F τ x) =
      fun τ => (∫ x in a..b, F t₀ x) + ∫ s in t₀..τ, ∫ x in a..b, F' s x := by
    funext τ
    have hftc : ∀ x, F τ x - F t₀ x = ∫ s in t₀..τ, F' s x := fun x =>
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s x)
        ((hF'c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable t₀ τ)).symm
    have hsub : (∫ x in a..b, F τ x) - (∫ x in a..b, F t₀ x) =
        ∫ x in a..b, ∫ s in t₀..τ, F' s x := by
      have hi1 : IntervalIntegrable (fun x => F τ x) volume a b :=
        (hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun x => F t₀ x) volume a b :=
        (hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun x _ => hftc x
    rw [h_swap t₀ τ] at hsub
    linarith
  rw [hfun]
  simpa using (intervalIntegral.integral_hasDerivAt_right
    (hG_c.intervalIntegrable t₀ t₀)
    (hG_c.stronglyMeasurableAtFilter volume (𝓝 t₀)) hG_c.continuousAt).const_add
      (∫ x in a..b, F t₀ x)

/-- Explicit 1D-integral 3D cube Poincaré gauge potential:
`φ(x, y, z) := ∫_{-L/2}^z B₂(x, y, t) dt`. -/
noncomputable def cubePoincareGauge (L : ℝ) (B : R3 → EuclideanSpace ℝ (Fin 3)) (x : R3) : ℝ :=
  ∫ t in (-L / 2)..(x 2), B (mkR3 (x 0) (x 1) t) 2

/-- If `B : R3 → R3` vanishes outside the open cube `(-L/2, L/2)³` and satisfies `curl B = 0` on
`closedBox3 L`, then `curl B = 0` on all of `R3`. -/
lemma curl3D_eq_zero_all_of_closedBox3 {L : ℝ} {B : R3 → EuclideanSpace ℝ (Fin 3)}
    (hB_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → B x = 0)
    (hcurl : ∀ x ∈ closedBox3 L, curl3D B x = 0) :
    ∀ x : R3, curl3D B x = 0 := by
  intro x
  by_cases hx : x ∈ closedBox3 L
  · exact hcurl x hx
  · have hopen : IsOpen (closedBox3 L)ᶜ := (isCompact_closedBox3 L).isClosed.isOpen_compl
    have hmem : x ∈ (closedBox3 L)ᶜ := hx
    have hderiv0 : ∀ (j k : Fin 3), dirDerivR b3 j (fun y => B y k) x = 0 := by
      intro j k
      have hev : (fun y => B y k) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with y hy
        have hnot : ¬(|y 0| < L / 2 ∧ |y 1| < L / 2 ∧ |y 2| < L / 2) := by
          intro ⟨h0, h1, h2⟩
          exact hy (mem_closedBox3_of_abs_le fun i => by
            fin_cases i <;> [exact h0.le; exact h1.le; exact h2.le])
        simp [hB_supp y hnot]
      unfold dirDerivR
      rw [hev.fderiv_eq, fderiv_const_apply]
      simp
    ext i; fin_cases i <;> simp [curl3D, hderiv0]

/-- Exact directional derivatives of a `C¹` function along standard basis `b3 j`. -/
private lemma hasDerivAt_comp_b3 {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) (x : R3) :
    HasDerivAt (fun s : ℝ => f (x + s • b3 j)) (dirDerivR b3 j f x) 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • b3 j) (b3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • b3 j) := by
    rw [zero_smul, add_zero]
    exact (hf.differentiable (by norm_num) x).hasFDerivAt
  simpa [Function.comp_def, dirDerivR] using hfd.comp_hasDerivAt 0 hline

private lemma hasDerivAt_comp_b3_at {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3)
    (x : R3) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • b3 j)) (dirDerivR b3 j f (x + s₀ • b3 j)) s₀ := by
  have hline : HasDerivAt (fun s : ℝ => x + s • b3 j) (b3 j) s₀ := by
    simpa using ((hasDerivAt_id s₀).smul_const (b3 j)).const_add x
  have hfd := (hf.differentiable (by norm_num) (x + s₀ • b3 j)).hasFDerivAt
  simpa [Function.comp_def, dirDerivR] using hfd.comp_hasDerivAt s₀ hline

/-- **Exact 3D Cube Poincaré Lemma:**
For any `C²` vector field `B : R3 → R3` supported inside the open cube `(-L/2, L/2)³` with
`curl3D B = 0` on `closedBox3 L`, the explicit 1D-integral gauge potential
`φ := cubePoincareGauge L B` satisfies:
1. `ContDiff ℝ 2 φ` (in fact `C³` on all of `R3`),
2. `VanishesBoxBdryR L φ` (vanishes on all 6 faces of `∂Q_L`), and
3. `∀ x, WithLp.toLp 2 (gradVec φ x) = B x` identically on `R3`! -/
theorem exists_zeroBdry_gauge_of_curl_eq {L : ℝ} (hL : 0 < L)
    {B : R3 → EuclideanSpace ℝ (Fin 3)}
    (hB_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => B x j))
    (hB_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → B x = 0)
    (hcurl : ∀ x ∈ closedBox3 L, curl3D B x = 0) :
    let φ := cubePoincareGauge L B
    ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧
      ∀ x : R3, (WithLp.toLp 2 (gradVec φ x) : EuclideanSpace ℝ (Fin 3)) = B x := by
  intro φ
  have hcurl_all : ∀ x : R3, curl3D B x = 0 := curl3D_eq_zero_all_of_closedBox3 hB_supp hcurl
  have hB1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => B x j) := fun j =>
    (hB_cd j).of_le (by norm_num)
  have hB_c : Continuous B :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => (hB1 j).continuous)
  have hdir_c : ∀ (j k : Fin 3), Continuous (dirDerivR b3 j (fun y => B y k)) := fun j k => by
    have hfd_c : Continuous (fderiv ℝ (fun y => B y k)) :=
      (hB1 k).continuous_fderiv (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp hfd_c
  -- Partial derivatives of `φ` along all three coordinate axes equal `B · j`:
  have hpd0 : ∀ x : R3, ∀ s : ℝ,
      HasDerivAt (fun τ => φ (x + τ • b3 0)) (B (x + s • b3 0) 0) s := by
    intro x s
    have hrew : (fun τ => φ (x + τ • b3 0)) =
        fun τ => ∫ t in (-L / 2)..(x 2), B (mkR3 (x 0 + τ) (x 1) t) 2 := funext fun τ => by
      simp only [φ, cubePoincareGauge, mkR3_add_smul_b3_0, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]
    rw [hrew]
    have hFc : Continuous (fun p : ℝ × ℝ => B (mkR3 (x 0 + p.1) (x 1) p.2) 2) :=
      ((hB1 2).continuous).comp ((continuous_mkR3_02 (x 1)).comp
        ((continuous_const.add continuous_fst).prodMk continuous_snd))
    have hF'c : Continuous (fun p : ℝ × ℝ =>
        dirDerivR b3 0 (fun y => B y 2) (mkR3 (x 0 + p.1) (x 1) p.2)) :=
      (hdir_c 0 2).comp ((continuous_mkR3_02 (x 1)).comp
        ((continuous_const.add continuous_fst).prodMk continuous_snd))
    have hpt : ∀ (τ t : ℝ), HasDerivAt (fun u => B (mkR3 (x 0 + u) (x 1) t) 2)
        (dirDerivR b3 0 (fun y => B y 2) (mkR3 (x 0 + τ) (x 1) t)) τ := fun τ t => by
      have h1 := hasDerivAt_comp_b3_at (hB1 2) 0 (mkR3 (x 0) (x 1) t) τ
      simpa only [mkR3_add_smul_b3_0, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2] using h1
    have hder := hasDerivAt_intervalIntegral_joint (a := -L / 2) (b := x 2) (t₀ := s)
      hFc hF'c hpt
    refine hder.congr_deriv ?_
    have hcongr : ∀ t ∈ Set.uIcc (-L / 2) (x 2),
        dirDerivR b3 0 (fun y => B y 2) (mkR3 (x 0 + s) (x 1) t) =
          dirDerivR b3 2 (fun y => B y 0) (mkR3 (x 0 + s) (x 1) t) := fun t _ => by
      have hc := congrFun (hcurl_all (mkR3 (x 0 + s) (x 1) t)) 1
      simp only [curl3D, Pi.zero_apply] at hc
      linarith
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -L / 2) (b := x 2)
      (f := fun t => B (mkR3 (x 0 + s) (x 1) t) 0)
      (f' := fun t => dirDerivR b3 2 (fun y => B y 0) (mkR3 (x 0 + s) (x 1) t))
      (fun t _ => by
        have h1 := hasDerivAt_comp_b3_at (hB1 0) 2 (mkR3 (x 0 + s) (x 1) 0) t
        simpa only [mkR3_add_smul_b3_2, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2,
          zero_add] using h1)
      (((hdir_c 2 0).comp (continuous_mkR3_coord2 (x 0 + s) (x 1))).intervalIntegrable _ _)
    rw [hftc]
    have hbot : B (mkR3 (x 0 + s) (x 1) (-L / 2)) 0 = 0 := by
      have hb := hB_supp (mkR3 (x 0 + s) (x 1) (-L / 2)) (fun ⟨_, _, h2⟩ => by
        simp only [mkR3_apply_2, neg_div, abs_neg, abs_of_pos (half_pos hL)] at h2
        exact lt_irrefl _ h2)
      simp [hb]
    rw [hbot, sub_zero, mkR3_add_smul_b3_0]
  have hpd1 : ∀ x : R3, ∀ s : ℝ,
      HasDerivAt (fun τ => φ (x + τ • b3 1)) (B (x + s • b3 1) 1) s := by
    intro x s
    have hrew : (fun τ => φ (x + τ • b3 1)) =
        fun τ => ∫ t in (-L / 2)..(x 2), B (mkR3 (x 0) (x 1 + τ) t) 2 := funext fun τ => by
      simp only [φ, cubePoincareGauge, mkR3_add_smul_b3_1, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]
    rw [hrew]
    have hFc : Continuous (fun p : ℝ × ℝ => B (mkR3 (x 0) (x 1 + p.1) p.2) 2) :=
      ((hB1 2).continuous).comp ((continuous_mkR3_12 (x 0)).comp
        ((continuous_const.add continuous_fst).prodMk continuous_snd))
    have hF'c : Continuous (fun p : ℝ × ℝ =>
        dirDerivR b3 1 (fun y => B y 2) (mkR3 (x 0) (x 1 + p.1) p.2)) :=
      (hdir_c 1 2).comp ((continuous_mkR3_12 (x 0)).comp
        ((continuous_const.add continuous_fst).prodMk continuous_snd))
    have hpt : ∀ (τ t : ℝ), HasDerivAt (fun u => B (mkR3 (x 0) (x 1 + u) t) 2)
        (dirDerivR b3 1 (fun y => B y 2) (mkR3 (x 0) (x 1 + τ) t)) τ := fun τ t => by
      have h1 := hasDerivAt_comp_b3_at (hB1 2) 1 (mkR3 (x 0) (x 1) t) τ
      simpa only [mkR3_add_smul_b3_1, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2] using h1
    have hder := hasDerivAt_intervalIntegral_joint (a := -L / 2) (b := x 2) (t₀ := s)
      hFc hF'c hpt
    refine hder.congr_deriv ?_
    have hcongr : ∀ t ∈ Set.uIcc (-L / 2) (x 2),
        dirDerivR b3 1 (fun y => B y 2) (mkR3 (x 0) (x 1 + s) t) =
          dirDerivR b3 2 (fun y => B y 1) (mkR3 (x 0) (x 1 + s) t) := fun t _ => by
      have hc := congrFun (hcurl_all (mkR3 (x 0) (x 1 + s) t)) 0
      simp only [curl3D, Pi.zero_apply] at hc
      linarith
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -L / 2) (b := x 2)
      (f := fun t => B (mkR3 (x 0) (x 1 + s) t) 1)
      (f' := fun t => dirDerivR b3 2 (fun y => B y 1) (mkR3 (x 0) (x 1 + s) t))
      (fun t _ => by
        have h1 := hasDerivAt_comp_b3_at (hB1 1) 2 (mkR3 (x 0) (x 1 + s) 0) t
        simpa only [mkR3_add_smul_b3_2, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2,
          zero_add] using h1)
      (((hdir_c 2 1).comp (continuous_mkR3_coord2 (x 0) (x 1 + s))).intervalIntegrable _ _)
    rw [hftc]
    have hbot : B (mkR3 (x 0) (x 1 + s) (-L / 2)) 1 = 0 := by
      have hb := hB_supp (mkR3 (x 0) (x 1 + s) (-L / 2)) (fun ⟨_, _, h2⟩ => by
        simp only [mkR3_apply_2, neg_div, abs_neg, abs_of_pos (half_pos hL)] at h2
        exact lt_irrefl _ h2)
      simp [hb]
    rw [hbot, sub_zero, mkR3_add_smul_b3_1]
  have hpd2 : ∀ x : R3, ∀ s : ℝ,
      HasDerivAt (fun τ => φ (x + τ • b3 2)) (B (x + s • b3 2) 2) s := by
    intro x s
    have hrew : (fun τ => φ (x + τ • b3 2)) =
        fun τ => ∫ t in (-L / 2)..(x 2 + τ), B (mkR3 (x 0) (x 1) t) 2 := funext fun τ => by
      simp only [φ, cubePoincareGauge, mkR3_add_smul_b3_2, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]
    rw [hrew]
    have hgc : Continuous (fun t => B (mkR3 (x 0) (x 1) t) 2) :=
      (hB1 2).continuous.comp (continuous_mkR3_coord2 (x 0) (x 1))
    have hright := intervalIntegral.integral_hasDerivAt_right
      (hgc.intervalIntegrable (-L / 2) (x 2 + s))
      (hgc.stronglyMeasurableAtFilter volume (𝓝 (x 2 + s))) hgc.continuousAt
    have hcomp := hright.comp s ((hasDerivAt_id s).const_add (x 2))
    have hmk : mkR3 (x 0) (x 1) (x 2 + s) = x + s • b3 2 := (mkR3_add_smul_b3_2 x s).symm
    simpa only [Function.comp_def, mul_one, hmk] using hcomp
  -- Combine the 3 continuous partial derivatives into `HasFDerivAt φ (innerSL ℝ (B x)) x`:
  have hfd_φ : ∀ x : R3, HasFDerivAt φ (innerSL ℝ (B x)) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hB_ca : ContinuousAt B x := hB_c.continuousAt
    rw [Metric.continuousAt_iff] at hB_ca
    obtain ⟨δ, hδ_pos, hδ⟩ := hB_ca (c / 3) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : R3) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    let x₁ : R3 := x + h 0 • b3 0
    let x₂ : R3 := x₁ + h 1 • b3 1
    have hx3 : x₂ + h 2 • b3 2 = x + h := by
      ext j; fin_cases j <;> simp [x₂, x₁, b3, EuclideanSpace.basisFun_apply]
    have hdiff0 : φ x₁ - φ x = ∫ s in (0 : ℝ)..(h 0), B (x + s • b3 0) 0 := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := h 0)
        (f := fun s => φ (x + s • b3 0)) (f' := fun s => B (x + s • b3 0) 0)
        (fun s _ => hpd0 x s)
        (((hB1 0).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)
      simpa [x₁] using h1.symm
    have hdiff1 : φ x₂ - φ x₁ = ∫ s in (0 : ℝ)..(h 1), B (x₁ + s • b3 1) 1 := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := h 1)
        (f := fun s => φ (x₁ + s • b3 1)) (f' := fun s => B (x₁ + s • b3 1) 1)
        (fun s _ => hpd1 x₁ s)
        (((hB1 1).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)
      simpa [x₂] using h1.symm
    have hdiff2 : φ (x + h) - φ x₂ = ∫ s in (0 : ℝ)..(h 2), B (x₂ + s • b3 2) 2 := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := h 2)
        (f := fun s => φ (x₂ + s • b3 2)) (f' := fun s => B (x₂ + s • b3 2) 2)
        (fun s _ => hpd2 x₂ s)
        (((hB1 2).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)
      have h2 := h1.symm; rw [hx3, zero_smul, add_zero] at h2; exact h2
    have hlin : innerSL ℝ (B x) h =
        (∫ _ in (0 : ℝ)..(h 0), B x 0) + (∫ _ in (0 : ℝ)..(h 1), B x 1) +
        (∫ _ in (0 : ℝ)..(h 2), B x 2) := by
      simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, star_trivial, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hrem : φ (x + h) - φ x - innerSL ℝ (B x) h =
        (∫ s in (0 : ℝ)..(h 0), (B (x + s • b3 0) 0 - B x 0)) +
        (∫ s in (0 : ℝ)..(h 1), (B (x₁ + s • b3 1) 1 - B x 1)) +
        (∫ s in (0 : ℝ)..(h 2), (B (x₂ + s • b3 2) 2 - B x 2)) := by
      have hi0 : ∫ s in (0 : ℝ)..(h 0), (B (x + s • b3 0) 0 - B x 0) =
          (∫ s in (0 : ℝ)..(h 0), B (x + s • b3 0) 0) - (∫ _ in (0 : ℝ)..(h 0), B x 0) :=
        intervalIntegral.integral_sub
          (((hB1 0).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)
          intervalIntegrable_const
      have hi1 : ∫ s in (0 : ℝ)..(h 1), (B (x₁ + s • b3 1) 1 - B x 1) =
          (∫ s in (0 : ℝ)..(h 1), B (x₁ + s • b3 1) 1) - (∫ _ in (0 : ℝ)..(h 1), B x 1) :=
        intervalIntegral.integral_sub
          (((hB1 1).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)
          intervalIntegrable_const
      have hi2 : ∫ s in (0 : ℝ)..(h 2), (B (x₂ + s • b3 2) 2 - B x 2) =
          (∫ s in (0 : ℝ)..(h 2), B (x₂ + s • b3 2) 2) - (∫ _ in (0 : ℝ)..(h 2), B x 2) :=
        intervalIntegral.integral_sub
          (((hB1 2).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)
          intervalIntegrable_const
      rw [hi0, hi1, hi2, ← hdiff0, ← hdiff1, ← hdiff2, hlin]; ring
    have hnorm_seg : ∀ (y : R3), (∀ j : Fin 3, |y j - x j| ≤ |h j|) → dist y x < δ := by
      intro y hy
      rw [dist_eq_norm]
      have hsq : ‖y - x‖ ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [PiLp.sub_apply, Real.norm_eq_abs]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hy j)
      have hle : ‖y - x‖ ≤ ‖h‖ := by nlinarith [norm_nonneg (y - x), norm_nonneg h]
      exact hle.trans_lt hh
    have hbd_int : ∀ (j : Fin 3) (y₀ : R3)
        (hy : ∀ s ∈ Set.uIoc (0 : ℝ) (h j), ∀ k : Fin 3, |(y₀ + s • b3 j) k - x k| ≤ |h k|),
        ‖∫ s in (0 : ℝ)..(h j), (B (y₀ + s • b3 j) j - B x j)‖ ≤ (c / 3) * ‖h‖ := by
      intro j y₀ hy
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 3)
        (a := (0 : ℝ)) (b := h j) fun s hs => by
          have hd : dist (B (y₀ + s • b3 j)) (B x) < c / 3 := hδ (hnorm_seg _ (hy s hs))
          rw [dist_eq_norm] at hd
          have hcoord : ‖B (y₀ + s • b3 j) j - B x j‖ ≤ ‖B (y₀ + s • b3 j) - B x‖ :=
            PiLp.norm_apply_le (B (y₀ + s • b3 j) - B x) j
          exact hcoord.trans hd.le
      rw [sub_zero] at h1
      have hhj : |h j| ≤ ‖h‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h j
      exact h1.trans (mul_le_mul_of_nonneg_left hhj (by positivity))
    have hmem_abs : ∀ {u s : ℝ}, s ∈ Set.uIoc (0 : ℝ) u → |s| ≤ |u| := fun {u s} hs => by
      rcases le_total 0 u with hu | hu
      · rw [Set.uIoc_of_le hu] at hs
        rw [abs_of_pos hs.1, abs_of_nonneg hu]; exact hs.2
      · rw [Set.uIoc_of_ge hu] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos hu]; linarith [hs.1]
    have hb_eq : ∀ j k : Fin 3, b3 j k = if k = j then 1 else 0 := fun j k => by
      fin_cases j <;> fin_cases k <;> simp [b3, EuclideanSpace.basisFun_apply]
    have hb0 := hbd_int 0 x fun s hs k => by
      fin_cases k
      · change |(x + s • b3 0) 0 - x 0| ≤ |h 0|
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq, ↓reduceIte,
          mul_one, add_sub_cancel_left]
        exact hmem_abs hs
      · simp
      · simp
    have hb1 := hbd_int 1 x₁ fun s hs k => by
      fin_cases k
      · simp [x₁]
      · change |(x₁ + s • b3 1) 1 - x 1| ≤ |h 1|
        simp only [x₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq,
          show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
          mul_zero, add_zero, mul_one, add_sub_cancel_left]
        exact hmem_abs hs
      · simp [x₁]
    have hb2 := hbd_int 2 x₂ fun s hs k => by
      fin_cases k
      · simp [x₂, x₁]
      · simp [x₂, x₁]
      · change |(x₂ + s • b3 2) 2 - x 2| ≤ |h 2|
        simp only [x₂, x₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb_eq,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
          mul_zero, add_zero, mul_one, add_sub_cancel_left]
        exact hmem_abs hs
    rw [hrem]
    calc ‖(∫ s in (0 : ℝ)..(h 0), (B (x + s • b3 0) 0 - B x 0)) +
            (∫ s in (0 : ℝ)..(h 1), (B (x₁ + s • b3 1) 1 - B x 1)) +
            (∫ s in (0 : ℝ)..(h 2), (B (x₂ + s • b3 2) 2 - B x 2))‖
        ≤ ‖(∫ s in (0 : ℝ)..(h 0), (B (x + s • b3 0) 0 - B x 0)) +
            (∫ s in (0 : ℝ)..(h 1), (B (x₁ + s • b3 1) 1 - B x 1))‖ +
            ‖∫ s in (0 : ℝ)..(h 2), (B (x₂ + s • b3 2) 2 - B x 2)‖ := norm_add_le _ _
      _ ≤ ‖∫ s in (0 : ℝ)..(h 0), (B (x + s • b3 0) 0 - B x 0)‖ +
            ‖∫ s in (0 : ℝ)..(h 1), (B (x₁ + s • b3 1) 1 - B x 1)‖ +
            ‖∫ s in (0 : ℝ)..(h 2), (B (x₂ + s • b3 2) 2 - B x 2)‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ ≤ (c / 3) * ‖h‖ + (c / 3) * ‖h‖ + (c / 3) * ‖h‖ :=
          add_le_add (add_le_add hb0 hb1) hb2
      _ = c * ‖h‖ := by ring
  -- Now `fderiv ℝ φ = fun x => innerSL ℝ (B x)`, which is `ContDiff ℝ 2`!
  have hfderiv_eq : fderiv ℝ φ = fun x => innerSL ℝ (B x) :=
    funext fun x => (hfd_φ x).fderiv
  have hB_cd_vec : ContDiff ℝ 1 B := by
    have hsum : B = fun x => ∑ j : Fin 3, (B x j) • b3 j := funext fun x => by
      ext k; fin_cases k <;> simp [Fin.sum_univ_three, b3, EuclideanSpace.basisFun_apply]
    rw [hsum]
    exact ContDiff.sum fun j _ => (hB1 j).smul contDiff_const
  have hφ_cd2 : ContDiff ℝ 2 φ := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hfd_φ x).differentiableAt, fun h => by simp at h, ?_⟩
    rw [hfderiv_eq]
    exact ((innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ).contDiff.of_le le_top).comp hB_cd_vec
  -- `gradVec φ x = B x`:
  have hgrad : ∀ x : R3, (WithLp.toLp 2 (gradVec φ x) : EuclideanSpace ℝ (Fin 3)) = B x := by
    intro x
    ext j
    simp only [gradVec, hfderiv_eq, innerSL_apply_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    fin_cases j <;> simp
  -- `VanishesBoxBdryR L φ`:
  have hbdry_face : ∀ (x : R3) (j : Fin 3), |x j| = L / 2 → φ x = 0 := by
    intro x j hj
    fin_cases j
    · dsimp only [φ, cubePoincareGauge]
      refine (intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero
      have hb := hB_supp (mkR3 (x 0) (x 1) t) (fun ⟨h0, _, _⟩ => by
        simp only [mkR3_apply_0] at h0; change |x 0| = L / 2 at hj; linarith)
      simp [hb]
    · dsimp only [φ, cubePoincareGauge]
      refine (intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero
      have hb := hB_supp (mkR3 (x 0) (x 1) t) (fun ⟨_, h1, _⟩ => by
        simp only [mkR3_apply_1] at h1; change |x 1| = L / 2 at hj; linarith)
      simp [hb]
    · rcases eq_or_eq_neg_of_abs_eq hj with hpos | hneg
      · have hleft : φ (mkR3 (-L / 2) (x 1) (L / 2)) = 0 := by
          dsimp only [φ, cubePoincareGauge]
          refine (intervalIntegral.integral_congr fun t _ => ?_).trans
            intervalIntegral.integral_zero
          have hb := hB_supp (mkR3 (-L / 2) (x 1) t) (fun ⟨h0, _, _⟩ => by
            simp only [mkR3_apply_0, neg_div, abs_neg, abs_of_pos (half_pos hL)] at h0
            exact lt_irrefl _ h0)
          simp only [mkR3_apply_0, mkR3_apply_1]; rw [hb]; rfl
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := -L / 2) (b := x 0)
          (f := fun s => φ (mkR3 s (x 1) (L / 2)))
          (f' := fun _ => (0 : ℝ))
          (fun s _ => by
            have h1 := hpd0 (mkR3 0 (x 1) (L / 2)) s
            have hzero : B (mkR3 0 (x 1) (L / 2) + s • b3 0) 0 = 0 := by
              have hb := hB_supp (mkR3 0 (x 1) (L / 2) + s • b3 0) (fun ⟨_, _, h2⟩ => by
                rw [mkR3_add_smul_b3_0, mkR3_apply_2, mkR3_apply_2, abs_of_pos (half_pos hL)] at h2
                exact lt_irrefl _ h2)
              rw [hb]; rfl
            rw [hzero] at h1
            simpa only [mkR3_add_smul_b3_0, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2,
              zero_add] using h1)
          intervalIntegrable_const
        rw [intervalIntegral.integral_zero, hleft, sub_zero] at hftc
        have hx_eq : mkR3 (x 0) (x 1) (L / 2) = x := by rw [← hpos]; exact mkR3_eta x
        rw [← hx_eq]; exact hftc.symm
      · dsimp only [φ, cubePoincareGauge]
        have hx2 : x 2 = -L / 2 := by change x 2 = -(L / 2) at hneg; linarith
        rw [hx2, intervalIntegral.integral_same]
  have hbdry : VanishesBoxBdryR L φ := by
    intro j y _
    have hcoord : ∀ t : ℝ, (boxPoint b3 j t y) j = t := fun t => by
      have hi := boxPoint_inner_same b3 j t y
      have hinner : ⟪b3 j, boxPoint b3 j t y⟫ = (boxPoint b3 j t y) j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]
      linarith
    exact ⟨hbdry_face _ j (by rw [hcoord, abs_of_pos (half_pos hL)]),
      hbdry_face _ j (by rw [hcoord, neg_div, abs_neg, abs_of_pos (half_pos hL)])⟩
  exact ⟨hφ_cd2, hbdry, hgrad⟩

/-- **Exact Nonlinear `U(1)` Gauge Reduction of the Realizable Weak `H¹` Magnetic DtN Map:**
If two `C²` magnetic potentials `A₁, A₂` agree outside the open cube `(-L/2, L/2)³` and generate
the **same** magnetic field `curl3D A₁ = curl3D A₂` on `closedBox3 L`, then for any electric
potential `q` and any smooth (`C²`) complex boundary traces `g, h` (including corner traces):
`weakMagSchrodDtN A₂ q g h = weakMagSchrodDtN A₁ q g h`! -/
theorem weakMagSchrodDtN_eq_of_curl_eq {L M_A1 M_A2 M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_cont : Continuous A₁) (hA₂_cont : Continuous A₂)
    (hA₁_bd : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1)
    (hA₂_bd : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hA_eq_out : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = A₂ x)
    (hcurl_eq : ∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    {gr gi hr hi : R3 → ℝ} (hgr : ContDiff ℝ 2 gr) (hgi : ContDiff ℝ 2 gi)
    (hhr : ContDiff ℝ 2 hr) (hhi : ContDiff ℝ 2 hi) :
    let g := embH1Mag L hL gr gi (hgr.of_le (by norm_num)) (hgi.of_le (by norm_num))
    let h := embH1Mag L hL hr hi (hhr.of_le (by norm_num)) (hhi.of_le (by norm_num))
    weakMagSchrodDtN hL hMA2 hMq hA₂_cont hA₂_bd hq_cont hq_bd hq_min hcoerc2 g h =
      weakMagSchrodDtN hL hMA1 hMq hA₁_cont hA₁_bd hq_cont hq_bd hq_min hcoerc1 g h := by
  intro g h
  let B : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₂ x - A₁ x
  have hB_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => B x j) := fun j =>
    (hA₂_cd j).sub (hA₁_cd j)
  have hB_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → B x = 0 :=
    fun x hx => by dsimp only [B]; rw [hA_eq_out x hx, sub_self]
  have hcurl_B : ∀ x ∈ closedBox3 L, curl3D B x = 0 := by
    intro x hx
    have hlin : ∀ (j k : Fin 3), dirDerivR b3 j (fun y => B y k) x =
        dirDerivR b3 j (fun y => A₂ y k) x - dirDerivR b3 j (fun y => A₁ y k) x := by
      intro j k
      unfold dirDerivR
      have hfd := ((hA₂_cd k).differentiable (by norm_num) x).hasFDerivAt.sub
        ((hA₁_cd k).differentiable (by norm_num) x).hasFDerivAt
      have hfun : (fun y => B y k) = (fun y => A₂ y k) - (fun y => A₁ y k) := rfl
      rw [hfun, hfd.fderiv]; simp
    have heq := hcurl_eq x hx
    ext i
    have hi := congrFun heq i
    fin_cases i <;> simp only [curl3D, hlin, Pi.zero_apply] at hi ⊢ <;> linarith
  obtain ⟨hφ_cd, hφ_bdry, hφ_grad⟩ :=
    exists_zeroBdry_gauge_of_curl_eq hL hB_cd hB_supp hcurl_B
  let φ := cubePoincareGauge L B
  have hA2_eq : ∀ x : R3, A₁ x + (WithLp.toLp 2 (gradVec φ x) : EuclideanSpace ℝ (Fin 3)) = A₂ x :=
    fun x => by rw [hφ_grad x]; dsimp only [B]; exact add_sub_cancel _ _
  have hA2_fun : (fun x => A₁ x + (WithLp.toLp 2 (gradVec φ x) : EuclideanSpace ℝ (Fin 3))) = A₂ :=
    funext hA2_eq
  have hA'_bd : ∀ x ∈ closedBox3 L,
      ‖A₁ x + (WithLp.toLp 2 (gradVec φ x) : EuclideanSpace ℝ (Fin 3))‖ ≤ M_A2 :=
    fun x hx => by rw [hA2_eq x]; exact hA₂_bd x hx
  have hinv := weakMagSchrodDtN_gauge_invariance hL hMA1 hMA2 hMq hA₁_cont hA₁_bd
    hφ_cd hφ_bdry hA'_bd hq_cont hq_bd hq_min hcoerc1 hcoerc2 hgr hgi hhr hhi
  convert hinv using 1
  congr 1; exact hA2_fun.symm

/-- Real part of the magnetic Schrödinger differential operator
`L_{A, q} (w_r + i w_i) = (-i∇ + A)² (w_r + i w_i) + q (w_r + i w_i)`:
`Re(L_{A, q} w) = -div(∇w_r - A w_i) + ⟨∇w_i + A w_r, A⟩ + q w_r`. -/
noncomputable def magSchrodOpRe (A : R3 → EuclideanSpace ℝ (Fin 3)) (q wr wi : R3 → ℝ)
    (x : R3) : ℝ :=
  -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wr y - A y j * wi y) x) +
    (∑ j : Fin 3, (dirDerivR e3 j wi x + A x j * wr x) * A x j) + q x * wr x

/-- Imaginary part of the magnetic Schrödinger differential operator
`L_{A, q} (w_r + i w_i) = (-i∇ + A)² (w_r + i w_i) + q (w_r + i w_i)`:
`Im(L_{A, q} w) = -div(∇w_i + A w_r) - ⟨∇w_r - A w_i, A⟩ + q w_i`. -/
noncomputable def magSchrodOpIm (A : R3 → EuclideanSpace ℝ (Fin 3)) (q wr wi : R3 → ℝ)
    (x : R3) : ℝ :=
  -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wi y + A y j * wr y) x) -
    (∑ j : Fin 3, (dirDerivR e3 j wr x - A x j * wi x) * A x j) + q x * wi x

private lemma nms_cont_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_magSchrodOpRe {A : R3 → EuclideanSpace ℝ (Fin 3)} {q wr wi : R3 → ℝ}
    (hA : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j)) (hq : Continuous q)
    (hwr : ContDiff ℝ 2 wr) (hwi : ContDiff ℝ 2 wi) :
    Continuous (magSchrodOpRe A q wr wi) := by
  unfold magSchrodOpRe
  have h1 : Continuous (fun x => ∑ j : Fin 3,
      dirDerivR e3 j (fun y => dirDerivR e3 j wr y - A y j * wi y) x) :=
    nms_cont_finset_sum _ fun j _ => continuous_dirDerivR e3 j
      (((ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp
        (hwr.fderiv_right (m := 1) (by norm_num))).sub ((hA j).mul
          (hwi.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))))
  have h2 : Continuous (fun x => ∑ j : Fin 3,
      (dirDerivR e3 j wi x + A x j * wr x) * A x j) :=
    nms_cont_finset_sum _ fun j _ =>
      ((continuous_dirDerivR e3 j
          (hwi.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).add
        ((hA j).continuous.mul hwr.continuous)).mul (hA j).continuous
  exact (h1.neg.add h2).add (hq.mul hwr.continuous)

private lemma continuous_magSchrodOpIm {A : R3 → EuclideanSpace ℝ (Fin 3)} {q wr wi : R3 → ℝ}
    (hA : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j)) (hq : Continuous q)
    (hwr : ContDiff ℝ 2 wr) (hwi : ContDiff ℝ 2 wi) :
    Continuous (magSchrodOpIm A q wr wi) := by
  unfold magSchrodOpIm
  have h1 : Continuous (fun x => ∑ j : Fin 3,
      dirDerivR e3 j (fun y => dirDerivR e3 j wi y + A y j * wr y) x) :=
    nms_cont_finset_sum _ fun j _ => continuous_dirDerivR e3 j
      (((ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp
        (hwi.fderiv_right (m := 1) (by norm_num))).add ((hA j).mul
          (hwr.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))))
  have h2 : Continuous (fun x => ∑ j : Fin 3,
      (dirDerivR e3 j wr x - A x j * wi x) * A x j) :=
    nms_cont_finset_sum _ fun j _ =>
      ((continuous_dirDerivR e3 j
          (hwr.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).sub
        ((hA j).continuous.mul hwi.continuous)).mul (hA j).continuous
  exact (h1.neg.sub h2).add (hq.mul hwi.continuous)

/-- Explicit coercivity constant of `magSchrodForm` on `H10CBox3 L hL`. -/
noncomputable def magCoercConst (L M_A q_min : ℝ) : ℝ :=
  (1 / 2 - max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12)) / (1 + L ^ 2 / 12)

lemma magCoercConst_pos {L M_A q_min : ℝ} (hL : 0 < L) (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) :
    0 < magCoercConst L M_A q_min := by
  unfold magCoercConst
  refine div_pos ?_ (by positivity)
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hmax : max (M_A ^ 2 - q_min) 0 < 6 / L ^ 2 := max_lt hcoerc (by positivity)
  have hmul : max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12) < (6 / L ^ 2) * (L ^ 2 / 12) :=
    mul_lt_mul_of_pos_right hmax (by positivity)
  have h6 : (6 / L ^ 2) * (L ^ 2 / 12) = 1 / 2 := by field_simp [hL2.ne']; ring
  linarith

private lemma h1ValLp_embH1_ae {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) :
    (h1ValLp L (embH1 L hL f hf) : R3 → ℝ) =ᵐ[μBox3 L] f := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp valProjCLM (embH1 L hL f hf).1,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hf)).coeFn_toLp] with x h1 h2
  change (ContinuousLinearMap.compLp valProjCLM (embH1 L hL f hf).1 : R3 → ℝ) x = f x
  rw [h1]
  have hemb : (embH1 L hL f hf).1 x = jet4 f x := h2
  rw [hemb]; simp [valProjCLM, jet4]

private lemma h1GradLp_embH1_ae {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) :
    (h1GradLp L (embH1 L hL f hf) : R3 → EuclideanSpace ℝ (Fin 3)) =ᵐ[μBox3 L]
      fun x => WithLp.toLp 2 (fun j : Fin 3 => dirDerivR e3 j f x) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp gradProjCLM (embH1 L hL f hf).1,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hf)).coeFn_toLp] with x h1 h2
  change (ContinuousLinearMap.compLp gradProjCLM (embH1 L hL f hf).1 : R3 → _) x = _
  rw [h1]
  have hemb : (embH1 L hL f hf).1 x = jet4 f x := h2
  rw [hemb]; ext j; simp [gradProjCLM, jet4, gradVec, dirDerivR, e3]

private lemma magCovReLp_embH1Mag_ae {L M_A : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {ur ui : R3 → ℝ} (hur : ContDiff ℝ 1 ur) (hui : ContDiff ℝ 1 ui) :
    (magCovReLp hMA hA_cont hA_bd (embH1Mag L hL ur ui hur hui) :
      R3 → EuclideanSpace ℝ (Fin 3)) =ᵐ[μBox3 L]
      fun x => WithLp.toLp 2 (fun j : Fin 3 => dirDerivR e3 j ui x + A x j * ur x) := by
  have hdef : magCovReLp hMA hA_cont hA_bd (embH1Mag L hL ur ui hur hui) =
      h1GradLp L (embH1 L hL ui hui) +
        mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (embH1 L hL ur hur)) := rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_add (h1GradLp L (embH1 L hL ui hui))
      (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (embH1 L hL ur hur))),
    h1GradLp_embH1_ae hL hui,
    mulVecFieldLp_coeFn hMA hA_cont hA_bd (h1ValLp L (embH1 L hL ur hur)),
    h1ValLp_embH1_ae hL hur] with x hadd hg hmul hv
  rw [hadd, Pi.add_apply, hg, hmul, hv]
  ext j; simp [mul_comm]

private lemma magCovImLp_embH1Mag_ae {L M_A : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {ur ui : R3 → ℝ} (hur : ContDiff ℝ 1 ur) (hui : ContDiff ℝ 1 ui) :
    (magCovImLp hMA hA_cont hA_bd (embH1Mag L hL ur ui hur hui) :
      R3 → EuclideanSpace ℝ (Fin 3)) =ᵐ[μBox3 L]
      fun x => WithLp.toLp 2 (fun j : Fin 3 => -(dirDerivR e3 j ur x - A x j * ui x)) := by
  have hdef : magCovImLp hMA hA_cont hA_bd (embH1Mag L hL ur ui hur hui) =
      -(h1GradLp L (embH1 L hL ur hur)) +
        mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (embH1 L hL ui hui)) := rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_add (-(h1GradLp L (embH1 L hL ur hur)))
      (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (embH1 L hL ui hui))),
    Lp.coeFn_neg (h1GradLp L (embH1 L hL ur hur)),
    h1GradLp_embH1_ae hL hur,
    mulVecFieldLp_coeFn hMA hA_cont hA_bd (h1ValLp L (embH1 L hL ui hui)),
    h1ValLp_embH1_ae hL hui] with x hadd hneg hg hmul hv
  rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hg, hmul, hv]
  ext j; simp; ring

private lemma nms_quasimode_h0_emb {L : ℝ} (hL : 0 < L) :
    (0 : H1Box3 L) = embH1 L hL (fun _ => (0 : ℝ)) contDiff_const := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L),
    (memLp_two_μBox3_of_continuous L
      (continuous_jet4 (contDiff_const (c := (0 : ℝ))))).coeFn_toLp]
    with x h1 h2
  change ((0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)) : R3 → EuclideanSpace ℝ (Fin 4)) x = _
  rw [h1]
  change (0 : EuclideanSpace ℝ (Fin 4)) =
    ((memLp_two_μBox3_of_continuous L
      (continuous_jet4 (contDiff_const (c := (0 : ℝ))))).toLp (jet4 (fun _ => (0 : ℝ)))) x
  rw [h2]; ext k; refine Fin.cases (by simp [jet4]) (fun j => ?_) k
  simp [jet4, gradVec, fderiv_const_apply]

private lemma nms_quasimode_test_real {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_cont : Continuous A) (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {wr wi : R3 → ℝ} (hwr : ContDiff ℝ 2 wr) (hwi : ContDiff ℝ 2 wi)
    (hrr_lp : MemLp (magSchrodOpRe A q wr wi) 2 (μBox3 L)) :
    let g := embH1Mag L hL wr wi (hwr.of_le (by norm_num)) (hwi.of_le (by norm_num))
    ∀ ψ ∈ H10Box3 L hL,
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g
        (WithLp.toLp 2 (ψ, (0 : H1Box3 L))) =
        ⟪hrr_lp.toLp (magSchrodOpRe A q wr wi), h1ValLp L ψ⟫ := by
  intro g
  set rr := magSchrodOpRe A q wr wi
  have h0_emb := nms_quasimode_h0_emb hL
  refine H10Box3_closed_prop hL ?_ ?_
  · have h_inl : Continuous
        (fun ψ : H1Box3 L => (WithLp.toLp 2 (ψ, (0 : H1Box3 L)) : H1CBox3 L)) :=
      (LinearMap.mkContinuous
        ({ toFun := fun ψ : H1Box3 L => (WithLp.toLp 2 (ψ, (0 : H1Box3 L)) : H1CBox3 L)
           map_add' := fun a b => by
             apply WithLp.ofLp_injective
             rw [WithLp.ofLp_add]; exact Prod.ext rfl (add_zero (0 : H1Box3 L)).symm
           map_smul' := fun c a => by
             apply WithLp.ofLp_injective
             rw [WithLp.ofLp_smul]; exact Prod.ext rfl (smul_zero c).symm } :
          H1Box3 L →ₗ[ℝ] H1CBox3 L)
        1 fun ψ => by
          change ‖(WithLp.toLp 2 (ψ, (0 : H1Box3 L)) : H1CBox3 L)‖ ≤ 1 * ‖ψ‖
          have hsq : ‖(WithLp.toLp 2 (ψ, (0 : H1Box3 L)) : H1CBox3 L)‖ ^ 2 = ‖ψ‖ ^ 2 := by
            rw [h1C_norm_sq]; simp
          nlinarith [norm_nonneg (WithLp.toLp 2 (ψ, (0 : H1Box3 L)) : H1CBox3 L),
            norm_nonneg ψ]).continuous
    have hc1 : Continuous (fun ψ : H1Box3 L =>
        magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g
          (WithLp.toLp 2 (ψ, (0 : H1Box3 L)))) :=
      (magSchrodBilinCLM hMA hMq hA_cont hA_bd hq_cont hq_bd g).continuous.comp h_inl
    exact isClosed_eq hc1 (continuous_const.inner (h1ValLp L).continuous)
  · intro ψ hψ hψ_bdry
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
    have htest_eq : (WithLp.toLp 2 (embH1 L hL ψ hψ1, (0 : H1Box3 L)) : H1CBox3 L) =
        embH1Mag L hL ψ (fun _ => 0) hψ1 contDiff_const := by
      exact WithLp.ofLp_injective 2 (Prod.ext rfl h0_emb)
    rw [htest_eq]
    have hF_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun y => dirDerivR e3 j wr y - A y j * wi y) :=
      fun j => ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp
        (hwr.fderiv_right (m := 1) (by norm_num))).sub ((hA_cd j).mul
          (hwi.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
    have hibp := box_div_ibp_C1 hL hF_cd hψ1 hψ_bdry
    have hI1 : ⟪magCovReLp hMA hA_cont hA_bd g,
        magCovReLp hMA hA_cont hA_bd (embH1Mag L hL ψ (fun _ => 0) hψ1 contDiff_const)⟫ =
        ∫ x in boxSetND e3 L,
          (∑ j : Fin 3, (dirDerivR e3 j wi x + A x j * wr x) * A x j) * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [magCovReLp_embH1Mag_ae hL hMA hA_cont hA_bd
          (hwr.of_le (by norm_num)) (hwi.of_le (by norm_num)),
        magCovReLp_embH1Mag_ae hL hMA hA_cont hA_bd hψ1 contDiff_const] with x h1 h2
      rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [dirDerivR]; ring
    have hI2 : ⟪magCovImLp hMA hA_cont hA_bd g,
        magCovImLp hMA hA_cont hA_bd (embH1Mag L hL ψ (fun _ => 0) hψ1 contDiff_const)⟫ =
        ∫ x in boxSetND e3 L,
          ∑ j : Fin 3, (dirDerivR e3 j wr x - A x j * wi x) * dirDerivR e3 j ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [magCovImLp_embH1Mag_ae hL hMA hA_cont hA_bd
          (hwr.of_le (by norm_num)) (hwi.of_le (by norm_num)),
        magCovImLp_embH1Mag_ae hL hMA hA_cont hA_bd hψ1 contDiff_const] with x h1 h2
      rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp; ring
    have hI3 : ⟪h1ValLp L g.ofLp.1,
        mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (embH1 L hL ψ hψ1))⟫ =
        ∫ x in boxSetND e3 L, q x * wr x * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1ValLp_embH1_ae hL (hwr.of_le (by norm_num)),
        mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L (embH1 L hL ψ hψ1)),
        h1ValLp_embH1_ae hL hψ1] with x h1 h2 h3
      change inner ℝ ((h1ValLp L (embH1 L hL wr (hwr.of_le (by norm_num)))) x)
        ((mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (embH1 L hL ψ hψ1))) x) = _
      rw [h1, h2, h3, real_inner_mul]; ring
    have hI4 : ⟪h1ValLp L g.ofLp.2,
        mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (embH1 L hL (fun _ => 0) contDiff_const))⟫ =
        0 := by
      rw [← h0_emb, map_zero, map_zero, inner_zero_right]
    have hRHS : ⟪hrr_lp.toLp rr, h1ValLp L (embH1 L hL ψ hψ1)⟫ =
        ∫ x in boxSetND e3 L, rr x * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hrr_lp.coeFn_toLp, h1ValLp_embH1_ae hL hψ1] with x h1 h2
      rw [h1, h2, real_inner_mul]
    have hc_div : Continuous (fun x =>
        -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wr y - A y j * wi y) x) * ψ x) :=
      ((nms_cont_finset_sum _ fun j _ => continuous_dirDerivR e3 j (hF_cd j)).neg).mul
        hψ1.continuous
    have hc_a : Continuous (fun x =>
        (∑ j : Fin 3, (dirDerivR e3 j wi x + A x j * wr x) * A x j) * ψ x) :=
      (nms_cont_finset_sum _ fun j _ =>
        ((continuous_dirDerivR e3 j
        (hwi.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).add
          ((hA_cd j).continuous.mul hwr.continuous)).mul
            (hA_cd j).continuous).mul hψ1.continuous
    have hc_q : Continuous (fun x => q x * wr x * ψ x) :=
      (hq_cont.mul hwr.continuous).mul hψ1.continuous
    have hint_div : IntegrableOn (fun x =>
        -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wr y - A y j * wi y) x) * ψ x)
        (boxSetND e3 L) volume :=
      (hc_div.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hint_a : IntegrableOn (fun x =>
        (∑ j : Fin 3, (dirDerivR e3 j wi x + A x j * wr x) * A x j) * ψ x)
        (boxSetND e3 L) volume :=
      (hc_a.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hint_q : IntegrableOn (fun x => q x * wr x * ψ x) (boxSetND e3 L) volume :=
      (hc_q.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hrr_split : ∫ x in boxSetND e3 L, rr x * ψ x =
        (∫ x in boxSetND e3 L,
          -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wr y - A y j * wi y) x) * ψ x) +
        (∫ x in boxSetND e3 L,
          (∑ j : Fin 3, (dirDerivR e3 j wi x + A x j * wr x) * A x j) * ψ x) +
        (∫ x in boxSetND e3 L, q x * wr x * ψ x) := by
      have hda : IntegrableOn (fun x =>
          -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wr y - A y j * wi y) x) * ψ x +
          (∑ j : Fin 3, (dirDerivR e3 j wi x + A x j * wr x) * A x j) * ψ x)
          (boxSetND e3 L) volume := hint_div.add hint_a
      rw [← integral_add hint_div hint_a, ← integral_add hda hint_q]
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
      dsimp only [rr, magSchrodOpRe]; ring
    unfold magSchrodForm
    change ⟪magCovReLp hMA hA_cont hA_bd g,
        magCovReLp hMA hA_cont hA_bd (embH1Mag L hL ψ (fun _ => 0) hψ1 contDiff_const)⟫ +
      ⟪magCovImLp hMA hA_cont hA_bd g,
        magCovImLp hMA hA_cont hA_bd (embH1Mag L hL ψ (fun _ => 0) hψ1 contDiff_const)⟫ +
      ⟪h1ValLp L g.ofLp.1,
        mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (embH1 L hL ψ hψ1))⟫ +
      ⟪h1ValLp L g.ofLp.2,
        mulScalarFieldLp hMq hq_cont hq_bd
          (h1ValLp L (embH1 L hL (fun _ => 0) contDiff_const))⟫ = _
    rw [hI1, hI2, hI3, hI4, add_zero, hRHS, hrr_split, hibp]
    have hneg : (∫ x in boxSetND e3 L,
        -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wr y - A y j * wi y) x) * ψ x) =
        -(∫ x in boxSetND e3 L,
          (∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wr y - A y j * wi y) x) *
            ψ x) := by
      simp_rw [neg_mul]; exact integral_neg _
    rw [hneg]; ring

private lemma nms_quasimode_test_imag {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_cont : Continuous A) (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    {wr wi : R3 → ℝ} (hwr : ContDiff ℝ 2 wr) (hwi : ContDiff ℝ 2 wi)
    (hri_lp : MemLp (magSchrodOpIm A q wr wi) 2 (μBox3 L)) :
    let g := embH1Mag L hL wr wi (hwr.of_le (by norm_num)) (hwi.of_le (by norm_num))
    ∀ ψ ∈ H10Box3 L hL,
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g
        (WithLp.toLp 2 ((0 : H1Box3 L), ψ)) =
        ⟪hri_lp.toLp (magSchrodOpIm A q wr wi), h1ValLp L ψ⟫ := by
  intro g
  set ri := magSchrodOpIm A q wr wi
  have h0_emb := nms_quasimode_h0_emb hL
  refine H10Box3_closed_prop hL ?_ ?_
  · have h_inr : Continuous
        (fun ψ : H1Box3 L => (WithLp.toLp 2 ((0 : H1Box3 L), ψ) : H1CBox3 L)) :=
      (LinearMap.mkContinuous
        ({ toFun := fun ψ : H1Box3 L => (WithLp.toLp 2 ((0 : H1Box3 L), ψ) : H1CBox3 L)
           map_add' := fun a b => by
             apply WithLp.ofLp_injective
             rw [WithLp.ofLp_add]; exact Prod.ext (add_zero (0 : H1Box3 L)).symm rfl
           map_smul' := fun c a => by
             apply WithLp.ofLp_injective
             rw [WithLp.ofLp_smul]; exact Prod.ext (smul_zero c).symm rfl } :
          H1Box3 L →ₗ[ℝ] H1CBox3 L)
        1 fun ψ => by
          change ‖(WithLp.toLp 2 ((0 : H1Box3 L), ψ) : H1CBox3 L)‖ ≤ 1 * ‖ψ‖
          have hsq : ‖(WithLp.toLp 2 ((0 : H1Box3 L), ψ) : H1CBox3 L)‖ ^ 2 = ‖ψ‖ ^ 2 := by
            rw [h1C_norm_sq]; simp
          nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : H1Box3 L), ψ) : H1CBox3 L),
            norm_nonneg ψ]).continuous
    have hc1 : Continuous (fun ψ : H1Box3 L =>
        magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g
          (WithLp.toLp 2 ((0 : H1Box3 L), ψ))) :=
      (magSchrodBilinCLM hMA hMq hA_cont hA_bd hq_cont hq_bd g).continuous.comp h_inr
    exact isClosed_eq hc1 (continuous_const.inner (h1ValLp L).continuous)
  · intro ψ hψ hψ_bdry
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
    have htest_eq : (WithLp.toLp 2 ((0 : H1Box3 L), embH1 L hL ψ hψ1) : H1CBox3 L) =
        embH1Mag L hL (fun _ => 0) ψ contDiff_const hψ1 := by
      exact WithLp.ofLp_injective 2 (Prod.ext h0_emb rfl)
    rw [htest_eq]
    have hF_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun y => dirDerivR e3 j wi y + A y j * wr y) :=
      fun j => ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp
        (hwi.fderiv_right (m := 1) (by norm_num))).add ((hA_cd j).mul
          (hwr.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
    have hibp := box_div_ibp_C1 hL hF_cd hψ1 hψ_bdry
    have hI1 : ⟪magCovReLp hMA hA_cont hA_bd g,
        magCovReLp hMA hA_cont hA_bd (embH1Mag L hL (fun _ => 0) ψ contDiff_const hψ1)⟫ =
        ∫ x in boxSetND e3 L,
          ∑ j : Fin 3, (dirDerivR e3 j wi x + A x j * wr x) * dirDerivR e3 j ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [magCovReLp_embH1Mag_ae hL hMA hA_cont hA_bd
          (hwr.of_le (by norm_num)) (hwi.of_le (by norm_num)),
        magCovReLp_embH1Mag_ae hL hMA hA_cont hA_bd contDiff_const hψ1] with x h1 h2
      rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp; ring
    have hI2 : ⟪magCovImLp hMA hA_cont hA_bd g,
        magCovImLp hMA hA_cont hA_bd (embH1Mag L hL (fun _ => 0) ψ contDiff_const hψ1)⟫ =
        ∫ x in boxSetND e3 L,
          -((∑ j : Fin 3, (dirDerivR e3 j wr x - A x j * wi x) * A x j) * ψ x) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [magCovImLp_embH1Mag_ae hL hMA hA_cont hA_bd
          (hwr.of_le (by norm_num)) (hwi.of_le (by norm_num)),
        magCovImLp_embH1Mag_ae hL hMA hA_cont hA_bd contDiff_const hψ1] with x h1 h2
      rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [dirDerivR]; ring
    have hI3 : ⟪h1ValLp L g.ofLp.1,
        mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (embH1 L hL (fun _ => 0) contDiff_const))⟫ =
        0 := by
      rw [← h0_emb, map_zero, map_zero, inner_zero_right]
    have hI4 : ⟪h1ValLp L g.ofLp.2,
        mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (embH1 L hL ψ hψ1))⟫ =
        ∫ x in boxSetND e3 L, q x * wi x * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1ValLp_embH1_ae hL (hwi.of_le (by norm_num)),
        mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L (embH1 L hL ψ hψ1)),
        h1ValLp_embH1_ae hL hψ1] with x h1 h2 h3
      change inner ℝ ((h1ValLp L (embH1 L hL wi (hwi.of_le (by norm_num)))) x)
        ((mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (embH1 L hL ψ hψ1))) x) = _
      rw [h1, h2, h3, real_inner_mul]; ring
    have hRHS : ⟪hri_lp.toLp ri, h1ValLp L (embH1 L hL ψ hψ1)⟫ =
        ∫ x in boxSetND e3 L, ri x * ψ x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hri_lp.coeFn_toLp, h1ValLp_embH1_ae hL hψ1] with x h1 h2
      rw [h1, h2, real_inner_mul]
    have hc_div : Continuous (fun x =>
        -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wi y + A y j * wr y) x) * ψ x) :=
      ((nms_cont_finset_sum _ fun j _ => continuous_dirDerivR e3 j (hF_cd j)).neg).mul
        hψ1.continuous
    have hc_a : Continuous (fun x =>
        -((∑ j : Fin 3, (dirDerivR e3 j wr x - A x j * wi x) * A x j) * ψ x)) :=
      ((nms_cont_finset_sum _ fun j _ =>
        ((continuous_dirDerivR e3 j
        (hwr.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).sub
          ((hA_cd j).continuous.mul hwi.continuous)).mul
            (hA_cd j).continuous).mul hψ1.continuous).neg
    have hc_q : Continuous (fun x => q x * wi x * ψ x) :=
      (hq_cont.mul hwi.continuous).mul hψ1.continuous
    have hint_div : IntegrableOn (fun x =>
        -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wi y + A y j * wr y) x) * ψ x)
        (boxSetND e3 L) volume :=
      (hc_div.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hint_a : IntegrableOn (fun x =>
        -((∑ j : Fin 3, (dirDerivR e3 j wr x - A x j * wi x) * A x j) * ψ x))
        (boxSetND e3 L) volume :=
      (hc_a.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hint_q : IntegrableOn (fun x => q x * wi x * ψ x) (boxSetND e3 L) volume :=
      (hc_q.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hri_split : ∫ x in boxSetND e3 L, ri x * ψ x =
        (∫ x in boxSetND e3 L,
          -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wi y + A y j * wr y) x) * ψ x) +
        (∫ x in boxSetND e3 L,
          -((∑ j : Fin 3, (dirDerivR e3 j wr x - A x j * wi x) * A x j) * ψ x)) +
        (∫ x in boxSetND e3 L, q x * wi x * ψ x) := by
      have hda : IntegrableOn (fun x =>
          -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wi y + A y j * wr y) x) * ψ x +
          -((∑ j : Fin 3, (dirDerivR e3 j wr x - A x j * wi x) * A x j) * ψ x))
          (boxSetND e3 L) volume := hint_div.add hint_a
      rw [← integral_add hint_div hint_a, ← integral_add hda hint_q]
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
      dsimp only [ri, magSchrodOpIm]; ring
    unfold magSchrodForm
    change ⟪magCovReLp hMA hA_cont hA_bd g,
        magCovReLp hMA hA_cont hA_bd (embH1Mag L hL (fun _ => 0) ψ contDiff_const hψ1)⟫ +
      ⟪magCovImLp hMA hA_cont hA_bd g,
        magCovImLp hMA hA_cont hA_bd (embH1Mag L hL (fun _ => 0) ψ contDiff_const hψ1)⟫ +
      ⟪h1ValLp L g.ofLp.1,
        mulScalarFieldLp hMq hq_cont hq_bd
          (h1ValLp L (embH1 L hL (fun _ => 0) contDiff_const))⟫ +
      ⟪h1ValLp L g.ofLp.2,
        mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (embH1 L hL ψ hψ1))⟫ = _
    rw [hI1, hI2, hI3, hI4, add_zero, hRHS, hri_split, hibp]
    have hneg : (∫ x in boxSetND e3 L,
        -(∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wi y + A y j * wr y) x) * ψ x) =
        -(∫ x in boxSetND e3 L,
          (∑ j : Fin 3, dirDerivR e3 j (fun y => dirDerivR e3 j wi y + A y j * wr y) x) *
            ψ x) := by
      simp_rw [neg_mul]; exact integral_neg _
    rw [hneg]

/-- **Weak `H¹(Q_L; ℂ)` Magnetic Schrödinger Quasimode Error Bound:**
For ANY `C¹` magnetic potential `A`, continuous `q` satisfying the unified coercivity condition
`M_A² - q_min < 6 / L²`, and ANY `C²` complex trial function `w = w_r + i w_i`, letting
`g := embH1Mag L hL w_r w_i` and `u := weakMagSchrodLift ... g` be its unique weak `H¹(Q_L; ℂ)`
magnetic Schrödinger Dirichlet lift, the `H¹(Q_L; ℂ)` error `‖g - u‖` is bounded explicitly by the
`L²(Q_L)` norm of the classical magnetic Schrödinger PDE residual `(magSchrodOpRe, magSchrodOpIm)`:
`‖g - u‖ ≤ (1 / magCoercConst L M_A q_min) * √(∫_{Q_L} ((L_{A,q} w)_r² + (L_{A,q} w)_i²) dx)`! -/
private lemma nms_cs_pair {a1 a2 b1 b2 R E : ℝ}
    (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hA : a1 ^ 2 + a2 ^ 2 = R) (hB : b1 ^ 2 + b2 ^ 2 = E ^ 2) :
    a1 * b1 + a2 * b2 ≤ Real.sqrt R * E := by
  have h1 : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  rw [hA, hB] at h1
  have h2 : (a1 * b1 + a2 * b2) ^ 2 ≤ (Real.sqrt R * E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hR]; exact h1
  nlinarith [mul_nonneg (Real.sqrt_nonneg R) hE]

theorem weakMagSchrod_quasimode_H1_error {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_cont : Continuous A) (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x) (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2)
    {wr wi : R3 → ℝ} (hwr : ContDiff ℝ 2 wr) (hwi : ContDiff ℝ 2 wi) :
    let g := embH1Mag L hL wr wi (hwr.of_le (by norm_num)) (hwi.of_le (by norm_num))
    let u := weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g
    let rr := magSchrodOpRe A q wr wi
    let ri := magSchrodOpIm A q wr wi
    ‖g - u‖ ≤ (1 / magCoercConst L M_A q_min) *
      Real.sqrt (∫ x in boxSetND e3 L, (rr x) ^ 2 + (ri x) ^ 2) := by
  intro g u rr ri
  have hα_pos : 0 < magCoercConst L M_A q_min := magCoercConst_pos hL hcoerc
  have hu_spec := (exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    hq_min hcoerc g).choose_spec.1
  have hu_eq : u = (exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    hq_min hcoerc g).choose := rfl
  rw [← hu_eq] at hu_spec
  obtain ⟨⟨hdiff_r, hdiff_i⟩, hu_orth⟩ := hu_spec
  have hgu_r : g.ofLp.1 - u.ofLp.1 ∈ H10Box3 L hL := by
    have h1 : g.ofLp.1 - u.ofLp.1 = -(u.ofLp.1 - g.ofLp.1) := (neg_sub _ _).symm
    rw [h1]; exact Submodule.neg_mem _ hdiff_r
  have hgu_i : g.ofLp.2 - u.ofLp.2 ∈ H10Box3 L hL := by
    have h1 : g.ofLp.2 - u.ofLp.2 = -(u.ofLp.2 - g.ofLp.2) := (neg_sub _ _).symm
    rw [h1]; exact Submodule.neg_mem _ hdiff_i
  let e : H10CBox3 L hL :=
    WithLp.toLp 2 (⟨g.ofLp.1 - u.ofLp.1, hgu_r⟩, ⟨g.ofLp.2 - u.ofLp.2, hgu_i⟩)
  have he_coe : h10CToH1C L hL e = g - u := by
    apply WithLp.ofLp_injective; exact Prod.ext rfl rfl
  have he_norm : ‖e‖ = ‖g - u‖ := by
    rw [← he_coe]
    rfl
  have hrr_c : Continuous rr := continuous_magSchrodOpRe hA_cd hq_cont hwr hwi
  have hri_c : Continuous ri := continuous_magSchrodOpIm hA_cd hq_cont hwr hwi
  have hrr_lp : MemLp rr 2 (μBox3 L) := memLp_two_μBox3_of_continuous L hrr_c
  have hri_lp : MemLp ri 2 (μBox3 L) := memLp_two_μBox3_of_continuous L hri_c
  have hpart_r := nms_quasimode_test_real hL hMA hMq hA_cd hA_cont hA_bd hq_cont hq_bd
    hwr hwi hrr_lp
  have hpart_i := nms_quasimode_test_imag hL hMA hMq hA_cd hA_cont hA_bd hq_cont hq_bd
    hwr hwi hri_lp
  -- Step 2: Combine `hpart_r`, `hpart_i`, coercivity, and Cauchy-Schwarz:
  have he_split : h10CToH1C L hL e =
      WithLp.toLp 2 ((e.ofLp.1 : H1Box3 L), (0 : H1Box3 L)) +
      WithLp.toLp 2 ((0 : H1Box3 L), (e.ofLp.2 : H1Box3 L)) := by
    have h1 : ∀ (a b : H1Box3 L), (WithLp.toLp 2 (a, b) : H1CBox3 L) =
        WithLp.toLp 2 (a, (0 : H1Box3 L)) + WithLp.toLp 2 ((0 : H1Box3 L), b) := fun a b => by
      apply WithLp.ofLp_injective
      rw [WithLp.ofLp_add]
      exact Prod.ext (add_zero a).symm (zero_add b).symm
    exact h1 (e.ofLp.1 : H1Box3 L) (e.ofLp.2 : H1Box3 L)
  have hBe_eq : magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd
      (h10CToH1C L hL e) (h10CToH1C L hL e) =
      ⟪hrr_lp.toLp rr, h1ValLp L (e.ofLp.1 : H1Box3 L)⟫ +
      ⟪hri_lp.toLp ri, h1ValLp L (e.ofLp.2 : H1Box3 L)⟫ := by
    have hfirst : magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd
        (h10CToH1C L hL e) (h10CToH1C L hL e) =
        magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (g - u) (h10CToH1C L hL e) :=
      congrArg (fun x => magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd x (h10CToH1C L hL e))
        he_coe
    have hlin_l := (magSchrodBilinCLM hMA hMq hA_cont hA_bd hq_cont hq_bd).map_sub g u
    have hsub : magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (g - u) (h10CToH1C L hL e) =
        magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g (h10CToH1C L hL e) -
        magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u (h10CToH1C L hL e) :=
      congrArg (fun f => f (h10CToH1C L hL e)) hlin_l
    rw [hfirst, hsub, hu_orth e, sub_zero, he_split]
    have hlin_r : magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g
        (WithLp.toLp 2 ((e.ofLp.1 : H1Box3 L), (0 : H1Box3 L)) +
         WithLp.toLp 2 ((0 : H1Box3 L), (e.ofLp.2 : H1Box3 L))) =
        magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g
          (WithLp.toLp 2 ((e.ofLp.1 : H1Box3 L), (0 : H1Box3 L))) +
        magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g
          (WithLp.toLp 2 ((0 : H1Box3 L), (e.ofLp.2 : H1Box3 L))) :=
      (magSchrodBilinCLM hMA hMq hA_cont hA_bd hq_cont hq_bd g).map_add
        (WithLp.toLp 2 ((e.ofLp.1 : H1Box3 L), (0 : H1Box3 L)))
        (WithLp.toLp 2 ((0 : H1Box3 L), (e.ofLp.2 : H1Box3 L)))
    rw [hlin_r, hpart_r _ e.ofLp.1.2, hpart_i _ e.ofLp.2.2]
  have hcoerc_e := magSchrodForm_coercive hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc e
  change magCoercConst L M_A q_min * ‖e‖ ^ 2 ≤ _ at hcoerc_e
  rw [hBe_eq] at hcoerc_e
  have hcs1 : ⟪hrr_lp.toLp rr, h1ValLp L (e.ofLp.1 : H1Box3 L)⟫ ≤
      ‖hrr_lp.toLp rr‖ * ‖(e.ofLp.1 : H1Box3 L)‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (h1ValLp_norm_le L (e.ofLp.1 : H1Box3 L)) (norm_nonneg _))
  have hcs2 : ⟪hri_lp.toLp ri, h1ValLp L (e.ofLp.2 : H1Box3 L)⟫ ≤
      ‖hri_lp.toLp ri‖ * ‖(e.ofLp.2 : H1Box3 L)‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (h1ValLp_norm_le L (e.ofLp.2 : H1Box3 L)) (norm_nonneg _))
  have hnorm_res : ‖hrr_lp.toLp rr‖ ^ 2 + ‖hri_lp.toLp ri‖ ^ 2 =
      ∫ x in boxSetND e3 L, (rr x) ^ 2 + (ri x) ^ 2 := by
    have hr1 : ‖hrr_lp.toLp rr‖ ^ 2 = ∫ x in boxSetND e3 L, (rr x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hrr_lp.coeFn_toLp] with x hx
      rw [hx, real_inner_mul, sq]
    have hr2 : ‖hri_lp.toLp ri‖ ^ 2 = ∫ x in boxSetND e3 L, (ri x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hri_lp.coeFn_toLp] with x hx
      rw [hx, real_inner_mul, sq]
    have hir : IntegrableOn (fun x => (rr x) ^ 2) (boxSetND e3 L) volume :=
      ((hrr_c.pow 2).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hii : IntegrableOn (fun x => (ri x) ^ 2) (boxSetND e3 L) volume :=
      ((hri_c.pow 2).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    rw [hr1, hr2, ← integral_add hir hii]
  have he_sq : ‖(e.ofLp.1 : H1Box3 L)‖ ^ 2 + ‖(e.ofLp.2 : H1Box3 L)‖ ^ 2 = ‖e‖ ^ 2 :=
    (h10C_norm_sq L hL e).symm
  have hcs_tot : ‖hrr_lp.toLp rr‖ * ‖(e.ofLp.1 : H1Box3 L)‖ +
      ‖hri_lp.toLp ri‖ * ‖(e.ofLp.2 : H1Box3 L)‖ ≤
      Real.sqrt (∫ x in boxSetND e3 L, (rr x) ^ 2 + (ri x) ^ 2) * ‖e‖ :=
    nms_cs_pair
      (setIntegral_nonneg (measurableSet_boxSetND e3 L) fun x _ => by positivity)
      (norm_nonneg e) hnorm_res he_sq
  have hmain : magCoercConst L M_A q_min * ‖e‖ ^ 2 ≤
      Real.sqrt (∫ x in boxSetND e3 L, (rr x) ^ 2 + (ri x) ^ 2) * ‖e‖ :=
    hcoerc_e.trans ((add_le_add hcs1 hcs2).trans hcs_tot)
  rw [← he_norm]
  by_cases he0 : ‖e‖ = 0
  · rw [he0]; positivity
  · have he_pos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
    have hcancel : magCoercConst L M_A q_min * ‖e‖ ≤
        Real.sqrt (∫ x in boxSetND e3 L, (rr x) ^ 2 + (ri x) ^ 2) :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hmain) he_pos
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hα_pos]
    exact hcancel

-- Note: in the assembled full file, `exists_zeroBdry_gauge_of_curl_eq`,
-- `weakMagSchrodDtN_eq_of_curl_eq`, `magSchrodOpRe`, `magSchrodOpIm`, `magCoercConst`,
-- `weakMagSchrod_quasimode_H1_error`, `h1ValLp_embH1_ae` are already in scope above.

/-- Operator-norm bound predicate on the nonlinear realizable weak `H¹(Q_L; ℂ)` magnetic
Schrödinger Dirichlet-to-Neumann difference `Λ_{A₁, q₁} - Λ_{A₂, q₂}`. -/
def HasWeakH1MagDtNBound {L M_A1 M_A2 M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (δ : ℝ) : Prop :=
  ∀ g h : H1CBox3 L,
    |weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h -
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h| ≤
      δ * ‖g‖ * ‖h‖

/-- Complexification of `HasWeakH1MagDtNBound` via `‖z‖ ≤ |z.re| + |z.im|` and
`‖mulI_H1C L h‖ = ‖h‖`. -/
lemma norm_cplxWeakMagSchrodDtN_sub_le {L M_A1 M_A2 M_q q_min δ : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ) (g h : H1CBox3 L) :
    ‖cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h -
      cplxWeakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h‖ ≤
      2 * δ * ‖g‖ * ‖h‖ := by
  set z : ℂ := cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h -
    cplxWeakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h
  have h1 : |z.re| ≤ δ * ‖g‖ * ‖h‖ := hdtn g h
  have h2 : |z.im| ≤ δ * ‖g‖ * ‖h‖ := by
    have := hdtn g (mulI_H1C L h)
    rwa [norm_mulI_H1C] at this
  have htri : ‖z‖ ≤ |z.re| + |z.im| := by
    have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]
    nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]
  linarith

/-- Invariance of `magSchrodForm` under the isometric complex structure `mulI_H1C L`. -/
private lemma mulI_H1C_fst (L : ℝ) (w : H1CBox3 L) : (mulI_H1C L w).ofLp.1 = -w.ofLp.2 := rfl
private lemma mulI_H1C_snd (L : ℝ) (w : H1CBox3 L) : (mulI_H1C L w).ofLp.2 = w.ofLp.1 := rfl

private lemma magCovReLp_mulI {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A) (w : H1CBox3 L) :
    magCovReLp hMA hA_cont hA_bd (mulI_H1C L w) = -magCovImLp hMA hA_cont hA_bd w := by
  unfold magCovReLp magCovImLp
  have h1 : h1CSnd L (mulI_H1C L w) = w.ofLp.1 := rfl
  have h2 : h1CFst L (mulI_H1C L w) = -w.ofLp.2 := rfl
  have h3 : h1CFst L w = w.ofLp.1 := rfl
  have h4 : h1CSnd L w = w.ofLp.2 := rfl
  change h1GradLp L (h1CSnd L (mulI_H1C L w)) +
      mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h1CFst L (mulI_H1C L w))) =
    -(-h1GradLp L (h1CFst L w) +
      mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h1CSnd L w)))
  rw [h1, h2, h3, h4, map_neg, map_neg, neg_add, neg_neg]

private lemma magCovImLp_mulI {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A) (w : H1CBox3 L) :
    magCovImLp hMA hA_cont hA_bd (mulI_H1C L w) = magCovReLp hMA hA_cont hA_bd w := by
  unfold magCovReLp magCovImLp
  have h1 : h1CFst L (mulI_H1C L w) = -w.ofLp.2 := rfl
  have h2 : h1CSnd L (mulI_H1C L w) = w.ofLp.1 := rfl
  have h3 : h1CSnd L w = w.ofLp.2 := rfl
  have h4 : h1CFst L w = w.ofLp.1 := rfl
  change -h1GradLp L (h1CFst L (mulI_H1C L w)) +
      mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h1CSnd L (mulI_H1C L w))) =
    h1GradLp L (h1CSnd L w) +
      mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h1CFst L w))
  rw [h1, h2, h3, h4, map_neg, neg_neg]

lemma magSchrodForm_mulI {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : H1CBox3 L) :
    magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (mulI_H1C L u) (mulI_H1C L v) =
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v := by
  have h1 : ⟪magCovReLp hMA hA_cont hA_bd (mulI_H1C L u),
      magCovReLp hMA hA_cont hA_bd (mulI_H1C L v)⟫ =
      ⟪magCovImLp hMA hA_cont hA_bd u, magCovImLp hMA hA_cont hA_bd v⟫ := by
    rw [magCovReLp_mulI hMA hA_cont hA_bd u, magCovReLp_mulI hMA hA_cont hA_bd v,
      inner_neg_left, inner_neg_right, neg_neg]
  have h2 : ⟪magCovImLp hMA hA_cont hA_bd (mulI_H1C L u),
      magCovImLp hMA hA_cont hA_bd (mulI_H1C L v)⟫ =
      ⟪magCovReLp hMA hA_cont hA_bd u, magCovReLp hMA hA_cont hA_bd v⟫ := by
    rw [magCovImLp_mulI hMA hA_cont hA_bd u, magCovImLp_mulI hMA hA_cont hA_bd v]
  have h3 : ⟪h1ValLp L (mulI_H1C L u).ofLp.1,
      mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (mulI_H1C L v).ofLp.1)⟫ =
      ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫ := by
    rw [mulI_H1C_fst, mulI_H1C_fst, map_neg, map_neg, map_neg,
      inner_neg_left, inner_neg_right, neg_neg]
  have h4 : ⟪h1ValLp L (mulI_H1C L u).ofLp.2,
      mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (mulI_H1C L v).ofLp.2)⟫ =
      ⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ := by
    rw [mulI_H1C_snd, mulI_H1C_snd]
  unfold magSchrodForm
  linarith [h1, h2, h3, h4]

/-- `ℂ`-linearity of the weak `H¹(Q_L; ℂ)` magnetic Schrödinger Dirichlet lift:
`weakMagSchrodLift (i g) = i (weakMagSchrodLift g)`. -/
lemma weakMagSchrodLift_mulI {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (g : H1CBox3 L) :
    weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc (mulI_H1C L g) =
      mulI_H1C L (weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g) := by
  set u := weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g
  have hspec := (exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    hq_min hcoerc g).choose_spec.1
  have hu_eq : u = (exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    hq_min hcoerc g).choose := rfl
  rw [← hu_eq] at hspec
  have huniq := (exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    hq_min hcoerc (mulI_H1C L g)).choose_spec.2
  symm
  refine huniq (mulI_H1C L u) ⟨⟨?_, ?_⟩, ?_⟩
  · change -u.ofLp.2 - (-g.ofLp.2) ∈ H10Box3 L hL
    have h1 : -u.ofLp.2 - (-g.ofLp.2) = -(u.ofLp.2 - g.ofLp.2) := by
      rw [neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]
    rw [h1]; exact Submodule.neg_mem _ hspec.1.2
  · exact hspec.1.1
  · intro φ
    let ψ : H10CBox3 L hL := WithLp.toLp 2 (φ.ofLp.2, -φ.ofLp.1)
    have hφ_eq : h10CToH1C L hL φ = mulI_H1C L (h10CToH1C L hL ψ) := by
      apply WithLp.ofLp_injective
      exact Prod.ext (by change (φ.ofLp.1 : H1Box3 L) = -(ψ.ofLp.2 : H1Box3 L); simp [ψ])
        (by change (φ.ofLp.2 : H1Box3 L) = (ψ.ofLp.1 : H1Box3 L); simp [ψ])
    rw [hφ_eq, magSchrodForm_mulI]
    exact hspec.2 ψ

lemma embH1Mag_mulI {L : ℝ} (hL : 0 < L) {ur ui : R3 → ℝ}
    (hur : ContDiff ℝ 1 ur) (hui : ContDiff ℝ 1 ui) :
    mulI_H1C L (embH1Mag L hL ur ui hur hui) =
      embH1Mag L hL (fun x => -ui x) ur hui.neg hur := by
  apply WithLp.ofLp_injective
  ext1
  · change -embH1 L hL ui hui = embH1 L hL (fun x => -ui x) hui.neg
    apply Subtype.ext; apply Lp.ext
    filter_upwards [Lp.coeFn_neg (embH1 L hL ui hui).1,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hui)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hui.neg)).coeFn_toLp] with x hneg h1 h2
    change ((-(embH1 L hL ui hui).1 : Lp _ 2 (μBox3 L)) : R3 → _) x = _
    rw [hneg, Pi.neg_apply]
    change -((memLp_two_μBox3_of_continuous L (continuous_jet4 hui)).toLp (jet4 ui) x) =
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hui.neg)).toLp (jet4 (fun x => -ui x)) x
    rw [h1, h2]
    ext k; refine Fin.cases (by simp [jet4]) (fun j => ?_) k
    simp only [jet4, gradVec, PiLp.neg_apply, WithLp.ofLp_toLp, Fin.cases_succ]
    have hfd := (hui.differentiable (by norm_num) x).hasFDerivAt.neg.fderiv
    have hfun : (fun x => -ui x) = -ui := rfl
    rw [hfun, hfd]; simp
  · rfl

private lemma nms_sameA_diff_form {L M_A1 M_q : ℝ}
    (hMA1 : 0 ≤ M_A1) (hMq : 0 ≤ M_q)
    {A₁ : R3 → EuclideanSpace ℝ (Fin 3)} (hA₁_c : Continuous A₁)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (a b : H1CBox3 L) :
    magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a b -
      magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b a b =
    ∫ x in boxSetND e3 L, (q₁ x - q₂ x) *
      ((h1ValLp L a.ofLp.1 : R3 → ℝ) x * (h1ValLp L b.ofLp.1 : R3 → ℝ) x +
       (h1ValLp L a.ofLp.2 : R3 → ℝ) x * (h1ValLp L b.ofLp.2 : R3 → ℝ) x) := by
  unfold magSchrodForm
  have hcancel : ∀ (x y z₁ z₂ w₁ w₂ : ℝ),
      (x + y + z₁ + z₂) - (x + y + w₁ + w₂) = (z₁ - w₁) + (z₂ - w₂) := fun _ _ _ _ _ _ => by ring
  rw [hcancel]
  have hpair : ∀ (p r : H1Box3 L),
      ⟪h1ValLp L p, mulScalarFieldLp hMq hq₁_c hq₁_b (h1ValLp L r)⟫ -
        ⟪h1ValLp L p, mulScalarFieldLp hMq hq₂_c hq₂_b (h1ValLp L r)⟫ =
      ∫ x in boxSetND e3 L,
        (q₁ x - q₂ x) * ((h1ValLp L p : R3 → ℝ) x * (h1ValLp L r : R3 → ℝ) x) :=
    fun p r => by
    rw [← inner_sub_right, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mulScalarFieldLp hMq hq₁_c hq₁_b (h1ValLp L r))
        (mulScalarFieldLp hMq hq₂_c hq₂_b (h1ValLp L r)),
      mulScalarFieldLp_coeFn hMq hq₁_c hq₁_b (h1ValLp L r),
      mulScalarFieldLp_coeFn hMq hq₂_c hq₂_b (h1ValLp L r)] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, real_inner_mul]; ring
  rw [hpair a.ofLp.1 b.ofLp.1, hpair a.ofLp.2 b.ofLp.2]
  have hint : ∀ (p r : H1Box3 L),
      Integrable (fun x => (q₁ x - q₂ x) *
        ((h1ValLp L p : R3 → ℝ) x * (h1ValLp L r : R3 → ℝ) x)) (μBox3 L) := fun p r => by
    have h1 : Integrable (fun x => inner ℝ ((h1ValLp L p : R3 → ℝ) x)
        ((mulScalarFieldLp hMq hq₁_c hq₁_b (h1ValLp L r) -
          mulScalarFieldLp hMq hq₂_c hq₂_b (h1ValLp L r) : Lp ℝ 2 (μBox3 L)) x)) (μBox3 L) :=
      MeasureTheory.L2.integrable_inner _ _
    refine h1.congr ?_
    filter_upwards [Lp.coeFn_sub (mulScalarFieldLp hMq hq₁_c hq₁_b (h1ValLp L r))
        (mulScalarFieldLp hMq hq₂_c hq₂_b (h1ValLp L r)),
      mulScalarFieldLp_coeFn hMq hq₁_c hq₁_b (h1ValLp L r),
      mulScalarFieldLp_coeFn hMq hq₂_c hq₂_b (h1ValLp L r)] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, real_inner_mul]; ring
  rw [← integral_add (hint a.ofLp.1 b.ofLp.1) (hint a.ofLp.2 b.ofLp.2)]
  refine integral_congr_ae (Eventually.of_forall fun x => by ring)

private lemma nms_sameA_diff_cplx {L M_A1 M_q : ℝ}
    (hMA1 : 0 ≤ M_A1) (hMq : 0 ≤ M_q)
    {A₁ : R3 → EuclideanSpace ℝ (Fin 3)} (hA₁_c : Continuous A₁)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (a b : H1CBox3 L) :
    (⟨magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a b -
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b a b,
      magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a (mulI_H1C L b) -
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b a (mulI_H1C L b)⟩ : ℂ) =
    ∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) *
      (⟨(h1ValLp L a.ofLp.1 : R3 → ℝ) x, (h1ValLp L a.ofLp.2 : R3 → ℝ) x⟩ : ℂ) *
      conj (⟨(h1ValLp L b.ofLp.1 : R3 → ℝ) x, (h1ValLp L b.ofLp.2 : R3 → ℝ) x⟩ : ℂ) := by
  have hdiff_form := nms_sameA_diff_form hMA1 hMq hA₁_c hA₁_b hq₁_c hq₂_c hq₁_b hq₂_b
  have hint_prod : ∀ (p r : H1Box3 L),
      Integrable (fun x => (q₁ x - q₂ x) *
        ((h1ValLp L p : R3 → ℝ) x * (h1ValLp L r : R3 → ℝ) x)) (μBox3 L) := fun p r => by
    have h1 : Integrable (fun x => inner ℝ ((h1ValLp L p : R3 → ℝ) x)
        ((mulScalarFieldLp hMq hq₁_c hq₁_b (h1ValLp L r) -
          mulScalarFieldLp hMq hq₂_c hq₂_b (h1ValLp L r) : Lp ℝ 2 (μBox3 L)) x)) (μBox3 L) :=
      MeasureTheory.L2.integrable_inner _ _
    refine h1.congr ?_
    filter_upwards [Lp.coeFn_sub (mulScalarFieldLp hMq hq₁_c hq₁_b (h1ValLp L r))
        (mulScalarFieldLp hMq hq₂_c hq₂_b (h1ValLp L r)),
      mulScalarFieldLp_coeFn hMq hq₁_c hq₁_b (h1ValLp L r),
      mulScalarFieldLp_coeFn hMq hq₂_c hq₂_b (h1ValLp L r)] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, real_inner_mul]; ring
  have hint_re : Integrable (fun x => (q₁ x - q₂ x) *
      ((h1ValLp L a.ofLp.1 : R3 → ℝ) x * (h1ValLp L b.ofLp.1 : R3 → ℝ) x +
       (h1ValLp L a.ofLp.2 : R3 → ℝ) x * (h1ValLp L b.ofLp.2 : R3 → ℝ) x)) (μBox3 L) := by
    refine ((hint_prod a.ofLp.1 b.ofLp.1).add (hint_prod a.ofLp.2 b.ofLp.2)).congr ?_
    exact Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring
  have hint_im : Integrable (fun x => (q₁ x - q₂ x) *
      ((h1ValLp L a.ofLp.2 : R3 → ℝ) x * (h1ValLp L b.ofLp.1 : R3 → ℝ) x -
       (h1ValLp L a.ofLp.1 : R3 → ℝ) x * (h1ValLp L b.ofLp.2 : R3 → ℝ) x)) (μBox3 L) := by
    refine ((hint_prod a.ofLp.2 b.ofLp.1).sub (hint_prod a.ofLp.1 b.ofLp.2)).congr ?_
    exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
  have hint_c : Integrable (fun x => ((q₁ x - q₂ x : ℝ) : ℂ) *
      (⟨(h1ValLp L a.ofLp.1 : R3 → ℝ) x, (h1ValLp L a.ofLp.2 : R3 → ℝ) x⟩ : ℂ) *
      conj (⟨(h1ValLp L b.ofLp.1 : R3 → ℝ) x, (h1ValLp L b.ofLp.2 : R3 → ℝ) x⟩ : ℂ))
      (μBox3 L) := by
    have hsplit : (fun x => ((q₁ x - q₂ x : ℝ) : ℂ) *
        (⟨(h1ValLp L a.ofLp.1 : R3 → ℝ) x, (h1ValLp L a.ofLp.2 : R3 → ℝ) x⟩ : ℂ) *
        conj (⟨(h1ValLp L b.ofLp.1 : R3 → ℝ) x, (h1ValLp L b.ofLp.2 : R3 → ℝ) x⟩ : ℂ)) =
        fun x => Complex.ofRealCLM ((q₁ x - q₂ x) *
            ((h1ValLp L a.ofLp.1 : R3 → ℝ) x * (h1ValLp L b.ofLp.1 : R3 → ℝ) x +
             (h1ValLp L a.ofLp.2 : R3 → ℝ) x * (h1ValLp L b.ofLp.2 : R3 → ℝ) x)) +
          Complex.I * Complex.ofRealCLM ((q₁ x - q₂ x) *
            ((h1ValLp L a.ofLp.2 : R3 → ℝ) x * (h1ValLp L b.ofLp.1 : R3 → ℝ) x -
             (h1ValLp L a.ofLp.1 : R3 → ℝ) x * (h1ValLp L b.ofLp.2 : R3 → ℝ) x)) := by
      funext x; apply Complex.ext <;> simp [Complex.ofRealCLM_apply] <;> ring
    rw [hsplit]
    exact (Complex.ofRealCLM.integrable_comp hint_re).add
      ((Complex.ofRealCLM.integrable_comp hint_im).const_mul Complex.I)
  apply Complex.ext
  · rw [hdiff_form a b]
    change _ = Complex.reCLM (∫ x in boxSetND e3 L, _)
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Complex.reCLM_apply]; ring
  · rw [hdiff_form a (mulI_H1C L b)]
    change _ = Complex.imCLM (∫ x in boxSetND e3 L, _)
    rw [← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_c]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (h1ValLp L b.ofLp.2)] with x hneg
    have hneg' : (h1ValLp L (mulI_H1C L b).ofLp.1 : R3 → ℝ) x =
        -(h1ValLp L b.ofLp.2 : R3 → ℝ) x := by
      change (h1ValLp L (-b.ofLp.2) : R3 → ℝ) x = _
      rw [map_neg]; exact hneg
    have hpos' : (h1ValLp L (mulI_H1C L b).ofLp.2 : R3 → ℝ) x =
        (h1ValLp L b.ofLp.1 : R3 → ℝ) x :=
      congrArg (fun v => (h1ValLp L v : R3 → ℝ) x) (mulI_H1C_snd L b)
    rw [hneg', hpos']
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring

private lemma nms_sameA_diff_bound {L M_A1 M_q : ℝ}
    (hMA1 : 0 ≤ M_A1) (hMq : 0 ≤ M_q)
    {A₁ : R3 → EuclideanSpace ℝ (Fin 3)} (hA₁_c : Continuous A₁)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (a b : H1CBox3 L) :
    ‖(⟨magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a b -
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b a b,
       magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a (mulI_H1C L b) -
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b a (mulI_H1C L b)⟩ : ℂ)‖ ≤
      2 * M_q * ‖a‖ * ‖b‖ := by
  have hval_le : ∀ (v : H1Box3 L), ‖h1ValLp L v‖ ≤ ‖v‖ := fun v => by
    have hsq : ‖h1ValLp L v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have := h1_norm_sq_eq L v; unfold h1ValNormSq h1GradNormSq at this
      linarith [sq_nonneg ‖h1GradLp L v‖]
    nlinarith [norm_nonneg (h1ValLp L v), norm_nonneg v]
  have hdiff_cplx := nms_sameA_diff_cplx hMA1 hMq hA₁_c hA₁_b hq₁_c hq₂_c hq₁_b hq₂_b
  rw [hdiff_cplx a b]
  let fA : R3 → ℝ := fun x =>
    Real.sqrt (((h1ValLp L a.ofLp.1 : R3 → ℝ) x) ^ 2 + ((h1ValLp L a.ofLp.2 : R3 → ℝ) x) ^ 2)
  let fB : R3 → ℝ := fun x =>
    Real.sqrt (((h1ValLp L b.ofLp.1 : R3 → ℝ) x) ^ 2 + ((h1ValLp L b.ofLp.2 : R3 → ℝ) x) ^ 2)
  have hfA_sq : ∀ x, fA x ^ 2 =
      ((h1ValLp L a.ofLp.1 : R3 → ℝ) x) ^ 2 + ((h1ValLp L a.ofLp.2 : R3 → ℝ) x) ^ 2 :=
    fun x => Real.sq_sqrt (by positivity)
  have hfB_sq : ∀ x, fB x ^ 2 =
      ((h1ValLp L b.ofLp.1 : R3 → ℝ) x) ^ 2 + ((h1ValLp L b.ofLp.2 : R3 → ℝ) x) ^ 2 :=
    fun x => Real.sq_sqrt (by positivity)
  have hfA_int2 : Integrable (fun x => fA x ^ 2) (μBox3 L) := by
    simp_rw [hfA_sq]
    exact (Lp.memLp (h1ValLp L a.ofLp.1)).integrable_sq.add
      (Lp.memLp (h1ValLp L a.ofLp.2)).integrable_sq
  have hfB_int2 : Integrable (fun x => fB x ^ 2) (μBox3 L) := by
    simp_rw [hfB_sq]
    exact (Lp.memLp (h1ValLp L b.ofLp.1)).integrable_sq.add
      (Lp.memLp (h1ValLp L b.ofLp.2)).integrable_sq
  have hfA_int : Integrable (fun x => 2 * M_q * (fA x * fB x)) (μBox3 L) := by
    have hmeas : AEStronglyMeasurable (fun x => 2 * M_q * (fA x * fB x)) (μBox3 L) := by
      have hmA : AEStronglyMeasurable fA (μBox3 L) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          (((Lp.aestronglyMeasurable _).pow 2).add ((Lp.aestronglyMeasurable _).pow 2))
      have hmB : AEStronglyMeasurable fB (μBox3 L) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          (((Lp.aestronglyMeasurable _).pow 2).add ((Lp.aestronglyMeasurable _).pow 2))
      exact (hmA.mul hmB).const_mul (2 * M_q)
    refine Integrable.mono' ((hfA_int2.add hfB_int2).const_mul M_q) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
    have h2ab : ∀ u v m : ℝ, 0 ≤ m → 2 * m * (u * v) ≤ m * (u ^ 2 + v ^ 2) :=
      fun u v m hm => by nlinarith [sq_nonneg (u - v)]
    exact h2ab (fA x) (fB x) M_q hMq
  have hnorm_le : ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) *
      (⟨(h1ValLp L a.ofLp.1 : R3 → ℝ) x, (h1ValLp L a.ofLp.2 : R3 → ℝ) x⟩ : ℂ) *
      conj (⟨(h1ValLp L b.ofLp.1 : R3 → ℝ) x, (h1ValLp L b.ofLp.2 : R3 → ℝ) x⟩ : ℂ)‖ ≤
      ∫ x in boxSetND e3 L, 2 * M_q * (fA x * fB x) := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hfA_int ?_)
    · refine Integrable.mono' hfA_int ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun x => ((q₁ x - q₂ x : ℝ) : ℂ)) (μBox3 L) :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            ((hq₁_c.sub hq₂_c).aestronglyMeasurable)
        have hmA : AEStronglyMeasurable (fun x =>
            (⟨(h1ValLp L a.ofLp.1 : R3 → ℝ) x, (h1ValLp L a.ofLp.2 : R3 → ℝ) x⟩ : ℂ))
            (μBox3 L) := by
          have h1 := Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (h1ValLp L a.ofLp.1))
          have h2 := (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (h1ValLp L a.ofLp.2))).const_mul Complex.I
          refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
          apply Complex.ext <;> simp [Complex.ofRealCLM_apply]
        have hmB : AEStronglyMeasurable (fun x =>
            conj (⟨(h1ValLp L b.ofLp.1 : R3 → ℝ) x, (h1ValLp L b.ofLp.2 : R3 → ℝ) x⟩ : ℂ))
            (μBox3 L) := by
          have h1 := Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (h1ValLp L b.ofLp.1))
          have h2 := (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (h1ValLp L b.ofLp.2))).const_mul Complex.I
          refine (h1.sub h2).congr (Eventually.of_forall fun x => ?_)
          apply Complex.ext <;> simp [Complex.ofRealCLM_apply]
        exact ((hm1.mul hmA).mul hmB).norm
      · filter_upwards [ae_restrict_mem (measurableSet_boxSetND e3 L)] with x hx
        have hxb : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
        rw [norm_norm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          RCLike.norm_conj]
        have hq : |q₁ x - q₂ x| ≤ 2 * M_q := by
          have h1 := hq₁_b x hxb; have h2 := hq₂_b x hxb
          have h3 := abs_sub (q₁ x) (q₂ x); linarith
        have hnA : ‖(⟨(h1ValLp L a.ofLp.1 : R3 → ℝ) x, (h1ValLp L a.ofLp.2 : R3 → ℝ) x⟩ : ℂ)‖ =
            fA x := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [fA, sq]
        have hnB : ‖(⟨(h1ValLp L b.ofLp.1 : R3 → ℝ) x, (h1ValLp L b.ofLp.2 : R3 → ℝ) x⟩ : ℂ)‖ =
            fB x := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp [fB, sq]
        rw [hnA, hnB, mul_assoc]
        exact mul_le_mul_of_nonneg_right hq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · filter_upwards [ae_restrict_mem (measurableSet_boxSetND e3 L)] with x hx
      have hxb : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
      have hq : |q₁ x - q₂ x| ≤ 2 * M_q := by
        have h1 := hq₁_b x hxb; have h2 := hq₂_b x hxb
        have h3 := abs_sub (q₁ x) (q₂ x); linarith
      have hnA : ‖(⟨(h1ValLp L a.ofLp.1 : R3 → ℝ) x, (h1ValLp L a.ofLp.2 : R3 → ℝ) x⟩ : ℂ)‖ =
          fA x := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [fA, sq]
      have hnB : ‖(⟨(h1ValLp L b.ofLp.1 : R3 → ℝ) x, (h1ValLp L b.ofLp.2 : R3 → ℝ) x⟩ : ℂ)‖ =
          fB x := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [fB, sq]
      rw [hnA, hnB, mul_assoc]
      exact mul_le_mul_of_nonneg_right hq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hIA : ∫ x in boxSetND e3 L, fA x ^ 2 ≤ ‖a‖ ^ 2 := by
    have h1 : ∫ x in boxSetND e3 L, ((h1ValLp L a.ofLp.1 : R3 → ℝ) x) ^ 2 =
        ‖h1ValLp L a.ofLp.1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [real_inner_mul, sq])
    have h2 : ∫ x in boxSetND e3 L, ((h1ValLp L a.ofLp.2 : R3 → ℝ) x) ^ 2 =
        ‖h1ValLp L a.ofLp.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [real_inner_mul, sq])
    simp_rw [hfA_sq]
    rw [integral_add (Lp.memLp (h1ValLp L a.ofLp.1)).integrable_sq
      (Lp.memLp (h1ValLp L a.ofLp.2)).integrable_sq, h1, h2, h1C_norm_sq]
    have hle1 : ‖h1ValLp L a.ofLp.1‖ ^ 2 ≤ ‖a.ofLp.1‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hval_le a.ofLp.1) 2
    have hle2 : ‖h1ValLp L a.ofLp.2‖ ^ 2 ≤ ‖a.ofLp.2‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hval_le a.ofLp.2) 2
    linarith
  have hIB : ∫ x in boxSetND e3 L, fB x ^ 2 ≤ ‖b‖ ^ 2 := by
    have h1 : ∫ x in boxSetND e3 L, ((h1ValLp L b.ofLp.1 : R3 → ℝ) x) ^ 2 =
        ‖h1ValLp L b.ofLp.1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [real_inner_mul, sq])
    have h2 : ∫ x in boxSetND e3 L, ((h1ValLp L b.ofLp.2 : R3 → ℝ) x) ^ 2 =
        ‖h1ValLp L b.ofLp.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [real_inner_mul, sq])
    simp_rw [hfB_sq]
    rw [integral_add (Lp.memLp (h1ValLp L b.ofLp.1)).integrable_sq
      (Lp.memLp (h1ValLp L b.ofLp.2)).integrable_sq, h1, h2, h1C_norm_sq]
    have hle1 : ‖h1ValLp L b.ofLp.1‖ ^ 2 ≤ ‖b.ofLp.1‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hval_le b.ofLp.1) 2
    have hle2 : ‖h1ValLp L b.ofLp.2‖ ^ 2 ≤ ‖b.ofLp.2‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hval_le b.ofLp.2) 2
    linarith
  have hcs_int : ∫ x in boxSetND e3 L, fA x * fB x ≤ ‖a‖ * ‖b‖ := by
    have hfb_int : Integrable (fun x => fA x * fB x) (μBox3 L) := by
      have hmA : AEStronglyMeasurable fA (μBox3 L) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          (((Lp.aestronglyMeasurable _).pow 2).add ((Lp.aestronglyMeasurable _).pow 2))
      have hmB : AEStronglyMeasurable fB (μBox3 L) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          (((Lp.aestronglyMeasurable _).pow 2).add ((Lp.aestronglyMeasurable _).pow 2))
      refine Integrable.mono' ((hfA_int2.add hfB_int2).const_mul (1 / 2 : ℝ)) (hmA.mul hmB) ?_
      filter_upwards with x
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      nlinarith [sq_nonneg (fA x - fB x)]
    by_cases ha0 : ‖a‖ = 0
    · have hIA0 : ∫ x in boxSetND e3 L, fA x ^ 2 = 0 :=
        le_antisymm (by simpa [ha0] using hIA) (integral_nonneg fun x => sq_nonneg _)
      have hcs0 : ∀ t > 0, ∫ x in boxSetND e3 L, fA x * fB x ≤ (t / 2) * ‖b‖ ^ 2 := fun t ht => by
        have hpw : ∀ x, fA x * fB x ≤ (1 / (2 * t)) * fA x ^ 2 + (t / 2) * fB x ^ 2 := fun x => by
          have hdiv := div_nonneg (sq_nonneg (fA x - t * fB x)) (by positivity : (0 : ℝ) ≤ 2 * t)
          have heq : (fA x - t * fB x) ^ 2 / (2 * t) =
              (1 / (2 * t)) * fA x ^ 2 + (t / 2) * fB x ^ 2 - fA x * fB x := by
            field_simp [ht.ne']; ring
          linarith
        have hle := integral_mono hfb_int
          ((hfA_int2.const_mul (1 / (2 * t))).add (hfB_int2.const_mul (t / 2))) hpw
        simp only [Pi.add_apply] at hle
        rw [integral_add (hfA_int2.const_mul _) (hfB_int2.const_mul _),
          integral_const_mul, integral_const_mul, hIA0, mul_zero, zero_add] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left hIB (by positivity))
      rw [ha0, zero_mul]
      by_contra hpos
      push Not at hpos
      have hb2 : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
      have h2 := hcs0 ((∫ x in boxSetND e3 L, fA x * fB x) / (‖b‖ ^ 2 + 1)) (by positivity)
      have h3 : ((∫ x in boxSetND e3 L, fA x * fB x) / (‖b‖ ^ 2 + 1)) / 2 * ‖b‖ ^ 2 <
          ∫ x in boxSetND e3 L, fA x * fB x := by
        have hlt : ‖b‖ ^ 2 / (2 * (‖b‖ ^ 2 + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        calc ((∫ x in boxSetND e3 L, fA x * fB x) / (‖b‖ ^ 2 + 1)) / 2 * ‖b‖ ^ 2
            = (∫ x in boxSetND e3 L, fA x * fB x) * (‖b‖ ^ 2 / (2 * (‖b‖ ^ 2 + 1))) := by
                field_simp
          _ < (∫ x in boxSetND e3 L, fA x * fB x) * 1 := mul_lt_mul_of_pos_left hlt hpos
          _ = _ := mul_one _
      linarith
    · by_cases hb0 : ‖b‖ = 0
      · have hIB0 : ∫ x in boxSetND e3 L, fB x ^ 2 = 0 :=
          le_antisymm (by simpa [hb0] using hIB) (integral_nonneg fun x => sq_nonneg _)
        have hcs0 : ∀ t > 0, ∫ x in boxSetND e3 L, fA x * fB x ≤ (t / 2) * ‖a‖ ^ 2 :=
          fun t ht => by
          have hpw : ∀ x, fA x * fB x ≤ (t / 2) * fA x ^ 2 + (1 / (2 * t)) * fB x ^ 2 :=
            fun x => by
            have hdiv := div_nonneg (sq_nonneg (t * fA x - fB x)) (by positivity : (0 : ℝ) ≤ 2 * t)
            have heq : (t * fA x - fB x) ^ 2 / (2 * t) =
                (t / 2) * fA x ^ 2 + (1 / (2 * t)) * fB x ^ 2 - fA x * fB x := by
              field_simp [ht.ne']; ring
            linarith
          have hle := integral_mono hfb_int
            ((hfA_int2.const_mul (t / 2)).add (hfB_int2.const_mul (1 / (2 * t)))) hpw
          simp only [Pi.add_apply] at hle
          rw [integral_add (hfA_int2.const_mul _) (hfB_int2.const_mul _),
            integral_const_mul, integral_const_mul, hIB0, mul_zero, add_zero] at hle
          exact hle.trans (mul_le_mul_of_nonneg_left hIA (by positivity))
        rw [hb0, mul_zero]
        by_contra hpos
        push Not at hpos
        have h2 := hcs0 ((∫ x in boxSetND e3 L, fA x * fB x) / (‖a‖ ^ 2 + 1)) (by positivity)
        have hlt : ‖a‖ ^ 2 / (2 * (‖a‖ ^ 2 + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [sq_nonneg ‖a‖]
        have h3 : ((∫ x in boxSetND e3 L, fA x * fB x) / (‖a‖ ^ 2 + 1)) / 2 * ‖a‖ ^ 2 <
            ∫ x in boxSetND e3 L, fA x * fB x := by
          calc ((∫ x in boxSetND e3 L, fA x * fB x) / (‖a‖ ^ 2 + 1)) / 2 * ‖a‖ ^ 2
              = (∫ x in boxSetND e3 L, fA x * fB x) * (‖a‖ ^ 2 / (2 * (‖a‖ ^ 2 + 1))) := by
                  field_simp
            _ < (∫ x in boxSetND e3 L, fA x * fB x) * 1 := mul_lt_mul_of_pos_left hlt hpos
            _ = _ := mul_one _
        linarith
      · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
        have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb0)
        have hpw : ∀ x, fA x * fB x ≤
            (‖b‖ / (2 * ‖a‖)) * fA x ^ 2 + (‖a‖ / (2 * ‖b‖)) * fB x ^ 2 := fun x => by
          have hsq : 0 ≤ (‖b‖ * fA x - ‖a‖ * fB x) ^ 2 := sq_nonneg _
          have hdiv := div_nonneg hsq (by positivity : (0 : ℝ) ≤ 2 * ‖a‖ * ‖b‖)
          have heq : (‖b‖ * fA x - ‖a‖ * fB x) ^ 2 / (2 * ‖a‖ * ‖b‖) =
              (‖b‖ / (2 * ‖a‖)) * fA x ^ 2 + (‖a‖ / (2 * ‖b‖)) * fB x ^ 2 - fA x * fB x := by
            field_simp [ha_pos.ne', hb_pos.ne']; ring
          linarith
        have hle := integral_mono hfb_int
          ((hfA_int2.const_mul _).add (hfB_int2.const_mul _)) hpw
        simp only [Pi.add_apply] at hle
        rw [integral_add (hfA_int2.const_mul _) (hfB_int2.const_mul _),
          integral_const_mul, integral_const_mul] at hle
        have hle2 : (‖b‖ / (2 * ‖a‖)) * (∫ x in boxSetND e3 L, fA x ^ 2) +
            (‖a‖ / (2 * ‖b‖)) * (∫ x in boxSetND e3 L, fB x ^ 2) ≤
            (‖b‖ / (2 * ‖a‖)) * ‖a‖ ^ 2 + (‖a‖ / (2 * ‖b‖)) * ‖b‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hIA (by positivity))
            (mul_le_mul_of_nonneg_left hIB (by positivity))
        have hrhs : (‖b‖ / (2 * ‖a‖)) * ‖a‖ ^ 2 + (‖a‖ / (2 * ‖b‖)) * ‖b‖ ^ 2 = ‖a‖ * ‖b‖ := by
          field_simp [ha_pos.ne', hb_pos.ne']; ring
        linarith
  calc _ ≤ ∫ x in boxSetND e3 L, 2 * M_q * (fA x * fB x) := hnorm_le
    _ = 2 * M_q * ∫ x in boxSetND e3 L, fA x * fB x := integral_const_mul _ _
    _ ≤ 2 * M_q * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left hcs_int (by positivity)
    _ = 2 * M_q * ‖a‖ * ‖b‖ := by ring
  -- Step 3: Bilinear decomposition `D(g, h) = D(u₁, u₂) + D(g-u₁, h) + D(g, h-u₂) - D(g-u₁, h-u₂)`:

/-- **Core Same-`A₁` Nonlinear Complex Magnetic Alessandrini-Quasimode Bound:**
given any single `C²` magnetic potential `A₁`, two continuous coercive electric potentials `q₁, q₂`
with `|q_j| ≤ M_q`, and any two `C²` complex trial functions `w₁, w₂` on which the complexified
weak `H¹` DtN difference satisfies `‖Λ^ℂ_{A₁,q₁}(g, h) - Λ^ℂ_{A₁,q₂}(g, h)‖ ≤ 2 δ ‖g‖ ‖h‖`:
`‖∫_{Q_L} (q₁ - q₂) w₁ conj(w₂) dx‖ ≤ 2 δ ‖g‖ ‖h‖ + 2 M_q (E₁ ‖h‖ + ‖g‖ E₂ + E₁ E₂)`. -/
theorem weakMagSchrod_sameA_complex_alessandrini_quasimode_3D {L M_A1 M_q q_min δ : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMq : 0 ≤ M_q)
    {A₁ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₁_c : Continuous A₁) (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2)
    {w₁ w₂ : R3 → ℂ} (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂)
    (hdtn_bd :
      let g := embH1Mag L hL (fun x => (w₁ x).re) (fun x => (w₁ x).im)
        ((Complex.reCLM.contDiff.comp hw₁).of_le (by norm_num))
        ((Complex.imCLM.contDiff.comp hw₁).of_le (by norm_num))
      let h := embH1Mag L hL (fun x => (w₂ x).re) (fun x => (w₂ x).im)
        ((Complex.reCLM.contDiff.comp hw₂).of_le (by norm_num))
        ((Complex.imCLM.contDiff.comp hw₂).of_le (by norm_num))
      ‖cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h -
        cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b hq₂_m hcoerc1 g h‖ ≤
        2 * δ * ‖g‖ * ‖h‖) :
    let w1r : R3 → ℝ := fun x => (w₁ x).re
    let w1i : R3 → ℝ := fun x => (w₁ x).im
    let w2r : R3 → ℝ := fun x => (w₂ x).re
    let w2i : R3 → ℝ := fun x => (w₂ x).im
    have hw1r : ContDiff ℝ 2 w1r := Complex.reCLM.contDiff.comp hw₁
    have hw1i : ContDiff ℝ 2 w1i := Complex.imCLM.contDiff.comp hw₁
    have hw2r : ContDiff ℝ 2 w2r := Complex.reCLM.contDiff.comp hw₂
    have hw2i : ContDiff ℝ 2 w2i := Complex.imCLM.contDiff.comp hw₂
    let g := embH1Mag L hL w1r w1i (hw1r.of_le (by norm_num)) (hw1i.of_le (by norm_num))
    let h := embH1Mag L hL w2r w2i (hw2r.of_le (by norm_num)) (hw2i.of_le (by norm_num))
    let E₁ := (1 / magCoercConst L M_A1 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L,
        (magSchrodOpRe A₁ q₁ w1r w1i x) ^ 2 + (magSchrodOpIm A₁ q₁ w1r w1i x) ^ 2)
    let E₂ := (1 / magCoercConst L M_A1 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L,
        (magSchrodOpRe A₁ q₂ w2r w2i x) ^ 2 + (magSchrodOpIm A₁ q₂ w2r w2i x) ^ 2)
    ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * w₁ x * conj (w₂ x)‖ ≤
      2 * δ * ‖g‖ * ‖h‖ + 2 * M_q * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
  intro w1r w1i w2r w2i hw1r hw1i hw2r hw2i g h E₁ E₂
  -- Step 2: Equal-`A₁` Alessandrini identity on `(g, h)` and `(g, i h)`:
  set u₁ := weakMagSchrodLift hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g
  set u₂ := weakMagSchrodLift hL hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b hq₂_m hcoerc1 h
  -- Express `Λ^ℂ_{A₁, q₁}(g, h) - Λ^ℂ_{A₁, q₂}(g, h)` as `∫_{Q_L} (q₁ - q₂) U₁ conj(U₂)`:
  have haless_re := weakMagSchrod_alessandrini_H1 hL hMA1 hMq hA₁_c hA₁_c hA₁_b hA₁_b
    hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 g h
  have haless_im := weakMagSchrod_alessandrini_H1 hL hMA1 hMq hA₁_c hA₁_c hA₁_b hA₁_b
    hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 g (mulI_H1C L h)
  rw [weakMagSchrodLift_mulI] at haless_im
  have hdiff_cplx := nms_sameA_diff_cplx hMA1 hMq hA₁_c hA₁_b hq₁_c hq₂_c hq₁_b hq₂_b
  have hdiff_bound := nms_sameA_diff_bound hMA1 hMq hA₁_c hA₁_b hq₁_c hq₂_c hq₁_b hq₂_b
  let D : H1CBox3 L → H1CBox3 L → ℂ := fun a b =>
    ⟨magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a b -
      magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b a b,
     magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b a (mulI_H1C L b) -
      magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b a (mulI_H1C L b)⟩
  have hD_gh : D g h = ∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * w₁ x * conj (w₂ x) := by
    rw [show D g h = _ from hdiff_cplx g h]
    refine integral_congr_ae ?_
    filter_upwards [h1ValLp_embH1_ae hL (hw1r.of_le (by norm_num)),
      h1ValLp_embH1_ae hL (hw1i.of_le (by norm_num)),
      h1ValLp_embH1_ae hL (hw2r.of_le (by norm_num)),
      h1ValLp_embH1_ae hL (hw2i.of_le (by norm_num))] with x h1r h1i h2r h2i
    have h1 : (⟨(h1ValLp L g.ofLp.1 : R3 → ℝ) x, (h1ValLp L g.ofLp.2 : R3 → ℝ) x⟩ : ℂ) = w₁ x := by
      apply Complex.ext
      · exact h1r
      · exact h1i
    have h2 : (⟨(h1ValLp L h.ofLp.1 : R3 → ℝ) x, (h1ValLp L h.ofLp.2 : R3 → ℝ) x⟩ : ℂ) = w₂ x := by
      apply Complex.ext
      · exact h2r
      · exact h2i
    rw [h1, h2]
  have hD_u1u2 : D u₁ u₂ =
      cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h -
      cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b hq₂_m hcoerc1 g h := by
    apply Complex.ext
    · exact haless_re.symm
    · exact haless_im.symm
  have hD_decomp : D g h = D u₁ u₂ + D (g - u₁) h + D g (h - u₂) - D (g - u₁) (h - u₂) := by
    have hB_add_l : ∀ (q : R3 → ℝ) (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
        (a₁ a₂ b : H1CBox3 L),
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq_c hq_b (a₁ - a₂) b =
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq_c hq_b a₁ b -
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq_c hq_b a₂ b := fun q hq_c hq_b a₁ a₂ b =>
      congrArg (fun f => f b)
        ((magSchrodBilinCLM hMA1 hMq hA₁_c hA₁_b hq_c hq_b).map_sub a₁ a₂)
    have hB_add_r : ∀ (q : R3 → ℝ) (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
        (a b₁ b₂ : H1CBox3 L),
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq_c hq_b a (b₁ - b₂) =
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq_c hq_b a b₁ -
        magSchrodForm hMA1 hMq hA₁_c hA₁_b hq_c hq_b a b₂ := fun q hq_c hq_b a b₁ b₂ =>
      (magSchrodBilinCLM hMA1 hMq hA₁_c hA₁_b hq_c hq_b a).map_sub b₁ b₂
    apply Complex.ext
    · simp only [D, Complex.add_re, Complex.sub_re, hB_add_l, hB_add_r]; ring
    · simp only [D, Complex.add_im, Complex.sub_im, map_sub, hB_add_l, hB_add_r]; ring
  have hE1 : ‖g - u₁‖ ≤ E₁ :=
    weakMagSchrod_quasimode_H1_error hL hMA1 hMq (fun j => (hA₁_cd j).of_le (by norm_num))
      hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 hw1r hw1i
  have hE2 : ‖h - u₂‖ ≤ E₂ :=
    weakMagSchrod_quasimode_H1_error hL hMA1 hMq (fun j => (hA₁_cd j).of_le (by norm_num))
      hA₁_c hA₁_b hq₂_c hq₂_b hq₂_m hcoerc1 hw2r hw2i
  rw [← hD_gh, hD_decomp]
  have htri : ‖D u₁ u₂ + D (g - u₁) h + D g (h - u₂) - D (g - u₁) (h - u₂)‖ ≤
      ‖D u₁ u₂‖ + ‖D (g - u₁) h‖ + ‖D g (h - u₂)‖ + ‖D (g - u₁) (h - u₂)‖ := by
    linarith [norm_sub_le (D u₁ u₂ + D (g - u₁) h + D g (h - u₂)) (D (g - u₁) (h - u₂)),
      norm_add_le (D u₁ u₂ + D (g - u₁) h) (D g (h - u₂)),
      norm_add_le (D u₁ u₂) (D (g - u₁) h)]
  have h0 : ‖D u₁ u₂‖ ≤ 2 * δ * ‖g‖ * ‖h‖ := by rw [hD_u1u2]; exact hdtn_bd
  have h1 : ‖D (g - u₁) h‖ ≤ 2 * M_q * (E₁ * ‖h‖) := by
    calc ‖D (g - u₁) h‖ ≤ 2 * M_q * ‖g - u₁‖ * ‖h‖ := hdiff_bound (g - u₁) h
      _ ≤ 2 * M_q * E₁ * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  have h2 : ‖D g (h - u₂)‖ ≤ 2 * M_q * (‖g‖ * E₂) := by
    calc ‖D g (h - u₂)‖ ≤ 2 * M_q * ‖g‖ * ‖h - u₂‖ := hdiff_bound g (h - u₂)
      _ ≤ 2 * M_q * ‖g‖ * E₂ := mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = _ := by ring
  have h3 : ‖D (g - u₁) (h - u₂)‖ ≤ 2 * M_q * (E₁ * E₂) := by
    have hE1_nn : 0 ≤ E₁ :=
      mul_nonneg (div_nonneg zero_le_one (magCoercConst_pos hL hcoerc1).le) (Real.sqrt_nonneg _)
    calc ‖D (g - u₁) (h - u₂)‖ ≤ 2 * M_q * ‖g - u₁‖ * ‖h - u₂‖ := hdiff_bound (g - u₁) (h - u₂)
      _ ≤ 2 * M_q * E₁ * E₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hE1 (by positivity)) hE2
            (norm_nonneg _) (mul_nonneg (by positivity) hE1_nn)
      _ = _ := by ring
  linarith

/-- **Master Nonlinear Complex Magnetic Alessandrini-Quasimode Bound (Equal Magnetic Fields,
Zero Smallness!):**
For ANY two `C²` magnetic potentials `A₁, A₂` agreeing outside `(-L/2, L/2)³` with the SAME
magnetic field `curl3D A₁ = curl3D A₂` on `closedBox3 L`, ANY two continuous coercive electric
potentials `q₁, q₂` with `|q_j| ≤ M_q`, ANY realizable weak `H¹` DtN noise bound `δ`, and ANY
two `C²` complex trial functions `w₁, w₂ : R3 → ℂ`:
`‖∫_{Q_L} (q₁ - q₂) w₁ conj(w₂) dx‖ ≤ 2 δ ‖g‖ ‖h‖ + 2 M_q (E₁ ‖h‖ + ‖g‖ E₂ + E₁ E₂)`. -/
theorem weakMagSchrod_complex_alessandrini_quasimode_3D {L M_A1 M_A2 M_q q_min δ : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hA_eq_out : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = A₂ x)
    (hcurl_eq : ∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ)
    {w₁ w₂ : R3 → ℂ} (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂) :
    let w1r : R3 → ℝ := fun x => (w₁ x).re
    let w1i : R3 → ℝ := fun x => (w₁ x).im
    let w2r : R3 → ℝ := fun x => (w₂ x).re
    let w2i : R3 → ℝ := fun x => (w₂ x).im
    have hw1r : ContDiff ℝ 2 w1r := Complex.reCLM.contDiff.comp hw₁
    have hw1i : ContDiff ℝ 2 w1i := Complex.imCLM.contDiff.comp hw₁
    have hw2r : ContDiff ℝ 2 w2r := Complex.reCLM.contDiff.comp hw₂
    have hw2i : ContDiff ℝ 2 w2i := Complex.imCLM.contDiff.comp hw₂
    let g := embH1Mag L hL w1r w1i (hw1r.of_le (by norm_num)) (hw1i.of_le (by norm_num))
    let h := embH1Mag L hL w2r w2i (hw2r.of_le (by norm_num)) (hw2i.of_le (by norm_num))
    let E₁ := (1 / magCoercConst L M_A1 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L,
        (magSchrodOpRe A₁ q₁ w1r w1i x) ^ 2 + (magSchrodOpIm A₁ q₁ w1r w1i x) ^ 2)
    let E₂ := (1 / magCoercConst L M_A1 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L,
        (magSchrodOpRe A₁ q₂ w2r w2i x) ^ 2 + (magSchrodOpIm A₁ q₂ w2r w2i x) ^ 2)
    ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * w₁ x * conj (w₂ x)‖ ≤
      2 * δ * ‖g‖ * ‖h‖ + 2 * M_q * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
  intro w1r w1i w2r w2i hw1r hw1i hw2r hw2i g h E₁ E₂
  have hgauge_re := weakMagSchrodDtN_eq_of_curl_eq hL hMA1 hMA2 hMq hA₁_cd hA₂_cd hA₁_c hA₂_c
    hA₁_b hA₂_b hA_eq_out hcurl_eq hq₂_c hq₂_b hq₂_m hcoerc1 hcoerc2 hw1r hw1i hw2r hw2i
  have hgauge_im := weakMagSchrodDtN_eq_of_curl_eq hL hMA1 hMA2 hMq hA₁_cd hA₂_cd hA₁_c hA₂_c
    hA₁_b hA₂_b hA_eq_out hcurl_eq hq₂_c hq₂_b hq₂_m hcoerc1 hcoerc2 hw1r hw1i hw2i.neg hw2r
  have hgauge_cplx :
      cplxWeakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h =
      cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b hq₂_m hcoerc1 g h := by
    apply Complex.ext
    · exact hgauge_re
    · change weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g (mulI_H1C L h) =
        weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b hq₂_m hcoerc1 g (mulI_H1C L h)
      rw [embH1Mag_mulI]; exact hgauge_im
  have hdtn_bd : ‖cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h -
      cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₂_c hq₂_b hq₂_m hcoerc1 g h‖ ≤
      2 * δ * ‖g‖ * ‖h‖ := by
    rw [← hgauge_cplx]
    exact norm_cplxWeakMagSchrodDtN_sub_le hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn g h
  exact weakMagSchrod_sameA_complex_alessandrini_quasimode_3D hL hMA1 hMq hA₁_cd hA₁_c hA₁_b
    hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hw₁ hw₂ hdtn_bd

/-- **Nonlinear Curl-Free Gauge-Reduced Complex Alessandrini-Quasimode Bound:**
For ANY two curl-free `C²` magnetic potentials `A₁, A₂` vanishing outside `(-L/2, L/2)³`
(NO smallness on `A₁, A₂` beyond coercivity!), double `U(1)` gauge reduction `A₁ → 0` and
`A₂ → 0` reduces the weak `H¹` DtN difference to `A = 0` with pure scalar Schrödinger residuals
`-Δ w_j + q_j w_j` and constant `1 / magCoercConst L 0 q_min`! -/
theorem weakMagSchrod_curlFree_complex_alessandrini_quasimode_3D {L M_A1 M_A2 M_q q_min δ : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hA₁_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = 0)
    (hA₂_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₂ x = 0)
    (hcurl₁ : ∀ x ∈ closedBox3 L, curl3D A₁ x = 0)
    (hcurl₂ : ∀ x ∈ closedBox3 L, curl3D A₂ x = 0)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ)
    {w₁ w₂ : R3 → ℂ} (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂) :
    let w1r : R3 → ℝ := fun x => (w₁ x).re
    let w1i : R3 → ℝ := fun x => (w₁ x).im
    let w2r : R3 → ℝ := fun x => (w₂ x).re
    let w2i : R3 → ℝ := fun x => (w₂ x).im
    have hw1r : ContDiff ℝ 2 w1r := Complex.reCLM.contDiff.comp hw₁
    have hw1i : ContDiff ℝ 2 w1i := Complex.imCLM.contDiff.comp hw₁
    have hw2r : ContDiff ℝ 2 w2r := Complex.reCLM.contDiff.comp hw₂
    have hw2i : ContDiff ℝ 2 w2i := Complex.imCLM.contDiff.comp hw₂
    let g := embH1Mag L hL w1r w1i (hw1r.of_le (by norm_num)) (hw1i.of_le (by norm_num))
    let h := embH1Mag L hL w2r w2i (hw2r.of_le (by norm_num)) (hw2i.of_le (by norm_num))
    let E₁ := (1 / magCoercConst L 0 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L,
        (magSchrodOpRe (fun _ => 0) q₁ w1r w1i x) ^ 2 +
          (magSchrodOpIm (fun _ => 0) q₁ w1r w1i x) ^ 2)
    let E₂ := (1 / magCoercConst L 0 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L,
        (magSchrodOpRe (fun _ => 0) q₂ w2r w2i x) ^ 2 +
          (magSchrodOpIm (fun _ => 0) q₂ w2r w2i x) ^ 2)
    ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * w₁ x * conj (w₂ x)‖ ≤
      2 * δ * ‖g‖ * ‖h‖ + 2 * M_q * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
  intro w1r w1i w2r w2i hw1r hw1i hw2r hw2i g h E₁ E₂
  have hcoerc0 : (0 : ℝ) ^ 2 - q_min < 6 / L ^ 2 := by nlinarith [sq_nonneg M_A1]
  have h0_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3)) j) :=
    fun _ => contDiff_const
  have h0_c : Continuous (fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3))) := continuous_const
  have h0_b : ∀ x ∈ closedBox3 L, ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ≤ 0 := fun _ _ => by simp
  have hcurl0 : ∀ x : R3, curl3D (fun _ => 0) x = 0 := fun x => by
    ext i; fin_cases i <;> simp [curl3D, dirDerivR]
  have hred1 : cplxWeakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
      cplxWeakMagSchrodDtN hL le_rfl hMq h0_c h0_b hq₁_c hq₁_b hq₁_m hcoerc0 g h := by
    apply Complex.ext
    · exact weakMagSchrodDtN_eq_of_curl_eq hL le_rfl hMA1 hMq h0_cd hA₁_cd h0_c hA₁_c
        h0_b hA₁_b (fun x hx => (hA₁_supp x hx).symm)
        (fun x hx => by rw [hcurl0 x, hcurl₁ x hx]) hq₁_c hq₁_b hq₁_m hcoerc0 hcoerc1
        hw1r hw1i hw2r hw2i
    · change weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g (mulI_H1C L h) =
        weakMagSchrodDtN hL le_rfl hMq h0_c h0_b hq₁_c hq₁_b hq₁_m hcoerc0 g (mulI_H1C L h)
      rw [embH1Mag_mulI]
      exact weakMagSchrodDtN_eq_of_curl_eq hL le_rfl hMA1 hMq h0_cd hA₁_cd h0_c hA₁_c
        h0_b hA₁_b (fun x hx => (hA₁_supp x hx).symm)
        (fun x hx => by rw [hcurl0 x, hcurl₁ x hx]) hq₁_c hq₁_b hq₁_m hcoerc0 hcoerc1
        hw1r hw1i hw2i.neg hw2r
  have hred2 : cplxWeakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h =
      cplxWeakMagSchrodDtN hL le_rfl hMq h0_c h0_b hq₂_c hq₂_b hq₂_m hcoerc0 g h := by
    apply Complex.ext
    · exact weakMagSchrodDtN_eq_of_curl_eq hL le_rfl hMA2 hMq h0_cd hA₂_cd h0_c hA₂_c
        h0_b hA₂_b (fun x hx => (hA₂_supp x hx).symm)
        (fun x hx => by rw [hcurl0 x, hcurl₂ x hx]) hq₂_c hq₂_b hq₂_m hcoerc0 hcoerc2
        hw1r hw1i hw2r hw2i
    · change weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g (mulI_H1C L h) =
        weakMagSchrodDtN hL le_rfl hMq h0_c h0_b hq₂_c hq₂_b hq₂_m hcoerc0 g (mulI_H1C L h)
      rw [embH1Mag_mulI]
      exact weakMagSchrodDtN_eq_of_curl_eq hL le_rfl hMA2 hMq h0_cd hA₂_cd h0_c hA₂_c
        h0_b hA₂_b (fun x hx => (hA₂_supp x hx).symm)
        (fun x hx => by rw [hcurl0 x, hcurl₂ x hx]) hq₂_c hq₂_b hq₂_m hcoerc0 hcoerc2
        hw1r hw1i hw2i.neg hw2r
  have hdtn_bd : ‖cplxWeakMagSchrodDtN hL le_rfl hMq h0_c h0_b hq₁_c hq₁_b hq₁_m hcoerc0 g h -
      cplxWeakMagSchrodDtN hL le_rfl hMq h0_c h0_b hq₂_c hq₂_b hq₂_m hcoerc0 g h‖ ≤
      2 * δ * ‖g‖ * ‖h‖ := by
    rw [← hred1, ← hred2]
    exact norm_cplxWeakMagSchrodDtN_sub_le hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn g h
  exact weakMagSchrod_sameA_complex_alessandrini_quasimode_3D hL le_rfl hMq h0_cd h0_c h0_b
    hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc0 hw₁ hw₂ hdtn_bd

/-! ### Private Helpers for Scalar Faddeev Quasimodes & Complex `H¹` Norm -/

private lemma nms_cont_finset_sum_sec3 {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma nms_integrable_finset_sum_loc {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma nms_integral_finset_sum_loc {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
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
      nms_integrable_finset_sum_loc s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s)) hints,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma nms_Lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset (Fin 3 → ℤ))
    (f : (Fin 3 → ℤ) → Lp E p μ) :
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

private lemma nms_integrableOn_boxSet_of_continuous (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L_tor : ℝ} (hL : 0 < L_tor) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSet b L_tor) volume := by
  have hsub : boxSet b L_tor ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L_tor / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (L_tor / 2)) ^ 2 := by
      rw [← b.sum_sq_norm_inner_right x]
      have hcoord : ∀ j : Fin 3, ‖⟪b j, x⟫‖ ^ 2 ≤ (L_tor / 2) ^ 2 := fun j => by
        have hj := hx j
        rw [Real.norm_eq_abs, sq_abs]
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

private lemma nms_faddeevQuasi3D_pt_v_bound {L β : ℝ} (hL : 0 < L)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    (hcdot : cdot ζ ζ = 0) (him : ζ.im = β • b 2) (L_tor : ℝ) (r : L2Torus3)
    (S : Finset (Fin 3 → ℤ)) {x : R3} (hx : x ∈ boxSetND e3 L) :
    let vS := faddeevQuasi3D ζ b L_tor r S
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * |β|)
    ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2 ≤
      2 * E_β ^ 2 * ((1 + 4 * |β| ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
        ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := by
  intro vS E_β
  rw [sum_sq_norm_dirDeriv_eq_basis b vS x]
  have hpw : ‖cgoPlaneWave ζ x‖ ≤ E_β := norm_cgoPlaneWave_le_on_boxSetND hL him hx
  have hpw_sq : ‖cgoPlaneWave ζ x‖ ^ 2 ≤ E_β ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpw 2
  have hv_le : ‖vS x‖ ^ 2 ≤ 2 * E_β ^ 2 * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) := by
    dsimp only [vS, faddeevQuasi3D]
    rw [norm_mul, mul_pow]
    have h1r : ‖(1 : ℂ) + faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤
        2 * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) := by
      have ht := norm_add_le (1 : ℂ) (faddeevRemTrunc b L_tor r S x)
      rw [norm_one] at ht
      have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
      nlinarith [sq_nonneg (1 - ‖faddeevRemTrunc b L_tor r S x‖)]
    calc ‖cgoPlaneWave ζ x‖ ^ 2 * ‖1 + faddeevRemTrunc b L_tor r S x‖ ^ 2
        ≤ E_β ^ 2 * (2 * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)) :=
          mul_le_mul hpw_sq h1r (sq_nonneg _) (sq_nonneg _)
      _ = 2 * E_β ^ 2 * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) := by ring
  have heval_sum : ∑ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2 = 2 * |β| ^ 2 := by
    have hre_norm : ‖ζ.re‖ = |β| := norm_re_eq_abs_beta_of_cdot_zero hcdot him
    have him_norm : ‖ζ.im‖ = |β| := by
      rw [him, norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
    have hterm : ∀ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2 = ⟪b j, ζ.re⟫ ^ 2 + ⟪b j, ζ.im⟫ ^ 2 :=
      fun j => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [evalR, real_inner_comm]; ring
    have hparseval : ∀ u : R3, ∑ j : Fin 3, ⟪b j, u⟫ ^ 2 = ‖u‖ ^ 2 := fun u => by
      have hp := b.sum_sq_norm_inner_right u
      simpa only [Real.norm_eq_abs, sq_abs] using hp
    simp_rw [hterm, Finset.sum_add_distrib, hparseval, hre_norm, him_norm]; ring
  have hdv_j : ∀ j : Fin 3,
      ‖dirDeriv b j vS x‖ ^ 2 ≤
        2 * ‖evalR ζ (b j)‖ ^ 2 * ‖vS x‖ ^ 2 +
          2 * E_β ^ 2 * ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 := fun j => by
    rw [dirDeriv_faddeevQuasi3D]
    have h2ab : ∀ a c : ℂ, ‖a + c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := fun a c => by
      have ht := norm_add_le a c
      have h1 : ‖a + c‖ ^ 2 ≤ (‖a‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
      nlinarith [sq_nonneg (‖a‖ - ‖c‖)]
    have hs := h2ab (Complex.I * evalR ζ (b j) * vS x)
      (cgoPlaneWave ζ x * dirDeriv b j (faddeevRemTrunc b L_tor r S) x)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul, mul_pow, mul_pow] at hs
    have h2 := mul_le_mul_of_nonneg_right hpw_sq
      (sq_nonneg ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖)
    linarith
  have hdv_sum : ∑ j : Fin 3, ‖dirDeriv b j vS x‖ ^ 2 ≤
      4 * |β| ^ 2 * ‖vS x‖ ^ 2 +
        2 * E_β ^ 2 * ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 := by
    have hsum1 : ∑ j : Fin 3, (2 * ‖evalR ζ (b j)‖ ^ 2 * ‖vS x‖ ^ 2) =
        2 * (∑ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2) * ‖vS x‖ ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsum2 : ∑ j : Fin 3, (2 * E_β ^ 2 * ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) =
        (2 * E_β ^ 2) * ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 := by
      rw [← Finset.mul_sum]
    calc ∑ j : Fin 3, ‖dirDeriv b j vS x‖ ^ 2
        ≤ ∑ j : Fin 3, (2 * ‖evalR ζ (b j)‖ ^ 2 * ‖vS x‖ ^ 2 +
            2 * E_β ^ 2 * ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hdv_j j
      _ = 2 * (∑ j : Fin 3, ‖evalR ζ (b j)‖ ^ 2) * ‖vS x‖ ^ 2 +
            (2 * E_β ^ 2) *
              ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, hsum1, hsum2]
      _ = 4 * |β| ^ 2 * ‖vS x‖ ^ 2 +
            2 * E_β ^ 2 * ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 := by
          rw [heval_sum]; ring
  have hcomb : (1 + 4 * |β| ^ 2) * ‖vS x‖ ^ 2 ≤
      (1 + 4 * |β| ^ 2) * (2 * E_β ^ 2 * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hv_le (by positivity)
  linarith

private lemma nms_norm_embH1Mag_eq {L : ℝ} (hL : 0 < L) {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) :
    ‖embH1Mag L hL (fun x => (w x).re) (fun x => (w x).im)
        (Complex.reCLM.contDiff.comp hw) (Complex.imCLM.contDiff.comp hw)‖ =
      Real.sqrt (∫ x in boxSetND e3 L, ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2) := by
  have hre1 : ContDiff ℝ 1 (fun x => (w x).re) := Complex.reCLM.contDiff.comp hw
  have him1 : ContDiff ℝ 1 (fun x => (w x).im) := Complex.imCLM.contDiff.comp hw
  set gre := embH1 L hL (fun x => (w x).re) hre1
  set gim := embH1 L hL (fun x => (w x).im) him1
  have hsq_emb : ‖embH1Mag L hL (fun x => (w x).re) (fun x => (w x).im) hre1 him1‖ ^ 2 =
      ‖gre‖ ^ 2 + ‖gim‖ ^ 2 := by
    unfold embH1Mag
    rw [h1C_norm_sq]
  have hsum_eq : ‖gre‖ ^ 2 + ‖gim‖ ^ 2 =
      ∫ x in boxSetND e3 L, ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2 := by
    rw [h1_norm_sq_eq L gre, h1_norm_sq_eq L gim, h1ValNormSq_embH1 hL hre1,
      h1ValNormSq_embH1 hL him1, h1GradNormSq_embH1 hL hre1, h1GradNormSq_embH1 hL him1]
    have hc_vr : Continuous (fun x => ((w x).re) ^ 2) := hre1.continuous.pow 2
    have hc_vi : Continuous (fun x => ((w x).im) ^ 2) := him1.continuous.pow 2
    have hc_gr : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (w y).re) x j) ^ 2) :=
      nms_cont_finset_sum_sec3 _ fun j _ => by
        have hc : Continuous (fun x => gradVec (fun y => (w y).re) x j) := by
          unfold gradVec
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (hre1.continuous_fderiv (by simp))
        exact hc.pow 2
    have hc_gi : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (w y).im) x j) ^ 2) :=
      nms_cont_finset_sum_sec3 _ fun j _ => by
        have hc : Continuous (fun x => gradVec (fun y => (w y).im) x j) := by
          unfold gradVec
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (him1.continuous_fderiv (by simp))
        exact hc.pow 2
    have heq_b3 : boxSetND b3 L = boxSetND e3 L := rfl
    rw [heq_b3]
    have hI1 : IntegrableOn
        (fun x => ((w x).re) ^ 2 + ∑ j : Fin 3, (gradVec (fun y => (w y).re) x j) ^ 2)
        (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L (hc_vr.add hc_gr)
    have hI2 : IntegrableOn
        (fun x => ((w x).im) ^ 2 + ∑ j : Fin 3, (gradVec (fun y => (w y).im) x j) ^ 2)
        (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L (hc_vi.add hc_gi)
    rw [← integral_add (integrableOn_boxSetND_of_continuousR e3 L hc_vr)
      (integrableOn_boxSetND_of_continuousR e3 L hc_gr),
      ← integral_add (integrableOn_boxSetND_of_continuousR e3 L hc_vi)
      (integrableOn_boxSetND_of_continuousR e3 L hc_gi),
      ← integral_add hI1 hI2]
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

private lemma nms_dirDeriv2_eq_dirDeriv (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {w : R3 → ℂ} (hw : ContDiff ℝ 2 w) (x : R3) :
    dirDeriv2 b j w x = dirDeriv b j (dirDeriv b j w) x := by
  unfold dirDeriv2 dirDeriv
  rw [iteratedFDeriv_two_apply]
  have h1 := ((ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp x
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt).fderiv
  change (fderiv ℝ (fderiv ℝ w) x (b j)) (b j) =
    fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℂ (b j)) ∘ fderiv ℝ w) x (b j)
  rw [h1]; rfl

private lemma nms_zeroA_magSchrodOp_norm_sq {q : R3 → ℝ} {w : R3 → ℂ}
    (hw : ContDiff ℝ 2 w) (x : R3) :
    (magSchrodOpRe (fun _ => 0) q (fun y => (w y).re) (fun y => (w y).im) x) ^ 2 +
      (magSchrodOpIm (fun _ => 0) q (fun y => (w y).re) (fun y => (w y).im) x) ^ 2 =
    ‖-laplacian w x + (q x : ℂ) * w x‖ ^ 2 := by
  have hdd_re : ∀ j : Fin 3,
      dirDerivR e3 j (fun y => dirDerivR e3 j (fun z => (w z).re) y) x =
        (dirDeriv e3 j (dirDeriv e3 j w) x).re := fun j => by
    have hd1 : (fun y => dirDerivR e3 j (fun z => (w z).re) y) =
        fun y => (dirDeriv e3 j w y).re := funext fun y => by
      unfold dirDerivR dirDeriv
      have h1 := (Complex.reCLM.hasFDerivAt.comp y
        (hw.differentiable (by norm_num) y).hasFDerivAt).fderiv
      change fderiv ℝ (⇑Complex.reCLM ∘ w) y (e3 j) = _
      rw [h1, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
    rw [hd1]
    unfold dirDerivR dirDeriv
    have hdw_cd : ContDiff ℝ 1 (fun y => fderiv ℝ w y (e3 j)) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))
    have h2 := (Complex.reCLM.hasFDerivAt.comp x
      (hdw_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.reCLM ∘ fun y => fderiv ℝ w y (e3 j)) x (e3 j) = _
    rw [h2, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  have hdd_im : ∀ j : Fin 3,
      dirDerivR e3 j (fun y => dirDerivR e3 j (fun z => (w z).im) y) x =
        (dirDeriv e3 j (dirDeriv e3 j w) x).im := fun j => by
    have hd1 : (fun y => dirDerivR e3 j (fun z => (w z).im) y) =
        fun y => (dirDeriv e3 j w y).im := funext fun y => by
      unfold dirDerivR dirDeriv
      have h1 := (Complex.imCLM.hasFDerivAt.comp y
        (hw.differentiable (by norm_num) y).hasFDerivAt).fderiv
      change fderiv ℝ (⇑Complex.imCLM ∘ w) y (e3 j) = _
      rw [h1, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
    rw [hd1]
    unfold dirDerivR dirDeriv
    have hdw_cd : ContDiff ℝ 1 (fun y => fderiv ℝ w y (e3 j)) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))
    have h2 := (Complex.imCLM.hasFDerivAt.comp x
      (hdw_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.imCLM ∘ fun y => fderiv ℝ w y (e3 j)) x (e3 j) = _
    rw [h2, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
  have hlap : laplacian w x = ∑ j : Fin 3, dirDeriv e3 j (dirDeriv e3 j w) x := by
    rw [laplacian_eq_sum_dirDeriv2 e3 w x]
    exact Finset.sum_congr rfl fun j _ => nms_dirDeriv2_eq_dirDeriv e3 j hw x
  have hre : magSchrodOpRe (fun _ => 0) q (fun y => (w y).re) (fun y => (w y).im) x =
      (-laplacian w x + (q x : ℂ) * w x).re := by
    unfold magSchrodOpRe
    simp only [PiLp.zero_apply, zero_mul, sub_zero, mul_zero, Finset.sum_const_zero, add_zero,
      hdd_re, hlap, Complex.add_re, Complex.neg_re, Complex.re_sum, Complex.re_ofReal_mul]
  have him : magSchrodOpIm (fun _ => 0) q (fun y => (w y).re) (fun y => (w y).im) x =
      (-laplacian w x + (q x : ℂ) * w x).im := by
    unfold magSchrodOpIm
    simp only [PiLp.zero_apply, zero_mul, add_zero, mul_zero, Finset.sum_const_zero, sub_zero,
      hdd_im, hlap, Complex.add_im, Complex.neg_im, Complex.im_sum, Complex.im_ofReal_mul]
  rw [hre, him, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma nms_conj_H1_norm_sq {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) (x : R3) :
    ‖conj (w x)‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j (fun y => conj (w y)) x‖ ^ 2 =
      ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2 := by
  have h0 : ‖conj (w x)‖ = ‖w x‖ := Complex.norm_conj (w x)
  have hj : ∀ j : Fin 3,
      ‖dirDeriv e3 j (fun y => conj (w y)) x‖ = ‖dirDeriv e3 j w x‖ := fun j => by
    unfold dirDeriv
    have h1 := ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp x
      (hw.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change ‖fderiv ℝ (⇑Complex.conjCLE.toContinuousLinearMap ∘ w) x (e3 j)‖ = _
    rw [h1, ContinuousLinearMap.comp_apply]
    exact Complex.norm_conj _
  simp_rw [h0, hj]

private lemma nms_conj_schrod_res_norm_sq {q : R3 → ℝ} {w : R3 → ℂ} (hw : ContDiff ℝ 2 w)
    (x : R3) :
    ‖-laplacian (fun y => conj (w y)) x + (q x : ℂ) * conj (w x)‖ ^ 2 =
      ‖-laplacian w x + (q x : ℂ) * w x‖ ^ 2 := by
  have hdd : ∀ j : Fin 3,
      dirDeriv e3 j (dirDeriv e3 j (fun y => conj (w y))) x =
        conj (dirDeriv e3 j (dirDeriv e3 j w) x) := fun j => by
    have hd1 : dirDeriv e3 j (fun y => conj (w y)) = fun y => conj (dirDeriv e3 j w y) :=
      funext fun y => by
        unfold dirDeriv
        have h1 := ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp y
          (hw.differentiable (by norm_num) y).hasFDerivAt).fderiv
        change fderiv ℝ (⇑Complex.conjCLE.toContinuousLinearMap ∘ w) y (e3 j) = _
        rw [h1, ContinuousLinearMap.comp_apply]; rfl
    rw [hd1]
    unfold dirDeriv
    have hdw_cd : ContDiff ℝ 1 (fun y => fderiv ℝ w y (e3 j)) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (hw.fderiv_right (m := 1) (by norm_num))
    have h2 := ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp x
      (hdw_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.conjCLE.toContinuousLinearMap ∘
      fun y => fderiv ℝ w y (e3 j)) x (e3 j) = _
    rw [h2, ContinuousLinearMap.comp_apply]; rfl
  have hlap : laplacian (fun y => conj (w y)) x = conj (laplacian w x) := by
    have hwc : ContDiff ℝ 2 (fun y => conj (w y)) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp hw
    rw [laplacian_eq_sum_dirDeriv2 e3 (fun y => conj (w y)) x, laplacian_eq_sum_dirDeriv2 e3 w x,
      map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [nms_dirDeriv2_eq_dirDeriv e3 j hwc x, nms_dirDeriv2_eq_dirDeriv e3 j hw x]
      exact hdd j
  have heq : -laplacian (fun y => conj (w y)) x + (q x : ℂ) * conj (w x) =
      conj (-laplacian w x + (q x : ℂ) * w x) := by
    rw [hlap, map_add, map_neg, map_mul, Complex.conj_ofReal]
  rw [heq, Complex.norm_conj]

/-! ### Section 3.1: General-Potential Scalar Faddeev CGO Quasimodes -/

/-- **Uniform-in-`S` `H¹(Q_L)` Bound AND `L²(Q_L)` Residual Convergence for Scalar Faddeev CGO
Quasimodes with ANY Continuous Bounded Electric Potential `q`:**
for ANY continuous real `q` with `|q x| ≤ M₀` on `Q_L` and ANY null-shell admissible `ζ`
(`ζ · ζ = 0`, `Im ζ = β • b 2`, `0 < s ≤ |β|`, `s > L M₀ / π`), the `C^∞` quasimodes
`v_S = e^{iζ·x}(1 + r_S)` satisfy:
1. `‖r‖ ≤ (2L) M₀ / (2π s - (2L) M₀)`,
2. Uniform-in-`S` `L²(Q_L)` bound `∫_{Q_L} ‖r_S‖² ≤ (2L)³ ‖r‖²`,
3. Uniform-in-`S` `H¹(Q_L)` bound `√(∫ (‖v_S‖² + ∑ ‖∂_j v_S‖²)) ≤ W_bd`,
4. `L²(Q_L)` PDE residual convergence `√(∫ ‖-Δ v_S + q v_S‖²) → 0` as `S → atTop`. -/
theorem faddeevQuasi3D_scalar_uniform_H1_and_residual {L M₀ s β : ℝ}
    (hL : 0 < L) (hM₀ : 0 ≤ M₀)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ boxSetND e3 L, |q x| ≤ M₀)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    (hcdot : cdot ζ ζ = 0) (hs : 0 < s) (him : ζ.im = β • b 2) (hsβ : s ≤ |β|)
    (hs_big : L * M₀ / Real.pi < s) :
    let L_tor := 2 * L
    let hL_tor : 0 < L_tor := by positivity
    let hadm : FaddeevAdmissible ζ b s := ⟨hs, β, him, hsβ⟩
    let qInf : LInfR3 (boxSetND e3 L) :=
      MemLp.toLp (fun x => (boxSetND e3 L).indicator (fun y => (q y : ℂ)) x)
        (MemLp.of_bound
          ((Complex.continuous_ofReal.comp hq_cont).aestronglyMeasurable.indicator
            (measurableSet_boxSetND e3 L))
          M₀ (Eventually.of_forall fun x => by
            by_cases hx : x ∈ boxSetND e3 L
            · simp only [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
              exact hq_bd x hx
            · simp only [Set.indicator_of_notMem hx, norm_zero]; exact hM₀))
    let r : L2Torus3 := cgoRemainderG ζ b 1 (measurableSet_boxSetND e3 L) (-qInf) hadm hL_tor
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * |β|)
    let W_bd : ℝ := Real.sqrt (2 * E_β ^ 2 *
      ((1 + 4 * |β| ^ 2) * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2) +
        L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (M₀ * (1 + ‖r‖)) ^ 2))
    (‖r‖ ≤ L_tor * M₀ / (2 * Real.pi * s - L_tor * M₀)) ∧
    (∀ S : Finset (Fin 3 → ℤ),
      ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤ L_tor ^ 3 * ‖r‖ ^ 2) ∧
    (∀ S : Finset (Fin 3 → ℤ),
      let vS := faddeevQuasi3D ζ b L_tor r S
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤ W_bd) ∧
    Tendsto (fun S : Finset (Fin 3 → ℤ) =>
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖-laplacian (faddeevQuasi3D ζ b L_tor r S) x +
          (q x : ℂ) * faddeevQuasi3D ζ b L_tor r S x‖ ^ 2))
      atTop (𝓝 0) := by
  intro L_tor hL_tor hadm qInf r E_β W_bd
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hqC_cont : Continuous (fun x => (q x : ℂ)) := Complex.continuous_ofReal.comp hq_cont
  have hqC_bd : ∀ x ∈ boxSetND e3 L, ‖(q x : ℂ)‖ ≤ M₀ := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hq_bd x hx
  have hqInf_norm : ‖-qInf‖ ≤ M₀ := by
    rw [norm_neg]
    dsimp only [qInf]
    rw [Lp.norm_toLp, eLpNorm_exponent_top (hqC_cont.aestronglyMeasurable.indicator hX)]
    have hle := eLpNormEssSup_le_of_ae_bound (μ := volume.restrict (boxSetND e3 L))
      (f := (boxSetND e3 L).indicator (fun y => (q y : ℂ))) (C := M₀)
      (Eventually.of_forall fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · simp only [Set.indicator_of_mem hx]; exact hqC_bd x hx
        · simp only [Set.indicator_of_notMem hx, norm_zero]; exact hM₀)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (le_of_eq (ENNReal.toReal_ofReal hM₀))
  have hc_big : L_tor * (1 : ℝ) ^ 2 * ‖-qInf‖ / (2 * Real.pi) < s := by
    have h1 : L_tor * (1 : ℝ) ^ 2 * ‖-qInf‖ / (2 * Real.pi) ≤ L * M₀ / Real.pi := by
      have heq : L_tor * (1 : ℝ) ^ 2 * M₀ / (2 * Real.pi) = L * M₀ / Real.pi := by
        dsimp only [L_tor]; ring
      rw [← heq]; gcongr
    exact lt_of_le_of_lt h1 hs_big
  have hr_bd : ‖r‖ ≤ L_tor * M₀ / (2 * Real.pi * s - L_tor * M₀) := by
    have h1 := norm_cgoRemainderG_le ζ b 1 hX (-qInf) hadm hL_tor hc_big
    have hden_pos : 0 < 2 * Real.pi * s - L_tor * M₀ := by
      have h2 := (div_lt_iff₀ Real.pi_pos).mp hs_big
      dsimp only [L_tor]; linarith
    have hden_le : 2 * Real.pi * s - L_tor * M₀ ≤
        2 * Real.pi * s - L_tor * (1 : ℝ) ^ 2 * ‖-qInf‖ := by
      have h2 : L_tor * (1 : ℝ) ^ 2 * ‖-qInf‖ ≤ L_tor * M₀ := by
        simpa using mul_le_mul_of_nonneg_left hqInf_norm hL_tor.le
      linarith
    calc ‖r‖ ≤ L_tor * (1 : ℝ) ^ 2 * ‖-qInf‖ /
          (2 * Real.pi * s - L_tor * (1 : ℝ) ^ 2 * ‖-qInf‖) := h1
      _ ≤ (L_tor * M₀) / (2 * Real.pi * s - L_tor * M₀) := by
          refine div_le_div₀ (by positivity) ?_ hden_pos hden_le
          simpa using mul_le_mul_of_nonneg_left hqInf_norm hL_tor.le
  set f : L2Torus3 :=
    torusContrastMulCLM 1 hX (-qInf) b hL_tor r + torusSource 1 hX (-qInf) b hL_tor
  have hr_eq_Gf : r = faddeevTorusOpG ζ b hadm hL_tor f := by
    have hsol := cgoRemainderG_solves ζ b 1 hX (-qInf) hadm hL_tor hc_big
    dsimp only [f]; rw [map_add]; exact eq_add_of_sub_eq' hsol
  have hrepr_r : ∀ n : Fin 3 → ℤ,
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n =
        (faddeevEigG ζ b L_tor n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n :=
    fun n => by rw [hr_eq_Gf, faddeevTorusOpG_repr]
  have hf_norm : ‖f‖ ≤ M₀ * (1 + ‖r‖) := by
    have h1 : ‖torusContrastMulCLM 1 hX (-qInf) b hL_tor r‖ ≤ M₀ * ‖r‖ := by
      calc ‖torusContrastMulCLM 1 hX (-qInf) b hL_tor r‖
          ≤ ‖torusContrastMulCLM 1 hX (-qInf) b hL_tor‖ * ‖r‖ :=
            ContinuousLinearMap.le_opNorm _ r
        _ ≤ ((1 : ℝ) ^ 2 * ‖-qInf‖) * ‖r‖ :=
            mul_le_mul_of_nonneg_right (norm_torusContrastMulCLM_le 1 hX (-qInf) b hL_tor)
              (norm_nonneg r)
        _ ≤ M₀ * ‖r‖ := by simpa using mul_le_mul_of_nonneg_right hqInf_norm (norm_nonneg r)
    have h2 : ‖torusSource 1 hX (-qInf) b hL_tor‖ ≤ M₀ := by
      calc ‖torusSource 1 hX (-qInf) b hL_tor‖
          ≤ (1 : ℝ) ^ 2 * ‖-qInf‖ := norm_torusSource_le 1 hX (-qInf) b hL_tor
        _ ≤ M₀ := by simpa using hqInf_norm
    calc ‖f‖ ≤ ‖torusContrastMulCLM 1 hX (-qInf) b hL_tor r‖ +
            ‖torusSource 1 hX (-qInf) b hL_tor‖ := norm_add_le _ _
      _ ≤ M₀ * ‖r‖ + M₀ := add_le_add h1 h2
      _ = M₀ * (1 + ‖r‖) := by ring
  have hsub_box : boxSetND e3 L ⊆ boxSet b L_tor := boxSetND_subset_boxSet_two_L b hL
  have hsub_ae : (boxSetND e3 L : Set R3) ≤ᵐ[volume] boxSet b L_tor :=
    Eventually.of_forall fun _ hx => hsub_box hx
  have hrS_L2 : ∀ S : Finset (Fin 3 → ℤ),
      ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤ L_tor ^ 3 * ‖r‖ ^ 2 := fun S => by
    have hcont : Continuous (fun x : R3 => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) :=
      (contDiff_faddeevRemTrunc b L_tor r S).continuous.norm.pow 2
    have hbox_int : IntegrableOn (fun x => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)
        (boxSet b L_tor) volume :=
      nms_integrableOn_boxSet_of_continuous b hL_tor hcont
    have hmono := setIntegral_mono_set hbox_int
      (Eventually.of_forall fun _ => sq_nonneg _) hsub_ae
    calc ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2
        ≤ ∫ x in boxSet b L_tor, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 := hmono
      _ = L_tor ^ 3 * ∑ n ∈ S, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 :=
          integral_boxSet_norm_sq_sum_shiftedMode b hL_tor _ S
      _ ≤ L_tor ^ 3 * ‖r‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sq_norm_mFourierBasis_repr_le r S) (by positivity)
  have hvS_H1 : ∀ S : Finset (Fin 3 → ℤ),
      let vS := faddeevQuasi3D ζ b L_tor r S
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤ W_bd := by
    intro S vS
    have hvS_cd : ContDiff ℝ 2 vS := (contDiff_faddeevQuasi3D ζ b L_tor r S).of_le (by simp)
    have hvS_pt : ∀ x ∈ boxSetND e3 L,
        ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2 ≤
          2 * E_β ^ 2 * ((1 + 4 * |β| ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
            ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := fun x hx =>
      nms_faddeevQuasi3D_pt_v_bound hL hcdot him L_tor r S hx
    have hdrS_L2 : ∑ j : Fin 3,
        ∫ x in boxSetND e3 L, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2 ≤
          L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (M₀ * (1 + ‖r‖)) ^ 2 := by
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
          (nms_cont_finset_sum_sec3 S fun n _ =>
            continuous_const.mul (contDiff_shiftedMode b L_tor n).continuous).norm.pow 2
        have hbox_int : IntegrableOn _ (boxSet b L_tor) volume :=
          nms_integrableOn_boxSet_of_continuous b hL_tor hcont
        calc ∫ x in boxSetND e3 L, _
            ≤ ∫ x in boxSet b L_tor, _ :=
              setIntegral_mono_set hbox_int (Eventually.of_forall fun _ => sq_nonneg _) hsub_ae
          _ = L_tor ^ 3 * ∑ n ∈ S,
                ‖Complex.I * (shiftedFreq L_tor n j : ℂ) *
                  (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 :=
              integral_boxSet_norm_sq_sum_shiftedMode b hL_tor _ S
          _ = L_tor ^ 3 * ∑ n ∈ S,
                shiftedFreq L_tor n j ^ 2 *
                  ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 := by
              congr 1
              refine Finset.sum_congr rfl fun n _ => ?_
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
            congr 1
            refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
        _ ≤ L_tor ^ 3 * ∑ n ∈ S, (L_tor + 1 / (2 * s)) ^ 2 *
              ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
            rw [hrepr_r n, norm_mul, norm_inv, mul_pow, inv_pow]
            have hrat := faddeevEigG_freq_ratio_le hcdot hadm hL_tor n
            have hrat_sq : (∑ j : Fin 3, shiftedFreq L_tor n j ^ 2) /
                ‖faddeevEigG ζ b L_tor n‖ ^ 2 ≤ (L_tor + 1 / (2 * s)) ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hrat 2
              rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
              exact h1
            have hrew : (∑ j : Fin 3, shiftedFreq L_tor n j ^ 2) *
                ((‖faddeevEigG ζ b L_tor n‖ ^ 2)⁻¹ *
                  ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2) =
                ((∑ j : Fin 3, shiftedFreq L_tor n j ^ 2) / ‖faddeevEigG ζ b L_tor n‖ ^ 2) *
                  ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2 := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hrat_sq (sq_nonneg _)
        _ = L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 *
              ∑ n ∈ S, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring
        _ ≤ L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * ‖f‖ ^ 2 := by
            gcongr; exact sum_sq_norm_mFourierBasis_repr_le f S
        _ ≤ L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (M₀ * (1 + ‖r‖)) ^ 2 := by
            gcongr
    have hvol_box : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
      have hmv := volume_boxSetND e3 hL
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hmv,
        ENNReal.toReal_ofReal (by positivity)]
    have hv_cont : Continuous (fun x => ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) :=
      (hvS_cd.continuous.norm.pow 2).add (nms_cont_finset_sum_sec3 _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hvS_cd.continuous_fderiv (by simp))).norm.pow 2)
    have hrS_cont : Continuous (fun x => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) :=
      (contDiff_faddeevRemTrunc b L_tor r S).continuous.norm.pow 2
    have hdrS_cont : ∀ j : Fin 3,
        Continuous (fun x => ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := fun j =>
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        ((contDiff_faddeevRemTrunc b L_tor r S).continuous_fderiv (by simp))).norm.pow 2
    have hterm1_c : Continuous
        (fun x => (1 + 4 * |β| ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)) :=
      continuous_const.mul (continuous_const.add hrS_cont)
    have hterm2_c : Continuous
        (fun x => ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) :=
      nms_cont_finset_sum_sec3 _ fun j _ => hdrS_cont j
    have hbig_c : Continuous (fun x => 2 * E_β ^ 2 *
        ((1 + 4 * |β| ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
          ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2)) :=
      continuous_const.mul (hterm1_c.add hterm2_c)
    have hint_le : ∫ x in boxSetND e3 L, (‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤
        2 * E_β ^ 2 * ((1 + 4 * |β| ^ 2) * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2) +
          L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (M₀ * (1 + ‖r‖)) ^ 2) := by
      calc ∫ x in boxSetND e3 L, (‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2)
          ≤ ∫ x in boxSetND e3 L, 2 * E_β ^ 2 *
              ((1 + 4 * |β| ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
                ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) :=
            setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L hv_cont)
              (integrableOn_boxSetND_of_continuousR e3 L hbig_c) hX hvS_pt
        _ = 2 * E_β ^ 2 *
              ((1 + 4 * |β| ^ 2) * (L ^ 3 +
                  ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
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
              nms_integral_finset_sum_loc _ fun j _ =>
                integrableOn_boxSetND_of_continuousR e3 L (hdrS_cont j)]
        _ ≤ 2 * E_β ^ 2 * ((1 + 4 * |β| ^ 2) * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2) +
              L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (M₀ * (1 + ‖r‖)) ^ 2) := by
            have h1 := hrS_L2 S
            have h2 := hdrS_L2
            have hE : 0 ≤ 2 * E_β ^ 2 := by positivity
            have hB : 0 ≤ 1 + 4 * |β| ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hB) h2) hE
    exact Real.sqrt_le_sqrt hint_le
  have hres_tendsto : Tendsto (fun S : Finset (Fin 3 → ℤ) =>
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖-laplacian (faddeevQuasi3D ζ b L_tor r S) x +
          (q x : ℂ) * faddeevQuasi3D ζ b L_tor r S x‖ ^ 2))
      atTop (𝓝 0) := by
    let PS : L2Torus3 → Finset (Fin 3 → ℤ) → L2Torus3 := fun g S =>
      ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) •
        UnitAddTorus.mFourierBasis (d := Fin 3) n
    have hPS_tendsto : ∀ g : L2Torus3, Tendsto (fun S => ‖PS g S - g‖) atTop (𝓝 0) := fun g =>
      tendsto_iff_norm_sub_tendsto_zero.mp ((UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr g)
    have hf_ae : (f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
        fun τ => torusContrastFun 1 (-qInf) b L_tor τ * r τ +
          conj (halfPhase b L_tor (torusToBox b L_tor τ)) *
            torusContrastFun 1 (-qInf) b L_tor τ := by
      have hadd := Lp.coeFn_add (torusContrastMulCLM 1 hX (-qInf) b hL_tor r)
        (torusSource 1 hX (-qInf) b hL_tor)
      have hmul := torusContrastMulCLM_coeFn 1 hX (-qInf) b hL_tor r
      have hsrc : (torusSource 1 hX (-qInf) b hL_tor : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
          fun τ => conj (halfPhase b L_tor (torusToBox b L_tor τ)) *
            torusContrastFun 1 (-qInf) b L_tor τ := by
        unfold torusSource; exact MemLp.coeFn_toLp _
      filter_upwards [hadd, hmul, hsrc] with τ h1 h2 h3
      simp only [f, Pi.add_apply] at h1 ⊢
      rw [h1, h2, h3]
    have hq_torus_ae : ∀ᵐ τ ∂torusMeasure3,
        torusToBox b L_tor τ ∈ boxSetND e3 L →
          torusContrastFun 1 (-qInf) b L_tor τ = -((q (torusToBox b L_tor τ) : ℂ)) := by
      have hq_ae : ∀ᵐ x ∂((volume : Measure R3).restrict (boxSetND e3 L)),
          ((-qInf : LInfR3 (boxSetND e3 L)) : R3 → ℂ) x = -(q x : ℂ) := by
        filter_upwards [Lp.coeFn_neg qInf, MemLp.coeFn_toLp (f := fun x =>
          (boxSetND e3 L).indicator (fun y => (q y : ℂ)) x) _,
          ae_restrict_mem hX] with x h1 h2 hx
        simp only [Pi.neg_apply] at h1
        rw [h1, h2, Set.indicator_of_mem hx]
      have hq_box_ae : ∀ᵐ x ∂((volume : Measure R3).restrict (boxSet b L_tor)),
          x ∈ boxSetND e3 L →
            ((-qInf : LInfR3 (boxSetND e3 L)) : R3 → ℂ) x = -(q x : ℂ) := by
        rw [ae_restrict_iff' (measurableSet_boxSet b L_tor)]
        have h1 := (ae_restrict_iff' hX).mp hq_ae
        filter_upwards [h1] with x hx _ hmem
        exact hx hmem
      have hmap_ae : ∀ᵐ x ∂(Measure.map (torusToBox b L_tor) torusMeasure3),
          x ∈ boxSetND e3 L →
            ((-qInf : LInfR3 (boxSetND e3 L)) : R3 → ℂ) x = -(q x : ℂ) := by
        rw [map_torusToBox_eq b hL_tor]
        exact Measure.ae_smul_measure hq_box_ae _
      have hpull := ae_of_ae_map (measurable_torusToBox b L_tor).aemeasurable hmap_ae
      filter_upwards [hpull] with τ hτ hmem
      unfold torusContrastFun
      rw [Set.indicator_of_mem hmem, hτ hmem]; simp
    have hbound_S : ∀ S : Finset (Fin 3 → ℤ),
        ∫ x in boxSetND e3 L,
          ‖-laplacian (faddeevQuasi3D ζ b L_tor r S) x +
            (q x : ℂ) * faddeevQuasi3D ζ b L_tor r S x‖ ^ 2 ≤
        2 * E_β ^ 2 * L_tor ^ 3 * (‖PS f S - f‖ ^ 2 + M₀ ^ 2 * ‖PS r S - r‖ ^ 2) := fun S => by
      set resS : R3 → ℂ := fun x =>
        -laplacian (faddeevQuasi3D ζ b L_tor r S) x +
          (q x : ℂ) * faddeevQuasi3D ζ b L_tor r S x
      have hres_cont : Continuous resS := by
        have hres_eq' : resS = fun x =>
            cgoPlaneWave ζ x * (∑ n ∈ S, (faddeevEigG ζ b L_tor n *
              (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x) +
            (q x : ℂ) * faddeevQuasi3D ζ b L_tor r S x :=
          funext fun x => by
            dsimp only [resS]; rw [neg_laplacian_faddeevQuasi3D hcdot b L_tor r S x]
        rw [hres_eq']
        exact ((contDiff_cgoPlaneWave ζ).continuous.mul (nms_cont_finset_sum_sec3 S fun n _ =>
          continuous_const.mul (contDiff_shiftedMode b L_tor n).continuous)).add
          (hqC_cont.mul (contDiff_faddeevQuasi3D ζ b L_tor r S).continuous)
      have hind_eq : ∫ x in boxSetND e3 L, ‖resS x‖ ^ 2 =
          ∫ x in boxSet b L_tor, (boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2) x := by
        rw [setIntegral_indicator hX, Set.inter_eq_right.mpr hsub_box]
      have hmeas_ind : AEStronglyMeasurable
          ((boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2))
          ((volume : Measure R3).restrict (boxSet b L_tor)) :=
        (hres_cont.norm.pow 2).aestronglyMeasurable.indicator hX
      have htor_eq := integral_torusToBox b hL_tor hmeas_ind
      have hPS_ae : ∀ g : L2Torus3,
          (PS g S : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
            fun τ => ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) *
              UnitAddTorus.mFourier n τ := fun g => by
        have h1 := nms_Lp_coeFn_finset_sum S (fun n =>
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
        have hall := (ae_ball_iff S.countable_toSet).mpr h2
        filter_upwards [h1, hall] with τ ha hb
        rw [ha]; exact Finset.sum_congr rfl fun n hn => hb n hn
      have hpt_torus : ∀ᵐ τ ∂torusMeasure3,
          (boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2) (torusToBox b L_tor τ) ≤
            2 * E_β ^ 2 * (‖(PS f S - f : L2Torus3) τ‖ ^ 2 +
              M₀ ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2) := by
        filter_upwards [hf_ae, hq_torus_ae, hPS_ae f, hPS_ae r,
          Lp.coeFn_sub (PS f S) f, Lp.coeFn_sub (PS r S) r] with τ hfτ hqτ hPfτ hPrτ hsubf hsubr
        by_cases hmem : torusToBox b L_tor τ ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hmem]
          set x := torusToBox b L_tor τ
          have hpw : ‖cgoPlaneWave ζ x‖ ^ 2 ≤ E_β ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_cgoPlaneWave_le_on_boxSetND hL him hmem) 2
          have hhp_mul : halfPhase b L_tor x * conj (halfPhase b L_tor x) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_halfPhase]; norm_num
          have hlam_ne : ∀ n : Fin 3 → ℤ, faddeevEigG ζ b L_tor n ≠ 0 := fun n => by
            have hge := norm_faddeevEigG_ge hadm hL_tor n
            have hpos : 0 < 2 * Real.pi * s / L_tor := by positivity
            exact norm_ne_zero_iff.mp (lt_of_lt_of_le hpos hge).ne'
          have hlap_val : -laplacian (faddeevQuasi3D ζ b L_tor r S) x =
              cgoPlaneWave ζ x * halfPhase b L_tor x * (PS f S : UnitAddTorus (Fin 3) → ℂ) τ := by
            rw [neg_laplacian_faddeevQuasi3D hcdot b L_tor r S x, hPfτ, mul_assoc]
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [hrepr_r n, ← mul_assoc, mul_inv_cancel₀ (hlam_ne n), one_mul,
              ← halfPhase_mul_mFourier_eq_shiftedMode b hL_tor n τ]; ring
          have hrem_val : faddeevRemTrunc b L_tor r S x =
              halfPhase b L_tor x * (PS r S : UnitAddTorus (Fin 3) → ℂ) τ := by
            unfold faddeevRemTrunc; rw [hPrτ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← halfPhase_mul_mFourier_eq_shiftedMode b hL_tor n τ]; ring
          have hf_val : halfPhase b L_tor x * (f : UnitAddTorus (Fin 3) → ℂ) τ =
              -(q x : ℂ) * (1 + halfPhase b L_tor x * r τ) := by
            rw [hfτ, hqτ hmem]
            linear_combination (-(q x : ℂ)) * hhp_mul
          have hres_eq : resS x =
              cgoPlaneWave ζ x * halfPhase b L_tor x *
                ((PS f S - f : L2Torus3) τ + (q x : ℂ) * (PS r S - r : L2Torus3) τ) := by
            dsimp only [resS, faddeevQuasi3D]
            rw [hlap_val, hrem_val, hsubf, hsubr]
            simp only [Pi.sub_apply]
            linear_combination (cgoPlaneWave ζ x) * hf_val
          rw [hres_eq, norm_mul, norm_mul, norm_halfPhase, mul_one, mul_pow]
          have h2ab : ∀ a c : ℂ, ‖a + c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := fun a c => by
            have ht := norm_add_le a c
            have h1 : ‖a + c‖ ^ 2 ≤ (‖a‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
            nlinarith [sq_nonneg (‖a‖ - ‖c‖)]
          have hsum_le := h2ab ((PS f S - f : L2Torus3) τ)
            ((q x : ℂ) * (PS r S - r : L2Torus3) τ)
          rw [norm_mul, mul_pow] at hsum_le
          have hq_sq : ‖(q x : ℂ)‖ ^ 2 ≤ M₀ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hqC_bd x hmem) 2
          have hinner : ‖(PS f S - f : L2Torus3) τ +
                (q x : ℂ) * (PS r S - r : L2Torus3) τ‖ ^ 2 ≤
              2 * (‖(PS f S - f : L2Torus3) τ‖ ^ 2 + M₀ ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2) := by
            have hmq := mul_le_mul_of_nonneg_right hq_sq (sq_nonneg ‖(PS r S - r : L2Torus3) τ‖)
            linarith
          calc ‖cgoPlaneWave ζ x‖ ^ 2 * ‖(PS f S - f : L2Torus3) τ +
                  (q x : ℂ) * (PS r S - r : L2Torus3) τ‖ ^ 2
              ≤ E_β ^ 2 * (2 * (‖(PS f S - f : L2Torus3) τ‖ ^ 2 +
                  M₀ ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2)) :=
                mul_le_mul hpw hinner (sq_nonneg _) (sq_nonneg _)
            _ = _ := by ring
        · rw [Set.indicator_of_notMem hmem]; positivity
      have hint_lhs : Integrable (fun τ =>
          (boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2)
            (torusToBox b L_tor τ)) torusMeasure3 := by
        have hbox_int : IntegrableOn ((boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2))
            (boxSet b L_tor) volume := by
          have hres2_c : Continuous (fun x => ‖resS x‖ ^ 2) := hres_cont.norm.pow 2
          rw [IntegrableOn, integrable_indicator_iff hX, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub_box]
          exact integrableOn_boxSetND_of_continuousR e3 L hres2_c
        have hmap_int : Integrable ((boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2))
            (Measure.map (torusToBox b L_tor) torusMeasure3) := by
          rw [map_torusToBox_eq b hL_tor]
          exact hbox_int.smul_measure ENNReal.ofReal_ne_top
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
          dsimp only
          rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : (inner ℂ g g).re = ‖g‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
            Complex.ofReal_re]
        simpa only [Complex.ofReal_re, h2] using congrArg Complex.re h1
      have htor_le : ∫ τ, (boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2) (torusToBox b L_tor τ)
            ∂torusMeasure3 ≤
          2 * E_β ^ 2 * (‖PS f S - f‖ ^ 2 + M₀ ^ 2 * ‖PS r S - r‖ ^ 2) := by
        calc ∫ τ, (boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2) (torusToBox b L_tor τ)
              ∂torusMeasure3
            ≤ ∫ τ, 2 * E_β ^ 2 * (‖(PS f S - f : L2Torus3) τ‖ ^ 2 +
                M₀ ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2) ∂torusMeasure3 :=
              integral_mono_ae hint_lhs
                (((hint_sq (PS f S - f)).add ((hint_sq (PS r S - r)).const_mul _)).const_mul _)
                hpt_torus
          _ = 2 * E_β ^ 2 * (∫ τ, ‖(PS f S - f : L2Torus3) τ‖ ^ 2 ∂torusMeasure3 +
                M₀ ^ 2 * ∫ τ, ‖(PS r S - r : L2Torus3) τ‖ ^ 2 ∂torusMeasure3) := by
              rw [integral_const_mul, integral_add (hint_sq _) ((hint_sq _).const_mul _),
                integral_const_mul]
          _ = 2 * E_β ^ 2 * (‖PS f S - f‖ ^ 2 + M₀ ^ 2 * ‖PS r S - r‖ ^ 2) := by
              rw [hnorm_sq_int, hnorm_sq_int]
      have hL3 : L_tor ^ 3 ≠ 0 := (pow_pos hL_tor 3).ne'
      rw [hind_eq]
      calc ∫ x in boxSet b L_tor, (boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2) x
          = L_tor ^ 3 * ((L_tor ^ 3)⁻¹ *
              ∫ x in boxSet b L_tor, (boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2) x) := by
            field_simp [hL3]
        _ = L_tor ^ 3 * ∫ τ, (boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2)
              (torusToBox b L_tor τ) ∂torusMeasure3 := by
            congr 1; rw [← smul_eq_mul, ← htor_eq]
        _ ≤ L_tor ^ 3 * (2 * E_β ^ 2 * (‖PS f S - f‖ ^ 2 + M₀ ^ 2 * ‖PS r S - r‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htor_le (by positivity)
        _ = _ := by ring
    have hrhs_tendsto : Tendsto (fun S : Finset (Fin 3 → ℤ) =>
        Real.sqrt (2 * E_β ^ 2 * L_tor ^ 3 * (‖PS f S - f‖ ^ 2 + M₀ ^ 2 * ‖PS r S - r‖ ^ 2)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun S => ‖PS f S - f‖ ^ 2) atTop (𝓝 0) := by
        simpa using (hPS_tendsto f).pow 2
      have h2 : Tendsto (fun S => M₀ ^ 2 * ‖PS r S - r‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((hPS_tendsto r).pow 2).const_mul (M₀ ^ 2)
      have h3 : Tendsto (fun S => 2 * E_β ^ 2 * L_tor ^ 3 *
          (‖PS f S - f‖ ^ 2 + M₀ ^ 2 * ‖PS r S - r‖ ^ 2)) atTop (𝓝 0) := by
        simpa using (h1.add h2).const_mul (2 * E_β ^ 2 * L_tor ^ 3)
      have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
      rw [Real.sqrt_zero] at h4; exact h4
    exact squeeze_zero (fun S => Real.sqrt_nonneg _)
      (fun S => Real.sqrt_le_sqrt (hbound_S S)) hrhs_tendsto
  exact ⟨hr_bd, hrS_L2, hvS_H1, hres_tendsto⟩

/-! ### Section 3.2: Nonlinear Curl-Free Fourier Bound, Uniqueness & Log Stability -/

/-- **Nonlinear Curl-Free Magnetic Calderón Fourier Ball Bound (Zero Smallness!):**
For ANY two curl-free `C²` magnetic potentials `A₁, A₂` vanishing outside `(-L/2, L/2)³`, ANY two
continuous coercive electric potentials `q₁, q₂` with `|q_j| ≤ M_q`, `q_min ≤ q_j`, and
`M_Aj² - q_min < 6 / L²`, ANY weak `H¹` nonlinear magnetic DtN bound `δ ≥ 0`, ANY frequency
`ξ ∈ ℝ³`, and ANY `s > 2 L M_q / π` (`β = √(s² + ‖ξ‖² / 4)`):
`‖boxFourier3D L (q₁ - q₂) (-ξ)‖ ≤ 2 δ W_max(β, s)² + 56 L⁴ M_q² / (π s)`,
where `W_max` is INDEPENDENT of `M_A1, M_A2`! -/
theorem nonlinear_curlFree_magSchrod_fourier_bound_3D {L M_A1 M_A2 M_q q_min δ s : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q) (hδ : 0 ≤ δ)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hA₁_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = 0)
    (hA₂_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₂ x = 0)
    (hcurl₁ : ∀ x ∈ closedBox3 L, curl3D A₁ x = 0)
    (hcurl₂ : ∀ x ∈ closedBox3 L, curl3D A₂ x = 0)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ)
    (ξ : R3) (hs : 0 < s) (hs_big : 2 * L * M_q / Real.pi < s) :
    let β : ℝ := Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * β)
    let W_max : ℝ := Real.sqrt (2 * E_β ^ 2 *
      ((1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
        (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2))
    ‖boxFourier3D L (fun x => q₁ x - q₂ x) ξ‖ ≤
      2 * δ * W_max ^ 2 + 56 * L ^ 4 * M_q ^ 2 / (Real.pi * s) := by
  intro β E_β W_max
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hsub_cl : ∀ x ∈ boxSetND e3 L, x ∈ closedBox3 L :=
    fun _ hx => boxSetND_subset_closedBox3 L hx
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hsβ : s ≤ β := by
    rw [← Real.sqrt_sq hs.le]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])
  have hs_half : L * M_q / Real.pi < s := by
    have hnn : 0 ≤ L * M_q / Real.pi := by positivity
    have h2 : 2 * L * M_q / Real.pi = 2 * (L * M_q / Real.pi) := by ring
    linarith
  have hcdot1 : cdot (cgoVec1Neg ξ 0 s) (cgoVec1Neg ξ 0 s) = 0 := by
    simpa using cdot_cgoVec1Neg_self ξ 0 s
  have hcdot2 : cdot (cgoVec2 ξ 0 s) (cgoVec2 ξ 0 s) = 0 := by
    simpa using cdot_cgoVec2_self ξ 0 s
  have him1 : (cgoVec1Neg ξ 0 s).im = (-β) • cgoFrame ξ 2 := by
    simp [cgoVec1Neg, negVec, cgoVec1, cgoBeta, β, neg_smul]
  have him2 : (cgoVec2 ξ 0 s).im = β • cgoFrame ξ 2 := rfl
  have hQ1 := faddeevQuasi3D_scalar_uniform_H1_and_residual hL hMq hq₁_c
    (fun x hx => hq₁_b x (hsub_cl x hx)) hcdot1 hs him1
    (by rw [abs_neg, abs_of_pos hβ_pos]; exact hsβ) hs_half
  have hQ2 := faddeevQuasi3D_scalar_uniform_H1_and_residual hL hMq hq₂_c
    (fun x hx => hq₂_b x (hsub_cl x hx)) hcdot2 hs him2
    (by rw [abs_of_pos hβ_pos]; exact hsβ) hs_half
  set L_tor : ℝ := 2 * L
  have hL_tor : 0 < L_tor := by positivity
  set hadm1 : FaddeevAdmissible (cgoVec1Neg ξ 0 s) (cgoFrame ξ) s :=
    ⟨hs, -β, him1, by rw [abs_neg, abs_of_pos hβ_pos]; exact hsβ⟩
  set hadm2 : FaddeevAdmissible (cgoVec2 ξ 0 s) (cgoFrame ξ) s :=
    ⟨hs, β, him2, by rw [abs_of_pos hβ_pos]; exact hsβ⟩
  set qInf1 : LInfR3 (boxSetND e3 L) :=
    MemLp.toLp (fun x => (boxSetND e3 L).indicator (fun y => (q₁ y : ℂ)) x)
      (MemLp.of_bound
        ((Complex.continuous_ofReal.comp hq₁_c).aestronglyMeasurable.indicator hX)
        M_q (Eventually.of_forall fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · simp only [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
            exact hq₁_b x (hsub_cl x hx)
          · simp only [Set.indicator_of_notMem hx, norm_zero]; exact hMq))
  set qInf2 : LInfR3 (boxSetND e3 L) :=
    MemLp.toLp (fun x => (boxSetND e3 L).indicator (fun y => (q₂ y : ℂ)) x)
      (MemLp.of_bound
        ((Complex.continuous_ofReal.comp hq₂_c).aestronglyMeasurable.indicator hX)
        M_q (Eventually.of_forall fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · simp only [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
            exact hq₂_b x (hsub_cl x hx)
          · simp only [Set.indicator_of_notMem hx, norm_zero]; exact hMq))
  set r₁ : L2Torus3 := cgoRemainderG (cgoVec1Neg ξ 0 s) (cgoFrame ξ) 1 hX (-qInf1) hadm1 hL_tor
  set r₂ : L2Torus3 := cgoRemainderG (cgoVec2 ξ 0 s) (cgoFrame ξ) 1 hX (-qInf2) hadm2 hL_tor
  have hden_ge : Real.pi * s ≤ 2 * Real.pi * s - L_tor * M_q := by
    have h1 := (div_lt_iff₀ Real.pi_pos).mp hs_big
    dsimp only [L_tor]; linarith
  have hr_small : ∀ (u : L2Torus3), ‖u‖ ≤ L_tor * M_q / (2 * Real.pi * s - L_tor * M_q) →
      ‖u‖ ≤ 2 * L * M_q / (Real.pi * s) ∧ ‖u‖ ≤ 1 := fun u hu => by
    have h1 : ‖u‖ ≤ 2 * L * M_q / (Real.pi * s) :=
      hu.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
    have h2 : 2 * L * M_q / (Real.pi * s) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h3 := (div_lt_iff₀ Real.pi_pos).mp hs_big; linarith
    exact ⟨h1, h1.trans h2⟩
  obtain ⟨hr1_le, hr1_1⟩ := hr_small r₁ hQ1.1
  obtain ⟨hr2_le, hr2_1⟩ := hr_small r₂ hQ2.1
  have hW1_le : ∀ S : Finset (Fin 3 → ℤ),
      let vS := faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤ W_max := fun S => by
    have h := hQ1.2.2.1 S
    refine h.trans (Real.sqrt_le_sqrt ?_)
    have habs : |-β| = β := by rw [abs_neg, abs_of_pos hβ_pos]
    simp only [habs]
    have h1 : ‖r₁‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr1_1 2
    have h2 : (M_q * (1 + ‖r₁‖)) ^ 2 ≤ (M_q * 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    gcongr
  have hW2_le : ∀ S : Finset (Fin 3 → ℤ),
      let vS := faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) ≤ W_max := fun S => by
    have h := hQ2.2.2.1 S
    refine h.trans (Real.sqrt_le_sqrt ?_)
    have habs : |β| = β := abs_of_pos hβ_pos
    simp only [habs]
    have h1 : ‖r₂‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr2_1 2
    have h2 : (M_q * (1 + ‖r₂‖)) ^ 2 ≤ (M_q * 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    gcongr
  have hcoerc0 : (0 : ℝ) ^ 2 - q_min < 6 / L ^ 2 := by nlinarith [sq_nonneg M_A1]
  have hα0_pos : 0 < magCoercConst L 0 q_min := magCoercConst_pos hL hcoerc0
  set C₀ : ℝ := 1 / magCoercConst L 0 q_min
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hW_max_nn : 0 ≤ W_max := Real.sqrt_nonneg _
  have hstep_S : ∀ S : Finset (Fin 3 → ℤ),
      let v₁ := faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S
      let v₂ := faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S
      let R₁ := Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₁ x + (q₁ x : ℂ) * v₁ x‖ ^ 2)
      let R₂ := Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₂ x + (q₂ x : ℂ) * v₂ x‖ ^ 2)
      ‖boxFourier3D L (fun x => q₁ x - q₂ x) ξ‖ ≤
        2 * δ * W_max ^ 2 + 56 * L ^ 4 * M_q ^ 2 / (Real.pi * s) +
          2 * M_q * (C₀ * W_max * (R₁ + R₂) + C₀ ^ 2 * (R₁ * R₂)) := by
    intro S v₁ v₂ R₁ R₂
    have hv1_cd : ContDiff ℝ 2 v₁ :=
      (contDiff_faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S).of_le (by simp)
    have hv2_cd : ContDiff ℝ 2 v₂ :=
      (contDiff_faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S).of_le (by simp)
    set w₂ : R3 → ℂ := fun x => conj (v₂ x)
    have hw2_cd : ContDiff ℝ 2 w₂ :=
      (Complex.conjCLE.toContinuousLinearMap).contDiff.comp hv2_cd
    have hal := weakMagSchrod_curlFree_complex_alessandrini_quasimode_3D hL hMA1 hMA2 hMq
      hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_b hA₂_b hA₁_supp hA₂_supp hcurl₁ hcurl₂
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn hv1_cd hw2_cd
    have hconj_eq : (∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * conj (w₂ x)) =
        ∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * v₂ x :=
      setIntegral_congr_fun hX fun x _ => by dsimp only [w₂]; rw [starRingEnd_self_apply]
    have hg_norm : ‖embH1Mag L hL (fun x => (v₁ x).re) (fun x => (v₁ x).im)
          ((Complex.reCLM.contDiff.comp hv1_cd).of_le (by norm_num))
          ((Complex.imCLM.contDiff.comp hv1_cd).of_le (by norm_num))‖ ≤ W_max := by
      rw [nms_norm_embH1Mag_eq hL (hv1_cd.of_le (by norm_num))]
      exact hW1_le S
    have hh_norm : ‖embH1Mag L hL (fun x => (w₂ x).re) (fun x => (w₂ x).im)
          ((Complex.reCLM.contDiff.comp hw2_cd).of_le (by norm_num))
          ((Complex.imCLM.contDiff.comp hw2_cd).of_le (by norm_num))‖ ≤ W_max := by
      rw [nms_norm_embH1Mag_eq hL (hw2_cd.of_le (by norm_num))]
      have hcongr : (∫ x in boxSetND e3 L,
            ‖w₂ x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w₂ x‖ ^ 2) =
          ∫ x in boxSetND e3 L, ‖v₂ x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j v₂ x‖ ^ 2 :=
        setIntegral_congr_fun hX fun x _ => nms_conj_H1_norm_sq (hv2_cd.of_le (by norm_num)) x
      rw [hcongr]; exact hW2_le S
    have hE1_eq : (1 / magCoercConst L 0 q_min) *
        Real.sqrt (∫ x in boxSetND e3 L,
          (magSchrodOpRe (fun _ => 0) q₁ (fun x => (v₁ x).re) (fun x => (v₁ x).im) x) ^ 2 +
            (magSchrodOpIm (fun _ => 0) q₁ (fun x => (v₁ x).re) (fun x => (v₁ x).im) x) ^ 2) =
        C₀ * R₁ := by
      dsimp only [C₀, R₁]; congr 2
      exact setIntegral_congr_fun hX fun x _ => nms_zeroA_magSchrodOp_norm_sq hv1_cd x
    have hE2_eq : (1 / magCoercConst L 0 q_min) *
        Real.sqrt (∫ x in boxSetND e3 L,
          (magSchrodOpRe (fun _ => 0) q₂ (fun x => (w₂ x).re) (fun x => (w₂ x).im) x) ^ 2 +
            (magSchrodOpIm (fun _ => 0) q₂ (fun x => (w₂ x).re) (fun x => (w₂ x).im) x) ^ 2) =
        C₀ * R₂ := by
      dsimp only [C₀, R₂]; congr 2
      refine setIntegral_congr_fun hX fun x _ => ?_
      rw [nms_zeroA_magSchrodOp_norm_sq hw2_cd x]
      exact nms_conj_schrod_res_norm_sq hv2_cd x
    have hal_le : ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * v₂ x‖ ≤
        2 * δ * W_max ^ 2 + 2 * M_q * (C₀ * W_max * (R₁ + R₂) + C₀ ^ 2 * (R₁ * R₂)) := by
      dsimp only at hal
      rw [hconj_eq, hE1_eq, hE2_eq] at hal
      set G := ‖embH1Mag L hL (fun x => (v₁ x).re) (fun x => (v₁ x).im)
        ((Complex.reCLM.contDiff.comp hv1_cd).of_le (by norm_num))
        ((Complex.imCLM.contDiff.comp hv1_cd).of_le (by norm_num))‖
      set H := ‖embH1Mag L hL (fun x => (w₂ x).re) (fun x => (w₂ x).im)
        ((Complex.reCLM.contDiff.comp hw2_cd).of_le (by norm_num))
        ((Complex.imCLM.contDiff.comp hw2_cd).of_le (by norm_num))‖
      have hG_nn : 0 ≤ G := norm_nonneg _
      have hH_nn : 0 ≤ H := norm_nonneg _
      have hR1_nn : 0 ≤ R₁ := Real.sqrt_nonneg _
      have hR2_nn : 0 ≤ R₂ := Real.sqrt_nonneg _
      have hGH : G * H ≤ W_max ^ 2 := by
        rw [sq]; exact mul_le_mul hg_norm hh_norm hH_nn hW_max_nn
      have hmid : C₀ * R₁ * H + G * (C₀ * R₂) + C₀ * R₁ * (C₀ * R₂) ≤
          C₀ * W_max * (R₁ + R₂) + C₀ ^ 2 * (R₁ * R₂) := by
        have h1 : C₀ * R₁ * H ≤ C₀ * R₁ * W_max :=
          mul_le_mul_of_nonneg_left hh_norm (by positivity)
        have h2 : G * (C₀ * R₂) ≤ W_max * (C₀ * R₂) :=
          mul_le_mul_of_nonneg_right hg_norm (by positivity)
        linarith
      calc ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * v₂ x‖
          ≤ 2 * δ * G * H + 2 * M_q * (C₀ * R₁ * H + G * (C₀ * R₂) + C₀ * R₁ * (C₀ * R₂)) := hal
        _ = 2 * δ * (G * H) + 2 * M_q * (C₀ * R₁ * H + G * (C₀ * R₂) + C₀ * R₁ * (C₀ * R₂)) := by
            ring
        _ ≤ 2 * δ * W_max ^ 2 +
              2 * M_q * (C₀ * W_max * (R₁ + R₂) + C₀ ^ 2 * (R₁ * R₂)) := by
            gcongr
    -- Split `v₁ x * v₂ x = e^{-i⟪ξ, x⟫} * (1 + r1S x + r2S x + r1S x * r2S x)`:
    set r1S := faddeevRemTrunc (cgoFrame ξ) L_tor r₁ S
    set r2S := faddeevRemTrunc (cgoFrame ξ) L_tor r₂ S
    have hqdiff_c : Continuous (fun x => ((q₁ x - q₂ x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hq₁_c.sub hq₂_c)
    have hr1S_c : Continuous r1S := (contDiff_faddeevRemTrunc (cgoFrame ξ) L_tor r₁ S).continuous
    have hr2S_c : Continuous r2S := (contDiff_faddeevRemTrunc (cgoFrame ξ) L_tor r₂ S).continuous
    have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have hprod_pw : ∀ x : R3,
        ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * v₂ x =
          Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) +
          Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) *
            (r1S x + r2S x + r1S x * r2S x) := fun x => by
      have hpw_mul : cgoPlaneWave (cgoVec1Neg ξ 0 s) x * cgoPlaneWave (cgoVec2 ξ 0 s) x =
          Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) := by
        have h := cgoPlaneWave_cgoVec1Neg_mul_cgoVec2 ξ 0 s x
        simpa [inner_neg_left, Complex.ofReal_neg, mul_neg] using h
      dsimp only [v₁, v₂, faddeevQuasi3D, r1S, r2S]
      linear_combination ((q₁ x - q₂ x : ℝ) : ℂ) * (1 + r1S x) * (1 + r2S x) * hpw_mul
    have hint_main : IntegrableOn (fun x =>
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ))
        (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousC e3 L (hexp_c.mul hqdiff_c)
    have hint_rem : IntegrableOn (fun x =>
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) *
          (r1S x + r2S x + r1S x * r2S x))
        (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousC e3 L
        ((hexp_c.mul hqdiff_c).mul ((hr1S_c.add hr2S_c).add (hr1S_c.mul hr2S_c)))
    have hboxF_eq : boxFourier3D L (fun x => q₁ x - q₂ x) ξ =
        ∫ x in boxSetND e3 L,
          Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) := rfl
    have hsplit : ∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * v₂ x =
        boxFourier3D L (fun x => q₁ x - q₂ x) ξ +
        ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          ((q₁ x - q₂ x : ℝ) : ℂ) * (r1S x + r2S x + r1S x * r2S x) := by
      rw [hboxF_eq, ← integral_add hint_main hint_rem]
      exact setIntegral_congr_fun hX fun x _ => hprod_pw x
    have hvol : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL,
        ENNReal.toReal_ofReal (by positivity)]
    have hcs1 : ∀ (g : R3 → ℂ), Continuous g →
        ∫ x in boxSetND e3 L, ‖g x‖ ≤
          Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := fun g hg => by
      have hcs := sq_integral_mul_le_boxSetND e3 L
        (f := fun _ => (1 : ℝ)) continuous_const hg.norm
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
    have hsqrt_r1 : Real.sqrt (∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2) ≤
        Real.sqrt (L_tor ^ 3) * ‖r₁‖ := by
      calc Real.sqrt (∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2)
          ≤ Real.sqrt (L_tor ^ 3 * ‖r₁‖ ^ 2) := Real.sqrt_le_sqrt (hQ1.2.1 S)
        _ = Real.sqrt (L_tor ^ 3) * ‖r₁‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    have hsqrt_r2 : Real.sqrt (∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2) ≤
        Real.sqrt (L_tor ^ 3) * ‖r₂‖ := by
      calc Real.sqrt (∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2)
          ≤ Real.sqrt (L_tor ^ 3 * ‖r₂‖ ^ 2) := Real.sqrt_le_sqrt (hQ2.2.1 S)
        _ = Real.sqrt (L_tor ^ 3) * ‖r₂‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    have hLL : Real.sqrt (L ^ 3) * Real.sqrt (L_tor ^ 3) ≤ 3 * L ^ 3 := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : L ^ 3 * L_tor ^ 3 = 8 * (L ^ 3) ^ 2 := by dsimp only [L_tor]; ring
      rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
      have hsq8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right hsq8 (by positivity)
    have hrem_int : ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          ((q₁ x - q₂ x : ℝ) : ℂ) * (r1S x + r2S x + r1S x * r2S x)‖ ≤
        56 * L ^ 4 * M_q ^ 2 / (Real.pi * s) := by
      have hpt : ∀ x ∈ boxSetND e3 L,
          ‖Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * ((q₁ x - q₂ x : ℝ) : ℂ) *
            (r1S x + r2S x + r1S x * r2S x)‖ ≤
          2 * M_q * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) := fun x hx => by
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
        rw [he1, one_mul]
        exact mul_le_mul hqd htr (norm_nonneg _) (by positivity)
      calc ‖∫ x in boxSetND e3 L, _‖
          ≤ ∫ x in boxSetND e3 L, ‖Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
              ((q₁ x - q₂ x : ℝ) : ℂ) * (r1S x + r2S x + r1S x * r2S x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in boxSetND e3 L, 2 * M_q * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) :=
            setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR e3 L
                ((hexp_c.mul hqdiff_c).mul ((hr1S_c.add hr2S_c).add (hr1S_c.mul hr2S_c))).norm)
              (integrableOn_boxSetND_of_continuousR e3 L
                (continuous_const.mul ((hr1S_c.norm.add hr2S_c.norm).add
                  (hr1S_c.norm.mul hr2S_c.norm)))) hX hpt
        _ = 2 * M_q * ((∫ x in boxSetND e3 L, ‖r1S x‖) + (∫ x in boxSetND e3 L, ‖r2S x‖) +
              (∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖)) := by
            have hI12 : IntegrableOn (fun x => ‖r1S x‖ + ‖r2S x‖) (boxSetND e3 L) volume :=
              integrableOn_boxSetND_of_continuousR e3 L (hr1S_c.norm.add hr2S_c.norm)
            have hI3 : IntegrableOn (fun x => ‖r1S x‖ * ‖r2S x‖) (boxSetND e3 L) volume :=
              integrableOn_boxSetND_of_continuousR e3 L (hr1S_c.norm.mul hr2S_c.norm)
            rw [integral_const_mul, integral_add hI12 hI3,
              integral_add (integrableOn_boxSetND_of_continuousR e3 L hr1S_c.norm)
                (integrableOn_boxSetND_of_continuousR e3 L hr2S_c.norm)]
        _ ≤ 2 * M_q * (3 * L ^ 3 * ‖r₁‖ + 3 * L ^ 3 * ‖r₂‖ + L_tor ^ 3 * (‖r₁‖ * ‖r₂‖)) := by
            have hb1 : ∫ x in boxSetND e3 L, ‖r1S x‖ ≤ 3 * L ^ 3 * ‖r₁‖ :=
              calc ∫ x in boxSetND e3 L, ‖r1S x‖
                  ≤ Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2) :=
                    hcs1 r1S hr1S_c
                _ ≤ Real.sqrt (L ^ 3) * (Real.sqrt (L_tor ^ 3) * ‖r₁‖) := by gcongr
                _ = (Real.sqrt (L ^ 3) * Real.sqrt (L_tor ^ 3)) * ‖r₁‖ := by ring
                _ ≤ 3 * L ^ 3 * ‖r₁‖ := mul_le_mul_of_nonneg_right hLL (norm_nonneg _)
            have hb2 : ∫ x in boxSetND e3 L, ‖r2S x‖ ≤ 3 * L ^ 3 * ‖r₂‖ :=
              calc ∫ x in boxSetND e3 L, ‖r2S x‖
                  ≤ Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2) :=
                    hcs1 r2S hr2S_c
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
            exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb1 hb2) hb3) (by positivity)
        _ ≤ 2 * M_q * (3 * L ^ 3 * (2 * L * M_q / (Real.pi * s)) +
              3 * L ^ 3 * (2 * L * M_q / (Real.pi * s)) +
              8 * L ^ 3 * (2 * L * M_q / (Real.pi * s) * 1)) := by
            have hLtor3 : L_tor ^ 3 = 8 * L ^ 3 := by dsimp only [L_tor]; ring
            have hprod : ‖r₁‖ * ‖r₂‖ ≤ 2 * L * M_q / (Real.pi * s) * 1 :=
              mul_le_mul hr1_le hr2_1 (norm_nonneg _) (by positivity)
            rw [hLtor3]
            exact mul_le_mul_of_nonneg_left
              (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_left hr1_le (by positivity))
                  (mul_le_mul_of_nonneg_left hr2_le (by positivity)))
                (mul_le_mul_of_nonneg_left hprod (by positivity))) (by positivity)
        _ = 56 * L ^ 4 * M_q ^ 2 / (Real.pi * s) := by ring
    have htri : ‖boxFourier3D L (fun x => q₁ x - q₂ x) ξ‖ ≤
        ‖∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * v₂ x‖ +
        ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          ((q₁ x - q₂ x : ℝ) : ℂ) * (r1S x + r2S x + r1S x * r2S x)‖ := by
      have heq : boxFourier3D L (fun x => q₁ x - q₂ x) ξ =
          (∫ x in boxSetND e3 L, ((q₁ x - q₂ x : ℝ) : ℂ) * v₁ x * v₂ x) -
          (∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
            ((q₁ x - q₂ x : ℝ) : ℂ) * (r1S x + r2S x + r1S x * r2S x)) :=
        eq_sub_of_add_eq hsplit.symm
      rw [heq]; exact norm_sub_le _ _
    linarith
  -- Pass `S → atTop`: both residual terms converge to `0`!
  have hlim_rhs : Tendsto (fun S : Finset (Fin 3 → ℤ) =>
      let v₁ := faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S
      let v₂ := faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S
      let R₁ := Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₁ x + (q₁ x : ℂ) * v₁ x‖ ^ 2)
      let R₂ := Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₂ x + (q₂ x : ℂ) * v₂ x‖ ^ 2)
      2 * δ * W_max ^ 2 + 56 * L ^ 4 * M_q ^ 2 / (Real.pi * s) +
        2 * M_q * (C₀ * W_max * (R₁ + R₂) + C₀ ^ 2 * (R₁ * R₂)))
      atTop (𝓝 (2 * δ * W_max ^ 2 + 56 * L ^ 4 * M_q ^ 2 / (Real.pi * s))) := by
    have ht1 : Tendsto (fun S =>
        Real.sqrt (∫ x in boxSetND e3 L,
          ‖-laplacian (faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S) x +
            (q₁ x : ℂ) * faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S x‖ ^ 2))
        atTop (𝓝 0) := hQ1.2.2.2
    have ht2 : Tendsto (fun S =>
        Real.sqrt (∫ x in boxSetND e3 L,
          ‖-laplacian (faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S) x +
            (q₂ x : ℂ) * faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S x‖ ^ 2))
        atTop (𝓝 0) := hQ2.2.2.2
    have hsum : Tendsto (fun S =>
        2 * M_q * (C₀ * W_max *
            (Real.sqrt (∫ x in boxSetND e3 L,
              ‖-laplacian (faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S) x +
                (q₁ x : ℂ) * faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S x‖ ^ 2) +
             Real.sqrt (∫ x in boxSetND e3 L,
              ‖-laplacian (faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S) x +
                (q₂ x : ℂ) * faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S x‖ ^ 2)) +
          C₀ ^ 2 *
            (Real.sqrt (∫ x in boxSetND e3 L,
              ‖-laplacian (faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S) x +
                (q₁ x : ℂ) * faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S x‖ ^ 2) *
             Real.sqrt (∫ x in boxSetND e3 L,
              ‖-laplacian (faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S) x +
                (q₂ x : ℂ) * faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S x‖ ^ 2))))
        atTop (𝓝 0) := by
      have ha := ((ht1.add ht2).const_mul (C₀ * W_max))
      have hb := ((ht1.mul ht2).const_mul (C₀ ^ 2))
      simpa using (ha.add hb).const_mul (2 * M_q)
    simpa using tendsto_const_nhds.add hsum
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rhs hstep_S

/-- **Exact Nonlinear Uniqueness of Electric Potential `q` AND Exact `U(1)` Gauge Equivalence for
Curl-Free Magnetic Potentials in 3D (Zero Smallness!):**
If two curl-free `C²` magnetic potentials `A₁, A₂` vanishing outside `(-L/2, L/2)³` and two
continuous coercive electric potentials `q₁, q₂` produce IDENTICAL realizable weak `H¹` nonlinear
magnetic DtN maps `Λ_{A₁, q₁} = Λ_{A₂, q₂}`, then:
1. `q₁ x = q₂ x` for EVERY `x ∈ closedBox3 L`, AND
2. There exists a `C²` gauge `φ : R3 → ℝ` vanishing on `∂Q_L` with `A₂ = A₁ + ∇φ` everywhere! -/
theorem nonlinear_curlFree_magSchrod_uniqueness_3D {L M_A1 M_A2 M_q q_min : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hA₁_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = 0)
    (hA₂_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₂ x = 0)
    (hcurl₁ : ∀ x ∈ closedBox3 L, curl3D A₁ x = 0)
    (hcurl₂ : ∀ x ∈ closedBox3 L, curl3D A₂ x = 0)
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
  have hfq0 : ∀ ξ : R3, boxFourier3D L (fun x => q₁ x - q₂ x) ξ = 0 := fun ξ => by
    apply norm_le_zero_iff.mp
    by_contra hpos
    push Not at hpos
    set c : ℝ := ‖boxFourier3D L (fun x => q₁ x - q₂ x) ξ‖
    set s : ℝ := max (2 * L * M_q / Real.pi + 1) (112 * L ^ 4 * M_q ^ 2 / (Real.pi * c) + 1)
    have hs_pos : 0 < s := by
      have : 0 ≤ 2 * L * M_q / Real.pi := by positivity
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs_big : 2 * L * M_q / Real.pi < s :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hfb := nonlinear_curlFree_magSchrod_fourier_bound_3D hL hMA1 hMA2 hMq le_rfl
      hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_b hA₂_b hA₁_supp hA₂_supp hcurl₁ hcurl₂
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn0 ξ hs_pos hs_big
    simp only [mul_zero, zero_mul, zero_add] at hfb
    have hs_ge : 112 * L ^ 4 * M_q ^ 2 / (Real.pi * c) < s :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hlt : 56 * L ^ 4 * M_q ^ 2 / (Real.pi * s) < c := by
      rw [div_lt_iff₀ (by positivity)]
      have hc_pos : 0 < c := hpos
      have h1 := (div_lt_iff₀ (mul_pos Real.pi_pos hc_pos)).mp hs_ge
      have h2 : 0 ≤ 56 * L ^ 4 * M_q ^ 2 := by positivity
      linarith
    linarith
  have hq_eq : ∀ x ∈ closedBox3 L, q₁ x = q₂ x := fun x hx =>
    sub_eq_zero.mp (eq_zero_on_closedBox3_of_boxFourier_eq_zero hL
      (f := fun x => q₁ x - q₂ x) (hq₁_c.sub hq₂_c) (fun ξ => hfq0 (-ξ)) x hx)
  -- Gauge equivalence `A₂ = A₁ + ∇φ` via the exact 3D cube Poincaré lemma:
  let B : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₂ x - A₁ x
  have hB_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => B x j) := fun j => (hA₂_cd j).sub (hA₁_cd j)
  have hB_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → B x = 0 :=
    fun x hx => by dsimp only [B]; rw [hA₁_supp x hx, hA₂_supp x hx, sub_self]
  have hcurl_B : ∀ x ∈ closedBox3 L, curl3D B x = 0 := fun x hx => by
    have hlin : ∀ (j k : Fin 3), dirDerivR b3 j (fun y => B y k) x =
        dirDerivR b3 j (fun y => A₂ y k) x - dirDerivR b3 j (fun y => A₁ y k) x := fun j k => by
      unfold dirDerivR
      have hfd := ((hA₂_cd k).differentiable (by norm_num) x).hasFDerivAt.sub
        ((hA₁_cd k).differentiable (by norm_num) x).hasFDerivAt
      have hfun : (fun y => B y k) = (fun y => A₂ y k) - (fun y => A₁ y k) := rfl
      rw [hfun, hfd.fderiv]; simp
    have h1 := hcurl₁ x hx
    have h2 := hcurl₂ x hx
    ext i
    have hi1 := congrFun h1 i
    have hi2 := congrFun h2 i
    fin_cases i <;> simp only [curl3D, hlin, Pi.zero_apply] at hi1 hi2 ⊢ <;> linarith
  obtain ⟨hφ_cd, hφ_bdry, hφ_grad⟩ :=
    exists_zeroBdry_gauge_of_curl_eq hL hB_cd hB_supp hcurl_B
  refine ⟨hq_eq, cubePoincareGauge L B, hφ_cd, hφ_bdry, fun x => ?_⟩
  rw [hφ_grad x]; dsimp only [B]; exact (add_sub_cancel _ _).symm

private lemma nms_log_stab_asym_comb {L M_q K_W D_L t : ℝ} (_hL : 0 < L) (_hMq : 0 ≤ M_q)
    (hK : 0 ≤ K_W) (hDL : 0 < D_L) (ht_ge1 : 1 ≤ t) (hs_ge1 : 1 ≤ t / D_L) :
    let s := t / D_L
    let R_cut := s ^ (2 / 5 : ℝ)
    let ε_R := K_W * s ^ 2 * Real.exp (-t / 2) + 56 * L ^ 4 * M_q ^ 2 / (Real.pi * s)
    let C_asym := 384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ)) +
      (56 * L ^ 4 * M_q ^ 2 / Real.pi ^ (5 / 2 : ℝ) + 2 * M_q * Real.sqrt (L ^ 3)) *
        D_L ^ (2 / 5 : ℝ)
    ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_q * Real.sqrt (L ^ 3) / R_cut ≤
      C_asym * t ^ (-(2 / 5 : ℝ)) := by
  intro s R_cut ε_R C_asym
  have ht_pos : 0 < t := by linarith
  have hs_pos : 0 < s := div_pos ht_pos hDL
  have hR_pos : 0 < R_cut := Real.rpow_pos_of_pos hs_pos _
  have hRpi : (R_cut / Real.pi) ^ (3 / 2 : ℝ) = s ^ (3 / 5 : ℝ) / Real.pi ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hR_pos.le Real.pi_pos.le, ← Real.rpow_mul hs_pos.le]
    congr 2; norm_num
  have hR_inv : R_cut⁻¹ = s ^ (-(2 / 5 : ℝ)) := by
    dsimp only [R_cut]; rw [Real.rpow_neg hs_pos.le]
  have hs_inv_rpow : s ^ (-(2 / 5 : ℝ)) = D_L ^ (2 / 5 : ℝ) * t ^ (-(2 / 5 : ℝ)) := by
    dsimp only [s]
    rw [Real.div_rpow ht_pos.le hDL.le, Real.rpow_neg hDL.le, div_inv_eq_mul, mul_comm]
  have hterm_exp : K_W * s ^ 2 * Real.exp (-t / 2) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
      (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(2 / 5 : ℝ)) := by
    have hs3 : s ^ 2 * s ^ (3 / 5 : ℝ) ≤ s ^ 3 := by
      have h1 : s ^ (3 / 5 : ℝ) ≤ s ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
      rw [Real.rpow_one] at h1
      calc s ^ 2 * s ^ (3 / 5 : ℝ) ≤ s ^ 2 * s := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = s ^ 3 := by ring
    have ht4_exp : t ^ 3 * Real.exp (-t / 2) ≤ 384 * t ^ (-(2 / 5 : ℝ)) := by
      have ht4 : (t / 2) ^ 4 / 24 ≤ Real.exp (t / 2) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ t / 2) 5
        have h4 : (t / 2) ^ 4 / (Nat.factorial 4 : ℝ) ≤
            ∑ i ∈ Finset.range 5, (t / 2) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i => (t / 2) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (by decide : 4 ∈ Finset.range 5)
        have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
        linarith
      have hexp_inv : Real.exp (-t / 2) ≤ 384 / t ^ 4 := by
        have hpos4 : 0 < (t / 2) ^ 4 / 24 := by positivity
        rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg]
        refine (inv_anti₀ hpos4 ht4).trans_eq ?_
        field_simp [ht_pos.ne']; ring
      have hinv_le : t⁻¹ ≤ t ^ (-(2 / 5 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
      calc t ^ 3 * Real.exp (-t / 2)
          ≤ t ^ 3 * (384 / t ^ 4) := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = 384 * t⁻¹ := by field_simp [ht_pos.ne']
        _ ≤ 384 * t ^ (-(2 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    rw [hRpi]
    calc K_W * s ^ 2 * Real.exp (-t / 2) * (s ^ (3 / 5 : ℝ) / Real.pi ^ (3 / 2 : ℝ))
        = (K_W / Real.pi ^ (3 / 2 : ℝ)) * ((s ^ 2 * s ^ (3 / 5 : ℝ)) * Real.exp (-t / 2)) := by
          ring
      _ ≤ (K_W / Real.pi ^ (3 / 2 : ℝ)) * (s ^ 3 * Real.exp (-t / 2)) := by gcongr
      _ = (K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * (t ^ 3 * Real.exp (-t / 2)) := by
          dsimp only [s]; field_simp [hDL.ne', Real.pi_pos.ne']
      _ ≤ (K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * (384 * t ^ (-(2 / 5 : ℝ))) := by gcongr
      _ = (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(2 / 5 : ℝ)) := by ring
  have hterm_cgo : (56 * L ^ 4 * M_q ^ 2 / (Real.pi * s)) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
      (56 * L ^ 4 * M_q ^ 2 / Real.pi ^ (5 / 2 : ℝ)) * D_L ^ (2 / 5 : ℝ) *
        t ^ (-(2 / 5 : ℝ)) := by
    rw [hRpi]
    have hpi52 : Real.pi * Real.pi ^ (3 / 2 : ℝ) = Real.pi ^ (5 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one Real.pi]; rw [← Real.rpow_add Real.pi_pos]; norm_num
    have hs_pow : s ^ (3 / 5 : ℝ) / s = s ^ (-(2 / 5 : ℝ)) := by
      nth_rw 2 [← Real.rpow_one s]; rw [← Real.rpow_sub hs_pos]; norm_num
    calc (56 * L ^ 4 * M_q ^ 2 / (Real.pi * s)) * (s ^ (3 / 5 : ℝ) / Real.pi ^ (3 / 2 : ℝ))
        = (56 * L ^ 4 * M_q ^ 2 / (Real.pi * Real.pi ^ (3 / 2 : ℝ))) * (s ^ (3 / 5 : ℝ) / s) := by
          ring
      _ = (56 * L ^ 4 * M_q ^ 2 / Real.pi ^ (5 / 2 : ℝ)) * s ^ (-(2 / 5 : ℝ)) := by
          rw [hpi52, hs_pow]
      _ = (56 * L ^ 4 * M_q ^ 2 / Real.pi ^ (5 / 2 : ℝ)) * D_L ^ (2 / 5 : ℝ) *
            t ^ (-(2 / 5 : ℝ)) := by rw [hs_inv_rpow]; ring
  have hterm_tail : 2 * M_q * Real.sqrt (L ^ 3) / R_cut =
      (2 * M_q * Real.sqrt (L ^ 3)) * D_L ^ (2 / 5 : ℝ) * t ^ (-(2 / 5 : ℝ)) := by
    rw [div_eq_mul_inv, hR_inv, hs_inv_rpow]; ring
  have hexp_split : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
      K_W * s ^ 2 * Real.exp (-t / 2) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) +
        (56 * L ^ 4 * M_q ^ 2 / (Real.pi * s)) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) := by
    dsimp only [ε_R]; ring
  rw [hexp_split, hterm_cgo, hterm_tail]
  set a1 : ℝ := 384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))
  set a2 : ℝ := 56 * L ^ 4 * M_q ^ 2 / Real.pi ^ (5 / 2 : ℝ)
  set a3 : ℝ := 2 * M_q * Real.sqrt (L ^ 3)
  set b1 : ℝ := D_L ^ (2 / 5 : ℝ)
  set c1 : ℝ := t ^ (-(2 / 5 : ℝ))
  have hCeq : C_asym = a1 + (a2 + a3) * b1 := rfl
  rw [hCeq]
  linarith [hterm_exp]

/-- **Unconditional Explicit `O((log(1/δ))^{-2/5})` Logarithmic `H⁻¹(Q_L)` Stability for
Nonlinear Curl-Free Magnetic Calderón in 3D (Zero Smallness!):**
For ANY `0 < δ ≤ 1 / 4`, ANY two curl-free `C²` magnetic potentials `A₁, A₂` vanishing outside
`(-L/2, L/2)³`, ANY two continuous coercive electric potentials `q₁, q₂` with `|q_j| ≤ M_q`,
`q_min ≤ q_j`, `M_Aj² - q_min < 6 / L²`, weak `H¹` DtN bound `≤ δ`, and EVERY `C²` test function
`φ` supported in `Q_L`:
`|∫_{Q_L} (q₁ - q₂) φ| ≤ C_nl(L, M_q) * (log(1/δ))^{-2/5} * ‖φ‖_{H¹(Q_L)}`,
with an explicit closed-form constant `C_nl(L, M_q)` completely independent of `M_A1, M_A2`! -/
theorem nonlinear_curlFree_magSchrod_log_stability_3D {L M_A1 M_A2 M_q q_min δ : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hA₁_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = 0)
    (hA₂_supp : ∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₂ x = 0)
    (hcurl₁ : ∀ x ∈ closedBox3 L, curl3D A₁ x = 0)
    (hcurl₂ : ∀ x ∈ closedBox3 L, curl3D A₂ x = 0)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND e3 L → φ x = 0) :
    let t₀ : ℝ := 3 * Real.sqrt 3 * L * (2 * L * M_q / Real.pi + 1)
    let K_W : ℝ := 4 * (90 * L ^ 3 + 32 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * M_q ^ 2)
    let C_asym : ℝ :=
      (384 * K_W / ((3 * Real.sqrt 3 * L) ^ 3 * Real.pi ^ (3 / 2 : ℝ))) +
        (56 * L ^ 4 * M_q ^ 2 / Real.pi ^ (5 / 2 : ℝ) + 2 * M_q * Real.sqrt (L ^ 3)) *
          (3 * Real.sqrt 3 * L) ^ (2 / 5 : ℝ)
    let C_nl : ℝ := max C_asym (2 * M_q * Real.sqrt (L ^ 3) * t₀ ^ (2 / 5 : ℝ))
    |∫ x in boxSetND e3 L, (q₁ x - q₂ x) * φ x| ≤
      C_nl * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro t₀ K_W C_asym C_nl
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hsub_cl : ∀ x ∈ boxSetND e3 L, x ∈ closedBox3 L :=
    fun _ hx => boxSetND_subset_closedBox3 L hx
  set t : ℝ := Real.log (1 / δ)
  have ht_ge_one : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
    simpa [t] using hlog
  have ht_pos : 0 < t := by linarith
  have hφ_norm_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  by_cases ht_big : t₀ ≤ t
  · -- Asymptotic regime `t ≥ t₀`: set `s = t / (3 √3 L) ≥ 1`, `R_cut = s^{2/5}`!
    set D_L : ℝ := 3 * Real.sqrt 3 * L
    have hDL_pos : 0 < D_L := by dsimp only [D_L]; positivity
    set s : ℝ := t / D_L
    have hs_ge_one : 1 ≤ s := by
      rw [le_div_iff₀ hDL_pos]
      have h1 : D_L ≤ t₀ := by
        dsimp only [D_L, t₀]
        have : 0 ≤ 2 * L * M_q / Real.pi := by positivity
        nlinarith [hDL_pos]
      linarith
    have hs_pos : 0 < s := by linarith
    have hs_big : 2 * L * M_q / Real.pi < s := by
      have h1 : 2 * L * M_q / Real.pi + 1 ≤ s := by
        rw [le_div_iff₀ hDL_pos]; dsimp only [D_L, t₀] at ht_big ⊢; linarith
      linarith
    set R_cut : ℝ := s ^ (2 / 5 : ℝ)
    have hR_ge_one : 1 ≤ R_cut := Real.one_le_rpow hs_ge_one (by norm_num)
    have hR_pos : 0 < R_cut := by linarith
    have hR_le_s : R_cut ≤ s := by
      calc R_cut = s ^ (2 / 5 : ℝ) := rfl
        _ ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs_ge_one (by norm_num)
        _ = s := Real.rpow_one s
    set ε_R : ℝ := K_W * s ^ 2 * Real.exp (-t / 2) + 56 * L ^ 4 * M_q ^ 2 / (Real.pi * s)
    have hε_nn : 0 ≤ ε_R := by dsimp only [ε_R, K_W]; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun x => q₁ x - q₂ x) (-ξ)‖ ≤ ε_R := fun ξ hξ => by
      have hfb := nonlinear_curlFree_magSchrod_fourier_bound_3D hL hMA1 hMA2 hMq hδ_pos.le
        hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_b hA₂_b hA₁_supp hA₂_supp hcurl₁ hcurl₂
        hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn (-ξ) hs_pos hs_big
      dsimp only at hfb
      rw [norm_neg] at hfb
      set β : ℝ := Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
      have hβ_le : β ≤ (3 / 2 : ℝ) * s := by
        have hξ_s : ‖ξ‖ ≤ s := hξ.trans hR_le_s
        have hξ2 : ‖ξ‖ ^ 2 ≤ s ^ 2 := by nlinarith [norm_nonneg ξ]
        have hsq : s ^ 2 + ‖ξ‖ ^ 2 / 4 ≤ ((3 / 2 : ℝ) * s) ^ 2 := by nlinarith
        calc β = Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) := rfl
          _ ≤ Real.sqrt (((3 / 2 : ℝ) * s) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (3 / 2 : ℝ) * s := Real.sqrt_sq (by positivity)
      have hEβ2 : (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 ≤ Real.exp (t / 2) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have harg : (2 : ℕ) * (Real.sqrt 3 * (L / 2) * β) = Real.sqrt 3 * L * β := by
          push_cast; ring
        rw [harg]
        have h1 : Real.sqrt 3 * L * β ≤ Real.sqrt 3 * L * ((3 / 2 : ℝ) * s) :=
          mul_le_mul_of_nonneg_left hβ_le (by positivity)
        have h2 : Real.sqrt 3 * L * ((3 / 2 : ℝ) * s) = t / 2 := by
          dsimp only [s, D_L]
          field_simp [hL.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        linarith
      have hδE : δ * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 ≤ Real.exp (-t / 2) := by
        have hδ_eq : δ = Real.exp (-t) := by
          dsimp only [t]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
        calc δ * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2
            ≤ δ * Real.exp (t / 2) := mul_le_mul_of_nonneg_left hEβ2 hδ_pos.le
          _ = Real.exp (-t) * Real.exp (t / 2) := by rw [hδ_eq]
          _ = Real.exp (-t / 2) := by rw [← Real.exp_add]; congr 1; ring
      have hpoly : (1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
            (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2 ≤
          (90 * L ^ 3 + 32 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * M_q ^ 2) * s ^ 2 := by
        have hβ2 : β ^ 2 ≤ (9 / 4 : ℝ) * s ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hβ_le 2; linarith
        have hs2_ge : (1 : ℝ) ≤ s ^ 2 := by nlinarith
        have h1s : 1 / (2 * s) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hsq2 : (2 * L + 1 / (2 * s)) ^ 2 ≤ (2 * L + 1 / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hA : (1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) ≤ 90 * L ^ 3 * s ^ 2 := by
          have h14 : 1 + 4 * β ^ 2 ≤ 10 * s ^ 2 := by linarith
          have hL9 : L ^ 3 + (2 * L) ^ 3 * 1 ^ 2 = 9 * L ^ 3 := by ring
          rw [hL9]
          have := mul_le_mul_of_nonneg_right h14 (by positivity : (0 : ℝ) ≤ 9 * L ^ 3)
          linarith
        have hB : (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2 ≤
            32 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * M_q ^ 2 * s ^ 2 := by
          have hB1 : (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2 ≤
              32 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * M_q ^ 2 := by
            have heq : (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2 =
                32 * L ^ 3 * M_q ^ 2 * (2 * L + 1 / (2 * s)) ^ 2 := by ring
            have heq2 : 32 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * M_q ^ 2 =
                32 * L ^ 3 * M_q ^ 2 * (2 * L + 1 / 2) ^ 2 := by ring
            rw [heq, heq2]
            exact mul_le_mul_of_nonneg_left hsq2 (by positivity)
          have hB2 : 32 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * M_q ^ 2 * 1 ≤
              32 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * M_q ^ 2 * s ^ 2 :=
            mul_le_mul_of_nonneg_left hs2_ge (by positivity)
          linarith
        linarith
      have hWsq : (Real.sqrt (2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 *
            ((1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
              (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2))) ^ 2 =
          2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 *
            ((1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
              (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2) :=
        Real.sq_sqrt (by positivity)
      rw [hWsq] at hfb
      have hterm1 : 2 * δ * (2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 *
            ((1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
              (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2)) ≤
          K_W * s ^ 2 * Real.exp (-t / 2) := by
        calc 2 * δ * (2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 *
              ((1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
                (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2))
            = 4 * ((1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
                (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M_q * 2) ^ 2) *
                (δ * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2) := by ring
          _ ≤ 4 * ((90 * L ^ 3 + 32 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * M_q ^ 2) * s ^ 2) *
                Real.exp (-t / 2) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hδE
                (by positivity) (by positivity)
          _ = K_W * s ^ 2 * Real.exp (-t / 2) := by dsimp only [K_W]; ring
      dsimp only [ε_R]; linarith
    have hqdiff_bd : ∀ x ∈ closedBox3 L, |q₁ x - q₂ x| ≤ 2 * M_q := fun x hx =>
      (abs_sub _ _).trans (by linarith [hq₁_b x hx, hq₂_b x hx])
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_q)
      hR_pos hε_nn (hq₁_c.sub hq₂_c) hqdiff_bd hlow hφ hφ_supp
    -- Bound the three terms by `C_asym * t^{-2/5}`:
    have hK_nn : 0 ≤ K_W := by dsimp only [K_W]; positivity
    have hcomb_asym := nms_log_stab_asym_comb hL hMq hK_nn hDL_pos ht_ge_one hs_ge_one
    have hcomb : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_q * Real.sqrt (L ^ 3) / R_cut ≤
        C_nl * t ^ (-(2 / 5 : ℝ)) :=
      hcomb_asym.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _))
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
      nlinarith [mul_nonneg (Real.sqrt_nonneg (L ^ 3)) hφ_norm_nn]
    have hpt : ∀ x ∈ boxSetND e3 L, |(q₁ x - q₂ x) * φ x| ≤ 2 * M_q * |φ x| := fun x hx => by
      rw [abs_mul]
      have hqd : |q₁ x - q₂ x| ≤ 2 * M_q :=
        (abs_sub _ _).trans (by linarith [hq₁_b x (hsub_cl x hx), hq₂_b x (hsub_cl x hx)])
      exact mul_le_mul_of_nonneg_right hqd (abs_nonneg _)
    have hdirect : |∫ x in boxSetND e3 L, (q₁ x - q₂ x) * φ x| ≤
        2 * M_q * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
      calc |∫ x in boxSetND e3 L, (q₁ x - q₂ x) * φ x|
          ≤ ∫ x in boxSetND e3 L, |(q₁ x - q₂ x) * φ x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in boxSetND e3 L, 2 * M_q * |φ x| :=
            setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR e3 L ((hq₁_c.sub hq₂_c).mul hφ.continuous).abs)
              (integrableOn_boxSetND_of_continuousR e3 L (continuous_const.mul hφ.continuous.abs))
              hX hpt
        _ = 2 * M_q * ∫ x in boxSetND e3 L, |φ x| := integral_const_mul _ _
        _ ≤ 2 * M_q * (Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) :=
            mul_le_mul_of_nonneg_left hφ_L1 (by positivity)
        _ = _ := by ring
    have ht_ratio : 1 ≤ t₀ ^ (2 / 5 : ℝ) * t ^ (-(2 / 5 : ℝ)) := by
      have hpow : t ^ (2 / 5 : ℝ) ≤ t₀ ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow ht_pos.le ht_big.le (by norm_num)
      rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ht_pos _)]
      exact hpow
    have hcoeff : 2 * M_q * Real.sqrt (L ^ 3) ≤ C_nl * t ^ (-(2 / 5 : ℝ)) := by
      calc 2 * M_q * Real.sqrt (L ^ 3)
          = (2 * M_q * Real.sqrt (L ^ 3)) * 1 := (mul_one _).symm
        _ ≤ (2 * M_q * Real.sqrt (L ^ 3)) * (t₀ ^ (2 / 5 : ℝ) * t ^ (-(2 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_ratio (by positivity)
        _ = (2 * M_q * Real.sqrt (L ^ 3) * t₀ ^ (2 / 5 : ℝ)) * t ^ (-(2 / 5 : ℝ)) := by ring
        _ ≤ C_nl * t ^ (-(2 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)
    exact hdirect.trans (mul_le_mul_of_nonneg_right hcoeff hφ_norm_nn)

/-! ### Section 3.3: Non-Vacuity Witness with Genuinely Nonzero Curl-Free `A₁` -/

/-- Smooth 1D compactly supported bump supported in `(-1/4, 1/4)` equal to `1` on `[-1/8, 1/8]`. -/
noncomputable def witnessBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Smooth 3D tensor-product bump `ψ(x) = b(x₀) b(x₁) b(x₂)` supported in `(-1/4, 1/4)³ ⊂ Q₁`. -/
noncomputable def witnessBump3D (x : R3) : ℝ :=
  witnessBump1D (x 0) * witnessBump1D (x 1) * witnessBump1D (x 2)

lemma witnessBump3D_contDiff : ContDiff ℝ (⊤ : ℕ∞) witnessBump3D := by
  unfold witnessBump3D
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => witnessBump1D (x 0)) :=
    (witnessBump1D.contDiff (n := (⊤ : ℕ∞))).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => witnessBump1D (x 1)) :=
    (witnessBump1D.contDiff (n := (⊤ : ℕ∞))).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => witnessBump1D (x 2)) :=
    (witnessBump1D.contDiff (n := (⊤ : ℕ∞))).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  exact (h0.mul h1).mul h2

lemma witnessBump3D_eq_zero_of_outside {x : R3}
    (hx : ¬(|x 0| < 1 / 4 ∧ |x 1| < 1 / 4 ∧ |x 2| < 1 / 4)) : witnessBump3D x = 0 := by
  have hb0 : ∀ t : ℝ, ¬(|t| < 1 / 4) → witnessBump1D t = 0 := fun t ht => by
    by_contra hne
    have hmem : t ∈ Function.support witnessBump1D := hne
    rw [witnessBump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    exact ht hmem
  unfold witnessBump3D
  by_cases h0 : |x 0| < 1 / 4
  · by_cases h1 : |x 1| < 1 / 4
    · have h2 : ¬(|x 2| < 1 / 4) := fun h2 => hx ⟨h0, h1, h2⟩
      rw [hb0 (x 2) h2, mul_zero]
    · rw [hb0 (x 1) h1, mul_zero, zero_mul]
  · rw [hb0 (x 0) h0, zero_mul, zero_mul]

/-- **Non-Vacuity Witness for Nonlinear Curl-Free Magnetic Calderón in 3D (`L = 1`):**
Constructs an explicit **NONZERO** `C²` curl-free magnetic potential `A₁ = ∇(c · ψ)` vanishing
outside `(-1/2, 1/2)³` (`curl3D A₁ = 0` everywhere, `‖A₁‖ ≤ 1`, `A₁ ≠ 0`), paired with `A₂ = 0`
and distinct continuous coercive electric potentials `q₁ = 0`, `q₂ = witnessBump3D` (`0 ≤ q_j ≤ 1`),
proving:
1. All hypotheses of `nonlinear_curlFree_magSchrod_uniqueness_3D` and
   `nonlinear_curlFree_magSchrod_log_stability_3D` are simultaneously satisfied;
2. `A₁` is genuinely nonzero (`∃ x₀, A₁ x₀ ≠ 0`) yet generates the **IDENTICAL** nonlinear weak
   `H¹` magnetic DtN map as `A₂ = 0` on all `C²` traces (`U(1)` gauge invariance);
3. `(A₁, q₁)` and `(A₂, q₂)` produce **DISTINCT** nonlinear weak `H¹` magnetic DtN maps! -/
theorem concrete_curlFree_nonlinear_magSchrod_witness_3D :
    ∃ (A₁ : R3 → EuclideanSpace ℝ (Fin 3))
      (_ : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
      (hA₁_c : Continuous A₁)
      (hA₁_b : ∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ 1)
      (_ : ∀ x : R3, ¬(|x 0| < 1 / 2 ∧ |x 1| < 1 / 2 ∧ |x 2| < 1 / 2) → A₁ x = 0)
      (_ : ∀ x ∈ closedBox3 1, curl3D A₁ x = 0),
      (∃ x₀ : R3, A₁ x₀ ≠ 0) ∧
      (∀ (gr gi hr hi : R3 → ℝ) (hgr : ContDiff ℝ 2 gr) (hgi : ContDiff ℝ 2 gi)
          (hhr : ContDiff ℝ 2 hr) (hhi : ContDiff ℝ 2 hi),
        weakMagSchrodDtN (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 1) hA₁_c hA₁_b (q := fun _ => (0 : ℝ)) (q_min := 0)
          continuous_const (fun _ _ => by norm_num) (fun _ _ => le_rfl) (by norm_num)
          (embH1Mag 1 (by norm_num) gr gi (hgr.of_le (by norm_num)) (hgi.of_le (by norm_num)))
          (embH1Mag 1 (by norm_num) hr hi (hhr.of_le (by norm_num)) (hhi.of_le (by norm_num))) =
        weakMagSchrodDtN (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num : (0 : ℝ) ≤ 1)
          (A := fun _ => (0 : EuclideanSpace ℝ (Fin 3))) continuous_const (fun _ _ => by simp)
          (q := fun _ => (0 : ℝ)) (q_min := 0) continuous_const
          (fun _ _ => by norm_num) (fun _ _ => le_rfl) (by norm_num)
          (embH1Mag 1 (by norm_num) gr gi (hgr.of_le (by norm_num)) (hgi.of_le (by norm_num)))
          (embH1Mag 1 (by norm_num) hr hi (hhr.of_le (by norm_num)) (hhi.of_le (by norm_num)))) ∧
      (∃ g h : H1CBox3 1,
        weakMagSchrodDtN (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) ≤ 1) hA₁_c hA₁_b (q := fun _ => (0 : ℝ)) (q_min := 0)
          continuous_const (fun _ _ => by norm_num) (fun _ _ => le_rfl) (by norm_num) g h ≠
        weakMagSchrodDtN (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num : (0 : ℝ) ≤ 1)
          (A := fun _ => (0 : EuclideanSpace ℝ (Fin 3)))
          continuous_const (fun _ _ => by simp) witnessBump3D_contDiff.continuous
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
          (q_min := 0)
          (fun x _ => by
            unfold witnessBump3D
            exact mul_nonneg (mul_nonneg witnessBump1D.nonneg witnessBump1D.nonneg)
              witnessBump1D.nonneg)
          (by norm_num) g h) := by
  -- Bound `‖WithLp.toLp 2 (gradVec witnessBump3D x)‖` on compact `closedBox3 1`:
  have hgrad_cd : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => gradVec witnessBump3D x j) :=
    fun j =>
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
        (witnessBump3D_contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hgrad_cont : Continuous (fun x : R3 =>
      (WithLp.toLp 2 (gradVec witnessBump3D x) : EuclideanSpace ℝ (Fin 3))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun j => (hgrad_cd j).continuous)
  have hcb_cpt : IsCompact (closedBox3 1) := isCompact_closedBox3 1
  obtain ⟨M, hM_bd⟩ := hcb_cpt.exists_bound_of_continuousOn hgrad_cont.continuousOn
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  set c : ℝ := 1 / (M₀ + 1)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let A₁ : R3 → EuclideanSpace ℝ (Fin 3) := fun x =>
    c • (WithLp.toLp 2 (gradVec witnessBump3D x) : EuclideanSpace ℝ (Fin 3))
  have hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j) := fun j =>
    (contDiff_const.mul (hgrad_cd j)).of_le (by simp)
  have hA₁_c : Continuous A₁ := hgrad_cont.const_smul c
  have hA₁_b : ∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ 1 := fun x hx => by
    dsimp only [A₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hle : ‖(WithLp.toLp 2 (gradVec witnessBump3D x) : EuclideanSpace ℝ (Fin 3))‖ ≤ M₀ :=
      (hM_bd x hx).trans (le_max_left M 0)
    dsimp only [c]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hA₁_supp : ∀ x : R3, ¬(|x 0| < 1 / 2 ∧ |x 1| < 1 / 2 ∧ |x 2| < 1 / 2) → A₁ x = 0 := by
    intro x hx
    have hloc : witnessBump3D =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : R3 | ¬(|y 0| ≤ 1 / 4 ∧ |y 1| ≤ 1 / 4 ∧ |y 2| ≤ 1 / 4)} :=
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs) continuous_const
          |>.inter
          (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs) continuous_const
            |>.inter
            (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs)
              continuous_const))).isOpen_compl
      have hx_in : x ∈ {y : R3 | ¬(|y 0| ≤ 1 / 4 ∧ |y 1| ≤ 1 / 4 ∧ |y 2| ≤ 1 / 4)} := by
        intro ⟨h0, h1, h2⟩; exact hx ⟨by linarith, by linarith, by linarith⟩
      filter_upwards [hopen.mem_nhds hx_in] with y hy
      exact witnessBump3D_eq_zero_of_outside fun ⟨h0, h1, h2⟩ => hy ⟨h0.le, h1.le, h2.le⟩
    have hfd0 : fderiv ℝ witnessBump3D x = 0 := by
      rw [hloc.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    ext j
    simp only [A₁, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, gradVec, hfd0,
      zero_apply, mul_zero]
  have hcurl₁ : ∀ x ∈ closedBox3 1, curl3D A₁ x = 0 := fun x _ => by
    have hsym : ∀ (i j : Fin 3),
        dirDerivR b3 i (fun y => A₁ y j) x = dirDerivR b3 j (fun y => A₁ y i) x := by
      intro i j
      have hdd : ∀ (p q : Fin 3),
          dirDerivR b3 p (fun y => A₁ y q) x =
            c * fderiv ℝ (fderiv ℝ witnessBump3D) x (b3 p) (b3 q) := fun p q => by
        unfold dirDerivR
        have hfun : (fun y => A₁ y q) =
            fun y => c * (ContinuousLinearMap.apply ℝ ℝ (b3 q)) (fderiv ℝ witnessBump3D y) :=
          funext fun y => by
            simp only [A₁, PiLp.smul_apply, smul_eq_mul, gradVec, ContinuousLinearMap.apply_apply]
            congr 2; ext k; simp [b3, EuclideanSpace.basisFun_apply]
        rw [hfun]
        have hinner := (witnessBump3D_contDiff.fderiv_right (m := 2) (by simp)).differentiable
          (by norm_num) x
        have hcomp : HasFDerivAt
            (fun y => c * (ContinuousLinearMap.apply ℝ ℝ (b3 q)) (fderiv ℝ witnessBump3D y))
            (c • ((ContinuousLinearMap.apply ℝ ℝ (b3 q)).comp
              (fderiv ℝ (fderiv ℝ witnessBump3D) x))) x :=
          ((ContinuousLinearMap.apply ℝ ℝ (b3 q)).hasFDerivAt.comp x
            hinner.hasFDerivAt).const_mul c
        rw [hcomp.fderiv]; simp
      rw [hdd i j, hdd j i]
      congr 1
      have h2 := (witnessBump3D_contDiff.of_le
        (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt (x := x)
      exact h2.isSymmSndFDerivAt (by simp) (b3 i) (b3 j)
    ext k; fin_cases k
    · change dirDerivR b3 1 (fun y => A₁ y 2) x - dirDerivR b3 2 (fun y => A₁ y 1) x = 0
      rw [hsym 1 2, sub_self]
    · change dirDerivR b3 2 (fun y => A₁ y 0) x - dirDerivR b3 0 (fun y => A₁ y 2) x = 0
      rw [hsym 2 0, sub_self]
    · change dirDerivR b3 0 (fun y => A₁ y 1) x - dirDerivR b3 1 (fun y => A₁ y 0) x = 0
      rw [hsym 0 1, sub_self]
  -- Nonzero witness `x₀` via MVT on `witnessBump1D` between `0` and `1/4`:
  have hA₁_ne : ∃ x₀ : R3, A₁ x₀ ≠ 0 := by
    have hb0 : witnessBump1D 0 = 1 := witnessBump1D.one_of_mem_closedBall (by simp [witnessBump1D])
    have hb14 : witnessBump1D (1 / 4) = 0 := by
      by_contra hne
      have hmem : (1 / 4 : ℝ) ∈ Function.support witnessBump1D := hne
      rw [witnessBump1D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
      norm_num [witnessBump1D] at hmem
    obtain ⟨t₀, ht₀, hslope⟩ := exists_deriv_eq_slope witnessBump1D (by norm_num : (0 : ℝ) < 1 / 4)
      (witnessBump1D.contDiff (n := (1 : ℕ∞))).continuous.continuousOn
      (fun t _ => ((witnessBump1D.contDiff (n := (1 : ℕ∞))).differentiable
        (by simp) t).differentiableWithinAt)
    have hdt₀ : deriv witnessBump1D t₀ = -4 := by rw [hslope, hb14, hb0]; norm_num
    let x₀ : R3 := mkR3 t₀ 0 0
    refine ⟨x₀, fun h0 => ?_⟩
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
    have hgrad0 : gradVec witnessBump3D x₀ 0 = deriv witnessBump1D t₀ := by
      unfold gradVec
      have hline : HasDerivAt (fun s : ℝ => witnessBump3D (x₀ + s • EuclideanSpace.single 0 1))
          (deriv witnessBump1D t₀) 0 := by
        have hfun : (fun s : ℝ => witnessBump3D (x₀ + s • EuclideanSpace.single 0 1)) =
            fun s => witnessBump1D (t₀ + s) := funext fun s => by
          unfold witnessBump3D
          have hc0 : (x₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = t₀ + s := by
            simp [x₀, mkR3]
          have hc1 : (x₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = 0 := by
            simp [x₀, mkR3]
          have hc2 : (x₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = 0 := by
            simp [x₀, mkR3]
          rw [hc0, hc1, hc2, hb0, mul_one, mul_one]
        rw [hfun]
        have hd : HasDerivAt witnessBump1D (deriv witnessBump1D t₀) (t₀ + 0) := by
          simpa using ((witnessBump1D.contDiff (n := (1 : ℕ∞))).differentiable
            (by simp) t₀).hasDerivAt
        have hadd : HasDerivAt (fun s : ℝ => t₀ + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add t₀
        have hc := hd.comp (0 : ℝ) hadd
        rw [mul_one] at hc
        exact hc
      have hline_d : HasDerivAt
          (fun s : ℝ => x₀ + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add x₀
      have hfd0 : HasFDerivAt witnessBump3D (fderiv ℝ witnessBump3D x₀)
          (x₀ + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
        simpa using (witnessBump3D_contDiff.differentiable (by simp) x₀).hasFDerivAt
      have hfd := hfd0.comp_hasDerivAt (0 : ℝ) hline_d
      exact (hline.unique hfd).symm
    simp only [A₁, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hgrad0, hdt₀] at hcoord
    linarith
  have h0_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3)) j) :=
    fun _ => contDiff_const
  have hcurl0 : ∀ x : R3, curl3D (fun _ => 0) x = 0 := fun x => by
    ext i; fin_cases i <;> simp [curl3D, dirDerivR]
  refine ⟨A₁, hA₁_cd, hA₁_c, hA₁_b, hA₁_supp, hcurl₁, hA₁_ne, ?_, ?_⟩
  · -- Exact nonlinear `U(1)` gauge invariance `(A₁, 0)` vs `(0, 0)`:
    intro gr gi hr hi hgr hgi hhr hhi
    exact weakMagSchrodDtN_eq_of_curl_eq (by norm_num) le_rfl (by norm_num) (by norm_num)
      h0_cd hA₁_cd continuous_const hA₁_c (fun _ _ => by simp) hA₁_b
      (fun x hx => (hA₁_supp x hx).symm) (fun x hx => by rw [hcurl0 x, hcurl₁ x hx])
      continuous_const (fun _ _ => by norm_num) (fun _ _ => le_rfl) (by norm_num) (by norm_num)
      hgr hgi hhr hhi
  · -- Distinct DtN maps for `(A₁, 0)` vs `(0, witnessBump3D)` via uniqueness!
    by_contra hall
    push Not at hall
    have huniq := (nonlinear_curlFree_magSchrod_uniqueness_3D (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1) le_rfl (by norm_num : (0 : ℝ) ≤ 1)
      hA₁_cd h0_cd hA₁_c continuous_const hA₁_b (fun _ _ => by simp)
      hA₁_supp (fun _ _ => rfl) hcurl₁ (fun x _ => hcurl0 x)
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

end MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D
