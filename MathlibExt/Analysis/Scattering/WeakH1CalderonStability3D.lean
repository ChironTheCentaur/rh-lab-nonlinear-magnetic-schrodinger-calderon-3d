/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
public import MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
public import MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
public import MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
public import MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D

/-!
# End-to-End Non-Vacuous Weak `H¹(Q_L)` Explicit Logarithmic Stability for `C²` & Rough `C^{1,1}`
# 3D Calderón Inverse Problem (`CAL-STAB-3D`)

This module closes the end-to-end stability gap for the 3D Calderón inverse conductivity problem
directly from the **realizable weak `H¹(Q_L)` Dirichlet-to-Neumann (DtN) operator norm**
`‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹(Q_L) → H¹(Q_L)*} ≤ δ`, with **ZERO** black-box `C²` Dirichlet lifts on the
cube, **ZERO** black-box CGO assumptions, **ZERO** abstract scattering-transform hypotheses, and
**ZERO** `C^{2+α}` / `H^α` regularity assumptions on the Liouville potentials!

## Main Results
1. **Weak `H¹(Q_L)` Isotropic DtN Operator, Exact Weak Alessandrini Identity, Quasimode Bridge,
   and Mollification Perturbation (`Section 1`):**
   - `isoMat`, `weakIsoLift`, `weakIsoDtN`, `HasWeakH1DtNBound`: realizable weak `H¹(Q_L)` DtN
     operator via Lax–Milgram (`BoxSobolevH1DtN3D`), existing unconditionally for all continuous
     elliptic conductivities (including rough `C^{1,1} \ C²` and corner traces).
   - `weakIso_alessandrini_H1`: exact weak `H¹(Q_L)` Alessandrini identity
     `weakIsoDtN γ₁ g h - weakIsoDtN γ₂ g h = ∫_{Q_L} (γ₁ - γ₂) ⟪∇u₁, ∇u₂⟫`.
   - `weakIsoDtN_mollify_perturb_H1`: exact `O(h)` weak `H¹(Q_L)` DtN stability under `mollify3D`.
   - `weakIso_quasimode_H1_error`: Lax–Milgram + Poincaré bound controlling `‖∇(w - u)‖_{L²(Q_L)}`
     linearly by `‖-div(γ ∇w)‖_{L²(Q_L)}`, bypassing `C²` boundary corner obstructions completely.
   - `weakIso_complex_alessandrini_quasimode_3D`: bridges the weak `H¹(Q_L)` DtN discrepancy of
     complexified `C²` quasimodes `wᵢ = γᵢ^{-1/2} vᵢ` directly to `∫_{Q_L} (q₁ - q₂) v₁ v₂`.
2. **Smooth Fourier-Truncated Faddeev CGO Quasimodes & Weak `H¹` DtN → Fourier Ball Bound
   (`Section 2`):**
   - Uniform-in-mode Faddeev gradient regularity `‖ν_L(n)‖ / ‖λ_n(ζ, b)‖ ≤ C(1 + ‖ξ‖/s)`.
   - Explicit `C^∞(ℝ³)` finite Fourier-truncated Faddeev quasimodes `v_N` whose Schrödinger
     residuals satisfy `‖(-Δ + q) v_N‖_{L²(Q_L)} → 0` as `N → ∞` while `‖w_N‖_{H¹(Q_L)}` remains
     uniformly bounded in `N`.
   - `weakH1_dtn_to_fourier_bound_3D`: passes `N → ∞` to bound `‖boxFourier3D L (q₁ - q₂) (-ξ)‖`
     explicitly in terms of `1/s` and `δ exp(C_L s)`.
3. **`H^{-1}` Liouville–Plancherel Stability & End-to-End Weak `H¹(Q_L)` Explicit
   `O((log(1/δ))^{-2/5})`
   Stability for BOTH `C²` AND Rough `C^{1,1}` (Non-`C²`!) 3D Conductivities (`Section 3`):**
   - `liouville_H_minus_1_to_cond_L2_3D`: `H^{-1}`–`H¹` Plancherel duality on `h_R = √γ₁/√γ₂ - 1`,
     requiring ONLY uniform `L∞` bounds on `q₁, q₂` and `∇γ₁, ∇γ₂` (ZERO `H^α` on `qᵢ`!).
   - `weakH1_calderon_C2_log_stability_3D`: unconditional end-to-end weak `H¹(Q_L)` explicit
     `O((log(1/δ))^{-2/5})` stability for `C²` conductivities.
   - `weakH1_calderon_rough_C11_log_stability_3D` & `weakH1_calderon_rough_C11_uniqueness_3D`:
     unconditional end-to-end weak `H¹(Q_L)` explicit `O((log(1/δ))^{-2/5})` stability and
     uniqueness for **rough `C^{1,1}` (non-`C²`!) 3D conductivities** via `mollify3D`, plus an
     explicit non-`C²` `C^{1,1}` radial bump witness (`c11RadialBumpCond_not_C2`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Metric Set Filter Real Matrix Laplacian
open scoped Topology BigOperators RealInnerProductSpace ENNReal NNReal ComplexConjugate Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (anisoWeakBilin VanishesBoxBdryR)

namespace MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D

private lemma cont_finset_sum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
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

/-- Real-valued directional derivative `∂_j f(x) = D f(x)(b j)` along basis vector `b j`. -/
noncomputable def dirDerivR (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    (f : R3 → ℝ) (x : R3) : ℝ :=
  fderiv ℝ f x (b j)

private lemma volume_boxSetND (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    volume (boxSetND b L) = ENNReal.ofReal (L ^ 3) := by
  have hmp := measurePreserving_boxCoordEquiv b
  rw [← hmp.measure_preimage (measurableSet_boxSetND b L).nullMeasurableSet,
    preimage_boxCoordEquiv_boxSetND, volume_boxCube 3 hL.le]

private lemma integrableOn_boxSetND_of_continuousR (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume := by
  have hsub : boxSetND b L ⊆
      boxCoordEquiv b '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2)) := by
    intro x hx
    refine ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
    apply b.repr.injective; ext j; simp [boxCoordEquiv_apply, b.repr_apply_apply]
  have hcomp : IsCompact
      (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)))
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set hsub

private lemma integral_boxSetND_eq_iteratedR (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (j : Fin 3) {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) := by
  have hC := integral_boxSetND_eq_iterated b hL j (Complex.continuous_ofReal.comp hf)
  have hlhs : ∫ x in boxSetND b L, ((f x : ℝ) : ℂ) = ((∫ x in boxSetND b L, f x : ℝ) : ℂ) :=
    integral_ofReal
  have hrhs : ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), ((f (boxPoint b j t y) : ℝ) : ℂ) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) : ℝ) : ℂ) := by
    have hinner : ∀ y : Fin 2 → ℝ,
        ∫ t in (-L / 2)..(L / 2), ((f (boxPoint b j t y) : ℝ) : ℂ) =
          ((∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) : ℝ) : ℂ) := fun y =>
      intervalIntegral.integral_ofReal
    simp_rw [hinner]
    exact integral_ofReal
  exact Complex.ofReal_injective (hlhs.symm.trans (hC.trans hrhs))

private lemma continuous_dirDerivR (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (dirDerivR b j f) := by
  unfold dirDerivR
  exact (ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp (hf.continuous_fderiv (by simp))

private lemma hasDerivAt_comp_boxPointR (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    (t : ℝ) (y : Fin 2 → ℝ) {f : R3 → ℝ} (hf : DifferentiableAt ℝ f (boxPoint b j t y)) :
    HasDerivAt (fun s : ℝ => f (boxPoint b j s y)) (dirDerivR b j f (boxPoint b j t y)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boxPoint b j y t)

private lemma continuous_boxPoint_t (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    (y : Fin 2 → ℝ) : Continuous (fun t : ℝ => boxPoint b j t y) := by
  have h : (fun t : ℝ => boxPoint b j t y) = fun t => boxPoint b j 0 y + t • b j :=
    funext fun t => boxPoint_eq_add_smul b j t y
  rw [h]
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma integrableOn_boxCube_of_continuous {m : ℕ} (L : ℝ)
    {g : (Fin m → ℝ) → ℂ} (hg : Continuous g) :
    IntegrableOn g (boxCube m L) volume := by
  have hsub : boxCube m L ⊆ Set.univ.pi fun _ : Fin m => Set.Icc (-L / 2) (L / 2) :=
    fun y hy j _ => Set.Ioc_subset_Icc_self (hy j (Set.mem_univ j))
  exact (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub

private lemma norm_le_sqrt3_half_L_of_mem {L : ℝ} (hL : 0 < L) {x : R3}
    (hx : x ∈ boxSetND e3 L) : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := by
  have hsq : ‖x‖ ^ 2 = ∑ j : Fin 3, ⟪e3 j, x⟫ ^ 2 := by
    have hp := e3.sum_sq_norm_inner_right x
    rw [← hp]
    refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hle : ∑ j : Fin 3, ⟪e3 j, x⟫ ^ 2 ≤ 3 * (L / 2) ^ 2 := by
    have hj : ∀ j : Fin 3, ⟪e3 j, x⟫ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
      have hm := hx j
      have habs : |⟪e3 j, x⟫| ≤ L / 2 := abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
      have hsqa : |⟪e3 j, x⟫| ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsqa
    calc ∑ j : Fin 3, ⟪e3 j, x⟫ ^ 2 ≤ ∑ _j : Fin 3, (L / 2) ^ 2 :=
          Finset.sum_le_sum fun j _ => hj j
      _ = 3 * (L / 2) ^ 2 := by simp
  have hsq2 : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (L / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hnn : 0 ≤ Real.sqrt 3 * (L / 2) := by positivity
  nlinarith [norm_nonneg x]

private lemma integrableOn_boxSet_of_continuous (b : OrthonormalBasis (Fin 3) ℝ R3) {L_tor : ℝ}
    (hL : 0 < L_tor) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSet b L_tor) volume := by
  have hcb : boxSet b L_tor ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L_tor / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 = ∑ j : Fin 3, ⟪b j, x⟫ ^ 2 := by
      have hp := b.sum_sq_norm_inner_right x
      rw [← hp]
      refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    have hle : ∑ j : Fin 3, ⟪b j, x⟫ ^ 2 ≤ 3 * (L_tor / 2) ^ 2 := by
      have hj : ∀ j : Fin 3, ⟪b j, x⟫ ^ 2 ≤ (L_tor / 2) ^ 2 := fun j => by
        have hm := hx j
        have habs : |⟪b j, x⟫| ≤ L_tor / 2 := abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
        have hsqa : |⟪b j, x⟫| ^ 2 ≤ (L_tor / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs] at hsqa
      calc ∑ j : Fin 3, ⟪b j, x⟫ ^ 2 ≤ ∑ _j : Fin 3, (L_tor / 2) ^ 2 :=
            Finset.sum_le_sum fun j _ => hj j
        _ = 3 * (L_tor / 2) ^ 2 := by simp
    have hsq2 : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (L_tor / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    have hnn : 0 ≤ Real.sqrt 3 * (L_tor / 2) := by positivity
    nlinarith [norm_nonneg x]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hcb

/-- Continuity of the real-conductivity Liouville potential `q_γ = Δ(√γ) / √γ` for `C²` `γ > 0`. -/
lemma continuous_liouvillePotentialReal {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hγpos : ∀ x, 0 < γ x) : Continuous (liouvillePotentialReal γ) := by
  have hs : ContDiff ℝ 2 (realCondSqrt γ) := contDiff_realCondSqrt hγ hγpos
  unfold liouvillePotentialReal liouvillePotential
  have hl : Continuous (laplacian (realCondSqrt γ)) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ))]
    exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hs
  exact hl.div hs.continuous (realCondSqrt_ne_zero hγpos)

private lemma integrable_finset_sum_loc {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma integral_finset_sum_loc {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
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
      integrable_finset_sum_loc s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s)) hints,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma Lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma inv_ofReal_sqrt_eq_comp (γ : R3 → ℝ) :
    (fun x : R3 => ((Real.sqrt (γ x))⁻¹ : ℂ)) =
      Complex.ofRealCLM ∘ fun x : R3 => (Real.sqrt (γ x))⁻¹ := by
  funext x
  simp [Complex.ofReal_inv]

private lemma contDiff_inv_ofReal_sqrt {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hγpos : ∀ x, 0 < γ x) :
    ContDiff ℝ 2 (fun x : R3 => ((Real.sqrt (γ x))⁻¹ : ℂ)) := by
  rw [inv_ofReal_sqrt_eq_comp]
  have hs : ContDiff ℝ 2 (fun x : R3 => Real.sqrt (γ x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (hγpos x).ne').comp x hγ.contDiffAt
  exact Complex.ofRealCLM.contDiff.comp (hs.inv fun x => (Real.sqrt_pos.mpr (hγpos x)).ne')

private lemma dirDeriv_inv_ofReal_sqrt {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hγpos : ∀ x, 0 < γ x) (j : Fin 3) (x : R3) :
    dirDeriv e3 j (fun y : R3 => ((Real.sqrt (γ y))⁻¹ : ℂ)) x =
      ((-(dirDerivR e3 j γ x / (2 * Real.sqrt (γ x))) / γ x : ℝ) : ℂ) := by
  have hgp : 0 < γ x := hγpos x
  have hsr : 0 < Real.sqrt (γ x) := Real.sqrt_pos.mpr hgp
  have hl : HasDerivAt (fun t : ℝ => x + t • e3 j) (e3 j) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • e3 j) ((1 : ℝ) • e3 j) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (e3 j)
    simpa using h1.const_add x
  have hdg : HasDerivAt (fun t : ℝ => γ (x + t • e3 j)) (dirDerivR e3 j γ x) 0 := by
    have hc : HasFDerivAt γ (fderiv ℝ γ x) (x + (0 : ℝ) • e3 j) := by
      rw [zero_smul, add_zero]; exact (hγ.differentiable (by norm_num) x).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hl
  have hdsr : HasDerivAt (fun t : ℝ => Real.sqrt (γ (x + t • e3 j)))
      (dirDerivR e3 j γ x / (2 * Real.sqrt (γ x))) 0 := by
    have hne : γ (x + (0 : ℝ) • e3 j) ≠ 0 := by rw [zero_smul, add_zero]; exact hgp.ne'
    have h1 := hdg.sqrt hne
    rw [zero_smul, add_zero] at h1
    exact h1
  have hdin : HasDerivAt (fun t : ℝ => (Real.sqrt (γ (x + t • e3 j)))⁻¹)
      (-(dirDerivR e3 j γ x / (2 * Real.sqrt (γ x))) / γ x) 0 := by
    have hne : Real.sqrt (γ (x + (0 : ℝ) • e3 j)) ≠ 0 := by
      rw [zero_smul, add_zero]; exact hsr.ne'
    have h1 := HasDerivAt.inv hdsr hne
    have hfun : (fun t : ℝ => Real.sqrt (γ (x + t • e3 j)))⁻¹ =
        fun t : ℝ => (Real.sqrt (γ (x + t • e3 j)))⁻¹ := rfl
    have hval : -(dirDerivR e3 j γ x / (2 * Real.sqrt (γ x))) /
          Real.sqrt (γ (x + (0 : ℝ) • e3 j)) ^ 2 =
        -(dirDerivR e3 j γ x / (2 * Real.sqrt (γ x))) / γ x := by
      rw [zero_smul, add_zero, Real.sq_sqrt hgp.le]
    rw [hfun, hval] at h1
    exact h1
  have hdc1 : HasDerivAt (fun t : ℝ => ((Real.sqrt (γ (x + t • e3 j)))⁻¹ : ℂ))
      (dirDeriv e3 j (fun y : R3 => ((Real.sqrt (γ y))⁻¹ : ℂ)) x) 0 := by
    have hc : HasFDerivAt (fun y : R3 => ((Real.sqrt (γ y))⁻¹ : ℂ))
        (fderiv ℝ (fun y : R3 => ((Real.sqrt (γ y))⁻¹ : ℂ)) x) (x + (0 : ℝ) • e3 j) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_inv_ofReal_sqrt hγ hγpos).differentiable (by norm_num) x).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hl
  have hdc2 : HasDerivAt (fun t : ℝ => ((Real.sqrt (γ (x + t • e3 j)))⁻¹ : ℂ))
      ((-(dirDerivR e3 j γ x / (2 * Real.sqrt (γ x))) / γ x : ℝ) : ℂ) 0 := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hdin
    have hfun : (Complex.ofRealCLM ∘ fun t : ℝ => (Real.sqrt (γ (x + t • e3 j)))⁻¹) =
        fun t : ℝ => ((Real.sqrt (γ (x + t • e3 j)))⁻¹ : ℂ) := by
      funext t; simp [Complex.ofReal_inv]
    rw [hfun] at h1
    exact h1
  exact hdc1.unique hdc2

private lemma bdry_eq_and_dirDerivR_eq_of_eq_outside {L : ℝ} (_hL : 0 < L)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hout : ∀ x : R3, x ∉ boxSetND e3 L → γ₁ x = γ₂ x)
    (j : Fin 3) (y : Fin 2 → ℝ) :
    γ₁ (boxPoint e3 j (L / 2) y) = γ₂ (boxPoint e3 j (L / 2) y) ∧
    γ₁ (boxPoint e3 j (-L / 2) y) = γ₂ (boxPoint e3 j (-L / 2) y) ∧
    dirDerivR e3 j γ₁ (boxPoint e3 j (L / 2) y) = dirDerivR e3 j γ₂ (boxPoint e3 j (L / 2) y) ∧
    dirDerivR e3 j γ₁ (boxPoint e3 j (-L / 2) y) =
      dirDerivR e3 j γ₂ (boxPoint e3 j (-L / 2) y) := by
  let g : R3 → ℝ := fun x => γ₁ x - γ₂ x
  have hg : ContDiff ℝ 1 g := hγ₁.sub hγ₂
  have hgp : ∀ (s : ℝ), HasDerivAt (fun t : ℝ => g (boxPoint e3 j t y))
      (dirDerivR e3 j γ₁ (boxPoint e3 j s y) - dirDerivR e3 j γ₂ (boxPoint e3 j s y)) s := fun s =>
    (hasDerivAt_comp_boxPointR e3 j s y (hγ₁.differentiable (by simp) _)).sub
      (hasDerivAt_comp_boxPointR e3 j s y (hγ₂.differentiable (by simp) _))
  have hgt : ∀ t : ℝ, L / 2 < t → g (boxPoint e3 j t y) = 0 := fun t ht => by
    have hnot : boxPoint e3 j t y ∉ boxSetND e3 L := fun hm => by
      have := (hm j).2; rw [boxPoint_inner_same] at this; linarith
    exact sub_eq_zero.mpr (hout _ hnot)
  have hlt : ∀ t : ℝ, t ≤ -L / 2 → g (boxPoint e3 j t y) = 0 := fun t ht => by
    have hnot : boxPoint e3 j t y ∉ boxSetND e3 L := fun hm => by
      have := (hm j).1; rw [boxPoint_inner_same] at this; linarith
    exact sub_eq_zero.mpr (hout _ hnot)
  have hhi0 : g (boxPoint e3 j (L / 2) y) = 0 := by
    have hcont : Continuous (fun t : ℝ => g (boxPoint e3 j t y)) :=
      hg.continuous.comp (continuous_boxPoint_t e3 j y)
    have ht1 : Tendsto (fun t : ℝ => g (boxPoint e3 j t y)) (𝓝[>] (L / 2))
        (𝓝 (g (boxPoint e3 j (L / 2) y))) :=
      (hcont.tendsto (L / 2)).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ => g (boxPoint e3 j t y)) (𝓝[>] (L / 2)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hgt t ht).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hlo0 : g (boxPoint e3 j (-L / 2) y) = 0 := hlt (-L / 2) le_rfl
  have hdhi : dirDerivR e3 j γ₁ (boxPoint e3 j (L / 2) y) -
      dirDerivR e3 j γ₂ (boxPoint e3 j (L / 2) y) = 0 := by
    have hd1 : HasDerivWithinAt (fun t : ℝ => g (boxPoint e3 j t y))
        (dirDerivR e3 j γ₁ (boxPoint e3 j (L / 2) y) -
          dirDerivR e3 j γ₂ (boxPoint e3 j (L / 2) y)) (Set.Ici (L / 2)) (L / 2) :=
      (hgp (L / 2)).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun t : ℝ => g (boxPoint e3 j t y)) 0 (Set.Ici (L / 2)) (L / 2) :=
      (hasDerivWithinAt_const (L / 2) (Set.Ici (L / 2)) (0 : ℝ)).congr
        (fun t ht => by
          rcases eq_or_lt_of_le ht with rfl | hlt'
          · exact hhi0
          · exact hgt t hlt') hhi0
    exact (uniqueDiffWithinAt_Ici (L / 2)).eq_deriv _ hd1 hd2
  have hdlo : dirDerivR e3 j γ₁ (boxPoint e3 j (-L / 2) y) -
      dirDerivR e3 j γ₂ (boxPoint e3 j (-L / 2) y) = 0 := by
    have hd1 : HasDerivWithinAt (fun t : ℝ => g (boxPoint e3 j t y))
        (dirDerivR e3 j γ₁ (boxPoint e3 j (-L / 2) y) -
          dirDerivR e3 j γ₂ (boxPoint e3 j (-L / 2) y)) (Set.Iic (-L / 2)) (-L / 2) :=
      (hgp (-L / 2)).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun t : ℝ => g (boxPoint e3 j t y)) 0
        (Set.Iic (-L / 2)) (-L / 2) :=
      (hasDerivWithinAt_const (-L / 2) (Set.Iic (-L / 2)) (0 : ℝ)).congr
        (fun t ht => hlt t ht) hlo0
    exact (uniqueDiffWithinAt_Iic (-L / 2)).eq_deriv _ hd1 hd2
  exact ⟨sub_eq_zero.mp hhi0, sub_eq_zero.mp hlo0, sub_eq_zero.mp hdhi, sub_eq_zero.mp hdlo⟩

/-! ## Section 1: Weak `H¹(Q_L)` Isotropic DtN, Exact Alessandrini, Quasimodes & Mollification -/

section WeakH1IsotropicDtN

/-- Scalar isotropic conductivity tensor `γ(x) I₃`. -/
def isoMat (γ : R3 → ℝ) (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma isoMat_cont {γ : R3 → ℝ} (hγ : Continuous γ) (i j : Fin 3) :
    Continuous (fun x : R3 => isoMat γ x i j) := by
  unfold isoMat
  by_cases hij : i = j
  · subst hij; simpa using hγ
  · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, mul_zero]
    exact continuous_const

lemma isAnisoElliptic_isoMat {c_min C_max : ℝ} {γ : R3 → ℝ}
    (hγ_bd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max) :
    IsAnisoElliptic c_min C_max (isoMat γ) := by
  intro x
  refine ⟨?_, fun v => ?_⟩
  · unfold isoMat
    ext i j
    simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · have hq : dotProduct v ((isoMat γ x).mulVec v) = γ x * ∑ i : Fin 3, v i ^ 2 := by
      unfold isoMat
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hq]
    exact ⟨mul_le_mul_of_nonneg_right (hγ_bd x).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_le_mul_of_nonneg_right (hγ_bd x).2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

/-- Unique weak `H¹(Q_L)` `γ`-harmonic Dirichlet lift of `g ∈ H¹(Q_L)` via Lax–Milgram. -/
noncomputable def weakIsoLift {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ_c : Continuous γ) (hγ_bd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max)
    (g : H1Box3 L) : H1Box3 L :=
  weakAnisoDirichletLift hL hc_min (isoMat_cont hγ_c) (isAnisoElliptic_isoMat hγ_bd) g

/-- Realizable weak conormal DtN pairing `⟨Λ_γ g, h⟩ = ∫_{Q_L} γ ⟨∇u_g, ∇h⟩ dx` on `H¹(Q_L)`. -/
noncomputable def weakIsoDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ_c : Continuous γ) (hγ_bd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max)
    (g h : H1Box3 L) : ℝ :=
  weakAnisoDtNPairing hL hc_min (isoMat_cont hγ_c) (isAnisoElliptic_isoMat hγ_bd) g h

/-- Realizable weak `H¹(Q_L)` DtN operator-norm discrepancy bound `‖Λ_{γ₁} - Λ_{γ₂}‖ ≤ δ`. -/
def HasWeakH1DtNBound {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_c : Continuous γ₁) (hγ₂_c : Continuous γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) (δ : ℝ) : Prop :=
  ∀ g h : H1Box3 L,
    |weakIsoDtN hL hc_min hγ₁_c hγ₁_bd g h - weakIsoDtN hL hc_min hγ₂_c hγ₂_bd g h| ≤
      δ * ‖g‖ * ‖h‖

/-- Bilinear complexification of `weakIsoDtN` acting on `(g_re, g_im), (h_re, h_im) ∈ H¹ × H¹`. -/
noncomputable def cplxWeakIsoDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ_c : Continuous γ) (hγ_bd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max)
    (g h : H1Box3 L × H1Box3 L) : ℂ :=
  ⟨weakIsoDtN hL hc_min hγ_c hγ_bd g.1 h.1 - weakIsoDtN hL hc_min hγ_c hγ_bd g.2 h.2,
   weakIsoDtN hL hc_min hγ_c hγ_bd g.1 h.2 + weakIsoDtN hL hc_min hγ_c hγ_bd g.2 h.1⟩

/-- **Complexified weak `H¹(Q_L)` DtN discrepancy bound:**
if `|⟨(Λ_{γ₁} - Λ_{γ₂}) g, h⟩| ≤ δ ‖g‖ ‖h‖` on real `H¹(Q_L)`, then for any complex pairs
`g = (g_re, g_im)` and `h = (h_re, h_im)`:
`‖⟨(Λ_{γ₁} - Λ_{γ₂}) g, h⟩_ℂ‖ ≤ 4 δ √(‖g_re‖² + ‖g_im‖²) √(‖h_re‖² + ‖h_im‖²)`. -/
theorem norm_cplxWeakIsoDtN_sub_le {L c_min C_max δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hδ : 0 ≤ δ) {γ₁ γ₂ : R3 → ℝ} (hγ₁_c : Continuous γ₁) (hγ₂_c : Continuous γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hbound : HasWeakH1DtNBound hL hc_min hγ₁_c hγ₂_c hγ₁_bd hγ₂_bd δ)
    (g h : H1Box3 L × H1Box3 L) :
    ‖cplxWeakIsoDtN hL hc_min hγ₁_c hγ₁_bd g h - cplxWeakIsoDtN hL hc_min hγ₂_c hγ₂_bd g h‖ ≤
      4 * δ * Real.sqrt (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2) * Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2) := by
  set z := cplxWeakIsoDtN hL hc_min hγ₁_c hγ₁_bd g h - cplxWeakIsoDtN hL hc_min hγ₂_c hγ₂_bd g h
  have hz_le : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  have h11 := hbound g.1 h.1
  have h22 := hbound g.2 h.2
  have h12 := hbound g.1 h.2
  have h21 := hbound g.2 h.1
  have hre : |z.re| ≤ δ * ‖g.1‖ * ‖h.1‖ + δ * ‖g.2‖ * ‖h.2‖ := by
    have heq : z.re =
        (weakIsoDtN hL hc_min hγ₁_c hγ₁_bd g.1 h.1 - weakIsoDtN hL hc_min hγ₂_c hγ₂_bd g.1 h.1) -
        (weakIsoDtN hL hc_min hγ₁_c hγ₁_bd g.2 h.2 -
          weakIsoDtN hL hc_min hγ₂_c hγ₂_bd g.2 h.2) := by
      simp [z, cplxWeakIsoDtN]; ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add h11 h22)
  have him : |z.im| ≤ δ * ‖g.1‖ * ‖h.2‖ + δ * ‖g.2‖ * ‖h.1‖ := by
    have heq : z.im =
        (weakIsoDtN hL hc_min hγ₁_c hγ₁_bd g.1 h.2 - weakIsoDtN hL hc_min hγ₂_c hγ₂_bd g.1 h.2) +
        (weakIsoDtN hL hc_min hγ₁_c hγ₁_bd g.2 h.1 -
          weakIsoDtN hL hc_min hγ₂_c hγ₂_bd g.2 h.1) := by
      simp [z, cplxWeakIsoDtN]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add h12 h21)
  have hg1 : ‖g.1‖ ≤ Real.sqrt (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg g.1)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖g.2‖]))
  have hg2 : ‖g.2‖ ≤ Real.sqrt (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg g.2)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖g.1‖]))
  have hh1 : ‖h.1‖ ≤ Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg h.1)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖h.2‖]))
  have hh2 : ‖h.2‖ ≤ Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg h.2)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖h.1‖]))
  have hsum : (‖g.1‖ + ‖g.2‖) * (‖h.1‖ + ‖h.2‖) ≤
      4 * Real.sqrt (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2) * Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2) := by
    have hA : ‖g.1‖ + ‖g.2‖ ≤ 2 * Real.sqrt (‖g.1‖ ^ 2 + ‖g.2‖ ^ 2) := by linarith
    have hB : ‖h.1‖ + ‖h.2‖ ≤ 2 * Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2) := by linarith
    nlinarith [norm_nonneg g.1, norm_nonneg g.2, norm_nonneg h.1, norm_nonneg h.2]
  have hfac : δ * ‖g.1‖ * ‖h.1‖ + δ * ‖g.2‖ * ‖h.2‖ + (δ * ‖g.1‖ * ‖h.2‖ + δ * ‖g.2‖ * ‖h.1‖) =
      δ * ((‖g.1‖ + ‖g.2‖) * (‖h.1‖ + ‖h.2‖)) := by ring
  have hstep := mul_le_mul_of_nonneg_left hsum hδ
  linarith

/-- **Gradient energy bound for weak `γ`-harmonic lifts:**
`‖∇u_g‖_{L²(Q_L)} ≤ (C_max / c_min) * ‖∇g‖_{L²(Q_L)}`. -/
theorem h1Grad_weakIsoLift_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ_c : Continuous γ) (hγ_bd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max)
    (g : H1Box3 L) :
    ‖h1GradLp L (weakIsoLift hL hc_min hγ_c hγ_bd g)‖ ≤ (C_max / c_min) * ‖h1GradLp L g‖ := by
  set u := weakIsoLift hL hc_min hγ_c hγ_bd g
  have hC : 0 < C_max := lt_of_lt_of_le hc_min (hγ_bd 0).1 |>.trans_le (hγ_bd 0).2
  have hA := isoMat_cont hγ_c
  have hE := isAnisoElliptic_isoMat hγ_bd
  have hharm : h1AnisoBilin L (isoMat γ) u (u - g) = 0 :=
    weakAnisoDirichletLift_harmonic hL hc_min hA hE g (u - g)
      (weakAnisoDirichletLift_sub_mem hL hc_min hA hE g)
  rw [h1AnisoBilin_sub_right hc_min hA hE] at hharm
  have heq : h1AnisoBilin L (isoMat γ) u u = h1AnisoBilin L (isoMat γ) u g := sub_eq_zero.mp hharm
  have hlo : c_min * ‖h1GradLp L u‖ ^ 2 ≤ h1AnisoBilin L (isoMat γ) u u :=
    h1AnisoBilin_ge_elliptic hc_min hA hE u
  have hhi : |h1AnisoBilin L (isoMat γ) u g| ≤ C_max * ‖h1GradLp L u‖ * ‖h1GradLp L g‖ := by
    have h1 := abs_h1AnisoBilin_le hc_min hA hE u g
    unfold h1GradNormSq at h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  have hle : c_min * ‖h1GradLp L u‖ ^ 2 ≤ C_max * ‖h1GradLp L u‖ * ‖h1GradLp L g‖ :=
    hlo.trans (heq.le.trans (le_abs_self _ |>.trans hhi))
  by_cases hu0 : ‖h1GradLp L u‖ = 0
  · rw [hu0]; positivity
  · have hupos : 0 < ‖h1GradLp L u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have hmul : c_min * ‖h1GradLp L u‖ ≤ C_max * ‖h1GradLp L g‖ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_min]
    linarith

/-- **Exact Weak `H¹(Q_L)` Alessandrini Identity for ANY Continuous Elliptic Conductivities:**
`weakIsoDtN γ₁ g h - weakIsoDtN γ₂ g h = h1AnisoBilin L (isoMat (γ₁ - γ₂)) u₁ u₂`
with ZERO `C²` regularity hypothesis! -/
theorem weakIso_alessandrini_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_c : Continuous γ₁) (hγ₂_c : Continuous γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (g h : H1Box3 L) :
    weakIsoDtN hL hc_min hγ₁_c hγ₁_bd g h - weakIsoDtN hL hc_min hγ₂_c hγ₂_bd g h =
      h1AnisoBilin L (isoMat γ₁) (weakIsoLift hL hc_min hγ₁_c hγ₁_bd g)
          (weakIsoLift hL hc_min hγ₂_c hγ₂_bd h) -
        h1AnisoBilin L (isoMat γ₂) (weakIsoLift hL hc_min hγ₁_c hγ₁_bd g)
          (weakIsoLift hL hc_min hγ₂_c hγ₂_bd h) := by
  set u₁ := weakIsoLift hL hc_min hγ₁_c hγ₁_bd g
  set u₂ := weakIsoLift hL hc_min hγ₂_c hγ₂_bd h
  have hA₁ := isoMat_cont hγ₁_c
  have hA₂ := isoMat_cont hγ₂_c
  have hE₁ := isAnisoElliptic_isoMat hγ₁_bd
  have hE₂ := isAnisoElliptic_isoMat hγ₂_bd
  have h1 : weakIsoDtN hL hc_min hγ₁_c hγ₁_bd g h = h1AnisoBilin L (isoMat γ₁) u₁ u₂ := by
    unfold weakIsoDtN weakAnisoDtNPairing
    have hd : h1AnisoBilin L (isoMat γ₁) u₁ (u₂ - h) = 0 :=
      weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ g (u₂ - h)
        (weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ h)
    rw [h1AnisoBilin_sub_right hc_min hA₁ hE₁] at hd
    change h1AnisoBilin L (isoMat γ₁) u₁ h = h1AnisoBilin L (isoMat γ₁) u₁ u₂
    linarith
  have h2 : weakIsoDtN hL hc_min hγ₂_c hγ₂_bd g h = h1AnisoBilin L (isoMat γ₂) u₁ u₂ := by
    rw [weakIsoDtN, weakAnisoDtNPairing_symm hL hc_min hA₂ hE₂ g h]
    unfold weakAnisoDtNPairing
    have hd : h1AnisoBilin L (isoMat γ₂) u₂ (u₁ - g) = 0 :=
      weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ h (u₁ - g)
        (weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ g)
    rw [h1AnisoBilin_sub_right hc_min hA₂ hE₂] at hd
    rw [h1AnisoBilin_symm (fun x => (hE₂ x).1) u₂ u₁] at hd
    change h1AnisoBilin L (isoMat γ₂) u₂ g = h1AnisoBilin L (isoMat γ₂) u₁ u₂
    linarith
  linarith

/-- **Exact `L^∞` Perturbation Bound for Weak `H¹(Q_L)` DtN Operators:**
if `|γ₁(x) - γ₂(x)| ≤ ε_∞` everywhere on `Q_L`, then
`|weakIsoDtN γ₁ g h - weakIsoDtN γ₂ g h| ≤ ε_∞ (C_max / c_min)² ‖g‖_{H¹} ‖h‖_{H¹}`! -/
theorem weakIsoDtN_perturb_sup_H1 {L c_min C_max ε_inf : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hε : 0 ≤ ε_inf) {γ₁ γ₂ : R3 → ℝ} (hγ₁_c : Continuous γ₁) (hγ₂_c : Continuous γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdiff : ∀ x : R3, |γ₁ x - γ₂ x| ≤ ε_inf) :
    HasWeakH1DtNBound hL hc_min hγ₁_c hγ₂_c hγ₁_bd hγ₂_bd
      (ε_inf * (C_max / c_min) ^ 2) := by
  intro g h
  rw [weakIso_alessandrini_H1 hL hc_min hγ₁_c hγ₂_c hγ₁_bd hγ₂_bd g h]
  set u₁ := weakIsoLift hL hc_min hγ₁_c hγ₁_bd g
  set u₂ := weakIsoLift hL hc_min hγ₂_c hγ₂_bd h
  have hC : 0 < C_max := lt_of_lt_of_le hc_min (hγ₁_bd 0).1 |>.trans_le (hγ₁_bd 0).2
  have hbilin_diff :
      |h1AnisoBilin L (isoMat γ₁) u₁ u₂ - h1AnisoBilin L (isoMat γ₂) u₁ u₂| ≤
        ε_inf * ‖h1GradLp L u₁‖ * ‖h1GradLp L u₂‖ := by
    have hdot_iso : ∀ (γ : R3 → ℝ) (x : R3),
        dotProduct (fun i : Fin 3 => (u₁.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
          ((isoMat γ x).mulVec (fun j : Fin 3 => (u₂.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) =
        γ x * ⟪gradProjCLM (u₁.1 x), gradProjCLM (u₂.1 x)⟫ := fun γ x => by
      unfold isoMat
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [gradProjCLM, WithLp.ofLp_toLp]
    have hgrad_ae : ∀ (u : H1Box3 L),
        (fun x => gradProjCLM (u.1 x)) =ᵐ[μBox3 L] (h1GradLp L u : R3 → EuclideanSpace ℝ (Fin 3)) :=
      fun u => by
        change (fun x => gradProjCLM (u.1 x)) =ᵐ[μBox3 L]
          (ContinuousLinearMap.compLp gradProjCLM u.1 : R3 → EuclideanSpace ℝ (Fin 3))
        exact Filter.EventuallyEq.symm (ContinuousLinearMap.coeFn_compLp gradProjCLM u.1)
    have hprod_int : Integrable (fun x : R3 =>
        ‖(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ *
          ‖(h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x‖) (μBox3 L) := by
      have h1 := (Lp.memLp (h1GradLp L u₁)).norm
      have h2 := (Lp.memLp (h1GradLp L u₂)).norm
      exact h1.integrable_mul h2
    have hint_iso : ∀ (γ : R3 → ℝ), Continuous γ → (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) →
        Integrable (fun x : R3 =>
          γ x * ⟪gradProjCLM (u₁.1 x), gradProjCLM (u₂.1 x)⟫) (μBox3 L) := fun γ hγ hγb => by
      have hae : (fun x : R3 => γ x * ⟪gradProjCLM (u₁.1 x), gradProjCLM (u₂.1 x)⟫) =ᵐ[μBox3 L]
          fun x => γ x * ⟪(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x,
            (h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x⟫ := by
        filter_upwards [hgrad_ae u₁, hgrad_ae u₂] with x h1 h2
        rw [h1, h2]
      refine (hprod_int.const_mul C_max).mono' ?_ ?_
      · exact (hγ.aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable (h1GradLp L u₁)).inner
            (Lp.aestronglyMeasurable (h1GradLp L u₂)))).congr hae.symm
      · filter_upwards [hae] with x hx
        rw [hx, Real.norm_eq_abs, abs_mul]
        have hγx : |γ x| ≤ C_max := by
          rw [abs_of_pos (lt_of_lt_of_le hc_min (hγb x).1)]; exact (hγb x).2
        calc |γ x| * |⟪(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x,
                (h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x⟫|
            ≤ C_max * (‖(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ *
                ‖(h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x‖) :=
              mul_le_mul hγx (abs_real_inner_le_norm _ _) (abs_nonneg _) hC.le
          _ = C_max * (‖(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ *
                ‖(h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x‖) := rfl
    have heq_sub : h1AnisoBilin L (isoMat γ₁) u₁ u₂ - h1AnisoBilin L (isoMat γ₂) u₁ u₂ =
        ∫ x, (γ₁ x - γ₂ x) * ⟪(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x,
          (h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x⟫ ∂(μBox3 L) := by
      unfold h1AnisoBilin
      simp_rw [hdot_iso]
      rw [← integral_sub (hint_iso γ₁ hγ₁_c hγ₁_bd) (hint_iso γ₂ hγ₂_c hγ₂_bd)]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae u₁, hgrad_ae u₂] with x h1 h2
      rw [h1, h2]; ring
    rw [heq_sub]
    have hcs_lp : ∫ x, ‖(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ *
          ‖(h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ ∂(μBox3 L) ≤
        ‖h1GradLp L u₁‖ * ‖h1GradLp L u₂‖ := by
      have h1 := Lp.memLp (h1GradLp L u₁)
      have h2 := Lp.memLp (h1GradLp L u₂)
      have h_inner := abs_real_inner_le_norm (h1.norm.toLp _) (h2.norm.toLp _)
      rw [MeasureTheory.L2.inner_def] at h_inner
      have hint_eq : ∫ x, ⟪(h1.norm.toLp _ : R3 → ℝ) x, (h2.norm.toLp _ : R3 → ℝ) x⟫ ∂(μBox3 L) =
          ∫ x, ‖(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ *
            ‖(h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ ∂(μBox3 L) := by
        refine integral_congr_ae ?_
        filter_upwards [h1.norm.coeFn_toLp, h2.norm.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
        exact mul_comm _ _
      have hn1 : ‖h1.norm.toLp _‖ = ‖h1GradLp L u₁‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        exact congrArg ENNReal.toReal (eLpNorm_norm _ (Lp.aestronglyMeasurable _))
      have hn2 : ‖h2.norm.toLp _‖ = ‖h1GradLp L u₂‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        exact congrArg ENNReal.toReal (eLpNorm_norm _ (Lp.aestronglyMeasurable _))
      rw [hint_eq, hn1, hn2] at h_inner
      exact (le_abs_self _).trans h_inner
    have habs_int : |∫ x, (γ₁ x - γ₂ x) * ⟪(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x,
          (h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x⟫ ∂(μBox3 L)| ≤
        ∫ x, ε_inf * (‖(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ *
          ‖(h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x‖) ∂(μBox3 L) := by
      refine (abs_integral_le_integral_abs).trans ?_
      refine integral_mono_ae ?_ (hprod_int.const_mul ε_inf) ?_
      · exact ((hint_iso γ₁ hγ₁_c hγ₁_bd).sub (hint_iso γ₂ hγ₂_c hγ₂_bd) |>.congr (by
          filter_upwards [hgrad_ae u₁, hgrad_ae u₂] with x h1 h2
          simp only [Pi.sub_apply]; rw [h1, h2]; ring)).abs
      · refine Eventually.of_forall fun x => ?_
        dsimp only
        rw [abs_mul]
        exact mul_le_mul (hdiff x) (abs_real_inner_le_norm _ _) (abs_nonneg _) hε
    calc |∫ x, (γ₁ x - γ₂ x) * ⟪(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x,
              (h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x⟫ ∂(μBox3 L)|
        ≤ ∫ x, ε_inf * (‖(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ *
            ‖(h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x‖) ∂(μBox3 L) := habs_int
      _ = ε_inf * ∫ x, ‖(h1GradLp L u₁ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ *
            ‖(h1GradLp L u₂ : R3 → EuclideanSpace ℝ (Fin 3)) x‖ ∂(μBox3 L) :=
          integral_const_mul _ _
      _ ≤ ε_inf * (‖h1GradLp L u₁‖ * ‖h1GradLp L u₂‖) := mul_le_mul_of_nonneg_left hcs_lp hε
      _ = ε_inf * ‖h1GradLp L u₁‖ * ‖h1GradLp L u₂‖ := by ring
  have hu₁ := h1Grad_weakIsoLift_le hL hc_min hγ₁_c hγ₁_bd g
  have hu₂ := h1Grad_weakIsoLift_le hL hc_min hγ₂_c hγ₂_bd h
  have hgn : ‖h1GradLp L g‖ ≤ ‖g‖ := by
    have hsq := h1_norm_sq_eq L g
    have hnn : 0 ≤ h1ValNormSq L g := sq_nonneg _
    unfold h1GradNormSq at hsq
    nlinarith [norm_nonneg (h1GradLp L g), norm_nonneg g]
  have hhn : ‖h1GradLp L h‖ ≤ ‖h‖ := by
    have hsq := h1_norm_sq_eq L h
    have hnn : 0 ≤ h1ValNormSq L h := sq_nonneg _
    unfold h1GradNormSq at hsq
    nlinarith [norm_nonneg (h1GradLp L h), norm_nonneg h]
  calc |h1AnisoBilin L (isoMat γ₁) u₁ u₂ - h1AnisoBilin L (isoMat γ₂) u₁ u₂|
      ≤ ε_inf * ‖h1GradLp L u₁‖ * ‖h1GradLp L u₂‖ := hbilin_diff
    _ ≤ ε_inf * ((C_max / c_min) * ‖h1GradLp L g‖) * ((C_max / c_min) * ‖h1GradLp L h‖) := by
        gcongr
    _ ≤ ε_inf * ((C_max / c_min) * ‖g‖) * ((C_max / c_min) * ‖h‖) := by
        gcongr
    _ = ε_inf * (C_max / c_min) ^ 2 * ‖g‖ * ‖h‖ := by ring

/-- **Exact 3D Box Divergence Integration by Parts for `C¹` Test Functions:**
for `F : Fin 3 → R3 → ℝ` with each `F j ∈ C¹` and ANY `φ ∈ C¹` vanishing on `∂(boxSetND e3 L)`:
`∫_{Q_L} ∑_j F_j (∂_j φ) = -∫_{Q_L} (∑_j ∂_j F_j) φ`. -/
lemma box_div_ibp_C1 {L : ℝ} (hL : 0 < L) {F : Fin 3 → R3 → ℝ}
    (hF : ∀ j : Fin 3, ContDiff ℝ 1 (F j)) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint e3 j (L / 2) y) = 0 ∧ φ (boxPoint e3 j (-L / 2) y) = 0) :
    ∫ x in boxSetND e3 L, ∑ j : Fin 3, F j x * dirDerivR e3 j φ x =
      -(∫ x in boxSetND e3 L, (∑ j : Fin 3, dirDerivR e3 j (F j) x) * φ x) := by
  have hF_c : ∀ j : Fin 3, Continuous (F j) := fun j => (hF j).continuous
  have hdF_c : ∀ j : Fin 3, Continuous (dirDerivR e3 j (F j)) := fun j =>
    continuous_dirDerivR e3 j (hF j)
  have hdφ_c : ∀ j : Fin 3, Continuous (dirDerivR e3 j φ) := fun j =>
    continuous_dirDerivR e3 j hφ
  have hcoord : ∀ j : Fin 3,
      ∫ x in boxSetND e3 L, (F j x * dirDerivR e3 j φ x + dirDerivR e3 j (F j) x * φ x) = 0 := by
    intro j
    have hcont_j : Continuous (fun x : R3 =>
        F j x * dirDerivR e3 j φ x + dirDerivR e3 j (F j) x * φ x) :=
      ((hF_c j).mul (hdφ_c j)).add ((hdF_c j).mul hφ.continuous)
    rw [integral_boxSetND_eq_iteratedR e3 hL j hcont_j]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ => F j (boxPoint e3 j s y) * φ (boxPoint e3 j s y))
        (F j (boxPoint e3 j t y) * dirDerivR e3 j φ (boxPoint e3 j t y) +
          dirDerivR e3 j (F j) (boxPoint e3 j t y) * φ (boxPoint e3 j t y)) t := fun t => by
      have h1 : HasDerivAt (fun s => F j (boxPoint e3 j s y))
          (dirDerivR e3 j (F j) (boxPoint e3 j t y)) t :=
        hasDerivAt_comp_boxPointR e3 j t y ((hF j).differentiable (by simp) _)
      have h2 : HasDerivAt (fun s => φ (boxPoint e3 j s y))
          (dirDerivR e3 j φ (boxPoint e3 j t y)) t :=
        hasDerivAt_comp_boxPointR e3 j t y (hφ.differentiable (by simp) _)
      convert h1.mul h2 using 1; ring
    have hcont_t : Continuous (fun t : ℝ =>
        F j (boxPoint e3 j t y) * dirDerivR e3 j φ (boxPoint e3 j t y) +
          dirDerivR e3 j (F j) (boxPoint e3 j t y) * φ (boxPoint e3 j t y)) :=
      hcont_j.comp (continuous_boxPoint_t e3 j y)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont_t.intervalIntegrable (-L / 2) (L / 2)),
      (hφ_bdry j y hy).1, (hφ_bdry j y hy).2, mul_zero, mul_zero, sub_self]
  have hsum_zero : ∫ x in boxSetND e3 L,
      ((∑ j : Fin 3, F j x * dirDerivR e3 j φ x) +
        (∑ j : Fin 3, dirDerivR e3 j (F j) x) * φ x) = 0 := by
    have heq : (fun x : R3 => (∑ j : Fin 3, F j x * dirDerivR e3 j φ x) +
          (∑ j : Fin 3, dirDerivR e3 j (F j) x) * φ x) =
        fun x => ∑ j : Fin 3, (F j x * dirDerivR e3 j φ x + dirDerivR e3 j (F j) x * φ x) := by
      funext x
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [heq, integral_finset_sum_loc]
    · exact Finset.sum_eq_zero fun j _ => hcoord j
    · intro j _
      exact integrableOn_boxSetND_of_continuousR e3 L
        (((hF_c j).mul (hdφ_c j)).add ((hdF_c j).mul hφ.continuous))
  have hint1 : IntegrableOn (fun x => ∑ j : Fin 3, F j x * dirDerivR e3 j φ x)
      (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L
      (cont_finset_sum _ fun j _ => (hF_c j).mul (hdφ_c j))
  have hint2 : IntegrableOn (fun x => (∑ j : Fin 3, dirDerivR e3 j (F j) x) * φ x)
      (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L
      ((cont_finset_sum _ fun j _ => hdF_c j).mul hφ.continuous)
  rw [integral_add hint1 hint2] at hsum_zero
  linarith

/-- **Real-valued divergence operator `div(γ ∇w) = ∑_j ∂_j (γ ∂_j w)` on `ℝ³`.** -/
noncomputable def divIsoOp3R (γ w : R3 → ℝ) (x : R3) : ℝ :=
  ∑ j : Fin 3, dirDerivR e3 j (fun y => γ y * dirDerivR e3 j w y) x

/-- **Lax–Milgram Quasimode-to-Weak-Lift `H¹(Q_L)` Error Bound (Zero `C²` Corner Obstruction!):**
for ANY `C²` conductivity `γ` (`c_min ≤ γ ≤ C_max`) and ANY `C²` function `w : R3 → ℝ`,
letting `u := weakIsoLift γ (embH1 w)` be the unique weak `H¹(Q_L)` `γ`-harmonic Dirichlet lift
of `w` and `r := -divIsoOp3R γ w` its interior PDE residual:
`‖h1GradLp L (embH1 w - u)‖ ≤ (L / (Real.sqrt 6 * c_min)) * √(∫_{Q_L} (r x)² dx)`! -/
theorem weakIso_quasimode_H1_error {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ w : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hw : ContDiff ℝ 2 w)
    (hγ_bd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max) :
    let g := embH1 L hL w (hw.of_le (by simp))
    let u := weakIsoLift hL hc_min hγ.continuous hγ_bd g
    let r : R3 → ℝ := fun x => -divIsoOp3R γ w x
    ‖h1GradLp L (g - u)‖ ≤
      (L / (Real.sqrt 6 * c_min)) * Real.sqrt (∫ x in boxSetND e3 L, (r x) ^ 2) := by
  intro g u r
  have hA := isoMat_cont hγ.continuous
  have hE := isAnisoElliptic_isoMat hγ_bd
  have hgu_mem : g - u ∈ H10Box3 L hL := by
    have h1 := weakAnisoDirichletLift_sub_mem hL hc_min hA hE g
    have h2 : g - u = -(u - g) := by abel
    rw [h2]
    exact Submodule.neg_mem _ h1
  have hcont_r : Continuous r := by
    unfold r divIsoOp3R
    refine (cont_finset_sum _ fun j _ => ?_).neg
    have hprod : ContDiff ℝ 1 (fun y => γ y * dirDerivR e3 j w y) :=
      (hγ.of_le (by norm_num)).mul ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp
        (hw.fderiv_right (m := 1) (by norm_num)))
    exact continuous_dirDerivR e3 j hprod
  have hr_lp : MemLp r 2 (μBox3 L) := memLp_two_μBox3_of_continuous L hcont_r
  have hweak_all : ∀ φ ∈ H10Box3 L hL,
      h1AnisoBilin L (isoMat γ) g φ = ⟪hr_lp.toLp r, h1ValLp L φ⟫ := by
    refine H10Box3_closed_prop hL ?_ ?_
    · have hc1 : Continuous (fun φ : H1Box3 L => h1AnisoBilin L (isoMat γ) g φ) :=
        continuous_h1AnisoBilin_right hc_min hA hE g
      have hc2 : Continuous (fun φ : H1Box3 L => ⟪hr_lp.toLp r, h1ValLp L φ⟫) :=
        continuous_const.inner (h1ValLp L).continuous
      exact isClosed_eq hc1 hc2
    · intro φ hφ hφ_bdry
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
      rw [h1AnisoBilin_embH1 hL (isoMat γ) (hw.of_le (by norm_num)) hφ1]
      have hF_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun y => γ y * dirDerivR e3 j w y) := fun j =>
        (hγ.of_le (by norm_num)).mul ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp
          (hw.fderiv_right (m := 1) (by norm_num)))
      have hibp := box_div_ibp_C1 hL hF_cd hφ1 hφ_bdry
      have hlhs : anisoWeakBilin L (isoMat γ) w φ =
          ∫ x in boxSetND e3 L, ∑ j : Fin 3, (γ x * dirDerivR e3 j w x) * dirDerivR e3 j φ x := by
        unfold anisoWeakBilin anisoWeakEnergy isoMat
        refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [gradVec, dirDerivR, e3, EuclideanSpace.basisFun_apply]; ring
      have hrhs : ⟪hr_lp.toLp r, h1ValLp L (embH1 L hL φ hφ1)⟫ =
          -(∫ x in boxSetND e3 L,
            (∑ j : Fin 3, dirDerivR e3 j (fun y => γ y * dirDerivR e3 j w y) x) *
            φ x) := by
        rw [MeasureTheory.L2.inner_def]
        have hval_ae : (h1ValLp L (embH1 L hL φ hφ1) : R3 → ℝ) =ᵐ[μBox3 L] φ := by
          filter_upwards [ContinuousLinearMap.coeFn_compLp valProjCLM (embH1 L hL φ hφ1).1,
            (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ1)).coeFn_toLp] with x h1 h2
          change (ContinuousLinearMap.compLp valProjCLM (embH1 L hL φ hφ1).1 : R3 → ℝ) x = φ x
          rw [h1]
          change valProjCLM ((memLp_two_μBox3_of_continuous L
            (continuous_jet4 hφ1)).toLp (jet4 φ) x) = φ x
          rw [h2]; simp [valProjCLM, jet4]
        have heq_int : ∫ x, ⟪(hr_lp.toLp r : R3 → ℝ) x,
              (h1ValLp L (embH1 L hL φ hφ1) : R3 → ℝ) x⟫ ∂(μBox3 L) =
            ∫ x in boxSetND e3 L, -(divIsoOp3R γ w x * φ x) := by
          refine integral_congr_ae ?_
          filter_upwards [hr_lp.coeFn_toLp, hval_ae] with x h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial]
          dsimp only [r]; ring
        rw [heq_int, integral_neg]
        unfold divIsoOp3R; rfl
      rw [hlhs, hrhs]; exact hibp
  have hharm : h1AnisoBilin L (isoMat γ) u (g - u) = 0 :=
    weakAnisoDirichletLift_harmonic hL hc_min hA hE g (g - u) hgu_mem
  have hB_eq : h1AnisoBilin L (isoMat γ) (g - u) (g - u) = ⟪hr_lp.toLp r, h1ValLp L (g - u)⟫ := by
    rw [h1AnisoBilin_sub_left hc_min hA hE, hharm, sub_zero]
    exact hweak_all (g - u) hgu_mem
  have hlo : c_min * ‖h1GradLp L (g - u)‖ ^ 2 ≤ h1AnisoBilin L (isoMat γ) (g - u) (g - u) :=
    h1AnisoBilin_ge_elliptic hc_min hA hE (g - u)
  have hpoinc := h10_poincare_ineq hL hgu_mem
  have hval_le : ‖h1ValLp L (g - u)‖ ≤ (L / Real.sqrt 6) * ‖h1GradLp L (g - u)‖ := by
    unfold h1ValNormSq h1GradNormSq at hpoinc
    have hsq : ‖h1ValLp L (g - u)‖ ^ 2 ≤ ((L / Real.sqrt 6) * ‖h1GradLp L (g - u)‖) ^ 2 := by
      have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have h12 : L ^ 2 / 12 ≤ L ^ 2 / 6 := by nlinarith [sq_nonneg L]
      calc ‖h1ValLp L (g - u)‖ ^ 2 ≤ (L ^ 2 / 12) * ‖h1GradLp L (g - u)‖ ^ 2 := hpoinc
        _ ≤ (L ^ 2 / 6) * ‖h1GradLp L (g - u)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
        _ = ((L / Real.sqrt 6) * ‖h1GradLp L (g - u)‖) ^ 2 := by
            rw [mul_pow, div_pow, h6]
    have hnn_r : 0 ≤ (L / Real.sqrt 6) * ‖h1GradLp L (g - u)‖ := by positivity
    nlinarith [norm_nonneg (h1ValLp L (g - u))]
  have hcs : |⟪hr_lp.toLp r, h1ValLp L (g - u)⟫| ≤ ‖hr_lp.toLp r‖ * ‖h1ValLp L (g - u)‖ :=
    abs_real_inner_le_norm _ _
  have hr_norm : ‖hr_lp.toLp r‖ = Real.sqrt (∫ x in boxSetND e3 L, (r x) ^ 2) := by
    have hsq : ‖hr_lp.toLp r‖ ^ 2 = ∫ x in boxSetND e3 L, (r x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hr_lp.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hle : c_min * ‖h1GradLp L (g - u)‖ ^ 2 ≤
      Real.sqrt (∫ x in boxSetND e3 L, (r x) ^ 2) *
        ((L / Real.sqrt 6) * ‖h1GradLp L (g - u)‖) := by
    calc c_min * ‖h1GradLp L (g - u)‖ ^ 2
        ≤ ⟪hr_lp.toLp r, h1ValLp L (g - u)⟫ := by linarith
      _ ≤ |⟪hr_lp.toLp r, h1ValLp L (g - u)⟫| := le_abs_self _
      _ ≤ ‖hr_lp.toLp r‖ * ‖h1ValLp L (g - u)‖ := hcs
      _ ≤ ‖hr_lp.toLp r‖ * ((L / Real.sqrt 6) * ‖h1GradLp L (g - u)‖) :=
          mul_le_mul_of_nonneg_left hval_le (norm_nonneg _)
      _ = Real.sqrt (∫ x in boxSetND e3 L, (r x) ^ 2) *
            ((L / Real.sqrt 6) * ‖h1GradLp L (g - u)‖) := by rw [hr_norm]
  by_cases h0 : ‖h1GradLp L (g - u)‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖h1GradLp L (g - u)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : c_min * ‖h1GradLp L (g - u)‖ ≤
        Real.sqrt (∫ x in boxSetND e3 L, (r x) ^ 2) * (L / Real.sqrt 6) := by nlinarith
    have h6pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos h6pos hc_min)]
    have hmul2 := mul_le_mul_of_nonneg_left hmul h6pos.le
    have hrhs : Real.sqrt 6 * (Real.sqrt (∫ x in boxSetND e3 L, (r x) ^ 2) * (L / Real.sqrt 6)) =
        L * Real.sqrt (∫ x in boxSetND e3 L, (r x) ^ 2) := by
      field_simp [h6pos.ne']
    linarith

private lemma norm_h1GradLp_le (L : ℝ) (a : H1Box3 L) : ‖h1GradLp L a‖ ≤ ‖a‖ := by
  have hsq := h1_norm_sq_eq L a
  unfold h1ValNormSq h1GradNormSq at hsq
  have hle : ‖h1GradLp L a‖ ^ 2 ≤ ‖a‖ ^ 2 := by linarith [sq_nonneg ‖h1ValLp L a‖]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _)))

private noncomputable def cplxBilin3D (L : ℝ) (γ : R3 → ℝ)
    (a b : H1Box3 L × H1Box3 L) : ℂ :=
  ⟨h1AnisoBilin L (isoMat γ) a.1 b.1 - h1AnisoBilin L (isoMat γ) a.2 b.2,
   h1AnisoBilin L (isoMat γ) a.1 b.2 + h1AnisoBilin L (isoMat γ) a.2 b.1⟩

private lemma cplxBilin3D_eq_flux_sub_div {L : ℝ} (hL : 0 < L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) {a b : R3 → ℂ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    cplxBilin3D L γ
      (embH1 L hL (fun x => (a x).re) (Complex.reCLM.contDiff.comp (ha.of_le (by norm_num))),
       embH1 L hL (fun x => (a x).im) (Complex.imCLM.contDiff.comp (ha.of_le (by norm_num))))
      (embH1 L hL (fun x => (b x).re) (Complex.reCLM.contDiff.comp (hb.of_le (by norm_num))),
       embH1 L hL (fun x => (b x).im) (Complex.imCLM.contDiff.comp (hb.of_le (by norm_num)))) =
    boxCondOutwardFluxND e3 L (fun x => (γ x : ℂ)) b a -
      ∫ x in boxSetND e3 L, b x * divCondOpND e3 (fun x => (γ x : ℂ)) a x := by
  have hg1 := box_cond_greens_first_identity_ND e3 hL
    (Complex.ofRealCLM.contDiff.comp hγ) hb ha
  have hre_a : ContDiff ℝ 1 (fun x => (a x).re) :=
    Complex.reCLM.contDiff.comp (ha.of_le (by norm_num))
  have him_a : ContDiff ℝ 1 (fun x => (a x).im) :=
    Complex.imCLM.contDiff.comp (ha.of_le (by norm_num))
  have hre_b : ContDiff ℝ 1 (fun x => (b x).re) :=
    Complex.reCLM.contDiff.comp (hb.of_le (by norm_num))
  have him_b : ContDiff ℝ 1 (fun x => (b x).im) :=
    Complex.imCLM.contDiff.comp (hb.of_le (by norm_num))
  have hc_sum : Continuous (fun x => ∑ j : Fin 3,
      (γ x : ℂ) * dirDeriv e3 j b x * dirDeriv e3 j a x) :=
    cont_finset_sum _ fun j _ =>
      ((Complex.continuous_ofReal.comp hγ.continuous).mul
        ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hb.continuous_fderiv (by simp)))).mul
        ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (ha.continuous_fderiv (by simp)))
  have hint_sum := integrableOn_boxSetND_of_continuous e3 L hc_sum
  have hd_re : ∀ (f : R3 → ℂ) (hf : ContDiff ℝ 1 f) (x : R3) (j : Fin 3),
      gradVec (fun y => (f y).re) x j = (dirDeriv e3 j f x).re := fun f hf x j => by
    unfold gradVec dirDeriv
    have h1 := (Complex.reCLM.hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.reCLM ∘ f) x (EuclideanSpace.single j 1) = _
    rw [h1, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
    simp only [e3, EuclideanSpace.basisFun_apply]
  have hd_im : ∀ (f : R3 → ℂ) (hf : ContDiff ℝ 1 f) (x : R3) (j : Fin 3),
      gradVec (fun y => (f y).im) x j = (dirDeriv e3 j f x).im := fun f hf x j => by
    unfold gradVec dirDeriv
    have h1 := (Complex.imCLM.hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.imCLM ∘ f) x (EuclideanSpace.single j 1) = _
    rw [h1, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
    simp only [e3, EuclideanSpace.basisFun_apply]
  have hemb_iso : ∀ (p q : R3 → ℝ) (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q),
      h1AnisoBilin L (isoMat γ) (embH1 L hL p hp) (embH1 L hL q hq) =
        ∫ x in boxSetND e3 L, ∑ j : Fin 3, γ x * gradVec p x j * gradVec q x j := by
    intro p q hp hq
    rw [h1AnisoBilin_embH1 hL (isoMat γ) hp hq]
    unfold anisoWeakBilin anisoWeakEnergy isoMat
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hterm : cplxBilin3D L γ
      (embH1 L hL (fun x => (a x).re) hre_a, embH1 L hL (fun x => (a x).im) him_a)
      (embH1 L hL (fun x => (b x).re) hre_b, embH1 L hL (fun x => (b x).im) him_b) =
      ∫ x in boxSetND e3 L, ∑ j : Fin 3, (γ x : ℂ) * dirDeriv e3 j b x * dirDeriv e3 j a x := by
    apply Complex.ext
    · have hrc := (Complex.reCLM.integral_comp_comm hint_sum).symm
      change _ = Complex.reCLM (∫ x in boxSetND e3 L, _)
      rw [hrc]
      simp only [cplxBilin3D, hemb_iso]
      have hc1 : Continuous (fun x => ∑ j : Fin 3,
          γ x * gradVec (fun y => (a y).re) x j * gradVec (fun y => (b y).re) x j) :=
        cont_finset_sum _ fun j _ =>
          (hγ.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (hre_a.continuous_fderiv (by simp)))).mul
            ((ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single j (1 : ℝ))).continuous.comp
              (hre_b.continuous_fderiv (by simp)))
      have hc2 : Continuous (fun x => ∑ j : Fin 3,
          γ x * gradVec (fun y => (a y).im) x j * gradVec (fun y => (b y).im) x j) :=
        cont_finset_sum _ fun j _ =>
          (hγ.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (him_a.continuous_fderiv (by simp)))).mul
            ((ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single j (1 : ℝ))).continuous.comp
              (him_b.continuous_fderiv (by simp)))
      rw [← integral_sub (integrableOn_boxSetND_of_continuousR e3 L hc1)
        (integrableOn_boxSetND_of_continuousR e3 L hc2)]
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
      change _ = (∑ j : Fin 3, (γ x : ℂ) * dirDeriv e3 j b x * dirDeriv e3 j a x).re
      rw [Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd_re a (ha.of_le (by norm_num)) x j, hd_im a (ha.of_le (by norm_num)) x j,
        hd_re b (hb.of_le (by norm_num)) x j, hd_im b (hb.of_le (by norm_num)) x j]
      simp [Complex.mul_re, Complex.mul_im]; ring
    · have hic := (Complex.imCLM.integral_comp_comm hint_sum).symm
      change _ = Complex.imCLM (∫ x in boxSetND e3 L, _)
      rw [hic]
      simp only [cplxBilin3D, hemb_iso]
      have hc1 : Continuous (fun x => ∑ j : Fin 3,
          γ x * gradVec (fun y => (a y).re) x j * gradVec (fun y => (b y).im) x j) :=
        cont_finset_sum _ fun j _ =>
          (hγ.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (hre_a.continuous_fderiv (by simp)))).mul
            ((ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single j (1 : ℝ))).continuous.comp
              (him_b.continuous_fderiv (by simp)))
      have hc2 : Continuous (fun x => ∑ j : Fin 3,
          γ x * gradVec (fun y => (a y).im) x j * gradVec (fun y => (b y).re) x j) :=
        cont_finset_sum _ fun j _ =>
          (hγ.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (him_a.continuous_fderiv (by simp)))).mul
            ((ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single j (1 : ℝ))).continuous.comp
              (hre_b.continuous_fderiv (by simp)))
      rw [← integral_add (integrableOn_boxSetND_of_continuousR e3 L hc1)
        (integrableOn_boxSetND_of_continuousR e3 L hc2)]
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
      change _ = (∑ j : Fin 3, (γ x : ℂ) * dirDeriv e3 j b x * dirDeriv e3 j a x).im
      rw [Complex.im_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd_re a (ha.of_le (by norm_num)) x j, hd_im a (ha.of_le (by norm_num)) x j,
        hd_re b (hb.of_le (by norm_num)) x j, hd_im b (hb.of_le (by norm_num)) x j]
      simp [Complex.mul_re, Complex.mul_im]; ring
  have hc_div : Continuous (fun x => b x * divCondOpND e3 (fun y => (γ y : ℂ)) a x) := by
    refine hb.continuous.mul ?_
    unfold divCondOpND
    refine cont_finset_sum _ fun j _ => ?_
    have hf_cd : ContDiff ℝ 1 (fun x => (γ x : ℂ) * dirDeriv e3 j a x) :=
      (Complex.ofRealCLM.contDiff.comp (hγ.of_le (by norm_num))).mul
        ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp
          (ha.fderiv_right (m := 1) (by norm_num)))
    exact (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hf_cd.continuous_fderiv one_ne_zero)
  have hγc : (⇑Complex.ofRealCLM ∘ γ) = fun y => (γ y : ℂ) := rfl
  rw [hγc] at hg1
  rw [integral_add (integrableOn_boxSetND_of_continuous e3 L hc_div) hint_sum] at hg1
  rw [hterm]
  exact eq_sub_of_add_eq' hg1

private lemma cplxBilin3D_residual_bound_3D {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγ_bd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (a b : H1Box3 L) :
    let hγp : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hγ_bd x).1
    let w : R3 → ℂ := fun y => ((Real.sqrt (γ y))⁻¹ : ℂ) * v y
    let hw_cd : ContDiff ℝ 2 w := (contDiff_inv_ofReal_sqrt hγ hγp).mul hv
    let gre := embH1 L hL (fun y => (w y).re)
      (Complex.reCLM.contDiff.comp (hw_cd.of_le (by norm_num)))
    let gim := embH1 L hL (fun y => (w y).im)
      (Complex.imCLM.contDiff.comp (hw_cd.of_le (by norm_num)))
    let ure := weakIsoLift hL hc_min hγ.continuous hγ_bd gre
    let uim := weakIsoLift hL hc_min hγ.continuous hγ_bd gim
    let r : R3 → ℂ := fun y => -laplacian v y + liouvillePotentialReal γ y * v y
    ‖cplxBilin3D L γ (gre - ure, gim - uim) (a, b)‖ ≤
      4 * C_max * Real.sqrt C_max * (L / (Real.sqrt 6 * c_min)) *
        Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2) * Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  intro hγp w hw_cd gre gim ure uim r
  have hC : 0 < C_max := lt_of_lt_of_le hc_min ((hγ_bd 0).1.trans (hγ_bd 0).2)
  have hA := isoMat_cont hγ.continuous
  have hE := isAnisoElliptic_isoMat hγ_bd
  have hliouv : ∀ x : R3,
      -divCondOpND e3 (fun y => (γ y : ℂ)) w x = (Real.sqrt (γ x) : ℂ) * r x := fun x => by
    have hs : ContDiff ℝ 2 (realCondSqrt γ) := contDiff_realCondSqrt hγ hγp
    have hsi : ContDiff ℝ 2 (fun y : R3 => ((Real.sqrt (γ y))⁻¹ : ℂ)) :=
      contDiff_inv_ofReal_sqrt hγ hγp
    have hdiv := divCondOpND_sq_eq_liouville e3 hs (hsi.mul hv) x
    have hsq : (fun y : R3 => realCondSqrt γ y ^ 2) = fun y => (γ y : ℂ) :=
      funext fun y => realCondSqrt_sq hγp y
    have hprod : (fun y : R3 => realCondSqrt γ y * (((Real.sqrt (γ y))⁻¹ : ℂ) * v y)) = v := by
      funext y
      have hne : ((Real.sqrt (γ y) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγp y)).ne'
      simp only [realCondSqrt, ← mul_assoc]
      rw [mul_inv_cancel₀ hne, one_mul]
    rw [hsq, hprod] at hdiv
    rw [hdiv]
    have hne : ((Real.sqrt (γ x) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγp x)).ne'
    simp only [r, liouvillePotentialReal, liouvillePotential, realCondSqrt]
    field_simp [hne]
    ring
  have hdiv_re : ∀ x, -divIsoOp3R γ (fun y => (w y).re) x = ((Real.sqrt (γ x) : ℂ) * r x).re := by
    intro x
    have h := congrArg Complex.re (hliouv x)
    rw [← h]
    simp only [divIsoOp3R, divCondOpND, Complex.neg_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd1 : ∀ y, (γ y * dirDerivR e3 j (fun z => (w z).re) y) =
        ((γ y : ℂ) * dirDeriv e3 j w y).re := fun y => by
      have h1 : dirDerivR e3 j (fun z => (w z).re) y = (dirDeriv e3 j w y).re := by
        unfold dirDerivR dirDeriv
        have hd := (Complex.reCLM.hasFDerivAt.comp y
          (hw_cd.differentiable (by simp) y).hasFDerivAt).fderiv
        change fderiv ℝ (⇑Complex.reCLM ∘ w) y (e3 j) = _
        rw [hd]; rfl
      rw [h1]; simp [Complex.mul_re]
    have hprod_cd : ContDiff ℝ 1 (fun y => (γ y : ℂ) * dirDeriv e3 j w y) :=
      (Complex.ofRealCLM.contDiff.comp (hγ.of_le (by norm_num))).mul
        ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp
          (hw_cd.fderiv_right (m := 1) (by norm_num)))
    have heq : (fun y => γ y * dirDerivR e3 j (fun z => (w z).re) y) =
        fun y => ((γ y : ℂ) * dirDeriv e3 j w y).re := funext hd1
    rw [heq]
    unfold dirDerivR dirDeriv
    have hd := (Complex.reCLM.hasFDerivAt.comp x
      (hprod_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.reCLM ∘ fun y => (γ y : ℂ) * dirDeriv e3 j w y) x (e3 j) = _
    rw [hd]; rfl
  have hdiv_im : ∀ x, -divIsoOp3R γ (fun y => (w y).im) x = ((Real.sqrt (γ x) : ℂ) * r x).im := by
    intro x
    have h := congrArg Complex.im (hliouv x)
    rw [← h]
    simp only [divIsoOp3R, divCondOpND, Complex.neg_im, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd1 : ∀ y, (γ y * dirDerivR e3 j (fun z => (w z).im) y) =
        ((γ y : ℂ) * dirDeriv e3 j w y).im := fun y => by
      have h1 : dirDerivR e3 j (fun z => (w z).im) y = (dirDeriv e3 j w y).im := by
        unfold dirDerivR dirDeriv
        have hd := (Complex.imCLM.hasFDerivAt.comp y
          (hw_cd.differentiable (by simp) y).hasFDerivAt).fderiv
        change fderiv ℝ (⇑Complex.imCLM ∘ w) y (e3 j) = _
        rw [hd]; rfl
      rw [h1]; simp [Complex.mul_im]
    have hprod_cd : ContDiff ℝ 1 (fun y => (γ y : ℂ) * dirDeriv e3 j w y) :=
      (Complex.ofRealCLM.contDiff.comp (hγ.of_le (by norm_num))).mul
        ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp
          (hw_cd.fderiv_right (m := 1) (by norm_num)))
    have heq : (fun y => γ y * dirDerivR e3 j (fun z => (w z).im) y) =
        fun y => ((γ y : ℂ) * dirDeriv e3 j w y).im := funext hd1
    rw [heq]
    unfold dirDerivR dirDeriv
    have hd := (Complex.imCLM.hasFDerivAt.comp x
      (hprod_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (⇑Complex.imCLM ∘ fun y => (γ y : ℂ) * dirDeriv e3 j w y) x (e3 j) = _
    rw [hd]; rfl
  have hr_c : Continuous r := by
    have hlap : Continuous (laplacian v) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 v)]
      exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hv
    exact hlap.neg.add ((continuous_liouvillePotentialReal hγ hγp).mul hv.continuous)
  have hre_le : Real.sqrt (∫ x in boxSetND e3 L, (-divIsoOp3R γ (fun y => (w y).re) x) ^ 2) ≤
      Real.sqrt C_max * Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2) := by
    rw [← Real.sqrt_mul hC.le, ← integral_const_mul]
    refine Real.sqrt_le_sqrt
      (setIntegral_mono_on ?_ ?_ (measurableSet_boxSetND e3 L) fun x _ => ?_)
    · exact integrableOn_boxSetND_of_continuousR e3 L (by
        simp_rw [hdiv_re]; exact (Complex.continuous_re.comp
          ((Complex.continuous_ofReal.comp hγ.continuous.sqrt).mul hr_c)).pow 2)
    · exact integrableOn_boxSetND_of_continuousR e3 L
        (continuous_const.mul (hr_c.norm.pow 2))
    · rw [hdiv_re x]
      have h1 : (((Real.sqrt (γ x) : ℂ) * r x).re) ^ 2 ≤ ‖(Real.sqrt (γ x) : ℂ) * r x‖ ^ 2 := by
        have h := Complex.abs_re_le_norm ((Real.sqrt (γ x) : ℂ) * r x)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
        rwa [sq_abs] at hsq
      have h2 : ‖(Real.sqrt (γ x) : ℂ) * r x‖ ^ 2 = γ x * ‖r x‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (hγp x).le]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hγ_bd x).2 (sq_nonneg _))
  have him_le : Real.sqrt (∫ x in boxSetND e3 L, (-divIsoOp3R γ (fun y => (w y).im) x) ^ 2) ≤
      Real.sqrt C_max * Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2) := by
    rw [← Real.sqrt_mul hC.le, ← integral_const_mul]
    refine Real.sqrt_le_sqrt
      (setIntegral_mono_on ?_ ?_ (measurableSet_boxSetND e3 L) fun x _ => ?_)
    · exact integrableOn_boxSetND_of_continuousR e3 L (by
        simp_rw [hdiv_im]; exact (Complex.continuous_im.comp
          ((Complex.continuous_ofReal.comp hγ.continuous.sqrt).mul hr_c)).pow 2)
    · exact integrableOn_boxSetND_of_continuousR e3 L
        (continuous_const.mul (hr_c.norm.pow 2))
    · rw [hdiv_im x]
      have h1 : (((Real.sqrt (γ x) : ℂ) * r x).im) ^ 2 ≤ ‖(Real.sqrt (γ x) : ℂ) * r x‖ ^ 2 := by
        have h := Complex.abs_im_le_norm ((Real.sqrt (γ x) : ℂ) * r x)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
        rwa [sq_abs] at hsq
      have h2 : ‖(Real.sqrt (γ x) : ℂ) * r x‖ ^ 2 = γ x * ‖r x‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (hγp x).le]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hγ_bd x).2 (sq_nonneg _))
  have he1 := weakIso_quasimode_H1_error hL hc_min hγ (Complex.reCLM.contDiff.comp hw_cd) hγ_bd
  have he2 := weakIso_quasimode_H1_error hL hc_min hγ (Complex.imCLM.contDiff.comp hw_cd) hγ_bd
  set E := Real.sqrt C_max * (L / (Real.sqrt 6 * c_min)) *
    Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2)
  have hgre_le : ‖h1GradLp L (gre - ure)‖ ≤ E := by
    calc ‖h1GradLp L (gre - ure)‖
        ≤ (L / (Real.sqrt 6 * c_min)) *
            Real.sqrt (∫ x in boxSetND e3 L, (-divIsoOp3R γ (fun y => (w y).re) x) ^ 2) := he1
      _ ≤ (L / (Real.sqrt 6 * c_min)) *
            (Real.sqrt C_max * Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hre_le (by positivity)
      _ = E := by ring
  have hgim_le : ‖h1GradLp L (gim - uim)‖ ≤ E := by
    calc ‖h1GradLp L (gim - uim)‖
        ≤ (L / (Real.sqrt 6 * c_min)) *
            Real.sqrt (∫ x in boxSetND e3 L, (-divIsoOp3R γ (fun y => (w y).im) x) ^ 2) := he2
      _ ≤ (L / (Real.sqrt 6 * c_min)) *
            (Real.sqrt C_max * Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left him_le (by positivity)
      _ = E := by ring
  have ha_le : ‖h1GradLp L a‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
    (norm_h1GradLp_le L a).trans
      ((Real.sqrt_sq (norm_nonneg a)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖b‖))))
  have hb_le : ‖h1GradLp L b‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
    (norm_h1GradLp_le L b).trans
      ((Real.sqrt_sq (norm_nonneg b)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖a‖))))
  have h4 : ∀ p q : H1Box3 L, ‖h1GradLp L p‖ ≤ E →
      ‖h1GradLp L q‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) →
      |h1AnisoBilin L (isoMat γ) p q| ≤ C_max * E * Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
      fun p q hp hq => by
    have hb1 := abs_h1AnisoBilin_le hc_min hA hE p q
    unfold h1GradNormSq at hb1
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hb1
    have hEnn : 0 ≤ E := by positivity
    calc |h1AnisoBilin L (isoMat γ) p q|
        ≤ C_max * ‖h1GradLp L p‖ * ‖h1GradLp L q‖ := hb1
      _ ≤ C_max * E * Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by gcongr
  have hre_bd : |(cplxBilin3D L γ (gre - ure, gim - uim) (a, b)).re| ≤
      2 * C_max * E * Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h1 := h4 (gre - ure) a hgre_le ha_le
    have h2 := h4 (gim - uim) b hgim_le hb_le
    change |h1AnisoBilin L (isoMat γ) (gre - ure) a -
      h1AnisoBilin L (isoMat γ) (gim - uim) b| ≤ _
    linarith [abs_sub (h1AnisoBilin L (isoMat γ) (gre - ure) a)
      (h1AnisoBilin L (isoMat γ) (gim - uim) b)]
  have him_bd : |(cplxBilin3D L γ (gre - ure, gim - uim) (a, b)).im| ≤
      2 * C_max * E * Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h1 := h4 (gre - ure) b hgre_le hb_le
    have h2 := h4 (gim - uim) a hgim_le ha_le
    change |h1AnisoBilin L (isoMat γ) (gre - ure) b +
      h1AnisoBilin L (isoMat γ) (gim - uim) a| ≤ _
    linarith [abs_add_le (h1AnisoBilin L (isoMat γ) (gre - ure) b)
      (h1AnisoBilin L (isoMat γ) (gim - uim) a)]
  have hnorm := Complex.norm_le_abs_re_add_abs_im (cplxBilin3D L γ (gre - ure, gim - uim) (a, b))
  calc ‖cplxBilin3D L γ (gre - ure, gim - uim) (a, b)‖
      ≤ 4 * C_max * E * Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by linarith
    _ = 4 * C_max * Real.sqrt C_max * (L / (Real.sqrt 6 * c_min)) *
          Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2) *
          Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by dsimp only [E]; ring

/-- **Complexified Weak `H¹(Q_L)` Alessandrini Quasimode Bridge (Zero `C²` Dirichlet Lifts!):**
for ANY two `C²` conductivities `γ₁, γ₂` (`c_min ≤ γᵢ ≤ C_max`, agreeing with `1` in a
neighborhood of `∂Q_L`, i.e., `γᵢ = 1` and `∇γᵢ = 0` on `∂Q_L`) with weak `H¹(Q_L)` DtN bound
`‖Λ_{γ₁} - Λ_{γ₂}‖ ≤ δ`, and ANY two `C²` complex quasimodes `v₁, v₂ : R3 → ℂ` with Schrödinger
residuals `rᵢ := -Δ vᵢ + qᵢ vᵢ`, with `wᵢ := γᵢ^{-1/2} vᵢ` and
`gᵢ := (embH1 (Re wᵢ), embH1 (Im wᵢ))`:
`‖∫_{Q_L} (q₁ - q₂) v₁ v₂‖ ≤ 4 δ ‖g₁‖_{H¹} ‖g₂‖_{H¹} +
  C_err (‖r₁‖_{L²} ‖g₂‖_{H¹} + ‖r₂‖_{L²} ‖g₁‖_{H¹})`
with `C_err = 2 √C_max (1 + 2 C_max L / (√6 c_min))`! -/
theorem weakIso_complex_alessandrini_quasimode_3D {L c_min C_max δ : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hδ : 0 ≤ δ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      γ₁ (boxPoint e3 j (L / 2) y) = γ₂ (boxPoint e3 j (L / 2) y) ∧
      γ₁ (boxPoint e3 j (-L / 2) y) = γ₂ (boxPoint e3 j (-L / 2) y) ∧
      dirDerivR e3 j γ₁ (boxPoint e3 j (L / 2) y) = dirDerivR e3 j γ₂ (boxPoint e3 j (L / 2) y) ∧
      dirDerivR e3 j γ₁ (boxPoint e3 j (-L / 2) y) = dirDerivR e3 j γ₂ (boxPoint e3 j (-L / 2) y))
    (hdtn : HasWeakH1DtNBound hL hc_min hγ₁.continuous hγ₂.continuous hγ₁_bd hγ₂_bd δ)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) :
    let w₁ : R3 → ℂ := fun x => ((Real.sqrt (γ₁ x))⁻¹ : ℂ) * v₁ x
    let w₂ : R3 → ℂ := fun x => ((Real.sqrt (γ₂ x))⁻¹ : ℂ) * v₂ x
    let r₁ : R3 → ℂ := fun x => -laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x
    let r₂ : R3 → ℂ := fun x => -laplacian v₂ x + liouvillePotentialReal γ₂ x * v₂ x
    let W₁ := Real.sqrt (∫ x in boxSetND e3 L,
        ‖w₁ x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w₁ x‖ ^ 2)
    let W₂ := Real.sqrt (∫ x in boxSetND e3 L,
        ‖w₂ x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w₂ x‖ ^ 2)
    let R₁ := Real.sqrt (∫ x in boxSetND e3 L, ‖r₁ x‖ ^ 2)
    let R₂ := Real.sqrt (∫ x in boxSetND e3 L, ‖r₂ x‖ ^ 2)
    ‖∫ x in boxSetND e3 L,
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x‖ ≤
      4 * δ * W₁ * W₂ +
        2 * Real.sqrt C_max * (1 + 2 * C_max * L / (Real.sqrt 6 * c_min)) *
          (R₁ * W₂ + R₂ * W₁) := by
  intro w₁ w₂ r₁ r₂ W₁ W₂ R₁ R₂
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hγ₁_bd x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hγ₂_bd x).1
  have hC : 0 < C_max := (hγ₁_pos 0).trans_le (hγ₁_bd 0).2
  have hs₁ : ContDiff ℝ 2 (fun x : R3 => Real.sqrt (γ₁ x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (hγ₁_pos x).ne').comp x hγ₁.contDiffAt
  have hs₂ : ContDiff ℝ 2 (fun x : R3 => Real.sqrt (γ₂ x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (hγ₂_pos x).ne').comp x hγ₂.contDiffAt
  have hsi₁ : ContDiff ℝ 2 (fun x : R3 => ((Real.sqrt (γ₁ x))⁻¹ : ℂ)) :=
    contDiff_inv_ofReal_sqrt hγ₁ hγ₁_pos
  have hsi₂ : ContDiff ℝ 2 (fun x : R3 => ((Real.sqrt (γ₂ x))⁻¹ : ℂ)) :=
    contDiff_inv_ofReal_sqrt hγ₂ hγ₂_pos
  have hw₁ : ContDiff ℝ 2 w₁ := hsi₁.mul hv₁
  have hw₂ : ContDiff ℝ 2 w₂ := hsi₂.mul hv₂
  have hw₁_re : ContDiff ℝ 2 (fun x => (w₁ x).re) := Complex.reCLM.contDiff.comp hw₁
  have hw₁_im : ContDiff ℝ 2 (fun x => (w₁ x).im) := Complex.imCLM.contDiff.comp hw₁
  have hw₂_re : ContDiff ℝ 2 (fun x => (w₂ x).re) := Complex.reCLM.contDiff.comp hw₂
  have hw₂_im : ContDiff ℝ 2 (fun x => (w₂ x).im) := Complex.imCLM.contDiff.comp hw₂
  set g₁_re := embH1 L hL (fun x => (w₁ x).re) (hw₁_re.of_le (by simp))
  set g₁_im := embH1 L hL (fun x => (w₁ x).im) (hw₁_im.of_le (by simp))
  set g₂_re := embH1 L hL (fun x => (w₂ x).re) (hw₂_re.of_le (by simp))
  set g₂_im := embH1 L hL (fun x => (w₂ x).im) (hw₂_im.of_le (by simp))
  set u₁_re := weakIsoLift hL hc_min hγ₁.continuous hγ₁_bd g₁_re
  set u₁_im := weakIsoLift hL hc_min hγ₁.continuous hγ₁_bd g₁_im
  set u₂_re := weakIsoLift hL hc_min hγ₂.continuous hγ₂_bd g₂_re
  set u₂_im := weakIsoLift hL hc_min hγ₂.continuous hγ₂_bd g₂_im
  -- 1. Identify `Real.sqrt (‖g₁_re‖² + ‖g₁_im‖²) = W₁` and similarly `W₂`:
  have hnorm_emb : ∀ (w : R3 → ℂ) (hw : ContDiff ℝ 1 w),
      let gre := embH1 L hL (fun x => (w x).re) (Complex.reCLM.contDiff.comp hw)
      let gim := embH1 L hL (fun x => (w x).im) (Complex.imCLM.contDiff.comp hw)
      ‖gre‖ ^ 2 + ‖gim‖ ^ 2 =
        ∫ x in boxSetND e3 L, ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2 := by
    intro w hw gre gim
    have hre1 : ContDiff ℝ 1 (fun x => (w x).re) := Complex.reCLM.contDiff.comp hw
    have him1 : ContDiff ℝ 1 (fun x => (w x).im) := Complex.imCLM.contDiff.comp hw
    rw [h1_norm_sq_eq L gre, h1_norm_sq_eq L gim, h1ValNormSq_embH1 hL hre1,
      h1ValNormSq_embH1 hL him1, h1GradNormSq_embH1 hL hre1, h1GradNormSq_embH1 hL him1]
    have hc_vr : Continuous (fun x => ((w x).re) ^ 2) := (hre1.continuous).pow 2
    have hc_vi : Continuous (fun x => ((w x).im) ^ 2) := (him1.continuous).pow 2
    have hc_gr : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (w y).re) x j) ^ 2) :=
      cont_finset_sum _ fun j _ => by
        have hc : Continuous (fun x => gradVec (fun y => (w y).re) x j) := by
          unfold gradVec
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (hre1.continuous_fderiv (by simp))
        exact hc.pow 2
    have hc_gi : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (w y).im) x j) ^ 2) :=
      cont_finset_sum _ fun j _ => by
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
  have hW₁_eq : Real.sqrt (‖g₁_re‖ ^ 2 + ‖g₁_im‖ ^ 2) = W₁ := by
    rw [hnorm_emb w₁ (hw₁.of_le (by simp))]
  have hW₂_eq : Real.sqrt (‖g₂_re‖ ^ 2 + ‖g₂_im‖ ^ 2) = W₂ := by
    rw [hnorm_emb w₂ (hw₂.of_le (by simp))]
  -- 2. Exact algebraic Liouville identity `-div(γᵢ ∇wᵢ) = √γᵢ rᵢ` on `ℝ³`:
  have hliouv : ∀ (γ : R3 → ℝ) (hγ : ContDiff ℝ 2 γ) (hγp : ∀ x, 0 < γ x)
      (v : R3 → ℂ) (hv : ContDiff ℝ 2 v) (x : R3),
      -divCondOpND e3 (fun y => (γ y : ℂ)) (fun y => ((Real.sqrt (γ y))⁻¹ : ℂ) * v y) x =
        (Real.sqrt (γ x) : ℂ) * (-laplacian v x + liouvillePotentialReal γ x * v x) := by
    intro γ hγ hγp v hv x
    have hs : ContDiff ℝ 2 (realCondSqrt γ) := contDiff_realCondSqrt hγ hγp
    have hsi : ContDiff ℝ 2 (fun y : R3 => ((Real.sqrt (γ y))⁻¹ : ℂ)) :=
      contDiff_inv_ofReal_sqrt hγ hγp
    have hdiv := divCondOpND_sq_eq_liouville e3 hs (hsi.mul hv) x
    have hsq : (fun y : R3 => realCondSqrt γ y ^ 2) = fun y => (γ y : ℂ) :=
      funext fun y => realCondSqrt_sq hγp y
    have hprod : (fun y : R3 => realCondSqrt γ y * (((Real.sqrt (γ y))⁻¹ : ℂ) * v y)) = v := by
      funext y
      have hne : ((Real.sqrt (γ y) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγp y)).ne'
      simp only [realCondSqrt, ← mul_assoc]
      rw [mul_inv_cancel₀ hne, one_mul]
    rw [hsq, hprod] at hdiv
    rw [hdiv]
    have hne : ((Real.sqrt (γ x) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγp x)).ne'
    simp only [liouvillePotentialReal, liouvillePotential, realCondSqrt]
    field_simp [hne]
    ring
  -- 3. Combine complexified weak DtN difference, `box_cond_greens_first_identity_ND`,
  --    `box_greens_second_identity_ND`, and `weakIso_quasimode_H1_error`!
  -- Define `cplxBilin γ a b := ⟨B_γ(a.1,b.1)-B_γ(a.2,b.2), B_γ(a.1,b.2)+B_γ(a.2,b.1)⟩`:
  let cplxBilin := cplxBilin3D L
  have hDtN_decomp :
      cplxWeakIsoDtN hL hc_min hγ₁.continuous hγ₁_bd (g₁_re, g₁_im) (g₂_re, g₂_im) -
        cplxWeakIsoDtN hL hc_min hγ₂.continuous hγ₂_bd (g₁_re, g₁_im) (g₂_re, g₂_im) =
      (cplxBilin γ₁ (g₁_re, g₁_im) (g₂_re, g₂_im) -
        cplxBilin γ₂ (g₂_re, g₂_im) (g₁_re, g₁_im)) -
      cplxBilin γ₁ (g₁_re - u₁_re, g₁_im - u₁_im) (g₂_re, g₂_im) +
      cplxBilin γ₂ (g₂_re - u₂_re, g₂_im - u₂_im) (g₁_re, g₁_im) := by
    have hA₁ := isoMat_cont hγ₁.continuous
    have hA₂ := isoMat_cont hγ₂.continuous
    have hE₁ := isAnisoElliptic_isoMat hγ₁_bd
    have hE₂ := isAnisoElliptic_isoMat hγ₂_bd
    have hsym2 : ∀ a b : H1Box3 L,
        weakIsoDtN hL hc_min hγ₂.continuous hγ₂_bd a b =
          weakIsoDtN hL hc_min hγ₂.continuous hγ₂_bd b a := fun a b =>
      weakAnisoDtNPairing_symm hL hc_min hA₂ hE₂ a b
    apply Complex.ext
    · simp only [cplxWeakIsoDtN, cplxBilin, cplxBilin3D, Complex.sub_re, Complex.add_re]
      rw [hsym2 g₁_re g₂_re, hsym2 g₁_im g₂_im]
      simp only [weakIsoDtN, weakAnisoDtNPairing, h1AnisoBilin_sub_left hc_min hA₁ hE₁,
        h1AnisoBilin_sub_left hc_min hA₂ hE₂, u₁_re, u₁_im, u₂_re, u₂_im, weakIsoLift]
      ring
    · simp only [cplxWeakIsoDtN, cplxBilin, cplxBilin3D, Complex.sub_im, Complex.add_im]
      rw [hsym2 g₁_re g₂_im, hsym2 g₁_im g₂_re]
      simp only [weakIsoDtN, weakAnisoDtNPairing, h1AnisoBilin_sub_left hc_min hA₁ hE₁,
        h1AnisoBilin_sub_left hc_min hA₂ hE₂, u₁_re, u₁_im, u₂_re, u₂_im, weakIsoLift]
      ring
  -- 4. Identify `cplxBilin γ₁ g₁ g₂ - cplxBilin γ₂ g₂ g₁` via Green's 1st & 2nd identities!
  have hgreen_diff :
      cplxBilin γ₁ (g₁_re, g₁_im) (g₂_re, g₂_im) - cplxBilin γ₂ (g₂_re, g₂_im) (g₁_re, g₁_im) =
      (∫ x in boxSetND e3 L,
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x) +
      (∫ x in boxSetND e3 L,
          ((Real.sqrt (γ₁ x) : ℂ) - (Real.sqrt (γ₂ x) : ℂ)) * r₁ x * w₂ x) -
      (∫ x in boxSetND e3 L,
          ((Real.sqrt (γ₂ x) : ℂ) - (Real.sqrt (γ₁ x) : ℂ)) * r₂ x * w₁ x) := by
    dsimp only [cplxBilin, g₁_re, g₁_im, g₂_re, g₂_im]
    rw [cplxBilin3D_eq_flux_sub_div hL hγ₁ hw₁ hw₂, cplxBilin3D_eq_flux_sub_div hL hγ₂ hw₂ hw₁]
    -- Boundary fluxes match `boxBoundaryFluxND e3 L v₂ v₁` since `γ₁ = γ₂ = 1, ∇γᵢ = 0` on `∂Q_L`!
    have hflux_eq : boxCondOutwardFluxND e3 L (fun x => (γ₁ x : ℂ)) w₂ w₁ -
          boxCondOutwardFluxND e3 L (fun x => (γ₂ x : ℂ)) w₁ w₂ =
        boxBoundaryFluxND e3 L v₂ v₁ := by
      unfold boxCondOutwardFluxND boxBoundaryFluxND
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hface_eq : ∀ s : ℝ, s = L / 2 ∨ s = -L / 2 → ∀ y ∈ boxCube 2 L,
          (γ₁ (boxPoint e3 j s y) : ℂ) * w₂ (boxPoint e3 j s y) *
              dirDeriv e3 j w₁ (boxPoint e3 j s y) -
          (γ₂ (boxPoint e3 j s y) : ℂ) * w₁ (boxPoint e3 j s y) *
              dirDeriv e3 j w₂ (boxPoint e3 j s y) =
          v₂ (boxPoint e3 j s y) * dirDeriv e3 j v₁ (boxPoint e3 j s y) -
            v₁ (boxPoint e3 j s y) * dirDeriv e3 j v₂ (boxPoint e3 j s y) := fun s hs y hy => by
        set pt := boxPoint e3 j s y
        have heq_pt : γ₁ pt = γ₂ pt ∧ dirDerivR e3 j γ₁ pt = dirDerivR e3 j γ₂ pt := by
          rcases hs with rfl | rfl
          · exact ⟨(hbdry j y hy).1, (hbdry j y hy).2.2.1⟩
          · exact ⟨(hbdry j y hy).2.1, (hbdry j y hy).2.2.2⟩
        have hdw1 := dirDeriv_mul e3 j
          (hsi₁.differentiable (by simp) pt) (hv₁.differentiable (by simp) pt)
        have hdw2 := dirDeriv_mul e3 j
          (hsi₂.differentiable (by simp) pt) (hv₂.differentiable (by simp) pt)
        have hd1 := dirDeriv_inv_ofReal_sqrt hγ₁ hγ₁_pos j pt
        have hd2 := dirDeriv_inv_ofReal_sqrt hγ₂ hγ₂_pos j pt
        have hsr_ne : ((Real.sqrt (γ₂ pt) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ₂_pos pt)).ne'
        have hsq_eq : ((Real.sqrt (γ₂ pt) : ℝ) : ℂ) ^ 2 = (γ₂ pt : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (hγ₂_pos pt).le]
        dsimp only [w₁, w₂]
        rw [hdw1, hdw2, hd1, hd2, heq_pt.1, heq_pt.2, ← hsq_eq]
        field_simp [hsr_ne]
        ring
      -- Use `integral_sub` and `hface_eq` on `boxCube 2 L`:
      have hint1 : IntegrableOn (fun y : Fin 2 → ℝ =>
            w₂ (boxPoint e3 j (L / 2) y) *
              ((γ₁ (boxPoint e3 j (L / 2) y) : ℂ) * dirDeriv e3 j w₁ (boxPoint e3 j (L / 2) y)) -
            w₂ (boxPoint e3 j (-L / 2) y) *
              ((γ₁ (boxPoint e3 j (-L / 2) y) : ℂ) *
                dirDeriv e3 j w₁ (boxPoint e3 j (-L / 2) y))) (boxCube 2 L) volume :=
        integrableOn_boxCube_of_continuous (m := 2) L (by
          have hp := continuous_boxPoint e3 j (L / 2)
          have hm := continuous_boxPoint e3 j (-L / 2)
          have hda := continuous_dirDeriv e3 j hw₁
          exact ((hw₂.continuous.comp hp).mul
            ((Complex.continuous_ofReal.comp (hγ₁.continuous.comp hp)).mul (hda.comp hp))).sub
            ((hw₂.continuous.comp hm).mul
              ((Complex.continuous_ofReal.comp (hγ₁.continuous.comp hm)).mul (hda.comp hm))))
      have hint2 : IntegrableOn (fun y : Fin 2 → ℝ =>
            w₁ (boxPoint e3 j (L / 2) y) *
              ((γ₂ (boxPoint e3 j (L / 2) y) : ℂ) * dirDeriv e3 j w₂ (boxPoint e3 j (L / 2) y)) -
            w₁ (boxPoint e3 j (-L / 2) y) *
              ((γ₂ (boxPoint e3 j (-L / 2) y) : ℂ) *
                dirDeriv e3 j w₂ (boxPoint e3 j (-L / 2) y))) (boxCube 2 L) volume :=
        integrableOn_boxCube_of_continuous (m := 2) L (by
          have hp := continuous_boxPoint e3 j (L / 2)
          have hm := continuous_boxPoint e3 j (-L / 2)
          have hda := continuous_dirDeriv e3 j hw₂
          exact ((hw₁.continuous.comp hp).mul
            ((Complex.continuous_ofReal.comp (hγ₂.continuous.comp hp)).mul (hda.comp hp))).sub
            ((hw₁.continuous.comp hm).mul
              ((Complex.continuous_ofReal.comp (hγ₂.continuous.comp hm)).mul (hda.comp hm))))
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
      have hp := hface_eq (L / 2) (Or.inl rfl) y hy
      have hm := hface_eq (-L / 2) (Or.inr rfl) y hy
      unfold boxFaceWronskian
      linear_combination hp - hm
    -- Apply `box_greens_second_identity_ND e3 hL hv₂ hv₁`:
    have hg2 := box_greens_second_identity_ND e3 hL hv₂ hv₁
    have hdiv1 : ∀ x, w₂ x * divCondOpND e3 (fun y => (γ₁ y : ℂ)) w₁ x =
        -((Real.sqrt (γ₁ x) : ℂ) * r₁ x * w₂ x) := fun x => by
      have h := hliouv γ₁ hγ₁ hγ₁_pos v₁ hv₁ x
      linear_combination -w₂ x * h
    have hdiv2 : ∀ x, w₁ x * divCondOpND e3 (fun y => (γ₂ y : ℂ)) w₂ x =
        -((Real.sqrt (γ₂ x) : ℂ) * r₂ x * w₁ x) := fun x => by
      have h := hliouv γ₂ hγ₂ hγ₂_pos v₂ hv₂ x
      linear_combination -w₁ x * h
    have hq_cont : Continuous (fun x =>
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x) := by
      have hq1 := continuous_liouvillePotentialReal hγ₁ hγ₁_pos
      have hq2 := continuous_liouvillePotentialReal hγ₂ hγ₂_pos
      exact ((hq1.sub hq2).mul hv₁.continuous).mul hv₂.continuous
    have hr1_c : Continuous r₁ := by
      have hlap : Continuous (laplacian v₁) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₁)]
        exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hv₁
      exact hlap.neg.add ((continuous_liouvillePotentialReal hγ₁ hγ₁_pos).mul hv₁.continuous)
    have hr2_c : Continuous r₂ := by
      have hlap : Continuous (laplacian v₂) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₂)]
        exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hv₂
      exact hlap.neg.add ((continuous_liouvillePotentialReal hγ₂ hγ₂_pos).mul hv₂.continuous)
    have he1_c : Continuous (fun x =>
        ((Real.sqrt (γ₁ x) : ℂ) - (Real.sqrt (γ₂ x) : ℂ)) * r₁ x * w₂ x) :=
      (((Complex.continuous_ofReal.comp hs₁.continuous).sub
        (Complex.continuous_ofReal.comp hs₂.continuous)).mul hr1_c).mul hw₂.continuous
    have he2_c : Continuous (fun x =>
        ((Real.sqrt (γ₂ x) : ℂ) - (Real.sqrt (γ₁ x) : ℂ)) * r₂ x * w₁ x) :=
      (((Complex.continuous_ofReal.comp hs₂.continuous).sub
        (Complex.continuous_ofReal.comp hs₁.continuous)).mul hr2_c).mul hw₁.continuous
    have hd1_c : Continuous (fun x => w₂ x * divCondOpND e3 (fun y => (γ₁ y : ℂ)) w₁ x) := by
      simp_rw [hdiv1]
      exact (((Complex.continuous_ofReal.comp hs₁.continuous).mul hr1_c).mul hw₂.continuous).neg
    have hd2_c : Continuous (fun x => w₁ x * divCondOpND e3 (fun y => (γ₂ y : ℂ)) w₂ x) := by
      simp_rw [hdiv2]
      exact (((Complex.continuous_ofReal.comp hs₂.continuous).mul hr2_c).mul hw₁.continuous).neg
    have hgre_c : Continuous (fun x => v₂ x * laplacian v₁ x - laplacian v₂ x * v₁ x) := by
      have hlap1 : Continuous (laplacian v₁) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₁)]
        exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hv₁
      have hlap2 : Continuous (laplacian v₂) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₂)]
        exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hv₂
      exact (hv₂.continuous.mul hlap1).sub (hlap2.mul hv₁.continuous)
    calc (boxCondOutwardFluxND e3 L (fun x => (γ₁ x : ℂ)) w₂ w₁ -
            ∫ x in boxSetND e3 L, w₂ x * divCondOpND e3 (fun x => (γ₁ x : ℂ)) w₁ x) -
          (boxCondOutwardFluxND e3 L (fun x => (γ₂ x : ℂ)) w₁ w₂ -
            ∫ x in boxSetND e3 L, w₁ x * divCondOpND e3 (fun x => (γ₂ x : ℂ)) w₂ x)
        = boxBoundaryFluxND e3 L v₂ v₁ -
            (∫ x in boxSetND e3 L, w₂ x * divCondOpND e3 (fun x => (γ₁ x : ℂ)) w₁ x) +
            (∫ x in boxSetND e3 L, w₁ x * divCondOpND e3 (fun x => (γ₂ x : ℂ)) w₂ x) := by
          linear_combination hflux_eq
      _ = (∫ x in boxSetND e3 L, (v₂ x * laplacian v₁ x - laplacian v₂ x * v₁ x)) -
            (∫ x in boxSetND e3 L, w₂ x * divCondOpND e3 (fun x => (γ₁ x : ℂ)) w₁ x) +
            (∫ x in boxSetND e3 L, w₁ x * divCondOpND e3 (fun x => (γ₂ x : ℂ)) w₂ x) := by
          rw [← hg2]
      _ = (∫ x in boxSetND e3 L,
              (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x) +
          (∫ x in boxSetND e3 L,
              ((Real.sqrt (γ₁ x) : ℂ) - (Real.sqrt (γ₂ x) : ℂ)) * r₁ x * w₂ x) -
          (∫ x in boxSetND e3 L,
              ((Real.sqrt (γ₂ x) : ℂ) - (Real.sqrt (γ₁ x) : ℂ)) * r₂ x * w₁ x) := by
          have hIL : IntegrableOn (fun x =>
              v₂ x * laplacian v₁ x - laplacian v₂ x * v₁ x -
                w₂ x * divCondOpND e3 (fun y => (γ₁ y : ℂ)) w₁ x) (boxSetND e3 L) volume :=
            integrableOn_boxSetND_of_continuous e3 L (hgre_c.sub hd1_c)
          have hIR : IntegrableOn (fun x =>
              (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x +
                ((Real.sqrt (γ₁ x) : ℂ) - (Real.sqrt (γ₂ x) : ℂ)) * r₁ x * w₂ x)
              (boxSetND e3 L) volume :=
            integrableOn_boxSetND_of_continuous e3 L (hq_cont.add he1_c)
          rw [← integral_sub (integrableOn_boxSetND_of_continuous e3 L hgre_c)
              (integrableOn_boxSetND_of_continuous e3 L hd1_c),
            ← integral_add hIL (integrableOn_boxSetND_of_continuous e3 L hd2_c),
            ← integral_add (integrableOn_boxSetND_of_continuous e3 L hq_cont)
              (integrableOn_boxSetND_of_continuous e3 L he1_c),
            ← integral_sub hIR (integrableOn_boxSetND_of_continuous e3 L he2_c)]
          refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
          rw [hdiv1 x, hdiv2 x]
          have hv1_eq : (Real.sqrt (γ₁ x) : ℂ) * w₁ x = v₁ x := by
            have hne : ((Real.sqrt (γ₁ x) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ₁_pos x)).ne'
            simp only [w₁, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          have hv2_eq : (Real.sqrt (γ₂ x) : ℂ) * w₂ x = v₂ x := by
            have hne : ((Real.sqrt (γ₂ x) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ₂_pos x)).ne'
            simp only [w₂, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          dsimp only [r₁, r₂]
          linear_combination r₁ x * hv2_eq - r₂ x * hv1_eq
  -- 5. Bound each term via triangle inequality, `norm_cplxWeakIsoDtN_sub_le`,
  --    `weakIso_quasimode_H1_error`, and `L²` Cauchy–Schwarz!
  have hDtN_bd := norm_cplxWeakIsoDtN_sub_le hL hc_min hδ hγ₁.continuous hγ₂.continuous
    hγ₁_bd hγ₂_bd hdtn (g₁_re, g₁_im) (g₂_re, g₂_im)
  rw [hW₁_eq, hW₂_eq] at hDtN_bd
  -- Helper: bound `‖cplxBilin γ (g - u) h‖ ≤ 4 C_max √C_max L / (√6 c_min) * R * W`:
  have hbilin_err : ∀ (γ : R3 → ℝ) (hγ : ContDiff ℝ 2 γ)
      (hγb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
      (v : R3 → ℂ) (hv : ContDiff ℝ 2 v) (a b : H1Box3 L),
      let w : R3 → ℂ := fun x => ((Real.sqrt (γ x))⁻¹ : ℂ) * v x
      let r : R3 → ℂ := fun x => -laplacian v x + liouvillePotentialReal γ x * v x
      let gre := embH1 L hL (fun x => (w x).re)
        (Complex.reCLM.contDiff.comp
          (((contDiff_inv_ofReal_sqrt hγ
            (fun x => lt_of_lt_of_le hc_min (hγb x).1)).mul hv).of_le (by simp)))
      let gim := embH1 L hL (fun x => (w x).im)
        (Complex.imCLM.contDiff.comp
          (((contDiff_inv_ofReal_sqrt hγ
            (fun x => lt_of_lt_of_le hc_min (hγb x).1)).mul hv).of_le (by simp)))
      let ure := weakIsoLift hL hc_min hγ.continuous hγb gre
      let uim := weakIsoLift hL hc_min hγ.continuous hγb gim
      ‖cplxBilin γ (gre - ure, gim - uim) (a, b)‖ ≤
        4 * C_max * Real.sqrt C_max * (L / (Real.sqrt 6 * c_min)) *
          Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2) *
          Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
    fun γ hγ hγb v hv a b =>
      cplxBilin3D_residual_bound_3D hL hc_min hγ hγb hv a b
  -- Bound the two volume residual integrals via `L²` Cauchy–Schwarz:
  have hvol_err : ∀ (r w : R3 → ℂ), Continuous r → ContDiff ℝ 1 w →
      ∀ (sA sB : R3 → ℝ), Continuous sA → Continuous sB →
        (∀ x, 0 ≤ sA x ∧ sA x ≤ Real.sqrt C_max) →
        (∀ x, 0 ≤ sB x ∧ sB x ≤ Real.sqrt C_max) →
        ‖∫ x in boxSetND e3 L, ((sA x : ℂ) - (sB x : ℂ)) * r x * w x‖ ≤
          2 * Real.sqrt C_max * Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2) *
            Real.sqrt (∫ x in boxSetND e3 L, ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2) := by
    intro r w hr hw sA sB hsA hsB hA_bd hB_bd
    have hcs := sq_integral_mul_le_boxSetND e3 L hr.norm hw.continuous.norm
    have hprod_le : ∫ x in boxSetND e3 L, ‖r x‖ * ‖w x‖ ≤
        Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND e3 L, ‖w x‖ ^ 2) := by
      rw [← Real.sqrt_mul (setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _)]
      have hnn : 0 ≤ ∫ x in boxSetND e3 L, ‖r x‖ * ‖w x‖ :=
        setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hcs
    have hw_le : Real.sqrt (∫ x in boxSetND e3 L, ‖w x‖ ^ 2) ≤
        Real.sqrt (∫ x in boxSetND e3 L, ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2) := by
      refine Real.sqrt_le_sqrt (setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR e3 L (hw.continuous.norm.pow 2))
        (integrableOn_boxSetND_of_continuousR e3 L ((hw.continuous.norm.pow 2).add
          (cont_finset_sum _ fun j _ =>
            ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
              (hw.continuous_fderiv (by simp))).norm.pow 2)))
        (measurableSet_boxSetND e3 L) fun x _ => ?_)
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖dirDeriv e3 j w x‖]
    have hpt : ∀ x ∈ boxSetND e3 L,
        ‖((sA x : ℂ) - (sB x : ℂ)) * r x * w x‖ ≤ 2 * Real.sqrt C_max * (‖r x‖ * ‖w x‖) :=
        fun x _ => by
      rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hd : |sA x - sB x| ≤ 2 * Real.sqrt C_max := by
        rw [abs_le]; constructor <;> linarith [(hA_bd x).1, (hA_bd x).2, (hB_bd x).1, (hB_bd x).2]
      calc |sA x - sB x| * ‖r x‖ * ‖w x‖
          = |sA x - sB x| * (‖r x‖ * ‖w x‖) := by ring
        _ ≤ 2 * Real.sqrt C_max * (‖r x‖ * ‖w x‖) :=
            mul_le_mul_of_nonneg_right hd (by positivity)
    calc ‖∫ x in boxSetND e3 L, ((sA x : ℂ) - (sB x : ℂ)) * r x * w x‖
        ≤ ∫ x in boxSetND e3 L, ‖((sA x : ℂ) - (sB x : ℂ)) * r x * w x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in boxSetND e3 L, 2 * Real.sqrt C_max * (‖r x‖ * ‖w x‖) :=
          setIntegral_mono_on
            (integrableOn_boxSetND_of_continuousR e3 L
              ((((Complex.continuous_ofReal.comp hsA).sub
                (Complex.continuous_ofReal.comp hsB)).mul hr).mul hw.continuous).norm)
            (integrableOn_boxSetND_of_continuousR e3 L
              (continuous_const.mul (hr.norm.mul hw.continuous.norm)))
            (measurableSet_boxSetND e3 L) hpt
      _ = 2 * Real.sqrt C_max * ∫ x in boxSetND e3 L, ‖r x‖ * ‖w x‖ := integral_const_mul _ _
      _ ≤ 2 * Real.sqrt C_max *
            (Real.sqrt (∫ x in boxSetND e3 L, ‖r x‖ ^ 2) *
              Real.sqrt (∫ x in boxSetND e3 L, ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hprod_le.trans (mul_le_mul_of_nonneg_left hw_le (Real.sqrt_nonneg _)))
            (by positivity)
      _ = _ := by ring
  have hb1 := hbilin_err γ₁ hγ₁ hγ₁_bd v₁ hv₁ g₂_re g₂_im
  have hb2 := hbilin_err γ₂ hγ₂ hγ₂_bd v₂ hv₂ g₁_re g₁_im
  rw [hW₂_eq] at hb1
  rw [hW₁_eq] at hb2
  have hr1_c : Continuous r₁ := by
    have hlap : Continuous (laplacian v₁) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₁)]
      exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hv₁
    exact hlap.neg.add ((continuous_liouvillePotentialReal hγ₁ hγ₁_pos).mul hv₁.continuous)
  have hr2_c : Continuous r₂ := by
    have hlap : Continuous (laplacian v₂) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₂)]
      exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hv₂
    exact hlap.neg.add ((continuous_liouvillePotentialReal hγ₂ hγ₂_pos).mul hv₂.continuous)
  have hv1 := hvol_err r₁ w₂ hr1_c (hw₂.of_le (by simp))
    (fun x => Real.sqrt (γ₁ x)) (fun x => Real.sqrt (γ₂ x)) hs₁.continuous hs₂.continuous
    (fun x => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hγ₁_bd x).2⟩)
    (fun x => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hγ₂_bd x).2⟩)
  have hv2 := hvol_err r₂ w₁ hr2_c (hw₁.of_le (by simp))
    (fun x => Real.sqrt (γ₂ x)) (fun x => Real.sqrt (γ₁ x)) hs₂.continuous hs₁.continuous
    (fun x => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hγ₂_bd x).2⟩)
    (fun x => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hγ₁_bd x).2⟩)
  -- Final triangle inequality assembling all 5 pieces (using short local names for speed):
  set I_q := ∫ x in boxSetND e3 L,
    (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x
  set I_e1 := ∫ x in boxSetND e3 L,
    ((Real.sqrt (γ₁ x) : ℂ) - (Real.sqrt (γ₂ x) : ℂ)) * r₁ x * w₂ x
  set I_e2 := ∫ x in boxSetND e3 L,
    ((Real.sqrt (γ₂ x) : ℂ) - (Real.sqrt (γ₁ x) : ℂ)) * r₂ x * w₁ x
  set B_dtn := cplxWeakIsoDtN hL hc_min hγ₁.continuous hγ₁_bd (g₁_re, g₁_im) (g₂_re, g₂_im) -
    cplxWeakIsoDtN hL hc_min hγ₂.continuous hγ₂_bd (g₁_re, g₁_im) (g₂_re, g₂_im)
  set B_r1 := cplxBilin γ₁ (g₁_re - u₁_re, g₁_im - u₁_im) (g₂_re, g₂_im)
  set B_r2 := cplxBilin γ₂ (g₂_re - u₂_re, g₂_im - u₂_im) (g₁_re, g₁_im)
  have hident : I_q = B_dtn + B_r1 - B_r2 - I_e1 + I_e2 := by
    have hd : B_dtn = cplxBilin γ₁ (g₁_re, g₁_im) (g₂_re, g₂_im) -
        cplxBilin γ₂ (g₂_re, g₂_im) (g₁_re, g₁_im) - B_r1 + B_r2 := hDtN_decomp
    have hg : cplxBilin γ₁ (g₁_re, g₁_im) (g₂_re, g₂_im) -
        cplxBilin γ₂ (g₂_re, g₂_im) (g₁_re, g₁_im) = I_q + I_e1 - I_e2 := hgreen_diff
    rw [hd, hg]; ring
  rw [hident]
  have htri : ∀ a b c d e : ℂ, ‖a + b - c - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
    fun a b c d e => by
    have h1 := norm_add_le (a + b - c - d) e
    have h2 := norm_sub_le (a + b - c) d
    have h3 := norm_sub_le (a + b) c
    have h4 := norm_add_le a b
    linarith
  have hfin := htri B_dtn B_r1 B_r2 I_e1 I_e2
  have hb1' : ‖B_r1‖ ≤
      4 * C_max * Real.sqrt C_max * (L / (Real.sqrt 6 * c_min)) * R₁ * W₂ := hb1
  have hb2' : ‖B_r2‖ ≤
      4 * C_max * Real.sqrt C_max * (L / (Real.sqrt 6 * c_min)) * R₂ * W₁ := hb2
  have hv1' : ‖I_e1‖ ≤ 2 * Real.sqrt C_max * R₁ * W₂ := hv1
  have hv2' : ‖I_e2‖ ≤ 2 * Real.sqrt C_max * R₂ * W₁ := hv2
  calc ‖B_dtn + B_r1 - B_r2 - I_e1 + I_e2‖
      ≤ 4 * δ * W₁ * W₂ +
          4 * C_max * Real.sqrt C_max * (L / (Real.sqrt 6 * c_min)) * R₁ * W₂ +
          4 * C_max * Real.sqrt C_max * (L / (Real.sqrt 6 * c_min)) * R₂ * W₁ +
          2 * Real.sqrt C_max * R₁ * W₂ +
          2 * Real.sqrt C_max * R₂ * W₁ := by linarith
    _ = 4 * δ * W₁ * W₂ +
          2 * Real.sqrt C_max * (1 + 2 * C_max * L / (Real.sqrt 6 * c_min)) *
            (R₁ * W₂ + R₂ * W₁) := by ring

end WeakH1IsotropicDtN

/-! ## Section 2: Smooth Fourier-Truncated Faddeev Quasimodes & Weak `H¹` → Fourier Ball Bound -/

section FaddeevQuasimodeBridge

/-- Any centered cube `boxSetND e3 L` fits strictly inside the rotated double-side box
`boxSet b (2 * L)` for EVERY orthonormal basis `b` of `ℝ³`, because `√3 * L / 2 < L = (2L)/2`. -/
theorem boxSetND_subset_boxSet_two_L (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    boxSetND e3 L ⊆ boxSet b (2 * L) := by
  have h1 : boxSetND e3 L ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_sqrt3_half_L_of_mem hL hx
  have hlt : 2 * (Real.sqrt 3 * (L / 2)) < 2 * L := by
    have hsq3 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]; norm_num
    nlinarith
  exact h1.trans (closedBall_subset_boxSet hlt b)

/-- For any null-shell complex wavevector `ζ` (`ζ · ζ = 0`) with `Im ζ = β • b 2`,
`‖ζ.re‖ = |β|` automatically. -/
lemma norm_re_eq_abs_beta_of_cdot_zero {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {β : ℝ} (hcdot : cdot ζ ζ = 0) (him : ζ.im = β • b 2) :
    ‖ζ.re‖ = |β| := by
  have hre := congrArg Complex.re hcdot
  rw [cdot_self, Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hre
  have him_norm : ‖ζ.im‖ = |β| := by
    rw [him, norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
  have hsq : ‖ζ.re‖ ^ 2 = |β| ^ 2 := by
    rw [← him_norm]; linarith
  have hnn1 : 0 ≤ ‖ζ.re‖ := norm_nonneg _
  have hnn2 : 0 ≤ |β| := abs_nonneg _
  nlinarith

/-- **Uniform-in-`(n, ξ)` Faddeev Gradient Regularity Estimate:**
for ANY null-shell wavevector `ζ` (`ζ · ζ = 0`) admissible at level `s > 0` in frame `b`,
`√(∑_j ν_L(n)_j²) / ‖λ_n(ζ, b)‖ ≤ L_tor + 1 / (2 s)` for ALL `n ∈ ℤ³` — completely independent
of BOTH `n` AND `ξ`! -/
theorem faddeevEigG_freq_ratio_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {s L_tor : ℝ} (hcdot : cdot ζ ζ = 0) (hadm : FaddeevAdmissible ζ b s)
    (hL : 0 < L_tor) (n : Fin 3 → ℤ) :
    Real.sqrt (∑ j : Fin 3, shiftedFreq L_tor n j ^ 2) / ‖faddeevEigG ζ b L_tor n‖ ≤
      L_tor + 1 / (2 * s) := by
  obtain ⟨β, hζim, hsβ⟩ := hadm.im_eq
  have hs : 0 < s := hadm.pos
  have hβ_pos : 0 < |β| := lt_of_lt_of_le hs hsβ
  have hre_norm : ‖ζ.re‖ = |β| := norm_re_eq_abs_beta_of_cdot_zero hcdot hζim
  set R_ν : ℝ := Real.sqrt (∑ j : Fin 3, shiftedFreq L_tor n j ^ 2)
  have hR_nn : 0 ≤ R_ν := Real.sqrt_nonneg _
  have hR_sq : R_ν ^ 2 = ∑ j : Fin 3, shiftedFreq L_tor n j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have him_ge : 2 * Real.pi * |β| / L_tor ≤ ‖faddeevEigG ζ b L_tor n‖ := by
    have hcoeff : 0 < 2 * Real.pi / L_tor := by positivity
    calc 2 * Real.pi * |β| / L_tor
        = 2 * |β| * ((2 * Real.pi / L_tor) * (1 / 2)) := by ring
      _ ≤ 2 * |β| * ((2 * Real.pi / L_tor) * |(n 2 : ℝ) + 1 / 2|) := by
          gcongr; exact half_le_abs_int_add_half (n 2)
      _ = |2 * β * shiftedFreq L_tor n 2| := by
          unfold shiftedFreq
          simp only [↓reduceIte]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hcoeff]
      _ = |(faddeevEigG ζ b L_tor n).im| := by rw [faddeevEigG_im ζ b hζim]
      _ ≤ ‖faddeevEigG ζ b L_tor n‖ := Complex.abs_im_le_norm _
  by_cases hcase : R_ν ≤ 4 * |β|
  · have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc R_ν / ‖faddeevEigG ζ b L_tor n‖
        ≤ (4 * |β|) / (2 * Real.pi * |β| / L_tor) :=
          div_le_div₀ (by positivity) hcase (by positivity) him_ge
      _ = (2 / Real.pi) * L_tor := by field_simp [hβ_pos.ne', hL.ne', Real.pi_pos.ne']; ring
      _ ≤ 1 * L_tor := by gcongr; exact (div_le_one Real.pi_pos).mpr hpi
      _ ≤ L_tor + 1 / (2 * s) := by linarith [show (0 : ℝ) ≤ 1 / (2 * s) by positivity]
  · push Not at hcase
    have hR_pos : 0 < R_ν := lt_trans (by positivity) hcase
    have hre_eq : (faddeevEigG ζ b L_tor n).re =
        R_ν ^ 2 + 2 * ∑ j : Fin 3, ⟪ζ.re, b j⟫ * shiftedFreq L_tor n j := by
      unfold faddeevEigG
      rw [Complex.re_sum]
      have hterm : ∀ j : Fin 3,
          ((((shiftedFreq L_tor n j : ℝ) : ℂ) ^ 2 +
            2 * evalR ζ (b j) * ((shiftedFreq L_tor n j : ℝ) : ℂ))).re =
            shiftedFreq L_tor n j ^ 2 + 2 * (⟪ζ.re, b j⟫ * shiftedFreq L_tor n j) := fun j => by
        simp [evalR, Complex.mul_re, sq]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hR_sq]
    have hcoord_sq : ∑ j : Fin 3, ⟪ζ.re, b j⟫ ^ 2 = |β| ^ 2 := by
      have hparseval := b.sum_sq_norm_inner_right ζ.re
      simp only [Real.norm_eq_abs, sq_abs] at hparseval
      have hcomm : (∑ j : Fin 3, ⟪ζ.re, b j⟫ ^ 2) = ∑ j : Fin 3, ⟪b j, ζ.re⟫ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
      rw [hcomm, hparseval, hre_norm]
    have hcs : |∑ j : Fin 3, ⟪ζ.re, b j⟫ * shiftedFreq L_tor n j| ≤ |β| * R_ν := by
      have hsq_le := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin 3 => ⟪ζ.re, b j⟫) (fun j : Fin 3 => shiftedFreq L_tor n j)
      rw [hcoord_sq, ← hR_sq] at hsq_le
      have h1 : (|∑ j : Fin 3, ⟪ζ.re, b j⟫ * shiftedFreq L_tor n j|) ^ 2 ≤ (|β| * R_ν) ^ 2 := by
        rw [sq_abs, mul_pow]; exact hsq_le
      nlinarith [abs_nonneg (∑ j : Fin 3, ⟪ζ.re, b j⟫ * shiftedFreq L_tor n j),
        mul_nonneg hβ_pos.le hR_nn]
    have hre_ge : R_ν ^ 2 / 2 ≤ ‖faddeevEigG ζ b L_tor n‖ := by
      have h1 : R_ν ^ 2 / 2 ≤ (faddeevEigG ζ b L_tor n).re := by
        rw [hre_eq]
        have h2 := (abs_le.mp hcs).1
        nlinarith
      exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    calc R_ν / ‖faddeevEigG ζ b L_tor n‖
        ≤ R_ν / (R_ν ^ 2 / 2) :=
          div_le_div_of_nonneg_left hR_nn (by positivity) hre_ge
      _ = 2 / R_ν := by field_simp [hR_pos.ne']
      _ ≤ 2 / (4 * |β|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcase.le
      _ = 1 / (2 * |β|) := by ring
      _ ≤ 1 / (2 * s) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ L_tor + 1 / (2 * s) := by linarith

/-- Exact pointwise product linking `halfPhase` and `UnitAddTorus.mFourier` to `shiftedMode`
under `torusToBox b L_tor`. -/
lemma halfPhase_mul_mFourier_eq_shiftedMode (b : OrthonormalBasis (Fin 3) ℝ R3) {L_tor : ℝ}
    (hL : 0 < L_tor) (n : Fin 3 → ℤ) (τ : UnitAddTorus (Fin 3)) :
    halfPhase b L_tor (torusToBox b L_tor τ) * UnitAddTorus.mFourier n τ =
      shiftedMode b L_tor n (torusToBox b L_tor τ) := by
  set t : Fin 3 → ℝ :=
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1
  have hcoord : ∀ j : Fin 3, ⟪b j, torusToBox b L_tor τ⟫ = L_tor * t j := fun j => by
    unfold torusToBox
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hτ_eq : ∀ j : Fin 3, τ j = (t j : UnitAddCircle) := fun j => by
    have hsym := (UnitAddTorus.measurableEquivPiIoc
      (fun _ : Fin 3 => (-1 / 2 : ℝ))).symm_apply_apply τ
    have hj := congrFun hsym j
    simp [t]
  have hmf : UnitAddTorus.mFourier n τ =
      Complex.exp (Complex.I * ∑ j : Fin 3, ((2 * Real.pi * (n j : ℝ) * t j : ℝ) : ℂ)) := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    have hfac : ∀ j : Fin 3, fourier (n j) (τ j) =
        Complex.exp (Complex.I * ((2 * Real.pi * (n j : ℝ) * t j : ℝ) : ℂ)) := fun j => by
      rw [hτ_eq j, fourier_coe_apply]
      congr 1; push_cast; ring
    simp_rw [hfac, ← Complex.exp_sum, Finset.mul_sum]
  rw [hmf]
  unfold halfPhase shiftedMode
  rw [← Complex.exp_add]
  congr 1
  simp_rw [hcoord, shiftedFreq]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  push_cast
  field_simp [hL.ne']
  ring

/-- Basis invariance of the Euclidean squared gradient norm of any function `f : R3 → ℂ`:
`∑_j ‖dirDeriv e3 j f x‖² = ∑_j ‖dirDeriv b j f x‖²` for every orthonormal basis `b`. -/
lemma sum_sq_norm_dirDeriv_eq_basis (b : OrthonormalBasis (Fin 3) ℝ R3) (f : R3 → ℂ) (x : R3) :
    ∑ j : Fin 3, ‖dirDeriv e3 j f x‖ ^ 2 = ∑ j : Fin 3, ‖dirDeriv b j f x‖ ^ 2 := by
  set L : R3 →L[ℝ] ℂ := fderiv ℝ f x
  set v : R3 := (InnerProductSpace.toDual ℝ R3).symm (Complex.reCLM.comp L)
  set w : R3 := (InnerProductSpace.toDual ℝ R3).symm (Complex.imCLM.comp L)
  have hv : ∀ y : R3, (L y).re = ⟪v, y⟫ := fun y => by simp [v]
  have hw : ∀ y : R3, (L y).im = ⟪w, y⟫ := fun y => by simp [w]
  have hbasis : ∀ (B : OrthonormalBasis (Fin 3) ℝ R3),
      ∑ j : Fin 3, ‖L (B j)‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := fun B => by
    have hnorm : ∀ j : Fin 3, ‖L (B j)‖ ^ 2 = ⟪v, B j⟫ ^ 2 + ⟪w, B j⟫ ^ 2 := fun j => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hv, hw]; ring
    have hsum : ∀ u : R3, ∑ j : Fin 3, ⟪u, B j⟫ ^ 2 = ‖u‖ ^ 2 := fun u => by
      have hp := B.sum_sq_norm_inner_right u
      simp only [Real.norm_eq_abs, sq_abs] at hp
      have hc : (∑ j : Fin 3, ⟪u, B j⟫ ^ 2) = ∑ j : Fin 3, ⟪B j, u⟫ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
      rw [hc, hp]
    simp_rw [hnorm, Finset.sum_add_distrib, hsum]
  unfold dirDeriv
  exact (hbasis e3).trans (hbasis b).symm

/-- Linear phase functional of `shiftedMode b L_tor n`. -/
private noncomputable def shiftedModeLin (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (n : Fin 3 → ℤ) : R3 →L[ℝ] ℂ :=
  ∑ j : Fin 3, (Complex.I * (shiftedFreq L_tor n j : ℂ)) •
    (Complex.ofRealCLM.comp (innerSL ℝ (b j)))

private lemma shiftedModeLin_apply (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (n : Fin 3 → ℤ) (x : R3) :
    shiftedModeLin b L_tor n x =
      Complex.I * ∑ j : Fin 3, ((shiftedFreq L_tor n j * ⟪b j, x⟫ : ℝ) : ℂ) := by
  simp only [shiftedModeLin, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

private lemma shiftedModeLin_basis (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (n : Fin 3 → ℤ) (j : Fin 3) :
    shiftedModeLin b L_tor n (b j) = Complex.I * (shiftedFreq L_tor n j : ℂ) := by
  rw [shiftedModeLin_apply]
  have hinner : ∀ m : Fin 3, ⟪b m, b j⟫ = if m = j then 1 else 0 := fun m =>
    (orthonormal_iff_ite.mp b.orthonormal) m j
  simp_rw [hinner, mul_ite, mul_one, mul_zero, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma contDiff_shiftedMode (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ) (n : Fin 3 → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftedMode b L_tor n) := by
  have heq : shiftedMode b L_tor n = fun x => Complex.exp (shiftedModeLin b L_tor n x) :=
    funext fun x => by simp [shiftedMode, shiftedModeLin_apply]
  rw [heq]
  exact Complex.contDiff_exp.comp (shiftedModeLin b L_tor n).contDiff

lemma dirDeriv_shiftedMode (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ) (n : Fin 3 → ℤ)
    (j : Fin 3) (x : R3) :
    dirDeriv b j (shiftedMode b L_tor n) x =
      Complex.I * (shiftedFreq L_tor n j : ℂ) * shiftedMode b L_tor n x := by
  have heq : shiftedMode b L_tor n = Complex.exp ∘ shiftedModeLin b L_tor n :=
    funext fun y => by simp [shiftedMode, shiftedModeLin_apply]
  unfold dirDeriv
  rw [heq]
  have h1 := (Complex.hasDerivAt_exp (shiftedModeLin b L_tor n x)).hasFDerivAt.restrictScalars ℝ
  have h2 := h1.comp x (shiftedModeLin b L_tor n).hasFDerivAt
  rw [h2.fderiv]
  change (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (shiftedModeLin b L_tor n x)))
    (shiftedModeLin b L_tor n (b j)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, shiftedModeLin_basis, smul_eq_mul]
  simp only [Function.comp_apply]

lemma contDiff_cgoPlaneWave (ζ : ComplexVec3) :
    ContDiff ℝ (⊤ : ℕ∞) (cgoPlaneWave ζ) := by
  have heq : cgoPlaneWave ζ = fun x => Complex.exp ((Complex.I • evalRCLM ζ) x) :=
    funext fun x => by simp [cgoPlaneWave, evalRCLM_apply, smul_eq_mul]
  rw [heq]
  exact Complex.contDiff_exp.comp (Complex.I • evalRCLM ζ).contDiff

lemma dirDeriv_cgoPlaneWave (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (j : Fin 3) (x : R3) :
    dirDeriv b j (cgoPlaneWave ζ) x =
      Complex.I * evalR ζ (b j) * cgoPlaneWave ζ x := by
  have heq : cgoPlaneWave ζ = Complex.exp ∘ (Complex.I • evalRCLM ζ) :=
    funext fun y => by simp [cgoPlaneWave, evalRCLM_apply, smul_eq_mul]
  unfold dirDeriv
  rw [heq]
  have h1 := (Complex.hasDerivAt_exp ((Complex.I • evalRCLM ζ) x)).hasFDerivAt.restrictScalars ℝ
  have h2 := h1.comp x (Complex.I • evalRCLM ζ).hasFDerivAt
  rw [h2.fderiv]
  change (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((Complex.I • evalRCLM ζ) x)))
    ((Complex.I • evalRCLM ζ) (b j)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_apply, evalRCLM_apply, smul_eq_mul,
    smul_eq_mul]
  simp only [Function.comp_apply]

/-- Exact `L²` Parseval identity on `boxSet b L_tor` for any finite linear combination of
shifted Hähner modes `shiftedMode b L_tor n`. -/
theorem integral_boxSet_norm_sq_sum_shiftedMode (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L_tor : ℝ} (hL : 0 < L_tor) (c : (Fin 3 → ℤ) → ℂ) (S : Finset (Fin 3 → ℤ)) :
    ∫ x in boxSet b L_tor, ‖∑ n ∈ S, c n * shiftedMode b L_tor n x‖ ^ 2 =
      L_tor ^ 3 * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hcont : Continuous (fun x : R3 => ‖∑ n ∈ S, c n * shiftedMode b L_tor n x‖ ^ 2) :=
    (cont_finset_sum S fun n _ =>
      continuous_const.mul (contDiff_shiftedMode b L_tor n).continuous).norm.pow 2
  have htor := integral_torusToBox b hL hcont.aestronglyMeasurable
  -- Rewrite the torus integral as `∫ τ, ‖u τ‖²` for `u = ∑ n ∈ S, c n • mFourierLp 2 n`:
  set u : L2Torus3 := ∑ n ∈ S, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
  have hu_ae : (u : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => ∑ n ∈ S, c n * UnitAddTorus.mFourier n τ := by
    have hsum_ae := Lp_coeFn_finset_sum S (fun n => c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n)
    have hterm_ae : ∀ n ∈ S,
        ((c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n : L2Torus3) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[
          torusMeasure3] fun τ => c n * UnitAddTorus.mFourier n τ := fun n _ => by
      filter_upwards [Lp.coeFn_smul (c n) (UnitAddTorus.mFourierLp (d := Fin 3) 2 n),
        UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n] with τ h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [h1, h2]
    have hall : ∀ᵐ τ ∂torusMeasure3, ∀ n ∈ S,
        ((c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n : L2Torus3) : UnitAddTorus (Fin 3) → ℂ) τ =
          c n * UnitAddTorus.mFourier n τ :=
      (ae_ball_iff S.countable_toSet).mpr hterm_ae
    filter_upwards [hsum_ae, hall] with τ h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun n hn => h2 n hn
  have hint_eq : ∫ τ, ‖∑ n ∈ S, c n * shiftedMode b L_tor n (torusToBox b L_tor τ)‖ ^ 2
      ∂torusMeasure3 = ∫ τ, ‖u τ‖ ^ 2 ∂torusMeasure3 := by
    refine integral_congr_ae ?_
    filter_upwards [hu_ae] with τ hτ
    rw [hτ]
    have hfac : ∑ n ∈ S, c n * shiftedMode b L_tor n (torusToBox b L_tor τ) =
        halfPhase b L_tor (torusToBox b L_tor τ) * ∑ n ∈ S, c n * UnitAddTorus.mFourier n τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← halfPhase_mul_mFourier_eq_shiftedMode b hL n τ]; ring
    rw [hfac, norm_mul, norm_halfPhase, one_mul]
  have hu_norm_sq : ∫ τ, ‖u τ‖ ^ 2 ∂torusMeasure3 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
    have hinner_u : ((∫ τ, ‖u τ‖ ^ 2 ∂torusMeasure3 : ℝ) : ℂ) = inner ℂ u u := by
      have hcast : ∫ τ, ((‖u τ‖ ^ 2 : ℝ) : ℂ) ∂torusMeasure3 =
          ((∫ τ, ‖u τ‖ ^ 2 ∂torusMeasure3 : ℝ) : ℂ) := integral_ofReal
      rw [MeasureTheory.L2.inner_def, ← hcast]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      dsimp only
      rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin 3))
    have hcalc : inner ℂ u u = ∑ n ∈ S, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      simp only [u, inner_sum, sum_inner, inner_smul_left, inner_smul_right, horth]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hm, ↓reduceIte]
      rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
    have hre := congrArg Complex.re (hinner_u.trans hcalc)
    simpa only [Complex.re_sum, Complex.ofReal_re] using hre
  have hbox : (L_tor ^ 3)⁻¹ * ∫ x in boxSet b L_tor, ‖∑ n ∈ S, c n * shiftedMode b L_tor n x‖ ^ 2 =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
    simpa [smul_eq_mul, hint_eq, hu_norm_sq] using htor.symm
  have hL3 : L_tor ^ 3 ≠ 0 := (pow_pos hL 3).ne'
  calc ∫ x in boxSet b L_tor, ‖∑ n ∈ S, c n * shiftedMode b L_tor n x‖ ^ 2
      = L_tor ^ 3 * ((L_tor ^ 3)⁻¹ *
          ∫ x in boxSet b L_tor, ‖∑ n ∈ S, c n * shiftedMode b L_tor n x‖ ^ 2) := by
          field_simp [hL3]
    _ = L_tor ^ 3 * ∑ n ∈ S, ‖c n‖ ^ 2 := by rw [hbox]

/-- Finite Fourier-truncated Faddeev remainder on `ℝ³` over a finite frequency set `S`. -/
noncomputable def faddeevRemTrunc (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (r : L2Torus3) (S : Finset (Fin 3 → ℤ)) (x : R3) : ℂ :=
  ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x

/-- Smooth `C^∞(ℝ³)` finite Fourier-truncated Faddeev CGO quasimode `v_S = e^{iζ·x}(1 + r_S)`. -/
noncomputable def faddeevQuasi3D (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (r : L2Torus3) (S : Finset (Fin 3 → ℤ)) (x : R3) : ℂ :=
  cgoPlaneWave ζ x * (1 + faddeevRemTrunc b L_tor r S x)

lemma contDiff_faddeevRemTrunc (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (r : L2Torus3) (S : Finset (Fin 3 → ℤ)) :
    ContDiff ℝ (⊤ : ℕ∞) (faddeevRemTrunc b L_tor r S) :=
  ContDiff.sum fun n _ => contDiff_const.mul (contDiff_shiftedMode b L_tor n)

lemma contDiff_faddeevQuasi3D (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (r : L2Torus3) (S : Finset (Fin 3 → ℤ)) :
    ContDiff ℝ (⊤ : ℕ∞) (faddeevQuasi3D ζ b L_tor r S) :=
  (contDiff_cgoPlaneWave ζ).mul (contDiff_const.add (contDiff_faddeevRemTrunc b L_tor r S))

lemma dirDeriv_faddeevRemTrunc (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (r : L2Torus3) (S : Finset (Fin 3 → ℤ)) (j : Fin 3) (x : R3) :
    dirDeriv b j (faddeevRemTrunc b L_tor r S) x =
      ∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x := by
  unfold faddeevRemTrunc dirDeriv
  have hfd : HasFDerivAt
      (fun y => ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
        shiftedMode b L_tor n y)
      (∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) •
        fderiv ℝ (shiftedMode b L_tor n) x) x := by
    refine HasFDerivAt.fun_sum fun n _ => ?_
    exact ((contDiff_shiftedMode b L_tor n).differentiable (by simp) x).hasFDerivAt.const_smul
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n)
  rw [hfd.fderiv, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_apply, smul_eq_mul]
  change (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n *
    dirDeriv b j (shiftedMode b L_tor n) x = _
  rw [dirDeriv_shiftedMode]
  ring

lemma dirDeriv_faddeevQuasi3D (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (r : L2Torus3) (S : Finset (Fin 3 → ℤ)) (j : Fin 3) (x : R3) :
    dirDeriv b j (faddeevQuasi3D ζ b L_tor r S) x =
      Complex.I * evalR ζ (b j) * faddeevQuasi3D ζ b L_tor r S x +
        cgoPlaneWave ζ x * dirDeriv b j (faddeevRemTrunc b L_tor r S) x := by
  unfold faddeevQuasi3D dirDeriv
  have hd1 := ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt
  have hd2 : HasFDerivAt (fun y => 1 + faddeevRemTrunc b L_tor r S y)
      (fderiv ℝ (faddeevRemTrunc b L_tor r S) x) x := by
    simpa using (hasFDerivAt_const (1 : ℂ) x).fun_add
      ((contDiff_faddeevRemTrunc b L_tor r S).differentiable (by simp) x).hasFDerivAt
  have hmul := (hd1.fun_mul hd2).fderiv
  rw [hmul, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  change cgoPlaneWave ζ x * dirDeriv b j (faddeevRemTrunc b L_tor r S) x +
      (1 + faddeevRemTrunc b L_tor r S x) * dirDeriv b j (cgoPlaneWave ζ) x =
      Complex.I * evalR ζ (b j) * (cgoPlaneWave ζ x * (1 + faddeevRemTrunc b L_tor r S x)) +
      cgoPlaneWave ζ x * dirDeriv b j (faddeevRemTrunc b L_tor r S) x
  rw [dirDeriv_cgoPlaneWave]
  ring

/-- Exact Laplacian of the smooth Fourier-truncated Faddeev quasimode for any null-shell `ζ`:
`-Δ v_S(x) = e^{iζ·x} ∑_{n ∈ S} (λ_n(ζ,b) r̂_n) φ_n(x)`. -/
theorem neg_laplacian_faddeevQuasi3D {ζ : ComplexVec3} (hcdot : cdot ζ ζ = 0)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ) (r : L2Torus3)
    (S : Finset (Fin 3 → ℤ)) (x : R3) :
    -laplacian (faddeevQuasi3D ζ b L_tor r S) x =
      cgoPlaneWave ζ x *
        ∑ n ∈ S, (faddeevEigG ζ b L_tor n *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x := by
  have hexpand : faddeevQuasi3D ζ b L_tor r S =
      fun y => cgoPlaneWave ζ y +
        ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
          (cgoPlaneWave ζ y * shiftedMode b L_tor n y) := by
    funext y
    unfold faddeevQuasi3D faddeevRemTrunc
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by ring
  have hmode_cd : ∀ n : Fin 3 → ℤ,
      ContDiff ℝ 2 (fun y => cgoPlaneWave ζ y * shiftedMode b L_tor n y) := fun n =>
    ((contDiff_cgoPlaneWave ζ).mul (contDiff_shiftedMode b L_tor n)).of_le (by simp)
  have hsum_cd : ContDiff ℝ 2 (fun y => ∑ n ∈ S,
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
        (cgoPlaneWave ζ y * shiftedMode b L_tor n y)) :=
    ContDiff.sum fun n _ => contDiff_const.mul (hmode_cd n)
  have hlap0 : laplacian (cgoPlaneWave ζ) x = 0 := by
    have h := laplacian_cgoPlaneWave ζ x
    rw [hcdot, zero_mul, add_zero] at h
    exact h
  have hlap_mode : ∀ n : Fin 3 → ℤ,
      laplacian (fun y => cgoPlaneWave ζ y * shiftedMode b L_tor n y) x =
        -(faddeevEigG ζ b L_tor n) * (cgoPlaneWave ζ x * shiftedMode b L_tor n x) := fun n => by
    have h := helmholtz_planeWave_mul_shiftedModeG ζ b (k := 0) (by simpa using hcdot) L_tor n x
    simpa using h
  -- Compute `laplacian` via `laplacian_eq_sum_dirDeriv2 b` (linearity of `iteratedFDeriv`!):
  have hlap_add : ∀ {f g : R3 → ℂ}, ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      laplacian (fun y => f y + g y) x = laplacian f x + laplacian g x := by
    intro f g hf hg
    rw [laplacian_eq_sum_dirDeriv2 b, laplacian_eq_sum_dirDeriv2 b, laplacian_eq_sum_dirDeriv2 b,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold dirDeriv2
    have hfun : (fun y => f y + g y) = f + g := rfl
    rw [hfun, iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt]
    rfl
  have hlap_cmul : ∀ (a : ℂ) {f : R3 → ℂ}, ContDiff ℝ 2 f →
      laplacian (fun y => a * f y) x = a * laplacian f x := by
    intro a f hf
    rw [laplacian_eq_sum_dirDeriv2 b, laplacian_eq_sum_dirDeriv2 b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold dirDeriv2
    have hfun : (fun y => a * f y) = a • f := rfl
    rw [hfun, iteratedFDeriv_const_smul_apply hf.contDiffAt]
    rfl
  have hlap_sum : ∀ (T : Finset (Fin 3 → ℤ)),
      laplacian (fun y => ∑ n ∈ T, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
        (cgoPlaneWave ζ y * shiftedMode b L_tor n y)) x =
      ∑ n ∈ T, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
        laplacian (fun y => cgoPlaneWave ζ y * shiftedMode b L_tor n y) x := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [laplacian_eq_sum_dirDeriv2 b]
      refine Finset.sum_eq_zero fun j _ => ?_
      unfold dirDeriv2
      rw [iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
      rfl
    | insert a T ha ih =>
      have hfun : (fun y => ∑ n ∈ insert a T, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
          (cgoPlaneWave ζ y * shiftedMode b L_tor n y)) =
        fun y => (((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r a) *
          (cgoPlaneWave ζ y * shiftedMode b L_tor a y)) +
          ∑ n ∈ T, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) *
            (cgoPlaneWave ζ y * shiftedMode b L_tor n y) :=
        funext fun y => Finset.sum_insert ha
      rw [hfun, hlap_add (contDiff_const.mul (hmode_cd a))
        (ContDiff.sum fun n _ => contDiff_const.mul (hmode_cd n)),
        hlap_cmul _ (hmode_cd a), ih, Finset.sum_insert ha]
  rw [hexpand, hlap_add ((contDiff_cgoPlaneWave ζ).of_le (by simp)) hsum_cd,
    hlap0, zero_add, hlap_sum S]
  simp_rw [hlap_mode]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- Pointwise bound on `‖cgoPlaneWave ζ x‖` inside `boxSetND e3 L` when `Im ζ = β • b 2`. -/
lemma norm_cgoPlaneWave_le_on_boxSetND {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {β L : ℝ} (hL : 0 < L) (him : ζ.im = β • b 2) {x : R3} (hx : x ∈ boxSetND e3 L) :
    ‖cgoPlaneWave ζ x‖ ≤ Real.exp (Real.sqrt 3 * (L / 2) * |β|) := by
  unfold cgoPlaneWave
  rw [Complex.norm_exp]
  have hre : (Complex.I * evalR ζ x).re = -⟪ζ.im, x⟫ := by
    simp [evalR, Complex.mul_re]
  rw [hre]
  refine Real.exp_le_exp.mpr ?_
  have hnorm_im : ‖ζ.im‖ = |β| := by
    rw [him, norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
  have hx_le := norm_le_sqrt3_half_L_of_mem hL hx
  have habs : |-⟪ζ.im, x⟫| ≤ Real.sqrt 3 * (L / 2) * |β| := by
    rw [abs_neg]
    calc |⟪ζ.im, x⟫| ≤ ‖ζ.im‖ * ‖x‖ := abs_real_inner_le_norm ζ.im x
      _ = |β| * ‖x‖ := by rw [hnorm_im]
      _ ≤ |β| * (Real.sqrt 3 * (L / 2)) := mul_le_mul_of_nonneg_left hx_le (abs_nonneg β)
      _ = Real.sqrt 3 * (L / 2) * |β| := by ring
  exact (le_abs_self _).trans habs

/-- Helper: partial sum of squared Fourier coefficients is bounded by `‖g‖²` in `L2Torus3`. -/
lemma sum_sq_norm_mFourierBasis_repr_le (g : L2Torus3) (S : Finset (Fin 3 → ℤ)) :
    ∑ n ∈ S, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  have hhs := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin 3) g
  have hcoef : ∀ n : Fin 3 → ℤ,
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n = UnitAddTorus.mFourierCoeff g n :=
    fun n => UnitAddTorus.mFourierBasis_repr (d := Fin 3) g n
  have hnorm_eq : ∫ t, ‖g t‖ ^ 2 ∂torusMeasure3 = ‖g‖ ^ 2 := by
    have h1 : ((∫ t, ‖g t‖ ^ 2 ∂torusMeasure3 : ℝ) : ℂ) = inner ℂ g g := by
      have hcast : ∫ t, ((‖g t‖ ^ 2 : ℝ) : ℂ) ∂torusMeasure3 =
          ((∫ t, ‖g t‖ ^ 2 ∂torusMeasure3 : ℝ) : ℂ) := integral_ofReal
      rw [MeasureTheory.L2.inner_def, ← hcast]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (inner ℂ g g).re = ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hre := congrArg Complex.re h1
    simpa only [Complex.ofReal_re, h2] using hre
  simp_rw [hcoef]
  rw [← hnorm_eq]
  exact sum_le_hasSum S (fun n _ => sq_nonneg _) hhs

private lemma faddeevQuasi3D_pt_w_bound {c_min M₁ : ℝ} (hc_min : 0 < c_min) (_hM₁ : 0 ≤ M₁)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγ_bd : ∀ x : R3, c_min ≤ γ x)
    (hγ_grad : ∀ x : R3, ‖fderiv ℝ γ x‖ ≤ M₁) {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (x : R3) :
    let w : R3 → ℂ := fun y => ((Real.sqrt (γ y))⁻¹ : ℂ) * v y
    ‖w x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2 ≤
      (3 / c_min + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) *
        (‖v x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j v x‖ ^ 2) := by
  intro w
  have hγp : ∀ y, 0 < γ y := fun y => lt_of_lt_of_le hc_min (hγ_bd y)
  have hgx : c_min ≤ γ x := hγ_bd x
  have hgp : 0 < γ x := hγp x
  have hsr : 0 < Real.sqrt (γ x) := Real.sqrt_pos.mpr hgp
  have hinv_norm : ‖((Real.sqrt (γ x))⁻¹ : ℂ)‖ = (Real.sqrt (γ x))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsr]
  have hinv_sq : ((Real.sqrt (γ x))⁻¹) ^ 2 ≤ 1 / c_min := by
    rw [inv_pow, Real.sq_sqrt hgp.le, one_div]
    exact inv_anti₀ hc_min hgx
  have hw_val : ‖w x‖ ^ 2 ≤ (1 / c_min) * ‖v x‖ ^ 2 := by
    dsimp only [w]
    rw [norm_mul, hinv_norm, mul_pow]
    exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)
  have hd_si : ∀ j : Fin 3,
      ‖dirDeriv e3 j (fun y => ((Real.sqrt (γ y))⁻¹ : ℂ)) x‖ ^ 2 ≤
        M₁ ^ 2 / (4 * c_min ^ 3) := fun j => by
    rw [dirDeriv_inv_ofReal_sqrt hγ hγp j x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hgf : |dirDerivR e3 j γ x| ≤ M₁ := by
      calc |dirDerivR e3 j γ x| = ‖fderiv ℝ γ x (e3 j)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ γ x‖ * ‖e3 j‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ γ x‖ := by rw [e3.orthonormal.1 j, mul_one]
        _ ≤ M₁ := hγ_grad x
    have hnum : (dirDerivR e3 j γ x) ^ 2 ≤ M₁ ^ 2 := by
      have h1 : |dirDerivR e3 j γ x| ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hgf 2
      rwa [sq_abs] at h1
    have hden : 4 * c_min ^ 3 ≤ 4 * (γ x) ^ 3 := by gcongr
    have hsimp : (-(dirDerivR e3 j γ x / (2 * Real.sqrt (γ x))) / γ x) ^ 2 =
        (dirDerivR e3 j γ x) ^ 2 / (4 * (γ x) ^ 3) := by
      have hsq := Real.sq_sqrt hgp.le
      field_simp [hsr.ne', hgp.ne']
      nlinarith [hsq]
    rw [hsimp]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hsi_cd : ContDiff ℝ 2 (fun y : R3 => ((Real.sqrt (γ y))⁻¹ : ℂ)) :=
    contDiff_inv_ofReal_sqrt hγ hγp
  have hd_w : ∀ j : Fin 3,
      ‖dirDeriv e3 j w x‖ ^ 2 ≤
        2 * (M₁ ^ 2 / (4 * c_min ^ 3)) * ‖v x‖ ^ 2 +
          2 * (1 / c_min) * ‖dirDeriv e3 j v x‖ ^ 2 := fun j => by
    have hprod : dirDeriv e3 j w x =
        dirDeriv e3 j (fun y => ((Real.sqrt (γ y))⁻¹ : ℂ)) x * v x +
          ((Real.sqrt (γ x))⁻¹ : ℂ) * dirDeriv e3 j v x :=
      dirDeriv_mul e3 j (hsi_cd.differentiable (by norm_num) x) (hv.differentiable (by norm_num) x)
    rw [hprod]
    have h2ab : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
      have ht := norm_add_le a b
      have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hstep := h2ab (dirDeriv e3 j (fun y => ((Real.sqrt (γ y))⁻¹ : ℂ)) x * v x)
      (((Real.sqrt (γ x))⁻¹ : ℂ) * dirDeriv e3 j v x)
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hinv_norm] at hstep
    have hp1 := mul_le_mul_of_nonneg_right (hd_si j) (sq_nonneg ‖v x‖)
    have hp2 := mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg ‖dirDeriv e3 j v x‖)
    linarith
  have hsum_w : ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2 ≤
      (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 +
        (2 / c_min) * ∑ j : Fin 3, ‖dirDeriv e3 j v x‖ ^ 2 := by
    calc ∑ j : Fin 3, ‖dirDeriv e3 j w x‖ ^ 2
        ≤ ∑ j : Fin 3, (2 * (M₁ ^ 2 / (4 * c_min ^ 3)) * ‖v x‖ ^ 2 +
            2 * (1 / c_min) * ‖dirDeriv e3 j v x‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hd_w j
      _ = 3 * (2 * (M₁ ^ 2 / (4 * c_min ^ 3)) * ‖v x‖ ^ 2) +
            (2 * (1 / c_min)) * ∑ j : Fin 3, ‖dirDeriv e3 j v x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          norm_num
      _ = (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 +
            (2 / c_min) * ∑ j : Fin 3, ‖dirDeriv e3 j v x‖ ^ 2 := by ring
  have hc1 : 0 < 1 / c_min := by positivity
  have hc1b : 0 < 2 / c_min := by positivity
  have hc2 : 0 ≤ 3 * M₁ ^ 2 / (2 * c_min ^ 3) := by positivity
  have hsplit3 : 3 / c_min = 1 / c_min + 2 / c_min := by ring
  have hK1 : 1 / c_min + 3 * M₁ ^ 2 / (2 * c_min ^ 3) ≤
      3 / c_min + 3 * M₁ ^ 2 / (2 * c_min ^ 3) := by
    linarith
  have hK2 : 2 / c_min ≤ 3 / c_min + 3 * M₁ ^ 2 / (2 * c_min ^ 3) := by linarith
  have hs1 := mul_le_mul_of_nonneg_right hK1 (sq_nonneg ‖v x‖)
  have hs2 := mul_le_mul_of_nonneg_right hK2
    (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖dirDeriv e3 j v x‖)
  linarith

private lemma faddeevQuasi3D_pt_v_bound {L β : ℝ} (hL : 0 < L)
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

/-- **Uniform-in-`S` `H¹(Q_L)` Bound AND `L²(Q_L)` Residual Convergence for Smooth Fourier-Truncated
Faddeev Quasimodes `v_S = e^{iζ·x}(1 + r_S)`:**
for ANY `C²` positive conductivity `γ` with `c_min ≤ γ ≤ C_max`, `‖∇γ‖ ≤ M₁`, `‖q‖_∞ ≤ M₀` on
`Q_L`, and ANY null-shell admissible `ζ` (`ζ · ζ = 0`, `Im ζ = β • b 2`, `0 < s ≤ |β|`,
`s > L M₀ / π`), the `C^∞` quasimodes `v_S` built from `r = cgoRemainderG ζ b 1 hX (-qInf)` satisfy:
1. Uniform-in-`S` `H¹(Q_L)` bound on `w_S = γ^{-1/2} v_S`;
2. `∫_{Q_L} ‖(-Δ + q) v_S‖² → 0` as `S → atTop` in `Finset (Fin 3 → ℤ)`;
3. Uniform-in-`S` `L²(Q_L)` bound `∫_{Q_L} ‖r_S‖² ≤ (2L)³ ‖r‖²`. -/
theorem faddeevQuasi3D_uniform_H1_and_residual {L c_min C_max M₁ M₀ s β : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hγ_bd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hγ_grad : ∀ x : R3, ‖fderiv ℝ γ x‖ ≤ M₁)
    (hq_bd : ∀ x ∈ boxSetND e3 L, ‖liouvillePotentialReal γ x‖ ≤ M₀)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    (hcdot : cdot ζ ζ = 0) (hs : 0 < s) (him : ζ.im = β • b 2) (hsβ : s ≤ |β|)
    (hs_big : L * M₀ / Real.pi < s) :
    let L_tor := 2 * L
    let hL_tor : 0 < L_tor := by positivity
    let hadm : FaddeevAdmissible ζ b s := ⟨hs, β, him, hsβ⟩
    let qInf : LInfR3 (boxSetND e3 L) :=
      MemLp.toLp (fun x => (boxSetND e3 L).indicator (liouvillePotentialReal γ) x)
        (MemLp.of_bound
          ((continuous_liouvillePotentialReal hγ
            (fun x => lt_of_lt_of_le hc_min (hγ_bd x).1)).aestronglyMeasurable.indicator
            (measurableSet_boxSetND e3 L))
          M₀ (Eventually.of_forall fun x => by
            by_cases hx : x ∈ boxSetND e3 L
            · simp only [Set.indicator_of_mem hx]; exact hq_bd x hx
            · simp only [Set.indicator_of_notMem hx, norm_zero]; exact hM₀))
    let r : L2Torus3 := cgoRemainderG ζ b 1 (measurableSet_boxSetND e3 L) (-qInf) hadm hL_tor
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * |β|)
    let K_γ : ℝ := 3 / c_min + 3 * M₁ ^ 2 / (2 * c_min ^ 3)
    let W_bd : ℝ := Real.sqrt (K_γ * (2 * E_β ^ 2 *
      ((1 + 4 * |β| ^ 2) * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2) +
        L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (M₀ * (1 + ‖r‖)) ^ 2)))
    (‖r‖ ≤ L_tor * M₀ / (2 * Real.pi * s - L_tor * M₀)) ∧
    (∀ S : Finset (Fin 3 → ℤ),
      ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤ L_tor ^ 3 * ‖r‖ ^ 2) ∧
    (∀ S : Finset (Fin 3 → ℤ),
      let vS := faddeevQuasi3D ζ b L_tor r S
      let wS : R3 → ℂ := fun x => ((Real.sqrt (γ x))⁻¹ : ℂ) * vS x
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖wS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j wS x‖ ^ 2) ≤ W_bd) ∧
    Tendsto (fun S : Finset (Fin 3 → ℤ) =>
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖-laplacian (faddeevQuasi3D ζ b L_tor r S) x +
          liouvillePotentialReal γ x * faddeevQuasi3D ζ b L_tor r S x‖ ^ 2))
      atTop (𝓝 0) := by
  intro L_tor hL_tor hadm qInf r E_β K_γ W_bd
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hγ_bd x).1
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hq_cont : Continuous (liouvillePotentialReal γ) :=
    continuous_liouvillePotentialReal hγ hγ_pos
  have hqInf_norm : ‖-qInf‖ ≤ M₀ := by
    rw [norm_neg]
    dsimp only [qInf]
    rw [Lp.norm_toLp, eLpNorm_exponent_top (hq_cont.aestronglyMeasurable.indicator hX)]
    have hle := eLpNormEssSup_le_of_ae_bound (μ := volume.restrict (boxSetND e3 L))
      (f := (boxSetND e3 L).indicator (liouvillePotentialReal γ)) (C := M₀)
      (Eventually.of_forall fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · simp only [Set.indicator_of_mem hx]; exact hq_bd x hx
        · simp only [Set.indicator_of_notMem hx, norm_zero]; exact hM₀)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (le_of_eq (ENNReal.toReal_ofReal hM₀))
  have hc_big : L_tor * (1 : ℝ) ^ 2 * ‖-qInf‖ / (2 * Real.pi) < s := by
    have h1 : L_tor * (1 : ℝ) ^ 2 * ‖-qInf‖ / (2 * Real.pi) ≤ L * M₀ / Real.pi := by
      have heq : L_tor * (1 : ℝ) ^ 2 * M₀ / (2 * Real.pi) = L * M₀ / Real.pi := by
        dsimp only [L_tor]; ring
      rw [← heq]
      gcongr
    exact lt_of_le_of_lt h1 hs_big
  -- 1. `‖r‖` bound directly from `norm_cgoRemainderG_le`:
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
  -- Fixed-point equation `r = faddeevTorusOpG ζ b hadm hL_tor f`:
  set f : L2Torus3 :=
    torusContrastMulCLM 1 hX (-qInf) b hL_tor r + torusSource 1 hX (-qInf) b hL_tor
  have hr_eq_Gf : r = faddeevTorusOpG ζ b hadm hL_tor f := by
    have hsol := cgoRemainderG_solves ζ b 1 hX (-qInf) hadm hL_tor hc_big
    dsimp only [f]
    rw [map_add]
    exact eq_add_of_sub_eq' hsol
  have hrepr_r : ∀ n : Fin 3 → ℤ,
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n =
        (faddeevEigG ζ b L_tor n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n :=
        fun n => by
    rw [hr_eq_Gf, faddeevTorusOpG_repr]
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
  -- 2. Uniform-in-`S` `L²(Q_L)` bound on `r_S`:
  have hrS_L2 : ∀ S : Finset (Fin 3 → ℤ),
      ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 ≤ L_tor ^ 3 * ‖r‖ ^ 2 := fun S => by
    have hcont : Continuous (fun x : R3 => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) :=
      (contDiff_faddeevRemTrunc b L_tor r S).continuous.norm.pow 2
    have hbox_int : IntegrableOn (fun x => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)
        (boxSet b L_tor) volume :=
      integrableOn_boxSet_of_continuous b hL_tor hcont
    have hmono := setIntegral_mono_set hbox_int
      (Eventually.of_forall fun _ => sq_nonneg _) hsub_ae
    calc ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2
        ≤ ∫ x in boxSet b L_tor, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2 := hmono
      _ = L_tor ^ 3 * ∑ n ∈ S, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n‖ ^ 2 :=
          integral_boxSet_norm_sq_sum_shiftedMode b hL_tor _ S
      _ ≤ L_tor ^ 3 * ‖r‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sq_norm_mFourierBasis_repr_le r S) (by positivity)
  -- 3. Uniform-in-`S` `H¹(Q_L)` bound on `w_S`:
  have hwS_H1 : ∀ S : Finset (Fin 3 → ℤ),
      let vS := faddeevQuasi3D ζ b L_tor r S
      let wS : R3 → ℂ := fun x => ((Real.sqrt (γ x))⁻¹ : ℂ) * vS x
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖wS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j wS x‖ ^ 2) ≤ W_bd := by
    intro S vS wS
    have hvS_cd : ContDiff ℝ 2 vS := (contDiff_faddeevQuasi3D ζ b L_tor r S).of_le (by simp)
    have hwS_cd : ContDiff ℝ 2 wS := (contDiff_inv_ofReal_sqrt hγ hγ_pos).mul hvS_cd
    have hpt_w : ∀ x : R3,
        ‖wS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j wS x‖ ^ 2 ≤
          K_γ * (‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) := fun x =>
      faddeevQuasi3D_pt_w_bound hc_min hM₁ hγ (fun y => (hγ_bd y).1) hγ_grad hvS_cd x
    have hvS_pt : ∀ x ∈ boxSetND e3 L,
        ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2 ≤
          2 * E_β ^ 2 * ((1 + 4 * |β| ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
            ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := fun x hx =>
      faddeevQuasi3D_pt_v_bound hL hcdot him L_tor r S hx
    -- Bound `∑_j ∫_{Q_L} ‖dirDeriv b j r_S‖²` using `faddeevEigG_freq_ratio_le`:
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
              (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x‖ ^ 2 :=
          funext fun x => by rw [dirDeriv_faddeevRemTrunc]
        rw [hfun]
        have hcont : Continuous (fun x => ‖∑ n ∈ S, (Complex.I * (shiftedFreq L_tor n j : ℂ) *
            (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x‖ ^ 2) :=
          (cont_finset_sum S fun n _ =>
            continuous_const.mul (contDiff_shiftedMode b L_tor n).continuous).norm.pow 2
        have hbox_int : IntegrableOn _ (boxSet b L_tor) volume :=
          integrableOn_boxSet_of_continuous b hL_tor hcont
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
    -- Integrate the pointwise inequalities over `boxSetND e3 L`:
    have hK_nn : 0 ≤ K_γ := by dsimp only [K_γ]; positivity
    have hvol_box : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
      have hmv := volume_boxSetND e3 hL
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hmv,
        ENNReal.toReal_ofReal (by positivity)]
    have hw_cont : Continuous (fun x => ‖wS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j wS x‖ ^ 2) :=
      (hwS_cd.continuous.norm.pow 2).add (cont_finset_sum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hwS_cd.continuous_fderiv (by simp))).norm.pow 2)
    have hv_cont : Continuous (fun x => ‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) :=
      (hvS_cd.continuous.norm.pow 2).add (cont_finset_sum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hvS_cd.continuous_fderiv (by simp))).norm.pow 2)
    have hrS_cont : Continuous (fun x => ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) :=
      (contDiff_faddeevRemTrunc b L_tor r S).continuous.norm.pow 2
    have hdrS_cont : ∀ j : Fin 3,
        Continuous (fun x => ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) := fun j =>
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        ((contDiff_faddeevRemTrunc b L_tor r S).continuous_fderiv (by simp))).norm.pow 2
    have hint_le : ∫ x in boxSetND e3 L, (‖wS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j wS x‖ ^ 2) ≤
        K_γ * (2 * E_β ^ 2 * ((1 + 4 * |β| ^ 2) * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2) +
          L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (M₀ * (1 + ‖r‖)) ^ 2)) := by
      have hKv_cont : Continuous
          (fun x => K_γ * (‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2)) :=
        continuous_const.mul hv_cont
      have hterm1_c : Continuous
          (fun x => (1 + 4 * |β| ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2)) :=
        continuous_const.mul (continuous_const.add hrS_cont)
      have hterm2_c : Continuous
          (fun x => ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) :=
        cont_finset_sum _ fun j _ => hdrS_cont j
      have hbig_c : Continuous (fun x => 2 * E_β ^ 2 *
          ((1 + 4 * |β| ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
            ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2)) :=
        continuous_const.mul (hterm1_c.add hterm2_c)
      calc ∫ x in boxSetND e3 L, (‖wS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j wS x‖ ^ 2)
          ≤ ∫ x in boxSetND e3 L, K_γ * (‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) :=
            setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L hw_cont)
              (integrableOn_boxSetND_of_continuousR e3 L hKv_cont) hX fun x _ => hpt_w x
        _ = K_γ * ∫ x in boxSetND e3 L, (‖vS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j vS x‖ ^ 2) :=
            integral_const_mul _ _
        _ ≤ K_γ * ∫ x in boxSetND e3 L, 2 * E_β ^ 2 *
              ((1 + 4 * |β| ^ 2) * (1 + ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
                ∑ j : Fin 3, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L hv_cont)
                (integrableOn_boxSetND_of_continuousR e3 L hbig_c) hX hvS_pt)
              (by dsimp only [K_γ]; positivity)
        _ = K_γ * (2 * E_β ^ 2 *
              ((1 + 4 * |β| ^ 2) * (L ^ 3 +
                  ∫ x in boxSetND e3 L, ‖faddeevRemTrunc b L_tor r S x‖ ^ 2) +
                ∑ j : Fin 3,
                  ∫ x in boxSetND e3 L, ‖dirDeriv b j (faddeevRemTrunc b L_tor r S) x‖ ^ 2)) := by
            rw [integral_const_mul,
              integral_add (integrableOn_boxSetND_of_continuousR e3 L hterm1_c)
                (integrableOn_boxSetND_of_continuousR e3 L hterm2_c),
              integral_const_mul,
              integral_add (integrableOn_boxSetND_of_continuousR e3 L
                (f := fun _ => (1 : ℝ)) continuous_const)
                (integrableOn_boxSetND_of_continuousR e3 L hrS_cont),
              hvol_box,
              integral_finset_sum_loc _ fun j _ =>
                integrableOn_boxSetND_of_continuousR e3 L (hdrS_cont j)]
        _ ≤ K_γ * (2 * E_β ^ 2 * ((1 + 4 * |β| ^ 2) * (L ^ 3 + L_tor ^ 3 * ‖r‖ ^ 2) +
              L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (M₀ * (1 + ‖r‖)) ^ 2)) := by
            have h1 := hrS_L2 S
            have h2 := hdrS_L2
            have hK : 0 ≤ K_γ := by dsimp only [K_γ]; positivity
            have hE : 0 ≤ 2 * E_β ^ 2 := by positivity
            have hB : 0 ≤ 1 + 4 * |β| ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hB) h2) hE) hK
    exact Real.sqrt_le_sqrt hint_le
  -- 4. Residual `L²(Q_L)` norm tends to `0` as `S → atTop`:
  have hres_tendsto : Tendsto (fun S : Finset (Fin 3 → ℤ) =>
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖-laplacian (faddeevQuasi3D ζ b L_tor r S) x +
          liouvillePotentialReal γ x * faddeevQuasi3D ζ b L_tor r S x‖ ^ 2))
      atTop (𝓝 0) := by
    -- Define the finite orthogonal Fourier partial sums `P_S g ∈ L2Torus3`:
    let PS : L2Torus3 → Finset (Fin 3 → ℤ) → L2Torus3 := fun g S =>
      ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) •
        UnitAddTorus.mFourierBasis (d := Fin 3) n
    have hPS_tendsto : ∀ g : L2Torus3, Tendsto (fun S => ‖PS g S - g‖) atTop (𝓝 0) := fun g =>
      tendsto_iff_norm_sub_tendsto_zero.mp ((UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr g)
    -- Show that for EVERY `S`, the residual squared integral is bounded by
    -- `2 E_β² L_tor³ (‖PS f S - f‖² + M₀² ‖PS r S - r‖²)`:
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
        unfold torusSource
        exact MemLp.coeFn_toLp _
      filter_upwards [hadd, hmul, hsrc] with τ h1 h2 h3
      simp only [f, Pi.add_apply] at h1 ⊢
      rw [h1, h2, h3]
    have hq_torus_ae : ∀ᵐ τ ∂torusMeasure3,
        torusToBox b L_tor τ ∈ boxSetND e3 L →
          torusContrastFun 1 (-qInf) b L_tor τ =
            -liouvillePotentialReal γ (torusToBox b L_tor τ) := by
      have hq_ae : ∀ᵐ x ∂((volume : Measure R3).restrict (boxSetND e3 L)),
          ((-qInf : LInfR3 (boxSetND e3 L)) : R3 → ℂ) x = -liouvillePotentialReal γ x := by
        filter_upwards [Lp.coeFn_neg qInf, MemLp.coeFn_toLp (f := fun x =>
          (boxSetND e3 L).indicator (liouvillePotentialReal γ) x) _,
          ae_restrict_mem hX] with x h1 h2 hx
        simp only [Pi.neg_apply] at h1
        rw [h1, h2, Set.indicator_of_mem hx]
      have hq_box_ae : ∀ᵐ x ∂((volume : Measure R3).restrict (boxSet b L_tor)),
          x ∈ boxSetND e3 L →
            ((-qInf : LInfR3 (boxSetND e3 L)) : R3 → ℂ) x = -liouvillePotentialReal γ x := by
        rw [ae_restrict_iff' (measurableSet_boxSet b L_tor)]
        have h1 := (ae_restrict_iff' hX).mp hq_ae
        filter_upwards [h1] with x hx _ hmem
        exact hx hmem
      have hmap_ae : ∀ᵐ x ∂(Measure.map (torusToBox b L_tor) torusMeasure3),
          x ∈ boxSetND e3 L →
            ((-qInf : LInfR3 (boxSetND e3 L)) : R3 → ℂ) x = -liouvillePotentialReal γ x := by
        rw [map_torusToBox_eq b hL_tor]
        exact Measure.ae_smul_measure hq_box_ae _
      have hpull := ae_of_ae_map (measurable_torusToBox b L_tor).aemeasurable hmap_ae
      filter_upwards [hpull] with τ hτ hmem
      unfold torusContrastFun
      rw [Set.indicator_of_mem hmem, hτ hmem]
      simp
    have hbound_S : ∀ S : Finset (Fin 3 → ℤ),
        ∫ x in boxSetND e3 L,
          ‖-laplacian (faddeevQuasi3D ζ b L_tor r S) x +
            liouvillePotentialReal γ x * faddeevQuasi3D ζ b L_tor r S x‖ ^ 2 ≤
        2 * E_β ^ 2 * L_tor ^ 3 * (‖PS f S - f‖ ^ 2 + M₀ ^ 2 * ‖PS r S - r‖ ^ 2) := fun S => by
      set resS : R3 → ℂ := fun x =>
        -laplacian (faddeevQuasi3D ζ b L_tor r S) x +
          liouvillePotentialReal γ x * faddeevQuasi3D ζ b L_tor r S x
      have hres_cont : Continuous resS := by
        have hres_eq' : resS = fun x =>
            cgoPlaneWave ζ x * (∑ n ∈ S, (faddeevEigG ζ b L_tor n *
              (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n) * shiftedMode b L_tor n x) +
            liouvillePotentialReal γ x * faddeevQuasi3D ζ b L_tor r S x :=
          funext fun x => by
            dsimp only [resS]; rw [neg_laplacian_faddeevQuasi3D hcdot b L_tor r S x]
        rw [hres_eq']
        exact ((contDiff_cgoPlaneWave ζ).continuous.mul (cont_finset_sum S fun n _ =>
          continuous_const.mul (contDiff_shiftedMode b L_tor n).continuous)).add
          (hq_cont.mul (contDiff_faddeevQuasi3D ζ b L_tor r S).continuous)
      have hind_eq : ∫ x in boxSetND e3 L, ‖resS x‖ ^ 2 =
          ∫ x in boxSet b L_tor, (boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2) x := by
        rw [setIntegral_indicator hX, Set.inter_eq_right.mpr hsub_box]
      have hmeas_ind : AEStronglyMeasurable
          ((boxSetND e3 L).indicator (fun x => ‖resS x‖ ^ 2))
          ((volume : Measure R3).restrict (boxSet b L_tor)) :=
        (hres_cont.norm.pow 2).aestronglyMeasurable.indicator hX
      have htor_eq := integral_torusToBox b hL_tor hmeas_ind
      -- Pull back to `UnitAddTorus (Fin 3)` and identify `resS (torusToBox τ)`:
      have hPS_ae : ∀ g : L2Torus3,
          (PS g S : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
            fun τ => ∑ n ∈ S, ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g n) *
              UnitAddTorus.mFourier n τ := fun g => by
        have h1 := Lp_coeFn_finset_sum S (fun n =>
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
        rw [ha]
        exact Finset.sum_congr rfl fun n hn => hb n hn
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
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [hrepr_r n, ← mul_assoc, mul_inv_cancel₀ (hlam_ne n), one_mul,
              ← halfPhase_mul_mFourier_eq_shiftedMode b hL_tor n τ]
            ring
          have hrem_val : faddeevRemTrunc b L_tor r S x =
              halfPhase b L_tor x * (PS r S : UnitAddTorus (Fin 3) → ℂ) τ := by
            unfold faddeevRemTrunc
            rw [hPrτ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← halfPhase_mul_mFourier_eq_shiftedMode b hL_tor n τ]; ring
          have hf_val : halfPhase b L_tor x * (f : UnitAddTorus (Fin 3) → ℂ) τ =
              -liouvillePotentialReal γ x * (1 + halfPhase b L_tor x * r τ) := by
            rw [hfτ, hqτ hmem]
            linear_combination (-liouvillePotentialReal γ x) * hhp_mul
          have hres_eq : resS x =
              cgoPlaneWave ζ x * halfPhase b L_tor x *
                ((PS f S - f : L2Torus3) τ +
                  liouvillePotentialReal γ x * (PS r S - r : L2Torus3) τ) := by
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
            (liouvillePotentialReal γ x * (PS r S - r : L2Torus3) τ)
          rw [norm_mul, mul_pow] at hsum_le
          have hq_sq : ‖liouvillePotentialReal γ x‖ ^ 2 ≤ M₀ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hq_bd x hmem) 2
          have hinner : ‖(PS f S - f : L2Torus3) τ +
                liouvillePotentialReal γ x * (PS r S - r : L2Torus3) τ‖ ^ 2 ≤
              2 * (‖(PS f S - f : L2Torus3) τ‖ ^ 2 + M₀ ^ 2 * ‖(PS r S - r : L2Torus3) τ‖ ^ 2) := by
            have hmq := mul_le_mul_of_nonneg_right hq_sq (sq_nonneg ‖(PS r S - r : L2Torus3) τ‖)
            linarith
          calc ‖cgoPlaneWave ζ x‖ ^ 2 * ‖(PS f S - f : L2Torus3) τ +
                  liouvillePotentialReal γ x * (PS r S - r : L2Torus3) τ‖ ^ 2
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
            congr 1
            rw [← smul_eq_mul, ← htor_eq]
        _ ≤ L_tor ^ 3 * (2 * E_β ^ 2 * (‖PS f S - f‖ ^ 2 + M₀ ^ 2 * ‖PS r S - r‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htor_le (by positivity)
        _ = _ := by ring
    -- Squeeze `√(∫ ‖resS‖²)` between `0` and `√(2 E_β² L_tor³ (‖PS f S - f‖² + ...)) → 0`:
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
      rw [Real.sqrt_zero] at h4
      exact h4
    exact squeeze_zero (fun S => Real.sqrt_nonneg _)
      (fun S => Real.sqrt_le_sqrt (hbound_S S)) hrhs_tendsto
  exact ⟨hr_bd, hrS_L2, hwS_H1, hres_tendsto⟩

/-- **Weak `H¹(Q_L)` DtN Norm → Explicit Fourier Ball Bound for `q₁ - q₂` (Zero Black Boxes!):**
given ANY two `C²` conductivities `γ₁, γ₂` agreeing on `∂Q_L` with `c_min ≤ γᵢ ≤ C_max`,
`‖∇γᵢ‖ ≤ M₁`, `‖qᵢ‖ ≤ M₀` on `Q_L`, and weak `H¹(Q_L)` DtN bound `≤ δ`: for EVERY frequency
`ξ ∈ ℝ³` and EVERY `s > 2 L M₀ / π` (where `β = √(s² + ‖ξ‖² / 4)`),
passing the smooth Fourier-truncated Faddeev quasimodes `v_{1,S}, v_{2,S}` through
`weakIso_complex_alessandrini_quasimode_3D` and letting `S → atTop` yields
`‖boxFourier3D L (q₁ - q₂) (-ξ)‖ ≤ 4 δ W(β, s)² + 56 L⁴ M₀² / (π s)`! -/
theorem weakH1_dtn_to_fourier_bound_3D {L c_min C_max M₁ M₀ δ s : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀) (hδ : 0 ≤ δ) (hs : 0 < s)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x : R3, ‖fderiv ℝ γ₁ x‖ ≤ M₁)
    (hγ₂_grad : ∀ x : R3, ‖fderiv ℝ γ₂ x‖ ≤ M₁)
    (hq₁_bd : ∀ x ∈ boxSetND e3 L, ‖liouvillePotentialReal γ₁ x‖ ≤ M₀)
    (hq₂_bd : ∀ x ∈ boxSetND e3 L, ‖liouvillePotentialReal γ₂ x‖ ≤ M₀)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      γ₁ (boxPoint e3 j (L / 2) y) = γ₂ (boxPoint e3 j (L / 2) y) ∧
      γ₁ (boxPoint e3 j (-L / 2) y) = γ₂ (boxPoint e3 j (-L / 2) y) ∧
      dirDerivR e3 j γ₁ (boxPoint e3 j (L / 2) y) = dirDerivR e3 j γ₂ (boxPoint e3 j (L / 2) y) ∧
      dirDerivR e3 j γ₁ (boxPoint e3 j (-L / 2) y) = dirDerivR e3 j γ₂ (boxPoint e3 j (-L / 2) y))
    (hdtn : HasWeakH1DtNBound hL hc_min hγ₁.continuous hγ₂.continuous hγ₁_bd hγ₂_bd δ)
    (hs_big : 2 * L * M₀ / Real.pi < s) (ξ : R3) :
    let β := cgoBeta ξ s
    let E_β := Real.exp (Real.sqrt 3 * (L / 2) * β)
    let K_γ := 3 / c_min + 3 * M₁ ^ 2 / (2 * c_min ^ 3)
    let W_max := Real.sqrt (K_γ * (2 * E_β ^ 2 *
      ((1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
        (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M₀ * 2) ^ 2)))
    ‖boxFourier3D L (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) (-ξ)‖ ≤
      4 * δ * W_max ^ 2 + 56 * L ^ 4 * M₀ ^ 2 / (Real.pi * s) := by
  intro β E_β K_γ W_max
  have hβ_pos : 0 < β := cgoBeta_pos ξ hs
  have hsβ : s ≤ β := cgoBeta_ge_self ξ hs.le
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hs_half : L * M₀ / Real.pi < s := by
    have h2 : 2 * L * M₀ / Real.pi = 2 * (L * M₀ / Real.pi) := by ring
    have hnn : 0 ≤ L * M₀ / Real.pi := by positivity
    linarith
  -- Construct both Faddeev quasimode families:
  -- `ζ₁ = cgoVec1Neg ξ 0 s` (with `Im ζ₁ = -β b₂`) for `γ₁`,
  -- `ζ₂ = cgoVec2 ξ 0 s` (with `Im ζ₂ = +β b₂`) for `γ₂`:
  have hcdot1 : cdot (cgoVec1Neg ξ 0 s) (cgoVec1Neg ξ 0 s) = 0 := by
    unfold cgoVec1Neg
    rw [cdot_negVec_self, cdot_cgoVec1_self]; simp
  have hcdot2 : cdot (cgoVec2 ξ 0 s) (cgoVec2 ξ 0 s) = 0 := by
    rw [cdot_cgoVec2_self]; simp
  have him1 : (cgoVec1Neg ξ 0 s).im = (-β) • cgoFrame ξ 2 := by
    simp [cgoVec1Neg, negVec, cgoVec1, β, neg_smul]
  have him2 : (cgoVec2 ξ 0 s).im = β • cgoFrame ξ 2 := rfl
  have hQ1 := faddeevQuasi3D_uniform_H1_and_residual hL hc_min hM₁ hM₀ hγ₁ hγ₁_bd hγ₁_grad hq₁_bd
    hcdot1 hs him1 (by rw [abs_neg, abs_of_pos hβ_pos]; exact hsβ) hs_half
  have hQ2 := faddeevQuasi3D_uniform_H1_and_residual hL hc_min hM₁ hM₀ hγ₂ hγ₂_bd hγ₂_grad hq₂_bd
    hcdot2 hs him2 (by rw [abs_of_pos hβ_pos]; exact hsβ) hs_half
  set L_tor : ℝ := 2 * L
  have hL_tor : 0 < L_tor := by positivity
  set hadm1 : FaddeevAdmissible (cgoVec1Neg ξ 0 s) (cgoFrame ξ) s :=
    ⟨hs, -β, him1, by rw [abs_neg, abs_of_pos hβ_pos]; exact hsβ⟩
  set hadm2 : FaddeevAdmissible (cgoVec2 ξ 0 s) (cgoFrame ξ) s :=
    ⟨hs, β, him2, by rw [abs_of_pos hβ_pos]; exact hsβ⟩
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hγ₁_bd x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hγ₂_bd x).1
  set qInf1 : LInfR3 (boxSetND e3 L) :=
    MemLp.toLp (fun x => (boxSetND e3 L).indicator (liouvillePotentialReal γ₁) x)
      (MemLp.of_bound
        ((continuous_liouvillePotentialReal hγ₁ hγ₁_pos).aestronglyMeasurable.indicator hX)
        M₀ (Eventually.of_forall fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · simp only [Set.indicator_of_mem hx]; exact hq₁_bd x hx
          · simp only [Set.indicator_of_notMem hx, norm_zero]; exact hM₀))
  set qInf2 : LInfR3 (boxSetND e3 L) :=
    MemLp.toLp (fun x => (boxSetND e3 L).indicator (liouvillePotentialReal γ₂) x)
      (MemLp.of_bound
        ((continuous_liouvillePotentialReal hγ₂ hγ₂_pos).aestronglyMeasurable.indicator hX)
        M₀ (Eventually.of_forall fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · simp only [Set.indicator_of_mem hx]; exact hq₂_bd x hx
          · simp only [Set.indicator_of_notMem hx, norm_zero]; exact hM₀))
  set r₁ : L2Torus3 := cgoRemainderG (cgoVec1Neg ξ 0 s) (cgoFrame ξ) 1 hX (-qInf1) hadm1 hL_tor
  set r₂ : L2Torus3 := cgoRemainderG (cgoVec2 ξ 0 s) (cgoFrame ξ) 1 hX (-qInf2) hadm2 hL_tor
  -- From `s > 2 L M₀ / π = L_tor M₀ / π`, `2 π s - L_tor M₀ > π s`, so `‖rᵢ‖ ≤ 2 L M₀ / (π s) ≤ 1`:
  have hden_ge : Real.pi * s ≤ 2 * Real.pi * s - L_tor * M₀ := by
    have h1 := (div_lt_iff₀ Real.pi_pos).mp hs_big
    dsimp only [L_tor]; linarith
  have hr_small : ∀ (u : L2Torus3), ‖u‖ ≤ L_tor * M₀ / (2 * Real.pi * s - L_tor * M₀) →
      ‖u‖ ≤ 2 * L * M₀ / (Real.pi * s) ∧ ‖u‖ ≤ 1 := fun u hu => by
    have h1 : ‖u‖ ≤ 2 * L * M₀ / (Real.pi * s) :=
      hu.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
    have h2 : 2 * L * M₀ / (Real.pi * s) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h3 := (div_lt_iff₀ Real.pi_pos).mp hs_big
      linarith
    exact ⟨h1, h1.trans h2⟩
  obtain ⟨hr1_le, hr1_1⟩ := hr_small r₁ hQ1.1
  obtain ⟨hr2_le, hr2_1⟩ := hr_small r₂ hQ2.1
  -- Show both uniform `W_bd` values are `≤ W_max`:
  have hW1_le : ∀ S : Finset (Fin 3 → ℤ),
      let vS := faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S
      let wS : R3 → ℂ := fun x => ((Real.sqrt (γ₁ x))⁻¹ : ℂ) * vS x
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖wS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j wS x‖ ^ 2) ≤ W_max := fun S => by
    have h := hQ1.2.2.1 S
    refine h.trans (Real.sqrt_le_sqrt ?_)
    have habs : |-β| = β := by rw [abs_neg, abs_of_pos hβ_pos]
    simp only [habs]
    have hK_nn : 0 ≤ K_γ := by dsimp only [K_γ]; positivity
    have h1 : ‖r₁‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr1_1 2
    have h2 : (M₀ * (1 + ‖r₁‖)) ^ 2 ≤ (M₀ * 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    gcongr
  have hW2_le : ∀ S : Finset (Fin 3 → ℤ),
      let vS := faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S
      let wS : R3 → ℂ := fun x => ((Real.sqrt (γ₂ x))⁻¹ : ℂ) * vS x
      Real.sqrt (∫ x in boxSetND e3 L,
        ‖wS x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j wS x‖ ^ 2) ≤ W_max := fun S => by
    have h := hQ2.2.2.1 S
    refine h.trans (Real.sqrt_le_sqrt ?_)
    have habs : |β| = β := abs_of_pos hβ_pos
    simp only [habs]
    have hK_nn : 0 ≤ K_γ := by dsimp only [K_γ]; positivity
    have h1 : ‖r₂‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr2_1 2
    have h2 : (M₀ * (1 + ‖r₂‖)) ^ 2 ≤ (M₀ * 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    gcongr
  -- For EVERY `S`, compare `boxFourier3D L (q₁ - q₂) (-ξ)` to `∫_{Q_L} (q₁ - q₂) v_{1,S} v_{2,S}`:
  set C_res : ℝ := 2 * Real.sqrt C_max * (1 + 2 * C_max * L / (Real.sqrt 6 * c_min))
  have hC_max_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hγ₁_bd 0).1.trans (hγ₁_bd 0).2)
  have hC_res_nn : 0 ≤ C_res := by dsimp only [C_res]; positivity
  have hW_max_nn : 0 ≤ W_max := Real.sqrt_nonneg _
  have hstep_S : ∀ S : Finset (Fin 3 → ℤ),
      let v₁ := faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S
      let v₂ := faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S
      let R₁ := Real.sqrt (∫ x in boxSetND e3 L,
        ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2)
      let R₂ := Real.sqrt (∫ x in boxSetND e3 L,
        ‖-laplacian v₂ x + liouvillePotentialReal γ₂ x * v₂ x‖ ^ 2)
      ‖boxFourier3D L (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) (-ξ)‖ ≤
        4 * δ * W_max ^ 2 + 56 * L ^ 4 * M₀ ^ 2 / (Real.pi * s) +
          C_res * W_max * (R₁ + R₂) := by
    intro S v₁ v₂ R₁ R₂
    have hv1_cd : ContDiff ℝ 2 v₁ :=
      (contDiff_faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S).of_le (by simp)
    have hv2_cd : ContDiff ℝ 2 v₂ :=
      (contDiff_faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S).of_le (by simp)
    have hal := weakIso_complex_alessandrini_quasimode_3D hL hc_min hδ hγ₁ hγ₂ hγ₁_bd hγ₂_bd
      hbdry hdtn hv1_cd hv2_cd
    have hW1S := hW1_le S
    have hW2S := hW2_le S
    have hal_le : ‖∫ x in boxSetND e3 L,
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x‖ ≤
        4 * δ * W_max ^ 2 + C_res * W_max * (R₁ + R₂) := by
      set W₁ := Real.sqrt (∫ x in boxSetND e3 L,
        ‖((Real.sqrt (γ₁ x))⁻¹ : ℂ) * v₁ x‖ ^ 2 +
          ∑ j : Fin 3, ‖dirDeriv e3 j (fun y => ((Real.sqrt (γ₁ y))⁻¹ : ℂ) * v₁ y) x‖ ^ 2)
      set W₂ := Real.sqrt (∫ x in boxSetND e3 L,
        ‖((Real.sqrt (γ₂ x))⁻¹ : ℂ) * v₂ x‖ ^ 2 +
          ∑ j : Fin 3, ‖dirDeriv e3 j (fun y => ((Real.sqrt (γ₂ y))⁻¹ : ℂ) * v₂ y) x‖ ^ 2)
      have hW1_nn : 0 ≤ W₁ := Real.sqrt_nonneg _
      have hW2_nn : 0 ≤ W₂ := Real.sqrt_nonneg _
      have hR1_nn : 0 ≤ R₁ := Real.sqrt_nonneg _
      have hR2_nn : 0 ≤ R₂ := Real.sqrt_nonneg _
      have h1 : W₁ * W₂ ≤ W_max ^ 2 := by
        rw [sq]; exact mul_le_mul hW1S hW2S hW2_nn hW_max_nn
      have h2 : R₁ * W₂ + R₂ * W₁ ≤ W_max * (R₁ + R₂) := by
        have ha := mul_le_mul_of_nonneg_left hW2S hR1_nn
        have hb := mul_le_mul_of_nonneg_left hW1S hR2_nn
        linarith
      calc ‖∫ x in boxSetND e3 L,
              (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x‖
          ≤ 4 * δ * W₁ * W₂ + C_res * (R₁ * W₂ + R₂ * W₁) := hal
        _ = 4 * δ * (W₁ * W₂) + C_res * (R₁ * W₂ + R₂ * W₁) := by ring
        _ ≤ 4 * δ * W_max ^ 2 + C_res * (W_max * (R₁ + R₂)) := by gcongr
        _ = 4 * δ * W_max ^ 2 + C_res * W_max * (R₁ + R₂) := by ring
    -- Split `v₁ x * v₂ x = e^{-i⟪ξ, x⟫} * (1 + r₁S x + r₂S x + r₁S x * r₂S x)`:
    set r1S := faddeevRemTrunc (cgoFrame ξ) L_tor r₁ S
    set r2S := faddeevRemTrunc (cgoFrame ξ) L_tor r₂ S
    have hqdiff_c :
        Continuous (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) :=
      (continuous_liouvillePotentialReal hγ₁ hγ₁_pos).sub
        (continuous_liouvillePotentialReal hγ₂ hγ₂_pos)
    have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have hr1S_c : Continuous r1S := (contDiff_faddeevRemTrunc _ _ _ _).continuous
    have hr2S_c : Continuous r2S := (contDiff_faddeevRemTrunc _ _ _ _).continuous
    have hsplit : ∫ x in boxSetND e3 L,
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x =
        boxFourier3D L (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) (-ξ) +
        ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          (r1S x + r2S x + r1S x * r2S x) := by
      unfold boxFourier3D
      have hI1 : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_of_continuous e3 L (hexp_c.mul hqdiff_c)
      have hI2 : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          (r1S x + r2S x + r1S x * r2S x)) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_of_continuous e3 L
          ((hexp_c.mul hqdiff_c).mul ((hr1S_c.add hr2S_c).add (hr1S_c.mul hr2S_c)))
      rw [← integral_add hI1 hI2]
      refine setIntegral_congr_fun hX fun x _ => ?_
      have hpw : cgoPlaneWave (cgoVec1Neg ξ 0 s) x * cgoPlaneWave (cgoVec2 ξ 0 s) x =
          Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) := by
        rw [cgoPlaneWave_cgoVec1Neg_mul_cgoVec2]
        congr 1; rw [inner_neg_left, Complex.ofReal_neg]; ring
      dsimp only [v₁, v₂, faddeevQuasi3D, r1S, r2S]
      linear_combination ((liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
        (1 + faddeevRemTrunc (cgoFrame ξ) L_tor r₁ S x) *
        (1 + faddeevRemTrunc (cgoFrame ξ) L_tor r₂ S x)) * hpw
    -- Bound the remainder integral `≤ 48 L⁴ M₀² / (π s)`:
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
      have hsq8 : Real.sqrt 8 ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [pow_pos hL 3]
    have hrem_int : ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          (r1S x + r2S x + r1S x * r2S x)‖ ≤ 56 * L ^ 4 * M₀ ^ 2 / (Real.pi * s) := by
      have hpt : ∀ x ∈ boxSetND e3 L,
          ‖Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
            (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
            (r1S x + r2S x + r1S x * r2S x)‖ ≤
          2 * M₀ * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) := fun x hx => by
        rw [norm_mul, norm_mul]
        have he1 : ‖Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        have hqd : ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ≤ 2 * M₀ := by
          have := norm_sub_le (liouvillePotentialReal γ₁ x) (liouvillePotentialReal γ₂ x)
          linarith [hq₁_bd x hx, hq₂_bd x hx]
        have htr : ‖r1S x + r2S x + r1S x * r2S x‖ ≤ ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖ := by
          have h1 := norm_add_le (r1S x + r2S x) (r1S x * r2S x)
          have h2 := norm_add_le (r1S x) (r2S x)
          rw [norm_mul] at h1
          linarith
        rw [he1, one_mul]
        exact mul_le_mul hqd htr (norm_nonneg _) (by positivity)
      calc ‖∫ x in boxSetND e3 L, _‖
          ≤ ∫ x in boxSetND e3 L, ‖Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
              (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
              (r1S x + r2S x + r1S x * r2S x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in boxSetND e3 L, 2 * M₀ * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) :=
            setIntegral_mono_on
              (integrableOn_boxSetND_of_continuousR e3 L
                ((hexp_c.mul hqdiff_c).mul ((hr1S_c.add hr2S_c).add (hr1S_c.mul hr2S_c))).norm)
              (integrableOn_boxSetND_of_continuousR e3 L
                (continuous_const.mul ((hr1S_c.norm.add hr2S_c.norm).add
                  (hr1S_c.norm.mul hr2S_c.norm)))) hX hpt
        _ = 2 * M₀ * ((∫ x in boxSetND e3 L, ‖r1S x‖) + (∫ x in boxSetND e3 L, ‖r2S x‖) +
              (∫ x in boxSetND e3 L, ‖r1S x‖ * ‖r2S x‖)) := by
            have hI12 : IntegrableOn (fun x => ‖r1S x‖ + ‖r2S x‖) (boxSetND e3 L) volume :=
              integrableOn_boxSetND_of_continuousR e3 L (hr1S_c.norm.add hr2S_c.norm)
            have hI3 : IntegrableOn (fun x => ‖r1S x‖ * ‖r2S x‖) (boxSetND e3 L) volume :=
              integrableOn_boxSetND_of_continuousR e3 L (hr1S_c.norm.mul hr2S_c.norm)
            rw [integral_const_mul, integral_add hI12 hI3,
              integral_add (integrableOn_boxSetND_of_continuousR e3 L hr1S_c.norm)
                (integrableOn_boxSetND_of_continuousR e3 L hr2S_c.norm)]
        _ ≤ 2 * M₀ * (3 * L ^ 3 * ‖r₁‖ + 3 * L ^ 3 * ‖r₂‖ + L_tor ^ 3 * (‖r₁‖ * ‖r₂‖)) := by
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
        _ ≤ 2 * M₀ * (3 * L ^ 3 * (2 * L * M₀ / (Real.pi * s)) +
              3 * L ^ 3 * (2 * L * M₀ / (Real.pi * s)) +
              8 * L ^ 3 * (2 * L * M₀ / (Real.pi * s) * 1)) := by
            have hLtor3 : L_tor ^ 3 = 8 * L ^ 3 := by dsimp only [L_tor]; ring
            have hprod : ‖r₁‖ * ‖r₂‖ ≤ 2 * L * M₀ / (Real.pi * s) * 1 :=
              mul_le_mul hr1_le hr2_1 (norm_nonneg _) (by positivity)
            rw [hLtor3]
            exact mul_le_mul_of_nonneg_left
              (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_left hr1_le (by positivity))
                  (mul_le_mul_of_nonneg_left hr2_le (by positivity)))
                (mul_le_mul_of_nonneg_left hprod (by positivity))) (by positivity)
        _ = 56 * L ^ 4 * M₀ ^ 2 / (Real.pi * s) := by ring
      -- `2 * (3*2 + 3*2 + 8*2) = 56` closes the calc directly.
    -- Triangle inequality from `hsplit`:
    have hbf : boxFourier3D L (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)
        (-ξ) =
        (∫ x in boxSetND e3 L,
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x) -
        ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          (r1S x + r2S x + r1S x * r2S x) := by
      linear_combination -hsplit
    rw [hbf]
    have ht := norm_sub_le
      (∫ x in boxSetND e3 L,
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x)
      (∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
        (r1S x + r2S x + r1S x * r2S x))
    linarith
  -- Pass to the limit `S → atTop`:
  have hlim : Tendsto (fun S : Finset (Fin 3 → ℤ) =>
      4 * δ * W_max ^ 2 + 56 * L ^ 4 * M₀ ^ 2 / (Real.pi * s) +
        C_res * W_max * (
          Real.sqrt (∫ x in boxSetND e3 L,
            ‖-laplacian (faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S) x +
              liouvillePotentialReal γ₁ x *
                faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S x‖ ^ 2) +
          Real.sqrt (∫ x in boxSetND e3 L,
            ‖-laplacian (faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S) x +
              liouvillePotentialReal γ₂ x *
                faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S x‖ ^ 2)))
      atTop (𝓝 (4 * δ * W_max ^ 2 + 56 * L ^ 4 * M₀ ^ 2 / (Real.pi * s))) := by
    have h0 : Tendsto (fun S : Finset (Fin 3 → ℤ) =>
        C_res * W_max * (
          Real.sqrt (∫ x in boxSetND e3 L,
            ‖-laplacian (faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S) x +
              liouvillePotentialReal γ₁ x *
                faddeevQuasi3D (cgoVec1Neg ξ 0 s) (cgoFrame ξ) L_tor r₁ S x‖ ^ 2) +
          Real.sqrt (∫ x in boxSetND e3 L,
            ‖-laplacian (faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S) x +
              liouvillePotentialReal γ₂ x *
                faddeevQuasi3D (cgoVec2 ξ 0 s) (cgoFrame ξ) L_tor r₂ S x‖ ^ 2)))
        atTop (𝓝 0) := by
      simpa using (hQ1.2.2.2.add hQ2.2.2.2).const_mul (C_res * W_max)
    simpa using tendsto_const_nhds.add h0
  exact ge_of_tendsto hlim (Eventually.of_forall hstep_S)

end FaddeevQuasimodeBridge

/-! ## Section 3: `H⁻¹`–`H¹` Liouville–Plancherel Stability & `C²` / Rough `C^{1,1}` Theorems -/

section LiouvillePlancherelRoughStability

/-- Helper: `L²` Cauchy–Schwarz on `ℝ³` for two nonnegative functions in `L²(volume)`. -/
private lemma integral_mul_le_sqrt_mul_sqrt_R3 {f g : R3 → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x : R3, f x * g x ≤
      Real.sqrt (∫ x : R3, f x ^ 2) * Real.sqrt (∫ x : R3, g x ^ 2) := by
  have h1 : Integrable (fun x => f x * g x) volume := hf.integrable_mul hg
  have hf2 : Integrable (fun x => f x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  have hg2 : Integrable (fun x => g x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  have hcs : ∀ t : ℝ, 0 ≤ ∫ x : R3, (t * f x - g x) ^ 2 := fun t =>
    integral_nonneg fun _ => sq_nonneg _
  have hexp : ∀ t : ℝ,
      ∫ x : R3, (t * f x - g x) ^ 2 =
        t ^ 2 * (∫ x : R3, f x ^ 2) - 2 * t * (∫ x : R3, f x * g x) + (∫ x : R3, g x ^ 2) :=
    fun t => by
      have hfun : (fun x : R3 => (t * f x - g x) ^ 2) =
          fun x => (t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x)) + g x ^ 2 :=
        funext fun x => by ring
      have hsub_i : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) volume :=
        (hf2.const_mul (t ^ 2)).sub (h1.const_mul (2 * t))
      rw [hfun, integral_add hsub_i hg2,
        integral_sub (hf2.const_mul (t ^ 2)) (h1.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
  set A := ∫ x : R3, f x ^ 2
  set B := ∫ x : R3, f x * g x
  set C := ∫ x : R3, g x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x)
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hBsq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hquad : ∀ t : ℝ, 0 ≤ -2 * t * B + C := fun t => by
        have h := hcs t; rw [hexp t, hA0, mul_zero, zero_sub] at h; linarith
      have hB0 : B = 0 := by
        by_contra hne
        have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hne)
        have h := hquad ((C + 1) / (2 * B))
        have heq : -2 * ((C + 1) / (2 * B)) * B + C = -1 := by field_simp [hBp.ne']; ring
        linarith
      rw [hB0, hA0]; norm_num
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h := hcs (B / A)
      rw [hexp (B / A)] at h
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hAp.ne']; ring
      rw [hsimp, div_nonneg_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt hBsq

/-- Helper: `volume (Metric.closedBall (0 : R3) r) ≤ ENNReal.ofReal ((2 * r) ^ 3)` for `r > 0`,
via the elementary inclusion `closedBall 0 r ⊆ boxSetND e3 (2 * r + ε)` as `ε → 0⁺`. -/
private lemma volume_closedBall_R3_le {r : ℝ} (hr : 0 < r) :
    (volume (Metric.closedBall (0 : R3) r)).toReal ≤ (2 * r) ^ 3 := by
  have hle_eps : ∀ ε > 0, (volume (Metric.closedBall (0 : R3) r)).toReal ≤ (2 * r + ε) ^ 3 := by
    intro ε hε
    have hsub : Metric.closedBall (0 : R3) r ⊆ boxSetND e3 (2 * r + ε) := by
      intro x hx j
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have habs : |⟪e3 j, x⟫| ≤ r := by
        calc |⟪e3 j, x⟫| ≤ ‖e3 j‖ * ‖x‖ := abs_real_inner_le_norm (e3 j) x
          _ = ‖x‖ := by rw [e3.orthonormal.1 j, one_mul]
          _ ≤ r := hx
      obtain ⟨h1, h2⟩ := abs_le.mp habs
      exact ⟨by linarith, by linarith⟩
    have hvol := measure_mono (μ := (volume : Measure R3)) hsub
    rw [volume_boxSetND e3 (by linarith : 0 < 2 * r + ε)] at hvol
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans
      (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
  have hlim : Tendsto (fun n : ℕ => (2 * r + 1 / ((n : ℝ) + 1)) ^ 3) atTop (𝓝 ((2 * r) ^ 3)) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.add h1).pow 3
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hle_eps _ (by positivity))

/-- Helper: `closure (boxSetND e3 L) \ boxSetND e3 L` has Lebesgue measure zero. -/
private lemma volume_closure_diff_boxSetND_eq_zero {L : ℝ} (hL : 0 < L) :
    volume (closure (boxSetND e3 L) \ boxSetND e3 L) = 0 := by
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hcl : IsClosed {x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} := by
    have heq : {x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} =
        ⋂ k : Fin 3, (fun x : R3 => ⟪e3 k, x⟫) ⁻¹' Set.Icc (-L / 2) (L / 2) := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun k => isClosed_Icc.preimage (continuous_const.inner continuous_id)
  have hclo_sub : closure (boxSetND e3 L) ⊆
      {x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} :=
    closure_minimal (fun x hx k => Set.Ioc_subset_Icc_self (hx k)) hcl
  have hvol_icc : volume {x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} =
      ENNReal.ofReal (L ^ 3) := by
    have heq : {x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} =
        (e3.repr.symm ∘ WithLp.toLp 2) ''
          Set.univ.pi (fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2)) := by
      ext x; constructor
      · intro hx
        refine ⟨fun k => ⟪e3 k, x⟫, fun k _ => hx k, ?_⟩
        apply e3.repr.injective
        ext k; simp [e3.repr_apply_apply]
      · rintro ⟨t, ht, rfl⟩ k
        have hc : ⟪e3 k, e3.repr.symm (WithLp.toLp 2 t)⟫ = t k := by
          rw [← e3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
        dsimp only [Function.comp_apply]
        rw [hc]; exact ht k (Set.mem_univ k)
    rw [heq]
    have hmp : MeasurePreserving (e3.repr.symm ∘ WithLp.toLp 2)
        (volume : Measure (Fin 3 → ℝ)) (volume : Measure R3) :=
      e3.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin 3))
    have hinj : Function.Injective (e3.repr.symm ∘ WithLp.toLp 2) :=
      e3.repr.symm.injective.comp (WithLp.equiv 2 (Fin 3 → ℝ)).symm.injective
    rw [← hmp.measure_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ) |>.trans
      e3.repr.symm.toMeasurableEquiv).measurableEmbedding, Set.preimage_image_eq _ hinj,
      volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show L / 2 - -L / 2 = L by ring, ENNReal.ofReal_pow hL.le]
  have hle : volume (closure (boxSetND e3 L) \ boxSetND e3 L) ≤
      volume
        ({x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} \ boxSetND e3 L) :=
    measure_mono (Set.sdiff_subset_sdiff_left hclo_sub)
  have hsub_o :
      boxSetND e3 L ⊆ {x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} :=
    fun x hx k => Set.Ioc_subset_Icc_self (hx k)
  have hdiff : volume ({x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} \
      boxSetND e3 L) = 0 := by
    rw [measure_sdiff hsub_o hX.nullMeasurableSet
      (by rw [volume_boxSetND e3 hL]; exact ENNReal.ofReal_ne_top),
      hvol_icc, volume_boxSetND e3 hL, tsub_self]
  exact le_antisymm (hle.trans hdiff.le) bot_le

/-- Helper: pointwise bound `(γ₁ x - γ₂ x)² ≤ (2 C_max)² (√γ₁/√γ₂ - 1)²`. -/
private lemma cond_sub_sq_le_ratio_sq {c_min C_max a b : ℝ}
    (hc : 0 < c_min) (ha : c_min ≤ a ∧ a ≤ C_max) (hb : c_min ≤ b ∧ b ≤ C_max) :
    (a - b) ^ 2 ≤ (2 * C_max) ^ 2 * (Real.sqrt a / Real.sqrt b - 1) ^ 2 := by
  have hap : 0 < a := lt_of_lt_of_le hc ha.1
  have hbp : 0 < b := lt_of_lt_of_le hc hb.1
  have hCp : 0 < C_max := lt_of_lt_of_le hc (ha.1.trans ha.2)
  have hfac : a - b = (Real.sqrt a / Real.sqrt b - 1) *
      (Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    have hne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
    have h1 := Real.sq_sqrt hap.le
    have h2 := Real.sq_sqrt hbp.le
    field_simp [hne]
    nlinarith [h1, h2]
  have hbd : Real.sqrt b * (Real.sqrt a + Real.sqrt b) ≤ 2 * C_max := by
    have hs1 : Real.sqrt a ≤ Real.sqrt C_max := Real.sqrt_le_sqrt ha.2
    have hs2 : Real.sqrt b ≤ Real.sqrt C_max := Real.sqrt_le_sqrt hb.2
    have hsq := Real.sq_sqrt hCp.le
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg C_max]
  have hsq_bd : (Real.sqrt b * (Real.sqrt a + Real.sqrt b)) ^ 2 ≤ (2 * C_max) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbd 2
  rw [hfac, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hsq_bd (sq_nonneg _)

/-- Helper: pointwise bound `‖∂_j wC x‖² ≤ 2 C_max² (∂_j hR)² + 2 (M₁ C_max / c_min)² hR²`
for `wC x = (√γ₁(x) / √γ₂(x) - 1) √γ₁(x) √γ₂(x)`. -/
private lemma wC_dirDeriv_pt_bound_3D {c_min C_max M₁ : ℝ}
    (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x : R3, ‖fderiv ℝ γ₁ x‖ ≤ M₁)
    (hγ₂_grad : ∀ x : R3, ‖fderiv ℝ γ₂ x‖ ≤ M₁)
    (j : Fin 3) (x : R3) :
    let hR_fn : R3 → ℝ := fun y => Real.sqrt (γ₁ y) / Real.sqrt (γ₂ y) - 1
    let wC : R3 → ℂ := fun y => ((hR_fn y * Real.sqrt (γ₁ y) * Real.sqrt (γ₂ y) : ℝ) : ℂ)
    ‖dirDeriv e3 j wC x‖ ^ 2 ≤
      2 * C_max ^ 2 * (fderiv ℝ hR_fn x (e3 j)) ^ 2 +
        2 * (M₁ * C_max / c_min) ^ 2 * (hR_fn x) ^ 2 := by
  intro hR_fn wC
  have hγ₁_pos : ∀ y, 0 < γ₁ y := fun y => lt_of_lt_of_le hc_min (hγ₁_bd y).1
  have hγ₂_pos : ∀ y, 0 < γ₂ y := fun y => lt_of_lt_of_le hc_min (hγ₂_bd y).1
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hγ₁_bd 0).1.trans (hγ₁_bd 0).2)
  have hs₁R : ContDiff ℝ 2 (fun y => Real.sqrt (γ₁ y)) := hγ₁.sqrt fun y => (hγ₁_pos y).ne'
  have hs₂R : ContDiff ℝ 2 (fun y => Real.sqrt (γ₂ y)) := hγ₂.sqrt fun y => (hγ₂_pos y).ne'
  have hhR_cd : ContDiff ℝ 2 hR_fn :=
    (hs₁R.div hs₂R fun y => (Real.sqrt_pos.mpr (hγ₂_pos y)).ne').sub contDiff_const
  have hwC_cd : ContDiff ℝ 2 wC :=
    Complex.ofRealCLM.contDiff.comp ((hhR_cd.mul hs₁R).mul hs₂R)
  have hl : HasDerivAt (fun t : ℝ => x + t • e3 j) (e3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add x
  have hd_g1 : HasDerivAt (fun t : ℝ => γ₁ (x + t • e3 j)) (fderiv ℝ γ₁ x (e3 j)) 0 := by
    have hc : HasFDerivAt γ₁ (fderiv ℝ γ₁ x) (x + (0 : ℝ) • e3 j) := by
      rw [zero_smul, add_zero]; exact (hγ₁.differentiable (by norm_num) x).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hl
  have hd_g2 : HasDerivAt (fun t : ℝ => γ₂ (x + t • e3 j)) (fderiv ℝ γ₂ x (e3 j)) 0 := by
    have hc : HasFDerivAt γ₂ (fderiv ℝ γ₂ x) (x + (0 : ℝ) • e3 j) := by
      rw [zero_smul, add_zero]; exact (hγ₂.differentiable (by norm_num) x).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hl
  have hd_s1 : HasDerivAt (fun t : ℝ => Real.sqrt (γ₁ (x + t • e3 j)))
      (fderiv ℝ γ₁ x (e3 j) / (2 * Real.sqrt (γ₁ x))) 0 := by
    have hne : γ₁ (x + (0 : ℝ) • e3 j) ≠ 0 := by rw [zero_smul, add_zero]; exact (hγ₁_pos x).ne'
    simpa [zero_smul, add_zero] using hd_g1.sqrt hne
  have hd_s2 : HasDerivAt (fun t : ℝ => Real.sqrt (γ₂ (x + t • e3 j)))
      (fderiv ℝ γ₂ x (e3 j) / (2 * Real.sqrt (γ₂ x))) 0 := by
    have hne : γ₂ (x + (0 : ℝ) • e3 j) ≠ 0 := by rw [zero_smul, add_zero]; exact (hγ₂_pos x).ne'
    simpa [zero_smul, add_zero] using hd_g2.sqrt hne
  have hd_hR : HasDerivAt (fun t : ℝ => hR_fn (x + t • e3 j)) (fderiv ℝ hR_fn x (e3 j)) 0 := by
    have hc : HasFDerivAt hR_fn (fderiv ℝ hR_fn x) (x + (0 : ℝ) • e3 j) := by
      rw [zero_smul, add_zero]; exact (hhR_cd.differentiable (by norm_num) x).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hl
  set A := fderiv ℝ hR_fn x (e3 j) * (Real.sqrt (γ₁ x) * Real.sqrt (γ₂ x))
  set B := hR_fn x * ((fderiv ℝ γ₁ x (e3 j) / (2 * Real.sqrt (γ₁ x))) * Real.sqrt (γ₂ x) +
    Real.sqrt (γ₁ x) * (fderiv ℝ γ₂ x (e3 j) / (2 * Real.sqrt (γ₂ x))))
  have hd_prod : HasDerivAt
      (fun t : ℝ => hR_fn (x + t • e3 j) * Real.sqrt (γ₁ (x + t • e3 j)) *
        Real.sqrt (γ₂ (x + t • e3 j))) (A + B) 0 := by
    have hm := (hd_hR.mul hd_s1).mul hd_s2
    refine hm.congr_deriv ?_
    dsimp only [A, B]
    simp only [Pi.mul_apply, zero_smul, add_zero]
    field_simp [(Real.sqrt_pos.mpr (hγ₁_pos x)).ne', (Real.sqrt_pos.mpr (hγ₂_pos x)).ne']
    ring
  have hd_wC1 : HasDerivAt (fun t : ℝ => wC (x + t • e3 j)) (dirDeriv e3 j wC x) 0 := by
    have hc : HasFDerivAt wC (fderiv ℝ wC x) (x + (0 : ℝ) • e3 j) := by
      rw [zero_smul, add_zero]; exact (hwC_cd.differentiable (by norm_num) x).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hl
  have hd_wC2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd_prod
  have heq := hd_wC1.unique hd_wC2
  rw [heq, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2sq : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
    have h : 2 * A ^ 2 + 2 * B ^ 2 - (A + B) ^ 2 = (A - B) ^ 2 := by ring
    linarith [sq_nonneg (A - B)]
  have hAsq : A ^ 2 ≤ C_max ^ 2 * (fderiv ℝ hR_fn x (e3 j)) ^ 2 := by
    dsimp only [A]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hγ₁_pos x).le, Real.sq_sqrt (hγ₂_pos x).le, mul_comm]
    have hp : γ₁ x * γ₂ x ≤ C_max ^ 2 := by
      rw [sq]; exact mul_le_mul (hγ₁_bd x).2 (hγ₂_bd x).2 (hγ₂_pos x).le hC_pos.le
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have hdg1_le : |fderiv ℝ γ₁ x (e3 j)| ≤ M₁ := by
    calc |fderiv ℝ γ₁ x (e3 j)| = ‖fderiv ℝ γ₁ x (e3 j)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ γ₁ x‖ * ‖e3 j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ γ₁ x‖ := by rw [e3.orthonormal.1 j, mul_one]
      _ ≤ M₁ := hγ₁_grad x
  have hdg2_le : |fderiv ℝ γ₂ x (e3 j)| ≤ M₁ := by
    calc |fderiv ℝ γ₂ x (e3 j)| = ‖fderiv ℝ γ₂ x (e3 j)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ γ₂ x‖ * ‖e3 j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ γ₂ x‖ := by rw [e3.orthonormal.1 j, mul_one]
      _ ≤ M₁ := hγ₂_grad x
  have hratio_top : Real.sqrt C_max / Real.sqrt c_min ≤ C_max / c_min := by
    have hle1 : 1 ≤ C_max / c_min := (one_le_div hc_min).mpr ((hγ₁_bd x).1.trans (hγ₁_bd x).2)
    rw [← Real.sqrt_div hC_pos.le, Real.sqrt_le_left (by positivity), sq]
    exact le_mul_of_one_le_right (by positivity) hle1
  have hratio1 : Real.sqrt (γ₂ x) / Real.sqrt (γ₁ x) ≤ C_max / c_min :=
    (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hγ₂_bd x).2)
      (Real.sqrt_pos.mpr hc_min) (Real.sqrt_le_sqrt (hγ₁_bd x).1)).trans hratio_top
  have hratio2 : Real.sqrt (γ₁ x) / Real.sqrt (γ₂ x) ≤ C_max / c_min :=
    (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hγ₁_bd x).2)
      (Real.sqrt_pos.mpr hc_min) (Real.sqrt_le_sqrt (hγ₂_bd x).1)).trans hratio_top
  have hBsq : B ^ 2 ≤ (M₁ * C_max / c_min) ^ 2 * (hR_fn x) ^ 2 := by
    have hinner : |(fderiv ℝ γ₁ x (e3 j) / (2 * Real.sqrt (γ₁ x))) * Real.sqrt (γ₂ x) +
        Real.sqrt (γ₁ x) * (fderiv ℝ γ₂ x (e3 j) / (2 * Real.sqrt (γ₂ x)))| ≤
        M₁ * C_max / c_min := by
      have h1 : |(fderiv ℝ γ₁ x (e3 j) / (2 * Real.sqrt (γ₁ x))) * Real.sqrt (γ₂ x)| ≤
          (1 / 2) * (M₁ * C_max / c_min) := by
        rw [show (fderiv ℝ γ₁ x (e3 j) / (2 * Real.sqrt (γ₁ x))) * Real.sqrt (γ₂ x) =
          (1 / 2) * (fderiv ℝ γ₁ x (e3 j) * (Real.sqrt (γ₂ x) / Real.sqrt (γ₁ x))) by ring,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (div_pos (Real.sqrt_pos.mpr (hγ₂_pos x)) (Real.sqrt_pos.mpr (hγ₁_pos x)))]
        have hm := mul_le_mul hdg1_le hratio1 (by positivity) hM₁
        calc (1 / 2 : ℝ) * (|fderiv ℝ γ₁ x (e3 j)| * (Real.sqrt (γ₂ x) / Real.sqrt (γ₁ x)))
            ≤ (1 / 2) * (M₁ * (C_max / c_min)) := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = (1 / 2) * (M₁ * C_max / c_min) := by ring
      have h2 : |Real.sqrt (γ₁ x) * (fderiv ℝ γ₂ x (e3 j) / (2 * Real.sqrt (γ₂ x)))| ≤
          (1 / 2) * (M₁ * C_max / c_min) := by
        rw [show Real.sqrt (γ₁ x) * (fderiv ℝ γ₂ x (e3 j) / (2 * Real.sqrt (γ₂ x))) =
          (1 / 2) * (fderiv ℝ γ₂ x (e3 j) * (Real.sqrt (γ₁ x) / Real.sqrt (γ₂ x))) by ring,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (div_pos (Real.sqrt_pos.mpr (hγ₁_pos x)) (Real.sqrt_pos.mpr (hγ₂_pos x)))]
        have hm := mul_le_mul hdg2_le hratio2 (by positivity) hM₁
        calc (1 / 2 : ℝ) * (|fderiv ℝ γ₂ x (e3 j)| * (Real.sqrt (γ₁ x) / Real.sqrt (γ₂ x)))
            ≤ (1 / 2) * (M₁ * (C_max / c_min)) := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = (1 / 2) * (M₁ * C_max / c_min) := by ring
      linarith [abs_add_le
        ((fderiv ℝ γ₁ x (e3 j) / (2 * Real.sqrt (γ₁ x))) * Real.sqrt (γ₂ x))
        (Real.sqrt (γ₁ x) * (fderiv ℝ γ₂ x (e3 j) / (2 * Real.sqrt (γ₂ x))))]
    dsimp only [B]
    rw [mul_pow, mul_comm]
    have hsq : ((fderiv ℝ γ₁ x (e3 j) / (2 * Real.sqrt (γ₁ x))) * Real.sqrt (γ₂ x) +
        Real.sqrt (γ₁ x) * (fderiv ℝ γ₂ x (e3 j) / (2 * Real.sqrt (γ₂ x)))) ^ 2 ≤
        (M₁ * C_max / c_min) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hinner 2
      rwa [sq_abs] at h
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  linarith

/-- **`H⁻¹`–`H¹` Liouville–Plancherel Stability (ZERO `H^α` / `C^{2+α}` Regularity on `qᵢ`!):**
given ANY two `C²` conductivities `γ₁, γ₂` agreeing outside `boxSetND e3 L` with
`c_min ≤ γᵢ ≤ C_max`, `‖∇γᵢ‖ ≤ M₁`, and `‖qᵢ‖_∞ ≤ M₀` on `Q_L`: if
`‖boxFourier3D L (q₁ - q₂) (-ξ)‖ ≤ ε_R` for all `‖ξ‖ ≤ R_cut` (`R_cut > 0`), then
`√(∫_{Q_L} (γ₁ - γ₂)²) ≤ K_L * (R_cut^(3/2) * ε_R + (2 * M₀ * √(L³)) / R_cut)`
using ONLY the uniform `L^∞` bound `M₀` on `qᵢ`! -/
theorem liouville_H_minus_1_to_cond_L2_3D {L c_min C_max M₁ M₀ R_cut ε_R : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀)
    (hR : 0 < R_cut) (hε : 0 ≤ ε_R)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x : R3, ‖fderiv ℝ γ₁ x‖ ≤ M₁)
    (hγ₂_grad : ∀ x : R3, ‖fderiv ℝ γ₂ x‖ ≤ M₁)
    (hq₁_bd : ∀ x ∈ boxSetND e3 L, ‖liouvillePotentialReal γ₁ x‖ ≤ M₀)
    (hq₂_bd : ∀ x ∈ boxSetND e3 L, ‖liouvillePotentialReal γ₂ x‖ ≤ M₀)
    (hout : ∀ x : R3, x ∉ boxSetND e3 L → γ₁ x = γ₂ x)
    (hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
      ‖boxFourier3D L (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) (-ξ)‖ ≤
        ε_R) :
    let K_w : ℝ := Real.sqrt (2 * C_max ^ 2 + L ^ 2 * (M₁ * C_max / c_min) ^ 2 / 2)
    let K_low : ℝ := C_max * L / (Real.sqrt 12 * Real.pi ^ (3 / 2 : ℝ))
    Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      (2 * C_max * L / (Real.sqrt 12 * c_min)) *
        (K_low * R_cut ^ (3 / 2 : ℝ) * ε_R + K_w * (2 * M₀ * Real.sqrt (L ^ 3)) / R_cut) := by
  intro K_w K_low
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hγ₁_bd x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hγ₂_bd x).1
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hγ₁_bd 0).1.trans (hγ₁_bd 0).2)
  set hR_fn : R3 → ℝ := fun x => Real.sqrt (γ₁ x) / Real.sqrt (γ₂ x) - 1
  have hs₁R : ContDiff ℝ 2 (fun x => Real.sqrt (γ₁ x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (hγ₁_pos x).ne').comp x hγ₁.contDiffAt
  have hs₂R : ContDiff ℝ 2 (fun x => Real.sqrt (γ₂ x)) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (hγ₂_pos x).ne').comp x hγ₂.contDiffAt
  have hhR_cd : ContDiff ℝ 2 hR_fn :=
    (hs₁R.div hs₂R fun x => (Real.sqrt_pos.mpr (hγ₂_pos x)).ne').sub contDiff_const
  -- `γ₁ = γ₂` on `∂Q_L` (by continuity from `boxSetND e3 L` complement):
  have hclo_compl : ∀ x : R3, x ∉ boxSetND e3 L → hR_fn x = 0 := fun x hx => by
    dsimp only [hR_fn]
    rw [hout x hx, div_self (Real.sqrt_pos.mpr (hγ₂_pos x)).ne', sub_self]
  have hbdry_eq : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      hR_fn (boxPoint e3 j (L / 2) y) = 0 ∧ hR_fn (boxPoint e3 j (-L / 2) y) = 0 := by
    intro j y _
    have hbe := bdry_eq_and_dirDerivR_eq_of_eq_outside hL (hγ₁.of_le (by norm_num))
      (hγ₂.of_le (by norm_num)) hout j y
    refine ⟨?_, ?_⟩
    · dsimp only [hR_fn]
      rw [hbe.1, div_self (Real.sqrt_pos.mpr (hγ₂_pos _)).ne', sub_self]
    · dsimp only [hR_fn]
      rw [hbe.2.1, div_self (Real.sqrt_pos.mpr (hγ₂_pos _)).ne', sub_self]
  -- Box Poincaré inequality for `hR_fn`:
  set G : ℝ := Real.sqrt (∫ x in boxSetND e3 L, ∑ j : Fin 3, (fderiv ℝ hR_fn x (e3 j)) ^ 2)
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hG_sq : G ^ 2 = ∫ x in boxSetND e3 L, ∑ j : Fin 3, (fderiv ℝ hR_fn x (e3 j)) ^ 2 :=
    Real.sq_sqrt (setIntegral_nonneg hX fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpoinc : ∫ x in boxSetND e3 L, (hR_fn x) ^ 2 ≤ (L ^ 2 / 12) * G ^ 2 := by
    have hp := box_poincare_ineq_ND e3 hL hhR_cd hbdry_eq
    have h12 : L ^ 2 / (4 * ((2 + 1 : ℕ) : ℝ)) = L ^ 2 / 12 := by norm_num
    rw [h12] at hp
    rw [hG_sq]
    exact hp
  -- Test `wC x = hR_fn x * √(γ₁ x) * √(γ₂ x)` (real-valued, `C²`, compactly supported in `Q_L`):
  set wC : R3 → ℂ := fun x => ((hR_fn x * Real.sqrt (γ₁ x) * Real.sqrt (γ₂ x) : ℝ) : ℂ)
  have hwR_cd : ContDiff ℝ 2 (fun x => hR_fn x * Real.sqrt (γ₁ x) * Real.sqrt (γ₂ x)) :=
    (hhR_cd.mul hs₁R).mul hs₂R
  have hwC_cd : ContDiff ℝ 2 wC := Complex.ofRealCLM.contDiff.comp hwR_cd
  have hwC_supp : ∀ x : R3, x ∉ boxSetND e3 L → wC x = 0 := fun x hx => by
    dsimp only [wC]; rw [hclo_compl x hx]; simp
  set qDiff : R3 → ℂ :=
    (boxSetND e3 L).indicator (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)
  -- Step 1: Liouville Green's 1st identity gives `c_min * G² ≤ ‖∫ x : R3, conj (wC x) * qDiff x‖`:
  have hliouv_energy : c_min * G ^ 2 ≤ ‖∫ x : R3, conj (wC x) * qDiff x‖ := by
    let hC : R3 → ℂ := fun x => (hR_fn x : ℂ)
    let s₁ : R3 → ℂ := realCondSqrt γ₁
    let s₂ : R3 → ℂ := realCondSqrt γ₂
    have hs₁ : ContDiff ℝ 2 s₁ := contDiff_realCondSqrt hγ₁ hγ₁_pos
    have hs₂ : ContDiff ℝ 2 s₂ := contDiff_realCondSqrt hγ₂ hγ₂_pos
    have hhC : ContDiff ℝ 2 hC := Complex.ofRealCLM.contDiff.comp hhR_cd
    have hγ₂C : ContDiff ℝ 2 (fun x => (γ₂ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hγ₂
    have hflux0 : boxCondOutwardFluxND e3 L (fun x => (γ₂ x : ℂ)) hC hC = 0 := by
      unfold boxCondOutwardFluxND
      refine Finset.sum_eq_zero fun j _ => setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      simp only [hC, (hbdry_eq j y hy).1, (hbdry_eq j y hy).2, Complex.ofReal_zero, zero_mul,
        sub_self]
    have hgreen := box_cond_greens_first_identity_ND e3 hL hγ₂C hhC hhC
    rw [hflux0] at hgreen
    have hgre := congrArg Complex.re hgreen
    rw [Complex.zero_re] at hgre
    have hcont_g : Continuous (fun x =>
        hC x * divCondOpND e3 (fun y => (γ₂ y : ℂ)) hC x +
          ∑ j : Fin 3, (γ₂ x : ℂ) * dirDeriv e3 j hC x * dirDeriv e3 j hC x) := by
      have hd_c : Continuous (divCondOpND e3 (fun y => (γ₂ y : ℂ)) hC) := by
        rw [funext (divCondOpND_eq e3 (hγ₂C.of_le (by norm_num)) hhC)]
        have hlap : Continuous (laplacian hC) := by
          rw [funext (laplacian_eq_sum_dirDeriv2 e3 hC)]
          exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hhC
        exact ((Complex.continuous_ofReal.comp hγ₂.continuous).mul hlap).add
          (cont_finset_sum _ fun j _ =>
            (continuous_dirDeriv e3 j (Complex.ofRealCLM.contDiff.comp hγ₂)).mul
              (continuous_dirDeriv e3 j hhC))
      exact (hhC.continuous.mul hd_c).add (cont_finset_sum _ fun j _ =>
        ((Complex.continuous_ofReal.comp hγ₂.continuous).mul
          (continuous_dirDeriv e3 j hhC)).mul (continuous_dirDeriv e3 j hhC))
    have hre_split : (∫ x in boxSetND e3 L,
        (hC x * divCondOpND e3 (fun y => (γ₂ y : ℂ)) hC x +
          ∑ j : Fin 3, (γ₂ x : ℂ) * dirDeriv e3 j hC x * dirDeriv e3 j hC x)).re =
        ∫ x in boxSetND e3 L,
          ((wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)).re +
            ∑ j : Fin 3, γ₂ x * (fderiv ℝ hR_fn x (e3 j)) ^ 2) := by
      have hre_c := Complex.reCLM.integral_comp_comm
        (integrableOn_boxSetND_of_continuous e3 L hcont_g)
      change Complex.reCLM (∫ x in boxSetND e3 L, _) = _
      rw [← hre_c]
      refine setIntegral_congr_fun hX fun x _ => ?_
      have hsq2 : (fun y => (γ₂ y : ℂ)) = fun y => s₂ y ^ 2 :=
        funext fun y => (realCondSqrt_sq hγ₂_pos y).symm
      have hhc_div : hC = fun y => s₁ y / s₂ y - 1 := by
        ext y; simp [hC, hR_fn, s₁, s₂, realCondSqrt]
      have hdiv : divCondOpND e3 (fun y => (γ₂ y : ℂ)) hC x =
          s₁ x * s₂ x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) := by
        rw [hsq2, hhc_div]
        exact divCondOpND_sq_div_eq_potential e3 hs₁ hs₂ (realCondSqrt_ne_zero hγ₁_pos)
          (realCondSqrt_ne_zero hγ₂_pos) x
      have hgrad_re : (∑ j : Fin 3, (γ₂ x : ℂ) * dirDeriv e3 j hC x * dirDeriv e3 j hC x).re =
          ∑ j : Fin 3, γ₂ x * (fderiv ℝ hR_fn x (e3 j)) ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hd_j : dirDeriv e3 j hC x = ((fderiv ℝ hR_fn x (e3 j) : ℝ) : ℂ) := by
          unfold dirDeriv
          have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x
            (hhR_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv
          change fderiv ℝ (Complex.ofRealCLM ∘ hR_fn) x (e3 j) = _
          rw [h1, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
        rw [hd_j]
        simp only [← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      change (hC x * divCondOpND e3 (fun y => (γ₂ y : ℂ)) hC x +
        ∑ j : Fin 3, (γ₂ x : ℂ) * dirDeriv e3 j hC x * dirDeriv e3 j hC x).re = _
      rw [Complex.add_re, hdiv, hgrad_re]
      congr 2
      simp only [hC, wC, s₁, s₂, realCondSqrt]
      push_cast; ring
    have hq_c : Continuous (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) :=
      (continuous_liouvillePotentialReal hγ₁ hγ₁_pos).sub
        (continuous_liouvillePotentialReal hγ₂ hγ₂_pos)
    have hgrad_c : Continuous (fun x => ∑ j : Fin 3, γ₂ x * (fderiv ℝ hR_fn x (e3 j)) ^ 2) :=
      cont_finset_sum _ fun j _ =>
        hγ₂.continuous.mul (((ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp
          (hhR_cd.continuous_fderiv (by norm_num))).pow 2)
    have hwq_re_c : Continuous (fun x =>
        (wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)).re) :=
      Complex.continuous_re.comp (hwC_cd.continuous.mul hq_c)
    rw [hre_split, integral_add (integrableOn_boxSetND_of_continuousR e3 L hwq_re_c)
      (integrableOn_boxSetND_of_continuousR e3 L hgrad_c)] at hgre
    have henergy_eq : ∫ x in boxSetND e3 L, ∑ j : Fin 3, γ₂ x * (fderiv ℝ hR_fn x (e3 j)) ^ 2 =
        -(∫ x in boxSetND e3 L,
          wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)).re := by
      have hre2 : (∫ x in boxSetND e3 L,
            wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)).re =
          ∫ x in boxSetND e3 L,
            (wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)).re :=
        (Complex.reCLM.integral_comp_comm
          (integrableOn_boxSetND_of_continuous e3 L (hwC_cd.continuous.mul hq_c))).symm
      linarith
    have hcoerc : c_min * G ^ 2 ≤
        ∫ x in boxSetND e3 L, ∑ j : Fin 3, γ₂ x * (fderiv ℝ hR_fn x (e3 j)) ^ 2 := by
      rw [hG_sq, ← integral_const_mul]
      have hcg_c : Continuous (fun x => c_min * ∑ j : Fin 3, (fderiv ℝ hR_fn x (e3 j)) ^ 2) :=
        continuous_const.mul (cont_finset_sum _ fun j _ =>
          ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp
            (hhR_cd.continuous_fderiv (by norm_num))).pow 2)
      refine setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L hcg_c)
        (integrableOn_boxSetND_of_continuousR e3 L hgrad_c) hX fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hγ₂_bd x).1 (sq_nonneg _)
    have hint_full : ∫ x : R3, conj (wC x) * qDiff x =
        ∫ x in boxSetND e3 L,
          wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) := by
      have hind : (fun x : R3 => conj (wC x) * qDiff x) =
          (boxSetND e3 L).indicator
            (fun x => wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)) :=
        funext fun x => by
          by_cases hx : x ∈ boxSetND e3 L
          · simp only [qDiff, Set.indicator_of_mem hx, wC, Complex.conj_ofReal]
          · simp only [qDiff, Set.indicator_of_notMem hx, mul_zero]
      rw [hind, integral_indicator hX]
    rw [hint_full]
    calc c_min * G ^ 2
        ≤ ∫ x in boxSetND e3 L, ∑ j : Fin 3, γ₂ x * (fderiv ℝ hR_fn x (e3 j)) ^ 2 := hcoerc
      _ = -(∫ x in boxSetND e3 L,
            wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)).re := henergy_eq
      _ ≤ |-(∫ x in boxSetND e3 L,
            wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)).re| := le_abs_self _
      _ = |(∫ x in boxSetND e3 L,
            wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)).re| := abs_neg _
      _ ≤ ‖∫ x in boxSetND e3 L,
            wC x * (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)‖ :=
          Complex.abs_re_le_norm _
  -- Step 2: Plancherel polarization + low/high split on `B = closedBall 0 (R_cut / (2π))`:
  have hbox_sub : boxSetND e3 L ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L / 2)) := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_sqrt3_half_L_of_mem hL hx
  have hwC_cs : HasCompactSupport wC := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : R3) (Real.sqrt 3 * (L / 2)))
    fun x hx => hbox_sub (by by_contra h; exact hx (hwC_supp x h))
  have hwC_int : Integrable wC volume := hwC_cd.continuous.integrable_of_hasCompactSupport hwC_cs
  have hwC_l2 : MemLp wC 2 volume := hwC_cd.continuous.memLp_of_hasCompactSupport hwC_cs
  have hfd_cs : HasCompactSupport (fderiv ℝ wC) := hwC_cs.fderiv ℝ
  have hfd_int : Integrable (fderiv ℝ wC) volume :=
    (hwC_cd.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport hfd_cs
  have hdj_supp : ∀ (j : Fin 3) (x : R3), x ∉ closure (boxSetND e3 L) → dirDeriv e3 j wC x = 0 :=
    fun j x hx => by
      have hnhds : (closure (boxSetND e3 L))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
      have hev : wC =ᶠ[𝓝 x] (fun _ : R3 => (0 : ℂ)) := Filter.eventually_of_mem hnhds fun z hz =>
        hwC_supp z fun hm => hz (subset_closure hm)
      unfold dirDeriv
      rw [hev.fderiv_eq, fderiv_const_apply]; rfl
  have hdj_cs : ∀ j : Fin 3, HasCompactSupport (dirDeriv e3 j wC) := fun j =>
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : R3) (Real.sqrt 3 * (L / 2)))
      fun x hx => by
        by_contra h
        exact hx (hdj_supp j x fun hc => h (closure_minimal hbox_sub isClosed_closedBall hc))
  have hdj_c : ∀ j : Fin 3, Continuous (dirDeriv e3 j wC) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp (hwC_cd.continuous_fderiv (by norm_num))
  have hdj_int : ∀ j : Fin 3, Integrable (dirDeriv e3 j wC) volume := fun j =>
    (hdj_c j).integrable_of_hasCompactSupport (hdj_cs j)
  have hdj_l2 : ∀ j : Fin 3, MemLp (dirDeriv e3 j wC) 2 volume := fun j =>
    (hdj_c j).memLp_of_hasCompactSupport (hdj_cs j)
  have hqDiff_c : Continuous (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) :=
    (continuous_liouvillePotentialReal hγ₁ hγ₁_pos).sub
      (continuous_liouvillePotentialReal hγ₂ hγ₂_pos)
  have hqDiff_int : Integrable qDiff volume :=
    (integrable_indicator_iff hX).mpr (integrableOn_boxSetND_of_continuous e3 L hqDiff_c)
  have hqDiff_l2 : MemLp qDiff 2 volume := by
    rw [memLp_indicator_iff_restrict hX.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict (boxSetND e3 L)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_boxSetND e3 hL]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.of_bound hqDiff_c.aestronglyMeasurable (2 * M₀) ?_
    filter_upwards [ae_restrict_mem hX] with x hx
    have := norm_sub_le (liouvillePotentialReal γ₁ x) (liouvillePotentialReal γ₂ x)
    linarith [hq₁_bd x hx, hq₂_bd x hx]
  -- Plancherel polarization `∫ conj(wC) * qDiff = ∫ conj(𝓕 wC) * 𝓕 qDiff`:
  have hplanch_inner : ∫ x : R3, conj (wC x) * qDiff x = ∫ ζ : R3, conj (𝓕 wC ζ) * 𝓕 qDiff ζ := by
    have hL2 := (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map (hwC_l2.toLp wC) (hqDiff_l2.toLp qDiff)
    have hFw := fourier_ae_eq_L2_R3 hwC_int hwC_l2
    have hFq := fourier_ae_eq_L2_R3 hqDiff_int hqDiff_l2
    have hlhs :
        inner ℂ (hwC_l2.toLp wC) (hqDiff_l2.toLp qDiff) = ∫ x : R3, conj (wC x) * qDiff x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hwC_l2.coeFn_toLp, hqDiff_l2.coeFn_toLp] with x h1 h2
      rw [RCLike.inner_apply, h1, h2, mul_comm]
    have hrhs : inner ℂ (Lp.fourierTransformₗᵢ R3 ℂ (hwC_l2.toLp wC))
          (Lp.fourierTransformₗᵢ R3 ℂ (hqDiff_l2.toLp qDiff)) =
        ∫ ζ : R3, conj (𝓕 wC ζ) * 𝓕 qDiff ζ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hFw, hFq] with ζ h1 h2
      have h1' : ((Lp.fourierTransformₗᵢ R3 ℂ (hwC_l2.toLp wC)) : R3 → ℂ) ζ = 𝓕 wC ζ := h1.symm
      have h2' : ((Lp.fourierTransformₗᵢ R3 ℂ (hqDiff_l2.toLp qDiff)) : R3 → ℂ) ζ = 𝓕 qDiff ζ :=
        h2.symm
      rw [RCLike.inner_apply, h1', h2', mul_comm]
    rw [← hlhs, ← hrhs, hL2]
  -- Fourier transform identities for `qDiff` and `dirDeriv e3 j wC`:
  have hFq_eq : ∀ ζ : R3, 𝓕 qDiff ζ =
      boxFourier3D L (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)
        ((-2 * Real.pi) • ζ) := fun ζ => by
    rw [Real.fourier_eq]
    unfold boxFourier3D qDiff
    have hind : (fun x : R3 => Real.fourierChar (-⟪x, ζ⟫) •
        (boxSetND e3 L).indicator
          (fun y => liouvillePotentialReal γ₁ y - liouvillePotentialReal γ₂ y) x) =
        (boxSetND e3 L).indicator
          (fun x => Complex.exp (Complex.I * (⟪(-2 * Real.pi) • ζ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul,
            Real.fourierChar_apply]
          congr 1; congr 1
          rw [real_inner_smul_left, real_inner_comm x ζ]; push_cast; ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
    rw [hind, integral_indicator hX]
  have hFw_deriv : ∀ (j : Fin 3) (ζ : R3),
      𝓕 (dirDeriv e3 j wC) ζ = (2 * Real.pi * Complex.I * (ζ j : ℂ)) * 𝓕 wC ζ := fun j ζ => by
    have hcomm : 𝓕 (dirDeriv e3 j wC) ζ = (𝓕 (fderiv ℝ wC) ζ) (e3 j) := by
      rw [Real.fourier_eq, Real.fourier_eq]
      have hint_char : Integrable (fun x => Real.fourierChar (-⟪x, ζ⟫) • fderiv ℝ wC x) volume := by
        refine hfd_int.norm.mono' ?_ ?_
        · exact ((Real.continuous_fourierChar.comp
            (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
            hfd_int.aestronglyMeasurable
        · exact Eventually.of_forall fun x => by
            change ‖(Real.fourierChar (-⟪x, ζ⟫) : ℂ) • fderiv ℝ wC x‖ ≤ _
            rw [norm_smul, Circle.norm_coe, one_mul]
      have hc := (ContinuousLinearMap.apply ℝ ℂ (e3 j)).integral_comp_comm hint_char
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hc
      rfl
    rw [hcomm, Real.fourier_fderiv hwC_int (hwC_cd.differentiable (by norm_num)) hfd_int]
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_neg]
    rw [innerSL_apply_apply, inner_e3_left]
    ring
  -- `L²` Plancherel norm identities for `wC`, `dirDeriv e3 j wC`, and `qDiff`:
  have hplanch_norm : ∀ {g : R3 → ℂ}, Integrable g volume → MemLp g 2 volume →
      MemLp (fun ζ => ‖𝓕 g ζ‖) 2 volume ∧ ∫ ζ : R3, ‖𝓕 g ζ‖ ^ 2 = ∫ x : R3, ‖g x‖ ^ 2 := by
    intro g hg1 hg2
    have hFg := fourier_ae_eq_L2_R3 hg1 hg2
    have hFg_l2 : MemLp (𝓕 g) 2 volume := (Lp.memLp _).ae_eq hFg.symm
    refine ⟨hFg_l2.norm, ?_⟩
    have hL2 := (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map (hg2.toLp g) (hg2.toLp g)
    have hlhs : (inner ℂ (hg2.toLp g) (hg2.toLp g)).re = ∫ x : R3, ‖g x‖ ^ 2 := by
      rw [MeasureTheory.L2.inner_def]
      have hrc := (Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (hg2.toLp g) (hg2.toLp g))).symm
      refine hrc.trans (integral_congr_ae ?_)
      filter_upwards [hg2.coeFn_toLp] with x hx
      change (inner ℂ ((hg2.toLp g : R3 → ℂ) x) ((hg2.toLp g : R3 → ℂ) x)).re = _
      rw [RCLike.inner_apply, hx, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have hrhs : (inner ℂ (Lp.fourierTransformₗᵢ R3 ℂ (hg2.toLp g))
          (Lp.fourierTransformₗᵢ R3 ℂ (hg2.toLp g))).re = ∫ ζ : R3, ‖𝓕 g ζ‖ ^ 2 := by
      rw [MeasureTheory.L2.inner_def]
      have hrc := (Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (Lp.fourierTransformₗᵢ R3 ℂ (hg2.toLp g))
          (Lp.fourierTransformₗᵢ R3 ℂ (hg2.toLp g)))).symm
      refine hrc.trans (integral_congr_ae ?_)
      filter_upwards [hFg] with ζ hζ
      have hζ' : ((Lp.fourierTransformₗᵢ R3 ℂ (hg2.toLp g)) : R3 → ℂ) ζ = 𝓕 g ζ := hζ.symm
      rw [Complex.reCLM_apply, RCLike.inner_apply, hζ', Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [← hrhs, ← hlhs, hL2]
  obtain ⟨hFw_l2, hFw_sq⟩ := hplanch_norm hwC_int hwC_l2
  obtain ⟨hFq_l2, hFq_sq⟩ := hplanch_norm hqDiff_int hqDiff_l2
  have hFdj_sq : ∀ j : Fin 3, ∫ ζ : R3, ‖𝓕 (dirDeriv e3 j wC) ζ‖ ^ 2 =
      ∫ x : R3, ‖dirDeriv e3 j wC x‖ ^ 2 := fun j =>
    (hplanch_norm (hdj_int j) (hdj_l2 j)).2
  -- Bound `∫ ‖wC‖² ≤ C_max² (L² / 12) G²` and `∑_j ∫ ‖dirDeriv e3 j wC‖² ≤ K_w² G²`:
  have hwC_L2_le : ∫ x : R3, ‖wC x‖ ^ 2 ≤ (C_max * L / Real.sqrt 12) ^ 2 * G ^ 2 := by
    have hind : (fun x : R3 => ‖wC x‖ ^ 2) = (boxSetND e3 L).indicator (fun x => ‖wC x‖ ^ 2) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hwC_supp x hx, norm_zero, zero_pow two_ne_zero]
    rw [hind, integral_indicator hX]
    have hpt : ∀ x ∈ boxSetND e3 L, ‖wC x‖ ^ 2 ≤ C_max ^ 2 * (hR_fn x) ^ 2 := fun x _ => by
      dsimp only [wC]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h1 : (hR_fn x * Real.sqrt (γ₁ x) * Real.sqrt (γ₂ x)) ^ 2 =
          (γ₁ x * γ₂ x) * (hR_fn x) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hγ₁_pos x).le, Real.sq_sqrt (hγ₂_pos x).le]; ring
      rw [h1]
      have hprod : γ₁ x * γ₂ x ≤ C_max ^ 2 := by
        rw [sq]; exact mul_le_mul (hγ₁_bd x).2 (hγ₂_bd x).2 (hγ₂_pos x).le hC_pos.le
      exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    calc ∫ x in boxSetND e3 L, ‖wC x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L, C_max ^ 2 * (hR_fn x) ^ 2 :=
          setIntegral_mono_on
            (integrableOn_boxSetND_of_continuousR e3 L (hwC_cd.continuous.norm.pow 2))
            (integrableOn_boxSetND_of_continuousR e3 L
              (continuous_const.mul (hhR_cd.continuous.pow 2)))
            hX hpt
      _ = C_max ^ 2 * ∫ x in boxSetND e3 L, (hR_fn x) ^ 2 := integral_const_mul _ _
      _ ≤ C_max ^ 2 * ((L ^ 2 / 12) * G ^ 2) := mul_le_mul_of_nonneg_left hpoinc (sq_nonneg _)
      _ = (C_max * L / Real.sqrt 12) ^ 2 * G ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]; ring
  have hgrad_wC_L2_le : ∑ j : Fin 3, ∫ x : R3, ‖dirDeriv e3 j wC x‖ ^ 2 ≤ K_w ^ 2 * G ^ 2 := by
    -- `volume (closure Q_L \ Q_L) = 0`, so `∫_{R3} ‖∂_j wC‖² = ∫_{Q_L} ‖∂_j wC‖²`:
    have hclo_eq : ∀ j : Fin 3, ∫ x : R3, ‖dirDeriv e3 j wC x‖ ^ 2 =
        ∫ x in boxSetND e3 L, ‖dirDeriv e3 j wC x‖ ^ 2 := fun j => by
      have hae : (fun x : R3 => ‖dirDeriv e3 j wC x‖ ^ 2) =ᵐ[volume]
          (boxSetND e3 L).indicator (fun x => ‖dirDeriv e3 j wC x‖ ^ 2) := by
        have hzero := volume_closure_diff_boxSetND_eq_zero hL
        have hae_d : ∀ᵐ x ∂volume, x ∉ closure (boxSetND e3 L) \ boxSetND e3 L := by
          rw [ae_iff]; convert hzero using 2; ext x; simp
        filter_upwards [hae_d] with x hx
        by_cases hmem : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          have hnot : x ∉ closure (boxSetND e3 L) := fun hc => hx ⟨hc, hmem⟩
          rw [hdj_supp j x hnot, norm_zero, zero_pow two_ne_zero]
      rw [integral_congr_ae hae, integral_indicator hX]
    -- Pointwise bound `‖∂_j wC x‖² ≤ 2 C_max² (∂_j hR)² + 2 (M₁ C_max / c_min)² hR²`:
    have hpt_dw : ∀ (j : Fin 3) (x : R3),
        ‖dirDeriv e3 j wC x‖ ^ 2 ≤
          2 * C_max ^ 2 * (fderiv ℝ hR_fn x (e3 j)) ^ 2 +
            2 * (M₁ * C_max / c_min) ^ 2 * (hR_fn x) ^ 2 := fun j x =>
      wC_dirDeriv_pt_bound_3D hc_min hM₁ hγ₁ hγ₂ hγ₁_bd hγ₂_bd hγ₁_grad hγ₂_grad j x
    simp_rw [hclo_eq]
    have hsum_int : ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j wC x‖ ^ 2 ≤
        2 * C_max ^ 2 * G ^ 2 +
          6 * (M₁ * C_max / c_min) ^ 2 * ∫ x in boxSetND e3 L, (hR_fn x) ^ 2 := by
      have hterm : ∀ j : Fin 3,
          ∫ x in boxSetND e3 L, ‖dirDeriv e3 j wC x‖ ^ 2 ≤
            2 * C_max ^ 2 * (∫ x in boxSetND e3 L, (fderiv ℝ hR_fn x (e3 j)) ^ 2) +
              2 * (M₁ * C_max / c_min) ^ 2 * (∫ x in boxSetND e3 L, (hR_fn x) ^ 2) := fun j => by
        have hf1 : Continuous (fun x => (fderiv ℝ hR_fn x (e3 j)) ^ 2) :=
          ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp
            (hhR_cd.continuous_fderiv (by norm_num))).pow 2
        have hI1 : IntegrableOn (fun x => 2 * C_max ^ 2 * (fderiv ℝ hR_fn x (e3 j)) ^ 2)
            (boxSetND e3 L) volume :=
          integrableOn_boxSetND_of_continuousR e3 L (continuous_const.mul hf1)
        have hI2 : IntegrableOn (fun x => 2 * (M₁ * C_max / c_min) ^ 2 * (hR_fn x) ^ 2)
            (boxSetND e3 L) volume :=
          integrableOn_boxSetND_of_continuousR e3 L
            (continuous_const.mul (hhR_cd.continuous.pow 2))
        calc ∫ x in boxSetND e3 L, ‖dirDeriv e3 j wC x‖ ^ 2
            ≤ ∫ x in boxSetND e3 L, (2 * C_max ^ 2 * (fderiv ℝ hR_fn x (e3 j)) ^ 2 +
                2 * (M₁ * C_max / c_min) ^ 2 * (hR_fn x) ^ 2) :=
              setIntegral_mono_on
                (integrableOn_boxSetND_of_continuousR e3 L ((hdj_c j).norm.pow 2))
                (hI1.add hI2) hX fun x _ => hpt_dw j x
          _ = 2 * C_max ^ 2 * (∫ x in boxSetND e3 L, (fderiv ℝ hR_fn x (e3 j)) ^ 2) +
                2 * (M₁ * C_max / c_min) ^ 2 * (∫ x in boxSetND e3 L, (hR_fn x) ^ 2) := by
              rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul]
      calc ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j wC x‖ ^ 2
          ≤ ∑ j : Fin 3,
              (2 * C_max ^ 2 * (∫ x in boxSetND e3 L, (fderiv ℝ hR_fn x (e3 j)) ^ 2) +
                2 * (M₁ * C_max / c_min) ^ 2 * (∫ x in boxSetND e3 L, (hR_fn x) ^ 2)) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = 2 * C_max ^ 2 * (∑ j : Fin 3, ∫ x in boxSetND e3 L, (fderiv ℝ hR_fn x (e3 j)) ^ 2) +
              6 * (M₁ * C_max / c_min) ^ 2 * ∫ x in boxSetND e3 L, (hR_fn x) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
        _ = 2 * C_max ^ 2 * G ^ 2 +
              6 * (M₁ * C_max / c_min) ^ 2 * ∫ x in boxSetND e3 L, (hR_fn x) ^ 2 := by
            have hsum_eq : ∫ x in boxSetND e3 L, ∑ j : Fin 3, (fderiv ℝ hR_fn x (e3 j)) ^ 2 =
                ∑ j : Fin 3, ∫ x in boxSetND e3 L, (fderiv ℝ hR_fn x (e3 j)) ^ 2 :=
              integral_finset_sum_loc (f := fun j x => (fderiv ℝ hR_fn x (e3 j)) ^ 2)
                Finset.univ fun j _ =>
                  integrableOn_boxSetND_of_continuousR e3 L
                    (((ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp
                      (hhR_cd.continuous_fderiv (by norm_num))).pow 2)
            rw [hG_sq, hsum_eq]
    have hKw_sq : K_w ^ 2 = 2 * C_max ^ 2 + L ^ 2 * (M₁ * C_max / c_min) ^ 2 / 2 :=
      Real.sq_sqrt (by positivity)
    rw [hKw_sq]
    have hp := mul_le_mul_of_nonneg_left hpoinc
      (show 0 ≤ 6 * (M₁ * C_max / c_min) ^ 2 by positivity)
    linarith
  -- Bound `∫ ‖qDiff‖² ≤ (2 M₀ √(L³))²`:
  have hqDiff_L2_le : ∫ x : R3, ‖qDiff x‖ ^ 2 ≤ (2 * M₀ * Real.sqrt (L ^ 3)) ^ 2 := by
    have hind : (fun x : R3 => ‖qDiff x‖ ^ 2) =
        (boxSetND e3 L).indicator
          (fun x => ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · simp only [qDiff, Set.indicator_of_mem hx]
        · simp only [qDiff, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
    rw [hind, integral_indicator hX]
    have hvol : ∫ _x in boxSetND e3 L, (2 * M₀) ^ 2 = (2 * M₀) ^ 2 * L ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND e3 hL,
        ENNReal.toReal_ofReal (by positivity)]; ring
    calc ∫ x in boxSetND e3 L, ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2
        ≤ ∫ _x in boxSetND e3 L, (2 * M₀) ^ 2 :=
          setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L (hqDiff_c.norm.pow 2))
            (integrableOn_boxSetND_of_continuousR e3 L
              (f := fun _ => (2 * M₀) ^ 2) continuous_const)
            hX fun x hx => by
            have hd := norm_sub_le (liouvillePotentialReal γ₁ x) (liouvillePotentialReal γ₂ x)
            have hle : ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ≤ 2 * M₀ := by
              linarith [hq₁_bd x hx, hq₂_bd x hx]
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (2 * M₀) ^ 2 * L ^ 3 := hvol
      _ = (2 * M₀ * Real.sqrt (L ^ 3)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  -- Split `∫ ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖` over `B = closedBall 0 (R_cut / (2π))` and `Bᶜ`:
  set B : Set R3 := Metric.closedBall (0 : R3) (R_cut / (2 * Real.pi))
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hprod_int : Integrable (fun ζ : R3 => ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖) volume :=
    hFw_l2.integrable_mul hFq_l2
  have hsplit_freq : ∫ ζ : R3, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖ =
      (∫ ζ in B, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖) + ∫ ζ in Bᶜ, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖ := by
    rw [← integral_add_compl hB_meas hprod_int]
  -- Low-frequency integral on `B`:
  have hlow_int : ∫ ζ in B, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖ ≤ K_low * R_cut ^ (3 / 2 : ℝ) * ε_R * G := by
    have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
    have h1_l2 : MemLp (B.indicator (fun _ : R3 => (1 : ℝ))) 2 volume := by
      rw [memLp_indicator_iff_restrict hB_meas.nullMeasurableSet]
      have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB_fin⟩
      exact memLp_const (1 : ℝ)
    have hcs := integral_mul_le_sqrt_mul_sqrt_R3 h1_l2 hFw_l2
      (fun ζ => by by_cases h : ζ ∈ B <;> simp [Set.indicator, h]) (fun _ => norm_nonneg _)
    have hlhs_cs : ∫ ζ : R3, B.indicator (fun _ : R3 => (1 : ℝ)) ζ * ‖𝓕 wC ζ‖ =
        ∫ ζ in B, ‖𝓕 wC ζ‖ := by
      have hfun : (fun ζ : R3 => B.indicator (fun _ : R3 => (1 : ℝ)) ζ * ‖𝓕 wC ζ‖) =
          B.indicator (fun ζ => ‖𝓕 wC ζ‖) := funext fun ζ => by
        by_cases h : ζ ∈ B <;> simp [Set.indicator, h]
      rw [hfun, integral_indicator hB_meas]
    have hvol_B : ∫ ζ : R3, (B.indicator (fun _ : R3 => (1 : ℝ)) ζ) ^ 2 = (volume B).toReal := by
      have hfun : (fun ζ : R3 => (B.indicator (fun _ : R3 => (1 : ℝ)) ζ) ^ 2) =
          B.indicator (fun _ => (1 : ℝ)) := funext fun ζ => by
        by_cases h : ζ ∈ B <;> simp [Set.indicator, h]
      rw [hfun, integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [hlhs_cs, hvol_B] at hcs
    have hvol_le : (volume B).toReal ≤ (R_cut / Real.pi) ^ 3 := by
      have h1 := volume_closedBall_R3_le (r := R_cut / (2 * Real.pi)) (by positivity)
      have h2 : 2 * (R_cut / (2 * Real.pi)) = R_cut / Real.pi := by field_simp [Real.pi_pos.ne']
      rwa [h2] at h1
    have hFw_sqrt : Real.sqrt (∫ ζ : R3, ‖𝓕 wC ζ‖ ^ 2) ≤ (C_max * L / Real.sqrt 12) * G := by
      rw [hFw_sq]
      calc Real.sqrt (∫ x : R3, ‖wC x‖ ^ 2)
          ≤ Real.sqrt ((C_max * L / Real.sqrt 12) ^ 2 * G ^ 2) := Real.sqrt_le_sqrt hwC_L2_le
        _ = (C_max * L / Real.sqrt 12) * G := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq hG_nn]
    have hpt_B : ∀ ζ ∈ B, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖ ≤ ε_R * ‖𝓕 wC ζ‖ := fun ζ hζ => by
      rw [hFq_eq ζ]
      have hnorm : ‖(2 * Real.pi) • ζ‖ ≤ R_cut := by
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have := (le_div_iff₀' (by positivity : 0 < 2 * Real.pi)).mp hζ
        linarith
      have hqle : ‖boxFourier3D L
          (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)
          ((-2 * Real.pi) • ζ)‖ ≤ ε_R := by
        have heq : (-2 * Real.pi) • ζ = -((2 * Real.pi) • ζ) := by
          rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, neg_smul]
        rw [heq]
        exact hlow ((2 * Real.pi) • ζ) hnorm
      have hm := mul_le_mul_of_nonneg_left hqle (norm_nonneg (𝓕 wC ζ))
      linarith
    have hint_wB : IntegrableOn (fun ζ => ‖𝓕 wC ζ‖) B volume := by
      have h1 : Integrable (fun ζ => B.indicator (fun _ : R3 => (1 : ℝ)) ζ * ‖𝓕 wC ζ‖) volume :=
        h1_l2.integrable_mul hFw_l2
      have hfun : (fun ζ => B.indicator (fun _ : R3 => (1 : ℝ)) ζ * ‖𝓕 wC ζ‖) =
          B.indicator (fun ζ => ‖𝓕 wC ζ‖) := funext fun ζ => by
        by_cases h : ζ ∈ B <;> simp [Set.indicator, h]
      rw [hfun, integrable_indicator_iff hB_meas] at h1
      exact h1
    have hsqrt_pow3 : Real.sqrt ((R_cut / Real.pi) ^ 3) =
        R_cut ^ (3 / 2 : ℝ) / Real.pi ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (R_cut / Real.pi) 3,
        ← Real.rpow_mul (by positivity), Real.div_rpow hR.le Real.pi_pos.le]
      norm_num
    calc ∫ ζ in B, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖
        ≤ ∫ ζ in B, ε_R * ‖𝓕 wC ζ‖ :=
          setIntegral_mono_on hprod_int.integrableOn (hint_wB.const_mul ε_R) hB_meas hpt_B
      _ = ε_R * ∫ ζ in B, ‖𝓕 wC ζ‖ := integral_const_mul _ _
      _ ≤ ε_R * (Real.sqrt (volume B).toReal * Real.sqrt (∫ ζ : R3, ‖𝓕 wC ζ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hε
      _ ≤ ε_R * (Real.sqrt ((R_cut / Real.pi) ^ 3) * ((C_max * L / Real.sqrt 12) * G)) := by
          gcongr
      _ = K_low * R_cut ^ (3 / 2 : ℝ) * ε_R * G := by
          rw [hsqrt_pow3]; dsimp only [K_low]; ring
  -- High-frequency tail integral on `Bᶜ`:
  have hhigh_int : ∫ ζ in Bᶜ, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖ ≤
      K_w * (2 * M₀ * Real.sqrt (L ^ 3)) / R_cut * G := by
    set g_grad : R3 → ℝ := fun ζ => Real.sqrt (∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j wC) ζ‖ ^ 2)
    have hgrad_id : ∀ ζ : R3, g_grad ζ = (2 * Real.pi * ‖ζ‖) * ‖𝓕 wC ζ‖ := fun ζ => by
      dsimp only [g_grad]
      have hterm : ∀ j : Fin 3,
          ‖𝓕 (dirDeriv e3 j wC) ζ‖ ^ 2 = (2 * Real.pi) ^ 2 * (ζ j) ^ 2 * ‖𝓕 wC ζ‖ ^ 2 := fun j => by
        rw [hFw_deriv j ζ, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
      have hnorm_sq : ∑ j : Fin 3, (ζ j) ^ 2 = ‖ζ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq, show (2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2 * ‖𝓕 wC ζ‖ ^ 2 =
        ((2 * Real.pi * ‖ζ‖) * ‖𝓕 wC ζ‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hg_l2 : MemLp g_grad 2 volume := by
      have hsum_int :
          Integrable (fun ζ : R3 => ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j wC) ζ‖ ^ 2) volume :=
        integrable_finset_sum_loc _ fun j _ => by
          have hj := (hplanch_norm (hdj_int j) (hdj_l2 j)).1
          simpa [Real.norm_eq_abs, sq_abs] using hj.integrable_sq
      have hmeas : AEStronglyMeasurable g_grad volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable hsum_int.aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
      have hsq : (fun ζ => g_grad ζ ^ 2) = fun ζ => ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j wC) ζ‖ ^ 2 :=
        funext fun ζ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rwa [hsq]
    have hg_sq : ∫ ζ : R3, g_grad ζ ^ 2 = ∑ j : Fin 3, ∫ x : R3, ‖dirDeriv e3 j wC x‖ ^ 2 := by
      have hsq : (fun ζ => g_grad ζ ^ 2) = fun ζ => ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j wC) ζ‖ ^ 2 :=
        funext fun ζ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hsq, integral_finset_sum_loc _ fun j _ => by
        have hj := (hplanch_norm (hdj_int j) (hdj_l2 j)).1
        simpa [Real.norm_eq_abs, sq_abs] using hj.integrable_sq]
      exact Finset.sum_congr rfl fun j _ => hFdj_sq j
    have hpt_Bc : ∀ ζ ∈ Bᶜ, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖ ≤ (1 / R_cut) * (g_grad ζ * ‖𝓕 qDiff ζ‖) := by
      intro ζ hζ
      rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hζ
      have hgt : R_cut < 2 * Real.pi * ‖ζ‖ := (div_lt_iff₀' (by positivity : 0 < 2 * Real.pi)).mp hζ
      have h1 : 1 ≤ (2 * Real.pi * ‖ζ‖) / R_cut := (one_le_div hR).mpr hgt.le
      rw [hgrad_id ζ]
      have hrew : (1 / R_cut) * ((2 * Real.pi * ‖ζ‖) * ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖) =
          ((2 * Real.pi * ‖ζ‖) / R_cut) * (‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖) := by ring
      rw [hrew]
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖)
      linarith
    have hcs := integral_mul_le_sqrt_mul_sqrt_R3 hg_l2 hFq_l2
      (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
    have hKw_nn : 0 ≤ K_w := Real.sqrt_nonneg _
    calc ∫ ζ in Bᶜ, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖
        ≤ ∫ ζ in Bᶜ, (1 / R_cut) * (g_grad ζ * ‖𝓕 qDiff ζ‖) :=
          setIntegral_mono_on hprod_int.integrableOn
            ((hg_l2.integrable_mul hFq_l2).const_mul _).integrableOn hB_meas.compl hpt_Bc
      _ = (1 / R_cut) * ∫ ζ in Bᶜ, g_grad ζ * ‖𝓕 qDiff ζ‖ := integral_const_mul _ _
      _ ≤ (1 / R_cut) * ∫ ζ : R3, g_grad ζ * ‖𝓕 qDiff ζ‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (hg_l2.integrable_mul hFq_l2)
              (Eventually.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
            (by positivity)
      _ ≤ (1 / R_cut) * (Real.sqrt (∫ ζ : R3, g_grad ζ ^ 2) *
            Real.sqrt (∫ ζ : R3, ‖𝓕 qDiff ζ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (1 / R_cut) * ((K_w * G) * (2 * M₀ * Real.sqrt (L ^ 3))) := by
          gcongr
          · rw [hg_sq]
            calc Real.sqrt (∑ j : Fin 3, ∫ x : R3, ‖dirDeriv e3 j wC x‖ ^ 2)
                ≤ Real.sqrt (K_w ^ 2 * G ^ 2) := Real.sqrt_le_sqrt hgrad_wC_L2_le
              _ = K_w * G := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKw_nn, Real.sqrt_sq hG_nn]
          · rw [hFq_sq]
            calc Real.sqrt (∫ x : R3, ‖qDiff x‖ ^ 2)
                ≤ Real.sqrt ((2 * M₀ * Real.sqrt (L ^ 3)) ^ 2) := Real.sqrt_le_sqrt hqDiff_L2_le
              _ = 2 * M₀ * Real.sqrt (L ^ 3) := Real.sqrt_sq (by positivity)
      _ = K_w * (2 * M₀ * Real.sqrt (L ^ 3)) / R_cut * G := by ring
  -- Step 3: Combine and cancel one power of `G`:
  have hG_quad : c_min * G ^ 2 ≤
      (K_low * R_cut ^ (3 / 2 : ℝ) * ε_R + K_w * (2 * M₀ * Real.sqrt (L ^ 3)) / R_cut) * G := by
    have hnorm_le : ‖∫ x : R3, conj (wC x) * qDiff x‖ ≤ ∫ ζ : R3, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖ := by
      rw [hplanch_inner]
      calc ‖∫ ζ : R3, conj (𝓕 wC ζ) * 𝓕 qDiff ζ‖
          ≤ ∫ ζ : R3, ‖conj (𝓕 wC ζ) * 𝓕 qDiff ζ‖ := norm_integral_le_integral_norm _
        _ = ∫ ζ : R3, ‖𝓕 wC ζ‖ * ‖𝓕 qDiff ζ‖ :=
            integral_congr_ae (Eventually.of_forall fun ζ => by
              dsimp only; rw [norm_mul, RCLike.norm_conj])
    linarith
  have hG_le : G ≤ (1 / c_min) *
      (K_low * R_cut ^ (3 / 2 : ℝ) * ε_R + K_w * (2 * M₀ * Real.sqrt (L ^ 3)) / R_cut) := by
    by_cases hG0 : G = 0
    · rw [hG0]; positivity
    · have hGp : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      have h1 : c_min * G ≤
          K_low * R_cut ^ (3 / 2 : ℝ) * ε_R + K_w * (2 * M₀ * Real.sqrt (L ^ 3)) / R_cut := by
        nlinarith
      rw [one_div, inv_mul_eq_div]
      exact (le_div_iff₀' hc_min).mpr h1
  -- Step 4: Convert `G` to `√(∫_{Q_L} (γ₁ - γ₂)²)`:
  have hcond_le_hR : ∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2 ≤
      (2 * C_max) ^ 2 * ∫ x in boxSetND e3 L, (hR_fn x) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR e3 L ((hγ₁.continuous.sub hγ₂.continuous).pow 2))
      (integrableOn_boxSetND_of_continuousR e3 L (continuous_const.mul (hhR_cd.continuous.pow 2)))
      hX fun x _ => cond_sub_sq_le_ratio_sq hc_min (hγ₁_bd x) (hγ₂_bd x)
  calc Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2)
      ≤ Real.sqrt ((2 * C_max) ^ 2 * ((L ^ 2 / 12) * G ^ 2)) :=
        Real.sqrt_le_sqrt (hcond_le_hR.trans (mul_le_mul_of_nonneg_left hpoinc (sq_nonneg _)))
    _ = (2 * C_max * L / Real.sqrt 12) * G := by
        have hrew : (2 * C_max) ^ 2 * ((L ^ 2 / 12) * G ^ 2) =
            (2 * C_max * L / Real.sqrt 12 * G) ^ 2 := by
          symm
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]; ring
        rw [hrew, Real.sqrt_sq (by positivity)]
    _ ≤ (2 * C_max * L / Real.sqrt 12) * ((1 / c_min) *
          (K_low * R_cut ^ (3 / 2 : ℝ) * ε_R + K_w * (2 * M₀ * Real.sqrt (L ^ 3)) / R_cut)) :=
        mul_le_mul_of_nonneg_left hG_le (by positivity)
    _ = (2 * C_max * L / (Real.sqrt 12 * c_min)) *
          (K_low * R_cut ^ (3 / 2 : ℝ) * ε_R + K_w * (2 * M₀ * Real.sqrt (L ^ 3)) / R_cut) := by
        ring

/-- Explicit closed-form `C²` Calderón stability constant for `O((log(1/δ))^{-2/5})`. -/
noncomputable def weakH1CalderonConstC2 (L c_min C_max M₁ M₀ : ℝ) : ℝ :=
  let A_exp := 3 * L + 2
  let K_γ := 3 / c_min + 3 * M₁ ^ 2 / (2 * c_min ^ 3)
  let C_W := K_γ * 2 * (10 * (L ^ 3 + 8 * L ^ 3) + 8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (2 * M₀) ^ 2)
  let C_F := 4 * C_W + 56 * L ^ 4 * M₀ ^ 2 / Real.pi
  let K_w := Real.sqrt (2 * C_max ^ 2 + L ^ 2 * (M₁ * C_max / c_min) ^ 2 / 2)
  let K_low := C_max * L / (Real.sqrt 12 * Real.pi ^ (3 / 2 : ℝ))
  let C_main := (2 * C_max * L / (Real.sqrt 12 * c_min)) *
    (K_low * C_F + K_w * (2 * M₀ * Real.sqrt (L ^ 3))) * (2 * A_exp) ^ (2 / 5 : ℝ)
  let s_min := max 1 (4 * L * M₀ / Real.pi)
  let C_triv := C_max * Real.sqrt (L ^ 3) * (2 * A_exp * s_min) ^ (2 / 5 : ℝ)
  max C_main C_triv

/-- **MAIN THEOREM 1 (End-to-End Unconditional Weak `H¹(Q_L)` Explicit `O((log(1/δ))^{-2/5})`
Stability for `C²` 3D Conductivities — Zero Black Boxes, Zero `H^α` on `q`!):**
for ANY two `C²` conductivities `γ₁, γ₂` agreeing outside `boxSetND e3 L` with `c_min ≤ γᵢ ≤ C_max`,
`‖∇γᵢ‖ ≤ M₁`, `‖qᵢ‖_∞ ≤ M₀` on `Q_L`, and ANY `0 < δ ≤ e⁻¹`:
`‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → H¹*} ≤ δ  ⇒  ‖γ₁ - γ₂‖_{L²(Q_L)} ≤ C · (log(1 / δ))^{-2/5}`! -/
theorem weakH1_calderon_C2_log_stability_3D {L c_min C_max M₁ M₀ δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x : R3, ‖fderiv ℝ γ₁ x‖ ≤ M₁)
    (hγ₂_grad : ∀ x : R3, ‖fderiv ℝ γ₂ x‖ ≤ M₁)
    (hq₁_bd : ∀ x ∈ boxSetND e3 L, ‖liouvillePotentialReal γ₁ x‖ ≤ M₀)
    (hq₂_bd : ∀ x ∈ boxSetND e3 L, ‖liouvillePotentialReal γ₂ x‖ ≤ M₀)
    (hout : ∀ x : R3, x ∉ boxSetND e3 L → γ₁ x = γ₂ x)
    (hdtn : HasWeakH1DtNBound hL hc_min hγ₁.continuous hγ₂.continuous hγ₁_bd hγ₂_bd δ) :
    Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      weakH1CalderonConstC2 L c_min C_max M₁ M₀ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hγ₁_bd 0).1.trans (hγ₁_bd 0).2)
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hlog_ge1 : 1 ≤ Real.log (1 / δ) := by
    have h1 : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      have h2 := mul_le_mul_of_nonneg_left hδ1 (Real.exp_pos 1).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    have h3 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h3
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  set A_exp : ℝ := 3 * L + 2
  have hA_ge2 : 2 ≤ A_exp := by dsimp only [A_exp]; linarith
  have hA_pos : 0 < A_exp := by linarith
  set s_min : ℝ := max 1 (4 * L * M₀ / Real.pi)
  have hs_min_ge1 : 1 ≤ s_min := le_max_left _ _
  set s : ℝ := Real.log (1 / δ) / (2 * A_exp)
  by_cases hs_case : s_min ≤ s
  · -- Asymptotic regime `s ≥ s_min`: invoke Section 2 + Section 3.1!
    have hs1 : 1 ≤ s := hs_min_ge1.trans hs_case
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hs_big : 2 * L * M₀ / Real.pi < s := by
      have h1 : 4 * L * M₀ / Real.pi ≤ s := (le_max_right _ _).trans hs_case
      by_cases hM0 : M₀ = 0
      · rw [hM0]; simp [hs_pos]
      · have hMp : 0 < M₀ := lt_of_le_of_ne hM₀ (Ne.symm hM0)
        have hpos2 : 0 < 2 * L * M₀ / Real.pi := by positivity
        have h4 : 4 * L * M₀ / Real.pi = 2 * (2 * L * M₀ / Real.pi) := by ring
        linarith
    set R_cut : ℝ := s ^ (2 / 5 : ℝ)
    have hR_pos : 0 < R_cut := Real.rpow_pos_of_pos hs_pos _
    have hR_le_s : R_cut ≤ s := by
      have h := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
      simpa using h
    -- Prove `δ * exp(A_exp * s) = √δ ≤ 1 / s`:
    have hexp_s : Real.exp (A_exp * s) = (Real.sqrt δ)⁻¹ := by
      have harg : A_exp * s = Real.log (1 / δ) * (1 / 2 : ℝ) := by
        dsimp only [s]; field_simp [hA_pos.ne']
      rw [harg, Real.exp_mul, Real.exp_log (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    have hsqrt_δ_le : Real.sqrt δ ≤ 1 / s := by
      have ht : A_exp * s ≤ Real.exp (A_exp * s) := by
        linarith [Real.add_one_le_exp (A_exp * s)]
      rw [hexp_s] at ht
      have hm := mul_le_mul_of_nonneg_right ht (Real.sqrt_pos.mpr hδ0).le
      rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hδ0).ne'] at hm
      rw [le_div_iff₀' hs_pos]
      nlinarith
    set K_γ : ℝ := 3 / c_min + 3 * M₁ ^ 2 / (2 * c_min ^ 3)
    set C_W : ℝ := K_γ * 2 * (10 * (L ^ 3 + 8 * L ^ 3) +
      8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (2 * M₀) ^ 2)
    set C_F : ℝ := 4 * C_W + 56 * L ^ 4 * M₀ ^ 2 / Real.pi
    have hC_W_nn : 0 ≤ C_W := by dsimp only [C_W, K_γ]; positivity
    have hC_F_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
    -- Boundary value and normal derivative agreement on `∂Q_L` from `hout`:
    have hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        γ₁ (boxPoint e3 j (L / 2) y) = γ₂ (boxPoint e3 j (L / 2) y) ∧
        γ₁ (boxPoint e3 j (-L / 2) y) = γ₂ (boxPoint e3 j (-L / 2) y) ∧
        dirDerivR e3 j γ₁ (boxPoint e3 j (L / 2) y) =
          dirDerivR e3 j γ₂ (boxPoint e3 j (L / 2) y) ∧
        dirDerivR e3 j γ₁ (boxPoint e3 j (-L / 2) y) =
          dirDerivR e3 j γ₂ (boxPoint e3 j (-L / 2) y) := fun j y _ =>
      bdry_eq_and_dirDerivR_eq_of_eq_outside hL (hγ₁.of_le (by norm_num))
        (hγ₂.of_le (by norm_num)) hout j y
    -- Fourier bound `≤ C_F / s` for all `‖ξ‖ ≤ R_cut`:
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) (-ξ)‖ ≤
          C_F / s := fun ξ hξ => by
      have hf := weakH1_dtn_to_fourier_bound_3D hL hc_min hM₁ hM₀ hδ0.le hs_pos hγ₁ hγ₂
        hγ₁_bd hγ₂_bd hγ₁_grad hγ₂_grad hq₁_bd hq₂_bd hbdry hdtn hs_big ξ
      dsimp only at hf
      set β := cgoBeta ξ s
      have h1s2 : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs1
      have hβ_le : β ≤ (3 / 2 : ℝ) * s := by
        have hξs : ‖ξ‖ ≤ s := hξ.trans hR_le_s
        have hsq : s ^ 2 + ‖ξ‖ ^ 2 / 4 ≤ ((3 / 2 : ℝ) * s) ^ 2 := by
          have hξ2 : ‖ξ‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξs 2
          calc s ^ 2 + ‖ξ‖ ^ 2 / 4 ≤ s ^ 2 + s ^ 2 / 4 := by linarith
            _ ≤ ((3 / 2 : ℝ) * s) ^ 2 := by
              have : ((3 / 2 : ℝ) * s) ^ 2 - (s ^ 2 + s ^ 2 / 4) = s ^ 2 := by ring
              linarith [sq_nonneg s]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hE_sq : (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 ≤ Real.exp (3 * L * s) := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hsq3 : Real.sqrt 3 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h3b : Real.sqrt 3 * β ≤ 2 * ((3 / 2 : ℝ) * s) :=
          mul_le_mul hsq3 hβ_le (cgoBeta_pos ξ hs_pos).le (by norm_num)
        have hm := mul_le_mul_of_nonneg_left h3b hL.le
        have h1 : (↑(2 : ℕ) : ℝ) * (Real.sqrt 3 * (L / 2) * β) = L * (Real.sqrt 3 * β) := by
          push_cast; ring
        have h2 : L * (2 * ((3 / 2 : ℝ) * s)) = 3 * L * s := by ring
        linarith
      have hpoly1 : 1 + 4 * β ^ 2 ≤ 10 * s ^ 2 := by
        have h1 : β ^ 2 ≤ ((3 / 2 : ℝ) * s) ^ 2 :=
          pow_le_pow_left₀ (cgoBeta_pos ξ hs_pos).le hβ_le 2
        have h2 : 4 * ((3 / 2 : ℝ) * s) ^ 2 = 9 * s ^ 2 := by ring
        linarith
      have hs2_exp : s ^ 2 ≤ Real.exp (2 * s) := by
        have h1 : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
        calc s ^ 2 ≤ (Real.exp s) ^ 2 := pow_le_pow_left₀ hs_pos.le h1 2
          _ = Real.exp (2 * s) := by rw [← Real.exp_nat_mul]; norm_num
      have hW_sq : (Real.sqrt (K_γ * (2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 *
            ((1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
              (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M₀ * 2) ^ 2)))) ^ 2 ≤
          C_W * Real.exp (A_exp * s) := by
        rw [Real.sq_sqrt (by dsimp only [K_γ]; positivity)]
        have hinv : 1 / (2 * s) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        have hinner : (1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
              (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M₀ * 2) ^ 2 ≤
            (10 * (L ^ 3 + 8 * L ^ 3) +
              8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (2 * M₀) ^ 2) * s ^ 2 := by
          have ht1 : (1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) ≤
              10 * (L ^ 3 + 8 * L ^ 3) * s ^ 2 := by
            have hL9 : L ^ 3 + (2 * L) ^ 3 * 1 ^ 2 = L ^ 3 + 8 * L ^ 3 := by ring
            rw [hL9]
            have hm := mul_le_mul_of_nonneg_right hpoly1
              (by positivity : 0 ≤ L ^ 3 + 8 * L ^ 3)
            linarith
          have ht2 : (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M₀ * 2) ^ 2 ≤
              8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (2 * M₀) ^ 2 * s ^ 2 := by
            have h2L : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
            have h2M : (M₀ * 2) ^ 2 = (2 * M₀) ^ 2 := by ring
            have hsq : (2 * L + 1 / (2 * s)) ^ 2 ≤ (2 * L + 1 / 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hbase : 8 * L ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (2 * M₀) ^ 2 ≤
                8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (2 * M₀) ^ 2 := by gcongr
            rw [h2L, h2M]
            exact hbase.trans (le_mul_of_one_le_right (by positivity) h1s2)
          linarith
        have hK_nn : 0 ≤ K_γ := by dsimp only [K_γ]; positivity
        calc K_γ * (2 * (Real.exp (Real.sqrt 3 * (L / 2) * β)) ^ 2 *
                ((1 + 4 * β ^ 2) * (L ^ 3 + (2 * L) ^ 3 * 1 ^ 2) +
                  (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (M₀ * 2) ^ 2))
            ≤ K_γ * (2 * Real.exp (3 * L * s) *
                ((10 * (L ^ 3 + 8 * L ^ 3) +
                  8 * L ^ 3 * (2 * L + 1 / 2) ^ 2 * (2 * M₀) ^ 2) * s ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_left hE_sq zero_le_two) hinner
                  (by positivity) (by positivity)) hK_nn
          _ = C_W * (Real.exp (3 * L * s) * s ^ 2) := by dsimp only [C_W]; ring
          _ ≤ C_W * (Real.exp (3 * L * s) * Real.exp (2 * s)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hs2_exp (Real.exp_pos _).le) hC_W_nn
          _ = C_W * Real.exp (A_exp * s) := by
              rw [← Real.exp_add]; congr 2; dsimp only [A_exp]; ring
      have hδW : 4 * δ * (C_W * Real.exp (A_exp * s)) ≤ 4 * C_W / s := by
        rw [hexp_s]
        have hds : δ * (Real.sqrt δ)⁻¹ = Real.sqrt δ := by
          have hsq := Real.sq_sqrt hδ0.le
          field_simp [(Real.sqrt_pos.mpr hδ0).ne']
          linarith
        calc 4 * δ * (C_W * (Real.sqrt δ)⁻¹)
            = 4 * C_W * (δ * (Real.sqrt δ)⁻¹) := by ring
          _ = 4 * C_W * Real.sqrt δ := by rw [hds]
          _ ≤ 4 * C_W * (1 / s) := mul_le_mul_of_nonneg_left hsqrt_δ_le (by positivity)
          _ = 4 * C_W / s := by ring
      calc ‖boxFourier3D L
            (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) (-ξ)‖
          ≤ 4 * δ * (C_W * Real.exp (A_exp * s)) + 56 * L ^ 4 * M₀ ^ 2 / (Real.pi * s) := by
            have hm := mul_le_mul_of_nonneg_left hW_sq (by positivity : 0 ≤ 4 * δ)
            linarith
        _ ≤ 4 * C_W / s + 56 * L ^ 4 * M₀ ^ 2 / (Real.pi * s) := by linarith
        _ = C_F / s := by dsimp only [C_F]; ring
    -- Apply `liouville_H_minus_1_to_cond_L2_3D` with `R_cut = s^(2/5)` and `ε_R = C_F / s`:
    have hL2 := liouville_H_minus_1_to_cond_L2_3D hL hc_min hM₁ hM₀ hR_pos (by positivity)
      hγ₁ hγ₂ hγ₁_bd hγ₂_bd hγ₁_grad hγ₂_grad hq₁_bd hq₂_bd hout hlow
    have hpow1 : R_cut ^ (3 / 2 : ℝ) * (C_F / s) = C_F * s ^ (-(2 / 5 : ℝ)) := by
      dsimp only [R_cut]
      rw [← Real.rpow_mul hs_pos.le, show (2 / 5 : ℝ) * (3 / 2 : ℝ) = 3 / 5 by norm_num,
        show C_F / s = C_F * s⁻¹ from div_eq_mul_inv C_F s, ← Real.rpow_neg_one s]
      calc s ^ (3 / 5 : ℝ) * (C_F * s ^ (-1 : ℝ))
          = C_F * (s ^ (3 / 5 : ℝ) * s ^ (-1 : ℝ)) := by ring
        _ = C_F * s ^ ((3 / 5 : ℝ) + (-1 : ℝ)) := by rw [← Real.rpow_add hs_pos]
        _ = C_F * s ^ (-(2 / 5 : ℝ)) := by norm_num
    have hpow2 : 1 / R_cut = s ^ (-(2 / 5 : ℝ)) := by
      dsimp only [R_cut]; rw [one_div, ← Real.rpow_neg hs_pos.le]
    have hs_rpow : s ^ (-(2 / 5 : ℝ)) =
        (2 * A_exp) ^ (2 / 5 : ℝ) * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
      dsimp only [s]
      rw [Real.div_rpow hlog_pos.le (by positivity), div_eq_mul_inv,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * A_exp), inv_inv, mul_comm]
    have hC_main_le : (2 * C_max * L / (Real.sqrt 12 * c_min)) *
        (C_max * L / (Real.sqrt 12 * Real.pi ^ (3 / 2 : ℝ)) * C_F +
          Real.sqrt (2 * C_max ^ 2 + L ^ 2 * (M₁ * C_max / c_min) ^ 2 / 2) *
            (2 * M₀ * Real.sqrt (L ^ 3))) * (2 * A_exp) ^ (2 / 5 : ℝ) ≤
        weakH1CalderonConstC2 L c_min C_max M₁ M₀ :=
      le_max_left _ _
    calc Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2)
        ≤ (2 * C_max * L / (Real.sqrt 12 * c_min)) *
            (C_max * L / (Real.sqrt 12 * Real.pi ^ (3 / 2 : ℝ)) *
              (R_cut ^ (3 / 2 : ℝ) * (C_F / s)) +
              Real.sqrt (2 * C_max ^ 2 + L ^ 2 * (M₁ * C_max / c_min) ^ 2 / 2) *
                (2 * M₀ * Real.sqrt (L ^ 3)) * (1 / R_cut)) := by
          dsimp only at hL2; convert hL2 using 2; ring
      _ = (2 * C_max * L / (Real.sqrt 12 * c_min)) *
            (C_max * L / (Real.sqrt 12 * Real.pi ^ (3 / 2 : ℝ)) * C_F +
              Real.sqrt (2 * C_max ^ 2 + L ^ 2 * (M₁ * C_max / c_min) ^ 2 / 2) *
                (2 * M₀ * Real.sqrt (L ^ 3))) * s ^ (-(2 / 5 : ℝ)) := by
          rw [hpow1, hpow2]; ring
      _ = ((2 * C_max * L / (Real.sqrt 12 * c_min)) *
            (C_max * L / (Real.sqrt 12 * Real.pi ^ (3 / 2 : ℝ)) * C_F +
              Real.sqrt (2 * C_max ^ 2 + L ^ 2 * (M₁ * C_max / c_min) ^ 2 / 2) *
                (2 * M₀ * Real.sqrt (L ^ 3))) * (2 * A_exp) ^ (2 / 5 : ℝ)) *
            (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
          rw [hs_rpow]; ring
      _ ≤ weakH1CalderonConstC2 L c_min C_max M₁ M₀ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_main_le (Real.rpow_nonneg hlog_pos.le _)
  · -- Non-asymptotic regime `s < s_min`, i.e., `log(1/δ) < 2 * A_exp * s_min`:
    push Not at hs_case
    have hlog_lt : Real.log (1 / δ) ≤ 2 * A_exp * s_min := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * A_exp)).mp hs_case
      linarith
    have htriv_L2 : Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        C_max * Real.sqrt (L ^ 3) := by
      have hvol : ∫ _x in boxSetND e3 L, C_max ^ 2 = C_max ^ 2 * L ^ 3 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND e3 hL,
          ENNReal.toReal_ofReal (by positivity)]; ring
      have hint_le : ∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2 ≤ C_max ^ 2 * L ^ 3 := by
        rw [← hvol]
        refine setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR e3 L ((hγ₁.continuous.sub hγ₂.continuous).pow 2))
          (integrableOn_boxSetND_of_continuousR e3 L (f := fun _ => C_max ^ 2) continuous_const)
          hX fun x _ => ?_
        have hd : |γ₁ x - γ₂ x| ≤ C_max := by
          rw [abs_le]
          constructor <;> linarith [(hγ₁_bd x).1, (hγ₁_bd x).2, (hγ₂_bd x).1, (hγ₂_bd x).2]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
        rwa [sq_abs] at hsq
      calc Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2)
          ≤ Real.sqrt (C_max ^ 2 * L ^ 3) := Real.sqrt_le_sqrt hint_le
        _ = C_max * Real.sqrt (L ^ 3) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le]
    have h1_le : 1 ≤ (2 * A_exp * s_min) ^ (2 / 5 : ℝ) * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
      rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlog_pos _)]
      exact Real.rpow_le_rpow hlog_pos.le hlog_lt (by norm_num)
    have hC_triv_le : C_max * Real.sqrt (L ^ 3) * (2 * A_exp * s_min) ^ (2 / 5 : ℝ) ≤
        weakH1CalderonConstC2 L c_min C_max M₁ M₀ :=
      le_max_right _ _
    calc Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2)
        ≤ C_max * Real.sqrt (L ^ 3) * 1 := by linarith
      _ ≤ C_max * Real.sqrt (L ^ 3) *
            ((2 * A_exp * s_min) ^ (2 / 5 : ℝ) * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (C_max * Real.sqrt (L ^ 3) * (2 * A_exp * s_min) ^ (2 / 5 : ℝ)) *
            (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by ring
      _ ≤ weakH1CalderonConstC2 L c_min C_max M₁ M₀ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_triv_le (Real.rpow_nonneg hlog_pos.le _)

/-- `mollify3D h γ x = γ₀` when `γ = γ₀` outside `closedBall 0 R₀` and `‖x‖ > R₀ + √3 h`. -/
lemma mollify3D_eq_const_of_outside_ball {h R₀ γ₀ : ℝ} (hh : 0 < h)
    {γ : R3 → ℝ} (hγ_out : ∀ z : R3, z ∉ Metric.closedBall (0 : R3) R₀ → γ z = γ₀)
    {x : R3} (hx : R₀ + Real.sqrt 3 * h < ‖x‖) :
    mollify3D h γ x = γ₀ := by
  unfold mollify3D
  have hcongr : (fun y : R3 => polyMollifier3D h y * γ (x - y)) =
      fun y : R3 => polyMollifier3D h y * γ₀ := funext fun y => by
    by_cases hy : Real.sqrt 3 * h < ‖y‖
    · rw [polyMollifier3D_eq_zero_of_norm_gt hh hy, zero_mul, zero_mul]
    · push Not at hy
      have hnot : x - y ∉ Metric.closedBall (0 : R3) R₀ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le]
        have htri := norm_sub_norm_le x y
        linarith
      rw [hγ_out (x - y) hnot]
  rw [hcongr, integral_mul_const, integral_polyMollifier3D_eq_one hh, one_mul]

/-- Helper: uniform `C^{1,1}` mollification properties (uniform `C²`, uniform `‖∇γ_h‖ ≤ √3 M₁`,
and **uniform-in-`h`** Liouville potential bound `‖q_h‖_∞ ≤ M₀_C11`!). -/
lemma mollify3D_C11_uniform_bounds {h c_min C_max M₁ L₁ : ℝ}
    (hh : 0 < h) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hγ_bd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hγ_grad : ∀ x : R3, ‖fderiv ℝ γ x‖ ≤ M₁)
    (hγ_lip : ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖) :
    ContDiff ℝ 2 (mollify3D h γ) ∧
    (∀ x : R3, c_min ≤ mollify3D h γ x ∧ mollify3D h γ x ≤ C_max) ∧
    (∀ x : R3, ‖fderiv ℝ (mollify3D h γ) x‖ ≤ Real.sqrt 3 * M₁) ∧
    (∀ x : R3, ‖liouvillePotentialReal (mollify3D h γ) x‖ ≤
      3 * ((35 * Real.sqrt 3 * L₁) / (32 * c_min) + M₁ ^ 2 / (4 * c_min ^ 2))) ∧
    (∀ x : R3, |mollify3D h γ x - γ x| ≤ M₁ * (Real.sqrt 3 * h)) := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hγ_bd 0).1.trans (hγ_bd 0).2)
  have hγ_abs : ∀ z : R3, |γ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hγ_bd z).1], (hγ_bd z).2⟩
  have hsplit := unrestricted_C1_alpha_grad_split (α := 1) hh zero_lt_one hL₁ hC_pos.le hM₁
    hγ hγ_abs hγ_grad (fun x y => by simpa [Real.rpow_one] using hγ_lip x y)
  have hm_bd : ∀ x : R3, c_min ≤ mollify3D h γ x ∧ mollify3D h γ x ≤ C_max := fun x =>
    mollify3D_bounds hh hγ.continuous.aestronglyMeasurable hγ_bd x
  have hm_pos : ∀ x : R3, 0 < mollify3D h γ x := fun x => lt_of_lt_of_le hc_min (hm_bd x).1
  have hdj_le : ∀ (j : Fin 3) (x : R3), |fderiv ℝ (mollify3D h γ) x (b3 j)| ≤ M₁ := fun j x => by
    rw [fderiv_mollify3D_comm_C1 hh hC_pos.le hM₁ hγ hγ_abs hγ_grad j x]
    have hcont : Continuous (fun z => fderiv ℝ γ z (b3 j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hγ.continuous_fderiv one_ne_zero)
    have hbd_j : ∀ z : R3, -M₁ ≤ fderiv ℝ γ z (b3 j) ∧ fderiv ℝ γ z (b3 j) ≤ M₁ := fun z => by
      have habs : |fderiv ℝ γ z (b3 j)| ≤ M₁ := by
        calc |fderiv ℝ γ z (b3 j)| = ‖fderiv ℝ γ z (b3 j)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ γ z‖ * ‖b3 j‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ γ z‖ := by rw [b3.orthonormal.1 j, mul_one]
          _ ≤ M₁ := hγ_grad z
      exact abs_le.mp habs
    have hmb := mollify3D_bounds hh hcont.aestronglyMeasurable hbd_j x
    exact abs_le.mpr hmb
  have hgrad_m : ∀ x : R3, ‖fderiv ℝ (mollify3D h γ) x‖ ≤ Real.sqrt 3 * M₁ := fun x => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv_exp : v = ∑ j : Fin 3, ⟪b3 j, v⟫ • b3 j := (b3.sum_repr' v).symm
    have hval : fderiv ℝ (mollify3D h γ) x v =
        ∑ j : Fin 3, ⟪b3 j, v⟫ * fderiv ℝ (mollify3D h γ) x (b3 j) := by
      conv_lhs => rw [hv_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    rw [Real.norm_eq_abs, hval]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin 3 => ⟪b3 j, v⟫) (fun j : Fin 3 => fderiv ℝ (mollify3D h γ) x (b3 j))
    have hv_sq : ∑ j : Fin 3, ⟪b3 j, v⟫ ^ 2 = ‖v‖ ^ 2 := by
      have hp := b3.sum_sq_norm_inner_right v
      simpa only [Real.norm_eq_abs, sq_abs] using hp
    have hd_sq : ∑ j : Fin 3, (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 ≤ 3 * M₁ ^ 2 := by
      calc ∑ j : Fin 3, (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2
          ≤ ∑ _j : Fin 3, M₁ ^ 2 := Finset.sum_le_sum fun j _ => by
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hdj_le j x) 2
            rwa [sq_abs] at h1
        _ = 3 * M₁ ^ 2 := by simp
    rw [hv_sq] at hcs
    have hsq : |∑ j : Fin 3, ⟪b3 j, v⟫ * fderiv ℝ (mollify3D h γ) x (b3 j)| ^ 2 ≤
        (Real.sqrt 3 * M₁ * ‖v‖) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left hd_sq (sq_nonneg ‖v‖)
      linarith
    nlinarith [abs_nonneg (∑ j : Fin 3, ⟪b3 j, v⟫ * fderiv ℝ (mollify3D h γ) x (b3 j)),
      show 0 ≤ Real.sqrt 3 * M₁ * ‖v‖ by positivity]
  have hq_m : ∀ x : R3, ‖liouvillePotentialReal (mollify3D h γ) x‖ ≤
      3 * ((35 * Real.sqrt 3 * L₁) / (32 * c_min) + M₁ ^ 2 / (4 * c_min ^ 2)) := fun x => by
    rw [liouvillePotentialReal_eq_sum_derivs hsplit.1 hm_pos x, Complex.norm_real, Real.norm_eq_abs]
    have hterm : ∀ j : Fin 3,
        |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) / (2 * mollify3D h γ x) -
          (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)| ≤
        (35 * Real.sqrt 3 * L₁) / (32 * c_min) + M₁ ^ 2 / (4 * c_min ^ 2) := fun j => by
      have hd2 : |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j)| ≤
          (35 / 16 : ℝ) * L₁ * Real.sqrt 3 := by
        simpa [sub_self, Real.rpow_zero, Real.rpow_one] using hsplit.2.2 j x
      have hgx : c_min ≤ mollify3D h γ x := (hm_bd x).1
      have h1 : |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) /
            (2 * mollify3D h γ x)| ≤ (35 * Real.sqrt 3 * L₁) / (32 * c_min) := by
        rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hm_pos x))]
        calc |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j)| /
              (2 * mollify3D h γ x)
            ≤ ((35 / 16 : ℝ) * L₁ * Real.sqrt 3) / (2 * c_min) :=
              div_le_div₀ (by positivity) hd2 (by positivity) (by linarith)
          _ = (35 * Real.sqrt 3 * L₁) / (32 * c_min) := by ring
      have h2 : |(fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)| ≤
          M₁ ^ 2 / (4 * c_min ^ 2) := by
        rw [abs_of_nonneg (by positivity)]
        have hsq : (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 ≤ M₁ ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg _) (hdj_le j x) 2; rwa [sq_abs] at h
        exact div_le_div₀ (by positivity) hsq (by positivity) (by gcongr)
      linarith [abs_sub
        (fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) / (2 * mollify3D h γ x))
        ((fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2))]
    calc |∑ j : Fin 3, (fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) /
            (2 * mollify3D h γ x) -
            (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2))|
        ≤ ∑ j : Fin 3, |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) /
            (2 * mollify3D h γ x) -
            (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, ((35 * Real.sqrt 3 * L₁) / (32 * c_min) + M₁ ^ 2 / (4 * c_min ^ 2)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 3 * ((35 * Real.sqrt 3 * L₁) / (32 * c_min) + M₁ ^ 2 / (4 * c_min ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hsub_m : ∀ x : R3, |mollify3D h γ x - γ x| ≤ M₁ * (Real.sqrt 3 * h) := fun x => by
    have hlip_γ : ∀ u v : R3, |γ u - γ v| ≤ M₁ * ‖u - v‖ ^ (1 : ℝ) := fun u v => by
      rw [Real.rpow_one]
      have hconv : Convex ℝ (Set.univ : Set R3) := convex_univ
      have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le (f := γ)
        (fun z _ => hγ.differentiable one_ne_zero z) (fun z _ => hγ_grad z) (Set.mem_univ v)
        (Set.mem_univ u)
      simpa [Real.norm_eq_abs] using hmv
    simpa [Real.rpow_one] using
      abs_mollify3D_sub_le_holder hh zero_lt_one hM₁ hγ.continuous.aestronglyMeasurable hlip_γ x
  exact ⟨hsplit.1, hm_bd, hgrad_m, hq_m, hsub_m⟩

/-- Explicit closed-form stability constant for rough `C^{1,1}` 3D conductivities. -/
noncomputable def weakH1CalderonConstC11 (L c_min C_max M₁ L₁ : ℝ) : ℝ :=
  let M₀_11 := 3 * ((35 * Real.sqrt 3 * L₁) / (32 * c_min) + M₁ ^ 2 / (4 * c_min ^ 2))
  let C_pert := 1 + 2 * Real.sqrt 3 * M₁ * (C_max / c_min) ^ 2
  let C_2 := weakH1CalderonConstC2 L c_min C_max (Real.sqrt 3 * M₁) M₀_11
  let C_main := 2 ^ (2 / 5 : ℝ) * C_2 + 2 * Real.sqrt 3 * M₁ * Real.sqrt (L ^ 3)
  let C_triv := C_max * Real.sqrt (L ^ 3) *
    (max 1 (2 * Real.log (C_pert * Real.exp 1))) ^ (2 / 5 : ℝ)
  max C_main C_triv

/-- **MAIN THEOREM 2 (End-to-End Unconditional Weak `H¹(Q_L)` Explicit `O((log(1/δ))^{-2/5})`
Stability for ROUGH `C^{1,1}` (Non-`C²`!) 3D Conductivities):**
for ANY two rough `C^{1,1}` conductivities `γ₁, γ₂` (ONLY `ContDiff ℝ 1`, NOT `ContDiff ℝ 2`!)
agreeing with background constant `γ₀` outside `closedBall 0 R₀` (`R₀ < L / 2`), and ANY
`0 < δ ≤ e⁻¹`:
`‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → H¹*} ≤ δ  ⇒  ‖γ₁ - γ₂‖_{L²(Q_L)} ≤ C · (log(1 / δ))^{-2/5}`! -/
theorem weakH1_calderon_rough_C11_log_stability_3D {L R₀ γ₀ c_min C_max M₁ L₁ δ : ℝ}
    (hL : 0 < L) (hR₀ : R₀ < L / 2) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x : R3, ‖fderiv ℝ γ₁ x‖ ≤ M₁)
    (hγ₂_grad : ∀ x : R3, ‖fderiv ℝ γ₂ x‖ ≤ M₁)
    (hγ₁_lip : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖)
    (hγ₂_lip : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖)
    (hγ₁_out : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R₀ → γ₁ x = γ₀)
    (hγ₂_out : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R₀ → γ₂ x = γ₀)
    (hdtn : HasWeakH1DtNBound hL hc_min hγ₁.continuous hγ₂.continuous hγ₁_bd hγ₂_bd δ) :
    Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      weakH1CalderonConstC11 L c_min C_max M₁ L₁ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hγ₁_bd 0).1.trans (hγ₁_bd 0).2)
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hlog_ge1 : 1 ≤ Real.log (1 / δ) := by
    have h1 : Real.exp 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      have h2 := mul_le_mul_of_nonneg_left hδ1 (Real.exp_pos 1).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    have h3 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h3
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  set C_pert : ℝ := 1 + 2 * Real.sqrt 3 * M₁ * (C_max / c_min) ^ 2
  have hCp_ge1 : 1 ≤ C_pert := by
    dsimp only [C_pert]
    linarith [show 0 ≤ 2 * Real.sqrt 3 * M₁ * (C_max / c_min) ^ 2 by positivity]
  have hCp_pos : 0 < C_pert := lt_of_lt_of_le zero_lt_one hCp_ge1
  set δ' : ℝ := C_pert * δ
  have hδ'0 : 0 < δ' := mul_pos hCp_pos hδ0
  by_cases hregime : 2 * Real.log (C_pert * Real.exp 1) ≤ Real.log (1 / δ)
  · -- Asymptotic regime: `δ' ≤ exp(-1)` AND `log(1/δ') ≥ (1/2) log(1/δ)`!
    have hlog_C : 0 ≤ Real.log C_pert := Real.log_nonneg hCp_ge1
    have hlog_Ce : Real.log (C_pert * Real.exp 1) = Real.log C_pert + 1 := by
      rw [Real.log_mul hCp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    have hlog_δ' : (1 / 2 : ℝ) * Real.log (1 / δ) ≤ Real.log (1 / δ') := by
      have heq : Real.log (1 / δ') = Real.log (1 / δ) - Real.log C_pert := by
        dsimp only [δ']
        rw [show (1 : ℝ) / (C_pert * δ) = (1 / δ) / C_pert by field_simp [hCp_pos.ne', hδ0.ne'],
          Real.log_div (by positivity) hCp_pos.ne']
      rw [hlog_Ce] at hregime
      rw [heq]
      linarith
    have hδ'1 : δ' ≤ Real.exp (-1) := by
      have h1 : 1 ≤ Real.log (1 / δ') := by
        have : 1 ≤ Real.log (C_pert * Real.exp 1) := by rw [hlog_Ce]; linarith
        linarith
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hδ'0).mp h2) (Real.exp_pos (-1)).le
      have h4 : Real.exp (-1) * (Real.exp 1 * δ') = δ' := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    set h : ℝ := min δ ((L / 2 - R₀) / (2 * Real.sqrt 3))
    have hh_pos : 0 < h := lt_min hδ0 (by positivity)
    have hh_le_δ : h ≤ δ := min_le_left _ _
    have hh_collar : Real.sqrt 3 * h < L / 2 - R₀ := by
      have h1 : h ≤ (L / 2 - R₀) / (2 * Real.sqrt 3) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).le
      have h3 : Real.sqrt 3 * ((L / 2 - R₀) / (2 * Real.sqrt 3)) = (L / 2 - R₀) / 2 := by
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      linarith
    set γ₁h := mollify3D h γ₁
    set γ₂h := mollify3D h γ₂
    have hU1 := mollify3D_C11_uniform_bounds hh_pos hc_min hM₁ hL₁ hγ₁ hγ₁_bd hγ₁_grad hγ₁_lip
    have hU2 := mollify3D_C11_uniform_bounds hh_pos hc_min hM₁ hL₁ hγ₂ hγ₂_bd hγ₂_grad hγ₂_lip
    -- Exact agreement `γ₁h = γ₀ = γ₂h` outside `boxSetND e3 L`:
    have hout_h : ∀ x : R3, x ∉ boxSetND e3 L → γ₁h x = γ₂h x := fun x hx => by
      have hnorm : L / 2 ≤ ‖x‖ := by
        by_contra hlt
        push Not at hlt
        apply hx
        intro j
        have habs : |⟪e3 j, x⟫| < L / 2 := by
          calc |⟪e3 j, x⟫| ≤ ‖e3 j‖ * ‖x‖ := abs_real_inner_le_norm (e3 j) x
            _ = ‖x‖ := by rw [e3.orthonormal.1 j, one_mul]
            _ < L / 2 := hlt
        obtain ⟨h1, h2⟩ := abs_lt.mp habs
        exact ⟨by linarith, h2.le⟩
      have hgt : R₀ + Real.sqrt 3 * h < ‖x‖ := by linarith
      dsimp only [γ₁h, γ₂h]
      rw [mollify3D_eq_const_of_outside_ball hh_pos hγ₁_out hgt,
        mollify3D_eq_const_of_outside_ball hh_pos hγ₂_out hgt]
    -- Weak `H¹` DtN bound `≤ δ'` for `(γ₁h, γ₂h)` via `weakIsoDtN_perturb_sup_H1`:
    have hdtn_h : HasWeakH1DtNBound hL hc_min hU1.1.continuous hU2.1.continuous
        hU1.2.1 hU2.2.1 δ' := by
      have hp1 := weakIsoDtN_perturb_sup_H1 hL hc_min (by positivity : 0 ≤ M₁ * (Real.sqrt 3 * h))
        hU1.1.continuous hγ₁.continuous hU1.2.1 hγ₁_bd hU1.2.2.2.2
      have hp2 := weakIsoDtN_perturb_sup_H1 hL hc_min (by positivity : 0 ≤ M₁ * (Real.sqrt 3 * h))
        hγ₂.continuous hU2.1.continuous hγ₂_bd hU2.2.1 (fun x => by
          rw [abs_sub_comm]; exact hU2.2.2.2.2 x)
      intro g h_fn
      have htri : |weakIsoDtN hL hc_min hU1.1.continuous hU1.2.1 g h_fn -
            weakIsoDtN hL hc_min hU2.1.continuous hU2.2.1 g h_fn| ≤
          |weakIsoDtN hL hc_min hU1.1.continuous hU1.2.1 g h_fn -
            weakIsoDtN hL hc_min hγ₁.continuous hγ₁_bd g h_fn| +
          |weakIsoDtN hL hc_min hγ₁.continuous hγ₁_bd g h_fn -
            weakIsoDtN hL hc_min hγ₂.continuous hγ₂_bd g h_fn| +
          |weakIsoDtN hL hc_min hγ₂.continuous hγ₂_bd g h_fn -
            weakIsoDtN hL hc_min hU2.1.continuous hU2.2.1 g h_fn| := by
        have h1 := abs_sub_le
          (weakIsoDtN hL hc_min hU1.1.continuous hU1.2.1 g h_fn)
          (weakIsoDtN hL hc_min hγ₁.continuous hγ₁_bd g h_fn)
          (weakIsoDtN hL hc_min hU2.1.continuous hU2.2.1 g h_fn)
        have h2 := abs_sub_le
          (weakIsoDtN hL hc_min hγ₁.continuous hγ₁_bd g h_fn)
          (weakIsoDtN hL hc_min hγ₂.continuous hγ₂_bd g h_fn)
          (weakIsoDtN hL hc_min hU2.1.continuous hU2.2.1 g h_fn)
        linarith
      have hb1 := hp1 g h_fn
      have hb2 := hdtn g h_fn
      have hb3 := hp2 g h_fn
      have hcoef : 2 * (M₁ * (Real.sqrt 3 * h) * (C_max / c_min) ^ 2) + δ ≤ δ' := by
        dsimp only [δ', C_pert]
        have hm := mul_le_mul_of_nonneg_left hh_le_δ
          (show 0 ≤ 2 * Real.sqrt 3 * M₁ * (C_max / c_min) ^ 2 by positivity)
        linarith
      have hnn : 0 ≤ ‖g‖ * ‖h_fn‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsum : (M₁ * (Real.sqrt 3 * h) * (C_max / c_min) ^ 2) * ‖g‖ * ‖h_fn‖ +
          δ * ‖g‖ * ‖h_fn‖ + (M₁ * (Real.sqrt 3 * h) * (C_max / c_min) ^ 2) * ‖g‖ * ‖h_fn‖ ≤
          δ' * ‖g‖ * ‖h_fn‖ := by
        have hrew := mul_le_mul_of_nonneg_right hcoef hnn
        linarith
      linarith
    -- Invoke Theorem 1 (`weakH1_calderon_C2_log_stability_3D`) on `(γ₁h, γ₂h)`:
    set M₀_11 := 3 * ((35 * Real.sqrt 3 * L₁) / (32 * c_min) + M₁ ^ 2 / (4 * c_min ^ 2))
    have hC2 := weakH1_calderon_C2_log_stability_3D hL hc_min (by positivity : 0 ≤ Real.sqrt 3 * M₁)
      (by dsimp only [M₀_11]; positivity) hδ'0 hδ'1 hU1.1 hU2.1 hU1.2.1 hU2.2.1 hU1.2.2.1 hU2.2.2.1
      (fun x _ => hU1.2.2.2.1 x) (fun x _ => hU2.2.2.2.1 x) hout_h hdtn_h
    -- Convert `(log(1/δ'))^{-2/5} ≤ 2^{2/5} (log(1/δ))^{-2/5}`:
    have hrpow_cmp : (Real.log (1 / δ')) ^ (-(2 / 5 : ℝ)) ≤
        2 ^ (2 / 5 : ℝ) * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
      have hlog'p : 0 < Real.log (1 / δ') := lt_of_lt_of_le (by positivity) hlog_δ'
      rw [Real.rpow_neg hlog'p.le, Real.rpow_neg hlog_pos.le]
      have h1 := Real.rpow_le_rpow (by positivity) hlog_δ' (by norm_num : (0 : ℝ) ≤ 2 / 5)
      rw [Real.mul_rpow (by norm_num) hlog_pos.le, one_div, Real.inv_rpow (by norm_num)] at h1
      have h2 := inv_anti₀ (by positivity) h1
      rw [mul_inv, inv_inv] at h2
      exact h2
    -- Triangle inequality in `L²(Q_L)` from `γᵢ` to `γᵢh` via `|γᵢ - γᵢh| ≤ M₁ √3 δ`:
    have hL2_tri : Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        Real.sqrt (∫ x in boxSetND e3 L, (γ₁h x - γ₂h x) ^ 2) +
          2 * Real.sqrt 3 * M₁ * Real.sqrt (L ^ 3) * δ := by
      -- Minkowski via Cauchy–Schwarz: `√(∫ (a+b)²) ≤ √(∫ a²) + √(∫ b²)`!
      set a : R3 → ℝ := fun x => γ₁h x - γ₂h x
      set b : R3 → ℝ := fun x => (γ₁ x - γ₁h x) - (γ₂ x - γ₂h x)
      have ha_c : Continuous a := hU1.1.continuous.sub hU2.1.continuous
      have hb_c : Continuous b :=
        (hγ₁.continuous.sub hU1.1.continuous).sub (hγ₂.continuous.sub hU2.1.continuous)
      have hab : (fun x => (γ₁ x - γ₂ x) ^ 2) = fun x => (a x + b x) ^ 2 :=
        funext fun x => by dsimp only [a, b]; ring
      have hcs := sq_integral_mul_le_boxSetND e3 L ha_c.abs hb_c.abs
      have hprod : ∫ x in boxSetND e3 L, a x * b x ≤
          Real.sqrt (∫ x in boxSetND e3 L, a x ^ 2) *
            Real.sqrt (∫ x in boxSetND e3 L, b x ^ 2) := by
        have hle_abs : ∫ x in boxSetND e3 L, a x * b x ≤ ∫ x in boxSetND e3 L, |a x| * |b x| :=
          setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L (ha_c.mul hb_c))
            (integrableOn_boxSetND_of_continuousR e3 L (ha_c.abs.mul hb_c.abs)) hX fun x _ => by
            rw [← abs_mul]; exact le_abs_self _
        have hnn : 0 ≤ ∫ x in boxSetND e3 L, |a x| * |b x| :=
          setIntegral_nonneg hX fun _ _ => by positivity
        have hsq_abs : (∫ x in boxSetND e3 L, |a x| * |b x|) ≤
            Real.sqrt (∫ x in boxSetND e3 L, a x ^ 2) *
              Real.sqrt (∫ x in boxSetND e3 L, b x ^ 2) := by
          simp only [sq_abs] at hcs
          rw [← Real.sqrt_mul (setIntegral_nonneg hX fun _ _ => sq_nonneg _), ← Real.sqrt_sq hnn]
          exact Real.sqrt_le_sqrt hcs
        exact hle_abs.trans hsq_abs
      have hmink : Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2) ≤
          Real.sqrt (∫ x in boxSetND e3 L, a x ^ 2) +
            Real.sqrt (∫ x in boxSetND e3 L, b x ^ 2) := by
        rw [hab]
        have hexp : ∫ x in boxSetND e3 L, (a x + b x) ^ 2 =
            (∫ x in boxSetND e3 L, a x ^ 2) + 2 * (∫ x in boxSetND e3 L, a x * b x) +
              ∫ x in boxSetND e3 L, b x ^ 2 := by
          have hf : (fun x => (a x + b x) ^ 2) = fun x => (a x ^ 2 + 2 * (a x * b x)) + b x ^ 2 :=
            funext fun x => by ring
          have hIa2 : IntegrableOn (fun x => a x ^ 2) (boxSetND e3 L) volume :=
            integrableOn_boxSetND_of_continuousR e3 L (ha_c.pow 2)
          have hI2ab : IntegrableOn (fun x => 2 * (a x * b x)) (boxSetND e3 L) volume :=
            integrableOn_boxSetND_of_continuousR e3 L (continuous_const.mul (ha_c.mul hb_c))
          have hI12 : IntegrableOn (fun x => a x ^ 2 + 2 * (a x * b x)) (boxSetND e3 L) volume :=
            hIa2.add hI2ab
          have hIb2 : IntegrableOn (fun x => b x ^ 2) (boxSetND e3 L) volume :=
            integrableOn_boxSetND_of_continuousR e3 L (hb_c.pow 2)
          rw [hf, integral_add hI12 hIb2, integral_add hIa2 hI2ab, integral_const_mul]
        rw [hexp]
        have hsq_le : (∫ x in boxSetND e3 L, a x ^ 2) + 2 * (∫ x in boxSetND e3 L, a x * b x) +
              (∫ x in boxSetND e3 L, b x ^ 2) ≤
            (Real.sqrt (∫ x in boxSetND e3 L, a x ^ 2) +
              Real.sqrt (∫ x in boxSetND e3 L, b x ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (setIntegral_nonneg hX fun _ _ => sq_nonneg _),
            Real.sq_sqrt (setIntegral_nonneg hX fun _ _ => sq_nonneg _)]
          linarith
        exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
      have hb_le : Real.sqrt (∫ x in boxSetND e3 L, b x ^ 2) ≤
          2 * Real.sqrt 3 * M₁ * Real.sqrt (L ^ 3) * δ := by
        have hvol : ∫ _x in boxSetND e3 L, (2 * Real.sqrt 3 * M₁ * δ) ^ 2 =
            (2 * Real.sqrt 3 * M₁ * δ) ^ 2 * L ^ 3 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND e3 hL,
            ENNReal.toReal_ofReal (by positivity)]; ring
        have hint : ∫ x in boxSetND e3 L, b x ^ 2 ≤ (2 * Real.sqrt 3 * M₁ * δ) ^ 2 * L ^ 3 := by
          rw [← hvol]
          refine setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L (hb_c.pow 2))
            (integrableOn_boxSetND_of_continuousR e3 L
              (f := fun _ => (2 * Real.sqrt 3 * M₁ * δ) ^ 2) continuous_const) hX fun x _ => ?_
          have habs : |b x| ≤ 2 * Real.sqrt 3 * M₁ * δ := by
            have h1 := hU1.2.2.2.2 x
            have h2 := hU2.2.2.2.2 x
            rw [abs_sub_comm] at h1 h2
            have ht := abs_sub (γ₁ x - γ₁h x) (γ₂ x - γ₂h x)
            have h3 : M₁ * (Real.sqrt 3 * h) ≤ M₁ * (Real.sqrt 3 * δ) := by gcongr
            dsimp only [b]; linarith
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at hsq
        calc Real.sqrt (∫ x in boxSetND e3 L, b x ^ 2)
            ≤ Real.sqrt ((2 * Real.sqrt 3 * M₁ * δ) ^ 2 * L ^ 3) := Real.sqrt_le_sqrt hint
          _ = 2 * Real.sqrt 3 * M₁ * Real.sqrt (L ^ 3) * δ := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
      linarith
    -- Also `δ ≤ (log(1/δ))^{-2/5}` for all `0 < δ ≤ e⁻¹`:
    have hδ_le_log : δ ≤ (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
      have h1 : Real.log (1 / δ) ≤ 1 / δ := by
        linarith [Real.add_one_le_exp (Real.log (1 / δ)), Real.exp_log (by positivity : 0 < 1 / δ)]
      have h2 : (Real.log (1 / δ)) ^ (2 / 5 : ℝ) ≤ Real.log (1 / δ) := by
        have h := Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
        simpa using h
      rw [Real.rpow_neg hlog_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
      have h3 : δ * (Real.log (1 / δ)) ^ (2 / 5 : ℝ) ≤ δ * (1 / δ) :=
        mul_le_mul_of_nonneg_left (h2.trans h1) hδ0.le
      rwa [mul_one_div_cancel hδ0.ne'] at h3
    have hC2_nn : 0 ≤ weakH1CalderonConstC2 L c_min C_max (Real.sqrt 3 * M₁) M₀_11 := by
      unfold weakH1CalderonConstC2
      refine le_trans ?_ (le_max_right _ _)
      positivity
    have hCmain_le :
        2 ^ (2 / 5 : ℝ) * weakH1CalderonConstC2 L c_min C_max (Real.sqrt 3 * M₁) M₀_11 +
        2 * Real.sqrt 3 * M₁ * Real.sqrt (L ^ 3) ≤ weakH1CalderonConstC11 L c_min C_max M₁ L₁ :=
      le_max_left _ _
    have hterm1 : Real.sqrt (∫ x in boxSetND e3 L, (γ₁h x - γ₂h x) ^ 2) ≤
        (2 ^ (2 / 5 : ℝ) * weakH1CalderonConstC2 L c_min C_max (Real.sqrt 3 * M₁) M₀_11) *
          (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
      calc Real.sqrt (∫ x in boxSetND e3 L, (γ₁h x - γ₂h x) ^ 2)
          ≤ weakH1CalderonConstC2 L c_min C_max (Real.sqrt 3 * M₁) M₀_11 *
              (Real.log (1 / δ')) ^ (-(2 / 5 : ℝ)) := hC2
        _ ≤ weakH1CalderonConstC2 L c_min C_max (Real.sqrt 3 * M₁) M₀_11 *
              (2 ^ (2 / 5 : ℝ) * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_cmp hC2_nn
        _ = _ := by ring
    have hterm2 : 2 * Real.sqrt 3 * M₁ * Real.sqrt (L ^ 3) * δ ≤
        (2 * Real.sqrt 3 * M₁ * Real.sqrt (L ^ 3)) * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hδ_le_log (by positivity)
    calc Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2)
        ≤ (2 ^ (2 / 5 : ℝ) * weakH1CalderonConstC2 L c_min C_max (Real.sqrt 3 * M₁) M₀_11 +
            2 * Real.sqrt 3 * M₁ * Real.sqrt (L ^ 3)) * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
          linarith
      _ ≤ weakH1CalderonConstC11 L c_min C_max M₁ L₁ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hCmain_le (Real.rpow_nonneg hlog_pos.le _)
  · -- Non-asymptotic regime `log(1/δ) < 2 * log(C_pert * e)`:
    push Not at hregime
    have hlog_le : Real.log (1 / δ) ≤ max 1 (2 * Real.log (C_pert * Real.exp 1)) :=
      hregime.le.trans (le_max_right _ _)
    have htriv_L2 : Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        C_max * Real.sqrt (L ^ 3) := by
      have hvol : ∫ _x in boxSetND e3 L, C_max ^ 2 = C_max ^ 2 * L ^ 3 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND e3 hL,
          ENNReal.toReal_ofReal (by positivity)]; ring
      have hint_le : ∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2 ≤ C_max ^ 2 * L ^ 3 := by
        rw [← hvol]
        refine setIntegral_mono_on
          (integrableOn_boxSetND_of_continuousR e3 L ((hγ₁.continuous.sub hγ₂.continuous).pow 2))
          (integrableOn_boxSetND_of_continuousR e3 L (f := fun _ => C_max ^ 2) continuous_const)
          hX fun x _ => ?_
        have hd : |γ₁ x - γ₂ x| ≤ C_max := by
          rw [abs_le]
          constructor <;> linarith [(hγ₁_bd x).1, (hγ₁_bd x).2, (hγ₂_bd x).1, (hγ₂_bd x).2]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
        rwa [sq_abs] at hsq
      calc Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2)
          ≤ Real.sqrt (C_max ^ 2 * L ^ 3) := Real.sqrt_le_sqrt hint_le
        _ = C_max * Real.sqrt (L ^ 3) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_pos.le]
    have h1_le : 1 ≤ (max 1 (2 * Real.log (C_pert * Real.exp 1))) ^ (2 / 5 : ℝ) *
        (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by
      rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlog_pos _)]
      exact Real.rpow_le_rpow hlog_pos.le hlog_le (by norm_num)
    have hCtriv_le : C_max * Real.sqrt (L ^ 3) *
        (max 1 (2 * Real.log (C_pert * Real.exp 1))) ^ (2 / 5 : ℝ) ≤
        weakH1CalderonConstC11 L c_min C_max M₁ L₁ :=
      le_max_right _ _
    calc Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2)
        ≤ C_max * Real.sqrt (L ^ 3) * 1 := by linarith
      _ ≤ C_max * Real.sqrt (L ^ 3) *
            ((max 1 (2 * Real.log (C_pert * Real.exp 1))) ^ (2 / 5 : ℝ) *
              (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (C_max * Real.sqrt (L ^ 3) *
            (max 1 (2 * Real.log (C_pert * Real.exp 1))) ^ (2 / 5 : ℝ)) *
            (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) := by ring
      _ ≤ weakH1CalderonConstC11 L c_min C_max M₁ L₁ * (Real.log (1 / δ)) ^ (-(2 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hCtriv_le (Real.rpow_nonneg hlog_pos.le _)

/-- **MAIN THEOREM 3 (Unconditional Weak `H¹(Q_L)` Uniqueness for Rough `C^{1,1}` (Non-`C²`!) 3D
Conductivities):**
if two rough `C^{1,1}` conductivities agreeing with `γ₀` outside `closedBall 0 R₀` (`R₀ < L / 2`)
have identical weak `H¹(Q_L)` DtN maps (`weakIsoDtN γ₁ = weakIsoDtN γ₂`), then `γ₁ x = γ₂ x`
everywhere on `ℝ³`! -/
theorem weakH1_calderon_rough_C11_uniqueness_3D {L R₀ γ₀ c_min C_max M₁ L₁ : ℝ}
    (hL : 0 < L) (hR₀ : R₀ < L / 2) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hγ₁_bd : ∀ x : R3, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hγ₂_bd : ∀ x : R3, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x : R3, ‖fderiv ℝ γ₁ x‖ ≤ M₁)
    (hγ₂_grad : ∀ x : R3, ‖fderiv ℝ γ₂ x‖ ≤ M₁)
    (hγ₁_lip : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖)
    (hγ₂_lip : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖)
    (hγ₁_out : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R₀ → γ₁ x = γ₀)
    (hγ₂_out : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R₀ → γ₂ x = γ₀)
    (heq_dtn : ∀ g h : H1Box3 L,
      weakIsoDtN hL hc_min hγ₁.continuous hγ₁_bd g h =
        weakIsoDtN hL hc_min hγ₂.continuous hγ₂_bd g h) :
    ∀ x : R3, γ₁ x = γ₂ x := by
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hbound : ∀ n : ℕ, Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      weakH1CalderonConstC11 L c_min C_max M₁ L₁ * ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ)) := fun n => by
    set δ : ℝ := Real.exp (-((n : ℝ) + 1))
    have hδ0 : 0 < δ := Real.exp_pos _
    have hδ1 : δ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hdtn : HasWeakH1DtNBound hL hc_min hγ₁.continuous hγ₂.continuous hγ₁_bd hγ₂_bd δ := by
      intro g h; rw [heq_dtn g h, sub_self, abs_zero]; positivity
    have hst := weakH1_calderon_rough_C11_log_stability_3D hL hR₀ hc_min hM₁ hL₁ hδ0 hδ1
      hγ₁ hγ₂ hγ₁_bd hγ₂_bd hγ₁_grad hγ₂_grad hγ₁_lip hγ₂_lip hγ₁_out hγ₂_out hdtn
    have hlog : Real.log (1 / δ) = (n : ℝ) + 1 := by
      dsimp only [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rwa [hlog] at hst
  have htend : Tendsto (fun n : ℕ =>
      weakH1CalderonConstC11 L c_min C_max M₁ L₁ * ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) := by
      have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp hadd
    simpa using h1.const_mul (weakH1CalderonConstC11 L c_min C_max M₁ L₁)
  have hsqrt0 : Real.sqrt (∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2) = 0 :=
    le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbound)) (Real.sqrt_nonneg _)
  have hint0 : ∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ x in boxSetND e3 L, (γ₁ x - γ₂ x) ^ 2 :=
      setIntegral_nonneg hX fun _ _ => sq_nonneg _
    have hsq := congrArg (· ^ 2) hsqrt0
    rwa [Real.sq_sqrt hnn, zero_pow two_ne_zero] at hsq
  have hcont : Continuous (fun x : R3 => (γ₁ x - γ₂ x) ^ 2) :=
    (hγ₁.continuous.sub hγ₂.continuous).pow 2
  have hae : (fun x : R3 => (γ₁ x - γ₂ x) ^ 2) =ᵐ[volume.restrict (boxSetND e3 L)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (integrableOn_boxSetND_of_continuousR e3 L hcont)).mp hint0
  set boxOpen : Set R3 := ⋂ j : Fin 3, (fun x : R3 => ⟪e3 j, x⟫) ⁻¹' Set.Ioo (-L / 2) (L / 2)
  have hopen : IsOpen boxOpen :=
    isOpen_iInter_of_finite fun j =>
      isOpen_Ioo.preimage (continuous_const.inner continuous_id)
  have hbox_sub : boxOpen ⊆ boxSetND e3 L := fun z hz j => by
    have hj := Set.mem_iInter.mp hz j
    exact ⟨hj.1, hj.2.le⟩
  intro x
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R₀
  · -- `closedBall 0 R₀ ⊆ boxOpen ⊆ boxSetND e3 L`, and continuous a.e.-zero on open set is 0!
    have hx_open : x ∈ boxOpen := Set.mem_iInter.mpr fun j => by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have habs : |⟪e3 j, x⟫| < L / 2 := by
        calc |⟪e3 j, x⟫| ≤ ‖e3 j‖ * ‖x‖ := abs_real_inner_le_norm (e3 j) x
          _ = ‖x‖ := by rw [e3.orthonormal.1 j, one_mul]
          _ ≤ R₀ := hx
          _ < L / 2 := hR₀
      obtain ⟨h1, h2⟩ := abs_lt.mp habs
      exact ⟨by linarith, h2⟩
    by_contra hne
    have hpos : 0 < (γ₁ x - γ₂ x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hopen_u : IsOpen ({z : R3 | 0 < (γ₁ z - γ₂ z) ^ 2} ∩ boxOpen) :=
      (isOpen_lt continuous_const hcont).inter hopen
    have hne_u : ({z : R3 | 0 < (γ₁ z - γ₂ z) ^ 2} ∩ boxOpen).Nonempty := ⟨x, hpos, hx_open⟩
    have hvol_pos : 0 < volume ({z : R3 | 0 < (γ₁ z - γ₂ z) ^ 2} ∩ boxOpen) :=
      hopen_u.measure_pos volume hne_u
    have hsub : {z : R3 | 0 < (γ₁ z - γ₂ z) ^ 2} ∩ boxOpen ⊆
        {z : R3 | (γ₁ z - γ₂ z) ^ 2 ≠ 0} ∩ boxSetND e3 L := fun z hz => ⟨hz.1.ne', hbox_sub hz.2⟩
    have hzero : volume ({z : R3 | (γ₁ z - γ₂ z) ^ 2 ≠ 0} ∩ boxSetND e3 L) = 0 := by
      have hm : MeasurableSet {z : R3 | (γ₁ z - γ₂ z) ^ 2 ≠ 0} :=
        (isOpen_ne.preimage hcont).measurableSet
      rw [← Measure.restrict_apply hm]
      exact ae_iff.mp hae
    exact hvol_pos.ne' (le_antisymm ((measure_mono hsub).trans hzero.le) bot_le)
  · rw [hγ₁_out x hx, hγ₂_out x hx]

/-- Explicit genuinely rough `C^{1,1} \ C²` radial bump conductivity on `ℝ³`:
`γ(x) = 1 + (1/2) max(0, 1 - ‖x‖² / R₀²)²` (compactly supported perturbation in `closedBall 0 R₀`,
globally `ContDiff ℝ 1` with globally Lipschitz gradient, strictly positive `1 ≤ γ ≤ 3/2`,
yet **NOT `ContDiff ℝ 2`** at the sphere `‖x‖ = R₀`!). -/
noncomputable def c11RadialBumpCond (R₀ : ℝ) (x : R3) : ℝ :=
  1 + (1 / 2 : ℝ) * (max 0 (1 - ‖x‖ ^ 2 / R₀ ^ 2)) ^ 2

/-- **Non-Vacuousness Witness (`C^{1,1} \ C²`):** `c11RadialBumpCond R₀` satisfies EVERY hypothesis
of `weakH1_calderon_rough_C11_log_stability_3D` & `weakH1_calderon_rough_C11_uniqueness_3D`,
while being **strictly non-`C²`** (`¬ ContDiff ℝ 2 (c11RadialBumpCond R₀)`)! -/
theorem c11RadialBumpCond_props_and_not_C2 {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ContDiff ℝ 1 (c11RadialBumpCond R₀) ∧
    (∀ x : R3, (1 : ℝ) ≤ c11RadialBumpCond R₀ x ∧ c11RadialBumpCond R₀ x ≤ 3 / 2) ∧
    (∀ x : R3, x ∉ Metric.closedBall (0 : R3) R₀ → c11RadialBumpCond R₀ x = 1) ∧
    (∀ x : R3, ‖fderiv ℝ (c11RadialBumpCond R₀) x‖ ≤ 2 / R₀) ∧
    (∀ x y : R3, ‖fderiv ℝ (c11RadialBumpCond R₀) x - fderiv ℝ (c11RadialBumpCond R₀) y‖ ≤
      (6 / R₀ ^ 2) * ‖x - y‖) ∧
    ¬ ContDiff ℝ 2 (c11RadialBumpCond R₀) := by
  -- Explicit 1D profile `φ(t) = (max 0 (1 - t))²` (`C^{1,1}` with `φ'(t) = -2 max(0, 1 - t)`):
  set φ : ℝ → ℝ := fun t => (max 0 (1 - t)) ^ 2
  set φ' : ℝ → ℝ := fun t => -2 * max 0 (1 - t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => by
    by_cases ht1 : t < 1
    · have hev : φ =ᶠ[𝓝 t] fun s => (1 - s) ^ 2 :=
        Filter.eventually_of_mem (Iio_mem_nhds ht1) fun s hs => by
          simp only [φ, max_eq_right (sub_nonneg.mpr (le_of_lt hs))]
      have hd : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        simpa [mul_comm, mul_assoc, mul_left_comm] using h1.fun_pow 2
      have hφ' : φ' t = -2 * (1 - t) := by
        simp only [φ', max_eq_right (sub_nonneg.mpr ht1.le)]
      rw [hφ']
      exact hd.congr_of_eventuallyEq hev
    · by_cases ht2 : 1 < t
      · have hev : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds ht2) fun s hs => by
            simp only [φ, max_eq_left (sub_nonpos.mpr (le_of_lt hs)), zero_pow two_ne_zero]
        have hφ' : φ' t = 0 := by simp only [φ', max_eq_left (sub_nonpos.mpr ht2.le), mul_zero]
        rw [hφ']
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · have ht : t = 1 := le_antisymm (not_lt.mp ht2) (not_lt.mp ht1)
        subst ht
        have hφ' : φ' 1 = 0 := by simp [φ']
        rw [hφ', hasDerivAt_iff_tendsto_slope_zero]
        have hle : ∀ s : ℝ, s ≠ 0 → ‖s⁻¹ • (φ (1 + s) - φ 1)‖ ≤ |s| := fun s hs => by
          have hφ1 : φ 1 = 0 := by simp [φ]
          rw [hφ1, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          by_cases hsn : s ≤ 0
          · have hval : φ (1 + s) = s ^ 2 := by
              simp only [φ, show 1 - (1 + s) = -s by ring, max_eq_right (neg_nonneg.mpr hsn),
                neg_sq]
            rw [hval, abs_of_nonneg (sq_nonneg s), ← sq_abs, sq,
              inv_mul_cancel_left₀ (abs_ne_zero.mpr hs)]
          · push Not at hsn
            have hval : φ (1 + s) = 0 := by
              simp only [φ, show 1 - (1 + s) = -s by ring, max_eq_left (by linarith : -s ≤ 0),
                zero_pow two_ne_zero]
            rw [hval, abs_zero, mul_zero]; exact abs_nonneg s
        refine squeeze_zero_norm' ?_
          (by simpa using continuous_abs.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hle s hs
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))
  have hφ_c1 : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hφ_deriv t).differentiableAt, by
      have heq : deriv φ = φ' := funext fun t => (hφ_deriv t).deriv
      rwa [heq]⟩
  -- Express `c11RadialBumpCond R₀ x = 1 + (1/2) * φ(‖x‖² / R₀²)`:
  set q : R3 → ℝ := fun x => ‖x‖ ^ 2 / R₀ ^ 2
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q := by
    have hns : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => ⟪x, x⟫) :=
      contDiff_id.inner ℝ contDiff_id
    have heq : q = fun x => ⟪x, x⟫ / R₀ ^ 2 := funext fun x => by
      simp [q]
    rw [heq]; exact hns.div_const _
  have hq_deriv : ∀ x : R3, HasFDerivAt q ((2 / R₀ ^ 2) • innerSL ℝ x) x := fun x => by
    have h1 : HasFDerivAt (fun y : R3 => ⟪y, y⟫) ((2 : ℝ) • innerSL ℝ x) x := by
      have hi := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      refine hi.congr_fderiv ?_
      ext v
      change ⟪x, v⟫ + ⟪v, x⟫ = (2 : ℝ) * ⟪x, v⟫
      rw [real_inner_comm v x]
      ring
    have heq : q = fun y => (1 / R₀ ^ 2) * ⟪y, y⟫ := funext fun y => by
      simp [q]; ring
    rw [heq]
    have h2 := h1.const_mul (1 / R₀ ^ 2)
    convert h2 using 1
    ext v; simp; ring
  have hγ_eq : c11RadialBumpCond R₀ = fun x => 1 + (1 / 2 : ℝ) * φ (q x) := rfl
  have hγ_c1 : ContDiff ℝ 1 (c11RadialBumpCond R₀) := by
    rw [hγ_eq]
    exact contDiff_const.add (contDiff_const.mul (hφ_c1.comp (hq_cd.of_le (by simp))))
  -- Fréchet deriv: `fderiv ℝ (c11RadialBumpCond R₀) x = (-(2/R₀²) max 0 (1-‖x‖²/R₀²)) • innerSL`:
  have hγ_fderiv : ∀ x : R3, fderiv ℝ (c11RadialBumpCond R₀) x =
      (-(2 / R₀ ^ 2) * max 0 (1 - ‖x‖ ^ 2 / R₀ ^ 2)) • innerSL ℝ x := fun x => by
    have h1 : HasFDerivAt (fun y => φ (q y)) (φ' (q x) • ((2 / R₀ ^ 2) • innerSL ℝ x)) x :=
      (hφ_deriv (q x)).comp_hasFDerivAt x (hq_deriv x)
    have h2 := (hasFDerivAt_const (1 : ℝ) x).fun_add (h1.const_mul (1 / 2 : ℝ))
    rw [hγ_eq, h2.fderiv]
    ext v
    simp only [φ', q, zero_add, smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  -- Bounds `1 ≤ γ ≤ 3/2` and outside-ball constancy:
  have hbd : ∀ x : R3, (1 : ℝ) ≤ c11RadialBumpCond R₀ x ∧ c11RadialBumpCond R₀ x ≤ 3 / 2 :=
    fun x => by
    unfold c11RadialBumpCond
    have h0 : 0 ≤ max (0 : ℝ) (1 - ‖x‖ ^ 2 / R₀ ^ 2) := le_max_left _ _
    have h1 : max (0 : ℝ) (1 - ‖x‖ ^ 2 / R₀ ^ 2) ≤ 1 :=
      max_le zero_le_one (by linarith [show 0 ≤ ‖x‖ ^ 2 / R₀ ^ 2 by positivity])
    have hsq : (max (0 : ℝ) (1 - ‖x‖ ^ 2 / R₀ ^ 2)) ^ 2 ≤ 1 := by nlinarith
    exact ⟨by nlinarith, by linarith⟩
  have hout : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R₀ → c11RadialBumpCond R₀ x = 1 :=
    fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hge : 1 ≤ ‖x‖ ^ 2 / R₀ ^ 2 := (one_le_div (pow_pos hR₀ 2)).mpr
      (pow_le_pow_left₀ hR₀.le hx.le 2)
    unfold c11RadialBumpCond
    rw [max_eq_left (by linarith : 1 - ‖x‖ ^ 2 / R₀ ^ 2 ≤ 0)]
    norm_num
  -- Gradient sup bound `‖fderiv ℝ γ x‖ ≤ 2 / R₀`:
  have hgrad : ∀ x : R3, ‖fderiv ℝ (c11RadialBumpCond R₀) x‖ ≤ 2 / R₀ := fun x => by
    rw [hγ_fderiv x, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    by_cases hx : ‖x‖ ≤ R₀
    · have h0 : 0 ≤ max (0 : ℝ) (1 - ‖x‖ ^ 2 / R₀ ^ 2) := le_max_left _ _
      have h1 : max (0 : ℝ) (1 - ‖x‖ ^ 2 / R₀ ^ 2) ≤ 1 :=
        max_le zero_le_one (by linarith [show 0 ≤ ‖x‖ ^ 2 / R₀ ^ 2 by positivity])
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / R₀ ^ 2), abs_of_nonneg h0]
      calc (2 / R₀ ^ 2) * max 0 (1 - ‖x‖ ^ 2 / R₀ ^ 2) * ‖x‖
          ≤ (2 / R₀ ^ 2) * 1 * R₀ := by gcongr
        _ = 2 / R₀ := by field_simp [hR₀.ne']
    · push Not at hx
      have hge : 1 ≤ ‖x‖ ^ 2 / R₀ ^ 2 := (one_le_div (pow_pos hR₀ 2)).mpr
        (pow_le_pow_left₀ hR₀.le hx.le 2)
      rw [max_eq_left (by linarith : 1 - ‖x‖ ^ 2 / R₀ ^ 2 ≤ 0), mul_zero, abs_zero, zero_mul]
      positivity
  -- Lipschitz gradient bound `‖fderiv γ x - fderiv γ y‖ ≤ (6 / R₀²) ‖x - y‖`:
  have hlip : ∀ x y : R3,
      ‖fderiv ℝ (c11RadialBumpCond R₀) x - fderiv ℝ (c11RadialBumpCond R₀) y‖ ≤
        (6 / R₀ ^ 2) * ‖x - y‖ := fun x y => by
    set mx := max (0 : ℝ) (1 - ‖x‖ ^ 2 / R₀ ^ 2)
    set my := max (0 : ℝ) (1 - ‖y‖ ^ 2 / R₀ ^ 2)
    have hdiff : fderiv ℝ (c11RadialBumpCond R₀) x - fderiv ℝ (c11RadialBumpCond R₀) y =
        (-(2 / R₀ ^ 2)) • innerSL ℝ (mx • x - my • y) := by
      rw [hγ_fderiv x, hγ_fderiv y]
      ext v
      simp only [sub_apply, smul_apply,
        innerSL_apply_apply, inner_sub_left, real_inner_smul_left, smul_eq_mul, mx, my]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 2 / R₀ ^ 2),
      innerSL_apply_norm]
    -- Show `‖mx • x - my • y‖ ≤ 3 ‖x - y‖` by splitting on whether `‖x‖ ≤ R₀`, `‖y‖ ≤ R₀`:
    have hvec : ‖mx • x - my • y‖ ≤ 3 * ‖x - y‖ := by
      have hm_le1 : ∀ z : R3, max (0 : ℝ) (1 - ‖z‖ ^ 2 / R₀ ^ 2) ≤ 1 := fun z =>
        max_le zero_le_one (by linarith [show 0 ≤ ‖z‖ ^ 2 / R₀ ^ 2 by positivity])
      have hm_nn : ∀ z : R3, 0 ≤ max (0 : ℝ) (1 - ‖z‖ ^ 2 / R₀ ^ 2) := fun _ => le_max_left _ _
      by_cases hx : ‖x‖ ≤ R₀
      · by_cases hy : ‖y‖ ≤ R₀
        · -- Both inside `closedBall 0 R₀`:
          have htri : mx • x - my • y = mx • (x - y) + (mx - my) • y := by module
          have hmxmy : |mx - my| ≤ (2 / R₀) * ‖x - y‖ := by
            have h1 : |mx - my| ≤ |(1 - ‖x‖ ^ 2 / R₀ ^ 2) - (1 - ‖y‖ ^ 2 / R₀ ^ 2)| := by
              dsimp only [mx, my]
              rw [max_comm 0 (1 - ‖x‖ ^ 2 / R₀ ^ 2), max_comm 0 (1 - ‖y‖ ^ 2 / R₀ ^ 2)]
              exact abs_max_sub_max_le_abs _ _ _
            have h2 : (1 - ‖x‖ ^ 2 / R₀ ^ 2) - (1 - ‖y‖ ^ 2 / R₀ ^ 2) =
                ((‖y‖ + ‖x‖) / R₀ ^ 2) * (‖y‖ - ‖x‖) := by ring
            rw [h2, abs_mul, abs_of_nonneg
              (div_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x)) (sq_nonneg R₀))] at h1
            have h3 : (‖y‖ + ‖x‖) / R₀ ^ 2 ≤ 2 / R₀ := by
              have : ‖y‖ + ‖x‖ ≤ 2 * R₀ := by linarith
              calc (‖y‖ + ‖x‖) / R₀ ^ 2 ≤ (2 * R₀) / R₀ ^ 2 :=
                    div_le_div_of_nonneg_right this (sq_nonneg _)
                _ = 2 / R₀ := by field_simp [hR₀.ne']
            have h4 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
              rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
            exact h1.trans (mul_le_mul h3 h4 (abs_nonneg _) (by positivity))
          rw [htri]
          calc ‖mx • (x - y) + (mx - my) • y‖
              ≤ ‖mx • (x - y)‖ + ‖(mx - my) • y‖ := norm_add_le _ _
            _ = mx * ‖x - y‖ + |mx - my| * ‖y‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (hm_nn x)]
            _ ≤ 1 * ‖x - y‖ + ((2 / R₀) * ‖x - y‖) * R₀ := by
                gcongr
                exact hm_le1 x
            _ = 3 * ‖x - y‖ := by field_simp [hR₀.ne']; ring
        · -- `‖x‖ ≤ R₀ < ‖y‖`, so `my = 0`:
          push Not at hy
          have hmy0 : my = 0 := max_eq_left (by
            have : 1 ≤ ‖y‖ ^ 2 / R₀ ^ 2 := (one_le_div (pow_pos hR₀ 2)).mpr
              (pow_le_pow_left₀ hR₀.le hy.le 2)
            linarith)
          rw [hmy0, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hm_nn x)]
          have hmx_le : mx ≤ (2 / R₀) * (R₀ - ‖x‖) := by
            have h1 : 1 - ‖x‖ ^ 2 / R₀ ^ 2 = ((R₀ + ‖x‖) / R₀ ^ 2) * (R₀ - ‖x‖) := by
              field_simp [hR₀.ne']; ring
            dsimp only [mx]
            rw [max_eq_right (by rw [h1]; exact mul_nonneg (by positivity) (by linarith)), h1]
            have h2 : (R₀ + ‖x‖) / R₀ ^ 2 ≤ 2 / R₀ := by
              calc (R₀ + ‖x‖) / R₀ ^ 2 ≤ (2 * R₀) / R₀ ^ 2 :=
                    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
                _ = 2 / R₀ := by field_simp [hR₀.ne']
            exact mul_le_mul_of_nonneg_right h2 (by linarith)
          have hgap : R₀ - ‖x‖ ≤ ‖x - y‖ := by
            have h1 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
              rw [norm_sub_rev]; exact norm_sub_norm_le y x
            linarith
          calc mx * ‖x‖ ≤ ((2 / R₀) * (R₀ - ‖x‖)) * R₀ :=
                mul_le_mul hmx_le hx (norm_nonneg _) (by positivity)
            _ = 2 * (R₀ - ‖x‖) := by field_simp [hR₀.ne']
            _ ≤ 3 * ‖x - y‖ := by linarith
      · push Not at hx
        have hmx0 : mx = 0 := max_eq_left (by
          have : 1 ≤ ‖x‖ ^ 2 / R₀ ^ 2 := (one_le_div (pow_pos hR₀ 2)).mpr
            (pow_le_pow_left₀ hR₀.le hx.le 2)
          linarith)
        by_cases hy : ‖y‖ ≤ R₀
        · -- `‖y‖ ≤ R₀ < ‖x‖`, symmetric to above:
          rw [hmx0, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (hm_nn y)]
          have hmy_le : my ≤ (2 / R₀) * (R₀ - ‖y‖) := by
            have h1 : 1 - ‖y‖ ^ 2 / R₀ ^ 2 = ((R₀ + ‖y‖) / R₀ ^ 2) * (R₀ - ‖y‖) := by
              field_simp [hR₀.ne']; ring
            dsimp only [my]
            rw [max_eq_right (by rw [h1]; exact mul_nonneg (by positivity) (by linarith)), h1]
            have h2 : (R₀ + ‖y‖) / R₀ ^ 2 ≤ 2 / R₀ := by
              calc (R₀ + ‖y‖) / R₀ ^ 2 ≤ (2 * R₀) / R₀ ^ 2 :=
                    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
                _ = 2 / R₀ := by field_simp [hR₀.ne']
            exact mul_le_mul_of_nonneg_right h2 (by linarith)
          have hgap : R₀ - ‖y‖ ≤ ‖x - y‖ := by
            have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
            linarith
          calc my * ‖y‖ ≤ ((2 / R₀) * (R₀ - ‖y‖)) * R₀ :=
                mul_le_mul hmy_le hy (norm_nonneg _) (by positivity)
            _ = 2 * (R₀ - ‖y‖) := by field_simp [hR₀.ne']
            _ ≤ 3 * ‖x - y‖ := by linarith
        · -- Both outside `closedBall 0 R₀`: both `mx = 0` and `my = 0`:
          push Not at hy
          have hmy0 : my = 0 := max_eq_left (by
            have : 1 ≤ ‖y‖ ^ 2 / R₀ ^ 2 := (one_le_div (pow_pos hR₀ 2)).mpr
              (pow_le_pow_left₀ hR₀.le hy.le 2)
            linarith)
          rw [hmx0, hmy0, zero_smul, zero_smul, sub_zero, norm_zero]; positivity
    calc (2 / R₀ ^ 2) * ‖mx • x - my • y‖ ≤ (2 / R₀ ^ 2) * (3 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hvec (by positivity)
      _ = (6 / R₀ ^ 2) * ‖x - y‖ := by ring
  -- Non-`C²` proof at `x = R₀ • e3 0` via left/right second-derivative jump!
  have hnot_C2 : ¬ ContDiff ℝ 2 (c11RadialBumpCond R₀) := by
    intro hC2
    -- Restrict directional derivative `g(t) = fderiv ℝ γ (t • e3 0) (e3 0)`:
    set g : ℝ → ℝ := fun t => fderiv ℝ (c11RadialBumpCond R₀) (t • e3 0) (e3 0)
    have hg_diff : DifferentiableAt ℝ g R₀ := by
      have hline : ContDiff ℝ 1 (fun t : ℝ => t • e3 0) := contDiff_id.smul contDiff_const
      have hfd1 : ContDiff ℝ 1 (fun x => fderiv ℝ (c11RadialBumpCond R₀) x (e3 0)) :=
        (ContinuousLinearMap.apply ℝ ℝ (e3 0)).contDiff.comp (hC2.fderiv_right (by norm_num))
      exact (hfd1.comp hline).differentiable one_ne_zero R₀
    set d : ℝ := deriv g R₀
    have hd : HasDerivAt g d R₀ := hg_diff.hasDerivAt
    have hg_eq : ∀ t : ℝ, g t = -(2 / R₀ ^ 2) * max 0 (1 - t ^ 2 / R₀ ^ 2) * t := fun t => by
      dsimp only [g]
      rw [hγ_fderiv (t • e3 0), smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_smul_left, real_inner_self_eq_norm_sq, e3.orthonormal.1 0, one_pow, mul_one,
        norm_smul, Real.norm_eq_abs, e3.orthonormal.1 0, mul_one, sq_abs]
    -- Right limit of `(g(R₀ + s) - g(R₀)) / s` as `s → 0⁺` is `0`, so `d = 0`:
    have hgR0 : g R₀ = 0 := by
      rw [hg_eq R₀, div_self (pow_pos hR₀ 2).ne', sub_self, max_self, mul_zero, zero_mul]
    have hd_slope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hd_right : Tendsto (fun s : ℝ => s⁻¹ * (g (R₀ + s) - g R₀)) (𝓝[>] 0) (𝓝 0) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [hgR0, sub_zero, hg_eq (R₀ + s)]
      have hge : 1 ≤ (R₀ + s) ^ 2 / R₀ ^ 2 :=
        (one_le_div (pow_pos hR₀ 2)).mpr (pow_le_pow_left₀ hR₀.le (by linarith) 2)
      rw [max_eq_left (by linarith : 1 - (R₀ + s) ^ 2 / R₀ ^ 2 ≤ 0)]
      ring
    have hd0 : d = 0 := by
      have h1 := hd_slope.mono_left (nhdsWithin_mono 0 fun _ hs => ne_of_gt (Set.mem_Ioi.mp hs))
      simp only [smul_eq_mul] at h1
      exact tendsto_nhds_unique h1 hd_right
    -- Left limit of `(g(R₀ + s) - g(R₀)) / s` as `s → 0⁻` is `4 / R₀² ≠ 0`:
    have hd_left : Tendsto (fun s : ℝ => s⁻¹ * (g (R₀ + s) - g R₀)) (𝓝[<] 0) (𝓝 (4 / R₀ ^ 2)) := by
      have hlim : Tendsto (fun s : ℝ => (2 / R₀ ^ 4) * (2 * R₀ + s) * (R₀ + s))
          (𝓝[<] 0) (𝓝 (4 / R₀ ^ 2)) := by
        have hcont : Continuous (fun s : ℝ => (2 / R₀ ^ 4) * (2 * R₀ + s) * (R₀ + s)) := by
          fun_prop
        have hval : (2 / R₀ ^ 4) * (2 * R₀ + 0) * (R₀ + 0) = 4 / R₀ ^ 2 := by
          field_simp [hR₀.ne']; ring
        rw [← hval]
        exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hR₀)] with s hs
      rw [hgR0, sub_zero, hg_eq (R₀ + s)]
      have hlt : (R₀ + s) ^ 2 / R₀ ^ 2 ≤ 1 := by
        rw [div_le_one (pow_pos hR₀ 2)]
        have hpos : 0 < R₀ + s := by linarith [hs.1]
        exact pow_le_pow_left₀ hpos.le (by linarith [hs.2]) 2
      rw [max_eq_right (by linarith : 0 ≤ 1 - (R₀ + s) ^ 2 / R₀ ^ 2)]
      have hs_ne : s ≠ 0 := ne_of_lt hs.2
      field_simp [hs_ne, hR₀.ne']
      ring
    have hd4 : d = 4 / R₀ ^ 2 := by
      have h1 := hd_slope.mono_left (nhdsWithin_mono 0 fun _ hs => ne_of_lt (Set.mem_Iio.mp hs))
      simp only [smul_eq_mul] at h1
      exact tendsto_nhds_unique h1 hd_left
    have hcontra : (0 : ℝ) = 4 / R₀ ^ 2 := hd0.symm.trans hd4
    exact (by positivity : (0 : ℝ) < 4 / R₀ ^ 2).ne hcontra
  exact ⟨hγ_c1, hbd, hout, hgrad, hlip, hnot_C2⟩

end LiouvillePlancherelRoughStability

end MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
