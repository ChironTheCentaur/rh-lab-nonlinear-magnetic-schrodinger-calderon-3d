/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D

/-!
# 3D Magnetic Schrödinger Calderón Inverse Problem in Realizable Weak `H¹(Q_L; ℂ)` (`MAG-SCHROD-3D`)

This module formalizes the 3D magnetic Schrödinger Calderón inverse problem for the gauge-covariant
operator `L_{A, q} u = (-i ∇ + A)² u + q u` on the 3D cube `Q_L = (-L/2, L/2)³` directly in the
**realizable weak Sobolev energy space `H¹(Q_L; ℂ)`** (`WithLp 2 (H1Box3 L × H1Box3 L)`), with ZERO
black-box `C²` Dirichlet lifts on the cube!

## Main Results
1. **Realizable Weak `H¹(Q_L; ℂ)` Magnetic Schrödinger Solver & DtN Operator (`Section 1`):**
   - `H1CBox3 L := WithLp 2 (H1Box3 L × H1Box3 L)` and `H10CBox3 L hL`: complete real Hilbert spaces
     representing complex-valued `H¹(Q_L; ℂ)` and `H¹₀(Q_L; ℂ)` via `(u_r, u_i)`.
   - `magSchrodForm L A q u v`: exact real-symmetric magnetic energy bilinear form
     `∫_{Q_L} (⟪∇u_i+Au_r, ∇v_i+Av_r⟫ + ⟪-∇u_r+Au_i, -∇v_r+Av_i⟫ + q(u_r v_r + u_i v_i))`.
   - `magSchrodForm_coercive`: unified coercivity under `M_A² - q_min < 6 / L²` (covering BOTH pure
     magnetic `q ≥ 0, ‖A‖_∞ < √6 / L` AND arbitrarily large `A` whenever `q ≥ ‖A‖²`).
   - `weakMagSchrodLift` & `weakMagSchrodDtN`: unique realizable weak `H¹(Q_L; ℂ)` Dirichlet
     solution and weak magnetic Dirichlet-to-Neumann pairing `Λ_{A, q}` via Lax–Milgram (including
     corner traces like `cornerSqTrace L`).
2. **Exact `U(1)` Gauge Invariance & Explicit Gauge Non-Uniqueness Witness (`Section 2`):**
   - `magGaugeMul L hL φ`: bounded linear multiplication by `e^{-i φ}` on `H1CBox3 L` preserving
     `H10CBox3 L hL` when `φ|_{∂Q_L} = 0`.
   - `magSchrodForm_gauge_invariance`: exact covariance `B_{A + ∇φ, q}(e^{-i φ} u, e^{-i φ} v) =
     B_{A, q}(u, v)`.
   - `weakMagSchrodDtN_gauge_invariance`: exact `U(1)` invariance `Λ_{A + ∇φ, q} = Λ_{A, q}`.
   - `weakMagSchrodDtN_explicit_gauge_nonuniqueness_3D`: concrete `C^∞` gauge potential `φ` with
     `φ|_{∂Q_L} = 0`, `A₂ = A₁ + ∇φ ≠ A₁`, and identical weak `H¹` magnetic DtN maps!
3. **Exact Weak `H¹` Magnetic Alessandrini Identity, Fréchet Derivative, Harmonic CGO Parity
   Separation & Simultaneous `(curl A, q)` Uniqueness + Explicit Log-Stability (`Sections 4–5`):**
   - `weakMagSchrod_alessandrini_H1`: exact weak `H¹` boundary-to-interior magnetic identity.
   - `weakMagSchrodDtN_first_order_expansion_at_zero`: explicit `O(ε²)` Fréchet remainder bound for
     `Λ_{εA, εq}` at `(0, 0)`.
   - `cplxLinMagSchrodDtN_harmonic_cgo_exact` & `linMagSchrodDtN_to_q_and_curl_fourier_bounds`:
     exact harmonic exponential parity separation isolating `q̂(ξ)` and `(curl A)^(ξ)` with zero
     `1/‖ξ‖` singularity.
   - `linearized_magSchrod_simultaneous_uniqueness_3D` &
     `linearized_magSchrod_simultaneous_log_stability_3D`: simultaneous recovery and explicit
     `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` stability for BOTH `q` and every component `(curl A)_k`!
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory FourierTransform Set Filter Real Matrix
open scoped Topology BigOperators RealInnerProductSpace ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann (e3)
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D

namespace MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D

private lemma ms_cont_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]; exact h1.add h2


/-! ## Section 1: Realizable Weak `H¹(Q_L; ℂ)` Magnetic Schrödinger Energy Form & DtN Map -/

section WeakMagSchrodDtN

/-- Complex-valued `H¹(Q_L; ℂ)` represented as the `ℓ²`-product real Hilbert space
`WithLp 2 (H1Box3 L × H1Box3 L)` of real and imaginary parts `(u_r, u_i)`. -/
abbrev H1CBox3 (L : ℝ) := WithLp 2 (H1Box3 L × H1Box3 L)

/-- Complex-valued `H¹₀(Q_L; ℂ)` as the closed real Hilbert subspace
`WithLp 2 (H10Box3 L hL × H10Box3 L hL)`. -/
abbrev H10CBox3 (L : ℝ) (hL : 0 < L) := WithLp 2 (H10Box3 L hL × H10Box3 L hL)

lemma h1C_norm_sq (L : ℝ) (u : H1CBox3 L) : ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

lemma h10C_norm_sq (L : ℝ) (hL : 0 < L) (u : H10CBox3 L hL) :
    ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

lemma volume_boxSetND (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    volume (boxSetND b L) = ENNReal.ofReal (L ^ 3) := by
  have hmp := measurePreserving_boxCoordEquiv b
  rw [← hmp.measure_preimage (measurableSet_boxSetND b L).nullMeasurableSet,
    preimage_boxCoordEquiv_boxSetND, volume_boxCube 3 hL.le]

lemma norm_le_sqrt3_half_L_of_mem {L : ℝ} (hL : 0 < L) {x : R3}
    (hx : x ∈ boxSetND b3 L) : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := by
  have hsq : ‖x‖ ^ 2 = ∑ j : Fin 3, ⟪b3 j, x⟫ ^ 2 := by
    have hp := b3.sum_sq_norm_inner_right x
    rw [← hp]
    refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hle : ∑ j : Fin 3, ⟪b3 j, x⟫ ^ 2 ≤ 3 * (L / 2) ^ 2 := by
    have hj : ∀ j : Fin 3, ⟪b3 j, x⟫ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
      have hm := hx j
      have habs : |⟪b3 j, x⟫| ≤ L / 2 := abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
      have hsqa : |⟪b3 j, x⟫| ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsqa
    calc ∑ j : Fin 3, ⟪b3 j, x⟫ ^ 2 ≤ ∑ _j : Fin 3, (L / 2) ^ 2 :=
          Finset.sum_le_sum fun j _ => hj j
      _ = 3 * (L / 2) ^ 2 := by simp
  have hrhs : (Real.sqrt 3 * (L / 2)) ^ 2 = 3 * (L / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg 3) (by positivity : (0 : ℝ) ≤ L / 2)]

private lemma real_cs2 {a b c d U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (h1 : a ^ 2 + c ^ 2 ≤ U ^ 2) (h2 : b ^ 2 + d ^ 2 ≤ V ^ 2) :
    a * b + c * d ≤ U * V := by
  have hsq : (a * b + c * d) ^ 2 ≤ (U * V) ^ 2 := by
    calc (a * b + c * d) ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
          nlinarith [sq_nonneg (a * d - c * b)]
      _ ≤ U ^ 2 * V ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (U * V) ^ 2 := by ring
  nlinarith [mul_nonneg hU hV]

lemma continuous_dirDerivR (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (dirDerivR b j f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Real-valued box Fourier transform `∫_{Q_L} e^{-i ⟪ξ, x⟫} f(x) dx` on `Q_L`. -/
noncomputable def boxFourier3D (L : ℝ) (f : R3 → ℝ) (ξ : R3) : ℂ :=
  ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (f x : ℂ)

private lemma rot2_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : E) (θ : ℝ) :
    ⟪Real.cos θ • a + Real.sin θ • b, Real.cos θ • c + Real.sin θ • d⟫ +
      ⟪-(Real.sin θ) • a + Real.cos θ • b, -(Real.sin θ) • c + Real.cos θ • d⟫ =
    ⟪a, c⟫ + ⟪b, d⟫ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  linear_combination (⟪a, c⟫ + ⟪b, d⟫) * Real.cos_sq_add_sin_sq θ

private lemma l2_inner_add_eq_of_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (f1 g1 f2 g2 a1 b1 a2 b2 : Lp E 2 μ)
    (h : ∀ᵐ x ∂μ, ⟪f1 x, g1 x⟫ + ⟪f2 x, g2 x⟫ = ⟪a1 x, b1 x⟫ + ⟪a2 x, b2 x⟫) :
    ⟪f1, g1⟫ + ⟪f2, g2⟫ = ⟪a1, b1⟫ + ⟪a2, b2⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← integral_add (L2.integrable_inner f1 g1) (L2.integrable_inner f2 g2),
    ← integral_add (L2.integrable_inner a1 b1) (L2.integrable_inner a2 b2)]
  exact integral_congr_ae h

lemma h1ValLp_norm_le (L : ℝ) (u : H1Box3 L) : ‖h1ValLp L u‖ ≤ ‖u‖ := by
  have h := h1_norm_sq_eq L u; unfold h1ValNormSq h1GradNormSq at h
  nlinarith [norm_nonneg (h1ValLp L u), norm_nonneg u, sq_nonneg ‖h1GradLp L u‖]

lemma h1GradLp_norm_le (L : ℝ) (u : H1Box3 L) : ‖h1GradLp L u‖ ≤ ‖u‖ := by
  have h := h1_norm_sq_eq L u; unfold h1ValNormSq h1GradNormSq at h
  nlinarith [norm_nonneg (h1GradLp L u), norm_nonneg u, sq_nonneg ‖h1ValLp L u‖]

lemma h1ValLp_embH1_coeFn (L : ℝ) (hL : 0 < L) (u : R3 → ℝ) (hu : ContDiff ℝ 1 u) :
    h1ValLp L (embH1 L hL u hu) =ᵐ[μBox3 L] u := by
  filter_upwards [valProjCLM.coeFn_compLp (embH1 L hL u hu).1,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp] with x h1 h2
  change (valProjCLM.compLp (embH1 L hL u hu).1) x = u x
  rw [h1]
  change valProjCLM (((memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u)) x) = _
  rw [h2]; simp [valProjCLM, jet4]

lemma h1GradLp_embH1_coeFn (L : ℝ) (hL : 0 < L) (u : R3 → ℝ) (hu : ContDiff ℝ 1 u) :
    h1GradLp L (embH1 L hL u hu) =ᵐ[μBox3 L] fun x => WithLp.toLp 2 (gradVec u x) := by
  filter_upwards [gradProjCLM.coeFn_compLp (embH1 L hL u hu).1,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp] with x h1 h2
  change (gradProjCLM.compLp (embH1 L hL u hu).1) x = WithLp.toLp 2 (gradVec u x)
  rw [h1]
  change gradProjCLM (((memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u)) x) = _
  rw [h2]; ext j; simp [gradProjCLM, jet4]

lemma h1_norm_sq_embH1 (L : ℝ) (hL : 0 < L) (u : R3 → ℝ) (hu : ContDiff ℝ 1 u) :
    ‖embH1 L hL u hu‖ ^ 2 =
      ∫ x in boxSetND b3 L, (u x ^ 2 + ∑ j : Fin 3, gradVec u x j ^ 2) := by
  rw [h1_norm_sq_eq, h1ValNormSq_embH1 hL hu, h1GradNormSq_embH1 hL hu]
  have h1 : IntegrableOn (fun x => u x ^ 2) (boxSetND b3 L) volume :=
    ((hu.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have h2 : IntegrableOn (fun x => ∑ j : Fin 3, gradVec u x j ^ 2) (boxSetND b3 L) volume := by
    have hc : Continuous (fun x => ∑ j : Fin 3, gradVec u x j ^ 2) := by
      have hrew : (fun x => ∑ j : Fin 3, gradVec u x j ^ 2) =
          fun x => gradVec u x 0 ^ 2 + gradVec u x 1 ^ 2 + gradVec u x 2 ^ 2 :=
        funext fun x => by simp [Fin.sum_univ_three]
      rw [hrew]
      exact (((continuous_gradVec_coord_h1 hu 0).pow 2).add
        ((continuous_gradVec_coord_h1 hu 1).pow 2)).add ((continuous_gradVec_coord_h1 hu 2).pow 2)
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  rw [← integral_add h1 h2]

/-- First projection `H1CBox3 L →L[ℝ] H1Box3 L`. -/
noncomputable def h1CFst (L : ℝ) : H1CBox3 L →L[ℝ] H1Box3 L :=
  LinearMap.mkContinuous
    { toFun := fun u => u.ofLp.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      change ‖u.ofLp.1‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖u.ofLp.1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [h1C_norm_sq]; linarith [sq_nonneg ‖u.ofLp.2‖]
      nlinarith [norm_nonneg u.ofLp.1, norm_nonneg u]

/-- Second projection `H1CBox3 L →L[ℝ] H1Box3 L`. -/
noncomputable def h1CSnd (L : ℝ) : H1CBox3 L →L[ℝ] H1Box3 L :=
  LinearMap.mkContinuous
    { toFun := fun u => u.ofLp.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      change ‖u.ofLp.2‖ ≤ 1 * ‖u‖
      rw [one_mul]
      have hsq : ‖u.ofLp.2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [h1C_norm_sq]; linarith [sq_nonneg ‖u.ofLp.1‖]
      nlinarith [norm_nonneg u.ofLp.2, norm_nonneg u]

@[simp] lemma h1CFst_apply (L : ℝ) (u : H1CBox3 L) : h1CFst L u = u.ofLp.1 := rfl
@[simp] lemma h1CSnd_apply (L : ℝ) (u : H1CBox3 L) : h1CSnd L u = u.ofLp.2 := rfl

/-- Canonical inclusion `H10CBox3 L hL →L[ℝ] H1CBox3 L`. -/
noncomputable def h10CToH1C (L : ℝ) (hL : 0 < L) : H10CBox3 L hL →L[ℝ] H1CBox3 L :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 ((u.ofLp.1 : H1Box3 L), (u.ofLp.2 : H1Box3 L))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      change ‖(WithLp.toLp 2 ((u.ofLp.1 : H1Box3 L), (u.ofLp.2 : H1Box3 L)) : H1CBox3 L)‖ ≤ 1 * ‖u‖
      have h1 : ‖(WithLp.toLp 2 ((u.ofLp.1 : H1Box3 L), (u.ofLp.2 : H1Box3 L)) : H1CBox3 L)‖ =
          ‖u‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1C_norm_sq, h10C_norm_sq]
        rfl
      rw [h1, one_mul]

/-- `h10CToH1C` is an isometric embedding. -/
lemma h10CToH1C_norm (L : ℝ) (hL : 0 < L) (u : H10CBox3 L hL) :
    ‖h10CToH1C L hL u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1C_norm_sq, h10C_norm_sq]
  rfl

/-- Embed a smooth complex function `(u_r, u_i)` (`C¹`) into `H1CBox3 L`. -/
noncomputable def embH1Mag (L : ℝ) (hL : 0 < L) (ur ui : R3 → ℝ)
    (hur : ContDiff ℝ 1 ur) (hui : ContDiff ℝ 1 ui) : H1CBox3 L :=
  WithLp.toLp 2 (embH1 L hL ur hur, embH1 L hL ui hui)

/-- Multiplication by a continuous vector field `A : R3 → EuclideanSpace ℝ (Fin 3)` sending
`L²(Q_L; ℝ)` into `L²(Q_L; ℝ³)` (bounded by `M_A` on `closedBox3 L`). -/
noncomputable def mulVecFieldLp {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A) :
    Lp ℝ 2 (μBox3 L) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) := by
  have hmem : ∀ f : Lp ℝ 2 (μBox3 L),
      MemLp (fun x => f x • A x) 2 (μBox3 L) := fun f => by
    have haesm : AEStronglyMeasurable (fun x => f x • A x) (μBox3 L) :=
      (Lp.aestronglyMeasurable f).smul hA_cont.aestronglyMeasurable
    refine MemLp.mono' ((Lp.memLp f).norm.const_mul M_A) haesm ?_
    have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
      unfold μBox3
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
      exact boxSetND_subset_closedBox3 L hx
    filter_upwards [hbox] with x hx
    rw [norm_smul, mul_comm M_A]
    exact mul_le_mul_of_nonneg_left (hA_bd x hx) (norm_nonneg _)
  refine LinearMap.mkContinuous
    { toFun := fun f => (hmem f).toLp (fun x => f x • A x)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [(hmem (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem f₁).toLp _) ((hmem f₂).toLp _),
          (hmem f₁).coeFn_toLp, (hmem f₂).coeFn_toLp, Lp.coeFn_add f₁ f₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, add_smul]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
          (hmem f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, mul_smul] }
    M_A fun f => by
      have hnorm : ‖(hmem f).toLp (fun x => f x • A x)‖ ≤ ‖M_A • f‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have he : eLpNorm ((hmem f).toLp (fun x => f x • A x)) 2 (μBox3 L) ≤
            eLpNorm (M_A • f) 2 (μBox3 L) := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
          have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
            unfold μBox3
            filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
            exact boxSetND_subset_closedBox3 L hx
          filter_upwards [(hmem f).coeFn_toLp, Lp.coeFn_smul M_A f, hbox] with x h1 h2 hx
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul, abs_of_nonneg hMA, mul_comm M_A]
          exact mul_le_mul_of_nonneg_left (hA_bd x hx) (abs_nonneg _)
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (M_A • f)) he
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMA] using hnorm

/-- Multiplication by a continuous scalar potential `q : R3 → ℝ` on `L²(Q_L; ℝ)` (bounded by `M_q`
on `closedBox3 L`). -/
noncomputable def mulScalarFieldLp {L M_q : ℝ} (hMq : 0 ≤ M_q)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q) :
    Lp ℝ 2 (μBox3 L) →L[ℝ] Lp ℝ 2 (μBox3 L) := by
  have hmem : ∀ f : Lp ℝ 2 (μBox3 L), MemLp (fun x => q x * f x) 2 (μBox3 L) := fun f => by
    have haesm : AEStronglyMeasurable (fun x => q x * f x) (μBox3 L) :=
      hq_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
    refine MemLp.mono' ((Lp.memLp f).norm.const_mul M_q) haesm ?_
    have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
      unfold μBox3
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
      exact boxSetND_subset_closedBox3 L hx
    filter_upwards [hbox] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hq_bd x hx) (norm_nonneg _)
  refine LinearMap.mkContinuous
    { toFun := fun f => (hmem f).toLp (fun x => q x * f x)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [(hmem (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem f₁).toLp _) ((hmem f₂).toLp _),
          (hmem f₁).coeFn_toLp, (hmem f₂).coeFn_toLp, Lp.coeFn_add f₁ f₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
          (hmem f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    M_q fun f => by
      have hnorm : ‖(hmem f).toLp (fun x => q x * f x)‖ ≤ ‖M_q • f‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have he : eLpNorm ((hmem f).toLp (fun x => q x * f x)) 2 (μBox3 L) ≤
            eLpNorm (M_q • f) 2 (μBox3 L) := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
          have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
            unfold μBox3
            filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
            exact boxSetND_subset_closedBox3 L hx
          filter_upwards [(hmem f).coeFn_toLp, Lp.coeFn_smul M_q f, hbox] with x h1 h2 hx
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_of_nonneg hMq]
          exact mul_le_mul_of_nonneg_right (hq_bd x hx) (abs_nonneg _)
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (M_q • f)) he
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMq] using hnorm

/-- Real part of the magnetic covariant derivative `Re((-i ∇ + A)(u_r + i u_i)) = ∇u_i + A u_r`. -/
noncomputable def magCovReLp {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A) :
    H1CBox3 L →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) :=
  ((h1GradLp L).comp (h1CSnd L)) +
  ((mulVecFieldLp hMA hA_cont hA_bd).comp ((h1ValLp L).comp (h1CFst L)))

/-- Imaginary part of the magnetic covariant derivative
`Im((-i ∇ + A)(u_r + i u_i)) = -∇u_r + A u_i`. -/
noncomputable def magCovImLp {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A) :
    H1CBox3 L →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) :=
  -((h1GradLp L).comp (h1CFst L)) +
  ((mulVecFieldLp hMA hA_cont hA_bd).comp ((h1ValLp L).comp (h1CSnd L)))

/-- Real-symmetric weak magnetic Schrödinger energy bilinear form on `H¹(Q_L; ℂ)`:
`Re ∫_{Q_L} (⟨(-i ∇ + A) u, (-i ∇ + A) v⟩ + q u v̄) dx`. -/
noncomputable def magSchrodForm {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : H1CBox3 L) : ℝ :=
  ⟪magCovReLp hMA hA_cont hA_bd u, magCovReLp hMA hA_cont hA_bd v⟫ +
  ⟪magCovImLp hMA hA_cont hA_bd u, magCovImLp hMA hA_cont hA_bd v⟫ +
  ⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
  ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫

end WeakMagSchrodDtN

/-! Symmetry, linearity, boundedness, coercivity, and Lax–Milgram solver for `magSchrodForm`. -/
section WeakMagSchrodSolver

/-- Pointwise `coeFn` characterization of `mulVecFieldLp`. -/
lemma mulVecFieldLp_coeFn {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A) (f : Lp ℝ 2 (μBox3 L)) :
    (mulVecFieldLp hMA hA_cont hA_bd f) =ᵐ[μBox3 L] fun x => f x • A x := by
  unfold mulVecFieldLp
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Pointwise `coeFn` characterization of `mulScalarFieldLp`. -/
lemma mulScalarFieldLp_coeFn {L M_q : ℝ} (hMq : 0 ≤ M_q)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (f : Lp ℝ 2 (μBox3 L)) :
    (mulScalarFieldLp hMq hq_cont hq_bd f) =ᵐ[μBox3 L] fun x => q x * f x := by
  unfold mulScalarFieldLp
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Norm bound `‖mulVecFieldLp ... f‖ ≤ M_A * ‖f‖`. -/
lemma mulVecFieldLp_norm_le {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A) (f : Lp ℝ 2 (μBox3 L)) :
    ‖mulVecFieldLp hMA hA_cont hA_bd f‖ ≤ M_A * ‖f‖ := by
  have hnorm : ‖mulVecFieldLp hMA hA_cont hA_bd f‖ ≤ ‖M_A • f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (M_A • f)) ?_
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
      unfold μBox3
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
      exact boxSetND_subset_closedBox3 L hx
    filter_upwards [mulVecFieldLp_coeFn hMA hA_cont hA_bd f, Lp.coeFn_smul M_A f, hbox] with
      x h1 h2 hx
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hMA, mul_comm M_A]
    exact mul_le_mul_of_nonneg_left (hA_bd x hx) (abs_nonneg _)
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMA] using hnorm

/-- Norm bound `‖mulScalarFieldLp ... f‖ ≤ M_q * ‖f‖`. -/
lemma mulScalarFieldLp_norm_le {L M_q : ℝ} (hMq : 0 ≤ M_q)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (f : Lp ℝ 2 (μBox3 L)) :
    ‖mulScalarFieldLp hMq hq_cont hq_bd f‖ ≤ M_q * ‖f‖ := by
  have hnorm : ‖mulScalarFieldLp hMq hq_cont hq_bd f‖ ≤ ‖M_q • f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (M_q • f)) ?_
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
      unfold μBox3
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
      exact boxSetND_subset_closedBox3 L hx
    filter_upwards [mulScalarFieldLp_coeFn hMq hq_cont hq_bd f, Lp.coeFn_smul M_q f, hbox] with
      x h1 h2 hx
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg hMq]
    exact mul_le_mul_of_nonneg_right (hq_bd x hx) (abs_nonneg _)
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hMq] using hnorm

/-- Exact real symmetry of the magnetic Schrödinger form: `B_{A, q}(u, v) = B_{A, q}(v, u)`. -/
theorem magSchrodForm_symm {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : H1CBox3 L) :
    magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v =
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd v u := by
  have hq_sym : ∀ f g : Lp ℝ 2 (μBox3 L),
      ⟪f, mulScalarFieldLp hMq hq_cont hq_bd g⟫ =
        ⟪g, mulScalarFieldLp hMq hq_cont hq_bd f⟫ := fun f g => by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulScalarFieldLp_coeFn hMq hq_cont hq_bd g,
      mulScalarFieldLp_coeFn hMq hq_cont hq_bd f] with x hg hf
    rw [hg, hf, RCLike.inner_apply, RCLike.inner_apply]
    simp only [conj_trivial]; ring
  unfold magSchrodForm
  rw [real_inner_comm (magCovReLp hMA hA_cont hA_bd u),
    real_inner_comm (magCovImLp hMA hA_cont hA_bd u),
    hq_sym (h1ValLp L u.ofLp.1) (h1ValLp L v.ofLp.1),
    hq_sym (h1ValLp L u.ofLp.2) (h1ValLp L v.ofLp.2)]

/-- Continuous bilinear form version of `magSchrodForm` on `H1CBox3 L`. -/
lemma magSchrodForm_bound {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : H1CBox3 L) :
    |magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v| ≤
      (2 * (1 + M_A) ^ 2 + M_q + 1) * ‖u‖ * ‖v‖ := by
  let M : ℝ := 2 * (1 + M_A) ^ 2 + M_q + 1
  have hcov_norm : ∀ u : H1CBox3 L,
      ‖magCovReLp hMA hA_cont hA_bd u‖ ≤ (1 + M_A) * ‖u‖ ∧
      ‖magCovImLp hMA hA_cont hA_bd u‖ ≤ (1 + M_A) * ‖u‖ := fun u => by
    have hu1 : ‖u.ofLp.1‖ ≤ ‖u‖ := by
      have hsq : ‖u.ofLp.1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [h1C_norm_sq]; linarith [sq_nonneg ‖u.ofLp.2‖]
      nlinarith [norm_nonneg u.ofLp.1, norm_nonneg u]
    have hu2 : ‖u.ofLp.2‖ ≤ ‖u‖ := by
      have hsq : ‖u.ofLp.2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [h1C_norm_sq]; linarith [sq_nonneg ‖u.ofLp.1‖]
      nlinarith [norm_nonneg u.ofLp.2, norm_nonneg u]
    have hg1 : ‖h1GradLp L u.ofLp.1‖ ≤ ‖u.ofLp.1‖ := by
      have h := h1_norm_sq_eq L u.ofLp.1
      unfold h1ValNormSq h1GradNormSq at h
      nlinarith [norm_nonneg (h1GradLp L u.ofLp.1), norm_nonneg u.ofLp.1,
        sq_nonneg ‖h1ValLp L u.ofLp.1‖]
    have hg2 : ‖h1GradLp L u.ofLp.2‖ ≤ ‖u.ofLp.2‖ := by
      have h := h1_norm_sq_eq L u.ofLp.2
      unfold h1ValNormSq h1GradNormSq at h
      nlinarith [norm_nonneg (h1GradLp L u.ofLp.2), norm_nonneg u.ofLp.2,
        sq_nonneg ‖h1ValLp L u.ofLp.2‖]
    have hv1 : ‖h1ValLp L u.ofLp.1‖ ≤ ‖u.ofLp.1‖ := by
      have h := h1_norm_sq_eq L u.ofLp.1
      unfold h1ValNormSq h1GradNormSq at h
      nlinarith [norm_nonneg (h1ValLp L u.ofLp.1), norm_nonneg u.ofLp.1,
        sq_nonneg ‖h1GradLp L u.ofLp.1‖]
    have hv2 : ‖h1ValLp L u.ofLp.2‖ ≤ ‖u.ofLp.2‖ := by
      have h := h1_norm_sq_eq L u.ofLp.2
      unfold h1ValNormSq h1GradNormSq at h
      nlinarith [norm_nonneg (h1ValLp L u.ofLp.2), norm_nonneg u.ofLp.2,
        sq_nonneg ‖h1GradLp L u.ofLp.2‖]
    constructor
    · calc ‖magCovReLp hMA hA_cont hA_bd u‖
          = ‖h1GradLp L u.ofLp.2 + mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1)‖ := rfl
        _ ≤ ‖h1GradLp L u.ofLp.2‖ + ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1)‖ :=
            norm_add_le _ _
        _ ≤ ‖u.ofLp.2‖ + M_A * ‖h1ValLp L u.ofLp.1‖ :=
            add_le_add hg2 (mulVecFieldLp_norm_le hMA hA_cont hA_bd _)
        _ ≤ ‖u‖ + M_A * ‖u‖ :=
            add_le_add hu2 (mul_le_mul_of_nonneg_left (hv1.trans hu1) hMA)
        _ = (1 + M_A) * ‖u‖ := by ring
    · calc ‖magCovImLp hMA hA_cont hA_bd u‖
          = ‖-(h1GradLp L u.ofLp.1) + mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2)‖ := rfl
        _ ≤ ‖-(h1GradLp L u.ofLp.1)‖ + ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2)‖ :=
            norm_add_le _ _
        _ = ‖h1GradLp L u.ofLp.1‖ + ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2)‖ := by
            rw [norm_neg]
        _ ≤ ‖u.ofLp.1‖ + M_A * ‖h1ValLp L u.ofLp.2‖ :=
            add_le_add hg1 (mulVecFieldLp_norm_le hMA hA_cont hA_bd _)
        _ ≤ ‖u‖ + M_A * ‖u‖ :=
            add_le_add hu1 (mul_le_mul_of_nonneg_left (hv2.trans hu2) hMA)
        _ = (1 + M_A) * ‖u‖ := by ring
  suffices h : |magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v| ≤ M * ‖u‖ * ‖v‖ from h
  · have hu1 : ‖h1ValLp L u.ofLp.1‖ ≤ ‖u‖ := by
      have h := h1_norm_sq_eq L u.ofLp.1; unfold h1ValNormSq h1GradNormSq at h
      have h2 : ‖u.ofLp.1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [h1C_norm_sq]; linarith [sq_nonneg ‖u.ofLp.2‖]
      nlinarith [norm_nonneg (h1ValLp L u.ofLp.1), norm_nonneg u.ofLp.1, norm_nonneg u,
        sq_nonneg ‖h1GradLp L u.ofLp.1‖]
    have hu2 : ‖h1ValLp L u.ofLp.2‖ ≤ ‖u‖ := by
      have h := h1_norm_sq_eq L u.ofLp.2; unfold h1ValNormSq h1GradNormSq at h
      have h2 : ‖u.ofLp.2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [h1C_norm_sq]; linarith [sq_nonneg ‖u.ofLp.1‖]
      nlinarith [norm_nonneg (h1ValLp L u.ofLp.2), norm_nonneg u.ofLp.2, norm_nonneg u,
        sq_nonneg ‖h1GradLp L u.ofLp.2‖]
    have hv1 : ‖h1ValLp L v.ofLp.1‖ ≤ ‖v‖ := by
      have h := h1_norm_sq_eq L v.ofLp.1; unfold h1ValNormSq h1GradNormSq at h
      have h2 : ‖v.ofLp.1‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [h1C_norm_sq]; linarith [sq_nonneg ‖v.ofLp.2‖]
      nlinarith [norm_nonneg (h1ValLp L v.ofLp.1), norm_nonneg v.ofLp.1, norm_nonneg v,
        sq_nonneg ‖h1GradLp L v.ofLp.1‖]
    have hv2 : ‖h1ValLp L v.ofLp.2‖ ≤ ‖v‖ := by
      have h := h1_norm_sq_eq L v.ofLp.2; unfold h1ValNormSq h1GradNormSq at h
      have h2 : ‖v.ofLp.2‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [h1C_norm_sq]; linarith [sq_nonneg ‖v.ofLp.1‖]
      nlinarith [norm_nonneg (h1ValLp L v.ofLp.2), norm_nonneg v.ofLp.2, norm_nonneg v,
        sq_nonneg ‖h1GradLp L v.ofLp.2‖]
    obtain ⟨hur, hui⟩ := hcov_norm u
    obtain ⟨hvr, hvi⟩ := hcov_norm v
    have ht1 : |⟪magCovReLp hMA hA_cont hA_bd u, magCovReLp hMA hA_cont hA_bd v⟫| ≤
        (1 + M_A) ^ 2 * ‖u‖ * ‖v‖ := by
      calc |⟪magCovReLp hMA hA_cont hA_bd u, magCovReLp hMA hA_cont hA_bd v⟫|
          ≤ ‖magCovReLp hMA hA_cont hA_bd u‖ * ‖magCovReLp hMA hA_cont hA_bd v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ((1 + M_A) * ‖u‖) * ((1 + M_A) * ‖v‖) :=
            mul_le_mul hur hvr (norm_nonneg _) (by positivity)
        _ = (1 + M_A) ^ 2 * ‖u‖ * ‖v‖ := by ring
    have ht2 : |⟪magCovImLp hMA hA_cont hA_bd u, magCovImLp hMA hA_cont hA_bd v⟫| ≤
        (1 + M_A) ^ 2 * ‖u‖ * ‖v‖ := by
      calc |⟪magCovImLp hMA hA_cont hA_bd u, magCovImLp hMA hA_cont hA_bd v⟫|
          ≤ ‖magCovImLp hMA hA_cont hA_bd u‖ * ‖magCovImLp hMA hA_cont hA_bd v‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ((1 + M_A) * ‖u‖) * ((1 + M_A) * ‖v‖) :=
            mul_le_mul hui hvi (norm_nonneg _) (by positivity)
        _ = (1 + M_A) ^ 2 * ‖u‖ * ‖v‖ := by ring
    have hq_cs : |⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
        ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫| ≤
        M_q * ‖u‖ * ‖v‖ := by
      have h1 : |⟪h1ValLp L u.ofLp.1,
          mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫| ≤
          ‖h1ValLp L u.ofLp.1‖ * (M_q * ‖h1ValLp L v.ofLp.1‖) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (mulScalarFieldLp_norm_le hMq hq_cont hq_bd _) (norm_nonneg _))
      have h2 : |⟪h1ValLp L u.ofLp.2,
          mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫| ≤
          ‖h1ValLp L u.ofLp.2‖ * (M_q * ‖h1ValLp L v.ofLp.2‖) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (mulScalarFieldLp_norm_le hMq hq_cont hq_bd _) (norm_nonneg _))
      have hcs : ‖h1ValLp L u.ofLp.1‖ * ‖h1ValLp L v.ofLp.1‖ +
          ‖h1ValLp L u.ofLp.2‖ * ‖h1ValLp L v.ofLp.2‖ ≤ ‖u‖ * ‖v‖ := by
        have hu_sum : ‖h1ValLp L u.ofLp.1‖ ^ 2 + ‖h1ValLp L u.ofLp.2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          rw [h1C_norm_sq, h1_norm_sq_eq, h1_norm_sq_eq]
          unfold h1ValNormSq h1GradNormSq
          linarith [sq_nonneg ‖h1GradLp L u.ofLp.1‖, sq_nonneg ‖h1GradLp L u.ofLp.2‖]
        have hv_sum : ‖h1ValLp L v.ofLp.1‖ ^ 2 + ‖h1ValLp L v.ofLp.2‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [h1C_norm_sq, h1_norm_sq_eq, h1_norm_sq_eq]
          unfold h1ValNormSq h1GradNormSq
          linarith [sq_nonneg ‖h1GradLp L v.ofLp.1‖, sq_nonneg ‖h1GradLp L v.ofLp.2‖]
        exact real_cs2
          (norm_nonneg _) (norm_nonneg _) hu_sum hv_sum
      calc |⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
            ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫|
          ≤ _ + _ := abs_add_le _ _
        _ ≤ M_q * (‖h1ValLp L u.ofLp.1‖ * ‖h1ValLp L v.ofLp.1‖ +
            ‖h1ValLp L u.ofLp.2‖ * ‖h1ValLp L v.ofLp.2‖) := by linarith
        _ ≤ M_q * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs hMq
        _ = M_q * ‖u‖ * ‖v‖ := by ring
    unfold magSchrodForm
    have hrew : ⟪magCovReLp hMA hA_cont hA_bd u, magCovReLp hMA hA_cont hA_bd v⟫ +
        ⟪magCovImLp hMA hA_cont hA_bd u, magCovImLp hMA hA_cont hA_bd v⟫ +
        ⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
        ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫ =
        (⟪magCovReLp hMA hA_cont hA_bd u, magCovReLp hMA hA_cont hA_bd v⟫ +
         ⟪magCovImLp hMA hA_cont hA_bd u, magCovImLp hMA hA_cont hA_bd v⟫) +
        (⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
         ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫) := by ring
    rw [hrew]
    have htri1 := abs_add_le
      (⟪magCovReLp hMA hA_cont hA_bd u, magCovReLp hMA hA_cont hA_bd v⟫ +
       ⟪magCovImLp hMA hA_cont hA_bd u, magCovImLp hMA hA_cont hA_bd v⟫)
      (⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
       ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫)
    have htri2 := abs_add_le
      ⟪magCovReLp hMA hA_cont hA_bd u, magCovReLp hMA hA_cont hA_bd v⟫
      ⟪magCovImLp hMA hA_cont hA_bd u, magCovImLp hMA hA_cont hA_bd v⟫
    have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
    dsimp only [M]; linarith [ht1, ht2, hq_cs, htri1, htri2, hnn]

noncomputable def magSchrodBilinCLM {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q) :
    H1CBox3 L →L[ℝ] H1CBox3 L →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v
          map_add' := fun v₁ v₂ => by
            unfold magSchrodForm
            simp only [map_add, inner_add_right, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]; ring
          map_smul' := fun c v => by
            unfold magSchrodForm
            simp only [map_smul, inner_smul_right, RingHom.id_apply, WithLp.ofLp_smul,
              Prod.smul_fst, Prod.smul_snd]; ring }
      map_add' := fun u₁ u₂ => by
        ext v; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        unfold magSchrodForm
        simp only [map_add, inner_add_left, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun c u => by
        ext v; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
        unfold magSchrodForm
        simp only [map_smul, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply,
          WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd]; ring }
    (2 * (1 + M_A) ^ 2 + M_q + 1) fun u v =>
      magSchrodForm_bound hMA hMq hA_cont hA_bd hq_cont hq_bd u v

/-- **Unified Coercivity of the Weak `H¹₀(Q_L; ℂ)` Magnetic Schrödinger Energy Form:**
Under the unified condition `M_A² - q_min < 6 / L²` (which covers BOTH pure magnetic `q ≥ 0` with
`‖A‖_∞ < √6 / L` AND arbitrarily large `A` whenever `q ≥ ‖A‖²`!), `magSchrodForm` is strictly
coercive on `H10CBox3 L hL` with explicit constant
`α = (1/2 - max (M_A² - q_min) 0 * (L² / 12)) / (1 + L² / 12) > 0`! -/
theorem magSchrodForm_coercive {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (u : H10CBox3 L hL) :
    ((1 / 2 - max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12)) / (1 + L ^ 2 / 12)) * ‖u‖ ^ 2 ≤
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd
        (h10CToH1C L hL u) (h10CToH1C L hL u) := by
  set u1 : H1Box3 L := (u.ofLp.1 : H1Box3 L)
  set u2 : H1Box3 L := (u.ofLp.2 : H1Box3 L)
  have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
    unfold μBox3
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
    exact boxSetND_subset_closedBox3 L hx
  -- Young's inequality in L²: `‖a + b‖² ≥ (1/2) ‖a‖² - ‖b‖²`
  have hyoung : ∀ (a b : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)),
      (1 / 2 : ℝ) * ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ ⟪a + b, a + b⟫ := fun a b => by
    rw [real_inner_self_eq_norm_sq]
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖a + (2 : ℝ) • b‖ ^ 2 := by positivity
    have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_add_sq_real a b
    have h2 : ‖a + (2 : ℝ) • b‖ ^ 2 = ‖a‖ ^ 2 + 4 * ⟪a, b⟫ + 4 * ‖b‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        inner_smul_right]
      ring
    linarith
  have hre_lb : (1 / 2 : ℝ) * h1GradNormSq L u2 - M_A ^ 2 * h1ValNormSq L u1 ≤
      ⟪magCovReLp hMA hA_cont hA_bd (h10CToH1C L hL u),
       magCovReLp hMA hA_cont hA_bd (h10CToH1C L hL u)⟫ := by
    have h1 := hyoung (h1GradLp L u2) (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u1))
    have h2 : ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u1)‖ ^ 2 ≤
        M_A ^ 2 * ‖h1ValLp L u1‖ ^ 2 := by
      have hn := mulVecFieldLp_norm_le hMA hA_cont hA_bd (h1ValLp L u1)
      have hsq : ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u1)‖ ^ 2 ≤
          (M_A * ‖h1ValLp L u1‖) ^ 2 := by
        nlinarith [norm_nonneg (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u1))]
      linarith [show (M_A * ‖h1ValLp L u1‖) ^ 2 = M_A ^ 2 * ‖h1ValLp L u1‖ ^ 2 by ring]
    unfold h1GradNormSq h1ValNormSq
    change (1 / 2 : ℝ) * ‖h1GradLp L u2‖ ^ 2 - M_A ^ 2 * ‖h1ValLp L u1‖ ^ 2 ≤
      ⟪h1GradLp L u2 + mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u1),
       h1GradLp L u2 + mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u1)⟫
    linarith
  have him_lb : (1 / 2 : ℝ) * h1GradNormSq L u1 - M_A ^ 2 * h1ValNormSq L u2 ≤
      ⟪magCovImLp hMA hA_cont hA_bd (h10CToH1C L hL u),
       magCovImLp hMA hA_cont hA_bd (h10CToH1C L hL u)⟫ := by
    have h1 := hyoung (-(h1GradLp L u1)) (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u2))
    rw [norm_neg] at h1
    have h2 : ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u2)‖ ^ 2 ≤
        M_A ^ 2 * ‖h1ValLp L u2‖ ^ 2 := by
      have hn := mulVecFieldLp_norm_le hMA hA_cont hA_bd (h1ValLp L u2)
      have hsq : ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u2)‖ ^ 2 ≤
          (M_A * ‖h1ValLp L u2‖) ^ 2 := by
        nlinarith [norm_nonneg (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u2))]
      linarith [show (M_A * ‖h1ValLp L u2‖) ^ 2 = M_A ^ 2 * ‖h1ValLp L u2‖ ^ 2 by ring]
    unfold h1GradNormSq h1ValNormSq
    change (1 / 2 : ℝ) * ‖h1GradLp L u1‖ ^ 2 - M_A ^ 2 * ‖h1ValLp L u2‖ ^ 2 ≤
      ⟪-(h1GradLp L u1) + mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u2),
       -(h1GradLp L u1) + mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u2)⟫
    linarith
  have hq_lb : ∀ f : Lp ℝ 2 (μBox3 L),
      q_min * ‖f‖ ^ 2 ≤ ⟪f, mulScalarFieldLp hMq hq_cont hq_bd f⟫ := fun f => by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
      ← integral_const_mul]
    refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) f f).const_mul q_min)
      (L2.integrable_inner (𝕜 := ℝ) f (mulScalarFieldLp hMq hq_cont hq_bd f)) ?_
    filter_upwards [hbox, mulScalarFieldLp_coeFn hMq hq_cont hq_bd f] with x hx hqf
    rw [hqf, RCLike.inner_apply, RCLike.inner_apply]
    simp only [conj_trivial]
    have hsq : 0 ≤ f x * f x := mul_self_nonneg (f x)
    have hmul := mul_le_mul_of_nonneg_right (hq_min x hx) hsq
    linarith
  have hq1 := hq_lb (h1ValLp L u1)
  have hq2 := hq_lb (h1ValLp L u2)
  have htot : (1 / 2 : ℝ) * (h1GradNormSq L u1 + h1GradNormSq L u2) -
      max (M_A ^ 2 - q_min) 0 * (h1ValNormSq L u1 + h1ValNormSq L u2) ≤
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd
        (h10CToH1C L hL u) (h10CToH1C L hL u) := by
    have hm : M_A ^ 2 - q_min ≤ max (M_A ^ 2 - q_min) 0 := le_max_left _ _
    have hV_nn : 0 ≤ h1ValNormSq L u1 + h1ValNormSq L u2 := by
      unfold h1ValNormSq; positivity
    have hmul : (M_A ^ 2 - q_min) * (h1ValNormSq L u1 + h1ValNormSq L u2) ≤
        max (M_A ^ 2 - q_min) 0 * (h1ValNormSq L u1 + h1ValNormSq L u2) :=
      mul_le_mul_of_nonneg_right hm hV_nn
    unfold magSchrodForm h1ValNormSq at *
    change _ ≤ ⟪magCovReLp hMA hA_cont hA_bd (h10CToH1C L hL u),
        magCovReLp hMA hA_cont hA_bd (h10CToH1C L hL u)⟫ +
      ⟪magCovImLp hMA hA_cont hA_bd (h10CToH1C L hL u),
        magCovImLp hMA hA_cont hA_bd (h10CToH1C L hL u)⟫ +
      ⟪h1ValLp L u1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L u1)⟫ +
      ⟪h1ValLp L u2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L u2)⟫
    linarith
  have hp1 := h10_poincare_ineq hL u.ofLp.1.2
  have hp2 := h10_poincare_ineq hL u.ofLp.2.2
  have hV_le : h1ValNormSq L u1 + h1ValNormSq L u2 ≤
      (L ^ 2 / 12) * (h1GradNormSq L u1 + h1GradNormSq L u2) := by linarith
  have hmax_nn : 0 ≤ max (M_A ^ 2 - q_min) 0 := le_max_right _ _
  have hcoef_pos : 0 < 1 / 2 - max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12) := by
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
    have hlt : max (M_A ^ 2 - q_min) 0 < 6 / L ^ 2 := max_lt hcoerc (by positivity)
    have hmul : max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12) < (6 / L ^ 2) * (L ^ 2 / 12) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have heq : (6 / L ^ 2) * (L ^ 2 / 12) = 1 / 2 := by field_simp [hL2.ne']; ring
    linarith
  have hnorm_le : ‖u‖ ^ 2 ≤ (1 + L ^ 2 / 12) * (h1GradNormSq L u1 + h1GradNormSq L u2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have h1 := h10_norm_sq_le_grad hL u.ofLp.1.2
    have h2 := h10_norm_sq_le_grad hL u.ofLp.2.2
    change ‖u1‖ ^ 2 + ‖u2‖ ^ 2 ≤ _
    linarith
  have hden_pos : 0 < 1 + L ^ 2 / 12 := by positivity
  have hstep1 : ((1 / 2 - max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12)) / (1 + L ^ 2 / 12)) * ‖u‖ ^ 2 ≤
      (1 / 2 - max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12)) *
        (h1GradNormSq L u1 + h1GradNormSq L u2) := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_le
      (div_nonneg hcoef_pos.le hden_pos.le)
    refine hmul.trans_eq ?_
    field_simp [hden_pos.ne']
  have hstep2 : (1 / 2 - max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12)) *
        (h1GradNormSq L u1 + h1GradNormSq L u2) ≤
      (1 / 2 : ℝ) * (h1GradNormSq L u1 + h1GradNormSq L u2) -
        max (M_A ^ 2 - q_min) 0 * (h1ValNormSq L u1 + h1ValNormSq L u2) := by
    have hmul := mul_le_mul_of_nonneg_left hV_le hmax_nn
    linarith
  exact hstep1.trans (hstep2.trans htot)

end WeakMagSchrodSolver

section WeakMagSchrodLiftAndDtN

private lemma magSchrodForm_add_left {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u₁ u₂ v : H1CBox3 L) :
    magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (u₁ + u₂) v =
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u₁ v +
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u₂ v :=
  congrArg (fun F => F v) ((magSchrodBilinCLM hMA hMq hA_cont hA_bd hq_cont hq_bd).map_add u₁ u₂)

private lemma h10CToH1C_add_sub_fst (L : ℝ) (hL : 0 < L) (g : H1CBox3 L) (w : H10CBox3 L hL) :
    (g + h10CToH1C L hL w).ofLp.1 - g.ofLp.1 = w.ofLp.1.1 := by
  have h1 : (g + h10CToH1C L hL w).ofLp.1 = g.ofLp.1 + w.ofLp.1.1 := rfl
  rw [h1]
  exact add_sub_cancel_left g.ofLp.1 w.ofLp.1.1

private lemma h10CToH1C_add_sub_snd (L : ℝ) (hL : 0 < L) (g : H1CBox3 L) (w : H10CBox3 L hL) :
    (g + h10CToH1C L hL w).ofLp.2 - g.ofLp.2 = w.ofLp.2.1 := by
  have h1 : (g + h10CToH1C L hL w).ofLp.2 = g.ofLp.2 + w.ofLp.2.1 := rfl
  rw [h1]
  exact add_sub_cancel_left g.ofLp.2 w.ofLp.2.1

private lemma hilbert_lax_milgram_pair {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α M M_ℓ : ℝ} (hα : 0 < α) (hM : 0 < M)
    (B : H → H → H → H → ℝ)
    (hB_add_l : ∀ u1 u2 w1 w2 v1 v2 : H,
      B (u1 + w1) (u2 + w2) v1 v2 = B u1 u2 v1 v2 + B w1 w2 v1 v2)
    (hB_smul_l : ∀ (c : ℝ) (u1 u2 v1 v2 : H),
      B (c • u1) (c • u2) v1 v2 = c * B u1 u2 v1 v2)
    (hB_add_r : ∀ u1 u2 v1 v2 z1 z2 : H,
      B u1 u2 (v1 + z1) (v2 + z2) = B u1 u2 v1 v2 + B u1 u2 z1 z2)
    (hB_smul_r : ∀ (c : ℝ) (u1 u2 v1 v2 : H),
      B u1 u2 (c • v1) (c • v2) = c * B u1 u2 v1 v2)
    (hB_bd : ∀ u1 u2 v1 v2 : H, |B u1 u2 v1 v2| ≤
      M * Real.sqrt (‖u1‖ ^ 2 + ‖u2‖ ^ 2) * Real.sqrt (‖v1‖ ^ 2 + ‖v2‖ ^ 2))
    (hB_coerc : ∀ u1 u2 : H, α * (‖u1‖ ^ 2 + ‖u2‖ ^ 2) ≤ B u1 u2 u1 u2)
    (ℓ : H → H → ℝ)
    (hℓ_add : ∀ v1 v2 z1 z2 : H, ℓ (v1 + z1) (v2 + z2) = ℓ v1 v2 + ℓ z1 z2)
    (hℓ_smul : ∀ (c : ℝ) (v1 v2 : H), ℓ (c • v1) (c • v2) = c * ℓ v1 v2)
    (hℓ_bd : ∀ v1 v2 : H, |ℓ v1 v2| ≤ M_ℓ * Real.sqrt (‖v1‖ ^ 2 + ‖v2‖ ^ 2)) :
    ∃! p : H × H, ∀ v1 v2 : H, B p.1 p.2 v1 v2 = ℓ v1 v2 := by
  have hnorm_eq : ∀ u : WithLp 2 (H × H), ‖u‖ = Real.sqrt (‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2) := by
    intro u
    have hsq : ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    rw [← hsq, Real.sqrt_sq (norm_nonneg u)]
  let B_lin : WithLp 2 (H × H) →ₗ[ℝ] WithLp 2 (H × H) →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => B u.ofLp.1 u.ofLp.2 v.ofLp.1 v.ofLp.2
          map_add' := fun v z => hB_add_r u.ofLp.1 u.ofLp.2 v.ofLp.1 v.ofLp.2 z.ofLp.1 z.ofLp.2
          map_smul' := fun c v => by
            simpa [smul_eq_mul] using hB_smul_r c u.ofLp.1 u.ofLp.2 v.ofLp.1 v.ofLp.2 }
      map_add' := fun u w => by
        ext v; exact hB_add_l u.ofLp.1 u.ofLp.2 w.ofLp.1 w.ofLp.2 v.ofLp.1 v.ofLp.2
      map_smul' := fun c u => by
        ext v; simpa [smul_eq_mul] using hB_smul_l c u.ofLp.1 u.ofLp.2 v.ofLp.1 v.ofLp.2 }
  let ℓ_lin : WithLp 2 (H × H) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ℓ v.ofLp.1 v.ofLp.2
      map_add' := fun v z => hℓ_add v.ofLp.1 v.ofLp.2 z.ofLp.1 z.ofLp.2
      map_smul' := fun c v => by simpa [smul_eq_mul] using hℓ_smul c v.ofLp.1 v.ofLp.2 }
  have hB_clm_bd : ∀ u v : WithLp 2 (H × H), |B_lin u v| ≤ M * ‖u‖ * ‖v‖ := fun u v => by
    rw [hnorm_eq u, hnorm_eq v]
    exact hB_bd u.ofLp.1 u.ofLp.2 v.ofLp.1 v.ofLp.2
  have hℓ_clm_bd : ∀ v : WithLp 2 (H × H), |ℓ_lin v| ≤ M_ℓ * ‖v‖ := fun v => by
    rw [hnorm_eq v]
    exact hℓ_bd v.ofLp.1 v.ofLp.2
  let B_clm : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ B_lin M fun u v => by simpa [Real.norm_eq_abs] using hB_clm_bd u v
  let ℓ_clm : StrongDual ℝ (WithLp 2 (H × H)) :=
    LinearMap.mkContinuous ℓ_lin M_ℓ fun v => by simpa [Real.norm_eq_abs] using hℓ_clm_bd v
  have hB_coerc' : ∀ u : WithLp 2 (H × H), α * ‖u‖ ^ 2 ≤ B_clm u u := fun u => by
    have hsq : ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    rw [hsq]
    exact hB_coerc u.ofLp.1 u.ofLp.2
  obtain ⟨u, hu, huniq⟩ := hilbert_lax_milgram_exists_unique hα hM B_clm hB_clm_bd hB_coerc' ℓ_clm
  refine ⟨u.ofLp, fun v1 v2 => hu (WithLp.toLp 2 (v1, v2)), fun p hp => ?_⟩
  have heq : WithLp.toLp 2 p = u := huniq (WithLp.toLp 2 p) fun v => hp v.ofLp.1 v.ofLp.2
  exact congrArg WithLp.ofLp heq

private lemma magSchrodForm_smul_left {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (c : ℝ) (u v : H1CBox3 L) :
    magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (c • u) v =
      c * magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v :=
  congrArg (fun F => F v) ((magSchrodBilinCLM hMA hMq hA_cont hA_bd hq_cont hq_bd).map_smul c u)

private lemma magSchrodForm_add_right {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v₁ v₂ : H1CBox3 L) :
    magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u (v₁ + v₂) =
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v₁ +
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v₂ :=
  (magSchrodBilinCLM hMA hMq hA_cont hA_bd hq_cont hq_bd u).map_add v₁ v₂

private lemma magSchrodForm_smul_right {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (c : ℝ) (u v : H1CBox3 L) :
    magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u (c • v) =
      c * magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v :=
  (magSchrodBilinCLM hMA hMq hA_cont hA_bd hq_cont hq_bd u).map_smul c v

private lemma exists_unique_weakMagSchrod_h10 {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (g : H1CBox3 L) :
    ∃! w0 : H10CBox3 L hL, ∀ v : H10CBox3 L hL,
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (h10CToH1C L hL w0) (h10CToH1C L hL v) =
        -magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g (h10CToH1C L hL v) := by
  let M : ℝ := 2 * (1 + M_A) ^ 2 + M_q + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let α : ℝ := (1 / 2 - max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12)) / (1 + L ^ 2 / 12)
  have hα : 0 < α := by
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
    have hlt : max (M_A ^ 2 - q_min) 0 < 6 / L ^ 2 := max_lt hcoerc (by positivity)
    have hmul : max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12) < (6 / L ^ 2) * (L ^ 2 / 12) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have heq : (6 / L ^ 2) * (L ^ 2 / 12) = 1 / 2 := by field_simp [hL2.ne']; ring
    have hnum : 0 < 1 / 2 - max (M_A ^ 2 - q_min) 0 * (L ^ 2 / 12) := by linarith
    exact div_pos hnum (by positivity)
  let mk : H10Box3 L hL → H10Box3 L hL → H1CBox3 L := fun a b => WithLp.toLp 2 (a.1, b.1)
  have hmk_add : ∀ a1 a2 b1 b2 : H10Box3 L hL, mk (a1 + b1) (a2 + b2) = mk a1 a2 + mk b1 b2 :=
    fun _ _ _ _ => rfl
  have hmk_smul : ∀ (c : ℝ) (a1 a2 : H10Box3 L hL), mk (c • a1) (c • a2) = c • mk a1 a2 :=
    fun _ _ _ => rfl
  have hmk_norm : ∀ a1 a2 : H10Box3 L hL, ‖mk a1 a2‖ = Real.sqrt (‖a1‖ ^ 2 + ‖a2‖ ^ 2) := by
    intro a1 a2
    have hsq : ‖mk a1 a2‖ ^ 2 = ‖a1‖ ^ 2 + ‖a2‖ ^ 2 := by rw [h1C_norm_sq]; rfl
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨p, hp, hp_uniq⟩ := hilbert_lax_milgram_pair (H := H10Box3 L hL) hα hM
    (fun u1 u2 v1 v2 => magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (mk u1 u2) (mk v1 v2))
    (fun u1 u2 w1 w2 v1 v2 => by rw [hmk_add, magSchrodForm_add_left])
    (fun c u1 u2 v1 v2 => by rw [hmk_smul, magSchrodForm_smul_left])
    (fun u1 u2 v1 v2 z1 z2 => by rw [hmk_add, magSchrodForm_add_right])
    (fun c u1 u2 v1 v2 => by rw [hmk_smul, magSchrodForm_smul_right])
    (fun u1 u2 v1 v2 => by
      rw [← hmk_norm u1 u2, ← hmk_norm v1 v2]
      exact magSchrodForm_bound hMA hMq hA_cont hA_bd hq_cont hq_bd (mk u1 u2) (mk v1 v2))
    (fun u1 u2 => by
      have hc := magSchrodForm_coercive hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc
        (WithLp.toLp 2 (u1, u2))
      rw [h10C_norm_sq] at hc
      exact hc)
    (fun v1 v2 => -magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd g (mk v1 v2))
    (fun v1 v2 z1 z2 => by rw [hmk_add, magSchrodForm_add_right]; ring)
    (fun c v1 v2 => by rw [hmk_smul, magSchrodForm_smul_right]; ring)
    (M_ℓ := M * ‖g‖)
    (fun v1 v2 => by
      rw [abs_neg, ← hmk_norm v1 v2]
      exact magSchrodForm_bound hMA hMq hA_cont hA_bd hq_cont hq_bd g (mk v1 v2))
  refine ⟨WithLp.toLp 2 p, fun v => hp v.ofLp.1 v.ofLp.2, fun w' hw' => ?_⟩
  have hpeq : w'.ofLp = p := hp_uniq w'.ofLp fun v1 v2 => hw' (WithLp.toLp 2 (v1, v2))
  exact WithLp.ofLp_injective 2 hpeq

/-- **Existence & Uniqueness of Realizable Weak `H¹(Q_L; ℂ)` Magnetic Schrödinger Dirichlet Lifts:**
For ANY continuous `(A, q)` satisfying the unified coercivity threshold `M_A² - q_min < 6 / L²` and
ANY boundary trace `g ∈ H1CBox3 L` (including rough/corner traces!), there exists a UNIQUE
`u ∈ H1CBox3 L` with `u - g ∈ H10CBox3 L hL` and `B_{A, q}(u, v) = 0` for all `v ∈ H10CBox3`. -/
theorem exists_unique_weakMagSchrodLift {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (g : H1CBox3 L) :
    ∃! u : H1CBox3 L,
      (u.ofLp.1 - g.ofLp.1 ∈ H10Box3 L hL ∧ u.ofLp.2 - g.ofLp.2 ∈ H10Box3 L hL) ∧
      ∀ v : H10CBox3 L hL,
        magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u (h10CToH1C L hL v) = 0 := by
  obtain ⟨w0, hw0, hw0_uniq⟩ := exists_unique_weakMagSchrod_h10 hL hMA hMq hA_cont hA_bd hq_cont
    hq_bd hq_min hcoerc g
  refine ⟨g + h10CToH1C L hL w0, ⟨⟨?_, ?_⟩, fun v => ?_⟩, fun u' ⟨⟨hu1, hu2⟩, hu'⟩ => ?_⟩
  · rw [h10CToH1C_add_sub_fst]; exact w0.ofLp.1.2
  · rw [h10CToH1C_add_sub_snd]; exact w0.ofLp.2.2
  · rw [magSchrodForm_add_left, hw0 v]; ring
  · let w' : H10CBox3 L hL :=
      WithLp.toLp 2 (⟨u'.ofLp.1 - g.ofLp.1, hu1⟩, ⟨u'.ofLp.2 - g.ofLp.2, hu2⟩)
    have hu'_eq : u' = g + h10CToH1C L hL w' := by
      apply WithLp.ofLp_injective
      exact Prod.ext (add_sub_cancel g.ofLp.1 u'.ofLp.1).symm
        (add_sub_cancel g.ofLp.2 u'.ofLp.2).symm
    have hw'_eq : w' = w0 := hw0_uniq w' fun v => by
      have h0 := hu' v
      rw [hu'_eq, magSchrodForm_add_left] at h0
      linarith
    rw [hu'_eq, hw'_eq]

/-- Unique weak `H¹(Q_L; ℂ)` magnetic Schrödinger Dirichlet solution with trace `g ∈ H1CBox3 L`. -/
noncomputable def weakMagSchrodLift {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (g : H1CBox3 L) : H1CBox3 L :=
  (exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g).choose

/-- Realizable weak `H¹(Q_L; ℂ)` magnetic Schrödinger Dirichlet-to-Neumann pairing:
`Re ⟨Λ_{A, q} g, h⟩ := B_{A, q}(weakMagSchrodLift g, h)`. -/
noncomputable def weakMagSchrodDtN {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (g h : H1CBox3 L) : ℝ :=
  magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd
    (weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g) h

/-- **Exact Weak `H¹` Magnetic DtN Symmetry & Trace Independence:**
`weakMagSchrodDtN` equals the symmetric energy pairing `B_{A, q}(u_g, u_h)` of the magnetic
Schrödinger lifts, depends ONLY on traces (`g₁ - g₂ ∈ H¹₀`), and is symmetric in `(g, h)`! -/
theorem weakMagSchrodDtN_eq_energy {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (g h : H1CBox3 L) :
    weakMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g h =
      magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd
        (weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g)
        (weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc h) := by
  set ug := weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g
  set uh := weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc h
  have hspec_g := (exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    hq_min hcoerc g).choose_spec.1
  have hspec_h := (exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    hq_min hcoerc h).choose_spec.1
  let v : H10CBox3 L hL := WithLp.toLp 2
    (⟨uh.ofLp.1 - h.ofLp.1, hspec_h.1.1⟩, ⟨uh.ofLp.2 - h.ofLp.2, hspec_h.1.2⟩)
  have huh_eq : uh = h + h10CToH1C L hL v := by
    apply WithLp.ofLp_injective; ext <;> simp [v, h10CToH1C]
  have h0 : magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd ug (h10CToH1C L hL v) = 0 :=
    hspec_g.2 v
  have hlin := (magSchrodBilinCLM hMA hMq hA_cont hA_bd hq_cont hq_bd ug).map_add h
    (h10CToH1C L hL v)
  change magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd ug (h + h10CToH1C L hL v) =
    magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd ug h +
    magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd ug (h10CToH1C L hL v) at hlin
  unfold weakMagSchrodDtN
  rw [huh_eq, hlin, h0, add_zero]

/-- **Exact Weak `H¹` Magnetic Alessandrini Identity:**
For ANY two coercive magnetic Schrödinger pairs `(A₁, q₁)` and `(A₂, q₂)` and ANY boundary traces
`g, h ∈ H1CBox3 L`, the weak magnetic DtN difference equals the exact interior difference form:
`Λ_{A₁, q₁}(g, h) - Λ_{A₂, q₂}(g, h) = B_{A₁, q₁}(u₁, u₂) - B_{A₂, q₂}(u₁, u₂)`! -/
theorem weakMagSchrod_alessandrini_H1 {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (g h : H1CBox3 L) :
    weakMagSchrodDtN hL hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc g h -
      weakMagSchrodDtN hL hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc g h =
    magSchrodForm hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b
        (weakMagSchrodLift hL hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc g)
        (weakMagSchrodLift hL hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc h) -
      magSchrodForm hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b
        (weakMagSchrodLift hL hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc g)
        (weakMagSchrodLift hL hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc h) := by
  set u₁ := weakMagSchrodLift hL hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc g
  set u₂ := weakMagSchrodLift hL hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc h
  have hs1 := (exists_unique_weakMagSchrodLift hL hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b
    hq₁_m hcoerc g).choose_spec.1
  have hs2 := (exists_unique_weakMagSchrodLift hL hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b
    hq₂_m hcoerc h).choose_spec.1
  let v1 : H10CBox3 L hL := WithLp.toLp 2
    (⟨u₁.ofLp.1 - g.ofLp.1, hs1.1.1⟩, ⟨u₁.ofLp.2 - g.ofLp.2, hs1.1.2⟩)
  let v2 : H10CBox3 L hL := WithLp.toLp 2
    (⟨u₂.ofLp.1 - h.ofLp.1, hs2.1.1⟩, ⟨u₂.ofLp.2 - h.ofLp.2, hs2.1.2⟩)
  have hu1_eq : u₁ = g + h10CToH1C L hL v1 := by
    apply WithLp.ofLp_injective; ext <;> simp [v1, h10CToH1C]
  have hu2_eq : u₂ = h + h10CToH1C L hL v2 := by
    apply WithLp.ofLp_injective; ext <;> simp [v2, h10CToH1C]
  have hB1 : weakMagSchrodDtN hL hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc g h =
      magSchrodForm hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ u₂ := by
    unfold weakMagSchrodDtN
    have hlin := (magSchrodBilinCLM hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁).map_add h
      (h10CToH1C L hL v2)
    change magSchrodForm hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ (h + h10CToH1C L hL v2) =
      magSchrodForm hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ h +
      magSchrodForm hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ (h10CToH1C L hL v2) at hlin
    have hu1_orth : magSchrodForm hMA hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ (h10CToH1C L hL v2) = 0 :=
      hs1.2 v2
    rw [hu2_eq, hlin, hu1_orth, add_zero]
  have hB2 : weakMagSchrodDtN hL hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc g h =
      magSchrodForm hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b u₁ u₂ := by
    rw [weakMagSchrodDtN_eq_energy, magSchrodForm_symm, ← weakMagSchrodDtN_eq_energy]
    unfold weakMagSchrodDtN
    have hlin := (magSchrodBilinCLM hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂).map_add g
      (h10CToH1C L hL v1)
    change magSchrodForm hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂ (g + h10CToH1C L hL v1) =
      magSchrodForm hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂ g +
      magSchrodForm hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂ (h10CToH1C L hL v1) at hlin
    have hu2_orth : magSchrodForm hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b u₂ (h10CToH1C L hL v1) = 0 :=
      hs2.2 v1
    rw [magSchrodForm_symm hMA hMq hA₂_c hA₂_b hq₂_c hq₂_b u₁ u₂, hu1_eq, hlin, hu2_orth,
      add_zero]
  rw [hB1, hB2]

end WeakMagSchrodLiftAndDtN

/-! ## Section 2: Exact `U(1)` Gauge Invariance & Explicit Gauge Non-Uniqueness Witness -/

section U1GaugeInvariance

/-- Pointwise multiplication of a 4-jet `(u, g₀, g₁, g₂)` by a smooth scalar `w : R3 → ℝ`:
`(w · u, w · g₀ + u · ∂₀ w, w · g₁ + u · ∂₁ w, w · g₂ + u · ∂₂ w)`. -/
noncomputable def mulSmoothJet4 (w : R3 → ℝ) (x : R3) (v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cases (w x * v 0) fun j : Fin 3 => w x * v j.succ + v 0 * gradVec w x j)

/-- Bounded linear multiplication by a `C²` function `w : R3 → ℝ` on `H1Box3 L`, preserving the
distributional weak-gradient identity directly via the test `w * φ`. -/
noncomputable def mulSmoothH1 (L : ℝ) (hL : 0 < L) (w : R3 → ℝ) (hw : ContDiff ℝ 2 w) :
    H1Box3 L →L[ℝ] H1Box3 L := by
  have _ := hL
  have hcw : Continuous w := hw.continuous
  have hcg : ∀ j : Fin 3, Continuous (fun x => gradVec w x j) := fun j =>
    continuous_gradVec_coord_h1 (hw.of_le (by norm_num)) j
  have hbw : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ x ∈ closedBox3 L,
      |w x| ≤ Cw ∧ ∀ j : Fin 3, |gradVec w x j| ≤ Cw := by
    obtain ⟨Cw0, hCw0⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hcw.continuousOn
    have hgj : ∀ j : Fin 3, ∃ C, ∀ x ∈ closedBox3 L, |gradVec w x j| ≤ C := fun j => by
      obtain ⟨C, hC⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn (hcg j).continuousOn
      exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩
    choose Cg hCg using hgj
    let C := max (max Cw0 0) (max (Cg 0) (max (Cg 1) (Cg 2)))
    refine ⟨C, le_trans (le_max_right Cw0 0) (le_max_left _ _), fun x hx => ⟨?_, fun j => ?_⟩⟩
    · have h1 := hCw0 x hx; rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_left Cw0 0).trans (le_max_left _ _))
    · fin_cases j
      · exact (hCg 0 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hCg 1 x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _))
      · exact (hCg 2 x hx).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _))
  let Cw : ℝ := hbw.choose
  have hCw_nn : 0 ≤ Cw := hbw.choose_spec.1
  have hCw : ∀ x ∈ closedBox3 L, |w x| ≤ Cw ∧ ∀ j : Fin 3, |gradVec w x j| ≤ Cw :=
    hbw.choose_spec.2
  have hpt_bd : ∀ x ∈ closedBox3 L, ∀ v : EuclideanSpace ℝ (Fin 4),
      ‖mulSmoothJet4 w x v‖ ≤ (3 * Cw) * ‖v‖ := fun x hx v => by
    obtain ⟨hwx, hgx⟩ := hCw x hx
    have hsq : ‖mulSmoothJet4 w x v‖ ^ 2 ≤ (3 * Cw) ^ 2 * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_four]
      have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
      have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
      have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
      simp only [mulSmoothJet4, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp, h1, h2, h3,
        Fin.cases_zero, Fin.cases_succ]
      have h0 : (w x * v 0) ^ 2 ≤ Cw ^ 2 * (v 0) ^ 2 := by
        have h : |w x| ^ 2 ≤ Cw ^ 2 := by nlinarith [abs_nonneg (w x)]
        rw [sq_abs] at h; nlinarith [sq_nonneg (v 0)]
      have hstep : ∀ j : Fin 3, (w x * v j.succ + v 0 * gradVec w x j) ^ 2 ≤
          2 * Cw ^ 2 * (v j.succ) ^ 2 + 2 * Cw ^ 2 * (v 0) ^ 2 := fun j => by
        have hsqw : (w x) ^ 2 ≤ Cw ^ 2 := by
          have h := hwx; rw [← sq_abs]; nlinarith [abs_nonneg (w x)]
        have hsqg : (gradVec w x j) ^ 2 ≤ Cw ^ 2 := by
          have h := hgx j; rw [← sq_abs]; nlinarith [abs_nonneg (gradVec w x j)]
        have h2ab : (w x * v j.succ + v 0 * gradVec w x j) ^ 2 ≤
            2 * (w x) ^ 2 * (v j.succ) ^ 2 + 2 * (gradVec w x j) ^ 2 * (v 0) ^ 2 := by
          nlinarith [sq_nonneg (w x * v j.succ - v 0 * gradVec w x j)]
        nlinarith [sq_nonneg (v j.succ), sq_nonneg (v 0)]
      have hs0 : (w x * v 1 + v 0 * gradVec w x 0) ^ 2 ≤
          2 * Cw ^ 2 * (v 1) ^ 2 + 2 * Cw ^ 2 * (v 0) ^ 2 := hstep 0
      have hs1 : (w x * v 2 + v 0 * gradVec w x 1) ^ 2 ≤
          2 * Cw ^ 2 * (v 2) ^ 2 + 2 * Cw ^ 2 * (v 0) ^ 2 := hstep 1
      have hs2 : (w x * v 3 + v 0 * gradVec w x 2) ^ 2 ≤
          2 * Cw ^ 2 * (v 3) ^ 2 + 2 * Cw ^ 2 * (v 0) ^ 2 := hstep 2
      change (w x * v 0) ^ 2 + (w x * v 1 + v 0 * gradVec w x 0) ^ 2 +
          (w x * v 2 + v 0 * gradVec w x 1) ^ 2 + (w x * v 3 + v 0 * gradVec w x 2) ^ 2 ≤
          (3 * Cw) ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
        sq_nonneg Cw]
    nlinarith [norm_nonneg (mulSmoothJet4 w x v), mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * Cw)
      (norm_nonneg v)]
  have hmem : ∀ U : H1Ambient L, MemLp (fun x => mulSmoothJet4 w x (U x)) 2 (μBox3 L) := fun U => by
    have haesm : AEStronglyMeasurable (fun x => mulSmoothJet4 w x (U x)) (μBox3 L) := by
      have hcoords : ∀ k : Fin 4, AEStronglyMeasurable (fun x => (mulSmoothJet4 w x (U x)) k)
          (μBox3 L) := fun k => by
        refine Fin.cases ?_ (fun j => ?_) k
        · change AEStronglyMeasurable (fun x => w x * (U x) 0) (μBox3 L)
          exact hcw.aestronglyMeasurable.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) :
              EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable U))
        · change AEStronglyMeasurable (fun x => w x * (U x) j.succ + (U x) 0 * gradVec w x j)
            (μBox3 L)
          exact (hcw.aestronglyMeasurable.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) j.succ :
              EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable U))).add
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) :
              EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable U)).mul (hcg j).aestronglyMeasurable)
      have hpi : AEStronglyMeasurable (fun x k => (mulSmoothJet4 w x (U x)) k) (μBox3 L) :=
        (aemeasurable_pi_iff.mpr fun k => (hcoords k).aemeasurable).aestronglyMeasurable
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp_aestronglyMeasurable hpi
    refine MemLp.mono' ((Lp.memLp U).norm.const_mul (3 * Cw)) haesm ?_
    have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
      unfold μBox3
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
      exact boxSetND_subset_closedBox3 L hx
    filter_upwards [hbox] with x hx
    exact hpt_bd x hx (U x)
  have hpres : ∀ u : H1Box3 L, (hmem u.1).toLp (fun x => mulSmoothJet4 w x (u.1 x)) ∈ H1Box3 L := by
    intro u φ hφ hφ_bdry j
    have hwφ : ContDiff ℝ 2 (fun x => w x * φ x) := hw.mul hφ
    have hwφ_bdry : VanishesBoxBdryR L (fun x => w x * φ x) := fun k y hy => by
      obtain ⟨hp, hn⟩ := hφ_bdry k y hy
      exact ⟨by simp [hp], by simp [hn]⟩
    have hu_eq := u.2 (fun x => w x * φ x) hwφ hwφ_bdry j
    rw [MeasureTheory.L2.inner_def] at hu_eq ⊢
    rw [← hu_eq]
    refine integral_congr_ae ?_
    filter_upwards [(hmem u.1).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L
        (continuous_ibpTestVec (hφ.of_le (by norm_num)) j)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L
        (continuous_ibpTestVec (hwφ.of_le (by norm_num)) j)).coeFn_toLp] with x h1 h2 h3
    dsimp only [ibpTestLp] at h2 h3 ⊢
    rw [h1, h2, h3, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    have hprod_grad : gradVec (fun z => w z * φ z) x j =
        w x * gradVec φ x j + gradVec w x j * φ x := by
      unfold gradVec
      have hfd := ((hw.differentiable (by norm_num) x).hasFDerivAt.mul
        (hφ.differentiable (by norm_num) x).hasFDerivAt).fderiv
      have hfun : (fun z => w z * φ z) = w * φ := rfl
      rw [hfun, hfd]; simp [smul_eq_mul]; ring
    have h1' : (1 : Fin 4) = Fin.succ 0 := rfl
    have h2' : (2 : Fin 4) = Fin.succ 1 := rfl
    have h3' : (3 : Fin 4) = Fin.succ 2 := rfl
    simp only [star_trivial, dotProduct, Fin.sum_univ_four, mulSmoothJet4, ibpTestVec,
      WithLp.ofLp_toLp, h1', h2', h3', Fin.cases_zero, Fin.cases_succ, hprod_grad]
    fin_cases j <;> simp [Fin.succ] <;> ring
  refine LinearMap.mkContinuous
    { toFun := fun u => ⟨(hmem u.1).toLp (fun x => mulSmoothJet4 w x (u.1 x)), hpres u⟩
      map_add' := fun u₁ u₂ => by
        apply Subtype.ext; apply Lp.ext
        filter_upwards [(hmem (u₁.1 + u₂.1)).coeFn_toLp,
          Lp.coeFn_add ((hmem u₁.1).toLp _) ((hmem u₂.1).toLp _),
          (hmem u₁.1).coeFn_toLp, (hmem u₂.1).coeFn_toLp, Lp.coeFn_add u₁.1 u₂.1] with
            x h1 h2 h3 h4 h5
        change ((hmem (u₁.1 + u₂.1)).toLp _) x =
          ((hmem u₁.1).toLp _ + (hmem u₂.1).toLp _) x
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
        ext k; refine Fin.cases ?_ (fun j => ?_) k
        · simp [mulSmoothJet4]; ring
        · simp [mulSmoothJet4]; ring
      map_smul' := fun c u => by
        apply Subtype.ext; apply Lp.ext
        filter_upwards [(hmem (c • u.1)).coeFn_toLp, Lp.coeFn_smul c ((hmem u.1).toLp _),
          (hmem u.1).coeFn_toLp, Lp.coeFn_smul c u.1] with x h1 h2 h3 h4
        change ((hmem (c • u.1)).toLp _) x = (c • (hmem u.1).toLp _) x
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
        ext k; refine Fin.cases ?_ (fun j => ?_) k
        · simp [mulSmoothJet4]; ring
        · simp [mulSmoothJet4]; ring }
    (3 * Cw) fun u => by
      change ‖(hmem u.1).toLp (fun x => mulSmoothJet4 w x (u.1 x))‖ ≤ (3 * Cw) * ‖u.1‖
      have hnorm : ‖(hmem u.1).toLp (fun x => mulSmoothJet4 w x (u.1 x))‖ ≤ ‖(3 * Cw) • u.1‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have he : eLpNorm ((hmem u.1).toLp (fun x => mulSmoothJet4 w x (u.1 x))) 2 (μBox3 L) ≤
            eLpNorm ((3 * Cw) • u.1) 2 (μBox3 L) := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
          have hbox : ∀ᵐ x ∂(μBox3 L), x ∈ closedBox3 L := by
            unfold μBox3
            filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
            exact boxSetND_subset_closedBox3 L hx
          filter_upwards [(hmem u.1).coeFn_toLp, Lp.coeFn_smul (3 * Cw) u.1, hbox] with x h1 h2 hx
          rw [h1, h2, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact hpt_bd x hx (u.1 x)
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top ((3 * Cw) • u.1)) he
      have h3Cw : 0 ≤ 3 * Cw := by linarith [hCw_nn]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h3Cw] at hnorm
      exact hnorm

/-- `U(1)` gauge action `(e^{-i φ} u) = (cos φ · u_r + sin φ · u_i, -sin φ · u_r + cos φ · u_i)`
as a bounded linear map on `H1CBox3 L` for any `φ ∈ C²(ℝ³)`. -/
noncomputable def magGaugeMul (L : ℝ) (hL : 0 < L) (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ) :
    H1CBox3 L →L[ℝ] H1CBox3 L :=
  let hc : ContDiff ℝ 2 (fun x => Real.cos (φ x)) := Real.contDiff_cos.comp hφ
  let hs : ContDiff ℝ 2 (fun x => Real.sin (φ x)) := Real.contDiff_sin.comp hφ
  let Mc := mulSmoothH1 L hL (fun x => Real.cos (φ x)) hc
  let Ms := mulSmoothH1 L hL (fun x => Real.sin (φ x)) hs
  let T1 : H1CBox3 L →L[ℝ] H1Box3 L := Mc.comp (h1CFst L) + Ms.comp (h1CSnd L)
  let T2 : H1CBox3 L →L[ℝ] H1Box3 L := -(Ms.comp (h1CFst L)) + Mc.comp (h1CSnd L)
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (T1 u, T2 u)
      map_add' := fun u v => by
        apply WithLp.ofLp_injective; exact Prod.ext (T1.map_add u v) (T2.map_add u v)
      map_smul' := fun c u => by
        apply WithLp.ofLp_injective; exact Prod.ext (T1.map_smul c u) (T2.map_smul c u) }
    (‖T1‖ + ‖T2‖) fun u => by
      change ‖(WithLp.toLp 2 (T1 u, T2 u) : H1CBox3 L)‖ ≤ (‖T1‖ + ‖T2‖) * ‖u‖
      have hsq : ‖(WithLp.toLp 2 (T1 u, T2 u) : H1CBox3 L)‖ ^ 2 ≤ ((‖T1‖ + ‖T2‖) * ‖u‖) ^ 2 := by
        rw [h1C_norm_sq]
        have h1 : ‖T1 u‖ ≤ ‖T1‖ * ‖u‖ := T1.le_opNorm u
        have h2 : ‖T2 u‖ ≤ ‖T2‖ * ‖u‖ := T2.le_opNorm u
        have h1s : ‖T1 u‖ ^ 2 ≤ (‖T1‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h2s : ‖T2 u‖ ^ 2 ≤ (‖T2‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        nlinarith [mul_nonneg (norm_nonneg T1) (norm_nonneg T2), sq_nonneg ‖u‖]
      nlinarith [norm_nonneg (WithLp.toLp 2 (T1 u, T2 u) : H1CBox3 L),
        mul_nonneg (add_nonneg (norm_nonneg T1) (norm_nonneg T2)) (norm_nonneg u)]

end U1GaugeInvariance

section U1GaugeTheorems

/-- Pointwise a.e. action of `mulSmoothH1` on 4-jets. -/
lemma mulSmoothH1_coeFn (L : ℝ) (hL : 0 < L) (w : R3 → ℝ) (hw : ContDiff ℝ 2 w) (f : H1Box3 L) :
    (mulSmoothH1 L hL w hw f).1 =ᵐ[μBox3 L] fun x => mulSmoothJet4 w x (f.1 x) := by
  unfold mulSmoothH1
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp (f := fun x => mulSmoothJet4 w x (f.1 x)) _

/-- `mulSmoothH1` preserves `H10Box3 L hL` for EVERY `C²` multiplier `w` (via density induction). -/
theorem mulSmoothH1_mem_H10Box3 {L : ℝ} (hL : 0 < L) {w : R3 → ℝ} (hw : ContDiff ℝ 2 w)
    {u : H1Box3 L} (hu : u ∈ H10Box3 L hL) :
    mulSmoothH1 L hL w hw u ∈ H10Box3 L hL := by
  refine H10Box3_closed_prop hL
    ((isClosed_H10Box3 L hL).preimage (mulSmoothH1 L hL w hw).continuous)
    (fun e he hbdry => ?_) u hu
  have hwe : ContDiff ℝ 2 (fun x => w x * e x) := hw.mul he
  have hwe_bdry : VanishesBoxBdryR L (fun x => w x * e x) := fun j y hy => by
    obtain ⟨hp, hn⟩ := hbdry j y hy
    exact ⟨by simp [hp], by simp [hn]⟩
  have heq : mulSmoothH1 L hL w hw (embH1 L hL e (he.of_le (by norm_num))) =
      embH1 L hL (fun x => w x * e x) (hwe.of_le (by norm_num)) := by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [mulSmoothH1_coeFn L hL w hw (embH1 L hL e (he.of_le (by norm_num))),
      (memLp_two_μBox3_of_continuous L (continuous_jet4 (he.of_le (by norm_num)))).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 (hwe.of_le (by norm_num)))).coeFn_toLp]
      with x h1 h2 h3
    rw [h1]
    change mulSmoothJet4 w x
      (((memLp_two_μBox3_of_continuous L (continuous_jet4 (he.of_le (by norm_num)))).toLp
        (jet4 e)) x) =
      ((memLp_two_μBox3_of_continuous L (continuous_jet4 (hwe.of_le (by norm_num)))).toLp
        (jet4 (fun x => w x * e x))) x
    rw [h2, h3]
    ext k; refine Fin.cases (by simp [mulSmoothJet4, jet4]) (fun j => ?_) k
    have hpg : gradVec (fun z => w z * e z) x j = w x * gradVec e x j + e x * gradVec w x j := by
      unfold gradVec
      have hfd := ((hw.differentiable (by norm_num) x).hasFDerivAt.mul
        (he.differentiable (by norm_num) x).hasFDerivAt).fderiv
      have hfun : (fun z => w z * e z) = w * e := rfl
      rw [hfun, hfd]; simp [smul_eq_mul]
    simp [mulSmoothJet4, jet4, hpg]
  rw [heq]
  exact embH1_mem_H10Box3 hL hwe hwe_bdry

private lemma magGaugeMul_cov_rot {L M_A M_A' : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMA' : 0 ≤ M_A')
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hA'_bd : ∀ x ∈ closedBox3 L,
      ‖A x + (WithLp.toLp 2 (gradVec φ x) : EuclideanSpace ℝ (Fin 3))‖ ≤ M_A')
    (z : H1CBox3 L) :
    let A' : R3 → EuclideanSpace ℝ (Fin 3) := fun x =>
      A x + WithLp.toLp 2 (gradVec φ x)
    have hA'_cont : Continuous A' := hA_cont.add
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun j => continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) j))
    (∀ᵐ x ∂(μBox3 L),
      (magCovReLp hMA' hA'_cont hA'_bd (magGaugeMul L hL φ hφ z)) x =
        Real.cos (φ x) • (magCovReLp hMA hA_cont hA_bd z) x +
        Real.sin (φ x) • (magCovImLp hMA hA_cont hA_bd z) x) ∧
    (∀ᵐ x ∂(μBox3 L),
      (magCovImLp hMA' hA'_cont hA'_bd (magGaugeMul L hL φ hφ z)) x =
        -(Real.sin (φ x)) • (magCovReLp hMA hA_cont hA_bd z) x +
        Real.cos (φ x) • (magCovImLp hMA hA_cont hA_bd z) x) := by
  intro A' hA'_cont
  have hcos_cd : ContDiff ℝ 2 (fun x => Real.cos (φ x)) := Real.contDiff_cos.comp hφ
  have hsin_cd : ContDiff ℝ 2 (fun x => Real.sin (φ x)) := Real.contDiff_sin.comp hφ
  have hgrad_cos : ∀ x j,
      gradVec (fun z => Real.cos (φ z)) x j = -Real.sin (φ x) * gradVec φ x j := by
    intro x j; unfold gradVec
    have hfd := ((Real.hasDerivAt_cos (φ x)).comp_hasFDerivAt x
      (hφ.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change (fderiv ℝ (Real.cos ∘ φ) x) (EuclideanSpace.single j 1) = _
    rw [hfd]; simp [smul_eq_mul]
  have hgrad_sin : ∀ x j,
      gradVec (fun z => Real.sin (φ z)) x j = Real.cos (φ x) * gradVec φ x j := by
    intro x j; unfold gradVec
    have hfd := ((Real.hasDerivAt_sin (φ x)).comp_hasFDerivAt x
      (hφ.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change (fderiv ℝ (Real.sin ∘ φ) x) (EuclideanSpace.single j 1) = _
    rw [hfd]; simp [smul_eq_mul]
  set z' := magGaugeMul L hL φ hφ z
  set c1 := mulSmoothH1 L hL (fun x => Real.cos (φ x)) hcos_cd z.ofLp.1
  set s1 := mulSmoothH1 L hL (fun x => Real.sin (φ x)) hsin_cd z.ofLp.1
  set c2 := mulSmoothH1 L hL (fun x => Real.cos (φ x)) hcos_cd z.ofLp.2
  set s2 := mulSmoothH1 L hL (fun x => Real.sin (φ x)) hsin_cd z.ofLp.2
  have hgz1 : z'.ofLp.1.1 = c1.1 + s2.1 := rfl
  have hgz2 : z'.ofLp.2.1 = -s1.1 + c2.1 := rfl
  have hjet1 : ∀ᵐ x ∂(μBox3 L), z'.ofLp.1.1 x =
      mulSmoothJet4 (fun y => Real.cos (φ y)) x (z.ofLp.1.1 x) +
      mulSmoothJet4 (fun y => Real.sin (φ y)) x (z.ofLp.2.1 x) := by
    filter_upwards [Lp.coeFn_add c1.1 s2.1,
      mulSmoothH1_coeFn L hL _ hcos_cd z.ofLp.1,
      mulSmoothH1_coeFn L hL _ hsin_cd z.ofLp.2] with x hadd hc1 hs2
    rw [hgz1]; rw [hadd, Pi.add_apply, hc1, hs2]
  have hjet2 : ∀ᵐ x ∂(μBox3 L), z'.ofLp.2.1 x =
      -mulSmoothJet4 (fun y => Real.sin (φ y)) x (z.ofLp.1.1 x) +
      mulSmoothJet4 (fun y => Real.cos (φ y)) x (z.ofLp.2.1 x) := by
    filter_upwards [Lp.coeFn_add (-s1.1) c2.1, Lp.coeFn_neg s1.1,
      mulSmoothH1_coeFn L hL _ hsin_cd z.ofLp.1,
      mulSmoothH1_coeFn L hL _ hcos_cd z.ofLp.2] with x hadd hneg hs1 hc2
    rw [hgz2]
    rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hs1, hc2]
  have hcov_re_ae : ∀ {M : ℝ} (hM : 0 ≤ M) {B : R3 → EuclideanSpace ℝ (Fin 3)}
      (hBc : Continuous B) (hBb : ∀ x ∈ closedBox3 L, ‖B x‖ ≤ M) (w : H1CBox3 L),
      ∀ᵐ x ∂(μBox3 L), (magCovReLp hM hBc hBb w) x =
        gradProjCLM (w.ofLp.2.1 x) + valProjCLM (w.ofLp.1.1 x) • B x := by
    intro M hM B hBc hBb w
    filter_upwards [Lp.coeFn_add (h1GradLp L w.ofLp.2)
        (mulVecFieldLp hM hBc hBb (h1ValLp L w.ofLp.1)),
      mulVecFieldLp_coeFn hM hBc hBb (h1ValLp L w.ofLp.1),
      gradProjCLM.coeFn_compLp w.ofLp.2.1, valProjCLM.coeFn_compLp w.ofLp.1.1] with
        x hadd hmv hg hv
    change (h1GradLp L w.ofLp.2 + mulVecFieldLp hM hBc hBb (h1ValLp L w.ofLp.1)) x = _
    rw [hadd, Pi.add_apply, hmv]
    change (gradProjCLM.compLp w.ofLp.2.1) x + (valProjCLM.compLp w.ofLp.1.1) x • B x = _
    rw [hg, hv]
  have hcov_im_ae : ∀ {M : ℝ} (hM : 0 ≤ M) {B : R3 → EuclideanSpace ℝ (Fin 3)}
      (hBc : Continuous B) (hBb : ∀ x ∈ closedBox3 L, ‖B x‖ ≤ M) (w : H1CBox3 L),
      ∀ᵐ x ∂(μBox3 L), (magCovImLp hM hBc hBb w) x =
        -gradProjCLM (w.ofLp.1.1 x) + valProjCLM (w.ofLp.2.1 x) • B x := by
    intro M hM B hBc hBb w
    filter_upwards [Lp.coeFn_add (-(h1GradLp L w.ofLp.1))
        (mulVecFieldLp hM hBc hBb (h1ValLp L w.ofLp.2)),
      Lp.coeFn_neg (h1GradLp L w.ofLp.1),
      mulVecFieldLp_coeFn hM hBc hBb (h1ValLp L w.ofLp.2),
      gradProjCLM.coeFn_compLp w.ofLp.1.1, valProjCLM.coeFn_compLp w.ofLp.2.1] with
        x hadd hneg hmv hg hv
    change (-(h1GradLp L w.ofLp.1) + mulVecFieldLp hM hBc hBb (h1ValLp L w.ofLp.2)) x = _
    rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hmv]
    change -(gradProjCLM.compLp w.ofLp.1.1) x + (valProjCLM.compLp w.ofLp.2.1) x • B x = _
    rw [hg, hv]
  constructor
  · filter_upwards [hcov_re_ae hMA' hA'_cont hA'_bd z', hcov_re_ae hMA hA_cont hA_bd z,
      hcov_im_ae hMA hA_cont hA_bd z, hjet1, hjet2] with x hr' hr hi h1x h2x
    rw [hr', hr, hi, h1x, h2x]
    ext j
    simp [gradProjCLM, valProjCLM, mulSmoothJet4, A', hgrad_cos, hgrad_sin]
    ring
  · filter_upwards [hcov_im_ae hMA' hA'_cont hA'_bd z', hcov_re_ae hMA hA_cont hA_bd z,
      hcov_im_ae hMA hA_cont hA_bd z, hjet1, hjet2] with x hi' hr hi h1x h2x
    rw [hi', hr, hi, h1x, h2x]
    ext j
    simp [gradProjCLM, valProjCLM, mulSmoothJet4, A', hgrad_cos, hgrad_sin]
    ring

private lemma magGaugeMul_val_rot {L : ℝ} (hL : 0 < L)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (z : H1CBox3 L) :
    (∀ᵐ x ∂(μBox3 L),
      (h1ValLp L (magGaugeMul L hL φ hφ z).ofLp.1) x =
        Real.cos (φ x) * (h1ValLp L z.ofLp.1) x + Real.sin (φ x) * (h1ValLp L z.ofLp.2) x) ∧
    (∀ᵐ x ∂(μBox3 L),
      (h1ValLp L (magGaugeMul L hL φ hφ z).ofLp.2) x =
        -Real.sin (φ x) * (h1ValLp L z.ofLp.1) x +
          Real.cos (φ x) * (h1ValLp L z.ofLp.2) x) := by
  have hcos_cd : ContDiff ℝ 2 (fun x => Real.cos (φ x)) := Real.contDiff_cos.comp hφ
  have hsin_cd : ContDiff ℝ 2 (fun x => Real.sin (φ x)) := Real.contDiff_sin.comp hφ
  set c1 := mulSmoothH1 L hL (fun x => Real.cos (φ x)) hcos_cd z.ofLp.1
  set s1 := mulSmoothH1 L hL (fun x => Real.sin (φ x)) hsin_cd z.ofLp.1
  set c2 := mulSmoothH1 L hL (fun x => Real.cos (φ x)) hcos_cd z.ofLp.2
  set s2 := mulSmoothH1 L hL (fun x => Real.sin (φ x)) hsin_cd z.ofLp.2
  have hgz1 : (magGaugeMul L hL φ hφ z).ofLp.1.1 = c1.1 + s2.1 := rfl
  have hgz2 : (magGaugeMul L hL φ hφ z).ofLp.2.1 = -s1.1 + c2.1 := rfl
  constructor
  · filter_upwards [valProjCLM.coeFn_compLp (magGaugeMul L hL φ hφ z).ofLp.1.1,
      valProjCLM.coeFn_compLp z.ofLp.1.1, valProjCLM.coeFn_compLp z.ofLp.2.1,
      Lp.coeFn_add c1.1 s2.1, mulSmoothH1_coeFn L hL _ hcos_cd z.ofLp.1,
      mulSmoothH1_coeFn L hL _ hsin_cd z.ofLp.2] with x h1 hv1 hv2 hadd hc1 hs2
    change (valProjCLM.compLp ((magGaugeMul L hL φ hφ z).ofLp.1.1)) x =
      Real.cos (φ x) * (valProjCLM.compLp z.ofLp.1.1) x +
      Real.sin (φ x) * (valProjCLM.compLp z.ofLp.2.1) x
    rw [h1, hv1, hv2, hgz1, hadd, Pi.add_apply, hc1, hs2]
    simp [valProjCLM, mulSmoothJet4]
  · filter_upwards [valProjCLM.coeFn_compLp (magGaugeMul L hL φ hφ z).ofLp.2.1,
      valProjCLM.coeFn_compLp z.ofLp.1.1, valProjCLM.coeFn_compLp z.ofLp.2.1,
      Lp.coeFn_add (-s1.1) c2.1, Lp.coeFn_neg s1.1,
      mulSmoothH1_coeFn L hL _ hsin_cd z.ofLp.1,
      mulSmoothH1_coeFn L hL _ hcos_cd z.ofLp.2] with x h2 hv1 hv2 hadd hneg hs1 hc2
    change (valProjCLM.compLp ((magGaugeMul L hL φ hφ z).ofLp.2.1)) x =
      -Real.sin (φ x) * (valProjCLM.compLp z.ofLp.1.1) x +
      Real.cos (φ x) * (valProjCLM.compLp z.ofLp.2.1) x
    rw [h2, hv1, hv2, hgz2, hadd, Pi.add_apply, hneg, Pi.neg_apply, hs1, hc2]
    simp [valProjCLM, mulSmoothJet4]

private lemma rot_inner_real (q a1 a2 b1 b2 c s : ℝ) (hsc : c ^ 2 + s ^ 2 = 1) :
    ⟪c * a1 + s * a2, q * (c * b1 + s * b2)⟫ +
    ⟪-s * a1 + c * a2, q * (-s * b1 + c * b2)⟫ =
    ⟪a1, q * b1⟫ + ⟪a2, q * b2⟫ := by
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination q * (a1 * b1 + a2 * b2) * hsc

private lemma magGaugeMul_pot_eq {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : H1CBox3 L) :
    ⟪h1ValLp L (magGaugeMul L hL φ hφ u).ofLp.1,
      mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (magGaugeMul L hL φ hφ v).ofLp.1)⟫ +
    ⟪h1ValLp L (magGaugeMul L hL φ hφ u).ofLp.2,
      mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L (magGaugeMul L hL φ hφ v).ofLp.2)⟫ =
    ⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
    ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫ := by
  refine l2_inner_add_eq_of_ae _ _ _ _ _ _ _ _ ?_
  filter_upwards [(magGaugeMul_val_rot hL hφ u).1, (magGaugeMul_val_rot hL hφ u).2,
    (magGaugeMul_val_rot hL hφ v).1, (magGaugeMul_val_rot hL hφ v).2,
    mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L (magGaugeMul L hL φ hφ v).ofLp.1),
    mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L (magGaugeMul L hL φ hφ v).ofLp.2),
    mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L v.ofLp.1),
    mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)] with
      x hu1 hu2 hv1 hv2 hqv1' hqv2' hqv1 hqv2
  rw [hqv1', hqv2', hqv1, hqv2, hu1, hu2, hv1, hv2]
  exact rot_inner_real (q x) ((h1ValLp L u.ofLp.1) x) ((h1ValLp L u.ofLp.2) x)
    ((h1ValLp L v.ofLp.1) x) ((h1ValLp L v.ofLp.2) x) (Real.cos (φ x)) (Real.sin (φ x))
    (Real.cos_sq_add_sin_sq (φ x))

/-- **Exact `U(1)` Gauge Covariance of the Magnetic Schrödinger Form:**
For ANY `φ ∈ C²(ℝ³)`, letting `A' = A + ∇φ` and `u' = e^{-i φ} u`, `v' = e^{-i φ} v`:
`B_{A + ∇φ, q}(e^{-i φ} u, e^{-i φ} v) = B_{A, q}(u, v)` IDENTICALLY on ALL of `H1CBox3 L`! -/
theorem magSchrodForm_gauge_invariance {L M_A M_A' M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMA' : 0 ≤ M_A') (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hA'_bd : ∀ x ∈ closedBox3 L,
      ‖A x + (WithLp.toLp 2 (gradVec φ x) : EuclideanSpace ℝ (Fin 3))‖ ≤ M_A')
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : H1CBox3 L) :
    let A' : R3 → EuclideanSpace ℝ (Fin 3) := fun x =>
      A x + WithLp.toLp 2 (gradVec φ x)
    have hA'_cont : Continuous A' := hA_cont.add
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun j => continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) j))
    magSchrodForm hMA' hMq hA'_cont hA'_bd hq_cont hq_bd
      (magGaugeMul L hL φ hφ u) (magGaugeMul L hL φ hφ v) =
    magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v := by
  intro A' hA'_cont
  have hru := magGaugeMul_cov_rot hL hMA hMA' hA_cont hA_bd hφ hA'_bd u
  have hrv := magGaugeMul_cov_rot hL hMA hMA' hA_cont hA_bd hφ hA'_bd v
  have hkin_eq :
      ⟪magCovReLp hMA' hA'_cont hA'_bd (magGaugeMul L hL φ hφ u),
       magCovReLp hMA' hA'_cont hA'_bd (magGaugeMul L hL φ hφ v)⟫ +
      ⟪magCovImLp hMA' hA'_cont hA'_bd (magGaugeMul L hL φ hφ u),
       magCovImLp hMA' hA'_cont hA'_bd (magGaugeMul L hL φ hφ v)⟫ =
      ⟪magCovReLp hMA hA_cont hA_bd u, magCovReLp hMA hA_cont hA_bd v⟫ +
      ⟪magCovImLp hMA hA_cont hA_bd u, magCovImLp hMA hA_cont hA_bd v⟫ := by
    refine l2_inner_add_eq_of_ae _ _ _ _ _ _ _ _ ?_
    filter_upwards [hru.1, hru.2, hrv.1, hrv.2] with x hur hui hvr hvi
    rw [hur, hui, hvr, hvi]
    exact rot2_inner_eq _ _ _ _ (φ x)
  have hpot_eq := magGaugeMul_pot_eq hL hMq hφ hq_cont hq_bd u v
  unfold magSchrodForm
  linarith

end U1GaugeTheorems

section U1GaugeDtNInvariance

/-- `magGaugeMul (-φ)` is the exact two-sided inverse of `magGaugeMul φ` on `H1CBox3 L`! -/
lemma magGaugeMul_neg_comp {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (u : H1CBox3 L) :
    magGaugeMul L hL (fun x => -φ x) hφ.neg (magGaugeMul L hL φ hφ u) = u := by
  have hcoe : ∀ (w : R3 → ℝ) (hw : ContDiff ℝ 2 w) (f : H1Box3 L),
      (mulSmoothH1 L hL w hw f).1 =ᵐ[μBox3 L] fun x => mulSmoothJet4 w x (f.1 x) :=
    fun w hw f => mulSmoothH1_coeFn L hL w hw f
  have hcc : ContDiff ℝ 2 (fun x => Real.cos (φ x)) := Real.contDiff_cos.comp hφ
  have hss : ContDiff ℝ 2 (fun x => Real.sin (φ x)) := Real.contDiff_sin.comp hφ
  have hcn : ContDiff ℝ 2 (fun x => Real.cos (-φ x)) := Real.contDiff_cos.comp hφ.neg
  have hsn : ContDiff ℝ 2 (fun x => Real.sin (-φ x)) := Real.contDiff_sin.comp hφ.neg
  have hgc : ∀ x j, gradVec (fun z => Real.cos (φ z)) x j = -Real.sin (φ x) * gradVec φ x j := by
    intro x j; unfold gradVec
    have hfd := ((Real.hasDerivAt_cos (φ x)).comp_hasFDerivAt x
      (hφ.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change (fderiv ℝ (Real.cos ∘ φ) x) (EuclideanSpace.single j 1) = _
    rw [hfd]; simp [smul_eq_mul]
  have hgs : ∀ x j, gradVec (fun z => Real.sin (φ z)) x j = Real.cos (φ x) * gradVec φ x j := by
    intro x j; unfold gradVec
    have hfd := ((Real.hasDerivAt_sin (φ x)).comp_hasFDerivAt x
      (hφ.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change (fderiv ℝ (Real.sin ∘ φ) x) (EuclideanSpace.single j 1) = _
    rw [hfd]; simp [smul_eq_mul]
  have hgcn : ∀ x j, gradVec (fun z => Real.cos (-φ z)) x j = -Real.sin (φ x) * gradVec φ x j := by
    intro x j
    have heq : (fun z => Real.cos (-φ z)) = fun z => Real.cos (φ z) :=
      funext fun z => Real.cos_neg _
    rw [heq, hgc]
  have hgsn : ∀ x j, gradVec (fun z => Real.sin (-φ z)) x j = -Real.cos (φ x) * gradVec φ x j := by
    intro x j
    have heq : (fun z => Real.sin (-φ z)) = fun z => -Real.sin (φ z) :=
      funext fun z => Real.sin_neg _
    rw [heq]; unfold gradVec
    have hfd := (hss.differentiable (by norm_num) x).hasFDerivAt.neg.fderiv
    change (fderiv ℝ (-fun z => Real.sin (φ z)) x) (EuclideanSpace.single j 1) = _
    rw [hfd]; change -(fderiv ℝ (fun z => Real.sin (φ z)) x (EuclideanSpace.single j 1)) = _
    have h := hgs x j; unfold gradVec at h; rw [h]; ring
  set w := magGaugeMul L hL φ hφ u
  set c1 := mulSmoothH1 L hL (fun x => Real.cos (φ x)) hcc u.ofLp.1
  set s1 := mulSmoothH1 L hL (fun x => Real.sin (φ x)) hss u.ofLp.1
  set c2 := mulSmoothH1 L hL (fun x => Real.cos (φ x)) hcc u.ofLp.2
  set s2 := mulSmoothH1 L hL (fun x => Real.sin (φ x)) hss u.ofLp.2
  set nc1 := mulSmoothH1 L hL (fun x => Real.cos (-φ x)) hcn w.ofLp.1
  set ns1 := mulSmoothH1 L hL (fun x => Real.sin (-φ x)) hsn w.ofLp.1
  set nc2 := mulSmoothH1 L hL (fun x => Real.cos (-φ x)) hcn w.ofLp.2
  set ns2 := mulSmoothH1 L hL (fun x => Real.sin (-φ x)) hsn w.ofLp.2
  apply WithLp.ofLp_injective; ext1
  · apply Subtype.ext; apply Lp.ext
    filter_upwards [Lp.coeFn_add nc1.1 ns2.1, hcoe _ hcn w.ofLp.1, hcoe _ hsn w.ofLp.2,
      Lp.coeFn_add c1.1 s2.1, Lp.coeFn_add (-s1.1) c2.1, Lp.coeFn_neg s1.1,
      hcoe _ hcc u.ofLp.1, hcoe _ hss u.ofLp.1, hcoe _ hcc u.ofLp.2, hcoe _ hss u.ofLp.2] with
        x ha1 hnc1 hns2 hwa1 hwa2 hns1 hc1 hs1 hc2 hs2
    change (nc1.1 + ns2.1) x = u.ofLp.1.1 x
    rw [ha1, Pi.add_apply, hnc1, hns2]
    have hw1 : w.ofLp.1.1 x = mulSmoothJet4 (fun z => Real.cos (φ z)) x (u.ofLp.1.1 x) +
        mulSmoothJet4 (fun z => Real.sin (φ z)) x (u.ofLp.2.1 x) := by
      change (c1.1 + s2.1) x = _; rw [hwa1, Pi.add_apply, hc1, hs2]
    have hw2 : w.ofLp.2.1 x = -mulSmoothJet4 (fun z => Real.sin (φ z)) x (u.ofLp.1.1 x) +
        mulSmoothJet4 (fun z => Real.cos (φ z)) x (u.ofLp.2.1 x) := by
      change (-s1.1 + c2.1) x = _; rw [hwa2, Pi.add_apply, hns1, Pi.neg_apply, hs1, hc2]
    rw [hw1, hw2]
    ext k; refine Fin.cases ?_ (fun j => ?_) k
    · simp [mulSmoothJet4]; dsimp only [WithLp.fst, WithLp.snd]
      linear_combination (u.ofLp.1.1 x 0) * Real.cos_sq_add_sin_sq (φ x)
    · have hgsn' : gradVec (fun z => -Real.sin (φ z)) x j = -Real.cos (φ x) * gradVec φ x j := by
        have h : (fun z => -Real.sin (φ z)) = fun z => Real.sin (-φ z) :=
          funext fun z => (Real.sin_neg _).symm
        rw [h]; exact hgsn x j
      simp [mulSmoothJet4, hgc, hgs, hgsn']; dsimp only [WithLp.fst, WithLp.snd]
      linear_combination (u.ofLp.1.1 x j.succ) * Real.cos_sq_add_sin_sq (φ x)
  · apply Subtype.ext; apply Lp.ext
    filter_upwards [Lp.coeFn_add (-ns1.1) nc2.1, Lp.coeFn_neg ns1.1,
      hcoe _ hsn w.ofLp.1, hcoe _ hcn w.ofLp.2,
      Lp.coeFn_add c1.1 s2.1, Lp.coeFn_add (-s1.1) c2.1, Lp.coeFn_neg s1.1,
      hcoe _ hcc u.ofLp.1, hcoe _ hss u.ofLp.1, hcoe _ hcc u.ofLp.2, hcoe _ hss u.ofLp.2] with
        x ha2 hneg1 hns1' hnc2 hwa1 hwa2 hns1 hc1 hs1 hc2 hs2
    change (-ns1.1 + nc2.1) x = u.ofLp.2.1 x
    rw [ha2, Pi.add_apply, hneg1, Pi.neg_apply, hns1', hnc2]
    have hw1 : w.ofLp.1.1 x = mulSmoothJet4 (fun z => Real.cos (φ z)) x (u.ofLp.1.1 x) +
        mulSmoothJet4 (fun z => Real.sin (φ z)) x (u.ofLp.2.1 x) := by
      change (c1.1 + s2.1) x = _; rw [hwa1, Pi.add_apply, hc1, hs2]
    have hw2 : w.ofLp.2.1 x = -mulSmoothJet4 (fun z => Real.sin (φ z)) x (u.ofLp.1.1 x) +
        mulSmoothJet4 (fun z => Real.cos (φ z)) x (u.ofLp.2.1 x) := by
      change (-s1.1 + c2.1) x = _; rw [hwa2, Pi.add_apply, hns1, Pi.neg_apply, hs1, hc2]
    rw [hw1, hw2]
    ext k; refine Fin.cases ?_ (fun j => ?_) k
    · simp [mulSmoothJet4]; dsimp only [WithLp.fst, WithLp.snd]
      linear_combination (u.ofLp.2.1 x 0) * Real.cos_sq_add_sin_sq (φ x)
    · have hgsn' : gradVec (fun z => -Real.sin (φ z)) x j = -Real.cos (φ x) * gradVec φ x j := by
        have h : (fun z => -Real.sin (φ z)) = fun z => Real.sin (-φ z) :=
          funext fun z => (Real.sin_neg _).symm
        rw [h]; exact hgsn x j
      simp [mulSmoothJet4, hgc, hgs, hgsn']; dsimp only [WithLp.fst, WithLp.snd]
      linear_combination (u.ofLp.2.1 x j.succ) * Real.cos_sq_add_sin_sq (φ x)

/-- **Exact `U(1)` Gauge Invariance of the Realizable Weak `H¹(Q_L; ℂ)` Magnetic DtN Map:**
For ANY `C²` gauge potential `φ` vanishing on `∂Q_L`, replacing `A` by `A + ∇φ` leaves the
realizable weak `H¹` magnetic Dirichlet-to-Neumann pairing `Λ_{A, q}(g, h)` **IDENTICALLY
INVARIANT** on ALL smooth (`C²`) complex boundary traces `g, h` (including corner traces)! -/
lemma magGaugeMul_mem_H10 {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    {z : H1CBox3 L} (h1 : z.ofLp.1 ∈ H10Box3 L hL) (h2 : z.ofLp.2 ∈ H10Box3 L hL) :
    (magGaugeMul L hL φ hφ z).ofLp.1 ∈ H10Box3 L hL ∧
    (magGaugeMul L hL φ hφ z).ofLp.2 ∈ H10Box3 L hL := by
  constructor
  · exact (H10Box3 L hL).add_mem
      (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_cos.comp hφ) h1)
      (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_sin.comp hφ) h2)
  · exact (H10Box3 L hL).add_mem
      ((H10Box3 L hL).neg_mem (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_sin.comp hφ) h1))
      (mulSmoothH1_mem_H10Box3 hL (Real.contDiff_cos.comp hφ) h2)

private lemma magGaugeMul_sub_mem_H10 {L : ℝ} (hL : 0 < L)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_bdry : VanishesBoxBdryR L φ)
    {ur ui : R3 → ℝ} (hur : ContDiff ℝ 2 ur) (hui : ContDiff ℝ 2 ui) :
    let z := embH1Mag L hL ur ui (hur.of_le (by norm_num)) (hui.of_le (by norm_num))
    (magGaugeMul L hL φ hφ z).ofLp.1 - z.ofLp.1 ∈ H10Box3 L hL ∧
    (magGaugeMul L hL φ hφ z).ofLp.2 - z.ofLp.2 ∈ H10Box3 L hL := by
  intro z
  have hcc : ContDiff ℝ 2 (fun x => Real.cos (φ x)) := Real.contDiff_cos.comp hφ
  have hss : ContDiff ℝ 2 (fun x => Real.sin (φ x)) := Real.contDiff_sin.comp hφ
  have hmul_emb : ∀ (w f : R3 → ℝ) (hw : ContDiff ℝ 2 w) (hf : ContDiff ℝ 2 f),
      mulSmoothH1 L hL w hw (embH1 L hL f (hf.of_le (by norm_num))) =
        embH1 L hL (fun x => w x * f x) ((hw.mul hf).of_le (by norm_num)) := by
    intro w f hw hf
    apply Subtype.ext; apply Lp.ext
    filter_upwards [mulSmoothH1_coeFn L hL w hw (embH1 L hL f (hf.of_le (by norm_num))),
      (memLp_two_μBox3_of_continuous L (continuous_jet4 (hf.of_le (by norm_num)))).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L
        (continuous_jet4 ((hw.mul hf).of_le (by norm_num)))).coeFn_toLp] with x h1 h2 h3
    rw [h1]
    change mulSmoothJet4 w x
      (((memLp_two_μBox3_of_continuous L (continuous_jet4 (hf.of_le (by norm_num)))).toLp
        (jet4 f)) x) =
      ((memLp_two_μBox3_of_continuous L
        (continuous_jet4 ((hw.mul hf).of_le (by norm_num)))).toLp
        (jet4 (fun x => w x * f x))) x
    rw [h2, h3]; ext k; refine Fin.cases (by simp [mulSmoothJet4, jet4]) (fun j => ?_) k
    have hpg : gradVec (fun z => w z * f z) x j = w x * gradVec f x j + f x * gradVec w x j := by
      unfold gradVec
      have hfd := ((hw.differentiable (by norm_num) x).hasFDerivAt.mul
        (hf.differentiable (by norm_num) x).hasFDerivAt).fderiv
      have hfun : (fun z => w z * f z) = w * f := rfl
      rw [hfun, hfd]; simp [smul_eq_mul]
    simp [mulSmoothJet4, jet4, hpg]
  have h1_eq : (magGaugeMul L hL φ hφ z).ofLp.1 =
      embH1 L hL (fun x => Real.cos (φ x) * ur x + Real.sin (φ x) * ui x)
        (((hcc.mul hur).add (hss.mul hui)).of_le (by norm_num)) := by
    change mulSmoothH1 L hL _ hcc (embH1 L hL ur (hur.of_le (by norm_num))) +
      mulSmoothH1 L hL _ hss (embH1 L hL ui (hui.of_le (by norm_num))) = _
    rw [hmul_emb _ _ hcc hur, hmul_emb _ _ hss hui, ← embH1_add]
    rfl
  have h2_eq : (magGaugeMul L hL φ hφ z).ofLp.2 =
      embH1 L hL (fun x => Real.cos (φ x) * ui x - Real.sin (φ x) * ur x)
        (((hcc.mul hui).sub (hss.mul hur)).of_le (by norm_num)) := by
    change -(mulSmoothH1 L hL _ hss (embH1 L hL ur (hur.of_le (by norm_num)))) +
      mulSmoothH1 L hL _ hcc (embH1 L hL ui (hui.of_le (by norm_num))) = _
    rw [hmul_emb _ _ hss hur, hmul_emb _ _ hcc hui, neg_add_eq_sub, ← embH1_sub]
    rfl
  constructor
  · rw [h1_eq]
    exact embH1_sub_mem_H10Box3_of_sameBdryTrace hL ((hcc.mul hur).add (hss.mul hui)) hur
      fun j y hy => by
        obtain ⟨hp, hn⟩ := hφ_bdry j y hy
        exact ⟨by simp [hp], by simp [hn]⟩
  · rw [h2_eq]
    exact embH1_sub_mem_H10Box3_of_sameBdryTrace hL ((hcc.mul hui).sub (hss.mul hur)) hui
      fun j y hy => by
        obtain ⟨hp, hn⟩ := hφ_bdry j y hy
        exact ⟨by simp [hp], by simp [hn]⟩

theorem weakMagSchrodDtN_gauge_invariance {L M_A M_A' M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMA' : 0 ≤ M_A') (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_bdry : VanishesBoxBdryR L φ)
    (hA'_bd : ∀ x ∈ closedBox3 L,
      ‖A x + (WithLp.toLp 2 (gradVec φ x) : EuclideanSpace ℝ (Fin 3))‖ ≤ M_A')
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (hcoerc' : M_A' ^ 2 - q_min < 6 / L ^ 2)
    {gr gi hr hi : R3 → ℝ} (hgr : ContDiff ℝ 2 gr) (hgi : ContDiff ℝ 2 gi)
    (hhr : ContDiff ℝ 2 hr) (hhi : ContDiff ℝ 2 hi) :
    let A' : R3 → EuclideanSpace ℝ (Fin 3) := fun x =>
      A x + WithLp.toLp 2 (gradVec φ x)
    have hA'_cont : Continuous A' := hA_cont.add
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun j => continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) j))
    let g := embH1Mag L hL gr gi (hgr.of_le (by norm_num)) (hgi.of_le (by norm_num))
    let h := embH1Mag L hL hr hi (hhr.of_le (by norm_num)) (hhi.of_le (by norm_num))
    weakMagSchrodDtN hL hMA' hMq hA'_cont hA'_bd hq_cont hq_bd hq_min hcoerc' g h =
      weakMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g h := by
  intro A' hA'_cont g h
  have htr_sub : ∀ (ur ui : R3 → ℝ) (hur : ContDiff ℝ 2 ur) (hui : ContDiff ℝ 2 ui),
      let z := embH1Mag L hL ur ui (hur.of_le (by norm_num)) (hui.of_le (by norm_num))
      (magGaugeMul L hL φ hφ z).ofLp.1 - z.ofLp.1 ∈ H10Box3 L hL ∧
      (magGaugeMul L hL φ hφ z).ofLp.2 - z.ofLp.2 ∈ H10Box3 L hL :=
    fun _ _ hur hui => magGaugeMul_sub_mem_H10 hL hφ hφ_bdry hur hui
  -- Now prove `u' = magGaugeMul φ u` is the unique weak lift for `(A', q)` with trace `g`!
  set u := weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g
  have hu_spec := (exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    hq_min hcoerc g).choose_spec.1
  have hu'_lift : weakMagSchrodLift hL hMA' hMq hA'_cont hA'_bd hq_cont hq_bd hq_min hcoerc' g =
      magGaugeMul L hL φ hφ u := by
    have huniq := (exists_unique_weakMagSchrodLift hL hMA' hMq hA'_cont hA'_bd hq_cont hq_bd
      hq_min hcoerc' g).choose_spec.2 (magGaugeMul L hL φ hφ u)
    refine (huniq ⟨⟨?_, ?_⟩, fun v => ?_⟩).symm
    · have hsub := (magGaugeMul L hL φ hφ).map_sub u g
      have h1 : (magGaugeMul L hL φ hφ u).ofLp.1 - g.ofLp.1 =
          (magGaugeMul L hL φ hφ (u - g)).ofLp.1 +
            ((magGaugeMul L hL φ hφ g).ofLp.1 - g.ofLp.1) := by
        rw [hsub]; simp
      rw [h1]
      exact (H10Box3 L hL).add_mem (magGaugeMul_mem_H10 hL hφ hu_spec.1.1 hu_spec.1.2).1
        (htr_sub gr gi hgr hgi).1
    · have hsub := (magGaugeMul L hL φ hφ).map_sub u g
      have h2 : (magGaugeMul L hL φ hφ u).ofLp.2 - g.ofLp.2 =
          (magGaugeMul L hL φ hφ (u - g)).ofLp.2 +
            ((magGaugeMul L hL φ hφ g).ofLp.2 - g.ofLp.2) := by
        rw [hsub]; simp
      rw [h2]
      exact (H10Box3 L hL).add_mem (magGaugeMul_mem_H10 hL hφ hu_spec.1.1 hu_spec.1.2).2
        (htr_sub gr gi hgr hgi).2
    · let w_c := magGaugeMul L hL (fun x => -φ x) hφ.neg (h10CToH1C L hL v)
      have hw_mem := magGaugeMul_mem_H10 hL hφ.neg (z := h10CToH1C L hL v) v.ofLp.1.2 v.ofLp.2.2
      have hw_mem1 : w_c.ofLp.1 ∈ H10Box3 L hL := hw_mem.1
      have hw_mem2 : w_c.ofLp.2 ∈ H10Box3 L hL := hw_mem.2
      let w0 : H10CBox3 L hL := WithLp.toLp 2 (⟨w_c.ofLp.1, hw_mem1⟩, ⟨w_c.ofLp.2, hw_mem2⟩)
      have hw0_eq : h10CToH1C L hL w0 = w_c := rfl
      have hinv : magGaugeMul L hL φ hφ (h10CToH1C L hL w0) = h10CToH1C L hL v := by
        rw [hw0_eq]
        have h := magGaugeMul_neg_comp hL hφ.neg (h10CToH1C L hL v)
        have hnn : (fun x => - -φ x) = φ := funext fun x => neg_neg (φ x)
        simpa [hnn] using h
      rw [← hinv, magSchrodForm_gauge_invariance hL hMA hMA' hMq hA_cont hA_bd hφ hA'_bd
        hq_cont hq_bd]
      exact hu_spec.2 w0
  -- Conclude `weakMagSchrodDtN (A', q) g h = weakMagSchrodDtN (A, q) g h`!
  unfold weakMagSchrodDtN
  rw [hu'_lift]
  have htr_h := htr_sub hr hi hhr hhi
  let vh : H10CBox3 L hL := WithLp.toLp 2
    (⟨(magGaugeMul L hL φ hφ h).ofLp.1 - h.ofLp.1, htr_h.1⟩,
     ⟨(magGaugeMul L hL φ hφ h).ofLp.2 - h.ofLp.2, htr_h.2⟩)
  have hgh : magGaugeMul L hL φ hφ h = h + h10CToH1C L hL vh := by
    apply WithLp.ofLp_injective
    exact Prod.ext
      (by change (magGaugeMul L hL φ hφ h).ofLp.1 =
        h.ofLp.1 + ((magGaugeMul L hL φ hφ h).ofLp.1 - h.ofLp.1); abel)
      (by change (magGaugeMul L hL φ hφ h).ofLp.2 =
        h.ofLp.2 + ((magGaugeMul L hL φ hφ h).ofLp.2 - h.ofLp.2); abel)
  have hu'_harm : magSchrodForm hMA' hMq hA'_cont hA'_bd hq_cont hq_bd
      (weakMagSchrodLift hL hMA' hMq hA'_cont hA'_bd hq_cont hq_bd hq_min hcoerc' g)
      (h10CToH1C L hL vh) = 0 :=
    (exists_unique_weakMagSchrodLift hL hMA' hMq hA'_cont hA'_bd hq_cont hq_bd
      hq_min hcoerc' g).choose_spec.1.2 vh
  rw [hu'_lift] at hu'_harm
  have hlin := (magSchrodBilinCLM hMA' hMq hA'_cont hA'_bd hq_cont hq_bd
    (magGaugeMul L hL φ hφ u)).map_add h (h10CToH1C L hL vh)
  change magSchrodForm hMA' hMq hA'_cont hA'_bd hq_cont hq_bd (magGaugeMul L hL φ hφ u)
      (h + h10CToH1C L hL vh) =
    magSchrodForm hMA' hMq hA'_cont hA'_bd hq_cont hq_bd (magGaugeMul L hL φ hφ u) h +
    magSchrodForm hMA' hMq hA'_cont hA'_bd hq_cont hq_bd (magGaugeMul L hL φ hφ u)
      (h10CToH1C L hL vh) at hlin
  rw [← hgh] at hlin
  rw [magSchrodForm_gauge_invariance hL hMA hMA' hMq hA_cont hA_bd hφ hA'_bd hq_cont hq_bd] at hlin
  linarith

end U1GaugeDtNInvariance

/-! ## Section 3: Non-Vacuous Corner-Trace Solvability & Explicit `U(1)` Gauge Non-Uniqueness -/

section U1GaugeWitness

/-- **Realizable Corner-Trace Solvability for the 3D Magnetic Schrödinger Equation:**
For ANY continuous `(A, q)` satisfying the unified coercivity threshold `M_A² - q_min < 6 / L²`,
the classical cube-corner obstruction trace `cornerSqTrace L x = ‖x - (L/2, L/2, L/2)‖²` admits a
**UNIQUE** realizable weak `H¹(Q_L; ℂ)` solution `u` to `L_{A, q} u = 0` with `u - g ∈ H¹₀(Q_L; ℂ)`.
This directly proves the weak `H¹` magnetic Calderón formulation is non-vacuous on corner traces! -/
theorem corner_trace_magSchrod_solvable {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) :
    let g := embH1Mag L hL (cornerSqTrace L) (fun _ => 0)
      ((contDiff_cornerSqTrace L).of_le (by simp)) contDiff_const
    ∃! u : H1CBox3 L,
      (u.ofLp.1 - g.ofLp.1 ∈ H10Box3 L hL ∧ u.ofLp.2 - g.ofLp.2 ∈ H10Box3 L hL) ∧
      ∀ v : H10CBox3 L hL,
        magSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u (h10CToH1C L hL v) = 0 :=
  exists_unique_weakMagSchrodLift hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc _

/-- Concrete polynomial gauge bubble vanishing on all 6 faces of `∂Q_L`:
`φ_bub(x) = ((L/2)² - x₀²)((L/2)² - x₁²)((L/2)² - x₂²)`. -/
noncomputable def boxBubbleGauge (L : ℝ) (x : R3) : ℝ :=
  ((L / 2) ^ 2 - (x 0) ^ 2) * ((L / 2) ^ 2 - (x 1) ^ 2) * ((L / 2) ^ 2 - (x 2) ^ 2)

lemma contDiff_boxBubbleGauge (L : ℝ) : ContDiff ℝ 2 (boxBubbleGauge L) := by
  unfold boxBubbleGauge
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 (fun x : R3 => (L / 2) ^ 2 - (x j) ^ 2) := fun j =>
    contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).contDiff.pow 2)
  exact ((hc 0).mul (hc 1)).mul (hc 2)

lemma vanishesBoxBdryR_boxBubbleGauge (L : ℝ) : VanishesBoxBdryR L (boxBubbleGauge L) := by
  intro j y _
  have hcoord : ∀ (k : Fin 3) (t : ℝ), (boxPoint b3 k t y) k = t := fun k t => by
    have h := boxPoint_inner_same b3 k t y
    simpa [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using h
  fin_cases j
  · constructor <;> (unfold boxBubbleGauge; simp [hcoord 0, neg_div])
  · constructor <;> (unfold boxBubbleGauge; simp [hcoord 1, neg_div])
  · constructor <;> (unfold boxBubbleGauge; simp [hcoord 2, neg_div])

lemma gradVec_boxBubbleGauge_eq (L : ℝ) (x : R3) :
    gradVec (boxBubbleGauge L) x 0 =
      -2 * x 0 * ((L / 2) ^ 2 - (x 1) ^ 2) * ((L / 2) ^ 2 - (x 2) ^ 2) ∧
    gradVec (boxBubbleGauge L) x 1 =
      -2 * x 1 * ((L / 2) ^ 2 - (x 0) ^ 2) * ((L / 2) ^ 2 - (x 2) ^ 2) ∧
    gradVec (boxBubbleGauge L) x 2 =
      -2 * x 2 * ((L / 2) ^ 2 - (x 0) ^ 2) * ((L / 2) ^ 2 - (x 1) ^ 2) := by
  have hdir : ∀ j : Fin 3, ∀ d : ℝ,
      HasDerivAt (fun t : ℝ => boxBubbleGauge L (x + t • EuclideanSpace.single j (1 : ℝ))) d 0 →
      gradVec (boxBubbleGauge L) x j = d := fun j d hd => by
    unfold gradVec
    have hfd := ((contDiff_boxBubbleGauge L).differentiable (by norm_num) x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hfd0 : HasFDerivAt (boxBubbleGauge L) (fderiv ℝ (boxBubbleGauge L) x)
        (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by simpa using hfd
    change HasDerivAt (boxBubbleGauge L ∘ fun t : ℝ => x + t • EuclideanSpace.single j 1) d 0 at hd
    exact (hfd0.comp_hasDerivAt 0 hline).unique hd
  refine ⟨hdir 0 _ ?_, hdir 1 _ ?_, hdir 2 _ ?_⟩
  · have hfn : (fun t : ℝ => boxBubbleGauge L (x + t • EuclideanSpace.single (0 : Fin 3) 1)) =
        fun t => ((L / 2) ^ 2 - (x 0 + t) ^ 2) *
          (((L / 2) ^ 2 - (x 1) ^ 2) * ((L / 2) ^ 2 - (x 2) ^ 2)) := funext fun t => by
      unfold boxBubbleGauge; simp; ring
    rw [hfn]
    have hd1 : HasDerivAt (fun t : ℝ => (L / 2) ^ 2 - (x 0 + t) ^ 2) (-2 * x 0) 0 := by
      have hsq : HasDerivAt (fun t : ℝ => (x 0 + t) ^ 2) (2 * (x 0 + 0) ^ 1 * 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).fun_pow 2
      exact (hsq.const_sub ((L / 2) ^ 2)).congr_deriv (by ring)
    exact (hd1.mul_const (((L / 2) ^ 2 - (x 1) ^ 2) * ((L / 2) ^ 2 - (x 2) ^ 2))).congr_deriv
      (by ring)
  · have hfn : (fun t : ℝ => boxBubbleGauge L (x + t • EuclideanSpace.single (1 : Fin 3) 1)) =
        fun t => ((L / 2) ^ 2 - (x 1 + t) ^ 2) *
          (((L / 2) ^ 2 - (x 0) ^ 2) * ((L / 2) ^ 2 - (x 2) ^ 2)) := funext fun t => by
      unfold boxBubbleGauge; simp; ring
    rw [hfn]
    have hd1 : HasDerivAt (fun t : ℝ => (L / 2) ^ 2 - (x 1 + t) ^ 2) (-2 * x 1) 0 := by
      have hsq : HasDerivAt (fun t : ℝ => (x 1 + t) ^ 2) (2 * (x 1 + 0) ^ 1 * 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 1)).fun_pow 2
      exact (hsq.const_sub ((L / 2) ^ 2)).congr_deriv (by ring)
    exact (hd1.mul_const (((L / 2) ^ 2 - (x 0) ^ 2) * ((L / 2) ^ 2 - (x 2) ^ 2))).congr_deriv
      (by ring)
  · have hfn : (fun t : ℝ => boxBubbleGauge L (x + t • EuclideanSpace.single (2 : Fin 3) 1)) =
        fun t => ((L / 2) ^ 2 - (x 2 + t) ^ 2) *
          (((L / 2) ^ 2 - (x 0) ^ 2) * ((L / 2) ^ 2 - (x 1) ^ 2)) := funext fun t => by
      unfold boxBubbleGauge; simp; ring
    rw [hfn]
    have hd1 : HasDerivAt (fun t : ℝ => (L / 2) ^ 2 - (x 2 + t) ^ 2) (-2 * x 2) 0 := by
      have hsq : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2) (2 * (x 2 + 0) ^ 1 * 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 2)).fun_pow 2
      exact (hsq.const_sub ((L / 2) ^ 2)).congr_deriv (by ring)
    exact (hd1.mul_const (((L / 2) ^ 2 - (x 0) ^ 2) * ((L / 2) ^ 2 - (x 1) ^ 2))).congr_deriv
      (by ring)

/-- **Explicit Non-Vacuous `U(1)` Gauge Non-Uniqueness Witness in 3D:**
For ANY cube side length `L > 0`, there exist TWO genuinely distinct smooth magnetic potentials
`A₁ = 0` and `A₂ = ∇φ ≠ 0` (witnessed at the interior point `x₀ = (L/4, 0, 0) ∈ Q_L`) with
electric potential `q = 0`, both satisfying unified coercivity `M_A² < 6 / L²`, whose realizable
weak `H¹(Q_L; ℂ)` magnetic DtN pairings `Λ_{A₁, 0}(g, h)` and `Λ_{A₂, 0}(g, h)` are **IDENTICALLY
EQUAL** for EVERY smooth (`C²`) complex boundary trace pair `(g, h)` (including corner traces)! -/
theorem weakMagSchrodDtN_explicit_gauge_nonuniqueness_3D {L : ℝ} (hL : 0 < L) :
    let φ : R3 → ℝ := fun x => (1 / L ^ 6) * boxBubbleGauge L x
    let A₁ : R3 → EuclideanSpace ℝ (Fin 3) := fun _ => 0
    let A₂ : R3 → EuclideanSpace ℝ (Fin 3) := fun x => WithLp.toLp 2 (gradVec φ x)
    let q : R3 → ℝ := fun _ => 0
    ∃ (hA₁_cont : Continuous A₁) (hA₁_bd : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ 0)
      (hA₂_cont : Continuous A₂) (hA₂_bd : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ 1 / (4 * L))
      (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ 0)
      (hq_min : ∀ x ∈ closedBox3 L, (0 : ℝ) ≤ q x)
      (hc₁ : (0 : ℝ) ^ 2 - 0 < 6 / L ^ 2)
      (hc₂ : (1 / (4 * L)) ^ 2 - 0 < 6 / L ^ 2),
      (∃ x₀ ∈ boxSetND b3 L, A₂ x₀ ≠ A₁ x₀) ∧
      ∀ (gr gi hr hi : R3 → ℝ) (hgr : ContDiff ℝ 2 gr) (hgi : ContDiff ℝ 2 gi)
        (hhr : ContDiff ℝ 2 hr) (hhi : ContDiff ℝ 2 hi),
        let g := embH1Mag L hL gr gi (hgr.of_le (by norm_num)) (hgi.of_le (by norm_num))
        let h := embH1Mag L hL hr hi (hhr.of_le (by norm_num)) (hhi.of_le (by norm_num))
        weakMagSchrodDtN hL (by positivity) le_rfl hA₂_cont hA₂_bd hq_cont hq_bd hq_min hc₂ g h =
          weakMagSchrodDtN hL le_rfl le_rfl hA₁_cont hA₁_bd hq_cont hq_bd hq_min hc₁ g h := by
  intro φ A₁ A₂ q
  have hφ : ContDiff ℝ 2 φ := contDiff_const.mul (contDiff_boxBubbleGauge L)
  have hφ_bdry : VanishesBoxBdryR L φ := fun j y hy => by
    obtain ⟨hp, hn⟩ := vanishesBoxBdryR_boxBubbleGauge L j y hy
    exact ⟨by simp [φ, hp], by simp [φ, hn]⟩
  have hgrad_scale : ∀ x j, gradVec φ x j = (1 / L ^ 6) * gradVec (boxBubbleGauge L) x j := by
    intro x j; unfold gradVec
    have hfd := ((contDiff_boxBubbleGauge L).differentiable (by norm_num) x).hasFDerivAt.const_mul
      (1 / L ^ 6)
    change fderiv ℝ (fun z => (1 / L ^ 6) * boxBubbleGauge L z) x (EuclideanSpace.single j 1) = _
    rw [hfd.fderiv]; rfl
  have hA₁_cont : Continuous A₁ := continuous_const
  have hA₁_bd : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ 0 := fun _ _ => by simp [A₁]
  have hA₂_cont : Continuous A₂ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun j => continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) j)
  have hA₂_bd : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ 1 / (4 * L) := fun x hx => by
    have hcoord : ∀ j : Fin 3, |x j| ≤ L / 2 := fun j => by
      obtain ⟨c, hc, rfl⟩ := hx
      have hm := hc j (Set.mem_univ j)
      have heq : (boxCoordEquiv b3 c) j = c j := by
        have hr := b3.repr_apply_apply (boxCoordEquiv b3 c) j
        have hre : b3.repr (boxCoordEquiv b3 c) = WithLp.toLp 2 c := by
          rw [boxCoordEquiv_apply]; simp
        have hjj : (b3.repr (boxCoordEquiv b3 c)) j = c j := by rw [hre]
        have hbi : (b3.repr (boxCoordEquiv b3 c)) j = (boxCoordEquiv b3 c) j := by
          rw [hr]; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
        linarith
      rw [heq]; exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
    have hfac : ∀ j : Fin 3, |(L / 2) ^ 2 - (x j) ^ 2| ≤ L ^ 2 / 4 := fun j => by
      have hsq : (x j) ^ 2 ≤ (L / 2) ^ 2 := by nlinarith [abs_le.mp (hcoord j)]
      rw [abs_of_nonneg (by linarith)]
      nlinarith [sq_nonneg (x j)]
    have hgb := gradVec_boxBubbleGauge_eq L x
    have hcomp_bd : ∀ j : Fin 3, |gradVec (boxBubbleGauge L) x j| ≤ L ^ 5 / 16 := fun j => by
      have h1 : ∀ a b c : ℝ, |a| ≤ L / 2 → |b| ≤ L ^ 2 / 4 → |c| ≤ L ^ 2 / 4 →
          |-2 * a * b * c| ≤ L ^ 5 / 16 := fun a b c ha hb hc => by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2a : 2 * |a| ≤ L := by linarith
        have hbc : |b| * |c| ≤ (L ^ 2 / 4) * (L ^ 2 / 4) :=
          mul_le_mul hb hc (abs_nonneg c) (by positivity)
        have hprod : (2 * |a|) * (|b| * |c|) ≤ L * ((L ^ 2 / 4) * (L ^ 2 / 4)) :=
          mul_le_mul h2a hbc (mul_nonneg (abs_nonneg b) (abs_nonneg c)) hL.le
        nlinarith [show L * ((L ^ 2 / 4) * (L ^ 2 / 4)) = L ^ 5 / 16 by ring]
      fin_cases j
      · change |gradVec (boxBubbleGauge L) x 0| ≤ _; rw [hgb.1]
        exact h1 _ _ _ (hcoord 0) (hfac 1) (hfac 2)
      · change |gradVec (boxBubbleGauge L) x 1| ≤ _; rw [hgb.2.1]
        exact h1 _ _ _ (hcoord 1) (hfac 0) (hfac 2)
      · change |gradVec (boxBubbleGauge L) x 2| ≤ _; rw [hgb.2.2]
        exact h1 _ _ _ (hcoord 2) (hfac 0) (hfac 1)
    have hL6 : 0 < L ^ 6 := pow_pos hL 6
    have hφ_comp : ∀ j : Fin 3, |gradVec φ x j| ≤ 1 / (16 * L) := fun j => by
      rw [hgrad_scale, abs_mul, abs_of_pos (one_div_pos.mpr hL6)]
      have hmul := mul_le_mul_of_nonneg_left (hcomp_bd j) (one_div_pos.mpr hL6).le
      refine hmul.trans_eq ?_
      field_simp [hL.ne']
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin 3, ‖(A₂ x) j‖ ^ 2 ≤ (1 / (4 * L)) ^ 2 := by
      have heach : ∀ j : Fin 3, ‖(A₂ x) j‖ ^ 2 ≤ (1 / (16 * L)) ^ 2 := fun j => by
        rw [Real.norm_eq_abs]; change |gradVec φ x j| ^ 2 ≤ _
        nlinarith [hφ_comp j, abs_nonneg (gradVec φ x j)]
      calc ∑ j : Fin 3, ‖(A₂ x) j‖ ^ 2
          ≤ ∑ _j : Fin 3, (1 / (16 * L)) ^ 2 := Finset.sum_le_sum fun j _ => heach j
        _ = 3 * (1 / (16 * L)) ^ 2 := by simp
        _ ≤ (1 / (4 * L)) ^ 2 := by
            have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
            rw [div_pow, div_pow, one_pow]
            have h3 : (3 : ℝ) * (1 / (16 * L) ^ 2) = 3 / (256 * L ^ 2) := by ring
            have h16 : (1 : ℝ) / (4 * L) ^ 2 = 16 / (256 * L ^ 2) := by
              field_simp [hL.ne']; ring
            rw [h3, h16]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
  have hq_cont : Continuous q := continuous_const
  have hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ 0 := fun _ _ => by simp [q]
  have hq_min : ∀ x ∈ closedBox3 L, (0 : ℝ) ≤ q x := fun _ _ => le_rfl
  have hc₁ : (0 : ℝ) ^ 2 - 0 < 6 / L ^ 2 := by norm_num; positivity
  have hc₂ : (1 / (4 * L)) ^ 2 - 0 < 6 / L ^ 2 := by
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
    have heq : (1 / (4 * L)) ^ 2 - 0 = (1 / 16) / L ^ 2 := by field_simp [hL.ne']; ring
    rw [heq]; exact div_lt_div_of_pos_right (by norm_num) hL2
  refine ⟨hA₁_cont, hA₁_bd, hA₂_cont, hA₂_bd, hq_cont, hq_bd, hq_min, hc₁, hc₂, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![L / 4, 0, 0], ?_, ?_⟩
    · intro j; fin_cases j <;>
        simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] <;>
        constructor <;> linarith
    · intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) heq
      change gradVec φ (WithLp.toLp 2 ![L / 4, 0, 0]) 0 = 0 at h0
      rw [hgrad_scale, (gradVec_boxBubbleGauge_eq L _).1] at h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero] at h0
      have hval : (1 / L ^ 6) * (-2 * (L / 4) * (L / 2) ^ 2 * (L / 2) ^ 2) = -(1 / (32 * L)) := by
        field_simp [hL.ne']; ring
      rw [hval] at h0
      have hpos : (0 : ℝ) < 1 / (32 * L) := by positivity
      linarith
  · intro gr gi hr hi hgr hgi hhr hhi
    have hA'_eq : (fun x => A₁ x + WithLp.toLp 2 (gradVec φ x)) = A₂ := funext fun x => by
      simp [A₁, A₂]
    have hA'_bd : ∀ x ∈ closedBox3 L,
        ‖A₁ x + WithLp.toLp 2 (gradVec φ x)‖ ≤ 1 / (4 * L) := fun x hx => by
      simpa [A₁] using hA₂_bd x hx
    have hinv := weakMagSchrodDtN_gauge_invariance hL le_rfl (by positivity) le_rfl
      hA₁_cont hA₁_bd hφ hφ_bdry hA'_bd hq_cont hq_bd hq_min hc₁ hc₂ hgr hgi hhr hhi
    simpa only [hA'_eq] using hinv

end U1GaugeWitness

/-! ## Section 4: Complexified Weak `H¹` Magnetic DtN, Fréchet Derivative & CGO Recovery -/

section LinearizedMagSchrodDtN

/-- Isometric complex-structure operator `u = (u_r, u_i) ↦ i u = (-u_i, u_r)` on `H1CBox3 L`. -/
noncomputable def mulI_H1C (L : ℝ) : H1CBox3 L →L[ℝ] H1CBox3 L :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1)
      map_add' := fun u v => by
        apply WithLp.ofLp_injective; exact Prod.ext (neg_add _ _) rfl
      map_smul' := fun c u => by
        apply WithLp.ofLp_injective; exact Prod.ext (smul_neg c u.ofLp.2).symm rfl }
    1 fun u => by
      change ‖(WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1) : H1CBox3 L)‖ ≤ 1 * ‖u‖
      have hsq : ‖(WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1) : H1CBox3 L)‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [h1C_norm_sq, h1C_norm_sq]; dsimp only [WithLp.ofLp_toLp]; rw [norm_neg]; ring
      have hn : ‖(WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1) : H1CBox3 L)‖ = ‖u‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1) : H1CBox3 L), norm_nonneg u]
      rw [hn, one_mul]

lemma norm_mulI_H1C (L : ℝ) (u : H1CBox3 L) : ‖mulI_H1C L u‖ = ‖u‖ := by
  have hsq : ‖mulI_H1C L u‖ ^ 2 = ‖u‖ ^ 2 := by
    change ‖(WithLp.toLp 2 (-u.ofLp.2, u.ofLp.1) : H1CBox3 L)‖ ^ 2 = ‖u‖ ^ 2
    rw [h1C_norm_sq, h1C_norm_sq]; dsimp only [WithLp.ofLp_toLp]; rw [norm_neg]; ring
  nlinarith [norm_nonneg (mulI_H1C L u), norm_nonneg u]

/-- Complexified (sesquilinear) realizable weak `H¹` magnetic DtN pairing:
`Λ^ℂ_{A, q}(g, h) = Λ_{A, q}(g, h) + i Λ_{A, q}(g, i h)`. -/
noncomputable def cplxWeakMagSchrodDtN {L M_A M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hq_min : ∀ x ∈ closedBox3 L, q_min ≤ q x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2) (g h : H1CBox3 L) : ℂ :=
  ⟨weakMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g h,
   weakMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd hq_min hcoerc g (mulI_H1C L h)⟩

/-- Exact real-valued weak `H¹` magnetic Fréchet variation bilinear form at `(A = 0, q = 0)`:
`dB_{(0,0)}(A, q)(u, v) = ∫_{Q_L} (⟪∇u_i, A v_r⟫ + ⟪A u_r, ∇v_i⟫ - ⟪∇u_r, A v_i⟫ - ⟪A u_i, ∇v_r⟫
  + q (u_r v_r + u_i v_i))`. -/
noncomputable def linMagSchrodForm {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : H1CBox3 L) : ℝ :=
  ⟪h1GradLp L u.ofLp.2, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫ +
  ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1), h1GradLp L v.ofLp.2⟫ -
  ⟪h1GradLp L u.ofLp.1, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫ -
  ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2), h1GradLp L v.ofLp.1⟫ +
  ⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
  ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫

/-- Exact harmonic (`A = 0, q = 0`) weak `H¹(Q_L; ℂ)` Dirichlet lift. -/
noncomputable def weakHarmLiftC {L : ℝ} (hL : 0 < L) (g : H1CBox3 L) : H1CBox3 L :=
  weakMagSchrodLift hL le_rfl le_rfl (A := fun _ => 0) continuous_const
    (fun _ _ => by simp) (q := fun _ => 0) continuous_const (fun _ _ => by simp)
    (fun _ _ => le_rfl) (by norm_num; positivity) g

/-- Real-valued linearized weak `H¹` magnetic Schrödinger DtN map at `(A = 0, q = 0)`:
`dΛ_{(0,0)}(A, q)(g, h) = linMagSchrodForm A q (weakHarmLiftC g) (weakHarmLiftC h)`. -/
noncomputable def linMagSchrodDtN {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (g h : H1CBox3 L) : ℝ :=
  linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd
    (weakHarmLiftC hL g) (weakHarmLiftC hL h)

/-- Complexified linearized weak `H¹` magnetic Schrödinger DtN map at `(A = 0, q = 0)`:
`dΛ^ℂ_{(0,0)}(A, q)(g, h) = dΛ(g, h) + i dΛ(g, i h)`. -/
noncomputable def cplxLinMagSchrodDtN {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (g h : H1CBox3 L) : ℂ :=
  ⟨linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h,
   linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g (mulI_H1C L h)⟩

/-- Operator-norm bound predicate on the linearized weak `H¹(Q_L; ℂ)` magnetic DtN map. -/
def HasWeakH1LinMagDtNBound {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (δ : ℝ) : Prop :=
  ∀ g h : H1CBox3 L,
    |linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h| ≤ δ * ‖g‖ * ‖h‖

lemma norm_cplxLinMagSchrodDtN_le {L M_A M_q δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (_hδ : 0 ≤ δ) (hbd : HasWeakH1LinMagDtNBound hL hMA hMq hA_cont hA_bd hq_cont hq_bd δ)
    (g h : H1CBox3 L) :
    ‖cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h‖ ≤
      2 * δ * ‖g‖ * ‖h‖ := by
  have h1 := hbd g h
  have h2 := hbd g (mulI_H1C L h)
  rw [norm_mulI_H1C] at h2
  have hre : |(cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h).re| ≤
      δ * ‖g‖ * ‖h‖ := h1
  have him : |(cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h).im| ≤
      δ * ‖g‖ * ‖h‖ := h2
  have htri := Complex.norm_le_abs_re_add_abs_im
    (cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h)
  linarith

/-- Any `C²` complex function `(u_r, u_i)` whose real and imaginary parts are harmonic on `Q_L`
(`∑ j, ∂_j ∂_j u_r = 0`, `∑ j, ∂_j ∂_j u_i = 0`) equals its own weak `H¹` harmonic lift! -/
theorem weakHarmLiftC_eq_embH1Mag_of_harmonic {L : ℝ} (hL : 0 < L)
    {ur ui : R3 → ℝ} (hur : ContDiff ℝ 2 ur) (hui : ContDiff ℝ 2 ui)
    (hΔr : ∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j ur) x = 0)
    (hΔi : ∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j ui) x = 0) :
    weakHarmLiftC hL (embH1Mag L hL ur ui (hur.of_le (by norm_num)) (hui.of_le (by norm_num))) =
      embH1Mag L hL ur ui (hur.of_le (by norm_num)) (hui.of_le (by norm_num)) := by
  set g := embH1Mag L hL ur ui (hur.of_le (by norm_num)) (hui.of_le (by norm_num))
  have huniq := (exists_unique_weakMagSchrodLift hL le_rfl le_rfl (A := fun _ => 0) continuous_const
    (fun _ _ => by simp) (q := fun _ => 0) continuous_const (fun _ _ => by simp)
    (fun _ _ => le_rfl) (by norm_num; positivity) g).choose_spec.2 g
  have hreal_orth : ∀ (w : R3 → ℝ) (hw : ContDiff ℝ 2 w)
      (hΔ : ∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j w) x = 0)
      (v : H1Box3 L), v ∈ H10Box3 L hL →
      ⟪h1GradLp L (embH1 L hL w (hw.of_le (by norm_num))), h1GradLp L v⟫ = 0 := by
    intro w hw hΔ v hv
    refine H10Box3_closed_prop hL
      (P := fun z : H1Box3 L =>
        ⟪h1GradLp L (embH1 L hL w (hw.of_le (by norm_num))), h1GradLp L z⟫ = 0)
      ?_ (fun e he hbdry => ?_) v hv
    · exact isClosed_eq
        ((innerSL ℝ (h1GradLp L (embH1 L hL w (hw.of_le (by norm_num))))).continuous.comp
          (h1GradLp L).continuous) continuous_const
    · have hinner_eq :
          ⟪h1GradLp L (embH1 L hL w (hw.of_le (by norm_num))),
           h1GradLp L (embH1 L hL e (he.of_le (by norm_num)))⟫ =
          ∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDerivR b3 j w x * dirDerivR b3 j e x := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1GradLp_embH1_coeFn L hL w (hw.of_le (by norm_num)),
          h1GradLp_embH1_coeFn L hL e (he.of_le (by norm_num))] with x hwx hex
        rw [hwx, hex, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hgd : ∀ (f : R3 → ℝ), gradVec f x j = dirDerivR b3 j f x := fun f => by
          unfold gradVec dirDerivR
          congr 1; ext k
          simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
        rw [hgd w, hgd e]; ring
      rw [hinner_eq]
      have hF : ∀ j : Fin 3, ContDiff ℝ 1 (dirDerivR b3 j w) := fun j =>
        (hw.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiff_const
      have hibp := box_div_ibp_C1 hL hF (he.of_le (by norm_num)) hbdry
      rw [hibp]
      have hzero : ∫ x in boxSetND b3 L, (∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j w) x) * e x =
          0 := by
        have hcongr : ∫ x in boxSetND b3 L,
            (∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j w) x) * e x =
            ∫ _x in boxSetND b3 L, (0 : ℝ) :=
          setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => by
            rw [hΔ x hx, zero_mul]
        rw [hcongr, integral_zero]
      rw [hzero, neg_zero]
  refine (huniq ⟨⟨by simp, by simp⟩, fun v => ?_⟩).symm
  unfold magSchrodForm magCovReLp magCovImLp
  have hzero_vec : ∀ f : Lp ℝ 2 (μBox3 L),
      mulVecFieldLp (L := L) (M_A := 0) le_rfl (A := fun _ => 0) continuous_const
        (fun _ _ => by simp) f = 0 := fun f => by
    apply Lp.ext
    filter_upwards [mulVecFieldLp_coeFn (L := L) (M_A := 0) le_rfl (A := fun _ => 0)
        continuous_const (fun _ _ => by simp) f,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)] with x h1 h2
    rw [h1, h2]; simp
  have hzero_sc : ∀ f : Lp ℝ 2 (μBox3 L),
      mulScalarFieldLp (L := L) (M_q := 0) le_rfl (q := fun _ => 0) continuous_const
        (fun _ _ => by simp) f = 0 := fun f => by
    apply Lp.ext
    filter_upwards [mulScalarFieldLp_coeFn (L := L) (M_q := 0) le_rfl (q := fun _ => 0)
        continuous_const (fun _ _ => by simp) f,
      Lp.coeFn_zero ℝ 2 (μBox3 L)] with x h1 h2
    rw [h1, h2]; simp
  change ⟪h1GradLp L g.ofLp.2 + mulVecFieldLp (L := L) (M_A := 0) le_rfl (A := fun _ => 0)
        continuous_const (fun _ _ => by simp) (h1ValLp L g.ofLp.1),
      h1GradLp L (h10CToH1C L hL v).ofLp.2 + mulVecFieldLp (L := L) (M_A := 0) le_rfl
        (A := fun _ => 0) continuous_const (fun _ _ => by simp)
        (h1ValLp L (h10CToH1C L hL v).ofLp.1)⟫ +
    ⟪-(h1GradLp L g.ofLp.1) + mulVecFieldLp (L := L) (M_A := 0) le_rfl (A := fun _ => 0)
        continuous_const (fun _ _ => by simp) (h1ValLp L g.ofLp.2),
      -(h1GradLp L (h10CToH1C L hL v).ofLp.1) + mulVecFieldLp (L := L) (M_A := 0) le_rfl
        (A := fun _ => 0) continuous_const (fun _ _ => by simp)
        (h1ValLp L (h10CToH1C L hL v).ofLp.2)⟫ +
    ⟪h1ValLp L g.ofLp.1, mulScalarFieldLp (L := L) (M_q := 0) le_rfl (q := fun _ => 0)
        continuous_const (fun _ _ => by simp) (h1ValLp L (h10CToH1C L hL v).ofLp.1)⟫ +
    ⟪h1ValLp L g.ofLp.2, mulScalarFieldLp (L := L) (M_q := 0) le_rfl (q := fun _ => 0)
        continuous_const (fun _ _ => by simp) (h1ValLp L (h10CToH1C L hL v).ofLp.2)⟫ = 0
  simp only [hzero_vec, hzero_sc, add_zero, inner_zero_right, inner_neg_left, inner_neg_right,
    neg_neg]
  change ⟪h1GradLp L (embH1 L hL ui (hui.of_le (by norm_num))), h1GradLp L v.ofLp.2.1⟫ +
    ⟪h1GradLp L (embH1 L hL ur (hur.of_le (by norm_num))), h1GradLp L v.ofLp.1.1⟫ = 0
  rw [hreal_orth ui hui hΔi v.ofLp.2.1 v.ofLp.2.2,
    hreal_orth ur hur hΔr v.ofLp.1.1 v.ofLp.1.2, add_zero]

private lemma linMagSchrodForm_bound {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : H1CBox3 L) :
    |linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v| ≤
      (4 * M_A + M_q) * ‖u‖ * ‖v‖ := by
  have hval_le : ∀ (z : H1CBox3 L), ‖h1ValLp L z.ofLp.1‖ ≤ ‖z‖ ∧ ‖h1ValLp L z.ofLp.2‖ ≤ ‖z‖ := by
    intro z
    have h1 : ‖z.ofLp.1‖ ≤ ‖z‖ := by
      have hsq := h1C_norm_sq L z
      nlinarith [sq_nonneg ‖z.ofLp.2‖, norm_nonneg z.ofLp.1, norm_nonneg z]
    have h2 : ‖z.ofLp.2‖ ≤ ‖z‖ := by
      have hsq := h1C_norm_sq L z
      nlinarith [sq_nonneg ‖z.ofLp.1‖, norm_nonneg z.ofLp.2, norm_nonneg z]
    exact ⟨(h1ValLp_norm_le L z.ofLp.1).trans h1, (h1ValLp_norm_le L z.ofLp.2).trans h2⟩
  have hgrad_le : ∀ (z : H1CBox3 L), ‖h1GradLp L z.ofLp.1‖ ≤ ‖z‖ ∧ ‖h1GradLp L z.ofLp.2‖ ≤ ‖z‖ := by
    intro z
    have h1 : ‖z.ofLp.1‖ ≤ ‖z‖ := by
      have hsq := h1C_norm_sq L z
      nlinarith [sq_nonneg ‖z.ofLp.2‖, norm_nonneg z.ofLp.1, norm_nonneg z]
    have h2 : ‖z.ofLp.2‖ ≤ ‖z‖ := by
      have hsq := h1C_norm_sq L z
      nlinarith [sq_nonneg ‖z.ofLp.1‖, norm_nonneg z.ofLp.2, norm_nonneg z]
    exact ⟨(h1GradLp_norm_le L z.ofLp.1).trans h1, (h1GradLp_norm_le L z.ofLp.2).trans h2⟩
  unfold linMagSchrodForm
  have hA1 : ∀ f : Lp ℝ 2 (μBox3 L), ‖mulVecFieldLp hMA hA_cont hA_bd f‖ ≤ M_A * ‖f‖ :=
    mulVecFieldLp_norm_le hMA hA_cont hA_bd
  have hq1 : ∀ f : Lp ℝ 2 (μBox3 L), ‖mulScalarFieldLp hMq hq_cont hq_bd f‖ ≤ M_q * ‖f‖ :=
    mulScalarFieldLp_norm_le hMq hq_cont hq_bd
  have hb1 : |⟪h1GradLp L u.ofLp.2, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫| ≤
      M_A * ‖u‖ * ‖v‖ := by
    calc |⟪h1GradLp L u.ofLp.2, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫|
        ≤ ‖h1GradLp L u.ofLp.2‖ * ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (M_A * ‖v‖) := mul_le_mul (hgrad_le u).2
          ((hA1 _).trans (mul_le_mul_of_nonneg_left (hval_le v).1 hMA))
          (norm_nonneg _) (norm_nonneg _)
      _ = M_A * ‖u‖ * ‖v‖ := by ring
  have hb2 : |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1), h1GradLp L v.ofLp.2⟫| ≤
      M_A * ‖u‖ * ‖v‖ := by
    calc |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1), h1GradLp L v.ofLp.2⟫|
        ≤ ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1)‖ * ‖h1GradLp L v.ofLp.2‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (M_A * ‖u‖) * ‖v‖ := mul_le_mul
          ((hA1 _).trans (mul_le_mul_of_nonneg_left (hval_le u).1 hMA))
          (hgrad_le v).2 (norm_nonneg _) (mul_nonneg hMA (norm_nonneg _))
      _ = M_A * ‖u‖ * ‖v‖ := by ring
  have hb3 : |⟪h1GradLp L u.ofLp.1, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫| ≤
      M_A * ‖u‖ * ‖v‖ := by
    calc |⟪h1GradLp L u.ofLp.1, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫|
        ≤ ‖h1GradLp L u.ofLp.1‖ * ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (M_A * ‖v‖) := mul_le_mul (hgrad_le u).1
          ((hA1 _).trans (mul_le_mul_of_nonneg_left (hval_le v).2 hMA))
          (norm_nonneg _) (norm_nonneg _)
      _ = M_A * ‖u‖ * ‖v‖ := by ring
  have hb4 : |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2), h1GradLp L v.ofLp.1⟫| ≤
      M_A * ‖u‖ * ‖v‖ := by
    calc |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2), h1GradLp L v.ofLp.1⟫|
        ≤ ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2)‖ * ‖h1GradLp L v.ofLp.1‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (M_A * ‖u‖) * ‖v‖ := mul_le_mul
          ((hA1 _).trans (mul_le_mul_of_nonneg_left (hval_le u).2 hMA))
          (hgrad_le v).1 (norm_nonneg _) (mul_nonneg hMA (norm_nonneg _))
      _ = M_A * ‖u‖ * ‖v‖ := by ring
  have hb5 : |⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
      ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫| ≤
      M_q * ‖u‖ * ‖v‖ := by
    have hq_t1 : |⟪h1ValLp L u.ofLp.1,
        mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫| ≤
        M_q * ‖u.ofLp.1‖ * ‖v.ofLp.1‖ := by
      calc |⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫|
          ≤ ‖h1ValLp L u.ofLp.1‖ * ‖mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖u.ofLp.1‖ * (M_q * ‖v.ofLp.1‖) := mul_le_mul (h1ValLp_norm_le L _)
            ((hq1 _).trans (mul_le_mul_of_nonneg_left (h1ValLp_norm_le L _) hMq))
            (norm_nonneg _) (norm_nonneg _)
        _ = M_q * ‖u.ofLp.1‖ * ‖v.ofLp.1‖ := by ring
    have hq_t2 : |⟪h1ValLp L u.ofLp.2,
        mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫| ≤
        M_q * ‖u.ofLp.2‖ * ‖v.ofLp.2‖ := by
      calc |⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫|
          ≤ ‖h1ValLp L u.ofLp.2‖ * ‖mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖u.ofLp.2‖ * (M_q * ‖v.ofLp.2‖) := mul_le_mul (h1ValLp_norm_le L _)
            ((hq1 _).trans (mul_le_mul_of_nonneg_left (h1ValLp_norm_le L _) hMq))
            (norm_nonneg _) (norm_nonneg _)
        _ = M_q * ‖u.ofLp.2‖ * ‖v.ofLp.2‖ := by ring
    have hcs := real_cs2 (norm_nonneg u) (norm_nonneg v)
      (h1C_norm_sq L u).symm.le (h1C_norm_sq L v).symm.le
    calc |⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
            ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫|
        ≤ M_q * ‖u.ofLp.1‖ * ‖v.ofLp.1‖ + M_q * ‖u.ofLp.2‖ * ‖v.ofLp.2‖ :=
          (abs_add_le _ _).trans (add_le_add hq_t1 hq_t2)
      _ = M_q * (‖u.ofLp.1‖ * ‖v.ofLp.1‖ + ‖u.ofLp.2‖ * ‖v.ofLp.2‖) := by ring
      _ ≤ M_q * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs hMq
      _ = M_q * ‖u‖ * ‖v‖ := by ring
  have htri1 := abs_add_le
    (⟪h1GradLp L u.ofLp.2, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫ +
     ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1), h1GradLp L v.ofLp.2⟫ -
     ⟪h1GradLp L u.ofLp.1, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫ -
     ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2), h1GradLp L v.ofLp.1⟫)
    (⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
     ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫)
  have htri2 := abs_sub
    (⟪h1GradLp L u.ofLp.2, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫ +
     ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1), h1GradLp L v.ofLp.2⟫ -
     ⟪h1GradLp L u.ofLp.1, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫)
    (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2), h1GradLp L v.ofLp.1⟫)
  have htri3 := abs_sub
    (⟪h1GradLp L u.ofLp.2, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫ +
     ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1), h1GradLp L v.ofLp.2⟫)
    (⟪h1GradLp L u.ofLp.1, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫)
  have htri4 := abs_add_le
    (⟪h1GradLp L u.ofLp.2, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫)
    (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1), h1GradLp L v.ofLp.2⟫)
  have hgrp :
      ⟪h1GradLp L u.ofLp.2, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫ +
      ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1), h1GradLp L v.ofLp.2⟫ -
      ⟪h1GradLp L u.ofLp.1, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫ -
      ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2), h1GradLp L v.ofLp.1⟫ +
      ⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
      ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫ =
      (⟪h1GradLp L u.ofLp.2, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫ +
       ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1), h1GradLp L v.ofLp.2⟫ -
       ⟪h1GradLp L u.ofLp.1, mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫ -
       ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2), h1GradLp L v.ofLp.1⟫) +
      (⟪h1ValLp L u.ofLp.1, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)⟫ +
       ⟪h1ValLp L u.ofLp.2, mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)⟫) := by ring
  rw [hgrp]; linarith

private lemma magSchrodForm_quad_bound {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A) (u v : H1CBox3 L) :
    |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1),
        mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫ +
     ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2),
        mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫| ≤
      M_A ^ 2 * ‖u‖ * ‖v‖ := by
  have hA1 : ∀ f : Lp ℝ 2 (μBox3 L), ‖mulVecFieldLp hMA hA_cont hA_bd f‖ ≤ M_A * ‖f‖ :=
    mulVecFieldLp_norm_le hMA hA_cont hA_bd
  have h1 : |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1),
      mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫| ≤
      M_A ^ 2 * ‖u.ofLp.1‖ * ‖v.ofLp.1‖ := by
    calc |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1),
            mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫|
        ≤ ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1)‖ *
          ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)‖ := abs_real_inner_le_norm _ _
      _ ≤ (M_A * ‖u.ofLp.1‖) * (M_A * ‖v.ofLp.1‖) := mul_le_mul
          ((hA1 _).trans (mul_le_mul_of_nonneg_left (h1ValLp_norm_le L _) hMA))
          ((hA1 _).trans (mul_le_mul_of_nonneg_left (h1ValLp_norm_le L _) hMA))
          (norm_nonneg _) (mul_nonneg hMA (norm_nonneg _))
      _ = M_A ^ 2 * ‖u.ofLp.1‖ * ‖v.ofLp.1‖ := by ring
  have h2 : |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2),
      mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫| ≤
      M_A ^ 2 * ‖u.ofLp.2‖ * ‖v.ofLp.2‖ := by
    calc |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2),
            mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫|
        ≤ ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2)‖ *
          ‖mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)‖ := abs_real_inner_le_norm _ _
      _ ≤ (M_A * ‖u.ofLp.2‖) * (M_A * ‖v.ofLp.2‖) := mul_le_mul
          ((hA1 _).trans (mul_le_mul_of_nonneg_left (h1ValLp_norm_le L _) hMA))
          ((hA1 _).trans (mul_le_mul_of_nonneg_left (h1ValLp_norm_le L _) hMA))
          (norm_nonneg _) (mul_nonneg hMA (norm_nonneg _))
      _ = M_A ^ 2 * ‖u.ofLp.2‖ * ‖v.ofLp.2‖ := by ring
  have hcs := real_cs2 (norm_nonneg u) (norm_nonneg v)
    (h1C_norm_sq L u).symm.le (h1C_norm_sq L v).symm.le
  calc |⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1),
          mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫ +
        ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2),
          mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫|
      ≤ M_A ^ 2 * ‖u.ofLp.1‖ * ‖v.ofLp.1‖ + M_A ^ 2 * ‖u.ofLp.2‖ * ‖v.ofLp.2‖ :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = M_A ^ 2 * (‖u.ofLp.1‖ * ‖v.ofLp.1‖ + ‖u.ofLp.2‖ * ‖v.ofLp.2‖) := by ring
    _ ≤ M_A ^ 2 * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hcs (sq_nonneg M_A)
    _ = M_A ^ 2 * ‖u‖ * ‖v‖ := by ring

private lemma magSchrodForm_eps_expand {L M_A M_q ε : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hAε_cont : Continuous (fun x => ε • A x))
    (hAε_bd : ∀ x ∈ closedBox3 L, ‖ε • A x‖ ≤ |ε| * M_A)
    (hqε_cont : Continuous (fun x => ε * q x))
    (hqε_bd : ∀ x ∈ closedBox3 L, |ε * q x| ≤ |ε| * M_q)
    (u v : H1CBox3 L) :
    magSchrodForm (mul_nonneg (abs_nonneg ε) hMA) (mul_nonneg (abs_nonneg ε) hMq)
        hAε_cont hAε_bd hqε_cont hqε_bd u v -
      magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
        (q := fun _ => 0) continuous_const (fun _ _ => by simp) u v =
    ε * linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v +
      ε ^ 2 * (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1),
                mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)⟫ +
               ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2),
                mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)⟫) := by
  have hMAε : 0 ≤ |ε| * M_A := mul_nonneg (abs_nonneg ε) hMA
  have hMqε : 0 ≤ |ε| * M_q := mul_nonneg (abs_nonneg ε) hMq
  have hmulVec_smul : ∀ f : Lp ℝ 2 (μBox3 L),
      mulVecFieldLp hMAε hAε_cont hAε_bd f = ε • mulVecFieldLp hMA hA_cont hA_bd f := fun f => by
    apply Lp.ext
    filter_upwards [mulVecFieldLp_coeFn hMAε hAε_cont hAε_bd f,
      Lp.coeFn_smul ε (mulVecFieldLp hMA hA_cont hA_bd f),
      mulVecFieldLp_coeFn hMA hA_cont hA_bd f] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rw [smul_comm]
  have hmulSc_smul : ∀ f : Lp ℝ 2 (μBox3 L),
      mulScalarFieldLp hMqε hqε_cont hqε_bd f =
        ε • mulScalarFieldLp hMq hq_cont hq_bd f := fun f => by
    apply Lp.ext
    filter_upwards [mulScalarFieldLp_coeFn hMqε hqε_cont hqε_bd f,
      Lp.coeFn_smul ε (mulScalarFieldLp hMq hq_cont hq_bd f),
      mulScalarFieldLp_coeFn hMq hq_cont hq_bd f] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; ring
  have hzero_vec : ∀ f : Lp ℝ 2 (μBox3 L),
      mulVecFieldLp le_rfl (A := fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3)))
        continuous_const (fun _ _ => by simp) f = 0 := fun f => by
    apply Lp.ext
    filter_upwards [mulVecFieldLp_coeFn le_rfl (A := fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3)))
        continuous_const (fun _ _ => by simp) f,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)] with x h1 h2
    rw [h1, h2]; simp
  have hzero_sc : ∀ f : Lp ℝ 2 (μBox3 L),
      mulScalarFieldLp le_rfl (q := fun _ : R3 => (0 : ℝ))
        continuous_const (fun _ _ => by simp) f = 0 := fun f => by
    apply Lp.ext
    filter_upwards [mulScalarFieldLp_coeFn le_rfl (q := fun _ : R3 => (0 : ℝ))
        continuous_const (fun _ _ => by simp) f,
      Lp.coeFn_zero ℝ 2 (μBox3 L)] with x h1 h2
    rw [h1, h2]; simp
  unfold magSchrodForm magCovReLp magCovImLp linMagSchrodForm
  simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, h1CFst_apply, h1CSnd_apply,
    hmulVec_smul, hmulSc_smul, hzero_vec, hzero_sc, add_zero, inner_zero_right,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_neg_left, inner_neg_right, RCLike.conj_to_real]
  ring

private lemma weakHarmLiftC_norm_le {L : ℝ} (hL : 0 < L) (z : H1CBox3 L) :
    ‖weakHarmLiftC hL z‖ ≤ (1 + 2 * (1 + L ^ 2 / 12)) * ‖z‖ := by
  have hcoerc0 : (0 : ℝ) ^ 2 - 0 < 6 / L ^ 2 := by norm_num; positivity
  have hzero_vec : ∀ f : Lp ℝ 2 (μBox3 L),
      mulVecFieldLp le_rfl (A := fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3)))
        continuous_const (fun _ _ => by simp) f = 0 := fun f => by
    apply Lp.ext
    filter_upwards [mulVecFieldLp_coeFn le_rfl (A := fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3)))
        continuous_const (fun _ _ => by simp) f,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)] with x h1 h2
    rw [h1, h2]; simp
  have hzero_sc : ∀ f : Lp ℝ 2 (μBox3 L),
      mulScalarFieldLp le_rfl (q := fun _ : R3 => (0 : ℝ))
        continuous_const (fun _ _ => by simp) f = 0 := fun f => by
    apply Lp.ext
    filter_upwards [mulScalarFieldLp_coeFn le_rfl (q := fun _ : R3 => (0 : ℝ))
        continuous_const (fun _ _ => by simp) f,
      Lp.coeFn_zero ℝ 2 (μBox3 L)] with x h1 h2
    rw [h1, h2]; simp
  set u0 := weakHarmLiftC hL z
  have hu0_spec := (exists_unique_weakMagSchrodLift hL le_rfl le_rfl (A := fun _ => 0)
    continuous_const (fun _ _ => by simp) (q := fun _ => 0) continuous_const
    (fun _ _ => by simp) (fun _ _ => le_rfl) hcoerc0 z).choose_spec.1
  let w0 : H10CBox3 L hL := WithLp.toLp 2 (⟨u0.ofLp.1 - z.ofLp.1, hu0_spec.1.1⟩,
    ⟨u0.ofLp.2 - z.ofLp.2, hu0_spec.1.2⟩)
  have hw0_eq : u0 = z + h10CToH1C L hL w0 := by
    apply WithLp.ofLp_injective
    exact Prod.ext (by change u0.ofLp.1 = z.ofLp.1 + (u0.ofLp.1 - z.ofLp.1); abel)
      (by change u0.ofLp.2 = z.ofLp.2 + (u0.ofLp.2 - z.ofLp.2); abel)
  have hco := magSchrodForm_coercive hL le_rfl le_rfl (A := fun _ => 0) continuous_const
    (fun _ _ => by simp) (q := fun _ => 0) continuous_const (fun _ _ => by simp)
    (fun _ _ => le_rfl) hcoerc0 w0
  have hcoeff : (1 / 2 - max ((0 : ℝ) ^ 2 - 0) 0 * (L ^ 2 / 12)) / (1 + L ^ 2 / 12) =
      1 / (2 * (1 + L ^ 2 / 12)) := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, max_self,
      zero_mul, sub_zero]
    field_simp
  rw [hcoeff] at hco
  have h0 : magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
      (q := fun _ => 0) continuous_const (fun _ _ => by simp) u0 (h10CToH1C L hL w0) = 0 :=
    hu0_spec.2 w0
  rw [hw0_eq] at h0
  have hlin := congrArg (fun F => F (h10CToH1C L hL w0))
    ((magSchrodBilinCLM le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
      (q := fun _ => 0) continuous_const (fun _ _ => by simp)).map_add z (h10CToH1C L hL w0))
  have hbw : magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
      (q := fun _ => 0) continuous_const (fun _ _ => by simp) (h10CToH1C L hL w0)
      (h10CToH1C L hL w0) =
    -magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
      (q := fun _ => 0) continuous_const (fun _ _ => by simp) z (h10CToH1C L hL w0) := by
    change magSchrodForm _ _ _ _ _ _ (z + h10CToH1C L hL w0) (h10CToH1C L hL w0) =
      magSchrodForm _ _ _ _ _ _ z (h10CToH1C L hL w0) +
      magSchrodForm _ _ _ _ _ _ (h10CToH1C L hL w0) (h10CToH1C L hL w0) at hlin
    linarith
  have hbz_le : |magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const
      (fun _ _ => by simp) (q := fun _ => 0) continuous_const (fun _ _ => by simp)
      z (h10CToH1C L hL w0)| ≤ ‖z‖ * ‖w0‖ := by
    unfold magSchrodForm magCovReLp magCovImLp
    simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, h1CFst_apply, h1CSnd_apply,
      hzero_vec, hzero_sc, add_zero, inner_zero_right, inner_neg_left, inner_neg_right, neg_neg]
    change |⟪h1GradLp L z.ofLp.2, h1GradLp L w0.ofLp.2.1⟫ +
      ⟪h1GradLp L z.ofLp.1, h1GradLp L w0.ofLp.1.1⟫| ≤ ‖z‖ * ‖w0‖
    have h1 : |⟪h1GradLp L z.ofLp.2, h1GradLp L w0.ofLp.2.1⟫| ≤ ‖z.ofLp.2‖ * ‖w0.ofLp.2.1‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (h1GradLp_norm_le L _)
        (h1GradLp_norm_le L _) (norm_nonneg _) (norm_nonneg _))
    have h2 : |⟪h1GradLp L z.ofLp.1, h1GradLp L w0.ofLp.1.1⟫| ≤ ‖z.ofLp.1‖ * ‖w0.ofLp.1.1‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (h1GradLp_norm_le L _)
        (h1GradLp_norm_le L _) (norm_nonneg _) (norm_nonneg _))
    have hcs : ‖z.ofLp.2‖ * ‖w0.ofLp.2.1‖ + ‖z.ofLp.1‖ * ‖w0.ofLp.1.1‖ ≤ ‖z‖ * ‖w0‖ :=
      real_cs2 (norm_nonneg z) (norm_nonneg w0)
        (by rw [add_comm]; exact (h1C_norm_sq L z).symm.le)
        (by rw [add_comm]; exact (h10C_norm_sq L hL w0).symm.le)
    exact (abs_add_le _ _).trans (by linarith)
  have hden_pos : 0 < 1 + L ^ 2 / 12 := by positivity
  have hw0_norm : ‖w0‖ ≤ 2 * (1 + L ^ 2 / 12) * ‖z‖ := by
    have hle : 1 / (2 * (1 + L ^ 2 / 12)) * ‖w0‖ ^ 2 ≤ ‖z‖ * ‖w0‖ := by
      linarith [hco, hbw, (abs_le.mp hbz_le).1]
    by_cases hw : ‖w0‖ = 0
    · rw [hw]; positivity
    · have hw_pos : 0 < ‖w0‖ := lt_of_le_of_ne (norm_nonneg w0) (Ne.symm hw)
      have hdiv : 1 / (2 * (1 + L ^ 2 / 12)) * ‖w0‖ ≤ ‖z‖ :=
        le_of_mul_le_mul_right (by linarith [show (1 / (2 * (1 + L ^ 2 / 12)) * ‖w0‖) * ‖w0‖ =
          1 / (2 * (1 + L ^ 2 / 12)) * ‖w0‖ ^ 2 by ring]) hw_pos
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * (1 + L ^ 2 / 12))
      have hlhs : 2 * (1 + L ^ 2 / 12) * (1 / (2 * (1 + L ^ 2 / 12)) * ‖w0‖) = ‖w0‖ := by
        field_simp [hden_pos.ne']
      linarith
  have htri := norm_add_le z (h10CToH1C L hL w0)
  have hinc : ‖h10CToH1C L hL w0‖ = ‖w0‖ := h10CToH1C_norm L hL w0
  rw [hw0_eq]; linarith

private lemma weakMagSchrod_eps_diff_bound {L M_A M_q ε : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hε_small : (|ε| * M_A) ^ 2 + |ε| * M_q ≤ 3 / L ^ 2)
    (hAε_cont : Continuous (fun x => ε • A x))
    (hAε_bd : ∀ x ∈ closedBox3 L, ‖ε • A x‖ ≤ |ε| * M_A)
    (hqε_cont : Continuous (fun x => ε * q x))
    (hqε_bd : ∀ x ∈ closedBox3 L, |ε * q x| ≤ |ε| * M_q)
    (hqε_min : ∀ x ∈ closedBox3 L, -(|ε| * M_q) ≤ ε * q x)
    (hcoercε : (|ε| * M_A) ^ 2 - (-(|ε| * M_q)) < 6 / L ^ 2) (g : H1CBox3 L) :
    ‖weakMagSchrodLift hL (mul_nonneg (abs_nonneg ε) hMA) (mul_nonneg (abs_nonneg ε) hMq)
        hAε_cont hAε_bd hqε_cont hqε_bd hqε_min hcoercε g - weakHarmLiftC hL g‖ ≤
      (4 * (1 + L ^ 2 / 12) * (4 * M_A + M_q + 2 * M_A / L)) * |ε| * ‖weakHarmLiftC hL g‖ := by
  have hcoerc0 : (0 : ℝ) ^ 2 - 0 < 6 / L ^ 2 := by norm_num; positivity
  let C_lin : ℝ := 4 * (1 + L ^ 2 / 12) * (4 * M_A + M_q + 2 * M_A / L)
  have hMAε : 0 ≤ |ε| * M_A := mul_nonneg (abs_nonneg ε) hMA
  have hMqε : 0 ≤ |ε| * M_q := mul_nonneg (abs_nonneg ε) hMq
  have hlin_bd := linMagSchrodForm_bound hMA hMq hA_cont hA_bd hq_cont hq_bd
  have hquad_bd := magSchrodForm_quad_bound hMA hA_cont hA_bd
  have hexpand := magSchrodForm_eps_expand hMA hMq hA_cont hA_bd hq_cont hq_bd
    hAε_cont hAε_bd hqε_cont hqε_bd
  -- Bound `d := uε - u0 ∈ H10CBox3 L hL` via coercivity of `B_{εA, εq}`:
  set uε := weakMagSchrodLift hL hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd hqε_min hcoercε g
  set u0 := weakHarmLiftC hL g
  have huε_spec := (exists_unique_weakMagSchrodLift hL hMAε hMqε hAε_cont hAε_bd hqε_cont
    hqε_bd hqε_min hcoercε g).choose_spec.1
  have hu0_spec := (exists_unique_weakMagSchrodLift hL le_rfl le_rfl (A := fun _ => 0)
    continuous_const (fun _ _ => by simp) (q := fun _ => 0) continuous_const
    (fun _ _ => by simp) (fun _ _ => le_rfl) hcoerc0 g).choose_spec.1
  have hd1 : uε.ofLp.1 - u0.ofLp.1 ∈ H10Box3 L hL := by
    have heq : uε.ofLp.1 - u0.ofLp.1 = (uε.ofLp.1 - g.ofLp.1) - (u0.ofLp.1 - g.ofLp.1) := by abel
    rw [heq]; exact (H10Box3 L hL).sub_mem huε_spec.1.1 hu0_spec.1.1
  have hd2 : uε.ofLp.2 - u0.ofLp.2 ∈ H10Box3 L hL := by
    have heq : uε.ofLp.2 - u0.ofLp.2 = (uε.ofLp.2 - g.ofLp.2) - (u0.ofLp.2 - g.ofLp.2) := by abel
    rw [heq]; exact (H10Box3 L hL).sub_mem huε_spec.1.2 hu0_spec.1.2
  let d : H10CBox3 L hL :=
    WithLp.toLp 2 (⟨uε.ofLp.1 - u0.ofLp.1, hd1⟩, ⟨uε.ofLp.2 - u0.ofLp.2, hd2⟩)
  have hd_eq : h10CToH1C L hL d = uε - u0 := by
    apply WithLp.ofLp_injective; exact Prod.ext rfl rfl
  have hd_inc_norm : ‖uε - u0‖ = ‖d‖ := by rw [← hd_eq, h10CToH1C_norm]
  have hco_ε := magSchrodForm_coercive hL hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd hqε_min
    hcoercε d
  have hco_lb : (1 / (4 * (1 + L ^ 2 / 12))) * ‖d‖ ^ 2 ≤
      magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd (h10CToH1C L hL d)
        (h10CToH1C L hL d) := by
    have hmax_le : max ((|ε| * M_A) ^ 2 - -(|ε| * M_q)) 0 ≤ 3 / L ^ 2 := by
      have h1 : (|ε| * M_A) ^ 2 - -(|ε| * M_q) ≤ 3 / L ^ 2 := by linarith
      exact max_le h1 (by positivity)
    have hprod_le : max ((|ε| * M_A) ^ 2 - -(|ε| * M_q)) 0 * (L ^ 2 / 12) ≤ 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hmax_le (by positivity : 0 ≤ L ^ 2 / 12)
      refine hmul.trans_eq ?_
      have hL2 : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'
      field_simp [hL2]; ring
    have hfrac : 1 / (4 * (1 + L ^ 2 / 12)) ≤
        (1 / 2 - max ((|ε| * M_A) ^ 2 - -(|ε| * M_q)) 0 * (L ^ 2 / 12)) / (1 + L ^ 2 / 12) := by
      have h1 : (1 / 4 : ℝ) / (1 + L ^ 2 / 12) = 1 / (4 * (1 + L ^ 2 / 12)) := by
        have hden : 1 + L ^ 2 / 12 ≠ 0 := by positivity
        field_simp [hden]
      rw [← h1]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_right hfrac (sq_nonneg ‖d‖)).trans hco_ε
  -- `B_{εA,εq}(d, d) = -(B_{εA,εq}(u0, d) - B_{0,0}(u0, d))`!
  have hBdd_eq : magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd (h10CToH1C L hL d)
        (h10CToH1C L hL d) =
      -(magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd u0 (h10CToH1C L hL d) -
        magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
          (q := fun _ => 0) continuous_const (fun _ _ => by simp) u0 (h10CToH1C L hL d)) := by
    have h1 : magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε (h10CToH1C L hL d) = 0 :=
      huε_spec.2 d
    have h2 : magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
        (q := fun _ => 0) continuous_const (fun _ _ => by simp) u0 (h10CToH1C L hL d) = 0 :=
      hu0_spec.2 d
    have hsub : magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd
        (uε - u0) (h10CToH1C L hL d) =
      magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε (h10CToH1C L hL d) -
      magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd u0 (h10CToH1C L hL d) :=
      congrArg (fun F => F (h10CToH1C L hL d))
        ((magSchrodBilinCLM hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd).map_sub uε u0)
    have hBdd_aux : magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd
          (h10CToH1C L hL d) (h10CToH1C L hL d) =
        magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd (uε - u0) (h10CToH1C L hL d) :=
      congrArg (fun z => magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd z
        (h10CToH1C L hL d)) hd_eq
    linarith [hBdd_aux, hsub, h1, h2]
  have hεMA_le : |ε| * M_A ≤ 2 / L := by
    have hsq : (|ε| * M_A) ^ 2 ≤ (2 / L) ^ 2 := by
      have h1 : (|ε| * M_A) ^ 2 ≤ 3 / L ^ 2 := by linarith [hMqε]
      have h2 : 3 / L ^ 2 ≤ 4 / L ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg L)
      have h3 : 4 / L ^ 2 = (2 / L) ^ 2 := by ring
      linarith
    nlinarith [hMAε, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL.le]
  have hd_bound : ‖uε - u0‖ ≤ C_lin * |ε| * ‖u0‖ := by
    have hexp := hexpand u0 (h10CToH1C L hL d)
    have hlin_u0 := hlin_bd u0 (h10CToH1C L hL d)
    have hquad_u0 := hquad_bd u0 (h10CToH1C L hL d)
    rw [hd_eq, hd_inc_norm] at hlin_u0 hquad_u0
    have hε2_MA2 : ε ^ 2 * M_A ^ 2 ≤ (2 * M_A / L) * |ε| := by
      have heq : ε ^ 2 * M_A ^ 2 = (|ε| * M_A) * (|ε| * M_A) := by
        rw [← sq_abs ε]; ring
      have hmul := mul_le_mul_of_nonneg_right hεMA_le hMAε
      rw [heq]; refine hmul.trans_eq ?_; ring
    have hBdd_ub : magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd (h10CToH1C L hL d)
        (h10CToH1C L hL d) ≤ (4 * M_A + M_q + 2 * M_A / L) * |ε| * ‖u0‖ * ‖d‖ := by
      rw [hBdd_eq, hexp]
      have h1 : |ε * linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u0 (h10CToH1C L hL d)| ≤
          |ε| * ((4 * M_A + M_q) * ‖u0‖ * ‖d‖) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlin_u0 (abs_nonneg ε)
      have h2 : |ε ^ 2 * (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u0.ofLp.1),
            mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h10CToH1C L hL d).ofLp.1)⟫ +
          ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u0.ofLp.2),
            mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h10CToH1C L hL d).ofLp.2)⟫)| ≤
          ε ^ 2 * (M_A ^ 2 * ‖u0‖ * ‖d‖) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
        exact mul_le_mul_of_nonneg_left hquad_u0 (sq_nonneg ε)
      have h3 : ε ^ 2 * (M_A ^ 2 * ‖u0‖ * ‖d‖) ≤ (2 * M_A / L) * |ε| * ‖u0‖ * ‖d‖ := by
        have hmul := mul_le_mul_of_nonneg_right hε2_MA2
          (mul_nonneg (norm_nonneg u0) (norm_nonneg d))
        linarith
      have hneg := neg_le_abs (ε * linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u0
        (h10CToH1C L hL d) + ε ^ 2 * (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u0.ofLp.1),
          mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h10CToH1C L hL d).ofLp.1)⟫ +
        ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u0.ofLp.2),
          mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h10CToH1C L hL d).ofLp.2)⟫))
      have htri := abs_add_le
        (ε * linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u0 (h10CToH1C L hL d))
        (ε ^ 2 * (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u0.ofLp.1),
          mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h10CToH1C L hL d).ofLp.1)⟫ +
        ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u0.ofLp.2),
          mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L (h10CToH1C L hL d).ofLp.2)⟫))
      linarith
    rw [hd_inc_norm]
    have hden_pos : 0 < 1 + L ^ 2 / 12 := by positivity
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]; dsimp only [C_lin]; positivity
    · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      have hdiv : 1 / (4 * (1 + L ^ 2 / 12)) * ‖d‖ ≤
          (4 * M_A + M_q + 2 * M_A / L) * |ε| * ‖u0‖ :=
        le_of_mul_le_mul_right (by
          have h1 : (1 / (4 * (1 + L ^ 2 / 12)) * ‖d‖) * ‖d‖ =
              1 / (4 * (1 + L ^ 2 / 12)) * ‖d‖ ^ 2 := by ring
          linarith [hco_lb, hBdd_ub, h1]) hd_pos
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 4 * (1 + L ^ 2 / 12))
      have hlhs : 4 * (1 + L ^ 2 / 12) * (1 / (4 * (1 + L ^ 2 / 12)) * ‖d‖) = ‖d‖ := by
        field_simp [hden_pos.ne']
      dsimp only [C_lin]; linarith
  exact hd_bound

/-- **Exact Linearized Weak `H¹` Magnetic DtN Derivative Theorem (`HasDerivAt` at `ε = 0`):**
For ANY continuous `(A, q)` on `closedBox3 L` and ANY complex boundary traces `g, h ∈ H1CBox3 L`,
the 1-parameter family of realizable weak `H¹` magnetic DtN pairings `ε ↦ Λ_{ε A, ε q}(g, h)`
satisfies the explicit quadratic remainder bound
`|Λ_{ε A, ε q}(g, h) - Λ_{0, 0}(g, h) - ε · dΛ_{(0,0)}(A, q)(g, h)| ≤ C · ε² · ‖g‖ · ‖h‖`
for all `|ε| ≤ ε₀`, proving `linMagSchrodDtN` is the **EXACT** Fréchet derivative of
`weakMagSchrodDtN` at `(A = 0, q = 0)`! -/
theorem weakMagSchrodDtN_first_order_expansion_at_zero {L M_A M_q ε : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hε_small : (|ε| * M_A) ^ 2 + |ε| * M_q ≤ 3 / L ^ 2) (g h : H1CBox3 L) :
    let hAε_cont : Continuous (fun x => ε • A x) := hA_cont.const_smul ε
    let hAε_bd : ∀ x ∈ closedBox3 L, ‖ε • A x‖ ≤ |ε| * M_A := fun x hx => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hA_bd x hx) (abs_nonneg ε)
    let hqε_cont : Continuous (fun x => ε * q x) := continuous_const.mul hq_cont
    let hqε_bd : ∀ x ∈ closedBox3 L, |ε * q x| ≤ |ε| * M_q := fun x hx => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq_bd x hx) (abs_nonneg ε)
    let hqε_min : ∀ x ∈ closedBox3 L, -(|ε| * M_q) ≤ ε * q x := fun x hx => by
      linarith [(abs_le.mp (hqε_bd x hx)).1]
    have hcoercε : (|ε| * M_A) ^ 2 - (-(|ε| * M_q)) < 6 / L ^ 2 := by
      have hpos : 0 < 3 / L ^ 2 := by positivity
      have h6 : 6 / L ^ 2 = 2 * (3 / L ^ 2) := by ring
      linarith
    have hcoerc0 : (0 : ℝ) ^ 2 - 0 < 6 / L ^ 2 := by norm_num; positivity
    let C_lin : ℝ := 4 * (1 + L ^ 2 / 12) * (4 * M_A + M_q + 2 * M_A / L)
    let C_lift : ℝ := 1 + 2 * (1 + L ^ 2 / 12)
    |weakMagSchrodDtN hL (mul_nonneg (abs_nonneg ε) hMA) (mul_nonneg (abs_nonneg ε) hMq)
        hAε_cont hAε_bd hqε_cont hqε_bd hqε_min hcoercε g h -
      weakMagSchrodDtN hL le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
        (q := fun _ => 0) continuous_const (fun _ _ => by simp) (fun _ _ => le_rfl) hcoerc0 g h -
      ε * linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h| ≤
      ((4 * M_A + M_q) * C_lin + M_A ^ 2 * (1 + 4 * (1 + L ^ 2 / 12) *
        (8 / L + 3 / L ^ 2 + 4 / L ^ 2))) * C_lift ^ 2 * ε ^ 2 * ‖g‖ * ‖h‖ := by
  intro hAε_cont hAε_bd hqε_cont hqε_bd hqε_min hcoercε hcoerc0 C_lin C_lift
  have hMAε : 0 ≤ |ε| * M_A := mul_nonneg (abs_nonneg ε) hMA
  have hMqε : 0 ≤ |ε| * M_q := mul_nonneg (abs_nonneg ε) hMq
  have hlin_bd := linMagSchrodForm_bound hMA hMq hA_cont hA_bd hq_cont hq_bd
  have hquad_bd := magSchrodForm_quad_bound hMA hA_cont hA_bd
  have hexpand := magSchrodForm_eps_expand hMA hMq hA_cont hA_bd hq_cont hq_bd
    hAε_cont hAε_bd hqε_cont hqε_bd
  have hharm_le : ∀ z : H1CBox3 L, ‖weakHarmLiftC hL z‖ ≤ C_lift * ‖z‖ :=
    weakHarmLiftC_norm_le hL
  set uε := weakMagSchrodLift hL hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd hqε_min hcoercε g
  set u0 := weakHarmLiftC hL g
  set v0 := weakHarmLiftC hL h
  have hεMA_le : |ε| * M_A ≤ 2 / L := by
    have hsq : (|ε| * M_A) ^ 2 ≤ (2 / L) ^ 2 := by
      have h1 : (|ε| * M_A) ^ 2 ≤ 3 / L ^ 2 := by linarith [hMqε]
      have h2 : 3 / L ^ 2 ≤ 4 / L ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg L)
      have h3 : 4 / L ^ 2 = (2 / L) ^ 2 := by ring
      linarith
    nlinarith [hMAε, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL.le]
  have hd_bound : ‖uε - u0‖ ≤ C_lin * |ε| * ‖u0‖ :=
    weakMagSchrod_eps_diff_bound hL hMA hMq hA_cont hA_bd hq_cont hq_bd hε_small
      hAε_cont hAε_bd hqε_cont hqε_bd hqε_min hcoercε g
  -- Bound `‖uε‖` uniformly from `‖u0‖`:
  have huε_norm : ‖uε‖ ≤ (1 + 4 * (1 + L ^ 2 / 12) * (8 / L + 3 / L ^ 2 + 4 / L ^ 2)) * ‖u0‖ := by
    have hCε : C_lin * |ε| ≤ 4 * (1 + L ^ 2 / 12) * (8 / L + 3 / L ^ 2 + 4 / L ^ 2) := by
      dsimp only [C_lin]
      have hεMq_le : |ε| * M_q ≤ 3 / L ^ 2 := by linarith [sq_nonneg (|ε| * M_A)]
      have hterm : (4 * M_A + M_q + 2 * M_A / L) * |ε| ≤ 8 / L + 3 / L ^ 2 + 4 / L ^ 2 := by
        have h1 : 4 * M_A * |ε| ≤ 8 / L := by
          have ha : 4 * M_A * |ε| = 4 * (|ε| * M_A) := by ring
          have hb : 4 * (2 / L) = 8 / L := by ring
          linarith
        have h2 : (2 * M_A / L) * |ε| = (2 / L) * (|ε| * M_A) := by ring
        have h3 : (2 / L) * (|ε| * M_A) ≤ (2 / L) * (2 / L) :=
          mul_le_mul_of_nonneg_left hεMA_le (by positivity)
        have h4 : (2 / L) * (2 / L) = 4 / L ^ 2 := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ 4 * (1 + L ^ 2 / 12))
      linarith
    have htri : ‖uε‖ ≤ ‖u0‖ + ‖uε - u0‖ := by
      simpa using norm_add_le u0 (uε - u0)
    have hmul := mul_le_mul_of_nonneg_right hCε (norm_nonneg u0)
    linarith
  -- Combine exact Alessandrini + expansion!
  have haless : weakMagSchrodDtN hL hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd hqε_min hcoercε g h -
      weakMagSchrodDtN hL le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
        (q := fun _ => 0) continuous_const (fun _ _ => by simp) (fun _ _ => le_rfl) hcoerc0 g h =
      magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε v0 -
      magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
        (q := fun _ => 0) continuous_const (fun _ _ => by simp) uε v0 := by
    have hs1 := (exists_unique_weakMagSchrodLift hL hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd
      hqε_min hcoercε g).choose_spec.1
    have hs2 := (exists_unique_weakMagSchrodLift hL le_rfl le_rfl (A := fun _ => 0)
      continuous_const (fun _ _ => by simp) (q := fun _ => 0) continuous_const
      (fun _ _ => by simp) (fun _ _ => le_rfl) hcoerc0 h).choose_spec.1
    let v1 : H10CBox3 L hL := WithLp.toLp 2
      (⟨uε.ofLp.1 - g.ofLp.1, hs1.1.1⟩, ⟨uε.ofLp.2 - g.ofLp.2, hs1.1.2⟩)
    let v2 : H10CBox3 L hL := WithLp.toLp 2
      (⟨v0.ofLp.1 - h.ofLp.1, hs2.1.1⟩, ⟨v0.ofLp.2 - h.ofLp.2, hs2.1.2⟩)
    have hu1_eq : uε = g + h10CToH1C L hL v1 := by
      apply WithLp.ofLp_injective
      exact Prod.ext (add_sub_cancel g.ofLp.1 uε.ofLp.1).symm
        (add_sub_cancel g.ofLp.2 uε.ofLp.2).symm
    have hv0_eq : v0 = h + h10CToH1C L hL v2 := by
      apply WithLp.ofLp_injective
      exact Prod.ext (add_sub_cancel h.ofLp.1 v0.ofLp.1).symm
        (add_sub_cancel h.ofLp.2 v0.ofLp.2).symm
    have hB1 : weakMagSchrodDtN hL hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd hqε_min hcoercε g h =
        magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε v0 := by
      change magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε h =
        magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε v0
      have hlin := (magSchrodBilinCLM hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε).map_add h
        (h10CToH1C L hL v2)
      change magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε (h + h10CToH1C L hL v2) =
        magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε h +
        magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε (h10CToH1C L hL v2) at hlin
      have h0 : magSchrodForm hMAε hMqε hAε_cont hAε_bd hqε_cont hqε_bd uε (h10CToH1C L hL v2) =
          0 := hs1.2 v2
      rw [hv0_eq, hlin, h0, add_zero]
    have hB2 : weakMagSchrodDtN hL le_rfl le_rfl (A := fun _ => 0) continuous_const
          (fun _ _ => by simp) (q := fun _ => 0) continuous_const (fun _ _ => by simp)
          (fun _ _ => le_rfl) hcoerc0 g h =
        magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
          (q := fun _ => 0) continuous_const (fun _ _ => by simp) uε v0 := by
      rw [weakMagSchrodDtN_eq_energy, magSchrodForm_symm, ← weakMagSchrodDtN_eq_energy]
      change magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
          (q := fun _ => 0) continuous_const (fun _ _ => by simp) v0 g =
        magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
          (q := fun _ => 0) continuous_const (fun _ _ => by simp) uε v0
      have hlin := (magSchrodBilinCLM le_rfl le_rfl (A := fun _ => 0) continuous_const
        (fun _ _ => by simp) (q := fun _ => 0) continuous_const (fun _ _ => by simp) v0).map_add g
        (h10CToH1C L hL v1)
      change magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
          (q := fun _ => 0) continuous_const (fun _ _ => by simp) v0 (g + h10CToH1C L hL v1) =
        magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
          (q := fun _ => 0) continuous_const (fun _ _ => by simp) v0 g +
        magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
          (q := fun _ => 0) continuous_const (fun _ _ => by simp) v0 (h10CToH1C L hL v1) at hlin
      have h0 : magSchrodForm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
          (q := fun _ => 0) continuous_const (fun _ _ => by simp) v0 (h10CToH1C L hL v1) = 0 :=
        hs2.2 v1
      rw [magSchrodForm_symm le_rfl le_rfl (A := fun _ => 0) continuous_const (fun _ _ => by simp)
        (q := fun _ => 0) continuous_const (fun _ _ => by simp) uε v0, hu1_eq, hlin, h0, add_zero]
    rw [hB1, hB2]
  rw [haless, hexpand uε v0]
  have hlin_sub : linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd uε v0 -
      linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u0 v0 =
      linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (uε - u0) v0 := by
    unfold linMagSchrodForm
    simp only [map_sub, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring
  have hrew : ε * linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd uε v0 +
        ε ^ 2 * (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L uε.ofLp.1),
                  mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v0.ofLp.1)⟫ +
                 ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L uε.ofLp.2),
                  mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v0.ofLp.2)⟫) -
        ε * linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h =
      ε * linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (uε - u0) v0 +
        ε ^ 2 * (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L uε.ofLp.1),
                  mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v0.ofLp.1)⟫ +
                 ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L uε.ofLp.2),
                  mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v0.ofLp.2)⟫) := by
    have hdt : linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h =
        linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u0 v0 := rfl
    rw [hdt]
    linear_combination ε * hlin_sub
  rw [hrew]
  have hp1 : |ε * linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (uε - u0) v0| ≤
      (4 * M_A + M_q) * C_lin * ε ^ 2 * ‖u0‖ * ‖v0‖ := by
    rw [abs_mul]
    calc |ε| * |linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (uε - u0) v0|
        ≤ |ε| * ((4 * M_A + M_q) * ‖uε - u0‖ * ‖v0‖) :=
          mul_le_mul_of_nonneg_left (hlin_bd (uε - u0) v0) (abs_nonneg ε)
      _ ≤ |ε| * ((4 * M_A + M_q) * (C_lin * |ε| * ‖u0‖) * ‖v0‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v0)
          exact mul_le_mul_of_nonneg_left hd_bound (by linarith)
      _ = (4 * M_A + M_q) * C_lin * (|ε| * |ε|) * ‖u0‖ * ‖v0‖ := by ring
      _ = (4 * M_A + M_q) * C_lin * ε ^ 2 * ‖u0‖ * ‖v0‖ := by rw [← sq, sq_abs]
  have hp2 : |ε ^ 2 * (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L uε.ofLp.1),
        mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v0.ofLp.1)⟫ +
      ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L uε.ofLp.2),
        mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v0.ofLp.2)⟫)| ≤
      M_A ^ 2 * (1 + 4 * (1 + L ^ 2 / 12) * (8 / L + 3 / L ^ 2 + 4 / L ^ 2)) *
        ε ^ 2 * ‖u0‖ * ‖v0‖ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
    calc ε ^ 2 * _
        ≤ ε ^ 2 * (M_A ^ 2 * ‖uε‖ * ‖v0‖) :=
          mul_le_mul_of_nonneg_left (hquad_bd uε v0) (sq_nonneg ε)
      _ ≤ ε ^ 2 * (M_A ^ 2 * ((1 + 4 * (1 + L ^ 2 / 12) *
            (8 / L + 3 / L ^ 2 + 4 / L ^ 2)) * ‖u0‖) * ‖v0‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v0)
          exact mul_le_mul_of_nonneg_left huε_norm (sq_nonneg M_A)
      _ = _ := by ring
  have huv : ‖u0‖ * ‖v0‖ ≤ C_lift ^ 2 * ‖g‖ * ‖h‖ := by
    have hmul := mul_le_mul (hharm_le g) (hharm_le h) (norm_nonneg v0)
      (mul_nonneg (by dsimp only [C_lift]; positivity) (norm_nonneg g))
    linarith
  have hcoeff_nn : 0 ≤ ((4 * M_A + M_q) * C_lin + M_A ^ 2 * (1 + 4 * (1 + L ^ 2 / 12) *
      (8 / L + 3 / L ^ 2 + 4 / L ^ 2))) * ε ^ 2 := by
    dsimp only [C_lin]; positivity
  have htri := abs_add_le
    (ε * linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd (uε - u0) v0)
    (ε ^ 2 * (⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L uε.ofLp.1),
              mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v0.ofLp.1)⟫ +
             ⟪mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L uε.ofLp.2),
              mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v0.ofLp.2)⟫))
  have hcomb : ((4 * M_A + M_q) * C_lin + M_A ^ 2 * (1 + 4 * (1 + L ^ 2 / 12) *
      (8 / L + 3 / L ^ 2 + 4 / L ^ 2))) * ε ^ 2 * (‖u0‖ * ‖v0‖) ≤
      ((4 * M_A + M_q) * C_lin + M_A ^ 2 * (1 + 4 * (1 + L ^ 2 / 12) *
      (8 / L + 3 / L ^ 2 + 4 / L ^ 2))) * ε ^ 2 * (C_lift ^ 2 * ‖g‖ * ‖h‖) :=
    mul_le_mul_of_nonneg_left huv hcoeff_nn
  linarith

end LinearizedMagSchrodDtN

section HarmonicCGOCurlAndElectricRecovery

/-- Helper: real and imaginary parts of `cgoPlaneWave ζ` are `C²` and harmonic whenever
`‖ζ.re‖ = ‖ζ.im‖` and `⟪ζ.re, ζ.im⟫ = 0`. -/
lemma cgoPlaneWave_re_im_harmonic (ζ : ComplexVec3)
    (hnorm : ‖ζ.re‖ = ‖ζ.im‖) (horth : ⟪ζ.re, ζ.im⟫ = 0) :
    ContDiff ℝ 2 (fun x => (cgoPlaneWave ζ x).re) ∧
    ContDiff ℝ 2 (fun x => (cgoPlaneWave ζ x).im) ∧
    (∀ x : R3,
      ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => (cgoPlaneWave ζ y).re)) x = 0) ∧
    (∀ x : R3,
      ∑ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => (cgoPlaneWave ζ y).im)) x = 0) := by
  have hcdC : ContDiff ℝ 2 (cgoPlaneWave ζ) := (contDiff_cgoPlaneWave ζ).of_le (by simp)
  have hcdr : ContDiff ℝ 2 (fun x => (cgoPlaneWave ζ x).re) := Complex.reCLM.contDiff.comp hcdC
  have hcdi : ContDiff ℝ 2 (fun x => (cgoPlaneWave ζ x).im) := Complex.imCLM.contDiff.comp hcdC
  have hd_re : ∀ (f : R3 → ℂ), ContDiff ℝ 1 f → ∀ j x,
      dirDerivR b3 j (fun y => (f y).re) x = (dirDeriv b3 j f x).re := fun f hf j x => by
    unfold dirDerivR dirDeriv
    have hfd := Complex.reCLM.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
    change (fderiv ℝ (Complex.reCLM ∘ f) x) (b3 j) = _
    rw [hfd.fderiv]; rfl
  have hd_im : ∀ (f : R3 → ℂ), ContDiff ℝ 1 f → ∀ j x,
      dirDerivR b3 j (fun y => (f y).im) x = (dirDeriv b3 j f x).im := fun f hf j x => by
    unfold dirDerivR dirDeriv
    have hfd := Complex.imCLM.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
    change (fderiv ℝ (Complex.imCLM ∘ f) x) (b3 j) = _
    rw [hfd.fderiv]; rfl
  have hddC : ∀ j x, dirDeriv b3 j (dirDeriv b3 j (cgoPlaneWave ζ)) x =
      -(evalR ζ (b3 j)) ^ 2 * cgoPlaneWave ζ x := fun j x => by
    have hfun : dirDeriv b3 j (cgoPlaneWave ζ) =
        fun y => (Complex.I * evalR ζ (b3 j)) * cgoPlaneWave ζ y :=
      funext fun y => dirDeriv_cgoPlaneWave ζ b3 j y
    rw [hfun]
    unfold dirDeriv
    have hfd := ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt.const_mul
      (Complex.I * evalR ζ (b3 j))
    change (fderiv ℝ (fun y => (Complex.I * evalR ζ (b3 j)) * cgoPlaneWave ζ y) x) (b3 j) = _
    rw [hfd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    change (Complex.I * evalR ζ (b3 j)) * dirDeriv b3 j (cgoPlaneWave ζ) x = _
    rw [dirDeriv_cgoPlaneWave ζ b3 j x]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (evalR ζ (b3 j)) ^ 2 * cgoPlaneWave ζ x * hI2
  have hsum_zero : ∑ j : Fin 3, (evalR ζ (b3 j)) ^ 2 = 0 := by
    have hcoord : ∀ j : Fin 3, evalR ζ (b3 j) = (ζ.re j : ℂ) + Complex.I * (ζ.im j : ℂ) := by
      intro j; unfold evalR
      simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    simp_rw [hcoord]
    have hre_sq : ∑ j : Fin 3, (ζ.re j) ^ 2 = ‖ζ.re‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have him_sq : ∑ j : Fin 3, (ζ.im j) ^ 2 = ‖ζ.im‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hdot : ∑ j : Fin 3, ζ.re j * ζ.im j = ⟪ζ.re, ζ.im⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.zero_re]
      have hterm : ∀ j : Fin 3, ((ζ.re j : ℂ) + Complex.I * (ζ.im j : ℂ)) ^ 2 =
          ((ζ.re j ^ 2 - ζ.im j ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * ζ.re j * ζ.im j : ℝ) : ℂ) := by
        intro j; push_cast; linear_combination (ζ.im j : ℂ) ^ 2 * Complex.I_mul_I
      simp only [hterm, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
      rw [Finset.sum_sub_distrib, hre_sq, him_sq, hnorm, sub_self]
    · simp only [Complex.im_sum, Complex.zero_im]
      have hterm : ∀ j : Fin 3, ((ζ.re j : ℂ) + Complex.I * (ζ.im j : ℂ)) ^ 2 =
          ((ζ.re j ^ 2 - ζ.im j ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * ζ.re j * ζ.im j : ℝ) : ℂ) := by
        intro j; push_cast; linear_combination (ζ.im j : ℂ) ^ 2 * Complex.I_mul_I
      simp only [hterm, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_add, one_mul, zero_mul]
      have h2 : ∑ j : Fin 3, 2 * ζ.re j * ζ.im j = 2 * ∑ j : Fin 3, ζ.re j * ζ.im j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h2, hdot, horth, mul_zero]
  have hΔC : ∀ x : R3, ∑ j : Fin 3, dirDeriv b3 j (dirDeriv b3 j (cgoPlaneWave ζ)) x = 0 := by
    intro x
    simp_rw [hddC, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_zero, zero_mul, neg_zero]
  refine ⟨hcdr, hcdi, fun x => ?_, fun x => ?_⟩
  · have hstep : ∀ j : Fin 3,
        dirDerivR b3 j (dirDerivR b3 j (fun y => (cgoPlaneWave ζ y).re)) x =
        (dirDeriv b3 j (dirDeriv b3 j (cgoPlaneWave ζ)) x).re := fun j => by
      have h1 : dirDerivR b3 j (fun y => (cgoPlaneWave ζ y).re) =
          fun y => (dirDeriv b3 j (cgoPlaneWave ζ) y).re :=
        funext fun y => hd_re _ (hcdC.of_le (by norm_num)) j y
      rw [h1]
      have hcd1 : ContDiff ℝ 1 (dirDeriv b3 j (cgoPlaneWave ζ)) :=
        (hcdC.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiff_const
      exact hd_re _ hcd1 j x
    simp_rw [hstep, ← Complex.re_sum, hΔC x, Complex.zero_re]
  · have hstep : ∀ j : Fin 3,
        dirDerivR b3 j (dirDerivR b3 j (fun y => (cgoPlaneWave ζ y).im)) x =
        (dirDeriv b3 j (dirDeriv b3 j (cgoPlaneWave ζ)) x).im := fun j => by
      have h1 : dirDerivR b3 j (fun y => (cgoPlaneWave ζ y).im) =
          fun y => (dirDeriv b3 j (cgoPlaneWave ζ) y).im :=
        funext fun y => hd_im _ (hcdC.of_le (by norm_num)) j y
      rw [h1]
      have hcd1 : ContDiff ℝ 1 (dirDeriv b3 j (cgoPlaneWave ζ)) :=
        (hcdC.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiff_const
      exact hd_im _ hcd1 j x
    simp_rw [hstep, ← Complex.im_sum, hΔC x, Complex.zero_im]

/-- Embedding of `cgoPlaneWave ζ` into `H1CBox3 L`. -/
noncomputable def embCgoH1C (L : ℝ) (hL : 0 < L) (ζ : ComplexVec3) : H1CBox3 L :=
  embH1Mag L hL (fun x => (cgoPlaneWave ζ x).re) (fun x => (cgoPlaneWave ζ x).im)
    ((Complex.reCLM.contDiff.comp (contDiff_cgoPlaneWave ζ)).of_le (by simp))
    ((Complex.imCLM.contDiff.comp (contDiff_cgoPlaneWave ζ)).of_le (by simp))

private lemma h1ValLp_embCgoH1C_re (L : ℝ) (hL : 0 < L) (ζ : ComplexVec3) :
    ∀ᵐ x ∂(μBox3 L), h1ValLp L (embCgoH1C L hL ζ).ofLp.1 x = (cgoPlaneWave ζ x).re :=
  h1ValLp_embH1_coeFn L hL (fun x => (cgoPlaneWave ζ x).re)
    ((Complex.reCLM.contDiff.comp (contDiff_cgoPlaneWave ζ)).of_le (by simp))

private lemma h1ValLp_embCgoH1C_im (L : ℝ) (hL : 0 < L) (ζ : ComplexVec3) :
    ∀ᵐ x ∂(μBox3 L), h1ValLp L (embCgoH1C L hL ζ).ofLp.2 x = (cgoPlaneWave ζ x).im :=
  h1ValLp_embH1_coeFn L hL (fun x => (cgoPlaneWave ζ x).im)
    ((Complex.imCLM.contDiff.comp (contDiff_cgoPlaneWave ζ)).of_le (by simp))

private lemma h1GradLp_embCgoH1C_re (L : ℝ) (hL : 0 < L) (ζ : ComplexVec3) :
    ∀ᵐ x ∂(μBox3 L), h1GradLp L (embCgoH1C L hL ζ).ofLp.1 x =
      WithLp.toLp 2 (fun j : Fin 3 => gradVec (fun y => (cgoPlaneWave ζ y).re) x j) :=
  h1GradLp_embH1_coeFn L hL (fun x => (cgoPlaneWave ζ x).re)
    ((Complex.reCLM.contDiff.comp (contDiff_cgoPlaneWave ζ)).of_le (by simp))

private lemma h1GradLp_embCgoH1C_im (L : ℝ) (hL : 0 < L) (ζ : ComplexVec3) :
    ∀ᵐ x ∂(μBox3 L), h1GradLp L (embCgoH1C L hL ζ).ofLp.2 x =
      WithLp.toLp 2 (fun j : Fin 3 => gradVec (fun y => (cgoPlaneWave ζ y).im) x j) :=
  h1GradLp_embH1_coeFn L hL (fun x => (cgoPlaneWave ζ x).im)
    ((Complex.imCLM.contDiff.comp (contDiff_cgoPlaneWave ζ)).of_le (by simp))

/-- Explicit `H¹(Q_L; ℂ)` norm bound on `embCgoH1C L hL ζ`:
`‖embCgoH1C L hL ζ‖ ≤ Real.sqrt (L ^ 3 * (1 + ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2)) *
  Real.exp (Real.sqrt 3 * (L / 2) * ‖ζ.im‖)`. -/
lemma norm_embCgoH1C_le {L : ℝ} (hL : 0 < L) (ζ : ComplexVec3) :
    ‖embCgoH1C L hL ζ‖ ≤
      Real.sqrt (L ^ 3 * (1 + ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2)) *
        Real.exp (Real.sqrt 3 * (L / 2) * ‖ζ.im‖) := by
  have hX : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have hvol : (volume (boxSetND b3 L)).toReal = L ^ 3 := by
    have hv := volume_boxSetND b3 hL
    rw [hv, ENNReal.toReal_ofReal (by positivity)]
  set ur : R3 → ℝ := fun x => (cgoPlaneWave ζ x).re
  set ui : R3 → ℝ := fun x => (cgoPlaneWave ζ x).im
  have hur : ContDiff ℝ 1 ur :=
    (Complex.reCLM.contDiff.comp (contDiff_cgoPlaneWave ζ)).of_le (by simp)
  have hui : ContDiff ℝ 1 ui :=
    (Complex.imCLM.contDiff.comp (contDiff_cgoPlaneWave ζ)).of_le (by simp)
  have hpt : ∀ x ∈ boxSetND b3 L,
      ur x ^ 2 + ui x ^ 2 + ∑ j : Fin 3, (gradVec ur x j ^ 2 + gradVec ui x j ^ 2) ≤
        (1 + ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2) * Real.exp (Real.sqrt 3 * L * ‖ζ.im‖) := by
    intro x hx
    have hnorm_u : ‖cgoPlaneWave ζ x‖ ≤ Real.exp (Real.sqrt 3 * (L / 2) * ‖ζ.im‖) := by
      unfold cgoPlaneWave
      rw [Complex.norm_exp]
      have hre : (Complex.I * evalR ζ x).re = -⟪ζ.im, x⟫ := by simp [evalR, Complex.mul_re]
      rw [hre]; refine Real.exp_le_exp.mpr ?_
      have hx_le := norm_le_sqrt3_half_L_of_mem hL hx
      have habs : |-⟪ζ.im, x⟫| ≤ Real.sqrt 3 * (L / 2) * ‖ζ.im‖ := by
        rw [abs_neg]
        calc |⟪ζ.im, x⟫| ≤ ‖ζ.im‖ * ‖x‖ := abs_real_inner_le_norm ζ.im x
          _ ≤ ‖ζ.im‖ * (Real.sqrt 3 * (L / 2)) := mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
          _ = Real.sqrt 3 * (L / 2) * ‖ζ.im‖ := by ring
      exact (le_abs_self _).trans habs
    have hu_sq : ur x ^ 2 + ui x ^ 2 = ‖cgoPlaneWave ζ x‖ ^ 2 := by
      dsimp only [ur, ui]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hgrad_j : ∀ j : Fin 3, gradVec ur x j ^ 2 + gradVec ui x j ^ 2 =
        ((ζ.re j) ^ 2 + (ζ.im j) ^ 2) * ‖cgoPlaneWave ζ x‖ ^ 2 := fun j => by
      have hdr : gradVec ur x j = (dirDeriv b3 j (cgoPlaneWave ζ) x).re := by
        unfold gradVec dirDeriv
        have hfd := Complex.reCLM.hasFDerivAt.comp x
          ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt
        change (fderiv ℝ (Complex.reCLM ∘ cgoPlaneWave ζ) x) (EuclideanSpace.single j 1) = _
        rw [hfd.fderiv]
        have hb : (EuclideanSpace.single j (1 : ℝ) : R3) = b3 j := by
          ext k; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
        rw [hb]; rfl
      have hdi : gradVec ui x j = (dirDeriv b3 j (cgoPlaneWave ζ) x).im := by
        unfold gradVec dirDeriv
        have hfd := Complex.imCLM.hasFDerivAt.comp x
          ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt
        change (fderiv ℝ (Complex.imCLM ∘ cgoPlaneWave ζ) x) (EuclideanSpace.single j 1) = _
        rw [hfd.fderiv]
        have hb : (EuclideanSpace.single j (1 : ℝ) : R3) = b3 j := by
          ext k; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
        rw [hb]; rfl
      rw [hdr, hdi]
      have hsq : (dirDeriv b3 j (cgoPlaneWave ζ) x).re ^ 2 +
          (dirDeriv b3 j (cgoPlaneWave ζ) x).im ^ 2 = ‖dirDeriv b3 j (cgoPlaneWave ζ) x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hsq, dirDeriv_cgoPlaneWave ζ b3 j x, norm_mul, norm_mul, Complex.norm_I, one_mul,
        mul_pow]
      have heval : ‖evalR ζ (b3 j)‖ ^ 2 = (ζ.re j) ^ 2 + (ζ.im j) ^ 2 := by
        unfold evalR
        have hr : ⟪ζ.re, b3 j⟫ = ζ.re j := by
          rw [real_inner_comm]; exact (b3.repr_apply_apply ζ.re j).symm
        have hi : ⟪ζ.im, b3 j⟫ = ζ.im j := by
          rw [real_inner_comm]; exact (b3.repr_apply_apply ζ.im j).symm
        rw [hr, hi, Complex.sq_norm, Complex.normSq_apply]
        simp; ring
      rw [heval]
    have hsum_grad : ∑ j : Fin 3, (gradVec ur x j ^ 2 + gradVec ui x j ^ 2) =
        (‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2) * ‖cgoPlaneWave ζ x‖ ^ 2 := by
      simp_rw [hgrad_j, ← Finset.sum_mul, Finset.sum_add_distrib]
      have hre_sq : ∑ j : Fin 3, (ζ.re j) ^ 2 = ‖ζ.re‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
      have him_sq : ∑ j : Fin 3, (ζ.im j) ^ 2 = ‖ζ.im‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
      rw [hre_sq, him_sq]
    rw [hu_sq, hsum_grad]
    have hexp_sq : Real.exp (Real.sqrt 3 * (L / 2) * ‖ζ.im‖) ^ 2 =
        Real.exp (Real.sqrt 3 * L * ‖ζ.im‖) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hu_sq_le : ‖cgoPlaneWave ζ x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * ‖ζ.im‖) := by
      rw [← hexp_sq]; nlinarith [hnorm_u, norm_nonneg (cgoPlaneWave ζ x)]
    have hmul := mul_le_mul_of_nonneg_left hu_sq_le
      (by positivity : 0 ≤ 1 + ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2)
    linarith
  have hnorm_sq : ‖embCgoH1C L hL ζ‖ ^ 2 =
      ∫ x in boxSetND b3 L,
        (ur x ^ 2 + ui x ^ 2 + ∑ j : Fin 3, (gradVec ur x j ^ 2 + gradVec ui x j ^ 2)) := by
    unfold embCgoH1C embH1Mag
    rw [h1C_norm_sq]
    change ‖embH1 L hL ur hur‖ ^ 2 + ‖embH1 L hL ui hui‖ ^ 2 = _
    have h1 := h1_norm_sq_embH1 L hL ur hur
    have h2 := h1_norm_sq_embH1 L hL ui hui
    rw [h1, h2]
    have hint : ∀ (w : R3 → ℝ) (hw : ContDiff ℝ 1 w),
        IntegrableOn (fun x => w x ^ 2 + ∑ j : Fin 3, gradVec w x j ^ 2)
          (boxSetND b3 L) volume := by
      intro w hw
      have hcont : Continuous (fun x => w x ^ 2 + ∑ j : Fin 3, gradVec w x j ^ 2) :=
        (hw.continuous.pow 2).add (ms_cont_finset_sum _ fun j _ =>
          (continuous_gradVec_coord_h1 hw j).pow 2)
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    rw [← integral_add (hint ur hur) (hint ui hui)]
    refine setIntegral_congr_fun hX fun x _ => ?_
    rw [Finset.sum_add_distrib]; ring
  have hsq_bound : ‖embCgoH1C L hL ζ‖ ^ 2 ≤
      L ^ 3 * (1 + ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2) * Real.exp (Real.sqrt 3 * L * ‖ζ.im‖) := by
    rw [hnorm_sq]
    have hcont : Continuous (fun x =>
        ur x ^ 2 + ui x ^ 2 + ∑ j : Fin 3, (gradVec ur x j ^ 2 + gradVec ui x j ^ 2)) :=
      ((hur.continuous.pow 2).add (hui.continuous.pow 2)).add
        (ms_cont_finset_sum _ fun j _ =>
          ((continuous_gradVec_coord_h1 hur j).pow 2).add
            ((continuous_gradVec_coord_h1 hui j).pow 2))
    have hint1 : IntegrableOn (fun x =>
        ur x ^ 2 + ui x ^ 2 + ∑ j : Fin 3, (gradVec ur x j ^ 2 + gradVec ui x j ^ 2))
        (boxSetND b3 L) volume :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hint2 : IntegrableOn (fun _ : R3 =>
        (1 + ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2) * Real.exp (Real.sqrt 3 * L * ‖ζ.im‖))
        (boxSetND b3 L) volume :=
      integrableOn_const (by rw [volume_boxSetND b3 hL]; exact ENNReal.ofReal_ne_top)
    have hmono := setIntegral_mono_on hint1 hint2 hX hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol] at hmono
    linarith
  have hrhs_sq : (Real.sqrt (L ^ 3 * (1 + ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2)) *
      Real.exp (Real.sqrt 3 * (L / 2) * ‖ζ.im‖)) ^ 2 =
      L ^ 3 * (1 + ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2) * Real.exp (Real.sqrt 3 * L * ‖ζ.im‖) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  nlinarith [hsq_bound, hrhs_sq, norm_nonneg (embCgoH1C L hL ζ),
    mul_nonneg (Real.sqrt_nonneg (L ^ 3 * (1 + ‖ζ.re‖ ^ 2 + ‖ζ.im‖ ^ 2)))
      (Real.exp_pos (Real.sqrt 3 * (L / 2) * ‖ζ.im‖)).le]

private lemma linMagSchrodForm_of_ae {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : H1CBox3 L) (ur ui vr vi : R3 → ℝ) (gur gui gvr gvi : R3 → Fin 3 → ℝ)
    (hu1 : ∀ᵐ x ∂(μBox3 L), h1ValLp L u.ofLp.1 x = ur x)
    (hu2 : ∀ᵐ x ∂(μBox3 L), h1ValLp L u.ofLp.2 x = ui x)
    (hgu1 : ∀ᵐ x ∂(μBox3 L), h1GradLp L u.ofLp.1 x = WithLp.toLp 2 (gur x))
    (hgu2 : ∀ᵐ x ∂(μBox3 L), h1GradLp L u.ofLp.2 x = WithLp.toLp 2 (gui x))
    (hv1 : ∀ᵐ x ∂(μBox3 L), h1ValLp L v.ofLp.1 x = vr x)
    (hv2 : ∀ᵐ x ∂(μBox3 L), h1ValLp L v.ofLp.2 x = vi x)
    (hgv1 : ∀ᵐ x ∂(μBox3 L), h1GradLp L v.ofLp.1 x = WithLp.toLp 2 (gvr x))
    (hgv2 : ∀ᵐ x ∂(μBox3 L), h1GradLp L v.ofLp.2 x = WithLp.toLp 2 (gvi x)) :
    linMagSchrodForm hMA hMq hA_cont hA_bd hq_cont hq_bd u v =
    ∫ x in boxSetND b3 L,
      (∑ j : Fin 3,
        (gui x j * (A x j * vr x) + A x j * ur x * gvi x j -
         gur x j * (A x j * vi x) - A x j * ui x * gvr x j)) +
      q x * (ur x * vr x + ui x * vi x) := by
  unfold linMagSchrodForm
  simp only [MeasureTheory.L2.inner_def]
  have hi1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u.ofLp.2)
    (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1))
  have hi2 := L2.integrable_inner (𝕜 := ℝ)
    (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1)) (h1GradLp L v.ofLp.2)
  have hi3 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u.ofLp.1)
    (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2))
  have hi4 := L2.integrable_inner (𝕜 := ℝ)
    (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2)) (h1GradLp L v.ofLp.1)
  have hi5 := L2.integrable_inner (𝕜 := ℝ) (h1ValLp L u.ofLp.1)
    (mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1))
  have hi6 := L2.integrable_inner (𝕜 := ℝ) (h1ValLp L u.ofLp.2)
    (mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.2))
  have hi12 : Integrable (fun x =>
      ⟪(h1GradLp L u.ofLp.2) x, (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)) x⟫ +
      ⟪(mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1)) x, (h1GradLp L v.ofLp.2) x⟫)
      (μBox3 L) := hi1.add hi2
  have hi123 : Integrable (fun x =>
      ⟪(h1GradLp L u.ofLp.2) x, (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)) x⟫ +
      ⟪(mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1)) x, (h1GradLp L v.ofLp.2) x⟫ -
      ⟪(h1GradLp L u.ofLp.1) x, (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)) x⟫)
      (μBox3 L) := hi12.sub hi3
  have hi1234 : Integrable (fun x =>
      ⟪(h1GradLp L u.ofLp.2) x, (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)) x⟫ +
      ⟪(mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1)) x, (h1GradLp L v.ofLp.2) x⟫ -
      ⟪(h1GradLp L u.ofLp.1) x, (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)) x⟫ -
      ⟪(mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2)) x, (h1GradLp L v.ofLp.1) x⟫)
      (μBox3 L) := hi123.sub hi4
  have hi12345 : Integrable (fun x =>
      ⟪(h1GradLp L u.ofLp.2) x, (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.1)) x⟫ +
      ⟪(mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.1)) x, (h1GradLp L v.ofLp.2) x⟫ -
      ⟪(h1GradLp L u.ofLp.1) x, (mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L v.ofLp.2)) x⟫ -
      ⟪(mulVecFieldLp hMA hA_cont hA_bd (h1ValLp L u.ofLp.2)) x, (h1GradLp L v.ofLp.1) x⟫ +
      ⟪(h1ValLp L u.ofLp.1) x, (mulScalarFieldLp hMq hq_cont hq_bd (h1ValLp L v.ofLp.1)) x⟫)
      (μBox3 L) := hi1234.add hi5
  rw [← integral_add hi1 hi2, ← integral_sub hi12 hi3, ← integral_sub hi123 hi4,
    ← integral_add hi1234 hi5, ← integral_add hi12345 hi6]
  refine integral_congr_ae ?_
  filter_upwards [hu1, hu2, hgu1, hgu2, hv1, hv2, hgv1, hgv2,
    mulVecFieldLp_coeFn hMA hA_cont hA_bd (h1ValLp L u.ofLp.1),
    mulVecFieldLp_coeFn hMA hA_cont hA_bd (h1ValLp L u.ofLp.2),
    mulVecFieldLp_coeFn hMA hA_cont hA_bd (h1ValLp L v.ofLp.1),
    mulVecFieldLp_coeFn hMA hA_cont hA_bd (h1ValLp L v.ofLp.2),
    mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L v.ofLp.1),
    mulScalarFieldLp_coeFn hMq hq_cont hq_bd (h1ValLp L v.ofLp.2)] with
      x hu1x hu2x hgu1x hgu2x hv1x hv2x hgv1x hgv2x hAu1 hAu2 hAv1 hAv2 hqv1 hqv2
  rw [hAu1, hAu2, hAv1, hAv2, hqv1, hqv2, hu1x, hu2x, hv1x, hv2x, hgu1x, hgu2x, hgv1x, hgv2x]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, PiLp.smul_apply,
    smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ j : Fin 3,
      ((vr x * A x j * gui x j + gvi x j * (ur x * A x j)) -
        vi x * A x j * gur x j - gvr x j * (ui x * A x j)) =
      ∑ j : Fin 3,
      (gui x j * (A x j * vr x) + A x j * ur x * gvi x j -
        gur x j * (A x j * vi x) - A x j * ui x * gvr x j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]; ring

/-- **Exact Evaluation of `cplxLinMagSchrodDtN` on Exact Harmonic Exponentials:**
For ANY frequency `ξ : R3` and unit vector `e₁ : R3` with `‖e₁‖ = 1` and `⟪ξ, e₁⟫ = 0`, set
`ζ₁ = ⟨(1/2)•ξ, (‖ξ‖/2)•e₁⟩` and `ζ₂ = ⟨-(1/2)•ξ, -(‖ξ‖/2)•e₁⟩`. Then BOTH `cgoPlaneWave ζ₁` and
`cgoPlaneWave ζ₂` are **EXACTLY HARMONIC**, and the complexified linearized weak `H¹` magnetic DtN
map evaluates **EXACTLY** (with ZERO remainder!) to:
`dΛ^ℂ_{(0,0)}(A, q)(e^{i ζ₁·x}, e^{i ζ₂·x}) = ∫_{Q_L} (i ‖ξ‖ ⟪A x, e₁⟫ + q x) e^{i ⟪ξ, x⟫} dx`! -/
theorem cplxLinMagSchrodDtN_harmonic_cgo_exact {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (ξ e₁ : R3) (he₁ : ‖e₁‖ = 1) (horth : ⟪ξ, e₁⟫ = 0) :
    let ζ₁ : ComplexVec3 := ⟨(1 / 2 : ℝ) • ξ, (‖ξ‖ / 2 : ℝ) • e₁⟩
    let ζ₂ : ComplexVec3 := ⟨(-(1 / 2) : ℝ) • ξ, (-(‖ξ‖ / 2) : ℝ) • e₁⟩
    cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁) (embCgoH1C L hL ζ₂) =
      ∫ x in boxSetND b3 L,
        (Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) + (q x : ℂ)) *
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) := by
  intro ζ₁ ζ₂
  have hX : MeasurableSet (boxSetND b3 L) := measurableSet_boxSetND b3 L
  have hζ₁_norm : ‖ζ₁.re‖ = ‖ζ₁.im‖ := by
    dsimp only [ζ₁]; rw [norm_smul, norm_smul, he₁, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (by positivity)]
    ring
  have hζ₁_orth : ⟪ζ₁.re, ζ₁.im⟫ = 0 := by
    dsimp only [ζ₁]; rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hζ₂_norm : ‖ζ₂.re‖ = ‖ζ₂.im‖ := by
    dsimp only [ζ₂]; rw [norm_smul, norm_smul, he₁, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ξ‖ / 2)]
    ring
  have hζ₂_orth : ⟪ζ₂.re, ζ₂.im⟫ = 0 := by
    dsimp only [ζ₂]; rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  have hh₁ := cgoPlaneWave_re_im_harmonic ζ₁ hζ₁_norm hζ₁_orth
  have hh₂ := cgoPlaneWave_re_im_harmonic ζ₂ hζ₂_norm hζ₂_orth
  have hlift₁ : weakHarmLiftC hL (embCgoH1C L hL ζ₁) = embCgoH1C L hL ζ₁ :=
    weakHarmLiftC_eq_embH1Mag_of_harmonic hL hh₁.1 hh₁.2.1 (fun x _ => hh₁.2.2.1 x)
      (fun x _ => hh₁.2.2.2 x)
  have hlift₂ : weakHarmLiftC hL (embCgoH1C L hL ζ₂) = embCgoH1C L hL ζ₂ :=
    weakHarmLiftC_eq_embH1Mag_of_harmonic hL hh₂.1 hh₂.2.1 (fun x _ => hh₂.2.2.1 x)
      (fun x _ => hh₂.2.2.2 x)
  have hlift₂_i : weakHarmLiftC hL (mulI_H1C L (embCgoH1C L hL ζ₂)) =
      mulI_H1C L (embCgoH1C L hL ζ₂) := by
    have hmul_eq : mulI_H1C L (embCgoH1C L hL ζ₂) =
        embH1Mag L hL (fun x => -(cgoPlaneWave ζ₂ x).im) (fun x => (cgoPlaneWave ζ₂ x).re)
          (hh₂.2.1.neg.of_le (by norm_num)) (hh₂.1.of_le (by norm_num)) := by
      unfold mulI_H1C embCgoH1C embH1Mag
      apply WithLp.ofLp_injective; ext1
      · change -(embH1 L hL (fun x => (cgoPlaneWave ζ₂ x).im) (hh₂.2.1.of_le (by norm_num))) =
          embH1 L hL (-fun x => (cgoPlaneWave ζ₂ x).im) (hh₂.2.1.neg.of_le (by norm_num))
        have h := embH1_smul hL (-1 : ℝ) (hh₂.2.1.of_le (by norm_num))
        simpa [neg_one_smul] using h.symm
      · rfl
    rw [hmul_eq]
    refine weakHarmLiftC_eq_embH1Mag_of_harmonic hL hh₂.2.1.neg hh₂.1 (fun x _ => ?_)
      (fun x _ => hh₂.2.2.1 x)
    have hneg_dd : ∀ j : Fin 3,
        dirDerivR b3 j (dirDerivR b3 j (fun y => -(cgoPlaneWave ζ₂ y).im)) x =
        -dirDerivR b3 j (dirDerivR b3 j (fun y => (cgoPlaneWave ζ₂ y).im)) x := fun j => by
      have h1 : dirDerivR b3 j (fun y => -(cgoPlaneWave ζ₂ y).im) =
          fun y => -dirDerivR b3 j (fun z => (cgoPlaneWave ζ₂ z).im) y := funext fun y => by
        unfold dirDerivR
        have hfd := (hh₂.2.1.differentiable (by norm_num) y).hasFDerivAt.neg
        change (fderiv ℝ (-fun z => (cgoPlaneWave ζ₂ z).im) y) (b3 j) = _
        rw [hfd.fderiv]; rfl
      rw [h1]; unfold dirDerivR
      have hcd1 : ContDiff ℝ 1 (dirDerivR b3 j (fun z => (cgoPlaneWave ζ₂ z).im)) :=
        (hh₂.2.1.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiff_const
      have hfd := (hcd1.differentiable (by norm_num) x).hasFDerivAt.neg
      change (fderiv ℝ (-dirDerivR b3 j (fun z => (cgoPlaneWave ζ₂ z).im)) x) (b3 j) = _
      rw [hfd.fderiv]; rfl
    simp_rw [hneg_dd, Finset.sum_neg_distrib, hh₂.2.2.2 x, neg_zero]
  -- Pointwise algebraic identity on `Q_L`:
  set u := cgoPlaneWave ζ₁
  set v := cgoPlaneWave ζ₂
  have hprod : ∀ x : R3, u x * starRingEnd ℂ (v x) = Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) := by
    intro x; dsimp only [u, v]; unfold cgoPlaneWave
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    unfold evalR
    dsimp only [ζ₁, ζ₂]
    simp only [map_mul, Complex.conj_I, map_add, Complex.conj_ofReal, inner_smul_left,
      RCLike.conj_to_real]
    push_cast
    linear_combination ((‖ξ‖ / 2 : ℝ) * ⟪e₁, x⟫ : ℂ) * Complex.I_mul_I
      - ((‖ξ‖ / 2 : ℝ) * ⟪e₁, x⟫ : ℂ) * Complex.I_mul_I
  have hpt_cplx : ∀ x : R3,
      let gu : Fin 3 → ℂ := fun j => dirDeriv b3 j u x
      let gv : Fin 3 → ℂ := fun j => dirDeriv b3 j v x
      (∑ j : Fin 3,
        ((((gu j).im * (A x j * (v x).re) + (A x j * (u x).re) * (gv j).im -
          (gu j).re * (A x j * (v x).im) - (A x j * (u x).im) * (gv j).re : ℝ) : ℂ) +
        Complex.I * (((gu j).im * (A x j * (-(v x).im)) + (A x j * (u x).re) * (gv j).re -
          (gu j).re * (A x j * (v x).re) - (A x j * (u x).im) * (-(gv j).im) : ℝ) : ℂ))) +
      ((q x * ((u x).re * (v x).re + (u x).im * (v x).im) : ℝ) : ℂ) +
      Complex.I * ((q x * ((u x).re * (-(v x).im) + (u x).im * (v x).re) : ℝ) : ℂ) =
      (Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) + (q x : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) := by
    intro x gu gv
    have hq_part : ((q x * ((u x).re * (v x).re + (u x).im * (v x).im) : ℝ) : ℂ) +
        Complex.I * ((q x * ((u x).re * (-(v x).im) + (u x).im * (v x).re) : ℝ) : ℂ) =
        (q x : ℂ) * (u x * starRingEnd ℂ (v x)) := by
      apply Complex.ext <;> simp
    have hA_j : ∀ j : Fin 3,
        (((gu j).im * (A x j * (v x).re) + (A x j * (u x).re) * (gv j).im -
          (gu j).re * (A x j * (v x).im) - (A x j * (u x).im) * (gv j).re : ℝ) : ℂ) +
        Complex.I * (((gu j).im * (A x j * (-(v x).im)) + (A x j * (u x).re) * (gv j).re -
          (gu j).re * (A x j * (v x).re) - (A x j * (u x).im) * (-(gv j).im) : ℝ) : ℂ) =
        (A x j : ℂ) * (-Complex.I * gu j * starRingEnd ℂ (v x) +
          Complex.I * u x * starRingEnd ℂ (gv j)) := by
      intro j
      apply Complex.ext <;> simp <;> ring
    have hgu_j : ∀ j : Fin 3, gu j =
        Complex.I * (((1 / 2 : ℝ) * ξ j : ℂ) + Complex.I * (((‖ξ‖ / 2 : ℝ) * e₁ j : ℝ) : ℂ)) *
          u x := fun j => by
      dsimp only [gu, u]; rw [dirDeriv_cgoPlaneWave ζ₁ b3 j x]
      congr 2; unfold evalR; dsimp only [ζ₁]
      simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, inner_smul_left]
    have hgv_conj_j : ∀ j : Fin 3, starRingEnd ℂ (gv j) =
        Complex.I * (((1 / 2 : ℝ) * ξ j : ℂ) - Complex.I * (((‖ξ‖ / 2 : ℝ) * e₁ j : ℝ) : ℂ)) *
          starRingEnd ℂ (v x) := fun j => by
      dsimp only [gv, v]; rw [dirDeriv_cgoPlaneWave ζ₂ b3 j x]
      simp only [map_mul, Complex.conj_I]
      have hev : starRingEnd ℂ (evalR ζ₂ (b3 j)) =
          -((1 / 2 : ℝ) * ξ j : ℂ) + Complex.I * (((‖ξ‖ / 2 : ℝ) * e₁ j : ℝ) : ℂ) := by
        unfold evalR; dsimp only [ζ₂]
        simp only [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
          inner_smul_left, RCLike.conj_to_real, map_add, map_mul, Complex.conj_I,
          Complex.conj_ofReal]
        push_cast; ring
      rw [hev]; ring
    have hA_j' : ∀ j : Fin 3,
        (A x j : ℂ) * (-Complex.I * gu j * starRingEnd ℂ (v x) +
          Complex.I * u x * starRingEnd ℂ (gv j)) =
        Complex.I * (‖ξ‖ : ℂ) * ((A x j * e₁ j : ℝ) : ℂ) * (u x * starRingEnd ℂ (v x)) := by
      intro j
      rw [hgu_j j, hgv_conj_j j]
      push_cast
      linear_combination
        -((A x j : ℂ) * Complex.I * (‖ξ‖ : ℂ) * (e₁ j : ℂ) * u x * starRingEnd ℂ (v x)) *
          Complex.I_mul_I
    simp_rw [hA_j, hA_j']
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hdot : ∑ j : Fin 3, ((A x j * e₁ j : ℝ) : ℂ) = (⟪A x, e₁⟫ : ℂ) := by
      rw [← Complex.ofReal_sum, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hdot, add_assoc, hq_part, hprod x]; ring
  -- Now evaluate `cplxLinMagSchrodDtN` via `linMagSchrodForm_of_ae`!
  have hgrad_re_cgo : ∀ (ζ : ComplexVec3) (x : R3) (j : Fin 3),
      gradVec (fun y => (cgoPlaneWave ζ y).re) x j = (dirDeriv b3 j (cgoPlaneWave ζ) x).re := by
    intro ζ x j; unfold gradVec dirDeriv
    have hfd := Complex.reCLM.hasFDerivAt.comp x
      ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt
    change (fderiv ℝ (Complex.reCLM ∘ cgoPlaneWave ζ) x) (EuclideanSpace.single j 1) = _
    rw [hfd.fderiv]
    have hb : (EuclideanSpace.single j (1 : ℝ) : R3) = b3 j := by
      ext k; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    rw [hb]; rfl
  have hgrad_im_cgo : ∀ (ζ : ComplexVec3) (x : R3) (j : Fin 3),
      gradVec (fun y => (cgoPlaneWave ζ y).im) x j = (dirDeriv b3 j (cgoPlaneWave ζ) x).im := by
    intro ζ x j; unfold gradVec dirDeriv
    have hfd := Complex.imCLM.hasFDerivAt.comp x
      ((contDiff_cgoPlaneWave ζ).differentiable (by simp) x).hasFDerivAt
    change (fderiv ℝ (Complex.imCLM ∘ cgoPlaneWave ζ) x) (EuclideanSpace.single j 1) = _
    rw [hfd.fderiv]
    have hb : (EuclideanSpace.single j (1 : ℝ) : R3) = b3 j := by
      ext k; simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
    rw [hb]; rfl
  have hre_eval : linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁) (embCgoH1C L hL ζ₂) =
      ∫ x in boxSetND b3 L,
        ((Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) + (q x : ℂ)) *
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))).re := by
    unfold linMagSchrodDtN
    rw [hlift₁, hlift₂]
    rw [linMagSchrodForm_of_ae hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁) (embCgoH1C L hL ζ₂)
      (fun x => (u x).re) (fun x => (u x).im) (fun x => (v x).re) (fun x => (v x).im)
      (fun x j => (dirDeriv b3 j u x).re) (fun x j => (dirDeriv b3 j u x).im)
      (fun x j => (dirDeriv b3 j v x).re) (fun x j => (dirDeriv b3 j v x).im)
      (h1ValLp_embCgoH1C_re L hL ζ₁) (h1ValLp_embCgoH1C_im L hL ζ₁)
      ((h1GradLp_embCgoH1C_re L hL ζ₁).mono fun x hx => by
        rw [hx]; congr 1; funext j; exact hgrad_re_cgo ζ₁ x j)
      ((h1GradLp_embCgoH1C_im L hL ζ₁).mono fun x hx => by
        rw [hx]; congr 1; funext j; exact hgrad_im_cgo ζ₁ x j)
      (h1ValLp_embCgoH1C_re L hL ζ₂) (h1ValLp_embCgoH1C_im L hL ζ₂)
      ((h1GradLp_embCgoH1C_re L hL ζ₂).mono fun x hx => by
        rw [hx]; congr 1; funext j; exact hgrad_re_cgo ζ₂ x j)
      ((h1GradLp_embCgoH1C_im L hL ζ₂).mono fun x hx => by
        rw [hx]; congr 1; funext j; exact hgrad_im_cgo ζ₂ x j)]
    refine setIntegral_congr_fun hX fun x _ => ?_
    rw [← hpt_cplx x]; simp [Complex.re_sum]
  have him_eval : linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁) (mulI_H1C L (embCgoH1C L hL ζ₂)) =
      ∫ x in boxSetND b3 L,
        ((Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) + (q x : ℂ)) *
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))).im := by
    unfold linMagSchrodDtN
    rw [hlift₁, hlift₂_i]
    have hw2_v1 : ∀ᵐ x ∂(μBox3 L),
        h1ValLp L (mulI_H1C L (embCgoH1C L hL ζ₂)).ofLp.1 x = -(v x).im := by
      have heq : h1ValLp L (mulI_H1C L (embCgoH1C L hL ζ₂)).ofLp.1 =
          -h1ValLp L (embCgoH1C L hL ζ₂).ofLp.2 :=
        map_neg (h1ValLp L) (embCgoH1C L hL ζ₂).ofLp.2
      filter_upwards [Lp.coeFn_neg (h1ValLp L (embCgoH1C L hL ζ₂).ofLp.2),
        h1ValLp_embCgoH1C_im L hL ζ₂] with x hneg him
      rw [heq, hneg, Pi.neg_apply, him]
    have hw2_g1 : ∀ᵐ x ∂(μBox3 L),
        h1GradLp L (mulI_H1C L (embCgoH1C L hL ζ₂)).ofLp.1 x =
          WithLp.toLp 2 (fun j => -(dirDeriv b3 j v x).im) := by
      have heq : h1GradLp L (mulI_H1C L (embCgoH1C L hL ζ₂)).ofLp.1 =
          -h1GradLp L (embCgoH1C L hL ζ₂).ofLp.2 :=
        map_neg (h1GradLp L) (embCgoH1C L hL ζ₂).ofLp.2
      filter_upwards [Lp.coeFn_neg (h1GradLp L (embCgoH1C L hL ζ₂).ofLp.2),
        h1GradLp_embCgoH1C_im L hL ζ₂] with x hneg him
      rw [heq, hneg, Pi.neg_apply, him]; ext j
      simp [hgrad_im_cgo ζ₂ x j]; rfl
    rw [linMagSchrodForm_of_ae hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁) (mulI_H1C L (embCgoH1C L hL ζ₂))
      (fun x => (u x).re) (fun x => (u x).im) (fun x => -(v x).im) (fun x => (v x).re)
      (fun x j => (dirDeriv b3 j u x).re) (fun x j => (dirDeriv b3 j u x).im)
      (fun x j => -(dirDeriv b3 j v x).im) (fun x j => (dirDeriv b3 j v x).re)
      (h1ValLp_embCgoH1C_re L hL ζ₁) (h1ValLp_embCgoH1C_im L hL ζ₁)
      ((h1GradLp_embCgoH1C_re L hL ζ₁).mono fun x hx => by
        rw [hx]; congr 1; funext j; exact hgrad_re_cgo ζ₁ x j)
      ((h1GradLp_embCgoH1C_im L hL ζ₁).mono fun x hx => by
        rw [hx]; congr 1; funext j; exact hgrad_im_cgo ζ₁ x j)
      hw2_v1 (h1ValLp_embCgoH1C_re L hL ζ₂) hw2_g1
      ((h1GradLp_embCgoH1C_re L hL ζ₂).mono fun x hx => by
        change h1GradLp L (embCgoH1C L hL ζ₂).ofLp.1 x = _
        rw [hx]; congr 1; funext j; exact hgrad_re_cgo ζ₂ x j)]
    refine setIntegral_congr_fun hX fun x _ => ?_
    rw [← hpt_cplx x]; simp [Complex.im_sum]
  have hintC : IntegrableOn (fun x =>
      (Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) + (q x : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) (boxSetND b3 L) volume := by
    have hcont : Continuous (fun x : R3 =>
        (Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) + (q x : ℂ)) *
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) := by
      refine ((continuous_const.mul (Complex.continuous_ofReal.comp
        (hA_cont.inner continuous_const))).add (Complex.continuous_ofReal.comp hq_cont)).mul ?_
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  apply Complex.ext
  · change linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁) (embCgoH1C L hL ζ₂) = _
    rw [hre_eval]
    exact Complex.reCLM.integral_comp_comm hintC
  · change linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁) (mulI_H1C L (embCgoH1C L hL ζ₂)) = _
    rw [him_eval]
    exact Complex.imCLM.integral_comp_comm hintC

end HarmonicCGOCurlAndElectricRecovery

/-! ## Section 5: Parity Separation, Curl Fourier IBP, & Simultaneous `(curl A, q)` Recovery -/

section SimultaneousCurlElectricRecovery

/-- **Exact Parity Separation for Electric Potential `q` and Transverse Magnetic Field `A · e₁`:**
Evaluating `cplxLinMagSchrodDtN` on `(ζ₁(e₁), ζ₂(e₁))` and `(ζ₁(-e₁), ζ₂(-e₁))` separates the
electric potential `q` (even in `e₁`) and the magnetic potential projection `⟪A, e₁⟫` (odd in `e₁`)
with **ZERO** PDE residual or cutoff error! -/
theorem linMagSchrodDtN_parity_fourier_bounds {L M_A M_q δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_cont : Continuous A)
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hδ : 0 ≤ δ) (hbd : HasWeakH1LinMagDtNBound hL hMA hMq hA_cont hA_bd hq_cont hq_bd δ)
    (ξ e₁ : R3) (he₁ : ‖e₁‖ = 1) (horth : ⟪ξ, e₁⟫ = 0) :
    ‖boxFourier3D L q (-ξ)‖ ≤
      2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) ∧
    ‖ξ‖ * ‖boxFourier3D L (fun x => ⟪A x, e₁⟫) (-ξ)‖ ≤
      2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) := by
  have he₁_neg : ‖-e₁‖ = 1 := by rw [norm_neg, he₁]
  have horth_neg : ⟪ξ, -e₁⟫ = 0 := by rw [inner_neg_right, horth, neg_zero]
  set ζ₁p : ComplexVec3 := ⟨(1 / 2 : ℝ) • ξ, (‖ξ‖ / 2 : ℝ) • e₁⟩
  set ζ₂p : ComplexVec3 := ⟨(-(1 / 2) : ℝ) • ξ, (-(‖ξ‖ / 2) : ℝ) • e₁⟩
  set ζ₁m : ComplexVec3 := ⟨(1 / 2 : ℝ) • ξ, (‖ξ‖ / 2 : ℝ) • (-e₁)⟩
  set ζ₂m : ComplexVec3 := ⟨(-(1 / 2) : ℝ) • ξ, (-(‖ξ‖ / 2) : ℝ) • (-e₁)⟩
  have hp := cplxLinMagSchrodDtN_harmonic_cgo_exact hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    ξ e₁ he₁ horth
  have hm := cplxLinMagSchrodDtN_harmonic_cgo_exact hL hMA hMq hA_cont hA_bd hq_cont hq_bd
    ξ (-e₁) he₁_neg horth_neg
  have hnorm_prod : ∀ ζa ζb : ComplexVec3,
      ‖ζa.re‖ = ‖ξ‖ / 2 → ‖ζa.im‖ = ‖ξ‖ / 2 → ‖ζb.re‖ = ‖ξ‖ / 2 → ‖ζb.im‖ = ‖ξ‖ / 2 →
      ‖embCgoH1C L hL ζa‖ * ‖embCgoH1C L hL ζb‖ ≤
        L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) := by
    intro ζa ζb har hai hbr hbi
    have ha := norm_embCgoH1C_le hL ζa
    have hb := norm_embCgoH1C_le hL ζb
    rw [har, hai] at ha
    rw [hbr, hbi] at hb
    have hmul := mul_le_mul ha hb (norm_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    have h1 : 1 + (‖ξ‖ / 2) ^ 2 + (‖ξ‖ / 2) ^ 2 = 1 + ‖ξ‖ ^ 2 / 2 := by ring
    rw [h1]
    have hsq : Real.sqrt (L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2)) *
        Real.sqrt (L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2)) = L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) :=
      Real.mul_self_sqrt (by positivity)
    have hexp : Real.exp (Real.sqrt 3 * (L / 2) * (‖ξ‖ / 2)) *
        Real.exp (Real.sqrt 3 * (L / 2) * (‖ξ‖ / 2)) =
        Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.sqrt (L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2)) * Real.exp (Real.sqrt 3 * (L / 2) * (‖ξ‖ / 2)) *
          (Real.sqrt (L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2)) * Real.exp (Real.sqrt 3 * (L / 2) * (‖ξ‖ / 2)))
        = (Real.sqrt (L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2)) * Real.sqrt (L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2))) *
          (Real.exp (Real.sqrt 3 * (L / 2) * (‖ξ‖ / 2)) *
            Real.exp (Real.sqrt 3 * (L / 2) * (‖ξ‖ / 2))) := by ring
      _ = L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) := by rw [hsq, hexp]
  have hbp : ‖cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁p) (embCgoH1C L hL ζ₂p)‖ ≤
      2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) := by
    have h1 := norm_cplxLinMagSchrodDtN_le hL hMA hMq hA_cont hA_bd hq_cont hq_bd hδ hbd
      (embCgoH1C L hL ζ₁p) (embCgoH1C L hL ζ₂p)
    have h2 := hnorm_prod ζ₁p ζ₂p
      (by simp [ζ₁p, norm_smul]; ring)
      (by simp [ζ₁p, norm_smul, he₁])
      (by simp [ζ₂p, norm_smul]; ring)
      (by simp [ζ₂p, norm_smul, he₁])
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * δ)
    linarith
  have hbm : ‖cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁m) (embCgoH1C L hL ζ₂m)‖ ≤
      2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) := by
    have h1 := norm_cplxLinMagSchrodDtN_le hL hMA hMq hA_cont hA_bd hq_cont hq_bd hδ hbd
      (embCgoH1C L hL ζ₁m) (embCgoH1C L hL ζ₂m)
    have h2 := hnorm_prod ζ₁m ζ₂m
      (by simp [ζ₁m, norm_smul]; ring)
      (by simp [ζ₁m, norm_smul, he₁])
      (by simp [ζ₂m, norm_smul]; ring)
      (by simp [ζ₂m, norm_smul, he₁])
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * δ)
    linarith
  have hint_q : IntegrableOn (fun x : R3 =>
      (q x : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) (boxSetND b3 L) volume := by
    have hc : Continuous (fun x : R3 => (q x : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) :=
      (Complex.continuous_ofReal.comp hq_cont).mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hint_A : IntegrableOn (fun x : R3 =>
      Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) *
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) (boxSetND b3 L) volume := by
    have hc : Continuous (fun x : R3 =>
        Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (hA_cont.inner continuous_const))).mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hval_p : cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁p) (embCgoH1C L hL ζ₂p) =
      Complex.I * (‖ξ‖ : ℂ) * boxFourier3D L (fun x => ⟪A x, e₁⟫) (-ξ) +
        boxFourier3D L q (-ξ) := by
    rw [hp]
    have hsplit : (fun x : R3 =>
        (Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) + (q x : ℂ)) *
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) =
        fun x : R3 => Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) *
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) +
          (q x : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) :=
      funext fun x => by simp [add_mul]
    rw [hsplit, integral_add hint_A hint_q]
    unfold boxFourier3D
    have h1 : (∫ x in boxSetND b3 L, Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) *
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) =
        Complex.I * (‖ξ‖ : ℂ) * ∫ x in boxSetND e3 L,
          Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (⟪A x, e₁⟫ : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [neg_neg]; ring
    have h2 : (∫ x in boxSetND b3 L, (q x : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) =
        ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (q x : ℂ) := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [neg_neg]; ring
    rw [h1, h2]
  have hval_m : cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      (embCgoH1C L hL ζ₁m) (embCgoH1C L hL ζ₂m) =
      -(Complex.I * (‖ξ‖ : ℂ) * boxFourier3D L (fun x => ⟪A x, e₁⟫) (-ξ)) +
        boxFourier3D L q (-ξ) := by
    rw [hm]
    have hsplit : (fun x : R3 =>
        (Complex.I * (‖ξ‖ : ℂ) * (⟪A x, -e₁⟫ : ℂ) + (q x : ℂ)) *
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) =
        fun x : R3 => -(Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) *
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) +
          (q x : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) :=
      funext fun x => by simp [inner_neg_right, add_mul]
    have hint_Aneg : IntegrableOn (fun x => -(Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) *
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)))) (boxSetND b3 L) volume := hint_A.neg
    rw [hsplit, integral_add hint_Aneg hint_q, integral_neg]
    unfold boxFourier3D
    have h1 : (∫ x in boxSetND b3 L, Complex.I * (‖ξ‖ : ℂ) * (⟪A x, e₁⟫ : ℂ) *
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) =
        Complex.I * (‖ξ‖ : ℂ) * ∫ x in boxSetND e3 L,
          Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (⟪A x, e₁⟫ : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [neg_neg]; ring
    have h2 : (∫ x in boxSetND b3 L, (q x : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) =
        ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (q x : ℂ) := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [neg_neg]; ring
    rw [h1, h2]
  constructor
  · have hsum : (2 : ℂ) * boxFourier3D L q (-ξ) =
        cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
          (embCgoH1C L hL ζ₁p) (embCgoH1C L hL ζ₂p) +
        cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
          (embCgoH1C L hL ζ₁m) (embCgoH1C L hL ζ₂m) := by rw [hval_p, hval_m]; ring
    have hnorm2 : 2 * ‖boxFourier3D L q (-ξ)‖ ≤
        ‖cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
          (embCgoH1C L hL ζ₁p) (embCgoH1C L hL ζ₂p)‖ +
        ‖cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
          (embCgoH1C L hL ζ₁m) (embCgoH1C L hL ζ₂m)‖ := by
      calc 2 * ‖boxFourier3D L q (-ξ)‖
          = ‖(2 : ℂ) * boxFourier3D L q (-ξ)‖ := by rw [norm_mul]; simp
        _ ≤ _ := by rw [hsum]; exact norm_add_le _ _
    linarith
  · have hdiff : (2 : ℂ) * Complex.I * (‖ξ‖ : ℂ) * boxFourier3D L (fun x => ⟪A x, e₁⟫) (-ξ) =
        cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
          (embCgoH1C L hL ζ₁p) (embCgoH1C L hL ζ₂p) -
        cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
          (embCgoH1C L hL ζ₁m) (embCgoH1C L hL ζ₂m) := by rw [hval_p, hval_m]; ring
    have hnorm2 : 2 * (‖ξ‖ * ‖boxFourier3D L (fun x => ⟪A x, e₁⟫) (-ξ)‖) ≤
        ‖cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
          (embCgoH1C L hL ζ₁p) (embCgoH1C L hL ζ₂p)‖ +
        ‖cplxLinMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd
          (embCgoH1C L hL ζ₁m) (embCgoH1C L hL ζ₂m)‖ := by
      calc 2 * (‖ξ‖ * ‖boxFourier3D L (fun x => ⟪A x, e₁⟫) (-ξ)‖)
          = ‖(2 : ℂ) * Complex.I * (‖ξ‖ : ℂ) * boxFourier3D L (fun x => ⟪A x, e₁⟫) (-ξ)‖ := by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ξ)]
              simp [mul_assoc]
        _ ≤ _ := by rw [hdiff]; exact norm_sub_le _ _
    linarith

/-- Classical 3D magnetic field `B = curl A` componentwise on `R3`. -/
noncomputable def curl3D (A : R3 → EuclideanSpace ℝ (Fin 3)) (x : R3) : Fin 3 → ℝ
  | 0 => dirDerivR b3 1 (fun y => A y 2) x - dirDerivR b3 2 (fun y => A y 1) x
  | 1 => dirDerivR b3 2 (fun y => A y 0) x - dirDerivR b3 0 (fun y => A y 2) x
  | 2 => dirDerivR b3 0 (fun y => A y 1) x - dirDerivR b3 1 (fun y => A y 0) x

/-- Exact 3D box Fourier derivative identity for any `C¹` function vanishing on `∂Q_L`:
`boxFourier3D L (∂_j f) (-ξ) = -i ξ_j · boxFourier3D L f (-ξ)`. -/
lemma boxFourier3D_dirDerivR_eq {L : ℝ} (hL : 0 < L) {f : R3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hf_bdry : VanishesBoxBdryR L f) (j : Fin 3) (ξ : R3) :
    boxFourier3D L (dirDerivR b3 j f) (-ξ) =
      (-Complex.I * (ξ j : ℂ)) * boxFourier3D L f (-ξ) := by
  have hcoord : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 1 g),
      ∫ x in boxSetND e3 L, g x * dirDerivR e3 j f x =
        -(∫ x in boxSetND e3 L, dirDerivR e3 j g x * f x) := by
    intro g hg
    let F : Fin 3 → R3 → ℝ := fun k x => if k = j then g x else 0
    have hF : ∀ k : Fin 3, ContDiff ℝ 1 (F k) := fun k => by
      dsimp only [F]; split_ifs
      · exact hg
      · exact contDiff_const
    have hibp := box_div_ibp_C1 hL hF hf hf_bdry
    have hL_eq : (fun x => ∑ k : Fin 3, F k x * dirDerivR e3 k f x) =
        fun x => g x * dirDerivR e3 j f x := funext fun x => by
      dsimp only [F]; simp [Finset.sum_ite_eq']
    have hR_eq : (fun x => (∑ k : Fin 3, dirDerivR e3 k (F k) x) * f x) =
        fun x => dirDerivR e3 j g x * f x := funext fun x => by
      have hsum : ∑ k : Fin 3, dirDerivR e3 k (F k) x = dirDerivR e3 j g x := by
        refine (Finset.sum_eq_single j (fun k _ hkj => ?_)
          (fun h => absurd (Finset.mem_univ j) h)).trans ?_
        · have hzero : F k = fun _ => 0 := funext fun y => by simp [F, hkj]
          rw [hzero]; unfold dirDerivR; simp
        · have heq : F j = g := funext fun y => by simp [F]
          rw [heq]
      rw [hsum]
    rw [hL_eq, hR_eq] at hibp; exact hibp
  have hcos_cd : ContDiff ℝ 1 (fun x : R3 => Real.cos ⟪ξ, x⟫) :=
    Real.contDiff_cos.comp ((innerSL ℝ ξ).contDiff.of_le le_top)
  have hsin_cd : ContDiff ℝ 1 (fun x : R3 => Real.sin ⟪ξ, x⟫) :=
    Real.contDiff_sin.comp ((innerSL ℝ ξ).contDiff.of_le le_top)
  have hd_cos : ∀ x : R3, dirDerivR e3 j (fun y => Real.cos ⟪ξ, y⟫) x =
      -ξ j * Real.sin ⟪ξ, x⟫ := fun x => by
    unfold dirDerivR
    have hfd : HasFDerivAt (fun y : R3 => Real.cos ⟪ξ, y⟫) _ x :=
      (Real.hasDerivAt_cos ⟪ξ, x⟫).comp_hasFDerivAt x (innerSL ℝ ξ).hasFDerivAt
    rw [hfd.fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hi : ⟪ξ, e3 j⟫ = ξ j := by
      simp [e3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    rw [hi]; ring
  have hd_sin : ∀ x : R3, dirDerivR e3 j (fun y => Real.sin ⟪ξ, y⟫) x =
      ξ j * Real.cos ⟪ξ, x⟫ := fun x => by
    unfold dirDerivR
    have hfd : HasFDerivAt (fun y : R3 => Real.sin ⟪ξ, y⟫) _ x :=
      (Real.hasDerivAt_sin ⟪ξ, x⟫).comp_hasFDerivAt x (innerSL ℝ ξ).hasFDerivAt
    rw [hfd.fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hi : ⟪ξ, e3 j⟫ = ξ j := by
      simp [e3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    rw [hi]; ring
  have hre_ibp : ∫ x in boxSetND e3 L, Real.cos ⟪ξ, x⟫ * dirDerivR e3 j f x =
      ξ j * ∫ x in boxSetND e3 L, Real.sin ⟪ξ, x⟫ * f x := by
    rw [hcoord _ hcos_cd]
    have heq : (fun x => dirDerivR e3 j (fun y => Real.cos ⟪ξ, y⟫) x * f x) =
        fun x => (-ξ j) * (Real.sin ⟪ξ, x⟫ * f x) := funext fun x => by rw [hd_cos x]; ring
    rw [heq, integral_const_mul]; ring
  have him_ibp : ∫ x in boxSetND e3 L, Real.sin ⟪ξ, x⟫ * dirDerivR e3 j f x =
      -(ξ j * ∫ x in boxSetND e3 L, Real.cos ⟪ξ, x⟫ * f x) := by
    rw [hcoord _ hsin_cd]
    have heq : (fun x => dirDerivR e3 j (fun y => Real.sin ⟪ξ, y⟫) x * f x) =
        fun x => ξ j * (Real.cos ⟪ξ, x⟫ * f x) := funext fun x => by rw [hd_sin x]; ring
    rw [heq, integral_const_mul]
  have hint_df : IntegrableOn (fun x =>
      Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (dirDerivR b3 j f x : ℂ))
      (boxSetND e3 L) volume := by
    have hc : Continuous (fun x : R3 =>
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (dirDerivR b3 j f x : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul
        (Complex.continuous_ofReal.comp (continuous_dirDerivR b3 j hf))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hint_f : IntegrableOn (fun x =>
      Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (f x : ℂ)) (boxSetND e3 L) volume := by
    have hc : Continuous (fun x : R3 =>
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (f x : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul (Complex.continuous_ofReal.comp hf.continuous)
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hexp_re : ∀ x : R3, (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))).re = Real.cos ⟪ξ, x⟫ := by
    intro x; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hexp_im : ∀ x : R3, (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))).im = Real.sin ⟪ξ, x⟫ := by
    intro x; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hre_df : (∫ x in boxSetND e3 L,
      Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (dirDerivR b3 j f x : ℂ)).re =
      ∫ x in boxSetND e3 L, Real.cos ⟪ξ, x⟫ * dirDerivR e3 j f x := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_df]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    change (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (dirDerivR b3 j f x : ℂ)).re = _
    simp [hexp_re]
  have him_df : (∫ x in boxSetND e3 L,
      Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (dirDerivR b3 j f x : ℂ)).im =
      ∫ x in boxSetND e3 L, Real.sin ⟪ξ, x⟫ * dirDerivR e3 j f x := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_df]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    change (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (dirDerivR b3 j f x : ℂ)).im = _
    simp [hexp_im]
  have hre_f : (∫ x in boxSetND e3 L,
      Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (f x : ℂ)).re =
      ∫ x in boxSetND e3 L, Real.cos ⟪ξ, x⟫ * f x := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_f]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    change (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (f x : ℂ)).re = _
    simp [hexp_re]
  have him_f : (∫ x in boxSetND e3 L,
      Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (f x : ℂ)).im =
      ∫ x in boxSetND e3 L, Real.sin ⟪ξ, x⟫ * f x := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_f]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    change (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (f x : ℂ)).im = _
    simp [hexp_im]
  unfold boxFourier3D
  simp only [neg_neg]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.ofReal_re,
      Complex.neg_im, Complex.I_im, Complex.ofReal_im]
    rw [hre_df, him_f, hre_ibp]; ring
  · simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_re,
      Complex.neg_im, Complex.I_im, Complex.ofReal_im]
    rw [him_df, hre_f, him_ibp]; ring

/-- **Uniform Fourier Ball Bound for BOTH `q` AND `curl A` (ZERO `1/‖ξ‖` Blowup!):**
From `HasWeakH1LinMagDtNBound ... δ` for any `C¹` magnetic potential `A` vanishing on `∂Q_L` and
continuous `q`, BOTH `boxFourier3D L q (-ξ)` AND `boxFourier3D L (curl3D A · k) (-ξ)` (`k : Fin 3`)
satisfy the exact exponential Fourier bound
`≤ 2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2)` for ALL `ξ : R3`! -/
theorem linMagSchrodDtN_to_q_and_curl_fourier_bounds {L M_A M_q δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_bdry : ∀ j : Fin 3, VanishesBoxBdryR L (fun x => A x j))
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hδ : 0 ≤ δ)
    (hA_cont : Continuous A)
    (hbd : HasWeakH1LinMagDtNBound hL hMA hMq hA_cont hA_bd hq_cont hq_bd δ)
    (ξ : R3) :
    ‖boxFourier3D L q (-ξ)‖ ≤
      2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) ∧
    ∀ k : Fin 3, ‖boxFourier3D L (fun x => curl3D A x k) (-ξ)‖ ≤
      2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) := by
  have hrhs_nn : 0 ≤ 2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) := by
    positivity
  -- Find ANY unit vector `e0 ⊥ ξ` for the `q` bound:
  have hex_orth : ∃ e0 : R3, ‖e0‖ = 1 ∧ ⟪ξ, e0⟫ = 0 := by
    by_cases h01 : ξ 0 = 0 ∧ ξ 1 = 0
    · refine ⟨b3 0, b3.orthonormal.1 0, ?_⟩
      simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, h01.1]
    · set w : R3 := WithLp.toLp 2 ![-ξ 1, ξ 0, 0]
      have hw_ne : w ≠ 0 := by
        intro hw; apply h01
        have h0 := congrArg (fun z : R3 => z 0) hw
        have h1 := congrArg (fun z : R3 => z 1) hw
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.zero_apply, neg_eq_zero] at h0 h1
        exact ⟨h1, h0⟩
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos),
          inv_mul_cancel₀ hw_pos.ne']
      · rw [inner_smul_right]
        have hiw : ⟪ξ, w⟫ = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [w, dotProduct, Fin.sum_univ_three]; ring
        rw [hiw, mul_zero]
  have hq_bound : ‖boxFourier3D L q (-ξ)‖ ≤
      2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) := by
    obtain ⟨e0, he0, horth0⟩ := hex_orth
    exact (linMagSchrodDtN_parity_fourier_bounds hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      hδ hbd ξ e0 he0 horth0).1
  refine ⟨hq_bound, fun k => ?_⟩
  -- For each component `k`, define `v_k := b_k × ξ` (`⟪ξ, v_k⟫ = 0`, `‖v_k‖ ≤ ‖ξ‖`):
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
  have hv_norm : ‖v‖ ≤ ‖ξ‖ := by
    have hsq : ‖v‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      fin_cases k
      · dsimp only [v]; rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs]; nlinarith [sq_nonneg (ξ 0)]
      · dsimp only [v]; rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs]; nlinarith [sq_nonneg (ξ 1)]
      · dsimp only [v]; rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs]; nlinarith [sq_nonneg (ξ 2)]
    nlinarith [norm_nonneg v, norm_nonneg ξ]
  have hcurl_eq : boxFourier3D L (fun x => curl3D A x k) (-ξ) =
      (-Complex.I) * boxFourier3D L (fun x => ⟪A x, v⟫) (-ξ) := by
    have hlin_bf : ∀ (a b : ℝ) (f g : R3 → ℝ), Continuous f → Continuous g →
        boxFourier3D L (fun x => a * f x + b * g x) (-ξ) =
          (a : ℂ) * boxFourier3D L f (-ξ) + (b : ℂ) * boxFourier3D L g (-ξ) := by
      intro a b f g hf hg
      unfold boxFourier3D
      have hif : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (f x : ℂ))
          (boxSetND e3 L) volume := by
        have hc : Continuous (fun x : R3 =>
            Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (f x : ℂ)) :=
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))).mul (Complex.continuous_ofReal.comp hf)
        exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
          (boxSetND_subset_closedBox3 L)
      have hig : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (g x : ℂ))
          (boxSetND e3 L) volume := by
        have hc : Continuous (fun x : R3 =>
            Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (g x : ℂ)) :=
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))).mul (Complex.continuous_ofReal.comp hg)
        exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
          (boxSetND_subset_closedBox3 L)
      have heq : (fun x : R3 =>
          Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * ((a * f x + b * g x : ℝ) : ℂ)) =
          fun x : R3 => (a : ℂ) * (Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (f x : ℂ)) +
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
  rw [hcurl_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  by_cases hv0 : v = 0
  · have hzero : boxFourier3D L (fun x => ⟪A x, v⟫) (-ξ) = 0 := by
      unfold boxFourier3D; simp [hv0]
    rw [hzero, norm_zero]; exact hrhs_nn
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set e₁ : R3 := ‖v‖⁻¹ • v
    have he₁ : ‖e₁‖ = 1 := by
      dsimp only [e₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    have horth₁ : ⟪ξ, e₁⟫ = 0 := by
      dsimp only [e₁]; rw [inner_smul_right, hv_orth, mul_zero]
    have hscale : boxFourier3D L (fun x => ⟪A x, v⟫) (-ξ) =
        (‖v‖ : ℂ) * boxFourier3D L (fun x => ⟪A x, e₁⟫) (-ξ) := by
      unfold boxFourier3D
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
      have hv_eq : v = ‖v‖ • e₁ := by
        dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      conv_lhs => dsimp only; rw [hv_eq, inner_smul_right]
      push_cast; ring
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos]
    have hstep := (linMagSchrodDtN_parity_fourier_bounds hL hMA hMq hA_cont hA_bd hq_cont hq_bd
      hδ hbd ξ e₁ he₁ horth₁).2
    exact (mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _)).trans hstep

private lemma mag_integral_mul_le_sqrt_mul_sqrt_R3 {f g : R3 → ℝ}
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
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt hBsq

private lemma mag_volume_closedBall_R3_le {r : ℝ} (hr : 0 < r) :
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

private lemma mag_volume_closure_diff_boxSetND_eq_zero {L : ℝ} (hL : 0 < L) :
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
  have hsub_s : boxSetND e3 L ⊆ {x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} :=
    fun x hx k => Set.Ioc_subset_Icc_self (hx k)
  have hle : volume (closure (boxSetND e3 L) \ boxSetND e3 L) ≤
      volume ({x : R3 | ∀ k : Fin 3, ⟪e3 k, x⟫ ∈ Set.Icc (-L / 2) (L / 2)} \ boxSetND e3 L) :=
    measure_mono (Set.sdiff_subset_sdiff_left hclo_sub)
  rw [measure_sdiff hsub_s hX.nullMeasurableSet
      (by rw [volume_boxSetND e3 hL]; exact ENNReal.ofReal_ne_top),
    hvol_icc, volume_boxSetND e3 hL, tsub_self] at hle
  exact le_antisymm hle bot_le

/-- **General Plancherel `H⁻¹(Q_L)` Stability Lemma from a Box Fourier Ball Bound:**
For ANY continuous function `f : R3 → ℝ` with `|f x| ≤ M_f` on `closedBox3 L` whose box Fourier
transform satisfies `‖boxFourier3D L f (-ξ)‖ ≤ ε_R` for all `‖ξ‖ ≤ R_cut` (`R_cut > 0`), and ANY
`C²` test function `φ : R3 → ℝ` vanishing outside `boxSetND e3 L`:
`|∫_{Q_L} f(x) φ(x) dx| ≤ (ε_R * (R_cut / π)^{3/2} + M_f * √(L³) / R_cut) * ‖embH1 L hL φ‖`! -/
theorem h_minus_1_stability_of_boxFourier_ball_bound {L M_f R_cut ε_R : ℝ} (hL : 0 < L)
    (hMf : 0 ≤ M_f) (hR : 0 < R_cut) (hε : 0 ≤ ε_R)
    {f : R3 → ℝ} (hf_cont : Continuous f) (hf_bd : ∀ x ∈ closedBox3 L, |f x| ≤ M_f)
    (hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut → ‖boxFourier3D L f (-ξ)‖ ≤ ε_R)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND e3 L → φ x = 0) :
    |∫ x in boxSetND e3 L, f x * φ x| ≤
      (ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + M_f * Real.sqrt (L ^ 3) / R_cut) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
    have hv := volume_boxSetND e3 hL; rw [hv, ENNReal.toReal_ofReal (by positivity)]
  set fC : R3 → ℂ := (boxSetND e3 L).indicator (fun x => (f x : ℂ))
  set φC : R3 → ℂ := fun x => (φ x : ℂ)
  have hφC_cd : ContDiff ℝ 2 φC := Complex.ofRealCLM.contDiff.comp hφ
  have hφC_supp : ∀ x, x ∉ boxSetND e3 L → φC x = 0 := fun x hx => by
    dsimp only [φC]; rw [hφ_supp x hx]; simp
  have hfC_int : Integrable fC volume :=
    IntegrableOn.integrable_indicator
      (((Complex.continuous_ofReal.comp hf_cont).continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)) hX
  have : IsFiniteMeasure (volume.restrict (boxSetND e3 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_boxSetND e3 hL]; exact ENNReal.ofReal_lt_top⟩
  have hfC_l2 : MemLp fC 2 volume := by
    rw [memLp_indicator_iff_restrict hX.nullMeasurableSet]
    exact MemLp.of_bound (Complex.continuous_ofReal.comp hf_cont).aestronglyMeasurable M_f
      (ae_restrict_of_forall_mem hX fun x hx => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hf_bd x (boxSetND_subset_closedBox3 L hx))
  have hφC_eq_ind : φC = (boxSetND e3 L).indicator φC := funext fun x => by
    by_cases hx : x ∈ boxSetND e3 L
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hφC_supp x hx]
  have hφC_int : Integrable φC volume := by
    rw [hφC_eq_ind]
    exact IntegrableOn.integrable_indicator
      ((hφC_cd.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)) hX
  have hφC_l2 : MemLp φC 2 volume := by
    rw [hφC_eq_ind, memLp_indicator_iff_restrict hX.nullMeasurableSet]
    obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
      hφC_cd.continuous.continuousOn
    exact MemLp.of_bound hφC_cd.continuous.aestronglyMeasurable Mφ
      (ae_restrict_of_forall_mem hX fun x hx => hMφ x (boxSetND_subset_closedBox3 L hx))
  have hfd_supp : ∀ x, x ∉ closure (boxSetND e3 L) → fderiv ℝ φC x = 0 := fun x hx => by
    have hopen : IsOpen (closure (boxSetND e3 L))ᶜ := isClosed_closure.isOpen_compl
    have hev : φC =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := Filter.eventually_of_mem (hopen.mem_nhds hx)
      fun y hy => hφC_supp y (fun hm => hy (subset_closure hm))
    rw [hev.fderiv_eq, fderiv_fun_const]; rfl
  have hfd_cont : Continuous (fderiv ℝ φC) :=
    (hφC_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).continuous
  have hfd_eq_ind : fderiv ℝ φC = (closure (boxSetND e3 L)).indicator (fderiv ℝ φC) :=
    funext fun x => by
      by_cases hx : x ∈ closure (boxSetND e3 L)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hfd_supp x hx]
  have hclo_sub_closed : closure (boxSetND e3 L) ⊆ closedBox3 L :=
    closure_minimal (boxSetND_subset_closedBox3 L) (isCompact_closedBox3 L).isClosed
  have hfd_int : Integrable (fderiv ℝ φC) volume := by
    rw [hfd_eq_ind]
    exact IntegrableOn.integrable_indicator
      ((hfd_cont.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        hclo_sub_closed) isClosed_closure.measurableSet
  have hdj_supp : ∀ (j : Fin 3) (x : R3), x ∉ closure (boxSetND e3 L) →
      dirDeriv e3 j φC x = 0 := fun j x hx => by
    unfold dirDeriv; rw [hfd_supp x hx]; rfl
  have hdj_c : ∀ j : Fin 3, Continuous (dirDeriv e3 j φC) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp hfd_cont
  have hdj_int : ∀ j : Fin 3, Integrable (dirDeriv e3 j φC) volume := fun j => by
    have h1 : dirDeriv e3 j φC = (closure (boxSetND e3 L)).indicator (dirDeriv e3 j φC) :=
      funext fun x => by
        by_cases hx : x ∈ closure (boxSetND e3 L)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hdj_supp j x hx]
    rw [h1]
    exact IntegrableOn.integrable_indicator
      (((hdj_c j).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        hclo_sub_closed) isClosed_closure.measurableSet
  have hdj_l2 : ∀ j : Fin 3, MemLp (dirDeriv e3 j φC) 2 volume := fun j => by
    have h1 : dirDeriv e3 j φC = (closure (boxSetND e3 L)).indicator (dirDeriv e3 j φC) :=
      funext fun x => by
        by_cases hx : x ∈ closure (boxSetND e3 L)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hdj_supp j x hx]
    have hclo_lt : volume (closure (boxSetND e3 L)) < ⊤ :=
      (measure_mono hclo_sub_closed).trans_lt (isCompact_closedBox3 L).measure_lt_top
    have : IsFiniteMeasure (volume.restrict (closure (boxSetND e3 L))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hclo_lt⟩
    rw [h1, memLp_indicator_iff_restrict isClosed_closure.measurableSet.nullMeasurableSet]
    obtain ⟨Md, hMd⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn (hdj_c j).continuousOn
    exact MemLp.of_bound (hdj_c j).aestronglyMeasurable Md
      (ae_restrict_of_forall_mem isClosed_closure.measurableSet fun x hx =>
        hMd x (hclo_sub_closed hx))
  -- Plancherel identity `∫_{Q_L} f φ = ∫_{R3} 𝓕 φC * conj (𝓕 fC)`:
  have hplanch_inner : ((∫ x in boxSetND e3 L, f x * φ x : ℝ) : ℂ) =
      ∫ ζ : R3, 𝓕 φC ζ * starRingEnd ℂ (𝓕 fC ζ) := by
    have hL2 := (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map (hfC_l2.toLp fC) (hφC_l2.toLp φC)
    have hlhs : inner ℂ (hfC_l2.toLp fC) (hφC_l2.toLp φC) =
        ((∫ x in boxSetND e3 L, f x * φ x : ℝ) : ℂ) := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun x => inner ℂ ((hfC_l2.toLp fC : R3 → ℂ) x)
          ((hφC_l2.toLp φC : R3 → ℂ) x)) =ᵐ[volume]
          (boxSetND e3 L).indicator (fun x => ((f x * φ x : ℝ) : ℂ)) := by
        filter_upwards [hfC_l2.coeFn_toLp, hφC_l2.coeFn_toLp] with x h1 h2
        rw [RCLike.inner_apply, h1, h2]
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx]; dsimp only [fC, φC]
          rw [Set.indicator_of_mem hx, Complex.conj_ofReal]; push_cast; ring
        · rw [Set.indicator_of_notMem hx]; dsimp only [fC]
          rw [Set.indicator_of_notMem hx, map_zero, mul_zero]
      rw [integral_congr_ae hae, integral_indicator hX]
      exact (Complex.ofRealCLM.integral_comp_comm
        (((hf_cont.mul hφ.continuous).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)))
    have hrhs : inner ℂ (Lp.fourierTransformₗᵢ R3 ℂ (hfC_l2.toLp fC))
          (Lp.fourierTransformₗᵢ R3 ℂ (hφC_l2.toLp φC)) =
        ∫ ζ : R3, 𝓕 φC ζ * starRingEnd ℂ (𝓕 fC ζ) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [fourier_ae_eq_L2_R3 hfC_int hfC_l2,
        fourier_ae_eq_L2_R3 hφC_int hφC_l2] with ζ h1 h2
      have h1' : ((Lp.fourierTransformₗᵢ R3 ℂ (hfC_l2.toLp fC)) : R3 → ℂ) ζ = 𝓕 fC ζ := h1.symm
      have h2' : ((Lp.fourierTransformₗᵢ R3 ℂ (hφC_l2.toLp φC)) : R3 → ℂ) ζ = 𝓕 φC ζ := h2.symm
      rw [RCLike.inner_apply, h1', h2']
    rw [← hlhs, ← hrhs, hL2]
  have hplanch_norm : ∀ {g : R3 → ℂ}, Integrable g volume → MemLp g 2 volume →
      MemLp (fun ζ => ‖𝓕 g ζ‖) 2 volume ∧ ∫ ζ : R3, ‖𝓕 g ζ‖ ^ 2 = ∫ x : R3, ‖g x‖ ^ 2 := by
    intro g hg1 hg2
    have hFg := fourier_ae_eq_L2_R3 hg1 hg2
    have hFg_l2 : MemLp (𝓕 g) 2 volume := (Lp.memLp _).ae_eq hFg.symm
    refine ⟨hFg_l2.norm, ?_⟩
    have hL2 := congrArg Complex.re ((Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map
      (hg2.toLp g) (hg2.toLp g))
    have hlhs : (inner ℂ (hg2.toLp g) (hg2.toLp g)).re = ∫ x : R3, ‖g x‖ ^ 2 := by
      rw [MeasureTheory.L2.inner_def]
      have hrc := (Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (hg2.toLp g) (hg2.toLp g))).symm
      refine hrc.trans (integral_congr_ae ?_)
      filter_upwards [hg2.coeFn_toLp] with x hx
      change (inner ℂ ((hg2.toLp g : R3 → ℂ) x) ((hg2.toLp g : R3 → ℂ) x)).re = _
      rw [RCLike.inner_apply, hx, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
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
  obtain ⟨hFφ_l2, hFφ_sq⟩ := hplanch_norm hφC_int hφC_l2
  obtain ⟨hFf_l2, hFf_sq⟩ := hplanch_norm hfC_int hfC_l2
  have hFf_eq : ∀ ζ : R3, 𝓕 fC ζ = boxFourier3D L f (-((-2 * Real.pi) • ζ)) := fun ζ => by
    rw [Real.fourier_eq]; unfold boxFourier3D fC
    have hind : (fun x : R3 => Real.fourierChar (-⟪x, ζ⟫) •
        (boxSetND e3 L).indicator (fun y => (f y : ℂ)) x) =
        (boxSetND e3 L).indicator (fun x =>
          Complex.exp (Complex.I * (⟪-(-((-2 * Real.pi) • ζ)), x⟫ : ℂ)) * (f x : ℂ)) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, neg_neg, Circle.smul_def,
            smul_eq_mul, Real.fourierChar_apply]
          congr 1; congr 1; rw [real_inner_smul_left, real_inner_comm x ζ]; push_cast; ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
    rw [hind, integral_indicator hX]
  have hFφ_deriv : ∀ (j : Fin 3) (ζ : R3),
      𝓕 (dirDeriv e3 j φC) ζ = (2 * Real.pi * Complex.I * (ζ j : ℂ)) * 𝓕 φC ζ := fun j ζ => by
    have hcomm : 𝓕 (dirDeriv e3 j φC) ζ = (𝓕 (fderiv ℝ φC) ζ) (e3 j) := by
      rw [Real.fourier_eq, Real.fourier_eq]
      have hint_char : Integrable (fun x => Real.fourierChar (-⟪x, ζ⟫) • fderiv ℝ φC x) volume :=
        hfd_int.norm.mono' (((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
          hfd_int.aestronglyMeasurable) (Eventually.of_forall fun x => by
            change ‖(Real.fourierChar (-⟪x, ζ⟫) : ℂ) • fderiv ℝ φC x‖ ≤ _
            rw [norm_smul, Circle.norm_coe, one_mul])
      have hc := (ContinuousLinearMap.apply ℝ ℂ (e3 j)).integral_comp_comm hint_char
      exact (integral_congr_ae (Eventually.of_forall fun _ => rfl)).trans hc
    rw [hcomm, Real.fourier_fderiv hφC_int (hφC_cd.differentiable (by norm_num)) hfd_int]
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_neg]
    rw [innerSL_apply_apply, show ⟪ζ, e3 j⟫ = ζ j by
      simp [e3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]]; ring
  -- Compare `L²` norms of `φC`, `∇φC`, `fC` to `‖embH1 L hL φ‖` and `M_f √(L³)`:
  set Nφ := ‖embH1 L hL φ (hφ.of_le (by norm_num))‖
  have hNφ_sq : Nφ ^ 2 = ∫ x in boxSetND e3 L, (φ x ^ 2 + ∑ j : Fin 3, gradVec φ x j ^ 2) :=
    h1_norm_sq_embH1 L hL φ (hφ.of_le (by norm_num))
  have hφ_L2_le : ∫ x : R3, ‖φC x‖ ^ 2 ≤ Nφ ^ 2 := by
    have hind : (fun x : R3 => ‖φC x‖ ^ 2) = (boxSetND e3 L).indicator (fun x => φ x ^ 2) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx]; dsimp only [φC]
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · rw [Set.indicator_of_notMem hx, hφC_supp x hx, norm_zero, zero_pow two_ne_zero]
    rw [hind, integral_indicator hX, hNφ_sq]
    have h1 : IntegrableOn (fun x => φ x ^ 2) (boxSetND e3 L) volume :=
      ((hφ.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
    have hgc : Continuous (fun x => φ x ^ 2 + ∑ j : Fin 3, gradVec φ x j ^ 2) :=
      (hφ.continuous.pow 2).add (ms_cont_finset_sum _ fun j _ =>
        (continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) j).pow 2)
    have h2 : IntegrableOn (fun x => φ x ^ 2 + ∑ j : Fin 3, gradVec φ x j ^ 2)
        (boxSetND e3 L) volume :=
      (hgc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    exact setIntegral_mono_on h1 h2 hX fun x _ =>
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hgrad_φ_L2_le : ∑ j : Fin 3, ∫ x : R3, ‖dirDeriv e3 j φC x‖ ^ 2 ≤ Nφ ^ 2 := by
    have hclo_eq : ∀ j : Fin 3, ∫ x : R3, ‖dirDeriv e3 j φC x‖ ^ 2 =
        ∫ x in boxSetND e3 L, gradVec φ x j ^ 2 := fun j => by
      have hae : (fun x : R3 => ‖dirDeriv e3 j φC x‖ ^ 2) =ᵐ[volume]
          (boxSetND e3 L).indicator (fun x => gradVec φ x j ^ 2) := by
        have hzero := mag_volume_closure_diff_boxSetND_eq_zero hL
        have hae_d : ∀ᵐ x ∂volume, x ∉ closure (boxSetND e3 L) \ boxSetND e3 L := by
          rw [ae_iff]; convert hzero using 2; ext x; simp
        filter_upwards [hae_d] with x hx
        by_cases hmem : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hmem]
          have hd : dirDeriv e3 j φC x = (gradVec φ x j : ℂ) := by
            unfold dirDeriv gradVec
            have hfd := Complex.ofRealCLM.hasFDerivAt.comp x
              (hφ.differentiable (by norm_num) x).hasFDerivAt
            change (fderiv ℝ (Complex.ofRealCLM ∘ φ) x) (e3 j) = _
            rw [hfd.fderiv]
            have he : e3 j = EuclideanSpace.single j (1 : ℝ) := by
              ext k
              simp [e3, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
            rw [he]; rfl
          rw [hd, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · rw [Set.indicator_of_notMem hmem, hdj_supp j x (fun hc => hx ⟨hc, hmem⟩),
            norm_zero, zero_pow two_ne_zero]
      rw [integral_congr_ae hae, integral_indicator hX]
    simp_rw [hclo_eq]
    have hgj : ∀ j : Fin 3, Continuous (fun x => gradVec φ x j ^ 2) := fun j =>
      (continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) j).pow 2
    have hgi : ∀ j : Fin 3, IntegrableOn (fun x => gradVec φ x j ^ 2) (boxSetND e3 L) volume :=
      fun j => ((hgj j).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hsum_eq : ∑ j : Fin 3, ∫ x in boxSetND e3 L, gradVec φ x j ^ 2 =
        ∫ x in boxSetND e3 L, ∑ j : Fin 3, gradVec φ x j ^ 2 := by
      have hgi01 : IntegrableOn (fun x => gradVec φ x 0 ^ 2 + gradVec φ x 1 ^ 2)
          (boxSetND e3 L) volume := (hgi 0).add (hgi 1)
      simp_rw [Fin.sum_univ_three]
      rw [← integral_add (hgi 0) (hgi 1), ← integral_add hgi01 (hgi 2)]
    rw [hsum_eq, hNφ_sq]
    have h1 : IntegrableOn (fun x => ∑ j : Fin 3, gradVec φ x j ^ 2) (boxSetND e3 L) volume :=
      ((ms_cont_finset_sum _ fun j _ => hgj j).continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
    have hgc : Continuous (fun x => φ x ^ 2 + ∑ j : Fin 3, gradVec φ x j ^ 2) :=
      (hφ.continuous.pow 2).add (ms_cont_finset_sum _ fun j _ =>
        (continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) j).pow 2)
    have h2 : IntegrableOn (fun x => φ x ^ 2 + ∑ j : Fin 3, gradVec φ x j ^ 2)
        (boxSetND e3 L) volume :=
      (hgc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    exact setIntegral_mono_on h1 h2 hX fun x _ => le_add_of_nonneg_left (sq_nonneg _)
  have hf_L2_le : ∫ x : R3, ‖fC x‖ ^ 2 ≤ (M_f * Real.sqrt (L ^ 3)) ^ 2 := by
    have hind : (fun x : R3 => ‖fC x‖ ^ 2) = (boxSetND e3 L).indicator (fun x => f x ^ 2) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx]; dsimp only [fC]
          rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · rw [Set.indicator_of_notMem hx]; dsimp only [fC]
          rw [Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]
    rw [hind, integral_indicator hX]
    have h1 : IntegrableOn (fun x => f x ^ 2) (boxSetND e3 L) volume :=
      ((hf_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have h2 : IntegrableOn (fun _ : R3 => M_f ^ 2) (boxSetND e3 L) volume :=
      integrableOn_const (by rw [volume_boxSetND e3 hL]; exact ENNReal.ofReal_ne_top)
    have hmono := setIntegral_mono_on h1 h2 hX fun x hx => by
      have hab := hf_bd x (boxSetND_subset_closedBox3 L hx)
      nlinarith [sq_abs (f x), abs_nonneg (f x)]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol] at hmono
    have heq : (M_f * Real.sqrt (L ^ 3)) ^ 2 = L ^ 3 * M_f ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    linarith
  -- Split `∫ ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖` over `B = closedBall 0 (R_cut / (2π))` and `Bᶜ`:
  set B : Set R3 := Metric.closedBall (0 : R3) (R_cut / (2 * Real.pi))
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hprod_int : Integrable (fun ζ : R3 => ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖) volume :=
    hFφ_l2.integrable_mul hFf_l2
  have hbase : |∫ x in boxSetND e3 L, f x * φ x| ≤ ∫ ζ : R3, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖ := by
    calc |∫ x in boxSetND e3 L, f x * φ x|
        = ‖((∫ x in boxSetND e3 L, f x * φ x : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∫ ζ : R3, 𝓕 φC ζ * starRingEnd ℂ (𝓕 fC ζ)‖ := by rw [hplanch_inner]
      _ ≤ ∫ ζ : R3, ‖𝓕 φC ζ * starRingEnd ℂ (𝓕 fC ζ)‖ := norm_integral_le_integral_norm _
      _ = ∫ ζ : R3, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖ := by
            refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
            dsimp only; rw [norm_mul, RCLike.norm_conj]
  have hsplit_freq : ∫ ζ : R3, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖ =
      (∫ ζ in B, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖) + ∫ ζ in Bᶜ, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖ := by
    rw [← integral_add_compl hB_meas hprod_int]
  have hlow_int : ∫ ζ in B, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖ ≤
      ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) * Nφ := by
    have hB_fin : volume B < ⊤ := measure_closedBall_lt_top
    have h1_l2 : MemLp (B.indicator (fun _ : R3 => (1 : ℝ))) 2 volume := by
      rw [memLp_indicator_iff_restrict hB_meas.nullMeasurableSet]
      have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB_fin⟩
      exact memLp_const (1 : ℝ)
    have hcs := mag_integral_mul_le_sqrt_mul_sqrt_R3 h1_l2 hFφ_l2
      (fun ζ => by by_cases h : ζ ∈ B <;> simp [Set.indicator, h]) (fun _ => norm_nonneg _)
    have hlhs_cs : ∫ ζ : R3, B.indicator (fun _ : R3 => (1 : ℝ)) ζ * ‖𝓕 φC ζ‖ =
        ∫ ζ in B, ‖𝓕 φC ζ‖ := by
      have hfun : (fun ζ : R3 => B.indicator (fun _ : R3 => (1 : ℝ)) ζ * ‖𝓕 φC ζ‖) =
          B.indicator (fun ζ => ‖𝓕 φC ζ‖) := funext fun ζ => by
        by_cases h : ζ ∈ B <;> simp [Set.indicator, h]
      rw [hfun, integral_indicator hB_meas]
    have hvol_B : ∫ ζ : R3, (B.indicator (fun _ : R3 => (1 : ℝ)) ζ) ^ 2 = (volume B).toReal := by
      have hfun : (fun ζ : R3 => (B.indicator (fun _ : R3 => (1 : ℝ)) ζ) ^ 2) =
          B.indicator (fun _ => (1 : ℝ)) := funext fun ζ => by
        by_cases h : ζ ∈ B <;> simp [Set.indicator, h]
      rw [hfun, integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [hlhs_cs, hvol_B] at hcs
    have hvol_le : (volume B).toReal ≤ (R_cut / Real.pi) ^ 3 := by
      have h1 := mag_volume_closedBall_R3_le (r := R_cut / (2 * Real.pi)) (by positivity)
      have h2 : 2 * (R_cut / (2 * Real.pi)) = R_cut / Real.pi := by field_simp [Real.pi_pos.ne']
      rwa [h2] at h1
    have hFφ_sqrt : Real.sqrt (∫ ζ : R3, ‖𝓕 φC ζ‖ ^ 2) ≤ Nφ := by
      rw [hFφ_sq]; exact (Real.sqrt_le_sqrt hφ_L2_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hpt_B : ∀ ζ ∈ B, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖ ≤ ε_R * ‖𝓕 φC ζ‖ := fun ζ hζ => by
      rw [hFf_eq ζ]
      have hnorm : ‖(-2 * Real.pi) • ζ‖ ≤ R_cut := by
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        rw [norm_smul, Real.norm_eq_abs, show |-2 * Real.pi| = 2 * Real.pi by
          rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, abs_neg,
            abs_of_pos (by positivity)]]
        have := (le_div_iff₀' (by positivity : 0 < 2 * Real.pi)).mp hζ
        linarith
      have hqle : ‖boxFourier3D L f (-((-2 * Real.pi) • ζ))‖ ≤ ε_R :=
        hlow ((-2 * Real.pi) • ζ) hnorm
      have hm := mul_le_mul_of_nonneg_left hqle (norm_nonneg (𝓕 φC ζ))
      linarith
    have hint_wB : IntegrableOn (fun ζ => ‖𝓕 φC ζ‖) B volume := by
      have h1 : Integrable (fun ζ => B.indicator (fun _ : R3 => (1 : ℝ)) ζ * ‖𝓕 φC ζ‖) volume :=
        h1_l2.integrable_mul hFφ_l2
      have hfun : (fun ζ => B.indicator (fun _ : R3 => (1 : ℝ)) ζ * ‖𝓕 φC ζ‖) =
          B.indicator (fun ζ => ‖𝓕 φC ζ‖) := funext fun ζ => by
        by_cases h : ζ ∈ B <;> simp [Set.indicator, h]
      rw [hfun, integrable_indicator_iff hB_meas] at h1; exact h1
    have hsqrt_pow3 : Real.sqrt ((R_cut / Real.pi) ^ 3) = (R_cut / Real.pi) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (R_cut / Real.pi) 3,
        ← Real.rpow_mul (by positivity)]
      norm_num
    calc ∫ ζ in B, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖
        ≤ ∫ ζ in B, ε_R * ‖𝓕 φC ζ‖ :=
          setIntegral_mono_on hprod_int.integrableOn (hint_wB.const_mul ε_R) hB_meas hpt_B
      _ = ε_R * ∫ ζ in B, ‖𝓕 φC ζ‖ := integral_const_mul _ _
      _ ≤ ε_R * (Real.sqrt (volume B).toReal * Real.sqrt (∫ ζ : R3, ‖𝓕 φC ζ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hε
      _ ≤ ε_R * (Real.sqrt ((R_cut / Real.pi) ^ 3) * Nφ) := by gcongr
      _ = ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) * Nφ := by rw [hsqrt_pow3]; ring
  have hhigh_int : ∫ ζ in Bᶜ, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖ ≤
      (M_f * Real.sqrt (L ^ 3) / R_cut) * Nφ := by
    set g_grad : R3 → ℝ := fun ζ => Real.sqrt (∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2)
    have hgrad_id : ∀ ζ : R3, g_grad ζ = (2 * Real.pi * ‖ζ‖) * ‖𝓕 φC ζ‖ := fun ζ => by
      dsimp only [g_grad]
      have hterm : ∀ j : Fin 3,
          ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2 = (2 * Real.pi) ^ 2 * (ζ j) ^ 2 * ‖𝓕 φC ζ‖ ^ 2 := fun j => by
        rw [hFφ_deriv j ζ, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
      simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
      have hnorm_sq : ∑ j : Fin 3, (ζ j) ^ 2 = ‖ζ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq, show (2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2 * ‖𝓕 φC ζ‖ ^ 2 =
        ((2 * Real.pi * ‖ζ‖) * ‖𝓕 φC ζ‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hji : ∀ j : Fin 3, Integrable (fun ζ : R3 => ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2) volume :=
      fun j => by
        have hj := (hplanch_norm (hdj_int j) (hdj_l2 j)).1
        simpa [Real.norm_eq_abs, sq_abs] using hj.integrable_sq
    have hsum_int :
        Integrable (fun ζ : R3 => ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2) volume := by
      have hrew : (fun ζ : R3 => ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2) =
          fun ζ => ‖𝓕 (dirDeriv e3 0 φC) ζ‖ ^ 2 + ‖𝓕 (dirDeriv e3 1 φC) ζ‖ ^ 2 +
            ‖𝓕 (dirDeriv e3 2 φC) ζ‖ ^ 2 := funext fun ζ => by simp [Fin.sum_univ_three]
      rw [hrew]; exact ((hji 0).add (hji 1)).add (hji 2)
    have hg_l2 : MemLp g_grad 2 volume := by
      have hmeas : AEStronglyMeasurable g_grad volume :=
        Real.continuous_sqrt.comp_aestronglyMeasurable hsum_int.aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
      have heq : (fun ζ => g_grad ζ ^ 2) = fun ζ => ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2 :=
        funext fun ζ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [heq]; exact hsum_int
    have hg_sq_le : ∫ ζ : R3, g_grad ζ ^ 2 ≤ Nφ ^ 2 := by
      have heq : (fun ζ => g_grad ζ ^ 2) = fun ζ => ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2 :=
        funext fun ζ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsum_int_eq : ∫ ζ : R3, ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2 =
          ∑ j : Fin 3, ∫ ζ : R3, ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2 := by
        have hrew : (fun ζ : R3 => ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2) =
            fun ζ => ‖𝓕 (dirDeriv e3 0 φC) ζ‖ ^ 2 + ‖𝓕 (dirDeriv e3 1 φC) ζ‖ ^ 2 +
              ‖𝓕 (dirDeriv e3 2 φC) ζ‖ ^ 2 := funext fun ζ => by simp [Fin.sum_univ_three]
        have hji01 : Integrable
            (fun ζ => ‖𝓕 (dirDeriv e3 0 φC) ζ‖ ^ 2 + ‖𝓕 (dirDeriv e3 1 φC) ζ‖ ^ 2) volume :=
          (hji 0).add (hji 1)
        rw [hrew, integral_add hji01 (hji 2), integral_add (hji 0) (hji 1)]
        simp [Fin.sum_univ_three]
      rw [heq, hsum_int_eq]
      have hpl : ∀ j : Fin 3, ∫ ζ : R3, ‖𝓕 (dirDeriv e3 j φC) ζ‖ ^ 2 =
          ∫ x : R3, ‖dirDeriv e3 j φC x‖ ^ 2 := fun j => (hplanch_norm (hdj_int j) (hdj_l2 j)).2
      simp_rw [hpl]; exact hgrad_φ_L2_le
    have hpt_hi : ∀ ζ ∈ Bᶜ, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖ ≤ (1 / R_cut) * (g_grad ζ * ‖𝓕 fC ζ‖) := by
      intro ζ hζ
      have hgt : R_cut < 2 * Real.pi * ‖ζ‖ := by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hζ
        have := (div_lt_iff₀' (by positivity : 0 < 2 * Real.pi)).mp hζ
        linarith
      rw [hgrad_id ζ]
      have hle : ‖𝓕 φC ζ‖ ≤ (1 / R_cut) * ((2 * Real.pi * ‖ζ‖) * ‖𝓕 φC ζ‖) := by
        have h1 : R_cut * ‖𝓕 φC ζ‖ ≤ (2 * Real.pi * ‖ζ‖) * ‖𝓕 φC ζ‖ :=
          mul_le_mul_of_nonneg_right hgt.le (norm_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hR).le
        have h3 : (1 / R_cut) * (R_cut * ‖𝓕 φC ζ‖) = ‖𝓕 φC ζ‖ := by field_simp [hR.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg (𝓕 fC ζ))
      linarith
    have hgq_int : Integrable (fun ζ => g_grad ζ * ‖𝓕 fC ζ‖) volume := hg_l2.integrable_mul hFf_l2
    have hcs := mag_integral_mul_le_sqrt_mul_sqrt_R3 hg_l2 hFf_l2
      (fun ζ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
    calc ∫ ζ in Bᶜ, ‖𝓕 φC ζ‖ * ‖𝓕 fC ζ‖
        ≤ ∫ ζ in Bᶜ, (1 / R_cut) * (g_grad ζ * ‖𝓕 fC ζ‖) :=
          setIntegral_mono_on hprod_int.integrableOn (hgq_int.const_mul _).integrableOn
            hB_meas.compl hpt_hi
      _ = (1 / R_cut) * ∫ ζ in Bᶜ, g_grad ζ * ‖𝓕 fC ζ‖ := integral_const_mul _ _
      _ ≤ (1 / R_cut) * ∫ ζ : R3, g_grad ζ * ‖𝓕 fC ζ‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hR).le
          exact setIntegral_le_integral hgq_int (Eventually.of_forall fun ζ =>
            mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ ≤ (1 / R_cut) * (Real.sqrt (∫ ζ : R3, g_grad ζ ^ 2) *
            Real.sqrt (∫ ζ : R3, ‖𝓕 fC ζ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (one_div_pos.mpr hR).le
      _ ≤ (1 / R_cut) * (Nφ * (M_f * Real.sqrt (L ^ 3))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (norm_nonneg _))
            (one_div_pos.mpr hR).le
          · exact (Real.sqrt_le_sqrt hg_sq_le).trans_eq (Real.sqrt_sq (norm_nonneg _))
          · rw [hFf_sq]
            exact (Real.sqrt_le_sqrt hf_L2_le).trans_eq (Real.sqrt_sq (by positivity))
      _ = (M_f * Real.sqrt (L ^ 3) / R_cut) * Nφ := by ring
  linarith [hbase, hsplit_freq, hlow_int, hhigh_int]

/-- **Box Fourier Injectivity on `closedBox3 L`:**
Any continuous function `f : R3 → ℝ` whose 3D box Fourier transform `boxFourier3D L f (-ξ)`
vanishes for all `ξ : R3` vanishes **IDENTICALLY** on `closedBox3 L`! -/
theorem eq_zero_on_closedBox3_of_boxFourier_eq_zero {L : ℝ} (hL : 0 < L)
    {f : R3 → ℝ} (hf_cont : Continuous f)
    (hzero : ∀ ξ : R3, boxFourier3D L f (-ξ) = 0) :
    ∀ x ∈ closedBox3 L, f x = 0 := by
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  set fC : R3 → ℂ := (boxSetND e3 L).indicator (fun x => (f x : ℂ))
  have hfC_int : Integrable fC volume :=
    IntegrableOn.integrable_indicator
      (((Complex.continuous_ofReal.comp hf_cont).continuousOn.integrableOn_compact
        (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)) hX
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf_cont.continuousOn
  have : IsFiniteMeasure (volume.restrict (boxSetND e3 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_boxSetND e3 hL]; exact ENNReal.ofReal_lt_top⟩
  have hfC_l2 : MemLp fC 2 volume := by
    rw [memLp_indicator_iff_restrict hX.nullMeasurableSet]
    exact MemLp.of_bound (Complex.continuous_ofReal.comp hf_cont).aestronglyMeasurable Mf
      (ae_restrict_of_forall_mem hX fun x hx => by
        rw [Complex.norm_real]; exact hMf x (boxSetND_subset_closedBox3 L hx))
  have hFf_zero : ∀ ζ : R3, 𝓕 fC ζ = 0 := fun ζ => by
    rw [Real.fourier_eq]
    have hind : (fun x : R3 => Real.fourierChar (-⟪x, ζ⟫) • fC x) =
        (boxSetND e3 L).indicator (fun x =>
          Complex.exp (Complex.I * (⟪(-2 * Real.pi) • ζ, x⟫ : ℂ)) * (f x : ℂ)) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · dsimp only [fC]; rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Circle.smul_def,
            smul_eq_mul, Real.fourierChar_apply]
          congr 1; congr 1; rw [real_inner_smul_left, real_inner_comm x ζ]; push_cast; ring
        · dsimp only [fC]; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
    rw [hind, integral_indicator hX]
    have h0 := hzero ((-2 * Real.pi) • ζ)
    unfold boxFourier3D at h0
    simpa [neg_neg] using h0
  have hint_zero : ∫ x in boxSetND e3 L, f x ^ 2 = 0 := by
    have hL2 := congrArg Complex.re ((Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map
      (hfC_l2.toLp fC) (hfC_l2.toLp fC))
    have hlhs : (inner ℂ (hfC_l2.toLp fC) (hfC_l2.toLp fC)).re = ∫ x in boxSetND e3 L, f x ^ 2 := by
      rw [MeasureTheory.L2.inner_def]
      have hrc := (Complex.reCLM.integral_comp_comm
        (L2.integrable_inner (hfC_l2.toLp fC) (hfC_l2.toLp fC))).symm
      refine hrc.trans ?_
      have hae : (fun x => Complex.reCLM (inner ℂ ((hfC_l2.toLp fC : R3 → ℂ) x)
          ((hfC_l2.toLp fC : R3 → ℂ) x))) =ᵐ[volume]
          (boxSetND e3 L).indicator (fun x => f x ^ 2) := by
        filter_upwards [hfC_l2.coeFn_toLp] with x hx
        rw [Complex.reCLM_apply, RCLike.inner_apply, hx, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        by_cases hm : x ∈ boxSetND e3 L
        · dsimp only [fC]; rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm,
            Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · dsimp only [fC]; rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm,
            norm_zero, zero_pow two_ne_zero]
      rw [integral_congr_ae hae, integral_indicator hX]
    have hrhs : (inner ℂ (Lp.fourierTransformₗᵢ R3 ℂ (hfC_l2.toLp fC))
          (Lp.fourierTransformₗᵢ R3 ℂ (hfC_l2.toLp fC))).re = 0 := by
      rw [MeasureTheory.L2.inner_def]
      have hae : (fun ζ => inner ℂ ((Lp.fourierTransformₗᵢ R3 ℂ (hfC_l2.toLp fC) : R3 → ℂ) ζ)
          ((Lp.fourierTransformₗᵢ R3 ℂ (hfC_l2.toLp fC) : R3 → ℂ) ζ)) =ᵐ[volume]
          fun _ => (0 : ℂ) := by
        filter_upwards [fourier_ae_eq_L2_R3 hfC_int hfC_l2] with ζ hζ
        have hζ' : ((Lp.fourierTransformₗᵢ R3 ℂ (hfC_l2.toLp fC)) : R3 → ℂ) ζ = 0 :=
          hζ.symm.trans (hFf_zero ζ)
        rw [hζ', inner_zero_left]
      rw [integral_congr_ae hae, integral_zero, Complex.zero_re]
    linarith
  have hopen_int : ∀ x ∈ {y : R3 | ∀ k : Fin 3, -L / 2 < ⟪e3 k, y⟫ ∧ ⟪e3 k, y⟫ < L / 2},
      f x = 0 := by
    intro x hx
    set U : Set R3 := {y : R3 | ∀ k : Fin 3, -L / 2 < ⟪e3 k, y⟫ ∧ ⟪e3 k, y⟫ < L / 2}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ k : Fin 3, (fun y : R3 => ⟪e3 k, y⟫) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by
        ext y; simp [U]
      rw [heq]; exact isOpen_iInter_of_finite fun k =>
        isOpen_Ioo.preimage (continuous_const.inner continuous_id)
    have hU_sub : U ⊆ boxSetND e3 L := fun y hy k => ⟨(hy k).1, (hy k).2.le⟩
    by_contra hne
    have hfx_pos : 0 < f x ^ 2 := sq_pos_of_ne_zero hne
    have hcont_sq : Continuous (fun y : R3 => f y ^ 2) := hf_cont.pow 2
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
      (hU_open.inter (isOpen_lt continuous_const hcont_sq)) x
        ⟨hx, by change f x ^ 2 / 2 < f x ^ 2; linarith⟩
    have hvol_pos : 0 < (volume (Metric.ball x δ)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x hδ_pos).ne'
        (measure_ball_lt_top.ne)
    have hmono : ∫ y in Metric.ball x δ, (f x ^ 2 / 2) ≤ ∫ y in boxSetND e3 L, f y ^ 2 := by
      have hsub_b : Metric.ball x δ ⊆ boxSetND e3 L := fun y hy => hU_sub (hball hy).1
      have h1 : IntegrableOn (fun _ : R3 => f x ^ 2 / 2) (Metric.ball x δ) volume :=
        integrableOn_const measure_ball_lt_top.ne
      have h2 : IntegrableOn (fun y => f y ^ 2) (boxSetND e3 L) volume :=
        (hcont_sq.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
          (boxSetND_subset_closedBox3 L)
      calc ∫ y in Metric.ball x δ, (f x ^ 2 / 2)
          ≤ ∫ y in Metric.ball x δ, f y ^ 2 :=
            setIntegral_mono_on h1 (h2.mono_set hsub_b) measurableSet_ball
              fun y hy => (hball hy).2.le
        _ ≤ ∫ y in boxSetND e3 L, f y ^ 2 :=
            setIntegral_mono_set h2 (Eventually.of_forall fun _ => sq_nonneg _)
              (Eventually.of_forall hsub_b)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hint_zero] at hmono
    have hpos : 0 < (volume (Metric.ball x δ)).toReal * (f x ^ 2 / 2) :=
      mul_pos hvol_pos (half_pos hfx_pos)
    linarith
  -- Extend from open cube `U` to `closedBox3 L` via radial contraction `(1 - 1/(n+2)) • x`:
  intro x hx
  have hseq : ∀ n : ℕ, ((1 - 1 / ((n : ℝ) + 2)) • x) ∈
      {y : R3 | ∀ k : Fin 3, -L / 2 < ⟪e3 k, y⟫ ∧ ⟪e3 k, y⟫ < L / 2} := fun n k => by
    have hcoef_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    have hcoef_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hxk : -L / 2 ≤ ⟪e3 k, x⟫ ∧ ⟪e3 k, x⟫ ≤ L / 2 := by
      obtain ⟨c, hc, rfl⟩ := hx
      have hm := hc k (Set.mem_univ k)
      have hbc : ⟪e3 k, boxCoordEquiv b3 c⟫ = c k := by
        have hre : e3.repr (boxCoordEquiv b3 c) = WithLp.toLp 2 c := by
          rw [boxCoordEquiv_apply]; simp [e3, b3]
        have hr := e3.repr_apply_apply (boxCoordEquiv b3 c) k
        rw [← hr, hre]
      rw [hbc]; exact ⟨by linarith [hm.1], hm.2⟩
    rw [inner_smul_right]
    constructor <;> nlinarith [hxk.1, hxk.2, hL]
  have hlim : Tendsto (fun n : ℕ => f ((1 - 1 / ((n : ℝ) + 2)) • x)) atTop (𝓝 (f x)) := by
    have ht : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 ((1 - 0 : ℝ) • x)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_
        dsimp only [Function.comp_def]; push_cast; ring_nf
      exact (tendsto_const_nhds.sub h0).smul_const x
    rw [sub_zero, one_smul] at ht
    exact (hf_cont.tendsto x).comp ht
  have hzero_seq : (fun n : ℕ => f ((1 - 1 / ((n : ℝ) + 2)) • x)) = fun _ => 0 :=
    funext fun n => hopen_int _ (hseq n)
  rw [hzero_seq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Simultaneous Linearized 3D Magnetic Schrödinger Uniqueness (`curl A = 0` AND `q = 0`):**
If the linearized weak `H¹(Q_L; ℂ)` magnetic Dirichlet-to-Neumann derivative `dΛ_{(0,0)}(A, q)`
vanishes identically for a `C¹` magnetic potential `A` vanishing on `∂Q_L` and continuous electric
potential `q`, then BOTH the electric potential `q = 0` AND the magnetic field `curl A = 0` vanish
**IDENTICALLY** on `closedBox3 L` (determining `A` up to `U(1)` gauge and `q` uniquely)! -/
theorem linearized_magSchrod_simultaneous_uniqueness_3D {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_bdry : ∀ j : Fin 3, VanishesBoxBdryR L (fun x => A x j))
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hA_cont : Continuous A)
    (hzero : ∀ g h : H1CBox3 L,
      linMagSchrodDtN hL hMA hMq hA_cont hA_bd hq_cont hq_bd g h = 0) :
    (∀ x ∈ closedBox3 L, q x = 0) ∧
    (∀ k : Fin 3, ∀ x ∈ closedBox3 L, curl3D A x k = 0) := by
  have hbd0 : HasWeakH1LinMagDtNBound hL hMA hMq hA_cont hA_bd hq_cont hq_bd 0 := fun g h => by
    rw [hzero g h]; simp
  have hfq : ∀ ξ : R3, boxFourier3D L q (-ξ) = 0 := fun ξ => by
    have h := (linMagSchrodDtN_to_q_and_curl_fourier_bounds hL hMA hMq hA_c1 hA_bdry hA_bd
      hq_cont hq_bd le_rfl hA_cont hbd0 ξ).1
    simp only [mul_zero, zero_mul] at h
    exact norm_le_zero_iff.mp h
  have hfcurl : ∀ (k : Fin 3) (ξ : R3), boxFourier3D L (fun x => curl3D A x k) (-ξ) = 0 :=
    fun k ξ => by
      have h := (linMagSchrodDtN_to_q_and_curl_fourier_bounds hL hMA hMq hA_c1 hA_bdry hA_bd
        hq_cont hq_bd le_rfl hA_cont hbd0 ξ).2 k
      simp only [mul_zero, zero_mul] at h
      exact norm_le_zero_iff.mp h
  have hcurl_cont : ∀ k : Fin 3, Continuous (fun x => curl3D A x k) := fun k => by
    fin_cases k
    · exact (continuous_dirDerivR b3 1 (hA_c1 2)).sub (continuous_dirDerivR b3 2 (hA_c1 1))
    · exact (continuous_dirDerivR b3 2 (hA_c1 0)).sub (continuous_dirDerivR b3 0 (hA_c1 2))
    · exact (continuous_dirDerivR b3 0 (hA_c1 1)).sub (continuous_dirDerivR b3 1 (hA_c1 0))
  exact ⟨eq_zero_on_closedBox3_of_boxFourier_eq_zero hL hq_cont hfq,
    fun k => eq_zero_on_closedBox3_of_boxFourier_eq_zero hL (hcurl_cont k) (hfcurl k)⟩

/-- **Simultaneous Explicit `O((log(1/δ))⁻¹)` Logarithmic `H⁻¹(Q_L)` Stability for BOTH `curl A`
AND `q` from Realizable Weak `H¹` Linearized Magnetic DtN Data:**
For ANY `0 < δ ≤ 1 / 4`, if `‖dΛ_{(0,0)}(A, q)‖_{H¹ → (H¹)*} ≤ δ`, then for EVERY `C²` test
function `φ` supported in `Q_L`, BOTH `|∫_{Q_L} q φ|` AND EVERY magnetic field component
`|∫_{Q_L} (curl A)_k φ|` are bounded by **`C(L, M_q, M_B) * (log(1/δ))⁻¹ * ‖φ‖_{H¹}`**! -/
theorem linearized_magSchrod_simultaneous_log_stability_3D {L M_A M_q M_B δ : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hMB : 0 ≤ M_B)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_bdry : ∀ j : Fin 3, VanishesBoxBdryR L (fun x => A x j))
    (hA_bd : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    (hcurl_bd : ∀ (k : Fin 3) (x : R3), x ∈ closedBox3 L → |curl3D A x k| ≤ M_B)
    {q : R3 → ℝ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (hA_cont : Continuous A)
    (hbd : HasWeakH1LinMagDtNBound hL hMA hMq hA_cont hA_bd hq_cont hq_bd δ)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND e3 L → φ x = 0) :
    let K_mag : ℝ :=
      7680 * L ^ 3 * (1 + 1 / (2 * (Real.sqrt 3 * L) ^ 2)) /
        (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ) +
        Real.sqrt 3 * L * Real.sqrt (L ^ 3)
    |∫ x in boxSetND e3 L, q x * φ x| ≤
      (K_mag * (1 + M_q)) * (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ ∧
    ∀ k : Fin 3, |∫ x in boxSetND e3 L, curl3D A x k * φ x| ≤
      (K_mag * (1 + M_B)) * (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro K_mag
  set t : ℝ := Real.log (1 / δ)
  have ht_ge_one : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have hlog : Real.log (Real.exp 1) ≤ Real.log (1 / δ) :=
      Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
    simpa [t] using hlog
  have ht_pos : 0 < t := by linarith
  set R_cut : ℝ := t / (Real.sqrt 3 * L)
  have hR_pos : 0 < R_cut := by dsimp only [R_cut]; positivity
  set ε_R : ℝ := 2 * δ * L ^ 3 * (1 + R_cut ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * R_cut / 2)
  have hε_nn : 0 ≤ ε_R := by dsimp only [ε_R]; positivity
  have hball_bound : ∀ {f : R3 → ℝ} (hf_cont : Continuous f) (M_f : ℝ) (hMf : 0 ≤ M_f)
      (hf_bd : ∀ x ∈ closedBox3 L, |f x| ≤ M_f)
      (hfb : ∀ ξ : R3, ‖boxFourier3D L f (-ξ)‖ ≤
        2 * δ * L ^ 3 * (1 + ‖ξ‖ ^ 2 / 2) * Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2)),
      |∫ x in boxSetND e3 L, f x * φ x| ≤
        (K_mag * (1 + M_f)) * t⁻¹ * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
    intro f hf_cont M_f hMf hf_bd hfb
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut → ‖boxFourier3D L f (-ξ)‖ ≤ ε_R := fun ξ hξ => by
      refine (hfb ξ).trans ?_
      dsimp only [ε_R]
      have hsq : ‖ξ‖ ^ 2 ≤ R_cut ^ 2 := by nlinarith [norm_nonneg ξ]
      have hexp : Real.exp (Real.sqrt 3 * L * ‖ξ‖ / 2) ≤ Real.exp (Real.sqrt 3 * L * R_cut / 2) :=
        Real.exp_le_exp.mpr (by
          have h1 : 0 ≤ Real.sqrt 3 * L / 2 := by positivity
          have h2 := mul_le_mul_of_nonneg_left hξ h1
          linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hexp
        (Real.exp_pos _).le (by positivity)
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL hMf hR_pos hε_nn hf_cont hf_bd
      hlow hφ hφ_supp
    -- Bound `ε_R * (R_cut / π)^{3/2}` by `7680 * ... * t⁻¹`:
    have hexp_cancel : δ * Real.exp (Real.sqrt 3 * L * R_cut / 2) = Real.exp (-t / 2) := by
      have harg : Real.sqrt 3 * L * R_cut / 2 = t / 2 := by
        dsimp only [R_cut]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne', hL.ne']
      rw [harg]
      have hδ_eq : δ = Real.exp (-t) := by
        dsimp only [t]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
      rw [hδ_eq, ← Real.exp_add]; congr 1; ring
    have ht_decay : t ^ (7 / 2 : ℝ) * Real.exp (-t / 2) ≤ 3840 * t⁻¹ := by
      have ht5 : (t / 2) ^ 5 / 120 ≤ Real.exp (t / 2) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ t / 2) 6
        have h5 : (t / 2) ^ 5 / (Nat.factorial 5 : ℝ) ≤
            ∑ i ∈ Finset.range 6, (t / 2) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ => (t / 2) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num))
        have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num
        linarith
      have hexp_inv : Real.exp (-t / 2) ≤ 3840 / t ^ 5 := by
        have hpos5 : 0 < (t / 2) ^ 5 / 120 := by positivity
        rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg]
        have hinv := inv_anti₀ hpos5 ht5
        refine hinv.trans_eq ?_
        field_simp [ht_pos.ne']; ring
      have ht_pow : t ^ (7 / 2 : ℝ) ≤ t ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge_one (by norm_num)
      have ht4 : t ^ (4 : ℝ) = t ^ 4 := by norm_cast
      calc t ^ (7 / 2 : ℝ) * Real.exp (-t / 2)
          ≤ t ^ 4 * (3840 / t ^ 5) :=
            mul_le_mul (ht_pow.trans_eq ht4) hexp_inv (Real.exp_pos _).le (by positivity)
        _ = 3840 * t⁻¹ := by field_simp [ht_pos.ne']
    have hterm1 : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
        (7680 * L ^ 3 * (1 + 1 / (2 * (Real.sqrt 3 * L) ^ 2)) /
          (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ)) * t⁻¹ := by
      have h1 : 1 + R_cut ^ 2 / 2 ≤ (1 + 1 / (2 * (Real.sqrt 3 * L) ^ 2)) * t ^ 2 := by
        have hR2 : R_cut ^ 2 / 2 = (1 / (2 * (Real.sqrt 3 * L) ^ 2)) * t ^ 2 := by
          dsimp only [R_cut]; ring
        have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
        rw [hR2]; nlinarith
      have hRpi : (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
          t ^ (3 / 2 : ℝ) / (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ) := by
        have harg : R_cut / Real.pi = t / (Real.sqrt 3 * Real.pi * L) := by
          dsimp only [R_cut]; field_simp [Real.pi_pos.ne', hL.ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        rw [harg, Real.div_rpow ht_pos.le (by positivity)]
      have ht72 : t ^ 2 * t ^ (3 / 2 : ℝ) = t ^ (7 / 2 : ℝ) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; norm_num
      have hε_eq : ε_R = 2 * L ^ 3 * (1 + R_cut ^ 2 / 2) * Real.exp (-t / 2) := by
        dsimp only [ε_R]; linear_combination 2 * L ^ 3 * (1 + R_cut ^ 2 / 2) * hexp_cancel
      rw [hε_eq, hRpi]
      calc 2 * L ^ 3 * (1 + R_cut ^ 2 / 2) * Real.exp (-t / 2) *
            (t ^ (3 / 2 : ℝ) / (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ))
          ≤ 2 * L ^ 3 * ((1 + 1 / (2 * (Real.sqrt 3 * L) ^ 2)) * t ^ 2) * Real.exp (-t / 2) *
            (t ^ (3 / 2 : ℝ) / (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ)) := by gcongr
        _ = (2 * L ^ 3 * (1 + 1 / (2 * (Real.sqrt 3 * L) ^ 2)) /
              (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ)) *
            ((t ^ 2 * t ^ (3 / 2 : ℝ)) * Real.exp (-t / 2)) := by ring
        _ = (2 * L ^ 3 * (1 + 1 / (2 * (Real.sqrt 3 * L) ^ 2)) /
              (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ)) *
            (t ^ (7 / 2 : ℝ) * Real.exp (-t / 2)) := by rw [ht72]
        _ ≤ (2 * L ^ 3 * (1 + 1 / (2 * (Real.sqrt 3 * L) ^ 2)) /
              (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ)) * (3840 * t⁻¹) :=
            mul_le_mul_of_nonneg_left ht_decay (by positivity)
        _ = (7680 * L ^ 3 * (1 + 1 / (2 * (Real.sqrt 3 * L) ^ 2)) /
              (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ)) * t⁻¹ := by ring
    have hterm2 : M_f * Real.sqrt (L ^ 3) / R_cut =
        (Real.sqrt 3 * L * Real.sqrt (L ^ 3) * M_f) * t⁻¹ := by
      dsimp only [R_cut]; field_simp [ht_pos.ne', hL.ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    have hcomb : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + M_f * Real.sqrt (L ^ 3) / R_cut ≤
        K_mag * (1 + M_f) * t⁻¹ := by
      rw [hterm2]
      set A1 : ℝ := 7680 * L ^ 3 * (1 + 1 / (2 * (Real.sqrt 3 * L) ^ 2)) /
        (Real.sqrt 3 * Real.pi * L) ^ (3 / 2 : ℝ)
      set A2 : ℝ := Real.sqrt 3 * L * Real.sqrt (L ^ 3)
      have hA1 : 0 ≤ A1 := by dsimp only [A1]; positivity
      have hA2 : 0 ≤ A2 := by dsimp only [A2]; positivity
      have hK : K_mag = A1 + A2 := rfl
      rw [hK]
      nlinarith [hterm1, inv_pos.mpr ht_pos, mul_nonneg hA1 hMf,
        mul_nonneg hA2 (inv_pos.mpr ht_pos).le]
    exact hstab.trans (mul_le_mul_of_nonneg_right hcomb (norm_nonneg _))
  have hcurl_cont : ∀ k : Fin 3, Continuous (fun x => curl3D A x k) := fun k => by
    fin_cases k
    · exact (continuous_dirDerivR b3 1 (hA_c1 2)).sub (continuous_dirDerivR b3 2 (hA_c1 1))
    · exact (continuous_dirDerivR b3 2 (hA_c1 0)).sub (continuous_dirDerivR b3 0 (hA_c1 2))
    · exact (continuous_dirDerivR b3 0 (hA_c1 1)).sub (continuous_dirDerivR b3 1 (hA_c1 0))
  refine ⟨hball_bound hq_cont M_q hMq hq_bd fun ξ =>
      (linMagSchrodDtN_to_q_and_curl_fourier_bounds hL hMA hMq hA_c1 hA_bdry hA_bd hq_cont hq_bd
        hδ_pos.le hA_cont hbd ξ).1,
    fun k => hball_bound (hcurl_cont k) M_B hMB (hcurl_bd k) fun ξ =>
      (linMagSchrodDtN_to_q_and_curl_fourier_bounds hL hMA hMq hA_c1 hA_bdry hA_bd hq_cont hq_bd
        hδ_pos.le hA_cont hbd ξ).2 k⟩

end SimultaneousCurlElectricRecovery

end MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
