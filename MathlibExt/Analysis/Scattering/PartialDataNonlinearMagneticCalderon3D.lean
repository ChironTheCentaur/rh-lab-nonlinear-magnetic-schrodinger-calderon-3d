/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Local Partial-Data Nonlinear 3D Magnetic Schrödinger Calderón (Isakov Flat-Face Reflection)

Formalizes **Track D Rung 6**: local partial-data uniqueness for the **full nonlinear 3D magnetic
Schrödinger Calderón inverse problem** `L_{A,q} u = (-i∇ + A)² u + q u` on the cube
`Q_L = (-L/2, L/2]³` directly in the realizable weak Sobolev energy space `H¹(Q_L; ℂ)`, where
**both** Dirichlet inputs `g` and Neumann test measurements `φ` are restricted strictly to the
accessible boundary `Γ = ∂Q_L \ Γ₀` (vanishing identically on the inaccessible flat face
`Γ₀ = {x ∈ ∂Q_L | x 0 = L/2}`):

1. **Section 1 (`IsakovReflectionMag1Form3D`):**
   - `VanishesPosFace0 L g` and `HasEqualWeakH1IsakovMagDtN` (true local partial-data equality on
     `Γ × Γ`, with zero Dirichlet input and zero Neumann measurement on `Γ₀`).
   - Exact isometric reflection `reflect0Lin : R3 ≃ₗᵢ[ℝ] R3` across `{y 0 = 0}`, shift
     `reflect0Shift L = (L/2, 0, 0)`, and the smooth 1-form pullback extension
     `shiftedPullbackA L A y = A (y + c₀) + reflect0Lin (A (reflect0Lin y + c₀))` and even
     potential extension `shiftedEvenQ L q y = q (y + c₀) + q (reflect0Lin y + c₀)` on the doubled
     cube `Q_{2L}`, preserving `C²` regularity, `L^∞`/derivative bounds, `R₀`-equivariance, and
     agreeing identically with `(A, q)` and `curl3D A` on the left half `Q_L - c₀`.
2. **Section 2 (`IsakovOddReflectedQuasimode3D`):**
   - Odd-reflected test functions `oddReflectedFun L u x = u (x - c₀) - u (R₀ (x - c₀))`
     automatically satisfying `VanishesPosFace0 L (oddReflectedFun L u)`.
   - Exact `R₀`-covariance `magSchrodOpC_comp_reflect0Lin` of the magnetic Schrödinger PDE operator
     and `L²` residual bound `oddReflectedFun_L2_residual_le`.
   - Exact 4-term decomposition of the `Q_L` magnetic Alessandrini integral for `(u₁^odd, u₂^odd)`
     into the **exact doubled-cube `Q_{2L}` full-data Alessandrini integral** for
     `(shiftedPullbackA, shiftedEvenQ)` minus the two oscillatory cross terms.
3. **Section 3 (`IsakovFrameAndCrossCancellation3D`):**
   - Explicit Isakov orthonormal frame `isakovMagBasis3D hperp` (and sign-flipped partner
     `isakovMagBasisFlip3D hperp`) with `⟪ξ, B 0⟫ = ⟪ξ, B 1⟫ = 0`, `(B 1) 0 = 0` (exact real
     exponential cancellation `exp(±β ⟪B 1, y - R₀ y⟫) = 1` in both cross terms!), and
     `(B 0) 0 = √(ξ₁² + ξ₂²) / ‖ξ‖ > 0`.
   - Universal Riemann–Lebesgue cross-term killer `tendsto_box3_oscillatory_x0_zero` via Mathlib's
     `tendsto_integral_exp_inner_smul_cocompact`.
4. **Section 4 (`IsakovPartialDataMagUniqueness3D`):**
   - `isakov_partial_data_sun_integral_eq_zero`: doubled-box Sun integral vanishes for both
     `isakovMagBasis3D` and `isakovMagBasisFlip3D` at every `ξ` with `ξ₁² + ξ₂² ≠ 0`.
   - `isakov_partial_data_magField_recovery_3D`: recovers `curl3D A₁ = curl3D A₂` everywhere on
     `closedBox3 L` AND constructs a `C²` gauge potential `φ` vanishing on `∂Q_L` with
     `A₂ = A₁ + ∇φ` from local partial data on `Γ × Γ` alone.
   - `isakov_partial_data_full_magSchrod_uniqueness_3D`: combines magnetic field recovery, `U(1)`
     gauge reduction on `Γ × Γ`, and odd-reflected `polarCauchy3D` CGOs (with `ψ₁ + ψ₂ = 0` and
     zero Fourier-norm smallness hypothesis on `A₁`) to recover **both** `curl3D A₁ = curl3D A₂`
     and `q₁ = q₂` everywhere on `closedBox3 L` from local partial data on `Γ × Γ`!
5. **Section 5 (`ConcreteIsakovPartialDataMagWitness3D`):**
   - Non-vacuous concrete witness with nonzero magnetic field `curl3D A₂ ≠ 0` and nonzero electric
     potential `q₂ ≠ 0` supported inside `Q_L`, distinguished from `(0, 0)` by local partial-data
     weak `H¹` magnetic DtN measurements on `Γ × Γ` alone.
-/

@[expose] public section

noncomputable section

private lemma isakov_cont_finset_sum {α β γ : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset γ) {f : γ → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
        funext fun x => Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

namespace MathlibExt.Analysis.Scattering.PartialDataNonlinearMagneticCalderon3D

open MeasureTheory Filter Topology Real _root_.Complex Laplacian
open scoped BigOperators RealInnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann hiding mkR3 boxFourier3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D
open MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D

/-! ## Section 1: Local Partial-Data Weak `H¹` Magnetic DtN & Smooth 1-Form Reflection -/

section IsakovReflectionMag1Form3D

private lemma isakov_inner_e3_left (j : Fin 3) (x : R3) : ⟪e3 j, x⟫ = x j := by
  simp [e3, EuclideanSpace.inner_single_left]

private lemma isakov_inner_e3_right (j : Fin 3) (x : R3) : ⟪x, e3 j⟫ = x j := by
  rw [real_inner_comm]; exact isakov_inner_e3_left j x

private lemma isakov_mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (j : Fin 3) :
    -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  rcases hx with ⟨y, hy, rfl⟩
  have hj := hy j trivial
  have hcoord : (boxCoordEquiv b3 y) j = y j := by
    rw [boxCoordEquiv_apply]
    have h := b3.repr_apply_apply (b3.repr.symm (WithLp.toLp 2 y)) j
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    simpa [b3, EuclideanSpace.basisFun_inner, EuclideanSpace.inner_single_left] using h.symm
  rw [hcoord]; exact hj

private lemma isakov_mem_closedBox3_of_abs_le {L : ℝ} {x : R3}
    (hx : ∀ i : Fin 3, |x i| ≤ L / 2) : x ∈ closedBox3 L := by
  refine ⟨fun i => x i, fun i _ =>
    ⟨by linarith [(abs_le.mp (hx i)).1], (abs_le.mp (hx i)).2⟩, ?_⟩
  apply b3.repr.injective; ext i
  simp [boxCoordEquiv, b3]

private lemma isakov_mkR3_0 (x y z : ℝ) : mkR3 x y z 0 = x := rfl
private lemma isakov_mkR3_1 (x y z : ℝ) : mkR3 x y z 1 = y := rfl
private lemma isakov_mkR3_2 (x y z : ℝ) : mkR3 x y z 2 = z := rfl

private lemma isakov_dirDeriv_ofReal (k : Fin 3) {f : R3 → ℝ}
    (hf : Differentiable ℝ f) (x : R3) :
    dirDeriv e3 k (fun z => (f z : ℂ)) x = (dirDerivR e3 k f x : ℂ) := by
  unfold dirDeriv dirDerivR
  have hd := (hf x).hasFDerivAt
  change (fderiv ℝ (⇑Complex.ofRealCLM ∘ f) x) (e3 k) = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x hd).fderiv]
  rfl

private lemma isakov_embH1_congr {L : ℝ} (hL : 0 < L) {u v : R3 → ℝ} (huv : u = v)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    embH1 L hL u hu = embH1 L hL v hv := by
  subst huv; rfl

/-- Vanishing on the inaccessible flat face `Γ₀ = {x ∈ ∂Q_L | x 0 = L / 2}`. -/
def VanishesPosFace0 (L : ℝ) (g : R3 → ℂ) : Prop :=
  ∀ x : R3, x 0 = L / 2 → g x = 0

/-- Local partial-data equality of weak `H¹(Q_L; ℂ)` magnetic Schrödinger DtN pairings on
`Γ × Γ`, where `Γ = ∂Q_L \ Γ₀`: equality is required ONLY for `C²` complex boundary traces
`g, φ : R3 → ℂ` BOTH vanishing on the inaccessible flat face `Γ₀ = {x 0 = L / 2}`. -/
def HasEqualWeakH1IsakovMagDtN
    {L M_A1 M_A2 M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1)
    (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q)
    (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x)
    (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2)
    (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2) : Prop :=
  ∀ (w₁ w₂ : R3 → ℂ) (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂),
    VanishesPosFace0 L w₁ → VanishesPosFace0 L w₂ →
    let g := embH1Mag L hL (fun x => (w₁ x).re) (fun x => (w₁ x).im)
      ((Complex.reCLM.contDiff.comp hw₁).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw₁).of_le (by norm_num))
    let h := embH1Mag L hL (fun x => (w₂ x).re) (fun x => (w₂ x).im)
      ((Complex.reCLM.contDiff.comp hw₂).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw₂).of_le (by norm_num))
    weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h

/-- Linear reflection across the plane `{y 0 = 0}`: `(y₀, y₁, y₂) ↦ (-y₀, y₁, y₂)`. -/
def reflect0LinFun (y : R3) : R3 :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then -y 0 else y i)

lemma reflect0LinFun_apply (y : R3) (i : Fin 3) :
    reflect0LinFun y i = if i = 0 then -y 0 else y i := rfl

lemma reflect0LinFun_apply_0 (y : R3) : reflect0LinFun y 0 = -y 0 := rfl
lemma reflect0LinFun_apply_1 (y : R3) : reflect0LinFun y 1 = y 1 := rfl
lemma reflect0LinFun_apply_2 (y : R3) : reflect0LinFun y 2 = y 2 := rfl

lemma reflect0LinFun_involutive (y : R3) : reflect0LinFun (reflect0LinFun y) = y := by
  ext i
  fin_cases i <;> simp [reflect0LinFun_apply]

lemma reflect0LinFun_norm (y : R3) : ‖reflect0LinFun y‖ = ‖y‖ := by
  have hsq : ‖reflect0LinFun y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [reflect0LinFun_apply_0, reflect0LinFun_apply_1, reflect0LinFun_apply_2]
  nlinarith [norm_nonneg (reflect0LinFun y), norm_nonneg y]

/-- Linear isometric reflection `reflect0Lin : R3 ≃ₗᵢ[ℝ] R3` across `{y 0 = 0}`. -/
def reflect0Lin : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.ofBounds
    { toFun := reflect0LinFun
      invFun := reflect0LinFun
      left_inv := reflect0LinFun_involutive
      right_inv := reflect0LinFun_involutive
      map_add' := fun x y => by ext i; fin_cases i <;> simp [reflect0LinFun_apply]; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [reflect0LinFun_apply] }
    (fun y => by simp [reflect0LinFun_norm])
    (fun y => by simp [reflect0LinFun_norm])

lemma reflect0Lin_apply (y : R3) (i : Fin 3) :
    reflect0Lin y i = if i = 0 then -y 0 else y i := rfl

lemma reflect0Lin_apply_0 (y : R3) : reflect0Lin y 0 = -y 0 := rfl
lemma reflect0Lin_apply_1 (y : R3) : reflect0Lin y 1 = y 1 := rfl
lemma reflect0Lin_apply_2 (y : R3) : reflect0Lin y 2 = y 2 := rfl

lemma reflect0Lin_involutive (y : R3) : reflect0Lin (reflect0Lin y) = y :=
  reflect0LinFun_involutive y

lemma reflect0Lin_e3 (j : Fin 3) :
    reflect0Lin (e3 j) = if j = 0 then -(e3 0) else e3 j := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [reflect0Lin_apply, e3, EuclideanSpace.basisFun_apply]

lemma inner_reflect0Lin (x y : R3) : ⟪reflect0Lin x, reflect0Lin y⟫ = ⟪x, y⟫ :=
  reflect0Lin.inner_map_map x y

lemma inner_reflect0Lin_left (x y : R3) : ⟪reflect0Lin x, y⟫ = ⟪x, reflect0Lin y⟫ := by
  calc ⟪reflect0Lin x, y⟫
      = ⟪reflect0Lin (reflect0Lin x), reflect0Lin y⟫ := (inner_reflect0Lin _ _).symm
    _ = ⟪x, reflect0Lin y⟫ := by rw [reflect0Lin_involutive]

lemma measurePreserving_reflect0Lin : MeasurePreserving reflect0Lin volume volume :=
  reflect0Lin.measurePreserving

/-- Shift vector `c₀ = (L / 2) • e₃ 0` moving the inaccessible face `{x 0 = L / 2}` to `{y 0 = 0}`.
-/
def reflect0Shift (L : ℝ) : R3 := (L / 2) • e3 0

lemma reflect0Shift_apply_0 (L : ℝ) : reflect0Shift L 0 = L / 2 := by
  simp [reflect0Shift, e3, EuclideanSpace.basisFun_apply]

lemma reflect0Shift_apply_1 (L : ℝ) : reflect0Shift L 1 = 0 := by
  simp [reflect0Shift, e3, EuclideanSpace.basisFun_apply]

lemma reflect0Shift_apply_2 (L : ℝ) : reflect0Shift L 2 = 0 := by
  simp [reflect0Shift, e3, EuclideanSpace.basisFun_apply]

/-- Continuous function vanishing outside `boxSetND e3 L` also vanishes whenever `x 0 ≥ L / 2`
(including on the inaccessible face `{x 0 = L / 2}`). -/
lemma eq_zero_of_coord0_ge {E : Type*} [NormedAddCommGroup E] {L : ℝ} (_hL : 0 < L)
    {f : R3 → E} (hf_c : Continuous f) (hf_supp : ∀ x, x ∉ boxSetND e3 L → f x = 0)
    {x : R3} (hx : L / 2 ≤ x 0) : f x = 0 := by
  by_cases hgt : L / 2 < x 0
  · apply hf_supp
    intro hmem
    have h0 := hmem 0
    rw [isakov_inner_e3_left 0 x] at h0
    linarith [h0.2]
  · have heq : x 0 = L / 2 := le_antisymm (not_lt.mp hgt) hx
    have htend : Tendsto (fun n : ℕ => x + ((1 : ℝ) / (n + 1 : ℕ)) • e3 0) atTop (𝓝 x) := by
      have h0 : Tendsto (fun n : ℕ => ((1 : ℝ) / (n + 1 : ℕ)) • e3 0) atTop (𝓝 (0 : R3)) := by
        simpa [zero_smul] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 0)
      simpa using tendsto_const_nhds.add h0
    have hftend : Tendsto (fun n : ℕ => f (x + ((1 : ℝ) / (n + 1 : ℕ)) • e3 0)) atTop (𝓝 (f x)) :=
      (hf_c.tendsto x).comp htend
    have hzero : (fun n : ℕ => f (x + ((1 : ℝ) / (n + 1 : ℕ)) • e3 0)) = fun _ => 0 := by
      funext n
      apply hf_supp
      intro hmem
      have h0 := hmem 0
      rw [isakov_inner_e3_left 0] at h0
      have hcoord : (x + ((1 : ℝ) / (n + 1 : ℕ)) • e3 0) 0 = x 0 + 1 / (n + 1 : ℕ) := by
        simp [e3, EuclideanSpace.basisFun_apply]
      rw [hcoord] at h0
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℕ) := by positivity
      linarith [h0.2]
    rw [hzero] at hftend
    exact tendsto_nhds_unique hftend tendsto_const_nhds

/-- Continuous function vanishing outside `boxSetND e3 L` also vanishes whenever `x 0 ≤ -L / 2`. -/
lemma eq_zero_of_coord0_le {E : Type*} [NormedAddCommGroup E] {L : ℝ}
    {f : R3 → E} (hf_supp : ∀ x, x ∉ boxSetND e3 L → f x = 0)
    {x : R3} (hx : x 0 ≤ -L / 2) : f x = 0 := by
  apply hf_supp
  intro hmem
  have h0 := hmem 0
  rw [isakov_inner_e3_left 0 x] at h0
  linarith [h0.1]

/-- Shifted smooth 1-form pullback reflection of a magnetic vector potential `A` across
`Γ₀ = {x 0 = L / 2}` onto the doubled cube `Q_{2L}`:
`shiftedPullbackA L A y = A (y + c₀) + reflect0Lin (A (reflect0Lin y + c₀))`. -/
def shiftedPullbackA (L : ℝ) (A : R3 → EuclideanSpace ℝ (Fin 3)) (y : R3) :
    EuclideanSpace ℝ (Fin 3) :=
  A (y + reflect0Shift L) + reflect0Lin (A (reflect0Lin y + reflect0Shift L))

/-- Shifted smooth even reflection of an electric potential `q` across `Γ₀ = {x 0 = L / 2}`
onto the doubled cube `Q_{2L}`. -/
def shiftedEvenQ (L : ℝ) (q : R3 → ℝ) (y : R3) : ℝ :=
  q (y + reflect0Shift L) + q (reflect0Lin y + reflect0Shift L)

lemma shiftedPullbackA_reflect0Lin (L : ℝ) (A : R3 → EuclideanSpace ℝ (Fin 3)) (y : R3) :
    shiftedPullbackA L A (reflect0Lin y) = reflect0Lin (shiftedPullbackA L A y) := by
  simp only [shiftedPullbackA, reflect0Lin_involutive, map_add]
  exact add_comm _ _

lemma shiftedEvenQ_reflect0Lin (L : ℝ) (q : R3 → ℝ) (y : R3) :
    shiftedEvenQ L q (reflect0Lin y) = shiftedEvenQ L q y := by
  simp only [shiftedEvenQ, reflect0Lin_involutive]
  exact add_comm _ _

lemma shiftedPullbackA_eq_left {L : ℝ} (hL : 0 < L)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_c : Continuous A)
    (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    {y : R3} (hy : y 0 ≤ 0) :
    shiftedPullbackA L A y = A (y + reflect0Shift L) := by
  unfold shiftedPullbackA
  have hge : L / 2 ≤ (reflect0Lin y + reflect0Shift L) 0 := by
    simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
  rw [eq_zero_of_coord0_ge hL hA_c hA_supp hge, map_zero, add_zero]

lemma shiftedPullbackA_eq_right {L : ℝ} (hL : 0 < L)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_c : Continuous A)
    (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    {y : R3} (hy : 0 ≤ y 0) :
    shiftedPullbackA L A y = reflect0Lin (A (reflect0Lin y + reflect0Shift L)) := by
  unfold shiftedPullbackA
  have hge : L / 2 ≤ (y + reflect0Shift L) 0 := by
    simp [reflect0Shift_apply_0]; linarith
  rw [eq_zero_of_coord0_ge hL hA_c hA_supp hge, zero_add]

lemma shiftedEvenQ_eq_left {L : ℝ} (hL : 0 < L)
    {q : R3 → ℝ} (hq_c : Continuous q)
    (hq_supp : ∀ x, x ∉ boxSetND e3 L → q x = 0)
    {y : R3} (hy : y 0 ≤ 0) :
    shiftedEvenQ L q y = q (y + reflect0Shift L) := by
  unfold shiftedEvenQ
  have hge : L / 2 ≤ (reflect0Lin y + reflect0Shift L) 0 := by
    simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
  rw [eq_zero_of_coord0_ge hL hq_c hq_supp hge, add_zero]

lemma shiftedEvenQ_eq_right {L : ℝ} (hL : 0 < L)
    {q : R3 → ℝ} (hq_c : Continuous q)
    (hq_supp : ∀ x, x ∉ boxSetND e3 L → q x = 0)
    {y : R3} (hy : 0 ≤ y 0) :
    shiftedEvenQ L q y = q (reflect0Lin y + reflect0Shift L) := by
  unfold shiftedEvenQ
  have hge : L / 2 ≤ (y + reflect0Shift L) 0 := by
    simp [reflect0Shift_apply_0]; linarith
  rw [eq_zero_of_coord0_ge hL hq_c hq_supp hge, zero_add]

lemma shiftedPullbackA_supp {L : ℝ} (hL : 0 < L)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_c : Continuous A)
    (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0) :
    ∀ y, y ∉ boxSetND e3 (2 * L) → shiftedPullbackA L A y = 0 := by
  intro y hy
  have hnot : ¬ ∀ i : Fin 3, -(2 * L) / 2 < y i ∧ y i ≤ (2 * L) / 2 := by
    intro hall
    apply hy
    intro i
    rw [isakov_inner_e3_left i y]; exact hall i
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hA1 : A (y + reflect0Shift L) = 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hle : y 0 ≤ -L
      · apply eq_zero_of_coord0_le hA_supp
        simp [reflect0Shift_apply_0]; linarith
      · have hgt : L < y 0 := by
          have := hi (by linarith)
          linarith
        apply eq_zero_of_coord0_ge hL hA_c hA_supp
        simp [reflect0Shift_apply_0]; linarith
    · apply hA_supp
      intro hmem
      have hmi := hmem i
      rw [isakov_inner_e3_left i] at hmi
      have hci : (y + reflect0Shift L) i = y i := by
        fin_cases i
        · exact absurd rfl hi0
        · simp [reflect0Shift_apply_1]
        · simp [reflect0Shift_apply_2]
      rw [hci] at hmi
      by_cases hle : y i ≤ -L
      · linarith [hmi.1]
      · have := hi (by linarith); linarith [hmi.2]
  have hA2 : A (reflect0Lin y + reflect0Shift L) = 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hle : y 0 ≤ -L
      · apply eq_zero_of_coord0_ge hL hA_c hA_supp
        simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
      · have hgt : L < y 0 := by
          have := hi (by linarith); linarith
        apply eq_zero_of_coord0_le hA_supp
        simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
    · apply hA_supp
      intro hmem
      have hmi := hmem i
      rw [isakov_inner_e3_left i] at hmi
      have hci : (reflect0Lin y + reflect0Shift L) i = y i := by
        fin_cases i
        · exact absurd rfl hi0
        · simp [reflect0Lin_apply_1, reflect0Shift_apply_1]
        · simp [reflect0Lin_apply_2, reflect0Shift_apply_2]
      rw [hci] at hmi
      by_cases hle : y i ≤ -L
      · linarith [hmi.1]
      · have := hi (by linarith); linarith [hmi.2]
  simp [shiftedPullbackA, hA1, hA2]

lemma shiftedEvenQ_supp {L : ℝ} (hL : 0 < L)
    {q : R3 → ℝ} (hq_c : Continuous q)
    (hq_supp : ∀ x, x ∉ boxSetND e3 L → q x = 0) :
    ∀ y, y ∉ boxSetND e3 (2 * L) → shiftedEvenQ L q y = 0 := by
  intro y hy
  have hnot : ¬ ∀ i : Fin 3, -(2 * L) / 2 < y i ∧ y i ≤ (2 * L) / 2 := by
    intro hall
    apply hy
    intro i
    rw [isakov_inner_e3_left i y]; exact hall i
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hq1 : q (y + reflect0Shift L) = 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hle : y 0 ≤ -L
      · apply eq_zero_of_coord0_le hq_supp
        simp [reflect0Shift_apply_0]; linarith
      · have hgt : L < y 0 := by have := hi (by linarith); linarith
        apply eq_zero_of_coord0_ge hL hq_c hq_supp
        simp [reflect0Shift_apply_0]; linarith
    · apply hq_supp
      intro hmem
      have hmi := hmem i
      rw [isakov_inner_e3_left i] at hmi
      have hci : (y + reflect0Shift L) i = y i := by
        fin_cases i
        · exact absurd rfl hi0
        · simp [reflect0Shift_apply_1]
        · simp [reflect0Shift_apply_2]
      rw [hci] at hmi
      by_cases hle : y i ≤ -L
      · linarith [hmi.1]
      · have := hi (by linarith); linarith [hmi.2]
  have hq2 : q (reflect0Lin y + reflect0Shift L) = 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hle : y 0 ≤ -L
      · apply eq_zero_of_coord0_ge hL hq_c hq_supp
        simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
      · have hgt : L < y 0 := by have := hi (by linarith); linarith
        apply eq_zero_of_coord0_le hq_supp
        simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
    · apply hq_supp
      intro hmem
      have hmi := hmem i
      rw [isakov_inner_e3_left i] at hmi
      have hci : (reflect0Lin y + reflect0Shift L) i = y i := by
        fin_cases i
        · exact absurd rfl hi0
        · simp [reflect0Lin_apply_1, reflect0Shift_apply_1]
        · simp [reflect0Lin_apply_2, reflect0Shift_apply_2]
      rw [hci] at hmi
      by_cases hle : y i ≤ -L
      · linarith [hmi.1]
      · have := hi (by linarith); linarith [hmi.2]
  simp [shiftedEvenQ, hq1, hq2]

lemma shiftedPullbackA_contDiff {L : ℝ}
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j)) :
    ∀ j : Fin 3, ContDiff ℝ 2 (fun y => shiftedPullbackA L A y j) := by
  intro j
  have ht1 : ContDiff ℝ 2 (fun y : R3 => y + reflect0Shift L) :=
    contDiff_id.add contDiff_const
  have ht2 : ContDiff ℝ 2 (fun y : R3 => reflect0Lin y + reflect0Shift L) :=
    reflect0Lin.toContinuousLinearMap.contDiff.add contDiff_const
  have heq : (fun y : R3 => shiftedPullbackA L A y j) = fun y =>
      A (y + reflect0Shift L) j +
        (if j = 0 then -A (reflect0Lin y + reflect0Shift L) 0
         else A (reflect0Lin y + reflect0Shift L) j) := by
    funext y
    simp [shiftedPullbackA, reflect0Lin_apply]
  rw [heq]
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    exact ((hA_cd 0).comp ht1).add ((hA_cd 0).comp ht2).neg
  · simp only [hj, ↓reduceIte]
    exact ((hA_cd j).comp ht1).add ((hA_cd j).comp ht2)

lemma shiftedPullbackA_continuous {L : ℝ}
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_c : Continuous A) :
    Continuous (shiftedPullbackA L A) :=
  (hA_c.comp (continuous_id.add continuous_const)).add
    (reflect0Lin.continuous.comp
      (hA_c.comp (reflect0Lin.continuous.add continuous_const)))

lemma shiftedEvenQ_continuous {L : ℝ}
    {q : R3 → ℝ} (hq_c : Continuous q) :
    Continuous (shiftedEvenQ L q) :=
  (hq_c.comp (continuous_id.add continuous_const)).add
    (hq_c.comp (reflect0Lin.continuous.add continuous_const))

lemma shiftedPullbackA_norm_le {L M_A : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} (hA_c : Continuous A)
    (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    (hA_b : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A) :
    ∀ y : R3, ‖shiftedPullbackA L A y‖ ≤ M_A := by
  intro y
  have hA_all : ∀ x : R3, ‖A x‖ ≤ M_A := fun x => by
    by_cases hx : x ∈ closedBox3 L
    · exact hA_b x hx
    · have hx' : x ∉ boxSetND e3 L := fun hm => hx (boxSetND_subset_closedBox3 L hm)
      rw [hA_supp x hx', norm_zero]; exact hMA
  by_cases hy : y 0 ≤ 0
  · rw [shiftedPullbackA_eq_left hL hA_c hA_supp hy]
    exact hA_all _
  · rw [shiftedPullbackA_eq_right hL hA_c hA_supp (le_of_not_ge hy), reflect0Lin.norm_map]
    exact hA_all _

lemma shiftedEvenQ_abs_le {L M_q : ℝ} (hL : 0 < L) (hMq : 0 ≤ M_q)
    {q : R3 → ℝ} (hq_c : Continuous q)
    (hq_supp : ∀ x, x ∉ boxSetND e3 L → q x = 0)
    (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q) :
    ∀ y : R3, |shiftedEvenQ L q y| ≤ M_q := by
  intro y
  have hq_all : ∀ x : R3, |q x| ≤ M_q := fun x => by
    by_cases hx : x ∈ closedBox3 L
    · exact hq_b x hx
    · have hx' : x ∉ boxSetND e3 L := fun hm => hx (boxSetND_subset_closedBox3 L hm)
      rw [hq_supp x hx', abs_zero]; exact hMq
  by_cases hy : y 0 ≤ 0
  · rw [shiftedEvenQ_eq_left hL hq_c hq_supp hy]; exact hq_all _
  · rw [shiftedEvenQ_eq_right hL hq_c hq_supp (le_of_not_ge hy)]; exact hq_all _

/-- Directional derivative of `y ↦ f (y + c)` along `e3 k` equals `(dirDerivR e3 k f) (y + c)`. -/
lemma dirDerivR_comp_add (k : Fin 3) (c : R3) {f : R3 → ℝ} (hf : Differentiable ℝ f) (y : R3) :
    dirDerivR e3 k (fun z => f (z + c)) y = dirDerivR e3 k f (y + c) := by
  unfold dirDerivR
  have h := (hf (y + c)).hasFDerivAt.comp y (hasFDerivAt_id y |>.add_const c)
  change (fderiv ℝ (f ∘ fun x : R3 => id x + c) y) (e3 k) = _
  rw [h.fderiv]
  simp

/-- Directional derivative of `y ↦ f (reflect0Lin y + c)` along `e3 k` equals
`± (dirDerivR e3 k f) (reflect0Lin y + c)` with minus sign iff `k = 0`. -/
lemma dirDerivR_comp_reflect0Lin_add (k : Fin 3) (c : R3)
    {f : R3 → ℝ} (hf : Differentiable ℝ f) (y : R3) :
    dirDerivR e3 k (fun z => f (reflect0Lin z + c)) y =
      (if k = 0 then -1 else 1) * dirDerivR e3 k f (reflect0Lin y + c) := by
  unfold dirDerivR
  have h1 : HasFDerivAt (fun z : R3 => reflect0Lin z + c)
      reflect0Lin.toContinuousLinearMap y :=
    reflect0Lin.toContinuousLinearMap.hasFDerivAt.add_const c
  have h := (hf (reflect0Lin y + c)).hasFDerivAt.comp y h1
  change (fderiv ℝ (f ∘ fun z : R3 => reflect0Lin z + c) y) (e3 k) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f (reflect0Lin y + c)) (reflect0Lin (e3 k)) = _
  rw [reflect0Lin_e3 k]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- First directional derivatives of `shiftedPullbackA` inherit the exact same bound `M_dA`! -/
lemma shiftedPullbackA_dirDeriv_le {L M_dA : ℝ} (hL : 0 < L) (hMdA : 0 ≤ M_dA)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j))
    (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    (hdA_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 k (fun y => A y j) x| ≤ M_dA) :
    ∀ j k : Fin 3, ∀ y : R3,
      |dirDerivR e3 k (fun z => shiftedPullbackA L A z j) y| ≤ M_dA := by
  intro j k y
  have hd_supp : ∀ (j' k' : Fin 3) (x : R3), x ∉ boxSetND e3 L →
      dirDerivR e3 k' (fun z => A z j') x = 0 := fun j' k' x hx => by
    have h1 := mfr_dirDeriv_vanish_outside_box e3
      ((Complex.ofRealCLM.contDiff.comp (hA_cd j')).of_le (by norm_num))
      (fun z hz => by simp [hA_supp z hz]) k' x hx
    change dirDeriv e3 k' (fun z => (A z j' : ℂ)) x = 0 at h1
    rw [isakov_dirDeriv_ofReal k' ((hA_cd j').differentiable (by norm_num)) x] at h1
    exact Complex.ofReal_eq_zero.mp h1
  have hd_cont : ∀ j' k' : Fin 3, Continuous (dirDerivR e3 k' (fun z => A z j')) := fun j' k' =>
    (ContinuousLinearMap.apply ℝ ℝ (e3 k')).continuous.comp
      ((hA_cd j').continuous_fderiv (by norm_num))
  have hd_all : ∀ (j' k' : Fin 3) (x : R3),
      |dirDerivR e3 k' (fun z => A z j') x| ≤ M_dA := fun j' k' x => by
    by_cases hx : x ∈ closedBox3 L
    · exact hdA_b j' k' x hx
    · rw [hd_supp j' k' x (fun hm => hx (boxSetND_subset_closedBox3 L hm)), abs_zero]; exact hMdA
  have hdiff1 : Differentiable ℝ (fun z : R3 => A (z + reflect0Shift L) j) :=
    ((hA_cd j).differentiable (by norm_num)).comp (differentiable_id.add_const _)
  have hdiff2 : Differentiable ℝ (fun z : R3 => A (reflect0Lin z + reflect0Shift L) j) :=
    ((hA_cd j).differentiable (by norm_num)).comp
      (reflect0Lin.toContinuousLinearMap.differentiable.add_const _)
  have hfun : (fun z => shiftedPullbackA L A z j) = fun z =>
      A (z + reflect0Shift L) j +
        (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin z + reflect0Shift L) j := by
    funext z
    by_cases hj : j = 0 <;> simp [shiftedPullbackA, reflect0Lin_apply, hj]
  rw [hfun]
  have hderiv : dirDerivR e3 k (fun z =>
        A (z + reflect0Shift L) j +
          (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin z + reflect0Shift L) j) y =
      dirDerivR e3 k (fun z => A z j) (y + reflect0Shift L) +
        (if j = 0 then (-1 : ℝ) else 1) * (if k = 0 then (-1 : ℝ) else 1) *
          dirDerivR e3 k (fun z => A z j) (reflect0Lin y + reflect0Shift L) := by
    unfold dirDerivR
    have hfa := (hdiff1 y).hasFDerivAt.add
      ((hdiff2 y).hasFDerivAt.const_mul (if j = 0 then (-1 : ℝ) else 1))
    change (fderiv ℝ ((fun z => A (z + reflect0Shift L) j) + fun w =>
      (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin w + reflect0Shift L) j) y) (e3 k) = _
    rw [hfa.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 := dirDerivR_comp_add k (reflect0Shift L) ((hA_cd j).differentiable (by norm_num)) y
    have h2 := dirDerivR_comp_reflect0Lin_add k (reflect0Shift L)
      ((hA_cd j).differentiable (by norm_num)) y
    unfold dirDerivR at h1 h2
    rw [h1, h2]; ring
  rw [hderiv]
  by_cases hy : y 0 ≤ 0
  · have hge : L / 2 ≤ (reflect0Lin y + reflect0Shift L) 0 := by
      simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
    rw [eq_zero_of_coord0_ge hL (hd_cont j k) (hd_supp j k) hge, mul_zero, add_zero]
    exact hd_all j k _
  · have hge : L / 2 ≤ (y + reflect0Shift L) 0 := by
      simp [reflect0Shift_apply_0]; linarith
    rw [eq_zero_of_coord0_ge hL (hd_cont j k) (hd_supp j k) hge, zero_add, abs_mul, abs_mul]
    have hs1 : |(if j = 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    have hs2 : |(if k = 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [hs1, hs2, one_mul, one_mul]
    exact hd_all j k _

/-- Second directional derivatives of `shiftedPullbackA` inherit the exact same bound `M_ddA`! -/
lemma shiftedPullbackA_dirDeriv2_le {L M_ddA : ℝ} (hL : 0 < L) (hMddA : 0 ≤ M_ddA)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j))
    (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    (hddA_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A y j)) x| ≤ M_ddA) :
    ∀ j k m : Fin 3, ∀ y : R3,
      |dirDerivR e3 m (dirDerivR e3 k (fun z => shiftedPullbackA L A z j)) y| ≤ M_ddA := by
  intro j k m y
  have hd_supp : ∀ (j' k' : Fin 3) (x : R3), x ∉ boxSetND e3 L →
      dirDerivR e3 k' (fun z => A z j') x = 0 := fun j' k' x hx => by
    have h1 := mfr_dirDeriv_vanish_outside_box e3
      ((Complex.ofRealCLM.contDiff.comp (hA_cd j')).of_le (by norm_num))
      (fun z hz => by simp [hA_supp z hz]) k' x hx
    change dirDeriv e3 k' (fun z => (A z j' : ℂ)) x = 0 at h1
    rw [isakov_dirDeriv_ofReal k' ((hA_cd j').differentiable (by norm_num)) x] at h1
    exact Complex.ofReal_eq_zero.mp h1
  have hd_cd1 : ∀ j' k' : Fin 3, ContDiff ℝ 1 (dirDerivR e3 k' (fun z => A z j')) := fun j' k' =>
    (ContinuousLinearMap.apply ℝ ℝ (e3 k')).contDiff.comp
      ((hA_cd j').fderiv_right (m := 1) (by norm_num))
  have hdd_supp : ∀ (j' k' m' : Fin 3) (x : R3), x ∉ boxSetND e3 L →
      dirDerivR e3 m' (dirDerivR e3 k' (fun z => A z j')) x = 0 := fun j' k' m' x hx => by
    have h1 := mfr_dirDeriv_vanish_outside_box e3
      (Complex.ofRealCLM.contDiff.comp (hd_cd1 j' k'))
      (fun z hz => by simp [hd_supp j' k' z hz]) m' x hx
    change dirDeriv e3 m' (fun z => (dirDerivR e3 k' (fun w => A w j') z : ℂ)) x = 0 at h1
    rw [isakov_dirDeriv_ofReal m' ((hd_cd1 j' k').differentiable (by norm_num)) x] at h1
    exact Complex.ofReal_eq_zero.mp h1
  have hdd_cont : ∀ j' k' m' : Fin 3,
      Continuous (dirDerivR e3 m' (dirDerivR e3 k' (fun z => A z j'))) := fun j' k' m' =>
    (ContinuousLinearMap.apply ℝ ℝ (e3 m')).continuous.comp
      ((hd_cd1 j' k').continuous_fderiv (by norm_num))
  have hdd_all : ∀ (j' k' m' : Fin 3) (x : R3),
      |dirDerivR e3 m' (dirDerivR e3 k' (fun z => A z j')) x| ≤ M_ddA := fun j' k' m' x => by
    by_cases hx : x ∈ closedBox3 L
    · exact hddA_b j' k' m' x hx
    · rw [hdd_supp j' k' m' x (fun hm => hx (boxSetND_subset_closedBox3 L hm)), abs_zero]
      exact hMddA
  have hfirst : dirDerivR e3 k (fun z => shiftedPullbackA L A z j) = fun z =>
      dirDerivR e3 k (fun w => A w j) (z + reflect0Shift L) +
        (if j = 0 then (-1 : ℝ) else 1) * (if k = 0 then (-1 : ℝ) else 1) *
          dirDerivR e3 k (fun w => A w j) (reflect0Lin z + reflect0Shift L) := by
    funext z
    have hfun : (fun w => shiftedPullbackA L A w j) = fun w =>
        A (w + reflect0Shift L) j +
          (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin w + reflect0Shift L) j := by
      funext w; by_cases hj : j = 0 <;> simp [shiftedPullbackA, reflect0Lin_apply, hj]
    rw [hfun]
    have hdiff1 : Differentiable ℝ (fun w : R3 => A (w + reflect0Shift L) j) :=
      ((hA_cd j).differentiable (by norm_num)).comp (differentiable_id.add_const _)
    have hdiff2 : Differentiable ℝ (fun w : R3 => A (reflect0Lin w + reflect0Shift L) j) :=
      ((hA_cd j).differentiable (by norm_num)).comp
        (reflect0Lin.toContinuousLinearMap.differentiable.add_const _)
    unfold dirDerivR
    have hfa := (hdiff1 z).hasFDerivAt.add
      ((hdiff2 z).hasFDerivAt.const_mul (if j = 0 then (-1 : ℝ) else 1))
    change (fderiv ℝ ((fun w => A (w + reflect0Shift L) j) + fun w =>
      (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin w + reflect0Shift L) j) z) (e3 k) = _
    rw [hfa.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 := dirDerivR_comp_add k (reflect0Shift L) ((hA_cd j).differentiable (by norm_num)) z
    have h2 := dirDerivR_comp_reflect0Lin_add k (reflect0Shift L)
      ((hA_cd j).differentiable (by norm_num)) z
    unfold dirDerivR at h1 h2; rw [h1, h2]; ring
  rw [hfirst]
  have hd1 := (hd_cd1 j k).differentiable (by norm_num)
  have hdiff1 : Differentiable ℝ (fun z : R3 =>
      dirDerivR e3 k (fun w => A w j) (z + reflect0Shift L)) :=
    hd1.comp (differentiable_id.add_const _)
  have hdiff2 : Differentiable ℝ (fun z : R3 =>
      dirDerivR e3 k (fun w => A w j) (reflect0Lin z + reflect0Shift L)) :=
    hd1.comp (reflect0Lin.toContinuousLinearMap.differentiable.add_const _)
  have hsec : dirDerivR e3 m (fun z =>
        dirDerivR e3 k (fun w => A w j) (z + reflect0Shift L) +
          (if j = 0 then (-1 : ℝ) else 1) * (if k = 0 then (-1 : ℝ) else 1) *
            dirDerivR e3 k (fun w => A w j) (reflect0Lin z + reflect0Shift L)) y =
      dirDerivR e3 m (dirDerivR e3 k (fun w => A w j)) (y + reflect0Shift L) +
        (if j = 0 then (-1 : ℝ) else 1) * (if k = 0 then (-1 : ℝ) else 1) *
          (if m = 0 then (-1 : ℝ) else 1) *
            dirDerivR e3 m (dirDerivR e3 k (fun w => A w j)) (reflect0Lin y + reflect0Shift L) := by
    have hfa := (hdiff1 y).hasFDerivAt.add ((hdiff2 y).hasFDerivAt.const_mul
      ((if j = 0 then (-1 : ℝ) else 1) * (if k = 0 then (-1 : ℝ) else 1)))
    change (fderiv ℝ ((fun z => dirDerivR e3 k (fun w => A w j) (z + reflect0Shift L)) + fun w =>
      ((if j = 0 then (-1 : ℝ) else 1) * (if k = 0 then (-1 : ℝ) else 1)) *
        dirDerivR e3 k (fun u => A u j) (reflect0Lin w + reflect0Shift L)) y) (e3 m) = _
    rw [hfa.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have h1 := dirDerivR_comp_add m (reflect0Shift L) hd1 y
    have h2 := dirDerivR_comp_reflect0Lin_add m (reflect0Shift L) hd1 y
    change dirDerivR e3 m (fun z => dirDerivR e3 k (fun w => A w j) (z + reflect0Shift L)) y +
      ((if j = 0 then (-1 : ℝ) else 1) * (if k = 0 then (-1 : ℝ) else 1)) *
        dirDerivR e3 m (fun z => dirDerivR e3 k (fun w => A w j)
          (reflect0Lin z + reflect0Shift L)) y = _
    rw [h1, h2]; ring
  rw [hsec]
  by_cases hy : y 0 ≤ 0
  · have hge : L / 2 ≤ (reflect0Lin y + reflect0Shift L) 0 := by
      simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
    rw [eq_zero_of_coord0_ge hL (hdd_cont j k m) (hdd_supp j k m) hge, mul_zero, add_zero]
    exact hdd_all j k m _
  · have hge : L / 2 ≤ (y + reflect0Shift L) 0 := by
      simp [reflect0Shift_apply_0]; linarith
    rw [eq_zero_of_coord0_ge hL (hdd_cont j k m) (hdd_supp j k m) hge, zero_add,
      abs_mul, abs_mul, abs_mul]
    have hs1 : |(if j = 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    have hs2 : |(if k = 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    have hs3 : |(if m = 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [hs1, hs2, hs3, one_mul, one_mul, one_mul]
    exact hdd_all j k m _

/-- On the left half `x ∈ closedBox3 L` (`y = x - c₀` has `y 0 ≤ 0`), the curl of
`shiftedPullbackA L A` equals `curl3D A x` identically! -/
lemma curl3D_shiftedPullbackA_left {L : ℝ} (hL : 0 < L)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j))
    (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    {x : R3} (hx : x ∈ closedBox3 L) :
    curl3D (shiftedPullbackA L A) (x - reflect0Shift L) = curl3D A x := by
  have hd_supp : ∀ (j' k' : Fin 3) (z : R3), z ∉ boxSetND e3 L →
      dirDerivR e3 k' (fun w => A w j') z = 0 := fun j' k' z hz => by
    have h1 := mfr_dirDeriv_vanish_outside_box e3
      ((Complex.ofRealCLM.contDiff.comp (hA_cd j')).of_le (by norm_num))
      (fun w hw => by simp [hA_supp w hw]) k' z hz
    change dirDeriv e3 k' (fun w => (A w j' : ℂ)) z = 0 at h1
    rw [isakov_dirDeriv_ofReal k' ((hA_cd j').differentiable (by norm_num)) z] at h1
    exact Complex.ofReal_eq_zero.mp h1
  have hd_cont : ∀ j' k' : Fin 3, Continuous (dirDerivR e3 k' (fun w => A w j')) := fun j' k' =>
    (ContinuousLinearMap.apply ℝ ℝ (e3 k')).continuous.comp
      ((hA_cd j').continuous_fderiv (by norm_num))
  have hx0 : x 0 ≤ L / 2 := (isakov_mem_closedBox3_coord hx 0).2
  have hy0 : (x - reflect0Shift L) 0 ≤ 0 := by
    simp [reflect0Shift_apply_0]; linarith
  have hcomp : ∀ j k : Fin 3,
      dirDerivR e3 k (fun z => shiftedPullbackA L A z j) (x - reflect0Shift L) =
        dirDerivR e3 k (fun w => A w j) x := fun j k => by
    have hfun : (fun z => shiftedPullbackA L A z j) = fun z =>
        A (z + reflect0Shift L) j +
          (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin z + reflect0Shift L) j := by
      funext z; by_cases hj : j = 0 <;> simp [shiftedPullbackA, reflect0Lin_apply, hj]
    rw [hfun]
    have hdiff1 : Differentiable ℝ (fun z : R3 => A (z + reflect0Shift L) j) :=
      ((hA_cd j).differentiable (by norm_num)).comp (differentiable_id.add_const _)
    have hdiff2 : Differentiable ℝ (fun z : R3 => A (reflect0Lin z + reflect0Shift L) j) :=
      ((hA_cd j).differentiable (by norm_num)).comp
        (reflect0Lin.toContinuousLinearMap.differentiable.add_const _)
    have hderiv : dirDerivR e3 k (fun z =>
          A (z + reflect0Shift L) j +
            (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin z + reflect0Shift L) j)
          (x - reflect0Shift L) =
        dirDerivR e3 k (fun w => A w j) x +
          (if j = 0 then (-1 : ℝ) else 1) * (if k = 0 then (-1 : ℝ) else 1) *
            dirDerivR e3 k (fun w => A w j) (reflect0Lin (x - reflect0Shift L) + reflect0Shift L) :=
      by
        unfold dirDerivR
        have hfa := (hdiff1 (x - reflect0Shift L)).hasFDerivAt.add
          ((hdiff2 (x - reflect0Shift L)).hasFDerivAt.const_mul (if j = 0 then (-1 : ℝ) else 1))
        change (fderiv ℝ ((fun z => A (z + reflect0Shift L) j) + fun w =>
          (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin w + reflect0Shift L) j)
          (x - reflect0Shift L)) (e3 k) = _
        rw [hfa.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
        have h1 := dirDerivR_comp_add k (reflect0Shift L)
          ((hA_cd j).differentiable (by norm_num)) (x - reflect0Shift L)
        have h2 := dirDerivR_comp_reflect0Lin_add k (reflect0Shift L)
          ((hA_cd j).differentiable (by norm_num)) (x - reflect0Shift L)
        unfold dirDerivR at h1 h2
        rw [h1, h2, sub_add_cancel]; ring
    rw [hderiv]
    have hge : L / 2 ≤ (reflect0Lin (x - reflect0Shift L) + reflect0Shift L) 0 := by
      simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
    rw [eq_zero_of_coord0_ge hL (hd_cont j k) (hd_supp j k) hge, mul_zero, add_zero]
  ext i
  fin_cases i <;> simp [curl3D, hcomp]

end IsakovReflectionMag1Form3D


/-! ## Section 2: Odd-Reflected Quasimodes, Exact Reflection Covariance & 4-Term Alessandrini -/

section IsakovOddReflectedQuasimode3D

/-- Odd reflection across the inaccessible face `Γ₀ = {x 0 = L / 2}` from a function `u`
defined on the doubled cube `Q_{2L}`:
`oddReflectedFun L u x = u (x - c₀) - u (reflect0Lin (x - c₀))`. -/
def oddReflectedFun (L : ℝ) (u : R3 → ℂ) (x : R3) : ℂ :=
  u (x - reflect0Shift L) - u (reflect0Lin (x - reflect0Shift L))

/-- Every odd-reflected function vanishes identically on the inaccessible face
`Γ₀ = {x 0 = L / 2}`! -/
lemma oddReflectedFun_vanishesPosFace0 (L : ℝ) (u : R3 → ℂ) :
    VanishesPosFace0 L (oddReflectedFun L u) := by
  intro x hx0
  unfold oddReflectedFun
  have hfix : reflect0Lin (x - reflect0Shift L) = x - reflect0Shift L := by
    ext i
    fin_cases i
    · simp [reflect0Lin_apply_0, reflect0Shift_apply_0, hx0]
    · simp [reflect0Lin_apply_1]
    · simp [reflect0Lin_apply_2]
  rw [hfix, sub_self]

lemma oddReflectedFun_contDiff2 (L : ℝ) {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (oddReflectedFun L u) := by
  have h1 : ContDiff ℝ 2 (fun x : R3 => x - reflect0Shift L) :=
    contDiff_id.sub contDiff_const
  have h2 : ContDiff ℝ 2 (fun x : R3 => reflect0Lin (x - reflect0Shift L)) :=
    reflect0Lin.toContinuousLinearMap.contDiff.comp h1
  exact (hu.comp h1).sub (hu.comp h2)

lemma dirDeriv_comp_sub (j : Fin 3) (c : R3) {u : R3 → ℂ} (hu : Differentiable ℝ u) (x : R3) :
    dirDeriv e3 j (fun z => u (z - c)) x = dirDeriv e3 j u (x - c) := by
  unfold dirDeriv
  have h := (hu (x - c)).hasFDerivAt.comp x (hasFDerivAt_id x |>.sub_const c)
  change (fderiv ℝ (u ∘ fun z : R3 => id z - c) x) (e3 j) = _
  rw [h.fderiv]; simp

lemma dirDeriv_comp_reflect0Lin (j : Fin 3) {u : R3 → ℂ} (hu : Differentiable ℝ u) (y : R3) :
    dirDeriv e3 j (fun z => u (reflect0Lin z)) y =
      ((if j = 0 then (-1 : ℝ) else 1) : ℂ) * dirDeriv e3 j u (reflect0Lin y) := by
  unfold dirDeriv
  have h := (hu (reflect0Lin y)).hasFDerivAt.comp y reflect0Lin.toContinuousLinearMap.hasFDerivAt
  change (fderiv ℝ (u ∘ ⇑reflect0Lin) y) (e3 j) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change (fderiv ℝ u (reflect0Lin y)) (reflect0Lin (e3 j)) = _
  rw [reflect0Lin_e3 j]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

lemma dirDeriv_comp_reflect0Lin_sub (j : Fin 3) (c : R3)
    {u : R3 → ℂ} (hu : Differentiable ℝ u) (x : R3) :
    dirDeriv e3 j (fun z => u (reflect0Lin (z - c))) x =
      ((if j = 0 then (-1 : ℝ) else 1) : ℂ) * dirDeriv e3 j u (reflect0Lin (x - c)) := by
  have hdiffR : Differentiable ℝ (fun w : R3 => u (reflect0Lin w)) :=
    hu.comp reflect0Lin.toContinuousLinearMap.differentiable
  have h1 := dirDeriv_comp_sub j c hdiffR x
  exact h1.trans (dirDeriv_comp_reflect0Lin j hu (x - c))

lemma dirDeriv_oddReflectedFun (L : ℝ) (j : Fin 3)
    {u : R3 → ℂ} (hu : Differentiable ℝ u) (x : R3) :
    dirDeriv e3 j (oddReflectedFun L u) x =
      dirDeriv e3 j u (x - reflect0Shift L) -
        ((if j = 0 then (-1 : ℝ) else 1) : ℂ) *
          dirDeriv e3 j u (reflect0Lin (x - reflect0Shift L)) := by
  unfold oddReflectedFun dirDeriv
  have hd1 : Differentiable ℝ (fun z : R3 => u (z - reflect0Shift L)) :=
    hu.comp (differentiable_id.sub_const _)
  have hd2 : Differentiable ℝ (fun z : R3 => u (reflect0Lin (z - reflect0Shift L))) :=
    hu.comp (reflect0Lin.toContinuousLinearMap.differentiable.comp (differentiable_id.sub_const _))
  change (fderiv ℝ ((fun z : R3 => u (z - reflect0Shift L)) -
    fun z : R3 => u (reflect0Lin (z - reflect0Shift L))) x) (e3 j) = _
  rw [((hd1 x).hasFDerivAt.sub (hd2 x).hasFDerivAt).fderiv]
  simp only [sub_apply]
  have h1 := dirDeriv_comp_sub j (reflect0Shift L) hu x
  have h2 := dirDeriv_comp_reflect0Lin_sub j (reflect0Shift L) hu x
  unfold dirDeriv at h1 h2
  rw [h1, h2]

/-- Laplacian is invariant under linear reflection `reflect0Lin`. -/
lemma laplacian_comp_reflect0Lin {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (y : R3) :
    laplacian (fun z => u (reflect0Lin z)) y = laplacian u (reflect0Lin y) := by
  rw [laplacian_eq_sum_dirDeriv2 e3 (fun z => u (reflect0Lin z)) y,
    laplacian_eq_sum_dirDeriv2 e3 u (reflect0Lin y)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcomp : ContDiff ℝ 2 (fun z : R3 => u (reflect0Lin z)) :=
    hu.comp reflect0Lin.toContinuousLinearMap.contDiff
  rw [mfr_dirDeriv2_eq_dirDeriv_dirDeriv e3 j hcomp y,
    mfr_dirDeriv2_eq_dirDeriv_dirDeriv e3 j hu (reflect0Lin y)]
  have h1 : dirDeriv e3 j (fun z => u (reflect0Lin z)) =
      fun z => ((if j = 0 then (-1 : ℝ) else 1) : ℂ) * dirDeriv e3 j u (reflect0Lin z) :=
    funext fun z => dirDeriv_comp_reflect0Lin j (hu.differentiable (by norm_num)) z
  rw [h1]
  have hdu : Differentiable ℝ (dirDeriv e3 j u) :=
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num)
  have hdu_r : Differentiable ℝ (fun z => dirDeriv e3 j u (reflect0Lin z)) :=
    hdu.comp reflect0Lin.toContinuousLinearMap.differentiable
  have hcmul : dirDeriv e3 j
      (fun z => ((if j = 0 then (-1 : ℝ) else 1) : ℂ) * dirDeriv e3 j u (reflect0Lin z)) y =
      ((if j = 0 then (-1 : ℝ) else 1) : ℂ) *
        dirDeriv e3 j (fun z => dirDeriv e3 j u (reflect0Lin z)) y := by
    change (fderiv ℝ (fun z => ((if j = 0 then (-1 : ℝ) else 1) : ℂ) *
      dirDeriv e3 j u (reflect0Lin z)) y) (e3 j) = _
    rw [((hdu_r y).hasFDerivAt.const_mul _).fderiv]
    simp only [smul_apply, smul_eq_mul]; rfl
  rw [hcmul, dirDeriv_comp_reflect0Lin j hdu y]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

/-- Laplacian is invariant under translation `x ↦ x - c`. -/
lemma laplacian_comp_sub (c : R3) {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    laplacian (fun z => u (z - c)) x = laplacian u (x - c) := by
  rw [laplacian_eq_sum_dirDeriv2 e3 (fun z => u (z - c)) x,
    laplacian_eq_sum_dirDeriv2 e3 u (x - c)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : dirDeriv e3 j (fun z => u (z - c)) = fun z => dirDeriv e3 j u (z - c) :=
    funext fun z => dirDeriv_comp_sub j c (hu.differentiable (by norm_num)) z
  have hdu : Differentiable ℝ (dirDeriv e3 j u) :=
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num)
  have hcomp : ContDiff ℝ 2 (fun z : R3 => u (z - c)) :=
    hu.comp (contDiff_id.sub contDiff_const)
  rw [mfr_dirDeriv2_eq_dirDeriv_dirDeriv e3 j hcomp x,
    mfr_dirDeriv2_eq_dirDeriv_dirDeriv e3 j hu (x - c), h1, dirDeriv_comp_sub j c hdu x]

/-- Exact `R₀`-covariance of `magSchrodOpC` for the reflected potentials
`(shiftedPullbackA L A, shiftedEvenQ L q)`:
`L_{\tilde A, \tilde q}(u ∘ R₀)(y) = (L_{\tilde A, \tilde q} u)(R₀ y)`. -/
lemma magSchrodOpC_comp_reflect0Lin {L σ : ℝ}
    {A : R3 → EuclideanSpace ℝ (Fin 3)} {q : R3 → ℝ}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j))
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (y : R3) :
    magSchrodOpC (shiftedPullbackA L A) σ (shiftedEvenQ L q)
        (fun z => u (reflect0Lin z)) y =
      magSchrodOpC (shiftedPullbackA L A) σ (shiftedEvenQ L q) u (reflect0Lin y) := by
  set tA := shiftedPullbackA L A
  set tq := shiftedEvenQ L q
  have htA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun z => tA z j) := shiftedPullbackA_contDiff hA_cd
  have htA_ref : ∀ z : R3, tA (reflect0Lin z) = reflect0Lin (tA z) :=
    shiftedPullbackA_reflect0Lin L A
  have htq_ref : tq (reflect0Lin y) = tq y := shiftedEvenQ_reflect0Lin L q y
  have hnorm : ‖tA y‖ = ‖tA (reflect0Lin y)‖ := by
    rw [htA_ref y, reflect0Lin.norm_map]
  have hgrad : (∑ j : Fin 3, (tA y j : ℂ) * dirDeriv e3 j (fun z => u (reflect0Lin z)) y) =
      ∑ j : Fin 3, (tA (reflect0Lin y) j : ℂ) * dirDeriv e3 j u (reflect0Lin y) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dirDeriv_comp_reflect0Lin j (hu.differentiable (by norm_num)) y, htA_ref y,
      reflect0Lin_apply]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  have hdiv : (∑ j : Fin 3, (dirDerivR e3 j (fun z => tA z j) y : ℂ)) =
      ∑ j : Fin 3, (dirDerivR e3 j (fun z => tA z j) (reflect0Lin y) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hfun : (fun z : R3 => tA z j) = fun z =>
        (if j = 0 then (-1 : ℝ) else 1) * tA (reflect0Lin z) j := by
      funext z
      have hz := congrArg (fun v : R3 => v j) (htA_ref z)
      rw [reflect0Lin_apply] at hz
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte] at hz ⊢; linarith
      · simp only [hj, ↓reduceIte] at hz ⊢; linarith
    have hdiff_j := (htA_cd j).differentiable (by norm_num)
    have hdiff_r : Differentiable ℝ (fun z : R3 => tA (reflect0Lin z) j) :=
      hdiff_j.comp reflect0Lin.toContinuousLinearMap.differentiable
    have hstep : dirDerivR e3 j (fun z => tA z j) y =
        (if j = 0 then (-1 : ℝ) else 1) *
          dirDerivR e3 j (fun z => tA (reflect0Lin z) j) y := by
      conv_lhs => rw [hfun]
      unfold dirDerivR
      rw [((hdiff_r y).hasFDerivAt.const_mul _).fderiv]
      simp only [smul_apply, smul_eq_mul]
    rw [hstep]
    have hcomp := dirDerivR_comp_reflect0Lin_add j 0 hdiff_j y
    simp only [add_zero] at hcomp
    rw [hcomp]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  unfold magSchrodOpC
  rw [laplacian_comp_reflect0Lin hu y, hgrad, hdiv, hnorm, htq_ref]

/-- On `closedBox3 L`, the magnetic Schrödinger operator `L_{A, q}` applied to `oddReflectedFun L u`
equals the odd difference of `L_{\tilde A, \tilde q} u` at `x - c₀` and `R₀ (x - c₀)`! -/
lemma magSchrodOpC_oddReflectedFun_eq {L σ : ℝ} (hL : 0 < L)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} {q : R3 → ℝ}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j))
    (hA_c : Continuous A) (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    (hq_c : Continuous q) (hq_supp : ∀ x, x ∉ boxSetND e3 L → q x = 0)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) {x : R3} (hx : x ∈ closedBox3 L) :
    magSchrodOpC A σ q (oddReflectedFun L u) x =
      magSchrodOpC (shiftedPullbackA L A) σ (shiftedEvenQ L q) u (x - reflect0Shift L) -
      magSchrodOpC (shiftedPullbackA L A) σ (shiftedEvenQ L q) u
        (reflect0Lin (x - reflect0Shift L)) := by
  set tA := shiftedPullbackA L A
  set tq := shiftedEvenQ L q
  have hx0 : x 0 ≤ L / 2 := (isakov_mem_closedBox3_coord hx 0).2
  have hy0 : (x - reflect0Shift L) 0 ≤ 0 := by simp [reflect0Shift_apply_0]; linarith
  have hA_eq : tA (x - reflect0Shift L) = A x := by
    dsimp only [tA]; rw [shiftedPullbackA_eq_left hL hA_c hA_supp hy0, sub_add_cancel]
  have hq_eq : tq (x - reflect0Shift L) = q x := by
    dsimp only [tq]; rw [shiftedEvenQ_eq_left hL hq_c hq_supp hy0, sub_add_cancel]
  have hdiv_eq : ∀ j : Fin 3,
      dirDerivR e3 j (fun z => tA z j) (x - reflect0Shift L) =
        dirDerivR e3 j (fun w => A w j) x := fun j => by
    have hd_supp : ∀ (z : R3), z ∉ boxSetND e3 L → dirDerivR e3 j (fun w => A w j) z = 0 :=
      fun z hz => by
        have h1 := mfr_dirDeriv_vanish_outside_box e3
          ((Complex.ofRealCLM.contDiff.comp (hA_cd j)).of_le (by norm_num))
          (fun w hw => by simp [hA_supp w hw]) j z hz
        change dirDeriv e3 j (fun w => (A w j : ℂ)) z = 0 at h1
        rw [isakov_dirDeriv_ofReal j ((hA_cd j).differentiable (by norm_num)) z] at h1
        exact Complex.ofReal_eq_zero.mp h1
    have hd_cont : Continuous (dirDerivR e3 j (fun w => A w j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp
        ((hA_cd j).continuous_fderiv (by norm_num))
    have hfun : (fun z => tA z j) = fun z =>
        A (z + reflect0Shift L) j +
          (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin z + reflect0Shift L) j := by
      funext z; by_cases hj : j = 0 <;> simp [tA, shiftedPullbackA, reflect0Lin_apply, hj]
    rw [hfun]
    have hdiff1 : Differentiable ℝ (fun z : R3 => A (z + reflect0Shift L) j) :=
      ((hA_cd j).differentiable (by norm_num)).comp (differentiable_id.add_const _)
    have hdiff2 : Differentiable ℝ (fun z : R3 => A (reflect0Lin z + reflect0Shift L) j) :=
      ((hA_cd j).differentiable (by norm_num)).comp
        (reflect0Lin.toContinuousLinearMap.differentiable.add_const _)
    have hderiv : dirDerivR e3 j (fun z =>
          A (z + reflect0Shift L) j +
            (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin z + reflect0Shift L) j)
          (x - reflect0Shift L) =
        dirDerivR e3 j (fun w => A w j) x +
          (if j = 0 then (-1 : ℝ) else 1) * (if j = 0 then (-1 : ℝ) else 1) *
            dirDerivR e3 j (fun w => A w j)
              (reflect0Lin (x - reflect0Shift L) + reflect0Shift L) := by
      unfold dirDerivR
      have hfa := (hdiff1 (x - reflect0Shift L)).hasFDerivAt.add
        ((hdiff2 (x - reflect0Shift L)).hasFDerivAt.const_mul (if j = 0 then (-1 : ℝ) else 1))
      change (fderiv ℝ ((fun z => A (z + reflect0Shift L) j) + fun w =>
        (if j = 0 then (-1 : ℝ) else 1) * A (reflect0Lin w + reflect0Shift L) j)
        (x - reflect0Shift L)) (e3 j) = _
      rw [hfa.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have h1 := dirDerivR_comp_add j (reflect0Shift L)
        ((hA_cd j).differentiable (by norm_num)) (x - reflect0Shift L)
      have h2 := dirDerivR_comp_reflect0Lin_add j (reflect0Shift L)
        ((hA_cd j).differentiable (by norm_num)) (x - reflect0Shift L)
      unfold dirDerivR at h1 h2
      rw [h1, h2, sub_add_cancel]; ring
    rw [hderiv]
    have hge : L / 2 ≤ (reflect0Lin (x - reflect0Shift L) + reflect0Shift L) 0 := by
      simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
    rw [eq_zero_of_coord0_ge hL hd_cont hd_supp hge, mul_zero, add_zero]
  -- Split `oddReflectedFun L u = v1 - v2` where `v1 x = u (x - c₀)` and `v2 x = (u ∘ R₀)(x - c₀)`:
  set v1 : R3 → ℂ := fun z => u (z - reflect0Shift L)
  set v2 : R3 → ℂ := fun z => (fun w => u (reflect0Lin w)) (z - reflect0Shift L)
  have hv1_cd : ContDiff ℝ 2 v1 := hu.comp (contDiff_id.sub contDiff_const)
  have huR_cd : ContDiff ℝ 2 (fun w => u (reflect0Lin w)) :=
    hu.comp reflect0Lin.toContinuousLinearMap.contDiff
  have hv2_cd : ContDiff ℝ 2 v2 := huR_cd.comp (contDiff_id.sub contDiff_const)
  have hodd_eq : oddReflectedFun L u = fun z => v1 z - v2 z := rfl
  have hlap_sub : laplacian (oddReflectedFun L u) x = laplacian v1 x - laplacian v2 x := by
    rw [laplacian_eq_sum_dirDeriv2 e3 (oddReflectedFun L u) x,
      laplacian_eq_sum_dirDeriv2 e3 v1 x, laplacian_eq_sum_dirDeriv2 e3 v2 x,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd_sub : dirDeriv e3 j (oddReflectedFun L u) =
        fun z => dirDeriv e3 j v1 z - dirDeriv e3 j v2 z := funext fun z => by
      unfold dirDeriv
      rw [hodd_eq]
      have hfa := ((hv1_cd.differentiable (by norm_num) z).hasFDerivAt.sub
        (hv2_cd.differentiable (by norm_num) z).hasFDerivAt)
      change (fderiv ℝ (v1 - v2) z) (e3 j) = _
      rw [hfa.fderiv]; rfl
    rw [mfr_dirDeriv2_eq_dirDeriv_dirDeriv e3 j (oddReflectedFun_contDiff2 L hu) x,
      mfr_dirDeriv2_eq_dirDeriv_dirDeriv e3 j hv1_cd x,
      mfr_dirDeriv2_eq_dirDeriv_dirDeriv e3 j hv2_cd x, hd_sub]
    have hdv1 : Differentiable ℝ (dirDeriv e3 j v1) :=
      ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp
        (hv1_cd.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num)
    have hdv2 : Differentiable ℝ (dirDeriv e3 j v2) :=
      ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp
        (hv2_cd.fderiv_right (m := 1) (by norm_num))).differentiable (by norm_num)
    unfold dirDeriv
    change (fderiv ℝ (dirDeriv e3 j v1 - dirDeriv e3 j v2) x) (e3 j) = _
    rw [((hdv1 x).hasFDerivAt.sub (hdv2 x).hasFDerivAt).fderiv]; rfl
  have hd_odd : ∀ j : Fin 3,
      dirDeriv e3 j (oddReflectedFun L u) x = dirDeriv e3 j v1 x - dirDeriv e3 j v2 x :=
    fun j => by
      unfold dirDeriv; rw [hodd_eq]
      change (fderiv ℝ (v1 - v2) x) (e3 j) = _
      rw [((hv1_cd.differentiable (by norm_num) x).hasFDerivAt.sub
        (hv2_cd.differentiable (by norm_num) x).hasFDerivAt).fderiv]; rfl
  have hlin : magSchrodOpC A σ q (oddReflectedFun L u) x =
      magSchrodOpC A σ q v1 x - magSchrodOpC A σ q v2 x := by
    unfold magSchrodOpC
    rw [hlap_sub]
    simp only [hd_odd, oddReflectedFun, v1, v2, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hlin]
  have hv1_op : magSchrodOpC A σ q v1 x = magSchrodOpC tA σ tq u (x - reflect0Shift L) := by
    unfold magSchrodOpC
    rw [laplacian_comp_sub (reflect0Shift L) hu x, hA_eq, hq_eq]
    have hg1 : (∑ j : Fin 3, (A x j : ℂ) * dirDeriv e3 j v1 x) =
        ∑ j : Fin 3, (A x j : ℂ) * dirDeriv e3 j u (x - reflect0Shift L) :=
      Finset.sum_congr rfl fun j _ => by
        rw [dirDeriv_comp_sub j (reflect0Shift L) (hu.differentiable (by norm_num)) x]
    have hd1 : (∑ j : Fin 3, (dirDerivR e3 j (fun w => A w j) x : ℂ)) =
        ∑ j : Fin 3, (dirDerivR e3 j (fun z => tA z j) (x - reflect0Shift L) : ℂ) :=
      Finset.sum_congr rfl fun j _ => by rw [hdiv_eq j]
    rw [hg1, hd1]
  have hv2_op : magSchrodOpC A σ q v2 x =
      magSchrodOpC tA σ tq u (reflect0Lin (x - reflect0Shift L)) := by
    rw [← magSchrodOpC_comp_reflect0Lin hA_cd hu (x - reflect0Shift L)]
    unfold magSchrodOpC
    change _ = -laplacian (fun z => u (reflect0Lin z)) (x - reflect0Shift L) -
      2 * Complex.I * (σ : ℂ) *
        ∑ j : Fin 3, (tA (x - reflect0Shift L) j : ℂ) *
          dirDeriv e3 j (fun z => u (reflect0Lin z)) (x - reflect0Shift L) +
      ((‖tA (x - reflect0Shift L)‖ ^ 2 + tq (x - reflect0Shift L) : ℝ) : ℂ) *
        (fun z => u (reflect0Lin z)) (x - reflect0Shift L) -
      (Complex.I * (σ : ℂ) * ∑ j : Fin 3,
        (dirDerivR e3 j (fun y => tA y j) (x - reflect0Shift L) : ℂ)) *
        (fun z => u (reflect0Lin z)) (x - reflect0Shift L)
    rw [laplacian_comp_sub (reflect0Shift L) huR_cd x, hA_eq, hq_eq]
    have hg2 : (∑ j : Fin 3, (A x j : ℂ) * dirDeriv e3 j v2 x) =
        ∑ j : Fin 3, (A x j : ℂ) *
          dirDeriv e3 j (fun w => u (reflect0Lin w)) (x - reflect0Shift L) :=
      Finset.sum_congr rfl fun j _ => by
        rw [dirDeriv_comp_sub j (reflect0Shift L) (huR_cd.differentiable (by norm_num)) x]
    have hd2 : (∑ j : Fin 3, (dirDerivR e3 j (fun w => A w j) x : ℂ)) =
        ∑ j : Fin 3, (dirDerivR e3 j (fun z => tA z j) (x - reflect0Shift L) : ℂ) :=
      Finset.sum_congr rfl fun j _ => by rw [hdiv_eq j]
    rw [hg2, hd2]
  rw [hv1_op, hv2_op]

/-- Left shifted box `Q_L - c₀ ⊆ Q_{2L}`. -/
def leftHalfBox3 (L : ℝ) : Set R3 :=
  (fun x : R3 => x - reflect0Shift L) '' boxSetND e3 L

/-- Right reflected box `R₀ (Q_L - c₀) ⊆ Q_{2L}`. -/
def rightHalfBox3 (L : ℝ) : Set R3 :=
  (fun x : R3 => reflect0Lin (x - reflect0Shift L)) '' boxSetND e3 L

lemma leftHalfBox3_subset_double {L : ℝ} (hL : 0 < L) :
    leftHalfBox3 L ⊆ boxSetND e3 (2 * L) := by
  rintro y ⟨x, hx, rfl⟩
  intro i
  have hxi := hx i
  rw [isakov_inner_e3_left i] at hxi ⊢
  match i with
  | 0 => simp [reflect0Shift_apply_0]; constructor <;> linarith [hxi.1, hxi.2]
  | 1 => simp [reflect0Shift_apply_1]; constructor <;> linarith [hxi.1, hxi.2]
  | 2 => simp [reflect0Shift_apply_2]; constructor <;> linarith [hxi.1, hxi.2]

lemma rightHalfBox3_subset_double {L : ℝ} (hL : 0 < L) :
    rightHalfBox3 L ⊆ boxSetND e3 (2 * L) := by
  rintro y ⟨x, hx, rfl⟩
  intro i
  have hxi := hx i
  rw [isakov_inner_e3_left i] at hxi ⊢
  match i with
  | 0 => simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; constructor <;> linarith [hxi.1, hxi.2]
  | 1 => simp [reflect0Lin_apply_1, reflect0Shift_apply_1]; constructor <;> linarith [hxi.1, hxi.2]
  | 2 => simp [reflect0Lin_apply_2, reflect0Shift_apply_2]; constructor <;> linarith [hxi.1, hxi.2]

lemma measurableSet_leftHalfBox3 (L : ℝ) : MeasurableSet (leftHalfBox3 L) :=
  (measurableEmbedding_subRight (reflect0Shift L)).measurableSet_image.mpr
    (measurableSet_boxSetND e3 L)

lemma measurableSet_rightHalfBox3 (L : ℝ) : MeasurableSet (rightHalfBox3 L) := by
  have hemb : MeasurableEmbedding (fun x : R3 => reflect0Lin (x - reflect0Shift L)) :=
    reflect0Lin.toHomeomorph.measurableEmbedding.comp
      (measurableEmbedding_subRight (reflect0Shift L))
  exact hemb.measurableSet_image.mpr (measurableSet_boxSetND e3 L)

lemma measurePreserving_shiftLeft (L : ℝ) :
    MeasurePreserving (fun x : R3 => x - reflect0Shift L) volume volume :=
  measurePreserving_sub_right volume (reflect0Shift L)

lemma measurePreserving_reflectShiftLeft (L : ℝ) :
    MeasurePreserving (fun x : R3 => reflect0Lin (x - reflect0Shift L)) volume volume :=
  measurePreserving_reflect0Lin.comp (measurePreserving_shiftLeft L)

/-- Change of variables from `boxSetND e3 L` to `leftHalfBox3 L`. -/
lemma integral_box3_comp_shiftLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (f : R3 → E) :
    ∫ x in boxSetND e3 L, f (x - reflect0Shift L) =
      ∫ y in leftHalfBox3 L, f y := by
  have hemb := measurableEmbedding_subRight (reflect0Shift L)
  have hmp := measurePreserving_shiftLeft L
  have h := hmp.setIntegral_preimage_emb hemb f (leftHalfBox3 L)
  have hpre : (fun x : R3 => x - reflect0Shift L) ⁻¹' leftHalfBox3 L = boxSetND e3 L :=
    Set.preimage_image_eq _ hemb.injective
  rwa [hpre] at h

/-- Change of variables from `boxSetND e3 L` to `rightHalfBox3 L`. -/
lemma integral_box3_comp_reflectShiftLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (f : R3 → E) :
    ∫ x in boxSetND e3 L, f (reflect0Lin (x - reflect0Shift L)) =
      ∫ y in rightHalfBox3 L, f y := by
  have hemb : MeasurableEmbedding (fun x : R3 => reflect0Lin (x - reflect0Shift L)) :=
    reflect0Lin.toHomeomorph.measurableEmbedding.comp
      (measurableEmbedding_subRight (reflect0Shift L))
  have hmp := measurePreserving_reflectShiftLeft L
  have h := hmp.setIntegral_preimage_emb hemb f (rightHalfBox3 L)
  have hpre : (fun x : R3 => reflect0Lin (x - reflect0Shift L)) ⁻¹' rightHalfBox3 L =
      boxSetND e3 L := Set.preimage_image_eq _ hemb.injective
  rwa [hpre] at h

/-- `leftHalfBox3 L` and `rightHalfBox3 L` overlap only inside the hyperplane `{y 0 = 0}`,
which has Lebesgue measure zero. -/
lemma ae_disjoint_left_right_halfBox3 (L : ℝ) :
    AEDisjoint volume (leftHalfBox3 L) (rightHalfBox3 L) := by
  have hsub : leftHalfBox3 L ∩ rightHalfBox3 L ⊆ {y : R3 | ⟪y, e3 0⟫ = 0} := by
    rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hEq⟩⟩
    have h01 := hx₁ 0
    have h02 := hx₂ 0
    rw [isakov_inner_e3_left 0] at h01 h02
    change ⟪x₁ - reflect0Shift L, e3 0⟫ = 0
    rw [isakov_inner_e3_right 0]
    have hcoord := congrArg (fun v : R3 => v 0) hEq
    simp only [reflect0Lin_apply_0, reflect0Shift_apply_0, PiLp.sub_apply] at hcoord ⊢
    linarith [h01.2, h02.2]
  have hker : volume {y : R3 | ⟪y, e3 0⟫ = 0} = 0 := by
    have hne : (innerSL ℝ (e3 0)).ker ≠ ⊤ := by
      intro htop
      have hmem : e3 0 ∈ (innerSL ℝ (e3 0)).ker := by rw [htop]; trivial
      change ⟪e3 0, e3 0⟫ = 0 at hmem
      rw [real_inner_self_eq_norm_sq, e3.orthonormal.1 0, one_pow] at hmem
      exact one_ne_zero hmem
    have hset : {y : R3 | ⟪y, e3 0⟫ = 0} = ((innerSL ℝ (e3 0)).ker : Set R3) := by
      ext y; simp [real_inner_comm]
    rw [hset]
    exact Measure.addHaar_submodule volume _ hne
  exact measure_mono_null hsub hker

/-- Any continuous function `F : R3 → ℂ` vanishing outside `leftHalfBox3 L ∪ rightHalfBox3 L`
(in particular, any expression multiplied by `shiftedPullbackA` or `shiftedEvenQ`) satisfies:
`∫_{Q_{2L}} F = ∫_{leftHalfBox3 L} F + ∫_{rightHalfBox3 L} F`. -/
lemma integral_doubleBox_eq_left_add_right {L : ℝ} (hL : 0 < L)
    {F : R3 → ℂ} (hF_int : IntegrableOn F (boxSetND e3 (2 * L)) volume)
    (hF_zero : ∀ y ∈ boxSetND e3 (2 * L),
      y ∉ leftHalfBox3 L → y ∉ rightHalfBox3 L → F y = 0) :
    ∫ y in boxSetND e3 (2 * L), F y =
      (∫ y in leftHalfBox3 L, F y) + (∫ y in rightHalfBox3 L, F y) := by
  have hunion_sub : leftHalfBox3 L ∪ rightHalfBox3 L ⊆ boxSetND e3 (2 * L) :=
    Set.union_subset (leftHalfBox3_subset_double hL) (rightHalfBox3_subset_double hL)
  have h1 : ∫ y in boxSetND e3 (2 * L), F y =
      ∫ y in leftHalfBox3 L ∪ rightHalfBox3 L, F y := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_boxSetND e3 (2 * L)).nullMeasurableSet hunion_sub
    filter_upwards with y hy
    have hnot : y ∉ leftHalfBox3 L ∧ y ∉ rightHalfBox3 L := by
      simpa [Set.mem_sdiff, Set.mem_union, not_or] using hy.2
    exact hF_zero y hy.1 hnot.1 hnot.2
  rw [h1]
  exact setIntegral_union₀ (ae_disjoint_left_right_halfBox3 L)
    (measurableSet_rightHalfBox3 L).nullMeasurableSet
    (hF_int.mono_set (leftHalfBox3_subset_double hL))
    (hF_int.mono_set (rightHalfBox3_subset_double hL))

/-- `L²(Q_L)` residual bound for `oddReflectedFun L u` in terms of the doubled-cube `L²(Q_{2L})`
residual of `u`! -/
lemma oddReflectedFun_L2_residual_le {L σ : ℝ} (hL : 0 < L)
    {A : R3 → EuclideanSpace ℝ (Fin 3)} {q : R3 → ℝ}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j))
    (hA_c : Continuous A) (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    (hq_c : Continuous q) (hq_supp : ∀ x, x ∉ boxSetND e3 L → q x = 0)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) :
    Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A σ q (oddReflectedFun L u) x‖ ^ 2) ≤
      2 * Real.sqrt (∫ y in boxSetND e3 (2 * L),
        ‖magSchrodOpC (shiftedPullbackA L A) σ (shiftedEvenQ L q) u y‖ ^ 2) := by
  set tA := shiftedPullbackA L A
  set tq := shiftedEvenQ L q
  set g : R3 → ℝ := fun y => ‖magSchrodOpC tA σ tq u y‖ ^ 2
  have hg_cont : Continuous g := by
    have htA_cd := shiftedPullbackA_contDiff (L := L) hA_cd
    have htA_c := shiftedPullbackA_continuous (L := L) hA_c
    have htq_c := shiftedEvenQ_continuous (L := L) hq_c
    have hop_c : Continuous (magSchrodOpC tA σ tq u) := by
      unfold magSchrodOpC
      have hlap_c : Continuous (laplacian u) := by
        have hEq : laplacian u = fun y => ∑ j : Fin 3, dirDeriv e3 j (dirDeriv e3 j u) y :=
          funext fun y => by
            rw [laplacian_eq_sum_dirDeriv2 e3 u y]
            exact Finset.sum_congr rfl fun j _ => mfr_dirDeriv2_eq_dirDeriv_dirDeriv e3 j hu y
        rw [hEq]
        exact isakov_cont_finset_sum _ fun j _ =>
          (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
            (((ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp
              (hu.fderiv_right (m := 1) (by norm_num))).continuous_fderiv (by norm_num))
      have hgrad_c : Continuous (fun y => ∑ j : Fin 3, (tA y j : ℂ) * dirDeriv e3 j u y) :=
        isakov_cont_finset_sum _ fun j _ =>
          (Complex.continuous_ofReal.comp ((htA_cd j).continuous)).mul
            ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
              (hu.continuous_fderiv (by norm_num)))
      have hdiv_c : Continuous (fun y => ∑ j : Fin 3,
          (dirDerivR e3 j (fun z => tA z j) y : ℂ)) :=
        isakov_cont_finset_sum _ fun j _ =>
          Complex.continuous_ofReal.comp
            ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp
              ((htA_cd j).continuous_fderiv (by norm_num)))
      exact (((hlap_c.neg.sub (continuous_const.mul hgrad_c)).add
        ((Complex.continuous_ofReal.comp ((htA_c.norm.pow 2).add htq_c)).mul hu.continuous)).sub
        ((continuous_const.mul hdiv_c).mul hu.continuous))
    exact hop_c.norm.pow 2
  have hg_int2 : IntegrableOn g (boxSetND e3 (2 * L)) volume :=
    integrableOn_boxSetND_of_continuousR e3 (2 * L) hg_cont
  have h1_int : IntegrableOn (fun x => g (x - reflect0Shift L)) (boxSetND e3 L) volume := by
    have hc : Continuous (fun x : R3 => g (x - reflect0Shift L)) :=
      hg_cont.comp (continuous_id.sub continuous_const)
    exact integrableOn_boxSetND_of_continuousR e3 L hc
  have h2_int : IntegrableOn (fun x => g (reflect0Lin (x - reflect0Shift L)))
      (boxSetND e3 L) volume := by
    have hc : Continuous (fun x : R3 => g (reflect0Lin (x - reflect0Shift L))) :=
      hg_cont.comp (reflect0Lin.continuous.comp (continuous_id.sub continuous_const))
    exact integrableOn_boxSetND_of_continuousR e3 L hc
  have hpt : ∀ x ∈ boxSetND e3 L,
      ‖magSchrodOpC A σ q (oddReflectedFun L u) x‖ ^ 2 ≤
        2 * g (x - reflect0Shift L) + 2 * g (reflect0Lin (x - reflect0Shift L)) := by
    intro x hx
    rw [magSchrodOpC_oddReflectedFun_eq hL hA_cd hA_c hA_supp hq_c hq_supp hu
      (boxSetND_subset_closedBox3 L hx)]
    set a := magSchrodOpC tA σ tq u (x - reflect0Shift L)
    set b := magSchrodOpC tA σ tq u (reflect0Lin (x - reflect0Shift L))
    have htri : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
    have hsq : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have hnn : 0 ≤ ‖a - b‖ := norm_nonneg _
    dsimp only [g]
    nlinarith
  have hop_odd_int : IntegrableOn (fun x => ‖magSchrodOpC A σ q (oddReflectedFun L u) x‖ ^ 2)
      (boxSetND e3 L) volume := by
    have hodd_cd := oddReflectedFun_contDiff2 L hu
    have hop_c : Continuous (magSchrodOpC A σ q (oddReflectedFun L u)) := by
      unfold magSchrodOpC
      have hlap_c : Continuous (laplacian (oddReflectedFun L u)) := by
        have hEq : laplacian (oddReflectedFun L u) =
            fun y => ∑ j : Fin 3, dirDeriv e3 j (dirDeriv e3 j (oddReflectedFun L u)) y :=
          funext fun y => by
            rw [laplacian_eq_sum_dirDeriv2 e3 _ y]
            exact Finset.sum_congr rfl fun j _ =>
              mfr_dirDeriv2_eq_dirDeriv_dirDeriv e3 j hodd_cd y
        rw [hEq]
        exact isakov_cont_finset_sum _ fun j _ =>
          (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
            (((ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp
              (hodd_cd.fderiv_right (m := 1) (by norm_num))).continuous_fderiv (by norm_num))
      have hgrad_c : Continuous (fun y =>
          ∑ j : Fin 3, (A y j : ℂ) * dirDeriv e3 j (oddReflectedFun L u) y) :=
        isakov_cont_finset_sum _ fun j _ =>
          (Complex.continuous_ofReal.comp ((hA_cd j).continuous)).mul
            ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
              (hodd_cd.continuous_fderiv (by norm_num)))
      have hdiv_c : Continuous (fun y => ∑ j : Fin 3,
          (dirDerivR e3 j (fun z => A z j) y : ℂ)) :=
        isakov_cont_finset_sum _ fun j _ =>
          Complex.continuous_ofReal.comp
            ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp
              ((hA_cd j).continuous_fderiv (by norm_num)))
      exact (((hlap_c.neg.sub (continuous_const.mul hgrad_c)).add
        ((Complex.continuous_ofReal.comp ((hA_c.norm.pow 2).add hq_c)).mul hodd_cd.continuous)).sub
        ((continuous_const.mul hdiv_c).mul hodd_cd.continuous))
    exact integrableOn_boxSetND_of_continuousR e3 L (hop_c.norm.pow 2)
  have hint_le : ∫ x in boxSetND e3 L, ‖magSchrodOpC A σ q (oddReflectedFun L u) x‖ ^ 2 ≤
      4 * ∫ y in boxSetND e3 (2 * L), g y := by
    calc ∫ x in boxSetND e3 L, ‖magSchrodOpC A σ q (oddReflectedFun L u) x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L,
            (2 * g (x - reflect0Shift L) + 2 * g (reflect0Lin (x - reflect0Shift L))) :=
          setIntegral_mono_on hop_odd_int ((h1_int.const_mul 2).add (h2_int.const_mul 2))
            (measurableSet_boxSetND e3 L) hpt
      _ = 2 * (∫ x in boxSetND e3 L, g (x - reflect0Shift L)) +
          2 * (∫ x in boxSetND e3 L, g (reflect0Lin (x - reflect0Shift L))) := by
          rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = 2 * (∫ y in leftHalfBox3 L, g y) + 2 * (∫ y in rightHalfBox3 L, g y) := by
          rw [integral_box3_comp_shiftLeft L g, integral_box3_comp_reflectShiftLeft L g]
      _ ≤ 2 * (∫ y in boxSetND e3 (2 * L), g y) + 2 * (∫ y in boxSetND e3 (2 * L), g y) := by
          have hg_nn : ∀ y, 0 ≤ g y := fun y => sq_nonneg _
          have hL1 := setIntegral_mono_set hg_int2 (Filter.Eventually.of_forall hg_nn)
            (Filter.Eventually.of_forall (leftHalfBox3_subset_double hL))
          have hR1 := setIntegral_mono_set hg_int2 (Filter.Eventually.of_forall hg_nn)
            (Filter.Eventually.of_forall (rightHalfBox3_subset_double hL))
          linarith
      _ = 4 * ∫ y in boxSetND e3 (2 * L), g y := by ring
  calc Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A σ q (oddReflectedFun L u) x‖ ^ 2)
      ≤ Real.sqrt (4 * ∫ y in boxSetND e3 (2 * L), g y) := Real.sqrt_le_sqrt hint_le
    _ = 2 * Real.sqrt (∫ y in boxSetND e3 (2 * L), g y) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have h4 : Real.sqrt 4 = 2 := by norm_num
        rw [h4]

/-- `H¹(Q_L)` norm bound for `embH1Mag` of `oddReflectedFun L u` in terms of the doubled-cube
`H¹(Q_{2L})` norm of `u`. -/
lemma norm_embH1Mag_oddReflectedFun_le {L : ℝ} (hL : 0 < L)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) :
    let uo := oddReflectedFun L u
    let huo := oddReflectedFun_contDiff2 L hu
    let g := embH1Mag L hL (fun x => (uo x).re) (fun x => (uo x).im)
      ((Complex.reCLM.contDiff.comp huo).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp huo).of_le (by norm_num))
    ‖g‖ ≤ 2 * Real.sqrt (∫ y in boxSetND e3 (2 * L),
      ‖u y‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j u y‖ ^ 2) := by
  intro uo huo g
  have hg_sq : ‖g‖ ^ 2 = ∫ x in boxSetND e3 L,
      ‖uo x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j uo x‖ ^ 2 := by
    have hre1 : ContDiff ℝ 1 (fun x => (uo x).re) :=
      (Complex.reCLM.contDiff.comp huo).of_le (by norm_num)
    have him1 : ContDiff ℝ 1 (fun x => (uo x).im) :=
      (Complex.imCLM.contDiff.comp huo).of_le (by norm_num)
    set gre := embH1 L hL (fun x => (uo x).re) hre1
    set gim := embH1 L hL (fun x => (uo x).im) him1
    have hsq_emb : ‖g‖ ^ 2 = ‖gre‖ ^ 2 + ‖gim‖ ^ 2 := by
      dsimp only [g]; unfold embH1Mag; rw [h1C_norm_sq]
    rw [hsq_emb, h1_norm_sq_eq L gre, h1_norm_sq_eq L gim, h1ValNormSq_embH1 hL hre1,
      h1ValNormSq_embH1 hL him1, h1GradNormSq_embH1 hL hre1, h1GradNormSq_embH1 hL him1]
    have hc_vr : Continuous (fun x => ((uo x).re) ^ 2) := hre1.continuous.pow 2
    have hc_vi : Continuous (fun x => ((uo x).im) ^ 2) := him1.continuous.pow 2
    have hc_gr : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (uo y).re) x j) ^ 2) :=
      isakov_cont_finset_sum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (hre1.continuous_fderiv (by simp))).pow 2
    have hc_gi : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (uo y).im) x j) ^ 2) :=
      isakov_cont_finset_sum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (him1.continuous_fderiv (by simp))).pow 2
    have heq_b3 : boxSetND b3 L = boxSetND e3 L := rfl
    rw [heq_b3]
    have hc_r : Continuous (fun x => ((uo x).re) ^ 2 +
        ∑ j : Fin 3, (gradVec (fun y => (uo y).re) x j) ^ 2) := hc_vr.add hc_gr
    have hc_i : Continuous (fun x => ((uo x).im) ^ 2 +
        ∑ j : Fin 3, (gradVec (fun y => (uo y).im) x j) ^ 2) := hc_vi.add hc_gi
    rw [← integral_add (integrableOn_boxSetND_of_continuousR e3 L hc_vr)
      (integrableOn_boxSetND_of_continuousR e3 L hc_gr),
      ← integral_add (integrableOn_boxSetND_of_continuousR e3 L hc_vi)
      (integrableOn_boxSetND_of_continuousR e3 L hc_gi),
      ← integral_add (integrableOn_boxSetND_of_continuousR e3 L hc_r)
      (integrableOn_boxSetND_of_continuousR e3 L hc_i)]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    have hnorm_w : ‖uo x‖ ^ 2 = ((uo x).re) ^ 2 + ((uo x).im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnorm_dw : ∀ j : Fin 3,
        ‖dirDeriv e3 j uo x‖ ^ 2 =
          (gradVec (fun y => (uo y).re) x j) ^ 2 + (gradVec (fun y => (uo y).im) x j) ^ 2 := by
      intro j
      have hre_d : gradVec (fun y => (uo y).re) x j = (dirDeriv e3 j uo x).re := by
        unfold gradVec dirDeriv
        have h1 := (Complex.reCLM.hasFDerivAt.comp x
          (huo.differentiable (by norm_num) x).hasFDerivAt).fderiv
        change fderiv ℝ (⇑Complex.reCLM ∘ uo) x (EuclideanSpace.single j 1) = _
        rw [h1, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
        simp only [e3, EuclideanSpace.basisFun_apply]; rfl
      have him_d : gradVec (fun y => (uo y).im) x j = (dirDeriv e3 j uo x).im := by
        unfold gradVec dirDeriv
        have h1 := (Complex.imCLM.hasFDerivAt.comp x
          (huo.differentiable (by norm_num) x).hasFDerivAt).fderiv
        change fderiv ℝ (⇑Complex.imCLM ∘ uo) x (EuclideanSpace.single j 1) = _
        rw [h1, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
        simp only [e3, EuclideanSpace.basisFun_apply]; rfl
      rw [hre_d, him_d, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp_rw [hnorm_w, hnorm_dw, Finset.sum_add_distrib]; ring
  set F : R3 → ℝ := fun y => ‖u y‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j u y‖ ^ 2
  have hF_cont : Continuous F :=
    (hu.continuous.norm.pow 2).add (isakov_cont_finset_sum _ fun j _ =>
      (((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
        (hu.continuous_fderiv (by norm_num))).norm.pow 2))
  have hF_int2 : IntegrableOn F (boxSetND e3 (2 * L)) volume :=
    integrableOn_boxSetND_of_continuousR e3 (2 * L) hF_cont
  have h1_int : IntegrableOn (fun x => F (x - reflect0Shift L)) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L (hF_cont.comp (continuous_id.sub continuous_const))
  have h2_int : IntegrableOn (fun x => F (reflect0Lin (x - reflect0Shift L)))
      (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousR e3 L
      (hF_cont.comp (reflect0Lin.continuous.comp (continuous_id.sub continuous_const)))
  have huo_int : IntegrableOn (fun x => ‖uo x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j uo x‖ ^ 2)
      (boxSetND e3 L) volume := by
    have hc : Continuous (fun x => ‖uo x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j uo x‖ ^ 2) :=
      (huo.continuous.norm.pow 2).add (isakov_cont_finset_sum _ fun j _ =>
        (((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (huo.continuous_fderiv (by norm_num))).norm.pow 2))
    exact integrableOn_boxSetND_of_continuousR e3 L hc
  have hpt : ∀ x ∈ boxSetND e3 L,
      ‖uo x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j uo x‖ ^ 2 ≤
        2 * F (x - reflect0Shift L) + 2 * F (reflect0Lin (x - reflect0Shift L)) := by
    intro x _
    have h0 : ‖uo x‖ ^ 2 ≤
        2 * ‖u (x - reflect0Shift L)‖ ^ 2 + 2 * ‖u (reflect0Lin (x - reflect0Shift L))‖ ^ 2 := by
      dsimp only [uo, oddReflectedFun]
      have htri := norm_sub_le (u (x - reflect0Shift L)) (u (reflect0Lin (x - reflect0Shift L)))
      have hnn := norm_nonneg (u (x - reflect0Shift L) - u (reflect0Lin (x - reflect0Shift L)))
      nlinarith [sq_nonneg (‖u (x - reflect0Shift L)‖ - ‖u (reflect0Lin (x - reflect0Shift L))‖)]
    have hsum : ∑ j : Fin 3, ‖dirDeriv e3 j uo x‖ ^ 2 ≤
        ∑ j : Fin 3, (2 * ‖dirDeriv e3 j u (x - reflect0Shift L)‖ ^ 2 +
          2 * ‖dirDeriv e3 j u (reflect0Lin (x - reflect0Shift L))‖ ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [dirDeriv_oddReflectedFun L j (hu.differentiable (by norm_num)) x]
      set a := dirDeriv e3 j u (x - reflect0Shift L)
      set b := ((if j = 0 then (-1 : ℝ) else 1) : ℂ) *
        dirDeriv e3 j u (reflect0Lin (x - reflect0Shift L))
      have hb_norm : ‖b‖ = ‖dirDeriv e3 j u (reflect0Lin (x - reflect0Shift L))‖ := by
        dsimp only [b]; rw [norm_mul]
        have hs : ‖((if j = 0 then (-1 : ℝ) else 1) : ℂ)‖ = 1 := by
          split_ifs <;> simp
        rw [hs, one_mul]
      have htri := norm_sub_le a b
      have hnn := norm_nonneg (a - b)
      rw [hb_norm] at htri
      nlinarith [sq_nonneg (‖a‖ - ‖dirDeriv e3 j u (reflect0Lin (x - reflect0Shift L))‖)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    dsimp only [F]; linarith
  have hsq_le : ‖g‖ ^ 2 ≤ 4 * ∫ y in boxSetND e3 (2 * L), F y := by
    rw [hg_sq]
    calc ∫ x in boxSetND e3 L, (‖uo x‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j uo x‖ ^ 2)
        ≤ ∫ x in boxSetND e3 L,
            (2 * F (x - reflect0Shift L) + 2 * F (reflect0Lin (x - reflect0Shift L))) :=
          setIntegral_mono_on huo_int ((h1_int.const_mul 2).add (h2_int.const_mul 2))
            (measurableSet_boxSetND e3 L) hpt
      _ = 2 * (∫ y in leftHalfBox3 L, F y) + 2 * (∫ y in rightHalfBox3 L, F y) := by
          rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
            integral_const_mul, integral_const_mul,
            integral_box3_comp_shiftLeft L F, integral_box3_comp_reflectShiftLeft L F]
      _ ≤ 2 * (∫ y in boxSetND e3 (2 * L), F y) + 2 * (∫ y in boxSetND e3 (2 * L), F y) := by
          have hF_nn : ∀ y, 0 ≤ F y := fun y => add_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hL1 := setIntegral_mono_set hF_int2 (Filter.Eventually.of_forall hF_nn)
            (Filter.Eventually.of_forall (leftHalfBox3_subset_double hL))
          have hR1 := setIntegral_mono_set hF_int2 (Filter.Eventually.of_forall hF_nn)
            (Filter.Eventually.of_forall (rightHalfBox3_subset_double hL))
          linarith
      _ = 4 * ∫ y in boxSetND e3 (2 * L), F y := by ring
  calc ‖g‖ = Real.sqrt (‖g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg g)).symm
    _ ≤ Real.sqrt (4 * ∫ y in boxSetND e3 (2 * L), F y) := Real.sqrt_le_sqrt hsq_le
    _ = 2 * Real.sqrt (∫ y in boxSetND e3 (2 * L), F y) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have h4 : Real.sqrt 4 = 2 := by norm_num
        rw [h4]

/-- Magnetic Alessandrini integrand for `(A₁, q₁), (A₂, q₂)` on `(w₁, w₂)`. -/
def magAlessIntegrand (A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)) (q₁ q₂ : R3 → ℝ)
    (w₁ w₂ : R3 → ℂ) (x : R3) : ℂ :=
  (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j w₁ x * conj (w₂ x) +
    Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * w₁ x * conj (dirDeriv e3 j w₂ x))) +
  (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * w₁ x * conj (w₂ x))

/-- Cross-term integrand `12`: `(u₁ (x - c₀), u₂ (R₀ (x - c₀)))` in the odd-reflected magnetic
Alessandrini expansion on `Q_L`. -/
def magAlessCross12 (L : ℝ) (A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)) (q₁ q₂ : R3 → ℝ)
    (u₁ u₂ : R3 → ℂ) (x : R3) : ℂ :=
  let y := x - reflect0Shift L
  let ry := reflect0Lin y
  (∑ j : Fin 3,
    (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j u₁ y * conj (u₂ ry) +
     Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * u₁ y *
       ((if j = 0 then (-1 : ℝ) else 1) : ℂ) * conj (dirDeriv e3 j u₂ ry))) +
  (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * u₁ y * conj (u₂ ry))

/-- Cross-term integrand `21`: `(u₁ (R₀ (x - c₀)), u₂ (x - c₀))` in the odd-reflected magnetic
Alessandrini expansion on `Q_L`. -/
def magAlessCross21 (L : ℝ) (A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)) (q₁ q₂ : R3 → ℝ)
    (u₁ u₂ : R3 → ℂ) (x : R3) : ℂ :=
  let y := x - reflect0Shift L
  let ry := reflect0Lin y
  (∑ j : Fin 3,
    (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
       ((if j = 0 then (-1 : ℝ) else 1) : ℂ) * dirDeriv e3 j u₁ ry * conj (u₂ y) +
     Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * u₁ ry * conj (dirDeriv e3 j u₂ y))) +
  (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * u₁ ry * conj (u₂ y))

/-- Exact 4-term decomposition of the `Q_L` odd-reflected magnetic Alessandrini integral into the
exact doubled-cube `Q_{2L}` full-data Alessandrini integral minus the two cross terms! -/
theorem oddReflected_magAlessIntegrand_decomp {L : ℝ} (hL : 0 < L)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_supp : ∀ x, x ∉ boxSetND e3 L → A₁ x = 0)
    (hA₂_supp : ∀ x, x ∉ boxSetND e3 L → A₂ x = 0)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_supp : ∀ x, x ∉ boxSetND e3 L → q₁ x = 0)
    (hq₂_supp : ∀ x, x ∉ boxSetND e3 L → q₂ x = 0)
    {u₁ u₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) :
    ∫ y in boxSetND e3 (2 * L),
      magAlessIntegrand (shiftedPullbackA L A₁) (shiftedPullbackA L A₂)
        (shiftedEvenQ L q₁) (shiftedEvenQ L q₂) u₁ u₂ y =
    (∫ x in boxSetND e3 L,
      magAlessIntegrand A₁ A₂ q₁ q₂ (oddReflectedFun L u₁) (oddReflectedFun L u₂) x) +
    (∫ x in boxSetND e3 L, magAlessCross12 L A₁ A₂ q₁ q₂ u₁ u₂ x) +
    (∫ x in boxSetND e3 L, magAlessCross21 L A₁ A₂ q₁ q₂ u₁ u₂ x) := by
  set tA₁ := shiftedPullbackA L A₁
  set tA₂ := shiftedPullbackA L A₂
  set tq₁ := shiftedEvenQ L q₁
  set tq₂ := shiftedEvenQ L q₂
  set F : R3 → ℂ := magAlessIntegrand tA₁ tA₂ tq₁ tq₂ u₁ u₂
  have hdu1_c : ∀ j : Fin 3, Continuous (dirDeriv e3 j u₁) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hu₁.continuous_fderiv (by norm_num))
  have hdu2_c : ∀ j : Fin 3, Continuous (dirDeriv e3 j u₂) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hu₂.continuous_fderiv (by norm_num))
  have htA1_c := shiftedPullbackA_continuous (L := L) hA₁_c
  have htA2_c := shiftedPullbackA_continuous (L := L) hA₂_c
  have htq1_c := shiftedEvenQ_continuous (L := L) hq₁_c
  have htq2_c := shiftedEvenQ_continuous (L := L) hq₂_c
  have hF_cont : Continuous F := by
    unfold F magAlessIntegrand
    have hsum_c : Continuous (fun y : R3 => ∑ j : Fin 3,
        (-Complex.I * ((tA₁ y j - tA₂ y j : ℝ) : ℂ) * dirDeriv e3 j u₁ y * conj (u₂ y) +
         Complex.I * ((tA₁ y j - tA₂ y j : ℝ) : ℂ) * u₁ y * conj (dirDeriv e3 j u₂ y))) :=
      isakov_cont_finset_sum _ fun j _ => by
        have hcA : Continuous (fun y : R3 => ((tA₁ y j - tA₂ y j : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (((EuclideanSpace.proj j).continuous.comp htA1_c).sub
              ((EuclideanSpace.proj j).continuous.comp htA2_c))
        exact ((continuous_const.mul hcA).mul (hdu1_c j)).mul
          (Complex.continuous_conj.comp hu₂.continuous) |>.add
            (((continuous_const.mul hcA).mul hu₁.continuous).mul
              (Complex.continuous_conj.comp (hdu2_c j)))
    have hpot_c : Continuous (fun y : R3 =>
        (((‖tA₁ y‖ ^ 2 - ‖tA₂ y‖ ^ 2 + tq₁ y - tq₂ y : ℝ) : ℂ) * u₁ y * conj (u₂ y))) :=
      ((Complex.continuous_ofReal.comp
        ((((htA1_c.norm.pow 2).sub (htA2_c.norm.pow 2)).add htq1_c).sub htq2_c)).mul
        hu₁.continuous).mul (Complex.continuous_conj.comp hu₂.continuous)
    exact hsum_c.add hpot_c
  have hF_int2 : IntegrableOn F (boxSetND e3 (2 * L)) volume :=
    integrableOn_boxSetND_of_continuousC e3 (2 * L) hF_cont
  have hF_zero : ∀ y ∈ boxSetND e3 (2 * L),
      y ∉ leftHalfBox3 L → y ∉ rightHalfBox3 L → F y = 0 := by
    intro y _ hnl hnr
    have hA1z : tA₁ y = 0 := by
      dsimp only [tA₁]
      by_cases hy0 : y 0 ≤ 0
      · rw [shiftedPullbackA_eq_left hL hA₁_c hA₁_supp hy0]
        apply hA₁_supp
        intro hm; apply hnl; exact ⟨y + reflect0Shift L, hm, add_sub_cancel_right y _⟩
      · rw [shiftedPullbackA_eq_right hL hA₁_c hA₁_supp (le_of_not_ge hy0)]
        have h0 : A₁ (reflect0Lin y + reflect0Shift L) = 0 := by
          apply hA₁_supp
          intro hm; apply hnr
          exact ⟨reflect0Lin y + reflect0Shift L, hm, by
            dsimp only; rw [add_sub_cancel_right, reflect0Lin_involutive]⟩
        rw [h0, map_zero]
    have hA2z : tA₂ y = 0 := by
      dsimp only [tA₂]
      by_cases hy0 : y 0 ≤ 0
      · rw [shiftedPullbackA_eq_left hL hA₂_c hA₂_supp hy0]
        apply hA₂_supp
        intro hm; apply hnl; exact ⟨y + reflect0Shift L, hm, add_sub_cancel_right y _⟩
      · rw [shiftedPullbackA_eq_right hL hA₂_c hA₂_supp (le_of_not_ge hy0)]
        have h0 : A₂ (reflect0Lin y + reflect0Shift L) = 0 := by
          apply hA₂_supp
          intro hm; apply hnr
          exact ⟨reflect0Lin y + reflect0Shift L, hm, by
            dsimp only; rw [add_sub_cancel_right, reflect0Lin_involutive]⟩
        rw [h0, map_zero]
    have hq1z : tq₁ y = 0 := by
      dsimp only [tq₁]
      by_cases hy0 : y 0 ≤ 0
      · rw [shiftedEvenQ_eq_left hL hq₁_c hq₁_supp hy0]
        apply hq₁_supp
        intro hm; apply hnl; exact ⟨y + reflect0Shift L, hm, add_sub_cancel_right y _⟩
      · rw [shiftedEvenQ_eq_right hL hq₁_c hq₁_supp (le_of_not_ge hy0)]
        apply hq₁_supp
        intro hm; apply hnr
        exact ⟨reflect0Lin y + reflect0Shift L, hm, by
          dsimp only; rw [add_sub_cancel_right, reflect0Lin_involutive]⟩
    have hq2z : tq₂ y = 0 := by
      dsimp only [tq₂]
      by_cases hy0 : y 0 ≤ 0
      · rw [shiftedEvenQ_eq_left hL hq₂_c hq₂_supp hy0]
        apply hq₂_supp
        intro hm; apply hnl; exact ⟨y + reflect0Shift L, hm, add_sub_cancel_right y _⟩
      · rw [shiftedEvenQ_eq_right hL hq₂_c hq₂_supp (le_of_not_ge hy0)]
        apply hq₂_supp
        intro hm; apply hnr
        exact ⟨reflect0Lin y + reflect0Shift L, hm, by
          dsimp only; rw [add_sub_cancel_right, reflect0Lin_involutive]⟩
    simp [F, magAlessIntegrand, hA1z, hA2z, hq1z, hq2z]
  rw [integral_doubleBox_eq_left_add_right hL hF_int2 hF_zero,
    ← integral_box3_comp_shiftLeft L F, ← integral_box3_comp_reflectShiftLeft L F]
  -- Pointwise algebraic identity on `boxSetND e3 L`:
  -- `F (x - c₀) + F (R₀ (x - c₀)) = oddIntegrand x + cross12 x + cross21 x`!
  have hpt : ∀ x ∈ boxSetND e3 L,
      F (x - reflect0Shift L) + F (reflect0Lin (x - reflect0Shift L)) =
        magAlessIntegrand A₁ A₂ q₁ q₂ (oddReflectedFun L u₁) (oddReflectedFun L u₂) x +
        magAlessCross12 L A₁ A₂ q₁ q₂ u₁ u₂ x +
        magAlessCross21 L A₁ A₂ q₁ q₂ u₁ u₂ x := by
    intro x hx
    have hx_cl := boxSetND_subset_closedBox3 L hx
    have hx0 : x 0 ≤ L / 2 := (isakov_mem_closedBox3_coord hx_cl 0).2
    have hy0 : (x - reflect0Shift L) 0 ≤ 0 := by simp [reflect0Shift_apply_0]; linarith
    have hry0 : 0 ≤ (reflect0Lin (x - reflect0Shift L)) 0 := by
      simp [reflect0Lin_apply_0, reflect0Shift_apply_0]; linarith
    have htA1_L : tA₁ (x - reflect0Shift L) = A₁ x := by
      dsimp only [tA₁]; rw [shiftedPullbackA_eq_left hL hA₁_c hA₁_supp hy0, sub_add_cancel]
    have htA2_L : tA₂ (x - reflect0Shift L) = A₂ x := by
      dsimp only [tA₂]; rw [shiftedPullbackA_eq_left hL hA₂_c hA₂_supp hy0, sub_add_cancel]
    have htq1_L : tq₁ (x - reflect0Shift L) = q₁ x := by
      dsimp only [tq₁]; rw [shiftedEvenQ_eq_left hL hq₁_c hq₁_supp hy0, sub_add_cancel]
    have htq2_L : tq₂ (x - reflect0Shift L) = q₂ x := by
      dsimp only [tq₂]; rw [shiftedEvenQ_eq_left hL hq₂_c hq₂_supp hy0, sub_add_cancel]
    have htA1_R : tA₁ (reflect0Lin (x - reflect0Shift L)) = reflect0Lin (A₁ x) :=
      (shiftedPullbackA_reflect0Lin L A₁ _).trans (congrArg reflect0Lin htA1_L)
    have htA2_R : tA₂ (reflect0Lin (x - reflect0Shift L)) = reflect0Lin (A₂ x) :=
      (shiftedPullbackA_reflect0Lin L A₂ _).trans (congrArg reflect0Lin htA2_L)
    have htq1_R : tq₁ (reflect0Lin (x - reflect0Shift L)) = q₁ x :=
      (shiftedEvenQ_reflect0Lin L q₁ _).trans htq1_L
    have htq2_R : tq₂ (reflect0Lin (x - reflect0Shift L)) = q₂ x :=
      (shiftedEvenQ_reflect0Lin L q₂ _).trans htq2_L
    unfold F magAlessIntegrand magAlessCross12 magAlessCross21
    simp only [htA1_L, htA2_L, htq1_L, htq2_L, htA1_R, htA2_R, htq1_R, htq2_R,
      reflect0Lin.norm_map, oddReflectedFun,
      dirDeriv_oddReflectedFun L _ (hu₁.differentiable (by norm_num)) x,
      dirDeriv_oddReflectedFun L _ (hu₂.differentiable (by norm_num)) x]
    simp only [RingHom.map_sub, RingHom.map_mul, apply_ite (starRingEnd ℂ),
      Complex.conj_ofReal, map_one]
    have hsum_eq :
        (∑ j : Fin 3,
          (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j u₁ (x - reflect0Shift L) *
            conj (u₂ (x - reflect0Shift L)) +
          Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * u₁ (x - reflect0Shift L) *
            conj (dirDeriv e3 j u₂ (x - reflect0Shift L)))) +
        (∑ j : Fin 3,
          (-Complex.I * ((reflect0Lin (A₁ x) j - reflect0Lin (A₂ x) j : ℝ) : ℂ) *
            dirDeriv e3 j u₁ (reflect0Lin (x - reflect0Shift L)) *
            conj (u₂ (reflect0Lin (x - reflect0Shift L))) +
          Complex.I * ((reflect0Lin (A₁ x) j - reflect0Lin (A₂ x) j : ℝ) : ℂ) *
            u₁ (reflect0Lin (x - reflect0Shift L)) *
            conj (dirDeriv e3 j u₂ (reflect0Lin (x - reflect0Shift L))))) =
        (∑ j : Fin 3,
          (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (dirDeriv e3 j u₁ (x - reflect0Shift L) -
              ((if j = 0 then (-1 : ℝ) else 1) : ℂ) *
                dirDeriv e3 j u₁ (reflect0Lin (x - reflect0Shift L))) *
            (conj (u₂ (x - reflect0Shift L)) - conj (u₂ (reflect0Lin (x - reflect0Shift L)))) +
          Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (u₁ (x - reflect0Shift L) - u₁ (reflect0Lin (x - reflect0Shift L))) *
            (conj (dirDeriv e3 j u₂ (x - reflect0Shift L)) -
              ((if j = 0 then (-1 : ℝ) else 1) : ℂ) *
                conj (dirDeriv e3 j u₂ (reflect0Lin (x - reflect0Shift L)))))) +
        (∑ j : Fin 3,
          (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            dirDeriv e3 j u₁ (x - reflect0Shift L) *
            conj (u₂ (reflect0Lin (x - reflect0Shift L))) +
          Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * u₁ (x - reflect0Shift L) *
            ((if j = 0 then (-1 : ℝ) else 1) : ℂ) *
            conj (dirDeriv e3 j u₂ (reflect0Lin (x - reflect0Shift L))))) +
        (∑ j : Fin 3,
          (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            ((if j = 0 then (-1 : ℝ) else 1) : ℂ) *
            dirDeriv e3 j u₁ (reflect0Lin (x - reflect0Shift L)) *
            conj (u₂ (x - reflect0Shift L)) +
          Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            u₁ (reflect0Lin (x - reflect0Shift L)) *
            conj (dirDeriv e3 j u₂ (x - reflect0Shift L)))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [reflect0Lin_apply]
      by_cases hj : j = 0
      · subst hj; simp only [↓reduceIte, Complex.ofReal_sub, Complex.ofReal_neg,
          Complex.ofReal_one]; ring
      · simp only [hj, ↓reduceIte]; ring
    linear_combination hsum_eq
  -- Integrate both sides over `boxSetND e3 L`:
  have hFL_int : IntegrableOn (fun x => F (x - reflect0Shift L)) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousC e3 L (hF_cont.comp (continuous_id.sub continuous_const))
  have hFR_int : IntegrableOn (fun x => F (reflect0Lin (x - reflect0Shift L)))
      (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousC e3 L
      (hF_cont.comp (reflect0Lin.continuous.comp (continuous_id.sub continuous_const)))
  have hodd_c : Continuous (magAlessIntegrand A₁ A₂ q₁ q₂
      (oddReflectedFun L u₁) (oddReflectedFun L u₂)) := by
    have hu1o := oddReflectedFun_contDiff2 L hu₁
    have hu2o := oddReflectedFun_contDiff2 L hu₂
    unfold magAlessIntegrand
    refine (isakov_cont_finset_sum _ fun j _ => ?_).add ?_
    · have hcA : Continuous (fun x : R3 => ((A₁ x j - A₂ x j : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((EuclideanSpace.proj j).continuous.comp hA₁_c).sub
            ((EuclideanSpace.proj j).continuous.comp hA₂_c))
      have hd1o : Continuous (dirDeriv e3 j (oddReflectedFun L u₁)) :=
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hu1o.continuous_fderiv (by norm_num))
      have hd2o : Continuous (dirDeriv e3 j (oddReflectedFun L u₂)) :=
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
          (hu2o.continuous_fderiv (by norm_num))
      exact (((continuous_const.mul hcA).mul hd1o).mul
        (Complex.continuous_conj.comp hu2o.continuous)).add
        (((continuous_const.mul hcA).mul hu1o.continuous).mul
          (Complex.continuous_conj.comp hd2o))
    · exact ((Complex.continuous_ofReal.comp
        ((((hA₁_c.norm.pow 2).sub (hA₂_c.norm.pow 2)).add hq₁_c).sub hq₂_c)).mul
        hu1o.continuous).mul (Complex.continuous_conj.comp hu2o.continuous)
  have hc12_c : Continuous (magAlessCross12 L A₁ A₂ q₁ q₂ u₁ u₂) := by
    unfold magAlessCross12
    have hsh : Continuous (fun x : R3 => x - reflect0Shift L) := continuous_id.sub continuous_const
    have hrf : Continuous (fun x : R3 => reflect0Lin (x - reflect0Shift L)) :=
      reflect0Lin.continuous.comp hsh
    refine (isakov_cont_finset_sum _ fun j _ => ?_).add ?_
    · have hcA : Continuous (fun x : R3 => ((A₁ x j - A₂ x j : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((EuclideanSpace.proj j).continuous.comp hA₁_c).sub
            ((EuclideanSpace.proj j).continuous.comp hA₂_c))
      exact (((continuous_const.mul hcA).mul ((hdu1_c j).comp hsh)).mul
        (Complex.continuous_conj.comp (hu₂.continuous.comp hrf))).add
        ((((continuous_const.mul hcA).mul (hu₁.continuous.comp hsh)).mul continuous_const).mul
          (Complex.continuous_conj.comp ((hdu2_c j).comp hrf)))
    · exact ((Complex.continuous_ofReal.comp
        ((((hA₁_c.norm.pow 2).sub (hA₂_c.norm.pow 2)).add hq₁_c).sub hq₂_c)).mul
        (hu₁.continuous.comp hsh)).mul (Complex.continuous_conj.comp (hu₂.continuous.comp hrf))
  have hc21_c : Continuous (magAlessCross21 L A₁ A₂ q₁ q₂ u₁ u₂) := by
    unfold magAlessCross21
    have hsh : Continuous (fun x : R3 => x - reflect0Shift L) := continuous_id.sub continuous_const
    have hrf : Continuous (fun x : R3 => reflect0Lin (x - reflect0Shift L)) :=
      reflect0Lin.continuous.comp hsh
    refine (isakov_cont_finset_sum _ fun j _ => ?_).add ?_
    · have hcA : Continuous (fun x : R3 => ((A₁ x j - A₂ x j : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((EuclideanSpace.proj j).continuous.comp hA₁_c).sub
            ((EuclideanSpace.proj j).continuous.comp hA₂_c))
      exact ((((continuous_const.mul hcA).mul continuous_const).mul ((hdu1_c j).comp hrf)).mul
        (Complex.continuous_conj.comp (hu₂.continuous.comp hsh))).add
        (((continuous_const.mul hcA).mul (hu₁.continuous.comp hrf)).mul
          (Complex.continuous_conj.comp ((hdu2_c j).comp hsh)))
    · exact ((Complex.continuous_ofReal.comp
        ((((hA₁_c.norm.pow 2).sub (hA₂_c.norm.pow 2)).add hq₁_c).sub hq₂_c)).mul
        (hu₁.continuous.comp hrf)).mul (Complex.continuous_conj.comp (hu₂.continuous.comp hsh))
  have hodd_int : IntegrableOn (magAlessIntegrand A₁ A₂ q₁ q₂
      (oddReflectedFun L u₁) (oddReflectedFun L u₂)) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousC e3 L hodd_c
  have hc12_int : IntegrableOn (magAlessCross12 L A₁ A₂ q₁ q₂ u₁ u₂) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousC e3 L hc12_c
  have hc21_int : IntegrableOn (magAlessCross21 L A₁ A₂ q₁ q₂ u₁ u₂) (boxSetND e3 L) volume :=
    integrableOn_boxSetND_of_continuousC e3 L hc21_c
  rw [← integral_add hFL_int hFR_int,
    setIntegral_congr_fun (measurableSet_boxSetND e3 L) hpt]
  exact (integral_add (hodd_int.add hc12_int) hc21_int).trans
    (congrArg (· + _) (integral_add hodd_int hc12_int))

private lemma isakov_norm_real_add_I_real_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ≤ 2 * B := by
  have h1 : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖Complex.I * (b : ℂ)‖ = |b| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have htri := norm_add_le (a : ℂ) (Complex.I * (b : ℂ))
  rw [h1, h2] at htri
  linarith only [htri, ha, hb]

private lemma isakov_cplx_diff_form_eq
    {L M_A1 M_A2 M_q : ℝ} (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    {w₁ w₂ : R3 → ℂ} (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂) :
    let g := embH1Mag L hL (fun x => (w₁ x).re) (fun x => (w₁ x).im)
      ((Complex.reCLM.contDiff.comp hw₁).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw₁).of_le (by norm_num))
    let h := embH1Mag L hL (fun x => (w₂ x).re) (fun x => (w₂ x).im)
      ((Complex.reCLM.contDiff.comp hw₂).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw₂).of_le (by norm_num))
    let D := magSchrodBilinCLM hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b -
      magSchrodBilinCLM hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b
    ((D g h : ℝ) : ℂ) + Complex.I * ((D g (mulI_H1C L h) : ℝ) : ℂ) =
      ∫ x in boxSetND e3 L, magAlessIntegrand A₁ A₂ q₁ q₂ w₁ w₂ x := by
  intro g h D
  have h1 := magSchrodForm_embH1Mag_cplx hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b
    (hw₁.of_le (by norm_num)) (hw₂.of_le (by norm_num))
  have h2 := magSchrodForm_embH1Mag_cplx hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b
    (hw₁.of_le (by norm_num)) (hw₂.of_le (by norm_num))
  have hsub_lhs : ((D g h : ℝ) : ℂ) + Complex.I * ((D g (mulI_H1C L h) : ℝ) : ℂ) =
      (((magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b g h : ℝ) : ℂ) +
        Complex.I *
          ((magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b g (mulI_H1C L h) : ℝ) : ℂ)) -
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
      (isakov_cont_finset_sum _ fun j _ =>
        ((continuous_const.mul (hd1 j)).add ((hAj j).mul hw₁.continuous)).mul
        ((continuous_const.mul (Complex.continuous_conj.comp (hd2 j))).add
          ((hAj j).mul (Complex.continuous_conj.comp hw₂.continuous)))).add
        (((Complex.continuous_ofReal.comp hqc).mul hw₁.continuous).mul
          (Complex.continuous_conj.comp hw₂.continuous))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  rw [← integral_sub (hint_k hA₁_c hq₁_c) (hint_k hA₂_c hq₂_c)]
  refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
  unfold magAlessIntegrand
  have hnormA : ∀ A : R3 → EuclideanSpace ℝ (Fin 3),
      ((‖A x‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin 3, ((A x j : ℂ) * (A x j : ℂ)) := fun A => by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Real.norm_eq_abs, sq]
  rw [show ((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) =
      ((‖A₁ x‖ ^ 2 : ℝ) : ℂ) - ((‖A₂ x‖ ^ 2 : ℝ) : ℂ) + (q₁ x : ℂ) - (q₂ x : ℂ) by
      push_cast; ring, hnormA A₁, hnormA A₂]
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

/-- Local partial-data specialization of `weakMagSchrod_general_complex_alessandrini_quasimode_3D`:
uses `HasEqualWeakH1IsakovMagDtN` ONLY on `w₁, w₂` vanishing on `Γ₀ = {x 0 = L / 2}`! -/
theorem weakMagSchrod_isakov_local_alessandrini_quasimode_3D
    {L M_A1 M_A2 M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1)
    (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q)
    (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x)
    (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2)
    (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : HasEqualWeakH1IsakovMagDtN hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2)
    {w₁ w₂ : R3 → ℂ} (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂)
    (hv₁ : VanishesPosFace0 L w₁) (hv₂ : VanishesPosFace0 L w₂) :
    let g := embH1Mag L hL (fun x => (w₁ x).re) (fun x => (w₁ x).im)
      ((Complex.reCLM.contDiff.comp hw₁).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw₁).of_le (by norm_num))
    let h := embH1Mag L hL (fun x => (w₂ x).re) (fun x => (w₂ x).im)
      ((Complex.reCLM.contDiff.comp hw₂).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw₂).of_le (by norm_num))
    let E₁ := (1 / magCoercConst L M_A1 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ w₁ x‖ ^ 2)
    let E₂ := (1 / magCoercConst L M_A2 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ 1 q₂ w₂ x‖ ^ 2)
    let M_B := (2 * (1 + M_A1) ^ 2 + M_q + 1) + (2 * (1 + M_A2) ^ 2 + M_q + 1)
    ‖∫ x in boxSetND e3 L, magAlessIntegrand A₁ A₂ q₁ q₂ w₁ w₂ x‖ ≤
      2 * M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
  intro g h E₁ E₂ M_B
  have hw1r : ContDiff ℝ 2 (fun x => (w₁ x).re) := Complex.reCLM.contDiff.comp hw₁
  have hw1i : ContDiff ℝ 2 (fun x => (w₁ x).im) := Complex.imCLM.contDiff.comp hw₁
  have hw2r : ContDiff ℝ 2 (fun x => (w₂ x).re) := Complex.reCLM.contDiff.comp hw₂
  have hw2i : ContDiff ℝ 2 (fun x => (w₂ x).im) := Complex.imCLM.contDiff.comp hw₂
  set u₁ := weakMagSchrodLift hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g
  set u₂ := weakMagSchrodLift hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 h
  have hE1 : ‖g - u₁‖ ≤ E₁ := by
    have hraw := weakMagSchrod_quasimode_H1_error hL hMA1 hMq hA₁_cd hA₁_c hA₁_b hq₁_c hq₁_b
      hq₁_m hcoerc1 hw1r hw1i
    have hpt : ∀ x : R3, (magSchrodOpRe A₁ q₁ (fun y => (w₁ y).re) (fun y => (w₁ y).im) x) ^ 2 +
        (magSchrodOpIm A₁ q₁ (fun y => (w₁ y).re) (fun y => (w₁ y).im) x) ^ 2 =
        ‖magSchrodOpC A₁ 1 q₁ w₁ x‖ ^ 2 := fun x => magSchrodOpRe_Im_norm_sq_eq hA₁_cd hw₁ x
    simp_rw [hpt] at hraw; exact hraw
  have hE2 : ‖h - u₂‖ ≤ E₂ := by
    have hraw := weakMagSchrod_quasimode_H1_error hL hMA2 hMq hA₂_cd hA₂_c hA₂_b hq₂_c hq₂_b
      hq₂_m hcoerc2 hw2r hw2i
    have hpt : ∀ x : R3, (magSchrodOpRe A₂ q₂ (fun y => (w₂ y).re) (fun y => (w₂ y).im) x) ^ 2 +
        (magSchrodOpIm A₂ q₂ (fun y => (w₂ y).re) (fun y => (w₂ y).im) x) ^ 2 =
        ‖magSchrodOpC A₂ 1 q₂ w₂ x‖ ^ 2 := fun x => magSchrodOpRe_Im_norm_sq_eq hA₂_cd hw₂ x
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
    exact (htri.trans (add_le_add h1 h2)).trans_eq (by dsimp only [M_B]; ring)
  have hmulI_norm : ∀ z : H1CBox3 L, ‖mulI_H1C L z‖ = ‖z‖ := norm_mulI_H1C L
  have hv2I : VanishesPosFace0 L (fun x => Complex.I * w₂ x) := fun x hx => by
    simp [hv₂ x hx]
  have hw2I : ContDiff ℝ 2 (fun x => Complex.I * w₂ x) := contDiff_const.mul hw₂
  set hI := embH1Mag L hL (fun x => (Complex.I * w₂ x).re) (fun x => (Complex.I * w₂ x).im)
    ((Complex.reCLM.contDiff.comp hw2I).of_le (by norm_num))
    ((Complex.imCLM.contDiff.comp hw2I).of_le (by norm_num))
  have hmulI_eq : mulI_H1C L h = hI := by
    unfold mulI_H1C h hI embH1Mag
    apply WithLp.ofLp_injective; ext1
    · change -(embH1 L hL (fun x => (w₂ x).im) (hw2i.of_le (by norm_num))) =
        embH1 L hL (fun x => (Complex.I * w₂ x).re)
          ((Complex.reCLM.contDiff.comp hw2I).of_le (by norm_num))
      have hsm := embH1_smul hL (-1 : ℝ) (hw2i.of_le (by norm_num))
      have hneg : -(embH1 L hL (fun x => (w₂ x).im) (hw2i.of_le (by norm_num))) =
          embH1 L hL ((-1 : ℝ) • fun x => (w₂ x).im)
            ((hw2i.of_le (by norm_num)).const_smul (-1 : ℝ)) := by
        simpa [neg_one_smul] using hsm.symm
      rw [hneg]
      exact isakov_embH1_congr hL (funext fun x => by simp) _ _
    · change embH1 L hL (fun x => (w₂ x).re) (hw2r.of_le (by norm_num)) =
        embH1 L hL (fun x => (Complex.I * w₂ x).im)
          ((Complex.imCLM.contDiff.comp hw2I).of_le (by norm_num))
      exact isakov_embH1_congr hL (funext fun x => by simp) _ _
  have hD_u : |D u₁ u₂| ≤ 0 := by
    have ha := weakMagSchrod_alessandrini_sep_H1 hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 g h
    have hEq := heq w₁ w₂ hw₁ hw₂ hv₁ hv₂
    have h0 : D u₁ u₂ = 0 := by
      change magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ u₂ -
        magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₁ u₂ = 0
      rw [← ha, hEq, sub_self]
    rw [h0, abs_zero]
  have hD_ui : |D u₁ (mulI_H1C L u₂)| ≤ 0 := by
    have ha := weakMagSchrod_alessandrini_sep_H1 hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 g (mulI_H1C L h)
    rw [weakMagSchrodLift_mulI hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 h] at ha
    have hEq := heq w₁ (fun x => Complex.I * w₂ x) hw₁ hw2I hv₁ hv2I
    have h0 : D u₁ (mulI_H1C L u₂) = 0 := by
      change magSchrodForm hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b u₁ (mulI_H1C L u₂) -
        magSchrodForm hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b u₁ (mulI_H1C L u₂) = 0
      rw [← ha, hmulI_eq, hEq, sub_self]
    rw [h0, abs_zero]
  have hreal_bound : ∀ (v₂ w₂' : H1CBox3 L), |D u₁ v₂| ≤ 0 → ‖w₂' - v₂‖ ≤ E₂ → ‖w₂'‖ = ‖h‖ →
      |D g w₂'| ≤ M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
    intro v₂ w₂' hDv hEv hnw
    have hdecomp : D g w₂' =
        D (g - u₁) w₂' + D g (w₂' - v₂) - D (g - u₁) (w₂' - v₂) + D u₁ v₂ := by
      simp only [map_sub, sub_apply]; ring
    rw [hdecomp]
    have hMB_nn : 0 ≤ M_B := by dsimp only [M_B]; positivity
    have h1 : |D (g - u₁) w₂'| ≤ M_B * E₁ * ‖h‖ := by
      refine (hD_bd (g - u₁) w₂').trans ?_
      rw [hnw]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 hMB_nn) (norm_nonneg h)
    have h2 : |D g (w₂' - v₂)| ≤ M_B * ‖g‖ * E₂ :=
      (hD_bd g (w₂' - v₂)).trans
        (mul_le_mul_of_nonneg_left hEv (mul_nonneg hMB_nn (norm_nonneg g)))
    have h3 : |D (g - u₁) (w₂' - v₂)| ≤ M_B * E₁ * E₂ := by
      have hE1_nn : 0 ≤ E₁ := le_trans (norm_nonneg _) hE1
      exact (hD_bd (g - u₁) (w₂' - v₂)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hMB_nn) hEv (norm_nonneg _)
          (mul_nonneg hMB_nn hE1_nn))
    have ht0 := abs_add_le (D (g - u₁) w₂' + D g (w₂' - v₂) - D (g - u₁) (w₂' - v₂)) (D u₁ v₂)
    have ht1 := abs_sub (D (g - u₁) w₂' + D g (w₂' - v₂)) (D (g - u₁) (w₂' - v₂))
    have ht2 := abs_add_le (D (g - u₁) w₂') (D g (w₂' - v₂))
    exact (ht0.trans (add_le_add (ht1.trans (add_le_add (ht2.trans (add_le_add h1 h2)) h3))
      hDv)).trans_eq (by ring)
  have hD_re_le : |D g h| ≤ M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) :=
    hreal_bound u₂ h hD_u hE2 rfl
  have hD_im_le : |D g (mulI_H1C L h)| ≤ M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
    refine hreal_bound (mulI_H1C L u₂) (mulI_H1C L h) hD_ui ?_ (hmulI_norm h)
    rw [← (mulI_H1C L).map_sub, hmulI_norm]; exact hE2
  have hcplx_eq := isakov_cplx_diff_form_eq hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
    hq₁_c hq₂_c hq₁_b hq₂_b hw₁ hw₂
  rw [← hcplx_eq]
  exact (isakov_norm_real_add_I_real_le hD_re_le hD_im_le).trans_eq (by ring)

end IsakovOddReflectedQuasimode3D


/-! ## Section 3: Isakov Orthonormal Frame, Exact Cross-Term Cancellation & Riemann–Lebesgue -/

section IsakovFrameAndCrossCancellation3D

/-- Unit vector `ω = (0, -ξ₂/r_⊥, ξ₁/r_⊥)` lying in `{y 0 = 0} ∩ ξ^⊥`, invariant under
`reflect0Lin`! Used as the real-exponential direction `B 1` so `e^{±β ⟪B 1, y - R₀ y⟫} = 1`. -/
def isakovOmega3D (ξ : R3) : R3 :=
  let r := Real.sqrt (ξ 1 ^ 2 + ξ 2 ^ 2)
  mkR3 0 (-(ξ 2) / r) (ξ 1 / r)

/-- Unit vector `v₀ = (r_⊥ / ‖ξ‖, -ξ₀ ξ₁ / (r_⊥ ‖ξ‖), -ξ₀ ξ₂ / (r_⊥ ‖ξ‖))` orthogonal to both
`isakovOmega3D ξ` and `ξ`, with strictly positive `0`-th component `r_⊥ / ‖ξ‖ > 0`! -/
def isakovOsc3D (ξ : R3) : R3 :=
  let r := Real.sqrt (ξ 1 ^ 2 + ξ 2 ^ 2)
  let n := ‖ξ‖
  mkR3 (r / n) (-(ξ 0 * ξ 1) / (r * n)) (-(ξ 0 * ξ 2) / (r * n))

lemma isakovOmega3D_apply_0 (ξ : R3) : isakovOmega3D ξ 0 = 0 := rfl

lemma isakovOsc3D_apply_0 (ξ : R3) :
    isakovOsc3D ξ 0 = Real.sqrt (ξ 1 ^ 2 + ξ 2 ^ 2) / ‖ξ‖ := rfl

lemma xi_ne_zero_of_perp {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) : ξ ≠ 0 := by
  intro h0; subst h0; simp at hperp

lemma norm_xi_pos_of_perp {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) : 0 < ‖ξ‖ :=
  norm_pos_iff.mpr (xi_ne_zero_of_perp hperp)

lemma isakovOsc3D_apply_0_pos {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    0 < isakovOsc3D ξ 0 := by
  rw [isakovOsc3D_apply_0]
  have hr : 0 < ξ 1 ^ 2 + ξ 2 ^ 2 := lt_of_le_of_ne (by positivity) hperp.symm
  exact div_pos (Real.sqrt_pos.mpr hr) (norm_xi_pos_of_perp hperp)

lemma inner_isakovOmega3D_reflect0Lin (ξ y : R3) :
    ⟪isakovOmega3D ξ, reflect0Lin y⟫ = ⟪isakovOmega3D ξ, y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [star_trivial, isakovOmega3D_apply_0, reflect0Lin_apply_0, reflect0Lin_apply_1,
    reflect0Lin_apply_2]
  ring

/-- Explicit Isakov orthonormal basis `B` adapted to `ξ` (with `ξ₁² + ξ₂² ≠ 0`):
- `B 0 = isakovOsc3D ξ` (`(B 0) 0 = r_⊥ / ‖ξ‖ > 0`),
- `B 1 = isakovOmega3D ξ` (`(B 1) 0 = 0`),
- `B 2 = ‖ξ‖⁻¹ • ξ`. -/
lemma isakovMagBasis3D_orthonormal {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    Orthonormal ℝ (fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => isakovOsc3D ξ
      | ⟨1, _⟩ => isakovOmega3D ξ
      | ⟨2, _⟩ => ‖ξ‖⁻¹ • ξ) := by
  have hr2_pos : 0 < ξ 1 ^ 2 + ξ 2 ^ 2 := lt_of_le_of_ne (by positivity) hperp.symm
  have hr_pos : 0 < Real.sqrt (ξ 1 ^ 2 + ξ 2 ^ 2) := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : Real.sqrt (ξ 1 ^ 2 + ξ 2 ^ 2) ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 :=
    Real.sq_sqrt hr2_pos.le
  have hn_pos : 0 < ‖ξ‖ := norm_xi_pos_of_perp hperp
  have hn_sq : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three, star_trivial, PiLp.smul_apply, smul_eq_mul, isakovOsc3D,
      isakovOmega3D, isakov_mkR3_0, isakov_mkR3_1, isakov_mkR3_2]
  · field_simp [hr_pos.ne', hn_pos.ne']; nlinarith only [hr_sq, hn_sq]
  · field_simp [hr_pos.ne', hn_pos.ne']; ring
  · field_simp [hr_pos.ne', hn_pos.ne']; rw [hr_sq]; ring
  · field_simp [hr_pos.ne', hn_pos.ne']; ring
  · field_simp [hr_pos.ne']; nlinarith only [hr_sq]
  · field_simp [hr_pos.ne', hn_pos.ne']; ring
  · field_simp [hr_pos.ne', hn_pos.ne']; rw [hr_sq]; ring
  · field_simp [hr_pos.ne', hn_pos.ne']; ring
  · field_simp [hn_pos.ne']; nlinarith only [hn_sq]

noncomputable def isakovMagBasis3D {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    OrthonormalBasis (Fin 3) ℝ R3 :=
  OrthonormalBasis.mk (isakovMagBasis3D_orthonormal hperp)
    (by
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
      exact ((isakovMagBasis3D_orthonormal hperp).linearIndependent.span_eq_top_of_card_eq_finrank
        hcard).ge)

lemma isakovMagBasis3D_0 {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    isakovMagBasis3D hperp 0 = isakovOsc3D ξ := by
  simp [isakovMagBasis3D]

lemma isakovMagBasis3D_1 {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    isakovMagBasis3D hperp 1 = isakovOmega3D ξ := by
  simp [isakovMagBasis3D]

lemma isakovMagBasis3D_2 {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    isakovMagBasis3D hperp 2 = ‖ξ‖⁻¹ • ξ := by
  simp [isakovMagBasis3D]

lemma inner_xi_isakovMagBasis3D_0 {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    ⟪ξ, isakovMagBasis3D hperp 0⟫ = 0 := by
  have hn : ‖ξ‖ ≠ 0 := (norm_xi_pos_of_perp hperp).ne'
  have h2 := orthonormal_iff_ite.mp (isakovMagBasis3D hperp).orthonormal 2 0
  simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, isakovMagBasis3D_2,
    inner_smul_left, starRingEnd_apply, star_trivial] at h2
  have hinv : ‖ξ‖⁻¹ ≠ 0 := inv_ne_zero hn
  exact (mul_eq_zero.mp h2).resolve_left hinv

lemma inner_xi_isakovMagBasis3D_1 {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    ⟪ξ, isakovMagBasis3D hperp 1⟫ = 0 := by
  have hn : ‖ξ‖ ≠ 0 := (norm_xi_pos_of_perp hperp).ne'
  have h2 := orthonormal_iff_ite.mp (isakovMagBasis3D hperp).orthonormal 2 1
  simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, isakovMagBasis3D_2,
    inner_smul_left, starRingEnd_apply, star_trivial] at h2
  have hinv : ‖ξ‖⁻¹ ≠ 0 := inv_ne_zero hn
  exact (mul_eq_zero.mp h2).resolve_left hinv

/-- Sign-flipped Isakov orthonormal basis `B_flip = (B 0, -B 1, -B 2)`:
STILL has `(B_flip 1) 0 = 0` AND `(B_flip 0) 0 = r_⊥ / ‖ξ‖ > 0`! -/
lemma isakovMagBasisFlip3D_orthonormal {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    Orthonormal ℝ (fun i : Fin 3 =>
      (if i = 0 then (1 : ℝ) else -1) • isakovMagBasis3D hperp i) := by
  let B := isakovMagBasis3D hperp
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; split_ifs <;> norm_num
  · simp [hij]

noncomputable def isakovMagBasisFlip3D {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    OrthonormalBasis (Fin 3) ℝ R3 :=
  OrthonormalBasis.mk (isakovMagBasisFlip3D_orthonormal hperp)
    (by
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
      exact ((isakovMagBasisFlip3D_orthonormal hperp).linearIndependent
        |>.span_eq_top_of_card_eq_finrank hcard).ge)

lemma isakovMagBasisFlip3D_0 {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    isakovMagBasisFlip3D hperp 0 = isakovOsc3D ξ := by
  simp [isakovMagBasisFlip3D, isakovMagBasis3D_0]

lemma isakovMagBasisFlip3D_1 {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0) :
    isakovMagBasisFlip3D hperp 1 = -(isakovOmega3D ξ) := by
  simp [isakovMagBasisFlip3D, isakovMagBasis3D_1]

/-- Exact plane-wave product on cross term `(y, R₀ y)` whenever `(B 1) 0 = 0`:
real exponentials cancel identically, leaving pure norm-1 oscillation at frequency `2 s (B 0 0)`! -/
lemma cgoPlaneWave_cross12_eq {ξ : R3} {B : OrthonormalBasis (Fin 3) ℝ R3}
    (hB1_0 : B 1 0 = 0) (s β : ℝ) (y : R3) :
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
    cgoPlaneWave ζ₁ y * cgoPlaneWave ζ₂ (reflect0Lin y) =
      Complex.exp (Complex.I *
        ((-(ξ 1 * y 1 + ξ 2 * y 2) + 2 * s * (B 0 0) * y 0 : ℝ) : ℂ)) := by
  intro ζ₁ ζ₂
  unfold cgoPlaneWave
  rw [← Complex.exp_add]
  congr 1
  have hB1_ref : ⟪B 1, reflect0Lin y⟫ = ⟪B 1, y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [star_trivial, hB1_0, reflect0Lin_apply_0, reflect0Lin_apply_1,
      reflect0Lin_apply_2]
    ring
  have hB0_diff : ⟪B 0, y⟫ - ⟪B 0, reflect0Lin y⟫ = 2 * (B 0 0) * y 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [star_trivial, reflect0Lin_apply_0, reflect0Lin_apply_1, reflect0Lin_apply_2]
    ring
  have hxi_sum : ⟪ξ, y⟫ + ⟪ξ, reflect0Lin y⟫ = 2 * (ξ 1 * y 1 + ξ 2 * y 2) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [star_trivial, reflect0Lin_apply_0, reflect0Lin_apply_1, reflect0Lin_apply_2]
    ring
  simp only [ζ₁, ζ₂, evalR, inner_add_left, inner_sub_left, inner_smul_left,
    starRingEnd_apply, star_trivial, hB1_ref, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_neg]
  have h1 : ((-(1 / 2 : ℝ) * ⟪ξ, y⟫ + s * ⟪B 0, y⟫) +
      (-(1 / 2 : ℝ) * ⟪ξ, reflect0Lin y⟫ - s * ⟪B 0, reflect0Lin y⟫) : ℝ) =
      -(ξ 1 * y 1 + ξ 2 * y 2) + 2 * s * (B 0 0) * y 0 := by
    linear_combination -(1 / 2 : ℝ) * hxi_sum + s * hB0_diff
  have h1c := congrArg (fun t : ℝ => (t : ℂ)) h1
  push_cast at h1c ⊢
  linear_combination Complex.I * h1c

/-- Exact plane-wave product on cross term `(R₀ y, y)` whenever `(B 1) 0 = 0`:
real exponentials cancel identically, leaving norm-1 oscillation at frequency `-2 s (B 0 0)`! -/
lemma cgoPlaneWave_cross21_eq {ξ : R3} {B : OrthonormalBasis (Fin 3) ℝ R3}
    (hB1_0 : B 1 0 = 0) (s β : ℝ) (y : R3) :
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
    cgoPlaneWave ζ₁ (reflect0Lin y) * cgoPlaneWave ζ₂ y =
      Complex.exp (Complex.I *
        ((-(ξ 1 * y 1 + ξ 2 * y 2) - 2 * s * (B 0 0) * y 0 : ℝ) : ℂ)) := by
  have h := cgoPlaneWave_cross12_eq (ξ := ξ) hB1_0 s β (reflect0Lin y)
  simp only [reflect0Lin_involutive, reflect0Lin_apply_0, reflect0Lin_apply_1,
    reflect0Lin_apply_2] at h
  refine h.trans ?_
  congr 2
  exact_mod_cast (by ring : -(ξ 1 * y 1 + ξ 2 * y 2) + 2 * s * B 0 0 * -y 0 =
    -(ξ 1 * y 1 + ξ 2 * y 2) - 2 * s * B 0 0 * y 0)

/-- Universal Riemann–Lebesgue cross-term killer on `boxSetND e3 L`:
for ANY nonzero frequency slope `a ≠ 0` and ANY function `F : R3 → ℂ` (integrable or not!),
`∫_{Q_L} F(x) exp(i (-(ξ₁ y₁ + ξ₂ y₂) + a s y₀)) dx → 0` as `s → +∞`, where `y = x - c₀`. -/
theorem tendsto_box3_oscillatory_x0_zero {L a : ℝ} (ha : a ≠ 0) (ξ : R3) (F : R3 → ℂ) :
    Tendsto (fun s : ℝ =>
      ∫ x in boxSetND e3 L,
        F x * Complex.exp (Complex.I *
          ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
            a * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  let S : Set R3 := leftHalfBox3 L
  have hS_meas : MeasurableSet S := measurableSet_leftHalfBox3 L
  let G : R3 → ℂ := S.indicator fun y =>
    F (y + reflect0Shift L) * Complex.exp (Complex.I * ((-(ξ 1 * y 1 + ξ 2 * y 2) : ℝ) : ℂ))
  have hRL := tendsto_integral_exp_inner_smul_cocompact G
  let w : ℝ → R3 := fun s => (-(a * s) / (2 * Real.pi)) • e3 0
  have hw_coc : Tendsto w atTop (cocompact R3) := by
    rw [(Filter.hasBasis_cocompact (X := R3)).tendsto_right_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : R3)
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    filter_upwards [eventually_gt_atTop (max 0 (2 * Real.pi * R / |a|))] with s hs hmem
    have hnorm_le : ‖w s‖ ≤ R := by
      have hb := hR hmem
      rwa [Metric.mem_closedBall, dist_zero_right] at hb
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hnorm_eq : ‖w s‖ = |a| * s / (2 * Real.pi) := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, e3.orthonormal.1 0, mul_one, abs_div, abs_neg, abs_mul,
        abs_of_pos hs0, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hs_gt : 2 * Real.pi * R / |a| < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hgt : R < |a| * s / (2 * Real.pi) := by
      rw [div_lt_iff₀ ha_pos] at hs_gt
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith
    linarith
  have hcomp := hRL.comp hw_coc
  refine hcomp.congr fun s => ?_
  dsimp only [Function.comp_def]
  have hrew : (∫ v : R3, Real.fourierChar (-⟪v, w s⟫) • G v) =
      ∫ y in S, F (y + reflect0Shift L) *
        Complex.exp (Complex.I * ((-(ξ 1 * y 1 + ξ 2 * y 2) + a * s * y 0 : ℝ) : ℂ)) := by
    have hpt : (fun y : R3 => Real.fourierChar (-⟪y, w s⟫) • G y) =
        S.indicator fun y => F (y + reflect0Shift L) *
          Complex.exp (Complex.I * ((-(ξ 1 * y 1 + ξ 2 * y 2) + a * s * y 0 : ℝ) : ℂ)) := by
      funext y
      by_cases hy : y ∈ S
      · simp only [G, Set.indicator_of_mem hy, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        have hinner : 2 * Real.pi * (-⟪y, w s⟫) = a * s * y 0 := by
          dsimp only [w]
          rw [inner_smul_right, isakov_inner_e3_right 0 y]
          field_simp [Real.pi_pos.ne']
        rw [show ((2 * Real.pi * (-⟪y, w s⟫) : ℝ) : ℂ) * Complex.I =
            Complex.I * ((a * s * y 0 : ℝ) : ℂ) by rw [hinner]; ring]
        rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp [G, Set.indicator_of_notMem hy]
    rw [hpt, integral_indicator hS_meas]
  rw [hrew, ← integral_box3_comp_shiftLeft L]
  refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
  rw [sub_add_cancel]

end IsakovFrameAndCrossCancellation3D


/-! ## Section 4: Local Partial-Data Magnetic Field & Electric Potential Uniqueness -/

section IsakovPartialDataMagUniqueness3D

/-- Helper: density of `{ξ : R3 | ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0}` in `R3`: any continuous function
vanishing on `{ξ | ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0}` vanishes everywhere on `R3`! -/
lemma eq_zero_of_eq_zero_on_perp_ne {E : Type*} [NormedAddCommGroup E]
    {f : R3 → E} (hf : Continuous f)
    (h0 : ∀ ξ : R3, ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0 → f ξ = 0) (ξ : R3) : f ξ = 0 := by
  by_cases hp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0
  · exact h0 ξ hp
  · push Not at hp
    have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
    have h2 : ξ 2 = 0 := by nlinarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
    let seq : ℕ → R3 := fun n => ξ + ((1 : ℝ) / (n + 1 : ℕ)) • e3 1
    have hseq_t : Tendsto seq atTop (𝓝 ξ) := by
      have h0t : Tendsto (fun n : ℕ => ((1 : ℝ) / (n + 1 : ℕ)) • e3 1) atTop (𝓝 (0 : R3)) := by
        simpa [zero_smul] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 1)
      simpa [seq] using tendsto_const_nhds.add h0t
    have hf_t : Tendsto (fun n => f (seq n)) atTop (𝓝 (f ξ)) := (hf.tendsto ξ).comp hseq_t
    have hfz : (fun n => f (seq n)) = fun _ => 0 := funext fun n => by
      apply h0 (seq n)
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℕ) := by positivity
      have hc1 : seq n 1 = 1 / (n + 1 : ℕ) := by
        simp [seq, h1, e3, EuclideanSpace.basisFun_apply]
      rw [hc1]; positivity
    rw [hfz] at hf_t
    exact tendsto_nhds_unique hf_t tendsto_const_nhds

/-- Helper: continuity of `ξ ↦ boxFourier3D L f (-ξ)` for any continuous `f : R3 → ℝ`. -/
lemma continuous_boxFourier3D_neg (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    Continuous (fun ξ : R3 => boxFourier3D L f (-ξ)) := by
  have h1 : Continuous (fun ξ : R3 => boxFourier3D L f ξ) := by
    unfold boxFourier3D
    refine continuous_of_dominated (bound := fun x => |f x|) ?_ ?_ ?_ ?_
    · intro ξ
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
        (Complex.continuous_ofReal.comp hf)).aestronglyMeasurable
    · intro ξ
      filter_upwards with x
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    · exact integrableOn_boxSetND_of_continuousR e3 L hf.abs
    · filter_upwards with x
      exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_id (X := R3)).neg.inner continuous_const)))).mul continuous_const
  exact h1.comp continuous_neg

/-- Helper: if `sun_integral(B) = 0` AND `sun_integral(B_flip) = 0` for a fixed `ξ` with
`ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0` and `B = isakovMagBasis3D hperp`, then ALL THREE components of the
doubled-box Fourier transform of `curl3D A` vanish at `-ξ`! -/
lemma boxFourier3D_curl3D_eq_zero_of_isakov_sun_zero {L : ℝ} (hL : 0 < L)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j))
    (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    {ξ : R3} (hperp : ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0)
    (hsun_plus :
      let B := isakovMagBasis3D hperp
      let μA : R3 → ℂ := fun x => (⟪A x, B 0⟫ : ℂ) - Complex.I * (⟪A x, B 1⟫ : ℂ)
      ∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μA x *
          Complex.exp (polarCauchy3D (B 0) (B 1) μA x) = 0)
    (hsun_minus :
      let B := isakovMagBasisFlip3D hperp
      let μA : R3 → ℂ := fun x => (⟪A x, B 0⟫ : ℂ) - Complex.I * (⟪A x, B 1⟫ : ℂ)
      ∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * μA x *
          Complex.exp (polarCauchy3D (B 0) (B 1) μA x) = 0) :
    ∀ k : Fin 3, boxFourier3D L (fun x => curl3D A x k) (-ξ) = 0 := by
  set B := isakovMagBasis3D hperp
  set Bf := isakovMagBasisFlip3D hperp
  have hξ0 : ⟪ξ, B 0⟫ = 0 := inner_xi_isakovMagBasis3D_0 hperp
  have hξ1 : ⟪ξ, B 1⟫ = 0 := inner_xi_isakovMagBasis3D_1 hperp
  have hBf0 : Bf 0 = B 0 := by rw [isakovMagBasisFlip3D_0, isakovMagBasis3D_0]
  have hBf1 : Bf 1 = -(B 1) := by rw [isakovMagBasisFlip3D_1, isakovMagBasis3D_1]
  have hμ_cd : ∀ (B' : OrthonormalBasis (Fin 3) ℝ R3),
      ContDiff ℝ 1 (fun x => (⟪A x, B' 0⟫ : ℂ) - Complex.I * (⟪A x, B' 1⟫ : ℂ)) := fun B' => by
    have hA_vec : ContDiff ℝ 1 A := by
      have hsum : A = fun x => ∑ j : Fin 3, (A x j) • e3 j := funext fun x => by
        ext k; fin_cases k <;> simp [Fin.sum_univ_three, e3, EuclideanSpace.basisFun_apply]
      rw [hsum]
      exact ContDiff.sum fun j _ => ((hA_cd j).of_le (by norm_num)).smul contDiff_const
    have h0 : ContDiff ℝ 1 (fun x => (⟪A x, B' 0⟫ : ℂ)) := by
      have heq : (fun x => (⟪A x, B' 0⟫ : ℂ)) =
          fun x => (Complex.ofRealCLM ((innerSL ℝ (B' 0)) (A x))) :=
        funext fun x => by simp [real_inner_comm]
      rw [heq]; exact Complex.ofRealCLM.contDiff.comp ((innerSL ℝ (B' 0)).contDiff.comp hA_vec)
    have h1 : ContDiff ℝ 1 (fun x => (⟪A x, B' 1⟫ : ℂ)) := by
      have heq : (fun x => (⟪A x, B' 1⟫ : ℂ)) =
          fun x => (Complex.ofRealCLM ((innerSL ℝ (B' 1)) (A x))) :=
        funext fun x => by simp [real_inner_comm]
      rw [heq]; exact Complex.ofRealCLM.contDiff.comp ((innerSL ℝ (B' 1)).contDiff.comp hA_vec)
    exact h0.sub (contDiff_const.mul h1)
  have hμ_supp : ∀ (B' : OrthonormalBasis (Fin 3) ℝ R3) (x : R3),
      x ∉ boxSetND e3 L → (⟪A x, B' 0⟫ : ℂ) - Complex.I * (⟪A x, B' 1⟫ : ℂ) = 0 := fun B' x hx => by
    simp [hA_supp x hx]
  have hlin_plus :
      boxFourier3D L (fun x => ⟪A x, B 0⟫) ξ -
        Complex.I * boxFourier3D L (fun x => ⟪A x, B 1⟫) ξ = 0 := by
    have hmir := sun_miracle_identity_3D hL (hμ_cd B) (hμ_supp B) ξ B hξ0 hξ1
    rw [hsun_plus] at hmir
    have hA_c : Continuous A :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun j => (hA_cd j).continuous)
    have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have hi0 : IntegrableOn
        (fun x => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B 0⟫ : ℂ))
        (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousC e3 L
        (hexp_c.mul (Complex.continuous_ofReal.comp (hA_c.inner (continuous_const (y := B 0)))))
    have hi1 : IntegrableOn
        (fun x => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B 1⟫ : ℂ))
        (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousC e3 L
        (hexp_c.mul (Complex.continuous_ofReal.comp (hA_c.inner (continuous_const (y := B 1)))))
    have hsplit : (∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
        ((⟪A x, B 0⟫ : ℂ) - Complex.I * (⟪A x, B 1⟫ : ℂ))) =
        boxFourier3D L (fun x => ⟪A x, B 0⟫) ξ -
          Complex.I * boxFourier3D L (fun x => ⟪A x, B 1⟫) ξ := by
      have hpt : ∀ x, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          ((⟪A x, B 0⟫ : ℂ) - Complex.I * (⟪A x, B 1⟫ : ℂ)) =
          Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B 0⟫ : ℂ) -
            Complex.I * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B 1⟫ : ℂ)) :=
        fun x => by ring
      simp_rw [hpt]
      rw [integral_sub hi0 (hi1.const_mul Complex.I), integral_const_mul]
      rfl
    rw [← hsplit, ← hmir]
  have hlin_minus :
      boxFourier3D L (fun x => ⟪A x, B 0⟫) ξ +
        Complex.I * boxFourier3D L (fun x => ⟪A x, B 1⟫) ξ = 0 := by
    have hmir := sun_miracle_identity_3D hL (hμ_cd Bf) (hμ_supp Bf) ξ Bf
      (by rw [hBf0]; exact hξ0) (by rw [hBf1, inner_neg_right, hξ1, neg_zero])
    rw [hsun_minus] at hmir
    have hA_c : Continuous A :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun j => (hA_cd j).continuous)
    have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have hi0 : IntegrableOn
        (fun x => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B 0⟫ : ℂ))
        (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousC e3 L
        (hexp_c.mul (Complex.continuous_ofReal.comp (hA_c.inner (continuous_const (y := B 0)))))
    have hi1 : IntegrableOn
        (fun x => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B 1⟫ : ℂ))
        (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousC e3 L
        (hexp_c.mul (Complex.continuous_ofReal.comp (hA_c.inner (continuous_const (y := B 1)))))
    have hsplit : (∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
        ((⟪A x, Bf 0⟫ : ℂ) - Complex.I * (⟪A x, Bf 1⟫ : ℂ))) =
        boxFourier3D L (fun x => ⟪A x, B 0⟫) ξ +
          Complex.I * boxFourier3D L (fun x => ⟪A x, B 1⟫) ξ := by
      have hpt : ∀ x, Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          ((⟪A x, Bf 0⟫ : ℂ) - Complex.I * (⟪A x, Bf 1⟫ : ℂ)) =
          Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B 0⟫ : ℂ) +
            Complex.I * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B 1⟫ : ℂ)) :=
        fun x => by rw [hBf0, hBf1, inner_neg_right, Complex.ofReal_neg]; ring
      simp_rw [hpt]
      rw [integral_add hi0 (hi1.const_mul Complex.I), integral_const_mul]
      rfl
    rw [← hsplit, ← hmir]
  -- Real-valued `g`: `boxFourier3D L g (-ξ) = conj (boxFourier3D L g ξ)`!
  have hconj_bf : ∀ g : R3 → ℝ, boxFourier3D L g ξ = 0 → boxFourier3D L g (-ξ) = 0 := by
    intro g hg
    have hcg : (starRingEnd ℂ) (boxFourier3D L g ξ) = 0 := by rw [hg, map_zero]
    unfold boxFourier3D at hcg ⊢
    rw [← integral_conj] at hcg
    refine Eq.trans ?_ hcg
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    simp only [RingHom.map_mul, ← Complex.exp_conj, Complex.conj_I, inner_neg_left, neg_neg,
      Complex.ofReal_neg, RingHom.map_neg, Complex.conj_ofReal, neg_mul_neg]
  -- Extract BOTH orthogonal components `⟪\hat A(-ξ), B 0⟫ = 0` and `⟪\hat A(-ξ), B 1⟫ = 0`:
  have hF0 : boxFourier3D L (fun x => ⟪A x, B 0⟫) (-ξ) = 0 := by
    refine hconj_bf _ ?_
    have h2 : (2 : ℂ) * boxFourier3D L (fun x => ⟪A x, B 0⟫) ξ = 0 := by
      linear_combination hlin_plus + hlin_minus
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hF1 : boxFourier3D L (fun x => ⟪A x, B 1⟫) (-ξ) = 0 := by
    refine hconj_bf _ ?_
    have h2 : (2 * Complex.I) * boxFourier3D L (fun x => ⟪A x, B 1⟫) ξ = 0 := by
      linear_combination hlin_minus - hlin_plus
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  -- Since `B = (B 0, B 1, ‖ξ‖⁻¹ • ξ)` is an orthonormal basis, `\hat A(-ξ)` is parallel to `ξ`,
  -- so `ξ × \hat A(-ξ) = 0`, which equals `i * boxFourier3D L (curl3D A · k) (-ξ)`!
  -- Reuse `boxFourier3D_curl3D_bound_of_sun_bound`? Wait: we have a direct 15-line algebra proof!
  have hA_hat_par : ∀ j : Fin 3,
      boxFourier3D L (fun x => A x j) (-ξ) =
        ((B 2 j : ℝ) : ℂ) * boxFourier3D L (fun x => ⟪A x, B 2⟫) (-ξ) := by
    intro j
    have hexp_A : ∀ x : R3, A x j =
        ⟪A x, B 0⟫ * B 0 j + ⟪A x, B 1⟫ * B 1 j + ⟪A x, B 2⟫ * B 2 j := fun x => by
      have hr := (B.sum_repr' (A x)).symm
      have hcoord := congrArg (fun v : R3 => v j) hr
      simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        real_inner_comm] at hcoord
      linarith
    have hA_c : Continuous A :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun m => (hA_cd m).continuous)
    have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have hintB : ∀ m : Fin 3, IntegrableOn (fun x =>
        ((B m j : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, x⟫ : ℂ)) * (⟪A x, B m⟫ : ℂ)))
        (boxSetND e3 L) volume := fun m =>
      (integrableOn_boxSetND_of_continuousC e3 L
        (hexp_c.mul (Complex.continuous_ofReal.comp (hA_c.inner continuous_const)))).const_mul _
    have hbox_split : boxFourier3D L (fun x => A x j) (-ξ) =
        ((B 0 j : ℝ) : ℂ) * boxFourier3D L (fun x => ⟪A x, B 0⟫) (-ξ) +
        ((B 1 j : ℝ) : ℂ) * boxFourier3D L (fun x => ⟪A x, B 1⟫) (-ξ) +
        ((B 2 j : ℝ) : ℂ) * boxFourier3D L (fun x => ⟪A x, B 2⟫) (-ξ) := by
      unfold boxFourier3D
      simp only [neg_neg]
      have hpt : ∀ x, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (A x j : ℂ) =
          (((B 0 j : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (⟪A x, B 0⟫ : ℂ)) +
           ((B 1 j : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (⟪A x, B 1⟫ : ℂ))) +
           ((B 2 j : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (⟪A x, B 2⟫ : ℂ)) :=
        fun x => by
          rw [hexp_A x]; push_cast; ring
      have hpt' : ∀ x, Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (A x j : ℂ) =
          (((B 0 j : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (⟪A x, B 0⟫ : ℂ)) +
           ((B 1 j : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (⟪A x, B 1⟫ : ℂ))) +
           ((B 2 j : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (⟪A x, B 2⟫ : ℂ)) :=
        fun x => by simp only [neg_neg]; exact hpt x
      have hintB' : ∀ m : Fin 3, IntegrableOn (fun x =>
          ((B m j : ℝ) : ℂ) * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (⟪A x, B m⟫ : ℂ)))
          (boxSetND e3 L) volume := fun m =>
        (integrableOn_boxSetND_of_continuousC e3 L
          ((Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id)))).mul
            (Complex.continuous_ofReal.comp
              (hA_c.inner continuous_const)))).const_mul ((B m j : ℝ) : ℂ)
      simp_rw [hpt]
      have hadd := (integral_add ((hintB' 0).add (hintB' 1)) (hintB' 2)).trans
        (congrArg (· + _) (integral_add (hintB' 0) (hintB' 1)))
      refine hadd.trans ?_
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hbox_split, hF0, hF1, mul_zero, mul_zero, add_zero, zero_add]
  -- Apply exact 3D curl Fourier IBP (`boxFourier3D_dirDerivR` from Rung 1/4) + `B 2 = ‖ξ‖⁻¹ • ξ`!
  intro k
  have hB2_coord : ∀ j : Fin 3, B 2 j = ‖ξ‖⁻¹ * ξ j := fun j => by
    rw [isakovMagBasis3D_2]; simp [PiLp.smul_apply, smul_eq_mul]
  have hibp : ∀ (p q : Fin 3),
      boxFourier3D L (fun x => dirDerivR e3 p (fun y => A y q) x) (-ξ) =
        -Complex.I * (ξ p : ℂ) * boxFourier3D L (fun x => A x q) (-ξ) := fun p q => by
    have hvan : VanishesBoxBdryR L (fun y => A y q) := fun j y _ => by
      have hA_c : Continuous A :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          (continuous_pi fun m => (hA_cd m).continuous)
      have hbd : ∀ t : ℝ, |t| = L / 2 → A (boxPoint b3 j t y) q = 0 := fun t ht => by
        have hcoord : (boxPoint b3 j t y) j = t := by
          have hi := boxPoint_inner_same b3 j t y
          have hinner : ⟪b3 j, boxPoint b3 j t y⟫ = (boxPoint b3 j t y) j := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
            fin_cases j <;> simp [b3, EuclideanSpace.basisFun_apply]
          linarith
        have hzero : A (boxPoint b3 j t y) = 0 := by
          rcases eq_or_eq_neg_of_abs_eq ht with hpos | hneg
          · have htend : Tendsto (fun n : ℕ => boxPoint b3 j t y +
                ((1 : ℝ) / (n + 1 : ℕ)) • e3 j) atTop (𝓝 (boxPoint b3 j t y)) := by
              have h0t : Tendsto (fun n : ℕ => ((1 : ℝ) / (n + 1 : ℕ)) • e3 j)
                  atTop (𝓝 (0 : R3)) := by
                simpa [zero_smul] using
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 j)
              simpa using tendsto_const_nhds.add h0t
            have hAt : Tendsto (fun n : ℕ => A (boxPoint b3 j t y +
                ((1 : ℝ) / (n + 1 : ℕ)) • e3 j)) atTop (𝓝 (A (boxPoint b3 j t y))) :=
              (hA_c.tendsto _).comp htend
            have hz : (fun n : ℕ => A (boxPoint b3 j t y + ((1 : ℝ) / (n + 1 : ℕ)) • e3 j)) =
                fun _ => 0 := funext fun n => by
              apply hA_supp
              intro hm
              have hmj := hm j
              have hinner : ⟪e3 j, boxPoint b3 j t y + ((1 : ℝ) / (n + 1 : ℕ)) • e3 j⟫ =
                  t + 1 / (n + 1 : ℕ) := by
                rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
                  e3.orthonormal.1 j, one_pow, mul_one]
                have hsame : ⟪e3 j, boxPoint b3 j t y⟫ = t := by
                  simpa [e3, b3] using boxPoint_inner_same b3 j t y
                rw [hsame]
              have hpos_n : (0 : ℝ) < 1 / (n + 1 : ℕ) := by positivity
              linarith [hmj.2, hinner, hpos]
            rw [hz] at hAt
            exact tendsto_nhds_unique hAt tendsto_const_nhds
          · apply hA_supp
            intro hm
            have hmj := hm j
            have hsame : ⟪e3 j, boxPoint b3 j t y⟫ = t := by
              simpa [e3, b3] using boxPoint_inner_same b3 j t y
            linarith [hmj.1, hsame, hneg]
        simp [hzero]
      exact ⟨hbd (L / 2) (abs_of_pos (half_pos hL)),
        hbd (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)])⟩
    exact boxFourier3D_dirDerivR_eq hL ((hA_cd q).of_le (by norm_num)) hvan p ξ
  -- Finally evaluate `boxFourier3D L (curl3D A · k) (-ξ)` for each `k ∈ Fin 3`:
  have hcurlsplit : ∀ (p q r s : Fin 3),
      boxFourier3D L (fun x => dirDerivR e3 p (fun y => A y q) x -
        dirDerivR e3 r (fun y => A y s) x) (-ξ) =
      boxFourier3D L (fun x => dirDerivR e3 p (fun y => A y q) x) (-ξ) -
        boxFourier3D L (fun x => dirDerivR e3 r (fun y => A y s) x) (-ξ) := fun p q r s => by
    unfold boxFourier3D
    have hdp : Continuous (fun x => dirDerivR e3 p (fun y => A y q) x) :=
      continuous_dirDerivR e3 p ((hA_cd q).of_le (by norm_num))
    have hdr : Continuous (fun x => dirDerivR e3 r (fun y => A y s) x) :=
      continuous_dirDerivR e3 r ((hA_cd s).of_le (by norm_num))
    have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have hpt : ∀ x, Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) *
        ((dirDerivR e3 p (fun y => A y q) x - dirDerivR e3 r (fun y => A y s) x : ℝ) : ℂ) =
        Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) *
          (dirDerivR e3 p (fun y => A y q) x : ℂ) -
        Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) *
          (dirDerivR e3 r (fun y => A y s) x : ℂ) := fun x => by push_cast; ring
    simp_rw [hpt]
    exact integral_sub
      (integrableOn_boxSetND_of_continuousC e3 L (hexp_c.mul (Complex.continuous_ofReal.comp hdp)))
      (integrableOn_boxSetND_of_continuousC e3 L (hexp_c.mul (Complex.continuous_ofReal.comp hdr)))
  fin_cases k
  · change boxFourier3D L (fun x => dirDerivR e3 1 (fun y => A y 2) x -
      dirDerivR e3 2 (fun y => A y 1) x) (-ξ) = 0
    rw [hcurlsplit, hibp, hibp, hA_hat_par 2, hA_hat_par 1, hB2_coord 2, hB2_coord 1]
    push_cast; ring
  · change boxFourier3D L (fun x => dirDerivR e3 2 (fun y => A y 0) x -
      dirDerivR e3 0 (fun y => A y 2) x) (-ξ) = 0
    rw [hcurlsplit, hibp, hibp, hA_hat_par 0, hA_hat_par 2, hB2_coord 0, hB2_coord 2]
    push_cast; ring
  · change boxFourier3D L (fun x => dirDerivR e3 0 (fun y => A y 1) x -
      dirDerivR e3 1 (fun y => A y 0) x) (-ξ) = 0
    rw [hcurlsplit, hibp, hibp, hA_hat_par 1, hA_hat_par 0, hB2_coord 1, hB2_coord 0]
    push_cast; ring


/-- Pointwise decomposition + remainder bound for the `cross12` and `cross21` integrands on
`boxSetND e3 L` when `B 1 0 = 0` (`cgoPlaneWave` cross-product has exact norm 1!). -/
private lemma isakov_norm_4_pmp_le {a b c d : ℂ} :
    ‖a + b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_add_le (a + b - c) d
  have h2 := norm_sub_le (a + b) c
  have h3 := norm_add_le a b
  linarith only [h1, h2, h3]

private lemma isakov_norm_6_sub_add4_le {a b c d e f : ℂ} :
    ‖a - b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_add_le (a - b + c + d + e) f
  have h2 := norm_add_le (a - b + c + d) e
  have h3 := norm_add_le (a - b + c) d
  have h4 := norm_add_le (a - b) c
  have h5 := norm_sub_le a b
  linarith only [h1, h2, h3, h4, h5]

private lemma isakov_sun_Ctot_nonneg {E L' R0 G0 mA mQ mdPsi nxi : ℝ}
    (hE : 0 ≤ E) (hL' : 0 < L') (hR0 : 0 ≤ R0) (hG0 : 0 ≤ G0)
    (hmA : 0 ≤ mA) (hmQ : 0 ≤ mQ) (hmd : 0 ≤ mdPsi) (hnxi : 0 ≤ nxi) :
    let Cb1 : ℝ := nxi ^ 2 / 4 * (2 * mA) + (2 * mA * (nxi + 4 * mdPsi) + 2 * mA ^ 2 + 2 * mQ)
    let Cb2 : ℝ := nxi ^ 2 / 4 * (2 * mA) +
      (2 * mA * (nxi + 4 * (3 * mdPsi)) + 2 * mA ^ 2 + 2 * mQ)
    let C1 : ℝ := E * (4 * mA * (L' ^ (3 / 2 : ℝ) * R0 + L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      Cb1 * (L' ^ 3 + 2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      2 * mA * G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0))
    let C2 : ℝ := E * (6 * mA * (L' ^ (3 / 2 : ℝ) * R0 + L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      Cb2 * (L' ^ 3 + 2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      2 * mA * G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0))
    0 ≤ C1 + 2 * C2 + 1 := by
  intro Cb1 Cb2 C1 C2
  have hL32 : 0 ≤ L' ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hL' _).le
  have hCb1 : 0 ≤ Cb1 := by dsimp only [Cb1]; positivity
  have hCb2 : 0 ≤ Cb2 := by dsimp only [Cb2]; positivity
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp only [C2]; positivity
  linarith only [hC1, hC2]

private lemma isakov_norm_sum7_le {a1 a2 a3 a4 a5 a6 a7 : ℂ} :
    ‖a1 - a2 - a3 - a4 - a5 + a6 + a7‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ := by
  have h1 := norm_add_le (a1 - a2 - a3 - a4 - a5 + a6) a7
  have h2 := norm_add_le (a1 - a2 - a3 - a4 - a5) a6
  have h3 := norm_sub_le (a1 - a2 - a3 - a4) a5
  have h4 := norm_sub_le (a1 - a2 - a3) a4
  have h5 := norm_sub_le (a1 - a2) a3
  have h6 := norm_sub_le a1 a2
  linarith only [h1, h2, h3, h4, h5, h6]

private lemma isakov_cross_term_alg
    {pw1 pw2 ep1 ep2 ph ΔA sg1 sg2 s μ bxi bB1 r1 r2 dψ1 dψ2 dr1 dr2 : ℂ}
    (hph : pw1 * pw2 = ph) :
    (-Complex.I * ΔA * sg1 *
      (Complex.I * (s * μ + (bxi - bB1)) * (pw1 * ep1 * (1 + r1)) +
        pw1 * ep1 * (dψ1 * (1 + r1) + dr1)) * (pw2 * ep2 * (1 + r2)) +
     Complex.I * ΔA * (pw1 * ep1 * (1 + r1)) * sg2 *
      (Complex.I * (-s * μ + (bxi + bB1)) * (pw2 * ep2 * (1 + r2)) +
        pw2 * ep2 * (dψ2 * (1 + r2) + dr2))) -
    s * (ΔA * (sg1 + sg2) * μ * (ep1 * ep2)) * ph =
    ph * ep1 * ep2 * (
      (s * (r1 + r2 + r1 * r2)) * (ΔA * ((sg1 + sg2) * μ)) +
      ((1 + r1) * (1 + r2)) * (
        ΔA * (sg1 * bxi) - ΔA * (sg2 * bxi) - ΔA * (sg1 * bB1) - ΔA * (sg2 * bB1) -
        Complex.I * (ΔA * (sg1 * dψ1)) + Complex.I * (ΔA * (sg2 * dψ2))) -
      Complex.I * (1 + r2) * (ΔA * (sg1 * dr1)) +
      Complex.I * (1 + r1) * (ΔA * (sg2 * dr2))) := by
  subst hph
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (ΔA * ep1 * ep2 * pw1 * pw2 * (1 + r1) * (1 + r2) *
      (-(sg1 * (s * μ + (bxi - bB1))) + sg2 * (-s * μ + (bxi + bB1)))) * hI2

private lemma isakov_cross_integrands_decomp {L M_Amax M_q M_ψ1 M_ψ2 M_dψ : ℝ}
    (hL : 0 < L) (hMA : 0 ≤ M_Amax) (_hMq : 0 ≤ M_q) (hMdψ : 0 ≤ M_dψ)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_Amax)
    (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_Amax)
    {q₁ q₂ : R3 → ℝ}
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q)
    (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    {ξ : R3} {B : OrthonormalBasis (Fin 3) ℝ R3} (hB1_0 : B 1 0 = 0)
    {s β : ℝ} (hs : 1 ≤ s) (hβ : s ≤ β) (hβs : β - s ≤ ‖ξ‖ ^ 2 / (8 * s))
    {ψ₁ ψ₂ r₁ r₂ : R3 → ℂ}
    (hψ₁_cd : ContDiff ℝ 1 ψ₁) (hψ₂_cd : ContDiff ℝ 1 ψ₂)
    (hr₁_cd : ContDiff ℝ 1 r₁) (hr₂_cd : ContDiff ℝ 1 r₂)
    (hψ₁_b : ∀ y ∈ closedBox3 (2 * L), ‖ψ₁ y‖ ≤ M_ψ1)
    (hψ₂_b : ∀ y ∈ closedBox3 (2 * L), ‖ψ₂ y‖ ≤ M_ψ2)
    (hdψ₁_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 (2 * L), ‖dirDeriv e3 j ψ₁ y‖ ≤ M_dψ)
    (hdψ₂_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 (2 * L), ‖dirDeriv e3 j ψ₂ y‖ ≤ M_dψ) :
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
    let u₁ : R3 → ℂ := fun y => cgoPlaneWave ζ₁ y * Complex.exp (ψ₁ y) * (1 + r₁ y)
    let u₂ : R3 → ℂ := fun y => conj (cgoPlaneWave ζ₂ y * Complex.exp (ψ₂ y) * (1 + r₂ y))
    let F₁₂ : R3 → ℂ := fun x =>
      (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
        ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
        ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))) *
      Complex.exp (ψ₁ (x - reflect0Shift L) + ψ₂ (reflect0Lin (x - reflect0Shift L)))
    let F₂₁ : R3 → ℂ := fun x =>
      (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
        ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
        ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))) *
      Complex.exp (ψ₁ (reflect0Lin (x - reflect0Shift L)) + ψ₂ (x - reflect0Shift L))
    let C_b : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
      (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
    let E_ψ : ℝ := Real.exp M_ψ1 * Real.exp M_ψ2
    ∀ x ∈ boxSetND e3 L,
      let y := x - reflect0Shift L
      let ry := reflect0Lin y
      let ph12 := Complex.exp (Complex.I *
        ((-(ξ 1 * y 1 + ξ 2 * y 2) + 2 * s * (B 0 0) * y 0 : ℝ) : ℂ))
      let ph21 := Complex.exp (Complex.I *
        ((-(ξ 1 * y 1 + ξ 2 * y 2) - 2 * s * (B 0 0) * y 0 : ℝ) : ℂ))
      ‖magAlessCross12 L A₁ A₂ q₁ q₂ u₁ u₂ x - (s : ℂ) * F₁₂ x * ph12‖ ≤
        E_ψ * (6 * M_Amax * s * (‖r₁ y‖ + ‖r₂ ry‖ + ‖r₁ y‖ * ‖r₂ ry‖) +
          C_b * (1 + ‖r₁ y‖ + ‖r₂ ry‖ + ‖r₁ y‖ * ‖r₂ ry‖) +
          2 * M_Amax * (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₁ y‖ ^ 2) * (1 + ‖r₂ ry‖) +
            (1 + ‖r₁ y‖) * Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₂ ry‖ ^ 2))) ∧
      ‖magAlessCross21 L A₁ A₂ q₁ q₂ u₁ u₂ x - (s : ℂ) * F₂₁ x * ph21‖ ≤
        E_ψ * (6 * M_Amax * s * (‖r₁ ry‖ + ‖r₂ y‖ + ‖r₁ ry‖ * ‖r₂ y‖) +
          C_b * (1 + ‖r₁ ry‖ + ‖r₂ y‖ + ‖r₁ ry‖ * ‖r₂ y‖) +
          2 * M_Amax * (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₁ ry‖ ^ 2) * (1 + ‖r₂ y‖) +
            (1 + ‖r₁ ry‖) * Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₂ y‖ ^ 2))) := by
  intro ζ₁ ζ₂ u₁ u₂ F₁₂ F₂₁ C_b E_ψ x hx y ry ph12 ph21
  have hs_pos : 0 < s := by linarith
  have hx_cl : x ∈ closedBox3 L := boxSetND_subset_closedBox3 L hx
  have hy_mem : y ∈ boxSetND e3 (2 * L) := leftHalfBox3_subset_double hL ⟨x, hx, rfl⟩
  have hry_mem : ry ∈ boxSetND e3 (2 * L) := rightHalfBox3_subset_double hL ⟨x, hx, rfl⟩
  have hy_cl : y ∈ closedBox3 (2 * L) := boxSetND_subset_closedBox3 (2 * L) hy_mem
  have hry_cl : ry ∈ closedBox3 (2 * L) := boxSetND_subset_closedBox3 (2 * L) hry_mem
  have hΔA : ‖A₁ x - A₂ x‖ ≤ 2 * M_Amax :=
    (norm_sub_le (A₁ x) (A₂ x)).trans (by linarith [hA₁_b x hx_cl, hA₂_b x hx_cl])
  have hpot : |‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x| ≤ 2 * M_Amax ^ 2 + 2 * M_q := by
    have h1 : ‖A₁ x‖ ^ 2 ≤ M_Amax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA₁_b x hx_cl) 2
    have h2 : ‖A₂ x‖ ^ 2 ≤ M_Amax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA₂_b x hx_cl) 2
    have hq1 := abs_le.mp (hq₁_b x hx_cl)
    have hq2 := abs_le.mp (hq₂_b x hx_cl)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖A₁ x‖, sq_nonneg ‖A₂ x‖]
  have hexp1 : ∀ z ∈ closedBox3 (2 * L), ‖Complex.exp (ψ₁ z)‖ ≤ Real.exp M_ψ1 := fun z hz => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm (ψ₁ z)).trans (hψ₁_b z hz))
  have hexp2 : ∀ z ∈ closedBox3 (2 * L), ‖Complex.exp (ψ₂ z)‖ ≤ Real.exp M_ψ2 := fun z hz => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm (ψ₂ z)).trans (hψ₂_b z hz))
  set v₂ : R3 → ℂ := fun z => cgoPlaneWave ζ₂ z * Complex.exp (ψ₂ z) * (1 + r₂ z)
  have hu2_conj : ∀ z : R3, conj (u₂ z) = v₂ z := fun z => Complex.conj_conj _
  have hdu1 : ∀ (j : Fin 3) (z : R3),
      dirDeriv e3 j u₁ z =
        Complex.I * evalR ζ₁ (e3 j) * u₁ z +
        cgoPlaneWave ζ₁ z * Complex.exp (ψ₁ z) *
          (dirDeriv e3 j ψ₁ z * (1 + r₁ z) + dirDeriv e3 j r₁ z) := fun j z => by
    have h1 := dirDeriv_cgoPlaneWave ζ₁ e3 j z
    have hpw_cd : ContDiff ℝ 1 (cgoPlaneWave ζ₁) := contDiff_cgoPlaneWave ζ₁ |>.of_le (by simp)
    have hexp_cd : ContDiff ℝ 1 (fun w => Complex.exp (ψ₁ w)) := Complex.contDiff_exp.comp hψ₁_cd
    have hprod1 : dirDeriv e3 j (fun w => cgoPlaneWave ζ₁ w * Complex.exp (ψ₁ w)) z =
        Complex.I * evalR ζ₁ (e3 j) * (cgoPlaneWave ζ₁ z * Complex.exp (ψ₁ z)) +
          cgoPlaneWave ζ₁ z * (Complex.exp (ψ₁ z) * dirDeriv e3 j ψ₁ z) := by
      unfold dirDeriv
      have hf1 := (hpw_cd.differentiable (by norm_num) z).hasFDerivAt
      have hf2 : HasFDerivAt (fun w => Complex.exp (ψ₁ w))
          (Complex.exp (ψ₁ z) • fderiv ℝ ψ₁ z) z :=
        (Complex.hasDerivAt_exp (ψ₁ z)).comp_hasFDerivAt z
          (hψ₁_cd.differentiable (by norm_num) z).hasFDerivAt
      change (fderiv ℝ (cgoPlaneWave ζ₁ * fun w => Complex.exp (ψ₁ w)) z) (e3 j) = _
      rw [(hf1.mul hf2).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      unfold dirDeriv at h1
      rw [h1]; ring
    unfold dirDeriv u₁
    have hf12 := ((hpw_cd.mul hexp_cd).differentiable (by norm_num) z).hasFDerivAt
    have hf3 : HasFDerivAt ((fun _ : R3 => (1 : ℂ)) + r₁) (fderiv ℝ r₁ z) z := by
      simpa only [zero_add] using
        (hasFDerivAt_const (1 : ℂ) z).add (hr₁_cd.differentiable (by norm_num) z).hasFDerivAt
    change (fderiv ℝ ((fun w => cgoPlaneWave ζ₁ w * Complex.exp (ψ₁ w)) *
      ((fun _ : R3 => (1 : ℂ)) + r₁)) z) (e3 j) = _
    rw [(hf12.mul hf3).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply]
    unfold dirDeriv at hprod1
    rw [hprod1]; ring
  have hdu2 : ∀ (j : Fin 3) (z : R3),
      conj (dirDeriv e3 j u₂ z) =
        Complex.I * evalR ζ₂ (e3 j) * v₂ z +
        cgoPlaneWave ζ₂ z * Complex.exp (ψ₂ z) *
          (dirDeriv e3 j ψ₂ z * (1 + r₂ z) + dirDeriv e3 j r₂ z) := fun j z => by
    have hdv2 : conj (dirDeriv e3 j u₂ z) = dirDeriv e3 j v₂ z := by
      have hu2_eq : u₂ = Complex.conjCLE.toContinuousLinearMap ∘ v₂ := rfl
      have hv2_cd : ContDiff ℝ 1 v₂ :=
        (((contDiff_cgoPlaneWave ζ₂).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ₂_cd)).mul
          (contDiff_const.add hr₂_cd)
      unfold dirDeriv
      rw [hu2_eq, (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
        (hv2_cd.differentiable (by norm_num) z).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      exact Complex.conj_conj _
    rw [hdv2]
    have h1 := dirDeriv_cgoPlaneWave ζ₂ e3 j z
    have hpw_cd : ContDiff ℝ 1 (cgoPlaneWave ζ₂) := contDiff_cgoPlaneWave ζ₂ |>.of_le (by simp)
    have hexp_cd : ContDiff ℝ 1 (fun w => Complex.exp (ψ₂ w)) := Complex.contDiff_exp.comp hψ₂_cd
    have hprod1 : dirDeriv e3 j (fun w => cgoPlaneWave ζ₂ w * Complex.exp (ψ₂ w)) z =
        Complex.I * evalR ζ₂ (e3 j) * (cgoPlaneWave ζ₂ z * Complex.exp (ψ₂ z)) +
          cgoPlaneWave ζ₂ z * (Complex.exp (ψ₂ z) * dirDeriv e3 j ψ₂ z) := by
      unfold dirDeriv
      have hf1 := (hpw_cd.differentiable (by norm_num) z).hasFDerivAt
      have hf2 : HasFDerivAt (fun w => Complex.exp (ψ₂ w))
          (Complex.exp (ψ₂ z) • fderiv ℝ ψ₂ z) z :=
        (Complex.hasDerivAt_exp (ψ₂ z)).comp_hasFDerivAt z
          (hψ₂_cd.differentiable (by norm_num) z).hasFDerivAt
      change (fderiv ℝ (cgoPlaneWave ζ₂ * fun w => Complex.exp (ψ₂ w)) z) (e3 j) = _
      rw [(hf1.mul hf2).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      unfold dirDeriv at h1
      rw [h1]; ring
    unfold dirDeriv v₂
    have hf12 := ((hpw_cd.mul hexp_cd).differentiable (by norm_num) z).hasFDerivAt
    have hf3 : HasFDerivAt ((fun _ : R3 => (1 : ℂ)) + r₂) (fderiv ℝ r₂ z) z := by
      simpa only [zero_add] using
        (hasFDerivAt_const (1 : ℂ) z).add (hr₂_cd.differentiable (by norm_num) z).hasFDerivAt
    change (fderiv ℝ ((fun w => cgoPlaneWave ζ₂ w * Complex.exp (ψ₂ w)) *
      ((fun _ : R3 => (1 : ℂ)) + r₂)) z) (e3 j) = _
    rw [(hf12.mul hf3).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply]
    unfold dirDeriv at hprod1
    rw [hprod1]; ring
  have hev1 : ∀ j : Fin 3, evalR ζ₁ (e3 j) =
      (s : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)) +
      ((-(1 / 2 : ℝ) * ξ j : ℂ) - Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)) := fun j => by
    unfold evalR; dsimp only [ζ₁]
    have hi : ∀ v : R3, ⟪v, e3 j⟫ = v j := fun v => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      fin_cases j <;> simp [e3, EuclideanSpace.basisFun_apply]
    rw [hi, hi]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  have hev2 : ∀ j : Fin 3, evalR ζ₂ (e3 j) =
      -(s : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)) +
      ((-(1 / 2 : ℝ) * ξ j : ℂ) + Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)) := fun j => by
    unfold evalR; dsimp only [ζ₂]
    have hi : ∀ v : R3, ⟪v, e3 j⟫ = v j := fun v => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      fin_cases j <;> simp [e3, EuclideanSpace.basisFun_apply]
    rw [hi, hi]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  have hcs_A : ∀ c : Fin 3 → ℂ,
      ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) * c j‖ ≤
        2 * M_Amax * Real.sqrt (∑ j : Fin 3, ‖c j‖ ^ 2) := fun c => by
    have htri : ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) * c j‖ ≤
        ∑ j : Fin 3, |(A₁ x - A₂ x) j| * ‖c j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; rfl
    have hsq : (∑ j : Fin 3, |(A₁ x - A₂ x) j| * ‖c j‖) ^ 2 ≤
        (∑ j : Fin 3, |(A₁ x - A₂ x) j| ^ 2) * (∑ j : Fin 3, ‖c j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |(A₁ x - A₂ x) j|) (fun j => ‖c j‖)
    have hA_sq : ∑ j : Fin 3, |(A₁ x - A₂ x) j| ^ 2 = ‖A₁ x - A₂ x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ => by simp
    rw [hA_sq] at hsq
    have hle : ∑ j : Fin 3, |(A₁ x - A₂ x) j| * ‖c j‖ ≤
        ‖A₁ x - A₂ x‖ * Real.sqrt (∑ j : Fin 3, ‖c j‖ ^ 2) := by
      have hnn : 0 ≤ ∑ j : Fin 3, |(A₁ x - A₂ x) j| * ‖c j‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (norm_nonneg (A₁ x - A₂ x)),
        ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    exact (htri.trans hle).trans (mul_le_mul_of_nonneg_right hΔA (Real.sqrt_nonneg _))
  have hnorm_B_vec : ∀ σ : Fin 3 → ℝ, (∀ j, |σ j| ≤ 2) →
      Real.sqrt (∑ j : Fin 3,
          ‖((σ j : ℝ) : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))‖ ^ 2) ≤
        3 := fun σ hσ => by
    have hsq : ∑ j : Fin 3, ‖((σ j : ℝ) : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))‖ ^ 2 ≤
        9 := by
      have hterm : ∀ j : Fin 3,
          ‖((σ j : ℝ) : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))‖ ^ 2 ≤
            4 * (B 0 j ^ 2 + B 1 j ^ 2) := fun j => by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, one_mul,
          zero_sub]
        have hs4 : |σ j| ^ 2 ≤ 4 := by nlinarith [hσ j, abs_nonneg (σ j)]
        nlinarith [sq_nonneg (B 0 j), sq_nonneg (B 1 j)]
      calc ∑ j : Fin 3, ‖((σ j : ℝ) : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))‖ ^ 2
          ≤ ∑ j : Fin 3, 4 * (B 0 j ^ 2 + B 1 j ^ 2) := Finset.sum_le_sum fun j _ => hterm j
        _ = 4 * ((∑ j : Fin 3, B 0 j ^ 2) + (∑ j : Fin 3, B 1 j ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 4 * (‖B 0‖ ^ 2 + ‖B 1‖ ^ 2) := by
            simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        _ = 8 := by rw [B.orthonormal.1 0, B.orthonormal.1 1]; norm_num
        _ ≤ 9 := by norm_num
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by norm_num)
  have hnorm_xi_vec : ∀ σ : Fin 3 → ℝ, (∀ j, |σ j| ≤ 1) →
      Real.sqrt (∑ j : Fin 3, ‖((σ j : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * ξ j : ℂ))‖ ^ 2) ≤
        ‖ξ‖ / 2 := fun σ hσ => by
    have hsq : ∑ j : Fin 3, ‖((σ j : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * ξ j : ℂ))‖ ^ 2 ≤
        (‖ξ‖ / 2) ^ 2 := by
      have hterm : ∀ j : Fin 3,
          ‖((σ j : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * ξ j : ℂ))‖ ^ 2 ≤ (1 / 4 : ℝ) * ξ j ^ 2 := fun j => by
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul, mul_pow]
        have h12 : ‖(-(1 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 4 := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; norm_num
        rw [h12, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_abs]
        have hs1 : σ j ^ 2 ≤ 1 := by nlinarith [hσ j, abs_nonneg (σ j), sq_abs (σ j)]
        nlinarith [sq_nonneg (ξ j)]
      calc ∑ j : Fin 3, ‖((σ j : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * ξ j : ℂ))‖ ^ 2
          ≤ ∑ j : Fin 3, (1 / 4 : ℝ) * ξ j ^ 2 := Finset.sum_le_sum fun j _ => hterm j
        _ = (1 / 4 : ℝ) * ‖ξ‖ ^ 2 := by
            rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
            congr 1; refine Finset.sum_congr rfl fun j _ => by simp
        _ = (‖ξ‖ / 2) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hnorm_B1_vec : ∀ σ : Fin 3 → ℝ, (∀ j, |σ j| ≤ 1) →
      Real.sqrt (∑ j : Fin 3,
          ‖((σ j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ))‖ ^ 2) ≤
        ‖ξ‖ ^ 2 / 8 := fun σ hσ => by
    have hβs1 : β - s ≤ ‖ξ‖ ^ 2 / 8 := by
      calc β - s ≤ ‖ξ‖ ^ 2 / (8 * s) := hβs
        _ ≤ ‖ξ‖ ^ 2 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [sq_nonneg ‖ξ‖, hs]
    have hsq : ∑ j : Fin 3,
        ‖((σ j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ))‖ ^ 2 ≤
        (‖ξ‖ ^ 2 / 8) ^ 2 := by
      have hterm : ∀ j : Fin 3,
          ‖((σ j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ))‖ ^ 2 ≤
            (‖ξ‖ ^ 2 / 8) ^ 2 * B 1 j ^ 2 := fun j => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow]
        simp only [sq_abs]
        have hs1 : σ j ^ 2 ≤ 1 := by nlinarith [hσ j, abs_nonneg (σ j), sq_abs (σ j)]
        have hβ2 : (β - s) ^ 2 ≤ (‖ξ‖ ^ 2 / 8) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hβs1 2
        calc σ j ^ 2 * ((β - s) ^ 2 * B 1 j ^ 2)
            ≤ 1 * ((‖ξ‖ ^ 2 / 8) ^ 2 * B 1 j ^ 2) :=
              mul_le_mul hs1 (mul_le_mul_of_nonneg_right hβ2 (sq_nonneg _))
                (mul_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_one
          _ = (‖ξ‖ ^ 2 / 8) ^ 2 * B 1 j ^ 2 := one_mul _
      calc ∑ j : Fin 3, ‖((σ j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ))‖ ^ 2
          ≤ ∑ j : Fin 3, (‖ξ‖ ^ 2 / 8) ^ 2 * B 1 j ^ 2 :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (‖ξ‖ ^ 2 / 8) ^ 2 * ‖B 1‖ ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ => by
              simp only [Real.norm_eq_abs, sq_abs]
        _ = (‖ξ‖ ^ 2 / 8) ^ 2 := by rw [B.orthonormal.1 1]; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hnorm_dψ : ∀ (ψ : R3 → ℂ) (z : R3) (sg : Fin 3 → ℝ),
      (∀ j, |sg j| = 1) → (∀ j : Fin 3, ‖dirDeriv e3 j ψ z‖ ≤ M_dψ) →
      Real.sqrt (∑ j : Fin 3, ‖((sg j : ℝ) : ℂ) * dirDeriv e3 j ψ z‖ ^ 2) ≤ 2 * M_dψ :=
    fun ψ z sg hsg hd => by
      have hsq : ∑ j : Fin 3, ‖((sg j : ℝ) : ℂ) * dirDeriv e3 j ψ z‖ ^ 2 ≤ (2 * M_dψ) ^ 2 := by
        calc ∑ j : Fin 3, ‖((sg j : ℝ) : ℂ) * dirDeriv e3 j ψ z‖ ^ 2
            ≤ ∑ _j : Fin 3, M_dψ ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsg j, one_mul]
              exact pow_le_pow_left₀ (norm_nonneg _) (hd j) 2
          _ = 3 * M_dψ ^ 2 := by simp
          _ ≤ (2 * M_dψ) ^ 2 := by nlinarith [sq_nonneg M_dψ]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hcore : ∀ (z₁ z₂ : R3) (hz₁ : z₁ ∈ closedBox3 (2 * L)) (hz₂ : z₂ ∈ closedBox3 (2 * L))
      (ph : ℂ) (hph_eq : cgoPlaneWave ζ₁ z₁ * cgoPlaneWave ζ₂ z₂ = ph) (hph_norm : ‖ph‖ = 1)
      (sg1 sg2 : Fin 3 → ℝ)
      (hsg1 : ∀ j, |sg1 j| = 1) (hsg2 : ∀ j, |sg2 j| = 1)
      (hsg_sum : ∀ j, sg1 j + sg2 j = 1 + (if j = 0 then (-1 : ℝ) else 1)),
      ‖((∑ j : Fin 3,
          (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * ((sg1 j : ℝ) : ℂ) *
            dirDeriv e3 j u₁ z₁ * conj (u₂ z₂) +
           Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * u₁ z₁ *
            ((sg2 j : ℝ) : ℂ) * conj (dirDeriv e3 j u₂ z₂))) +
        (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * u₁ z₁ * conj (u₂ z₂))) -
        (s : ℂ) * ((∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
          ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))) *
          Complex.exp (ψ₁ z₁ + ψ₂ z₂)) * ph‖ ≤
      E_ψ * (6 * M_Amax * s * (‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖) +
        C_b * (1 + ‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖) +
        2 * M_Amax * (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₁ z₁‖ ^ 2) * (1 + ‖r₂ z₂‖) +
          (1 + ‖r₁ z₁‖) * Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₂ z₂‖ ^ 2))) := by
    intro z₁ z₂ hz₁ hz₂ ph hph_eq hph_norm sg1 sg2 hsg1 hsg2 hsg_sum
    set ep : ℂ := ph * Complex.exp (ψ₁ z₁) * Complex.exp (ψ₂ z₂)
    have hep_norm : ‖ep‖ ≤ E_ψ := by
      dsimp only [ep, E_ψ]
      rw [norm_mul, norm_mul, hph_norm, one_mul]
      exact mul_le_mul (hexp1 z₁ hz₁) (hexp2 z₂ hz₂) (norm_nonneg _) (Real.exp_nonneg _)
    set P : ℂ := r₁ z₁ + r₂ z₂ + r₁ z₁ * r₂ z₂
    have hP_le : ‖P‖ ≤ ‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖ := by
      dsimp only [P]
      calc ‖r₁ z₁ + r₂ z₂ + r₁ z₁ * r₂ z₂‖
          ≤ ‖r₁ z₁ + r₂ z₂‖ + ‖r₁ z₁ * r₂ z₂‖ := norm_add_le _ _
        _ ≤ (‖r₁ z₁‖ + ‖r₂ z₂‖) + ‖r₁ z₁‖ * ‖r₂ z₂‖ := by
            rw [norm_mul]; exact add_le_add (norm_add_le _ _) le_rfl
    have h1P_le : ‖(1 : ℂ) + r₁ z₁‖ * ‖(1 : ℂ) + r₂ z₂‖ ≤
        1 + ‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖ := by
      have h1 : ‖(1 : ℂ) + r₁ z₁‖ ≤ 1 + ‖r₁ z₁‖ := by simpa using norm_add_le (1 : ℂ) (r₁ z₁)
      have h2 : ‖(1 : ℂ) + r₂ z₂‖ ≤ 1 + ‖r₂ z₂‖ := by simpa using norm_add_le (1 : ℂ) (r₂ z₂)
      have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      linarith
    have halg :
        ((∑ j : Fin 3,
          (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * ((sg1 j : ℝ) : ℂ) *
            dirDeriv e3 j u₁ z₁ * conj (u₂ z₂) +
           Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * u₁ z₁ *
            ((sg2 j : ℝ) : ℂ) * conj (dirDeriv e3 j u₂ z₂))) +
        (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * u₁ z₁ * conj (u₂ z₂))) -
        (s : ℂ) * ((∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
          ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))) *
          Complex.exp (ψ₁ z₁ + ψ₂ z₂)) * ph =
        ep * (
          ((s : ℂ) * P) * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j + sg2 j : ℝ) : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)))) +
          ((1 + r₁ z₁) * (1 + r₂ z₂)) * (
            (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (((sg1 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))) -
            (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (((sg2 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))) -
            (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (((sg1 j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)))) -
            (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (((sg2 j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)))) -
            Complex.I * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (((sg1 j : ℝ) : ℂ) * dirDeriv e3 j ψ₁ z₁)) +
            Complex.I * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (((sg2 j : ℝ) : ℂ) * dirDeriv e3 j ψ₂ z₂)) +
            (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ))) -
          Complex.I * (1 + r₂ z₂) * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j : ℝ) : ℂ) * dirDeriv e3 j r₁ z₁)) +
          Complex.I * (1 + r₁ z₁) * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg2 j : ℝ) : ℂ) * dirDeriv e3 j r₂ z₂))) := by
      simp_rw [hu2_conj, hdu1, hdu2, hev1, hev2, Complex.exp_add]
      have hpw_f : ∀ a b : ℂ,
          (cgoPlaneWave ζ₁ z₁ * Complex.exp (ψ₁ z₁) * a) *
            (cgoPlaneWave ζ₂ z₂ * Complex.exp (ψ₂ z₂) * b) = ep * (a * b) := fun a b => by
        dsimp only [ep]
        linear_combination (Complex.exp (ψ₁ z₁) * Complex.exp (ψ₂ z₂) * a * b) * hph_eq
      dsimp only [u₁, v₂, P]
      have hsum_eq :
          (∑ j : Fin 3,
            (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * ((sg1 j : ℝ) : ℂ) *
              (Complex.I * ((s : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)) +
                ((-(1 / 2 : ℝ) * ξ j : ℂ) - Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ))) *
                (cgoPlaneWave ζ₁ z₁ * Complex.exp (ψ₁ z₁) * (1 + r₁ z₁)) +
                cgoPlaneWave ζ₁ z₁ * Complex.exp (ψ₁ z₁) *
                  (dirDeriv e3 j ψ₁ z₁ * (1 + r₁ z₁) + dirDeriv e3 j r₁ z₁)) *
              (cgoPlaneWave ζ₂ z₂ * Complex.exp (ψ₂ z₂) * (1 + r₂ z₂)) +
            Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (cgoPlaneWave ζ₁ z₁ * Complex.exp (ψ₁ z₁) * (1 + r₁ z₁)) *
              ((sg2 j : ℝ) : ℂ) *
              (Complex.I * (-(s : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)) +
                ((-(1 / 2 : ℝ) * ξ j : ℂ) + Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ))) *
                (cgoPlaneWave ζ₂ z₂ * Complex.exp (ψ₂ z₂) * (1 + r₂ z₂)) +
                cgoPlaneWave ζ₂ z₂ * Complex.exp (ψ₂ z₂) *
                  (dirDeriv e3 j ψ₂ z₂ * (1 + r₂ z₂) + dirDeriv e3 j r₂ z₂)))) -
          (∑ j : Fin 3,
            (s : ℂ) * (((A₁ x j - A₂ x j : ℝ) : ℂ) *
              ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
              ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)) *
              (Complex.exp (ψ₁ z₁) * Complex.exp (ψ₂ z₂))) * ph) =
          ∑ j : Fin 3, ep * (
            ((s : ℂ) * (r₁ z₁ + r₂ z₂ + r₁ z₁ * r₂ z₂)) *
              (((A₁ x j - A₂ x j : ℝ) : ℂ) * (((sg1 j + sg2 j : ℝ) : ℂ) *
                ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)))) +
            ((1 + r₁ z₁) * (1 + r₂ z₂)) * (
              ((A₁ x j - A₂ x j : ℝ) : ℂ) * (((sg1 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ)) -
              ((A₁ x j - A₂ x j : ℝ) : ℂ) * (((sg2 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ)) -
              ((A₁ x j - A₂ x j : ℝ) : ℂ) * (((sg1 j : ℝ) : ℂ) *
                (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ))) -
              ((A₁ x j - A₂ x j : ℝ) : ℂ) * (((sg2 j : ℝ) : ℂ) *
                (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ))) -
              Complex.I * (((A₁ x j - A₂ x j : ℝ) : ℂ) *
                (((sg1 j : ℝ) : ℂ) * dirDeriv e3 j ψ₁ z₁)) +
              Complex.I * (((A₁ x j - A₂ x j : ℝ) : ℂ) *
                (((sg2 j : ℝ) : ℂ) * dirDeriv e3 j ψ₂ z₂))) -
            Complex.I * (1 + r₂ z₂) * (((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (((sg1 j : ℝ) : ℂ) * dirDeriv e3 j r₁ z₁)) +
            Complex.I * (1 + r₁ z₁) * (((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (((sg2 j : ℝ) : ℂ) * dirDeriv e3 j r₂ z₂))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsgj : ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) =
            (sg1 j : ℂ) + (sg2 j : ℂ) := by rw [← hsg_sum j, Complex.ofReal_add]
        rw [hsgj, Complex.ofReal_add]
        exact isakov_cross_term_alg hph_eq
      have hpot_eq :
          (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) *
            (cgoPlaneWave ζ₁ z₁ * Complex.exp (ψ₁ z₁) * (1 + r₁ z₁)) *
            (cgoPlaneWave ζ₂ z₂ * Complex.exp (ψ₂ z₂) * (1 + r₂ z₂))) =
          ep * (((1 + r₁ z₁) * (1 + r₂ z₂)) *
            ((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ)) := by
        rw [mul_assoc, hpw_f]; ring
      have hlhs_s : (s : ℂ) * ((∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
          ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))) *
          (Complex.exp (ψ₁ z₁) * Complex.exp (ψ₂ z₂))) * ph =
          ∑ j : Fin 3, (s : ℂ) * (((A₁ x j - A₂ x j : ℝ) : ℂ) *
            ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
            ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)) *
            (Complex.exp (ψ₁ z₁) * Complex.exp (ψ₂ z₂))) * ph := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      rw [hlhs_s]
      simp only [mul_add, mul_sub, Finset.mul_sum] at hsum_eq ⊢
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_eq ⊢
      linear_combination hsum_eq + hpot_eq
    rw [halg, norm_mul]
    refine mul_le_mul hep_norm ?_ (norm_nonneg _) (by dsimp only [E_ψ]; positivity)
    have hb_sP : ‖((s : ℂ) * P) * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
        (((sg1 j + sg2 j : ℝ) : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))))‖ ≤
        6 * M_Amax * s * (‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      have hsum_le : ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          (((sg1 j + sg2 j : ℝ) : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)))‖ ≤
          6 * M_Amax := by
        have h1 := hcs_A (fun j => ((sg1 j + sg2 j : ℝ) : ℂ) *
          ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)))
        have h2 := hnorm_B_vec (fun j => sg1 j + sg2 j) (fun j => by
          calc |sg1 j + sg2 j| ≤ |sg1 j| + |sg2 j| := abs_add_le _ _
            _ = 2 := by rw [hsg1 j, hsg2 j]; norm_num)
        calc ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
              (((sg1 j + sg2 j : ℝ) : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)))‖
            ≤ 2 * M_Amax * Real.sqrt _ := h1
          _ ≤ 2 * M_Amax * 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 6 * M_Amax := by ring
      calc s * ‖P‖ * ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j + sg2 j : ℝ) : ℂ) * ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ)))‖
          ≤ (s * (‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖)) * (6 * M_Amax) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hP_le hs_pos.le) hsum_le
              (norm_nonneg _) (by positivity)
        _ = 6 * M_Amax * s * (‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖) := by ring
    have hb_Cb : ‖((1 + r₁ z₁) * (1 + r₂ z₂)) * (
          (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))) -
          (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg2 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))) -
          (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)))) -
          (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg2 j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)))) -
          Complex.I * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j : ℝ) : ℂ) * dirDeriv e3 j ψ₁ z₁)) +
          Complex.I * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg2 j : ℝ) : ℂ) * dirDeriv e3 j ψ₂ z₂)) +
          (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ)))‖ ≤
        C_b * (1 + ‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖) := by
      rw [norm_mul, norm_mul]
      have hx1 : ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          (((sg1 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))‖ ≤ M_Amax * ‖ξ‖ := by
        have h1 := hcs_A (fun j => ((sg1 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))
        have h2 := hnorm_xi_vec sg1 (fun j => (hsg1 j).le)
        calc _ ≤ 2 * M_Amax * (‖ξ‖ / 2) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = M_Amax * ‖ξ‖ := by ring
      have hx2 : ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          (((sg2 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))‖ ≤ M_Amax * ‖ξ‖ := by
        have h1 := hcs_A (fun j => ((sg2 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))
        have h2 := hnorm_xi_vec sg2 (fun j => (hsg2 j).le)
        calc _ ≤ 2 * M_Amax * (‖ξ‖ / 2) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = M_Amax * ‖ξ‖ := by ring
      have hb1 : ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          (((sg1 j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)))‖ ≤
          2 * M_Amax * (‖ξ‖ ^ 2 / 8) :=
        (hcs_A _).trans (mul_le_mul_of_nonneg_left (hnorm_B1_vec sg1 (fun j => (hsg1 j).le))
          (by positivity))
      have hb2 : ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          (((sg2 j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)))‖ ≤
          2 * M_Amax * (‖ξ‖ ^ 2 / 8) :=
        (hcs_A _).trans (mul_le_mul_of_nonneg_left (hnorm_B1_vec sg2 (fun j => (hsg2 j).le))
          (by positivity))
      have hp1 : ‖Complex.I * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          (((sg1 j : ℝ) : ℂ) * dirDeriv e3 j ψ₁ z₁))‖ ≤ 2 * M_Amax * (2 * M_dψ) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (hcs_A _).trans (mul_le_mul_of_nonneg_left
          (hnorm_dψ ψ₁ z₁ sg1 hsg1 (fun j => hdψ₁_b j z₁ hz₁)) (by positivity))
      have hp2 : ‖Complex.I * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
          (((sg2 j : ℝ) : ℂ) * dirDeriv e3 j ψ₂ z₂))‖ ≤ 2 * M_Amax * (2 * M_dψ) := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (hcs_A _).trans (mul_le_mul_of_nonneg_left
          (hnorm_dψ ψ₂ z₂ sg2 hsg2 (fun j => hdψ₂_b j z₂ hz₂)) (by positivity))
      have hq_n : ‖((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ)‖ ≤
          2 * M_Amax ^ 2 + 2 * M_q := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hpot
      have hmid : ‖(∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))) -
          (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg2 j : ℝ) : ℂ) * (-(1 / 2 : ℝ) * ξ j : ℂ))) -
          (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)))) -
          (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg2 j : ℝ) : ℂ) * (Complex.I * ((β - s : ℝ) : ℂ) * (B 1 j : ℂ)))) -
          Complex.I * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j : ℝ) : ℂ) * dirDeriv e3 j ψ₁ z₁)) +
          Complex.I * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg2 j : ℝ) : ℂ) * dirDeriv e3 j ψ₂ z₂)) +
          (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ))‖ ≤ C_b := by
        refine isakov_norm_sum7_le.trans ?_
        dsimp only [C_b]
        linarith only [hx1, hx2, hb1, hb2, hp1, hp2, hq_n]
      calc ‖1 + r₁ z₁‖ * ‖1 + r₂ z₂‖ * ‖_‖
          ≤ (1 + ‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖) * C_b :=
            mul_le_mul h1P_le hmid (norm_nonneg _) (by positivity)
        _ = C_b * (1 + ‖r₁ z₁‖ + ‖r₂ z₂‖ + ‖r₁ z₁‖ * ‖r₂ z₂‖) := by ring
    have hb_dr1 : ‖Complex.I * (1 + r₂ z₂) * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
        (((sg1 j : ℝ) : ℂ) * dirDeriv e3 j r₁ z₁))‖ ≤
        2 * M_Amax * (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₁ z₁‖ ^ 2) * (1 + ‖r₂ z₂‖)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have h1 : ‖1 + r₂ z₂‖ ≤ 1 + ‖r₂ z₂‖ := by simpa using norm_add_le (1 : ℂ) (r₂ z₂)
      have h2 := hcs_A (fun j => ((sg1 j : ℝ) : ℂ) * dirDeriv e3 j r₁ z₁)
      have hsq : ∑ j : Fin 3, ‖((sg1 j : ℝ) : ℂ) * dirDeriv e3 j r₁ z₁‖ ^ 2 =
          ∑ j : Fin 3, ‖dirDeriv e3 j r₁ z₁‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsg1 j, one_mul]
      rw [hsq] at h2
      calc ‖1 + r₂ z₂‖ * ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg1 j : ℝ) : ℂ) * dirDeriv e3 j r₁ z₁)‖
          ≤ (1 + ‖r₂ z₂‖) * (2 * M_Amax * Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₁ z₁‖ ^ 2)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 2 * M_Amax * (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₁ z₁‖ ^ 2) * (1 + ‖r₂ z₂‖)) := by
            ring
    have hb_dr2 : ‖Complex.I * (1 + r₁ z₁) * (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
        (((sg2 j : ℝ) : ℂ) * dirDeriv e3 j r₂ z₂))‖ ≤
        2 * M_Amax * ((1 + ‖r₁ z₁‖) * Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₂ z₂‖ ^ 2)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have h1 : ‖1 + r₁ z₁‖ ≤ 1 + ‖r₁ z₁‖ := by simpa using norm_add_le (1 : ℂ) (r₁ z₁)
      have h2 := hcs_A (fun j => ((sg2 j : ℝ) : ℂ) * dirDeriv e3 j r₂ z₂)
      have hsq : ∑ j : Fin 3, ‖((sg2 j : ℝ) : ℂ) * dirDeriv e3 j r₂ z₂‖ ^ 2 =
          ∑ j : Fin 3, ‖dirDeriv e3 j r₂ z₂‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hsg2 j, one_mul]
      rw [hsq] at h2
      calc ‖1 + r₁ z₁‖ * ‖∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
            (((sg2 j : ℝ) : ℂ) * dirDeriv e3 j r₂ z₂)‖
          ≤ (1 + ‖r₁ z₁‖) * (2 * M_Amax * Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₂ z₂‖ ^ 2)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 2 * M_Amax * ((1 + ‖r₁ z₁‖) * Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r₂ z₂‖ ^ 2)) := by
            ring
    exact isakov_norm_4_pmp_le.trans (by linarith only [hb_sP, hb_Cb, hb_dr1, hb_dr2])
  -- Specialize `hcore` to `cross12` (`sg1 = 1`, `sg2 = ±1`) and `cross21` (`sg1 = ±1`, `sg2 = 1`):
  refine ⟨?_, ?_⟩
  · have h1 := hcore y ry hy_cl hry_cl ph12 (cgoPlaneWave_cross12_eq hB1_0 s β y)
      (by dsimp only [ph12]; rw [mul_comm Complex.I _]; exact Complex.norm_exp_ofReal_mul_I _)
      (fun _ => 1) (fun j => if j = 0 then (-1 : ℝ) else 1) (fun _ => abs_one)
      (fun j => by split_ifs <;> norm_num) (fun _ => rfl)
    dsimp only [magAlessCross12, F₁₂, y, ry, ph12] at h1 ⊢
    simp only [Complex.ofReal_one, mul_one] at h1
    exact h1
  · have h2 := hcore ry y hry_cl hy_cl ph21 (cgoPlaneWave_cross21_eq hB1_0 s β y)
      (by dsimp only [ph21]; rw [mul_comm Complex.I _]; exact Complex.norm_exp_ofReal_mul_I _)
      (fun j => if j = 0 then (-1 : ℝ) else 1) (fun _ => 1)
      (fun j => by split_ifs <;> norm_num) (fun _ => abs_one) (fun j => by ring)
    dsimp only [magAlessCross21, F₂₁, y, ry, ph21] at h2 ⊢
    simp only [Complex.ofReal_one, mul_one] at h2
    exact h2


/-- Helper: L² transfer from `boxSetND e3 (2 * L)` to `boxSetND e3 L` under left shift `x - c₀`
and reflected shift `R₀ (x - c₀)`. -/
private lemma isakov_L2_shift_and_reflect_le {L B : ℝ} (hL : 0 < L)
    {f : R3 → ℝ} (hf : Continuous f) (hL2 : ∫ y in boxSetND e3 (2 * L), f y ^ 2 ≤ B ^ 2) :
    (∫ x in boxSetND e3 L, f (x - reflect0Shift L) ^ 2 ≤ B ^ 2) ∧
    (∫ x in boxSetND e3 L, f (reflect0Lin (x - reflect0Shift L)) ^ 2 ≤ B ^ 2) := by
  have hint2 : IntegrableOn (fun y => f y ^ 2) (boxSetND e3 (2 * L)) volume :=
    integrableOn_boxSetND_of_continuousR e3 (2 * L) (hf.pow 2)
  have hnn : ∀ y, 0 ≤ f y ^ 2 := fun _ => sq_nonneg _
  refine ⟨?_, ?_⟩
  · rw [integral_box3_comp_shiftLeft L (fun y => f y ^ 2)]
    exact (setIntegral_mono_set hint2 (Filter.Eventually.of_forall hnn)
      (Filter.Eventually.of_forall (leftHalfBox3_subset_double hL))).trans hL2
  · rw [integral_box3_comp_reflectShiftLeft L (fun y => f y ^ 2)]
    exact (setIntegral_mono_set hint2 (Filter.Eventually.of_forall hnn)
      (Filter.Eventually.of_forall (rightHalfBox3_subset_double hL))).trans hL2

/-- Helper: transport-residual uniform bound `≤ M_Trem` for the two `polarCauchy3D` phases
`(ψ₁, σ = 1)` and `(ψ₂, σ = -1)` on `closedBox3 L'`. -/
private lemma isakov_transport_res_le {L' M_Amax M_dψ s β : ℝ}
    (hMA : 0 ≤ M_Amax) (hMdψ : 0 ≤ M_dψ) (hs_ge1 : 1 ≤ s) (hβ_ge_s : s ≤ β)
    {ξ : R3} (hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s)) (hs_xi : ‖ξ‖ ^ 2 + 1 ≤ s)
    (B : OrthonormalBasis (Fin 3) ℝ R3) (hξ0 : ⟪ξ, B 0⟫ = 0) (hξ1 : ⟪ξ, B 1⟫ = 0)
    {tA₁ tA₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (htA₁_b : ∀ y ∈ closedBox3 L', ‖tA₁ y‖ ≤ M_Amax)
    (htA₂_b : ∀ y ∈ closedBox3 L', ‖tA₂ y‖ ≤ M_Amax)
    {ψ₁ ψ₂ : R3 → ℂ}
    (hψ₁_pde : ∀ y : R3, Complex.I * (dirDeriv B 0 ψ₁ y - Complex.I * dirDeriv B 1 ψ₁ y) =
      ((⟪tA₁ y, B 0⟫ : ℂ) - Complex.I * (⟪tA₁ y, B 1⟫ : ℂ)))
    (hψ₂_pde : ∀ y : R3, Complex.I * (dirDeriv B 0 ψ₂ y - Complex.I * dirDeriv B 1 ψ₂ y) =
      -((⟪tA₂ y, B 0⟫ : ℂ) - Complex.I * (⟪tA₂ y, B 1⟫ : ℂ)))
    (hdψ₁_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv (permBasis3 B) j ψ₁ y‖ ≤ M_dψ)
    (hdψ₂_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv (permBasis3 B) j ψ₂ y‖ ≤ M_dψ) :
    let b := permBasis3 B
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
    let M_Trem : ℝ := 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ)
    (∀ y ∈ closedBox3 L',
      ‖2 * (((1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₁ (b j) * (⟪b j, tA₁ y⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₁ (b j) * dirDeriv b j ψ₁ y))‖ ≤ M_Trem) ∧
    (∀ y ∈ closedBox3 L',
      ‖2 * (((-1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₂ (b j) * (⟪b j, tA₂ y⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₂ (b j) * dirDeriv b j ψ₂ y))‖ ≤ M_Trem) := by
  intro b ζ₁ ζ₂ M_Trem
  obtain ⟨hb0, hb1, hb2⟩ := permBasis3_apply B
  have hs_pos : 0 < s := by linarith
  have heval1 : evalR ζ₁ (b 0) = (-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) ∧
      evalR ζ₁ (b 1) = (s : ℂ) ∧ evalR ζ₁ (b 2) = -Complex.I * (β : ℂ) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold evalR; dsimp only [ζ₁]; rw [hb0]
      simp [inner_add_left, inner_smul_left, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
        B.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]
    · unfold evalR; dsimp only [ζ₁]; rw [hb1]
      simp [inner_add_left, inner_smul_left, hξ0, B.orthonormal.1 0,
        B.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
    · unfold evalR; dsimp only [ζ₁]; rw [hb2]
      simp [inner_add_left, inner_smul_left, hξ1, B.orthonormal.1 1,
        B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
  have heval2 : evalR ζ₂ (b 0) = (-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) ∧
      evalR ζ₂ (b 1) = -(s : ℂ) ∧ evalR ζ₂ (b 2) = Complex.I * (β : ℂ) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold evalR; dsimp only [ζ₂]; rw [hb0]
      simp [inner_sub_left, inner_smul_left, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
        B.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]
    · unfold evalR; dsimp only [ζ₂]; rw [hb1]
      simp [inner_sub_left, inner_smul_left, hξ0, B.orthonormal.1 0,
        B.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
    · unfold evalR; dsimp only [ζ₂]; rw [hb2]
      simp [inner_sub_left, inner_smul_left, hξ1, B.orthonormal.1 1,
        B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
  have hξ2_le : |⟪ξ, B 2⟫| ≤ ‖ξ‖ := by
    have h := abs_real_inner_le_norm ξ (B 2); rw [B.orthonormal.1 2, mul_one] at h; exact h
  have hβs_le : |β - s| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    exact hβ_sub_s.trans (by rw [div_le_one (by positivity : (0 : ℝ) < 8 * s)]; linarith)
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [Fin.sum_univ_three, Fin.sum_univ_three, heval1.1, heval1.2.1, heval1.2.2]
    have hd_b1 : dirDeriv b 1 ψ₁ y = dirDeriv B 0 ψ₁ y := by unfold dirDeriv; rw [hb1]
    have hd_b2 : dirDeriv b 2 ψ₁ y = dirDeriv B 1 ψ₁ y := by unfold dirDeriv; rw [hb2]
    have hA_b1 : ⟪b 1, tA₁ y⟫ = ⟪tA₁ y, B 0⟫ := by rw [hb1, real_inner_comm]
    have hA_b2 : ⟪b 2, tA₁ y⟫ = ⟪tA₁ y, B 1⟫ := by rw [hb2, real_inner_comm]
    rw [hd_b1, hd_b2, hA_b1, hA_b2]
    have hcancel : ((1 : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * (⟪b 0, tA₁ y⟫ : ℂ) +
          (s : ℂ) * (⟪tA₁ y, B 0⟫ : ℂ) + -Complex.I * (β : ℂ) * (⟪tA₁ y, B 1⟫ : ℂ)) -
        Complex.I * ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * dirDeriv b 0 ψ₁ y +
          (s : ℂ) * dirDeriv B 0 ψ₁ y + -Complex.I * (β : ℂ) * dirDeriv B 1 ψ₁ y) =
        (-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * ((⟪b 0, tA₁ y⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ y) +
        (-Complex.I * ((β - s : ℝ) : ℂ)) *
          ((⟪tA₁ y, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ y) := by
      have hp : (s : ℂ) * (Complex.I * (dirDeriv B 0 ψ₁ y - Complex.I * dirDeriv B 1 ψ₁ y) -
          ((⟪tA₁ y, B 0⟫ : ℂ) - Complex.I * (⟪tA₁ y, B 1⟫ : ℂ))) = 0 := by
        rw [hψ₁_pde y, sub_self, mul_zero]
      push_cast at hp ⊢; linear_combination -hp
    rw [hcancel, norm_mul, Complex.norm_ofNat]
    have ht1 : ‖(-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) *
        ((⟪b 0, tA₁ y⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ y)‖ ≤ (‖ξ‖ / 2) * (M_Amax + M_dψ) := by
      rw [norm_mul, show (-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) =
          ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hcoef : |-(1 / 2 : ℝ)| * |⟪ξ, B 2⟫| ≤ ‖ξ‖ / 2 := by
        have h12 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [h12]; linarith
      have hfac : ‖(⟪b 0, tA₁ y⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ y‖ ≤ M_Amax + M_dψ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (b 0) (tA₁ y); rw [b.orthonormal.1 0, one_mul] at h
          exact h.trans (htA₁_b y hy)
        · rw [norm_mul, Complex.norm_I, one_mul]; exact hdψ₁_b 0 y hy
      exact mul_le_mul hcoef hfac (norm_nonneg _) (by positivity)
    have ht2 : ‖-Complex.I * ((β - s : ℝ) : ℂ) *
        ((⟪tA₁ y, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ y)‖ ≤ 1 * (M_Amax + M_dψ) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hfac : ‖(⟪tA₁ y, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ y‖ ≤ M_Amax + M_dψ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (tA₁ y) (B 1); rw [B.orthonormal.1 1, mul_one] at h
          exact h.trans (htA₁_b y hy)
        · rw [norm_mul, Complex.norm_I, one_mul, ← hd_b2]; exact hdψ₁_b 2 y hy
      exact mul_le_mul hβs_le hfac (norm_nonneg _) zero_le_one
    have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    dsimp only [M_Trem]
    calc (2 : ℝ) * ‖(-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) *
            ((⟪b 0, tA₁ y⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ y) +
          -Complex.I * ((β - s : ℝ) : ℂ) *
            ((⟪tA₁ y, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ y)‖
        ≤ 2 * ((‖ξ‖ / 2) * (M_Amax + M_dψ) + 1 * (M_Amax + M_dψ)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (‖ξ‖ + 2) * (M_Amax + M_dψ) := by ring
      _ ≤ 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ) :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg ξ]) (by positivity)
  · rw [Fin.sum_univ_three, Fin.sum_univ_three, heval2.1, heval2.2.1, heval2.2.2]
    have hd_b1 : dirDeriv b 1 ψ₂ y = dirDeriv B 0 ψ₂ y := by unfold dirDeriv; rw [hb1]
    have hd_b2 : dirDeriv b 2 ψ₂ y = dirDeriv B 1 ψ₂ y := by unfold dirDeriv; rw [hb2]
    have hA_b1 : ⟪b 1, tA₂ y⟫ = ⟪tA₂ y, B 0⟫ := by rw [hb1, real_inner_comm]
    have hA_b2 : ⟪b 2, tA₂ y⟫ = ⟪tA₂ y, B 1⟫ := by rw [hb2, real_inner_comm]
    rw [hd_b1, hd_b2, hA_b1, hA_b2]
    have hcancel : ((-1 : ℝ) : ℂ) * ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * (⟪b 0, tA₂ y⟫ : ℂ) +
          -(s : ℂ) * (⟪tA₂ y, B 0⟫ : ℂ) + Complex.I * (β : ℂ) * (⟪tA₂ y, B 1⟫ : ℂ)) -
        Complex.I * ((-(1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * dirDeriv b 0 ψ₂ y +
          -(s : ℂ) * dirDeriv B 0 ψ₂ y + Complex.I * (β : ℂ) * dirDeriv B 1 ψ₂ y) =
        ((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) * ((⟪b 0, tA₂ y⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ y) +
        (-Complex.I * ((β - s : ℝ) : ℂ)) *
          ((⟪tA₂ y, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ y) := by
      have hp : (s : ℂ) * (Complex.I * (dirDeriv B 0 ψ₂ y - Complex.I * dirDeriv B 1 ψ₂ y) +
          ((⟪tA₂ y, B 0⟫ : ℂ) - Complex.I * (⟪tA₂ y, B 1⟫ : ℂ))) = 0 := by
        rw [hψ₂_pde y]; ring
      push_cast at hp ⊢; linear_combination hp
    rw [hcancel, norm_mul, Complex.norm_ofNat]
    have ht1 : ‖((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) *
        ((⟪b 0, tA₂ y⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ y)‖ ≤ (‖ξ‖ / 2) * (M_Amax + M_dψ) := by
      rw [norm_mul, show ((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) =
          (((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hcoef : |(1 / 2 : ℝ)| * |⟪ξ, B 2⟫| ≤ ‖ξ‖ / 2 := by
        have h12 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [h12]; linarith
      have hfac : ‖(⟪b 0, tA₂ y⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ y‖ ≤ M_Amax + M_dψ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (b 0) (tA₂ y); rw [b.orthonormal.1 0, one_mul] at h
          exact h.trans (htA₂_b y hy)
        · rw [norm_mul, Complex.norm_I, one_mul]; exact hdψ₂_b 0 y hy
      exact mul_le_mul hcoef hfac (norm_nonneg _) (by positivity)
    have ht2 : ‖-Complex.I * ((β - s : ℝ) : ℂ) *
        ((⟪tA₂ y, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ y)‖ ≤ 1 * (M_Amax + M_dψ) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hfac : ‖(⟪tA₂ y, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ y‖ ≤ M_Amax + M_dψ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (tA₂ y) (B 1); rw [B.orthonormal.1 1, mul_one] at h
          exact h.trans (htA₂_b y hy)
        · rw [norm_mul, Complex.norm_I, one_mul, ← hd_b2]; exact hdψ₂_b 2 y hy
      exact mul_le_mul hβs_le hfac (norm_nonneg _) zero_le_one
    have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    dsimp only [M_Trem]
    calc (2 : ℝ) * ‖((1 / 2 : ℝ) * ⟪ξ, B 2⟫ : ℂ) *
            ((⟪b 0, tA₂ y⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ y) +
          -Complex.I * ((β - s : ℝ) : ℂ) *
            ((⟪tA₂ y, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ y)‖
        ≤ 2 * ((‖ξ‖ / 2) * (M_Amax + M_dψ) + 1 * (M_Amax + M_dψ)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (‖ξ‖ + 2) * (M_Amax + M_dψ) := by ring
      _ ≤ 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ) :=
          mul_le_mul_of_nonneg_right (by linarith [norm_nonneg ξ]) (by positivity)

/-- Helper: doubled-cube `Q_{L'}` main Alessandrini integral remainder bound `≤ C_main`. -/
private lemma isakov_main_rem_combine_le
    {t1 t2 t3 t4 t5 t6 mA nxi mdpsi mq s r1 r2 g1 g2 : ℝ}
    (ht1 : t1 ≤ 4 * s * mA * (r1 + r2 + r1 * r2))
    (ht2 : t2 ≤ nxi ^ 2 / 4 * (2 * mA) * (1 + r1 + r2 + r1 * r2))
    (ht3 : t3 ≤ 2 * mA * (nxi + 4 * mdpsi) * (1 + r1 + r2 + r1 * r2))
    (ht4 : t4 ≤ 2 * mA * (g1 * (1 + r2)))
    (ht5 : t5 ≤ 2 * mA * (g2 * (1 + r1)))
    (ht6 : t6 ≤ (2 * mA ^ 2 + 2 * mq) * (1 + r1 + r2 + r1 * r2)) :
    t1 + t2 + t3 + t4 + t5 + t6 ≤
      4 * s * mA * (r1 + r2 + r1 * r2) +
      (nxi ^ 2 / 4 * (2 * mA) + (2 * mA * (nxi + 4 * mdpsi) + 2 * mA ^ 2 + 2 * mq)) *
        (1 + r1 + r2 + r1 * r2) +
      2 * mA * (g1 * (1 + r2) + g2 * (1 + r1)) := by
  linarith only [ht1, ht2, ht3, ht4, ht5, ht6]

private lemma isakov_norm_sum6_le {a1 a2 a3 a4 a5 a6 : ℂ} :
    ‖a1 + a2 + a3 + a4 + a5 + a6‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ := by
  have h1 := norm_add_le (a1 + a2 + a3 + a4 + a5) a6
  have h2 := norm_add_le (a1 + a2 + a3 + a4) a5
  have h3 := norm_add_le (a1 + a2 + a3) a4
  have h4 := norm_add_le (a1 + a2) a3
  have h5 := norm_add_le a1 a2
  linarith only [h1, h2, h3, h4, h5]

private lemma isakov_main_rem_ptwise_le {L' M_Amax M_q M_ψ1 M_ψ2 M_dψ s β : ℝ}
    (hMA : 0 ≤ M_Amax) (hMq : 0 ≤ M_q) (hMdψ : 0 ≤ M_dψ)
    (hs_ge1 : 1 ≤ s) (hβ_ge_s : s ≤ β)
    {ξ : R3} (hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s))
    (B : OrthonormalBasis (Fin 3) ℝ R3)
    {tA₁ tA₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (htA₁_b : ∀ y ∈ closedBox3 L', ‖tA₁ y‖ ≤ M_Amax)
    (htA₂_b : ∀ y ∈ closedBox3 L', ‖tA₂ y‖ ≤ M_Amax)
    {tq₁ tq₂ : R3 → ℝ}
    (htq₁_b : ∀ y ∈ closedBox3 L', |tq₁ y| ≤ M_q)
    (htq₂_b : ∀ y ∈ closedBox3 L', |tq₂ y| ≤ M_q)
    {ψ₁ ψ₂ r1S r2S : R3 → ℂ}
    (hψ₁_cd : ContDiff ℝ 2 ψ₁) (hψ₂_cd : ContDiff ℝ 2 ψ₂)
    (hψ₁_b : ∀ y ∈ closedBox3 L', ‖ψ₁ y‖ ≤ M_ψ1)
    (hψ₂_b : ∀ y ∈ closedBox3 L', ‖ψ₂ y‖ ≤ M_ψ2)
    (hdψ₁_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv (permBasis3 B) j ψ₁ y‖ ≤ M_dψ)
    (hdψ₂_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv (permBasis3 B) j ψ₂ y‖ ≤ M_dψ)
    {y : R3} (hy : y ∈ boxSetND e3 L') :
    let ΔtA : R3 → EuclideanSpace ℝ (Fin 3) := fun z => tA₁ z - tA₂ z
    let μΔtA : R3 → ℂ := fun z => (⟪ΔtA z, B 0⟫ : ℂ) - Complex.I * (⟪ΔtA z, B 1⟫ : ℂ)
    let C_b : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
      (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
    let g1 : R3 → ℝ := fun z => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S z‖ ^ 2)
    let g2 : R3 → ℝ := fun z => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S z‖ ^ 2)
    ‖Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * Complex.exp (ψ₁ y + ψ₂ y) * (
      2 * (s : ℂ) * μΔtA y * (r1S y + r2S y + r1S y * r2S y) +
      -2 * Complex.I * ((β - s : ℝ) : ℂ) * (⟪ΔtA y, B 1⟫ : ℂ) * (1 + r1S y) * (1 + r2S y) +
      (∑ j : Fin 3, (ΔtA y j : ℂ) * (-Complex.I * dirDeriv e3 j ψ₁ y +
        Complex.I * dirDeriv e3 j ψ₂ y)) * (1 + r1S y) * (1 + r2S y) +
      (∑ j : Fin 3, -Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r1S y) * (1 + r2S y) +
      (∑ j : Fin 3, Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r2S y) * (1 + r1S y) +
      ((‖tA₁ y‖ ^ 2 - ‖tA₂ y‖ ^ 2 + tq₁ y - tq₂ y : ℝ) : ℂ) *
        (1 + r1S y) * (1 + r2S y))‖ ≤
      (Real.exp M_ψ1 * Real.exp M_ψ2) * (
        4 * s * M_Amax * (‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) +
        C_b * (1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) +
        2 * M_Amax * (g1 y * (1 + ‖r2S y‖) + g2 y * (1 + ‖r1S y‖))) := by
  intro ΔtA μΔtA C_b g1 g2
  have hs_pos : 0 < s := by linarith only [hs_ge1]
  set b := permBasis3 B
  have hcl := boxSetND_subset_closedBox3 L' hy
  have hΔA_le : ‖ΔtA y‖ ≤ 2 * M_Amax :=
    (norm_sub_le _ _).trans (by linarith only [htA₁_b y hcl, htA₂_b y hcl])
  have hμΔ_le : ‖μΔtA y‖ ≤ 2 * M_Amax := by
    have hsq : ‖μΔtA y‖ ^ 2 = ⟪ΔtA y, B 0⟫ ^ 2 + ⟪ΔtA y, B 1⟫ ^ 2 := by
      dsimp only [μΔtA]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hpy : ⟪ΔtA y, B 0⟫ ^ 2 + ⟪ΔtA y, B 1⟫ ^ 2 ≤ ‖ΔtA y‖ ^ 2 := by
      have h := B.repr.norm_map (ΔtA y)
      rw [← h, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : ‖B.repr (ΔtA y) 0‖ ^ 2 = ⟪ΔtA y, B 0⟫ ^ 2 := by
        simp [B.repr_apply_apply, real_inner_comm]
      have h1 : ‖B.repr (ΔtA y) 1‖ ^ 2 = ⟪ΔtA y, B 1⟫ ^ 2 := by
        simp [B.repr_apply_apply, real_inner_comm]
      rw [h0, h1]; linarith only [sq_nonneg ‖B.repr (ΔtA y) 2‖]
    nlinarith only [hsq, hpy, norm_nonneg (μΔtA y), norm_nonneg (ΔtA y), hΔA_le]
  have h12 : ‖1 + r1S y‖ * ‖1 + r2S y‖ ≤ 1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖ := by
    have h1 := norm_add_le (1 : ℂ) (r1S y); have h2 := norm_add_le (1 : ℂ) (r2S y)
    rw [norm_one] at h1 h2
    nlinarith only [h1, h2, norm_nonneg (1 + r1S y), norm_nonneg (1 + r2S y)]
  have hexp_le : ‖Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * Complex.exp (ψ₁ y + ψ₂ y)‖ ≤
      Real.exp M_ψ1 * Real.exp M_ψ2 := by
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.exp_add, norm_mul, Complex.norm_exp, Complex.norm_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ₁_b y hcl)))
      (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ₂_b y hcl)))
      (Real.exp_pos _).le (Real.exp_pos _).le
  have hcs_vec : ∀ (w : Fin 3 → ℂ), ‖∑ j : Fin 3, (ΔtA y j : ℂ) * w j‖ ≤
      2 * M_Amax * Real.sqrt (∑ j : Fin 3, ‖w j‖ ^ 2) := fun w => by
    have htri : ‖∑ j : Fin 3, (ΔtA y j : ℂ) * w j‖ ≤ ∑ j : Fin 3, |ΔtA y j| * ‖w j‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin 3 => |ΔtA y j|)
      (fun j : Fin 3 => ‖w j‖)
    have hA2 : Real.sqrt (∑ j : Fin 3, |ΔtA y j| ^ 2) = ‖ΔtA y‖ := by
      have h := EuclideanSpace.norm_sq_eq (ΔtA y)
      rw [show ∑ j : Fin 3, |ΔtA y j| ^ 2 = ‖ΔtA y‖ ^ 2 by simpa [Real.norm_eq_abs] using h.symm]
      exact Real.sqrt_sq (norm_nonneg _)
    rw [hA2] at hcs
    exact htri.trans (hcs.trans (mul_le_mul_of_nonneg_right hΔA_le (Real.sqrt_nonneg _)))
  have hdψ_cs : Real.sqrt (∑ j : Fin 3, ‖-Complex.I * dirDeriv e3 j ψ₁ y +
      Complex.I * dirDeriv e3 j ψ₂ y‖ ^ 2) ≤ 2 * Real.sqrt 3 * M_dψ := by
    have hinv1 := sum_norm_sq_dirDeriv_eq_of_orthonormalBasis e3 b
      (hψ₁_cd.differentiable (by norm_num) y)
    have hinv2 := sum_norm_sq_dirDeriv_eq_of_orthonormalBasis e3 b
      (hψ₂_cd.differentiable (by norm_num) y)
    have hle : ∑ j : Fin 3,
        ‖-Complex.I * dirDeriv e3 j ψ₁ y + Complex.I * dirDeriv e3 j ψ₂ y‖ ^ 2 ≤
        2 * ∑ j : Fin 3, ‖dirDeriv e3 j ψ₁ y‖ ^ 2 +
        2 * ∑ j : Fin 3, ‖dirDeriv e3 j ψ₂ y‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have ht := norm_add_le (-Complex.I * dirDeriv e3 j ψ₁ y) (Complex.I * dirDeriv e3 j ψ₂ y)
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul] at ht
      nlinarith only [ht, sq_nonneg (‖dirDeriv e3 j ψ₁ y‖ - ‖dirDeriv e3 j ψ₂ y‖),
        norm_nonneg (-Complex.I * dirDeriv e3 j ψ₁ y + Complex.I * dirDeriv e3 j ψ₂ y)]
    have hb1' : ∑ j : Fin 3, ‖dirDeriv b j ψ₁ y‖ ^ 2 ≤ 3 * M_dψ ^ 2 := by
      calc _ ≤ ∑ _j : Fin 3, M_dψ ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hdψ₁_b j y hcl) 2
        _ = 3 * M_dψ ^ 2 := by simp [Finset.sum_const]
    have hb2' : ∑ j : Fin 3, ‖dirDeriv b j ψ₂ y‖ ^ 2 ≤ 3 * M_dψ ^ 2 := by
      calc _ ≤ ∑ _j : Fin 3, M_dψ ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hdψ₂_b j y hcl) 2
        _ = 3 * M_dψ ^ 2 := by simp [Finset.sum_const]
    rw [hinv1, hinv2] at hle
    have hsq : ∑ j : Fin 3,
        ‖-Complex.I * dirDeriv e3 j ψ₁ y + Complex.I * dirDeriv e3 j ψ₂ y‖ ^ 2 ≤
        (2 * Real.sqrt 3 * M_dψ) ^ 2 := by
      have h3 : (2 * Real.sqrt 3 * M_dψ) ^ 2 = 12 * M_dψ ^ 2 := by
        calc (2 * Real.sqrt 3 * M_dψ) ^ 2 = 4 * (Real.sqrt 3) ^ 2 * M_dψ ^ 2 := by ring
          _ = 4 * 3 * M_dψ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 12 * M_dψ ^ 2 := by ring
      linarith only [hle, hb1', hb2', h3]
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hMdψ))
  rw [norm_mul]
  refine mul_le_mul hexp_le ?_ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have ht1 : ‖2 * (s : ℂ) * μΔtA y * (r1S y + r2S y + r1S y * r2S y)‖ ≤
      4 * s * M_Amax * (‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs_pos]
    have hrr : ‖r1S y + r2S y + r1S y * r2S y‖ ≤ ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖ := by
      have h1 := norm_add_le (r1S y + r2S y) (r1S y * r2S y)
      have h2 := norm_add_le (r1S y) (r2S y); rw [norm_mul] at h1; linarith only [h1, h2]
    have h2s : 0 ≤ 2 * s := mul_nonneg zero_le_two hs_pos.le
    calc 2 * s * ‖μΔtA y‖ * ‖r1S y + r2S y + r1S y * r2S y‖
        ≤ (2 * s * (2 * M_Amax)) * (‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hμΔ_le h2s) hrr
            (norm_nonneg _) (mul_nonneg h2s (mul_nonneg zero_le_two hMA))
      _ = _ := by ring
  have ht2 : ‖-2 * Complex.I * ((β - s : ℝ) : ℂ) * (⟪ΔtA y, B 1⟫ : ℂ) *
      (1 + r1S y) * (1 + r2S y)‖ ≤
      ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) * (1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hβ_ge_s)]
    have hi : |⟪ΔtA y, B 1⟫| ≤ 2 * M_Amax := by
      have h := abs_real_inner_le_norm (ΔtA y) (B 1); rw [B.orthonormal.1 1, mul_one] at h
      exact h.trans hΔA_le
    have h2β : 2 * (β - s) ≤ ‖ξ‖ ^ 2 / 4 := by
      have h2 : ‖ξ‖ ^ 2 / (8 * s) ≤ ‖ξ‖ ^ 2 / 8 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : (0 : ℝ) < 8)
          (by linarith only [hs_ge1])
      linarith only [hβ_sub_s, h2]
    have hxi4 : 0 ≤ ‖ξ‖ ^ 2 / 4 := div_nonneg (sq_nonneg _) (by norm_num)
    rw [mul_assoc (2 * (β - s) * |⟪ΔtA y, B 1⟫|)]
    exact mul_le_mul (mul_le_mul h2β hi (abs_nonneg _) hxi4) h12
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hxi4 (mul_nonneg zero_le_two hMA))
  have ht3 : ‖(∑ j : Fin 3, (ΔtA y j : ℂ) * (-Complex.I * dirDeriv e3 j ψ₁ y +
        Complex.I * dirDeriv e3 j ψ₂ y)) * (1 + r1S y) * (1 + r2S y)‖ ≤
      2 * M_Amax * (‖ξ‖ + 4 * M_dψ) * (1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) := by
    rw [norm_mul, norm_mul, mul_assoc]
    have h1 : ‖∑ j : Fin 3, (ΔtA y j : ℂ) * (-Complex.I * dirDeriv e3 j ψ₁ y +
        Complex.I * dirDeriv e3 j ψ₂ y)‖ ≤ 2 * M_Amax * (2 * Real.sqrt 3 * M_dψ) :=
      (hcs_vec _).trans (mul_le_mul_of_nonneg_left hdψ_cs (mul_nonneg zero_le_two hMA))
    have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hle2 : 2 * M_Amax * (2 * Real.sqrt 3 * M_dψ) ≤ 2 * M_Amax * (‖ξ‖ + 4 * M_dψ) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hsqrt3_le2, hMdψ, norm_nonneg ξ])
        (mul_nonneg zero_le_two hMA)
    exact mul_le_mul (h1.trans hle2) h12 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two hMA)
        (add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hMdψ)))
  have ht4 : ‖(∑ j : Fin 3, -Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r1S y) * (1 + r2S y)‖ ≤
      2 * M_Amax * (g1 y * (1 + ‖r2S y‖)) := by
    rw [norm_mul]
    have hsum_rew : ∑ j : Fin 3, -Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r1S y =
        ∑ j : Fin 3, (ΔtA y j : ℂ) * (-Complex.I * dirDeriv e3 j r1S y) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_rew]
    have h1 := hcs_vec (fun j => -Complex.I * dirDeriv e3 j r1S y)
    have hnorm_g1 : Real.sqrt (∑ j : Fin 3, ‖-Complex.I * dirDeriv e3 j r1S y‖ ^ 2) = g1 y := by
      dsimp only [g1]; congr 1; refine Finset.sum_congr rfl fun j _ => by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [hnorm_g1] at h1
    have h2 : ‖1 + r2S y‖ ≤ 1 + ‖r2S y‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) (r2S y)
    have h2m : 0 ≤ 2 * M_Amax * g1 y :=
      mul_nonneg (mul_nonneg zero_le_two hMA) (Real.sqrt_nonneg _)
    exact (mul_le_mul h1 h2 (norm_nonneg _) h2m).trans_eq (by ring)
  have ht5 : ‖(∑ j : Fin 3, Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r2S y) * (1 + r1S y)‖ ≤
      2 * M_Amax * (g2 y * (1 + ‖r1S y‖)) := by
    rw [norm_mul]
    have hsum_rew : ∑ j : Fin 3, Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r2S y =
        ∑ j : Fin 3, (ΔtA y j : ℂ) * (Complex.I * dirDeriv e3 j r2S y) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_rew]
    have h1 := hcs_vec (fun j => Complex.I * dirDeriv e3 j r2S y)
    have hnorm_g2 : Real.sqrt (∑ j : Fin 3, ‖Complex.I * dirDeriv e3 j r2S y‖ ^ 2) = g2 y := by
      dsimp only [g2]; congr 1; refine Finset.sum_congr rfl fun j _ => by
        rw [norm_mul, Complex.norm_I, one_mul]
    rw [hnorm_g2] at h1
    have h2 : ‖1 + r1S y‖ ≤ 1 + ‖r1S y‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) (r1S y)
    have h2m : 0 ≤ 2 * M_Amax * g2 y :=
      mul_nonneg (mul_nonneg zero_le_two hMA) (Real.sqrt_nonneg _)
    exact (mul_le_mul h1 h2 (norm_nonneg _) h2m).trans_eq (by ring)
  have ht6 : ‖((‖tA₁ y‖ ^ 2 - ‖tA₂ y‖ ^ 2 + tq₁ y - tq₂ y : ℝ) : ℂ) *
      (1 + r1S y) * (1 + r2S y)‖ ≤
      (2 * M_Amax ^ 2 + 2 * M_q) * (1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) := by
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |‖tA₁ y‖ ^ 2 - ‖tA₂ y‖ ^ 2 + tq₁ y - tq₂ y| ≤ 2 * M_Amax ^ 2 + 2 * M_q := by
      have ha1 : ‖tA₁ y‖ ^ 2 ≤ M_Amax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (htA₁_b y hcl) 2
      have ha2 : ‖tA₂ y‖ ^ 2 ≤ M_Amax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (htA₂_b y hcl) 2
      have hq1 := abs_le.mp (htq₁_b y hcl); have hq2 := abs_le.mp (htq₂_b y hcl)
      rw [abs_le]; constructor <;> linarith only [ha1, ha2, hq1.1, hq1.2, hq2.1, hq2.2,
        sq_nonneg ‖tA₁ y‖, sq_nonneg ‖tA₂ y‖]
    have h2q : 0 ≤ 2 * M_Amax ^ 2 + 2 * M_q :=
      add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg zero_le_two hMq)
    exact mul_le_mul h1 h12 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h2q
  exact isakov_norm_sum6_le.trans (isakov_main_rem_combine_le ht1 ht2 ht3 ht4 ht5 ht6)

private lemma isakov_main_rem_integral_le {L' M_Amax M_q M_ψ1 M_ψ2 M_dψ R0 G0 s β : ℝ}
    (hL' : 0 < L') (hMA : 0 ≤ M_Amax) (hMq : 0 ≤ M_q) (hMdψ : 0 ≤ M_dψ)
    (hR0 : 0 ≤ R0) (hG0 : 0 ≤ G0) (hs_ge1 : 1 ≤ s) (hβ_ge_s : s ≤ β)
    {ξ : R3} (hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s))
    (B : OrthonormalBasis (Fin 3) ℝ R3)
    {tA₁ tA₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (htA₁_c : Continuous tA₁) (htA₂_c : Continuous tA₂)
    (htA₁_b : ∀ y ∈ closedBox3 L', ‖tA₁ y‖ ≤ M_Amax)
    (htA₂_b : ∀ y ∈ closedBox3 L', ‖tA₂ y‖ ≤ M_Amax)
    {tq₁ tq₂ : R3 → ℝ} (htq₁_c : Continuous tq₁) (htq₂_c : Continuous tq₂)
    (htq₁_b : ∀ y ∈ closedBox3 L', |tq₁ y| ≤ M_q)
    (htq₂_b : ∀ y ∈ closedBox3 L', |tq₂ y| ≤ M_q)
    {ψ₁ ψ₂ r1S r2S : R3 → ℂ}
    (hψ₁_cd : ContDiff ℝ 2 ψ₁) (hψ₂_cd : ContDiff ℝ 2 ψ₂)
    (hr1S_cd : ContDiff ℝ 2 r1S) (hr2S_cd : ContDiff ℝ 2 r2S)
    (hψ₁_b : ∀ y ∈ closedBox3 L', ‖ψ₁ y‖ ≤ M_ψ1)
    (hψ₂_b : ∀ y ∈ closedBox3 L', ‖ψ₂ y‖ ≤ M_ψ2)
    (hdψ₁_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv (permBasis3 B) j ψ₁ y‖ ≤ M_dψ)
    (hdψ₂_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv (permBasis3 B) j ψ₂ y‖ ≤ M_dψ)
    (hr1_L2 : ∫ y in boxSetND e3 L', ‖r1S y‖ ^ 2 ≤ (R0 / s) ^ 2)
    (hr2_L2 : ∫ y in boxSetND e3 L', ‖r2S y‖ ^ 2 ≤ (R0 / s) ^ 2)
    (hgr1_L2 : ∫ y in boxSetND e3 L',
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S y‖ ^ 2)) ^ 2 ≤ G0 ^ 2)
    (hgr2_L2 : ∫ y in boxSetND e3 L',
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S y‖ ^ 2)) ^ 2 ≤ G0 ^ 2) :
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
    let v1S : R3 → ℂ := fun y => cgoPlaneWave ζ₁ y * Complex.exp (ψ₁ y) * (1 + r1S y)
    let w2S : R3 → ℂ := fun y => conj (cgoPlaneWave ζ₂ y * Complex.exp (ψ₂ y) * (1 + r2S y))
    let ΔtA : R3 → EuclideanSpace ℝ (Fin 3) := fun y => tA₁ y - tA₂ y
    let μΔtA : R3 → ℂ := fun y => (⟪ΔtA y, B 0⟫ : ℂ) - Complex.I * (⟪ΔtA y, B 1⟫ : ℂ)
    let C_b : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
      (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
    ‖(∫ y in boxSetND e3 L', magAlessIntegrand tA₁ tA₂ tq₁ tq₂ v1S w2S y) -
      2 * (s : ℂ) * (∫ y in boxSetND e3 L',
        Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * μΔtA y * Complex.exp (ψ₁ y + ψ₂ y))‖ ≤
      (Real.exp M_ψ1 * Real.exp M_ψ2) * (
        4 * M_Amax * (L' ^ (3 / 2 : ℝ) * R0 + L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
        C_b * (L' ^ 3 + 2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
        2 * M_Amax * G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0)) := by
  intro ζ₁ ζ₂ v1S w2S ΔtA μΔtA C_b
  have hs_pos : 0 < s := by linarith
  set b := permBasis3 B
  set v2S : R3 → ℂ := fun y => cgoPlaneWave ζ₂ y * Complex.exp (ψ₂ y) * (1 + r2S y)
  have hv1S_cd : ContDiff ℝ 2 v1S :=
    (((contDiff_cgoPlaneWave ζ₁).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ₁_cd)).mul
      (contDiff_const.add hr1S_cd)
  have hv2S_cd : ContDiff ℝ 2 v2S :=
    (((contDiff_cgoPlaneWave ζ₂).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ₂_cd)).mul
      (contDiff_const.add hr2S_cd)
  have hw2S_cd : ContDiff ℝ 2 w2S := Complex.conjCLE.contDiff.comp hv2S_cd
  have hprod_pw : ∀ y : R3, cgoPlaneWave ζ₁ y * cgoPlaneWave ζ₂ y =
      Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) := fun y => by
    unfold cgoPlaneWave; rw [← Complex.exp_add]; congr 1
    have hsum_ev : evalR ζ₁ y + evalR ζ₂ y = (⟪-ξ, y⟫ : ℂ) := by
      unfold evalR; dsimp only [ζ₁, ζ₂]
      simp only [inner_add_left, inner_sub_left, inner_smul_left, neg_smul, inner_neg_left,
        conj_trivial, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg]
      push_cast; ring
    linear_combination Complex.I * hsum_ev
  have hdv_formula : ∀ (ζ : ComplexVec3) (ψ r : R3 → ℂ),
      ContDiff ℝ 2 ψ → ContDiff ℝ 2 r → ∀ j y,
      dirDeriv e3 j (fun z => cgoPlaneWave ζ z * Complex.exp (ψ z) * (1 + r z)) y =
        cgoPlaneWave ζ y * Complex.exp (ψ y) *
          ((Complex.I * evalR ζ (e3 j) + dirDeriv e3 j ψ y) * (1 + r y) + dirDeriv e3 j r y) := by
    intro ζ ψ r hψ hr j y
    unfold dirDeriv
    have h1 := ((contDiff_cgoPlaneWave ζ).differentiable (by simp) y).hasFDerivAt
    have h2 := ((Complex.hasDerivAt_exp (ψ y)).hasFDerivAt.restrictScalars ℝ).comp y
      ((hψ.differentiable (by norm_num) y).hasFDerivAt)
    have h3 := (hasFDerivAt_const (1 : ℂ) y).add ((hr.differentiable (by norm_num) y).hasFDerivAt)
    change fderiv ℝ (cgoPlaneWave ζ * (Complex.exp ∘ ψ) * ((fun _ => (1 : ℂ)) + r)) y (e3 j) = _
    rw [((h1.mul h2).mul h3).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      Pi.mul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul, zero_add]
    have hd_pw := dirDeriv_cgoPlaneWave ζ e3 j y
    unfold dirDeriv at hd_pw; rw [hd_pw]; ring
  set remFun : R3 → ℂ := fun y =>
    Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * Complex.exp (ψ₁ y + ψ₂ y) * (
      2 * (s : ℂ) * μΔtA y * (r1S y + r2S y + r1S y * r2S y) +
      (-2 * Complex.I * ((β - s : ℝ) : ℂ) * (⟪ΔtA y, B 1⟫ : ℂ)) * (1 + r1S y) * (1 + r2S y) +
      (∑ j : Fin 3, ((ΔtA y j : ℂ) *
        (-Complex.I * dirDeriv e3 j ψ₁ y + Complex.I * dirDeriv e3 j ψ₂ y))) *
        (1 + r1S y) * (1 + r2S y) +
      (∑ j : Fin 3, (-Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r1S y)) * (1 + r2S y) +
      (∑ j : Fin 3, (Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r2S y)) * (1 + r1S y) +
      ((‖tA₁ y‖ ^ 2 - ‖tA₂ y‖ ^ 2 + tq₁ y - tq₂ y : ℝ) : ℂ) * (1 + r1S y) * (1 + r2S y))
  have hpt_decomp : ∀ y : R3,
      magAlessIntegrand tA₁ tA₂ tq₁ tq₂ v1S w2S y =
        2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * μΔtA y *
          Complex.exp (ψ₁ y + ψ₂ y)) + remFun y := by
    intro y
    unfold magAlessIntegrand
    have hcw2 : conj (w2S y) = v2S y := Complex.conj_conj _
    have hcdw2 : ∀ j : Fin 3, conj (dirDeriv e3 j w2S y) = dirDeriv e3 j v2S y := fun j => by
      unfold dirDeriv w2S
      have hfd := Complex.conjCLE.hasFDerivAt.comp y
        ((hv2S_cd.differentiable (by norm_num) y).hasFDerivAt)
      change conj (fderiv ℝ (Complex.conjCLE ∘ v2S) y (e3 j)) = _
      rw [hfd.fderiv]; exact Complex.conj_conj _
    simp_rw [hcw2, hcdw2]
    have hlead : ∑ j : Fin 3, (ΔtA y j : ℂ) * (evalR ζ₁ (e3 j) - evalR ζ₂ (e3 j)) =
        2 * (s : ℂ) * μΔtA y - 2 * Complex.I * ((β - s : ℝ) : ℂ) * (⟪ΔtA y, B 1⟫ : ℂ) := by
      have hdiff : ∀ j : Fin 3, evalR ζ₁ (e3 j) - evalR ζ₂ (e3 j) =
          (2 * s * B 0 j : ℂ) - Complex.I * (2 * β * B 1 j : ℂ) := fun j => by
        unfold evalR; dsimp only [ζ₁, ζ₂]
        simp only [inner_add_left, inner_sub_left, inner_smul_left, neg_smul, inner_neg_left,
          conj_trivial, e3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
        push_cast; ring
      simp_rw [hdiff]
      have hdot : ∀ v : R3, ∑ j : Fin 3, (ΔtA y j : ℂ) * (v j : ℂ) = (⟪ΔtA y, v⟫ : ℂ) := fun v => by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, star_trivial]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hsum : ∑ j : Fin 3, (ΔtA y j : ℂ) *
          ((2 * s * B 0 j : ℂ) - Complex.I * (2 * β * B 1 j : ℂ)) =
          2 * (s : ℂ) * (∑ j : Fin 3, (ΔtA y j : ℂ) * (B 0 j : ℂ)) -
          2 * Complex.I * (β : ℂ) * (∑ j : Fin 3, (ΔtA y j : ℂ) * (B 1 j : ℂ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, hdot (B 0), hdot (B 1)]; dsimp only [μΔtA]; push_cast; ring
    have hd1 := fun j => hdv_formula ζ₁ ψ₁ r1S hψ₁_cd hr1S_cd j y
    have hd2 := fun j => hdv_formula ζ₂ ψ₂ r2S hψ₂_cd hr2S_cd j y
    have hv12 : v1S y * v2S y =
        Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * Complex.exp (ψ₁ y + ψ₂ y) *
          ((1 + r1S y) * (1 + r2S y)) := by
      dsimp only [v1S, v2S]; rw [Complex.exp_add]
      linear_combination (Complex.exp (ψ₁ y) * Complex.exp (ψ₂ y) *
        ((1 + r1S y) * (1 + r2S y))) * hprod_pw y
    have hsum_j : ∑ j : Fin 3,
          (-Complex.I * ((tA₁ y j - tA₂ y j : ℝ) : ℂ) * dirDeriv e3 j v1S y * v2S y +
            Complex.I * ((tA₁ y j - tA₂ y j : ℝ) : ℂ) * v1S y * dirDeriv e3 j v2S y) =
        Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * Complex.exp (ψ₁ y + ψ₂ y) *
          ((∑ j : Fin 3, (ΔtA y j : ℂ) * (evalR ζ₁ (e3 j) - evalR ζ₂ (e3 j))) *
              ((1 + r1S y) * (1 + r2S y)) +
            (∑ j : Fin 3, (ΔtA y j : ℂ) *
              (-Complex.I * dirDeriv e3 j ψ₁ y + Complex.I * dirDeriv e3 j ψ₂ y)) *
              ((1 + r1S y) * (1 + r2S y)) +
            (∑ j : Fin 3, (-Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r1S y)) * (1 + r2S y) +
            (∑ j : Fin 3, (Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j r2S y)) * (1 + r1S y)) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change -Complex.I * (ΔtA y j : ℂ) * dirDeriv e3 j v1S y * v2S y +
          Complex.I * (ΔtA y j : ℂ) * v1S y * dirDeriv e3 j v2S y = _
      rw [hd1 j, hd2 j]; dsimp only [v1S, v2S]; rw [Complex.exp_add]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination
        ((ΔtA y j : ℂ) * Complex.exp (ψ₁ y) * Complex.exp (ψ₂ y) *
          ((-Complex.I * ((Complex.I * evalR ζ₁ (e3 j) + dirDeriv e3 j ψ₁ y) * (1 + r1S y) +
              dirDeriv e3 j r1S y) * (1 + r2S y)) +
            (Complex.I * (1 + r1S y) * ((Complex.I * evalR ζ₂ (e3 j) + dirDeriv e3 j ψ₂ y) *
              (1 + r2S y) + dirDeriv e3 j r2S y)))) * hprod_pw y +
        ((ΔtA y j : ℂ) * Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * Complex.exp (ψ₁ y) *
          Complex.exp (ψ₂ y) * (1 + r1S y) * (1 + r2S y) *
            (evalR ζ₂ (e3 j) - evalR ζ₁ (e3 j))) * hI2
    rw [hsum_j, hlead,
      mul_assoc (((‖tA₁ y‖ ^ 2 - ‖tA₂ y‖ ^ 2 + tq₁ y - tq₂ y : ℝ) : ℂ)), hv12]
    dsimp only [remFun]; ring
  -- Integral identity: `∫ magAless - 2 s I_sun = ∫ remFun`!
  have hΔAc : Continuous ΔtA := htA₁_c.sub htA₂_c
  have hμΔc : Continuous μΔtA :=
    (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)))
  have hsun_i : IntegrableOn (fun y => 2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) *
      μΔtA y * Complex.exp (ψ₁ y + ψ₂ y))) (boxSetND e3 L') volume :=
    integrableOn_boxSetND_of_continuousC e3 L' (continuous_const.mul
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul hμΔc).mul
        (Complex.continuous_exp.comp (hψ₁_cd.continuous.add hψ₂_cd.continuous))))
  have hmain_c : Continuous (magAlessIntegrand tA₁ tA₂ tq₁ tq₂ v1S w2S) := by
    unfold magAlessIntegrand
    have hd1 : ∀ j : Fin 3, Continuous (dirDeriv e3 j v1S) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
        (hv1S_cd.continuous_fderiv (by norm_num))
    have hd2 : ∀ j : Fin 3, Continuous (dirDeriv e3 j w2S) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
        (hw2S_cd.continuous_fderiv (by norm_num))
    have hΔAj : ∀ j : Fin 3, Continuous (fun y => ((tA₁ y j - tA₂ y j : ℝ) : ℂ)) := fun j =>
      Complex.continuous_ofReal.comp (((EuclideanSpace.proj j).continuous.comp htA₁_c).sub
        ((EuclideanSpace.proj j).continuous.comp htA₂_c))
    exact (isakov_cont_finset_sum _ fun j _ =>
      ((((continuous_const.mul (hΔAj j)).mul (hd1 j)).mul
        (Complex.continuous_conj.comp hw2S_cd.continuous)).add
      (((continuous_const.mul (hΔAj j)).mul hv1S_cd.continuous).mul
        (Complex.continuous_conj.comp (hd2 j))))).add
      (((Complex.continuous_ofReal.comp
        ((((htA₁_c.norm.pow 2).sub (htA₂_c.norm.pow 2)).add htq₁_c).sub htq₂_c)).mul
          hv1S_cd.continuous).mul (Complex.continuous_conj.comp hw2S_cd.continuous))
  have hmain_i : IntegrableOn (magAlessIntegrand tA₁ tA₂ tq₁ tq₂ v1S w2S)
      (boxSetND e3 L') volume := integrableOn_boxSetND_of_continuousC e3 L' hmain_c
  have hrem_eq : remFun = fun y => magAlessIntegrand tA₁ tA₂ tq₁ tq₂ v1S w2S y -
      2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * μΔtA y *
        Complex.exp (ψ₁ y + ψ₂ y)) := funext fun y => eq_sub_of_add_eq' (hpt_decomp y).symm
  have hrem_i : IntegrableOn remFun (boxSetND e3 L') volume := by
    rw [hrem_eq]; exact hmain_i.sub hsun_i
  have hdiff_eq : (∫ y in boxSetND e3 L', magAlessIntegrand tA₁ tA₂ tq₁ tq₂ v1S w2S y) -
      2 * (s : ℂ) * (∫ y in boxSetND e3 L',
        Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * μΔtA y * Complex.exp (ψ₁ y + ψ₂ y)) =
      ∫ y in boxSetND e3 L', remFun y := by
    rw [setIntegral_congr_fun (measurableSet_boxSetND e3 L') fun y _ => hpt_decomp y,
      integral_add hsun_i hrem_i, integral_const_mul, add_sub_cancel_left]
  rw [hdiff_eq]
  -- Pointwise norm bound on `remFun` + Cauchy-Schwarz integration on `Q_{L'}`:
  set g1 : R3 → ℝ := fun y => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S y‖ ^ 2)
  set g2 : R3 → ℝ := fun y => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S y‖ ^ 2)
  have hpt_rem : ∀ y ∈ boxSetND e3 L', ‖remFun y‖ ≤
      (Real.exp M_ψ1 * Real.exp M_ψ2) * (
        4 * s * M_Amax * (‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) +
        C_b * (1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) +
        2 * M_Amax * (g1 y * (1 + ‖r2S y‖) + g2 y * (1 + ‖r1S y‖))) := fun y hy =>
    isakov_main_rem_ptwise_le hMA hMq hMdψ hs_ge1 hβ_ge_s hβ_sub_s B htA₁_b htA₂_b
      htq₁_b htq₂_b hψ₁_cd hψ₂_cd hψ₁_b hψ₂_b hdψ₁_b hdψ₂_b hy
  -- Integrate `hpt_rem` over `boxSetND e3 L'`:
  have hvol : ∫ _y in boxSetND e3 L', (1 : ℝ) = L' ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL',
      ENNReal.toReal_ofReal (by positivity)]
  have hg1_c : Continuous g1 := Real.continuous_sqrt.comp (isakov_cont_finset_sum _ fun j _ =>
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hr1S_cd.continuous_fderiv (by norm_num))).norm.pow 2)
  have hg2_c : Continuous g2 := Real.continuous_sqrt.comp (isakov_cont_finset_sum _ fun j _ =>
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hr2S_cd.continuous_fderiv (by norm_num))).norm.pow 2)
  have hr1_L1 := mfr_box3_L1_le_L2 hL' hr1S_cd.continuous.norm (fun _ => norm_nonneg _)
    (div_nonneg hR0 hs_pos.le) hr1_L2
  have hr2_L1 := mfr_box3_L1_le_L2 hL' hr2S_cd.continuous.norm (fun _ => norm_nonneg _)
    (div_nonneg hR0 hs_pos.le) hr2_L2
  have hr12_L1 := mfr_box3_prod_L1_le_L2 hr1S_cd.continuous.norm hr2S_cd.continuous.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (div_nonneg hR0 hs_pos.le)
    (div_nonneg hR0 hs_pos.le) hr1_L2 hr2_L2
  have hg1_L1 := mfr_box3_L1_le_L2 hL' hg1_c (fun _ => Real.sqrt_nonneg _) hG0 hgr1_L2
  have hg2_L1 := mfr_box3_L1_le_L2 hL' hg2_c (fun _ => Real.sqrt_nonneg _) hG0 hgr2_L2
  have hg1r2_L1 := mfr_box3_prod_L1_le_L2 hg1_c hr2S_cd.continuous.norm
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _) hG0 (div_nonneg hR0 hs_pos.le)
    hgr1_L2 hr2_L2
  have hg2r1_L1 := mfr_box3_prod_L1_le_L2 hg2_c hr1S_cd.continuous.norm
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _) hG0 (div_nonneg hR0 hs_pos.le)
    hgr2_L2 hr1_L2
  have h1_i : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND e3 L') volume :=
    integrableOn_boxSetND_of_continuousR e3 L' continuous_const
  have hr1_i : IntegrableOn (fun y => ‖r1S y‖) (boxSetND e3 L') volume :=
    integrableOn_boxSetND_of_continuousR e3 L' hr1S_cd.continuous.norm
  have hr2_i : IntegrableOn (fun y => ‖r2S y‖) (boxSetND e3 L') volume :=
    integrableOn_boxSetND_of_continuousR e3 L' hr2S_cd.continuous.norm
  have hr12_i : IntegrableOn (fun y => ‖r1S y‖ * ‖r2S y‖) (boxSetND e3 L') volume :=
    integrableOn_boxSetND_of_continuousR e3 L' (hr1S_cd.continuous.norm.mul hr2S_cd.continuous.norm)
  have hg1_i : IntegrableOn g1 (boxSetND e3 L') volume :=
    integrableOn_boxSetND_of_continuousR e3 L' hg1_c
  have hg2_i : IntegrableOn g2 (boxSetND e3 L') volume :=
    integrableOn_boxSetND_of_continuousR e3 L' hg2_c
  have hg1r2_i : IntegrableOn (fun y => g1 y * ‖r2S y‖) (boxSetND e3 L') volume :=
    integrableOn_boxSetND_of_continuousR e3 L' (hg1_c.mul hr2S_cd.continuous.norm)
  have hg2r1_i : IntegrableOn (fun y => g2 y * ‖r1S y‖) (boxSetND e3 L') volume :=
    integrableOn_boxSetND_of_continuousR e3 L' (hg2_c.mul hr1S_cd.continuous.norm)
  have hrew1 : ∀ y : R3, g1 y * (1 + ‖r2S y‖) = g1 y + g1 y * ‖r2S y‖ := fun _ => by ring
  have hrew2 : ∀ y : R3, g2 y * (1 + ‖r1S y‖) = g2 y + g2 y * ‖r1S y‖ := fun _ => by ring
  have hr12_s : IntegrableOn (fun y => ‖r1S y‖ + ‖r2S y‖) (boxSetND e3 L') volume :=
    hr1_i.add hr2_i
  have hr12_all : IntegrableOn (fun y => ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖)
      (boxSetND e3 L') volume := hr12_s.add hr12_i
  have h1r1 : IntegrableOn (fun y => 1 + ‖r1S y‖) (boxSetND e3 L') volume := h1_i.add hr1_i
  have h1r12 : IntegrableOn (fun y => 1 + ‖r1S y‖ + ‖r2S y‖) (boxSetND e3 L') volume :=
    h1r1.add hr2_i
  have h1r12_all : IntegrableOn (fun y => 1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖)
      (boxSetND e3 L') volume := h1r12.add hr12_i
  have hg1_tot : IntegrableOn (fun y => g1 y + g1 y * ‖r2S y‖) (boxSetND e3 L') volume :=
    hg1_i.add hg1r2_i
  have hg2_tot : IntegrableOn (fun y => g2 y + g2 y * ‖r1S y‖) (boxSetND e3 L') volume :=
    hg2_i.add hg2r1_i
  have hg_all : IntegrableOn
      (fun y => g1 y + g1 y * ‖r2S y‖ + (g2 y + g2 y * ‖r1S y‖))
      (boxSetND e3 L') volume := hg1_tot.add hg2_tot
  have hCa_i : IntegrableOn
      (fun y => 4 * s * M_Amax * (‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖))
      (boxSetND e3 L') volume := hr12_all.const_mul (4 * s * M_Amax)
  have hCb_i : IntegrableOn
      (fun y => C_b * (1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖))
      (boxSetND e3 L') volume := h1r12_all.const_mul C_b
  have hCab_i : IntegrableOn
      (fun y => 4 * s * M_Amax * (‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) +
        C_b * (1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖))
      (boxSetND e3 L') volume := hCa_i.add hCb_i
  have hCg_i : IntegrableOn
      (fun y => 2 * M_Amax * (g1 y + g1 y * ‖r2S y‖ + (g2 y + g2 y * ‖r1S y‖)))
      (boxSetND e3 L') volume := hg_all.const_mul (2 * M_Amax)
  have hrhs_i : IntegrableOn (fun y => (Real.exp M_ψ1 * Real.exp M_ψ2) * (
      4 * s * M_Amax * (‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) +
      C_b * (1 + ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖) +
      2 * M_Amax * (g1 y * (1 + ‖r2S y‖) + g2 y * (1 + ‖r1S y‖)))) (boxSetND e3 L') volume := by
    simp_rw [hrew1, hrew2]
    exact (hCab_i.add hCg_i).const_mul _
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on hrem_i.norm hrhs_i (measurableSet_boxSetND e3 L') hpt_rem).trans ?_)
  simp_rw [hrew1, hrew2]
  rw [integral_const_mul, integral_add hCab_i hCg_i, integral_add hCa_i hCb_i,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add hr12_s hr12_i, integral_add hr1_i hr2_i,
    integral_add h1r12 hr12_i, integral_add h1r1 hr2_i, integral_add h1_i hr1_i,
    integral_add hg1_tot hg2_tot, integral_add hg1_i hg1r2_i, integral_add hg2_i hg2r1_i, hvol]
  have hR0s : R0 / s ≤ R0 := div_le_self hR0 hs_ge1
  have hR0s2 : (R0 / s) * (R0 / s) ≤ R0 ^ 2 := by
    have h1 : (R0 / s) * (R0 / s) = (R0 ^ 2 / s) / s := by ring
    rw [h1]; exact (div_le_self (by positivity) hs_ge1).trans (div_le_self (sq_nonneg R0) hs_ge1)
  have hs_R0 : s * (L' ^ (3 / 2 : ℝ) * (R0 / s)) = L' ^ (3 / 2 : ℝ) * R0 := by
    field_simp [hs_pos.ne']
  have hs_R02 : s * ((R0 / s) * (R0 / s)) ≤ R0 ^ 2 := by
    have h1 : s * ((R0 / s) * (R0 / s)) = R0 ^ 2 / s := by field_simp [hs_pos.ne']
    rw [h1]; exact div_le_self (sq_nonneg R0) hs_ge1
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
  · have hi := add_le_add (add_le_add hr1_L1 hr2_L1) hr12_L1
    have hm := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4 * s * M_Amax)
    refine hm.trans ?_
    have heq : 4 * s * M_Amax * (L' ^ (3 / 2 : ℝ) * (R0 / s) + L' ^ (3 / 2 : ℝ) * (R0 / s) +
        R0 / s * (R0 / s)) =
        4 * M_Amax * (s * (L' ^ (3 / 2 : ℝ) * (R0 / s)) + s * (L' ^ (3 / 2 : ℝ) * (R0 / s)) +
          s * (R0 / s * (R0 / s))) := by ring
    rw [heq, hs_R0]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hs_R02) (by positivity)
  · refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [C_b]; positivity)
    have h1' : L' ^ (3 / 2 : ℝ) * (R0 / s) ≤ L' ^ (3 / 2 : ℝ) * R0 :=
      mul_le_mul_of_nonneg_left hR0s (Real.rpow_pos_of_pos hL' _).le
    linarith [hr1_L1, hr2_L1, hr12_L1]
  · have h1' : G0 * (R0 / s) ≤ G0 * R0 := mul_le_mul_of_nonneg_left hR0s hG0
    have hi : ((∫ y in boxSetND e3 L', g1 y) + (∫ y in boxSetND e3 L', g1 y * ‖r2S y‖)) +
        ((∫ y in boxSetND e3 L', g2 y) + (∫ y in boxSetND e3 L', g2 y * ‖r1S y‖)) ≤
        G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0) := by
      linarith [hg1_L1, hg2_L1, hg1r2_L1, hg2r1_L1]
    calc _ ≤ 2 * M_Amax * (G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0)) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by ring

/-- Helper: cross-term integral remainder bounds `≤ C_cross` for BOTH `cross12` and `cross21` on
`boxSetND e3 L`, using `isakov_cross_integrands_decomp` + L² transfer from `Q_{2L}`. -/
private lemma isakov_cross_rem_integral_le {L M_Amax M_q M_ψ1 M_ψ2 M_dψ R0 G0 s β : ℝ}
    (hL : 0 < L) (hMA : 0 ≤ M_Amax) (hMq : 0 ≤ M_q) (hMdψ : 0 ≤ M_dψ)
    (hR0 : 0 ≤ R0) (hG0 : 0 ≤ G0) (hs_ge1 : 1 ≤ s) (hβ_ge_s : s ≤ β)
    {ξ : R3} (hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s))
    (B : OrthonormalBasis (Fin 3) ℝ R3) (hB1_0 : B 1 0 = 0)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_Amax)
    (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_Amax)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q)
    (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    {ψ₁ ψ₂ r1S r2S : R3 → ℂ}
    (hψ₁_cd : ContDiff ℝ 2 ψ₁) (hψ₂_cd : ContDiff ℝ 2 ψ₂)
    (hr1S_cd : ContDiff ℝ 2 r1S) (hr2S_cd : ContDiff ℝ 2 r2S)
    (hψ₁_b : ∀ y ∈ closedBox3 (2 * L), ‖ψ₁ y‖ ≤ M_ψ1)
    (hψ₂_b : ∀ y ∈ closedBox3 (2 * L), ‖ψ₂ y‖ ≤ M_ψ2)
    (hdψ₁_e3 : ∀ j : Fin 3, ∀ y ∈ closedBox3 (2 * L), ‖dirDeriv e3 j ψ₁ y‖ ≤ 3 * M_dψ)
    (hdψ₂_e3 : ∀ j : Fin 3, ∀ y ∈ closedBox3 (2 * L), ‖dirDeriv e3 j ψ₂ y‖ ≤ 3 * M_dψ)
    (hr1_L2 : ∫ y in boxSetND e3 (2 * L), ‖r1S y‖ ^ 2 ≤ (R0 / s) ^ 2)
    (hr2_L2 : ∫ y in boxSetND e3 (2 * L), ‖r2S y‖ ^ 2 ≤ (R0 / s) ^ 2)
    (hgr1_L2 : ∫ y in boxSetND e3 (2 * L),
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S y‖ ^ 2)) ^ 2 ≤ G0 ^ 2)
    (hgr2_L2 : ∫ y in boxSetND e3 (2 * L),
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S y‖ ^ 2)) ^ 2 ≤ G0 ^ 2) :
    let L' := 2 * L
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
    let v1S : R3 → ℂ := fun y => cgoPlaneWave ζ₁ y * Complex.exp (ψ₁ y) * (1 + r1S y)
    let w2S : R3 → ℂ := fun y => conj (cgoPlaneWave ζ₂ y * Complex.exp (ψ₂ y) * (1 + r2S y))
    let F₁₂ : R3 → ℂ := fun x =>
      (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
        ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
        ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))) *
      Complex.exp (ψ₁ (x - reflect0Shift L) + ψ₂ (reflect0Lin (x - reflect0Shift L)))
    let F₂₁ : R3 → ℂ := fun x =>
      (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
        ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
        ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))) *
      Complex.exp (ψ₁ (reflect0Lin (x - reflect0Shift L)) + ψ₂ (x - reflect0Shift L))
    let C_bc : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
      (2 * M_Amax * (‖ξ‖ + 4 * (3 * M_dψ)) + 2 * M_Amax ^ 2 + 2 * M_q)
    let C_cross : ℝ := (Real.exp M_ψ1 * Real.exp M_ψ2) * (
      6 * M_Amax * (L' ^ (3 / 2 : ℝ) * R0 + L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      C_bc * (L' ^ 3 + 2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      2 * M_Amax * G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0))
    ‖(∫ x in boxSetND e3 L, magAlessCross12 L A₁ A₂ q₁ q₂ v1S w2S x) -
      (s : ℂ) * (∫ x in boxSetND e3 L, F₁₂ x * Complex.exp (Complex.I *
        ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
          (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)))‖ ≤ C_cross ∧
    ‖(∫ x in boxSetND e3 L, magAlessCross21 L A₁ A₂ q₁ q₂ v1S w2S x) -
      (s : ℂ) * (∫ x in boxSetND e3 L, F₂₁ x * Complex.exp (Complex.I *
        ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
          -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)))‖ ≤ C_cross := by
  intro L' ζ₁ ζ₂ v1S w2S F₁₂ F₂₁ C_bc C_cross
  have hs_pos : 0 < s := by linarith
  have hL_le : L ≤ L' := by dsimp only [L']; linarith
  have hL3_le : L ^ 3 ≤ L' ^ 3 := pow_le_pow_left₀ hL.le hL_le 3
  have hL32_le : L ^ (3 / 2 : ℝ) ≤ L' ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hL.le hL_le (by norm_num)
  have hvol : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL,
      ENNReal.toReal_ofReal (by positivity)]
  set g1 : R3 → ℝ := fun y => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S y‖ ^ 2)
  set g2 : R3 → ℝ := fun y => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S y‖ ^ 2)
  have hg1_c : Continuous g1 := Real.continuous_sqrt.comp (isakov_cont_finset_sum _ fun j _ =>
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hr1S_cd.continuous_fderiv (by norm_num))).norm.pow 2)
  have hg2_c : Continuous g2 := Real.continuous_sqrt.comp (isakov_cont_finset_sum _ fun j _ =>
    ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hr2S_cd.continuous_fderiv (by norm_num))).norm.pow 2)
  obtain ⟨hr1L_L2, hr1R_L2⟩ := isakov_L2_shift_and_reflect_le hL hr1S_cd.continuous.norm hr1_L2
  obtain ⟨hr2L_L2, hr2R_L2⟩ := isakov_L2_shift_and_reflect_le hL hr2S_cd.continuous.norm hr2_L2
  obtain ⟨hg1L_L2, hg1R_L2⟩ := isakov_L2_shift_and_reflect_le hL hg1_c hgr1_L2
  obtain ⟨hg2L_L2, hg2R_L2⟩ := isakov_L2_shift_and_reflect_le hL hg2_c hgr2_L2
  have hpt := isakov_cross_integrands_decomp hL hMA hMq (by positivity : 0 ≤ 3 * M_dψ)
    hA₁_b hA₂_b hq₁_b hq₂_b hB1_0 hs_ge1 hβ_ge_s hβ_sub_s
    (hψ₁_cd.of_le (by norm_num)) (hψ₂_cd.of_le (by norm_num))
    (hr1S_cd.of_le (by norm_num)) (hr2S_cd.of_le (by norm_num))
    hψ₁_b hψ₂_b hdψ₁_e3 hdψ₂_e3
  -- Helper integrating the common RHS over `boxSetND e3 L` for ANY `a1, a2, d1, d2 : R3 → ℝ`:
  have hint_common : ∀ (a1 a2 d1 d2 : R3 → ℝ),
      Continuous a1 → Continuous a2 → Continuous d1 → Continuous d2 →
      (∀ x, 0 ≤ a1 x) → (∀ x, 0 ≤ a2 x) → (∀ x, 0 ≤ d1 x) → (∀ x, 0 ≤ d2 x) →
      (∫ x in boxSetND e3 L, a1 x ^ 2 ≤ (R0 / s) ^ 2) →
      (∫ x in boxSetND e3 L, a2 x ^ 2 ≤ (R0 / s) ^ 2) →
      (∫ x in boxSetND e3 L, d1 x ^ 2 ≤ G0 ^ 2) →
      (∫ x in boxSetND e3 L, d2 x ^ 2 ≤ G0 ^ 2) →
      ∀ (D : R3 → ℂ), Continuous D →
        (∀ x ∈ boxSetND e3 L, ‖D x‖ ≤ (Real.exp M_ψ1 * Real.exp M_ψ2) * (
          6 * M_Amax * s * (a1 x + a2 x + a1 x * a2 x) +
          C_bc * (1 + a1 x + a2 x + a1 x * a2 x) +
          2 * M_Amax * (d1 x * (1 + a2 x) + (1 + a1 x) * d2 x))) →
        ‖∫ x in boxSetND e3 L, D x‖ ≤ C_cross := by
    intro a1 a2 d1 d2 ha1 ha2 hd1 hd2 hnn1 hnn2 hnnd1 hnnd2 hL1 hL2 hLd1 hLd2 D hD hDb
    have ha1_L1 := mfr_box3_L1_le_L2 hL ha1 hnn1 (div_nonneg hR0 hs_pos.le) hL1
    have ha2_L1 := mfr_box3_L1_le_L2 hL ha2 hnn2 (div_nonneg hR0 hs_pos.le) hL2
    have ha12_L1 := mfr_box3_prod_L1_le_L2 ha1 ha2 hnn1 hnn2
      (div_nonneg hR0 hs_pos.le) (div_nonneg hR0 hs_pos.le) hL1 hL2
    have hd1_L1 := mfr_box3_L1_le_L2 hL hd1 hnnd1 hG0 hLd1
    have hd2_L1 := mfr_box3_L1_le_L2 hL hd2 hnnd2 hG0 hLd2
    have hd1a2_L1 := mfr_box3_prod_L1_le_L2 hd1 ha2 hnnd1 hnn2 hG0 (div_nonneg hR0 hs_pos.le)
      hLd1 hL2
    have hd2a1_L1 := mfr_box3_prod_L1_le_L2 hd2 ha1 hnnd2 hnn1 hG0 (div_nonneg hR0 hs_pos.le)
      hLd2 hL1
    have h1_i : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L continuous_const
    have ha1_i : IntegrableOn a1 (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L ha1
    have ha2_i : IntegrableOn a2 (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L ha2
    have ha12_i : IntegrableOn (fun x => a1 x * a2 x) (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L (ha1.mul ha2)
    have hd1_i : IntegrableOn d1 (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L hd1
    have hd2_i : IntegrableOn d2 (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L hd2
    have hd1a2_i : IntegrableOn (fun x => d1 x * a2 x) (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L (hd1.mul ha2)
    have hd2a1_i : IntegrableOn (fun x => d2 x * a1 x) (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuousR e3 L (hd2.mul ha1)
    have hrew1 : ∀ x : R3, d1 x * (1 + a2 x) = d1 x + d1 x * a2 x := fun _ => by ring
    have hrew2 : ∀ x : R3, (1 + a1 x) * d2 x = d2 x + d2 x * a1 x := fun _ => by ring
    have ha12_s : IntegrableOn (fun x => a1 x + a2 x) (boxSetND e3 L) volume := ha1_i.add ha2_i
    have ha12_all : IntegrableOn (fun x => a1 x + a2 x + a1 x * a2 x) (boxSetND e3 L) volume :=
      ha12_s.add ha12_i
    have h1a1 : IntegrableOn (fun x => 1 + a1 x) (boxSetND e3 L) volume := h1_i.add ha1_i
    have h1a12 : IntegrableOn (fun x => 1 + a1 x + a2 x) (boxSetND e3 L) volume := h1a1.add ha2_i
    have h1a12_all : IntegrableOn (fun x => 1 + a1 x + a2 x + a1 x * a2 x)
        (boxSetND e3 L) volume := h1a12.add ha12_i
    have hd1_tot : IntegrableOn (fun x => d1 x + d1 x * a2 x) (boxSetND e3 L) volume :=
      hd1_i.add hd1a2_i
    have hd2_tot : IntegrableOn (fun x => d2 x + d2 x * a1 x) (boxSetND e3 L) volume :=
      hd2_i.add hd2a1_i
    have hd_all : IntegrableOn (fun x => d1 x + d1 x * a2 x + (d2 x + d2 x * a1 x))
        (boxSetND e3 L) volume := hd1_tot.add hd2_tot
    have hCa_i : IntegrableOn (fun x => 6 * M_Amax * s * (a1 x + a2 x + a1 x * a2 x))
        (boxSetND e3 L) volume := ha12_all.const_mul (6 * M_Amax * s)
    have hCb_i : IntegrableOn (fun x => C_bc * (1 + a1 x + a2 x + a1 x * a2 x))
        (boxSetND e3 L) volume := h1a12_all.const_mul C_bc
    have hCab_i : IntegrableOn
        (fun x => 6 * M_Amax * s * (a1 x + a2 x + a1 x * a2 x) +
          C_bc * (1 + a1 x + a2 x + a1 x * a2 x))
        (boxSetND e3 L) volume := hCa_i.add hCb_i
    have hCd_i : IntegrableOn
        (fun x => 2 * M_Amax * (d1 x + d1 x * a2 x + (d2 x + d2 x * a1 x)))
        (boxSetND e3 L) volume := hd_all.const_mul (2 * M_Amax)
    have hrhs_i : IntegrableOn (fun x => (Real.exp M_ψ1 * Real.exp M_ψ2) * (
        6 * M_Amax * s * (a1 x + a2 x + a1 x * a2 x) +
        C_bc * (1 + a1 x + a2 x + a1 x * a2 x) +
        2 * M_Amax * (d1 x * (1 + a2 x) + (1 + a1 x) * d2 x))) (boxSetND e3 L) volume := by
      simp_rw [hrew1, hrew2]
      exact (hCab_i.add hCd_i).const_mul _
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 L hD.norm) hrhs_i
        (measurableSet_boxSetND e3 L) hDb).trans ?_)
    simp_rw [hrew1, hrew2]
    rw [integral_const_mul, integral_add hCab_i hCd_i, integral_add hCa_i hCb_i,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add ha12_s ha12_i, integral_add ha1_i ha2_i,
      integral_add h1a12 ha12_i, integral_add h1a1 ha2_i, integral_add h1_i ha1_i,
      integral_add hd1_tot hd2_tot, integral_add hd1_i hd1a2_i, integral_add hd2_i hd2a1_i, hvol]
    have hR0s : R0 / s ≤ R0 := div_le_self hR0 hs_ge1
    have hR0s2 : (R0 / s) * (R0 / s) ≤ R0 ^ 2 := by
      have h1 : (R0 / s) * (R0 / s) = (R0 ^ 2 / s) / s := by ring
      rw [h1]; exact (div_le_self (by positivity) hs_ge1).trans (div_le_self (sq_nonneg R0) hs_ge1)
    have hs_R0 : s * (L' ^ (3 / 2 : ℝ) * (R0 / s)) = L' ^ (3 / 2 : ℝ) * R0 := by
      field_simp [hs_pos.ne']
    have hs_R02 : s * ((R0 / s) * (R0 / s)) ≤ R0 ^ 2 := by
      have h1 : s * ((R0 / s) * (R0 / s)) = R0 ^ 2 / s := by field_simp [hs_pos.ne']
      rw [h1]; exact div_le_self (sq_nonneg R0) hs_ge1
    dsimp only [C_cross]
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
    · have ha1' : ∫ x in boxSetND e3 L, a1 x ≤ L' ^ (3 / 2 : ℝ) * (R0 / s) :=
        ha1_L1.trans (mul_le_mul_of_nonneg_right hL32_le (div_nonneg hR0 hs_pos.le))
      have ha2' : ∫ x in boxSetND e3 L, a2 x ≤ L' ^ (3 / 2 : ℝ) * (R0 / s) :=
        ha2_L1.trans (mul_le_mul_of_nonneg_right hL32_le (div_nonneg hR0 hs_pos.le))
      have hm := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha1' ha2') ha12_L1)
        (by positivity : 0 ≤ 6 * M_Amax * s)
      refine hm.trans ?_
      have heq : 6 * M_Amax * s * (L' ^ (3 / 2 : ℝ) * (R0 / s) + L' ^ (3 / 2 : ℝ) * (R0 / s) +
          R0 / s * (R0 / s)) =
          6 * M_Amax * (s * (L' ^ (3 / 2 : ℝ) * (R0 / s)) + s * (L' ^ (3 / 2 : ℝ) * (R0 / s)) +
            s * (R0 / s * (R0 / s))) := by ring
      rw [heq, hs_R0]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hs_R02) (by positivity)
    · refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [C_bc]; positivity)
      have ha1' : ∫ x in boxSetND e3 L, a1 x ≤ L' ^ (3 / 2 : ℝ) * R0 :=
        ha1_L1.trans ((mul_le_mul_of_nonneg_right hL32_le (div_nonneg hR0 hs_pos.le)).trans
          (mul_le_mul_of_nonneg_left hR0s (Real.rpow_pos_of_pos (by positivity : 0 < L') _).le))
      have ha2' : ∫ x in boxSetND e3 L, a2 x ≤ L' ^ (3 / 2 : ℝ) * R0 :=
        ha2_L1.trans ((mul_le_mul_of_nonneg_right hL32_le (div_nonneg hR0 hs_pos.le)).trans
          (mul_le_mul_of_nonneg_left hR0s (Real.rpow_pos_of_pos (by positivity : 0 < L') _).le))
      linarith [hL3_le, ha12_L1]
    · have hd1' : ∫ x in boxSetND e3 L, d1 x ≤ L' ^ (3 / 2 : ℝ) * G0 :=
        hd1_L1.trans (mul_le_mul_of_nonneg_right hL32_le hG0)
      have hd2' : ∫ x in boxSetND e3 L, d2 x ≤ L' ^ (3 / 2 : ℝ) * G0 :=
        hd2_L1.trans (mul_le_mul_of_nonneg_right hL32_le hG0)
      have h1' : G0 * (R0 / s) ≤ G0 * R0 := mul_le_mul_of_nonneg_left hR0s hG0
      have hi : ((∫ x in boxSetND e3 L, d1 x) + (∫ x in boxSetND e3 L, d1 x * a2 x)) +
          ((∫ x in boxSetND e3 L, d2 x) + (∫ x in boxSetND e3 L, d2 x * a1 x)) ≤
          G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0) := by
        linarith [hd1', hd2', hd1a2_L1, hd2a1_L1]
      calc _ ≤ 2 * M_Amax * (G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0)) :=
            mul_le_mul_of_nonneg_left hi (by positivity)
        _ = _ := by ring
  -- Continuity of `magAlessCross12`, `magAlessCross21`, `F₁₂ * ph12`, `F₂₁ * ph21`:
  have hsh : Continuous (fun x : R3 => x - reflect0Shift L) := continuous_id.sub continuous_const
  have hrf : Continuous (fun x : R3 => reflect0Lin (x - reflect0Shift L)) :=
    reflect0Lin.continuous.comp hsh
  have hv1S_cd : ContDiff ℝ 2 v1S :=
    (((contDiff_cgoPlaneWave ζ₁).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ₁_cd)).mul
      (contDiff_const.add hr1S_cd)
  have hw2S_cd : ContDiff ℝ 2 w2S := Complex.conjCLE.contDiff.comp
    ((((contDiff_cgoPlaneWave ζ₂).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ₂_cd)).mul
      (contDiff_const.add hr2S_cd))
  have hdu1_c : ∀ j : Fin 3, Continuous (dirDeriv e3 j v1S) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hv1S_cd.continuous_fderiv (by norm_num))
  have hdu2_c : ∀ j : Fin 3, Continuous (dirDeriv e3 j w2S) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hw2S_cd.continuous_fderiv (by norm_num))
  have hcA : ∀ j : Fin 3, Continuous (fun x : R3 => ((A₁ x j - A₂ x j : ℝ) : ℂ)) := fun j =>
    Complex.continuous_ofReal.comp (((EuclideanSpace.proj j).continuous.comp hA₁_c).sub
      ((EuclideanSpace.proj j).continuous.comp hA₂_c))
  have hc12_c : Continuous (magAlessCross12 L A₁ A₂ q₁ q₂ v1S w2S) := by
    unfold magAlessCross12
    refine (isakov_cont_finset_sum _ fun j _ => ?_).add ?_
    · exact (((continuous_const.mul (hcA j)).mul ((hdu1_c j).comp hsh)).mul
        (Complex.continuous_conj.comp (hw2S_cd.continuous.comp hrf))).add
        ((((continuous_const.mul (hcA j)).mul (hv1S_cd.continuous.comp hsh)).mul
          continuous_const).mul (Complex.continuous_conj.comp ((hdu2_c j).comp hrf)))
    · exact ((Complex.continuous_ofReal.comp
        ((((hA₁_c.norm.pow 2).sub (hA₂_c.norm.pow 2)).add hq₁_c).sub hq₂_c)).mul
        (hv1S_cd.continuous.comp hsh)).mul
        (Complex.continuous_conj.comp (hw2S_cd.continuous.comp hrf))
  have hc21_c : Continuous (magAlessCross21 L A₁ A₂ q₁ q₂ v1S w2S) := by
    unfold magAlessCross21
    refine (isakov_cont_finset_sum _ fun j _ => ?_).add ?_
    · exact ((((continuous_const.mul (hcA j)).mul continuous_const).mul
        ((hdu1_c j).comp hrf)).mul
        (Complex.continuous_conj.comp (hw2S_cd.continuous.comp hsh))).add
        (((continuous_const.mul (hcA j)).mul (hv1S_cd.continuous.comp hrf)).mul
          (Complex.continuous_conj.comp ((hdu2_c j).comp hsh)))
    · exact ((Complex.continuous_ofReal.comp
        ((((hA₁_c.norm.pow 2).sub (hA₂_c.norm.pow 2)).add hq₁_c).sub hq₂_c)).mul
        (hv1S_cd.continuous.comp hrf)).mul
        (Complex.continuous_conj.comp (hw2S_cd.continuous.comp hsh))
  have hF12_c : Continuous F₁₂ :=
    (isakov_cont_finset_sum _ fun j _ => ((hcA j).mul continuous_const).mul continuous_const).mul
      (Complex.continuous_exp.comp ((hψ₁_cd.continuous.comp hsh).add (hψ₂_cd.continuous.comp hrf)))
  have hF21_c : Continuous F₂₁ :=
    (isakov_cont_finset_sum _ fun j _ => ((hcA j).mul continuous_const).mul continuous_const).mul
      (Complex.continuous_exp.comp ((hψ₁_cd.continuous.comp hrf).add (hψ₂_cd.continuous.comp hsh)))
  have hph_c : ∀ a : ℝ, Continuous (fun x : R3 => Complex.exp (Complex.I *
      ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
        a * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))) := fun a =>
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((((continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp hsh)).add
        (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp hsh))).neg).add
        (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp hsh)))))
  refine ⟨?_, ?_⟩
  · have hsub_eq : (∫ x in boxSetND e3 L, magAlessCross12 L A₁ A₂ q₁ q₂ v1S w2S x) -
        (s : ℂ) * (∫ x in boxSetND e3 L, F₁₂ x * Complex.exp (Complex.I *
          ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
            (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))) =
        ∫ x in boxSetND e3 L, (magAlessCross12 L A₁ A₂ q₁ q₂ v1S w2S x -
          (s : ℂ) * (F₁₂ x * Complex.exp (Complex.I *
            ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
              (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)))) := by
      rw [← integral_const_mul]
      exact (integral_sub
        (integrableOn_boxSetND_of_continuousC e3 L hc12_c)
        (integrableOn_boxSetND_of_continuousC e3 L
          (continuous_const.mul (hF12_c.mul (hph_c (2 * B 0 0)))))).symm
    rw [hsub_eq]
    refine hint_common (fun x => ‖r1S (x - reflect0Shift L)‖)
      (fun x => ‖r2S (reflect0Lin (x - reflect0Shift L))‖)
      (fun x => g1 (x - reflect0Shift L)) (fun x => g2 (reflect0Lin (x - reflect0Shift L)))
      (hr1S_cd.continuous.norm.comp hsh) (hr2S_cd.continuous.norm.comp hrf)
      (hg1_c.comp hsh) (hg2_c.comp hrf)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      hr1L_L2 hr2R_L2 hg1L_L2 hg2R_L2 _
      (hc12_c.sub (continuous_const.mul (hF12_c.mul (hph_c (2 * B 0 0))))) fun x hx => ?_
    have h1 := (hpt x hx).1
    have hring : (-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
        (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) =
        -(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
          2 * s * B 0 0 * (x - reflect0Shift L) 0 := by ring
    rw [hring, ← mul_assoc]; exact h1
  · have hsub_eq : (∫ x in boxSetND e3 L, magAlessCross21 L A₁ A₂ q₁ q₂ v1S w2S x) -
        (s : ℂ) * (∫ x in boxSetND e3 L, F₂₁ x * Complex.exp (Complex.I *
          ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
            -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))) =
        ∫ x in boxSetND e3 L, (magAlessCross21 L A₁ A₂ q₁ q₂ v1S w2S x -
          (s : ℂ) * (F₂₁ x * Complex.exp (Complex.I *
            ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
              -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)))) := by
      rw [← integral_const_mul]
      exact (integral_sub
        (integrableOn_boxSetND_of_continuousC e3 L hc21_c)
        (integrableOn_boxSetND_of_continuousC e3 L
          (continuous_const.mul (hF21_c.mul (hph_c (-(2 * B 0 0))))))).symm
    rw [hsub_eq]
    refine hint_common (fun x => ‖r1S (reflect0Lin (x - reflect0Shift L))‖)
      (fun x => ‖r2S (x - reflect0Shift L)‖)
      (fun x => g1 (reflect0Lin (x - reflect0Shift L))) (fun x => g2 (x - reflect0Shift L))
      (hr1S_cd.continuous.norm.comp hrf) (hr2S_cd.continuous.norm.comp hsh)
      (hg1_c.comp hrf) (hg2_c.comp hsh)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      hr1R_L2 hr2L_L2 hg1R_L2 hg2L_L2 _
      (hc21_c.sub (continuous_const.mul (hF21_c.mul (hph_c (-(2 * B 0 0)))))) fun x hx => ?_
    have h2 := (hpt x hx).2
    have hring : (-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
        -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) =
        -(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) -
          2 * s * B 0 0 * (x - reflect0Shift L) 0 := by ring
    rw [hring, ← mul_assoc]; exact h2


private lemma isakov_beta_sub_s_le {s β nxi : ℝ} (hs : 0 < s) (hβ_ge : s ≤ β)
    (hsq : β ^ 2 = s ^ 2 + nxi ^ 2 / 4) : β - s ≤ nxi ^ 2 / (8 * s) := by
  have hprod : (β - s) * (β + s) = nxi ^ 2 / 4 := by nlinarith only [hsq]
  have hle : (β - s) * (2 * s) ≤ nxi ^ 2 / 4 := by nlinarith only [hprod, hβ_ge]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * s)]
  linarith only [hle]

private lemma isakov_contr_tail_le {M_dψ M_A M_pot L' s : ℝ} (hs : 0 < s)
    (hs1 : 4 * (6 * (M_dψ + M_A) / 2 + M_pot * (L' / Real.pi)) + 1 ≤ s) :
    6 * (M_dψ + M_A) * (1 / (2 * s)) + M_pot * (2 * L' / (2 * Real.pi * s)) ≤ 1 / 4 := by
  have heq' : 6 * (M_dψ + M_A) * (1 / (2 * s)) + M_pot * (2 * L' / (2 * Real.pi * s)) =
      (6 * (M_dψ + M_A) / 2 + M_pot * (L' / Real.pi)) / s := by
    field_simp [hs.ne', Real.pi_pos.ne']
  rw [heq', div_le_iff₀ hs]
  linarith only [hs1]

private lemma isakov_contr_total_le {M_dψ M_A M_Amax M_pot_k M_pot L' s : ℝ}
    (hL' : 0 < L') (hs : 0 < s) (hMA : M_A ≤ M_Amax) (hmp : M_pot_k ≤ M_pot)
    (hsmall : 6 * (M_dψ + M_A) * (2 * L') < 1 / 2)
    (htail : 6 * (M_dψ + M_Amax) * (1 / (2 * s)) +
      M_pot * (2 * L' / (2 * Real.pi * s)) ≤ 1 / 4) :
    6 * (M_dψ + M_A) * (2 * L' + 1 / (2 * s)) +
      M_pot_k * (2 * L' / (2 * Real.pi * s)) ≤ 3 / 4 := by
  have h2 : 6 * (M_dψ + M_A) * (1 / (2 * s)) ≤ 6 * (M_dψ + M_Amax) * (1 / (2 * s)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hMA]) (by positivity)
  have h3 : M_pot_k * (2 * L' / (2 * Real.pi * s)) ≤ M_pot * (2 * L' / (2 * Real.pi * s)) :=
    mul_le_mul_of_nonneg_right hmp (by positivity)
  have hexp : 6 * (M_dψ + M_A) * (2 * L' + 1 / (2 * s)) =
      6 * (M_dψ + M_A) * (2 * L') + 6 * (M_dψ + M_A) * (1 / (2 * s)) := by ring
  linarith only [hsmall, htail, h2, h3, hexp]

private lemma isakov_sun_contra_finish {s nI C_tot nO12 nO21 : ℝ}
    (hs : 0 < s) (hnI : 0 < nI) (hC : 0 ≤ C_tot)
    (h2sI : 2 * s * nI ≤ C_tot + s * nO12 + s * nO21)
    (hO12 : nO12 < nI / 4) (hO21 : nO21 < nI / 4)
    (hs_big : 2 * C_tot / nI + 1 ≤ s) : False := by
  have hmul : 2 * C_tot + nI ≤ s * nI := by
    have h1 := mul_le_mul_of_nonneg_right hs_big hnI.le
    rw [add_mul, div_mul_cancel₀ _ hnI.ne', one_mul] at h1; exact h1
  nlinarith only [hs, hnI, hC, h2sI, hO12, hO21, hmul]

private lemma isakov_sun_mp_le {M_ddψ M_dψ M_Ak M_Amax M_q M_div M_Trem : ℝ}
    (hAk_nn : 0 ≤ M_Ak) (hMdψ_nn : 0 ≤ M_dψ) (hAk_le : M_Ak ≤ M_Amax) :
    M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Ak * M_dψ + M_Ak ^ 2 + M_q + M_div + M_Trem ≤
      M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div + M_Trem := by
  nlinarith only [hAk_nn, hMdψ_nn, hAk_le]

private lemma isakov_L2_r_scale {L_tor L' M_pot_k M_pot s nrm : ℝ}
    (hL_tor : 0 ≤ L_tor) (hL' : 0 ≤ L') (hs : 0 < s)
    (hmp : M_pot_k ≤ M_pot) (hnrm_nn : 0 ≤ nrm)
    (hbd : nrm ≤ 4 * L' * M_pot_k / (Real.pi * s))
    {val : ℝ} (hval : val ≤ L_tor ^ 3 * nrm ^ 2) :
    val ≤ (Real.sqrt (L_tor ^ 3) * (4 * L' * M_pot / Real.pi) / s) ^ 2 := by
  have h1 : nrm ≤ 4 * L' * M_pot / (Real.pi * s) :=
    hbd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmp (by positivity)) (by positivity))
  have h2 := hval.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnrm_nn h1 2) (by positivity))
  refine h2.trans_eq ?_
  symm; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

private lemma isakov_grad_L2_scale {L_tor M_pot_k M_pot s val : ℝ}
    (hL_tor : 0 ≤ L_tor) (hmp_k : 0 ≤ M_pot_k) (hmp : M_pot_k ≤ M_pot) (hs1 : 1 ≤ s)
    (hval : val ≤ 3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot_k) ^ 2) :
    val ≤ (Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot) ^ 2)) ^ 2 := by
  have hs_pos : 0 < s := by linarith only [hs1]
  have h12 : L_tor + 1 / (2 * s) ≤ L_tor + 1 := by
    have : 1 / (2 * s) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hs1]
    linarith only [this]
  have hsq1 : (L_tor + 1 / (2 * s)) ^ 2 ≤ (L_tor + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h12 2
  have hsq2 : (4 * M_pot_k) ^ 2 ≤ (4 * M_pot) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hmp]) 2
  rw [Real.sq_sqrt (by positivity)]
  exact hval.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq1 (by positivity)) hsq2
    (by positivity) (by positivity))

/-- **Track D Rung 6 — Local Partial-Data Sun Integral Vanishing (`Γ × Γ`):**
If two `C²` compactly supported magnetic Schrödinger pairs `(A₁, q₁)` and `(A₂, q₂)` on `Q_L`
satisfy the weak `H¹` coercivity condition, doubled-box smallness, and have equal local weak
`H¹(Q_L; ℂ)` magnetic DtN pairings on `Γ × Γ` (ONLY for `C²` complex traces vanishing on the
inaccessible flat face `Γ₀ = {x 0 = L / 2}`), then for every frequency `ξ ∈ R3` and every
orthonormal basis `B` with `⟪ξ, B 0⟫ = ⟪ξ, B 1⟫ = 0`, `B 1 0 = 0`, and `B 0 0 ≠ 0`, the
doubled-box Sun integral of `shiftedPullbackA L A₁ - shiftedPullbackA L A₂` on `Q_{2L}` vanishes!
-/
theorem isakov_partial_data_sun_integral_eq_zero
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
    (hsmall1 : 6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A1) * (4 * L) < 1 / 2)
    (hsmall2 : 6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A2) * (4 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_supp : ∀ x, x ∉ boxSetND e3 L → q₁ x = 0)
    (hq₂_supp : ∀ x, x ∉ boxSetND e3 L → q₂ x = 0)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : HasEqualWeakH1IsakovMagDtN hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2)
    (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3)
    (hξ0 : ⟪ξ, B 0⟫ = 0) (hξ1 : ⟪ξ, B 1⟫ = 0)
    (hB1_0 : B 1 0 = 0) (hB0_0 : B 0 0 ≠ 0) :
    let tA₁ := shiftedPullbackA L A₁
    let tA₂ := shiftedPullbackA L A₂
    let ΔtA : R3 → EuclideanSpace ℝ (Fin 3) := fun y => tA₁ y - tA₂ y
    let μΔtA : R3 → ℂ := fun y => (⟪ΔtA y, B 0⟫ : ℂ) - Complex.I * (⟪ΔtA y, B 1⟫ : ℂ)
    ∫ y in boxSetND e3 (2 * L),
      Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * μΔtA y *
        Complex.exp (polarCauchy3D (B 0) (B 1) μΔtA y) = 0 := by
  intro tA₁ tA₂ ΔtA μΔtA
  set L' : ℝ := 2 * L
  have hL' : 0 < L' := by positivity
  set tq₁ : R3 → ℝ := shiftedEvenQ L q₁
  set tq₂ : R3 → ℝ := shiftedEvenQ L q₂
  have htA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun y => tA₁ y j) := shiftedPullbackA_contDiff hA₁_cd
  have htA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun y => tA₂ y j) := shiftedPullbackA_contDiff hA₂_cd
  have htA₁_supp : ∀ y, y ∉ boxSetND e3 L' → tA₁ y = 0 := shiftedPullbackA_supp hL hA₁_c hA₁_supp
  have htA₂_supp : ∀ y, y ∉ boxSetND e3 L' → tA₂ y = 0 := shiftedPullbackA_supp hL hA₂_c hA₂_supp
  have htA₁_c : Continuous tA₁ := shiftedPullbackA_continuous hA₁_c
  have htA₂_c : Continuous tA₂ := shiftedPullbackA_continuous hA₂_c
  have htA₁_b : ∀ y ∈ closedBox3 L', ‖tA₁ y‖ ≤ M_A1 := fun y _ =>
    shiftedPullbackA_norm_le hL hMA1 hA₁_c hA₁_supp hA₁_b y
  have htA₂_b : ∀ y ∈ closedBox3 L', ‖tA₂ y‖ ≤ M_A2 := fun y _ =>
    shiftedPullbackA_norm_le hL hMA2 hA₂_c hA₂_supp hA₂_b y
  have hdtA₁_b : ∀ j k : Fin 3, ∀ y ∈ closedBox3 L',
      |dirDerivR e3 k (fun z => tA₁ z j) y| ≤ M_dA := fun j k y _ =>
    shiftedPullbackA_dirDeriv_le hL hMdA hA₁_cd hA₁_supp hdA₁_b j k y
  have hdtA₂_b : ∀ j k : Fin 3, ∀ y ∈ closedBox3 L',
      |dirDerivR e3 k (fun z => tA₂ z j) y| ≤ M_dA := fun j k y _ =>
    shiftedPullbackA_dirDeriv_le hL hMdA hA₂_cd hA₂_supp hdA₂_b j k y
  have hddtA₁_b : ∀ j k m : Fin 3, ∀ y ∈ closedBox3 L',
      |dirDerivR e3 m (dirDerivR e3 k (fun z => tA₁ z j)) y| ≤ M_ddA := fun j k m y _ =>
    shiftedPullbackA_dirDeriv2_le hL hMddA hA₁_cd hA₁_supp hddA₁_b j k m y
  have hddtA₂_b : ∀ j k m : Fin 3, ∀ y ∈ closedBox3 L',
      |dirDerivR e3 m (dirDerivR e3 k (fun z => tA₂ z j)) y| ≤ M_ddA := fun j k m y _ =>
    shiftedPullbackA_dirDeriv2_le hL hMddA hA₂_cd hA₂_supp hddA₂_b j k m y
  have htq₁_c : Continuous tq₁ := shiftedEvenQ_continuous hq₁_c
  have htq₂_c : Continuous tq₂ := shiftedEvenQ_continuous hq₂_c
  have htq₁_b : ∀ y ∈ closedBox3 L', |tq₁ y| ≤ M_q := fun y _ =>
    shiftedEvenQ_abs_le hL hMq hq₁_c hq₁_supp hq₁_b y
  have htq₂_b : ∀ y ∈ closedBox3 L', |tq₂ y| ≤ M_q := fun y _ =>
    shiftedEvenQ_abs_le hL hMq hq₂_c hq₂_supp hq₂_b y
  set b := permBasis3 B
  obtain ⟨hb0, hb1, hb2⟩ := permBasis3_apply B
  set μtA₁ : R3 → ℂ := fun y => (⟪tA₁ y, B 0⟫ : ℂ) - Complex.I * (⟪tA₁ y, B 1⟫ : ℂ)
  set μtA₂ : R3 → ℂ := fun y => (⟪tA₂ y, B 0⟫ : ℂ) - Complex.I * (⟪tA₂ y, B 1⟫ : ℂ)
  set ψ₁ : R3 → ℂ := polarCauchy3D (B 0) (B 1) μtA₁
  set ψ₂ : R3 → ℂ := polarCauchy3D (B 0) (B 1) (fun y => -μtA₂ y)
  obtain ⟨hμ1_cd, hμ1_supp, hμ1_bd, hdμ1_bd, hddμ1_bd⟩ :=
    mfr_muA_c2_bounds hL' hMA1 B b htA₁_cd htA₁_supp htA₁_b hdtA₁_b hddtA₁_b
  obtain ⟨hμ2_cd, hμ2_supp, hμ2_bd, hdμ2_bd, hddμ2_bd⟩ :=
    mfr_muA_c2_bounds hL' hMA2 B b htA₂_cd htA₂_supp htA₂_b hdtA₂_b hddtA₂_b
  obtain ⟨hψ1_cd, hdψ1_eq, hddψ1_eq⟩ := polarCauchy3D_contDiff2 hL' B b hμ1_cd hμ1_supp
  obtain ⟨_, _, hψ1_pde⟩ := polarCauchy3D_contDiff1_fderiv_and_pde hL' B
    (hμ1_cd.of_le (by norm_num)) hμ1_supp
  obtain ⟨hψ2_cd, hdψ2_eq, hddψ2_eq⟩ := polarCauchy3D_contDiff2 hL' B b hμ2_cd.neg
    (fun y hy => by simp [hμ2_supp y hy])
  obtain ⟨_, _, hψ2_pde⟩ := polarCauchy3D_contDiff1_fderiv_and_pde hL' B
    (hμ2_cd.neg.of_le (by norm_num)) (fun y hy => by simp [hμ2_supp y hy])
  have hψ_sum : ∀ y : R3, ψ₁ y + ψ₂ y = polarCauchy3D (B 0) (B 1) μΔtA y := fun y => by
    have hμΔ_eq : μΔtA = fun z => μtA₁ z - μtA₂ z := funext fun z => by
      dsimp only [μΔtA, μtA₁, μtA₂, ΔtA]; simp only [inner_sub_left, Complex.ofReal_sub]; ring
    rw [hμΔ_eq, polarCauchy3D_sub hL' B hμ1_cd.continuous hμ2_cd.continuous hμ1_supp hμ2_supp y]
    dsimp only [ψ₁, ψ₂]; rw [polarCauchy3D_neg]; ring
  set M_ψ1 : ℝ := 2 * Real.sqrt 2 * L' * M_A1
  set M_ψ2 : ℝ := 2 * Real.sqrt 2 * L' * M_A2
  set M_dψ : ℝ := 6 * Real.sqrt 2 * L' * M_dA
  set M_ddψ : ℝ := 54 * Real.sqrt 2 * L' * M_ddA
  set M_div : ℝ := 3 * M_dA
  have hψ1_b : ∀ y ∈ closedBox3 L', ‖ψ₁ y‖ ≤ M_ψ1 := fun y hy => by
    have h := norm_polarCauchy3D_le (M := Real.sqrt 2 * M_A1) hL' (by positivity) B
      hμ1_cd.continuous hμ1_supp hμ1_bd hy
    exact h.trans_eq (by dsimp only [M_ψ1]; ring)
  have hψ2_b : ∀ y ∈ closedBox3 L', ‖ψ₂ y‖ ≤ M_ψ2 := fun y hy => by
    have h := norm_polarCauchy3D_le (M := Real.sqrt 2 * M_A2) hL' (by positivity) B
      (hμ2_cd.continuous.neg) (fun z hz => by simp [hμ2_supp z hz])
      (fun z hz => by rw [Pi.neg_apply, norm_neg]; exact hμ2_bd z hz) hy
    exact h.trans_eq (by dsimp only [M_ψ2]; ring)
  have hdψ1_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv b j ψ₁ y‖ ≤ M_dψ := fun j y hy => by
    rw [hdψ1_eq j y]
    have h := norm_polarCauchy3D_le (M := 3 * Real.sqrt 2 * M_dA) hL' (by positivity) B
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (hμ1_cd.continuous_fderiv (by norm_num)))
      (mfr_dirDeriv_vanish_outside_box b (hμ1_cd.of_le (by norm_num)) hμ1_supp j) (hdμ1_bd j) hy
    exact h.trans_eq (by dsimp only [M_dψ]; ring)
  have hdψ2_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv b j ψ₂ y‖ ≤ M_dψ := fun j y hy => by
    rw [hdψ2_eq j y]
    have hneg_d : ∀ z, dirDeriv b j (fun w => -μtA₂ w) z = -dirDeriv b j μtA₂ z := fun z => by
      unfold dirDeriv
      have hf : (fun w => -μtA₂ w) = -μtA₂ := rfl
      rw [hf, fderiv_neg]; rfl
    have h := norm_polarCauchy3D_le (M := 3 * Real.sqrt 2 * M_dA) hL' (by positivity) B
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (hμ2_cd.neg.continuous_fderiv (by norm_num)))
      (mfr_dirDeriv_vanish_outside_box b (hμ2_cd.neg.of_le (by norm_num))
        (fun z hz => by simp [hμ2_supp z hz]) j)
      (fun z hz => by
        change ‖dirDeriv b j (fun w => -μtA₂ w) z‖ ≤ _
        rw [hneg_d z, norm_neg]; exact hdμ2_bd j z hz) hy
    exact h.trans_eq (by dsimp only [M_dψ]; ring)
  have hdψ_e3_conv : ∀ (ψ : R3 → ℂ), (∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv b j ψ y‖ ≤ M_dψ) →
      ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv e3 j ψ y‖ ≤ 3 * M_dψ := fun ψ hd j y hy => by
    have h1 : dirDeriv e3 j ψ y = ∑ k : Fin 3, ((⟪e3 j, b k⟫ : ℝ) : ℂ) * dirDeriv b k ψ y := by
      unfold dirDeriv
      have hr : e3 j = ∑ k : Fin 3, ⟪e3 j, b k⟫ • b k := by
        simpa only [real_inner_comm] using (b.sum_repr' (e3 j)).symm
      conv_lhs => rw [hr]
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by
        rw [ContinuousLinearMap.map_smul, Complex.real_smul]
    rw [h1]
    calc ‖∑ k : Fin 3, ((⟪e3 j, b k⟫ : ℝ) : ℂ) * dirDeriv b k ψ y‖
        ≤ ∑ k : Fin 3, ‖((⟪e3 j, b k⟫ : ℝ) : ℂ) * dirDeriv b k ψ y‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 3, M_dψ := Finset.sum_le_sum fun k _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hcs : |⟪e3 j, b k⟫| ≤ 1 := by
            have := abs_real_inner_le_norm (e3 j) (b k)
            rw [e3.orthonormal.1 j, b.orthonormal.1 k, mul_one] at this; exact this
          exact (mul_le_mul hcs (hd k y hy) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = 3 * M_dψ := by simp
  have hdψ1_e3 := hdψ_e3_conv ψ₁ hdψ1_b
  have hdψ2_e3 := hdψ_e3_conv ψ₂ hdψ2_b
  have hddψ1_b : ∀ y ∈ closedBox3 L', ‖laplacian ψ₁ y‖ ≤ M_ddψ := fun y hy => by
    rw [laplacian_eq_sum_dirDeriv2 b ψ₁ y]
    have hterm : ∀ j : Fin 3, ‖dirDeriv2 b j ψ₁ y‖ ≤ 18 * Real.sqrt 2 * L' * M_ddA := fun j => by
      rw [show dirDeriv2 b j ψ₁ y = dirDeriv b j (dirDeriv b j ψ₁) y from by
        unfold dirDeriv2 dirDeriv; rw [iteratedFDeriv_two_apply]
        have h1 := ((ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp y
          ((hψ1_cd.fderiv_right (m := 1) (by norm_num)).differentiable
            (by norm_num) y).hasFDerivAt).fderiv
        change (fderiv ℝ (fderiv ℝ ψ₁) y (b j)) (b j) =
          fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℂ (b j)) ∘ fderiv ℝ ψ₁) y (b j)
        rw [h1]; rfl]
      rw [hddψ1_eq j y]
      have hd1 : ContDiff ℝ 1 (dirDeriv b j μtA₁) :=
        (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp
          (hμ1_cd.fderiv_right (m := 1) (by norm_num))
      have h := norm_polarCauchy3D_le (M := 9 * Real.sqrt 2 * M_ddA) hL' (by positivity) B
        ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
          (hd1.continuous_fderiv (by norm_num)))
        (mfr_dirDeriv_vanish_outside_box b hd1
          (mfr_dirDeriv_vanish_outside_box b (hμ1_cd.of_le (by norm_num)) hμ1_supp j) j)
        (hddμ1_bd j) hy
      exact h.trans_eq (by ring)
    calc ‖∑ j : Fin 3, dirDeriv2 b j ψ₁ y‖
        ≤ ∑ _j : Fin 3, 18 * Real.sqrt 2 * L' * M_ddA :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
      _ = M_ddψ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, M_ddψ]; ring
  have hddψ2_b : ∀ y ∈ closedBox3 L', ‖laplacian ψ₂ y‖ ≤ M_ddψ := fun y hy => by
    rw [laplacian_eq_sum_dirDeriv2 b ψ₂ y]
    have hterm : ∀ j : Fin 3, ‖dirDeriv2 b j ψ₂ y‖ ≤ 18 * Real.sqrt 2 * L' * M_ddA := fun j => by
      rw [show dirDeriv2 b j ψ₂ y = dirDeriv b j (dirDeriv b j ψ₂) y from by
        unfold dirDeriv2 dirDeriv; rw [iteratedFDeriv_two_apply]
        have h1 := ((ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp y
          ((hψ2_cd.fderiv_right (m := 1) (by norm_num)).differentiable
            (by norm_num) y).hasFDerivAt).fderiv
        change (fderiv ℝ (fderiv ℝ ψ₂) y (b j)) (b j) =
          fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℂ (b j)) ∘ fderiv ℝ ψ₂) y (b j)
        rw [h1]; rfl]
      rw [hddψ2_eq j y]
      have hd1 : ContDiff ℝ 1 (dirDeriv b j (fun z => -μtA₂ z)) :=
        (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp
          (hμ2_cd.neg.fderiv_right (m := 1) (by norm_num))
      have hneg2 : ∀ z, dirDeriv b j (dirDeriv b j (fun w => -μtA₂ w)) z =
          -dirDeriv b j (dirDeriv b j μtA₂) z := fun z => by
        have h1 : dirDeriv b j (fun w => -μtA₂ w) = -dirDeriv b j μtA₂ := funext fun w => by
          unfold dirDeriv
          have hf : (fun u => -μtA₂ u) = -μtA₂ := rfl
          rw [hf, fderiv_neg]; rfl
        rw [h1]; unfold dirDeriv; rw [fderiv_neg]; rfl
      have h := norm_polarCauchy3D_le (M := 9 * Real.sqrt 2 * M_ddA) hL' (by positivity) B
        ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
          (hd1.continuous_fderiv (by norm_num)))
        (mfr_dirDeriv_vanish_outside_box b hd1
          (mfr_dirDeriv_vanish_outside_box b (hμ2_cd.neg.of_le (by norm_num))
            (fun z hz => by simp [hμ2_supp z hz]) j) j)
        (fun z hz => by
          change ‖dirDeriv b j (dirDeriv b j (fun w => -μtA₂ w)) z‖ ≤ _
          rw [hneg2 z, norm_neg]; exact hddμ2_bd j z hz) hy
      exact h.trans_eq (by ring)
    calc ‖∑ j : Fin 3, dirDeriv2 b j ψ₂ y‖
        ≤ ∑ _j : Fin 3, 18 * Real.sqrt 2 * L' * M_ddA :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
      _ = M_ddψ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, M_ddψ]; ring
  -- Proof by contradiction using Riemann–Lebesgue on BOTH cross terms + `S → ∞`:
  set I_sun : ℂ := ∫ y in boxSetND e3 L',
    Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * μΔtA y *
      Complex.exp (polarCauchy3D (B 0) (B 1) μΔtA y)
  apply norm_le_zero_iff.mp
  by_contra hpos
  push Not at hpos
  set F₁₂ : R3 → ℂ := fun x =>
    (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
      ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
      ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))) *
    Complex.exp (ψ₁ (x - reflect0Shift L) + ψ₂ (reflect0Lin (x - reflect0Shift L)))
  set F₂₁ : R3 → ℂ := fun x =>
    (∑ j : Fin 3, ((A₁ x j - A₂ x j : ℝ) : ℂ) *
      ((1 + (if j = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
      ((B 0 j : ℂ) - Complex.I * (B 1 j : ℂ))) *
    Complex.exp (ψ₁ (reflect0Lin (x - reflect0Shift L)) + ψ₂ (x - reflect0Shift L))
  have hRL12 := tendsto_box3_oscillatory_x0_zero (L := L)
    (a := 2 * B 0 0) (mul_ne_zero two_ne_zero hB0_0) ξ F₁₂
  have hRL21 := tendsto_box3_oscillatory_x0_zero (L := L)
    (a := -(2 * B 0 0)) (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hB0_0)) ξ F₂₁
  obtain ⟨S_rl1, hS_rl1⟩ := (Metric.tendsto_atTop.mp hRL12) (‖I_sun‖ / 4) (by positivity)
  obtain ⟨S_rl2, hS_rl2⟩ := (Metric.tendsto_atTop.mp hRL21) (‖I_sun‖ / 4) (by positivity)
  set M_Amax : ℝ := max M_A1 M_A2
  have hMAmax : 0 ≤ M_Amax := le_trans hMA1 (le_max_left _ _)
  set M_Trem : ℝ := 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ)
  set M_pot : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div + M_Trem
  set E_ψ : ℝ := Real.exp M_ψ1 * Real.exp M_ψ2
  set L_tor : ℝ := 2 * L'
  set R0 : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L' * M_pot / Real.pi)
  set G0 : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot) ^ 2)
  set C_b_main : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
    (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
  set C_b_cross : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
    (2 * M_Amax * (‖ξ‖ + 4 * (3 * M_dψ)) + 2 * M_Amax ^ 2 + 2 * M_q)
  set C_main : ℝ := E_ψ * (
    4 * M_Amax * (L' ^ (3 / 2 : ℝ) * R0 + L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
    C_b_main * (L' ^ 3 + 2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
    2 * M_Amax * G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0))
  set C_cross : ℝ := E_ψ * (
    6 * M_Amax * (L' ^ (3 / 2 : ℝ) * R0 + L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
    C_b_cross * (L' ^ 3 + 2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
    2 * M_Amax * G0 * (2 * L' ^ (3 / 2 : ℝ) + 2 * R0))
  set C_tot : ℝ := C_main + 2 * C_cross + 1
  set s : ℝ := max (max (max 1 (‖ξ‖ ^ 2 + 1)) (max S_rl1 S_rl2))
    (max (4 * (6 * (M_dψ + M_Amax) / 2 + M_pot * (L' / Real.pi)) + 1) (2 * C_tot / ‖I_sun‖ + 1))
  have hs_ge1 : 1 ≤ s :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hs_xi : ‖ξ‖ ^ 2 + 1 ≤ s :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hs_pos : 0 < s := by linarith
  have hs_rl1 : S_rl1 ≤ s :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hs_rl2 : S_rl2 ≤ s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hOsc12_lt : ‖∫ x in boxSetND e3 L, F₁₂ x * Complex.exp (Complex.I *
      ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
        (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))‖ < ‖I_sun‖ / 4 := by
    simpa [dist_zero_right] using hS_rl1 s hs_rl1
  have hOsc21_lt : ‖∫ x in boxSetND e3 L, F₂₁ x * Complex.exp (Complex.I *
      ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
        -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))‖ < ‖I_sun‖ / 4 := by
    simpa [dist_zero_right] using hS_rl2 s hs_rl2
  set β : ℝ := Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
  have hβ_sq : β ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hβ_ge_s : s ≤ β :=
    (Real.sqrt_sq hs_pos.le).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ ‖ξ‖ ^ 2 / 4 by positivity]))
  have hβ_pos : 0 < β := lt_of_lt_of_le hs_pos hβ_ge_s
  have hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s) :=
    isakov_beta_sub_s_le hs_pos hβ_ge_s hβ_sq
  have hs_contr : 6 * (M_dψ + M_Amax) * (1 / (2 * s)) +
      M_pot * (2 * L' / (2 * Real.pi * s)) ≤ 1 / 4 :=
    isakov_contr_tail_le hs_pos (le_trans (le_max_left _ _) (le_max_right _ _))
  let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ + s • B 0, (-β) • B 1⟩
  let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟩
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
    have him_sq : ⟪(-β) • B 1, (-β) • B 1⟫ = β ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβ_pos,
        B.orthonormal.1 1, mul_one]
    rw [horth, (real_inner_comm _ _).trans horth, hre_sq, him_sq]; simp
  have hcdot2 : cdot ζ₂ ζ₂ = 0 := by
    unfold cdot; dsimp only [ζ₂]
    have horth : ⟪-(1 / 2 : ℝ) • ξ - s • B 0, β • B 1⟫ = 0 := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        hξ1, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]; simp
    have hre_sq : ⟪-(1 / 2 : ℝ) • ξ - s • B 0, -(1 / 2 : ℝ) • ξ - s • B 0⟫ = β ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, inner_smul_left, inner_smul_right, hξ0,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, B.orthonormal.1 0, mul_one,
        hβ_sq]
      have habs1 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs1, abs_of_pos hs_pos]; ring
    have him_sq : ⟪β • B 1, β • B 1⟫ = β ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hβ_pos,
        B.orthonormal.1 1, mul_one]
    rw [horth, (real_inner_comm _ _).trans horth, hre_sq, him_sq]; simp
  obtain ⟨hTrem1, hTrem2⟩ := isakov_transport_res_le hMAmax (by dsimp only [M_dψ]; positivity)
    hs_ge1 hβ_ge_s hβ_sub_s hs_xi B hξ0 hξ1
    (fun y hy => (htA₁_b y hy).trans (le_max_left _ _))
    (fun y hy => (htA₂_b y hy).trans (le_max_right _ _))
    hψ1_pde hψ2_pde hdψ1_b hdψ2_b
  have hdiv1 : ∀ y ∈ closedBox3 L', |∑ j : Fin 3, dirDerivR e3 j (fun z => tA₁ z j) y| ≤ M_div :=
    fun y hy => (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc ∑ j : Fin 3, |dirDerivR e3 j (fun z => tA₁ z j) y| ≤ ∑ _j : Fin 3, M_dA :=
            Finset.sum_le_sum fun j _ => hdtA₁_b j j y hy
        _ = M_div := by simp [M_div])
  have hdiv2 : ∀ y ∈ closedBox3 L', |∑ j : Fin 3, dirDerivR e3 j (fun z => tA₂ z j) y| ≤ M_div :=
    fun y hy => (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc ∑ j : Fin 3, |dirDerivR e3 j (fun z => tA₂ z j) y| ≤ ∑ _j : Fin 3, M_dA :=
            Finset.sum_le_sum fun j _ => hdtA₂_b j j y hy
        _ = M_div := by simp [M_div])
  have hMdψ_nn : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
  have hmp1 : M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem ≤ M_pot :=
    isakov_sun_mp_le hMA1 hMdψ_nn (le_max_left _ _)
  have hmp2 : M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem ≤ M_pot :=
    isakov_sun_mp_le hMA2 hMdψ_nn (le_max_right _ _)
  have hcontr1 : 6 * (M_dψ + M_A1) * (2 * L' + 1 / (2 * s)) +
      (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem) *
        (2 * L' / (2 * Real.pi * s)) ≤ 3 / 4 :=
    isakov_contr_total_le hL' hs_pos (le_max_left _ _) hmp1
      (by
        have hrew : 6 * (M_dψ + M_A1) * (2 * L') =
            6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A1) * (4 * L) := by
          dsimp only [M_dψ, L']; ring
        rw [hrew]; exact hsmall1)
      hs_contr
  have hcontr2 : 6 * (M_dψ + M_A2) * (2 * L' + 1 / (2 * s)) +
      (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem) *
        (2 * L' / (2 * Real.pi * s)) ≤ 3 / 4 :=
    isakov_contr_total_le hL' hs_pos (le_max_right _ _) hmp2
      (by
        have hrew : 6 * (M_dψ + M_A2) * (2 * L') =
            6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A2) * (4 * L) := by
          dsimp only [M_dψ, L']; ring
        rw [hrew]; exact hsmall2)
      hs_contr
  have hMT_nn : 0 ≤ M_Trem := mul_nonneg (mul_nonneg zero_le_two (by linarith only [norm_nonneg ξ]))
    (add_nonneg hMAmax hMdψ_nn)
  have hMdiv_nn : 0 ≤ M_div := mul_nonneg (by norm_num) hMdA
  have hMψ1_nn : 0 ≤ M_ψ1 := by dsimp only [M_ψ1]; positivity
  have hMψ2_nn : 0 ≤ M_ψ2 := by dsimp only [M_ψ2]; positivity
  have hMddψ_nn : 0 ≤ M_ddψ := by dsimp only [M_ddψ]; positivity
  obtain ⟨r₁, hr1_bd, hr1S_L2, hdr1S_L2, hv1S_H1, B1_S, hB1_tend, hres1⟩ :=
    generalPhase_magFaddeevQuasi3D hL' hMA1 hMq hMdiv_nn
      hMψ1_nn hMdψ_nn hMddψ_nn hMT_nn (by norm_num : |(1 : ℝ)| ≤ 1)
      (fun j => (htA₁_cd j).of_le (by norm_num)) htA₁_c htA₁_b hdiv1 htq₁_c htq₁_b
      hcdot1 hs_pos (show ζ₁.im = (-β) • b 2 by dsimp only [ζ₁]; rw [hb2])
      (by rw [abs_neg, abs_of_pos hβ_pos]; exact hβ_ge_s) hψ1_cd hψ1_b hdψ1_b hddψ1_b hTrem1 hcontr1
  obtain ⟨r₂, hr2_bd, hr2S_L2, hdr2S_L2, hv2S_H1, B2_S, hB2_tend, hres2⟩ :=
    generalPhase_magFaddeevQuasi3D hL' hMA2 hMq hMdiv_nn
      hMψ2_nn hMdψ_nn hMddψ_nn hMT_nn (by norm_num : |(-1 : ℝ)| ≤ 1)
      (fun j => (htA₂_cd j).of_le (by norm_num)) htA₂_c htA₂_b hdiv2 htq₂_c htq₂_b
      hcdot2 hs_pos (show ζ₂.im = β • b 2 by dsimp only [ζ₂]; rw [hb2])
      (by rw [abs_of_pos hβ_pos]; exact hβ_ge_s) hψ2_cd hψ2_b hdψ2_b hddψ2_b hTrem2 hcontr2
  -- Send `S → ∞` so the odd-reflected local Alessandrini residual on `Q_L` is `≤ 1`:
  set W1 : ℝ := 2 * Real.sqrt (2 * Real.exp (Real.sqrt 3 * (L' / 2) * |-β|) ^ 2 *
    Real.exp M_ψ1 ^ 2 *
    ((1 + 8 * |-β| ^ 2 + 12 * M_dψ ^ 2) *
        (L' ^ 3 + L_tor ^ 3 * (4 * L' * (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ +
          M_A1 ^ 2 + M_q + M_div + M_Trem) / (Real.pi * s)) ^ 2) +
      3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 *
        (4 * (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem)) ^ 2))
  set W2 : ℝ := 2 * Real.sqrt (2 * Real.exp (Real.sqrt 3 * (L' / 2) * |β|) ^ 2 *
    Real.exp M_ψ2 ^ 2 *
    ((1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) *
        (L' ^ 3 + L_tor ^ 3 * (4 * L' * (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ +
          M_A2 ^ 2 + M_q + M_div + M_Trem) / (Real.pi * s)) ^ 2) +
      3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 *
        (4 * (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem)) ^ 2))
  set M_B : ℝ := (2 * (1 + M_A1) ^ 2 + M_q + 1) + (2 * (1 + M_A2) ^ 2 + M_q + 1)
  set c1 : ℝ := 2 / magCoercConst L M_A1 q_min
  set c2 : ℝ := 2 / magCoercConst L M_A2 q_min
  have hS_tend : Tendsto (fun S => 2 * M_B * (c1 * B1_S S * W2 + W1 * (c2 * B2_S S) +
      (c1 * B1_S S) * (c2 * B2_S S))) atTop (𝓝 0) := by
    have h1 := ((hB1_tend.const_mul c1).mul_const W2)
    have h2 := (hB2_tend.const_mul c2).const_mul W1
    have h3 := (hB1_tend.const_mul c1).mul (hB2_tend.const_mul c2)
    simpa using ((h1.add h2).add h3).const_mul (2 * M_B)
  obtain ⟨S, hS_ev⟩ := (Metric.tendsto_atTop.mp hS_tend) 1 zero_lt_one
  have hS_err : 2 * M_B * (c1 * B1_S S * W2 + W1 * (c2 * B2_S S) +
      (c1 * B1_S S) * (c2 * B2_S S)) < 1 := by
    have h := hS_ev S le_rfl; rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  set r1S := faddeevRemTrunc b L_tor r₁ S
  set r2S := faddeevRemTrunc b L_tor r₂ S
  set v1S : R3 → ℂ := fun y => cgoPlaneWave ζ₁ y * Complex.exp (ψ₁ y) * (1 + r1S y)
  set v2S : R3 → ℂ := fun y => cgoPlaneWave ζ₂ y * Complex.exp (ψ₂ y) * (1 + r2S y)
  set w2S : R3 → ℂ := fun y => conj (v2S y)
  have hr1S_cd : ContDiff ℝ 2 r1S := (contDiff_faddeevRemTrunc b L_tor r₁ S).of_le (by simp)
  have hr2S_cd : ContDiff ℝ 2 r2S := (contDiff_faddeevRemTrunc b L_tor r₂ S).of_le (by simp)
  have hv1S_cd : ContDiff ℝ 2 v1S :=
    (((contDiff_cgoPlaneWave ζ₁).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ1_cd)).mul
      (contDiff_const.add hr1S_cd)
  have hv2S_cd : ContDiff ℝ 2 v2S :=
    (((contDiff_cgoPlaneWave ζ₂).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ2_cd)).mul
      (contDiff_const.add hr2S_cd)
  have hw2S_cd : ContDiff ℝ 2 w2S := Complex.conjCLE.contDiff.comp hv2S_cd
  -- Plug `oddReflectedFun L v1S` and `oddReflectedFun L w2S` into local Alessandrini on `Γ × Γ`!
  have haless := weakMagSchrod_isakov_local_alessandrini_quasimode_3D hL hMA1 hMA2 hMq
    (fun j => (hA₁_cd j).of_le (by norm_num)) (fun j => (hA₂_cd j).of_le (by norm_num))
    hA₁_c hA₂_c hA₁_b hA₂_b hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 heq
    (oddReflectedFun_contDiff2 L hv1S_cd) (oddReflectedFun_contDiff2 L hw2S_cd)
    (oddReflectedFun_vanishesPosFace0 L v1S) (oddReflectedFun_vanishesPosFace0 L w2S)
  have hg_norm : ‖embH1Mag L hL (fun x => (oddReflectedFun L v1S x).re)
      (fun x => (oddReflectedFun L v1S x).im)
      ((Complex.reCLM.contDiff.comp (oddReflectedFun_contDiff2 L hv1S_cd)).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp (oddReflectedFun_contDiff2 L hv1S_cd)).of_le
        (by norm_num))‖ ≤ W1 :=
    (norm_embH1Mag_oddReflectedFun_le hL hv1S_cd).trans
      (mul_le_mul_of_nonneg_left (hv1S_H1 S) zero_le_two)
  have hh_norm : ‖embH1Mag L hL (fun x => (oddReflectedFun L w2S x).re)
      (fun x => (oddReflectedFun L w2S x).im)
      ((Complex.reCLM.contDiff.comp (oddReflectedFun_contDiff2 L hw2S_cd)).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp (oddReflectedFun_contDiff2 L hw2S_cd)).of_le
        (by norm_num))‖ ≤ W2 := by
    refine (norm_embH1Mag_oddReflectedFun_le hL hw2S_cd).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hpt : ∀ y : R3, ‖w2S y‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w2S y‖ ^ 2 =
        ‖v2S y‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j v2S y‖ ^ 2 := fun y => by
      have hdw : ∀ j : Fin 3, dirDeriv e3 j w2S y = conj (dirDeriv e3 j v2S y) := fun j => by
        unfold dirDeriv w2S
        have hfd := Complex.conjCLE.hasFDerivAt.comp y
          ((hv2S_cd.differentiable (by norm_num) y).hasFDerivAt)
        change fderiv ℝ (Complex.conjCLE ∘ v2S) y (e3 j) = _
        rw [hfd.fderiv]; rfl
      simp_rw [hdw, w2S, Complex.norm_conj]
    simp_rw [hpt]; exact hv2S_H1 S
  have hE1_le : (1 / magCoercConst L M_A1 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ (oddReflectedFun L v1S) x‖ ^ 2) ≤
      c1 * B1_S S := by
    have h1 :=
      oddReflectedFun_L2_residual_le (σ := 1) hL hA₁_cd hA₁_c hA₁_supp hq₁_c hq₁_supp hv1S_cd
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hres1 S) zero_le_two)
    calc _ ≤ (1 / magCoercConst L M_A1 q_min) * (2 * B1_S S) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one (magCoercConst_pos hL hcoerc1).le)
      _ = c1 * B1_S S := by dsimp only [c1]; ring
  have hE2_le : (1 / magCoercConst L M_A2 q_min) *
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ 1 q₂ (oddReflectedFun L w2S) x‖ ^ 2) ≤
      c2 * B2_S S := by
    have h1 :=
      oddReflectedFun_L2_residual_le (σ := 1) hL hA₂_cd hA₂_c hA₂_supp hq₂_c hq₂_supp hw2S_cd
    have hconj : Real.sqrt (∫ y in boxSetND e3 L', ‖magSchrodOpC tA₂ 1 tq₂ w2S y‖ ^ 2) =
        Real.sqrt (∫ y in boxSetND e3 L', ‖magSchrodOpC tA₂ (-1) tq₂ v2S y‖ ^ 2) := by
      congr 1; refine setIntegral_congr_fun (measurableSet_boxSetND e3 L') fun y _ => ?_
      change ‖magSchrodOpC tA₂ 1 tq₂ (fun z => conj (v2S z)) y‖ ^ 2 = _
      rw [magSchrodOpC_conj hv2S_cd y, Complex.norm_conj]
    rw [hconj] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (hres2 S) zero_le_two)
    calc _ ≤ (1 / magCoercConst L M_A2 q_min) * (2 * B2_S S) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one (magCoercConst_pos hL hcoerc2).le)
      _ = c2 * B2_S S := by dsimp only [c2]; ring
  have hodd_le1 : ‖∫ x in boxSetND e3 L,
      magAlessIntegrand A₁ A₂ q₁ q₂ (oddReflectedFun L v1S) (oddReflectedFun L w2S) x‖ ≤ 1 := by
    have hW1_nn : 0 ≤ W1 := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    have hE1_nn : 0 ≤ (1 / magCoercConst L M_A1 q_min) * Real.sqrt
        (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ (oddReflectedFun L v1S) x‖ ^ 2) :=
      mul_nonneg (div_nonneg zero_le_one (magCoercConst_pos hL hcoerc1).le) (Real.sqrt_nonneg _)
    have hE2_nn : 0 ≤ (1 / magCoercConst L M_A2 q_min) * Real.sqrt
        (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ 1 q₂ (oddReflectedFun L w2S) x‖ ^ 2) :=
      mul_nonneg (div_nonneg zero_le_one (magCoercConst_pos hL hcoerc2).le) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul hE1_le hh_norm (norm_nonneg _) (hE1_nn.trans hE1_le)
    have h2 := mul_le_mul hg_norm hE2_le hE2_nn hW1_nn
    have h3 := mul_le_mul hE1_le hE2_le hE2_nn (hE1_nn.trans hE1_le)
    have hMB_nn : 0 ≤ 2 * M_B := by
      dsimp only [M_B]
      have h1 : 0 ≤ 2 * (1 + M_A1) ^ 2 + M_q + 1 := by nlinarith only [hMA1, hMq]
      have h2 : 0 ≤ 2 * (1 + M_A2) ^ 2 + M_q + 1 := by nlinarith only [hMA2, hMq]
      linarith only [h1, h2]
    exact haless.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3)
      hMB_nn).trans hS_err.le)
  -- Gather L² and gradient-L² bounds on `r1S, r2S` on `Q_{L'}`:
  have hLtor_nn : 0 ≤ L_tor := by dsimp only [L_tor]; linarith only [hL']
  have hmp1_nn : 0 ≤ M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem := by
    nlinarith only [hMddψ_nn, hMdiv_nn, hMdψ_nn, hMA1, hMq, hMT_nn]
  have hmp2_nn : 0 ≤ M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem := by
    nlinarith only [hMddψ_nn, hMdiv_nn, hMdψ_nn, hMA2, hMq, hMT_nn]
  have hR0_nn : 0 ≤ R0 := mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL'.le) (hmp1_nn.trans hmp1))
      Real.pi_pos.le)
  have hr1_L2 : ∫ y in boxSetND e3 L', ‖r1S y‖ ^ 2 ≤ (R0 / s) ^ 2 :=
    isakov_L2_r_scale hLtor_nn hL'.le hs_pos hmp1 (norm_nonneg _) hr1_bd (hr1S_L2 S)
  have hr2_L2 : ∫ y in boxSetND e3 L', ‖r2S y‖ ^ 2 ≤ (R0 / s) ^ 2 :=
    isakov_L2_r_scale hLtor_nn hL'.le hs_pos hmp2 (norm_nonneg _) hr2_bd (hr2S_L2 S)
  have hgr1_L2 : ∫ y in boxSetND e3 L',
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S y‖ ^ 2)) ^ 2 ≤ G0 ^ 2 :=
    mfr_grad_e3_L2_le b hr1S_cd (isakov_grad_L2_scale hLtor_nn hmp1_nn hmp1 hs_ge1 (hdr1S_L2 S))
  have hgr2_L2 : ∫ y in boxSetND e3 L',
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S y‖ ^ 2)) ^ 2 ≤ G0 ^ 2 :=
    mfr_grad_e3_L2_le b hr2S_cd (isakov_grad_L2_scale hLtor_nn hmp2_nn hmp2 hs_ge1 (hdr2S_L2 S))
  -- Combine 4-term decomposition + `isakov_main_rem_integral_le` + `isakov_cross_rem_integral_le`:
  have hdecomp := oddReflected_magAlessIntegrand_decomp hL hA₁_c hA₂_c hA₁_supp hA₂_supp
    hq₁_c hq₂_c hq₁_supp hq₂_supp hv1S_cd hw2S_cd
  have hmain_rem := isakov_main_rem_integral_le hL' hMAmax hMq hMdψ_nn
    hR0_nn (Real.sqrt_nonneg _) hs_ge1 hβ_ge_s hβ_sub_s B
    htA₁_c htA₂_c (fun y hy => (htA₁_b y hy).trans (le_max_left _ _))
    (fun y hy => (htA₂_b y hy).trans (le_max_right _ _))
    htq₁_c htq₂_c htq₁_b htq₂_b hψ1_cd hψ2_cd hr1S_cd hr2S_cd
    hψ1_b hψ2_b hdψ1_b hdψ2_b hr1_L2 hr2_L2 hgr1_L2 hgr2_L2
  have hsun_rew : (∫ y in boxSetND e3 L',
      Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * μΔtA y * Complex.exp (ψ₁ y + ψ₂ y)) = I_sun :=
    setIntegral_congr_fun (measurableSet_boxSetND e3 L') fun y _ => by rw [hψ_sum y]
  change ‖(∫ y in boxSetND e3 L', magAlessIntegrand tA₁ tA₂ tq₁ tq₂ v1S w2S y) -
    2 * (s : ℂ) * (∫ y in boxSetND e3 L',
      Complex.exp (Complex.I * (⟪-ξ, y⟫ : ℂ)) * μΔtA y * Complex.exp (ψ₁ y + ψ₂ y))‖ ≤
    C_main at hmain_rem
  rw [hsun_rew] at hmain_rem
  obtain ⟨hc12_rem, hc21_rem⟩ := isakov_cross_rem_integral_le hL hMAmax hMq
    hMdψ_nn hR0_nn (Real.sqrt_nonneg _)
    hs_ge1 hβ_ge_s hβ_sub_s B hB1_0 hA₁_c hA₂_c
    (fun x hx => (hA₁_b x hx).trans (le_max_left _ _))
    (fun x hx => (hA₂_b x hx).trans (le_max_right _ _))
    hq₁_c hq₂_c hq₁_b hq₂_b hψ1_cd hψ2_cd hr1S_cd hr2S_cd
    hψ1_b hψ2_b hdψ1_e3 hdψ2_e3 hr1_L2 hr2_L2 hgr1_L2 hgr2_L2
  set O12 : ℂ := ∫ x in boxSetND e3 L, F₁₂ x * Complex.exp (Complex.I *
    ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
      (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))
  set O21 : ℂ := ∫ x in boxSetND e3 L, F₂₁ x * Complex.exp (Complex.I *
    ((-(ξ 1 * (x - reflect0Shift L) 1 + ξ 2 * (x - reflect0Shift L) 2) +
      -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))
  change ‖(∫ x in boxSetND e3 L, magAlessCross12 L A₁ A₂ q₁ q₂ v1S w2S x) - (s : ℂ) * O12‖ ≤
    C_cross at hc12_rem
  change ‖(∫ x in boxSetND e3 L, magAlessCross21 L A₁ A₂ q₁ q₂ v1S w2S x) - (s : ℂ) * O21‖ ≤
    C_cross at hc21_rem
  change ∫ y in boxSetND e3 L', magAlessIntegrand tA₁ tA₂ tq₁ tq₂ v1S w2S y = _ at hdecomp
  have h2sI_eq : 2 * (s : ℂ) * I_sun =
      (∫ x in boxSetND e3 L,
        magAlessIntegrand A₁ A₂ q₁ q₂ (oddReflectedFun L v1S) (oddReflectedFun L w2S) x) -
      ((∫ y in boxSetND e3 L', magAlessIntegrand tA₁ tA₂ tq₁ tq₂ v1S w2S y) -
        2 * (s : ℂ) * I_sun) +
      ((∫ x in boxSetND e3 L, magAlessCross12 L A₁ A₂ q₁ q₂ v1S w2S x) - (s : ℂ) * O12) +
      (s : ℂ) * O12 +
      ((∫ x in boxSetND e3 L, magAlessCross21 L A₁ A₂ q₁ q₂ v1S w2S x) - (s : ℂ) * O21) +
      (s : ℂ) * O21 := by linear_combination hdecomp
  have h2sI_le : 2 * s * ‖I_sun‖ ≤ C_tot + s * ‖O12‖ + s * ‖O21‖ := by
    have hnorm : 2 * s * ‖I_sun‖ = ‖2 * (s : ℂ) * I_sun‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_pos]
    rw [hnorm, h2sI_eq]
    refine isakov_norm_6_sub_add4_le.trans ?_
    have hsO12 : ‖(s : ℂ) * O12‖ = s * ‖O12‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hsO21 : ‖(s : ℂ) * O21‖ = s * ‖O21‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    rw [hsO12, hsO21]
    have hsum : ∀ {a b c d e f C1 C2 : ℝ}, a ≤ 1 → b ≤ C1 → c ≤ C2 → e ≤ C2 →
        a + b + c + d + e + f ≤ C1 + 2 * C2 + 1 + d + f := fun ha hb hc he => by
      linarith only [ha, hb, hc, he]
    exact hsum hodd_le1 hmain_rem hc12_rem hc21_rem
  have hs_big : 2 * C_tot / ‖I_sun‖ + 1 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCtot_nn : 0 ≤ C_tot :=
    isakov_sun_Ctot_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hL' hR0_nn
      (Real.sqrt_nonneg _) hMAmax hMq hMdψ_nn (norm_nonneg ξ)
  exact isakov_sun_contra_finish hs_pos hpos hCtot_nn h2sI_le hOsc12_lt hOsc21_lt hs_big

/-- **Track D Rung 6 — Headline Theorem 1: Local Partial-Data Magnetic Field Recovery (`Γ × Γ`):**
Given ONLY equal local weak `H¹(Q_L; ℂ)` nonlinear magnetic DtN pairings on `Γ × Γ` (with zero
Dirichlet input AND zero Neumann measurement on the inaccessible flat face `Γ₀ = {x 0 = L / 2}`),
for compactly supported `C²` magnetic potentials `(A₁, A₂)` satisfying doubled-box smallness and
continuous compactly supported coercive electric potentials `(q₁, q₂)`:
1. **`∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x`** (full magnetic field recovery on `Q_L`!),
2. **`∃ φ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧ ∀ x, A₂ x = A₁ x + ∇φ x`** (`U(1)` gauge)! -/
theorem isakov_partial_data_magField_recovery_3D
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
    (hsmall1 : 6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A1) * (4 * L) < 1 / 2)
    (hsmall2 : 6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A2) * (4 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_supp : ∀ x, x ∉ boxSetND e3 L → q₁ x = 0)
    (hq₂_supp : ∀ x, x ∉ boxSetND e3 L → q₂ x = 0)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : HasEqualWeakH1IsakovMagDtN hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2) :
    (∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x) ∧
    (∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) := by
  set tA₁ := shiftedPullbackA L A₁
  set tA₂ := shiftedPullbackA L A₂
  set ΔtA : R3 → EuclideanSpace ℝ (Fin 3) := fun y => tA₁ y - tA₂ y
  have hΔtA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun y => ΔtA y j) := fun j =>
    (shiftedPullbackA_contDiff hA₁_cd j).sub (shiftedPullbackA_contDiff hA₂_cd j)
  have hΔtA_supp : ∀ y, y ∉ boxSetND e3 (2 * L) → ΔtA y = 0 := fun y hy => by
    dsimp only [ΔtA, tA₁, tA₂]
    rw [shiftedPullbackA_supp hL hA₁_c hA₁_supp y hy,
      shiftedPullbackA_supp hL hA₂_c hA₂_supp y hy, sub_self]
  have hcurl_bf_zero : ∀ (k : Fin 3) (ξ : R3),
      boxFourier3D (2 * L) (fun y => curl3D ΔtA y k) (-ξ) = 0 := by
    intro k
    have hc_cont : Continuous (fun y => curl3D ΔtA y k) := by
      fin_cases k
      · exact (continuous_dirDerivR b3 1 ((hΔtA_cd 2).of_le (by norm_num))).sub
          (continuous_dirDerivR b3 2 ((hΔtA_cd 1).of_le (by norm_num)))
      · exact (continuous_dirDerivR b3 2 ((hΔtA_cd 0).of_le (by norm_num))).sub
          (continuous_dirDerivR b3 0 ((hΔtA_cd 2).of_le (by norm_num)))
      · exact (continuous_dirDerivR b3 0 ((hΔtA_cd 1).of_le (by norm_num))).sub
          (continuous_dirDerivR b3 1 ((hΔtA_cd 0).of_le (by norm_num)))
    refine eq_zero_of_eq_zero_on_perp_ne (continuous_boxFourier3D_neg (2 * L) hc_cont)
      fun ξ hperp => ?_
    have hsun_plus := isakov_partial_data_sun_integral_eq_zero hL hMA1 hMA2 hMdA hMddA hMq
      hA₁_cd hA₂_cd hA₁_supp hA₂_supp hA₁_c hA₂_c hA₁_b hA₂_b hdA₁_b hdA₂_b
      hddA₁_b hddA₂_b hsmall1 hsmall2 hq₁_c hq₂_c hq₁_supp hq₂_supp
      hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 heq ξ (isakovMagBasis3D hperp)
      (inner_xi_isakovMagBasis3D_0 hperp) (inner_xi_isakovMagBasis3D_1 hperp)
      (by rw [isakovMagBasis3D_1, isakovOmega3D_apply_0])
      (by rw [isakovMagBasis3D_0]; exact (isakovOsc3D_apply_0_pos hperp).ne')
    have hsun_minus := isakov_partial_data_sun_integral_eq_zero hL hMA1 hMA2 hMdA hMddA hMq
      hA₁_cd hA₂_cd hA₁_supp hA₂_supp hA₁_c hA₂_c hA₁_b hA₂_b hdA₁_b hdA₂_b
      hddA₁_b hddA₂_b hsmall1 hsmall2 hq₁_c hq₂_c hq₁_supp hq₂_supp
      hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 heq ξ (isakovMagBasisFlip3D hperp)
      (by rw [isakovMagBasisFlip3D_0, ← isakovMagBasis3D_0 hperp]
          exact inner_xi_isakovMagBasis3D_0 hperp)
      (by rw [isakovMagBasisFlip3D_1, ← isakovMagBasis3D_1 hperp, inner_neg_right,
            inner_xi_isakovMagBasis3D_1 hperp, neg_zero])
      (by rw [isakovMagBasisFlip3D_1]; simp [isakovOmega3D_apply_0])
      (by rw [isakovMagBasisFlip3D_0]; exact (isakovOsc3D_apply_0_pos hperp).ne')
    exact boxFourier3D_curl3D_eq_zero_of_isakov_sun_zero (by positivity : 0 < 2 * L)
      hΔtA_cd hΔtA_supp hperp hsun_plus hsun_minus k
  have hcurl_double_zero : ∀ y ∈ closedBox3 (2 * L), curl3D ΔtA y = 0 := fun y hy => by
    ext k
    have hc_cont : Continuous (fun z => curl3D ΔtA z k) := by
      fin_cases k
      · exact (continuous_dirDerivR b3 1 ((hΔtA_cd 2).of_le (by norm_num))).sub
          (continuous_dirDerivR b3 2 ((hΔtA_cd 1).of_le (by norm_num)))
      · exact (continuous_dirDerivR b3 2 ((hΔtA_cd 0).of_le (by norm_num))).sub
          (continuous_dirDerivR b3 0 ((hΔtA_cd 2).of_le (by norm_num)))
      · exact (continuous_dirDerivR b3 0 ((hΔtA_cd 1).of_le (by norm_num))).sub
          (continuous_dirDerivR b3 1 ((hΔtA_cd 0).of_le (by norm_num)))
    exact eq_zero_on_closedBox3_of_boxFourier_eq_zero (by positivity : 0 < 2 * L)
      hc_cont (hcurl_bf_zero k) y hy
  have hcurl_eq : ∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x := fun x hx => by
    have hy_cl : x - reflect0Shift L ∈ closedBox3 (2 * L) := by
      refine isakov_mem_closedBox3_of_abs_le fun i => ?_
      have hi := isakov_mem_closedBox3_coord hx i
      match i with
      | 0 => simp only [PiLp.sub_apply, reflect0Shift_apply_0, abs_le]; constructor <;> linarith
      | 1 => simp only [PiLp.sub_apply, reflect0Shift_apply_1, sub_zero, abs_le]
             constructor <;> linarith
      | 2 => simp only [PiLp.sub_apply, reflect0Shift_apply_2, sub_zero, abs_le]
             constructor <;> linarith
    have h0 := hcurl_double_zero (x - reflect0Shift L) hy_cl
    have h1 := curl3D_shiftedPullbackA_left hL hA₁_cd hA₁_supp hx
    have h2 := curl3D_shiftedPullbackA_left hL hA₂_cd hA₂_supp hx
    ext k
    have hk := congrFun h0 k
    have hsub_d : ∀ (p q : Fin 3), dirDerivR b3 p (fun z => ΔtA z q) (x - reflect0Shift L) =
        dirDerivR b3 p (fun z => tA₁ z q) (x - reflect0Shift L) -
        dirDerivR b3 p (fun z => tA₂ z q) (x - reflect0Shift L) := fun p q => by
      unfold dirDerivR
      have hfun : (fun z => ΔtA z q) = (fun z => tA₁ z q) - (fun z => tA₂ z q) := rfl
      rw [hfun]
      have hd1 := ((shiftedPullbackA_contDiff (L := L) hA₁_cd q).differentiable
        (by norm_num) (x - reflect0Shift L)).hasFDerivAt
      have hd2 := ((shiftedPullbackA_contDiff (L := L) hA₂_cd q).differentiable
        (by norm_num) (x - reflect0Shift L)).hasFDerivAt
      rw [(hd1.sub hd2).fderiv]; rfl
    have h1k := congrFun h1 k
    have h2k := congrFun h2 k
    fin_cases k <;>
      · simp only [curl3D, Pi.zero_apply, hsub_d] at hk h1k h2k ⊢
        linarith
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

private lemma isakov_rem_q_integral_le {Lbox L' R0 s C : ℝ}
    (hLb : 0 < Lbox) (hLb_le : Lbox ≤ L') (hR0_nn : 0 ≤ R0) (hs_ge1 : 1 ≤ s) (hC : 0 ≤ C)
    {a1 a2 : R3 → ℝ} (ha1 : Continuous a1) (ha2 : Continuous a2)
    (hnn1 : ∀ x, 0 ≤ a1 x) (hnn2 : ∀ x, 0 ≤ a2 x)
    (hL1 : ∫ x in boxSetND e3 Lbox, a1 x ^ 2 ≤ (R0 / s) ^ 2)
    (hL2 : ∫ x in boxSetND e3 Lbox, a2 x ^ 2 ≤ (R0 / s) ^ 2)
    {D : R3 → ℂ} (hD : Continuous D)
    (hDb : ∀ x ∈ boxSetND e3 Lbox, ‖D x‖ ≤ C * (a1 x + a2 x + a1 x * a2 x)) :
    ‖∫ x in boxSetND e3 Lbox, D x‖ ≤ C * (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s := by
  have hs_pos : 0 < s := by linarith only [hs_ge1]
  have hR0_s2 : (R0 / s) * (R0 / s) ≤ R0 ^ 2 / s := by
    have h1 : (R0 / s) * (R0 / s) = (R0 ^ 2 / s) / s := by ring
    rw [h1]; exact div_le_self (div_nonneg (sq_nonneg R0) hs_pos.le) hs_ge1
  have h1 := mfr_box3_L1_le_L2 hLb ha1 hnn1 (div_nonneg hR0_nn hs_pos.le) hL1
  have h2 := mfr_box3_L1_le_L2 hLb ha2 hnn2 (div_nonneg hR0_nn hs_pos.le) hL2
  have h12 := mfr_box3_prod_L1_le_L2 ha1 ha2 hnn1 hnn2
    (div_nonneg hR0_nn hs_pos.le) (div_nonneg hR0_nn hs_pos.le) hL1 hL2
  have hLb32 : Lbox ^ (3 / 2 : ℝ) ≤ L' ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hLb.le hLb_le (by norm_num)
  have ha1_i : IntegrableOn a1 (boxSetND e3 Lbox) volume :=
    integrableOn_boxSetND_of_continuousR e3 Lbox ha1
  have ha2_i : IntegrableOn a2 (boxSetND e3 Lbox) volume :=
    integrableOn_boxSetND_of_continuousR e3 Lbox ha2
  have ha12_i : IntegrableOn (fun x => a1 x * a2 x) (boxSetND e3 Lbox) volume :=
    integrableOn_boxSetND_of_continuousR e3 Lbox (ha1.mul ha2)
  have ha12_s : IntegrableOn (fun x => a1 x + a2 x) (boxSetND e3 Lbox) volume := ha1_i.add ha2_i
  have ha12_all : IntegrableOn (fun x => a1 x + a2 x + a1 x * a2 x)
      (boxSetND e3 Lbox) volume := ha12_s.add ha12_i
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on (integrableOn_boxSetND_of_continuousR e3 Lbox hD.norm)
      (ha12_all.const_mul C) (measurableSet_boxSetND e3 Lbox) hDb).trans ?_)
  rw [integral_const_mul, integral_add ha12_s ha12_i, integral_add ha1_i ha2_i]
  have hsum_le : (∫ x in boxSetND e3 Lbox, a1 x) + (∫ x in boxSetND e3 Lbox, a2 x) +
      (∫ x in boxSetND e3 Lbox, a1 x * a2 x) ≤ (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s := by
    have h1' : ∫ x in boxSetND e3 Lbox, a1 x ≤ L' ^ (3 / 2 : ℝ) * (R0 / s) :=
      h1.trans (mul_le_mul_of_nonneg_right hLb32 (div_nonneg hR0_nn hs_pos.le))
    have h2' : ∫ x in boxSetND e3 Lbox, a2 x ≤ L' ^ (3 / 2 : ℝ) * (R0 / s) :=
      h2.trans (mul_le_mul_of_nonneg_right hLb32 (div_nonneg hR0_nn hs_pos.le))
    have hrw : (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s =
        L' ^ (3 / 2 : ℝ) * (R0 / s) + L' ^ (3 / 2 : ℝ) * (R0 / s) + R0 ^ 2 / s := by ring
    rw [hrw]; linarith only [h1', h2', h12.trans hR0_s2]
  exact (mul_le_mul_of_nonneg_left hsum_le hC).trans_eq (by ring)

/-- **Track D Rung 6 — Headline Theorem 2: Same-`A` Local Partial-Data Electric Potential
Uniqueness (`Γ × Γ`, ZERO `HasMagFourierBound`!):**
For a single compactly supported `C²` magnetic potential `A` satisfying doubled-box smallness,
two continuous compactly supported coercive electric potentials `q₁, q₂` with equal local weak
`H¹(Q_L; ℂ)` magnetic DtN pairings on `Γ × Γ` must be identical on `closedBox3 L`! -/
theorem isakov_partial_data_sameA_electricPot_uniqueness_3D
    {L M_A M_dA M_ddA M_q q_min : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA) (hMq : 0 ≤ M_q)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j))
    (hA_supp : ∀ x, x ∉ boxSetND e3 L → A x = 0)
    (hA_c : Continuous A)
    (hA_b : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    (hdA_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A y j) x| ≤ M_dA)
    (hddA_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A y j)) x| ≤ M_ddA)
    (hsmall : 6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A) * (4 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_supp : ∀ x, x ∉ boxSetND e3 L → q₁ x = 0)
    (hq₂_supp : ∀ x, x ∉ boxSetND e3 L → q₂ x = 0)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc : M_A ^ 2 - q_min < 6 / L ^ 2)
    (heq : HasEqualWeakH1IsakovMagDtN hL hMA hMA hMq hA_c hA_c hA_b hA_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc hcoerc) :
    ∀ x ∈ closedBox3 L, q₁ x = q₂ x := by
  set L' : ℝ := 2 * L
  have hL' : 0 < L' := by positivity
  set tA := shiftedPullbackA L A
  set tq₁ := shiftedEvenQ L q₁
  set tq₂ := shiftedEvenQ L q₂
  have htA_cd := shiftedPullbackA_contDiff (L := L) hA_cd
  have htA_supp := shiftedPullbackA_supp hL hA_c hA_supp
  have htA_c := shiftedPullbackA_continuous (L := L) hA_c
  have htA_b : ∀ y ∈ closedBox3 L', ‖tA y‖ ≤ M_A := fun y _ =>
    shiftedPullbackA_norm_le hL hMA hA_c hA_supp hA_b y
  have hdtA_b : ∀ j k : Fin 3, ∀ y ∈ closedBox3 L',
      |dirDerivR e3 k (fun z => tA z j) y| ≤ M_dA := fun j k y _ =>
    shiftedPullbackA_dirDeriv_le hL hMdA hA_cd hA_supp hdA_b j k y
  have hddtA_b : ∀ j k m : Fin 3, ∀ y ∈ closedBox3 L',
      |dirDerivR e3 m (dirDerivR e3 k (fun z => tA z j)) y| ≤ M_ddA := fun j k m y _ =>
    shiftedPullbackA_dirDeriv2_le hL hMddA hA_cd hA_supp hddA_b j k m y
  have htq₁_c := shiftedEvenQ_continuous (L := L) hq₁_c
  have htq₂_c := shiftedEvenQ_continuous (L := L) hq₂_c
  have htq₁_b : ∀ y ∈ closedBox3 L', |tq₁ y| ≤ M_q := fun y _ =>
    shiftedEvenQ_abs_le hL hMq hq₁_c hq₁_supp hq₁_b y
  have htq₂_b : ∀ y ∈ closedBox3 L', |tq₂ y| ≤ M_q := fun y _ =>
    shiftedEvenQ_abs_le hL hMq hq₂_c hq₂_supp hq₂_b y
  have hbf_zero : ∀ ξ : R3, boxFourier3D L' (fun y => tq₁ y - tq₂ y) (-ξ) = 0 := by
    refine eq_zero_of_eq_zero_on_perp_ne
      (continuous_boxFourier3D_neg L' (htq₁_c.sub htq₂_c)) fun ξ hperp => ?_
    -- Evaluate at `η = -ξ` so `e^{i ⟪-η, y⟫} = e^{i ⟪ξ, y⟫}` matches `boxFourier3D L' _ (-ξ)`!
    set η : R3 := -ξ
    have hη_perp : η 1 ^ 2 + η 2 ^ 2 ≠ 0 := by
      simpa [η, PiLp.neg_apply, neg_sq] using hperp
    set B := isakovMagBasis3D hη_perp
    set b := permBasis3 B
    obtain ⟨hb0, hb1, hb2⟩ := permBasis3_apply B
    have hη0 : ⟪η, B 0⟫ = 0 := inner_xi_isakovMagBasis3D_0 hη_perp
    have hη1 : ⟪η, B 1⟫ = 0 := inner_xi_isakovMagBasis3D_1 hη_perp
    have hB1_0 : B 1 0 = 0 := by rw [isakovMagBasis3D_1, isakovOmega3D_apply_0]
    have hB0_0 : B 0 0 ≠ 0 := by
      rw [isakovMagBasis3D_0]; exact (isakovOsc3D_apply_0_pos hη_perp).ne'
    set μtA : R3 → ℂ := fun y => (⟪tA y, B 0⟫ : ℂ) - Complex.I * (⟪tA y, B 1⟫ : ℂ)
    set ψ₁ : R3 → ℂ := polarCauchy3D (B 0) (B 1) μtA
    set ψ₂ : R3 → ℂ := polarCauchy3D (B 0) (B 1) (fun y => -μtA y)
    have hψ_cancel : ∀ y : R3, ψ₁ y + ψ₂ y = 0 := fun y => by
      dsimp only [ψ₁, ψ₂]; rw [polarCauchy3D_neg]; ring
    obtain ⟨hμ_cd, hμ_supp, hμ_bd, hdμ_bd, hddμ_bd⟩ :=
      mfr_muA_c2_bounds hL' hMA B b htA_cd htA_supp htA_b hdtA_b hddtA_b
    obtain ⟨hψ1_cd, hdψ1_eq, hddψ1_eq⟩ := polarCauchy3D_contDiff2 hL' B b hμ_cd hμ_supp
    obtain ⟨_, _, hψ1_pde⟩ := polarCauchy3D_contDiff1_fderiv_and_pde hL' B
      (hμ_cd.of_le (by norm_num)) hμ_supp
    have hψ2_eq_neg : ψ₂ = -ψ₁ := funext fun y => by
      dsimp only [ψ₁, ψ₂]; exact polarCauchy3D_neg _ _ _ _
    have hψ2_cd : ContDiff ℝ 2 ψ₂ := by rw [hψ2_eq_neg]; exact hψ1_cd.neg
    have hψ2_pde : ∀ y : R3, Complex.I * (dirDeriv B 0 ψ₂ y - Complex.I * dirDeriv B 1 ψ₂ y) =
        -μtA y := fun y => by
      have hd : ∀ j : Fin 3, dirDeriv B j ψ₂ y = -(dirDeriv B j ψ₁ y) := fun j => by
        rw [hψ2_eq_neg]; unfold dirDeriv; rw [fderiv_neg]; rfl
      rw [hd 0, hd 1]; linear_combination -hψ1_pde y
    set M_ψ : ℝ := 2 * Real.sqrt 2 * L' * M_A
    set M_dψ : ℝ := 6 * Real.sqrt 2 * L' * M_dA
    set M_ddψ : ℝ := 54 * Real.sqrt 2 * L' * M_ddA
    set M_div : ℝ := 3 * M_dA
    have hψ1_b : ∀ y ∈ closedBox3 L', ‖ψ₁ y‖ ≤ M_ψ := fun y hy => by
      have h := norm_polarCauchy3D_le (M := Real.sqrt 2 * M_A) hL' (by positivity) B
        hμ_cd.continuous hμ_supp hμ_bd hy
      exact h.trans_eq (by dsimp only [M_ψ]; ring)
    have hψ2_b : ∀ y ∈ closedBox3 L', ‖ψ₂ y‖ ≤ M_ψ := fun y hy => by
      rw [hψ2_eq_neg, Pi.neg_apply, norm_neg]; exact hψ1_b y hy
    have hdψ1_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv b j ψ₁ y‖ ≤ M_dψ := fun j y hy => by
      rw [hdψ1_eq j y]
      have h := norm_polarCauchy3D_le (M := 3 * Real.sqrt 2 * M_dA) hL' (by positivity) B
        ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
          (hμ_cd.continuous_fderiv (by norm_num)))
        (mfr_dirDeriv_vanish_outside_box b (hμ_cd.of_le (by norm_num)) hμ_supp j) (hdμ_bd j) hy
      exact h.trans_eq (by dsimp only [M_dψ]; ring)
    have hdψ2_b : ∀ j : Fin 3, ∀ y ∈ closedBox3 L', ‖dirDeriv b j ψ₂ y‖ ≤ M_dψ := fun j y hy => by
      have hd : dirDeriv b j ψ₂ y = -(dirDeriv b j ψ₁ y) := by
        rw [hψ2_eq_neg]; unfold dirDeriv; rw [fderiv_neg]; rfl
      rw [hd, norm_neg]; exact hdψ1_b j y hy
    have hddψ1_b : ∀ y ∈ closedBox3 L', ‖laplacian ψ₁ y‖ ≤ M_ddψ := fun y hy => by
      rw [laplacian_eq_sum_dirDeriv2 b ψ₁ y]
      have hterm : ∀ j : Fin 3, ‖dirDeriv2 b j ψ₁ y‖ ≤ 18 * Real.sqrt 2 * L' * M_ddA := fun j => by
        rw [show dirDeriv2 b j ψ₁ y = dirDeriv b j (dirDeriv b j ψ₁) y from by
          unfold dirDeriv2 dirDeriv; rw [iteratedFDeriv_two_apply]
          have h1 := ((ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp y
            ((hψ1_cd.fderiv_right (m := 1) (by norm_num)).differentiable
              (by norm_num) y).hasFDerivAt).fderiv
          change (fderiv ℝ (fderiv ℝ ψ₁) y (b j)) (b j) =
            fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℂ (b j)) ∘ fderiv ℝ ψ₁) y (b j)
          rw [h1]; rfl]
        rw [hddψ1_eq j y]
        have hd1 : ContDiff ℝ 1 (dirDeriv b j μtA) :=
          (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp
            (hμ_cd.fderiv_right (m := 1) (by norm_num))
        have h := norm_polarCauchy3D_le (M := 9 * Real.sqrt 2 * M_ddA) hL' (by positivity) B
          ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
            (hd1.continuous_fderiv (by norm_num)))
          (mfr_dirDeriv_vanish_outside_box b hd1
            (mfr_dirDeriv_vanish_outside_box b (hμ_cd.of_le (by norm_num)) hμ_supp j) j)
          (hddμ_bd j) hy
        exact h.trans_eq (by ring)
      calc ‖∑ j : Fin 3, dirDeriv2 b j ψ₁ y‖
          ≤ ∑ _j : Fin 3, 18 * Real.sqrt 2 * L' * M_ddA :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
        _ = M_ddψ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, M_ddψ]; ring
    have hddψ2_b : ∀ y ∈ closedBox3 L', ‖laplacian ψ₂ y‖ ≤ M_ddψ := fun y hy => by
      rw [hψ2_eq_neg, show laplacian (-ψ₁) y = -(laplacian ψ₁ y) from by
        rw [laplacian_eq_sum_dirDeriv2 b, laplacian_eq_sum_dirDeriv2 b, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold dirDeriv2; rw [iteratedFDeriv_neg_apply]; rfl]
      rw [norm_neg]; exact hddψ1_b y hy
    -- Proof by contradiction that `I_q = boxFourier3D L' (tq₁ - tq₂) (-ξ) = 0`:
    set I_q : ℂ := boxFourier3D L' (fun y => tq₁ y - tq₂ y) (-ξ)
    apply norm_le_zero_iff.mp
    by_contra hpos
    push Not at hpos
    set G₁₂ : R3 → ℂ := fun x => ((q₁ x - q₂ x : ℝ) : ℂ) *
      Complex.exp (ψ₁ (x - reflect0Shift L) + ψ₂ (reflect0Lin (x - reflect0Shift L)))
    set G₂₁ : R3 → ℂ := fun x => ((q₁ x - q₂ x : ℝ) : ℂ) *
      Complex.exp (ψ₁ (reflect0Lin (x - reflect0Shift L)) + ψ₂ (x - reflect0Shift L))
    have hRL12 := tendsto_box3_oscillatory_x0_zero (L := L)
      (a := 2 * B 0 0) (mul_ne_zero two_ne_zero hB0_0) η G₁₂
    have hRL21 := tendsto_box3_oscillatory_x0_zero (L := L)
      (a := -(2 * B 0 0)) (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hB0_0)) η G₂₁
    obtain ⟨S_rl1, hS_rl1⟩ := (Metric.tendsto_atTop.mp hRL12) (‖I_q‖ / 8) (by positivity)
    obtain ⟨S_rl2, hS_rl2⟩ := (Metric.tendsto_atTop.mp hRL21) (‖I_q‖ / 8) (by positivity)
    set M_Trem : ℝ := 2 * (‖η‖ + 1) * (M_A + M_dψ)
    set M_pot : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A * M_dψ + M_A ^ 2 + M_q + M_div + M_Trem
    set E_ψ : ℝ := Real.exp M_ψ * Real.exp M_ψ
    set L_tor : ℝ := 2 * L'
    set R0 : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L' * M_pot / Real.pi)
    set C_q : ℝ := (1 + 2 * E_ψ) * (2 * M_q * (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2))
    set s : ℝ := max (max (max 1 (‖η‖ ^ 2 + 1)) (max S_rl1 S_rl2))
      (max (4 * (6 * (M_dψ + M_A) / 2 + M_pot * (L' / Real.pi)) + 1) (8 * C_q / ‖I_q‖ + 1))
    have hs_ge1 : 1 ≤ s :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hs_xi : ‖η‖ ^ 2 + 1 ≤ s :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hs_pos : 0 < s := by linarith
    have hs_rl1 : S_rl1 ≤ s :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hs_rl2 : S_rl2 ≤ s :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hOsc12_lt : ‖∫ x in boxSetND e3 L, G₁₂ x * Complex.exp (Complex.I *
        ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
          (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))‖ < ‖I_q‖ / 8 := by
      simpa [dist_zero_right] using hS_rl1 s hs_rl1
    have hOsc21_lt : ‖∫ x in boxSetND e3 L, G₂₁ x * Complex.exp (Complex.I *
        ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
          -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))‖ < ‖I_q‖ / 8 := by
      simpa [dist_zero_right] using hS_rl2 s hs_rl2
    set β : ℝ := Real.sqrt (s ^ 2 + ‖η‖ ^ 2 / 4)
    have hβ_sq : β ^ 2 = s ^ 2 + ‖η‖ ^ 2 / 4 := Real.sq_sqrt (by positivity)
    have hβ_ge_s : s ≤ β :=
      (Real.sqrt_sq hs_pos.le).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ ‖η‖ ^ 2 / 4 by positivity]))
    have hβ_pos : 0 < β := lt_of_lt_of_le hs_pos hβ_ge_s
    have hβ_sub_s : β - s ≤ ‖η‖ ^ 2 / (8 * s) :=
      isakov_beta_sub_s_le hs_pos hβ_ge_s hβ_sq
    have hs_contr : 6 * (M_dψ + M_A) * (1 / (2 * s)) +
        M_pot * (2 * L' / (2 * Real.pi * s)) ≤ 1 / 4 :=
      isakov_contr_tail_le hs_pos (le_trans (le_max_left _ _) (le_max_right _ _))
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • η + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • η - s • B 0, β • B 1⟩
    have hcdot1 : cdot ζ₁ ζ₁ = 0 := by
      unfold cdot; dsimp only [ζ₁]
      have horth : ⟪-(1 / 2 : ℝ) • η + s • B 0, (-β) • B 1⟫ = 0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          hη1, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]; simp
      have hre_sq : ⟪-(1 / 2 : ℝ) • η + s • B 0, -(1 / 2 : ℝ) • η + s • B 0⟫ = β ^ 2 := by
        rw [real_inner_self_eq_norm_sq, norm_add_sq_real, inner_smul_left, inner_smul_right, hη0,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, B.orthonormal.1 0, mul_one,
          hβ_sq]
        have habs1 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [habs1, abs_of_pos hs_pos]; ring
      have him_sq : ⟪(-β) • B 1, (-β) • B 1⟫ = β ^ 2 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβ_pos,
          B.orthonormal.1 1, mul_one]
      rw [horth, (real_inner_comm _ _).trans horth, hre_sq, him_sq]; simp
    have hcdot2 : cdot ζ₂ ζ₂ = 0 := by
      unfold cdot; dsimp only [ζ₂]
      have horth : ⟪-(1 / 2 : ℝ) • η - s • B 0, β • B 1⟫ = 0 := by
        rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          hη1, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]; simp
      have hre_sq : ⟪-(1 / 2 : ℝ) • η - s • B 0, -(1 / 2 : ℝ) • η - s • B 0⟫ = β ^ 2 := by
        rw [real_inner_self_eq_norm_sq, norm_sub_sq_real, inner_smul_left, inner_smul_right, hη0,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, B.orthonormal.1 0, mul_one,
          hβ_sq]
        have habs1 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [habs1, abs_of_pos hs_pos]; ring
      have him_sq : ⟪β • B 1, β • B 1⟫ = β ^ 2 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hβ_pos,
          B.orthonormal.1 1, mul_one]
      rw [horth, (real_inner_comm _ _).trans horth, hre_sq, him_sq]; simp
    obtain ⟨hTrem1, hTrem2⟩ := isakov_transport_res_le hMA (by dsimp only [M_dψ]; positivity)
      hs_ge1 hβ_ge_s hβ_sub_s hs_xi B hη0 hη1 htA_b htA_b hψ1_pde hψ2_pde hdψ1_b hdψ2_b
    have hdiv : ∀ y ∈ closedBox3 L', |∑ j : Fin 3, dirDerivR e3 j (fun z => tA z j) y| ≤ M_div :=
      fun y hy => (Finset.abs_sum_le_sum_abs _ _).trans (by
        calc ∑ j : Fin 3, |dirDerivR e3 j (fun z => tA z j) y| ≤ ∑ _j : Fin 3, M_dA :=
              Finset.sum_le_sum fun j _ => hdtA_b j j y hy
          _ = M_div := by simp [M_div])
    have hcontr : 6 * (M_dψ + M_A) * (2 * L' + 1 / (2 * s)) +
        M_pot * (2 * L' / (2 * Real.pi * s)) ≤ 3 / 4 :=
      isakov_contr_total_le hL' hs_pos le_rfl le_rfl
        (by
          have hrew : 6 * (M_dψ + M_A) * (2 * L') =
              6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A) * (4 * L) := by
            dsimp only [M_dψ, L']; ring
          rw [hrew]; exact hsmall)
        hs_contr
    have hMdψ_nn : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
    have hMdiv_nn : 0 ≤ M_div := mul_nonneg (by norm_num) hMdA
    have hMψ_nn : 0 ≤ M_ψ := by dsimp only [M_ψ]; positivity
    have hMddψ_nn : 0 ≤ M_ddψ := by dsimp only [M_ddψ]; positivity
    have hEψ_nn : 0 ≤ E_ψ := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hMT_nn : 0 ≤ M_Trem := mul_nonneg
      (mul_nonneg zero_le_two (by linarith only [norm_nonneg η])) (add_nonneg hMA hMdψ_nn)
    obtain ⟨r₁, hr1_bd, hr1S_L2, _, hv1S_H1, B1_S, hB1_tend, hres1⟩ :=
      generalPhase_magFaddeevQuasi3D hL' hMA hMq hMdiv_nn
        hMψ_nn hMdψ_nn hMddψ_nn hMT_nn (by norm_num : |(1 : ℝ)| ≤ 1)
        (fun j => (htA_cd j).of_le (by norm_num)) htA_c htA_b hdiv htq₁_c htq₁_b
        hcdot1 hs_pos (show ζ₁.im = (-β) • b 2 by dsimp only [ζ₁]; rw [hb2])
        (by rw [abs_neg, abs_of_pos hβ_pos]; exact hβ_ge_s)
        hψ1_cd hψ1_b hdψ1_b hddψ1_b hTrem1 hcontr
    obtain ⟨r₂, hr2_bd, hr2S_L2, _, hv2S_H1, B2_S, hB2_tend, hres2⟩ :=
      generalPhase_magFaddeevQuasi3D hL' hMA hMq hMdiv_nn
        hMψ_nn hMdψ_nn hMddψ_nn hMT_nn (by norm_num : |(-1 : ℝ)| ≤ 1)
        (fun j => (htA_cd j).of_le (by norm_num)) htA_c htA_b hdiv htq₂_c htq₂_b
        hcdot2 hs_pos (show ζ₂.im = β • b 2 by dsimp only [ζ₂]; rw [hb2])
        (by rw [abs_of_pos hβ_pos]; exact hβ_ge_s) hψ2_cd hψ2_b hdψ2_b hddψ2_b hTrem2 hcontr
    set W1 : ℝ := 2 * Real.sqrt (2 * Real.exp (Real.sqrt 3 * (L' / 2) * |-β|) ^ 2 *
      Real.exp M_ψ ^ 2 *
      ((1 + 8 * |-β| ^ 2 + 12 * M_dψ ^ 2) *
          (L' ^ 3 + L_tor ^ 3 * (4 * L' * M_pot / (Real.pi * s)) ^ 2) +
        3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2))
    set W2 : ℝ := 2 * Real.sqrt (2 * Real.exp (Real.sqrt 3 * (L' / 2) * |β|) ^ 2 *
      Real.exp M_ψ ^ 2 *
      ((1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) *
          (L' ^ 3 + L_tor ^ 3 * (4 * L' * M_pot / (Real.pi * s)) ^ 2) +
        3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2))
    set M_B : ℝ := (2 * (1 + M_A) ^ 2 + M_q + 1) + (2 * (1 + M_A) ^ 2 + M_q + 1)
    set c0 : ℝ := 2 / magCoercConst L M_A q_min
    have hS_tend : Tendsto (fun S => 2 * M_B * (c0 * B1_S S * W2 + W1 * (c0 * B2_S S) +
        (c0 * B1_S S) * (c0 * B2_S S))) atTop (𝓝 0) := by
      have h1 := ((hB1_tend.const_mul c0).mul_const W2)
      have h2 := (hB2_tend.const_mul c0).const_mul W1
      have h3 := (hB1_tend.const_mul c0).mul (hB2_tend.const_mul c0)
      simpa using ((h1.add h2).add h3).const_mul (2 * M_B)
    obtain ⟨S, hS_ev⟩ := (Metric.tendsto_atTop.mp hS_tend) (‖I_q‖ / 8) (by positivity)
    have hS_err : 2 * M_B * (c0 * B1_S S * W2 + W1 * (c0 * B2_S S) +
        (c0 * B1_S S) * (c0 * B2_S S)) < ‖I_q‖ / 8 := by
      have h := hS_ev S le_rfl; rw [Real.dist_eq, sub_zero] at h
      exact lt_of_le_of_lt (le_abs_self _) h
    set r1S := faddeevRemTrunc b L_tor r₁ S
    set r2S := faddeevRemTrunc b L_tor r₂ S
    set v1S : R3 → ℂ := fun y => cgoPlaneWave ζ₁ y * Complex.exp (ψ₁ y) * (1 + r1S y)
    set v2S : R3 → ℂ := fun y => cgoPlaneWave ζ₂ y * Complex.exp (ψ₂ y) * (1 + r2S y)
    set w2S : R3 → ℂ := fun y => conj (v2S y)
    have hr1S_cd : ContDiff ℝ 2 r1S := (contDiff_faddeevRemTrunc b L_tor r₁ S).of_le (by simp)
    have hr2S_cd : ContDiff ℝ 2 r2S := (contDiff_faddeevRemTrunc b L_tor r₂ S).of_le (by simp)
    have hv1S_cd : ContDiff ℝ 2 v1S :=
      (((contDiff_cgoPlaneWave ζ₁).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ1_cd)).mul
        (contDiff_const.add hr1S_cd)
    have hv2S_cd : ContDiff ℝ 2 v2S :=
      (((contDiff_cgoPlaneWave ζ₂).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ2_cd)).mul
        (contDiff_const.add hr2S_cd)
    have hw2S_cd : ContDiff ℝ 2 w2S := Complex.conjCLE.contDiff.comp hv2S_cd
    have haless := weakMagSchrod_isakov_local_alessandrini_quasimode_3D hL hMA hMA hMq
      (fun j => (hA_cd j).of_le (by norm_num)) (fun j => (hA_cd j).of_le (by norm_num))
      hA_c hA_c hA_b hA_b hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc hcoerc heq
      (oddReflectedFun_contDiff2 L hv1S_cd) (oddReflectedFun_contDiff2 L hw2S_cd)
      (oddReflectedFun_vanishesPosFace0 L v1S) (oddReflectedFun_vanishesPosFace0 L w2S)
    have hodd_lt : ‖∫ x in boxSetND e3 L,
        magAlessIntegrand A A q₁ q₂ (oddReflectedFun L v1S) (oddReflectedFun L w2S) x‖ ≤
        ‖I_q‖ / 8 := by
      have hg_n : ‖embH1Mag L hL (fun x => (oddReflectedFun L v1S x).re)
          (fun x => (oddReflectedFun L v1S x).im)
          ((Complex.reCLM.contDiff.comp (oddReflectedFun_contDiff2 L hv1S_cd)).of_le (by norm_num))
          ((Complex.imCLM.contDiff.comp (oddReflectedFun_contDiff2 L hv1S_cd)).of_le
            (by norm_num))‖ ≤ W1 :=
        (norm_embH1Mag_oddReflectedFun_le hL hv1S_cd).trans
          (mul_le_mul_of_nonneg_left (hv1S_H1 S) zero_le_two)
      have hh_n : ‖embH1Mag L hL (fun x => (oddReflectedFun L w2S x).re)
          (fun x => (oddReflectedFun L w2S x).im)
          ((Complex.reCLM.contDiff.comp (oddReflectedFun_contDiff2 L hw2S_cd)).of_le (by norm_num))
          ((Complex.imCLM.contDiff.comp (oddReflectedFun_contDiff2 L hw2S_cd)).of_le
            (by norm_num))‖ ≤ W2 := by
        refine (norm_embH1Mag_oddReflectedFun_le hL hw2S_cd).trans
          (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        have hpt : ∀ y : R3, ‖w2S y‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j w2S y‖ ^ 2 =
            ‖v2S y‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv e3 j v2S y‖ ^ 2 := fun y => by
          have hdw : ∀ j : Fin 3, dirDeriv e3 j w2S y = conj (dirDeriv e3 j v2S y) := fun j => by
            unfold dirDeriv w2S
            have hfd := Complex.conjCLE.hasFDerivAt.comp y
              ((hv2S_cd.differentiable (by norm_num) y).hasFDerivAt)
            change fderiv ℝ (Complex.conjCLE ∘ v2S) y (e3 j) = _
            rw [hfd.fderiv]; rfl
          simp_rw [hdw, w2S, Complex.norm_conj]
        simp_rw [hpt]; exact hv2S_H1 S
      have hE1_le : (1 / magCoercConst L M_A q_min) *
          Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A 1 q₁ (oddReflectedFun L v1S) x‖ ^ 2) ≤
          c0 * B1_S S := by
        have h1 :=
          oddReflectedFun_L2_residual_le (σ := 1) hL hA_cd hA_c hA_supp hq₁_c hq₁_supp hv1S_cd
        have h2 := h1.trans (mul_le_mul_of_nonneg_left (hres1 S) zero_le_two)
        calc _ ≤ (1 / magCoercConst L M_A q_min) * (2 * B1_S S) :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one (magCoercConst_pos hL hcoerc).le)
          _ = c0 * B1_S S := by dsimp only [c0]; ring
      have hE2_le : (1 / magCoercConst L M_A q_min) *
          Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A 1 q₂ (oddReflectedFun L w2S) x‖ ^ 2) ≤
          c0 * B2_S S := by
        have h1 :=
          oddReflectedFun_L2_residual_le (σ := 1) hL hA_cd hA_c hA_supp hq₂_c hq₂_supp hw2S_cd
        have hconj : Real.sqrt (∫ y in boxSetND e3 L', ‖magSchrodOpC tA 1 tq₂ w2S y‖ ^ 2) =
            Real.sqrt (∫ y in boxSetND e3 L', ‖magSchrodOpC tA (-1) tq₂ v2S y‖ ^ 2) := by
          congr 1; refine setIntegral_congr_fun (measurableSet_boxSetND e3 L') fun y _ => ?_
          change ‖magSchrodOpC tA 1 tq₂ (fun z => conj (v2S z)) y‖ ^ 2 = _
          rw [magSchrodOpC_conj hv2S_cd y, Complex.norm_conj]
        rw [hconj] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left (hres2 S) zero_le_two)
        calc _ ≤ (1 / magCoercConst L M_A q_min) * (2 * B2_S S) :=
              mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one (magCoercConst_pos hL hcoerc).le)
          _ = c0 * B2_S S := by dsimp only [c0]; ring
      have hW1_nn : 0 ≤ W1 := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
      have hE1_nn : 0 ≤ (1 / magCoercConst L M_A q_min) * Real.sqrt
          (∫ x in boxSetND e3 L, ‖magSchrodOpC A 1 q₁ (oddReflectedFun L v1S) x‖ ^ 2) :=
        mul_nonneg (div_nonneg zero_le_one (magCoercConst_pos hL hcoerc).le) (Real.sqrt_nonneg _)
      have hE2_nn : 0 ≤ (1 / magCoercConst L M_A q_min) * Real.sqrt
          (∫ x in boxSetND e3 L, ‖magSchrodOpC A 1 q₂ (oddReflectedFun L w2S) x‖ ^ 2) :=
        mul_nonneg (div_nonneg zero_le_one (magCoercConst_pos hL hcoerc).le) (Real.sqrt_nonneg _)
      have h1 := mul_le_mul hE1_le hh_n (norm_nonneg _) (hE1_nn.trans hE1_le)
      have h2 := mul_le_mul hg_n hE2_le hE2_nn hW1_nn
      have h3 := mul_le_mul hE1_le hE2_le hE2_nn (hE1_nn.trans hE1_le)
      have hMB_nn : 0 ≤ 2 * ((2 * (1 + M_A) ^ 2 + M_q + 1) + (2 * (1 + M_A) ^ 2 + M_q + 1)) := by
        nlinarith only [hMA, hMq]
      exact haless.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3)
        hMB_nn).trans hS_err.le)
    -- L² bounds on `r1S, r2S` on `Q_{L'}` and shifted/reflected on `Q_L`:
    have hLtor_nn : 0 ≤ L_tor := by dsimp only [L_tor]; linarith only [hL']
    have hMpot_nn : 0 ≤ M_pot := by
      dsimp only [M_pot]; nlinarith only [hMddψ_nn, hMdψ_nn, hMdiv_nn, hMA, hMq, hMT_nn]
    have hr1_L2 : ∫ y in boxSetND e3 L', ‖r1S y‖ ^ 2 ≤ (R0 / s) ^ 2 :=
      isakov_L2_r_scale hLtor_nn hL'.le hs_pos le_rfl (norm_nonneg _) hr1_bd (hr1S_L2 S)
    have hr2_L2 : ∫ y in boxSetND e3 L', ‖r2S y‖ ^ 2 ≤ (R0 / s) ^ 2 :=
      isakov_L2_r_scale hLtor_nn hL'.le hs_pos le_rfl (norm_nonneg _) hr2_bd (hr2S_L2 S)
    have hR0_nn : 0 ≤ R0 := mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL'.le) hMpot_nn) Real.pi_pos.le)
    have hrem_q_helper : ∀ (Lbox C : ℝ), 0 < Lbox → Lbox ≤ L' → 0 ≤ C →
        ∀ (a1 a2 : R3 → ℝ), Continuous a1 → Continuous a2 →
          (∀ x, 0 ≤ a1 x) → (∀ x, 0 ≤ a2 x) →
          (∫ x in boxSetND e3 Lbox, a1 x ^ 2 ≤ (R0 / s) ^ 2) →
          (∫ x in boxSetND e3 Lbox, a2 x ^ 2 ≤ (R0 / s) ^ 2) →
          ∀ (D : R3 → ℂ), Continuous D →
            (∀ x ∈ boxSetND e3 Lbox, ‖D x‖ ≤ C * (a1 x + a2 x + a1 x * a2 x)) →
            ‖∫ x in boxSetND e3 Lbox, D x‖ ≤ C * (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s :=
      fun _ _ hLb hLb_le hC _ _ ha1 ha2 hnn1 hnn2 hL1 hL2 _ hD hDb =>
        isakov_rem_q_integral_le hLb hLb_le hR0_nn hs_ge1 hC ha1 ha2 hnn1 hnn2 hL1 hL2 hD hDb
    -- 1) Main doubled-box remainder (`ψ₁ + ψ₂ = 0` so `exp(ψ₁ + ψ₂) = 1`!):
    have hprod_pw : ∀ y : R3, cgoPlaneWave ζ₁ y * cgoPlaneWave ζ₂ y =
        Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ)) := fun y => by
      unfold cgoPlaneWave; rw [← Complex.exp_add]; congr 1
      have hsum_ev : evalR ζ₁ y + evalR ζ₂ y = (⟪ξ, y⟫ : ℂ) := by
        unfold evalR; dsimp only [ζ₁, ζ₂, η]
        simp only [inner_add_left, inner_sub_left, inner_smul_left, neg_smul, inner_neg_left,
          conj_trivial, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_neg]
        push_cast; ring
      linear_combination Complex.I * hsum_ev
    have hmain_sub_le : ‖(∫ y in boxSetND e3 L', magAlessIntegrand tA tA tq₁ tq₂ v1S w2S y) - I_q‖ ≤
        (2 * M_q) * (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s := by
      have hpt : ∀ y : R3, magAlessIntegrand tA tA tq₁ tq₂ v1S w2S y -
          Complex.exp (Complex.I * (⟪-(-ξ), y⟫ : ℂ)) * ((tq₁ y - tq₂ y : ℝ) : ℂ) =
          Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ)) * ((tq₁ y - tq₂ y : ℝ) : ℂ) *
            (r1S y + r2S y + r1S y * r2S y) := fun y => by
        unfold magAlessIntegrand; dsimp only [v1S, w2S, v2S]
        simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
          Finset.sum_const_zero,
          zero_add, neg_neg, Complex.conj_conj]
        have hexp : Complex.exp (ψ₁ y) * Complex.exp (ψ₂ y) = 1 := by
          rw [← Complex.exp_add, hψ_cancel y, Complex.exp_zero]
        linear_combination ((tq₁ y - tq₂ y : ℝ) : ℂ) * Complex.exp (ψ₁ y) * Complex.exp (ψ₂ y) *
          (1 + r1S y) * (1 + r2S y) * hprod_pw y +
          Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ)) * ((tq₁ y - tq₂ y : ℝ) : ℂ) *
          (1 + r1S y) * (1 + r2S y) * hexp
      have hrem_c : Continuous (fun y : R3 => Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ)) *
          ((tq₁ y - tq₂ y : ℝ) : ℂ) * (r1S y + r2S y + r1S y * r2S y)) :=
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp (htq₁_c.sub htq₂_c))).mul
          ((hr1S_cd.continuous.add hr2S_cd.continuous).add
            (hr1S_cd.continuous.mul hr2S_cd.continuous))
      have hIq_c : Continuous (fun y : R3 => Complex.exp (Complex.I * (⟪-(-ξ), y⟫ : ℂ)) *
          ((tq₁ y - tq₂ y : ℝ) : ℂ)) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp (htq₁_c.sub htq₂_c))
      have hma_c : Continuous (magAlessIntegrand tA tA tq₁ tq₂ v1S w2S) := by
        have hrew : magAlessIntegrand tA tA tq₁ tq₂ v1S w2S = fun y =>
            Complex.exp (Complex.I * (⟪-(-ξ), y⟫ : ℂ)) * ((tq₁ y - tq₂ y : ℝ) : ℂ) +
            Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ)) * ((tq₁ y - tq₂ y : ℝ) : ℂ) *
              (r1S y + r2S y + r1S y * r2S y) :=
          funext fun y => eq_add_of_sub_eq' (hpt y)
        rw [hrew]; exact hIq_c.add hrem_c
      have hsub_eq : (∫ y in boxSetND e3 L', magAlessIntegrand tA tA tq₁ tq₂ v1S w2S y) - I_q =
          ∫ y in boxSetND e3 L', Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ)) *
            ((tq₁ y - tq₂ y : ℝ) : ℂ) * (r1S y + r2S y + r1S y * r2S y) := by
        unfold I_q boxFourier3D
        rw [← integral_sub (integrableOn_boxSetND_of_continuousC e3 L' hma_c)
          (integrableOn_boxSetND_of_continuousC e3 L' hIq_c)]
        exact setIntegral_congr_fun (measurableSet_boxSetND e3 L') fun y _ => hpt y
      rw [hsub_eq]
      refine hrem_q_helper L' (2 * M_q) hL' le_rfl (by positivity)
        (fun y => ‖r1S y‖) (fun y => ‖r2S y‖) hr1S_cd.continuous.norm hr2S_cd.continuous.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hr1_L2 hr2_L2 _ hrem_c fun y hy => ?_
      rw [norm_mul, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have hqd : |tq₁ y - tq₂ y| ≤ 2 * M_q := (abs_sub _ _).trans
        (by linarith only [htq₁_b y (boxSetND_subset_closedBox3 L' hy),
          htq₂_b y (boxSetND_subset_closedBox3 L' hy)])
      have hrr : ‖r1S y + r2S y + r1S y * r2S y‖ ≤ ‖r1S y‖ + ‖r2S y‖ + ‖r1S y‖ * ‖r2S y‖ := by
        have h1 := norm_add_le (r1S y + r2S y) (r1S y * r2S y)
        have h2 := norm_add_le (r1S y) (r2S y); rw [norm_mul] at h1; linarith only [h1, h2]
      exact mul_le_mul hqd hrr (norm_nonneg _) (mul_nonneg zero_le_two hMq)
    -- 2) Cross terms `cross12` and `cross21` on `Q_L`:
    obtain ⟨hr1L_L2, hr1R_L2⟩ := isakov_L2_shift_and_reflect_le hL hr1S_cd.continuous.norm hr1_L2
    obtain ⟨hr2L_L2, hr2R_L2⟩ := isakov_L2_shift_and_reflect_le hL hr2S_cd.continuous.norm hr2_L2
    have hsh : Continuous (fun x : R3 => x - reflect0Shift L) := continuous_id.sub continuous_const
    have hrf : Continuous (fun x : R3 => reflect0Lin (x - reflect0Shift L)) :=
      reflect0Lin.continuous.comp hsh
    have hph_c : ∀ a : ℝ, Continuous (fun x : R3 => Complex.exp (Complex.I *
        ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
          a * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))) := fun a =>
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((((continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp hsh)).add
          (continuous_const.mul ((EuclideanSpace.proj 2).continuous.comp hsh))).neg).add
          (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp hsh)))))
    have hG12_c : Continuous G₁₂ :=
      (Complex.continuous_ofReal.comp (hq₁_c.sub hq₂_c)).mul
        (Complex.continuous_exp.comp
          ((hψ1_cd.continuous.comp hsh).add (hψ2_cd.continuous.comp hrf)))
    have hG21_c : Continuous G₂₁ :=
      (Complex.continuous_ofReal.comp (hq₁_c.sub hq₂_c)).mul
        (Complex.continuous_exp.comp
          ((hψ1_cd.continuous.comp hrf).add (hψ2_cd.continuous.comp hsh)))
    set O12 : ℂ := ∫ x in boxSetND e3 L, G₁₂ x * Complex.exp (Complex.I *
      ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
        (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))
    set O21 : ℂ := ∫ x in boxSetND e3 L, G₂₁ x * Complex.exp (Complex.I *
      ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
        -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))
    have hc12_le : ‖(∫ x in boxSetND e3 L, magAlessCross12 L A A q₁ q₂ v1S w2S x) - O12‖ ≤
        (E_ψ * (2 * M_q)) * (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s := by
      have hpt : ∀ x : R3, magAlessCross12 L A A q₁ q₂ v1S w2S x -
          G₁₂ x * Complex.exp (Complex.I *
            ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) =
          G₁₂ x * Complex.exp (Complex.I *
            ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) *
            (r1S (x - reflect0Shift L) + r2S (reflect0Lin (x - reflect0Shift L)) +
              r1S (x - reflect0Shift L) * r2S (reflect0Lin (x - reflect0Shift L))) := fun x => by
        unfold magAlessCross12; dsimp only [v1S, w2S, v2S, G₁₂]
        simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
          Finset.sum_const_zero,
          zero_add, Complex.conj_conj, Complex.exp_add]
        have hpw := cgoPlaneWave_cross12_eq (ξ := η) hB1_0 s β (x - reflect0Shift L)
        have hring : (-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
            2 * s * B 0 0 * (x - reflect0Shift L) 0 : ℝ) =
            -(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              (2 * B 0 0) * s * (x - reflect0Shift L) 0 := by ring
        rw [hring] at hpw
        linear_combination ((q₁ x - q₂ x : ℝ) : ℂ) * Complex.exp (ψ₁ (x - reflect0Shift L)) *
          Complex.exp (ψ₂ (reflect0Lin (x - reflect0Shift L))) *
          (1 + r1S (x - reflect0Shift L)) * (1 + r2S (reflect0Lin (x - reflect0Shift L))) * hpw
      have hD_c : Continuous (fun x => G₁₂ x * Complex.exp (Complex.I *
            ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) *
            (r1S (x - reflect0Shift L) + r2S (reflect0Lin (x - reflect0Shift L)) +
              r1S (x - reflect0Shift L) * r2S (reflect0Lin (x - reflect0Shift L)))) :=
        (hG12_c.mul (hph_c (2 * B 0 0))).mul
          (((hr1S_cd.continuous.comp hsh).add (hr2S_cd.continuous.comp hrf)).add
            ((hr1S_cd.continuous.comp hsh).mul (hr2S_cd.continuous.comp hrf)))
      have hc12_c : Continuous (magAlessCross12 L A A q₁ q₂ v1S w2S) := by
        have hrew : magAlessCross12 L A A q₁ q₂ v1S w2S = fun x =>
            G₁₂ x * Complex.exp (Complex.I *
              ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
                (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) +
            G₁₂ x * Complex.exp (Complex.I *
              ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
                (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) *
              (r1S (x - reflect0Shift L) + r2S (reflect0Lin (x - reflect0Shift L)) +
                r1S (x - reflect0Shift L) * r2S (reflect0Lin (x - reflect0Shift L))) :=
          funext fun x => eq_add_of_sub_eq' (hpt x)
        rw [hrew]; exact (hG12_c.mul (hph_c (2 * B 0 0))).add hD_c
      have hO12_i : IntegrableOn (fun x => G₁₂ x * Complex.exp (Complex.I *
          ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
            (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_of_continuousC e3 L (hG12_c.mul (hph_c (2 * B 0 0)))
      have hsub_eq : (∫ x in boxSetND e3 L, magAlessCross12 L A A q₁ q₂ v1S w2S x) - O12 =
          ∫ x in boxSetND e3 L, G₁₂ x * Complex.exp (Complex.I *
            ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              (2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) *
            (r1S (x - reflect0Shift L) + r2S (reflect0Lin (x - reflect0Shift L)) +
              r1S (x - reflect0Shift L) * r2S (reflect0Lin (x - reflect0Shift L))) := by
        dsimp only [O12]
        rw [← integral_sub (integrableOn_boxSetND_of_continuousC e3 L hc12_c) hO12_i]
        exact setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => hpt x
      rw [hsub_eq]
      refine hrem_q_helper L (E_ψ * (2 * M_q)) hL (by dsimp only [L']; linarith only [hL])
        (mul_nonneg hEψ_nn (mul_nonneg zero_le_two hMq))
        (fun x => ‖r1S (x - reflect0Shift L)‖)
        (fun x => ‖r2S (reflect0Lin (x - reflect0Shift L))‖)
        (hr1S_cd.continuous.norm.comp hsh) (hr2S_cd.continuous.norm.comp hrf)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hr1L_L2 hr2R_L2 _ hD_c fun x hx => ?_
      have hy_cl := boxSetND_subset_closedBox3 L' (leftHalfBox3_subset_double hL ⟨x, hx, rfl⟩)
      have hry_cl := boxSetND_subset_closedBox3 L' (rightHalfBox3_subset_double hL ⟨x, hx, rfl⟩)
      rw [norm_mul, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hG_le : ‖G₁₂ x‖ ≤ E_ψ * (2 * M_q) := by
        dsimp only [G₁₂, E_ψ]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.exp_add, norm_mul,
          Complex.norm_exp, Complex.norm_exp]
        have hqd : |q₁ x - q₂ x| ≤ 2 * M_q := (abs_sub _ _).trans
          (by linarith only [hq₁_b x (boxSetND_subset_closedBox3 L hx),
            hq₂_b x (boxSetND_subset_closedBox3 L hx)])
        have he1 : Real.exp (ψ₁ (x - reflect0Shift L)).re ≤ Real.exp M_ψ :=
          Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ1_b _ hy_cl))
        have he2 : Real.exp (ψ₂ (reflect0Lin (x - reflect0Shift L))).re ≤ Real.exp M_ψ :=
          Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ2_b _ hry_cl))
        calc |q₁ x - q₂ x| * (Real.exp _ * Real.exp _)
            ≤ (2 * M_q) * (Real.exp M_ψ * Real.exp M_ψ) :=
              mul_le_mul hqd (mul_le_mul he1 he2 (Real.exp_nonneg _) (Real.exp_nonneg _))
                (by positivity) (by positivity)
          _ = _ := by ring
      have hrr : ‖r1S (x - reflect0Shift L) + r2S (reflect0Lin (x - reflect0Shift L)) +
          r1S (x - reflect0Shift L) * r2S (reflect0Lin (x - reflect0Shift L))‖ ≤
          ‖r1S (x - reflect0Shift L)‖ + ‖r2S (reflect0Lin (x - reflect0Shift L))‖ +
            ‖r1S (x - reflect0Shift L)‖ * ‖r2S (reflect0Lin (x - reflect0Shift L))‖ := by
        have h1 := norm_add_le (r1S (x - reflect0Shift L) + r2S (reflect0Lin (x - reflect0Shift L)))
          (r1S (x - reflect0Shift L) * r2S (reflect0Lin (x - reflect0Shift L)))
        have h2 := norm_add_le (r1S (x - reflect0Shift L)) (r2S (reflect0Lin (x - reflect0Shift L)))
        rw [norm_mul] at h1; linarith only [h1, h2]
      exact mul_le_mul hG_le hrr (norm_nonneg _) (mul_nonneg hEψ_nn (mul_nonneg zero_le_two hMq))
    have hc21_le : ‖(∫ x in boxSetND e3 L, magAlessCross21 L A A q₁ q₂ v1S w2S x) - O21‖ ≤
        (E_ψ * (2 * M_q)) * (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s := by
      have hpt : ∀ x : R3, magAlessCross21 L A A q₁ q₂ v1S w2S x -
          G₂₁ x * Complex.exp (Complex.I *
            ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) =
          G₂₁ x * Complex.exp (Complex.I *
            ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) *
            (r1S (reflect0Lin (x - reflect0Shift L)) + r2S (x - reflect0Shift L) +
              r1S (reflect0Lin (x - reflect0Shift L)) * r2S (x - reflect0Shift L)) := fun x => by
        unfold magAlessCross21; dsimp only [v1S, w2S, v2S, G₂₁]
        simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
          Finset.sum_const_zero,
          zero_add, Complex.conj_conj, Complex.exp_add]
        have hpw := cgoPlaneWave_cross21_eq (ξ := η) hB1_0 s β (x - reflect0Shift L)
        have hring : (-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) -
            2 * s * B 0 0 * (x - reflect0Shift L) 0 : ℝ) =
            -(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              -(2 * B 0 0) * s * (x - reflect0Shift L) 0 := by ring
        rw [hring] at hpw
        linear_combination ((q₁ x - q₂ x : ℝ) : ℂ) *
          Complex.exp (ψ₁ (reflect0Lin (x - reflect0Shift L))) *
          Complex.exp (ψ₂ (x - reflect0Shift L)) *
          (1 + r1S (reflect0Lin (x - reflect0Shift L))) * (1 + r2S (x - reflect0Shift L)) * hpw
      have hD_c : Continuous (fun x => G₂₁ x * Complex.exp (Complex.I *
            ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) *
            (r1S (reflect0Lin (x - reflect0Shift L)) + r2S (x - reflect0Shift L) +
              r1S (reflect0Lin (x - reflect0Shift L)) * r2S (x - reflect0Shift L))) :=
        (hG21_c.mul (hph_c (-(2 * B 0 0)))).mul
          (((hr1S_cd.continuous.comp hrf).add (hr2S_cd.continuous.comp hsh)).add
            ((hr1S_cd.continuous.comp hrf).mul (hr2S_cd.continuous.comp hsh)))
      have hc21_c : Continuous (magAlessCross21 L A A q₁ q₂ v1S w2S) := by
        have hrew : magAlessCross21 L A A q₁ q₂ v1S w2S = fun x =>
            G₂₁ x * Complex.exp (Complex.I *
              ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
                -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) +
            G₂₁ x * Complex.exp (Complex.I *
              ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
                -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) *
              (r1S (reflect0Lin (x - reflect0Shift L)) + r2S (x - reflect0Shift L) +
                r1S (reflect0Lin (x - reflect0Shift L)) * r2S (x - reflect0Shift L)) :=
          funext fun x => eq_add_of_sub_eq' (hpt x)
        rw [hrew]; exact (hG21_c.mul (hph_c (-(2 * B 0 0)))).add hD_c
      have hO21_i : IntegrableOn (fun x => G₂₁ x * Complex.exp (Complex.I *
          ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
            -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ))) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_of_continuousC e3 L (hG21_c.mul (hph_c (-(2 * B 0 0))))
      have hsub_eq : (∫ x in boxSetND e3 L, magAlessCross21 L A A q₁ q₂ v1S w2S x) - O21 =
          ∫ x in boxSetND e3 L, G₂₁ x * Complex.exp (Complex.I *
            ((-(η 1 * (x - reflect0Shift L) 1 + η 2 * (x - reflect0Shift L) 2) +
              -(2 * B 0 0) * s * (x - reflect0Shift L) 0 : ℝ) : ℂ)) *
            (r1S (reflect0Lin (x - reflect0Shift L)) + r2S (x - reflect0Shift L) +
              r1S (reflect0Lin (x - reflect0Shift L)) * r2S (x - reflect0Shift L)) := by
        dsimp only [O21]
        rw [← integral_sub (integrableOn_boxSetND_of_continuousC e3 L hc21_c) hO21_i]
        exact setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => hpt x
      rw [hsub_eq]
      refine hrem_q_helper L (E_ψ * (2 * M_q)) hL (by dsimp only [L']; linarith only [hL])
        (mul_nonneg hEψ_nn (mul_nonneg zero_le_two hMq))
        (fun x => ‖r1S (reflect0Lin (x - reflect0Shift L))‖)
        (fun x => ‖r2S (x - reflect0Shift L)‖)
        (hr1S_cd.continuous.norm.comp hrf) (hr2S_cd.continuous.norm.comp hsh)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hr1R_L2 hr2L_L2 _ hD_c fun x hx => ?_
      have hy_cl := boxSetND_subset_closedBox3 L' (leftHalfBox3_subset_double hL ⟨x, hx, rfl⟩)
      have hry_cl := boxSetND_subset_closedBox3 L' (rightHalfBox3_subset_double hL ⟨x, hx, rfl⟩)
      rw [norm_mul, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hG_le : ‖G₂₁ x‖ ≤ E_ψ * (2 * M_q) := by
        dsimp only [G₂₁, E_ψ]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.exp_add, norm_mul,
          Complex.norm_exp, Complex.norm_exp]
        have hqd : |q₁ x - q₂ x| ≤ 2 * M_q := (abs_sub _ _).trans
          (by linarith only [hq₁_b x (boxSetND_subset_closedBox3 L hx),
            hq₂_b x (boxSetND_subset_closedBox3 L hx)])
        have he1 : Real.exp (ψ₁ (reflect0Lin (x - reflect0Shift L))).re ≤ Real.exp M_ψ :=
          Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ1_b _ hry_cl))
        have he2 : Real.exp (ψ₂ (x - reflect0Shift L)).re ≤ Real.exp M_ψ :=
          Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ2_b _ hy_cl))
        calc |q₁ x - q₂ x| * (Real.exp _ * Real.exp _)
            ≤ (2 * M_q) * (Real.exp M_ψ * Real.exp M_ψ) :=
              mul_le_mul hqd (mul_le_mul he1 he2 (Real.exp_nonneg _) (Real.exp_nonneg _))
                (by positivity) (by positivity)
          _ = _ := by ring
      have hrr : ‖r1S (reflect0Lin (x - reflect0Shift L)) + r2S (x - reflect0Shift L) +
          r1S (reflect0Lin (x - reflect0Shift L)) * r2S (x - reflect0Shift L)‖ ≤
          ‖r1S (reflect0Lin (x - reflect0Shift L))‖ + ‖r2S (x - reflect0Shift L)‖ +
            ‖r1S (reflect0Lin (x - reflect0Shift L))‖ * ‖r2S (x - reflect0Shift L)‖ := by
        have h1 := norm_add_le (r1S (reflect0Lin (x - reflect0Shift L)) + r2S (x - reflect0Shift L))
          (r1S (reflect0Lin (x - reflect0Shift L)) * r2S (x - reflect0Shift L))
        have h2 := norm_add_le (r1S (reflect0Lin (x - reflect0Shift L))) (r2S (x - reflect0Shift L))
        rw [norm_mul] at h1; linarith only [h1, h2]
      exact mul_le_mul hG_le hrr (norm_nonneg _) (mul_nonneg hEψ_nn (mul_nonneg zero_le_two hMq))
    -- Combine via exact 4-term decomposition: `‖I_q‖ ≤ ‖odd‖ + C_q / s + ‖O12‖ + ‖O21‖ < ‖I_q‖`!
    have hdecomp := oddReflected_magAlessIntegrand_decomp hL hA_c hA_c hA_supp hA_supp
      hq₁_c hq₂_c hq₁_supp hq₂_supp hv1S_cd hw2S_cd
    change ∫ y in boxSetND e3 L', magAlessIntegrand tA tA tq₁ tq₂ v1S w2S y = _ at hdecomp
    have hIq_eq : I_q =
        (∫ x in boxSetND e3 L,
          magAlessIntegrand A A q₁ q₂ (oddReflectedFun L v1S) (oddReflectedFun L w2S) x) -
        ((∫ y in boxSetND e3 L', magAlessIntegrand tA tA tq₁ tq₂ v1S w2S y) - I_q) +
        ((∫ x in boxSetND e3 L, magAlessCross12 L A A q₁ q₂ v1S w2S x) - O12) + O12 +
        ((∫ x in boxSetND e3 L, magAlessCross21 L A A q₁ q₂ v1S w2S x) - O21) + O21 := by
      linear_combination hdecomp
    have hIq_le : ‖I_q‖ ≤ ‖I_q‖ / 8 + C_q / s + ‖O12‖ + ‖O21‖ := by
      nth_rw 1 [hIq_eq]
      refine isakov_norm_6_sub_add4_le.trans ?_
      have hCq_sum : (2 * M_q) * (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s +
          (E_ψ * (2 * M_q)) * (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s +
          (E_ψ * (2 * M_q)) * (2 * L' ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) / s = C_q / s := by
        dsimp only [C_q]; ring
      linarith only [hodd_lt, hmain_sub_le, hc12_le, hc21_le, hCq_sum]
    have hs_big : 8 * C_q / ‖I_q‖ + 1 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
    have hCq_lt : C_q / s < ‖I_q‖ / 8 := by
      rw [div_lt_iff₀ hs_pos]
      have h1 := mul_le_mul_of_nonneg_right hs_big
        (div_nonneg (norm_nonneg I_q) (by norm_num : (0 : ℝ) ≤ 8))
      have hrw : (8 * C_q / ‖I_q‖ + 1) * (‖I_q‖ / 8) = C_q + ‖I_q‖ / 8 := by
        field_simp [hpos.ne']
      rw [hrw] at h1; linarith only [h1, hpos]
    linarith only [hIq_le, hCq_lt, hOsc12_lt, hOsc21_lt, hpos]
  have htq_eq : ∀ y ∈ closedBox3 L', tq₁ y - tq₂ y = 0 :=
    eq_zero_on_closedBox3_of_boxFourier_eq_zero hL' (htq₁_c.sub htq₂_c) hbf_zero
  intro x hx
  have hy_cl : x - reflect0Shift L ∈ closedBox3 L' := by
    refine isakov_mem_closedBox3_of_abs_le fun i => ?_
    have hi := isakov_mem_closedBox3_coord hx i
    match i with
    | 0 => simp only [PiLp.sub_apply, reflect0Shift_apply_0, abs_le, L']; constructor <;> linarith
    | 1 => simp only [PiLp.sub_apply, reflect0Shift_apply_1, sub_zero, abs_le, L']
           constructor <;> linarith
    | 2 => simp only [PiLp.sub_apply, reflect0Shift_apply_2, sub_zero, abs_le, L']
           constructor <;> linarith
  have hy0 : (x - reflect0Shift L) 0 ≤ 0 := by
    have h0 := (isakov_mem_closedBox3_coord hx 0).2; simp [reflect0Shift_apply_0]; linarith
  have hdiff := htq_eq (x - reflect0Shift L) hy_cl
  dsimp only [tq₁, tq₂] at hdiff
  rw [shiftedEvenQ_eq_left hL hq₁_c hq₁_supp hy0, shiftedEvenQ_eq_left hL hq₂_c hq₂_supp hy0,
    sub_add_cancel] at hdiff
  linarith

/-- **Track D Rung 6 — Grand Capstone Theorem: Full Local Partial-Data Nonlinear 3D Magnetic
Schrödinger Uniqueness (`Γ × Γ`, ZERO `HasMagFourierBound`!):**
Given ONLY equal local weak `H¹(Q_L; ℂ)` nonlinear magnetic DtN pairings on `Γ × Γ` (with zero
Dirichlet input AND zero Neumann measurement on the inaccessible flat face `Γ₀ = {x 0 = L / 2}`),
for compactly supported `C²` magnetic potentials `(A₁, A₂)` satisfying doubled-box smallness and
continuous compactly supported coercive electric potentials `(q₁, q₂)`:
1. **`∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x`** (full magnetic field `B = ∇ × A`!),
2. **`∀ x ∈ closedBox3 L, q₁ x = q₂ x`** (full electric potential `q`!),
3. **`∃ φ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧ ∀ x, A₂ x = A₁ x + ∇φ x`** (`U(1)` gauge)! -/
theorem isakov_partial_data_full_magSchrod_uniqueness_3D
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
    (hsmall1 : 6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A1) * (4 * L) < 1 / 2)
    (hsmall2 : 6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A2) * (4 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_supp : ∀ x, x ∉ boxSetND e3 L → q₁ x = 0)
    (hq₂_supp : ∀ x, x ∉ boxSetND e3 L → q₂ x = 0)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : HasEqualWeakH1IsakovMagDtN hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2) :
    (∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x) ∧
    (∀ x ∈ closedBox3 L, q₁ x = q₂ x) ∧
    (∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) := by
  obtain ⟨hcurl_eq, hgauge⟩ := isakov_partial_data_magField_recovery_3D hL hMA1 hMA2 hMdA hMddA hMq
    hA₁_cd hA₂_cd hA₁_supp hA₂_supp hA₁_c hA₂_c hA₁_b hA₂_b hdA₁_b hdA₂_b
    hddA₁_b hddA₂_b hsmall1 hsmall2 hq₁_c hq₂_c hq₁_supp hq₂_supp
    hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 heq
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
  have heq_sameA : HasEqualWeakH1IsakovMagDtN hL hMA1 hMA1 hMq hA₁_c hA₁_c hA₁_b hA₁_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc1 := by
    intro w₁ w₂ hw₁ hw₂ hv₁ hv₂
    have h1 := heq w₁ w₂ hw₁ hw₂ hv₁ hv₂
    have h2 := weakMagSchrodDtN_eq_of_curl_eq hL hMA1 hMA2 hMq hA₁_cd hA₂_cd hA₁_c hA₂_c
      hA₁_b hA₂_b hA_eq_out hcurl_eq hq₂_c hq₂_b hq₂_m hcoerc1 hcoerc2
      (Complex.reCLM.contDiff.comp hw₁) (Complex.imCLM.contDiff.comp hw₁)
      (Complex.reCLM.contDiff.comp hw₂) (Complex.imCLM.contDiff.comp hw₂)
    exact h1.trans h2
  have hq_eq := isakov_partial_data_sameA_electricPot_uniqueness_3D hL hMA1 hMdA hMddA hMq
    hA₁_cd hA₁_supp hA₁_c hA₁_b hdA₁_b hddA₁_b hsmall1
    hq₁_c hq₂_c hq₁_supp hq₂_supp hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 heq_sameA
  exact ⟨hcurl_eq, hq_eq, hgauge⟩

end IsakovPartialDataMagUniqueness3D


/-! ## Section 5: Explicit Non-Vacuous Local Partial-Data Witness (`Γ × Γ`) -/

section ConcreteIsakovPartialDataMagWitness3D

/-- **Explicit Non-Vacuous Local Partial-Data Witness on `Q₁` (`Γ × Γ`):**
Constructs a concrete compactly supported `C^∞` magnetic potential `A₁ = c • witnessRotPot0` with
**NONZERO magnetic field** (`curl3D A₁ 0 ≠ 0`) satisfying EVERY hypothesis of
`isakov_partial_data_full_magSchrod_uniqueness_3D` on `Q₁` (with ZERO `HasMagFourierBound`), and
proves BOTH:
1. **Local partial-data magnetic-field separation on `Γ × Γ`:** there exist `C²` complex traces
   `w₁, w₂` vanishing identically on the inaccessible face `Γ₀ = {x 0 = 1 / 2}` separating
   `weakMagSchrodDtN (A₁, 0)` from `weakMagSchrodDtN (0, 0)`!
2. **Local partial-data electric-potential separation at nonzero magnetic field on `Γ × Γ`:**
   there exist `C²` complex traces `w₁, w₂` vanishing identically on `Γ₀ = {x 0 = 1 / 2}` separating
   `weakMagSchrodDtN (A₁, 0)` from `weakMagSchrodDtN (A₁, witnessBump3D)`! -/
theorem concrete_isakov_partial_data_mag_witness_3D :
    ∃ (A₁ : R3 → EuclideanSpace ℝ (Fin 3)) (M_A M_dA M_ddA : ℝ)
      (hMA : 0 ≤ M_A) (_hMdA : 0 ≤ M_dA) (_hMddA : 0 ≤ M_ddA)
      (_hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
      (_hA₁_supp : ∀ x, x ∉ boxSetND e3 1 → A₁ x = 0)
      (hA₁_c : Continuous A₁)
      (hA₁_b : ∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ M_A)
      (_hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 1, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA)
      (_hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 1,
        |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA)
      (_hsmall : 6 * (6 * Real.sqrt 2 * (2 * 1) * M_dA + M_A) * (4 * 1) < 1 / 2)
      (hcoerc : M_A ^ 2 - 0 < 6 / (1 : ℝ) ^ 2),
      curl3D A₁ 0 ≠ 0 ∧
      (¬ HasEqualWeakH1IsakovMagDtN (by norm_num : (0 : ℝ) < 1) hMA le_rfl
          (by norm_num : (0 : ℝ) ≤ 1) hA₁_c (A₂ := fun _ => 0) continuous_const hA₁_b
          (fun _ _ => by simp) (q₁ := fun _ => 0) (q₂ := fun _ => 0)
          continuous_const continuous_const (fun _ _ => by norm_num) (fun _ _ => by norm_num)
          (q_min := 0) (fun _ _ => le_rfl) (fun _ _ => le_rfl) hcoerc (by norm_num)) ∧
      (¬ HasEqualWeakH1IsakovMagDtN (by norm_num : (0 : ℝ) < 1) hMA hMA
          (by norm_num : (0 : ℝ) ≤ 1) hA₁_c hA₁_c hA₁_b hA₁_b
          (q₁ := fun _ => 0) continuous_const witnessBump3D_contDiff.continuous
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
              (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num))
          (q_min := 0) (fun _ _ => le_rfl)
          (fun x _ => by
            unfold witnessBump3D
            exact mul_nonneg (mul_nonneg witnessBump1D.nonneg witnessBump1D.nonneg)
              witnessBump1D.nonneg)
          hcoerc hcoerc) := by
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
  set K1 : ℝ := 24 * (12 * Real.sqrt 2 * M_d0 + M_norm0)
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  set c : ℝ := min (1 / (M_norm0 + 1)) (1 / (4 * K1))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  let A₁ : R3 → EuclideanSpace ℝ (Fin 3) := fun x => c • witnessRotPot0 x
  set M_A : ℝ := c * M_norm0
  set M_dA : ℝ := c * M_d0
  set M_ddA : ℝ := c * M_dd0
  have hMA : 0 ≤ M_A := by dsimp only [M_A]; positivity
  have hMdA : 0 ≤ M_dA := by dsimp only [M_dA]; positivity
  have hMddA : 0 ≤ M_ddA := by dsimp only [M_ddA]; positivity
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
        have hcd : ContDiff ℝ 1 (fun y : R3 => witnessRotPot0 y j) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp witnessRotPot0_contDiff).of_le (by simp)
        have hd := (hcd.differentiable (by norm_num) x).hasFDerivAt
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
        have hcd : ContDiff ℝ 1 (fun z : R3 => witnessRotPot0 z j) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp witnessRotPot0_contDiff).of_le (by simp)
        have hd := (hcd.differentiable (by norm_num) y).hasFDerivAt
        rw [(hd.const_mul c).fderiv]; simp
      rw [h1]
      have hj : ContDiff ℝ (⊤ : ℕ∞) (fun z : R3 => witnessRotPot0 z j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp witnessRotPot0_contDiff
      have hjk : ContDiff ℝ (⊤ : ℕ∞) (dirDerivR e3 k (fun z => witnessRotPot0 z j)) :=
        (ContinuousLinearMap.apply ℝ ℝ (e3 k)).contDiff.comp
          (hj.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
      have hd := (hjk.differentiable (by simp) x).hasFDerivAt
      change (fderiv ℝ (fun y => c * dirDerivR e3 k (fun z => witnessRotPot0 z j) y) x) (e3 m) = _
      rw [(hd.const_mul c).fderiv]; simp [dirDerivR]
    rw [hsm, abs_mul, abs_of_pos hc_pos]
    have hsup : Cdd0 j k m ≤ M_dd0 :=
      (Finset.le_sup' (f := fun p : Fin 3 × Fin 3 × Fin 3 => Cdd0 p.1 p.2.1 p.2.2)
        (Finset.mem_univ (j, k, m))).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left ((hCdd0 j k m x hx).trans hsup) hc_pos.le
  have hsmall : 6 * (6 * Real.sqrt 2 * (2 * 1) * M_dA + M_A) * (4 * 1) < 1 / 2 := by
    have hc1 : c ≤ 1 / (4 * K1) := min_le_right _ _
    have heq : 6 * (6 * Real.sqrt 2 * (2 * 1) * M_dA + M_A) * (4 * 1) = c * K1 := by
      dsimp only [M_dA, M_A, K1]; ring
    rw [heq]
    calc c * K1 ≤ (1 / (4 * K1)) * K1 := mul_le_mul_of_nonneg_right hc1 hK1_pos.le
      _ = 1 / 4 := by field_simp [hK1_pos.ne']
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
        have hcd : ContDiff ℝ 1 (fun y : R3 => witnessRotPot0 y q) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) q).contDiff.comp witnessRotPot0_contDiff).of_le (by simp)
        have hd := (hcd.differentiable (by norm_num) 0).hasFDerivAt
        rw [(hd.const_mul c).fderiv]; simp
      rw [hdd 0 1, hdd 1 0]; ring
    rw [hsmul, witnessRotPot0_curl_zero] at h2
    simp only [Pi.zero_apply] at h2; linarith
  have h0_mem : (0 : R3) ∈ closedBox3 1 :=
    boxSetND_subset_closedBox3 1 (fun j => by simp; norm_num)
  have hwb_supp : ∀ x, x ∉ boxSetND e3 1 → witnessBump3D x = 0 := fun x hx => by
    apply witnessBump3D_eq_zero_of_outside
    intro ⟨h0, h1, h2⟩; apply hx; intro j
    have hc : ⟪e3 j, x⟫ = x j := by simp [e3, EuclideanSpace.inner_single_left]
    rw [hc]
    match j with
    | 0 => exact ⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩
    | 1 => exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    | 2 => exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
  refine ⟨A₁, M_A, M_dA, M_ddA, hMA, hMdA, hMddA, hA₁_cd, hA₁_supp, hA₁_c, hA₁_b,
    hdA₁_b, hddA₁_b, hsmall, hcoerc, hcurl_ne, ?_, ?_⟩
  · intro heq
    have hcurl_eq := (isakov_partial_data_magField_recovery_3D (by norm_num : (0 : ℝ) < 1)
      hMA le_rfl hMdA hMddA (by norm_num : (0 : ℝ) ≤ 1)
      hA₁_cd (fun _ => contDiff_const) hA₁_supp (fun _ _ => rfl) hA₁_c continuous_const
      hA₁_b (fun _ _ => by simp) hdA₁_b
      (fun _ _ _ _ => by unfold dirDerivR; rw [fderiv_const_apply]; simp [hMdA])
      hddA₁_b
      (fun j k m x _ => by
        have h0 : (fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3)) j) = fun _ => (0 : ℝ) := rfl
        rw [h0]
        have h1 : dirDerivR e3 k (fun _ : R3 => (0 : ℝ)) = fun _ => 0 := funext fun _ => by
          unfold dirDerivR; rw [fderiv_const_apply]; rfl
        rw [h1]; unfold dirDerivR; rw [fderiv_const_apply]; simp [hMddA])
      hsmall (by
        have h1 : 6 * (6 * Real.sqrt 2 * (2 * 1) * M_dA + 0) * (4 * 1) ≤
            6 * (6 * Real.sqrt 2 * (2 * 1) * M_dA + M_A) * (4 * 1) := by linarith
        linarith)
      continuous_const continuous_const (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) hcoerc (by norm_num) heq).1 0 h0_mem
    have hcurl0 : curl3D (fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3))) 0 = 0 := by
      ext k; fin_cases k <;> simp [curl3D, dirDerivR, fderiv_const_apply]
    exact hcurl_ne (hcurl_eq.trans hcurl0)
  · intro heq
    have hq_eq := (isakov_partial_data_full_magSchrod_uniqueness_3D (by norm_num : (0 : ℝ) < 1)
      hMA hMA hMdA hMddA (by norm_num : (0 : ℝ) ≤ 1)
      hA₁_cd hA₁_cd hA₁_supp hA₁_supp hA₁_c hA₁_c hA₁_b hA₁_b hdA₁_b hdA₁_b
      hddA₁_b hddA₁_b hsmall hsmall
      continuous_const witnessBump3D_contDiff.continuous (fun _ _ => rfl) hwb_supp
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
          (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num))
      (fun _ _ => le_rfl)
      (fun x _ => by
        unfold witnessBump3D
        exact mul_nonneg (mul_nonneg witnessBump1D.nonneg witnessBump1D.nonneg)
          witnessBump1D.nonneg)
      hcoerc hcoerc heq).2.1 0 h0_mem
    have hb0 : witnessBump1D 0 = 1 := witnessBump1D.one_of_mem_closedBall (by simp [witnessBump1D])
    have hw0 : witnessBump3D 0 = 1 := by
      unfold witnessBump3D; simp only [PiLp.zero_apply, hb0]; norm_num
    linarith

end ConcreteIsakovPartialDataMagWitness3D

end MathlibExt.Analysis.Scattering.PartialDataNonlinearMagneticCalderon3D
