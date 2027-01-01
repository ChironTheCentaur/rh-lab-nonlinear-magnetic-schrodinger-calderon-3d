/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module
public import Mathlib
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace NonlinearMagneticSchrodingerCalderon3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace
/-!
# Nonlinear 3D magnetic Schrödinger Calderón problem: compared statements

All recovery and stability statements below require continuous real-valued electric potentials
`q_i` (in addition to the bounds and coercivity), componentwise `C²` magnetic potentials, and the
explicit smallness inequalities stated in each theorem. Gauge conclusions are existence statements
for a `C²` boundary-vanishing gauge `φ`. The witnesses guarantee componentwise `C²` magnetic
potentials and continuous electric potentials with the stated bounds on the closed cube.
-/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0
noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)
noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u
def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }
def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }
noncomputable def closedBox3 (L : ℝ) : Set R3 :=
  boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))
noncomputable def dirDerivR (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    (f : R3 → ℝ) (x : R3) : ℝ :=
  fderiv ℝ f x (b j)
noncomputable def curl3D (A : R3 → R3) (x : R3) : Fin 3 → ℝ
  | 0 => dirDerivR b3 1 (fun y => A y 2) x - dirDerivR b3 2 (fun y => A y 1) x
  | 1 => dirDerivR b3 2 (fun y => A y 0) x - dirDerivR b3 0 (fun y => A y 2) x
  | 2 => dirDerivR b3 0 (fun y => A y 1) x - dirDerivR b3 1 (fun y => A y 0) x
noncomputable def h1BoxNormSmooth (L : ℝ) (g : R3 → ℝ) : ℝ :=
  Real.sqrt ((∫ x in boxSetND b3 L, (g x) ^ 2) +
    (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec g x i) ^ 2))
noncomputable def h1ValVec {L : ℝ} (U : H1Ambient L) (x : R3) : ℝ :=
  (U x : EuclideanSpace ℝ (Fin 4)) 0
noncomputable def h1GradVec {L : ℝ} (U : H1Ambient L) (x : R3) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) j.succ)
noncomputable def magCovRe {L : ℝ} (A : R3 → R3) (U_r U_i : H1Ambient L) (x : R3) : R3 :=
  h1GradVec U_i x + h1ValVec U_r x • A x
noncomputable def magCovIm {L : ℝ} (A : R3 → R3) (U_r U_i : H1Ambient L) (x : R3) : R3 :=
  -h1GradVec U_r x + h1ValVec U_i x • A x
noncomputable def magSchrodBilin (L : ℝ) (A : R3 → R3) (q : R3 → ℝ)
    (U_r U_i V_r V_i : H1Ambient L) : ℝ :=
  (∫ x, ⟪magCovRe A U_r U_i x, magCovRe A V_r V_i x⟫ ∂(μBox3 L)) +
  (∫ x, ⟪magCovIm A U_r U_i x, magCovIm A V_r V_i x⟫ ∂(μBox3 L)) +
  (∫ x, h1ValVec U_r x * (q x * h1ValVec V_r x) ∂(μBox3 L)) +
  (∫ x, h1ValVec U_i x * (q x * h1ValVec V_i x) ∂(μBox3 L))
def IsWeakMagSchrodSol (L : ℝ) (A : R3 → R3) (q : R3 → ℝ) (U_r U_i : H1Ambient L) : Prop :=
  U_r ∈ H1Box3 L ∧ U_i ∈ H1Box3 L ∧
    ∀ E_r E_i : H1Ambient L, E_r ∈ H10Box3 L → E_i ∈ H10Box3 L →
      magSchrodBilin L A q U_r U_i E_r E_i = 0
noncomputable def h1CNorm {L : ℝ} (G_r G_i : H1Ambient L) : ℝ :=
  Real.sqrt (‖G_r‖ ^ 2 + ‖G_i‖ ^ 2)
def HasEqualWeakH1MagDtN (L : ℝ) (A₁ A₂ : R3 → R3) (q₁ q₂ : R3 → ℝ) : Prop :=
  ∀ G_r G_i H_r H_i U1_r U1_i U2_r U2_i : H1Ambient L,
    G_r ∈ H1Box3 L → G_i ∈ H1Box3 L → H_r ∈ H1Box3 L → H_i ∈ H1Box3 L →
    IsWeakMagSchrodSol L A₁ q₁ U1_r U1_i → U1_r - G_r ∈ H10Box3 L → U1_i - G_i ∈ H10Box3 L →
    IsWeakMagSchrodSol L A₂ q₂ U2_r U2_i → U2_r - G_r ∈ H10Box3 L → U2_i - G_i ∈ H10Box3 L →
    magSchrodBilin L A₁ q₁ U1_r U1_i H_r H_i = magSchrodBilin L A₂ q₂ U2_r U2_i H_r H_i
def HasWeakH1MagDtNClose (L : ℝ) (A₁ A₂ : R3 → R3) (q₁ q₂ : R3 → ℝ) (δ : ℝ) : Prop :=
  ∀ G_r G_i H_r H_i U1_r U1_i U2_r U2_i : H1Ambient L,
    G_r ∈ H1Box3 L → G_i ∈ H1Box3 L → H_r ∈ H1Box3 L → H_i ∈ H1Box3 L →
    IsWeakMagSchrodSol L A₁ q₁ U1_r U1_i → U1_r - G_r ∈ H10Box3 L → U1_i - G_i ∈ H10Box3 L →
    IsWeakMagSchrodSol L A₂ q₂ U2_r U2_i → U2_r - G_r ∈ H10Box3 L → U2_i - G_i ∈ H10Box3 L →
    |magSchrodBilin L A₁ q₁ U1_r U1_i H_r H_i - magSchrodBilin L A₂ q₂ U2_r U2_i H_r H_i| ≤
      δ * h1CNorm G_r G_i * h1CNorm H_r H_i
def shiftedFreq (L : ℝ) (n : Fin 3 → ℤ) (j : Fin 3) : ℝ :=
  (2 * Real.pi / L) * ((n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0)
noncomputable def shiftedMode (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) (x : R3) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, ((shiftedFreq L n j * ⟪b j, x⟫ : ℝ) : ℂ))
noncomputable def magPotTruncM (b : OrthonormalBasis (Fin 3) ℝ R3) (L_tor : ℝ)
    (aHat : Fin 3 → (Fin 3 → ℤ) → ℂ) (M : Finset (Fin 3 → ℤ)) (j : Fin 3) (x : R3) : ℂ :=
  ∑ n ∈ M, aHat j n * shiftedMode b L_tor n x
def HasMagFourierBound (L : ℝ) (A : R3 → R3) (ε_A : ℝ) : Prop :=
  ∀ b : OrthonormalBasis (Fin 3) ℝ R3,
    ∃ aHat : Fin 3 → (Fin 3 → ℤ) → ℂ,
      (∀ M : Finset (Fin 3 → ℤ),
        ∑ n ∈ M, (1 + (∑ k : Fin 3, |shiftedFreq (2 * L) n k|) +
            (∑ k : Fin 3, shiftedFreq (2 * L) n k ^ 2)) * (∑ j : Fin 3, ‖aHat j n‖) ≤ ε_A) ∧
      (∀ ε > 0, ∃ M₀ : Finset (Fin 3 → ℤ), ∀ M : Finset (Fin 3 → ℤ), M₀ ⊆ M →
        ∀ j : Fin 3, ∀ x ∈ boxSetND b3 L,
          ‖(⟪b j, A x⟫ : ℂ) - magPotTruncM b (2 * L) aHat M j x‖ ≤ ε)
def VanishesPosFace0 (L : ℝ) (g_re g_im : R3 → ℝ) : Prop :=
  ∀ x : R3, x 0 = L / 2 → g_re x = 0 ∧ g_im x = 0
def HasEqualWeakH1IsakovMagDtN (L : ℝ) (A₁ A₂ : R3 → R3) (q₁ q₂ : R3 → ℝ) : Prop :=
  ∀ (g_re g_im h_re h_im : R3 → ℝ),
    ContDiff ℝ 2 g_re → ContDiff ℝ 2 g_im → ContDiff ℝ 2 h_re → ContDiff ℝ 2 h_im →
    VanishesPosFace0 L g_re g_im → VanishesPosFace0 L h_re h_im →
    ∀ Gr Gi Hr Hi U₁r U₁i U₂r U₂i : H1Ambient L,
      IsH1Jet L g_re Gr → IsH1Jet L g_im Gi → IsH1Jet L h_re Hr → IsH1Jet L h_im Hi →
      IsWeakMagSchrodSol L A₁ q₁ U₁r U₁i → U₁r - Gr ∈ H10Box3 L → U₁i - Gi ∈ H10Box3 L →
      IsWeakMagSchrodSol L A₂ q₂ U₂r U₂i → U₂r - Gr ∈ H10Box3 L → U₂i - Gi ∈ H10Box3 L →
      magSchrodBilin L A₁ q₁ U₁r U₁i Hr Hi = magSchrodBilin L A₂ q₂ U₂r U₂i Hr Hi
/-- Magnetic-field recovery and existence of a boundary-vanishing gauge (full data).

Hypotheses: `0 < L`; `A₁, A₂` are componentwise `C²`, continuous, and vanish at every point outside
`boxSetND b3 L`; on `closedBox3 L` they satisfy `‖A_i‖ ≤ M_Ai`, first-derivative bounds `M_dA`,
second-derivative bounds `M_ddA`, and the smallness inequalities
`6 * (6 * √2 * L * M_dA + M_Ai) * (2 * L) < 1 / 2`; `q₁, q₂` are continuous real-valued with
`|q_i| ≤ M_q` and `q_min ≤ q_i` on `closedBox3 L`; coercivity `M_Ai ^ 2 - q_min < 6 / L ^ 2`; and the
weak `H¹` magnetic DtN pairings agree (`HasEqualWeakH1MagDtN`). No equal-curl hypothesis is assumed.

Conclusion: `curl3D A₁ = curl3D A₂` on `closedBox3 L`, and there EXISTS a `C²` function `φ` vanishing on
the boundary faces of the cube with `A₂ = A₁ + ∇φ` everywhere. This is an existence statement only;
no formula or construction for `φ` is part of the statement. -/
theorem nonlinear_magField_recovery_3d {L M_A1 M_A2 M_dA M_ddA M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → R3}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_supp : ∀ x, x ∉ boxSetND b3 L → A₁ x = 0)
    (hA₂_supp : ∀ x, x ∉ boxSetND b3 L → A₂ x = 0)
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 m (dirDerivR b3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 m (dirDerivR b3 k (fun y => A₂ y j)) x| ≤ M_ddA)
    (hsmall1 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A1) * (2 * L) < 1 / 2)
    (hsmall2 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A2) * (2 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : HasEqualWeakH1MagDtN L A₁ A₂ q₁ q₂) :
    (∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x) ∧
    (∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) := by sorry
/-- Joint recovery of the magnetic field and the electric potential (full data).

Hypotheses: all hypotheses of `nonlinear_magField_recovery_3d` (componentwise `C²`, continuous,
compactly supported `A_i` with bounds `M_Ai`, `M_dA`, `M_ddA` and the smallness inequalities
`6 * (6 * √2 * L * M_dA + M_Ai) * (2 * L) < 1 / 2`; continuous real `q_i` with `|q_i| ≤ M_q`,
`q_min ≤ q_i` on `closedBox3 L`; coercivity `M_Ai ^ 2 - q_min < 6 / L ^ 2`; equal weak `H¹` magnetic
DtN pairings), PLUS the weighted Fourier bound `HasMagFourierBound L A₁ ε_A` with `0 ≤ ε_A` AND the
separate smallness inequality `2 * ((√2 * (2 * L) / π) * ε_A + 3 * M_A1) * (2 * L) < 1 / 2` linking
`ε_A` and the amplitude bound `M_A1`. A finite Fourier bound alone is not sufficient.

Conclusion: `curl3D A₁ = curl3D A₂` and `q₁ = q₂` on `closedBox3 L`, and there EXISTS a `C²` function
`φ` vanishing on the boundary faces of the cube with `A₂ = A₁ + ∇φ` (existence only; no formula for
`φ` is part of the statement). -/
theorem nonlinear_full_magSchrod_uniqueness_3d {L M_A1 M_A2 M_dA M_ddA M_q q_min ε_A : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA)
    (hMq : 0 ≤ M_q) (hεA : 0 ≤ ε_A)
    {A₁ A₂ : R3 → R3}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_supp : ∀ x, x ∉ boxSetND b3 L → A₁ x = 0)
    (hA₂_supp : ∀ x, x ∉ boxSetND b3 L → A₂ x = 0)
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 m (dirDerivR b3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 m (dirDerivR b3 k (fun y => A₂ y j)) x| ≤ M_ddA)
    (hsmall1 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A1) * (2 * L) < 1 / 2)
    (hsmall2 : 6 * (6 * Real.sqrt 2 * L * M_dA + M_A2) * (2 * L) < 1 / 2)
    (hFour : HasMagFourierBound L A₁ ε_A)
    (hdrift_small : 2 * ((Real.sqrt 2 * (2 * L) / Real.pi) * ε_A + 3 * M_A1) * (2 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : HasEqualWeakH1MagDtN L A₁ A₂ q₁ q₂) :
    (∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x) ∧
    (∀ x ∈ closedBox3 L, q₁ x = q₂ x) ∧
    (∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) := by sorry
/-- Logarithmic stability estimate for the magnetic field (no equal-curl hypothesis).

For fixed `0 < L`, nonnegative bounds `M_A1, M_A2, M_dA, M_ddA, M_q`, the smallness inequality
`6 * (6 * √2 * L * M_dA + max M_A1 M_A2) * (2 * L) < 1 / 2` and coercivity
`M_Ai ^ 2 - q_min < 6 / L ^ 2`, there is a constant `C_mag ≥ 0` (depending only on these parameters)
such that for every `0 < δ ≤ 1 / 4`, all componentwise `C²`, continuous `A_i` vanishing outside
`boxSetND b3 L` with the stated bounds on `closedBox3 L`, all continuous real `q_i` with `|q_i| ≤ M_q`
and `q_min ≤ q_i` on `closedBox3 L`, and `δ`-close weak `H¹` magnetic DtN pairings, every component of
`curl3D A₁ - curl3D A₂` tested against a `C²` function `φ` vanishing outside `boxSetND b3 L` is bounded
by `C_mag * (log (1 / δ)) ^ (-2 / 15) * h1BoxNormSmooth L φ` (an `H⁻¹`-type bound tested on such `φ`). -/
theorem nonlinear_magField_log_stability_3d {L M_A1 M_A2 M_dA M_ddA M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA) (hMq : 0 ≤ M_q)
    (hsmall : 6 * (6 * Real.sqrt 2 * L * M_dA + max M_A1 M_A2) * (2 * L) < 1 / 2)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2) :
    ∃ C_mag : ℝ, 0 ≤ C_mag ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∀ (A₁ A₂ : R3 → R3),
        (∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j)) → (∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j)) →
        Continuous A₁ → Continuous A₂ →
        (∀ x : R3, x ∉ boxSetND b3 L → A₁ x = 0) → (∀ x : R3, x ∉ boxSetND b3 L → A₂ x = 0) →
        (∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) → (∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2) →
        (∀ j m : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 m (fun y => A₁ y j) x| ≤ M_dA) →
        (∀ j m : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 m (fun y => A₂ y j) x| ≤ M_dA) →
        (∀ j m r : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 r (dirDerivR b3 m (fun y => A₁ y j)) x| ≤ M_ddA) →
        (∀ j m r : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 r (dirDerivR b3 m (fun y => A₂ y j)) x| ≤ M_ddA) →
        ∀ (q₁ q₂ : R3 → ℝ), Continuous q₁ → Continuous q₂ →
          (∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) → (∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q) →
          (∀ x ∈ closedBox3 L, q_min ≤ q₁ x) → (∀ x ∈ closedBox3 L, q_min ≤ q₂ x) →
          HasWeakH1MagDtNClose L A₁ A₂ q₁ q₂ δ →
          ∀ (k : Fin 3) (φ : R3 → ℝ), ContDiff ℝ 2 φ → (∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) →
            |∫ x in boxSetND b3 L, (curl3D A₁ x k - curl3D A₂ x k) * φ x| ≤
              C_mag * (Real.log (1 / δ)) ^ (-(2 / 15 : ℝ)) * h1BoxNormSmooth L φ := by sorry
/-- Logarithmic stability estimate for the electric potential within the equal-curl class.

For fixed `0 < L`, nonnegative `M_A1, M_A2, M_q, M_div, ε_A`, the smallness inequality
`2 * ((√2 * (2 * L) / π) * ε_A + 3 * M_A1) * (2 * L) < 1 / 2` linking `ε_A` and `M_A1`, and coercivity
`M_Ai ^ 2 - q_min < 6 / L ^ 2`, there is a constant `C_nz ≥ 0`, which may depend on all of these
parameters (in particular on the divergence bound `M_div`), such that for every `0 < δ ≤ 1 / 4` and all
componentwise `C²`, continuous `A₁, A₂` with `‖A_i‖ ≤ M_Ai` on `closedBox3 L`, the uniform divergence
bound `|div A₁| ≤ M_div` on `closedBox3 L`, EXTERIOR AGREEMENT `A₁ x = A₂ x` at every `x` on and
outside the boundary of the open cube, EQUAL CURL `curl3D A₁ = curl3D A₂` on `closedBox3 L`, and the
weighted Fourier bound `HasMagFourierBound L A₁ ε_A`; all continuous real `q_i` with `|q_i| ≤ M_q` and
`q_min ≤ q_i` on `closedBox3 L`; and `δ`-close weak `H¹` magnetic DtN pairings, the difference
`q₁ - q₂` tested against a `C²` function `φ` vanishing outside `boxSetND b3 L` is bounded by
`C_nz * (log (1 / δ)) ^ (-2 / 7) * h1BoxNormSmooth L φ`.

The common magnetic field `curl3D A₁ = curl3D A₂` may be zero or nonzero. The estimate does not cover
pairs with different magnetic fields, nor equal-curl pairs that differ on or outside the boundary. -/
theorem nonlinear_nonzeroField_pot_log_stability_3d {L M_A1 M_A2 M_q M_div q_min ε_A : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    (hMdiv : 0 ≤ M_div) (hεA : 0 ≤ ε_A)
    (hdrift_small : 2 * ((Real.sqrt 2 * (2 * L) / Real.pi) * ε_A + 3 * M_A1) * (2 * L) < 1 / 2)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2) :
    ∃ C_nz : ℝ, 0 ≤ C_nz ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∀ (A₁ A₂ : R3 → R3),
        (∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j)) → (∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j)) →
        Continuous A₁ → Continuous A₂ →
        (∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) → (∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2) →
        (∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR b3 j (fun y => A₁ y j) x| ≤ M_div) →
        (∀ x : R3, ¬(|x 0| < L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2) → A₁ x = A₂ x) →
        (∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x) → HasMagFourierBound L A₁ ε_A →
        ∀ (q₁ q₂ : R3 → ℝ), Continuous q₁ → Continuous q₂ →
          (∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) → (∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q) →
          (∀ x ∈ closedBox3 L, q_min ≤ q₁ x) → (∀ x ∈ closedBox3 L, q_min ≤ q₂ x) →
          HasWeakH1MagDtNClose L A₁ A₂ q₁ q₂ δ →
          ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → (∀ x : R3, x ∉ boxSetND b3 L → φ x = 0) →
            |∫ x in boxSetND b3 L, (q₁ x - q₂ x) * φ x| ≤
              C_nz * (Real.log (1 / δ)) ^ (-(2 / 7 : ℝ)) * h1BoxNormSmooth L φ := by sorry
/-- Non-vacuity witness on the cube `Q₁` (full data).

Asserts existence of a magnetic potential `A₁` that is componentwise `C²` (only `C²` regularity is
guaranteed by this statement), continuous, vanishes outside `boxSetND b3 1`, satisfies the bounds
`M_A, M_dA, M_ddA`, the smallness inequality `6 * (6 * √2 * 1 * M_dA + M_A) * (2 * 1) < 1 / 2`, the
Fourier bound `HasMagFourierBound 1 A₁ ε_A` with the smallness inequality
`2 * ((√2 * (2 * 1) / π) * ε_A + 3 * M_A) * (2 * 1) < 1 / 2`, coercivity with `q_min = 0`, and
`curl3D A₁ 0 ≠ 0`; of a continuous electric potential `q` with `0 ≤ q ≤ 1` on `closedBox3 1` (no support
condition on `q` is stated); and of a `C²` test function `φ` vanishing outside `boxSetND b3 1`, such that
the weak `H¹` magnetic DtN pairings of `(A₁, 0)` and `(0, 0)` differ, those of `(A₁, 0)` and `(A₁, q)`
differ, and the curl of `A₁` pairs nontrivially with `φ`. -/
theorem concrete_nonlinear_magField_and_pot_witness_3d :
    ∃ (A₁ : R3 → R3) (q φ : R3 → ℝ) (k : Fin 3) (M_A M_dA M_ddA ε_A : ℝ),
      0 ≤ M_A ∧ 0 ≤ M_dA ∧ 0 ≤ M_ddA ∧ 0 ≤ ε_A ∧
      (∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j)) ∧ Continuous A₁ ∧
      (∀ x, x ∉ boxSetND b3 1 → A₁ x = 0) ∧
      (∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ M_A) ∧
      (∀ j m : Fin 3, ∀ x ∈ closedBox3 1, |dirDerivR b3 m (fun y => A₁ y j) x| ≤ M_dA) ∧
      (∀ j m r : Fin 3, ∀ x ∈ closedBox3 1, |dirDerivR b3 r (dirDerivR b3 m (fun y => A₁ y j)) x| ≤ M_ddA) ∧
      6 * (6 * Real.sqrt 2 * 1 * M_dA + M_A) * (2 * 1) < 1 / 2 ∧
      HasMagFourierBound 1 A₁ ε_A ∧
      2 * ((Real.sqrt 2 * (2 * 1) / Real.pi) * ε_A + 3 * M_A) * (2 * 1) < 1 / 2 ∧
      M_A ^ 2 - 0 < 6 / (1 : ℝ) ^ 2 ∧
      curl3D A₁ 0 ≠ 0 ∧
      Continuous q ∧ (∀ x ∈ closedBox3 1, |q x| ≤ 1) ∧ (∀ x ∈ closedBox3 1, 0 ≤ q x) ∧
      ContDiff ℝ 2 φ ∧ (∀ x, x ∉ boxSetND b3 1 → φ x = 0) ∧
      ¬ HasEqualWeakH1MagDtN 1 A₁ (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
      ¬ HasEqualWeakH1MagDtN 1 A₁ A₁ (fun _ => 0) q ∧
      (∫ x in boxSetND b3 1, (curl3D A₁ x k - curl3D (fun _ => 0) x k) * φ x) ≠ 0 := by sorry
/-- Local partial-data joint recovery and existence of a boundary-vanishing gauge.

Hypotheses: `0 < L`; componentwise `C²`, continuous `A_i` vanishing outside `boxSetND b3 L` with bounds
`M_Ai`, `M_dA`, `M_ddA` on `closedBox3 L` and the smallness inequalities
`6 * (6 * √2 * (2 * L) * M_dA + M_Ai) * (4 * L) < 1 / 2`; continuous real `q_i` vanishing outside
`boxSetND b3 L` with `|q_i| ≤ M_q` and `q_min ≤ q_i` on `closedBox3 L`; coercivity
`M_Ai ^ 2 - q_min < 6 / L ^ 2`; and equal weak `H¹` magnetic DtN pairings for all `C²` Dirichlet data and
test data vanishing on the plane `x 0 = L / 2` (`HasEqualWeakH1IsakovMagDtN`).

Conclusion: `curl3D A₁ = curl3D A₂` and `q₁ = q₂` on `closedBox3 L`, and there EXISTS a `C²` function
`φ` vanishing on the boundary faces of the cube with `A₂ = A₁ + ∇φ` (existence only; no formula for
`φ` is part of the statement). -/
theorem isakov_partial_data_full_magSchrod_uniqueness_3d {L M_A1 M_A2 M_dA M_ddA M_q q_min : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA)
    (hMq : 0 ≤ M_q) {A₁ A₂ : R3 → R3}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_supp : ∀ x, x ∉ boxSetND b3 L → A₁ x = 0)
    (hA₂_supp : ∀ x, x ∉ boxSetND b3 L → A₂ x = 0)
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR b3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR b3 m (dirDerivR b3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR b3 m (dirDerivR b3 k (fun y => A₂ y j)) x| ≤ M_ddA)
    (hsmall1 : 6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A1) * (4 * L) < 1 / 2)
    (hsmall2 : 6 * (6 * Real.sqrt 2 * (2 * L) * M_dA + M_A2) * (4 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_supp : ∀ x, x ∉ boxSetND b3 L → q₁ x = 0)
    (hq₂_supp : ∀ x, x ∉ boxSetND b3 L → q₂ x = 0)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (heq : HasEqualWeakH1IsakovMagDtN L A₁ A₂ q₁ q₂) :
    (∀ x ∈ closedBox3 L, curl3D A₁ x = curl3D A₂ x) ∧
    (∀ x ∈ closedBox3 L, q₁ x = q₂ x) ∧
    (∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesBoxBdryR L φ ∧
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) := by sorry
/-- Non-vacuity witness on `Q₁` for the local partial-data pairings.

Asserts existence of a componentwise `C²` (only `C²` is guaranteed), continuous `A₁` vanishing outside
`boxSetND b3 1` with bounds `M_A, M_dA, M_ddA`, the smallness inequality
`6 * (6 * √2 * (2 * 1) * M_dA + M_A) * (4 * 1) < 1 / 2`, coercivity with `q_min = 0`, and
`curl3D A₁ 0 ≠ 0`, and of a continuous `q` with `0 ≤ q ≤ 1` on `closedBox3 1` (no support condition on `q`
is stated), such that the local partial-data pairings of `(A₁, 0)` and `(0, 0)` differ and those of
`(A₁, 0)` and `(A₁, q)` differ. -/
theorem concrete_isakov_partial_data_mag_witness_3d :
    ∃ (A₁ : R3 → R3) (q : R3 → ℝ) (M_A M_dA M_ddA : ℝ),
      0 ≤ M_A ∧ 0 ≤ M_dA ∧ 0 ≤ M_ddA ∧
      (∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j)) ∧ Continuous A₁ ∧
      (∀ x, x ∉ boxSetND b3 1 → A₁ x = 0) ∧
      (∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ M_A) ∧
      (∀ j k : Fin 3, ∀ x ∈ closedBox3 1, |dirDerivR b3 k (fun y => A₁ y j) x| ≤ M_dA) ∧
      (∀ j k m : Fin 3, ∀ x ∈ closedBox3 1, |dirDerivR b3 m (dirDerivR b3 k (fun y => A₁ y j)) x| ≤ M_ddA) ∧
      6 * (6 * Real.sqrt 2 * (2 * 1) * M_dA + M_A) * (4 * 1) < 1 / 2 ∧
      M_A ^ 2 - 0 < 6 / (1 : ℝ) ^ 2 ∧
      curl3D A₁ 0 ≠ 0 ∧
      Continuous q ∧ (∀ x ∈ closedBox3 1, |q x| ≤ 1) ∧ (∀ x ∈ closedBox3 1, 0 ≤ q x) ∧
      ¬ HasEqualWeakH1IsakovMagDtN 1 A₁ (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
      ¬ HasEqualWeakH1IsakovMagDtN 1 A₁ A₁ (fun _ => 0) q := by sorry
end NonlinearMagneticSchrodingerCalderon3DChallenge
end
