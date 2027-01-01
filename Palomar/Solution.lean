/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.PartialDataNonlinearMagneticCalderon3D
import MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D
import MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D
import MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D
import MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
import MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
import MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D
import MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D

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

section MagH1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]; ext x; constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]; constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V; constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma cont_finset_sum {ι : Type*} (s : Finset ι) {f : ι → R3 → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h1BoxNormSmooth_eq {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ‖MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL φ hφ‖ = h1BoxNormSmooth L φ := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.h1_norm_sq_embH1 L hL φ hφ,
    h1BoxNormSmooth]
  congr 1
  refine integral_add ?_ ?_
  · exact ((hφ.continuous.pow 2).continuousOn.integrableOn_compact
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isCompact_closedBox3 L)).mono_set
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 L)
  · exact ((cont_finset_sum _ fun j _ =>
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2).continuousOn.integrableOn_compact
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isCompact_closedBox3 L)).mono_set
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 L)

private lemma h1CNorm_eq {L : ℝ}
    (g : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L) :
    h1CNorm g.ofLp.1.1 g.ofLp.2.1 = ‖g‖ := by
  unfold h1CNorm
  rw [← Real.sqrt_sq (norm_nonneg g),
    MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.h1C_norm_sq L g]
  rfl

private lemma h1ValLp_coeFn' (L : ℝ)
    (u : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L u : R3 → ℝ) =ᵐ[μBox3 L]
      h1ValVec u.1 := by
  filter_upwards [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.valProjCLM.coeFn_compLp u.1] with x hx
  exact hx

private lemma h1GradLp_coeFn' (L : ℝ)
    (u : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L u : R3 → R3) =ᵐ[μBox3 L]
      h1GradVec u.1 := by
  filter_upwards [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.coeFn_compLp u.1] with x hx
  change (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLp u.1 : R3 → R3) x = _
  rw [hx]
  ext j
  simp [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM, h1GradVec]; rfl

private lemma magCovReLp_coeFn' {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → R3} (hA_c : Continuous A) (hA_b : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    (u : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L) :
    (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.magCovReLp hMA hA_c hA_b u : R3 → R3) =ᵐ[μBox3 L]
      magCovRe A u.ofLp.1.1 u.ofLp.2.1 := by
  have h1 := Lp.coeFn_add
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L u.ofLp.2)
    (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.mulVecFieldLp hMA hA_c hA_b
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L u.ofLp.1))
  filter_upwards [h1, h1GradLp_coeFn' L u.ofLp.2,
    MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.mulVecFieldLp_coeFn hMA hA_c hA_b
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L u.ofLp.1),
    h1ValLp_coeFn' L u.ofLp.1] with x hadd hgr hmv hv
  change (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L u.ofLp.2 +
      MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.mulVecFieldLp hMA hA_c hA_b
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L u.ofLp.1)) x = _
  rw [hadd, Pi.add_apply, hgr, hmv, hv]
  rfl

private lemma magCovImLp_coeFn' {L M_A : ℝ} (hMA : 0 ≤ M_A)
    {A : R3 → R3} (hA_c : Continuous A) (hA_b : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    (u : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L) :
    (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.magCovImLp hMA hA_c hA_b u : R3 → R3) =ᵐ[μBox3 L]
      magCovIm A u.ofLp.1.1 u.ofLp.2.1 := by
  have h1 := Lp.coeFn_add
    (-MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L u.ofLp.1)
    (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.mulVecFieldLp hMA hA_c hA_b
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L u.ofLp.2))
  have hneg := Lp.coeFn_neg (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L u.ofLp.1)
  filter_upwards [h1, hneg, h1GradLp_coeFn' L u.ofLp.1,
    MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.mulVecFieldLp_coeFn hMA hA_c hA_b
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L u.ofLp.2),
    h1ValLp_coeFn' L u.ofLp.2] with x hadd hn hgr hmv hv
  change (-MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L u.ofLp.1 +
      MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.mulVecFieldLp hMA hA_c hA_b
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L u.ofLp.2)) x = _
  rw [hadd, Pi.add_apply, hn, Pi.neg_apply, hgr, hmv, hv]
  rfl

private lemma magSchrodBilin_eq_bilin {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → R3} (hA_c : Continuous A) (hA_b : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (u v : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L) :
    MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.magSchrodForm
        hMA hMq hA_c hA_b hq_c hq_b u v =
      magSchrodBilin L A q u.ofLp.1.1 u.ofLp.2.1 v.ofLp.1.1 v.ofLp.2.1 := by
  unfold MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.magSchrodForm magSchrodBilin
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  congr 1
  · congr 1
    · congr 1
      · refine integral_congr_ae ?_
        filter_upwards [magCovReLp_coeFn' hMA hA_c hA_b u, magCovReLp_coeFn' hMA hA_c hA_b v] with x hu hv
        rw [hu, hv]
      · refine integral_congr_ae ?_
        filter_upwards [magCovImLp_coeFn' hMA hA_c hA_b u, magCovImLp_coeFn' hMA hA_c hA_b v] with x hu hv
        rw [hu, hv]
    · refine integral_congr_ae ?_
      filter_upwards [h1ValLp_coeFn' L u.ofLp.1, h1ValLp_coeFn' L v.ofLp.1,
        MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.mulScalarFieldLp_coeFn
          hMq hq_c hq_b (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L v.ofLp.1)] with x hu hv hmv
      rw [hu, hmv, hv, RCLike.inner_apply, conj_trivial, mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [h1ValLp_coeFn' L u.ofLp.2, h1ValLp_coeFn' L v.ofLp.2,
      MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.mulScalarFieldLp_coeFn
        hMq hq_c hq_b (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L v.ofLp.2)] with x hu hv hmv
    rw [hu, hmv, hv, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma isWeakMagSchrodSol_iff {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {A : R3 → R3} (hA_c : Continuous A) (hA_b : ∀ x ∈ closedBox3 L, ‖A x‖ ≤ M_A)
    {q : R3 → ℝ} (hq_c : Continuous q) (hq_b : ∀ x ∈ closedBox3 L, |q x| ≤ M_q)
    (U_r U_i : H1Ambient L) :
    IsWeakMagSchrodSol L A q U_r U_i ↔
      ∃ (hUr : U_r ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)
        (hUi : U_i ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L),
        ∀ v : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H10CBox3 L hL,
          MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.magSchrodForm
            hMA hMq hA_c hA_b hq_c hq_b
            (WithLp.toLp 2 (⟨U_r, hUr⟩, ⟨U_i, hUi⟩))
            (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.h10CToH1C L hL v) = 0 := by
  constructor
  · rintro ⟨hUr, hUi, hsol⟩
    refine ⟨(mem_H1Box3_iff L U_r).mp hUr, (mem_H1Box3_iff L U_i).mp hUi, fun v => ?_⟩
    rw [magSchrodBilin_eq_bilin hMA hMq hA_c hA_b hq_c hq_b]
    exact hsol v.ofLp.1.1.1 v.ofLp.2.1.1
      ((mem_H10Box3_iff hL v.ofLp.1.1.1).mpr ⟨v.ofLp.1.1.2, v.ofLp.1.2⟩)
      ((mem_H10Box3_iff hL v.ofLp.2.1.1).mpr ⟨v.ofLp.2.1.2, v.ofLp.2.2⟩)
  · rintro ⟨hUr, hUi, hsol⟩
    refine ⟨(mem_H1Box3_iff L U_r).mpr hUr, (mem_H1Box3_iff L U_i).mpr hUi, fun E_r E_i hEr hEi => ?_⟩
    obtain ⟨hEr1, hEr0⟩ := (mem_H10Box3_iff hL E_r).mp hEr
    obtain ⟨hEi1, hEi0⟩ := (mem_H10Box3_iff hL E_i).mp hEi
    let v : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H10CBox3 L hL :=
      WithLp.toLp 2 (⟨⟨E_r, hEr1⟩, hEr0⟩, ⟨⟨E_i, hEi1⟩, hEi0⟩)
    have hv := hsol v
    rw [magSchrodBilin_eq_bilin hMA hMq hA_c hA_b hq_c hq_b] at hv
    exact hv

private lemma hasEqualWeakH1MagDtN_iff {L M_A1 M_A2 M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → R3} (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2) :
    HasEqualWeakH1MagDtN L A₁ A₂ q₁ q₂ ↔
      ∀ g h : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L,
        MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN
            hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h =
          MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN
            hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h := by
  constructor
  · intro heq g h
    let U₁ := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
      hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g
    let U₂ := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
      hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g
    have hsp1 := (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
      hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g).choose_spec.1
    have hsp2 := (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
      hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g).choose_spec.1
    unfold MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN
    rw [magSchrodBilin_eq_bilin hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b,
      magSchrodBilin_eq_bilin hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b]
    exact heq g.ofLp.1.1 g.ofLp.2.1 h.ofLp.1.1 h.ofLp.2.1 U₁.ofLp.1.1 U₁.ofLp.2.1 U₂.ofLp.1.1 U₂.ofLp.2.1
      ((mem_H1Box3_iff L g.ofLp.1.1).mpr g.ofLp.1.2) ((mem_H1Box3_iff L g.ofLp.2.1).mpr g.ofLp.2.2)
      ((mem_H1Box3_iff L h.ofLp.1.1).mpr h.ofLp.1.2) ((mem_H1Box3_iff L h.ofLp.2.1).mpr h.ofLp.2.2)
      ((isWeakMagSchrodSol_iff hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b U₁.ofLp.1.1 U₁.ofLp.2.1).mpr
        ⟨U₁.ofLp.1.2, U₁.ofLp.2.2, hsp1.2⟩)
      ((mem_H10Box3_iff hL (U₁.ofLp.1.1 - g.ofLp.1.1)).mpr ⟨(U₁.ofLp.1 - g.ofLp.1).2, hsp1.1.1⟩)
      ((mem_H10Box3_iff hL (U₁.ofLp.2.1 - g.ofLp.2.1)).mpr ⟨(U₁.ofLp.2 - g.ofLp.2).2, hsp1.1.2⟩)
      ((isWeakMagSchrodSol_iff hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b U₂.ofLp.1.1 U₂.ofLp.2.1).mpr
        ⟨U₂.ofLp.1.2, U₂.ofLp.2.2, hsp2.2⟩)
      ((mem_H10Box3_iff hL (U₂.ofLp.1.1 - g.ofLp.1.1)).mpr ⟨(U₂.ofLp.1 - g.ofLp.1).2, hsp2.1.1⟩)
      ((mem_H10Box3_iff hL (U₂.ofLp.2.1 - g.ofLp.2.1)).mpr ⟨(U₂.ofLp.2 - g.ofLp.2).2, hsp2.1.2⟩)
  · intro heq G_r G_i H_r H_i U1_r U1_i U2_r U2_i hGr hGi hHr hHi hU1 hs1r hs1i hU2 hs2r hs2i
    let g : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨G_r, (mem_H1Box3_iff L G_r).mp hGr⟩, ⟨G_i, (mem_H1Box3_iff L G_i).mp hGi⟩)
    let h : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨H_r, (mem_H1Box3_iff L H_r).mp hHr⟩, ⟨H_i, (mem_H1Box3_iff L H_i).mp hHi⟩)
    obtain ⟨hU1r, hU1i, hU1s⟩ := (isWeakMagSchrodSol_iff hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b U1_r U1_i).mp hU1
    obtain ⟨hU2r, hU2i, hU2s⟩ := (isWeakMagSchrodSol_iff hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b U2_r U2_i).mp hU2
    obtain ⟨_, hs1rm⟩ := (mem_H10Box3_iff hL (U1_r - G_r)).mp hs1r
    obtain ⟨_, hs1im⟩ := (mem_H10Box3_iff hL (U1_i - G_i)).mp hs1i
    obtain ⟨_, hs2rm⟩ := (mem_H10Box3_iff hL (U2_r - G_r)).mp hs2r
    obtain ⟨_, hs2im⟩ := (mem_H10Box3_iff hL (U2_i - G_i)).mp hs2i
    let u1 : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨U1_r, hU1r⟩, ⟨U1_i, hU1i⟩)
    let u2 : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨U2_r, hU2r⟩, ⟨U2_i, hU2i⟩)
    have hu1_eq : u1 = MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
        hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g :=
      (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
        hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g).choose_spec.2 u1 ⟨⟨hs1rm, hs1im⟩, hU1s⟩
    have hu2_eq : u2 = MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
        hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g :=
      (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
        hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g).choose_spec.2 u2 ⟨⟨hs2rm, hs2im⟩, hU2s⟩
    have hmain := heq g h
    unfold MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN at hmain
    rw [← hu1_eq, ← hu2_eq,
      magSchrodBilin_eq_bilin hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b,
      magSchrodBilin_eq_bilin hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b] at hmain
    exact hmain

private lemma hasWeakH1MagDtNClose_iff {L M_A1 M_A2 M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → R3} (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2) (δ : ℝ) :
    HasWeakH1MagDtNClose L A₁ A₂ q₁ q₂ δ ↔
      MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.HasWeakH1MagDtNBound
        hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ := by
  constructor
  · intro hcl g h
    let U₁ := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
      hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g
    let U₂ := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
      hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g
    have hsp1 := (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
      hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g).choose_spec.1
    have hsp2 := (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
      hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g).choose_spec.1
    unfold MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN
    rw [magSchrodBilin_eq_bilin hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b,
      magSchrodBilin_eq_bilin hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b,
      ← h1CNorm_eq g, ← h1CNorm_eq h]
    exact hcl g.ofLp.1.1 g.ofLp.2.1 h.ofLp.1.1 h.ofLp.2.1 U₁.ofLp.1.1 U₁.ofLp.2.1 U₂.ofLp.1.1 U₂.ofLp.2.1
      ((mem_H1Box3_iff L g.ofLp.1.1).mpr g.ofLp.1.2) ((mem_H1Box3_iff L g.ofLp.2.1).mpr g.ofLp.2.2)
      ((mem_H1Box3_iff L h.ofLp.1.1).mpr h.ofLp.1.2) ((mem_H1Box3_iff L h.ofLp.2.1).mpr h.ofLp.2.2)
      ((isWeakMagSchrodSol_iff hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b U₁.ofLp.1.1 U₁.ofLp.2.1).mpr
        ⟨U₁.ofLp.1.2, U₁.ofLp.2.2, hsp1.2⟩)
      ((mem_H10Box3_iff hL (U₁.ofLp.1.1 - g.ofLp.1.1)).mpr ⟨(U₁.ofLp.1 - g.ofLp.1).2, hsp1.1.1⟩)
      ((mem_H10Box3_iff hL (U₁.ofLp.2.1 - g.ofLp.2.1)).mpr ⟨(U₁.ofLp.2 - g.ofLp.2).2, hsp1.1.2⟩)
      ((isWeakMagSchrodSol_iff hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b U₂.ofLp.1.1 U₂.ofLp.2.1).mpr
        ⟨U₂.ofLp.1.2, U₂.ofLp.2.2, hsp2.2⟩)
      ((mem_H10Box3_iff hL (U₂.ofLp.1.1 - g.ofLp.1.1)).mpr ⟨(U₂.ofLp.1 - g.ofLp.1).2, hsp2.1.1⟩)
      ((mem_H10Box3_iff hL (U₂.ofLp.2.1 - g.ofLp.2.1)).mpr ⟨(U₂.ofLp.2 - g.ofLp.2).2, hsp2.1.2⟩)
  · intro hcl G_r G_i H_r H_i U1_r U1_i U2_r U2_i hGr hGi hHr hHi hU1 hs1r hs1i hU2 hs2r hs2i
    let g : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨G_r, (mem_H1Box3_iff L G_r).mp hGr⟩, ⟨G_i, (mem_H1Box3_iff L G_i).mp hGi⟩)
    let h : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨H_r, (mem_H1Box3_iff L H_r).mp hHr⟩, ⟨H_i, (mem_H1Box3_iff L H_i).mp hHi⟩)
    obtain ⟨hU1r, hU1i, hU1s⟩ := (isWeakMagSchrodSol_iff hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b U1_r U1_i).mp hU1
    obtain ⟨hU2r, hU2i, hU2s⟩ := (isWeakMagSchrodSol_iff hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b U2_r U2_i).mp hU2
    obtain ⟨_, hs1rm⟩ := (mem_H10Box3_iff hL (U1_r - G_r)).mp hs1r
    obtain ⟨_, hs1im⟩ := (mem_H10Box3_iff hL (U1_i - G_i)).mp hs1i
    obtain ⟨_, hs2rm⟩ := (mem_H10Box3_iff hL (U2_r - G_r)).mp hs2r
    obtain ⟨_, hs2im⟩ := (mem_H10Box3_iff hL (U2_i - G_i)).mp hs2i
    let u1 : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨U1_r, hU1r⟩, ⟨U1_i, hU1i⟩)
    let u2 : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨U2_r, hU2r⟩, ⟨U2_i, hU2i⟩)
    have hu1_eq : u1 = MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
        hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g :=
      (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
        hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g).choose_spec.2 u1 ⟨⟨hs1rm, hs1im⟩, hU1s⟩
    have hu2_eq : u2 = MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
        hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g :=
      (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
        hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g).choose_spec.2 u2 ⟨⟨hs2rm, hs2im⟩, hU2s⟩
    have hmain := hcl g h
    unfold MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN at hmain
    rw [← hu1_eq, ← hu2_eq,
      magSchrodBilin_eq_bilin hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b,
      magSchrodBilin_eq_bilin hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b,
      ← h1CNorm_eq g, ← h1CNorm_eq h] at hmain
    exact hmain

private lemma hasEqualWeakH1IsakovMagDtN_iff {L M_A1 M_A2 M_q q_min : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q)
    {A₁ A₂ : R3 → R3} (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2) :
    HasEqualWeakH1IsakovMagDtN L A₁ A₂ q₁ q₂ ↔
      MathlibExt.Analysis.Scattering.PartialDataNonlinearMagneticCalderon3D.HasEqualWeakH1IsakovMagDtN
        hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 := by
  constructor
  · intro heq w₁ w₂ hw₁ hw₂ hv₁ hv₂
    have h1r : ContDiff ℝ 2 (fun x => (w₁ x).re) := Complex.reCLM.contDiff.comp hw₁
    have h1i : ContDiff ℝ 2 (fun x => (w₁ x).im) := Complex.imCLM.contDiff.comp hw₁
    have h2r : ContDiff ℝ 2 (fun x => (w₂ x).re) := Complex.reCLM.contDiff.comp hw₂
    have h2i : ContDiff ℝ 2 (fun x => (w₂ x).im) := Complex.imCLM.contDiff.comp hw₂
    let g := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.embH1Mag L hL
      (fun x => (w₁ x).re) (fun x => (w₁ x).im) (h1r.of_le (by norm_num)) (h1i.of_le (by norm_num))
    let h := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.embH1Mag L hL
      (fun x => (w₂ x).re) (fun x => (w₂ x).im) (h2r.of_le (by norm_num)) (h2i.of_le (by norm_num))
    let U₁ := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
      hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g
    let U₂ := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
      hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g
    have hsp1 := (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
      hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g).choose_spec.1
    have hsp2 := (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
      hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g).choose_spec.1
    dsimp only
    unfold MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN
    rw [magSchrodBilin_eq_bilin hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b,
      magSchrodBilin_eq_bilin hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b]
    exact heq _ _ _ _ h1r h1i h2r h2i
      (fun x hx => ⟨congrArg Complex.re (hv₁ x hx), congrArg Complex.im (hv₁ x hx)⟩)
      (fun x hx => ⟨congrArg Complex.re (hv₂ x hx), congrArg Complex.im (hv₂ x hx)⟩)
      g.ofLp.1.1 g.ofLp.2.1 h.ofLp.1.1 h.ofLp.2.1 U₁.ofLp.1.1 U₁.ofLp.2.1 U₂.ofLp.1.1 U₂.ofLp.2.1
      (isH1Jet_embH1 hL (h1r.of_le (by norm_num))) (isH1Jet_embH1 hL (h1i.of_le (by norm_num)))
      (isH1Jet_embH1 hL (h2r.of_le (by norm_num))) (isH1Jet_embH1 hL (h2i.of_le (by norm_num)))
      ((isWeakMagSchrodSol_iff hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b U₁.ofLp.1.1 U₁.ofLp.2.1).mpr
        ⟨U₁.ofLp.1.2, U₁.ofLp.2.2, hsp1.2⟩)
      ((mem_H10Box3_iff hL (U₁.ofLp.1.1 - g.ofLp.1.1)).mpr ⟨(U₁.ofLp.1 - g.ofLp.1).2, hsp1.1.1⟩)
      ((mem_H10Box3_iff hL (U₁.ofLp.2.1 - g.ofLp.2.1)).mpr ⟨(U₁.ofLp.2 - g.ofLp.2).2, hsp1.1.2⟩)
      ((isWeakMagSchrodSol_iff hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b U₂.ofLp.1.1 U₂.ofLp.2.1).mpr
        ⟨U₂.ofLp.1.2, U₂.ofLp.2.2, hsp2.2⟩)
      ((mem_H10Box3_iff hL (U₂.ofLp.1.1 - g.ofLp.1.1)).mpr ⟨(U₂.ofLp.1 - g.ofLp.1).2, hsp2.1.1⟩)
      ((mem_H10Box3_iff hL (U₂.ofLp.2.1 - g.ofLp.2.1)).mpr ⟨(U₂.ofLp.2 - g.ofLp.2).2, hsp2.1.2⟩)
  · intro heq g_re g_im h_re h_im hgr hgi hhr hhi hvg hvh Gr Gi Hr Hi U₁r U₁i U₂r U₂i
      hGr hGi hHr hHi hU1 hs1r hs1i hU2 hs2r hs2i
    let w₁ : R3 → ℂ := fun x => Complex.ofReal (g_re x) + Complex.ofReal (g_im x) * Complex.I
    let w₂ : R3 → ℂ := fun x => Complex.ofReal (h_re x) + Complex.ofReal (h_im x) * Complex.I
    have hw₁ : ContDiff ℝ 2 w₁ :=
      (Complex.ofRealCLM.contDiff.comp hgr).add
        ((Complex.ofRealCLM.contDiff.comp hgi).mul contDiff_const)
    have hw₂ : ContDiff ℝ 2 w₂ :=
      (Complex.ofRealCLM.contDiff.comp hhr).add
        ((Complex.ofRealCLM.contDiff.comp hhi).mul contDiff_const)
    have hv₁ : MathlibExt.Analysis.Scattering.PartialDataNonlinearMagneticCalderon3D.VanishesPosFace0 L w₁ :=
      fun x hx => by simp [w₁, (hvg x hx).1, (hvg x hx).2]
    have hv₂ : MathlibExt.Analysis.Scattering.PartialDataNonlinearMagneticCalderon3D.VanishesPosFace0 L w₂ :=
      fun x hx => by simp [w₂, (hvh x hx).1, (hvh x hx).2]
    have hw1r : (Complex.reCLM ∘ w₁) = g_re := funext fun x => by simp [w₁]
    have hw1i : (Complex.imCLM ∘ w₁) = g_im := funext fun x => by simp [w₁]
    have hw2r : (Complex.reCLM ∘ w₂) = h_re := funext fun x => by simp [w₂]
    have hw2i : (Complex.imCLM ∘ w₂) = h_im := funext fun x => by simp [w₂]
    have hdt := heq w₁ w₂ hw₁ hw₂ hv₁ hv₂
    let g := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.embH1Mag L hL
      g_re g_im (hgr.of_le (by norm_num)) (hgi.of_le (by norm_num))
    let h := MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.embH1Mag L hL
      h_re h_im (hhr.of_le (by norm_num)) (hhi.of_le (by norm_num))
    have hGrE := eq_embH1_of_isH1Jet hL (hgr.of_le (by norm_num)) hGr
    have hGiE := eq_embH1_of_isH1Jet hL (hgi.of_le (by norm_num)) hGi
    have hHrE := eq_embH1_of_isH1Jet hL (hhr.of_le (by norm_num)) hHr
    have hHiE := eq_embH1_of_isH1Jet hL (hhi.of_le (by norm_num)) hHi
    subst hGrE hGiE hHrE hHiE
    obtain ⟨hU1rm, hU1im, hU1sol⟩ := (isWeakMagSchrodSol_iff hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b U₁r U₁i).mp hU1
    obtain ⟨hU2rm, hU2im, hU2sol⟩ := (isWeakMagSchrodSol_iff hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b U₂r U₂i).mp hU2
    obtain ⟨_, hs1rm⟩ := (mem_H10Box3_iff hL _).mp hs1r
    obtain ⟨_, hs1im⟩ := (mem_H10Box3_iff hL _).mp hs1i
    obtain ⟨_, hs2rm⟩ := (mem_H10Box3_iff hL _).mp hs2r
    obtain ⟨_, hs2im⟩ := (mem_H10Box3_iff hL _).mp hs2i
    let U₁c : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨U₁r, hU1rm⟩, ⟨U₁i, hU1im⟩)
    let U₂c : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.H1CBox3 L :=
      WithLp.toLp 2 (⟨U₂r, hU2rm⟩, ⟨U₂i, hU2im⟩)
    have hU1eq : U₁c = MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
        hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g :=
      (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
        hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g).choose_spec.2 U₁c
        ⟨⟨hs1rm, hs1im⟩, hU1sol⟩
    have hU2eq : U₂c = MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodLift
        hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g :=
      (MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.exists_unique_weakMagSchrodLift
        hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g).choose_spec.2 U₂c
        ⟨⟨hs2rm, hs2im⟩, hU2sol⟩
    have hg_eq : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.embH1Mag L hL
        (fun x => (w₁ x).re) (fun x => (w₁ x).im)
        ((Complex.reCLM.contDiff.comp hw₁).of_le (by norm_num))
        ((Complex.imCLM.contDiff.comp hw₁).of_le (by norm_num)) = g := by
      simp only [g, MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.embH1Mag]
      congr 1; exact Prod.ext
        (Subtype.ext (Lp.ext ((isH1Jet_embH1 hL ((Complex.reCLM.contDiff.comp hw₁).of_le (by norm_num))).trans
          (by dsimp only; rw [hw1r]; exact (isH1Jet_embH1 hL (hgr.of_le (by norm_num))).symm))))
        (Subtype.ext (Lp.ext ((isH1Jet_embH1 hL ((Complex.imCLM.contDiff.comp hw₁).of_le (by norm_num))).trans
          (by dsimp only; rw [hw1i]; exact (isH1Jet_embH1 hL (hgi.of_le (by norm_num))).symm))))
    have hh_eq : MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.embH1Mag L hL
        (fun x => (w₂ x).re) (fun x => (w₂ x).im)
        ((Complex.reCLM.contDiff.comp hw₂).of_le (by norm_num))
        ((Complex.imCLM.contDiff.comp hw₂).of_le (by norm_num)) = h := by
      simp only [h, MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.embH1Mag]
      congr 1; exact Prod.ext
        (Subtype.ext (Lp.ext ((isH1Jet_embH1 hL ((Complex.reCLM.contDiff.comp hw₂).of_le (by norm_num))).trans
          (by dsimp only; rw [hw2r]; exact (isH1Jet_embH1 hL (hhr.of_le (by norm_num))).symm))))
        (Subtype.ext (Lp.ext ((isH1Jet_embH1 hL ((Complex.imCLM.contDiff.comp hw₂).of_le (by norm_num))).trans
          (by dsimp only; rw [hw2i]; exact (isH1Jet_embH1 hL (hhi.of_le (by norm_num))).symm))))
    dsimp only at hdt
    rw [hg_eq, hh_eq] at hdt
    unfold MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.weakMagSchrodDtN at hdt
    rw [← hU1eq, ← hU2eq,
      magSchrodBilin_eq_bilin hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b,
      magSchrodBilin_eq_bilin hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b] at hdt
    exact hdt

end MagH1Bridge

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
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) :=
  MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.nonlinear_magField_recovery_3D
    hL hMA1 hMA2 hMdA hMddA hMq hA₁_cd hA₂_cd hA₁_supp hA₂_supp hA₁_c hA₂_c hA₁_b hA₂_b
    hdA₁_b hdA₂_b hddA₁_b hddA₂_b hsmall1 hsmall2 hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m
    hcoerc1 hcoerc2
    ((hasEqualWeakH1MagDtN_iff hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2).mp heq)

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
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) :=
  MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.nonlinear_full_magSchrod_uniqueness_3D
    hL hMA1 hMA2 hMdA hMddA hMq hεA hA₁_cd hA₂_cd hA₁_supp hA₂_supp hA₁_c hA₂_c hA₁_b hA₂_b
    hdA₁_b hdA₂_b hddA₁_b hddA₂_b hsmall1 hsmall2 hFour hdrift_small hq₁_c hq₂_c hq₁_b hq₂_b
    hq₁_m hq₂_m hcoerc1 hcoerc2
    ((hasEqualWeakH1MagDtN_iff hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2).mp heq)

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
              C_mag * (Real.log (1 / δ)) ^ (-(2 / 15 : ℝ)) * h1BoxNormSmooth L φ := by
  let L_tor : ℝ := 2 * L
  let M_Amax : ℝ := max M_A1 M_A2
  let M_ψ1 : ℝ := 2 * Real.sqrt 2 * L * M_A1
  let M_ψ2 : ℝ := 2 * Real.sqrt 2 * L * M_A2
  let M_dψ : ℝ := 6 * Real.sqrt 2 * L * M_dA
  let M_ddψ : ℝ := 54 * Real.sqrt 2 * L * M_ddA
  let M_div : ℝ := 3 * M_dA
  let M_pot1 : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div + 4 * (M_Amax + M_dψ)
  let E_ψ1 : ℝ := Real.exp M_ψ1
  let E_ψ2 : ℝ := Real.exp M_ψ2
  let D_L : ℝ := 3 * Real.sqrt 3 * L
  let gap : ℝ := 3 / 4 - 6 * (M_dψ + M_Amax) * (2 * L)
  let K_s : ℝ := 6 * (M_dψ + M_Amax) / gap + 8 * L * M_pot1 / Real.pi + 2
  let t₀ : ℝ := D_L * max 4 (K_s ^ 2)
  let K_W : ℝ := 2 * (max E_ψ1 E_ψ2) ^ 2 *
    ((19 + 12 * M_dψ ^ 2) * (9 * L ^ 3) + 3 * L_tor ^ 3 * (L_tor + 1 / 2) ^ 2 * (4 * M_pot1) ^ 2)
  let R0_1 : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L * M_pot1 / Real.pi)
  let G0_1 : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot1) ^ 2)
  let C_b1 : ℝ := M_Amax / 2 + 2 * M_Amax * (1 + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q
  let K_rem : ℝ := E_ψ1 * E_ψ2 * (
    4 * M_Amax * (2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) +
    C_b1 * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) +
    2 * M_Amax * G0_1 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0_1))
  let C_asym : ℝ := (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) +
    (K_rem / (2 * Real.pi ^ (3 / 2 : ℝ)) + 4 * M_dA * Real.sqrt (L ^ 3)) * D_L ^ (2 / 15 : ℝ)
  let C_mag : ℝ := max C_asym (4 * M_dA * Real.sqrt (L ^ 3) * t₀ ^ (2 / 15 : ℝ))
  have hCnn : 0 ≤ C_mag := le_trans (by
    have ht0nn : 0 ≤ t₀ := by dsimp only [t₀, D_L]; positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMdA) (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht0nn _))
    (le_max_right _ _)
  refine ⟨C_mag, hCnn, fun δ hδ hδle A₁ A₂ hA1cd hA2cd hA1c hA2c hA1s hA2s hA1b hA2b hdA1b hdA2b hddA1b hddA2b
    q₁ q₂ hq1c hq2c hq1b hq2b hq1m hq2m hdtn k φ hφ hφs => ?_⟩
  have hst := MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D.nonlinear_magField_log_stability_3D
    hL hMA1 hMA2 hMdA hMddA hMq hδ hδle hA1cd hA2cd hA1c hA2c hA1s hA2s hA1b hA2b hdA1b hdA2b hddA1b hddA2b
    hsmall hq1c hq2c hq1b hq2b hq1m hq2m hcoerc1 hcoerc2
    ((hasWeakH1MagDtNClose_iff hL hMA1 hMA2 hMq hA1c hA2c hA1b hA2b
      hq1c hq2c hq1b hq2b hq1m hq2m hcoerc1 hcoerc2 δ).mp hdtn) k hφ hφs
  rw [h1BoxNormSmooth_eq hL (hφ.of_le (by norm_num))] at hst
  exact hst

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
              C_nz * (Real.log (1 / δ)) ^ (-(2 / 7 : ℝ)) * h1BoxNormSmooth L φ := by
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
  let C_asym : ℝ := (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) +
    (K_ph + 2 * M_q * Real.sqrt (L ^ 3)) * D_L ^ (2 / 7 : ℝ)
  let C_nz : ℝ := max C_asym (2 * M_q * Real.sqrt (L ^ 3) * t₀ ^ (2 / 7 : ℝ))
  have hCnn : 0 ≤ C_nz := le_trans (by
    have hMψ : 0 ≤ M_ψ := by dsimp only [M_ψ, L_tor]; positivity
    have hMd : 0 ≤ M_drift := by dsimp only [M_drift]; positivity
    have hMp : 0 ≤ M_pot := by dsimp only [M_pot]; positivity
    have ht0nn : 0 ≤ t₀ := by dsimp only [t₀, D_L]; positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMq) (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht0nn _))
    (le_max_right _ _)
  refine ⟨C_nz, hCnn, fun δ hδ hδle A₁ A₂ hA1cd hA2cd hA1c hA2c hA1b hA2b hdiv1 hAout hcurl hFour
    q₁ q₂ hq1c hq2c hq1b hq2b hq1m hq2m hdtn φ hφ hφs => ?_⟩
  have hst := MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.nonlinear_nonzeroField_magSchrod_log_stability_3D
    hL hMA1 hMA2 hMq hMdiv hεA hδ hδle hA1cd hA2cd hA1c hA2c hA1b hA2b hdiv1 hAout hcurl hFour hdrift_small
    hq1c hq2c hq1b hq2b hq1m hq2m hcoerc1 hcoerc2
    ((hasWeakH1MagDtNClose_iff hL hMA1 hMA2 hMq hA1c hA2c hA1b hA2b
      hq1c hq2c hq1b hq2b hq1m hq2m hcoerc1 hcoerc2 δ).mp hdtn) hφ hφs
  rw [h1BoxNormSmooth_eq hL (hφ.of_le (by norm_num))] at hst
  exact hst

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
      (∫ x in boxSetND b3 1, (curl3D A₁ x k - curl3D (fun _ => 0) x k) * φ x) ≠ 0 := by
  obtain ⟨A₁, M_A, M_dA, M_ddA, ε_A, hMA, hMdA, hMddA, hεA, hA1cd, hA1s, hA1c, hA1b, hdA1b, hddA1b,
    hsmall, hFour, hdrift, hcoerc, hcurl_ne, hsep1, hsep2⟩ :=
    MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.concrete_nonlinear_magField_and_pot_witness_3D
  have hk_ex : ∃ k : Fin 3, curl3D A₁ 0 k ≠ 0 := by
    by_contra hall; push Not at hall; exact hcurl_ne (funext hall)
  obtain ⟨k, hk⟩ := hk_ex
  have hf_cont : Continuous (fun x => curl3D A₁ x k) := by
    fin_cases k
    · exact ((((hA1cd 2).of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
        ((((hA1cd 1).of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · exact ((((hA1cd 0).of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
        ((((hA1cd 2).of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · exact ((((hA1cd 1).of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
        ((((hA1cd 0).of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) (|curl3D A₁ 0 k| / 2) (by positivity)
  set r : ℝ := min r0 (1 / 4)
  have hr_pos : 0 < r := lt_min hr0_pos (by norm_num)
  have hr_le : r ≤ 1 / 4 := min_le_right _ _
  let b : ContDiffBump (0 : R3) := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : R3 → ℝ := b
  have hφ_cd : ContDiff ℝ 2 φ := b.contDiff
  have hball_sub : Metric.ball (0 : R3) r ⊆ boxSetND b3 1 := fun x hx j => by
    have hnorm : ‖x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hcoord : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hc : ⟪b3 j, x⟫ = x j := by simp [b3, EuclideanSpace.inner_single_left]
    rw [hc]; have habs := abs_lt.mp (lt_of_le_of_lt hcoord (lt_of_lt_of_le hnorm hr_le))
    constructor <;> linarith
  have hφ_supp : ∀ x : R3, x ∉ boxSetND b3 1 → φ x = 0 := fun x hx => by
    apply b.zero_of_le_dist; by_contra hlt; push Not at hlt
    exact hx (hball_sub (by simpa [Metric.mem_ball] using hlt))
  have hq_bd : ∀ x ∈ closedBox3 1, |MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D x| ≤ 1 := fun x _ => by
    unfold MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D
    have h0 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg (x := x 0)
    have h1 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg (x := x 1)
    have h2 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg (x := x 2)
    have l0 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.le_one (x := x 0)
    have l1 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.le_one (x := x 1)
    have l2 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.le_one (x := x 2)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul l0 l1 h1 zero_le_one) l2 h2 (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num)
  have hq_nn : ∀ x ∈ closedBox3 1, 0 ≤ MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D x := fun x _ => by
    unfold MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D
    exact mul_nonneg (mul_nonneg
      MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg
      MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg)
      MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg
  refine ⟨A₁, MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D, φ, k,
    M_A, M_dA, M_ddA, ε_A, hMA, hMdA, hMddA, hεA, hA1cd, hA1c, hA1s, hA1b, hdA1b, hddA1b,
    hsmall, hFour, hdrift, hcoerc, hcurl_ne,
    MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D_contDiff.continuous,
    hq_bd, hq_nn, hφ_cd, hφ_supp, ?_, ?_, ?_⟩
  · intro heq
    obtain ⟨g, h, hne⟩ := hsep1
    exact hne ((hasEqualWeakH1MagDtN_iff (by norm_num : (0 : ℝ) < 1) hMA le_rfl (by norm_num : (0 : ℝ) ≤ 1)
      hA1c continuous_const hA1b (fun _ _ => by simp) continuous_const continuous_const
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      hcoerc (by norm_num)).mp heq g h)
  · intro heq
    obtain ⟨g, h, hne⟩ := hsep2
    exact hne ((hasEqualWeakH1MagDtN_iff (by norm_num : (0 : ℝ) < 1) hMA hMA (by norm_num : (0 : ℝ) ≤ 1)
      hA1c hA1c hA1b hA1b continuous_const
      MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D_contDiff.continuous
      (fun _ _ => by norm_num) hq_bd (fun _ _ => le_rfl) hq_nn hcoerc hcoerc).mp heq g h)
  · have hcurl0 : ∀ x : R3, curl3D (fun _ : R3 => (0 : R3)) x k = 0 := fun x => by
      fin_cases k <;> simp [curl3D, dirDerivR, fderiv_const_apply]
    simp_rw [hcurl0, sub_zero]
    set sgn : ℝ := if 0 < curl3D A₁ 0 k then 1 else -1
    have hsgn_f0 : sgn * curl3D A₁ 0 k = |curl3D A₁ 0 k| := by
      dsimp only [sgn]; split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · push Not at h; rw [abs_of_nonpos h]; ring
    have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hpt_nn : ∀ x : R3, 0 ≤ sgn * (curl3D A₁ x k * φ x) := fun x => by
      by_cases hmem : x ∈ Metric.ball (0 : R3) r
      · have hfd : |curl3D A₁ x k - curl3D A₁ 0 k| < |curl3D A₁ 0 k| / 2 := by
          simpa [Real.dist_eq] using hr0 (lt_of_lt_of_le (Metric.mem_ball.mp hmem) (min_le_left _ _))
        have h1 : |sgn * curl3D A₁ x k - abs (curl3D A₁ 0 k)| < |curl3D A₁ 0 k| / 2 := by
          rw [← hsgn_f0, ← mul_sub, abs_mul, hsgn_abs, one_mul, hsgn_f0]; exact hfd
        have h2 := (abs_lt.mp h1).1
        have hmul : 0 ≤ (sgn * curl3D A₁ x k) * φ x := mul_nonneg (by linarith [abs_nonneg (curl3D A₁ 0 k)]) b.nonneg
        linarith
      · have h0 : φ x = 0 := b.zero_of_le_dist (by simpa [Metric.mem_ball] using hmem)
        rw [h0, mul_zero, mul_zero]
    have hpos_int : 0 < ∫ x in boxSetND b3 1, sgn * (curl3D A₁ x k * φ x) := by
      have hcb_sub : Metric.ball (0 : R3) (r / 2) ⊆ boxSetND b3 1 :=
        (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)).trans hball_sub
      have hi_box : IntegrableOn (fun x => sgn * (curl3D A₁ x k * φ x)) (boxSetND b3 1) volume :=
        ((continuous_const.mul (hf_cont.mul hφ_cd.continuous)).continuousOn.integrableOn_compact
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isCompact_closedBox3 1)).mono_set
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 1)
      have hmono1 : ∫ x in Metric.ball (0 : R3) (r / 2), sgn * (curl3D A₁ x k * φ x) ≤
          ∫ x in boxSetND b3 1, sgn * (curl3D A₁ x k * φ x) :=
        setIntegral_mono_set hi_box (Filter.Eventually.of_forall hpt_nn) (Filter.Eventually.of_forall hcb_sub)
      have hlow_ball : ∀ x ∈ Metric.ball (0 : R3) (r / 2),
          |curl3D A₁ 0 k| / 2 ≤ sgn * (curl3D A₁ x k * φ x) := fun x hx => by
        have hfd : |curl3D A₁ x k - curl3D A₁ 0 k| < |curl3D A₁ 0 k| / 2 := by
          simpa [Real.dist_eq] using hr0
            (lt_of_lt_of_le (lt_trans (Metric.mem_ball.mp hx) (by linarith : r / 2 < r)) (min_le_left _ _))
        have hφ1 : φ x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        have h1 : |sgn * curl3D A₁ x k - abs (curl3D A₁ 0 k)| < |curl3D A₁ 0 k| / 2 := by
          rw [← hsgn_f0, ← mul_sub, abs_mul, hsgn_abs, one_mul, hsgn_f0]; exact hfd
        have h2 := (abs_lt.mp h1).1
        rw [hφ1, mul_one]; linarith
      have hi_c : IntegrableOn (fun _ : R3 => |curl3D A₁ 0 k| / 2) (Metric.ball (0 : R3) (r / 2)) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hmono2 : ∫ _x in Metric.ball (0 : R3) (r / 2), |curl3D A₁ 0 k| / 2 ≤
          ∫ x in Metric.ball (0 : R3) (r / 2), sgn * (curl3D A₁ x k * φ x) :=
        setIntegral_mono_on hi_c (hi_box.mono_set hcb_sub) Metric.isOpen_ball.measurableSet hlow_ball
      have hvol_pos : 0 < (volume (Metric.ball (0 : R3) (r / 2))).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
      have hconst_int : ∫ _x in Metric.ball (0 : R3) (r / 2), |curl3D A₁ 0 k| / 2 =
          (volume (Metric.ball (0 : R3) (r / 2))).toReal * (|curl3D A₁ 0 k| / 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hpos_c : 0 < (volume (Metric.ball (0 : R3) (r / 2))).toReal * (|curl3D A₁ 0 k| / 2) := by positivity
      linarith
    rw [integral_const_mul] at hpos_int
    intro hz; rw [hz, mul_zero] at hpos_int; exact lt_irrefl 0 hpos_int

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
      ∀ x : R3, A₂ x = A₁ x + WithLp.toLp 2 (gradVec φ x)) :=
  MathlibExt.Analysis.Scattering.PartialDataNonlinearMagneticCalderon3D.isakov_partial_data_full_magSchrod_uniqueness_3D
    hL hMA1 hMA2 hMdA hMddA hMq hA₁_cd hA₂_cd hA₁_supp hA₂_supp hA₁_c hA₂_c hA₁_b hA₂_b
    hdA₁_b hdA₂_b hddA₁_b hddA₂_b hsmall1 hsmall2 hq₁_c hq₂_c hq₁_supp hq₂_supp hq₁_b hq₂_b
    hq₁_m hq₂_m hcoerc1 hcoerc2
    ((hasEqualWeakH1IsakovMagDtN_iff hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2).mp heq)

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
      ¬ HasEqualWeakH1IsakovMagDtN 1 A₁ A₁ (fun _ => 0) q := by
  obtain ⟨A₁, M_A, M_dA, M_ddA, hMA, hMdA, hMddA, hA1cd, hA1s, hA1c, hA1b, hdA1b, hddA1b,
    hsmall, hcoerc, hcurl_ne, hsep1, hsep2⟩ :=
    MathlibExt.Analysis.Scattering.PartialDataNonlinearMagneticCalderon3D.concrete_isakov_partial_data_mag_witness_3D
  have hq_bd : ∀ x ∈ closedBox3 1, |MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D x| ≤ 1 := fun x _ => by
    unfold MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D
    have h0 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg (x := x 0)
    have h1 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg (x := x 1)
    have h2 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg (x := x 2)
    have l0 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.le_one (x := x 0)
    have l1 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.le_one (x := x 1)
    have l2 := MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.le_one (x := x 2)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul l0 l1 h1 zero_le_one) l2 h2 (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num)
  have hq_nn : ∀ x ∈ closedBox3 1, 0 ≤ MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D x := fun x _ => by
    unfold MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D
    exact mul_nonneg (mul_nonneg
      MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg
      MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg)
      MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump1D.nonneg
  refine ⟨A₁, MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D,
    M_A, M_dA, M_ddA, hMA, hMdA, hMddA, hA1cd, hA1c, hA1s, hA1b, hdA1b, hddA1b,
    hsmall, hcoerc, hcurl_ne,
    MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D_contDiff.continuous,
    hq_bd, hq_nn, ?_, ?_⟩
  · intro heq
    exact hsep1 ((hasEqualWeakH1IsakovMagDtN_iff (by norm_num : (0 : ℝ) < 1) hMA le_rfl (by norm_num : (0 : ℝ) ≤ 1)
      hA1c continuous_const hA1b (fun _ _ => by simp) continuous_const continuous_const
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      hcoerc (by norm_num)).mp heq)
  · intro heq
    exact hsep2 ((hasEqualWeakH1IsakovMagDtN_iff (by norm_num : (0 : ℝ) < 1) hMA hMA (by norm_num : (0 : ℝ) ≤ 1)
      hA1c hA1c hA1b hA1b continuous_const
      MathlibExt.Analysis.Scattering.NonlinearMagneticSchrodingerCalderon3D.witnessBump3D_contDiff.continuous
      (fun _ _ => by norm_num) hq_bd (fun _ _ => le_rfl) hq_nn hcoerc hcoerc).mp heq)

end NonlinearMagneticSchrodingerCalderon3DChallenge
end
