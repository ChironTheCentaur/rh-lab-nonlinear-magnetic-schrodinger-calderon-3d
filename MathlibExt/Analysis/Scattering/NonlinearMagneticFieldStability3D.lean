/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D

/-!
# Unconditional Logarithmic Stability for 3D Nonlinear Magnetic Fields (Tzou 2008)

This module closes **Track D (`MAG-SCHROD-3D`) Rung 5**: quantitative unconditional explicit
`O((log(1/δ))^{-2/15})` `H⁻¹(Q_L)` logarithmic stability for the **full 3D magnetic field**
`curl3D A₁ - curl3D A₂` from noisy realizable weak `H¹(Q_L; ℂ)` Dirichlet-to-Neumann maps
`|weakMagSchrodDtN (A₁, q₁) (g, h) - weakMagSchrodDtN (A₂, q₂) (g, h)| ≤ δ ‖g‖ ‖h‖` — with
**ZERO** a priori equal-curl assumption, **ZERO** `HasMagFourierBound`, and **ZERO** smallness on
the electric potentials `q₁, q₂` (Tzou 2008 / Sun 1993 / NSU 1995).

## Main Proved Results
1. **`weakMagSchrod_noisy_general_complex_alessandrini_quasimode_3D`:** Noisy distinct-`A`
   complex Alessandrini-quasimode inequality on `H1CBox3 L` without equal-curl hypotheses.
2. **`boxFourier3D_curl3D_bound_of_sun_bound`:** Quantitative passage from uniform bounds on Sun's
   nonlinear magnetic integral `∫_{Q_L} e^{i ⟪-ξ, x⟫} (μ · ΔA) e^{ψ} dx` (via
   `sun_miracle_identity_3D`
   and exact 3D curl integration by parts) to componentwise Fourier bounds
   `‖boxFourier3D L (fun x => curl3D A₁ x k - curl3D A₂ x k) (-ξ)‖ ≤ ‖ξ‖ * B_sun`.
3. **`polarCauchy_cgo_sun_integral_noisy_bound`:** Quantitative polar-Cauchy CGO estimate bounding
   Sun's nonlinear magnetic integral by `(W₁ * W₂ / s) * δ + C_rem(ξ) / s`.
4. **`nonlinear_magField_log_stability_3D`:** Unconditional explicit `O((log(1/δ))^{-2/15})`
   `H⁻¹(Q_L)` logarithmic stability for every component `k ∈ Fin 3` of `curl3D A₁ - curl3D A₂`.
5. **`concrete_nonlinear_magField_stability_witness_3D`:** Explicit `C^∞` compactly supported
   non-vacuity witness with genuinely nonzero `curl3D A₁` and strictly positive `H⁻¹` pairing.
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
open MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D

namespace MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D

private lemma mfs_cont_finset_sum {α β γ : Type*} [TopologicalSpace α] [AddCommMonoid β]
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

/-! ## Section 1: Noisy Distinct-`A` Complex Alessandrini-Quasimode Bound -/

section NoisyDistinctAAlessandrini

private lemma mfs_norm_real_add_I_real_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ≤ 2 * B := by
  have h1 : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖Complex.I * (b : ℂ)‖ = |b| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have htri := norm_add_le (a : ℂ) (Complex.I * (b : ℂ))
  rw [h1, h2] at htri
  linarith only [htri, ha, hb]

private lemma mfs_cplx_diff_form_eq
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
      ∫ x in boxSetND e3 L,
        (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j w₁ x * conj (w₂ x) +
          Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * w₁ x * conj (dirDeriv e3 j w₂ x))) +
        (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * w₁ x * conj (w₂ x)) := by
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
      (mfs_cont_finset_sum _ fun j _ =>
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

/-- **Noisy Distinct-`A` Nonlinear Complex Alessandrini-Quasimode Bound (NO Equal-Curl!):**
Given a noisy realizable weak `H¹` magnetic DtN bound `HasWeakH1MagDtNBound ... δ` (`0 ≤ δ`)
for ANY two `C¹` magnetic potentials `A₁, A₂` and continuous coercive `q₁, q₂`, and ANY two `C²`
complex quasimodes `w₁, w₂`:
`‖∫_{Q_L} (∑_j (-i ΔA_j ∂_j w₁ w̄₂ + i ΔA_j w₁ ∂_j w̄₂) + (|A₁|² - |A₂|² + q₁ - q₂) w₁ w̄₂) dx‖`
`≤ 2 * δ * ‖g‖ * ‖h‖ + 2 * (M_B1 + M_B2) * (E₁ ‖h‖ + ‖g‖ E₂ + E₁ E₂)`! -/
theorem weakMagSchrod_noisy_general_complex_alessandrini_quasimode_3D
    {L M_A1 M_A2 M_q q_min δ : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMq : 0 ≤ M_q) (_hδ : 0 ≤ δ)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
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
      2 * δ * ‖g‖ * ‖h‖ + 2 * M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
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
    exact (htri.trans (add_le_add h1 h2)).trans_eq (by dsimp only [M_B]; ring)
  have hmulI_norm : ∀ z : H1CBox3 L, ‖mulI_H1C L z‖ = ‖z‖ := fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1C_norm_sq, h1C_norm_sq]
    change ‖-z.ofLp.2‖ ^ 2 + ‖z.ofLp.1‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2
    rw [norm_neg]; ring
  have hD_u : |D u₁ u₂| ≤ δ * ‖g‖ * ‖h‖ := by
    have ha := weakMagSchrod_alessandrini_sep_H1 hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 g h
    have hbd := hdtn g h
    change |weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g h -
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g h| ≤
      δ * ‖g‖ * ‖h‖ at hbd
    rw [ha] at hbd; exact hbd
  have hD_ui : |D u₁ (mulI_H1C L u₂)| ≤ δ * ‖g‖ * ‖h‖ := by
    have ha := weakMagSchrod_alessandrini_sep_H1 hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 g (mulI_H1C L h)
    rw [weakMagSchrodLift_mulI hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 h] at ha
    have hbd := hdtn g (mulI_H1C L h)
    change |weakMagSchrodDtN hL hMA1 hMq hA₁_c hA₁_b hq₁_c hq₁_b hq₁_m hcoerc1 g (mulI_H1C L h) -
      weakMagSchrodDtN hL hMA2 hMq hA₂_c hA₂_b hq₂_c hq₂_b hq₂_m hcoerc2 g (mulI_H1C L h)| ≤
      δ * ‖g‖ * ‖mulI_H1C L h‖ at hbd
    rw [ha, hmulI_norm h] at hbd; exact hbd
  have hreal_bound : ∀ (v₂ w₂' : H1CBox3 L), |D u₁ v₂| ≤ δ * ‖g‖ * ‖h‖ → ‖w₂' - v₂‖ ≤ E₂ →
      ‖w₂'‖ = ‖h‖ → |D g w₂'| ≤ δ * ‖g‖ * ‖h‖ + M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
    intro v₂ w₂' hDv hEv hnw
    have hdecomp : D g w₂' =
        D (g - u₁) w₂' + D g (w₂' - v₂) - D (g - u₁) (w₂' - v₂) + D u₁ v₂ := by
      simp only [map_sub, sub_apply]; ring
    rw [hdecomp]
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
    have ht0 := abs_add_le (D (g - u₁) w₂' + D g (w₂' - v₂) - D (g - u₁) (w₂' - v₂)) (D u₁ v₂)
    have ht1 := abs_sub (D (g - u₁) w₂' + D g (w₂' - v₂)) (D (g - u₁) (w₂' - v₂))
    have ht2 := abs_add_le (D (g - u₁) w₂') (D g (w₂' - v₂))
    exact (ht0.trans (add_le_add (ht1.trans (add_le_add (ht2.trans (add_le_add h1 h2)) h3))
      hDv)).trans_eq (by ring)
  have hD_re_le : |D g h| ≤ δ * ‖g‖ * ‖h‖ + M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) :=
    hreal_bound u₂ h hD_u hE2 rfl
  have hD_im_le : |D g (mulI_H1C L h)| ≤
      δ * ‖g‖ * ‖h‖ + M_B * (E₁ * ‖h‖ + ‖g‖ * E₂ + E₁ * E₂) := by
    refine hreal_bound (mulI_H1C L u₂) (mulI_H1C L h) hD_ui ?_ (hmulI_norm h)
    rw [← (mulI_H1C L).map_sub, hmulI_norm]; exact hE2
  have hcplx_eq := mfs_cplx_diff_form_eq hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
    hq₁_c hq₂_c hq₁_b hq₂_b hw₁ hw₂
  rw [← hcplx_eq]
  exact (mfs_norm_real_add_I_real_le hD_re_le hD_im_le).trans_eq (by ring)

end NoisyDistinctAAlessandrini

/-! ## Section 2: Quantitative Sun-Miracle Fourier Bound for `curl3D (A₁ - A₂)` -/

section QuantitativeSunMiracleBound

/-- **Quantitative Passage from Sun's Nonlinear Magnetic Integral to `curl3D` Fourier Modes:**
For ANY `C¹` vector field `A : R3 → EuclideanSpace ℝ (Fin 3)` vanishing outside `boxSetND e3 L`,
ANY frequency `ξ : R3`, and ANY `B_sun ≥ 0`: if Sun's nonlinear magnetic integral satisfies
`‖∫_{Q_L} e^{i ⟪ξ, x⟫} (μ · A(x)) e^{polarCauchy3D (B 0) (B 1) (μ · A) x} dx‖ ≤ B_sun`
for EVERY orthonormal basis `B` with `⟪-ξ, B 0⟫ = 0` and `⟪-ξ, B 1⟫ = 0`, then for EVERY component
`k : Fin 3`,
`‖boxFourier3D L (fun x => curl3D A x k) (-ξ)‖ ≤ ‖ξ‖ * B_sun`! -/
theorem boxFourier3D_curl3D_bound_of_sun_bound {L B_sun : ℝ} (hL : 0 < L) (hB_nn : 0 ≤ B_sun)
    {A : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => A x j))
    (hA_supp : ∀ x : R3, x ∉ boxSetND e3 L → A x = 0)
    (ξ : R3)
    (hsun : ∀ (B : OrthonormalBasis (Fin 3) ℝ R3),
      ⟪-ξ, B 0⟫ = 0 → ⟪-ξ, B 1⟫ = 0 →
      let μA : R3 → ℂ := fun x => (⟪A x, B 0⟫ : ℂ) - Complex.I * (⟪A x, B 1⟫ : ℂ)
      ‖∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * μA x *
          Complex.exp (polarCauchy3D (B 0) (B 1) μA x)‖ ≤ B_sun)
    (k : Fin 3) :
    ‖boxFourier3D L (fun x => curl3D A x k) (-ξ)‖ ≤ ‖ξ‖ * B_sun := by
  have hA_bdry : ∀ j : Fin 3, VanishesBoxBdryR L (fun x => A x j) := fun j m y hy => by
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
      refine ⟨boxPoint b3 m (L / 2 + ε / 2) y, ?_, ?_⟩
      · have hdiff : boxPoint b3 m (L / 2 + ε / 2) y - boxPoint b3 m (L / 2) y =
            (ε / 2) • b3 m := by
          apply b3.repr.injective; ext r
          simp only [map_sub, map_smul, b3.repr_apply_apply, OrthonormalBasis.repr_self,
            PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
          by_cases hr : r = m
          · subst hr
            rw [boxPoint_inner_same, boxPoint_inner_same]
            simp
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hr
            rw [boxPoint_inner_succAbove, boxPoint_inner_succAbove]
            simp [Fin.succAbove_ne m i]
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), b3.orthonormal.1 m,
          mul_one]; linarith
      · intro hmem
        have hle := (hmem m).2
        have hi : ⟪e3 m, boxPoint b3 m (L / 2 + ε / 2) y⟫ = L / 2 + ε / 2 :=
          boxPoint_inner_same b3 m (L / 2 + ε / 2) y
        linarith
    · apply hlim_zero
      intro ε hε
      refine ⟨boxPoint b3 m (-L / 2) y, by simp [hε], fun hmem => ?_⟩
      have hlt := (hmem m).1
      have hi : ⟪e3 m, boxPoint b3 m (-L / 2) y⟫ = -L / 2 :=
        boxPoint_inner_same b3 m (-L / 2) y
      linarith
  have horth_fourier_le : ∀ (B : OrthonormalBasis (Fin 3) ℝ R3),
      ⟪-ξ, B 0⟫ = 0 → ⟪-ξ, B 1⟫ = 0 →
      ‖boxFourier3D L (fun x => ⟪A x, B 0⟫) (-ξ)‖ ≤ B_sun := fun B hξ0 hξ1 => by
    have hdot_cd : ∀ v : R3, ContDiff ℝ 1 (fun x : R3 => ⟪A x, v⟫) := fun v => by
      have heq : (fun x : R3 => ⟪A x, v⟫) =
          fun x => A x 0 * v 0 + A x 1 * v 1 + A x 2 * v 2 := funext fun x => by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]; ring
      rw [heq]
      exact (((hA_c1 0).mul contDiff_const).add ((hA_c1 1).mul contDiff_const)).add
        ((hA_c1 2).mul contDiff_const)
    have hlin : ∀ (B' : OrthonormalBasis (Fin 3) ℝ R3), ⟪-ξ, B' 0⟫ = 0 → ⟪-ξ, B' 1⟫ = 0 →
        ‖boxFourier3D L (fun x => ⟪A x, B' 0⟫) (-ξ) -
          Complex.I * boxFourier3D L (fun x => ⟪A x, B' 1⟫) (-ξ)‖ ≤ B_sun := fun B' h0' h1' => by
      let μA : R3 → ℂ := fun x => (⟪A x, B' 0⟫ : ℂ) - Complex.I * (⟪A x, B' 1⟫ : ℂ)
      have hμ_cd : ContDiff ℝ 1 μA :=
        (Complex.ofRealCLM.contDiff.comp (hdot_cd (B' 0))).sub
          (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hdot_cd (B' 1))))
      have hμ_supp : ∀ x, x ∉ boxSetND e3 L → μA x = 0 := fun x hx => by
        dsimp only [μA]; rw [hA_supp x hx]; simp
      have hmir := sun_miracle_identity_3D hL hμ_cd hμ_supp (-ξ) B' h0' h1'
      have hbd := hsun B' h0' h1'
      have hi0 : IntegrableOn
          (fun x => Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (⟪A x, B' 0⟫ : ℂ))
          (boxSetND e3 L) volume :=
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp
            (hdot_cd (B' 0)).continuous)).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      have hi1 : IntegrableOn
          (fun x => Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (⟪A x, B' 1⟫ : ℂ))
          (boxSetND e3 L) volume :=
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul
          (Complex.continuous_ofReal.comp
            (hdot_cd (B' 1)).continuous)).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      have hsplit : (fun x : R3 => Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * μA x) =
          fun x => Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (⟪A x, B' 0⟫ : ℂ) -
            Complex.I * (Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * (⟪A x, B' 1⟫ : ℂ)) :=
        funext fun x => by dsimp only [μA]; ring
      have heq_f : boxFourier3D L (fun x => ⟪A x, B' 0⟫) (-ξ) -
            Complex.I * boxFourier3D L (fun x => ⟪A x, B' 1⟫) (-ξ) =
          ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * μA x := by
        unfold boxFourier3D
        rw [← integral_const_mul, ← integral_sub hi0 (hi1.const_mul Complex.I), ← hsplit]
      rw [heq_f, ← hmir]; exact hbd
    let signFn : Fin 3 → ℝ := fun i => if i = 0 then 1 else -1
    have hBf_on : Orthonormal ℝ (fun i : Fin 3 => signFn i • B i) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, signFn]; split_ifs <;> norm_num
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
    have hflip_bf : boxFourier3D L (fun x => ⟪A x, B_flip 1⟫) (-ξ) =
        -boxFourier3D L (fun x => ⟪A x, B 1⟫) (-ξ) := by
      unfold boxFourier3D
      rw [← integral_neg]
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
      dsimp only; rw [hBf1, inner_neg_right, Complex.ofReal_neg]; ring
    rw [hBf0, hflip_bf] at hminus
    set z0 : ℂ := boxFourier3D L (fun x => ⟪A x, B 0⟫) (-ξ)
    set z1 : ℂ := boxFourier3D L (fun x => ⟪A x, B 1⟫) (-ξ)
    have h2 : (2 : ℂ) * z0 = (z0 - Complex.I * z1) + (z0 - Complex.I * (-z1)) := by ring
    have hle : ‖(2 : ℂ) * z0‖ ≤ B_sun + B_sun := by
      rw [h2]; exact (norm_add_le _ _).trans (add_le_add hplus hminus)
    rw [norm_mul, Complex.norm_ofNat] at hle
    linarith
  let v : R3 := match k with
    | 0 => WithLp.toLp 2 ![0, -ξ 2, ξ 1]
    | 1 => WithLp.toLp 2 ![ξ 2, 0, -ξ 0]
    | 2 => WithLp.toLp 2 ![-ξ 1, ξ 0, 0]
  have hv_orth : ⟪ξ, v⟫ = 0 := by
    fin_cases k <;>
      (dsimp only [v]; rw [EuclideanSpace.inner_eq_star_dotProduct];
       simp [dotProduct, Fin.sum_univ_three]; ring)
  have hv_norm_le : ‖v‖ ≤ ‖ξ‖ := by
    have hsq : ‖v‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      fin_cases k <;>
        (simp only [v, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons];
         nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)])
    nlinarith [norm_nonneg v, norm_nonneg ξ]
  have hv_bf_le : ‖boxFourier3D L (fun x => ⟪A x, v⟫) (-ξ)‖ ≤ ‖ξ‖ * B_sun := by
    by_cases hv0 : v = 0
    · have hz : boxFourier3D L (fun x => ⟪A x, v⟫) (-ξ) = 0 := by unfold boxFourier3D; simp [hv0]
      rw [hz, norm_zero]; positivity
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let b0 : R3 := ‖v‖⁻¹ • v
      have hb0_norm : ‖b0‖ = 1 := by
        dsimp only [b0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      have hb0_orth : ⟪-ξ, b0⟫ = 0 := by
        dsimp only [b0]; rw [inner_neg_left, inner_smul_right, hv_orth, mul_zero, neg_zero]
      have hξ_ne : ξ ≠ 0 := by
        intro hξ0; apply hv0; subst hξ0
        fin_cases k <;> (ext j; fin_cases j <;> simp [v])
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
      let b2 : R3 := ‖ξ‖⁻¹ • ξ
      have hb2_norm : ‖b2‖ = 1 := by
        dsimp only [b2]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos),
          inv_mul_cancel₀ hξ_pos.ne']
      have hb02 : ⟪b0, b2⟫ = 0 := by
        dsimp only [b0, b2]; rw [inner_smul_left, inner_smul_right, real_inner_comm ξ v, hv_orth]
        simp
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
        have h : b2 0 * b0 0 + b2 1 * b0 1 + b2 2 * b0 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hb02
        linarith only [h]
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
        fin_cases i <;> fin_cases j
        · simp [hb0_norm]
        · simpa using hb01
        · simpa using hb02
        · rw [real_inner_comm]; simpa using hb01
        · simp [hb1_norm]
        · simpa using hb12
        · rw [real_inner_comm]; simpa using hb02
        · rw [real_inner_comm]; simpa using hb12
        · simp [hb2_norm]
      let B : OrthonormalBasis (Fin 3) ℝ R3 :=
        OrthonormalBasis.mk hB_on
          (by
            have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
            exact (hB_on.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge)
      have hB0 : B 0 = b0 := by simp [B]
      have hB1 : B 1 = b1 := by simp [B]
      have hB1_orth : ⟪-ξ, B 1⟫ = 0 := by
        have hξ_eq : ξ = ‖ξ‖ • b2 := by
          dsimp only [b2]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
        rw [hB1, hξ_eq, inner_neg_left, inner_smul_left, real_inner_comm b1 b2, hb12]
        simp
      have hbf0 := horth_fourier_le B (by rw [hB0]; exact hb0_orth) hB1_orth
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
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos]
      calc ‖v‖ * ‖boxFourier3D L (fun x => ⟪A x, B 0⟫) (-ξ)‖
          ≤ ‖v‖ * B_sun := mul_le_mul_of_nonneg_left hbf0 hv_pos.le
        _ ≤ ‖ξ‖ * B_sun := mul_le_mul_of_nonneg_right hv_norm_le hB_nn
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
  rw [hcurl_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact hv_bf_le

end QuantitativeSunMiracleBound

/-! ## Section 3: Quantitative Polar-Cauchy CGO Bound on Sun's Nonlinear Magnetic Integral -/

section QuantitativePolarCauchyCGO

/-- **Quantitative Polar-Cauchy CGO Bound on Sun's Nonlinear Magnetic Integral (Noisy DtN):**
Under a noisy realizable weak `H¹` DtN bound `HasWeakH1MagDtNBound ... δ` (`0 ≤ δ`), for compactly
supported `C²` magnetic potentials `A₁, A₂`, continuous coercive `q₁, q₂`, ANY frequency `ξ : R3`,
ANY orthonormal basis `B` with `⟪-ξ, B 0⟫ = 0` and `⟪-ξ, B 1⟫ = 0`, and ANY large parameter `s ≥ 1`
satisfying `‖ξ‖ ^ 2 + 1 ≤ s` and the contraction threshold:
`‖∫_{Q_L} e^{i ⟪ξ, x⟫} (μ · ΔA(x)) e^{polarCauchy3D (B 0) (B 1) (μ · ΔA) x} dx‖`
`≤ (δ / s) * W₁ * W₂ + C_rem(ξ) / s`! -/
private lemma mfs_norm_embH1Mag_eq {L : ℝ} (hL : 0 < L) {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) :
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
      mfs_cont_finset_sum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (hre1.continuous_fderiv (by simp))).pow 2
    have hc_gi : Continuous (fun x => ∑ j : Fin 3, (gradVec (fun y => (w y).im) x j) ^ 2) :=
      mfs_cont_finset_sum _ fun j _ =>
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

private lemma mfs_conj_H1_norm_sq {w : R3 → ℂ} (hw : ContDiff ℝ 1 w) (x : R3) :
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

private noncomputable def mfsRemFun
    (s β : ℝ) (A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)) (q₁ q₂ : R3 → ℝ)
    (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3) (ψ₁ ψ₂ r1S r2S : R3 → ℂ) : R3 → ℂ :=
  let ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
  let μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
  fun x =>
    Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * Complex.exp (ψ₁ x + ψ₂ x) * (
      2 * (s : ℂ) * μΔA x * (r1S x + r2S x + r1S x * r2S x) +
      (-2 * Complex.I * ((β - s : ℝ) : ℂ) * (⟪ΔA x, B 1⟫ : ℂ)) * (1 + r1S x) * (1 + r2S x) +
      (∑ j : Fin 3, ((ΔA x j : ℂ) *
        (-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x))) *
        (1 + r1S x) * (1 + r2S x) +
      (∑ j : Fin 3, (-Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r1S x)) * (1 + r2S x) +
      (∑ j : Fin 3, (Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r2S x)) * (1 + r1S x) +
      ((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * (1 + r1S x) * (1 + r2S x))

private lemma mfs_remFun_integral_bound
    {L M_A1 M_A2 M_dA M_q s β R0 G0 : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (_hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q)
    (hs_ge1 : 1 ≤ s) (hs_pos : 0 < s) (hβ_ge_s : s ≤ β) (hR0_nn : 0 ≤ R0) (hG0_nn : 0 ≤ G0)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3)
    (hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s))
    {ψ₁ ψ₂ r1S r2S : R3 → ℂ}
    (hψ1_cd : ContDiff ℝ 2 ψ₁) (hψ2_cd : ContDiff ℝ 2 ψ₂)
    (hr1S_cd : ContDiff ℝ 2 r1S) (hr2S_cd : ContDiff ℝ 2 r2S)
    (hψ1_b : ∀ x ∈ closedBox3 L, ‖ψ₁ x‖ ≤ 2 * Real.sqrt 2 * L * M_A1)
    (hψ2_b : ∀ x ∈ closedBox3 L, ‖ψ₂ x‖ ≤ 2 * Real.sqrt 2 * L * M_A2)
    (hdψ1_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₁ x‖ ≤
      6 * Real.sqrt 2 * L * M_dA)
    (hdψ2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₂ x‖ ≤
      6 * Real.sqrt 2 * L * M_dA)
    (hr1_L2 : ∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2 ≤ (R0 / s) ^ 2)
    (hr2_L2 : ∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2 ≤ (R0 / s) ^ 2)
    (hgr1_L2 : ∫ x in boxSetND e3 L,
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S x‖ ^ 2)) ^ 2 ≤ G0 ^ 2)
    (hgr2_L2 : ∫ x in boxSetND e3 L,
      (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S x‖ ^ 2)) ^ 2 ≤ G0 ^ 2) :
    let M_Amax : ℝ := max M_A1 M_A2
    let M_ψ1 : ℝ := 2 * Real.sqrt 2 * L * M_A1
    let M_ψ2 : ℝ := 2 * Real.sqrt 2 * L * M_A2
    let M_dψ : ℝ := 6 * Real.sqrt 2 * L * M_dA
    let E_ψ1 : ℝ := Real.exp M_ψ1
    let E_ψ2 : ℝ := Real.exp M_ψ2
    let C_b : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
      (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
    let C_rem : ℝ := E_ψ1 * E_ψ2 * (
      4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0 + L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      C_b * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      2 * M_Amax * G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0))
    ‖∫ x in boxSetND e3 L, mfsRemFun s β A₁ A₂ q₁ q₂ ξ B ψ₁ ψ₂ r1S r2S x‖ ≤ C_rem := by
  intro M_Amax M_ψ1 M_ψ2 M_dψ E_ψ1 E_ψ2 C_b C_rem
  set ξ' : R3 := -ξ
  set b : OrthonormalBasis (Fin 3) ℝ R3 := permBasis3 B
  set ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
  set μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
  set remFun : R3 → ℂ := mfsRemFun s β A₁ A₂ q₁ q₂ ξ B ψ₁ ψ₂ r1S r2S
  have hX := measurableSet_boxSetND e3 L
  have hvol : ∫ _x in boxSetND e3 L, (1 : ℝ) = L ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND e3 hL,
      ENNReal.toReal_ofReal (by positivity)]
  set g1 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S x‖ ^ 2)
  set g2 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S x‖ ^ 2)
  have hpt_rem : ∀ x ∈ boxSetND e3 L, ‖remFun x‖ ≤
      E_ψ1 * E_ψ2 * (
        4 * s * M_Amax * (‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        C_b * (1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖) +
        2 * M_Amax * (g1 x * (1 + ‖r2S x‖) + g2 x * (1 + ‖r1S x‖))) := by
    intro x hx
    have hcl := boxSetND_subset_closedBox3 L hx
    have hΔA_le : ‖ΔA x‖ ≤ 2 * M_Amax := by
      have h1 := (hA₁_b x hcl).trans (le_max_left M_A1 M_A2)
      have h2 := (hA₂_b x hcl).trans (le_max_right M_A1 M_A2)
      dsimp only [ΔA, M_Amax]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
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
      nlinarith only [hsq, hpy, norm_nonneg (μΔA x), norm_nonneg (ΔA x), hΔA_le]
    have h12 : ‖1 + r1S x‖ * ‖1 + r2S x‖ ≤ 1 + ‖r1S x‖ + ‖r2S x‖ + ‖r1S x‖ * ‖r2S x‖ := by
      have h1 := norm_add_le (1 : ℂ) (r1S x)
      have h2 := norm_add_le (1 : ℂ) (r2S x)
      rw [norm_one] at h1 h2
      nlinarith only [h1, h2, norm_nonneg (1 + r1S x), norm_nonneg (1 + r2S x)]
    have hexp_le : ‖Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) * Complex.exp (ψ₁ x + ψ₂ x)‖ ≤
        E_ψ1 * E_ψ2 := by
      rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.exp_add, norm_mul,
        Complex.norm_exp, Complex.norm_exp]
      exact mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ1_b x hcl)))
        (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hψ2_b x hcl)))
        (Real.exp_pos _).le (Real.exp_pos _).le
    have hcs_vec : ∀ z : Fin 3 → ℂ, ‖∑ j : Fin 3, (ΔA x j : ℂ) * z j‖ ≤
        2 * M_Amax * Real.sqrt (∑ j : Fin 3, ‖z j‖ ^ 2) := fun z => by
      have h1 : ‖∑ j : Fin 3, (ΔA x j : ℂ) * z j‖ ≤ ∑ j : Fin 3, |ΔA x j| * ‖z j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcs : (∑ j : Fin 3, |ΔA x j| * ‖z j‖) ^ 2 ≤
          (∑ j : Fin 3, |ΔA x j| ^ 2) * (∑ j : Fin 3, ‖z j‖ ^ 2) := by
        simp only [Fin.sum_univ_three]
        nlinarith only [sq_nonneg (|ΔA x 0| * ‖z 1‖ - |ΔA x 1| * ‖z 0‖),
          sq_nonneg (|ΔA x 0| * ‖z 2‖ - |ΔA x 2| * ‖z 0‖),
          sq_nonneg (|ΔA x 1| * ‖z 2‖ - |ΔA x 2| * ‖z 1‖)]
      have hda : ∑ j : Fin 3, |ΔA x j| ^ 2 = ‖ΔA x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      have hsq : (∑ j : Fin 3, |ΔA x j| * ‖z j‖) ^ 2 ≤
          (2 * M_Amax * Real.sqrt (∑ j : Fin 3, ‖z j‖ ^ 2)) ^ 2 := by
        rw [hda] at hcs
        have hda2 : ‖ΔA x‖ ^ 2 ≤ (2 * M_Amax) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hΔA_le 2
        calc (∑ j : Fin 3, |ΔA x j| * ‖z j‖) ^ 2
            ≤ ‖ΔA x‖ ^ 2 * ∑ j : Fin 3, ‖z j‖ ^ 2 := hcs
          _ ≤ (2 * M_Amax) ^ 2 * ∑ j : Fin 3, ‖z j‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hda2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = (2 * M_Amax * Real.sqrt (∑ j : Fin 3, ‖z j‖ ^ 2)) ^ 2 := by
              symm; rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hnn_l : 0 ≤ ∑ j : Fin 3, |ΔA x j| * ‖z j‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
      have hnn_r : 0 ≤ 2 * M_Amax * Real.sqrt (∑ j : Fin 3, ‖z j‖ ^ 2) := by
        dsimp only [M_Amax]; positivity
      nlinarith only [h1, hsq, hnn_l, hnn_r]
    have hdψ_cs : Real.sqrt (∑ j : Fin 3,
          ‖-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x‖ ^ 2) ≤
        2 * Real.sqrt 3 * M_dψ := by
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
        have htri := norm_add_le (-Complex.I * dirDeriv e3 j ψ₁ x)
          (Complex.I * dirDeriv e3 j ψ₂ x)
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_I,
          one_mul] at htri
        nlinarith only [htri, sq_nonneg (‖dirDeriv e3 j ψ₁ x‖ - ‖dirDeriv e3 j ψ₂ x‖),
          norm_nonneg (-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x)]
      have h1 : ∑ j : Fin 3, ‖dirDeriv b j ψ₁ x‖ ^ 2 ≤ 3 * M_dψ ^ 2 := by
        rw [Fin.sum_univ_three]
        linarith only [pow_le_pow_left₀ (norm_nonneg _) (hdψ1_b 0 x hcl) 2,
          pow_le_pow_left₀ (norm_nonneg _) (hdψ1_b 1 x hcl) 2,
          pow_le_pow_left₀ (norm_nonneg _) (hdψ1_b 2 x hcl) 2]
      have h2 : ∑ j : Fin 3, ‖dirDeriv b j ψ₂ x‖ ^ 2 ≤ 3 * M_dψ ^ 2 := by
        rw [Fin.sum_univ_three]
        linarith only [pow_le_pow_left₀ (norm_nonneg _) (hdψ2_b 0 x hcl) 2,
          pow_le_pow_left₀ (norm_nonneg _) (hdψ2_b 1 x hcl) 2,
          pow_le_pow_left₀ (norm_nonneg _) (hdψ2_b 2 x hcl) 2]
      rw [hinv1, hinv2] at hle
      have hsq : ∑ j : Fin 3,
          ‖-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x‖ ^ 2 ≤
          (2 * Real.sqrt 3 * M_dψ) ^ 2 := by
        have h3 : (2 * Real.sqrt 3 * M_dψ) ^ 2 = 12 * M_dψ ^ 2 := by
          calc (2 * Real.sqrt 3 * M_dψ) ^ 2 = 4 * (Real.sqrt 3) ^ 2 * M_dψ ^ 2 := by ring
            _ = 4 * 3 * M_dψ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
            _ = 12 * M_dψ ^ 2 := by ring
        linarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by dsimp only [M_dψ]; positivity))
    dsimp only [remFun]; unfold mfsRemFun; dsimp only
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
        have h2 : ‖ξ‖ ^ 2 / (8 * s) ≤ ‖ξ‖ ^ 2 / 8 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : (0 : ℝ) < 8) (by linarith)
        linarith [hβ_sub_s]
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
        nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      have hle2 : 2 * M_Amax * (2 * Real.sqrt 3 * M_dψ) ≤ 2 * M_Amax * (‖ξ‖ + 4 * M_dψ) :=
        mul_le_mul_of_nonneg_left (by
          have hM : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
          nlinarith only [hsqrt3_le2, hM, norm_nonneg ξ]) (by dsimp only [M_Amax]; positivity)
      exact mul_le_mul (h1.trans hle2) h12 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by dsimp only [M_Amax, M_dψ]; positivity)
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
    dsimp only [C_b]; linarith
  have hr1_L1 := mfr_box3_L1_le_L2 hL hr1S_cd.continuous.norm (fun _ => norm_nonneg _)
    (div_nonneg hR0_nn hs_pos.le) hr1_L2
  have hr2_L1 := mfr_box3_L1_le_L2 hL hr2S_cd.continuous.norm (fun _ => norm_nonneg _)
    (div_nonneg hR0_nn hs_pos.le) hr2_L2
  have hr12_L1 := mfr_box3_prod_L1_le_L2 hr1S_cd.continuous.norm hr2S_cd.continuous.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (div_nonneg hR0_nn hs_pos.le)
    (div_nonneg hR0_nn hs_pos.le) hr1_L2 hr2_L2
  have hg1_c : Continuous g1 := Real.continuous_sqrt.comp (mfs_cont_finset_sum _ fun j _ =>
    (((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hr1S_cd.continuous_fderiv (by norm_num))).norm.pow 2))
  have hg2_c : Continuous g2 := Real.continuous_sqrt.comp (mfs_cont_finset_sum _ fun j _ =>
    (((ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
      (hr2S_cd.continuous_fderiv (by norm_num))).norm.pow 2))
  have hg1_L1 := mfr_box3_L1_le_L2 hL hg1_c (fun _ => Real.sqrt_nonneg _) hG0_nn hgr1_L2
  have hg2_L1 := mfr_box3_L1_le_L2 hL hg2_c (fun _ => Real.sqrt_nonneg _) hG0_nn hgr2_L2
  have hg1r2_L1 := mfr_box3_prod_L1_le_L2 hg1_c hr2S_cd.continuous.norm
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _) hG0_nn (div_nonneg hR0_nn hs_pos.le)
    hgr1_L2 hr2_L2
  have hg2r1_L1 := mfr_box3_prod_L1_le_L2 hg2_c hr1S_cd.continuous.norm
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _) hG0_nn (div_nonneg hR0_nn hs_pos.le)
    hgr2_L2 hr1_L2
  have hrem_c : Continuous remFun := by
    have hΔAc : Continuous ΔA := hA₁_c.sub hA₂_c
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
    have hΔAj : ∀ j : Fin 3, Continuous (fun x => (ΔA x j : ℂ)) := fun j =>
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp hΔAc)
    have hμΔc : Continuous μΔA :=
      (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)))
    have hexp_c : Continuous (fun x => Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) *
        Complex.exp (ψ₁ x + ψ₂ x)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).mul
      (Complex.continuous_exp.comp (hψ1_cd.continuous.add hψ2_cd.continuous))
    exact hexp_c.mul (((((((continuous_const.mul hμΔc).mul
      ((hr1S_cd.continuous.add hr2S_cd.continuous).add
        (hr1S_cd.continuous.mul hr2S_cd.continuous))).add
      (((continuous_const.mul (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const))).mul
        (continuous_const.add hr1S_cd.continuous)).mul
          (continuous_const.add hr2S_cd.continuous))).add
      (((mfs_cont_finset_sum _ fun j _ => (hΔAj j).mul ((continuous_const.mul (hd1 j)).add
        (continuous_const.mul (hd2 j)))).mul (continuous_const.add hr1S_cd.continuous)).mul
        (continuous_const.add hr2S_cd.continuous))).add
      ((mfs_cont_finset_sum _ fun j _ => (continuous_const.mul (hΔAj j)).mul (hdr1 j)).mul
        (continuous_const.add hr2S_cd.continuous))).add
      ((mfs_cont_finset_sum _ fun j _ => (continuous_const.mul (hΔAj j)).mul (hdr2 j)).mul
        (continuous_const.add hr1S_cd.continuous))).add
      (((Complex.continuous_ofReal.comp ((((hA₁_c.norm.pow 2).sub (hA₂_c.norm.pow 2)).add
        hq₁_c).sub hq₂_c)).mul (continuous_const.add hr1S_cd.continuous)).mul
        (continuous_const.add hr2S_cd.continuous)))
  have hi_norm := norm_integral_le_integral_norm (f := remFun)
    (μ := volume.restrict (boxSetND e3 L))
  have hrem_i : IntegrableOn (fun x => ‖remFun x‖) (boxSetND e3 L) volume :=
    (hrem_c.norm.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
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
      2 * M_Amax * (g1 x * (1 + ‖r2S x‖) + g2 x * (1 + ‖r1S x‖))) ≤ C_rem := by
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
    have hCb_nn : 0 ≤ C_b := by dsimp only [C_b, M_Amax, M_dψ]; positivity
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
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3)
      (mul_nonneg (Real.exp_pos M_ψ1).le (Real.exp_pos M_ψ2).le)
  exact hi_norm.trans (hmono.trans heval)

private lemma mfs_polarCauchy_decomp_integral
    {L s β : ℝ} (_hL : 0 < L)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)} (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3)
    {ψ₁ ψ₂ r1S r2S : R3 → ℂ}
    (hψ1_cd : ContDiff ℝ 2 ψ₁) (hψ2_cd : ContDiff ℝ 2 ψ₂)
    (hr1S_cd : ContDiff ℝ 2 r1S) (hr2S_cd : ContDiff ℝ 2 r2S)
    (hψ_sum : ∀ x : R3, ψ₁ x + ψ₂ x = polarCauchy3D (B 0) (B 1)
      (fun y => (⟪A₁ y - A₂ y, B 0⟫ : ℂ) - Complex.I * (⟪A₁ y - A₂ y, B 1⟫ : ℂ)) x) :
    let ξ' : R3 := -ξ
    let ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
    let μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ' + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ' - s • B 0, β • B 1⟩
    let v1S : R3 → ℂ := fun x => cgoPlaneWave ζ₁ x * Complex.exp (ψ₁ x) * (1 + r1S x)
    let v2S : R3 → ℂ := fun x => cgoPlaneWave ζ₂ x * Complex.exp (ψ₂ x) * (1 + r2S x)
    let w2S : R3 → ℂ := fun x => conj (v2S x)
    let I_sun : ℂ := ∫ x in boxSetND e3 L,
      Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) * μΔA x *
        Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)
    ∫ x in boxSetND e3 L,
      (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x * conj (w2S x) +
        Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
      (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x)) =
      2 * (s : ℂ) * I_sun +
        ∫ x in boxSetND e3 L, mfsRemFun s β A₁ A₂ q₁ q₂ ξ B ψ₁ ψ₂ r1S r2S x := by
  intro ξ' ΔA μΔA ζ₁ ζ₂ v1S v2S w2S I_sun
  have hv1S_cd : ContDiff ℝ 2 v1S :=
    (((contDiff_cgoPlaneWave ζ₁).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ1_cd)).mul
      (contDiff_const.add hr1S_cd)
  have hv2S_cd : ContDiff ℝ 2 v2S :=
    (((contDiff_cgoPlaneWave ζ₂).of_le (by simp)).mul (Complex.contDiff_exp.comp hψ2_cd)).mul
      (contDiff_const.add hr2S_cd)
  have hw2S_cd : ContDiff ℝ 2 w2S := Complex.conjCLE.contDiff.comp hv2S_cd
  have hprod_pw : ∀ x : R3, cgoPlaneWave ζ₁ x * cgoPlaneWave ζ₂ x =
      Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) := fun x => by
    unfold cgoPlaneWave; rw [← Complex.exp_add]; congr 1
    have hsum : evalR ζ₁ x + evalR ζ₂ x = (⟪-ξ', x⟫ : ℂ) := by
      unfold evalR; dsimp only [ζ₁, ζ₂]
      simp only [inner_add_left, inner_sub_left, inner_smul_left, neg_smul, inner_neg_left,
        conj_trivial, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg]
      push_cast; ring
    linear_combination Complex.I * hsum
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
  set remFun : R3 → ℂ := mfsRemFun s β A₁ A₂ q₁ q₂ ξ B ψ₁ ψ₂ r1S r2S
  have hpt_decomp : ∀ x : R3,
      (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x * conj (w2S x) +
        Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
      (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x)) =
      2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) * μΔA x *
        Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)) + remFun x := fun x => by
    have hcw : conj (w2S x) = v2S x := Complex.conj_conj (v2S x)
    have hcdw : ∀ j : Fin 3, conj (dirDeriv e3 j w2S x) = dirDeriv e3 j v2S x := fun j => by
      have hfd : HasFDerivAt (fun y => conj (v2S y))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ v2S x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x (hv2S_cd.differentiable (by norm_num) x).hasFDerivAt
      have heq : dirDeriv e3 j w2S x = conj (dirDeriv e3 j v2S x) := by
        unfold dirDeriv; rw [hfd.fderiv]; rfl
      rw [heq, Complex.conj_conj]
    have hv12 : v1S x * conj (w2S x) = Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) *
        Complex.exp (ψ₁ x + ψ₂ x) * (1 + r1S x) * (1 + r2S x) := by
      rw [hcw]; dsimp only [v1S, v2S]
      rw [Complex.exp_add]
      linear_combination (Complex.exp (ψ₁ x) * Complex.exp (ψ₂ x) * (1 + r1S x) * (1 + r2S x)) *
        hprod_pw x
    have hlead : ∑ j : Fin 3, (ΔA x j : ℂ) * (evalR ζ₁ (e3 j) - evalR ζ₂ (e3 j)) =
        2 * (s : ℂ) * μΔA x - 2 * Complex.I * ((β - s : ℝ) : ℂ) * (⟪ΔA x, B 1⟫ : ℂ) := by
      have he : ∀ j : Fin 3, evalR ζ₁ (e3 j) - evalR ζ₂ (e3 j) =
          ((2 * s * B 0 j : ℝ) : ℂ) - Complex.I * ((2 * β * B 1 j : ℝ) : ℂ) := fun j => by
        unfold evalR; dsimp only [ζ₁, ζ₂]
        simp only [inner_add_left, inner_sub_left, inner_smul_left, neg_smul, inner_neg_left,
          conj_trivial, e3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
        push_cast; ring
      simp_rw [he]
      have hsum : ∑ j : Fin 3, (ΔA x j : ℂ) *
          (((2 * s * B 0 j : ℝ) : ℂ) - Complex.I * ((2 * β * B 1 j : ℝ) : ℂ)) =
          2 * (s : ℂ) * (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (2 * (β : ℂ)) * (⟪ΔA x, B 1⟫ : ℂ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_three]; ring
      rw [hsum]; dsimp only [μΔA]; push_cast; ring
    have hsum_j :
        ∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x *
            conj (w2S x) +
          Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x)) =
        Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) * Complex.exp (ψ₁ x + ψ₂ x) * (
          (∑ j : Fin 3, (ΔA x j : ℂ) * (evalR ζ₁ (e3 j) - evalR ζ₂ (e3 j))) *
            (1 + r1S x) * (1 + r2S x) +
          (∑ j : Fin 3, (ΔA x j : ℂ) *
            (-Complex.I * dirDeriv e3 j ψ₁ x + Complex.I * dirDeriv e3 j ψ₂ x)) *
            (1 + r1S x) * (1 + r2S x) +
          (∑ j : Fin 3, -Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r1S x) * (1 + r2S x) +
          (∑ j : Fin 3, Complex.I * (ΔA x j : ℂ) * dirDeriv e3 j r2S x) * (1 + r1S x)) := by
      simp_rw [hcw, hcdw]
      dsimp only [v1S, v2S]
      simp_rw [hdv_formula ζ₁ ψ₁ r1S hψ1_cd hr1S_cd, hdv_formula ζ₂ ψ₂ r2S hψ2_cd hr2S_cd]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpw := hprod_pw x
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hΔ : ((A₁ x j - A₂ x j : ℝ) : ℂ) = (ΔA x j : ℂ) := rfl
      rw [hΔ, Complex.exp_add]; dsimp only [v1S, v2S]
      linear_combination
        ((ΔA x j : ℂ) * Complex.exp (ψ₁ x) * Complex.exp (ψ₂ x) * (
          (-Complex.I * ((Complex.I * evalR ζ₁ (e3 j) + dirDeriv e3 j ψ₁ x) * (1 + r1S x) +
            dirDeriv e3 j r1S x) * (1 + r2S x)) +
          (Complex.I * (1 + r1S x) * ((Complex.I * evalR ζ₂ (e3 j) + dirDeriv e3 j ψ₂ x) *
            (1 + r2S x) + dirDeriv e3 j r2S x)))) * hpw +
        ((ΔA x j : ℂ) * Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) * Complex.exp (ψ₁ x) *
          Complex.exp (ψ₂ x) * (1 + r1S x) * (1 + r2S x) *
            (evalR ζ₂ (e3 j) - evalR ζ₁ (e3 j))) * hI2
    rw [hsum_j, hlead,
      mul_assoc (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ)), hv12, ← hψ_sum x]
    dsimp only [remFun, mfsRemFun]; ring
  have hmain_int : ∫ x in boxSetND e3 L,
      (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x * conj (w2S x) +
        Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
      (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x)) =
      2 * (s : ℂ) * I_sun + ∫ x in boxSetND e3 L, remFun x := by
    have hsun_i : IntegrableOn (fun x => 2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) *
        μΔA x * Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x))) (boxSetND e3 L) volume := by
      have hΔAc : Continuous ΔA := hA₁_c.sub hA₂_c
      have hμΔc : Continuous μΔA :=
        (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp (hΔAc.inner continuous_const)))
      have hψΔc : Continuous (polarCauchy3D (B 0) (B 1) μΔA) := by
        have h : polarCauchy3D (B 0) (B 1) μΔA = fun x => ψ₁ x + ψ₂ x :=
          funext fun x => (hψ_sum x).symm
        rw [h]; exact hψ1_cd.continuous.add hψ2_cd.continuous
      have hc : Continuous (fun x => 2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) *
          μΔA x * Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x))) :=
        continuous_const.mul (((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul hμΔc).mul
          (Complex.continuous_exp.comp hψΔc))
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hrem_i : IntegrableOn remFun (boxSetND e3 L) volume := by
      have htot_i : IntegrableOn (fun x =>
          (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x *
              conj (w2S x) +
            Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
          (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x)))
          (boxSetND e3 L) volume := by
        have hΔAj : ∀ j : Fin 3, Continuous (fun x => ((A₁ x j - A₂ x j : ℝ) : ℂ)) := fun j =>
          Complex.continuous_ofReal.comp
            (((EuclideanSpace.proj j).continuous.comp hA₁_c).sub
              ((EuclideanSpace.proj j).continuous.comp hA₂_c))
        have hd1 : ∀ j : Fin 3, Continuous (dirDeriv e3 j v1S) := fun j =>
          (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
            (hv1S_cd.continuous_fderiv (by norm_num))
        have hd2 : ∀ j : Fin 3, Continuous (dirDeriv e3 j w2S) := fun j =>
          (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp
            (hw2S_cd.continuous_fderiv (by norm_num))
        have hc : Continuous (fun x =>
            (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x *
                conj (w2S x) +
              Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
            (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x))) :=
          (mfs_cont_finset_sum _ fun j _ =>
            ((((continuous_const.mul (hΔAj j)).mul (hd1 j)).mul
              (Complex.continuous_conj.comp hw2S_cd.continuous)).add
            (((continuous_const.mul (hΔAj j)).mul hv1S_cd.continuous).mul
              (Complex.continuous_conj.comp (hd2 j))))).add
          (((Complex.continuous_ofReal.comp
              ((((hA₁_c.norm.pow 2).sub (hA₂_c.norm.pow 2)).add hq₁_c).sub hq₂_c)).mul
                hv1S_cd.continuous).mul
            (Complex.continuous_conj.comp hw2S_cd.continuous))
        exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
          (boxSetND_subset_closedBox3 L)
      have heq : remFun = fun x =>
          ((∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x *
              conj (w2S x) +
            Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
          (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x))) -
          2 * (s : ℂ) * (Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) * μΔA x *
            Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)) :=
        funext fun x => by rw [hpt_decomp x]; ring
      rw [heq]; exact htot_i.sub hsun_i
    simp_rw [hpt_decomp]
    rw [integral_add hsun_i hrem_i, integral_const_mul]
  exact hmain_int

private lemma mfs_polarCauchy_cgo_zeta_and_trem
    {L M_A1 M_A2 M_dA s : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (_hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hs_ge1 : 1 ≤ s)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3)
    (hξ_B0 : ⟪-ξ, B 0⟫ = 0) (hξ_B1 : ⟪-ξ, B 1⟫ = 0) (hs_ge_xi2 : ‖ξ‖ ^ 2 + 1 ≤ s)
    {ψ₁ ψ₂ : R3 → ℂ}
    (hψ1_pde : ∀ x : R3, Complex.I * (dirDeriv B 0 ψ₁ x - Complex.I * dirDeriv B 1 ψ₁ x) =
      (⟪A₁ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x, B 1⟫ : ℂ))
    (hψ2_pde : ∀ x : R3, Complex.I * (dirDeriv B 0 ψ₂ x - Complex.I * dirDeriv B 1 ψ₂ x) =
      -((⟪A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₂ x, B 1⟫ : ℂ)))
    (hdψ1_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₁ x‖ ≤
      6 * Real.sqrt 2 * L * M_dA)
    (hdψ2_b : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv (permBasis3 B) j ψ₂ x‖ ≤
      6 * Real.sqrt 2 * L * M_dA) :
    let b := permBasis3 B
    let ξ' := -ξ
    let β := Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
    let M_Amax := max M_A1 M_A2
    let M_dψ := 6 * Real.sqrt 2 * L * M_dA
    let M_Trem := 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ)
    let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ' + s • B 0, (-β) • B 1⟩
    let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ' - s • B 0, β • B 1⟩
    cdot ζ₁ ζ₁ = 0 ∧ cdot ζ₂ ζ₂ = 0 ∧
    (∀ x ∈ closedBox3 L,
      ‖2 * (((1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₁ (b j) * (⟪b j, A₁ x⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₁ (b j) * dirDeriv b j ψ₁ x))‖ ≤ M_Trem) ∧
    (∀ x ∈ closedBox3 L,
      ‖2 * (((-1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₂ (b j) * (⟪b j, A₂ x⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₂ (b j) * dirDeriv b j ψ₂ x))‖ ≤ M_Trem) := by
  intro b ξ' β M_Amax M_dψ M_Trem ζ₁ ζ₂
  obtain ⟨hb0, hb1, hb2⟩ := permBasis3_apply B
  have hs_pos : 0 < s := by linarith
  have hβ_ge_s : s ≤ β := by
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
      _ ≤ Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])
  have hβ_pos : 0 < β := lt_of_lt_of_le hs_pos hβ_ge_s
  have hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s) := by
    have hmul : (β - s) * (β + s) = ‖ξ‖ ^ 2 / 4 := by
      have hsq : β ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := Real.sq_sqrt (by positivity)
      nlinarith
    have h2s : 2 * s ≤ β + s := by linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * s)]
    nlinarith
  have hξ0 : ⟪ξ', B 0⟫ = 0 := hξ_B0
  have hξ1 : ⟪ξ', B 1⟫ = 0 := hξ_B1
  have hξ'_norm : ‖ξ'‖ = ‖ξ‖ := norm_neg ξ
  let μA₁ : R3 → ℂ := fun x => (⟪A₁ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x, B 1⟫ : ℂ)
  let μA₂ : R3 → ℂ := fun x => (⟪A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₂ x, B 1⟫ : ℂ)
  have hcdot1 : cdot ζ₁ ζ₁ = 0 := by
    have hre : ⟪ζ₁.re, ζ₁.re⟫ = ‖ξ'‖ ^ 2 / 4 + s ^ 2 := by
      dsimp only [ζ₁]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, B.orthonormal.1 0, hξ0,
        real_inner_comm ξ' (B 0)]
      ring
    have him : ⟪ζ₁.im, ζ₁.im⟫ = β ^ 2 := by
      dsimp only [ζ₁]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
        B.orthonormal.1 1]
      ring
    have hcr : ⟪ζ₁.re, ζ₁.im⟫ = 0 := by
      dsimp only [ζ₁]
      simp only [inner_add_left, inner_smul_left, inner_smul_right, conj_trivial,
        hξ1, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
      ring
    have hcr' : ⟪ζ₁.im, ζ₁.re⟫ = 0 := by rw [real_inner_comm]; exact hcr
    have hβsq : β ^ 2 = s ^ 2 + ‖ξ'‖ ^ 2 / 4 := by rw [hξ'_norm]; exact Real.sq_sqrt (by positivity)
    unfold cdot; rw [hre, him, hcr, hcr', hβsq]; push_cast; ring
  have hcdot2 : cdot ζ₂ ζ₂ = 0 := by
    have hre : ⟪ζ₂.re, ζ₂.re⟫ = ‖ξ'‖ ^ 2 / 4 + s ^ 2 := by
      dsimp only [ζ₂]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, B.orthonormal.1 0, hξ0,
        real_inner_comm ξ' (B 0)]
      ring
    have him : ⟪ζ₂.im, ζ₂.im⟫ = β ^ 2 := by
      dsimp only [ζ₂]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
        B.orthonormal.1 1]
      ring
    have hcr : ⟪ζ₂.re, ζ₂.im⟫ = 0 := by
      dsimp only [ζ₂]
      simp only [inner_sub_left, inner_smul_left, inner_smul_right, conj_trivial,
        hξ1, B.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
      ring
    have hcr' : ⟪ζ₂.im, ζ₂.re⟫ = 0 := by rw [real_inner_comm]; exact hcr
    have hβsq : β ^ 2 = s ^ 2 + ‖ξ'‖ ^ 2 / 4 := by rw [hξ'_norm]; exact Real.sq_sqrt (by positivity)
    unfold cdot; rw [hre, him, hcr, hcr', hβsq]; push_cast; ring
  have heval1 : evalR ζ₁ (b 0) = (-(1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) ∧
      evalR ζ₁ (b 1) = (s : ℂ) ∧ evalR ζ₁ (b 2) = Complex.I * ((-β : ℝ) : ℂ) := by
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
  have heval2 : evalR ζ₂ (b 0) = (-(1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) ∧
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
  have hTrem1 : ∀ x ∈ closedBox3 L,
      ‖2 * (((1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₁ (b j) * (⟪b j, A₁ x⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₁ (b j) * dirDeriv b j ψ₁ x))‖ ≤ M_Trem := fun x hx => by
    have hsplit :
        ((1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₁ (b j) * (⟪b j, A₁ x⟫ : ℂ)) -
          Complex.I * (∑ j : Fin 3, evalR ζ₁ (b j) * dirDeriv b j ψ₁ x) =
        (-(1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) * ((⟪b 0, A₁ x⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ x) +
        (-Complex.I * ((β - s : ℝ) : ℂ)) * ((⟪A₁ x, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ x) := by
      simp only [Fin.sum_univ_three, heval1.1, heval1.2.1, heval1.2.2]
      have hd1 : dirDeriv b 1 ψ₁ x = dirDeriv B 0 ψ₁ x := by unfold dirDeriv; rw [hb1]
      have hd2 : dirDeriv b 2 ψ₁ x = dirDeriv B 1 ψ₁ x := by unfold dirDeriv; rw [hb2]
      have ha1 : ⟪b 1, A₁ x⟫ = ⟪A₁ x, B 0⟫ := by rw [hb1, real_inner_comm]
      have ha2 : ⟪b 2, A₁ x⟫ = ⟪A₁ x, B 1⟫ := by rw [hb2, real_inner_comm]
      rw [hd1, hd2, ha1, ha2]
      have hp : (s : ℂ) * (Complex.I *
          (dirDeriv B 0 ψ₁ x - Complex.I * dirDeriv B 1 ψ₁ x) - μA₁ x) = 0 := by
        rw [hψ1_pde x, sub_self, mul_zero]
      dsimp only [μA₁] at hp
      push_cast; linear_combination -hp
    rw [hsplit, norm_mul, Complex.norm_ofNat]
    have hA_le : ‖A₁ x‖ ≤ M_Amax := (hA₁_b x hx).trans (le_max_left _ _)
    have ht1 : ‖(-(1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) *
        ((⟪b 0, A₁ x⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ x)‖ ≤
        (‖ξ‖ / 2) * (M_Amax + M_dψ) := by
      rw [norm_mul, show (-(1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) =
          ((-(1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hξ2 : |⟪ξ', B 2⟫| ≤ ‖ξ‖ := by
        have h := abs_real_inner_le_norm ξ' (B 2); rw [B.orthonormal.1 2, mul_one, hξ'_norm] at h
        exact h
      have hsec : ‖(⟪b 0, A₁ x⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ x‖ ≤ M_Amax + M_dψ := by
        have ha : ‖(⟪b 0, A₁ x⟫ : ℂ)‖ ≤ M_Amax := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (b 0) (A₁ x); rw [b.orthonormal.1 0, one_mul] at h
          exact h.trans hA_le
        have hd : ‖Complex.I * dirDeriv b 0 ψ₁ x‖ ≤ M_dψ := by
          rw [norm_mul, Complex.norm_I, one_mul]; exact hdψ1_b 0 x hx
        exact (norm_sub_le _ _).trans (add_le_add ha hd)
      calc (1 / 2 : ℝ) * |⟪ξ', B 2⟫| * ‖(⟪b 0, A₁ x⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ x‖
          ≤ ((1 / 2 : ℝ) * ‖ξ‖) * (M_Amax + M_dψ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hξ2 (by norm_num)) hsec (norm_nonneg _)
              (by positivity)
        _ = (‖ξ‖ / 2) * (M_Amax + M_dψ) := by ring
    have ht2 : ‖-Complex.I * ((β - s : ℝ) : ℂ) *
        ((⟪A₁ x, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ x)‖ ≤
        (1 / 8 : ℝ) * (M_Amax + M_dψ) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hβle : |β - s| ≤ 1 / 8 := by
        rw [abs_of_nonneg (by linarith)]
        refine hβ_sub_s.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsec : ‖(⟪A₁ x, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ x‖ ≤ M_Amax + M_dψ := by
        have ha : ‖(⟪A₁ x, B 1⟫ : ℂ)‖ ≤ M_Amax := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (A₁ x) (B 1); rw [B.orthonormal.1 1, mul_one] at h
          exact h.trans hA_le
        have hd : ‖Complex.I * dirDeriv B 1 ψ₁ x‖ ≤ M_dψ := by
          rw [norm_mul, Complex.norm_I, one_mul, show dirDeriv B 1 ψ₁ x = dirDeriv b 2 ψ₁ x by
            unfold dirDeriv; rw [hb2]]
          exact hdψ1_b 2 x hx
        exact (norm_sub_le _ _).trans (add_le_add ha hd)
      exact mul_le_mul hβle hsec (norm_nonneg _) (by norm_num)
    have htri := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hsum_nn : 0 ≤ M_Amax + M_dψ := by dsimp only [M_Amax, M_dψ]; positivity
    dsimp only [M_Trem]
    calc (2 : ℝ) * ‖(-(1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) *
            ((⟪b 0, A₁ x⟫ : ℂ) - Complex.I * dirDeriv b 0 ψ₁ x) +
          -Complex.I * ((β - s : ℝ) : ℂ) *
            ((⟪A₁ x, B 1⟫ : ℂ) - Complex.I * dirDeriv B 1 ψ₁ x)‖
        ≤ 2 * ((‖ξ‖ / 2) * (M_Amax + M_dψ) + (1 / 8 : ℝ) * (M_Amax + M_dψ)) :=
          mul_le_mul_of_nonneg_left htri (by norm_num)
      _ ≤ 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ) := by nlinarith only [norm_nonneg ξ, hsum_nn]
  have hTrem2 : ∀ x ∈ closedBox3 L,
      ‖2 * (((-1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₂ (b j) * (⟪b j, A₂ x⟫ : ℂ)) -
        Complex.I * (∑ j : Fin 3, evalR ζ₂ (b j) * dirDeriv b j ψ₂ x))‖ ≤ M_Trem := fun x hx => by
    have hsplit :
        ((-1 : ℝ) : ℂ) * (∑ j : Fin 3, evalR ζ₂ (b j) * (⟪b j, A₂ x⟫ : ℂ)) -
          Complex.I * (∑ j : Fin 3, evalR ζ₂ (b j) * dirDeriv b j ψ₂ x) =
        ((1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) * ((⟪b 0, A₂ x⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ x) +
        (-Complex.I * ((β - s : ℝ) : ℂ)) * ((⟪A₂ x, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ x) := by
      simp only [Fin.sum_univ_three, heval2.1, heval2.2.1, heval2.2.2]
      have hd1 : dirDeriv b 1 ψ₂ x = dirDeriv B 0 ψ₂ x := by unfold dirDeriv; rw [hb1]
      have hd2 : dirDeriv b 2 ψ₂ x = dirDeriv B 1 ψ₂ x := by unfold dirDeriv; rw [hb2]
      have ha1 : ⟪b 1, A₂ x⟫ = ⟪A₂ x, B 0⟫ := by rw [hb1, real_inner_comm]
      have ha2 : ⟪b 2, A₂ x⟫ = ⟪A₂ x, B 1⟫ := by rw [hb2, real_inner_comm]
      rw [hd1, hd2, ha1, ha2]
      have hp : (s : ℂ) * (Complex.I *
          (dirDeriv B 0 ψ₂ x - Complex.I * dirDeriv B 1 ψ₂ x) + μA₂ x) = 0 := by
        have h := hψ2_pde x
        rw [h]; ring
      dsimp only [μA₂] at hp
      push_cast; linear_combination hp
    rw [hsplit, norm_mul, Complex.norm_ofNat]
    have hA_le : ‖A₂ x‖ ≤ M_Amax := (hA₂_b x hx).trans (le_max_right _ _)
    have ht1 : ‖((1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) *
        ((⟪b 0, A₂ x⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ x)‖ ≤
        (‖ξ‖ / 2) * (M_Amax + M_dψ) := by
      rw [norm_mul, show ((1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) =
          (((1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hξ2 : |⟪ξ', B 2⟫| ≤ ‖ξ‖ := by
        have h := abs_real_inner_le_norm ξ' (B 2); rw [B.orthonormal.1 2, mul_one, hξ'_norm] at h
        exact h
      have hsec : ‖(⟪b 0, A₂ x⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ x‖ ≤ M_Amax + M_dψ := by
        have ha : ‖(⟪b 0, A₂ x⟫ : ℂ)‖ ≤ M_Amax := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (b 0) (A₂ x); rw [b.orthonormal.1 0, one_mul] at h
          exact h.trans hA_le
        have hd : ‖Complex.I * dirDeriv b 0 ψ₂ x‖ ≤ M_dψ := by
          rw [norm_mul, Complex.norm_I, one_mul]; exact hdψ2_b 0 x hx
        exact (norm_add_le _ _).trans (add_le_add ha hd)
      calc (1 / 2 : ℝ) * |⟪ξ', B 2⟫| * ‖(⟪b 0, A₂ x⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ x‖
          ≤ ((1 / 2 : ℝ) * ‖ξ‖) * (M_Amax + M_dψ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hξ2 (by norm_num)) hsec (norm_nonneg _)
              (by positivity)
        _ = (‖ξ‖ / 2) * (M_Amax + M_dψ) := by ring
    have ht2 : ‖-Complex.I * ((β - s : ℝ) : ℂ) *
        ((⟪A₂ x, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ x)‖ ≤
        (1 / 8 : ℝ) * (M_Amax + M_dψ) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hβle : |β - s| ≤ 1 / 8 := by
        rw [abs_of_nonneg (by linarith)]
        refine hβ_sub_s.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsec : ‖(⟪A₂ x, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ x‖ ≤ M_Amax + M_dψ := by
        have ha : ‖(⟪A₂ x, B 1⟫ : ℂ)‖ ≤ M_Amax := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h := abs_real_inner_le_norm (A₂ x) (B 1); rw [B.orthonormal.1 1, mul_one] at h
          exact h.trans hA_le
        have hd : ‖Complex.I * dirDeriv B 1 ψ₂ x‖ ≤ M_dψ := by
          rw [norm_mul, Complex.norm_I, one_mul, show dirDeriv B 1 ψ₂ x = dirDeriv b 2 ψ₂ x by
            unfold dirDeriv; rw [hb2]]
          exact hdψ2_b 2 x hx
        exact (norm_add_le _ _).trans (add_le_add ha hd)
      exact mul_le_mul hβle hsec (norm_nonneg _) (by norm_num)
    have htri := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hsum_nn : 0 ≤ M_Amax + M_dψ := by dsimp only [M_Amax, M_dψ]; positivity
    dsimp only [M_Trem]
    calc (2 : ℝ) * ‖((1 / 2 : ℝ) * ⟪ξ', B 2⟫ : ℂ) *
            ((⟪b 0, A₂ x⟫ : ℂ) + Complex.I * dirDeriv b 0 ψ₂ x) +
          -Complex.I * ((β - s : ℝ) : ℂ) *
            ((⟪A₂ x, B 1⟫ : ℂ) + Complex.I * dirDeriv B 1 ψ₂ x)‖
        ≤ 2 * ((‖ξ‖ / 2) * (M_Amax + M_dψ) + (1 / 8 : ℝ) * (M_Amax + M_dψ)) :=
          mul_le_mul_of_nonneg_left htri (by norm_num)
      _ ≤ 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ) := by nlinarith only [norm_nonneg ξ, hsum_nn]
  exact ⟨hcdot1, hcdot2, hTrem1, hTrem2⟩

private lemma mfs_W_mono
    {L L_tor s β E_β E_a E_b M_dψ P_a P_b : ℝ}
    (hL : 0 < L) (hLt : 0 ≤ L_tor) (hs : 0 < s) (hEa : 0 ≤ E_a) (hE : E_a ≤ E_b)
    (hPa : 0 ≤ P_a) (hP : P_a ≤ P_b) :
    Real.sqrt (2 * E_β ^ 2 * E_a ^ 2 *
      ((1 + 8 * β ^ 2 + 12 * M_dψ ^ 2) *
          (L ^ 3 + L_tor ^ 3 * (4 * L * P_a / (Real.pi * s)) ^ 2) +
        3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * P_a) ^ 2)) ≤
    Real.sqrt (2 * E_β ^ 2 * E_b ^ 2 *
      ((1 + 8 * β ^ 2 + 12 * M_dψ ^ 2) *
          (L ^ 3 + L_tor ^ 3 * (4 * L * P_b / (Real.pi * s)) ^ 2) +
        3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * P_b) ^ 2)) := by
  gcongr

private lemma mfs_polarCauchy_psi_bounds
    {L M_A1 M_A2 M_dA M_ddA : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_supp : ∀ x : R3, x ∉ boxSetND e3 L → A₁ x = 0)
    (hA₂_supp : ∀ x : R3, x ∉ boxSetND e3 L → A₂ x = 0)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₂ y j)) x| ≤ M_ddA)
    (B : OrthonormalBasis (Fin 3) ℝ R3) :
    let b := permBasis3 B
    let ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
    let μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
    let μA₁ : R3 → ℂ := fun x => (⟪A₁ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x, B 1⟫ : ℂ)
    let μA₂ : R3 → ℂ := fun x => (⟪A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₂ x, B 1⟫ : ℂ)
    let ψ₁ : R3 → ℂ := polarCauchy3D (B 0) (B 1) μA₁
    let ψ₂ : R3 → ℂ := polarCauchy3D (B 0) (B 1) (fun x => -μA₂ x)
    let M_ψ1 : ℝ := 2 * Real.sqrt 2 * L * M_A1
    let M_ψ2 : ℝ := 2 * Real.sqrt 2 * L * M_A2
    let M_dψ : ℝ := 6 * Real.sqrt 2 * L * M_dA
    let M_ddψ : ℝ := 54 * Real.sqrt 2 * L * M_ddA
    ContDiff ℝ 2 ψ₁ ∧ ContDiff ℝ 2 ψ₂ ∧
    (∀ x : R3, Complex.I * (dirDeriv B 0 ψ₁ x - Complex.I * dirDeriv B 1 ψ₁ x) = μA₁ x) ∧
    (∀ x : R3, Complex.I * (dirDeriv B 0 ψ₂ x - Complex.I * dirDeriv B 1 ψ₂ x) = -μA₂ x) ∧
    (∀ x : R3, ψ₁ x + ψ₂ x = polarCauchy3D (B 0) (B 1) μΔA x) ∧
    (∀ x ∈ closedBox3 L, ‖ψ₁ x‖ ≤ M_ψ1) ∧
    (∀ x ∈ closedBox3 L, ‖ψ₂ x‖ ≤ M_ψ2) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j ψ₁ x‖ ≤ M_dψ) ∧
    (∀ j : Fin 3, ∀ x ∈ closedBox3 L, ‖dirDeriv b j ψ₂ x‖ ≤ M_dψ) ∧
    (∀ x ∈ closedBox3 L, ‖laplacian ψ₁ x‖ ≤ M_ddψ) ∧
    (∀ x ∈ closedBox3 L, ‖laplacian ψ₂ x‖ ≤ M_ddψ) := by
  intro b ΔA μΔA μA₁ μA₂ ψ₁ ψ₂ M_ψ1 M_ψ2 M_dψ M_ddψ
  obtain ⟨hμ1_cd, hμ1_supp, hμ1_bd, hdμ1_bd, hddμ1_bd⟩ :=
    mfr_muA_c2_bounds hL hMA1 B b hA₁_cd hA₁_supp hA₁_b hdA₁_b hddA₁_b
  obtain ⟨hμ2_cd, hμ2_supp, hμ2_bd, hdμ2_bd, hddμ2_bd⟩ :=
    mfr_muA_c2_bounds hL hMA2 B b hA₂_cd hA₂_supp hA₂_b hdA₂_b hddA₂_b
  obtain ⟨hψ1_cd, hdψ1_eq, hddψ1_eq⟩ := polarCauchy3D_contDiff2 hL B b hμ1_cd hμ1_supp
  obtain ⟨_, _, hψ1_pde⟩ := polarCauchy3D_contDiff1_fderiv_and_pde hL B
    (hμ1_cd.of_le (by norm_num)) hμ1_supp
  obtain ⟨hψ2_cd, hdψ2_eq, hddψ2_eq⟩ := polarCauchy3D_contDiff2 hL B b hμ2_cd.neg
    (fun x hx => by simp [hμ2_supp x hx])
  obtain ⟨_, _, hψ2_pde⟩ := polarCauchy3D_contDiff1_fderiv_and_pde hL B
    (hμ2_cd.neg.of_le (by norm_num)) (fun x hx => by simp [hμ2_supp x hx])
  have hψ_sum : ∀ x : R3, ψ₁ x + ψ₂ x = polarCauchy3D (B 0) (B 1) μΔA x := fun x => by
    have hμΔ_eq : μΔA = fun y => μA₁ y - μA₂ y := funext fun y => by
      dsimp only [μΔA, μA₁, μA₂, ΔA]; rw [inner_sub_left, inner_sub_left]; push_cast; ring
    have hsub := polarCauchy3D_sub hL B hμ1_cd.continuous hμ2_cd.continuous hμ1_supp hμ2_supp x
    have hneg := polarCauchy3D_neg (B 0) (B 1) μA₂ x
    rw [hμΔ_eq]
    change polarCauchy3D (B 0) (B 1) μA₁ x + polarCauchy3D (B 0) (B 1) (fun y => -μA₂ y) x =
      polarCauchy3D (B 0) (B 1) (fun y => μA₁ y - μA₂ y) x
    rw [hsub, hneg]; ring
  have hψ1_b : ∀ x ∈ closedBox3 L, ‖ψ₁ x‖ ≤ M_ψ1 := fun x hx => by
    have h := norm_polarCauchy3D_le (M := Real.sqrt 2 * M_A1) hL (by positivity) B
      hμ1_cd.continuous hμ1_supp hμ1_bd hx
    dsimp only [M_ψ1]; linarith
  have hψ2_b : ∀ x ∈ closedBox3 L, ‖ψ₂ x‖ ≤ M_ψ2 := fun x hx => by
    have h := norm_polarCauchy3D_le (M := Real.sqrt 2 * M_A2) hL (by positivity) B
      hμ2_cd.neg.continuous (fun y hy => by simp [hμ2_supp y hy])
      (fun y hy => by change ‖-(μA₂ y)‖ ≤ _; rw [norm_neg]; exact hμ2_bd y hy) hx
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
    have h := norm_polarCauchy3D_le (M := 3 * Real.sqrt 2 * M_dA) hL (by positivity) B
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (hμ2_cd.neg.continuous_fderiv (by norm_num)))
      (mfr_dirDeriv_vanish_outside_box b (hμ2_cd.neg.of_le (by norm_num))
        (fun y hy => by simp [hμ2_supp y hy]) j)
      (fun y hy => by
        have hneg : dirDeriv b j (fun z => -μA₂ z) y = -dirDeriv b j μA₂ y := by
          unfold dirDeriv
          have hf : (fun z => -μA₂ z) = -μA₂ := rfl
          rw [hf, fderiv_neg]; rfl
        change ‖dirDeriv b j (fun z => -μA₂ z) y‖ ≤ _
        rw [hneg, norm_neg]; exact hdμ2_bd j y hy) hx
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
        ≤ ∑ j : Fin 3, (18 * Real.sqrt 2 * L * M_ddA) :=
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
        ≤ ∑ j : Fin 3, (18 * Real.sqrt 2 * L * M_ddA) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
      _ = M_ddψ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_ddψ]
          ring
  exact ⟨hψ1_cd, hψ2_cd, hψ1_pde, hψ2_pde, hψ_sum, hψ1_b, hψ2_b, hdψ1_b, hdψ2_b,
    hddψ1_b, hddψ2_b⟩

private lemma mfs_L2_scale_eq {L s M_pot : ℝ} (hL : 0 < L) :
    (2 * L) ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2 =
      (Real.sqrt ((2 * L) ^ 3) * (4 * L * M_pot / Real.pi) / s) ^ 2 := by
  symm; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

private lemma mfs_grad_mono_sq {L s P_a P_b : ℝ} (hL : 0 < L) (hs : 1 ≤ s)
    (hPa : 0 ≤ P_a) (hP : P_a ≤ P_b) :
    3 * (2 * L) ^ 3 * (2 * L + 1 / (2 * s)) ^ 2 * (4 * P_a) ^ 2 ≤
      Real.sqrt (3 * (2 * L) ^ 3 * (2 * L + 1) ^ 2 * (4 * P_b) ^ 2) ^ 2 := by
  rw [Real.sq_sqrt (by positivity)]
  have h12 : 1 / (2 * s) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  gcongr

private lemma mfs_beta_sub_s_le {s x : ℝ} (hs : 0 < s) :
    Real.sqrt (s ^ 2 + x ^ 2 / 4) - s ≤ x ^ 2 / (8 * s) := by
  have hβ_ge : s ≤ Real.sqrt (s ^ 2 + x ^ 2 / 4) :=
    (Real.sqrt_sq hs.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg x]))
  have hsum_pos : 0 < Real.sqrt (s ^ 2 + x ^ 2 / 4) + s := by linarith
  have hdiff : (Real.sqrt (s ^ 2 + x ^ 2 / 4) - s) * (Real.sqrt (s ^ 2 + x ^ 2 / 4) + s) =
      x ^ 2 / 4 := by
    have hsq : Real.sqrt (s ^ 2 + x ^ 2 / 4) ^ 2 = s ^ 2 + x ^ 2 / 4 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  rw [eq_div_of_mul_eq hsum_pos.ne' hdiff]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity : (0 : ℝ) < 2 * s)
    (by linarith)).trans_eq (by ring)

private lemma mfs_contr_mono {L s M_dψ M_a M_b P_a P_b : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hM : M_a ≤ M_b) (hP : P_a ≤ P_b)
    (h : 6 * (M_dψ + M_b) * (2 * L + 1 / (2 * s)) + P_b * (2 * L / (2 * Real.pi * s)) ≤ 3 / 4) :
    6 * (M_dψ + M_a) * (2 * L + 1 / (2 * s)) + P_a * (2 * L / (2 * Real.pi * s)) ≤ 3 / 4 := by
  have h1 : 6 * (M_dψ + M_a) * (2 * L + 1 / (2 * s)) ≤
      6 * (M_dψ + M_b) * (2 * L + 1 / (2 * s)) := by gcongr
  have h2 : P_a * (2 * L / (2 * Real.pi * s)) ≤ P_b * (2 * L / (2 * Real.pi * s)) := by gcongr
  linarith only [h, h1, h2]

private lemma mfs_sun_triangle_finish {s B C : ℝ} {I R : ℂ}
    (hs : 0 < s) (hsum : ‖2 * (s : ℂ) * I + R‖ ≤ B) (hR : ‖R‖ ≤ C) :
    2 * s * ‖I‖ ≤ B + C := by
  have h := norm_sub_le (2 * (s : ℂ) * I + R) R
  rw [add_sub_cancel_right, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs] at h
  linarith only [h, hsum, hR]

theorem polarCauchy_cgo_sun_integral_noisy_bound
    {L M_A1 M_A2 M_dA M_ddA M_q q_min δ s : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA) (hMq : 0 ≤ M_q)
    (hδ : 0 ≤ δ) (hs_ge1 : 1 ≤ s)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_supp : ∀ x : R3, x ∉ boxSetND e3 L → A₁ x = 0)
    (hA₂_supp : ∀ x : R3, x ∉ boxSetND e3 L → A₂ x = 0)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₂ y j)) x| ≤ M_ddA)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ)
    (ξ : R3) (B : OrthonormalBasis (Fin 3) ℝ R3) (hξ0 : ⟪-ξ, B 0⟫ = 0) (hξ1 : ⟪-ξ, B 1⟫ = 0)
    (hs_ge_xi2 : ‖ξ‖ ^ 2 + 1 ≤ s)
    (hcontr_s :
      let M_Amax : ℝ := max M_A1 M_A2
      let M_dψ : ℝ := 6 * Real.sqrt 2 * L * M_dA
      let M_ddψ : ℝ := 54 * Real.sqrt 2 * L * M_ddA
      let M_div : ℝ := 3 * M_dA
      let M_Trem : ℝ := 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ)
      let M_pot : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div + M_Trem
      6 * (M_dψ + M_Amax) * (2 * L + 1 / (2 * s)) + M_pot * (2 * L / (2 * Real.pi * s)) ≤ 3 / 4) :
    let ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
    let μΔA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
    let L_tor : ℝ := 2 * L
    let M_Amax : ℝ := max M_A1 M_A2
    let M_ψ1 : ℝ := 2 * Real.sqrt 2 * L * M_A1
    let M_ψ2 : ℝ := 2 * Real.sqrt 2 * L * M_A2
    let M_dψ : ℝ := 6 * Real.sqrt 2 * L * M_dA
    let M_ddψ : ℝ := 54 * Real.sqrt 2 * L * M_ddA
    let M_div : ℝ := 3 * M_dA
    let M_Trem : ℝ := 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ)
    let M_pot : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div + M_Trem
    let E_ψ1 : ℝ := Real.exp M_ψ1
    let E_ψ2 : ℝ := Real.exp M_ψ2
    let β : ℝ := Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * β)
    let W_max : ℝ := Real.sqrt (2 * E_β ^ 2 * (max E_ψ1 E_ψ2) ^ 2 *
      ((1 + 8 * β ^ 2 + 12 * M_dψ ^ 2) *
          (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot / (Real.pi * s)) ^ 2) +
        3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot) ^ 2))
    let R0 : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L * M_pot / Real.pi)
    let G0 : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot) ^ 2)
    let C_b : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
      (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
    let C_rem : ℝ := E_ψ1 * E_ψ2 * (
      4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0 + L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      C_b * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0 + R0 ^ 2) +
      2 * M_Amax * G0 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0))
    ‖∫ x in boxSetND e3 L,
      Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * μΔA x *
        Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)‖ ≤
      (δ / s) * W_max ^ 2 + C_rem / (2 * s) := by
  intro ΔA μΔA L_tor M_Amax M_ψ1 M_ψ2 M_dψ M_ddψ M_div M_Trem M_pot E_ψ1 E_ψ2 β E_β W_max
    R0 G0 C_b C_rem
  set b := permBasis3 B
  obtain ⟨hb0, hb1, hb2⟩ := permBasis3_apply B
  have hs_pos : 0 < s := by linarith
  have hβ_ge_s : s ≤ β := by
    have hsq : s ^ 2 ≤ s ^ 2 + ‖ξ‖ ^ 2 / 4 := by linarith [sq_nonneg ‖ξ‖]
    exact (Real.sqrt_sq hs_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hβ_pos : 0 < β := lt_of_lt_of_le hs_pos hβ_ge_s
  have hβ_sub_s : β - s ≤ ‖ξ‖ ^ 2 / (8 * s) := mfs_beta_sub_s_le hs_pos
  -- Run the exact same polar-Cauchy phase setup for `(A₁, q₁)` and `(A₂, q₂)` at frequency `-ξ`!
  set ξ' : R3 := -ξ
  have hξ'_norm : ‖ξ'‖ = ‖ξ‖ := norm_neg ξ
  set μA₁ : R3 → ℂ := fun x => (⟪A₁ x, B 0⟫ : ℂ) - Complex.I * (⟪A₁ x, B 1⟫ : ℂ)
  set μA₂ : R3 → ℂ := fun x => (⟪A₂ x, B 0⟫ : ℂ) - Complex.I * (⟪A₂ x, B 1⟫ : ℂ)
  set ψ₁ : R3 → ℂ := polarCauchy3D (B 0) (B 1) μA₁
  set ψ₂ : R3 → ℂ := polarCauchy3D (B 0) (B 1) (fun x => -μA₂ x)
  obtain ⟨hψ1_cd, hψ2_cd, hψ1_pde, hψ2_pde, hψ_sum, hψ1_b, hψ2_b, hdψ1_b, hdψ2_b,
      hddψ1_b, hddψ2_b⟩ :=
    mfs_polarCauchy_psi_bounds hL hMA1 hMA2 hMdA hMddA hA₁_cd hA₂_cd hA₁_supp hA₂_supp
      hA₁_b hA₂_b hdA₁_b hdA₂_b hddA₁_b hddA₂_b B
  let ζ₁ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ' + s • B 0, (-β) • B 1⟩
  let ζ₂ : ComplexVec3 := ⟨-(1 / 2 : ℝ) • ξ' - s • B 0, β • B 1⟩
  obtain ⟨hcdot1, hcdot2, hTrem1, hTrem2⟩ :=
    mfs_polarCauchy_cgo_zeta_and_trem hL hMA1 hMA2 hMdA hs_ge1 hA₁_b hA₂_b
      ξ B hξ0 hξ1 hs_ge_xi2 hψ1_pde hψ2_pde hdψ1_b hdψ2_b
  have hdiv1 : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A₁ y j) x| ≤ M_div :=
    fun x hx => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Fin.sum_univ_three]; dsimp only [M_div]
      linarith [hdA₁_b 0 0 x hx, hdA₁_b 1 1 x hx, hdA₁_b 2 2 x hx]
  have hdiv2 : ∀ x ∈ closedBox3 L, |∑ j : Fin 3, dirDerivR e3 j (fun y => A₂ y j) x| ≤ M_div :=
    fun x hx => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Fin.sum_univ_three]; dsimp only [M_div]
      linarith [hdA₂_b 0 0 x hx, hdA₂_b 1 1 x hx, hdA₂_b 2 2 x hx]
  have hmp1 : M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem ≤ M_pot := by
    dsimp only [M_pot, M_Amax]
    have hmd : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
    nlinarith only [hMA1, hMA2, le_max_left M_A1 M_A2, hmd]
  have hmp2 : M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem ≤ M_pot := by
    dsimp only [M_pot, M_Amax]
    have hmd : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
    nlinarith only [hMA1, hMA2, le_max_right M_A1 M_A2, hmd]
  have hcontr1 : 6 * (M_dψ + M_A1) * (2 * L + 1 / (2 * s)) +
      (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem) *
        (2 * L / (2 * Real.pi * s)) ≤ 3 / 4 :=
    mfs_contr_mono hL hs_pos (le_max_left M_A1 M_A2) hmp1 hcontr_s
  have hcontr2 : 6 * (M_dψ + M_A2) * (2 * L + 1 / (2 * s)) +
      (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem) *
        (2 * L / (2 * Real.pi * s)) ≤ 3 / 4 :=
    mfs_contr_mono hL hs_pos (le_max_right M_A1 M_A2) hmp2 hcontr_s
  have hMdiv_nn : 0 ≤ M_div := by dsimp only [M_div]; positivity
  have hMψ1_nn : 0 ≤ M_ψ1 := by dsimp only [M_ψ1]; positivity
  have hMψ2_nn : 0 ≤ M_ψ2 := by dsimp only [M_ψ2]; positivity
  have hMdψ_nn : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
  have hMddψ_nn : 0 ≤ M_ddψ := by dsimp only [M_ddψ]; positivity
  have hMT_nn : 0 ≤ M_Trem := by dsimp only [M_Trem, M_Amax, M_dψ]; positivity
  have hMp_nn : 0 ≤ M_pot := by dsimp only [M_pot, M_Amax, M_dψ, M_ddψ, M_div]; positivity
  have him1 : ζ₁.im = (-β) • b 2 := by dsimp only [ζ₁]; rw [hb2]
  have him2 : ζ₂.im = β • b 2 := by dsimp only [ζ₂]; rw [hb2]
  obtain ⟨r₁, hr1_bd, hr1S_L2, hdr1S_L2, hv1S_H1, B1_S, hB1_tend, hres1⟩ :=
    generalPhase_magFaddeevQuasi3D (β := -β) hL hMA1 hMq hMdiv_nn hMψ1_nn hMdψ_nn
      hMddψ_nn hMT_nn (by norm_num : |(1 : ℝ)| ≤ 1)
      (fun j => (hA₁_cd j).of_le (by norm_num)) hA₁_c hA₁_b hdiv1 hq₁_c hq₁_b
      hcdot1 hs_pos him1 (by rw [abs_neg, abs_of_pos hβ_pos]; exact hβ_ge_s)
      hψ1_cd hψ1_b hdψ1_b hddψ1_b hTrem1 hcontr1
  obtain ⟨r₂, hr2_bd, hr2S_L2, hdr2S_L2, hv2S_H1, B2_S, hB2_tend, hres2⟩ :=
    generalPhase_magFaddeevQuasi3D (β := β) hL hMA2 hMq hMdiv_nn hMψ2_nn hMdψ_nn
      hMddψ_nn hMT_nn (by norm_num : |(-1 : ℝ)| ≤ 1)
      (fun j => (hA₂_cd j).of_le (by norm_num)) hA₂_c hA₂_b hdiv2 hq₂_c hq₂_b
      hcdot2 hs_pos him2 (by rw [abs_of_pos hβ_pos]; exact hβ_ge_s)
      hψ2_cd hψ2_b hdψ2_b hddψ2_b hTrem2 hcontr2
  -- Show `2 * s * ‖I_sun‖ ≤ 2 * δ * W_max² + C_rem + ε` for EVERY `ε > 0` by sending `S → ∞`!
  set I_sun : ℂ := ∫ x in boxSetND e3 L,
    Complex.exp (Complex.I * (⟪-ξ', x⟫ : ℂ)) * μΔA x *
      Complex.exp (polarCauchy3D (B 0) (B 1) μΔA x)
  suffices h2s_le : 2 * s * ‖I_sun‖ ≤ 2 * δ * W_max ^ 2 + C_rem by
    have hdiv := div_le_div_of_nonneg_right h2s_le (by positivity : (0 : ℝ) ≤ 2 * s)
    have hl : 2 * s * ‖I_sun‖ / (2 * s) = ‖I_sun‖ := by field_simp [hs_pos.ne']
    have hr : (2 * δ * W_max ^ 2 + C_rem) / (2 * s) = (δ / s) * W_max ^ 2 + C_rem / (2 * s) := by
      field_simp [hs_pos.ne']
    rw [hl, hr] at hdiv; exact hdiv
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c1 := 1 / magCoercConst L M_A1 q_min
  set c2 := 1 / magCoercConst L M_A2 q_min
  set M_B := (2 * (1 + M_A1) ^ 2 + M_q + 1) + (2 * (1 + M_A2) ^ 2 + M_q + 1)
  have hc1_nn : 0 ≤ c1 := div_nonneg zero_le_one (magCoercConst_pos hL hcoerc1).le
  have hc2_nn : 0 ≤ c2 := div_nonneg zero_le_one (magCoercConst_pos hL hcoerc2).le
  have hS_tend : Tendsto (fun S => 2 * M_B * (c1 * B1_S S * W_max + W_max * (c2 * B2_S S) +
      (c1 * B1_S S) * (c2 * B2_S S))) atTop (𝓝 0) := by
    have h1 := ((hB1_tend.const_mul c1).mul_const W_max).add
      ((hB2_tend.const_mul c2).const_mul W_max)
    have h2 := h1.add ((hB1_tend.const_mul c1).mul (hB2_tend.const_mul c2))
    simpa using h2.const_mul (2 * M_B)
  have hS_small : ∃ S : Finset (Fin 3 → ℤ),
      2 * M_B * (c1 * B1_S S * W_max + W_max * (c2 * B2_S S) +
        (c1 * B1_S S) * (c2 * B2_S S)) < ε := by
    obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hS_tend) ε hε
    exact ⟨S, (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hS S Finset.Subset.rfl)⟩
  obtain ⟨S, hS_err⟩ := hS_small
  set r1S : R3 → ℂ := faddeevRemTrunc b L_tor r₁ S
  set r2S : R3 → ℂ := faddeevRemTrunc b L_tor r₂ S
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
  have haless := weakMagSchrod_noisy_general_complex_alessandrini_quasimode_3D hL hMA1 hMA2 hMq hδ
    (fun j => (hA₁_cd j).of_le (by norm_num)) (fun j => (hA₂_cd j).of_le (by norm_num))
    hA₁_c hA₂_c hA₁_b hA₂_b hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn
    hv1S_cd hw2S_cd
  have hW1_le : Real.sqrt (2 * Real.exp (Real.sqrt 3 * (L / 2) * |-β|) ^ 2 * E_ψ1 ^ 2 *
        ((1 + 8 * |-β| ^ 2 + 12 * M_dψ ^ 2) *
            (L ^ 3 + L_tor ^ 3 *
              (4 * L * (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem) /
                (Real.pi * s)) ^ 2) +
          3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 *
            (4 * (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem)) ^ 2)) ≤
      W_max := by
    rw [abs_neg, abs_of_pos hβ_pos]
    have hmp1_nn : 0 ≤ M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem :=
      by nlinarith only [hMddψ_nn, hMdψ_nn, hMA1, hMq, hMdiv_nn, hMT_nn]
    exact mfs_W_mono (E_β := E_β) hL (by dsimp only [L_tor]; positivity) hs_pos
      (Real.exp_pos M_ψ1).le (le_max_left E_ψ1 E_ψ2) hmp1_nn hmp1
  have hW2_le : Real.sqrt (2 * Real.exp (Real.sqrt 3 * (L / 2) * |β|) ^ 2 * E_ψ2 ^ 2 *
        ((1 + 8 * |β| ^ 2 + 12 * M_dψ ^ 2) *
            (L ^ 3 + L_tor ^ 3 *
              (4 * L * (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem) /
                (Real.pi * s)) ^ 2) +
          3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 *
            (4 * (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem)) ^ 2)) ≤
      W_max := by
    rw [abs_of_pos hβ_pos]
    have hmp2_nn : 0 ≤ M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem :=
      by nlinarith only [hMddψ_nn, hMdψ_nn, hMA2, hMq, hMdiv_nn, hMT_nn]
    exact mfs_W_mono (E_β := E_β) hL (by dsimp only [L_tor]; positivity) hs_pos
      (Real.exp_pos M_ψ2).le (le_max_right E_ψ1 E_ψ2) hmp2_nn hmp2
  have hg_norm : ‖embH1Mag L hL (fun x => (v1S x).re) (fun x => (v1S x).im)
      ((Complex.reCLM.contDiff.comp hv1S_cd).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hv1S_cd).of_le (by norm_num))‖ ≤ W_max := by
    rw [mfs_norm_embH1Mag_eq hL (hv1S_cd.of_le (by norm_num))]
    exact (hv1S_H1 S).trans hW1_le
  have hh_norm : ‖embH1Mag L hL (fun x => (w2S x).re) (fun x => (w2S x).im)
      ((Complex.reCLM.contDiff.comp hw2S_cd).of_le (by norm_num))
      ((Complex.imCLM.contDiff.comp hw2S_cd).of_le (by norm_num))‖ ≤ W_max := by
    rw [mfs_norm_embH1Mag_eq hL (hw2S_cd.of_le (by norm_num))]
    simp_rw [w2S, mfs_conj_H1_norm_sq (hv2S_cd.of_le (by norm_num))]
    exact (hv2S_H1 S).trans hW2_le
  have hE2_eq : Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ 1 q₂ w2S x‖ ^ 2) =
      Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ (-1) q₂ v2S x‖ ^ 2) := by
    congr 1; refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    change ‖magSchrodOpC A₂ 1 q₂ (fun y => conj (v2S y)) x‖ ^ 2 = _
    rw [magSchrodOpC_conj hv2S_cd x, Complex.norm_conj]
  have haless_le : ‖∫ x in boxSetND e3 L,
      (∑ j : Fin 3, (-Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * dirDeriv e3 j v1S x * conj (w2S x) +
        Complex.I * ((A₁ x j - A₂ x j : ℝ) : ℂ) * v1S x * conj (dirDeriv e3 j w2S x))) +
      (((‖A₁ x‖ ^ 2 - ‖A₂ x‖ ^ 2 + q₁ x - q₂ x : ℝ) : ℂ) * v1S x * conj (w2S x))‖ ≤
      2 * δ * W_max ^ 2 + ε := by
    dsimp only at haless
    rw [hE2_eq] at haless
    have hE1_le : c1 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ v1S x‖ ^ 2) ≤
        c1 * B1_S S := mul_le_mul_of_nonneg_left (hres1 S) hc1_nn
    have hE2_le : c2 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ (-1) q₂ v2S x‖ ^ 2) ≤
        c2 * B2_S S := mul_le_mul_of_nonneg_left (hres2 S) hc2_nn
    have hW_nn : 0 ≤ W_max := Real.sqrt_nonneg _
    have h2δ_nn : 0 ≤ 2 * δ := mul_nonneg (by norm_num) hδ
    have hdt_le : 2 * δ * ‖embH1Mag L hL (fun x => (v1S x).re) (fun x => (v1S x).im)
          ((Complex.reCLM.contDiff.comp hv1S_cd).of_le (by norm_num))
          ((Complex.imCLM.contDiff.comp hv1S_cd).of_le (by norm_num))‖ *
        ‖embH1Mag L hL (fun x => (w2S x).re) (fun x => (w2S x).im)
          ((Complex.reCLM.contDiff.comp hw2S_cd).of_le (by norm_num))
          ((Complex.imCLM.contDiff.comp hw2S_cd).of_le (by norm_num))‖ ≤
        2 * δ * W_max ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hg_norm h2δ_nn) hh_norm
        (norm_nonneg _) (mul_nonneg h2δ_nn hW_nn)
    have h1 := mul_le_mul hE1_le hh_norm (norm_nonneg _)
      (mul_nonneg hc1_nn (Real.sqrt_nonneg _ |>.trans (hres1 S)))
    have h2 := mul_le_mul hg_norm hE2_le (mul_nonneg hc2_nn (Real.sqrt_nonneg _)) hW_nn
    have h3 := mul_le_mul hE1_le hE2_le (mul_nonneg hc2_nn (Real.sqrt_nonneg _))
      (mul_nonneg hc1_nn (Real.sqrt_nonneg _ |>.trans (hres1 S)))
    have hMB_nn : 0 ≤ 2 * M_B := by dsimp only [M_B]; positivity
    have hrhs_le : 2 * M_B *
        (c1 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ v1S x‖ ^ 2) *
          ‖embH1Mag L hL (fun x => (w2S x).re) (fun x => (w2S x).im)
            ((Complex.reCLM.contDiff.comp hw2S_cd).of_le (by norm_num))
            ((Complex.imCLM.contDiff.comp hw2S_cd).of_le (by norm_num))‖ +
        ‖embH1Mag L hL (fun x => (v1S x).re) (fun x => (v1S x).im)
            ((Complex.reCLM.contDiff.comp hv1S_cd).of_le (by norm_num))
            ((Complex.imCLM.contDiff.comp hv1S_cd).of_le (by norm_num))‖ *
          (c2 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ (-1) q₂ v2S x‖ ^ 2)) +
        c1 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₁ 1 q₁ v1S x‖ ^ 2) *
          (c2 * Real.sqrt (∫ x in boxSetND e3 L, ‖magSchrodOpC A₂ (-1) q₂ v2S x‖ ^ 2))) ≤ ε :=
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hMB_nn).trans hS_err.le
    have htot := haless.trans (add_le_add hdt_le hrhs_le)
    exact htot
  -- Pointwise decomposition & `L¹` bound on `remFun` (exact same algebra as Rung 4!):
  set remFun : R3 → ℂ := mfsRemFun s β A₁ A₂ q₁ q₂ ξ B ψ₁ ψ₂ r1S r2S
  have hrem_int_bd : ‖∫ x in boxSetND e3 L, remFun x‖ ≤ C_rem := by
    have hR0_nn : 0 ≤ R0 := mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) hMp_nn) Real.pi_pos.le)
    have hG0_nn : 0 ≤ G0 := Real.sqrt_nonneg _
    have hr1_L2 : ∫ x in boxSetND e3 L, ‖r1S x‖ ^ 2 ≤ (R0 / s) ^ 2 := by
      have h1 : ‖r₁‖ ≤ 4 * L * M_pot / (Real.pi * s) :=
        hr1_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmp1
          (mul_nonneg (by norm_num) hL.le)) (mul_nonneg Real.pi_pos.le hs_pos.le))
      exact ((hr1S_L2 S).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
        (by positivity))).trans_eq (mfs_L2_scale_eq hL)
    have hr2_L2 : ∫ x in boxSetND e3 L, ‖r2S x‖ ^ 2 ≤ (R0 / s) ^ 2 := by
      have h1 : ‖r₂‖ ≤ 4 * L * M_pot / (Real.pi * s) :=
        hr2_bd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmp2
          (mul_nonneg (by norm_num) hL.le)) (mul_nonneg Real.pi_pos.le hs_pos.le))
      exact ((hr2S_L2 S).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
        (by positivity))).trans_eq (mfs_L2_scale_eq hL)
    have hmp1_nn : 0 ≤ M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A1 * M_dψ + M_A1 ^ 2 + M_q + M_div + M_Trem :=
      by nlinarith only [hMddψ_nn, hMdψ_nn, hMA1, hMq, hMdiv_nn, hMT_nn]
    have hmp2_nn : 0 ≤ M_ddψ + 3 * M_dψ ^ 2 + 6 * M_A2 * M_dψ + M_A2 ^ 2 + M_q + M_div + M_Trem :=
      by nlinarith only [hMddψ_nn, hMdψ_nn, hMA2, hMq, hMdiv_nn, hMT_nn]
    have hgr1_L2 : ∫ x in boxSetND e3 L,
        (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r1S x‖ ^ 2)) ^ 2 ≤ G0 ^ 2 :=
      mfr_grad_e3_L2_le b hr1S_cd ((hdr1S_L2 S).trans (mfs_grad_mono_sq hL hs_ge1 hmp1_nn hmp1))
    have hgr2_L2 : ∫ x in boxSetND e3 L,
        (Real.sqrt (∑ j : Fin 3, ‖dirDeriv e3 j r2S x‖ ^ 2)) ^ 2 ≤ G0 ^ 2 :=
      mfr_grad_e3_L2_le b hr2S_cd ((hdr2S_L2 S).trans (mfs_grad_mono_sq hL hs_ge1 hmp2_nn hmp2))
    exact mfs_remFun_integral_bound hL hMA1 hMA2 hMdA hMq hs_ge1 hs_pos hβ_ge_s hR0_nn hG0_nn
      hA₁_c hA₂_c hA₁_b hA₂_b hq₁_c hq₂_c hq₁_b hq₂_b ξ B hβ_sub_s
      hψ1_cd hψ2_cd hr1S_cd hr2S_cd hψ1_b hψ2_b hdψ1_b hdψ2_b hr1_L2 hr2_L2 hgr1_L2 hgr2_L2
  have hmain_int := mfs_polarCauchy_decomp_integral (s := s) (β := β) hL hA₁_c hA₂_c hq₁_c hq₂_c ξ B
    hψ1_cd hψ2_cd hr1S_cd hr2S_cd hψ_sum
  rw [hmain_int] at haless_le
  exact (mfs_sun_triangle_finish hs_pos haless_le hrem_int_bd).trans_eq (by ring)

end QuantitativePolarCauchyCGO

/-! ## Section 4: Unconditional `O((log(1/δ))^{-2/15})` Magnetic Field Stability (Tzou 2008) -/

section NonlinearMagneticFieldLogStability

private lemma mfs_ball_algebra_bound
    {L M_Amax M_dψ M_q E_ψ1 E_ψ2 M_pot1 M_pot_ξ K_s δ t s R_cut ξ_norm : ℝ}
    (hL : 0 < L) (hMAmax_nn : 0 ≤ M_Amax) (hMdψ_nn : 0 ≤ M_dψ) (hMq : 0 ≤ M_q)
    (hE1_nn : 0 ≤ E_ψ1) (hE2_nn : 0 ≤ E_ψ2) (hMp1_nn : 0 ≤ M_pot1) (hMpot_nn : 0 ≤ M_pot_ξ)
    (hKs_pos : 0 < K_s) (hδ_pos : 0 < δ) (hs_ge1 : 1 ≤ s) (hs_pos : 0 < s)
    (hR_ge1 : 1 ≤ R_cut) (hR_pos : 0 < R_cut) (hR_le_s : R_cut ≤ s)
    (hξn_nn : 0 ≤ ξ_norm) (hξ : ξ_norm ≤ R_cut)
    (hMpot_le : M_pot_ξ ≤ M_pot1 * R_cut)
    (hR_div_s : R_cut / s ≤ 1 / K_s)
    (hK_ge : 8 * L * M_pot1 / Real.pi ≤ K_s)
    (ht_eq : t = Real.log (1 / δ))
    (hs_eq : s = t / (3 * Real.sqrt 3 * L)) :
    let L_tor : ℝ := 2 * L
    let β : ℝ := Real.sqrt (s ^ 2 + ξ_norm ^ 2 / 4)
    let E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * β)
    let W_max : ℝ := Real.sqrt (2 * E_β ^ 2 * (max E_ψ1 E_ψ2) ^ 2 *
      ((1 + 8 * β ^ 2 + 12 * M_dψ ^ 2) *
          (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot_ξ / (Real.pi * s)) ^ 2) +
        3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot_ξ) ^ 2))
    let R0_ξ : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L * M_pot_ξ / Real.pi)
    let G0_ξ : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot_ξ) ^ 2)
    let C_b_ξ : ℝ := ξ_norm ^ 2 / 4 * (2 * M_Amax) +
      (2 * M_Amax * (ξ_norm + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
    let C_rem_ξ : ℝ := E_ψ1 * E_ψ2 * (
      4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0_ξ + L ^ (3 / 2 : ℝ) * R0_ξ + R0_ξ ^ 2) +
      C_b_ξ * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_ξ + R0_ξ ^ 2) +
      2 * M_Amax * G0_ξ * (2 * L ^ (3 / 2 : ℝ) + 2 * R0_ξ))
    let B_sun : ℝ := (δ / s) * W_max ^ 2 + C_rem_ξ / (2 * s)
    let K_W : ℝ := 2 * (max E_ψ1 E_ψ2) ^ 2 *
      ((19 + 12 * M_dψ ^ 2) * (9 * L ^ 3) +
        3 * L_tor ^ 3 * (L_tor + 1 / 2) ^ 2 * (4 * M_pot1) ^ 2)
    let R0_1 : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L * M_pot1 / Real.pi)
    let G0_1 : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot1) ^ 2)
    let C_b1 : ℝ := M_Amax / 2 + 2 * M_Amax * (1 + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q
    let K_rem : ℝ := E_ψ1 * E_ψ2 * (
      4 * M_Amax * (2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) +
      C_b1 * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) +
      2 * M_Amax * G0_1 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0_1))
    ξ_norm * B_sun ≤ K_W * s ^ 2 * Real.exp (-t / 2) + K_rem * R_cut ^ 5 / (2 * s) := by
  intro L_tor β E_β W_max R0_ξ G0_ξ C_b_ξ C_rem_ξ B_sun K_W R0_1 G0_1 C_b1 K_rem
  set D_L : ℝ := 3 * Real.sqrt 3 * L
  have hβ_le : β ≤ (3 / 2 : ℝ) * s := by
    have hξs : ξ_norm ≤ s := hξ.trans hR_le_s
    have hξ2 : ξ_norm ^ 2 ≤ s ^ 2 := by nlinarith only [hξs, hξn_nn, hs_pos]
    have hsq : s ^ 2 + ξ_norm ^ 2 / 4 ≤ ((3 / 2 : ℝ) * s) ^ 2 := by nlinarith only [hξ2, hs_pos]
    calc β = Real.sqrt (s ^ 2 + ξ_norm ^ 2 / 4) := rfl
      _ ≤ Real.sqrt (((3 / 2 : ℝ) * s) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (3 / 2 : ℝ) * s := Real.sqrt_sq (by positivity)
  have hEβ2 : E_β ^ 2 ≤ Real.exp (t / 2) := by
    dsimp only [E_β]; rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have harg : (2 : ℕ) * (Real.sqrt 3 * (L / 2) * β) = Real.sqrt 3 * L * β := by
      push_cast; ring
    rw [harg]
    have h1 := mul_le_mul_of_nonneg_left hβ_le (by positivity : 0 ≤ Real.sqrt 3 * L)
    have h2 : Real.sqrt 3 * L * ((3 / 2 : ℝ) * s) = t / 2 := by
      rw [hs_eq]; dsimp only [D_L]
      field_simp [hL.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    linarith only [h1, h2]
  have hδE : δ * E_β ^ 2 ≤ Real.exp (-t / 2) := by
    have hδ_eq : δ = Real.exp (-t) := by
      rw [ht_eq, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
    calc δ * E_β ^ 2 ≤ δ * Real.exp (t / 2) := mul_le_mul_of_nonneg_left hEβ2 hδ_pos.le
      _ = Real.exp (-t) * Real.exp (t / 2) := by rw [hδ_eq]
      _ = Real.exp (-t / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hrem_le1 : 4 * L * M_pot_ξ / (Real.pi * s) ≤ 1 := by
    have h1 : 4 * L * M_pot_ξ / (Real.pi * s) = (4 * L / Real.pi) * (M_pot_ξ / s) := by ring
    rw [h1]
    have h2 : M_pot_ξ / s ≤ M_pot1 * (1 / K_s) := by
      calc M_pot_ξ / s ≤ M_pot1 * (R_cut / s) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hMpot_le hs_pos.le
        _ ≤ M_pot1 * (1 / K_s) := mul_le_mul_of_nonneg_left hR_div_s hMp1_nn
    have h3 : (4 * L / Real.pi) * (M_pot1 * (1 / K_s)) ≤ 1 := by
      have hK : 8 * L * M_pot1 / Real.pi ≤ K_s := hK_ge
      have hrew : (4 * L / Real.pi) * (M_pot1 * (1 / K_s)) =
          (4 * L * M_pot1 / Real.pi) / K_s := by ring
      have hnn2 : 0 ≤ 4 * L * M_pot1 / Real.pi := by positivity
      have heq8 : 8 * L * M_pot1 / Real.pi = 2 * (4 * L * M_pot1 / Real.pi) := by ring
      rw [hrew, div_le_one hKs_pos]; linarith only [hK, hnn2, heq8]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3
  have hWsq : W_max ^ 2 ≤ K_W * s ^ 2 * E_β ^ 2 := by
    dsimp only [W_max]
    rw [Real.sq_sqrt (by dsimp only [E_β, L_tor]; positivity)]
    have hβ2 : β ^ 2 ≤ (9 / 4 : ℝ) * s ^ 2 := by
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hβ_le 2; linarith only [hpow]
    have hs2_ge : 1 ≤ s ^ 2 := by nlinarith only [hs_ge1]
    have h1s : 1 / (2 * s) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hs_ge1]
    have hA : (1 + 8 * β ^ 2 + 12 * M_dψ ^ 2) *
          (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot_ξ / (Real.pi * s)) ^ 2) ≤
        (19 + 12 * M_dψ ^ 2) * (9 * L ^ 3) * s ^ 2 := by
      have h1 : 1 + 8 * β ^ 2 + 12 * M_dψ ^ 2 ≤ (19 + 12 * M_dψ ^ 2) * s ^ 2 := by
        nlinarith only [hβ2, hs2_ge, sq_nonneg M_dψ]
      have h2 : L ^ 3 + L_tor ^ 3 * (4 * L * M_pot_ξ / (Real.pi * s)) ^ 2 ≤ 9 * L ^ 3 := by
        have hsq : (4 * L * M_pot_ξ / (Real.pi * s)) ^ 2 ≤ 1 := by
          have hpow := pow_le_pow_left₀ (by positivity) hrem_le1 2; linarith only [hpow]
        have heq9 : L ^ 3 + L_tor ^ 3 * 1 = 9 * L ^ 3 := by dsimp only [L_tor]; ring
        have hlt_nn : 0 ≤ L_tor ^ 3 := by dsimp only [L_tor]; positivity
        nlinarith only [hsq, heq9, hlt_nn]
      have hm := mul_le_mul h1 h2 (by dsimp only [L_tor]; positivity) (by positivity)
      linarith only [hm]
    have hB : 3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot_ξ) ^ 2 ≤
        3 * L_tor ^ 3 * (L_tor + 1 / 2) ^ 2 * (4 * M_pot1) ^ 2 * s ^ 2 := by
      have hMp_s : M_pot_ξ ≤ M_pot1 * s :=
        hMpot_le.trans (mul_le_mul_of_nonneg_left hR_le_s hMp1_nn)
      have hsq1 : (L_tor + 1 / (2 * s)) ^ 2 ≤ (L_tor + 1 / 2) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [L_tor]; positivity) (by linarith only [h1s]) 2
      have hsq2 : (4 * M_pot_ξ) ^ 2 ≤ (4 * M_pot1) ^ 2 * s ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * M_pot_ξ)
          (by linarith only [hMp_s] : 4 * M_pot_ξ ≤ 4 * M_pot1 * s) 2
        have heq : (4 * M_pot1 * s) ^ 2 = (4 * M_pot1) ^ 2 * s ^ 2 := by ring
        linarith only [h1, heq]
      have hLtor_nn : 0 ≤ 3 * L_tor ^ 3 := by dsimp only [L_tor]; positivity
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsq1 hLtor_nn) hsq2
        (sq_nonneg _) (mul_nonneg hLtor_nn (sq_nonneg _))
      exact hm.trans_eq (by ring)
    have hsum : (1 + 8 * β ^ 2 + 12 * M_dψ ^ 2) *
          (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot_ξ / (Real.pi * s)) ^ 2) +
        3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot_ξ) ^ 2 ≤
        ((19 + 12 * M_dψ ^ 2) * (9 * L ^ 3) +
          3 * L_tor ^ 3 * (L_tor + 1 / 2) ^ 2 * (4 * M_pot1) ^ 2) * s ^ 2 := by
      linarith only [hA, hB]
    have hm := mul_le_mul_of_nonneg_left hsum
      (by dsimp only [E_β]; positivity : 0 ≤ 2 * E_β ^ 2 * (max E_ψ1 E_ψ2) ^ 2)
    refine hm.trans_eq ?_; dsimp only [K_W]; ring
  have hterm1 : ξ_norm * ((δ / s) * W_max ^ 2) ≤ K_W * s ^ 2 * Real.exp (-t / 2) := by
    have hξs : ξ_norm / s ≤ 1 := by rw [div_le_one hs_pos]; exact hξ.trans hR_le_s
    have hKW_nn : 0 ≤ K_W := by dsimp only [K_W, L_tor]; positivity
    calc ξ_norm * ((δ / s) * W_max ^ 2)
        = (ξ_norm / s) * (δ * W_max ^ 2) := by ring
      _ ≤ 1 * (δ * W_max ^ 2) := mul_le_mul_of_nonneg_right hξs (by positivity)
      _ = δ * W_max ^ 2 := one_mul _
      _ ≤ δ * (K_W * s ^ 2 * E_β ^ 2) := mul_le_mul_of_nonneg_left hWsq hδ_pos.le
      _ = K_W * s ^ 2 * (δ * E_β ^ 2) := by ring
      _ ≤ K_W * s ^ 2 * Real.exp (-t / 2) := mul_le_mul_of_nonneg_left hδE (by positivity)
  have hCrem_le : C_rem_ξ ≤ K_rem * R_cut ^ 4 := by
    have hR0_le : R0_ξ ≤ R0_1 * R_cut := by
      dsimp only [R0_ξ, R0_1]
      have h1 : 4 * L * M_pot_ξ / Real.pi ≤ (4 * L * M_pot1 / Real.pi) * R_cut := by
        have : (4 * L * M_pot1 / Real.pi) * R_cut = 4 * L * (M_pot1 * R_cut) / Real.pi := by
          ring
        rw [this]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMpot_le (by positivity))
          Real.pi_pos.le
      calc Real.sqrt (L_tor ^ 3) * (4 * L * M_pot_ξ / Real.pi)
          ≤ Real.sqrt (L_tor ^ 3) * ((4 * L * M_pot1 / Real.pi) * R_cut) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hG0_le : G0_ξ ≤ G0_1 * R_cut := by
      dsimp only [G0_ξ, G0_1]
      have hsq : 3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot_ξ) ^ 2 ≤
          (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot1) ^ 2) * R_cut ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * M_pot_ξ)
          (by linarith only [hMpot_le] : 4 * M_pot_ξ ≤ 4 * M_pot1 * R_cut) 2
        have hm := mul_le_mul_of_nonneg_left h1 (by dsimp only [L_tor]; positivity :
          0 ≤ 3 * L_tor ^ 3 * (L_tor + 1) ^ 2)
        have heq : (4 * M_pot1 * R_cut) ^ 2 = (4 * M_pot1) ^ 2 * R_cut ^ 2 := by ring
        rw [heq] at hm; linarith only [hm]
      calc Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot_ξ) ^ 2)
          ≤ Real.sqrt ((3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot1) ^ 2) * R_cut ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot1) ^ 2) * R_cut := by
            rw [Real.sqrt_mul (by dsimp only [L_tor]; positivity), Real.sqrt_sq hR_pos.le]
    have hCb_le : C_b_ξ ≤ C_b1 * R_cut ^ 2 := by
      have hξ2 : ξ_norm ^ 2 ≤ R_cut ^ 2 := pow_le_pow_left₀ (hξn_nn) hξ 2
      have hR2_ge1 : 1 ≤ R_cut ^ 2 := by nlinarith only [hR_ge1]
      have hR_le_R2 : R_cut ≤ R_cut ^ 2 := by nlinarith only [hR_ge1]
      have hAMd_nn : 0 ≤ M_Amax * M_dψ := mul_nonneg hMAmax_nn hMdψ_nn
      dsimp only [C_b_ξ, C_b1]
      nlinarith only [hξ, hξ2, hR2_ge1, hR_le_R2, hMAmax_nn, hAMd_nn, hMq, sq_nonneg M_Amax]
    have hR0_nn : 0 ≤ R0_ξ := by dsimp only [R0_ξ]; positivity
    have hR01_nn : 0 ≤ R0_1 := by dsimp only [R0_1]; positivity
    have hG01_nn : 0 ≤ G0_1 := Real.sqrt_nonneg _
    have hCb1_nn : 0 ≤ C_b1 := by dsimp only [C_b1]; positivity
    have hL3 : 0 ≤ L ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hL _).le
    have hR2_ge1 : 1 ≤ R_cut ^ 2 := by nlinarith only [hR_ge1]
    have hR2_le_R4 : R_cut ^ 2 ≤ R_cut ^ 4 := by
      calc R_cut ^ 2 = R_cut ^ 2 * 1 := (mul_one _).symm
        _ ≤ R_cut ^ 2 * R_cut ^ 2 := mul_le_mul_of_nonneg_left hR2_ge1 (sq_nonneg _)
        _ = R_cut ^ 4 := by ring
    have hR_p : 1 ≤ R_cut ^ 2 ∧ R_cut ≤ R_cut ^ 2 ∧ R_cut ^ 2 ≤ R_cut ^ 4 :=
      ⟨hR2_ge1, by nlinarith only [hR_ge1], hR2_le_R4⟩
    have hR0_sq : R0_ξ ^ 2 ≤ R0_1 ^ 2 * R_cut ^ 2 := by
      have h1 := pow_le_pow_left₀ hR0_nn hR0_le 2
      have hsq_eq : (R0_1 * R_cut) ^ 2 = R0_1 ^ 2 * R_cut ^ 2 := by ring
      linarith only [h1, hsq_eq]
    have hL3R0 : L ^ (3 / 2 : ℝ) * R0_ξ ≤ L ^ (3 / 2 : ℝ) * R0_1 * R_cut ^ 2 := by
      calc L ^ (3 / 2 : ℝ) * R0_ξ
          ≤ L ^ (3 / 2 : ℝ) * (R0_1 * R_cut) := mul_le_mul_of_nonneg_left hR0_le hL3
        _ = (L ^ (3 / 2 : ℝ) * R0_1) * R_cut := by ring
        _ ≤ (L ^ (3 / 2 : ℝ) * R0_1) * R_cut ^ 2 :=
            mul_le_mul_of_nonneg_left hR_p.2.1 (mul_nonneg hL3 hR01_nn)
    have ht1 : 4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0_ξ + L ^ (3 / 2 : ℝ) * R0_ξ + R0_ξ ^ 2) ≤
        4 * M_Amax * (2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) * R_cut ^ 4 := by
      have h1 : L ^ (3 / 2 : ℝ) * R0_ξ + L ^ (3 / 2 : ℝ) * R0_ξ + R0_ξ ^ 2 ≤
          (2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) * R_cut ^ 2 := by
        linarith only [hL3R0, hR0_sq]
      have h2 : (2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) * R_cut ^ 2 ≤
          (2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) * R_cut ^ 4 :=
        mul_le_mul_of_nonneg_left hR_p.2.2 (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : 0 ≤ 4 * M_Amax)
      linarith only [h3]
    have ht2 : C_b_ξ * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_ξ + R0_ξ ^ 2) ≤
        C_b1 * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) * R_cut ^ 4 := by
      have hL3_le : L ^ 3 ≤ L ^ 3 * R_cut ^ 2 := by
        nlinarith only [hR_p.1, pow_pos hL 3]
      have h1 : L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_ξ + R0_ξ ^ 2 ≤
          (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) * R_cut ^ 2 := by
        linarith only [hL3_le, hL3R0, hR0_sq]
      have hm := mul_le_mul hCb_le h1 (by positivity) (by positivity)
      linarith only [hm]
    have ht3 : 2 * M_Amax * G0_ξ * (2 * L ^ (3 / 2 : ℝ) + 2 * R0_ξ) ≤
        2 * M_Amax * G0_1 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0_1) * R_cut ^ 4 := by
      have h1 : 2 * L ^ (3 / 2 : ℝ) + 2 * R0_ξ ≤ (2 * L ^ (3 / 2 : ℝ) + 2 * R0_1) * R_cut := by
        have hL3_r : L ^ (3 / 2 : ℝ) ≤ L ^ (3 / 2 : ℝ) * R_cut := by
          nlinarith only [hL3, hR_ge1]
        linarith only [hL3_r, hR0_le]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hG0_le (by positivity : 0 ≤ 2 * M_Amax))
        h1 (by positivity) (by positivity)
      have h2 : 2 * M_Amax * (G0_1 * R_cut) * ((2 * L ^ (3 / 2 : ℝ) + 2 * R0_1) * R_cut) =
          2 * M_Amax * G0_1 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0_1) * R_cut ^ 2 := by ring
      rw [h2] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left hR_p.2.2 (by positivity))
    have htot := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3)
      (mul_nonneg hE1_nn hE2_nn)
    refine htot.trans_eq ?_; dsimp only [K_rem]; ring
  have hterm2 : ξ_norm * (C_rem_ξ / (2 * s)) ≤ K_rem * R_cut ^ 5 / (2 * s) := by
    have hCrem_nn : 0 ≤ C_rem_ξ := by
      have hL3 : 0 ≤ L ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hL _).le
      dsimp only [C_rem_ξ, R0_ξ, G0_ξ, C_b_ξ, L_tor]; positivity
    have hm : ξ_norm * C_rem_ξ ≤ K_rem * R_cut ^ 5 := by
      calc ξ_norm * C_rem_ξ ≤ R_cut * (K_rem * R_cut ^ 4) :=
            mul_le_mul hξ hCrem_le hCrem_nn hR_pos.le
        _ = K_rem * R_cut ^ 5 := by ring
    calc ξ_norm * (C_rem_ξ / (2 * s)) = (ξ_norm * C_rem_ξ) / (2 * s) := by ring
      _ ≤ (K_rem * R_cut ^ 5) / (2 * s) := div_le_div_of_nonneg_right hm (by positivity)
  calc ξ_norm * B_sun
      = ξ_norm * ((δ / s) * W_max ^ 2) + ξ_norm * (C_rem_ξ / (2 * s)) := by
        dsimp only [B_sun]; ring
    _ ≤ K_W * s ^ 2 * Real.exp (-t / 2) + K_rem * R_cut ^ 5 / (2 * s) :=
        add_le_add hterm1 hterm2


private lemma mfs_low_freq_ball_bound
    {L M_A1 M_A2 M_dA M_ddA M_q q_min δ t s R_cut : ℝ}
    (hL : 0 < L) (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA)
    (hMq : 0 ≤ M_q) (hδ_pos : 0 < δ)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_supp : ∀ x : R3, x ∉ boxSetND e3 L → A₁ x = 0)
    (hA₂_supp : ∀ x : R3, x ∉ boxSetND e3 L → A₂ x = 0)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j k : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 k (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j k m : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 m (dirDerivR e3 k (fun y => A₂ y j)) x| ≤ M_ddA)
    (hsmall : 6 * (6 * Real.sqrt 2 * L * M_dA + max M_A1 M_A2) * (2 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ)
    (k : Fin 3)
    (ht_eq : t = Real.log (1 / δ))
    (hs_eq : s = t / (3 * Real.sqrt 3 * L))
    (hs_ge4 : 4 ≤ s) (hs_ge1 : 1 ≤ s) (hs_pos : 0 < s)
    (hsqrt_le_half : Real.sqrt s ≤ s / 2)
    (hR_ge1 : 1 ≤ R_cut) (hR_pos : 0 < R_cut)
    (hR_le_s : R_cut ≤ s) (hR2_le_sqrt : R_cut ^ 2 ≤ Real.sqrt s)
    (hs_ge_Ks2 :
      let M_Amax := max M_A1 M_A2
      let M_dψ := 6 * Real.sqrt 2 * L * M_dA
      let M_ddψ := 54 * Real.sqrt 2 * L * M_ddA
      let M_pot1 := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + 3 * M_dA +
        4 * (M_Amax + M_dψ)
      let gap := 3 / 4 - 6 * (M_dψ + M_Amax) * (2 * L)
      let K_s := 6 * (M_dψ + M_Amax) / gap + 8 * L * M_pot1 / Real.pi + 2
      K_s ^ 2 ≤ s)
    (hR_div_s :
      let M_Amax := max M_A1 M_A2
      let M_dψ := 6 * Real.sqrt 2 * L * M_dA
      let M_ddψ := 54 * Real.sqrt 2 * L * M_ddA
      let M_pot1 := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + 3 * M_dA +
        4 * (M_Amax + M_dψ)
      let gap := 3 / 4 - 6 * (M_dψ + M_Amax) * (2 * L)
      let K_s := 6 * (M_dψ + M_Amax) / gap + 8 * L * M_pot1 / Real.pi + 2
      R_cut / s ≤ 1 / K_s)
    (ξ : R3) (hξ : ‖ξ‖ ≤ R_cut) :
    let L_tor : ℝ := 2 * L
    let M_Amax : ℝ := max M_A1 M_A2
    let M_ψ1 : ℝ := 2 * Real.sqrt 2 * L * M_A1
    let M_ψ2 : ℝ := 2 * Real.sqrt 2 * L * M_A2
    let M_dψ : ℝ := 6 * Real.sqrt 2 * L * M_dA
    let M_ddψ : ℝ := 54 * Real.sqrt 2 * L * M_ddA
    let M_div : ℝ := 3 * M_dA
    let M_pot1 : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div +
      4 * (M_Amax + M_dψ)
    let E_ψ1 : ℝ := Real.exp M_ψ1
    let E_ψ2 : ℝ := Real.exp M_ψ2
    let K_W : ℝ := 2 * (max E_ψ1 E_ψ2) ^ 2 *
      ((19 + 12 * M_dψ ^ 2) * (9 * L ^ 3) +
        3 * L_tor ^ 3 * (L_tor + 1 / 2) ^ 2 * (4 * M_pot1) ^ 2)
    let R0_1 : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L * M_pot1 / Real.pi)
    let G0_1 : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot1) ^ 2)
    let C_b1 : ℝ := M_Amax / 2 + 2 * M_Amax * (1 + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q
    let K_rem : ℝ := E_ψ1 * E_ψ2 * (
      4 * M_Amax * (2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) +
      C_b1 * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) +
      2 * M_Amax * G0_1 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0_1))
    ‖boxFourier3D L (fun x => curl3D A₁ x k - curl3D A₂ x k) (-ξ)‖ ≤
      K_W * s ^ 2 * Real.exp (-t / 2) + K_rem * R_cut ^ 5 / (2 * s) := by
  intro L_tor M_Amax M_ψ1 M_ψ2 M_dψ M_ddψ M_div M_pot1 E_ψ1 E_ψ2 K_W R0_1 G0_1 C_b1 K_rem
  set D_L : ℝ := 3 * Real.sqrt 3 * L
  set gap : ℝ := 3 / 4 - 6 * (M_dψ + M_Amax) * (2 * L)
  set K_s : ℝ := 6 * (M_dψ + M_Amax) / gap + 8 * L * M_pot1 / Real.pi + 2
  have hMAmax_nn : 0 ≤ M_Amax := le_trans hMA1 (le_max_left _ _)
  have hMdψ_nn : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
  have hMddψ_nn : 0 ≤ M_ddψ := by dsimp only [M_ddψ]; positivity
  have hMp1_nn : 0 ≤ M_pot1 := by dsimp only [M_pot1, M_div]; positivity
  have hgap_gt : 1 / 4 < gap := by dsimp only [gap, M_dψ, M_Amax]; linarith
  have hgap_pos : 0 < gap := by linarith
  have hKs_ge2 : 2 ≤ K_s := by
    have hnn : 0 ≤ 6 * (M_dψ + M_Amax) / gap + 8 * L * M_pot1 / Real.pi := by positivity
    dsimp only [K_s]; linarith only [hnn]
  have hKs_pos : 0 < K_s := by linarith
  set ΔA : R3 → EuclideanSpace ℝ (Fin 3) := fun x => A₁ x - A₂ x
  have hΔA_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => ΔA x j) := fun j =>
    ((hA₁_cd j).of_le (by norm_num)).sub ((hA₂_cd j).of_le (by norm_num))
  have hΔA_supp : ∀ x : R3, x ∉ boxSetND e3 L → ΔA x = 0 := fun x hx => by
    dsimp only [ΔA]; rw [hA₁_supp x hx, hA₂_supp x hx, sub_self]
  have hcurl_diff_eq : ∀ x : R3, curl3D ΔA x k = curl3D A₁ x k - curl3D A₂ x k := fun x => by
    have hsub_d : ∀ (j m : Fin 3), dirDerivR b3 m (fun y => ΔA y j) x =
        dirDerivR b3 m (fun y => A₁ y j) x - dirDerivR b3 m (fun y => A₂ y j) x := fun j m => by
      unfold dirDerivR
      have hfd := ((hA₁_cd j).differentiable (by norm_num) x).hasFDerivAt.sub
        ((hA₂_cd j).differentiable (by norm_num) x).hasFDerivAt
      change (fderiv ℝ ((fun y => A₁ y j) - (fun y => A₂ y j)) x) (b3 m) = _
      rw [hfd.fderiv]; simp only [sub_apply]
    fin_cases k <;> (simp only [curl3D, hsub_d]; ring)
  have heq_f : (fun x => curl3D A₁ x k - curl3D A₂ x k) = fun x => curl3D ΔA x k :=
    funext fun x => (hcurl_diff_eq x).symm
  rw [heq_f]
  have hξ2_le : ‖ξ‖ ^ 2 + 1 ≤ s := by
    have h1 : ‖ξ‖ ^ 2 ≤ R_cut ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    linarith only [h1, hR2_le_sqrt, hsqrt_le_half, hs_ge4]
  set M_Trem_ξ : ℝ := 2 * (‖ξ‖ + 1) * (M_Amax + M_dψ)
  set M_pot_ξ : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div +
    M_Trem_ξ
  have hMpot_le : M_pot_ξ ≤ M_pot1 * R_cut := by
    have hT : M_Trem_ξ ≤ 4 * (M_Amax + M_dψ) * R_cut := by
      have hsum_nn : 0 ≤ M_Amax + M_dψ := by positivity
      dsimp only [M_Trem_ξ]
      nlinarith only [hξ, hR_ge1, hsum_nn]
    have hbase : M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div ≤
        (M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div) * R_cut := by
      have hb_nn : 0 ≤ M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div := by
        dsimp only [M_div]; positivity
      nlinarith only [hb_nn, hR_ge1]
    dsimp only [M_pot_ξ, M_pot1]; linarith only [hT, hbase]
  have hMpot_nn : 0 ≤ M_pot_ξ := by dsimp only [M_pot_ξ, M_Trem_ξ, M_div]; positivity
  have hcontr_ξ : 6 * (M_dψ + M_Amax) * (2 * L + 1 / (2 * s)) +
      M_pot_ξ * (2 * L / (2 * Real.pi * s)) ≤ 3 / 4 := by
    have ha : 6 * (M_dψ + M_Amax) * (1 / (2 * s)) ≤ gap / 2 := by
      have h1 : 6 * (M_dψ + M_Amax) / gap ≤ s := by
        have hK1 : 6 * (M_dψ + M_Amax) / gap ≤ K_s := by
          have hnn : 0 ≤ 8 * L * M_pot1 / Real.pi := by positivity
          dsimp only [K_s]; linarith only [hnn]
        have hKs_le_s : K_s ≤ s := by
          calc K_s ≤ K_s * K_s :=
                le_mul_of_one_le_right hKs_pos.le (by linarith only [hKs_ge2])
            _ = K_s ^ 2 := (sq K_s).symm
            _ ≤ s := hs_ge_Ks2
        exact hK1.trans hKs_le_s
      have hmul := (div_le_iff₀ hgap_pos).mp h1
      have hrew : 6 * (M_dψ + M_Amax) * (1 / (2 * s)) = (6 * (M_dψ + M_Amax)) / (2 * s) := by
        ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hmul]
    have hb : M_pot_ξ * (2 * L / (2 * Real.pi * s)) ≤ 1 / 8 := by
      have hrew : M_pot_ξ * (2 * L / (2 * Real.pi * s)) =
          (L / Real.pi) * (M_pot_ξ / s) := by field_simp [Real.pi_pos.ne', hs_pos.ne']
      rw [hrew]
      have h1 : M_pot_ξ / s ≤ M_pot1 * (R_cut / s) := by
        calc M_pot_ξ / s ≤ (M_pot1 * R_cut) / s := div_le_div_of_nonneg_right hMpot_le hs_pos.le
          _ = M_pot1 * (R_cut / s) := by ring
      have h2 : M_pot1 * (R_cut / s) ≤ M_pot1 * (1 / K_s) :=
        mul_le_mul_of_nonneg_left hR_div_s hMp1_nn
      have h3 : (L / Real.pi) * (M_pot1 * (1 / K_s)) ≤ 1 / 8 := by
        have hK : 8 * L * M_pot1 / Real.pi ≤ K_s := by
          have hnn : 0 ≤ 6 * (M_dψ + M_Amax) / gap := by positivity
          dsimp only [K_s]; linarith only [hnn]
        have hK1 : 8 * (L / Real.pi * M_pot1) ≤ K_s := by
          have heq : 8 * (L / Real.pi * M_pot1) = 8 * L * M_pot1 / Real.pi := by ring
          linarith only [hK, heq]
        have hrew2 : (L / Real.pi) * (M_pot1 * (1 / K_s)) = (L / Real.pi * M_pot1) / K_s := by
          ring
        rw [hrew2, div_le_div_iff₀ hKs_pos (by norm_num)]; linarith only [hK1]
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : 0 ≤ L / Real.pi)
      linarith only [h3, h4]
    have hsplit : 6 * (M_dψ + M_Amax) * (2 * L + 1 / (2 * s)) =
        6 * (M_dψ + M_Amax) * (2 * L) + 6 * (M_dψ + M_Amax) * (1 / (2 * s)) := by ring
    dsimp only [gap] at ha hgap_gt ⊢
    linarith only [ha, hb, hgap_gt, hsplit]
  -- Bound Sun's integral uniformly over all `B ⊥ (-ξ)` by `B_sun`, then apply Section 2!
  set β : ℝ := Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
  set E_β : ℝ := Real.exp (Real.sqrt 3 * (L / 2) * β)
  set W_max : ℝ := Real.sqrt (2 * E_β ^ 2 * (max E_ψ1 E_ψ2) ^ 2 *
    ((1 + 8 * β ^ 2 + 12 * M_dψ ^ 2) *
        (L ^ 3 + L_tor ^ 3 * (4 * L * M_pot_ξ / (Real.pi * s)) ^ 2) +
      3 * L_tor ^ 3 * (L_tor + 1 / (2 * s)) ^ 2 * (4 * M_pot_ξ) ^ 2))
  set R0_ξ : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L * M_pot_ξ / Real.pi)
  set G0_ξ : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot_ξ) ^ 2)
  set C_b_ξ : ℝ := ‖ξ‖ ^ 2 / 4 * (2 * M_Amax) +
    (2 * M_Amax * (‖ξ‖ + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q)
  set C_rem_ξ : ℝ := E_ψ1 * E_ψ2 * (
    4 * M_Amax * (L ^ (3 / 2 : ℝ) * R0_ξ + L ^ (3 / 2 : ℝ) * R0_ξ + R0_ξ ^ 2) +
    C_b_ξ * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_ξ + R0_ξ ^ 2) +
    2 * M_Amax * G0_ξ * (2 * L ^ (3 / 2 : ℝ) + 2 * R0_ξ))
  set B_sun : ℝ := (δ / s) * W_max ^ 2 + C_rem_ξ / (2 * s)
  have hBsun_nn : 0 ≤ B_sun := by
    have hL3 : 0 ≤ L ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hL _).le
    dsimp only [B_sun, C_rem_ξ, E_ψ1, E_ψ2, R0_ξ, G0_ξ, C_b_ξ, L_tor]; positivity
  have hsun_all : ∀ (B : OrthonormalBasis (Fin 3) ℝ R3),
      ⟪-ξ, B 0⟫ = 0 → ⟪-ξ, B 1⟫ = 0 →
      let μA : R3 → ℂ := fun x => (⟪ΔA x, B 0⟫ : ℂ) - Complex.I * (⟪ΔA x, B 1⟫ : ℂ)
      ‖∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * (⟪-(-ξ), x⟫ : ℂ)) * μA x *
          Complex.exp (polarCauchy3D (B 0) (B 1) μA x)‖ ≤ B_sun := fun B h0 h1 =>
    polarCauchy_cgo_sun_integral_noisy_bound hL hMA1 hMA2 hMdA hMddA hMq hδ_pos.le hs_ge1
      hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_supp hA₂_supp hA₁_b hA₂_b hdA₁_b hdA₂_b hddA₁_b hddA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn ξ B h0 h1 hξ2_le hcontr_ξ
  have hcurl_le := boxFourier3D_curl3D_bound_of_sun_bound hL hBsun_nn hΔA_c1 hΔA_supp ξ
    hsun_all k
  have hK_ge : 8 * L * M_pot1 / Real.pi ≤ K_s := by
    have hnn : 0 ≤ 6 * (M_dψ + M_Amax) / gap := by positivity
    dsimp only [K_s]; linarith only [hnn]
  exact hcurl_le.trans (mfs_ball_algebra_bound hL hMAmax_nn hMdψ_nn hMq
    (Real.exp_pos M_ψ1).le (Real.exp_pos M_ψ2).le hMp1_nn hMpot_nn hKs_pos hδ_pos
    hs_ge1 hs_pos hR_ge1 hR_pos hR_le_s (norm_nonneg ξ) hξ hMpot_le hR_div_s hK_ge
    ht_eq hs_eq)

private lemma mfs_asym_coeff_bound
    {L M_dA D_L K_W K_rem t s R_cut C_asym C_mag : ℝ}
    (hDL_pos : 0 < D_L) (hKW_nn : 0 ≤ K_W)
    (ht_ge_one : 1 ≤ t) (ht_pos : 0 < t) (hs_ge1 : 1 ≤ s) (hs_pos : 0 < s) (hR_pos : 0 < R_cut)
    (hs_eq : s = t / D_L) (hR_eq : R_cut = s ^ (2 / 15 : ℝ))
    (hCasym_eq : C_asym = 384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ)) +
      (K_rem / (2 * Real.pi ^ (3 / 2 : ℝ)) + 4 * M_dA * Real.sqrt (L ^ 3)) * D_L ^ (2 / 15 : ℝ))
    (hC_le : C_asym ≤ C_mag) :
    (K_W * s ^ 2 * Real.exp (-t / 2) + K_rem * R_cut ^ 5 / (2 * s)) *
        (R_cut / Real.pi) ^ (3 / 2 : ℝ) +
      4 * M_dA * Real.sqrt (L ^ 3) * R_cut⁻¹ ≤
      C_mag * t ^ (-(2 / 15 : ℝ)) := by
  have hRpi : (R_cut / Real.pi) ^ (3 / 2 : ℝ) = s ^ (1 / 5 : ℝ) / Real.pi ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hR_pos.le Real.pi_pos.le]; congr 1
    rw [hR_eq, ← Real.rpow_mul hs_pos.le]; norm_num
  have hs_inv_rpow : s ^ (-(2 / 15 : ℝ)) = D_L ^ (2 / 15 : ℝ) * t ^ (-(2 / 15 : ℝ)) := by
    rw [hs_eq, Real.div_rpow ht_pos.le hDL_pos.le, Real.rpow_neg hDL_pos.le, div_inv_eq_mul,
      mul_comm]
  have hR_inv : R_cut⁻¹ = s ^ (-(2 / 15 : ℝ)) := by
    rw [hR_eq, Real.rpow_neg hs_pos.le]
  have hterm_exp : K_W * s ^ 2 * Real.exp (-t / 2) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
      (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(2 / 15 : ℝ)) := by
    have hs23 : s ^ 2 * s ^ (1 / 5 : ℝ) ≤ s ^ 3 := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs_pos, ← Real.rpow_natCast s 3]
      exact Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
    have ht4_exp : t ^ 3 * Real.exp (-t / 2) ≤ 384 * t ^ (-(2 / 15 : ℝ)) := by
      have ht4 : (t / 2) ^ 4 / 24 ≤ Real.exp (t / 2) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ t / 2) 5
        have h4 : (t / 2) ^ 4 / (Nat.factorial 4 : ℝ) ≤
            ∑ i ∈ Finset.range 5, (t / 2) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i => (t / 2) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (by norm_num))
        have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
        rw [hfac] at h4; exact h4.trans h
      have hexp_inv : Real.exp (-t / 2) ≤ 384 / t ^ 4 := by
        have hpos4 : 0 < (t / 2) ^ 4 / 24 := by positivity
        rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg]
        refine (inv_anti₀ hpos4 ht4).trans_eq ?_; field_simp [ht_pos.ne']; ring
      have hinv_le : t⁻¹ ≤ t ^ (-(2 / 15 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le ht_ge_one (by norm_num)
      calc t ^ 3 * Real.exp (-t / 2) ≤ t ^ 3 * (384 / t ^ 4) :=
            mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = 384 * t⁻¹ := by field_simp [ht_pos.ne']
        _ ≤ 384 * t ^ (-(2 / 15 : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    rw [hRpi]
    calc K_W * s ^ 2 * Real.exp (-t / 2) * (s ^ (1 / 5 : ℝ) / Real.pi ^ (3 / 2 : ℝ))
        = (K_W / Real.pi ^ (3 / 2 : ℝ)) * ((s ^ 2 * s ^ (1 / 5 : ℝ)) * Real.exp (-t / 2)) := by
          ring
      _ ≤ (K_W / Real.pi ^ (3 / 2 : ℝ)) * (s ^ 3 * Real.exp (-t / 2)) := by gcongr
      _ = (K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * (t ^ 3 * Real.exp (-t / 2)) := by
          rw [hs_eq]; field_simp [hDL_pos.ne', Real.pi_pos.ne']
      _ ≤ (K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * (384 * t ^ (-(2 / 15 : ℝ))) := by gcongr
      _ = (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(2 / 15 : ℝ)) := by ring
  have hterm_rem : K_rem * R_cut ^ 5 / (2 * s) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
      (K_rem / (2 * Real.pi ^ (3 / 2 : ℝ))) * D_L ^ (2 / 15 : ℝ) * t ^ (-(2 / 15 : ℝ)) := by
    rw [hRpi]
    have hpow : R_cut ^ 5 * s ^ (1 / 5 : ℝ) / s = s ^ (-(2 / 15 : ℝ)) := by
      rw [← Real.rpow_natCast R_cut 5, hR_eq, ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos,
        div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs_pos]
      congr 1; norm_num
    calc K_rem * R_cut ^ 5 / (2 * s) * (s ^ (1 / 5 : ℝ) / Real.pi ^ (3 / 2 : ℝ))
        = (K_rem / (2 * Real.pi ^ (3 / 2 : ℝ))) * (R_cut ^ 5 * s ^ (1 / 5 : ℝ) / s) := by ring
      _ = (K_rem / (2 * Real.pi ^ (3 / 2 : ℝ))) * s ^ (-(2 / 15 : ℝ)) := by rw [hpow]
      _ = (K_rem / (2 * Real.pi ^ (3 / 2 : ℝ))) * D_L ^ (2 / 15 : ℝ) * t ^ (-(2 / 15 : ℝ)) := by
          rw [hs_inv_rpow]; ring
  have h1 : (K_W * s ^ 2 * Real.exp (-t / 2) + K_rem * R_cut ^ 5 / (2 * s)) *
        (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
      K_W * s ^ 2 * Real.exp (-t / 2) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) +
      K_rem * R_cut ^ 5 / (2 * s) * (R_cut / Real.pi) ^ (3 / 2 : ℝ) := by ring
  have h2 : 4 * M_dA * Real.sqrt (L ^ 3) * R_cut⁻¹ =
      (4 * M_dA * Real.sqrt (L ^ 3) * D_L ^ (2 / 15 : ℝ)) * t ^ (-(2 / 15 : ℝ)) := by
    rw [hR_inv, hs_inv_rpow]; ring
  rw [h1, hterm_rem, h2]
  have hle_asym : (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) * t ^ (-(2 / 15 : ℝ)) +
        (K_rem / (2 * Real.pi ^ (3 / 2 : ℝ))) * D_L ^ (2 / 15 : ℝ) * t ^ (-(2 / 15 : ℝ)) +
        (4 * M_dA * Real.sqrt (L ^ 3) * D_L ^ (2 / 15 : ℝ)) * t ^ (-(2 / 15 : ℝ)) =
      C_asym * t ^ (-(2 / 15 : ℝ)) := by rw [hCasym_eq]; ring
  have hmul := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg ht_pos.le (-(2 / 15 : ℝ)))
  linarith only [hterm_exp, hle_asym, hmul]

/-- **Unconditional Explicit `O((log(1/δ))^{-2/15})` Logarithmic `H⁻¹(Q_L)` Stability for
3D Nonlinear Magnetic Fields (Tzou 2008 / Sun 1993 / NSU 1995):**
For ANY `0 < δ ≤ 1 / 4`, ANY two compactly supported `C²` magnetic potentials `A₁, A₂` satisfying
the explicit `C¹` smallness bound `6 * (6 √2 L M_dA + max M_A1 M_A2) * (2 L) < 1 / 2`, ANY two
continuous coercive electric potentials `q₁, q₂` (**ZERO** smallness on `q₁, q₂`, **ZERO**
equal-curl
hypothesis, **ZERO** `HasMagFourierBound`!), noisy weak `H¹` DtN bound `≤ δ`, EVERY component
`k : Fin 3`, and EVERY `C²` test function `φ` supported in `Q_L`:
`|∫_{Q_L} (curl3D A₁ x k - curl3D A₂ x k) * φ x| ≤ C_mag * (log(1/δ))^{-2/15} * ‖φ‖_{H¹(Q_L)}`! -/
theorem nonlinear_magField_log_stability_3D
    {L M_A1 M_A2 M_dA M_ddA M_q q_min δ : ℝ} (hL : 0 < L)
    (hMA1 : 0 ≤ M_A1) (hMA2 : 0 ≤ M_A2) (hMdA : 0 ≤ M_dA) (hMddA : 0 ≤ M_ddA) (hMq : 0 ≤ M_q)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {A₁ A₂ : R3 → EuclideanSpace ℝ (Fin 3)}
    (hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
    (hA₂_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x j))
    (hA₁_c : Continuous A₁) (hA₂_c : Continuous A₂)
    (hA₁_supp : ∀ x : R3, x ∉ boxSetND e3 L → A₁ x = 0)
    (hA₂_supp : ∀ x : R3, x ∉ boxSetND e3 L → A₂ x = 0)
    (hA₁_b : ∀ x ∈ closedBox3 L, ‖A₁ x‖ ≤ M_A1) (hA₂_b : ∀ x ∈ closedBox3 L, ‖A₂ x‖ ≤ M_A2)
    (hdA₁_b : ∀ j m : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 m (fun y => A₁ y j) x| ≤ M_dA)
    (hdA₂_b : ∀ j m : Fin 3, ∀ x ∈ closedBox3 L, |dirDerivR e3 m (fun y => A₂ y j) x| ≤ M_dA)
    (hddA₁_b : ∀ j m r : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 r (dirDerivR e3 m (fun y => A₁ y j)) x| ≤ M_ddA)
    (hddA₂_b : ∀ j m r : Fin 3, ∀ x ∈ closedBox3 L,
      |dirDerivR e3 r (dirDerivR e3 m (fun y => A₂ y j)) x| ≤ M_ddA)
    (hsmall : 6 * (6 * Real.sqrt 2 * L * M_dA + max M_A1 M_A2) * (2 * L) < 1 / 2)
    {q₁ q₂ : R3 → ℝ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_b : ∀ x ∈ closedBox3 L, |q₁ x| ≤ M_q) (hq₂_b : ∀ x ∈ closedBox3 L, |q₂ x| ≤ M_q)
    (hq₁_m : ∀ x ∈ closedBox3 L, q_min ≤ q₁ x) (hq₂_m : ∀ x ∈ closedBox3 L, q_min ≤ q₂ x)
    (hcoerc1 : M_A1 ^ 2 - q_min < 6 / L ^ 2) (hcoerc2 : M_A2 ^ 2 - q_min < 6 / L ^ 2)
    (hdtn : HasWeakH1MagDtNBound hL hMA1 hMA2 hMq hA₁_c hA₂_c hA₁_b hA₂_b
      hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 δ)
    (k : Fin 3)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x : R3, x ∉ boxSetND e3 L → φ x = 0) :
    let L_tor : ℝ := 2 * L
    let M_Amax : ℝ := max M_A1 M_A2
    let M_ψ1 : ℝ := 2 * Real.sqrt 2 * L * M_A1
    let M_ψ2 : ℝ := 2 * Real.sqrt 2 * L * M_A2
    let M_dψ : ℝ := 6 * Real.sqrt 2 * L * M_dA
    let M_ddψ : ℝ := 54 * Real.sqrt 2 * L * M_ddA
    let M_div : ℝ := 3 * M_dA
    let M_pot1 : ℝ := M_ddψ + 3 * M_dψ ^ 2 + 6 * M_Amax * M_dψ + M_Amax ^ 2 + M_q + M_div +
      4 * (M_Amax + M_dψ)
    let E_ψ1 : ℝ := Real.exp M_ψ1
    let E_ψ2 : ℝ := Real.exp M_ψ2
    let D_L : ℝ := 3 * Real.sqrt 3 * L
    let gap : ℝ := 3 / 4 - 6 * (M_dψ + M_Amax) * (2 * L)
    let K_s : ℝ := 6 * (M_dψ + M_Amax) / gap + 8 * L * M_pot1 / Real.pi + 2
    let t₀ : ℝ := D_L * max 4 (K_s ^ 2)
    let K_W : ℝ := 2 * (max E_ψ1 E_ψ2) ^ 2 *
      ((19 + 12 * M_dψ ^ 2) * (9 * L ^ 3) +
        3 * L_tor ^ 3 * (L_tor + 1 / 2) ^ 2 * (4 * M_pot1) ^ 2)
    let R0_1 : ℝ := Real.sqrt (L_tor ^ 3) * (4 * L * M_pot1 / Real.pi)
    let G0_1 : ℝ := Real.sqrt (3 * L_tor ^ 3 * (L_tor + 1) ^ 2 * (4 * M_pot1) ^ 2)
    let C_b1 : ℝ := M_Amax / 2 + 2 * M_Amax * (1 + 4 * M_dψ) + 2 * M_Amax ^ 2 + 2 * M_q
    let K_rem : ℝ := E_ψ1 * E_ψ2 * (
      4 * M_Amax * (2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) +
      C_b1 * (L ^ 3 + 2 * L ^ (3 / 2 : ℝ) * R0_1 + R0_1 ^ 2) +
      2 * M_Amax * G0_1 * (2 * L ^ (3 / 2 : ℝ) + 2 * R0_1))
    let C_asym : ℝ :=
      (384 * K_W / (D_L ^ 3 * Real.pi ^ (3 / 2 : ℝ))) +
        (K_rem / (2 * Real.pi ^ (3 / 2 : ℝ)) + 4 * M_dA * Real.sqrt (L ^ 3)) * D_L ^ (2 / 15 : ℝ)
    let C_mag : ℝ := max C_asym (4 * M_dA * Real.sqrt (L ^ 3) * t₀ ^ (2 / 15 : ℝ))
    |∫ x in boxSetND e3 L, (curl3D A₁ x k - curl3D A₂ x k) * φ x| ≤
      C_mag * (Real.log (1 / δ)) ^ (-(2 / 15 : ℝ)) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro L_tor M_Amax M_ψ1 M_ψ2 M_dψ M_ddψ M_div M_pot1 E_ψ1 E_ψ2 D_L gap K_s t₀ K_W R0_1 G0_1
    C_b1 K_rem C_asym C_mag
  have hX : MeasurableSet (boxSetND e3 L) := measurableSet_boxSetND e3 L
  have hMAmax_nn : 0 ≤ M_Amax := le_trans hMA1 (le_max_left _ _)
  have hMdψ_nn : 0 ≤ M_dψ := by dsimp only [M_dψ]; positivity
  have hMddψ_nn : 0 ≤ M_ddψ := by dsimp only [M_ddψ]; positivity
  have hMp1_nn : 0 ≤ M_pot1 := by dsimp only [M_pot1, M_div]; positivity
  have hDL_pos : 0 < D_L := by dsimp only [D_L]; positivity
  have hgap_gt : 1 / 4 < gap := by dsimp only [gap, M_dψ, M_Amax]; linarith
  have hgap_pos : 0 < gap := by linarith
  have hKs_ge2 : 2 ≤ K_s := by
    have : 0 ≤ 6 * (M_dψ + M_Amax) / gap + 8 * L * M_pot1 / Real.pi := by positivity
    dsimp only [K_s]; linarith
  have hKs_pos : 0 < K_s := by linarith
  set t : ℝ := Real.log (1 / δ)
  have ht_ge_one : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := by linarith
  have hφ_norm_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  have hcurl_cont : Continuous (fun x => curl3D A₁ x k - curl3D A₂ x k) := by
    have hc : ∀ {A : R3 → EuclideanSpace ℝ (Fin 3)},
        (∀ j : Fin 3, ContDiff ℝ 2 (fun x => A x j)) →
        Continuous (fun x => curl3D A x k) := fun {A} hA => by
      fin_cases k
      · exact (continuous_dirDerivR b3 1 ((hA 2).of_le (by norm_num))).sub
          (continuous_dirDerivR b3 2 ((hA 1).of_le (by norm_num)))
      · exact (continuous_dirDerivR b3 2 ((hA 0).of_le (by norm_num))).sub
          (continuous_dirDerivR b3 0 ((hA 2).of_le (by norm_num)))
      · exact (continuous_dirDerivR b3 0 ((hA 1).of_le (by norm_num))).sub
          (continuous_dirDerivR b3 1 ((hA 0).of_le (by norm_num)))
    exact (hc hA₁_cd).sub (hc hA₂_cd)
  have hcurl_bd : ∀ x ∈ closedBox3 L, |curl3D A₁ x k - curl3D A₂ x k| ≤ 4 * M_dA := fun x hx => by
    have hb1 : ∀ {A : R3 → EuclideanSpace ℝ (Fin 3)},
        (∀ j m : Fin 3, ∀ y ∈ closedBox3 L, |dirDerivR e3 m (fun z => A z j) y| ≤ M_dA) →
        |curl3D A x k| ≤ 2 * M_dA := fun {A} hd => by
      have he : ∀ m : Fin 3, b3 m = e3 m := fun m => by ext r; simp [b3, e3]
      have hdm : ∀ j m : Fin 3, |dirDerivR b3 m (fun z => A z j) x| ≤ M_dA := fun j m => by
        have : dirDerivR b3 m (fun z => A z j) x = dirDerivR e3 m (fun z => A z j) x := by
          unfold dirDerivR; rw [he m]
        rw [this]; exact hd j m x hx
      fin_cases k
      · exact (abs_sub _ _).trans (by linarith [hdm 2 1, hdm 1 2])
      · exact (abs_sub _ _).trans (by linarith [hdm 0 2, hdm 2 0])
      · exact (abs_sub _ _).trans (by linarith [hdm 1 0, hdm 0 1])
    exact (abs_sub _ _).trans (by linarith [hb1 hdA₁_b, hb1 hdA₂_b])
  by_cases ht_big : t₀ ≤ t
  · -- Asymptotic regime `t ≥ t₀`: set `s = t / D_L ≥ max 4 (K_s²)` and `R_cut = s^{2/15}`!
    set s : ℝ := t / D_L
    have hs_ge_max : max 4 (K_s ^ 2) ≤ s := by
      rw [le_div_iff₀ hDL_pos]; dsimp only [t₀] at ht_big; linarith
    have hs_ge4 : 4 ≤ s := le_trans (le_max_left _ _) hs_ge_max
    have hs_ge_Ks2 : K_s ^ 2 ≤ s := le_trans (le_max_right _ _) hs_ge_max
    have hs_ge1 : 1 ≤ s := by linarith
    have hs_pos : 0 < s := by linarith
    have hKs_le_sqrt : K_s ≤ Real.sqrt s := by
      calc K_s = Real.sqrt (K_s ^ 2) := (Real.sqrt_sq hKs_pos.le).symm
        _ ≤ Real.sqrt s := Real.sqrt_le_sqrt hs_ge_Ks2
    have hsqrt_le_half : Real.sqrt s ≤ s / 2 := by
      have hsq : s ≤ (s / 2) ^ 2 := by nlinarith only [hs_ge4]
      calc Real.sqrt s ≤ Real.sqrt ((s / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = s / 2 := Real.sqrt_sq (by positivity)
    set R_cut : ℝ := s ^ (2 / 15 : ℝ)
    have hR_ge1 : 1 ≤ R_cut := Real.one_le_rpow hs_ge1 (by norm_num)
    have hR_pos : 0 < R_cut := by linarith
    have hR_le_sqrt : R_cut ≤ Real.sqrt s := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
    have hR_le_s : R_cut ≤ s := hR_le_sqrt.trans (by linarith)
    have hR2_le_sqrt : R_cut ^ 2 ≤ Real.sqrt s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast R_cut 2]
      dsimp only [R_cut]; rw [← Real.rpow_mul hs_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
    have hR_div_s : R_cut / s ≤ 1 / K_s := by
      have h1 : R_cut / s ≤ Real.sqrt s / s := div_le_div_of_nonneg_right hR_le_sqrt hs_pos.le
      have h2 : Real.sqrt s / s = 1 / Real.sqrt s := by
        have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
        have hne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
        field_simp [hs_pos.ne', hne]; linarith
      have h3 : 1 / Real.sqrt s ≤ 1 / K_s :=
        one_div_le_one_div_of_le hKs_pos hKs_le_sqrt
      linarith
    set ε_R : ℝ := K_W * s ^ 2 * Real.exp (-t / 2) + K_rem * R_cut ^ 5 / (2 * s)
    have hε_nn : 0 ≤ ε_R := by
      have hL3 : 0 ≤ L ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hL _).le
      dsimp only [ε_R, K_W, K_rem, E_ψ1, E_ψ2, C_b1, R0_1, G0_1, L_tor]; positivity
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        ‖boxFourier3D L (fun x => curl3D A₁ x k - curl3D A₂ x k) (-ξ)‖ ≤ ε_R := fun ξ hξ =>
      mfs_low_freq_ball_bound (t := t) (s := s) hL hMA1 hMA2 hMdA hMddA hMq hδ_pos
        hA₁_cd hA₂_cd hA₁_c hA₂_c hA₁_supp hA₂_supp hA₁_b hA₂_b hdA₁_b hdA₂_b hddA₁_b hddA₂_b
        hsmall hq₁_c hq₂_c hq₁_b hq₂_b hq₁_m hq₂_m hcoerc1 hcoerc2 hdtn k rfl rfl
        hs_ge4 hs_ge1 hs_pos hsqrt_le_half hR_ge1 hR_pos hR_le_s hR2_le_sqrt
        hs_ge_Ks2 hR_div_s ξ hξ
    have hstab := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 4 * M_dA)
      hR_pos hε_nn hcurl_cont hcurl_bd hlow hφ hφ_supp
    have hKW_nn : 0 ≤ K_W := by dsimp only [K_W, E_ψ1, E_ψ2, L_tor]; positivity
    have hcoeff : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) +
          4 * M_dA * Real.sqrt (L ^ 3) * R_cut⁻¹ ≤
        C_mag * t ^ (-(2 / 15 : ℝ)) :=
      mfs_asym_coeff_bound hDL_pos hKW_nn ht_ge_one ht_pos hs_ge1 hs_pos hR_pos
        rfl rfl rfl (le_max_left _ _)
    exact hstab.trans (mul_le_mul_of_nonneg_right hcoeff hφ_norm_nn)
  · -- Non-asymptotic regime `t < t₀`: direct Cauchy-Schwarz `L²` bound on `curl3D A₁ - curl3D A₂`!
    push Not at ht_big
    have hL2_φ : Real.sqrt (∫ x in boxSetND e3 L, φ x ^ 2) ≤
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
      have h1 := h1ValLp_norm_le L (embH1 L hL φ (hφ.of_le (by norm_num)))
      have h2 : ‖h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖ ^ 2 =
          ∫ x in boxSetND e3 L, φ x ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        have hae := h1ValLp_embH1_coeFn L hL φ (hφ.of_le (by norm_num))
        unfold μBox3
        exact integral_congr_ae (hae.mono fun x hx => by
          dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq])
      have hsq : Real.sqrt (∫ x in boxSetND e3 L, φ x ^ 2) =
          ‖h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖ := by
        rw [← h2, Real.sqrt_sq (norm_nonneg _)]
      rw [hsq]; exact h1
    have hcs : |∫ x in boxSetND e3 L, (curl3D A₁ x k - curl3D A₂ x k) * φ x| ≤
        4 * M_dA * Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, φ x ^ 2) := by
      have hi1 : IntegrableOn (fun x => |(curl3D A₁ x k - curl3D A₂ x k) * φ x|)
          (boxSetND e3 L) volume :=
        ((hcurl_cont.mul hφ.continuous).abs.continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      have hi2 : IntegrableOn (fun x => 4 * M_dA * |φ x|) (boxSetND e3 L) volume :=
        ((continuous_const.mul hφ.continuous.abs).continuousOn.integrableOn_compact
          (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
      have hpt : ∀ x ∈ boxSetND e3 L, |(curl3D A₁ x k - curl3D A₂ x k) * φ x| ≤ 4 * M_dA * |φ x| :=
        fun x hx => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (hcurl_bd x (boxSetND_subset_closedBox3 L hx)) (abs_nonneg _)
      have h1 : |∫ x in boxSetND e3 L, (curl3D A₁ x k - curl3D A₂ x k) * φ x| ≤
          4 * M_dA * ∫ x in boxSetND e3 L, |φ x| := by
        calc |∫ x in boxSetND e3 L, (curl3D A₁ x k - curl3D A₂ x k) * φ x|
            ≤ ∫ x in boxSetND e3 L, |(curl3D A₁ x k - curl3D A₂ x k) * φ x| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in boxSetND e3 L, 4 * M_dA * |φ x| := setIntegral_mono_on hi1 hi2 hX hpt
          _ = 4 * M_dA * ∫ x in boxSetND e3 L, |φ x| := integral_const_mul _ _
      have hφ_L1 : ∫ x in boxSetND e3 L, |φ x| ≤
          Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, φ x ^ 2) := by
        have hL32 : L ^ (3 / 2 : ℝ) = Real.sqrt (L ^ 3) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 3, ← Real.rpow_mul hL.le]; norm_num
        rw [← hL32]
        exact mfr_box3_L1_le_L2 hL hφ.continuous.abs (fun _ => abs_nonneg _) (Real.sqrt_nonneg _)
          (by
            have hsq_eq : (fun x => |φ x| ^ 2) = fun x => φ x ^ 2 := funext fun x => sq_abs (φ x)
            rw [hsq_eq, Real.sq_sqrt (setIntegral_nonneg hX fun _ _ => sq_nonneg _)])
      calc |∫ x in boxSetND e3 L, (curl3D A₁ x k - curl3D A₂ x k) * φ x|
          ≤ 4 * M_dA * ∫ x in boxSetND e3 L, |φ x| := h1
        _ ≤ 4 * M_dA * (Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, φ x ^ 2)) :=
            mul_le_mul_of_nonneg_left hφ_L1 (by positivity)
        _ = 4 * M_dA * Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, φ x ^ 2) := by ring
    have ht_fac : 1 ≤ t₀ ^ (2 / 15 : ℝ) * t ^ (-(2 / 15 : ℝ)) := by
      have hle : t ^ (2 / 15 : ℝ) ≤ t₀ ^ (2 / 15 : ℝ) :=
        Real.rpow_le_rpow ht_pos.le ht_big.le (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht_pos.le (-(2 / 15 : ℝ)))
      rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hC_ge : 4 * M_dA * Real.sqrt (L ^ 3) ≤ C_mag * t ^ (-(2 / 15 : ℝ)) := by
      have h1 : 4 * M_dA * Real.sqrt (L ^ 3) ≤
          (4 * M_dA * Real.sqrt (L ^ 3) * t₀ ^ (2 / 15 : ℝ)) * t ^ (-(2 / 15 : ℝ)) := by
        calc 4 * M_dA * Real.sqrt (L ^ 3) = (4 * M_dA * Real.sqrt (L ^ 3)) * 1 := (mul_one _).symm
          _ ≤ (4 * M_dA * Real.sqrt (L ^ 3)) * (t₀ ^ (2 / 15 : ℝ) * t ^ (-(2 / 15 : ℝ))) :=
              mul_le_mul_of_nonneg_left ht_fac (by positivity)
          _ = _ := by ring
      have h2 : 4 * M_dA * Real.sqrt (L ^ 3) * t₀ ^ (2 / 15 : ℝ) ≤ C_mag := le_max_right _ _
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht_pos.le _))
    calc |∫ x in boxSetND e3 L, (curl3D A₁ x k - curl3D A₂ x k) * φ x|
        ≤ 4 * M_dA * Real.sqrt (L ^ 3) * Real.sqrt (∫ x in boxSetND e3 L, φ x ^ 2) := hcs
      _ ≤ 4 * M_dA * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ :=
          mul_le_mul_of_nonneg_left hL2_φ (by positivity)
      _ ≤ C_mag * t ^ (-(2 / 15 : ℝ)) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ :=
          mul_le_mul_of_nonneg_right hC_ge hφ_norm_nn

end NonlinearMagneticFieldLogStability

/-! ## Section 5: Concrete Non-Vacuity Witness for Nonlinear Magnetic Field Stability -/

section ConcreteMagFieldStabilityWitness

/-- **Concrete Non-Vacuity Witness for `nonlinear_magField_log_stability_3D`:**
On `Q_1 = (-1/2, 1/2)³`, there exists an explicit compactly supported `C^∞` magnetic potential `A₁`
with genuinely nonzero magnetic field `curl3D A₁ ≠ 0`, a positive `C²` compactly supported test
function `φ` with strictly positive pairing `∫_{Q_1} curl3D A₁ x 2 * φ x ≠ 0`, and explicit positive
constants satisfying ALL hypotheses of `nonlinear_magField_log_stability_3D` simultaneously! -/
theorem concrete_nonlinear_magField_stability_witness_3D :
    ∃ (A₁ : R3 → EuclideanSpace ℝ (Fin 3)) (φ : R3 → ℝ) (k : Fin 3)
      (_hA₁_cd : ∀ j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x j))
      (_hA₁_c : Continuous A₁)
      (_hA₁_supp : ∀ x : R3, x ∉ boxSetND e3 1 → A₁ x = 0)
      (_hφ : ContDiff ℝ 2 φ)
      (_hφ_supp : ∀ x : R3, x ∉ boxSetND e3 1 → φ x = 0)
      (M_A1 M_dA M_ddA : ℝ),
      0 ≤ M_A1 ∧ 0 ≤ M_dA ∧ 0 ≤ M_ddA ∧
      (∀ x ∈ closedBox3 1, ‖A₁ x‖ ≤ M_A1) ∧
      (∀ j m : Fin 3, ∀ x ∈ closedBox3 1, |dirDerivR e3 m (fun y => A₁ y j) x| ≤ M_dA) ∧
      (∀ j m r : Fin 3, ∀ x ∈ closedBox3 1,
        |dirDerivR e3 r (dirDerivR e3 m (fun y => A₁ y j)) x| ≤ M_ddA) ∧
      6 * (6 * Real.sqrt 2 * 1 * M_dA + max M_A1 0) * (2 * 1) < 1 / 2 ∧
      M_A1 ^ 2 - 0 < 6 / (1 : ℝ) ^ 2 ∧
      (∫ x in boxSetND e3 1, (curl3D A₁ x k - curl3D (fun _ => 0) x k) * φ x) ≠ 0 := by
  obtain ⟨A₁, M_A1, M_dA, M_ddA, _, hMA1, hMdA, hMddA, _, hA₁_cd, hA₁_supp, hA₁_c,
    hA₁_b, hdA₁_b, hddA₁_b, hsmall, _, _, hcoerc, hcurl_ne, _, _⟩ :=
    concrete_nonlinear_magField_and_pot_witness_3D
  have hk_ex : ∃ k : Fin 3, curl3D A₁ 0 k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hcurl_ne; ext k; exact hall k
  obtain ⟨k, hk⟩ := hk_ex
  set f : R3 → ℝ := fun x => curl3D A₁ x k
  have hf_cont : Continuous f := by
    dsimp only [f]
    fin_cases k
    · exact (continuous_dirDerivR b3 1 ((hA₁_cd 2).of_le (by norm_num))).sub
        (continuous_dirDerivR b3 2 ((hA₁_cd 1).of_le (by norm_num)))
    · exact (continuous_dirDerivR b3 2 ((hA₁_cd 0).of_le (by norm_num))).sub
        (continuous_dirDerivR b3 0 ((hA₁_cd 2).of_le (by norm_num)))
    · exact (continuous_dirDerivR b3 0 ((hA₁_cd 1).of_le (by norm_num))).sub
        (continuous_dirDerivR b3 1 ((hA₁_cd 0).of_le (by norm_num)))
  have hpos0 : 0 < |f 0| := abs_pos.mpr hk
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0))
    (|f 0| / 2) (by positivity)
  set r : ℝ := min r0 (1 / 4)
  have hr_pos : 0 < r := lt_min hr0_pos (by norm_num)
  have hr_le : r ≤ 1 / 4 := min_le_right _ _
  let b : ContDiffBump (0 : R3) := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : R3 → ℝ := b
  have hφ_cd : ContDiff ℝ 2 φ := b.contDiff
  have hball_sub : Metric.ball (0 : R3) r ⊆ boxSetND e3 1 := fun x hx j => by
    have hnorm : ‖x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hcoord : |x j| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hc : ⟪e3 j, x⟫ = x j := by simp [e3, EuclideanSpace.inner_single_left]
    rw [hc]
    have habs : |x j| < 1 / 4 := lt_of_le_of_lt hcoord (lt_of_lt_of_le hnorm hr_le)
    rw [abs_lt] at habs
    constructor <;> linarith
  have hφ_supp : ∀ x : R3, x ∉ boxSetND e3 1 → φ x = 0 := fun x hx => by
    apply b.zero_of_le_dist
    by_contra hlt; push Not at hlt
    exact hx (hball_sub (by simpa [Metric.mem_ball] using hlt))
  have hcurl0 : ∀ x : R3, curl3D (fun _ : R3 => (0 : EuclideanSpace ℝ (Fin 3))) x k = 0 :=
    fun x => by
    fin_cases k <;> simp [curl3D, dirDerivR, fderiv_const_apply]
  refine ⟨A₁, φ, k, hA₁_cd, hA₁_c, hA₁_supp, hφ_cd, hφ_supp, M_A1, M_dA, M_ddA,
    hMA1, hMdA, hMddA, hA₁_b, hdA₁_b, hddA₁_b, by rwa [max_eq_left hMA1], hcoerc, ?_⟩
  simp_rw [hcurl0, sub_zero]
  set sgn : ℝ := if 0 < f 0 then 1 else -1
  have hsgn_f0 : sgn * f 0 = |f 0| := by
    dsimp only [sgn]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · push Not at h; rw [abs_of_nonpos h]; ring
  have hpt_nn : ∀ x ∈ boxSetND e3 1, 0 ≤ sgn * (f x * φ x) := fun x _ => by
    by_cases hmem : x ∈ Metric.ball (0 : R3) r
    · have hdist : dist x 0 < r0 := lt_of_lt_of_le (Metric.mem_ball.mp hmem) (min_le_left _ _)
      have hfd : |f x - f 0| < |f 0| / 2 := by simpa [Real.dist_eq] using hr0 hdist
      have hsgn_fx : |f 0| / 2 ≤ sgn * f x := by
        have h1 : |sgn * f x - sgn * f 0| = |f x - f 0| := by
          rw [← mul_sub, abs_mul]
          have : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          rw [this, one_mul]
        rw [hsgn_f0] at h1
        have h2 := (abs_le.mp (h1.trans_le hfd.le)).1
        linarith
      have hmul : 0 ≤ (sgn * f x) * φ x := mul_nonneg (by linarith) b.nonneg
      linarith
    · have h0 : φ x = 0 := b.zero_of_le_dist (by simpa [Metric.mem_ball] using hmem)
      rw [h0, mul_zero, mul_zero]
  have hpos_int : 0 < ∫ x in boxSetND e3 1, sgn * (f x * φ x) := by
    have hcb_sub : Metric.ball (0 : R3) (r / 2) ⊆ boxSetND e3 1 :=
      (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)).trans hball_sub
    have hi_box : IntegrableOn (fun x => sgn * (f x * φ x)) (boxSetND e3 1) volume :=
      ((continuous_const.mul (hf_cont.mul hφ_cd.continuous)).continuousOn.integrableOn_compact
        (isCompact_closedBox3 1)).mono_set (boxSetND_subset_closedBox3 1)
    have hmono1 : ∫ x in Metric.ball (0 : R3) (r / 2), sgn * (f x * φ x) ≤
        ∫ x in boxSetND e3 1, sgn * (f x * φ x) :=
      setIntegral_mono_set hi_box
        ((ae_restrict_iff' (measurableSet_boxSetND e3 1)).mpr (Eventually.of_forall hpt_nn))
        (Eventually.of_forall hcb_sub)
    have hlow_ball : ∀ x ∈ Metric.ball (0 : R3) (r / 2), |f 0| / 2 ≤ sgn * (f x * φ x) :=
      fun x hx => by
        have hdist : dist x 0 < r0 :=
          lt_of_lt_of_le (lt_trans (Metric.mem_ball.mp hx) (by linarith : r / 2 < r))
            (min_le_left r0 (1 / 4 : ℝ))
        have hfd : |f x - f 0| < |f 0| / 2 := by simpa [Real.dist_eq] using hr0 hdist
        have hφ1 : φ x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        have h1 : |sgn * f x - sgn * f 0| = |f x - f 0| := by
          rw [← mul_sub, abs_mul]
          have : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          rw [this, one_mul]
        rw [hsgn_f0] at h1
        have h2 := (abs_le.mp (h1.trans_le hfd.le)).1
        rw [hφ1, mul_one]; linarith
    have hi_c : IntegrableOn (fun _ : R3 => |f 0| / 2) (Metric.ball (0 : R3) (r / 2)) volume :=
      integrableOn_const (measure_ball_lt_top.ne)
    have hmono2 : ∫ _x in Metric.ball (0 : R3) (r / 2), |f 0| / 2 ≤
        ∫ x in Metric.ball (0 : R3) (r / 2), sgn * (f x * φ x) :=
      setIntegral_mono_on hi_c (hi_box.mono_set hcb_sub) Metric.isOpen_ball.measurableSet hlow_ball
    have hvol_pos : 0 < (volume (Metric.ball (0 : R3) (r / 2))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne'
        measure_ball_lt_top.ne
    have hconst_int : ∫ _x in Metric.ball (0 : R3) (r / 2), |f 0| / 2 =
        (volume (Metric.ball (0 : R3) (r / 2))).toReal * (|f 0| / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    have hpos_c : 0 < (volume (Metric.ball (0 : R3) (r / 2))).toReal * (|f 0| / 2) := by positivity
    linarith
  rw [integral_const_mul] at hpos_int
  intro hz
  change ∫ x in boxSetND e3 1, f x * φ x = 0 at hz
  rw [hz, mul_zero] at hpos_int
  exact lt_irrefl 0 hpos_int

end ConcreteMagFieldStabilityWitness

end MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D
