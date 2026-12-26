# 3D Magnetic Schrödinger Calderón (Sun Small-`C¹` Regime) — Joint `curl A` & `q` Recovery and Logarithmic Stability (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of the **3D magnetic Schrödinger Calderón inverse boundary value problem** `(-i∇ + A(x))² u + q(x) u = 0` (linear in `u`, with nonlinear `|A|²` coupling in `A ↦ Λ_{A,q}`) directly in the realizable weak `H¹(Q_L; ℂ)` Sobolev energy space in the Sun (1993) small-`C¹` magnetic-potential regime:

1. **`nonlinear_magField_recovery_3d`**: Recovers `curl3D A₁ = curl3D A₂` on `closedBox3 L` and an explicit `C²` boundary-vanishing `U(1)` gauge `φ` (`A₂ = A₁ + ∇φ`) from equal weak `H¹` magnetic DtN maps (zero a priori equal-curl assumption, under small-`C¹` compactly supported `A₁, A₂`).
2. **`nonlinear_full_magSchrod_uniqueness_3d`**: Jointly recovers **both** `curl3D A₁ = curl3D A₂` (up to `U(1)` gauge `φ`) **and** `q₁ = q₂` on `closedBox3 L`.
3. **`nonlinear_magField_log_stability_3d`**: Quantitative `O((log(1/δ))^{-2/15})` `H⁻¹(Q_L)` logarithmic stability for `curl3D A₁ - curl3D A₂` without equal-curl hypotheses.
4. **`nonlinear_nonzeroField_pot_log_stability_3d`**: Quantitative `O((log(1/δ))^{-2/7})` `H⁻¹(Q_L)` logarithmic stability for `q₁ - q₂` at nonzero magnetic field **assuming equal magnetic fields `curl3D A₁ = curl3D A₂` on `closedBox3 L`** (`A₁ = A₂` outside `Q_L`, so `A₁ - A₂` is pure `U(1)` gauge).
5. **`concrete_nonlinear_magField_and_pot_witness_3d`**: Explicit compactly supported `C^∞` potential `A₁` with `curl3D A₁ 0 ≠ 0` separating weak `H¹` magnetic DtN maps and pairing nontrivially in `H⁻¹(Q_1)`.
6. **`isakov_partial_data_full_magSchrod_uniqueness_3d`** & **`concrete_isakov_partial_data_mag_witness_3d`**: Local partial-data (`Γ × Γ`, vanishing on inaccessible face `{x₀ = L/2}`) joint recovery of `curl3D A₁ = curl3D A₂` and `q₁ = q₂` via flat-face odd reflection, plus nonzero-curl partial-data witness.

> **Scope notes:** (1) The PDE `(-i∇ + A)² u + q u = 0` is **linear in `u`** ("nonlinear" refers to the quadratic `|A|² u` term and nonlinear parameter-to-DtN map `A ↦ Λ_{A,q}` as in Sun 1993); (2) all recovery and stability theorems assume compactly supported `C²` potentials `A_i = 0` outside `Q_L`, explicit Sun-1993 `C¹` smallness `6(6√2 L M_{dA} + M_A)(2L) < 1/2`, and Lax–Milgram coercivity `M_A² - q_min < 6/L²` (zero smallness on `q_i`), plus `HasMagFourierBound` and `hdrift_small` for electric-potential recovery; (3) Theorem 4 proves `q₁ - q₂` stability at nonzero magnetic field under matching magnetic fields `curl3D A₁ = curl3D A₂` on `closedBox3 L` (not general differing `curl3D A₁ ≠ curl3D A₂` as in Tzou 2008).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
