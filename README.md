# Nonlinear 3D Magnetic Schrödinger Calderón — Joint `curl A` & `q` Recovery and Logarithmic Stability (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of the **nonlinear 3D magnetic Schrödinger Calderón problem** directly in the realizable weak `H¹(Q_L; ℂ)` Sobolev energy space (Sun 1993 / Nakamura–Sun–Uhlmann 1995 / Tzou 2008):

1. **`nonlinear_magField_recovery_3d`**: Recovers `curl3D A₁ = curl3D A₂` on `closedBox3 L` and an explicit `C²` boundary-vanishing `U(1)` gauge `φ` (`A₂ = A₁ + ∇φ`) from equal nonlinear weak `H¹` DtN maps alone — zero a priori equal-curl assumption.
2. **`nonlinear_full_magSchrod_uniqueness_3d`**: Jointly recovers **both** `curl3D A₁ = curl3D A₂` (up to `U(1)` gauge `φ`) **and** `q₁ = q₂` on `closedBox3 L`.
3. **`nonlinear_magField_log_stability_3d`**: Unconditional `O((log(1/δ))^{-2/15})` `H⁻¹(Q_L)` logarithmic stability for `curl3D A₁ - curl3D A₂` without equal-curl hypotheses.
4. **`nonlinear_nonzeroField_pot_log_stability_3d`**: Unconditional `O((log(1/δ))^{-2/7})` `H⁻¹(Q_L)` logarithmic stability for `q₁ - q₂` at genuinely nonzero magnetic field.
5. **`concrete_nonlinear_magField_and_pot_witness_3d`**: Explicit compactly supported `C^∞` potential `A₁` with `curl3D A₁ 0 ≠ 0` separating nonlinear weak `H¹` magnetic DtN maps and pairing nontrivially in `H⁻¹(Q_1)`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
