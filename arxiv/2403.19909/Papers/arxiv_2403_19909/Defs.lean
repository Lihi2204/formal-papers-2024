module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Wiegmann, "Multivalued
   Wess-Zumino-Novikov Functional and Chiral Anomaly in Hydrodynamics", arXiv:2403.19909 (v1),
   https://arxiv.org/abs/2403.19909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Chiral Anomaly Hydrodynamics (`arXiv:2403.19909v1`)

This module sets up the coordinate calculus, Lorentz metric of signature `(-, +, +, +)`,
Levi-Civita symbols, canonical and kinetic helicity currents, vorticity and dual tensors,
and perfect-fluid stress-energy tensor used throughout `arXiv:2403.19909v1`.

## Main declarations

- `minkowskiSign`, `minkowskiDot`, `lowerIndex`, `pair4`: Minkowski signature `(-, +, +, +)`
  metric operations on `Fin 4 → ℝ`.
- `leviCivita`, `leviCivita2`, `leviCivita4`, `leviCivita5`: total antisymmetric Levi-Civita
  symbols in dimensions `d`, `2`, `4`, and `5`, with `leviCivita4_schouten` (Eq. `\la{392}`).
- `curl4`, `vorticityTensor`, `dualTensor`, `dualContract`: 4D vorticity 2-form `Ω_{μν}` and
  its Hodge-type tensor dual `{}^*Ω^{μν}`.
- `helicityCurrent`, `noetherCurrent`, `kineticHelicity`, `gaugeInvariantCurrent`,
  `chiralCurrent2D`, `stressTensor`, `flowFieldWZN`, `entropyCurrent`, `div4`, `tensorDiv4`:
  hydrodynamic 4-currents, stress-energy tensor, deformed flow field, and divergences.

## Source correspondence

- `main.tex` (`arXiv:2403.19909v1`), Secs. 1–2, 4, 10, App. A.

## Formalization Notes

None in definitions themselves; sign and coefficient discrepancies in source identities
involving these definitions are formalized with counterexamples and repairs in the downstream
modules and logged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_19909

open PaperLib PaperLib.Dynamics Equiv Equiv.Perm

/-! ### Minkowski metric `(-, +, +, +)` on `Fin 4 → ℝ` -/

section Minkowski

/-- Diagonal signs `![-1, 1, 1, 1]` of the 4-dimensional Minkowski metric `(-, +, +, +)`. -/
def minkowskiSign (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 1

theorem minkowskiSign_def (μ : Fin 4) : minkowskiSign μ = if μ = 0 then -1 else 1 := by rfl

@[simp] theorem minkowskiSign_zero : minkowskiSign 0 = -1 := by rfl
@[simp] theorem minkowskiSign_one : minkowskiSign 1 = 1 := by rfl
@[simp] theorem minkowskiSign_two : minkowskiSign 2 = 1 := by rfl
@[simp] theorem minkowskiSign_three : minkowskiSign 3 = 1 := by rfl

@[simp] theorem minkowskiSign_mul_self (μ : Fin 4) :
    minkowskiSign μ * minkowskiSign μ = 1 := by
  fin_cases μ <;> simp

/-- Lower or raise a spacetime index under `η = diag(-1, 1, 1, 1)`. -/
def lowerIndex (v : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  minkowskiSign μ * v μ

theorem lowerIndex_def (v : Fin 4 → ℝ) :
    lowerIndex v = fun μ ↦ minkowskiSign μ * v μ := by rfl

@[simp] theorem lowerIndex_apply (v : Fin 4 → ℝ) (μ : Fin 4) :
    lowerIndex v μ = minkowskiSign μ * v μ := by rfl

@[simp] theorem lowerIndex_lowerIndex (v : Fin 4 → ℝ) :
    lowerIndex (lowerIndex v) = v := by
  ext μ
  simp only [lowerIndex_apply, ← mul_assoc, minkowskiSign_mul_self, one_mul]

/-- Minkowski inner product `η_{μν} a^μ b^ν = -a^0 b^0 + a^1 b^1 + a^2 b^2 + a^3 b^3`. -/
def minkowskiDot (a b : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, minkowskiSign μ * (a μ * b μ)

theorem minkowskiDot_def (a b : Fin 4 → ℝ) :
    minkowskiDot a b = ∑ μ : Fin 4, minkowskiSign μ * (a μ * b μ) := by rfl

@[simp] theorem minkowskiDot_apply (a b : Fin 4 → ℝ) :
    minkowskiDot a b = -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
  simp only [minkowskiDot, Fin.sum_univ_four, minkowskiSign_zero, minkowskiSign_one,
    minkowskiSign_two, minkowskiSign_three]
  ring

/-- Index contraction `∑ μ, u_μ v^μ` with covector `u` and contravariant vector `v`. -/
def pair4 (u v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, u μ * v μ

theorem pair4_def (u v : Fin 4 → ℝ) : pair4 u v = ∑ μ : Fin 4, u μ * v μ := by rfl

@[simp] theorem pair4_apply (u v : Fin 4 → ℝ) :
    pair4 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp only [pair4, Fin.sum_univ_four]

/-- Relation between `pair4 (lowerIndex a) b` and `minkowskiDot a b`. -/
theorem pair4_lowerIndex_left (a b : Fin 4 → ℝ) :
    pair4 (lowerIndex a) b = minkowskiDot a b := by
  simp only [pair4_apply, lowerIndex_apply, minkowskiSign_zero, minkowskiSign_one,
    minkowskiSign_two, minkowskiSign_three, minkowskiDot_apply]
  ring

/-- Symmetric variant `pair4 a (lowerIndex b) = minkowskiDot a b`. -/
theorem pair4_lowerIndex_right (a b : Fin 4 → ℝ) :
    pair4 a (lowerIndex b) = minkowskiDot a b := by
  simp only [pair4_apply, lowerIndex_apply, minkowskiSign_zero, minkowskiSign_one,
    minkowskiSign_two, minkowskiSign_three, minkowskiDot_apply]
  ring

end Minkowski

/-! ### Levi-Civita symbols and 4D Schouten identity -/

section LeviCivita

/-- General `d`-dimensional Levi-Civita symbol `ε^{i_0 ... i_{d-1}}` with `ε^{0,1,...,d-1} = 1`. -/
noncomputable def leviCivita {d : ℕ} (f : Fin d → Fin d) : ℝ :=
  if h : Function.Injective f then
    (Equiv.Perm.sign (Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)) : ℤ)
  else 0

theorem leviCivita_def {d : ℕ} (f : Fin d → Fin d) :
    leviCivita f = if h : Function.Injective f then
      ((Equiv.Perm.sign (Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)) : ℤ) : ℝ)
    else 0 := by
  rfl

/-- `leviCivita` vanishes whenever two arguments coincide. -/
theorem leviCivita_eq_zero_of_eq {d : ℕ} {f : Fin d → Fin d} {i j : Fin d}
    (hij : i ≠ j) (hf : f i = f j) : leviCivita f = 0 := by
  have hninj : ¬ Function.Injective f := fun hinj ↦ hij (hinj hf)
  rw [leviCivita, dite_eq_right_iff]
  exact fun h ↦ absurd h hninj

/-- `leviCivita` on the identity tuple equals `1`. -/
@[simp] theorem leviCivita_id {d : ℕ} : leviCivita (id : Fin d → Fin d) = 1 := by
  simp only [leviCivita, Function.injective_id, ↓reduceDIte]
  have hperm : (Equiv.ofBijective (id : Fin d → Fin d)
      (Finite.injective_iff_bijective.mp Function.injective_id) : Equiv.Perm (Fin d)) = 1 := by
    ext i; rfl
  rw [hperm, Equiv.Perm.sign_one]
  norm_num

/-- Precomposing by a permutation multiplies `leviCivita` by the permutation sign. -/
theorem leviCivita_comp_perm {d : ℕ} (π : Equiv.Perm (Fin d)) (f : Fin d → Fin d) :
    leviCivita (f ∘ π) = (π.sign : ℤ) * leviCivita f := by
  by_cases hf : Function.Injective f
  · have hfc : Function.Injective (f ∘ π) := hf.comp π.injective
    simp only [leviCivita, hfc, hf, ↓reduceDIte]
    have hperm : (Equiv.ofBijective (f ∘ π)
        (Finite.injective_iff_bijective.mp hfc) : Equiv.Perm (Fin d)) =
        (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf) : Equiv.Perm (Fin d)) * π := by
      ext i; rfl
    rw [hperm, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_comm]
  · have hfc : ¬ Function.Injective (f ∘ π) := fun h ↦ hf <| by
      intro x y hxy
      have h1 : (f ∘ π) (π.symm x) = (f ∘ π) (π.symm y) := by simp [hxy]
      exact π.symm.injective (h h1)
    simp only [leviCivita, hfc, hf, ↓reduceDIte, mul_zero]

/-- Swapping two distinct input positions negates `leviCivita`. -/
theorem leviCivita_comp_swap {d : ℕ} {i j : Fin d} (hij : i ≠ j) (f : Fin d → Fin d) :
    leviCivita (f ∘ Equiv.swap i j) = -leviCivita f := by
  rw [leviCivita_comp_perm, Equiv.Perm.sign_swap hij]
  norm_num

/-- Two-dimensional Levi-Civita symbol `ε^{μν}` (`ε^{01} = 1`). -/
noncomputable def leviCivita2 (μ ν : Fin 2) : ℝ :=
  leviCivita ![μ, ν]

theorem leviCivita2_def (μ ν : Fin 2) : leviCivita2 μ ν = leviCivita ![μ, ν] := by rfl

@[simp] theorem leviCivita2_zero_zero : leviCivita2 0 0 = 0 :=
  leviCivita_eq_zero_of_eq (i := 0) (j := 1) (by decide) rfl

@[simp] theorem leviCivita2_one_one : leviCivita2 1 1 = 0 :=
  leviCivita_eq_zero_of_eq (i := 0) (j := 1) (by decide) rfl

@[simp] theorem leviCivita2_zero_one : leviCivita2 0 1 = 1 := by
  have h : (![0, 1] : Fin 2 → Fin 2) = id := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita2, h, leviCivita_id]

@[simp] theorem leviCivita2_one_zero : leviCivita2 1 0 = -1 := by
  have h : (![1, 0] : Fin 2 → Fin 2) = (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita2, h, leviCivita_comp_swap (by decide), ← leviCivita2_def, leviCivita2_zero_one]

/-- Four-dimensional Levi-Civita symbol `ε^{μνλσ}` with `ε^{0123} = 1`. -/
noncomputable def leviCivita4 (μ ν lam σ : Fin 4) : ℝ :=
  leviCivita ![μ, ν, lam, σ]

theorem leviCivita4_def (μ ν lam σ : Fin 4) :
    leviCivita4 μ ν lam σ = leviCivita ![μ, ν, lam, σ] := by rfl

/-- Normalization `ε^{0123} = 1`. -/
@[simp] theorem leviCivita4_0123 : leviCivita4 0 1 2 3 = 1 := by
  have h : (![0, 1, 2, 3] : Fin 4 → Fin 4) = id := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita4, h, leviCivita_id]

/-- Antisymmetry of `leviCivita4` in the first two slots. -/
theorem leviCivita4_swap01 (μ ν lam σ : Fin 4) :
    leviCivita4 ν μ lam σ = -leviCivita4 μ ν lam σ := by
  have h : (![ν, μ, lam, σ] : Fin 4 → Fin 4) = ![μ, ν, lam, σ] ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita4, h, leviCivita_comp_swap (by decide), ← leviCivita4_def]

/-- Antisymmetry of `leviCivita4` in slots `1` and `2`. -/
theorem leviCivita4_swap12 (μ ν lam σ : Fin 4) :
    leviCivita4 μ lam ν σ = -leviCivita4 μ ν lam σ := by
  have h : (![μ, lam, ν, σ] : Fin 4 → Fin 4) = ![μ, ν, lam, σ] ∘ Equiv.swap 1 2 := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita4, h, leviCivita_comp_swap (by decide), ← leviCivita4_def]

/-- Antisymmetry of `leviCivita4` in slots `2` and `3`. -/
theorem leviCivita4_swap23 (μ ν lam σ : Fin 4) :
    leviCivita4 μ ν σ lam = -leviCivita4 μ ν lam σ := by
  have h : (![μ, ν, σ, lam] : Fin 4 → Fin 4) = ![μ, ν, lam, σ] ∘ Equiv.swap 2 3 := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita4, h, leviCivita_comp_swap (by decide), ← leviCivita4_def]

/-- Antisymmetry of `leviCivita4` in slots `0` and `2`. -/
theorem leviCivita4_swap02 (μ ν lam σ : Fin 4) :
    leviCivita4 lam ν μ σ = -leviCivita4 μ ν lam σ := by
  have h : (![lam, ν, μ, σ] : Fin 4 → Fin 4) = ![μ, ν, lam, σ] ∘ Equiv.swap 0 2 := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita4, h, leviCivita_comp_swap (by decide), ← leviCivita4_def]

/-- Antisymmetry of `leviCivita4` in slots `0` and `3`. -/
theorem leviCivita4_swap03 (μ ν lam σ : Fin 4) :
    leviCivita4 σ ν lam μ = -leviCivita4 μ ν lam σ := by
  have h : (![σ, ν, lam, μ] : Fin 4 → Fin 4) = ![μ, ν, lam, σ] ∘ Equiv.swap 0 3 := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita4, h, leviCivita_comp_swap (by decide), ← leviCivita4_def]

/-- Antisymmetry of `leviCivita4` in slots `1` and `3`. -/
theorem leviCivita4_swap13 (μ ν lam σ : Fin 4) :
    leviCivita4 μ σ lam ν = -leviCivita4 μ ν lam σ := by
  have h : (![μ, σ, lam, ν] : Fin 4 → Fin 4) = ![μ, ν, lam, σ] ∘ Equiv.swap 1 3 := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita4, h, leviCivita_comp_swap (by decide), ← leviCivita4_def]

/-- Cyclic shift of four indices negates `leviCivita4`. -/
theorem leviCivita4_cycle4 (μ ν lam σ : Fin 4) :
    leviCivita4 ν lam σ μ = -leviCivita4 μ ν lam σ := by
  rw [leviCivita4_swap23 ν lam μ σ, leviCivita4_swap12 ν μ lam σ, leviCivita4_swap01 μ ν lam σ]
  ring

/-- Simultaneous pair swap `(μ,ν) ↔ (lam,σ)` preserves `leviCivita4`. -/
theorem leviCivita4_swap_pairs (μ ν lam σ : Fin 4) :
    leviCivita4 lam σ μ ν = leviCivita4 μ ν lam σ := by
  rw [leviCivita4_cycle4, leviCivita4_cycle4]
  ring

@[simp] theorem leviCivita4_eq_zero_01 {μ lam σ : Fin 4} : leviCivita4 μ μ lam σ = 0 :=
  leviCivita_eq_zero_of_eq (i := 0) (j := 1) (by decide) rfl

@[simp] theorem leviCivita4_eq_zero_02 {μ ν σ : Fin 4} : leviCivita4 μ ν μ σ = 0 :=
  leviCivita_eq_zero_of_eq (i := 0) (j := 2) (by decide) rfl

@[simp] theorem leviCivita4_eq_zero_03 {μ ν lam : Fin 4} : leviCivita4 μ ν lam μ = 0 :=
  leviCivita_eq_zero_of_eq (i := 0) (j := 3) (by decide) rfl

@[simp] theorem leviCivita4_eq_zero_12 {μ ν σ : Fin 4} : leviCivita4 μ ν ν σ = 0 :=
  leviCivita_eq_zero_of_eq (i := 1) (j := 2) (by decide) rfl

@[simp] theorem leviCivita4_eq_zero_13 {μ ν lam : Fin 4} : leviCivita4 μ ν lam ν = 0 :=
  leviCivita_eq_zero_of_eq (i := 1) (j := 3) (by decide) rfl

@[simp] theorem leviCivita4_eq_zero_23 {μ ν lam : Fin 4} : leviCivita4 μ ν lam lam = 0 :=
  leviCivita_eq_zero_of_eq (i := 2) (j := 3) (by decide) rfl

/-- Auxiliary cyclic 5-term Schouten expression for five `Fin 4` indices and `X : Fin 4 → ℝ`. -/
private noncomputable def schoutenSum (X : Fin 4 → ℝ) (a b c d e : Fin 4) : ℝ :=
  leviCivita4 a b c d * X e + leviCivita4 b c d e * X a + leviCivita4 c d e a * X b +
    leviCivita4 d e a b * X c + leviCivita4 e a b c * X d

private theorem schoutenSum_cycle (X : Fin 4 → ℝ) (a b c d e : Fin 4) :
    schoutenSum X a b c d e = schoutenSum X b c d e a := by
  simp only [schoutenSum]
  ring

private theorem schoutenSum_eq_zero_of_eq01 (X : Fin 4 → ℝ) {a c d e : Fin 4} :
    schoutenSum X a a c d e = 0 := by
  simp only [schoutenSum, leviCivita4_eq_zero_01, leviCivita4_eq_zero_12,
    leviCivita4_eq_zero_23, zero_mul, zero_add, add_zero]
  rw [leviCivita4_cycle4 a c d e]
  ring

private theorem schoutenSum_eq_zero_of_eq02 (X : Fin 4 → ℝ) {a b d e : Fin 4} :
    schoutenSum X a b a d e = 0 := by
  simp only [schoutenSum, leviCivita4_eq_zero_02, leviCivita4_eq_zero_03,
    leviCivita4_eq_zero_13, zero_mul, zero_add, add_zero]
  have h : leviCivita4 d e a b = -leviCivita4 b a d e := by
    rw [leviCivita4_swap_pairs a b d e, leviCivita4_swap01 a b d e]
    ring
  rw [h]
  ring

private noncomputable def tuple5 (a b c d e : Fin 4) : Fin 5 → Fin 4
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

/-- **Four-dimensional Schouten identity** (Eq. `\la{392}` in `main.tex:696-700`): any 5-term
cyclic sum of `ε^{μνλσ} X_ρ` over five `Fin 4` indices vanishes identically. -/
theorem leviCivita4_schouten (X : Fin 4 → ℝ) (μ ν lam σ ρ : Fin 4) :
    leviCivita4 μ ν lam σ * X ρ + leviCivita4 ν lam σ ρ * X μ + leviCivita4 lam σ ρ μ * X ν +
      leviCivita4 σ ρ μ ν * X lam + leviCivita4 ρ μ ν lam * X σ = 0 := by
  change schoutenSum X μ ν lam σ ρ = 0
  by_cases h01 : μ = ν
  · rw [h01]; exact schoutenSum_eq_zero_of_eq01 X
  by_cases h02 : μ = lam
  · rw [h02]; exact schoutenSum_eq_zero_of_eq02 X
  by_cases h03 : μ = σ
  · rw [schoutenSum_cycle, schoutenSum_cycle, schoutenSum_cycle, ← h03]
    exact schoutenSum_eq_zero_of_eq02 X
  by_cases h04 : μ = ρ
  · rw [schoutenSum_cycle, schoutenSum_cycle, schoutenSum_cycle, schoutenSum_cycle, ← h04]
    exact schoutenSum_eq_zero_of_eq01 X
  by_cases h12 : ν = lam
  · rw [schoutenSum_cycle, h12]; exact schoutenSum_eq_zero_of_eq01 X
  by_cases h13 : ν = σ
  · rw [schoutenSum_cycle, h13]; exact schoutenSum_eq_zero_of_eq02 X
  by_cases h14 : ν = ρ
  · rw [schoutenSum_cycle, schoutenSum_cycle, schoutenSum_cycle, schoutenSum_cycle, ← h14]
    exact schoutenSum_eq_zero_of_eq02 X
  by_cases h23 : lam = σ
  · rw [schoutenSum_cycle, schoutenSum_cycle, h23]; exact schoutenSum_eq_zero_of_eq01 X
  by_cases h24 : lam = ρ
  · rw [schoutenSum_cycle, schoutenSum_cycle, h24]; exact schoutenSum_eq_zero_of_eq02 X
  by_cases h34 : σ = ρ
  · rw [schoutenSum_cycle, schoutenSum_cycle, schoutenSum_cycle, h34]
    exact schoutenSum_eq_zero_of_eq01 X
  exfalso
  have hinj : Function.Injective (tuple5 μ ν lam σ ρ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h04 | exact absurd hij.symm h04
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h14 | exact absurd hij.symm h14
      | exact absurd hij h23 | exact absurd hij.symm h23
      | exact absurd hij h24 | exact absurd hij.symm h24
      | exact absurd hij h34 | exact absurd hij.symm h34
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Five-dimensional Levi-Civita symbol `ε^{μνλσρ}` with `ε^{01234} = 1`. -/
noncomputable def leviCivita5 (μ ν lam σ ρ : Fin 5) : ℝ :=
  leviCivita ![μ, ν, lam, σ, ρ]

theorem leviCivita5_def (μ ν lam σ ρ : Fin 5) :
    leviCivita5 μ ν lam σ ρ = leviCivita ![μ, ν, lam, σ, ρ] := by rfl

@[simp] theorem leviCivita5_01234 : leviCivita5 0 1 2 3 4 = 1 := by
  have h : (![0, 1, 2, 3, 4] : Fin 5 → Fin 5) = id := by
    ext i; fin_cases i <;> rfl
  rw [leviCivita5, h, leviCivita_id]

end LeviCivita

/-! ### Vorticity, Hodge dual tensors, currents, and stress-energy tensor -/

section HydroFields

/-- Exterior curl `∂_μ π_ν - ∂_ν π_μ` of a 4-covector field `π : (Fin 4 → ℝ) → Fin 4 → ℝ`. -/
noncomputable def curl4 (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  partialDeriv μ (fun y ↦ π y ν) x - partialDeriv ν (fun y ↦ π y μ) x

theorem curl4_def (π : (Fin 4 → ℝ) → Fin 4 → ℝ) :
    curl4 π = fun x μ ν ↦ partialDeriv μ (fun y ↦ π y ν) x - partialDeriv ν (fun y ↦ π y μ) x := by
  rfl

@[simp] theorem curl4_apply (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    curl4 π x μ ν = partialDeriv μ (fun y ↦ π y ν) x - partialDeriv ν (fun y ↦ π y μ) x := by
  rfl

theorem curl4_antisymm (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    curl4 π x ν μ = -curl4 π x μ ν := by
  simp only [curl4_apply]
  ring

theorem curl4_diag (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    curl4 π x μ μ = 0 := by
  simp only [curl4_apply, sub_self]

/-- Charged fluid 4-vorticity tensor `Ω_{μν} = ∂_μ p_ν - ∂_ν p_μ + F_{μν}` (`main.tex:341-343`). -/
noncomputable def vorticityTensor (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  curl4 p x μ ν + F x μ ν

theorem vorticityTensor_def (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) :
    vorticityTensor p F = fun x μ ν ↦ curl4 p x μ ν + F x μ ν := by rfl

@[simp] theorem vorticityTensor_apply (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    vorticityTensor p F x μ ν = curl4 p x μ ν + F x μ ν := by rfl

/-- Tensor dual `{}^*T^{μν} = \frac{1}{2} ε^{μνλσ} T_{λσ}` (`main.tex:344, 371`). -/
noncomputable def dualTensor (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ * T lam σ

theorem dualTensor_def (T : Fin 4 → Fin 4 → ℝ) :
    dualTensor T = fun μ ν ↦
      (1 / 2 : ℝ) * ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ * T lam σ := by rfl

@[simp] theorem dualTensor_apply (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    dualTensor T μ ν =
      (1 / 2 : ℝ) * ∑ lam : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν lam σ * T lam σ := by rfl

/-- Antisymmetry of `dualTensor T`. -/
theorem dualTensor_antisymm (T : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    dualTensor T ν μ = -dualTensor T μ ν := by
  rw [dualTensor_apply, dualTensor_apply, ← mul_neg]
  congr 1
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [leviCivita4_swap01 μ ν lam σ]
  ring

/-- Diagonal vanishing of `dualTensor T`. -/
theorem dualTensor_diag (T : Fin 4 → Fin 4 → ℝ) (μ : Fin 4) :
    dualTensor T μ μ = 0 := by
  simp only [dualTensor_apply, leviCivita4_eq_zero_01, zero_mul, Finset.sum_const_zero, mul_zero]

/-- Full contraction `A_{μν} {}^*B^{μν} = ∑_{μ,ν} A_{μν} (dualTensor B μ ν)`. -/
noncomputable def dualContract (A B : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν * dualTensor B μ ν

theorem dualContract_def (A B : Fin 4 → Fin 4 → ℝ) :
    dualContract A B = ∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν * dualTensor B μ ν := by rfl

@[simp] theorem dualContract_apply (A B : Fin 4 → Fin 4 → ℝ) :
    dualContract A B = ∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν * dualTensor B μ ν := by rfl

/-- Four-dimensional canonical fluid helicity 4-current `h^μ = ε^{μνλσ} π_ν ∂_λ π_σ`
(`main.tex:256, 327`, Eq. `\la{1741}`, `\la{174}`). -/
noncomputable def helicityCurrent (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    ℝ :=
  ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
    leviCivita4 μ ν lam σ * (π x ν * partialDeriv lam (fun y ↦ π y σ) x)

theorem helicityCurrent_def (π : (Fin 4 → ℝ) → Fin 4 → ℝ) :
    helicityCurrent π = fun x μ ↦ ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν lam σ * (π x ν * partialDeriv lam (fun y ↦ π y σ) x) := by rfl

@[simp] theorem helicityCurrent_apply (π : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (μ : Fin 4) :
    helicityCurrent π x μ = ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν lam σ * (π x ν * partialDeriv lam (fun y ↦ π y σ) x) := by rfl

/-- Noether current `I^μ = n^μ + (k / 2) h^μ` (`main.tex:240`, Eq. `\label{183}`). -/
noncomputable def noetherCurrent (n π : (Fin 4 → ℝ) → Fin 4 → ℝ) (k : ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  n x μ + (k / 2) * helicityCurrent π x μ

theorem noetherCurrent_def (n π : (Fin 4 → ℝ) → Fin 4 → ℝ) (k : ℝ) :
    noetherCurrent n π k = fun x μ ↦ n x μ + (k / 2) * helicityCurrent π x μ := by rfl

@[simp] theorem noetherCurrent_apply (n π : (Fin 4 → ℝ) → Fin 4 → ℝ) (k : ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    noetherCurrent n π k x μ = n x μ + (k / 2) * helicityCurrent π x μ := by rfl

/-- Kinetic helicity 4-current `Σ^μ = ε^{μνλσ} p_ν (∂_λ p_σ + F_{λσ})`
(`main.tex:356`, Eq. `\label{Sigma}`). -/
noncomputable def kineticHelicity (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
    leviCivita4 μ ν lam σ * (p x ν * (partialDeriv lam (fun y ↦ p y σ) x + F x lam σ))

theorem kineticHelicity_def (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) :
    kineticHelicity p F = fun x μ ↦ ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν lam σ * (p x ν * (partialDeriv lam (fun y ↦ p y σ) x + F x lam σ)) := by rfl

@[simp] theorem kineticHelicity_apply (p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    kineticHelicity p F x μ = ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν lam σ * (p x ν * (partialDeriv lam (fun y ↦ p y σ) x + F x lam σ)) := by rfl

/-- Gauge-invariant fluid current `j^μ = n^μ + (k / 2) Σ^μ` (`main.tex:353`, Eq. `\la{j}`). -/
noncomputable def gaugeInvariantCurrent (n p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (k : ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  n x μ + (k / 2) * kineticHelicity p F x μ

theorem gaugeInvariantCurrent_def (n p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (k : ℝ) :
    gaugeInvariantCurrent n p F k =
      fun x μ ↦ n x μ + (k / 2) * kineticHelicity p F x μ := by rfl

@[simp] theorem gaugeInvariantCurrent_apply (n p : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (F : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (k : ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    gaugeInvariantCurrent n p F k x μ = n x μ + (k / 2) * kineticHelicity p F x μ := by rfl

/-- `(1+1)`-dimensional chiral boson Noether current `I^μ = n^μ + k ε^{μν} p_ν`
(`main.tex:305-306`). -/
noncomputable def chiralCurrent2D (n p : (Fin 2 → ℝ) → Fin 2 → ℝ) (k : ℝ)
    (x : Fin 2 → ℝ) (μ : Fin 2) : ℝ :=
  n x μ + k * ∑ ν : Fin 2, leviCivita2 μ ν * p x ν

theorem chiralCurrent2D_def (n p : (Fin 2 → ℝ) → Fin 2 → ℝ) (k : ℝ) :
    chiralCurrent2D n p k = fun x μ ↦ n x μ + k * ∑ ν : Fin 2, leviCivita2 μ ν * p x ν := by rfl

@[simp] theorem chiralCurrent2D_apply (n p : (Fin 2 → ℝ) → Fin 2 → ℝ) (k : ℝ)
    (x : Fin 2 → ℝ) (μ : Fin 2) :
    chiralCurrent2D n p k x μ = n x μ + k * ∑ ν : Fin 2, leviCivita2 μ ν * p x ν := by rfl

/-- Canonical stress-energy-momentum tensor `T^μ_ν = n^μ p_ν + δ^μ_ν P`
(`main.tex:284, 708`, Eq. `\label{T1}`, `\la{47}`). -/
def stressTensor (n p : (Fin 4 → ℝ) → Fin 4 → ℝ) (P : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  n x μ * p x ν + (if μ = ν then P x else 0)

theorem stressTensor_def (n p : (Fin 4 → ℝ) → Fin 4 → ℝ) (P : (Fin 4 → ℝ) → ℝ) :
    stressTensor n p P = fun x μ ν ↦ n x μ * p x ν + (if μ = ν then P x else 0) := by rfl

@[simp] theorem stressTensor_apply (n p : (Fin 4 → ℝ) → Fin 4 → ℝ) (P : (Fin 4 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    stressTensor n p P x μ ν = n x μ * p x ν + (if μ = ν then P x else 0) := by rfl

/-- Deformed flow field `𝒥^μ = n^μ + k {}^*Ω^{μν} ∂_ν Θ` (`main.tex:692`). -/
noncomputable def flowFieldWZN (n : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (Ω : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (Θ : (Fin 4 → ℝ) → ℝ) (k : ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  n x μ + k * ∑ ν : Fin 4, dualTensor (Ω x) μ ν * partialDeriv ν Θ x

theorem flowFieldWZN_def (n : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (Ω : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (Θ : (Fin 4 → ℝ) → ℝ) (k : ℝ) :
    flowFieldWZN n Ω Θ k =
      fun x μ ↦ n x μ + k * ∑ ν : Fin 4, dualTensor (Ω x) μ ν * partialDeriv ν Θ x := by rfl

@[simp] theorem flowFieldWZN_apply (n : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (Ω : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (Θ : (Fin 4 → ℝ) → ℝ) (k : ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    flowFieldWZN n Ω Θ k x μ =
      n x μ + k * ∑ ν : Fin 4, dualTensor (Ω x) μ ν * partialDeriv ν Θ x := by rfl

/-- Entropy current `s^μ = S n^μ = \bar n u^μ` (`main.tex:752`). -/
def entropyCurrent (S : (Fin 4 → ℝ) → ℝ) (n : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  S x * n x μ

theorem entropyCurrent_def (S : (Fin 4 → ℝ) → ℝ) (n : (Fin 4 → ℝ) → Fin 4 → ℝ) :
    entropyCurrent S n = fun x μ ↦ S x * n x μ := by rfl

@[simp] theorem entropyCurrent_apply (S : (Fin 4 → ℝ) → ℝ) (n : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (μ : Fin 4) :
    entropyCurrent S n x μ = S x * n x μ := by rfl

/-- 4-divergence `∂_μ J^μ` reusing `Dynamics.divergence` on `Fin 4 → ℝ`. -/
noncomputable def div4 (J : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  divergence J x

theorem div4_def (J : (Fin 4 → ℝ) → Fin 4 → ℝ) : div4 J = divergence J := by rfl

@[simp] theorem div4_apply (J : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    div4 J x = ∑ μ : Fin 4, partialDeriv μ (fun y ↦ J y μ) x := by
  rw [div4, divergence_def]

/-- Coordinate spacetime divergence `∂_μ T^μ_ν` of a `(1,1)`-tensor field. -/
noncomputable def tensorDiv4 (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, partialDeriv μ (fun y ↦ T y μ ν) x

theorem tensorDiv4_def (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) :
    tensorDiv4 T = fun x ν ↦ ∑ μ : Fin 4, partialDeriv μ (fun y ↦ T y μ ν) x := by rfl

@[simp] theorem tensorDiv4_apply (T : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (ν : Fin 4) :
    tensorDiv4 T x ν = ∑ μ : Fin 4, partialDeriv μ (fun y ↦ T y μ ν) x := by rfl

end HydroFields

end Papers.arxiv_2403_19909
