module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import «Papers».lipics_mfcs_2024_10.DlogtimeTM
public import «Papers».lipics_mfcs_2024_10.ThresholdConverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded Arithmetic `FO(≤, +, ×, BIT)`, Dlogtime-Uniform `FAC⁰`/`FTC⁰`, and `bcount` Separation

This module formalizes:
1. Bounded first-order arithmetic terms and formulas `ArithTerm` / `ArithFormula` over
   `(≤, +, ×, BIT)` and proves unconditionally that every `ArithFormula` evaluated on
   polynomially bounded inputs or length-bounded inputs belongs to Clote's algebra `A₀`
   (`arithFormula_inA0_alpha`, `arithFormula_inA0_polyBounded`), establishing the `FO`-uniformity
   bridge for Remark 27.
2. Constant-depth polynomial-size layered Boolean circuit families `LayeredCircuitFam`
   (Sections 2.2, 3.4.1, 3.4.2), both non-uniform (`InNonUniformFAC0`, `InNonUniformFTC0`),
   Dlogtime-uniform (`IsDlogtimeUniform`, `InFAC0`, `InFTC0` per Definition 6), and
   `FO(≤, +, ×, BIT)`-uniform (`IsFOUniform`, `InFOUniformFAC0`, `InFOUniformFTC0`), together with
   an explicit slice compiler to `Cslib.Circuits.Circuit` (`LayeredCircuit.toCslibACCircuit`).
3. Using `Cslib.Circuits.Boolean.parity_notMem_AC0`, proves unconditionally that `bcount` is not
   in non-uniform `FAC⁰` (`bcount_not_inNonUniformFAC0`) and hence not in `FAC⁰`
   (`bcount_not_inFAC0`).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

/-! ### Bounded `FO(≤, +, ×, BIT)` Arithmetic Terms and Formulas -/

/-- Bounded arithmetic terms over `(0, 1, +, ×, n)` with `arity` free variables. -/
inductive ArithTerm (arity : ℕ) : Type
  | var (i : Fin arity)
  | const (c : ℕ)
  | nParam
  | add (a b : ArithTerm arity)
  | mul (a b : ArithTerm arity)
  deriving DecidableEq

namespace ArithTerm

/-- Evaluate an arithmetic term on parameter `nVal` and variable assignment `env`. -/
@[expose] def eval {arity : ℕ} (nVal : ℕ) (env : Fin arity → ℕ) : ArithTerm arity → ℕ
  | .var i => env i
  | .const c => c
  | .nParam => nVal
  | .add a b => a.eval nVal env + b.eval nVal env
  | .mul a b => a.eval nVal env * b.eval nVal env

/-- Lift an arithmetic term into an extended variable context via an index map. -/
@[expose] def relabel {a₁ a₂ : ℕ} (ρ : Fin a₁ → Fin a₂) : ArithTerm a₁ → ArithTerm a₂
  | .var i => .var (ρ i)
  | .const c => .const c
  | .nParam => .nParam
  | .add a b => .add (a.relabel ρ) (b.relabel ρ)
  | .mul a b => .mul (a.relabel ρ) (b.relabel ρ)

@[simp] theorem eval_relabel {a₁ a₂ : ℕ} (ρ : Fin a₁ → Fin a₂) (nVal : ℕ)
    (env : Fin a₂ → ℕ) (t : ArithTerm a₁) :
    (t.relabel ρ).eval nVal env = t.eval nVal (env ∘ ρ) := by
  induction t with
  | var i => rfl
  | const c => rfl
  | nParam => rfl
  | add a b iha ihb => simp [relabel, eval, iha, ihb]
  | mul a b iha ihb => simp [relabel, eval, iha, ihb]

/-- Substitute an arithmetic term for `nParam`. -/
@[expose] def substNParam {arity : ℕ} (nTerm : ArithTerm arity) :
    ArithTerm arity → ArithTerm arity
  | .var i => .var i
  | .const c => .const c
  | .nParam => nTerm
  | .add a b => .add (substNParam nTerm a) (substNParam nTerm b)
  | .mul a b => .mul (substNParam nTerm a) (substNParam nTerm b)

@[simp] theorem eval_substNParam {arity : ℕ} (nTerm : ArithTerm arity) (nVal : ℕ)
    (env : Fin arity → ℕ) (t : ArithTerm arity) :
    (substNParam nTerm t).eval nVal env = t.eval (nTerm.eval nVal env) env := by
  induction t with
  | var i => rfl
  | const c => rfl
  | nParam => rfl
  | add a b iha ihb => simp [substNParam, eval, iha, ihb]
  | mul a b iha ihb => simp [substNParam, eval, iha, ihb]

end ArithTerm

/-- Bounded `FO(≤, +, ×, BIT)` formulas with bounded existential quantification `< bound`. -/
inductive ArithFormula : ℕ → Type
  | falsum {arity : ℕ} : ArithFormula arity
  | eq {arity : ℕ} (a b : ArithTerm arity) : ArithFormula arity
  | le {arity : ℕ} (a b : ArithTerm arity) : ArithFormula arity
  | bit {arity : ℕ} (a b : ArithTerm arity) : ArithFormula arity
  | not {arity : ℕ} (φ : ArithFormula arity) : ArithFormula arity
  | or {arity : ℕ} (φ ψ : ArithFormula arity) : ArithFormula arity
  | ex {arity : ℕ} (bound : ArithTerm arity) (φ : ArithFormula (arity + 1)) :
      ArithFormula arity

namespace ArithFormula

/-- Boolean evaluation of an `ArithFormula` on parameter `nVal` and assignment `env`. -/
@[expose] def eval : ∀ {arity : ℕ}, ℕ → (Fin arity → ℕ) → ArithFormula arity → Bool
  | _, _, _, .falsum => false
  | _, nVal, env, .eq a b => decide (a.eval nVal env = b.eval nVal env)
  | _, nVal, env, .le a b => decide (a.eval nVal env ≤ b.eval nVal env)
  | _, nVal, env, .bit a b => (a.eval nVal env).testBit (b.eval nVal env)
  | _, nVal, env, .not φ => !φ.eval nVal env
  | _, nVal, env, .or φ ψ => φ.eval nVal env || ψ.eval nVal env
  | _, nVal, env, .ex bound φ =>
      decide (∃ x < bound.eval nVal env, φ.eval nVal (Fin.cons x env) = true)

/-- Derived conjunction. -/
@[expose] def and {arity : ℕ} (φ ψ : ArithFormula arity) : ArithFormula arity :=
  .not (.or (.not φ) (.not ψ))

/-- Derived truth constant. -/
@[expose] def verum {arity : ℕ} : ArithFormula arity := .not .falsum

/-- Derived universal bounded quantifier `∀ x < bound, φ(x)`. -/
@[expose] def all {arity : ℕ} (bound : ArithTerm arity) (φ : ArithFormula (arity + 1)) :
    ArithFormula arity :=
  .not (.ex bound (.not φ))

/-- Derived strict inequality `a < b`. -/
@[expose] def lt {arity : ℕ} (a b : ArithTerm arity) : ArithFormula arity :=
  .and (.le a b) (.not (.eq a b))

@[simp] theorem eval_and {arity : ℕ} (nVal : ℕ) (env : Fin arity → ℕ)
    (φ ψ : ArithFormula arity) :
    (and φ ψ).eval nVal env = (φ.eval nVal env && ψ.eval nVal env) := by
  simp [and, eval]

@[simp] theorem eval_verum {arity : ℕ} (nVal : ℕ) (env : Fin arity → ℕ) :
    (verum : ArithFormula arity).eval nVal env = true := rfl

@[simp] theorem eval_all {arity : ℕ} (nVal : ℕ) (env : Fin arity → ℕ)
    (bound : ArithTerm arity) (φ : ArithFormula (arity + 1)) :
    (all bound φ).eval nVal env =
      decide (∀ x < bound.eval nVal env, φ.eval nVal (Fin.cons x env) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [all, eval, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff]
  push Not
  constructor
  · intro h x hx
    cases hφ : φ.eval nVal (Fin.cons x env)
    · exact absurd hφ (h x hx)
    · rfl
  · intro h x hx
    rw [h x hx]; decide

@[simp] theorem eval_lt {arity : ℕ} (nVal : ℕ) (env : Fin arity → ℕ)
    (a b : ArithTerm arity) :
    (lt a b).eval nVal env = decide (a.eval nVal env < b.eval nVal env) := by
  simp only [lt, eval_and, eval, Bool.and_eq_decide]
  by_cases h1 : a.eval nVal env ≤ b.eval nVal env <;>
    by_cases h2 : a.eval nVal env = b.eval nVal env <;> simp [h1, h2] <;> omega

/-- Relabel free variables of an `ArithFormula`. -/
@[expose] def relabel : ∀ {a₁ a₂ : ℕ}, (Fin a₁ → Fin a₂) → ArithFormula a₁ → ArithFormula a₂
  | _, _, _, .falsum => .falsum
  | _, _, ρ, .eq a b => .eq (a.relabel ρ) (b.relabel ρ)
  | _, _, ρ, .le a b => .le (a.relabel ρ) (b.relabel ρ)
  | _, _, ρ, .bit a b => .bit (a.relabel ρ) (b.relabel ρ)
  | _, _, ρ, .not φ => .not (φ.relabel ρ)
  | _, _, ρ, .or φ ψ => .or (φ.relabel ρ) (ψ.relabel ρ)
  | _, _, ρ, .ex bound φ =>
      .ex (bound.relabel ρ) (φ.relabel (Fin.cases 0 (fun i ↦ (ρ i).succ)))

theorem eval_relabel : ∀ {a₁ a₂ : ℕ} (ρ : Fin a₁ → Fin a₂) (nVal : ℕ)
    (env : Fin a₂ → ℕ) (φ : ArithFormula a₁),
    (φ.relabel ρ).eval nVal env = φ.eval nVal (env ∘ ρ)
  | _, _, _, _, _, .falsum => rfl
  | _, _, ρ, nVal, env, .eq a b => by simp [relabel, eval]
  | _, _, ρ, nVal, env, .le a b => by simp [relabel, eval]
  | _, _, ρ, nVal, env, .bit a b => by simp [relabel, eval]
  | _, _, ρ, nVal, env, .not φ => by simp [relabel, eval, eval_relabel]
  | _, _, ρ, nVal, env, .or φ ψ => by simp [relabel, eval, eval_relabel]
  | _, _, ρ, nVal, env, .ex bound φ => by
      simp only [relabel, eval, ArithTerm.eval_relabel]
      congr 1
      refine propext (exists_congr fun x ↦ and_congr_right fun _ ↦ ?_)
      rw [eval_relabel]
      have hfun : (Fin.cons x env ∘ Fin.cases 0 (fun i ↦ (ρ i).succ)) = Fin.cons x (env ∘ ρ) := by
        funext i
        induction i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [hfun]

/-- Substitute a term for `nParam` throughout an `ArithFormula`. -/
@[expose] def substNParam : ∀ {arity : ℕ}, ArithTerm arity → ArithFormula arity →
    ArithFormula arity
  | _, _, .falsum => .falsum
  | _, nTerm, .eq a b => .eq (ArithTerm.substNParam nTerm a) (ArithTerm.substNParam nTerm b)
  | _, nTerm, .le a b => .le (ArithTerm.substNParam nTerm a) (ArithTerm.substNParam nTerm b)
  | _, nTerm, .bit a b => .bit (ArithTerm.substNParam nTerm a) (ArithTerm.substNParam nTerm b)
  | _, nTerm, .not φ => .not (substNParam nTerm φ)
  | _, nTerm, .or φ ψ => .or (substNParam nTerm φ) (substNParam nTerm ψ)
  | _, nTerm, .ex bound φ =>
      .ex (ArithTerm.substNParam nTerm bound) (substNParam (nTerm.relabel Fin.succ) φ)

theorem eval_substNParam : ∀ {arity : ℕ} (nTerm : ArithTerm arity) (nVal : ℕ)
    (env : Fin arity → ℕ) (φ : ArithFormula arity),
    (substNParam nTerm φ).eval nVal env = φ.eval (nTerm.eval nVal env) env
  | _, _, _, _, .falsum => rfl
  | _, nTerm, nVal, env, .eq a b => by simp [substNParam, eval]
  | _, nTerm, nVal, env, .le a b => by simp [substNParam, eval]
  | _, nTerm, nVal, env, .bit a b => by simp [substNParam, eval]
  | _, nTerm, nVal, env, .not φ => by simp [substNParam, eval, eval_substNParam]
  | _, nTerm, nVal, env, .or φ ψ => by simp [substNParam, eval, eval_substNParam]
  | _, nTerm, nVal, env, .ex bound φ => by
      simp only [substNParam, eval, ArithTerm.eval_substNParam]
      congr 1
      refine propext (exists_congr fun x ↦ and_congr_right fun _ ↦ ?_)
      rw [eval_substNParam]
      simp only [ArithTerm.eval_relabel]
      rfl

end ArithFormula

/-! ### Arithmetization of `ArithFormula` in `A₀` (`arithFormula_inA0_alpha`) -/

private theorem inA0_const (p c : ℕ) : InA0 (fun (_ : Fin p → ℕ) ↦ c) := by
  induction c with
  | zero => exact .constZero p
  | succ c ih => exact inCloteAlg_of_add ih (inCloteAlg_constOne p)

/-- Every `ArithTerm t` evaluated on `(nVal y, env_i y)` is computed in `A₀` via `y ↦ alpha (val)`,
provided `y ↦ alpha (nVal y)` and each `y ↦ alpha (env i y)` are in `A₀`. Addition uses
left-shifting (`2^a * alpha b + alpha a`) and multiplication uses `smash`. -/
theorem inA0_alpha_arithTerm {p arity : ℕ}
    (nVal : (Fin p → ℕ) → ℕ) (hnVal : InA0 (fun y ↦ alpha (nVal y)))
    (env : Fin arity → (Fin p → ℕ) → ℕ) (henv : ∀ i, InA0 (fun y ↦ alpha (env i y)))
    (t : ArithTerm arity) :
    InA0 (fun y ↦ alpha (t.eval (nVal y) (fun i ↦ env i y))) := by
  induction t with
  | var i => exact henv i
  | const c => exact inA0_const p (alpha c)
  | nParam => exact hnVal
  | add a b iha ihb =>
    have heq : (fun y ↦ alpha ((a.add b).eval (nVal y) (fun i ↦ env i y))) = fun y ↦
        2 ^ binLen (alpha (a.eval (nVal y) (fun i ↦ env i y))) *
          alpha (b.eval (nVal y) (fun i ↦ env i y)) +
          alpha (a.eval (nVal y) (fun i ↦ env i y)) := by
      funext y
      rw [binLen_alpha]
      simp only [ArithTerm.eval, alpha, pow_add]
      have h1 : 1 ≤ 2 ^ a.eval (nVal y) (fun i ↦ env i y) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ b.eval (nVal y) (fun i ↦ env i y) := Nat.one_le_two_pow
      zify [h1, h2, show 1 ≤ 2 ^ a.eval (nVal y) (fun i ↦ env i y) *
        2 ^ b.eval (nVal y) (fun i ↦ env i y) from Nat.mul_pos h1 h2]
      ring
    rw [heq]
    exact inCloteAlg_of_add (inCloteAlg_of_lshift iha ihb) iha
  | mul a b iha ihb =>
    have heq : (fun y ↦ alpha ((a.mul b).eval (nVal y) (fun i ↦ env i y))) = fun y ↦
        smash (alpha (a.eval (nVal y) (fun i ↦ env i y)))
          (alpha (b.eval (nVal y) (fun i ↦ env i y))) - 1 := by
      funext y
      simp only [ArithTerm.eval, smash, binLen_alpha]
      rfl
    rw [heq]
    exact inCloteAlg_of_sub (inCloteAlg_of_smash iha ihb) (inCloteAlg_constOne p)

/-- Hence `y ↦ alpha (t.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)))` and
`y ↦ t.eval (binLen (nW y)) (fun i ↦ binLen (envW i y))` are both in `A₀`. -/
theorem inA0_arithTerm_len {p arity : ℕ}
    (nW : (Fin p → ℕ) → ℕ) (hnW : InA0 nW)
    (envW : Fin arity → (Fin p → ℕ) → ℕ) (henvW : ∀ i, InA0 (envW i))
    (t : ArithTerm arity) :
    InA0 (fun y ↦ alpha (t.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)))) ∧
    InA0 (fun y ↦ t.eval (binLen (nW y)) (fun i ↦ binLen (envW i y))) := by
  have h1 := inA0_alpha_arithTerm (fun y ↦ binLen (nW y)) (inCloteAlg_of_ones hnW)
    (fun i y ↦ binLen (envW i y)) (fun i ↦ inCloteAlg_of_ones (henvW i)) t
  have heq : (fun y ↦ t.eval (binLen (nW y)) (fun i ↦ binLen (envW i y))) = fun y ↦
      binLen (alpha (t.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)))) := by
    funext y; rw [binLen_alpha]
  refine ⟨h1, ?_⟩
  rw [heq]
  exact inCloteAlg_of_binLen h1

/-- Unconditional arithmetization of bounded `FO(≤, +, ×, BIT)` in `A₀`: every `ArithFormula φ`
evaluated at `(binLen (nW y), fun i ↦ binLen (envW i y))` is computed in `A₀`. -/
theorem arithFormula_inA0_alpha : ∀ {arity p : ℕ} (φ : ArithFormula arity)
    (nW : (Fin p → ℕ) → ℕ), InA0 nW →
    ∀ (envW : Fin arity → (Fin p → ℕ) → ℕ), (∀ i, InA0 (envW i)) →
    InA0 (fun y ↦ if φ.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)) then 1 else 0)
  | _, p, .falsum, _, _, _, _ => by
    change InA0 (fun _ ↦ 0)
    exact .constZero p
  | _, _, .eq a b, nW, hnW, envW, henvW => by
    have ha := (inA0_arithTerm_len nW hnW envW henvW a).1
    have hb := (inA0_arithTerm_len nW hnW envW henvW b).1
    have hle := inCloteAlg_of_bin (op := fun u v ↦ if binLen u = binLen v then 1 else 0)
      inCloteAlg_eqLen ha hb
    have heq : (fun y ↦ if (ArithFormula.eq a b).eval (binLen (nW y)) (fun i ↦ binLen (envW i y))
        then 1 else 0) =
        fun y ↦ if binLen (alpha (a.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)))) =
          binLen (alpha (b.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)))) then 1 else 0 := by
      funext y
      simp only [ArithFormula.eval, binLen_alpha, decide_eq_true_eq]
    rw [heq]; exact hle
  | _, _, .le a b, nW, hnW, envW, henvW => by
    have ha := (inA0_arithTerm_len nW hnW envW henvW a).1
    have hb := (inA0_arithTerm_len nW hnW envW henvW b).1
    have hle := inCloteAlg_of_leLen ha hb
    have heq : (fun y ↦ if (ArithFormula.le a b).eval (binLen (nW y)) (fun i ↦ binLen (envW i y))
        then 1 else 0) =
        fun y ↦ if binLen (alpha (a.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)))) ≤
          binLen (alpha (b.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)))) then 1 else 0 := by
      funext y
      simp only [ArithFormula.eval, binLen_alpha, decide_eq_true_eq]
    rw [heq]; exact hle
  | _, _, .bit a b, nW, hnW, envW, henvW => by
    have ha := (inA0_arithTerm_len nW hnW envW henvW a).2
    have hb := (inA0_arithTerm_len nW hnW envW henvW b).2
    have hbit := inCloteAlg_of_bitOf ha hb
    have heq : (fun y ↦ if (ArithFormula.bit a b).eval (binLen (nW y)) (fun i ↦ binLen (envW i y))
        then 1 else 0) =
        fun y ↦ bitOf (a.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)))
          (b.eval (binLen (nW y)) (fun i ↦ binLen (envW i y))) := by
      funext y; rfl
    rw [heq]; exact hbit
  | _, _, .not φ, nW, hnW, envW, henvW => by
    have ih := arithFormula_inA0_alpha φ nW hnW envW henvW
    have heq : (fun y ↦ if (ArithFormula.not φ).eval (binLen (nW y)) (fun i ↦ binLen (envW i y))
        then 1 else 0) =
        fun y ↦ cosgNat (if φ.eval (binLen (nW y)) (fun i ↦ binLen (envW i y))
          then 1 else 0) := by
      funext y
      simp only [ArithFormula.eval]
      by_cases h : φ.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)) = true <;>
        simp [h, cosgNat, sgNat]
    rw [heq]; exact inCloteAlg_of_cosg ih
  | _, _, .or φ ψ, nW, hnW, envW, henvW => by
    have ihφ := arithFormula_inA0_alpha φ nW hnW envW henvW
    have ihψ := arithFormula_inA0_alpha ψ nW hnW envW henvW
    have heq : (fun y ↦
        if (ArithFormula.or φ ψ).eval (binLen (nW y)) (fun i ↦ binLen (envW i y)) then 1 else 0) =
        fun y ↦ if sgNat (if φ.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)) then 1 else 0) = 1 ∨
            sgNat (if ψ.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)) then 1 else 0) = 1
          then 1 else 0 := by
      funext y
      simp only [ArithFormula.eval]
      by_cases h1 : φ.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)) = true <;>
        by_cases h2 : ψ.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)) = true <;>
        simp [h1, h2, sgNat]
    rw [heq]; exact inCloteAlg_of_or01 ihφ ihψ
  | arity, p, .ex bound φ, nW, hnW, envW, henvW => by
    have hW := (inA0_arithTerm_len nW hnW envW henvW bound).1
    let P : ℕ → (Fin p → ℕ) → ℕ := fun u y ↦
      if φ.eval (binLen (nW y)) (Fin.cons u (fun i ↦ binLen (envW i y))) then 1 else 0
    have hP : InA0 (fun w : Fin (p + 1) → ℕ ↦ P (binLen (w 0)) (Fin.tail w)) := by
      let nW' : (Fin (p + 1) → ℕ) → ℕ := fun w ↦ nW (Fin.tail w)
      have hnW' : InA0 nW' :=
        InCloteAlg.comp (gs := fun i w ↦ w i.succ) hnW (fun i ↦ .proj (p + 1) i.succ)
      let envW' : Fin (arity + 1) → (Fin (p + 1) → ℕ) → ℕ :=
        Fin.cons (fun w ↦ w 0) (fun i w ↦ envW i (Fin.tail w))
      have henvW' : ∀ j, InA0 (envW' j) :=
        Fin.cases (.proj (p + 1) 0)
          (fun i ↦ InCloteAlg.comp (gs := fun j w ↦ w j.succ) (henvW i)
            (fun j ↦ .proj (p + 1) j.succ))
      have ih := arithFormula_inA0_alpha φ nW' hnW' envW' henvW'
      convert ih using 1
      funext w; dsimp only [P, nW', envW']
      congr 2; congr 1; funext j
      induction j using Fin.cases with | zero => rfl | succ k => rfl
    have hex := inCloteAlg_exists_lt_binLen
      (fun y ↦ alpha (bound.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)))) P hW hP
      (fun _ _ ↦ by dsimp [P]; split_ifs <;> omega)
    have heq : (fun y ↦ if (ArithFormula.ex bound φ).eval (binLen (nW y))
          (fun i ↦ binLen (envW i y)) then 1 else 0) =
        fun y ↦ if ∃ j < binLen (alpha (bound.eval (binLen (nW y))
          (fun i ↦ binLen (envW i y)))), sgNat (P j y) = 1 then 1 else 0 := by
      funext y
      simp only [ArithFormula.eval, binLen_alpha, P, decide_eq_true_eq]
      congr 1
      refine propext (exists_congr fun u ↦ and_congr_right fun _ ↦ ?_)
      cases hφ : φ.eval (binLen (nW y)) (Fin.cons u (fun i ↦ binLen (envW i y))) <;> simp [sgNat]
    rw [heq]; exact hex

/-- Power-of-length term `n ^ d` in `ArithTerm 0`. -/
@[expose] def powNParamTerm : ℕ → ArithTerm 0
  | 0 => .const 1
  | d + 1 => .mul (powNParamTerm d) .nParam

@[simp] theorem eval_powNParamTerm (n d : ℕ) (env : Fin 0 → ℕ) :
    (powNParamTerm d).eval n env = n ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [powNParamTerm, ArithTerm.eval, ih, pow_succ]

/-- `A₀`-computable bounded arguments: given a bound `B y = binLen (W_B y)` and an index
`idx y` in `A₀`, the clamped value `min (idx y) (B y)` has `alpha (min ...)` in `A₀`. -/
theorem inA0_alpha_min_lt {p : ℕ} (W_B idx : (Fin p → ℕ) → ℕ)
    (hWB : InA0 W_B) (hidx : InA0 idx) :
    InA0 (fun y ↦ alpha (min (idx y) (binLen (W_B y)))) := by
  have hB : InA0 (fun y ↦ binLen (W_B y)) := inCloteAlg_of_binLen hWB
  let m : (Fin p → ℕ) → ℕ := fun y ↦ min (idx y) (binLen (W_B y))
  have hm : InA0 m := by
    have heq : m = fun y ↦
        if (if idx y ≤ binLen (W_B y) then 1 else 0) = 0 then binLen (W_B y) else idx y := by
      funext y; dsimp [m]
      by_cases h : idx y ≤ binLen (W_B y)
      · simp [h]
      · have hle : binLen (W_B y) ≤ idx y := by omega
        simp [h, min_eq_right hle]
    rw [heq]
    exact inCloteAlg_of_if (inCloteAlg_of_inACDL (inODEAlg_of_leNat (inACDL_of_inA0 hidx)
      (inACDL_of_inA0 hB))) hB hidx
  have hbexpA0 : InA0 (fun v : Fin 2 → ℕ ↦ bexpFn (v 0) (v 1)) :=
    inCloteAlg_of_inACDL inODEAlg_bexp
  have heq : (fun y ↦ alpha (m y)) = fun y ↦ bexpFn (W_B y) (m y) - 1 := by
    funext y
    have hle : m y ≤ binLen (W_B y) := min_le_right _ _
    simp [bexpFn, hle, alpha]
  rw [heq]
  exact inCloteAlg_of_sub (inCloteAlg_of_bin (op := bexpFn) hbexpA0 hWB hm)
    (inCloteAlg_constOne p)

/-- Consequence for `FO`-uniformity (Remark 27): if `W_B` is `A₀`-computable and
`env i y ≤ binLen (W_B y)` (for instance `binLen (W_B y) = (binLen x)^k`), then any
`ArithFormula φ` evaluated on `(binLen (nW y), env)` belongs to `A₀`. -/
theorem arithFormula_inA0_of_le {arity p : ℕ} (φ : ArithFormula arity)
    (nW W_B : (Fin p → ℕ) → ℕ) (hnW : InA0 nW) (hWB : InA0 W_B)
    (env : Fin arity → (Fin p → ℕ) → ℕ) (henv : ∀ i, InA0 (env i))
    (hle : ∀ i y, env i y ≤ binLen (W_B y)) :
    InA0 (fun y ↦ if φ.eval (binLen (nW y)) (fun i ↦ env i y) then 1 else 0) := by
  let envW : Fin arity → (Fin p → ℕ) → ℕ := fun i y ↦
    alpha (min (env i y) (binLen (W_B y)))
  have henvW : ∀ i, InA0 (envW i) := fun i ↦ inA0_alpha_min_lt W_B (env i) hWB (henv i)
  have hres := arithFormula_inA0_alpha φ nW hnW envW henvW
  have heq : (fun y ↦ if φ.eval (binLen (nW y)) (fun i ↦ env i y) then 1 else 0) =
      fun y ↦ if φ.eval (binLen (nW y)) (fun i ↦ binLen (envW i y)) then 1 else 0 := by
    funext y
    have hfun : (fun i ↦ binLen (envW i y)) = fun i ↦ env i y := by
      funext i
      dsimp only [envW]
      rw [binLen_alpha, min_eq_left (hle i y)]
    rw [hfun]
  rw [heq]; exact hres

/-! ### Normal-Form Constant-Depth Polynomial-Size Circuit Families (`FAC⁰`, `FTC⁰`) -/

/-- Allowable gate types in layered normal-form circuits (Sections 2.2, 3.4.1, 3.4.2). -/
inductive LayeredGateKind : Type
  | input (pos : ℕ)
  | not (pos : ℕ)
  | const (val : Bool)
  | and
  | or
  | maj
  deriving DecidableEq

/-- A single-input-length layered Boolean circuit of depth `depth` and width at most `width` per
layer, supporting `{input, not, const, and, or, maj}` gates matching Sections 3.4.1 and 3.4.2:
- layer `0` consists of input literals `.input pos`, negated literals `.not pos` (`pos < n`), and
  Boolean constants `.const val`,
- layers `1 .. depth` consist of `.and`, `.or`, or `.maj` gates reading wires `< width` from
  the immediately preceding layer, with adjacency `edge e a b`,
- designated outputs are wires `0 .. outWidth - 1` at layer `depth`. -/
structure LayeredCircuit (n : ℕ) where
  /-- Number of internal gate layers above layer `0`. -/
  depth : ℕ
  /-- Uniform number of wires in each layer. -/
  width : ℕ
  /-- Number of designated output wires (`0 .. outWidth - 1`) at layer `depth`. -/
  outWidth : ℕ
  hout_le : outWidth ≤ width
  /-- Layer-0 gate kind (input literal, negated input literal, or Boolean constant) at each wire. -/
  gate0 : Fin width → LayeredGateKind
  hgate0 : ∀ a : Fin width,
    (∃ pos < n, gate0 a = .input pos ∨ gate0 a = .not pos) ∨
    (∃ val : Bool, gate0 a = .const val)
  /-- Gate kind (`.and`, `.or`, or `.maj`) at layer `e + 1` and wire `a`. -/
  gateLayer : Fin depth → Fin width → LayeredGateKind
  hgateLayer : ∀ e : Fin depth, ∀ a : Fin width,
    gateLayer e a = .and ∨ gateLayer e a = .or ∨ gateLayer e a = .maj
  /-- Adjacency predicate from wire `a` at layer `e` to wire `b` at layer `e + 1`. -/
  edge : Fin depth → Fin width → Fin width → Bool

namespace LayeredCircuit

/-- Whether a circuit is purely `AC⁰` (no `maj` gates in layers `1 .. depth`). -/
@[expose] def IsPureAC {n : ℕ} (C : LayeredCircuit n) : Prop :=
  ∀ e : Fin C.depth, ∀ a : Fin C.width, C.gateLayer e a ≠ .maj

/-- Normal form of Section 3.4.1 (`FAC⁰`): `depth` is even, odd-indexed `Fin` layers `e`
(representing `L_{e+1}` in 1-based layer numbering) alternate `.or` / `.and` (`e % 2 = 0` is `.or`,
`e % 2 = 1` is `.and`, so the final layer `L_depth` is `.and` when `depth` is even and positive). -/
@[expose] def IsACNormalForm {n : ℕ} (C : LayeredCircuit n) : Prop :=
  C.depth % 2 = 0 ∧
  ∀ e : Fin C.depth, ∀ a : Fin C.width,
    if e.1 % 2 = 0 then C.gateLayer e a = .or else C.gateLayer e a = .and

/-- Normal form of Section 3.4.2 (`FTC⁰`): layers `e` (1-based index `e + 1`) cycle `.or`
(`3e'+1`), `.and` (`3e'+2`), `.maj` (`3e'+3`). -/
@[expose] def IsTCNormalForm {n : ℕ} (C : LayeredCircuit n) : Prop :=
  C.depth % 3 = 0 ∧
  ∀ e : Fin C.depth, ∀ a : Fin C.width,
    if e.1 % 3 = 0 then C.gateLayer e a = .or
    else if e.1 % 3 = 1 then C.gateLayer e a = .and
    else C.gateLayer e a = .maj

/-- Evaluate layer `ℓ ≤ C.depth` of `C` on input bits `x : Fin n → Bool`. -/
@[expose] def evalLayer {n : ℕ} (C : LayeredCircuit n) (x : Fin n → Bool) :
    ℕ → Fin C.width → Bool
  | 0, b =>
      match C.gate0 b with
      | .input pos => if h : pos < n then x ⟨pos, h⟩ else false
      | .not pos => if h : pos < n then !x ⟨pos, h⟩ else false
      | .const val => val
      | _ => false
  | ℓ + 1, b =>
      if h : ℓ < C.depth then
        let prev := evalLayer C x ℓ
        match C.gateLayer ⟨ℓ, h⟩ b with
        | .and => decide (∀ a : Fin C.width, C.edge ⟨ℓ, h⟩ a b = true → prev a = true)
        | .or => decide (∃ a : Fin C.width, C.edge ⟨ℓ, h⟩ a b = true ∧ prev a = true)
        | .maj =>
            let inputs := (Finset.univ : Finset (Fin C.width)).filter
              (fun a ↦ C.edge ⟨ℓ, h⟩ a b = true)
            let ones := inputs.filter (fun a ↦ prev a = true)
            decide (inputs.card < 2 * ones.card)
        | _ => false
      else false

/-- Output bits (0-indexed from LSB, `t < C.outWidth`) evaluated on input `x`. -/
@[expose] def evalOutBit {n : ℕ} (C : LayeredCircuit n) (x : Fin n → Bool) (t : ℕ) : Bool :=
  if h : t < C.outWidth then C.evalLayer x C.depth ⟨t, lt_of_lt_of_le h C.hout_le⟩ else false

/-- Natural-number output value assembled from `C.outWidth` output bits
(`∑ t < outWidth, bit_t * 2^t`). -/
@[expose] def evalNat {n : ℕ} (C : LayeredCircuit n) (x : Fin n → Bool) : ℕ :=
  ∑ t ∈ Finset.range C.outWidth, (if C.evalOutBit x t then 1 else 0) * 2 ^ t

/-- Evaluates a unary circuit family on an integer `x` using its `ℓ(x)`-bit input vector
`BIT(x, 0), ..., BIT(x, ℓ(x) - 1)`. -/
@[expose] def evalNatOfNat {n : ℕ} (C : LayeredCircuit n) (x : ℕ) : ℕ :=
  C.evalNat (fun i : Fin n ↦ decide (bitOf x i.1 = 1))

/-- Extracting bit `t` from a binary expansion `∑ k < m, b k * 2^k` with `b k ≤ 1`. -/
theorem bitOf_sum_mul_two_pow (m : ℕ) (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1) (t : ℕ) :
    bitOf (∑ k ∈ Finset.range m, b k * 2 ^ k) t = if t < m then b t else 0 := by
  induction m with
  | zero => simp [bitOf_eq_div_mod]
  | succ m ih =>
    rw [Finset.sum_range_succ, bitOf_eq_div_mod]
    have hlt_pow : ∑ k ∈ Finset.range m, b k * 2 ^ k < 2 ^ m := by
      calc ∑ k ∈ Finset.range m, b k * 2 ^ k
          ≤ ∑ k ∈ Finset.range m, 1 * 2 ^ k :=
            Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ (hb k)
        _ < 2 ^ m := by
            clear ih hb; induction m with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, one_mul, pow_succ']
              omega
    rcases lt_trichotomy t m with htm | rfl | hmt
    · have hex : 2 ^ t * 2 ^ (m - t) = 2 ^ m := by
        rw [← pow_add]; congr 1; omega
      have h2d : 2 * 2 ^ (m - 1 - t) = 2 ^ (m - t) := by
        rw [← pow_succ']; congr 1; omega
      have hdvd : (b m * 2 ^ m) / 2 ^ t = b m * (2 * 2 ^ (m - 1 - t)) := by
        rw [h2d, ← hex, mul_left_comm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos t)]
      have hadd : (∑ k ∈ Finset.range m, b k * 2 ^ k + b m * 2 ^ m) / 2 ^ t =
          (∑ k ∈ Finset.range m, b k * 2 ^ k) / 2 ^ t + b m * (2 * 2 ^ (m - 1 - t)) := by
        rw [← hdvd, Nat.add_div_of_dvd_left]
        rw [← hex]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      rw [hadd, show b m * (2 * 2 ^ (m - 1 - t)) = 2 * (b m * 2 ^ (m - 1 - t)) by ring,
        Nat.add_mul_mod_self_left, ← bitOf_eq_div_mod, ih]
      have hlt1 : t < m + 1 := by omega
      simp [htm, hlt1]
    · have hdiv1 : (∑ k ∈ Finset.range t, b k * 2 ^ k + b t * 2 ^ t) / 2 ^ t =
          b t + (∑ k ∈ Finset.range t, b k * 2 ^ k) / 2 ^ t := by
        rw [add_comm, mul_comm (b t) _, Nat.mul_add_div (Nat.two_pow_pos t)]
      rw [hdiv1, Nat.div_eq_of_lt hlt_pow, add_zero]
      have hbt := hb t
      interval_cases hval : b t <;> simp
    · have hex : m + 1 ≤ t := hmt
      have hpow_le : 2 ^ (m + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hex
      have hsum_lt : ∑ k ∈ Finset.range m, b k * 2 ^ k + b m * 2 ^ m < 2 ^ (m + 1) := by
        have : b m * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ (hb m)
        rw [pow_succ']
        omega
      rw [Nat.div_eq_of_lt (hsum_lt.trans_le hpow_le), Nat.zero_mod]
      have hnot : ¬(t < m + 1) := by omega
      simp [hnot]

theorem evalOutBit_eq_bitOf_evalNat {n : ℕ} (C : LayeredCircuit n) (x : Fin n → Bool)
    (t : ℕ) :
    (if C.evalOutBit x t then 1 else 0) = bitOf (C.evalNat x) t := by
  dsimp only [evalNat]
  rw [bitOf_sum_mul_two_pow C.outWidth (fun k ↦ if C.evalOutBit x k then 1 else 0)
    (fun k ↦ by split_ifs <;> omega)]
  by_cases ht : t < C.outWidth
  · simp [ht]
  · simp [evalOutBit, ht]

/-- Construct a straight-line program gate line for an `AC⁰` layered circuit at gate count `g`. -/
@[expose] noncomputable def acLineOf {n g : ℕ} (W : ℕ) (offset : ℕ) (hle : offset + W ≤ g)
    (gateKind : LayeredGateKind) (edges : Fin W → Bool) :
    Cslib.Circuits.Line Cslib.Circuits.Boolean.Unbounded.signature n g :=
  match gateKind with
  | .input pos =>
      if hp : pos < n then
        .mk (.or 1) (fun _ ↦ .input ⟨pos, hp⟩)
      else
        .mk (.or 0) Fin.elim0
  | .not pos =>
      if hp : pos < n then
        .mk .not (fun _ ↦ .input ⟨pos, hp⟩)
      else
        .mk (.or 0) Fin.elim0
  | .const true => .mk (.and 0) Fin.elim0
  | .const false => .mk (.or 0) Fin.elim0
  | .and =>
      let preds := (Finset.univ : Finset (Fin W)).filter (fun a ↦ edges a = true)
      let lst := preds.attach.toList
      .mk (.and lst.length) (fun i ↦
        .gate ⟨offset + (lst[i.1]'i.2).1.1, by have := (lst[i.1]'i.2).1.2; omega⟩)
  | .or =>
      let preds := (Finset.univ : Finset (Fin W)).filter (fun a ↦ edges a = true)
      let lst := preds.attach.toList
      .mk (.or lst.length) (fun i ↦
        .gate ⟨offset + (lst[i.1]'i.2).1.1, by have := (lst[i.1]'i.2).1.2; omega⟩)
  | .maj => .mk (.or 0) Fin.elim0

private theorem eval_acLineOf {n g : ℕ} (W offset : ℕ) (hle : offset + W ≤ g)
    (gk : LayeredGateKind) (edges : Fin W → Bool)
    (x : Fin n → Bool) (gates : Fin g → Bool) :
    (acLineOf W offset hle gk edges).eval
        Cslib.Circuits.Boolean.Unbounded.interpretation x gates =
      match gk with
      | .input pos => if h : pos < n then x ⟨pos, h⟩ else false
      | .not pos => if h : pos < n then !x ⟨pos, h⟩ else false
      | .const val => val
      | .and => decide (∀ a : Fin W, edges a = true →
          gates ⟨offset + a.1, by have := a.2; omega⟩ = true)
      | .or => decide (∃ a : Fin W, edges a = true ∧
          gates ⟨offset + a.1, by have := a.2; omega⟩ = true)
      | .maj => false := by
  dsimp only [acLineOf]
  cases gk with
  | input pos =>
    dsimp only
    split_ifs with hp <;> simp [Cslib.Circuits.Line.eval]
  | not pos =>
    dsimp only
    split_ifs with hp <;> simp [Cslib.Circuits.Line.eval]
  | const val =>
    cases val <;> simp [Cslib.Circuits.Line.eval]
  | and =>
    simp only [Cslib.Circuits.Line.eval, Cslib.Circuits.Boolean.Unbounded.interpretation_and]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    let preds := (Finset.univ : Finset (Fin W)).filter (fun a ↦ edges a = true)
    let lst := preds.attach.toList
    constructor
    · intro hall a ha
      have hmem : a ∈ preds := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hmemL : (⟨a, hmem⟩ : preds) ∈ lst :=
        Finset.mem_toList.mpr (Finset.mem_attach _ _)
      obtain ⟨k, hk, hakeq⟩ := List.mem_iff_getElem.mp hmemL
      have hval : (lst[k]'hk).1 = a := congrArg Subtype.val hakeq
      have hres := hall ⟨k, hk⟩
      simp only [Function.comp_apply, Cslib.Circuits.Wire.elim_gate] at hres
      dsimp only [lst, preds] at hval
      simpa only [hval] using hres
    · intro hall i
      have ha : (lst[i.1]'i.2).1 ∈ preds := (lst[i.1]'i.2).2
      rw [Finset.mem_filter] at ha
      simpa only [Function.comp_apply, Cslib.Circuits.Wire.elim_gate] using hall _ ha.2
  | or =>
    simp only [Cslib.Circuits.Line.eval, Cslib.Circuits.Boolean.Unbounded.interpretation_or]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    let preds := (Finset.univ : Finset (Fin W)).filter (fun a ↦ edges a = true)
    let lst := preds.attach.toList
    constructor
    · rintro ⟨i, hi⟩
      have ha : (lst[i.1]'i.2).1 ∈ preds := (lst[i.1]'i.2).2
      rw [Finset.mem_filter] at ha
      exact ⟨(lst[i.1]'i.2).1, ha.2, by
        simpa only [Function.comp_apply, Cslib.Circuits.Wire.elim_gate] using hi⟩
    · rintro ⟨a, ha, hgates⟩
      have hmem : a ∈ preds := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hmemL : (⟨a, hmem⟩ : preds) ∈ lst :=
        Finset.mem_toList.mpr (Finset.mem_attach _ _)
      obtain ⟨k, hk, hakeq⟩ := List.mem_iff_getElem.mp hmemL
      have hval : (lst[k]'hk).1 = a := congrArg Subtype.val hakeq
      dsimp only [lst, preds] at hval
      exact ⟨⟨k, hk⟩, by
        simp only [Function.comp_apply, Cslib.Circuits.Wire.elim_gate]
        simpa only [hval] using hgates⟩
  | maj => simp [Cslib.Circuits.Line.eval]

/-- Append `k` lines constructed at exact cumulative sizes `g + 0, ..., g + (k - 1)` so each
line only depends on indices `< g` (strictly earlier layers). -/
@[expose] def appendIndependentLines {σ : Cslib.Circuits.Signature} {n g : ℕ}
    (p : Cslib.Circuits.Program σ n g) (k : ℕ) (mk : Fin k → Cslib.Circuits.Line σ n g) :
    Cslib.Circuits.Program σ n (g + k) :=
  match k with
  | 0 => p
  | k + 1 =>
      let p' := appendIndependentLines p k (fun i ↦ mk i.castSucc)
      let line := (mk (Fin.last k)).mapWires (Cslib.Circuits.Wire.castAdd k)
      .gate p' line

private theorem trace_appendIndependentLines {σ : Cslib.Circuits.Signature}
    {U : Type*} (I : Cslib.Circuits.Interpretation σ U) {n g : ℕ}
    (p : Cslib.Circuits.Program σ n g) (k : ℕ) (mk : Fin k → Cslib.Circuits.Line σ n g)
    (x : Fin n → U) :
    (∀ j : Fin g,
      (appendIndependentLines p k mk).trace I x (.gate ⟨j.1, by omega⟩) =
        p.trace I x (.gate j)) ∧
    (∀ i : Fin k,
      (appendIndependentLines p k mk).trace I x (.gate ⟨g + i.1, by omega⟩) =
        (mk i).eval I x (fun j ↦ p.trace I x (.gate j))) := by
  induction k with
  | zero => exact ⟨fun _ ↦ rfl, fun i ↦ i.elim0⟩
  | succ k ih =>
    have ih' := ih (fun i ↦ mk i.castSucc)
    constructor
    · intro j
      have hcast :
          ((.gate ⟨j.1, by omega⟩ : Cslib.Circuits.Wire n (g + k)).castSucc :
            Cslib.Circuits.Wire n (g + k + 1)) = .gate ⟨j.1, by omega⟩ := rfl
      rw [appendIndependentLines, ← hcast, Cslib.Circuits.Program.trace_gate_castSucc]
      exact ih'.1 j
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [appendIndependentLines]
        change (Cslib.Circuits.Program.gate _ _).eval I x (Fin.last (g + k)) = _
        rw [Cslib.Circuits.Program.eval_gate_last]
        dsimp only [Cslib.Circuits.Line.eval, Cslib.Circuits.Line.mapWires]
        congr 1; funext a
        dsimp only [Function.comp_apply]
        cases hwa : (mk (Fin.last k)).wires a with
        | input inp => rfl
        | gate gt =>
          dsimp only [Cslib.Circuits.Wire.castAdd, Cslib.Circuits.Wire.elim]
          exact ih'.1 gt
      | cast i =>
        have hcast :
            ((.gate ⟨g + i.1, by omega⟩ : Cslib.Circuits.Wire n (g + k)).castSucc :
              Cslib.Circuits.Wire n (g + k + 1)) = .gate ⟨g + i.castSucc.1, by omega⟩ := rfl
        rw [appendIndependentLines, ← hcast, Cslib.Circuits.Program.trace_gate_castSucc]
        exact ih'.2 i

private theorem wireDepths_appendIndependentLines_keep {σ : Cslib.Circuits.Signature}
    {n g : ℕ} (p : Cslib.Circuits.Program σ n g) (k : ℕ)
    (mk : Fin k → Cslib.Circuits.Line σ n g) (j : Fin g) :
    (appendIndependentLines p k mk).wireDepths (.gate ⟨j.1, by omega⟩) =
      p.wireDepths (.gate j) := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    have hcast :
        ((.gate ⟨j.1, by omega⟩ : Cslib.Circuits.Wire n (g + k)).castSucc :
          Cslib.Circuits.Wire n (g + k + 1)) = .gate ⟨j.1, by omega⟩ := rfl
    rw [appendIndependentLines, ← hcast, Cslib.Circuits.Program.wireDepths_gate_castSucc]
    exact ihk (fun i ↦ mk i.castSucc)

/-- Depth bound helper: all gates added by `appendIndependentLines` have depth at most
`1 + max_{j < g} depth(j)`. -/
private theorem wireDepths_appendIndependentLines_le {σ : Cslib.Circuits.Signature}
    {n g : ℕ} (p : Cslib.Circuits.Program σ n g) (k : ℕ)
    (mk : Fin k → Cslib.Circuits.Line σ n g) (d : ℕ)
    (hp : ∀ w : Cslib.Circuits.Wire n g, p.wireDepths w ≤ d) :
    ∀ w : Cslib.Circuits.Wire n (g + k),
      (appendIndependentLines p k mk).wireDepths w ≤ d + 1 := by
  induction k with
  | zero =>
    intro w
    exact (hp w).trans (Nat.le_succ _)
  | succ k ih =>
    intro w
    have ih' := ih (fun i ↦ mk i.castSucc)
    induction w using Cslib.Circuits.Wire.lastCases with
    | last =>
      rw [appendIndependentLines, Cslib.Circuits.Program.wireDepths_gateWire,
        Cslib.Circuits.Program.depths_gate_last, Cslib.Circuits.Line.depth_le_add_one_iff]
      intro a
      change (appendIndependentLines p k (fun i ↦ mk i.castSucc)).wireDepths
        ((Cslib.Circuits.Wire.castAdd k) ((mk (Fin.last k)).wires a)) ≤ d
      cases (mk (Fin.last k)).wires a with
      | input inp =>
        rw [Cslib.Circuits.Wire.castAdd_input, Cslib.Circuits.Program.wireDepths_input]
        exact Nat.zero_le _
      | gate gt =>
        rw [Cslib.Circuits.Wire.castAdd_gate]
        change (appendIndependentLines p k (fun i ↦ mk i.castSucc)).wireDepths
          (.gate ⟨gt.1, by omega⟩) ≤ d
        rw [wireDepths_appendIndependentLines_keep]
        exact hp (.gate gt)
    | castSucc w' =>
      rw [appendIndependentLines, Cslib.Circuits.Program.wireDepths_gate_castSucc]
      exact ih' w'

/-- Compile prefix `0 .. m` of a pure-AC `LayeredCircuit` into a `Cslib.Circuits.Program` of
size `(m + 1) * C.width`. -/
@[expose] noncomputable def compilePureACPrefix {n : ℕ} (C : LayeredCircuit n) (m : ℕ) :
    Cslib.Circuits.Program Cslib.Circuits.Boolean.Unbounded.signature n ((m + 1) * C.width) :=
  match m with
  | 0 =>
      ((Nat.one_mul C.width).symm ▸
        ((Nat.zero_add C.width).symm ▸
          appendIndependentLines .empty C.width (fun b ↦
            acLineOf 0 0 (by omega) (C.gate0 b) Fin.elim0)))
  | m + 1 =>
      let prev := compilePureACPrefix C m
      let mk : Fin C.width → Cslib.Circuits.Line
          Cslib.Circuits.Boolean.Unbounded.signature n ((m + 1) * C.width) := fun b ↦
        if hm : m < C.depth then
          acLineOf C.width (m * C.width) (by nlinarith)
            (C.gateLayer ⟨m, hm⟩ b) (fun a ↦ C.edge ⟨m, hm⟩ a b)
        else
          .mk (.or 0) Fin.elim0
      ((Nat.succ_mul (m + 1) C.width).symm ▸ appendIndependentLines prev C.width mk)

private theorem trace_cast_program {σ : Cslib.Circuits.Signature} {U : Type*}
    (I : Cslib.Circuits.Interpretation σ U) {n g₁ g₂ : ℕ} (h : g₁ = g₂)
    (p : Cslib.Circuits.Program σ n g₁) (x : Fin n → U) (k : ℕ) (hk : k < g₂) :
    (h ▸ p).trace I x (.gate ⟨k, hk⟩) = p.trace I x (.gate ⟨k, h ▸ hk⟩) := by
  subst h; rfl

private theorem wireDepths_cast_program {σ : Cslib.Circuits.Signature}
    {n g₁ g₂ : ℕ} (h : g₁ = g₂)
    (p : Cslib.Circuits.Program σ n g₁) (w : Cslib.Circuits.Wire n g₂) :
    (h ▸ p).wireDepths w = p.wireDepths (h.symm ▸ w) := by
  subst h; rfl

theorem compilePureACPrefix_correct {n : ℕ} (C : LayeredCircuit n) (hAC : C.IsPureAC)
    (x : Fin n → Bool) (m : ℕ) (hm : m ≤ C.depth) :
    (∀ b : Fin C.width,
      (compilePureACPrefix C m).trace Cslib.Circuits.Boolean.Unbounded.interpretation x
        (.gate ⟨m * C.width + b.1, by nlinarith [b.isLt]⟩) = C.evalLayer x m b) ∧
    (∀ w : Cslib.Circuits.Wire n ((m + 1) * C.width),
      (compilePureACPrefix C m).wireDepths w ≤ m + 1) := by
  induction m with
  | zero =>
    dsimp only [compilePureACPrefix]
    constructor
    · intro b
      rw [trace_cast_program, trace_cast_program]
      have ht := (trace_appendIndependentLines Cslib.Circuits.Boolean.Unbounded.interpretation
        .empty C.width (fun b ↦ acLineOf 0 0 (by omega) (C.gate0 b) Fin.elim0) x).2 b
      have hidx : (⟨0 * C.width + b.1, by omega⟩ : Fin (0 + C.width)) = ⟨0 + b.1, by omega⟩ := by
        ext; simp
      rw [hidx, ht, eval_acLineOf]
      rcases C.hgate0 b with ⟨pos, _, hgk | hgk⟩ | ⟨val, hgk⟩ <;> simp [evalLayer, hgk]
    · intro w
      rw [wireDepths_cast_program, wireDepths_cast_program]
      exact wireDepths_appendIndependentLines_le .empty C.width
        (fun b ↦ acLineOf 0 0 (by omega) (C.gate0 b) Fin.elim0) 0
        (fun w₀ ↦ by cases w₀ with | input _ => simp | gate k => exact k.elim0) _
  | succ m ih =>
    have ihm := ih (Nat.le_of_succ_le hm)
    have hm_lt : m < C.depth := hm
    dsimp only [compilePureACPrefix]
    set prev := compilePureACPrefix C m
    let mk : Fin C.width → Cslib.Circuits.Line
        Cslib.Circuits.Boolean.Unbounded.signature n ((m + 1) * C.width) := fun b ↦
      if hm' : m < C.depth then
        acLineOf C.width (m * C.width) (by nlinarith)
          (C.gateLayer ⟨m, hm'⟩ b) (fun a ↦ C.edge ⟨m, hm'⟩ a b)
      else
        .mk (.or 0) Fin.elim0
    constructor
    · intro b
      rw [trace_cast_program]
      have ht := (trace_appendIndependentLines Cslib.Circuits.Boolean.Unbounded.interpretation
        prev C.width mk x).2 b
      rw [ht]
      dsimp only [mk]
      simp only [hm_lt, ↓reduceDIte]
      rw [eval_acLineOf]
      simp only [evalLayer, hm_lt, ↓reduceDIte]
      rcases C.hgateLayer ⟨m, hm_lt⟩ b with hg | hg | hg
      · rw [hg]
        dsimp only
        congr 1; apply propext; refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
        rw [ihm.1 a]
      · rw [hg]
        dsimp only
        congr 1; apply propext; refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
        rw [ihm.1 a]
      · exact absurd hg (hAC ⟨m, hm_lt⟩ b)
    · intro w
      rw [wireDepths_cast_program]
      exact wireDepths_appendIndependentLines_le prev C.width mk (m + 1) ihm.2 _

/-- Compile any pure-AC layered circuit `C` at output bit `bit` into a single-output
`Cslib.Circuits.Circuit` over `Cslib.Circuits.Boolean.Unbounded.signature`, with size
`(C.depth + 1) * C.width + 1` and depth `≤ C.depth + 1`. -/
@[expose] noncomputable def toCslibACCircuit {n : ℕ} (C : LayeredCircuit n) (bit : ℕ := 0) :
    Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1 where
  size := (C.depth + 1) * C.width + 1
  program := (compilePureACPrefix C C.depth).gate (.mk (.or 0) Fin.elim0)
  outputs _ :=
    if h : bit < C.outWidth then
      .gate (Fin.castSucc ⟨C.depth * C.width + bit, by
        have := lt_of_lt_of_le h C.hout_le
        nlinarith⟩)
    else
      .gate (Fin.last ((C.depth + 1) * C.width))

theorem toCslibACCircuit_eval {n : ℕ} (C : LayeredCircuit n) (hAC : C.IsPureAC)
    (bit : ℕ) (x : Fin n → Bool) (o : Fin 1) :
    (C.toCslibACCircuit bit).eval Cslib.Circuits.Boolean.Unbounded.interpretation x o =
      C.evalOutBit x bit := by
  dsimp only [toCslibACCircuit, Cslib.Circuits.Circuit.eval, Function.comp_apply, evalOutBit]
  split_ifs with h
  · have hcast :
        ((.gate ⟨C.depth * C.width + bit, by
            have := lt_of_lt_of_le h C.hout_le; nlinarith⟩ :
          Cslib.Circuits.Wire n ((C.depth + 1) * C.width)).castSucc) =
        .gate (Fin.castSucc ⟨C.depth * C.width + bit, by
            have := lt_of_lt_of_le h C.hout_le; nlinarith⟩) := rfl
    rw [← hcast, Cslib.Circuits.Program.trace_gate_castSucc]
    exact (compilePureACPrefix_correct C hAC x C.depth le_rfl).1
      ⟨bit, lt_of_lt_of_le h C.hout_le⟩
  · change ((compilePureACPrefix C C.depth).gate (.mk (.or 0) Fin.elim0)).eval
        Cslib.Circuits.Boolean.Unbounded.interpretation x (Fin.last _) = false
    rw [Cslib.Circuits.Program.eval_gate_last]
    simp [Cslib.Circuits.Line.eval]

theorem toCslibACCircuit_depth_le {n : ℕ} (C : LayeredCircuit n) (hAC : C.IsPureAC) (bit : ℕ) :
    (C.toCslibACCircuit bit).depth ≤ C.depth + 1 := by
  rw [Cslib.Circuits.Circuit.depth_le_iff]
  intro o
  dsimp only [toCslibACCircuit, Cslib.Circuits.Circuit.outputDepths, Function.comp_apply]
  split_ifs with h
  · have hcast :
        ((.gate ⟨C.depth * C.width + bit, by
            have := lt_of_lt_of_le h C.hout_le; nlinarith⟩ :
          Cslib.Circuits.Wire n ((C.depth + 1) * C.width)).castSucc) =
        .gate (Fin.castSucc ⟨C.depth * C.width + bit, by
            have := lt_of_lt_of_le h C.hout_le; nlinarith⟩) := rfl
    rw [← hcast, Cslib.Circuits.Program.wireDepths_gate_castSucc]
    exact (compilePureACPrefix_correct C hAC (fun _ ↦ false) C.depth le_rfl).2 _
  · rw [Cslib.Circuits.Program.wireDepths_gateWire, Cslib.Circuits.Program.depths_gate_last]
    have h1 : (Cslib.Circuits.Line.mk (.or 0) Fin.elim0 :
        Cslib.Circuits.Line Cslib.Circuits.Boolean.Unbounded.signature n
          ((C.depth + 1) * C.width)).depth
        (compilePureACPrefix C C.depth).wireDepths ≤ 0 + 1 :=
      (Cslib.Circuits.Line.depth_le_add_one_iff _ _).mpr (fun j ↦ j.elim0)
    omega

end LayeredCircuit

/-! ### Uniform & Non-Uniform `FAC⁰` and `FTC⁰` Circuit Families -/

/-- Pack `p` natural-number arguments `v : Fin p → ℕ` into a bit vector of length `p * n`
using `n` bits per argument: coordinate `i * n + r` holds `BIT(v i, r)`. -/
@[expose] def encodeArgs {p : ℕ} (n : ℕ) (v : Fin p → ℕ) : Fin (p * n) → Bool :=
  fun idx ↦
    if n = 0 then false
    else decide (bitOf (v ⟨idx.1 / n,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (Nat.mul_comm p n))⟩)
      (idx.1 % n) = 1)

theorem encodeArgs_apply {p n : ℕ} (v : Fin p → ℕ) (i : Fin p) (r : Fin n) :
    encodeArgs n v ⟨i.1 * n + r.1, by nlinarith [i.isLt, r.isLt]⟩ =
      decide (bitOf (v i) r.1 = 1) := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_le r.1 |>.trans_lt r.2)
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  dsimp only [encodeArgs]
  simp only [hn, ↓reduceIte]
  have hdiv : (i.1 * n + r.1) / n = i.1 := by
    rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r.2, add_zero]
  have hmod : (i.1 * n + r.1) % n = r.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  simp only [hdiv, hmod, Fin.eta]

/-- Interpret an `n`-bit vector `x : Fin n → Bool` as a natural number `∑ i < n, x_i * 2^i`. -/
@[expose] def natOfBits {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (if x i then 1 else 0) * 2 ^ i.1

theorem natOfBits_lt_two_pow {n : ℕ} (x : Fin n → Bool) : natOfBits x < 2 ^ n := by
  dsimp only [natOfBits]
  calc ∑ i : Fin n, (if x i then 1 else 0) * 2 ^ i.1
      ≤ ∑ i : Fin n, 1 * 2 ^ i.1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (by split_ifs <;> omega)
    _ = ∑ k ∈ Finset.range n, 2 ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ 1 * 2 ^ k)]
        simp
    _ < 2 ^ n := by
        clear x; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ']; omega

theorem binLen_natOfBits_le {n : ℕ} (x : Fin n → Bool) : binLen (natOfBits x) ≤ n :=
  binLen_le_iff.mpr (natOfBits_lt_two_pow x)

theorem bitOf_natOfBits {n : ℕ} (x : Fin n → Bool) (r : ℕ) :
    bitOf (natOfBits x) r = if h : r < n then (if x ⟨r, h⟩ then 1 else 0) else 0 := by
  let b : ℕ → ℕ := fun k ↦ if h : k < n then (if x ⟨k, h⟩ then 1 else 0) else 0
  have hsum : natOfBits x = ∑ k ∈ Finset.range n, b k * 2 ^ k := by
    dsimp only [natOfBits]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ b k * 2 ^ k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b, i.isLt]
  rw [hsum, LayeredCircuit.bitOf_sum_mul_two_pow n b (fun k ↦ by dsimp [b]; split_ifs <;> omega)]
  dsimp [b]
  split_ifs <;> rfl

theorem bcount_natOfBits {n : ℕ} (x : Fin n → Bool) :
    bcount (natOfBits x) = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
  have hle := binLen_natOfBits_le x
  have hsum : bcount (natOfBits x) = ∑ r ∈ Finset.range n, bitOf (natOfBits x) r := by
    dsimp only [bcount]
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    intro r hr hnot
    rw [Finset.mem_range] at hr hnot
    exact bitOf_eq_zero_of_ge (by omega)
  rw [hsum, ← Fin.sum_univ_eq_sum_range (fun r ↦ bitOf (natOfBits x) r)]
  calc ∑ i : Fin n, bitOf (natOfBits x) i.1
      = ∑ i : Fin n, if x i = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [bitOf_natOfBits]
        simp [i.isLt]
    _ = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
        simp [Finset.sum_boole]

/-- A constant-depth, polynomial-width family of layered Boolean circuits computing a `p`-ary
function on `ℕ`. At bit-width parameter `n`, the circuit takes `p * n` input bits (encoding `p`
inputs of bit-length `≤ n`), has fixed depth `depth`, and width `(n + 2) ^ deg`. -/
structure LayeredCircuitFam (p : ℕ) where
  /-- Uniform circuit depth shared by every member of the family. -/
  depth : ℕ
  /-- Polynomial width degree: `circ n` has width `(n + 2) ^ deg`. -/
  deg : ℕ
  /-- The `n`-th layered Boolean circuit taking `p * n` input bits. -/
  circ : (n : ℕ) → LayeredCircuit (p * n)
  hdepth : ∀ n, (circ n).depth = depth
  hwidth : ∀ n, (circ n).width = (n + 2) ^ deg

namespace LayeredCircuitFam

/-- A circuit family computes `f : (Fin p → ℕ) → ℕ` if for every bit-width bound `n`
dominating all `binLen (v i)`, `circ n` outputs `f v` on `encodeArgs n v`. -/
@[expose] def Computes {p : ℕ} (F : LayeredCircuitFam p) (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∀ (n : ℕ) (v : Fin p → ℕ), (∀ i : Fin p, binLen (v i) ≤ n) →
    (F.circ n).evalNat (encodeArgs n v) = f v

/-- Every circuit in `F` is in `FAC⁰` alternating normal form (Section 3.4.1). -/
@[expose] def IsACNormalForm {p : ℕ} (F : LayeredCircuitFam p) : Prop :=
  ∀ n, (F.circ n).IsACNormalForm

/-- Every circuit in `F` is purely `AC⁰` (no `maj` gates). -/
@[expose] def IsPureAC {p : ℕ} (F : LayeredCircuitFam p) : Prop :=
  ∀ n, (F.circ n).IsPureAC

theorem isPureAC_of_isACNormalForm {p : ℕ} {F : LayeredCircuitFam p}
    (h : F.IsACNormalForm) : F.IsPureAC := by
  intro n e a
  have ha := (h n).2 e a
  split_ifs at ha <;> rw [ha] <;> decide

/-- Every circuit in `F` is in `FTC⁰` normal form (Section 3.4.2). -/
@[expose] def IsTCNormalForm {p : ℕ} (F : LayeredCircuitFam p) : Prop :=
  ∀ n, (F.circ n).IsTCNormalForm

/-- `FO(≤, +, ×, BIT)`-uniformity (equivalent to Dlogtime-uniformity, Section 2.2 / Remark 27):
every structural predicate of `F.circ n` — output-width mask, layer-0 gate kinds (`.input pos`,
`.not pos`, `.const true`), gate types at each fixed layer `e < depth`, and edge adjacency between
consecutive layers — is definable by an `ArithFormula` parameterized by `n`. -/
structure IsFOUniform {p : ℕ} (F : LayeredCircuitFam p) : Prop where
  outLt : ∃ φ : ArithFormula 1, ∀ n (a : Fin (F.circ n).width),
    φ.eval n (fun _ ↦ a.1) = decide (a.1 < (F.circ n).outWidth)
  gate0In : ∃ φ : ArithFormula 2, ∀ n (a : Fin (F.circ n).width) (pos : Fin (p * n)),
    φ.eval n ![a.1, pos.1] = decide ((F.circ n).gate0 a = .input pos.1)
  gate0Not : ∃ φ : ArithFormula 2, ∀ n (a : Fin (F.circ n).width) (pos : Fin (p * n)),
    φ.eval n ![a.1, pos.1] = decide ((F.circ n).gate0 a = .not pos.1)
  gate0ConstTrue : ∃ φ : ArithFormula 1, ∀ n (a : Fin (F.circ n).width),
    φ.eval n (fun _ ↦ a.1) = decide ((F.circ n).gate0 a = .const true)
  gateLayerIsAnd : ∀ e : Fin F.depth, ∃ φ : ArithFormula 1, ∀ n (a : Fin (F.circ n).width),
    φ.eval n (fun _ ↦ a.1) =
      decide ((F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ a = .and)
  gateLayerIsOr : ∀ e : Fin F.depth, ∃ φ : ArithFormula 1, ∀ n (a : Fin (F.circ n).width),
    φ.eval n (fun _ ↦ a.1) =
      decide ((F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ a = .or)
  edgeFormula : ∀ e : Fin F.depth, ∃ φ : ArithFormula 2,
    ∀ n (a b : Fin (F.circ n).width),
      φ.eval n ![a.1, b.1] = (F.circ n).edge ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ a b

end LayeredCircuitFam

/-- Query tags for the direct connection language (DCL) of a `LayeredCircuitFam`
(Definition 6, Section 2.2). -/
inductive DCLTag : Type
  | outLt
  | gate0In
  | gate0Not
  | gate0ConstTrue
  | gateLayerAnd
  | gateLayerOr
  | edge
  deriving DecidableEq, Repr

namespace DCLTag

/-- 3-bit integer encoding `0..6` of a `DCLTag`. -/
@[expose] def code : DCLTag → ℕ
  | .outLt => 0
  | .gate0In => 1
  | .gate0Not => 2
  | .gate0ConstTrue => 3
  | .gateLayerAnd => 4
  | .gateLayerOr => 5
  | .edge => 6

theorem code_lt (t : DCLTag) : t.code < 7 := by cases t <;> decide

theorem code_inj {t₁ t₂ : DCLTag} (h : t₁.code = t₂.code) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;> simp_all [code]

end DCLTag

namespace LayeredCircuitFam

/-- Fixed bit-width allocated to the layer index `e` in the DCL input encoding. -/
@[expose] def dclDepthWidth {p : ℕ} (F : LayeredCircuitFam p) : ℕ :=
  binLen F.depth + 1

/-- Bit-width allocated to each node/input index `a, b` in the DCL input encoding at `n`. -/
@[expose] def dclArgWidth {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ) : ℕ :=
  (F.deg + 1) * (binLen n + 2) + binLen p + 2

/-- Length of the binary `(tag, e, a, b)` suffix after `1^n #` in `dclInput`. -/
@[expose] def dclInfoLen {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ) : ℕ :=
  3 + F.dclDepthWidth + 2 * F.dclArgWidth n

theorem lt_two_pow_dclDepthWidth {p : ℕ} (F : LayeredCircuitFam p) {e : ℕ} (he : e ≤ F.depth) :
    e < 2 ^ F.dclDepthWidth := by
  calc e ≤ F.depth := he
    _ < 2 ^ binLen F.depth := lt_two_pow_binLen F.depth
    _ ≤ 2 ^ (binLen F.depth + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem lt_two_pow_dclArgWidth {p : ℕ} (F : LayeredCircuitFam p) {n a : ℕ}
    (ha : a < (n + 2) ^ F.deg + p * n + 1) :
    a < 2 ^ F.dclArgWidth n := by
  have hpow1 : (n + 2) ^ F.deg ≤ 2 ^ (F.deg * (binLen n + 2)) := by
    have hn2 : n + 2 ≤ 2 ^ (binLen n + 2) := by
      have hlt := lt_two_pow_binLen n
      have h2p : 1 ≤ 2 ^ binLen n := Nat.one_le_two_pow
      rw [pow_add, show (2 ^ 2 : ℕ) = 4 by norm_num]
      omega
    have hpow := Nat.pow_le_pow_left hn2 F.deg
    rw [← pow_mul, mul_comm (binLen n + 2) F.deg] at hpow
    exact hpow
  have hpow2 : p * n < 2 ^ (binLen p + binLen n + 1) := by
    by_cases hp0 : p = 0
    · rw [hp0]; simp
    · have hp : p < 2 ^ binLen p := lt_two_pow_binLen p
      have hn : n < 2 ^ binLen n := lt_two_pow_binLen n
      have hmul : p * n < 2 ^ binLen p * 2 ^ binLen n :=
        Nat.mul_lt_mul_of_lt_of_lt hp hn
      rw [← pow_add] at hmul
      calc p * n < 2 ^ (binLen p + binLen n) := hmul
        _ ≤ 2 ^ (binLen p + binLen n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsum : a < 2 ^ (F.deg * (binLen n + 2)) + 2 ^ (binLen p + binLen n + 1) := by omega
  have hexp1 : F.deg * (binLen n + 2) < F.dclArgWidth n := by
    dsimp [dclArgWidth]; nlinarith
  have hexp2 : binLen p + binLen n + 1 < F.dclArgWidth n := by
    dsimp [dclArgWidth]
    have h1 : binLen n + 2 ≤ (F.deg + 1) * (binLen n + 2) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  have hp1 : 2 ^ (F.deg * (binLen n + 2)) ≤ 2 ^ (F.dclArgWidth n - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : 2 ^ (binLen p + binLen n + 1) ≤ 2 ^ (F.dclArgWidth n - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ F.dclArgWidth n := by dsimp [dclArgWidth]; omega
  calc a < 2 ^ (F.deg * (binLen n + 2)) + 2 ^ (binLen p + binLen n + 1) := hsum
    _ ≤ 2 ^ (F.dclArgWidth n - 1) + 2 ^ (F.dclArgWidth n - 1) := Nat.add_le_add hp1 hp2
    _ = 2 ^ F.dclArgWidth n := by
      have : F.dclArgWidth n = (F.dclArgWidth n - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      omega

/-- Direct connection predicate `DCL(F)` evaluated on `(n, tag, e, a, b)` (Definition 6). -/
@[expose] def dclPred {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ) (tag : DCLTag)
    (e a b : ℕ) : Bool :=
  match tag with
  | .outLt => decide (a < (F.circ n).width ∧ a < (F.circ n).outWidth)
  | .gate0In =>
      if h : a < (F.circ n).width then
        decide (b < p * n ∧ (F.circ n).gate0 ⟨a, h⟩ = .input b)
      else false
  | .gate0Not =>
      if h : a < (F.circ n).width then
        decide (b < p * n ∧ (F.circ n).gate0 ⟨a, h⟩ = .not b)
      else false
  | .gate0ConstTrue =>
      if h : a < (F.circ n).width then
        decide ((F.circ n).gate0 ⟨a, h⟩ = .const true)
      else false
  | .gateLayerAnd =>
      if he : e < F.depth then
        if ha : a < (F.circ n).width then
          decide ((F.circ n).gateLayer ⟨e, (F.hdepth n).symm ▸ he⟩ ⟨a, ha⟩ = .and)
        else false
      else false
  | .gateLayerOr =>
      if he : e < F.depth then
        if ha : a < (F.circ n).width then
          decide ((F.circ n).gateLayer ⟨e, (F.hdepth n).symm ▸ he⟩ ⟨a, ha⟩ = .or)
        else false
      else false
  | .edge =>
      if he : e < F.depth then
        if ha : a < (F.circ n).width then
          if hb : b < (F.circ n).width then
            (F.circ n).edge ⟨e, (F.hdepth n).symm ▸ he⟩ ⟨a, ha⟩ ⟨b, hb⟩
          else false
        else false
      else false

/-- Input tape encoding `(1^n, tag, e, a, b)` for a random-access TM deciding the direct
connection language of `F`: `1^n` on `0..n-1`, `.sep` (`#`) at `n`, followed by LSB-first
binary blocks for `tag` (`3` bits), `e` (`dclDepthWidth` bits), `a` (`dclArgWidth n` bits),
and `b` (`dclArgWidth n` bits), with `.blank` everywhere else. -/
@[expose] def dclInput {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ) (tag : DCLTag)
    (e a b : ℕ) (addr : ℕ) : RATMSym :=
  if addr < n then .one
  else if addr = n then .sep
  else
    let off := addr - (n + 1)
    let wE := F.dclDepthWidth
    let wA := F.dclArgWidth n
    if off < 3 then
      if bitOf tag.code off = 1 then .one else .zero
    else if off < 3 + wE then
      if bitOf e (off - 3) = 1 then .one else .zero
    else if off < 3 + wE + wA then
      if bitOf a (off - (3 + wE)) = 1 then .one else .zero
    else if off < 3 + wE + 2 * wA then
      if bitOf b (off - (3 + wE + wA)) = 1 then .one else .zero
    else .blank

theorem dclInput_ne_blank_iff {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ) (tag : DCLTag)
    (e a b addr : ℕ) :
    F.dclInput n tag e a b addr ≠ .blank ↔ addr < n + 1 + F.dclInfoLen n := by
  rcases F with ⟨depth, deg, circ, hdepth, hwidth⟩
  dsimp only [dclInput, dclInfoLen]
  split_ifs <;> simp <;> omega

theorem dclInput_eq_sep_iff {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ) (tag : DCLTag)
    (e a b addr : ℕ) :
    F.dclInput n tag e a b addr = .sep ↔ addr = n := by
  rcases F with ⟨depth, deg, circ, hdepth, hwidth⟩
  dsimp only [dclInput]
  split_ifs <;> simp <;> omega

/-- Valid query indices `(e, a, b)` for `dclPred F n tag e a b`: `a` is a gate index
`< (F.circ n).width`, `e < F.depth` for internal-layer queries, `b < p * n` for layer-0 input
queries, `b < (F.circ n).width` for edge queries, and `b = 0` for unary queries. Matches the
finite domain of `IsFOUniform`. -/
@[expose] def dclValid {p : ℕ} (F : LayeredCircuitFam p) (n : ℕ) (tag : DCLTag)
    (e a b : ℕ) : Prop :=
  match tag with
  | .outLt => a < (F.circ n).width ∧ b = 0
  | .gate0In => a < (F.circ n).width ∧ b < p * n
  | .gate0Not => a < (F.circ n).width ∧ b < p * n
  | .gate0ConstTrue => a < (F.circ n).width ∧ b = 0
  | .gateLayerAnd => e < F.depth ∧ a < (F.circ n).width ∧ b = 0
  | .gateLayerOr => e < F.depth ∧ a < (F.circ n).width ∧ b = 0
  | .edge => e < F.depth ∧ a < (F.circ n).width ∧ b < (F.circ n).width

/-- Dlogtime-uniformity (Section 2.2, Definition 6): there exists a deterministic random-access
Turing machine deciding the direct connection language `dclPred F` on `dclInput F n tag e a b`
in time `c * (binLen n + 1)` uniformly over all `n`, `tag`, and valid query indices
`F.dclValid n tag e a b`. -/
@[expose] def IsDlogtimeUniform {p : ℕ} (F : LayeredCircuitFam p) : Prop :=
  ∃ (k : ℕ) (M : RandomAccessTM k) (c : ℕ),
    ∀ (n : ℕ) (tag : DCLTag) (e a b : ℕ),
      F.dclValid n tag e a b →
      M.DecidesIn (F.dclInput n tag e a b) (c * (binLen n + 1)) (F.dclPred n tag e a b)

end LayeredCircuitFam

/-- Non-uniform `FAC⁰`: functions computed by polynomial-size, constant-depth `AC⁰` circuit
families (Section 3.4.1). -/
@[expose] def InNonUniformFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ F : LayeredCircuitFam p, F.IsPureAC ∧ F.Computes f

/-- Non-uniform `FTC⁰`: functions computed by polynomial-size, constant-depth `TC⁰` circuit
families with `MAJ` gates (Section 3.4.2). -/
@[expose] def InNonUniformFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ F : LayeredCircuitFam p, F.Computes f

/-- Dlogtime-uniform `FAC⁰` (Section 2.2, Definition 6). -/
@[expose] def InFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ F : LayeredCircuitFam p, F.IsPureAC ∧ F.IsDlogtimeUniform ∧ F.Computes f

/-- Dlogtime-uniform `FTC⁰` (Section 2.2, Definition 6). -/
@[expose] def InFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ F : LayeredCircuitFam p, F.IsDlogtimeUniform ∧ F.Computes f

/-- `FO(≤, +, ×, BIT)`-uniform `FAC⁰` (shown equivalent to `InFAC0` by
Barrington–Immerman–Straubing 1990). -/
@[expose] def InFOUniformFAC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ F : LayeredCircuitFam p, F.IsPureAC ∧ F.IsFOUniform ∧ F.Computes f

/-- `FO(≤, +, ×, BIT)`-uniform `FTC⁰` (shown equivalent to `InFTC0` by
Barrington–Immerman–Straubing 1990). -/
@[expose] def InFOUniformFTC0 {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ F : LayeredCircuitFam p, F.IsFOUniform ∧ F.Computes f

theorem inNonUniformFAC0_of_inFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFAC0 f) :
    InNonUniformFAC0 f :=
  let ⟨F, hAC, _, hC⟩ := hf; ⟨F, hAC, hC⟩

theorem inNonUniformFTC0_of_inFTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFTC0 f) :
    InNonUniformFTC0 f :=
  let ⟨F, _, hC⟩ := hf; ⟨F, hC⟩

theorem inFTC0_of_inFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFAC0 f) : InFTC0 f :=
  let ⟨F, _, hU, hC⟩ := hf; ⟨F, hU, hC⟩

theorem inNonUniformFAC0_of_inFOUniformFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : InFOUniformFAC0 f) : InNonUniformFAC0 f :=
  let ⟨F, hAC, _, hC⟩ := hf; ⟨F, hAC, hC⟩

theorem inNonUniformFTC0_of_inFOUniformFTC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : InFOUniformFTC0 f) : InNonUniformFTC0 f :=
  let ⟨F, _, hC⟩ := hf; ⟨F, hC⟩

theorem inFOUniformFTC0_of_inFOUniformFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : InFOUniformFAC0 f) : InFOUniformFTC0 f :=
  let ⟨F, _, hU, hC⟩ := hf; ⟨F, hU, hC⟩

theorem inNonUniformFTC0_of_inNonUniformFAC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : InNonUniformFAC0 f) : InNonUniformFTC0 f :=
  let ⟨F, _, hC⟩ := hf; ⟨F, hC⟩

/-! ### Bridge to `Cslib.Circuits.Boolean.AC0` and Unconditional Separation `bcount ∉ FAC⁰` -/

/-- Any unary function `f` in non-uniform `FAC⁰` induces a language in
`Cslib.Circuits.Boolean.AC0` via its `bit`-th output bit on `n`-bit inputs. -/
theorem bitSlice_mem_AC0_of_inNonUniformFAC0 {f : (Fin 1 → ℕ) → ℕ}
    (hf : InNonUniformFAC0 f) (bit : ℕ) :
    Language.ofSlices (fun n (x : Cslib.BitString n) ↦
      decide (bitOf (f (fun _ ↦ natOfBits x)) bit = 1)) ∈ Cslib.Circuits.Boolean.AC0 := by
  obtain ⟨F, hAC, hcomp⟩ := hf
  rw [Cslib.Circuits.Boolean.AC0, Cslib.Circuits.Boolean.ConstDepth.mem_iff]
  refine ⟨F.depth + 1, fun n ↦ (F.depth + 1) * (n + 2) ^ F.deg + 1, ?_, fun n ↦ ?_⟩
  · have hpoly_id : Cslib.PolynomiallyBounded (fun n : ℕ ↦ n) := Cslib.PolynomiallyBounded.id
    have hpoly_c : Cslib.PolynomiallyBounded (fun _ : ℕ ↦ 2) := Cslib.PolynomiallyBounded.const 2
    have hpoly_pow : Cslib.PolynomiallyBounded (fun n : ℕ ↦ (n + 2) ^ F.deg) :=
      (hpoly_id.add hpoly_c).pow F.deg
    exact ((Cslib.PolynomiallyBounded.const (F.depth + 1)).mul hpoly_pow).add
      (Cslib.PolynomiallyBounded.const 1)
  · let C0 := (F.circ n).toCslibACCircuit bit
    let C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n 1 :=
      C0.mapInputs (fun i : Fin (1 * n) ↦ ⟨i.1, by simpa using i.2⟩)
    refine ⟨C, ?_, ?_, ?_⟩
    · intro x
      funext o
      rw [Language.slice_ofSlices, Cslib.Circuits.single_apply]
      dsimp only [C]
      rw [Cslib.Circuits.Circuit.eval_mapInputs]
      dsimp only [C0]
      rw [LayeredCircuit.toCslibACCircuit_eval _ (hAC n)]
      have harg : (x ∘ fun i : Fin (1 * n) ↦ (⟨i.1, by simpa using i.2⟩ : Fin n)) =
          encodeArgs n (fun _ ↦ natOfBits x) := by
        funext i
        have hi : i.1 < n := by simpa using i.2
        have h1 : i = ⟨(0 : Fin 1).1 * n + (⟨i.1, hi⟩ : Fin n).1, by simp [hi]⟩ := by
          ext; simp
        conv_rhs => rw [h1]
        rw [encodeArgs_apply, bitOf_natOfBits]
        simp only [Function.comp_apply, hi, ↓reduceDIte]
        cases x ⟨i.1, hi⟩ <;> rfl
      rw [harg]
      have hbit := LayeredCircuit.evalOutBit_eq_bitOf_evalNat (F.circ n)
        (encodeArgs n (fun _ ↦ natOfBits x)) bit
      have heval := hcomp n (fun _ ↦ natOfBits x) (fun _ ↦ binLen_natOfBits_le x)
      rw [heval] at hbit
      cases hb : (F.circ n).evalOutBit (encodeArgs n (fun _ ↦ natOfBits x)) bit <;>
        simp [hb] at hbit <;> simp [← hbit]
    · have hdepth_eq : C.depth = C0.depth := by
        dsimp only [C, Cslib.Circuits.Circuit.depth, Cslib.Circuits.Circuit.outputDepths]
        have hwd : ∀ {g : ℕ}
            (p : Cslib.Circuits.Program Cslib.Circuits.Boolean.Unbounded.signature (1 * n) g)
            (w : Cslib.Circuits.Wire (1 * n) g),
            (p.mapInputs (fun i : Fin (1 * n) ↦ (⟨i.1, by simpa using i.2⟩ : Fin n))).wireDepths
              (w.mapInputs (fun i : Fin (1 * n) ↦ (⟨i.1, by simpa using i.2⟩ : Fin n))) =
              p.wireDepths w := by
          intro g p
          induction p with
          | empty =>
            intro w; cases w with | input _ => rfl | gate j => exact j.elim0
          | gate q line ih =>
            intro w
            induction w using Cslib.Circuits.Wire.lastCases with
            | last =>
              simp only [Cslib.Circuits.Program.mapInputs_gate, Cslib.Circuits.Wire.mapInputs_gate,
                Cslib.Circuits.Program.wireDepths_gateWire,
                Cslib.Circuits.Program.depths_gate_last, Cslib.Circuits.Line.depth,
                Cslib.Circuits.Line.mapInputs_op, Cslib.Circuits.Line.mapInputs_wires,
                Function.comp_apply]
              congr 1
              have hfold : ∀ {m : ℕ} (f₁ f₂ : Fin m → ℕ) (init : ℕ),
                  (∀ k, f₁ k = f₂ k) →
                  Fin.foldl m (fun acc k ↦ max acc (f₁ k)) init =
                    Fin.foldl m (fun acc k ↦ max acc (f₂ k)) init := by
                intro m f₁ f₂ init hf
                induction m generalizing init with
                | zero => rfl
                | succ m ihm =>
                  rw [Fin.foldl_succ, Fin.foldl_succ, hf 0]
                  exact ihm _ _ _ (fun k ↦ hf k.succ)
              exact hfold _ _ 0 (fun k ↦ ih (line.wires k))
            | castSucc w' =>
              have hm : w'.castSucc.mapInputs (fun i : Fin (1 * n) ↦
                    (⟨i.1, by simpa using i.2⟩ : Fin n)) =
                  (w'.mapInputs (fun i : Fin (1 * n) ↦
                    (⟨i.1, by simpa using i.2⟩ : Fin n))).castSucc := by
                cases w' <;> rfl
              rw [Cslib.Circuits.Program.mapInputs_gate, hm,
                Cslib.Circuits.Program.wireDepths_gate_castSucc,
                Cslib.Circuits.Program.wireDepths_gate_castSucc]
              exact ih w'
        congr 1; funext acc k
        simp only [Function.comp_apply, Cslib.Circuits.Circuit.mapInputs_program,
          Cslib.Circuits.Circuit.mapInputs_outputs]
        rw [hwd]
      rw [hdepth_eq]
      calc C0.depth ≤ (F.circ n).depth + 1 := LayeredCircuit.toCslibACCircuit_depth_le _ (hAC n) bit
        _ = F.depth + 1 := by rw [F.hdepth n]
    · dsimp only [C, C0, Cslib.Circuits.Circuit.mapInputs_size, LayeredCircuit.toCslibACCircuit]
      rw [F.hdepth n, F.hwidth n]

/-- **Unconditional separation (Example 24)**: `bcount` is not computable by any non-uniform
`FAC⁰` circuit family (via Håstad's parity lower bound
`Cslib.Circuits.Boolean.parity_notMem_AC0`). -/
theorem bcount_not_inNonUniformFAC0 :
    ¬ InNonUniformFAC0 (fun v : Fin 1 → ℕ ↦ bcount (v 0)) := by
  intro hf
  have hmem := bitSlice_mem_AC0_of_inNonUniformFAC0 hf 0
  have heq : Language.ofSlices (fun n (x : Cslib.BitString n) ↦
        decide (bitOf (bcount (natOfBits x)) 0 = 1)) =
      Language.ofSlices Cslib.parity := by
    congr 1; funext n x
    rw [bitOf_eq_div_mod, pow_zero, Nat.div_one, bcount_natOfBits]
    rfl
  rw [heq] at hmem
  exact Cslib.Circuits.Boolean.parity_notMem_AC0 hmem

/-- **Unconditional separation (Example 24)**: `bcount ∉ FAC⁰`. -/
theorem bcount_not_inFAC0 :
    ¬ InFAC0 (fun v : Fin 1 → ℕ ↦ bcount (v 0)) :=
  fun h ↦ bcount_not_inNonUniformFAC0 (inNonUniformFAC0_of_inFAC0 h)

end Papers.lipics_mfcs_2024_10

