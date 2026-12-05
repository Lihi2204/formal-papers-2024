module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Lewis, Paolo Zuliani, Sadegh
   Soudjani, "Automated Verification of Silq Quantum Programs using SMT Solvers",
   arXiv:2406.03119, https://arxiv.org/abs/2406.03119, DOI:
   https://doi.org/10.1109/QSW62656.2024.00027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `SilSpeq` Specification Language and Measurement Flags

This module formalizes Section 4.2 of Marco Lewis, Paolo Zuliani, and Sadegh Soudjani,
*Automated Verification of Silq Quantum Programs using SMT Solvers* (`arXiv:2406.03119`):
- Types and variable declarations (`main.tex:487-499`): `{0,1}^n`, `ℕ`, and function types.
- Arithmetic (`α`) and logical (`l`) expression grammars (`main.tex:501-510`) with derived
  connectives and bounded sums `SUM[x](f)` (`main.tex:729, 739`).
- Measurement flags `rand`, `cert`, and `whp(x)` (`main.tex:512-531`), their Born-rule
  semantics on `EuclideanSpace ℂ ι` via `Cslib.Quantum.measureProb`, hierarchy and uniqueness
  properties, and the formalization-note counterexample showing that the literal strict
  inequality `>` in `main.tex:528` conflicts with `cert = whp(1)` (`main.tex:529`).
- Concrete `SilSpeq` examples from Figure 5 (`main.tex:566-614`): `unfair_coin[whp(0.75)]`,
  `multiple_5[rand]`, and `always_1[cert]`, together with non-vacuous quantum-state witnesses.

## Main definitions

* `Papers.arxiv_2406_03119.SilSpeqType`: `SilSpeq` type grammar (`main.tex:492`).
* `Papers.arxiv_2406_03119.SilSpeqArith`, `Papers.arxiv_2406_03119.SilSpeqLogic`:
  arithmetic and logical expression grammars (`main.tex:504-508`) and evaluators.
* `Papers.arxiv_2406_03119.MeasFlag`: measurement flags `rand`, `cert`, `whp x`.
* `Papers.arxiv_2406_03119.MeasFlag.Satisfies`: repaired non-strict Born-probability
  admissibility predicate (`0 < |ψ_b|² ∧ x ≤ |ψ_b|²` for `whp x`).
* `Papers.arxiv_2406_03119.MeasFlag.SatisfiesStrict`: literal strict `>` interpretation
  of `whp x` (`main.tex:528`).
* `Papers.arxiv_2406_03119.SilSpeqSpec`: bundled pre/post/flag specification.

## Main results

* `Papers.arxiv_2406_03119.MeasFlag.satisfies_cert_iff_exists_phase`: `cert` holds at `b`
  iff `ψ = β • |b⟩` for some unit complex phase `β` (`main.tex:519`).
* `Papers.arxiv_2406_03119.MeasFlag.satisfies_cert_iff_whp_one`: `cert = whp(1)` on unit
  states under non-strict `Satisfies` (`main.tex:529`).
* `Papers.arxiv_2406_03119.MeasFlag.not_satisfiesStrict_whp_one`: counterexample proving
  that under literal strict `>` (`main.tex:528`), no unit state satisfies `whp(1)`.
* `Papers.arxiv_2406_03119.MeasFlag.unique_of_satisfies_whp_gt_half`: any threshold
  `x > 1/2` admits at most one measurement outcome on a unit state.
* `Papers.arxiv_2406_03119.unfairCoin_witness`, `Papers.arxiv_2406_03119.multiple5_witness`,
  `Papers.arxiv_2406_03119.always1_witness`: concrete quantum witnesses for Figure 5.
-/

public section

namespace Papers.arxiv_2406_03119

open Cslib.Quantum Cslib.BitString Finset

universe u v

/-! ### `SilSpeq` Types and Expressions (`main.tex:487-510`) -/

/-- **Section 4.2.1 (`main.tex:490-494, 726`):**
The type grammar of `SilSpeq`: fixed-width bit vectors `{0,1}^n`, natural numbers `ℕ`
(used e.g. for `define y : N` in Figure 7), and function types `t₁ → t₂`. -/
inductive SilSpeqType where
  /-- Fixed-width bit vector `{0,1}^n`. -/
  | bitVec (n : ℕ)
  /-- Natural number type `N`. -/
  | nat
  /-- Function type `dom → cod`. -/
  | arrow (dom cod : SilSpeqType)
  deriving DecidableEq, Repr

/-- **Section 4.2.2 (`main.tex:504-505`):**
`SilSpeq` arithmetic expressions `α ::= m ∈ ℤ | var | f(α₁) | α₁ * α₂ | α₁ + α₂ | α₁^{α₂}`. -/
inductive SilSpeqArith (Var : Type u) (Fn : Type v) where
  /-- Integer literal `m ∈ ℤ`. -/
  | intLit (m : ℤ)
  /-- Defined variable `var`. -/
  | var (x : Var)
  /-- Defined function application `f(α₁)`. -/
  | fnApp (f : Fn) (arg : SilSpeqArith Var Fn)
  /-- Multiplication `α₁ * α₂`. -/
  | mul (lhs rhs : SilSpeqArith Var Fn)
  /-- Addition `α₁ + α₂`. -/
  | add (lhs rhs : SilSpeqArith Var Fn)
  /-- Exponentiation `α₁^{α₂}` (for nonnegative integer exponents). -/
  | pow (base exp : SilSpeqArith Var Fn)
  deriving DecidableEq, Repr

namespace SilSpeqArith

variable {Var : Type u} {Fn : Type v}

/-- Evaluate a `SilSpeq` arithmetic expression in `ℤ` under variable store `vEnv` and
function interpretation `fEnv`. -/
def eval (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ) : SilSpeqArith Var Fn → ℤ
  | .intLit m => m
  | .var x => vEnv x
  | .fnApp f a => fEnv f (a.eval vEnv fEnv)
  | .mul a b => a.eval vEnv fEnv * b.eval vEnv fEnv
  | .add a b => a.eval vEnv fEnv + b.eval vEnv fEnv
  | .pow a b => a.eval vEnv fEnv ^ (b.eval vEnv fEnv).toNat

@[simp] theorem eval_intLit (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ) (m : ℤ) :
    (SilSpeqArith.intLit m : SilSpeqArith Var Fn).eval vEnv fEnv = m := by
  rfl

@[simp] theorem eval_var (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ) (x : Var) :
    (SilSpeqArith.var x : SilSpeqArith Var Fn).eval vEnv fEnv = vEnv x := by
  rfl

@[simp] theorem eval_add (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (a b : SilSpeqArith Var Fn) :
    (SilSpeqArith.add a b).eval vEnv fEnv = a.eval vEnv fEnv + b.eval vEnv fEnv := by
  rfl

@[simp] theorem eval_mul (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (a b : SilSpeqArith Var Fn) :
    (SilSpeqArith.mul a b).eval vEnv fEnv = a.eval vEnv fEnv * b.eval vEnv fEnv := by
  rfl

/-- Derived arithmetic subtraction `a - b = a + (-1) * b` (`main.tex:510`). -/
def sub (a b : SilSpeqArith Var Fn) : SilSpeqArith Var Fn :=
  .add a (.mul (.intLit (-1)) b)

theorem eval_sub (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ) (a b : SilSpeqArith Var Fn) :
    (a.sub b).eval vEnv fEnv = a.eval vEnv fEnv - b.eval vEnv fEnv := by
  simp only [sub, eval]
  ring

/-- Bounded sum `SUM[x](f) = ∑_{k=0}^{N-1} f(k)` encoded as an iterated `SilSpeq` addition
(`main.tex:729, 739`). -/
def sumRange (f : Fn) : ℕ → SilSpeqArith Var Fn
  | 0 => .intLit 0
  | k + 1 => .add (sumRange f k) (.fnApp f (.intLit k))

theorem eval_sumRange (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ) (f : Fn) (N : ℕ) :
    (sumRange (Var := Var) f N).eval vEnv fEnv = ∑ k : Fin N, fEnv f k := by
  induction N with
  | zero =>
    simp [sumRange]
  | succ k ih =>
    simp only [sumRange, eval, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih]

end SilSpeqArith

/-- **Section 4.2.2 (`main.tex:506`):**
`SilSpeq` logical expressions `l ::= ff | α₁ = α₂ | α₁ < α₂ | ¬l₁ | l₁ & l₂ | @var. l`,
with universal quantification ranging over fixed-width bit vectors `{0,1}^n`. -/
inductive SilSpeqLogic (Var : Type u) (Fn : Type v) where
  /-- Falsity `ff` (`⊥`). -/
  | ff
  /-- Arithmetic equality `α₁ = α₂`. -/
  | eq (lhs rhs : SilSpeqArith Var Fn)
  /-- Strict arithmetic inequality `α₁ < α₂`. -/
  | lt (lhs rhs : SilSpeqArith Var Fn)
  /-- Logical negation `¬l₁`. -/
  | not (body : SilSpeqLogic Var Fn)
  /-- Logical conjunction `l₁ & l₂`. -/
  | and (lhs rhs : SilSpeqLogic Var Fn)
  /-- Universal quantifier `@x ∈ {0,1}^n. body`. -/
  | forallBitVec (x : Var) (width : ℕ) (body : SilSpeqLogic Var Fn)
  deriving DecidableEq, Repr

namespace SilSpeqLogic

variable {Var : Type u} {Fn : Type v}

/-- Evaluate a `SilSpeq` logical expression in `Prop`. -/
def eval [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ) :
    SilSpeqLogic Var Fn → Prop
  | .ff => False
  | .eq a b => a.eval vEnv fEnv = b.eval vEnv fEnv
  | .lt a b => a.eval vEnv fEnv < b.eval vEnv fEnv
  | .not l => ¬ l.eval vEnv fEnv
  | .and l₁ l₂ => l₁.eval vEnv fEnv ∧ l₂.eval vEnv fEnv
  | .forallBitVec x n body =>
      ∀ k : Fin (2 ^ n), body.eval (Function.update vEnv x k) fEnv

@[simp] theorem eval_eq [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (a b : SilSpeqArith Var Fn) :
    (SilSpeqLogic.eq a b).eval vEnv fEnv ↔ a.eval vEnv fEnv = b.eval vEnv fEnv := by
  rfl

@[simp] theorem eval_and [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (l₁ l₂ : SilSpeqLogic Var Fn) :
    (SilSpeqLogic.and l₁ l₂).eval vEnv fEnv ↔ l₁.eval vEnv fEnv ∧ l₂.eval vEnv fEnv := by
  rfl

@[simp] theorem eval_not [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (l : SilSpeqLogic Var Fn) :
    (SilSpeqLogic.not l).eval vEnv fEnv ↔ ¬ l.eval vEnv fEnv := by
  rfl

/-- Derived truth `⊤ := ¬ff` (`main.tex:510`). -/
def tt : SilSpeqLogic Var Fn := .not .ff

/-- Derived disjunction `l₁ ∨ l₂ := ¬(¬l₁ ∧ ¬l₂)` (`main.tex:510`). -/
def or (l₁ l₂ : SilSpeqLogic Var Fn) : SilSpeqLogic Var Fn :=
  .not (.and (.not l₁) (.not l₂))

/-- Derived implication `l₁ → l₂ := ¬l₁ ∨ l₂` (`main.tex:510`). -/
def imp (l₁ l₂ : SilSpeqLogic Var Fn) : SilSpeqLogic Var Fn :=
  or (.not l₁) l₂

/-- Derived inequality `a ≠ b := ¬(a = b)` (`main.tex:510`). -/
def ne (a b : SilSpeqArith Var Fn) : SilSpeqLogic Var Fn :=
  .not (.eq a b)

/-- Derived non-strict inequality `a ≤ b := ¬(b < a)` (`main.tex:510`). -/
def le (a b : SilSpeqArith Var Fn) : SilSpeqLogic Var Fn :=
  .not (.lt b a)

/-- Derived strict greater-than `a > b := b < a` (`main.tex:510`). -/
def gt (a b : SilSpeqArith Var Fn) : SilSpeqLogic Var Fn :=
  .lt b a

/-- Derived existential quantifier `∃ x ∈ {0,1}^n, body` (`main.tex:510`). -/
def existsBitVec (x : Var) (n : ℕ) (body : SilSpeqLogic Var Fn) : SilSpeqLogic Var Fn :=
  .not (.forallBitVec x n (.not body))

theorem eval_tt [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ) :
    (tt : SilSpeqLogic Var Fn).eval vEnv fEnv ↔ True := by
  simp [tt, eval]

theorem eval_or [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (l₁ l₂ : SilSpeqLogic Var Fn) :
    (l₁.or l₂).eval vEnv fEnv ↔ l₁.eval vEnv fEnv ∨ l₂.eval vEnv fEnv := by
  classical
  simp only [or, eval]
  tauto

theorem eval_imp [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (l₁ l₂ : SilSpeqLogic Var Fn) :
    (l₁.imp l₂).eval vEnv fEnv ↔ (l₁.eval vEnv fEnv → l₂.eval vEnv fEnv) := by
  classical
  simp only [imp, eval_or, eval]
  tauto

theorem eval_le [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (a b : SilSpeqArith Var Fn) :
    (le a b).eval vEnv fEnv ↔ a.eval vEnv fEnv ≤ b.eval vEnv fEnv := by
  simp only [le, eval, not_lt]

theorem eval_ne [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (a b : SilSpeqArith Var Fn) :
    (ne a b).eval vEnv fEnv ↔ a.eval vEnv fEnv ≠ b.eval vEnv fEnv := by
  simp only [ne, eval]

theorem eval_existsBitVec [DecidableEq Var] (vEnv : Var → ℤ) (fEnv : Fn → ℤ → ℤ)
    (x : Var) (n : ℕ) (body : SilSpeqLogic Var Fn) :
    (existsBitVec x n body).eval vEnv fEnv ↔
      ∃ k : Fin (2 ^ n), body.eval (Function.update vEnv x k) fEnv := by
  simp only [existsBitVec, eval, not_forall, not_not]

end SilSpeqLogic

/-! ### Measurement Flags (`main.tex:512-531`) -/

/-- **Section 4.2.3 (`main.tex:524-530`):**
The `SilSpeq` measurement flags controlling which measurement outcomes are considered valid
program behaviors. -/
inductive MeasFlag where
  /-- Any measurement outcome with strictly positive probability (`rand`). -/
  | rand
  /-- Only a measurement outcome occurring with probability `1` (`cert`). -/
  | cert
  /-- Only measurement outcomes occurring with probability at least `threshold` (`whp(x)`). -/
  | whp (threshold : ℝ)

namespace MeasFlag

/-- Default shorthand `whp := whp(0.5)` (`main.tex:529`). -/
noncomputable def whpDefault : MeasFlag := .whp (1 / 2)

/-- **Repaired non-strict Born-probability admissibility semantics** of a `SilSpeq`
measurement flag on a state `ψ : EuclideanSpace ℂ ι` and outcome `b : ι`.
For `whp x`, requiring `0 < |ψ_b|² ∧ x ≤ |ψ_b|²` reconciles `cert = whp(1)` (`main.tex:529`),
`unfair_coin[whp(0.75)]` ("at least 75%", `main.tex:579`), and `ghz[whp(0.5)]`
("with 50% probability", `main.tex:671, 699`), while excluding zero-probability outcomes. -/
def Satisfies {ι : Type*} (flag : MeasFlag) (ψ : EuclideanSpace ℂ ι) (b : ι) : Prop :=
  match flag with
  | .rand => 0 < ‖ψ.ofLp b‖ ^ 2
  | .cert => ‖ψ.ofLp b‖ ^ 2 = 1
  | .whp x => 0 < ‖ψ.ofLp b‖ ^ 2 ∧ x ≤ ‖ψ.ofLp b‖ ^ 2

/-- **Literal strict-inequality wording (`main.tex:528`)** for `whp(x)` ("probability greater
than `x`"), retained to formalize the counterexample in `## Formalization Notes`. -/
def SatisfiesStrict {ι : Type*} (flag : MeasFlag) (ψ : EuclideanSpace ℂ ι) (b : ι) : Prop :=
  match flag with
  | .rand => 0 < ‖ψ.ofLp b‖ ^ 2
  | .cert => ‖ψ.ofLp b‖ ^ 2 = 1
  | .whp x => x < ‖ψ.ofLp b‖ ^ 2

theorem satisfies_rand_iff {ι : Type*} (ψ : EuclideanSpace ℂ ι) (b : ι) :
    MeasFlag.rand.Satisfies ψ b ↔ 0 < ‖ψ.ofLp b‖ ^ 2 := by
  rfl

theorem satisfies_cert_iff {ι : Type*} (ψ : EuclideanSpace ℂ ι) (b : ι) :
    MeasFlag.cert.Satisfies ψ b ↔ ‖ψ.ofLp b‖ ^ 2 = 1 := by
  rfl

theorem satisfies_whp_iff {ι : Type*} (x : ℝ) (ψ : EuclideanSpace ℂ ι) (b : ι) :
    (MeasFlag.whp x).Satisfies ψ b ↔ 0 < ‖ψ.ofLp b‖ ^ 2 ∧ x ≤ ‖ψ.ofLp b‖ ^ 2 := by
  rfl

theorem satisfiesStrict_whp_iff {ι : Type*} (x : ℝ) (ψ : EuclideanSpace ℂ ι) (b : ι) :
    (MeasFlag.whp x).SatisfiesStrict ψ b ↔ x < ‖ψ.ofLp b‖ ^ 2 := by
  rfl

section Properties

variable {ι : Type*}

/-- Every outcome probability of a unit state is at most `1`. -/
theorem norm_sq_le_one [Fintype ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (b : ι) :
    ‖ψ.ofLp b‖ ^ 2 ≤ 1 := by
  have hle := measureProb_le_measureProb_univ ψ {b}
  rw [measureProb_univ, hψ, one_pow] at hle
  simpa [measureProb] using hle

/-- **Formalization note counterexample (`main.tex:528-529`):**
Under the literal strict inequality `>` for `whp(x)`, NO unit state `ψ` and outcome `b`
can satisfy `whp(1)`, whereas every basis state `|b⟩` satisfies `cert`. Hence `cert = whp(1)`
(`main.tex:529`) fails under strict `>`. -/
theorem not_satisfiesStrict_whp_one [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (b : ι) :
    ¬ (MeasFlag.whp 1).SatisfiesStrict ψ b := by
  intro hlt
  have hle := norm_sq_le_one hψ b
  exact not_lt_of_ge hle hlt

/-- Every computational basis state `|b⟩` satisfies `cert` (under both semantics). -/
theorem satisfiesStrict_cert_ket [DecidableEq ι] (b : ι) :
    MeasFlag.cert.SatisfiesStrict (ket b) b := by
  simp [SatisfiesStrict, ket_apply]

/-- **Section 4.2.3 (`main.tex:519`):**
On a unit state `ψ`, outcome `b` satisfies `cert` if and only if `ψ = β • |b⟩` for a unit
complex phase `β` (`|β| = 1`). -/
theorem satisfies_cert_iff_exists_phase [Fintype ι] [DecidableEq ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (b : ι) :
    MeasFlag.cert.Satisfies ψ b ↔ ∃ β : ℂ, ‖β‖ = 1 ∧ ψ = β • ket b := by
  constructor
  · intro hcert
    refine ⟨ψ.ofLp b, ?_, ?_⟩
    · have hsq : ‖ψ.ofLp b‖ ^ 2 = 1 := hcert
      have hnn : 0 ≤ ‖ψ.ofLp b‖ := norm_nonneg _
      nlinarith
    · have hprob : measureProb ψ {b} = 1 := by
        simpa [measureProb] using (show ‖ψ.ofLp b‖ ^ 2 = 1 from hcert)
      ext y
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      by_cases hy : y = b
      · subst hy; simp
      · have hzero := ofLp_eq_zero_of_measureProb_eq_one hψ hprob (y := y) (by simp [hy])
        simp [hy, hzero]
  · rintro ⟨β, hβ, rfl⟩
    simp [Satisfies, ket_apply, hβ]

/-- **Section 4.2.3 (`main.tex:529`):**
On any unit state `ψ`, `cert` and `whp(1)` coincide under non-strict `Satisfies`. -/
theorem satisfies_cert_iff_whp_one [Fintype ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (b : ι) :
    MeasFlag.cert.Satisfies ψ b ↔ (MeasFlag.whp 1).Satisfies ψ b := by
  have hle := norm_sq_le_one hψ b
  dsimp [Satisfies]
  constructor
  · intro h
    exact ⟨by linarith, le_of_eq h.symm⟩
  · rintro ⟨_, hge⟩
    exact le_antisymm hle hge

/-- `rand` coincides with `whp(0)` under `Satisfies`. -/
theorem satisfies_rand_iff_whp_zero (ψ : EuclideanSpace ℂ ι) (b : ι) :
    MeasFlag.rand.Satisfies ψ b ↔ (MeasFlag.whp 0).Satisfies ψ b := by
  constructor
  · intro h
    exact ⟨h, le_of_lt h⟩
  · exact And.left

/-- Monotonicity of `whp(x)` in the threshold `x`. -/
theorem satisfies_whp_mono {x y : ℝ} (hxy : x ≤ y) {ψ : EuclideanSpace ℂ ι} {b : ι}
    (h : (MeasFlag.whp y).Satisfies ψ b) : (MeasFlag.whp x).Satisfies ψ b :=
  ⟨h.1, hxy.trans h.2⟩

/-- Every `whp(x)`-admissible outcome is also `rand`-admissible. -/
theorem satisfies_whp_imp_rand {x : ℝ} {ψ : EuclideanSpace ℂ ι} {b : ι}
    (h : (MeasFlag.whp x).Satisfies ψ b) : MeasFlag.rand.Satisfies ψ b :=
  h.1

/-- Every `cert`-admissible outcome satisfies `whp(x)` for any `x ≤ 1`. -/
theorem satisfies_cert_imp_whp {x : ℝ} (hx : x ≤ 1) {ψ : EuclideanSpace ℂ ι} {b : ι}
    (h : MeasFlag.cert.Satisfies ψ b) : (MeasFlag.whp x).Satisfies ψ b :=
  ⟨by rw [h]; norm_num, by rw [h]; exact hx⟩

/-- Every unit quantum state admits at least one `rand`-admissible measurement outcome. -/
theorem exists_satisfies_rand [Fintype ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    ∃ b : ι, MeasFlag.rand.Satisfies ψ b := by
  by_contra hnone
  dsimp [Satisfies] at hnone
  push Not at hnone
  have hzero : ∑ b : ι, ‖ψ.ofLp b‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun b _ => le_antisymm (hnone b) (sq_nonneg _)
  have hsum : ∑ b : ι, ‖ψ.ofLp b‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  linarith

/-- Any two outcomes satisfying `whp(x)` for `x > 1/2` on a unit state must be equal. -/
theorem unique_of_satisfies_whp_gt_half [Fintype ι]
    {x : ℝ} (hx : (1 / 2 : ℝ) < x) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {b₁ b₂ : ι} (h₁ : (MeasFlag.whp x).Satisfies ψ b₁)
    (h₂ : (MeasFlag.whp x).Satisfies ψ b₂) : b₁ = b₂ := by
  classical
  by_contra hne
  have hpair : ‖ψ.ofLp b₁‖ ^ 2 + ‖ψ.ofLp b₂‖ ^ 2 ≤ 1 := by
    have hle := measureProb_le_measureProb_univ ψ {b₁, b₂}
    rw [measureProb_univ, hψ, one_pow] at hle
    simpa [measureProb, Finset.sum_pair hne] using hle
  linarith [h₁.2, h₂.2]

/-- A unit state admits at most one `cert`-admissible measurement outcome. -/
theorem unique_of_satisfies_cert [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {b₁ b₂ : ι}
    (h₁ : MeasFlag.cert.Satisfies ψ b₁) (h₂ : MeasFlag.cert.Satisfies ψ b₂) :
    b₁ = b₂ :=
  unique_of_satisfies_whp_gt_half (x := 1) (by norm_num) hψ
    ((satisfies_cert_iff_whp_one hψ b₁).mp h₁) ((satisfies_cert_iff_whp_one hψ b₂).mp h₂)

/-- On any unit state, at most two outcomes satisfy `whp(0.5)`. -/
theorem card_satisfies_whp_half_le_two [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (S : Finset ι) (hS : ∀ b ∈ S, (MeasFlag.whp (1 / 2)).Satisfies ψ b) :
    S.card ≤ 2 := by
  have hsum_ge : (S.card : ℝ) * (1 / 2) ≤ measureProb ψ S := by
    rw [measureProb]
    calc
      (S.card : ℝ) * (1 / 2) = ∑ _b ∈ S, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ b ∈ S, ‖ψ.ofLp b‖ ^ 2 := Finset.sum_le_sum fun b hb => (hS b hb).2
  have hsum_le : measureProb ψ S ≤ 1 := by
    have hle := measureProb_le_measureProb_univ ψ S
    rwa [measureProb_univ, hψ, one_pow] at hle
  have hnat : (S.card : ℝ) ≤ 2 := by linarith
  exact_mod_cast hnat

end Properties

end MeasFlag

/-! ### `SilSpeq` Specifications and Figure 5 Examples (`main.tex:549-614`) -/

/-- A `SilSpeq` behavioral specification bundling a measurement flag, classical precondition,
and classical postcondition (`main.tex:549-564`). -/
@[ext]
structure SilSpeqSpec (Input : Type u) (Output : Type v) where
  /-- Measurement flag governing admissible measurement outcomes. -/
  flag : MeasFlag
  /-- Classical precondition over program inputs. -/
  pre : Input → Prop
  /-- Classical postcondition over inputs and returned classical output. -/
  post : Input → Output → Prop

/-- **Figure 5(a) (`fig:unfaircoin`, `main.tex:570-581`):**
`unfair_coin[whp(0.75)]` — at least 75% chance of returning `0`. -/
noncomputable def unfairCoinSpec : SilSpeqSpec Unit (Fin 2) where
  flag := .whp (3 / 4)
  pre := fun _ => True
  post := fun _ r => r.val = 0

/-- **Figure 5(b) (`fig:multiple5`, `main.tex:585-596`):**
`multiple_5[rand]` — returns a 5-bit multiple of 5 for every nonzero-probability outcome. -/
def multiple5Spec : SilSpeqSpec Unit (Fin 32) where
  flag := .rand
  pre := fun _ => True
  post := fun _ r => r.val % 5 = 0

/-- **Figure 5(c) (`fig:always1`, `main.tex:600-611`):**
`always_1[cert]` — returns `1` in `{0,1}²` with certainty. -/
def always1Spec : SilSpeqSpec Unit (Fin 4) where
  flag := .cert
  pre := fun _ => True
  post := fun _ r => r.val = 1

/-- Non-vacuity witness for Figure 5(a): the 1-qubit state `√(3/4)|0⟩ + √(1/4)|1⟩` is a unit
vector whose unique `whp(0.75)` outcome satisfies `unfairCoinSpec.post`. -/
theorem unfairCoin_witness :
    ∃ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 ∧
      (∃ b, unfairCoinSpec.flag.Satisfies ψ b) ∧
      ∀ b, unfairCoinSpec.flag.Satisfies ψ b → unfairCoinSpec.post () b := by
  let ψ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 fun i => if i = 0 then ((Real.sqrt (3 / 4) : ℝ) : ℂ) else ((1 / 2 : ℝ) : ℂ)
  have hsq0 : ‖ψ.ofLp 0‖ ^ 2 = 3 / 4 := by
    simp only [ψ, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by norm_num)
  have hsq1 : ‖ψ.ofLp 1‖ ^ 2 = 1 / 4 := by
    simp only [ψ, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hsq0, hsq1]
      norm_num
    nlinarith [norm_nonneg ψ]
  refine ⟨ψ, hnorm, ⟨0, by simp [unfairCoinSpec, MeasFlag.Satisfies, hsq0]⟩, ?_⟩
  intro b hb
  fin_cases b
  · rfl
  · change 0 < ‖ψ.ofLp 1‖ ^ 2 ∧ 3 / 4 ≤ ‖ψ.ofLp 1‖ ^ 2 at hb
    linarith [hb.2, hsq1]

/-- Non-vacuity witness for Figure 5(b): the 5-qubit state `(1/√2)(|0⟩ + |5⟩)` is a unit
vector whose `rand`-admissible outcomes are `{0, 5}`, both satisfying `r % 5 = 0`. -/
theorem multiple5_witness :
    ∃ ψ : EuclideanSpace ℂ (Fin 32), ‖ψ‖ = 1 ∧
      (∃ b, multiple5Spec.flag.Satisfies ψ b) ∧
      ∀ b, multiple5Spec.flag.Satisfies ψ b → multiple5Spec.post () b := by
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let ψ : EuclideanSpace ℂ (Fin 32) := c • ket (0 : Fin 32) + c • ket (5 : Fin 32)
  have hc : ‖c‖ ^ 2 = 1 / 2 := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), one_div]
  have hamp (b : Fin 32) :
      ψ.ofLp b = (if b = 0 then c else 0) + (if b = 5 then c else 0) := by
    simp [ψ, ket_apply]
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ b : Fin 32,
          ‖ψ.ofLp b‖ ^ 2 = (if b = 0 then (1 / 2 : ℝ) else 0) +
            (if b = 5 then (1 / 2 : ℝ) else 0) := by
        intro b
        rw [hamp]
        by_cases h0 : b = 0
        · subst h0; simp [hc]
        · by_cases h5 : b = 5
          · subst h5; simp [hc]
          · simp [h0, h5]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    nlinarith [norm_nonneg ψ]
  refine ⟨ψ, hnorm, ⟨0, ?_⟩, ?_⟩
  · simp [multiple5Spec, MeasFlag.Satisfies, hamp, hc]
  · intro b hb
    simp only [multiple5Spec, MeasFlag.Satisfies, hamp] at hb ⊢
    by_cases h0 : b = 0
    · subst h0; decide
    · by_cases h5 : b = 5
      · subst h5; decide
      · simp [h0, h5] at hb

/-- Non-vacuity witness for Figure 5(c): the 2-qubit basis state `|1⟩` satisfies
`always1Spec` under `cert`. -/
theorem always1_witness :
    ∃ ψ : EuclideanSpace ℂ (Fin 4), ‖ψ‖ = 1 ∧
      (∃ b, always1Spec.flag.Satisfies ψ b) ∧
      ∀ b, always1Spec.flag.Satisfies ψ b → always1Spec.post () b := by
  have h1 : MeasFlag.cert.Satisfies (ket (1 : Fin 4)) 1 := by
    simp [MeasFlag.Satisfies, ket_apply]
  refine ⟨ket (1 : Fin 4), norm_ket _, ⟨1, h1⟩, ?_⟩
  intro b hb
  have huniq := MeasFlag.unique_of_satisfies_cert (norm_ket (1 : Fin 4)) hb h1
  subst huniq
  rfl

end Papers.arxiv_2406_03119
