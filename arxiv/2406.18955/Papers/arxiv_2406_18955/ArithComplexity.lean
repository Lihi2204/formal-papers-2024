module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Log

/-!
# Arithmetic Operation Complexity Model and Extended-GCD Subroutine

This module defines a typed, unit-cost arithmetic-combinator computation model `Arith` counting
ring operations (`+`, `-`, `*`, `/`), Euclidean division/remainder (`/` and `%`), floors, and
comparisons, and implements the extended Euclidean algorithm in `O(log (min a b) + 1)` operations
as used in Section 4 (Theorem 4.1) and the Section 5 Open Problem of *A Fast Algorithm for
Denumerants with Three Variables* (`arXiv:2406.18955v1`) by Feihu Liu and Guoce Xin.

## Main declarations

- `Papers.arxiv_2406_18955.Arith`: typed arithmetic combinator programs with unit-cost ring,
  division, and comparison primitives plus tail-recursive iteration (`Arith.iter`).
- `Papers.arxiv_2406_18955.Arith.exec`, `Papers.arxiv_2406_18955.Arith.ComputesIn`:
  fuel-indexed operational semantics returning `(output, opCount)` and exact specification
  predicate.
- `Papers.arxiv_2406_18955.extGcdProg`: extended Euclidean algorithm as an `Arith` program
  computing Bézout triples `(g, u, v)` with `u * a + v * b = g` in `O(log (min a b) + 1)` ops.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 4 (`\label{TheAlgorithmBEG}`, Theorem 4.1 ring-operation model): `Arith`, `Arith.exec`,
    `Arith.ComputesIn`, `extGcdProg`.
  - Section 5 (`Open problem` ring-operation complexity model): `Arith.ComputesIn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_18955

section ArithModel

/-- Typed arithmetic combinators counting unit-cost ring operations (`+`, `-`, `*`, `/`),
integer Euclidean operations (`/`, `%`, `|·|`), floors, comparisons, branching, and iteration. -/
inductive Arith : Type → Type → Type 1 where
  | id {α : Type} : Arith α α
  | const {α : Type} (q : ℚ) : Arith α ℚ
  | constInt {α : Type} (n : ℤ) : Arith α ℤ
  | fst {α β : Type} : Arith (α × β) α
  | snd {α β : Type} : Arith (α × β) β
  | pair {α β γ : Type} : Arith α β → Arith α γ → Arith α (β × γ)
  | comp {α β γ : Type} : Arith β γ → Arith α β → Arith α γ
  | inl {α β : Type} : Arith α (α ⊕ β)
  | inr {α β : Type} : Arith β (α ⊕ β)
  | ratAdd : Arith (ℚ × ℚ) ℚ
  | ratSub : Arith (ℚ × ℚ) ℚ
  | ratMul : Arith (ℚ × ℚ) ℚ
  | ratDiv : Arith (ℚ × ℚ) ℚ
  | intCast : Arith ℤ ℚ
  | floor : Arith ℚ ℤ
  | intAdd : Arith (ℤ × ℤ) ℤ
  | intSub : Arith (ℤ × ℤ) ℤ
  | intMul : Arith (ℤ × ℤ) ℤ
  | intEDiv : Arith (ℤ × ℤ) ℤ
  | intEMod : Arith (ℤ × ℤ) ℤ
  | intAbs : Arith ℤ ℤ
  | ratAbs : Arith ℚ ℚ
  | intLe : Arith (ℤ × ℤ) Bool
  | intEq : Arith (ℤ × ℤ) Bool
  | ratEq : Arith (ℚ × ℚ) Bool
  | ratLe : Arith (ℚ × ℚ) Bool
  | cond {α β : Type} : Arith α Bool → Arith α β → Arith α β → Arith α β
  | iter {α β : Type} : Arith α (α ⊕ β) → Arith α β

namespace Arith

/-- Structural AST size used for well-founded termination of `Arith.exec`. -/
def progSize : {α β : Type} → Arith α β → ℕ
  | _, _, .pair f g => 1 + progSize f + progSize g
  | _, _, .comp g f => 1 + progSize g + progSize f
  | _, _, .cond c t f => 1 + progSize c + progSize t + progSize f
  | _, _, .iter step => 1 + progSize step
  | _, _, _ => 1

/-- Fuel-indexed evaluator for `Arith` returning `(output, opsExecuted)` or `none` if fuel is
exhausted by `Arith.iter`. -/
def exec {α β : Type} (fuel : ℕ) (p : Arith α β) (x : α) : Option (β × ℕ) :=
  match p with
  | .id => some (x, 0)
  | .const q => some (q, 0)
  | .constInt n => some (n, 0)
  | .fst => some (x.1, 0)
  | .snd => some (x.2, 0)
  | .pair f g =>
    match exec fuel f x, exec fuel g x with
    | some (y, c₁), some (z, c₂) => some ((y, z), c₁ + c₂)
    | _, _ => none
  | .comp g f =>
    match exec fuel f x with
    | some (y, c₁) =>
      match exec fuel g y with
      | some (z, c₂) => some (z, c₁ + c₂)
      | none => none
    | none => none
  | .inl => some (Sum.inl x, 0)
  | .inr => some (Sum.inr x, 0)
  | .ratAdd => some (x.1 + x.2, 1)
  | .ratSub => some (x.1 - x.2, 1)
  | .ratMul => some (x.1 * x.2, 1)
  | .ratDiv => some (x.1 / x.2, 1)
  | .intCast => some ((x : ℚ), 0)
  | .floor => some (⌊x⌋, 1)
  | .intAdd => some (x.1 + x.2, 1)
  | .intSub => some (x.1 - x.2, 1)
  | .intMul => some (x.1 * x.2, 1)
  | .intEDiv => some (x.1 / x.2, 1)
  | .intEMod => some (x.1 % x.2, 1)
  | .intAbs => some (|x|, 1)
  | .ratAbs => some (|x|, 1)
  | .intLe => some (decide (x.1 ≤ x.2), 1)
  | .intEq => some (decide (x.1 = x.2), 1)
  | .ratEq => some (decide (x.1 = x.2), 1)
  | .ratLe => some (decide (x.1 ≤ x.2), 1)
  | .cond c t f =>
    match exec fuel c x with
    | some (true, c₀) => (exec fuel t x).map fun (y, c₁) ↦ (y, c₀ + c₁)
    | some (false, c₀) => (exec fuel f x).map fun (y, c₁) ↦ (y, c₀ + c₁)
    | none => none
  | .iter step =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match exec (fuel' + 1) step x with
      | some (Sum.inl x', c₁) =>
        (exec fuel' (.iter step) x').map fun (y, c₂) ↦ (y, c₁ + c₂ + 1)
      | some (Sum.inr y, c₁) => some (y, c₁ + 1)
      | none => none
termination_by (fuel, progSize p)
decreasing_by
  all_goals simp_wf
  all_goals simp only [progSize]
  all_goals omega

/-- Specification predicate stating that `p : Arith α β` computes `y` on input `x` in at most
`bound` arithmetic operations. -/
def ComputesIn {α β : Type} (p : Arith α β) (x : α) (y : β) (bound : ℕ) : Prop :=
  ∃ fuel ops, exec fuel p x = some (y, ops) ∧ ops ≤ bound

theorem computesIn_of_eq {α β : Type} {p : Arith α β} {x : α} {y : β} {b₁ b₂ : ℕ}
    (h : ComputesIn p x y b₁) (hle : b₁ ≤ b₂) : ComputesIn p x y b₂ := by
  rcases h with ⟨fuel, ops, hex, hle1⟩
  exact ⟨fuel, ops, hex, hle1.trans hle⟩

private theorem exec_mono_aux :
    ∀ (N : ℕ) {α β : Type} (f₁ : ℕ) (p : Arith α β) (x : α) {res : β × ℕ} {f₂ : ℕ},
      f₁ + progSize p ≤ N → exec f₁ p x = some res → f₁ ≤ f₂ → exec f₂ p x = some res := by
  intro N
  induction N with
  | zero =>
    intro α β f₁ p x res f₂ hle
    have hp : 1 ≤ progSize p := by cases p <;> simp [progSize] <;> omega
    omega
  | succ N ih =>
    intro α β f₁ p x res f₂ hle hex h12
    cases p with
    | id => simpa [exec] using hex
    | const => simpa [exec] using hex
    | constInt => simpa [exec] using hex
    | fst => simpa [exec] using hex
    | snd => simpa [exec] using hex
    | inl => simpa [exec] using hex
    | inr => simpa [exec] using hex
    | ratAdd => simpa [exec] using hex
    | ratSub => simpa [exec] using hex
    | ratMul => simpa [exec] using hex
    | ratDiv => simpa [exec] using hex
    | intCast => simpa [exec] using hex
    | floor => simpa [exec] using hex
    | intAdd => simpa [exec] using hex
    | intSub => simpa [exec] using hex
    | intMul => simpa [exec] using hex
    | intEDiv => simpa [exec] using hex
    | intEMod => simpa [exec] using hex
    | intAbs => simpa [exec] using hex
    | ratAbs => simpa [exec] using hex
    | intLe => simpa [exec] using hex
    | intEq => simpa [exec] using hex
    | ratEq => simpa [exec] using hex
    | ratLe => simpa [exec] using hex
    | pair f g =>
      simp only [progSize] at hle
      simp only [exec] at hex ⊢
      cases hf : exec f₁ f x with
      | none => simp [hf] at hex
      | some yf =>
        cases hg : exec f₁ g x with
        | none => simp [hf, hg] at hex
        | some zg =>
          simp only [hf, hg] at hex
          rw [ih f₁ f x (by omega) hf h12, ih f₁ g x (by omega) hg h12]
          exact hex
    | comp g f =>
      simp only [progSize] at hle
      simp only [exec] at hex ⊢
      cases hf : exec f₁ f x with
      | none => simp [hf] at hex
      | some yf =>
        simp only [hf] at hex
        cases hg : exec f₁ g yf.1 with
        | none => simp [hg] at hex
        | some zg =>
          simp only [hg] at hex
          rw [ih f₁ f x (by omega) hf h12]
          dsimp only
          rw [ih f₁ g yf.1 (by omega) hg h12]
          exact hex
    | cond c t f =>
      simp only [progSize] at hle
      simp only [exec] at hex ⊢
      cases hc : exec f₁ c x with
      | none => simp [hc] at hex
      | some bc =>
        rw [ih f₁ c x (by omega) hc h12]
        rcases bc with ⟨b, c₀⟩
        cases b
        · simp only [hc] at hex
          cases hf : exec f₁ f x with
          | none => simp [hf] at hex
          | some z =>
            simp only [hf] at hex
            dsimp only
            rw [ih f₁ f x (by omega) hf h12]
            exact hex
        · simp only [hc] at hex
          cases ht : exec f₁ t x with
          | none => simp [ht] at hex
          | some z =>
            simp only [ht] at hex
            dsimp only
            rw [ih f₁ t x (by omega) ht h12]
            exact hex
    | iter step =>
      rcases f₁ with _ | f₁'
      · simp [exec] at hex
      · obtain ⟨f₂', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le
          (Nat.zero_lt_succ f₁') h12))
        have hle' : f₁' ≤ f₂' := by omega
        simp only [progSize] at hle
        simp only [exec] at hex ⊢
        cases hs : exec (f₁' + 1) step x with
        | none => simp [hs] at hex
        | some r =>
          rw [ih (f₁' + 1) step x (by omega) hs h12]
          rcases r with ⟨s, c₁⟩
          cases s with
          | inl x' =>
            simp only [hs] at hex
            cases hi : exec f₁' (.iter step) x' with
            | none => simp [hi] at hex
            | some y =>
              simp only [hi] at hex
              dsimp only
              rw [ih f₁' (.iter step) x' (by simp [progSize]; omega) hi hle']
              exact hex
          | inr y =>
            simpa [hs] using hex

theorem exec_mono {α β : Type} {p : Arith α β} {x : α} {res : β × ℕ} {f₁ f₂ : ℕ}
    (h : exec f₁ p x = some res) (hle : f₁ ≤ f₂) : exec f₂ p x = some res :=
  exec_mono_aux (f₁ + progSize p) f₁ p x le_rfl h hle

theorem computesIn_pair {α β γ : Type} {f : Arith α β} {g : Arith α γ} {x : α} {y : β}
    {z : γ} {b₁ b₂ : ℕ} (hf : ComputesIn f x y b₁) (hg : ComputesIn g x z b₂) :
    ComputesIn (.pair f g) x (y, z) (b₁ + b₂) := by
  rcases hf with ⟨f₁, o₁, hf, hle₁⟩
  rcases hg with ⟨f₂, o₂, hg, hle₂⟩
  refine ⟨max f₁ f₂, o₁ + o₂, ?_, Nat.add_le_add hle₁ hle₂⟩
  simp only [exec, exec_mono hf (le_max_left _ _), exec_mono hg (le_max_right _ _)]

theorem computesIn_comp {α β γ : Type} {g : Arith β γ} {f : Arith α β} {x : α} {y : β}
    {z : γ} {b₁ b₂ : ℕ} (hf : ComputesIn f x y b₁) (hg : ComputesIn g y z b₂) :
    ComputesIn (.comp g f) x z (b₁ + b₂) := by
  rcases hf with ⟨f₁, o₁, hf, hle₁⟩
  rcases hg with ⟨f₂, o₂, hg, hle₂⟩
  refine ⟨max f₁ f₂, o₁ + o₂, ?_, Nat.add_le_add hle₁ hle₂⟩
  simp only [exec, exec_mono hf (le_max_left _ _), exec_mono hg (le_max_right _ _)]

theorem computesIn_cond_true {α β : Type} {c : Arith α Bool} {t f : Arith α β} {x : α} {y : β}
    {b₀ b₁ : ℕ} (hc : ComputesIn c x true b₀) (ht : ComputesIn t x y b₁) :
    ComputesIn (.cond c t f) x y (b₀ + b₁) := by
  rcases hc with ⟨f₀, o₀, hc, hle₀⟩
  rcases ht with ⟨f₁, o₁, ht, hle₁⟩
  refine ⟨max f₀ f₁, o₀ + o₁, ?_, Nat.add_le_add hle₀ hle₁⟩
  simp only [exec, exec_mono hc (le_max_left _ _), exec_mono ht (le_max_right _ _),
    Option.map_some]

theorem computesIn_cond_false {α β : Type} {c : Arith α Bool} {t f : Arith α β} {x : α} {y : β}
    {b₀ b₁ : ℕ} (hc : ComputesIn c x false b₀) (hf : ComputesIn f x y b₁) :
    ComputesIn (.cond c t f) x y (b₀ + b₁) := by
  rcases hc with ⟨f₀, o₀, hc, hle₀⟩
  rcases hf with ⟨f₁, o₁, hf, hle₁⟩
  refine ⟨max f₀ f₁, o₀ + o₁, ?_, Nat.add_le_add hle₀ hle₁⟩
  simp only [exec, exec_mono hc (le_max_left _ _), exec_mono hf (le_max_right _ _),
    Option.map_some]

/-- `Arith.id` executes in `0` operations. -/
theorem computesIn_id {α : Type} {x : α} : ComputesIn .id x x 0 :=
  ⟨0, 0, by simp [exec], le_rfl⟩

/-- `Arith.const q` executes in `0` operations. -/
theorem computesIn_const {α : Type} (q : ℚ) {x : α} : ComputesIn (.const q) x q 0 :=
  ⟨0, 0, by simp [exec], le_rfl⟩

/-- `Arith.constInt n` executes in `0` operations. -/
theorem computesIn_constInt {α : Type} (n : ℤ) {x : α} : ComputesIn (.constInt n) x n 0 :=
  ⟨0, 0, by simp [exec], le_rfl⟩

/-- `Arith.fst` executes in `0` operations. -/
theorem computesIn_fst {α β : Type} {x : α × β} : ComputesIn .fst x x.1 0 :=
  ⟨0, 0, by simp [exec], le_rfl⟩

/-- `Arith.snd` executes in `0` operations. -/
theorem computesIn_snd {α β : Type} {x : α × β} : ComputesIn .snd x x.2 0 :=
  ⟨0, 0, by simp [exec], le_rfl⟩

/-- `Arith.inl` executes in `0` operations. -/
theorem computesIn_inl {α β : Type} {x : α} : ComputesIn (.inl : Arith α (α ⊕ β)) x (.inl x) 0 :=
  ⟨0, 0, by simp [exec], le_rfl⟩

/-- `Arith.inr` executes in `0` operations. -/
theorem computesIn_inr {α β : Type} {x : β} : ComputesIn (.inr : Arith β (α ⊕ β)) x (.inr x) 0 :=
  ⟨0, 0, by simp [exec], le_rfl⟩

/-- `Arith.intCast` executes in `0` operations. -/
theorem computesIn_intCast {z : ℤ} : ComputesIn .intCast z (z : ℚ) 0 :=
  ⟨0, 0, by simp [exec], le_rfl⟩

/-- `Arith.ratAdd` executes in `1` operation. -/
theorem computesIn_ratAdd {x : ℚ × ℚ} : ComputesIn .ratAdd x (x.1 + x.2) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.ratSub` executes in `1` operation. -/
theorem computesIn_ratSub {x : ℚ × ℚ} : ComputesIn .ratSub x (x.1 - x.2) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.ratMul` executes in `1` operation. -/
theorem computesIn_ratMul {x : ℚ × ℚ} : ComputesIn .ratMul x (x.1 * x.2) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.ratDiv` executes in `1` operation. -/
theorem computesIn_ratDiv {x : ℚ × ℚ} : ComputesIn .ratDiv x (x.1 / x.2) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.floor` executes in `1` operation. -/
theorem computesIn_floor {x : ℚ} : ComputesIn .floor x ⌊x⌋ 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.intAdd` executes in `1` operation. -/
theorem computesIn_intAdd {x : ℤ × ℤ} : ComputesIn .intAdd x (x.1 + x.2) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.intSub` executes in `1` operation. -/
theorem computesIn_intSub {x : ℤ × ℤ} : ComputesIn .intSub x (x.1 - x.2) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.intMul` executes in `1` operation. -/
theorem computesIn_intMul {x : ℤ × ℤ} : ComputesIn .intMul x (x.1 * x.2) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.intEDiv` executes in `1` operation. -/
theorem computesIn_intEDiv {x : ℤ × ℤ} : ComputesIn .intEDiv x (x.1 / x.2) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.intEMod` executes in `1` operation. -/
theorem computesIn_intEMod {x : ℤ × ℤ} : ComputesIn .intEMod x (x.1 % x.2) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.intAbs` executes in `1` operation. -/
theorem computesIn_intAbs {x : ℤ} : ComputesIn .intAbs x |x| 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.ratAbs` executes in `1` operation. -/
theorem computesIn_ratAbs {x : ℚ} : ComputesIn .ratAbs x |x| 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.intLe` executes in `1` operation. -/
theorem computesIn_intLe {x : ℤ × ℤ} : ComputesIn .intLe x (decide (x.1 ≤ x.2)) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.intEq` executes in `1` operation. -/
theorem computesIn_intEq {x : ℤ × ℤ} : ComputesIn .intEq x (decide (x.1 = x.2)) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.ratEq` executes in `1` operation. -/
theorem computesIn_ratEq {x : ℚ × ℚ} : ComputesIn .ratEq x (decide (x.1 = x.2)) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- `Arith.ratLe` executes in `1` operation. -/
theorem computesIn_ratLe {x : ℚ × ℚ} : ComputesIn .ratLe x (decide (x.1 ≤ x.2)) 1 :=
  ⟨0, 1, by simp [exec], le_rfl⟩

/-- Termination step for `Arith.iter` when `step` returns `Sum.inr y`. -/
theorem computesIn_iter_done {α β : Type} {step : Arith α (α ⊕ β)} {x : α} {y : β} {b : ℕ}
    (h : ComputesIn step x (.inr y) b) :
    ComputesIn (.iter step) x y (b + 1) := by
  rcases h with ⟨f, o, hex, hle⟩
  refine ⟨f + 1, o + 1, ?_, Nat.succ_le_succ hle⟩
  simp [exec, exec_mono hex (Nat.le_succ f)]

/-- Recursive step for `Arith.iter` when `step` returns `Sum.inl x'`. -/
theorem computesIn_iter_step {α β : Type} {step : Arith α (α ⊕ β)} {x x' : α} {y : β}
    {b₁ b₂ : ℕ} (h₁ : ComputesIn step x (.inl x') b₁) (h₂ : ComputesIn (.iter step) x' y b₂) :
    ComputesIn (.iter step) x y (b₁ + b₂ + 1) := by
  rcases h₁ with ⟨f₁, o₁, hex₁, hle₁⟩
  rcases h₂ with ⟨f₂, o₂, hex₂, hle₂⟩
  refine ⟨max f₁ f₂ + 1, o₁ + o₂ + 1, ?_, by omega⟩
  simp [exec, exec_mono hex₁ ((le_max_left f₁ f₂).trans (Nat.le_succ _)),
    exec_mono hex₂ (le_max_right f₁ f₂)]

end Arith

end ArithModel

section Combinators

/-- State `(r₀, r₁, s₀, s₁, t₀, t₁) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ` for extended gcd. -/
private abbrev ExtGcdState : Type := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

private def stR0 : Arith ExtGcdState ℤ := .comp .fst .fst
private def stR1 : Arith ExtGcdState ℤ := .comp .snd .fst
private def stS0 : Arith ExtGcdState ℤ := .comp .fst (.comp .fst .snd)
private def stS1 : Arith ExtGcdState ℤ := .comp .snd (.comp .fst .snd)
private def stT0 : Arith ExtGcdState ℤ := .comp .fst (.comp .snd .snd)
private def stT1 : Arith ExtGcdState ℤ := .comp .snd (.comp .snd .snd)

private def extGcdStep : Arith ExtGcdState (ExtGcdState ⊕ (ℤ × ℤ × ℤ)) :=
  .cond (.comp .intEq (.pair stR1 (.constInt 0)))
    (.comp .inr (.pair stR0 (.pair stS0 stT0)))
    (let q : Arith ExtGcdState ℤ := .comp .intEDiv (.pair stR0 stR1)
     let r' : Arith ExtGcdState (ℤ × ℤ) := .pair stR1 (.comp .intEMod (.pair stR0 stR1))
     let s' : Arith ExtGcdState (ℤ × ℤ) :=
       .pair stS1 (.comp .intSub (.pair stS0 (.comp .intMul (.pair q stS1))))
     let tPair : Arith ExtGcdState (ℤ × ℤ) :=
       .pair stT1 (.comp .intSub (.pair stT0 (.comp .intMul (.pair q stT1))))
     .comp .inl (.pair r' (.pair s' tPair)))

/-- Extended Euclidean algorithm as an `Arith` program on `(a, b) : ℤ × ℤ` returning `(g, u, v)`
such that `g = u * a + v * b`. -/
def extGcdProg : Arith (ℤ × ℤ) (ℤ × ℤ × ℤ) :=
  .comp (.iter extGcdStep)
    (.pair .id (.pair (.pair (.constInt 1) (.constInt 0)) (.pair (.constInt 0) (.constInt 1))))

private lemma extGcdStep_exec_zero (fuel : ℕ) (r₀ s₀ s₁ t₀ t₁ : ℤ) :
    Arith.exec (fuel + 1) extGcdStep ((r₀, (0 : ℤ)), (s₀, s₁), (t₀, t₁)) =
      some (Sum.inr (r₀, s₀, t₀), 1) := by
  simp [extGcdStep, stR0, stR1, stS0, stT0, Arith.exec]

private lemma extGcdStep_exec_pos (fuel : ℕ) (r₀ : ℤ) {r₁ : ℤ} (hr₁ : r₁ ≠ 0)
    (s₀ s₁ t₀ t₁ : ℤ) :
    Arith.exec (fuel + 1) extGcdStep ((r₀, r₁), (s₀, s₁), (t₀, t₁)) =
      some (Sum.inl ((r₁, r₀ % r₁), (s₁, s₀ - (r₀ / r₁) * s₁), (t₁, t₀ - (r₀ / r₁) * t₁)), 8) := by
  simp [extGcdStep, stR0, stR1, stS0, stS1, stT0, stT1, Arith.exec, hr₁]

private lemma extGcdLoop_steps (r₀ r₁ : ℕ) (s₀ s₁ t₀ t₁ : ℤ) :
    ∃ (g u v : ℤ) (fuel ops : ℕ),
      (g = (Nat.gcd r₀ r₁ : ℤ)) ∧
      (∀ (a b : ℤ), s₀ * a + t₀ * b = (r₀ : ℤ) → s₁ * a + t₁ * b = (r₁ : ℤ) →
        u * a + v * b = g) ∧
      Arith.exec fuel (.iter extGcdStep)
        (((r₀ : ℤ), (r₁ : ℤ)), (s₀, s₁), (t₀, t₁)) = some ((g, u, v), ops) ∧
      ops ≤ 9 * (2 * Nat.log 2 r₁ + 2) + 2 := by
  induction r₁ using Nat.strong_induction_on generalizing r₀ s₀ s₁ t₀ t₁ with
  | ind r₁ ih =>
    rcases eq_or_ne r₁ 0 with rfl | hr₁_ne
    · refine ⟨(r₀ : ℤ), s₀, t₀, 1, 2, by simp, fun a b h0 _ ↦ h0, ?_, by norm_num⟩
      simp [Arith.exec, extGcdStep_exec_zero]
    · have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero hr₁_ne
      let r₂ := r₀ % r₁
      have hr₂_lt : r₂ < r₁ := Nat.mod_lt r₀ hr₁_pos
      rcases eq_or_ne r₂ 0 with hr₂_zero | hr₂_ne
      · have hgcd : Nat.gcd r₀ r₁ = r₁ := by
          rw [Nat.gcd_comm, Nat.gcd_rec, show r₀ % r₁ = 0 from hr₂_zero, Nat.gcd_zero_left]
        refine ⟨(r₁ : ℤ), s₁, t₁, 2, 11, by simp [hgcd], fun a b _ h1 ↦ h1, ?_, by omega⟩
        simp only [Arith.exec, extGcdStep_exec_pos _ _ (Int.ofNat_ne_zero.mpr hr₁_ne)]
        have hmod0 : (r₀ : ℤ) % (r₁ : ℤ) = (0 : ℤ) := by exact_mod_cast hr₂_zero
        rw [hmod0]
        simp only [extGcdStep_exec_zero, Option.map_some]
      · have hr₂_pos : 0 < r₂ := Nat.pos_of_ne_zero hr₂_ne
        let q : ℤ := (r₀ : ℤ) / (r₁ : ℤ)
        let s₂ := s₀ - q * s₁
        let t₂ := t₀ - q * t₁
        let r₃ := r₁ % r₂
        have hr₃_lt : r₃ < r₂ := Nat.mod_lt r₁ hr₂_pos
        have hr₃_lt_r₁ : r₃ < r₁ := hr₃_lt.trans hr₂_lt
        have hr₃_half : r₃ ≤ r₁ / 2 := by
          by_cases h2 : r₂ ≤ r₁ / 2
          · exact hr₃_lt.le.trans h2
          · have h1 : r₁ / 2 < r₂ := by omega
            have hrem : r₃ = r₁ - r₂ := by
              dsimp [r₃]
              have hq1 : r₁ / r₂ = 1 := by
                apply Nat.div_eq_of_lt_le
                · omega
                · omega
              have hdm := Nat.div_add_mod r₁ r₂
              rw [hq1, mul_one] at hdm
              omega
            omega
        let q₂ : ℤ := (r₁ : ℤ) / (r₂ : ℤ)
        let s₃ := s₁ - q₂ * s₂
        let t₃ := t₁ - q₂ * t₂
        obtain ⟨g, u, v, fuel, ops, hgcd, hbez, hex, hops⟩ := ih r₃ hr₃_lt_r₁ r₂ s₂ s₃ t₂ t₃
        have hgcd_eq : Nat.gcd r₀ r₁ = Nat.gcd r₂ r₃ := by
          rw [Nat.gcd_comm r₀ r₁, Nat.gcd_rec r₁ r₀]
          change r₂.gcd r₁ = r₂.gcd r₃
          rw [Nat.gcd_rec r₂ r₁, Nat.gcd_comm]
        have hinv2 : ∀ (a b : ℤ),
            s₀ * a + t₀ * b = (r₀ : ℤ) → s₁ * a + t₁ * b = (r₁ : ℤ) →
              s₂ * a + t₂ * b = (r₂ : ℤ) := fun a b h0 h1 ↦ by
          have hdm : (r₀ : ℤ) / (r₁ : ℤ) * (r₁ : ℤ) + (r₀ : ℤ) % (r₁ : ℤ) = (r₀ : ℤ) := by
            exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod r₀ r₁)
          have hmod_nat : (r₀ : ℤ) % (r₁ : ℤ) = (r₂ : ℤ) := by exact_mod_cast rfl
          dsimp [s₂, t₂, q]
          calc
            (s₀ - ((r₀ : ℤ) / (r₁ : ℤ)) * s₁) * a + (t₀ - ((r₀ : ℤ) / (r₁ : ℤ)) * t₁) * b
                = (s₀ * a + t₀ * b) - ((r₀ : ℤ) / (r₁ : ℤ)) * (s₁ * a + t₁ * b) := by ring
            _ = (r₀ : ℤ) - ((r₀ : ℤ) / (r₁ : ℤ)) * (r₁ : ℤ) := by rw [h0, h1]
            _ = (r₀ : ℤ) % (r₁ : ℤ) := by linarith [hdm]
            _ = (r₂ : ℤ) := hmod_nat
        have hinv3 : ∀ (a b : ℤ),
            s₀ * a + t₀ * b = (r₀ : ℤ) → s₁ * a + t₁ * b = (r₁ : ℤ) →
              s₃ * a + t₃ * b = (r₃ : ℤ) := fun a b h0 h1 ↦ by
          have h2 := hinv2 a b h0 h1
          have hdm : (r₁ : ℤ) / (r₂ : ℤ) * (r₂ : ℤ) + (r₁ : ℤ) % (r₂ : ℤ) = (r₁ : ℤ) := by
            exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod r₁ r₂)
          have hmod_nat : (r₁ : ℤ) % (r₂ : ℤ) = (r₃ : ℤ) := by exact_mod_cast rfl
          dsimp [s₃, t₃, q₂]
          calc
            (s₁ - ((r₁ : ℤ) / (r₂ : ℤ)) * s₂) * a + (t₁ - ((r₁ : ℤ) / (r₂ : ℤ)) * t₂) * b
                = (s₁ * a + t₁ * b) - ((r₁ : ℤ) / (r₂ : ℤ)) * (s₂ * a + t₂ * b) := by ring
            _ = (r₁ : ℤ) - ((r₁ : ℤ) / (r₂ : ℤ)) * (r₂ : ℤ) := by rw [h1, h2]
            _ = (r₁ : ℤ) % (r₂ : ℤ) := by linarith [hdm]
            _ = (r₃ : ℤ) := hmod_nat
        refine ⟨g, u, v, fuel + 2, ops + 18, by rw [hgcd_eq, hgcd],
          fun a b h0 h1 ↦ hbez a b (hinv2 a b h0 h1) (hinv3 a b h0 h1), ?_, ?_⟩
        · have hmod1 : (r₀ : ℤ) % (r₁ : ℤ) = (r₂ : ℤ) := by exact_mod_cast rfl
          have hmod2 : (r₁ : ℤ) % (r₂ : ℤ) = (r₃ : ℤ) := by exact_mod_cast rfl
          simp only [Arith.exec, extGcdStep_exec_pos _ _ (Int.ofNat_ne_zero.mpr hr₁_ne),
            extGcdStep_exec_pos _ _ (Int.ofNat_ne_zero.mpr hr₂_ne), hmod1, hmod2]
          change Option.map (fun p ↦ (p.1, 8 + p.2 + 1))
            (Option.map (fun p ↦ (p.1, 8 + p.2 + 1))
              (Arith.exec fuel (.iter extGcdStep) (((r₂ : ℤ), (r₃ : ℤ)), (s₂, s₃), (t₂, t₃)))) = _
          rw [hex]
          simp [add_assoc]
          omega
        · have hlog : Nat.log 2 r₃ + 1 ≤ Nat.log 2 r₁ := by
            rcases eq_or_ne r₃ 0 with hr₃0 | hr₃0
            · rw [hr₃0, Nat.log_zero_right, zero_add]
              have hr₁_ge2 : 2 ≤ r₁ := by omega
              exact Nat.log_pos Nat.one_lt_two hr₁_ge2
            · have hr₃_pos' : 0 < r₃ := Nat.pos_of_ne_zero hr₃0
              have h2r3 : 2 * r₃ ≤ r₁ := by omega
              rw [← Nat.log_mul_base Nat.one_lt_two hr₃_pos'.ne', mul_comm]
              exact Nat.log_mono_right h2r3
          omega

/-- Extended Euclidean algorithm theorem in `Arith`: computes `(gcd a b, u, v)` with
`u * a + v * b = gcd a b` in `O(log b + 1)` arithmetic operations. -/
theorem extGcdProg_computesIn (a b : ℕ) :
    ∃ u v : ℤ, u * (a : ℤ) + v * (b : ℤ) = (Nat.gcd a b : ℤ) ∧
      Arith.ComputesIn extGcdProg ((a : ℤ), (b : ℤ)) ((Nat.gcd a b : ℤ), u, v)
        (9 * (2 * Nat.log 2 b + 2) + 2) := by
  obtain ⟨g, u, v, fuel, ops, hgcd, hbez, hex, hops⟩ := extGcdLoop_steps a b 1 0 0 1
  have hguv : u * (a : ℤ) + v * (b : ℤ) = (Nat.gcd a b : ℤ) := by
    rw [← hgcd]
    exact hbez (a : ℤ) (b : ℤ) (by ring) (by ring)
  refine ⟨u, v, hguv, fuel, ops, ?_, hops⟩
  rw [← hgcd]
  simp only [extGcdProg, Arith.exec]
  rw [hex]
  simp

end Combinators

end Papers.arxiv_2406_18955
