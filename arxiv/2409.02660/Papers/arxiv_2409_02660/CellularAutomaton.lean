module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Alternating Min-Max Cellular Automata

Formalizes the deterministic Boolean and `[0, 1]`-coupled cellular automata from Sections 1.3
and 2.7 of Cardona-Tobón–Sturm–Swart (`arXiv:2409.02660`):

1. **Boolean cellular automata** (`caAB`, `caAb`, `caaB`, `caab`, `caAbHat`): update rules
   (`\eqref{Arules}`, `\eqref{Brules}`, `\eqref{Xdef}`, `\eqref{hatXdef}`) and space-time
   spin-flip duality `caaB_eq_not_caAbHat_transpose` (`\eqref{hataB}`).
2. **Coupled `[0, 1]`-valued cellular automata** (`caUAB`, `caUAb`, `caUaB`, `caUab`): coupled
   rules (`\eqref{AUrules}`, `\eqref{BUrules}`) and the threshold coupling identity
   `decide_caU_le_eq` (`\eqref{PU}`).

## Main declarations

- `Papers.arxiv_2409_02660.stepA`, `Papers.arxiv_2409_02660.stepa`,
  `Papers.arxiv_2409_02660.stepB`, `Papers.arxiv_2409_02660.stepb`
- `Papers.arxiv_2409_02660.caEvol`, `Papers.arxiv_2409_02660.caAB`,
  `Papers.arxiv_2409_02660.caAb`, `Papers.arxiv_2409_02660.caaB`,
  `Papers.arxiv_2409_02660.caab`, `Papers.arxiv_2409_02660.caAbHat`,
  `Papers.arxiv_2409_02660.caaB_eq_not_caAbHat_transpose`
- `Papers.arxiv_2409_02660.stepUA`, `Papers.arxiv_2409_02660.stepUa`,
  `Papers.arxiv_2409_02660.stepUB`, `Papers.arxiv_2409_02660.stepUb`
- `Papers.arxiv_2409_02660.caUEvol`, `Papers.arxiv_2409_02660.caUAB`,
  `Papers.arxiv_2409_02660.caUAb`, `Papers.arxiv_2409_02660.caUaB`,
  `Papers.arxiv_2409_02660.caUab`, `Papers.arxiv_2409_02660.decide_caU_le_eq`

## Source correspondence

- `minmax.tex` §§1.3, 2.7 (`\eqref{Arules}`, `\eqref{Brules}`,
  `\eqref{AUrules}`, `\eqref{BUrules}`, `\eqref{PU}`, `\eqref{Xdef}`, `\eqref{hatXdef}`,
  `\eqref{hataB}`).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open MeasureTheory

section DeterministicCA

/-- Even-step rule `A` (`\eqref{Arules}`): $x(2i, j) \wedge x(2i + 1, j)$. -/
def stepA (x : ℕ × ℕ → Bool) : ℕ × ℕ → Bool :=
  fun q ↦ x (2 * q.1, q.2) && x (2 * q.1 + 1, q.2)

lemma stepA_def (x : ℕ × ℕ → Bool) (i j : ℕ) :
    stepA x (i, j) = (x (2 * i, j) && x (2 * i + 1, j)) := rfl

/-- Even-step rule `a` (`\eqref{Arules}`): $x(i, j) \wedge x(i + 1, j)$. -/
def stepa (x : ℕ × ℕ → Bool) : ℕ × ℕ → Bool :=
  fun q ↦ x (q.1, q.2) && x (q.1 + 1, q.2)

lemma stepa_def (x : ℕ × ℕ → Bool) (i j : ℕ) :
    stepa x (i, j) = (x (i, j) && x (i + 1, j)) := rfl

/-- Odd-step rule `B` (`\eqref{Brules}`): $x(i, 2j) \vee x(i, 2j + 1)$. -/
def stepB (x : ℕ × ℕ → Bool) : ℕ × ℕ → Bool :=
  fun q ↦ x (q.1, 2 * q.2) || x (q.1, 2 * q.2 + 1)

lemma stepB_def (x : ℕ × ℕ → Bool) (i j : ℕ) :
    stepB x (i, j) = (x (i, 2 * j) || x (i, 2 * j + 1)) := rfl

/-- Odd-step rule `b` (`\eqref{Brules}`): $x(i, j) \vee x(i, j + 1)$. -/
def stepb (x : ℕ × ℕ → Bool) : ℕ × ℕ → Bool :=
  fun q ↦ x (q.1, q.2) || x (q.1, q.2 + 1)

lemma stepb_def (x : ℕ × ℕ → Bool) (i j : ℕ) :
    stepb x (i, j) = (x (i, j) || x (i, j + 1)) := rfl

lemma measurable_stepA : Measurable stepA := by
  refine Measurable.of_eval fun q ↦ ?_
  change Measurable ((fun p : Bool × Bool ↦ p.1 && p.2) ∘
    fun a : ℕ × ℕ → Bool ↦ (a (2 * q.1, q.2), a (2 * q.1 + 1, q.2)))
  exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp
    ((measurable_pi_apply (2 * q.1, q.2)).prodMk (measurable_pi_apply (2 * q.1 + 1, q.2)))

lemma measurable_stepa : Measurable stepa := by
  refine Measurable.of_eval fun q ↦ ?_
  change Measurable ((fun p : Bool × Bool ↦ p.1 && p.2) ∘
    fun a : ℕ × ℕ → Bool ↦ (a (q.1, q.2), a (q.1 + 1, q.2)))
  exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp
    ((measurable_pi_apply (q.1, q.2)).prodMk (measurable_pi_apply (q.1 + 1, q.2)))

lemma measurable_stepB : Measurable stepB := by
  refine Measurable.of_eval fun q ↦ ?_
  change Measurable ((fun p : Bool × Bool ↦ p.1 || p.2) ∘
    fun a : ℕ × ℕ → Bool ↦ (a (q.1, 2 * q.2), a (q.1, 2 * q.2 + 1)))
  exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 || p.2)).comp
    ((measurable_pi_apply (q.1, 2 * q.2)).prodMk (measurable_pi_apply (q.1, 2 * q.2 + 1)))

lemma measurable_stepb : Measurable stepb := by
  refine Measurable.of_eval fun q ↦ ?_
  change Measurable ((fun p : Bool × Bool ↦ p.1 || p.2) ∘
    fun a : ℕ × ℕ → Bool ↦ (a (q.1, q.2), a (q.1, q.2 + 1)))
  exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 || p.2)).comp
    ((measurable_pi_apply (q.1, q.2)).prodMk (measurable_pi_apply (q.1, q.2 + 1)))

/-- Generic alternating cellular automaton: applies `ruleOdd` at odd times $t > 0$ and `ruleEven`
at even times $t > 0$. -/
def caEvol (ruleEven ruleOdd : (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool)) :
    ℕ → (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool)
  | 0, x => x
  | t + 1, x =>
    if (t + 1) % 2 = 0 then ruleEven (caEvol ruleEven ruleOdd t x)
    else ruleOdd (caEvol ruleEven ruleOdd t x)

@[simp] lemma caEvol_zero (ruleEven ruleOdd : (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool))
    (x : ℕ × ℕ → Bool) :
    caEvol ruleEven ruleOdd 0 x = x := rfl

lemma caEvol_succ_even (ruleEven ruleOdd : (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool))
    (t : ℕ) (ht : (t + 1) % 2 = 0) (x : ℕ × ℕ → Bool) :
    caEvol ruleEven ruleOdd (t + 1) x = ruleEven (caEvol ruleEven ruleOdd t x) := by
  simp [caEvol, ht]

lemma caEvol_succ_odd (ruleEven ruleOdd : (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool))
    (t : ℕ) (ht : (t + 1) % 2 ≠ 0) (x : ℕ × ℕ → Bool) :
    caEvol ruleEven ruleOdd (t + 1) x = ruleOdd (caEvol ruleEven ruleOdd t x) := by
  simp [caEvol, ht]

lemma measurable_caEvol {ruleEven ruleOdd : (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool)}
    (hEven : Measurable ruleEven) (hOdd : Measurable ruleOdd) (t : ℕ) :
    Measurable (caEvol ruleEven ruleOdd t) := by
  induction t with
  | zero => exact measurable_id
  | succ k ih =>
    by_cases hk : (k + 1) % 2 = 0
    · rw [show caEvol ruleEven ruleOdd (k + 1) = ruleEven ∘ caEvol ruleEven ruleOdd k from
        funext fun x ↦ caEvol_succ_even _ _ k hk x]
      exact hEven.comp ih
    · rw [show caEvol ruleEven ruleOdd (k + 1) = ruleOdd ∘ caEvol ruleEven ruleOdd k from
        funext fun x ↦ caEvol_succ_odd _ _ k hk x]
      exact hOdd.comp ih

/-- Boolean cellular automaton $X^{\rm AB}_t$ (`\eqref{Arules}`, `\eqref{Brules}`). -/
def caAB : ℕ → (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool) := caEvol stepA stepB

/-- Boolean cellular automaton $X^{\rm Ab}_t$ (`\eqref{Xdef}`). -/
def caAb : ℕ → (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool) := caEvol stepA stepb

/-- Boolean cellular automaton $X^{\rm aB}_t$ (`\eqref{Arules}`, `\eqref{Brules}`). -/
def caaB : ℕ → (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool) := caEvol stepa stepB

/-- Boolean cellular automaton $X^{\rm ab}_t$ (`\eqref{Arules}`, `\eqref{Brules}`). -/
def caab : ℕ → (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool) := caEvol stepa stepb

/-- Dual-turn cellular automaton $\widehat{X}_t$ (`\eqref{hatXdef}`), applying `A` at odd times
and `b` at even times. -/
def caAbHat : ℕ → (ℕ × ℕ → Bool) → (ℕ × ℕ → Bool) := caEvol stepb stepA

lemma caAB_def (t : ℕ) (x : ℕ × ℕ → Bool) : caAB t x = caEvol stepA stepB t x := rfl
lemma caAb_def (t : ℕ) (x : ℕ × ℕ → Bool) : caAb t x = caEvol stepA stepb t x := rfl
lemma caaB_def (t : ℕ) (x : ℕ × ℕ → Bool) : caaB t x = caEvol stepa stepB t x := rfl
lemma caab_def (t : ℕ) (x : ℕ × ℕ → Bool) : caab t x = caEvol stepa stepb t x := rfl
lemma caAbHat_def (t : ℕ) (x : ℕ × ℕ → Bool) : caAbHat t x = caEvol stepb stepA t x := rfl

lemma measurable_caAB (t : ℕ) : Measurable (caAB t) :=
  measurable_caEvol measurable_stepA measurable_stepB t

lemma measurable_caAb (t : ℕ) : Measurable (caAb t) :=
  measurable_caEvol measurable_stepA measurable_stepb t

lemma measurable_caaB (t : ℕ) : Measurable (caaB t) :=
  measurable_caEvol measurable_stepa measurable_stepB t

lemma measurable_caab (t : ℕ) : Measurable (caab t) :=
  measurable_caEvol measurable_stepa measurable_stepb t

lemma measurable_caAbHat (t : ℕ) : Measurable (caAbHat t) :=
  measurable_caEvol measurable_stepb measurable_stepA t

/-- Exact space-time spin-flip duality between $X^{\rm aB}_t$ and $\widehat{X}_t$ (`\eqref{hataB}`):
$X^{\rm aB}_t(i, j) = 1 - \widehat{X}_t(j, i)$ when $\widehat{X}_0(j, i) = 1 - X_0(i, j)$. -/
theorem caaB_eq_not_caAbHat_transpose (t : ℕ) (x : ℕ × ℕ → Bool) (i j : ℕ) :
    caaB t x (i, j) = !(caAbHat t (fun q ↦ !x (q.2, q.1)) (j, i)) := by
  induction t generalizing i j with
  | zero => simp [caaB, caAbHat]
  | succ k ih =>
    simp only [caaB_def, caAbHat_def] at ih
    by_cases hk : (k + 1) % 2 = 0
    · simp only [caaB, caAbHat, caEvol_succ_even _ _ k hk, stepa_def, stepb_def]
      rw [ih i j, ih (i + 1) j]
      simp [Bool.not_or]
    · simp only [caaB, caAbHat, caEvol_succ_odd _ _ k hk, stepB_def, stepA_def]
      rw [ih i (2 * j), ih i (2 * j + 1)]
      simp [Bool.not_and]

/-- Even-step `[0, 1]`-coupled rule `A` (`\eqref{AUrules}`): $\max(u(2i, j), u(2i + 1, j))$. -/
def stepUA (u : ℕ × ℕ → ℝ) : ℕ × ℕ → ℝ :=
  fun q ↦ max (u (2 * q.1, q.2)) (u (2 * q.1 + 1, q.2))

/-- Even-step `[0, 1]`-coupled rule `a` (`\eqref{AUrules}`): $\max(u(i, j), u(i + 1, j))$. -/
def stepUa (u : ℕ × ℕ → ℝ) : ℕ × ℕ → ℝ :=
  fun q ↦ max (u (q.1, q.2)) (u (q.1 + 1, q.2))

/-- Odd-step `[0, 1]`-coupled rule `B` (`\eqref{BUrules}`): $\min(u(i, 2j), u(i, 2j + 1))$. -/
def stepUB (u : ℕ × ℕ → ℝ) : ℕ × ℕ → ℝ :=
  fun q ↦ min (u (q.1, 2 * q.2)) (u (q.1, 2 * q.2 + 1))

/-- Odd-step `[0, 1]`-coupled rule `b` (`\eqref{BUrules}`): $\min(u(i, j), u(i, j + 1))$. -/
def stepUb (u : ℕ × ℕ → ℝ) : ℕ × ℕ → ℝ :=
  fun q ↦ min (u (q.1, q.2)) (u (q.1, q.2 + 1))

lemma stepUA_def (u : ℕ × ℕ → ℝ) (i j : ℕ) :
    stepUA u (i, j) = max (u (2 * i, j)) (u (2 * i + 1, j)) := rfl

lemma stepUa_def (u : ℕ × ℕ → ℝ) (i j : ℕ) :
    stepUa u (i, j) = max (u (i, j)) (u (i + 1, j)) := rfl

lemma stepUB_def (u : ℕ × ℕ → ℝ) (i j : ℕ) :
    stepUB u (i, j) = min (u (i, 2 * j)) (u (i, 2 * j + 1)) := rfl

lemma stepUb_def (u : ℕ × ℕ → ℝ) (i j : ℕ) :
    stepUb u (i, j) = min (u (i, j)) (u (i, j + 1)) := rfl

/-- Generic alternating `[0, 1]`-valued coupled cellular automaton (`\eqref{AUrules}`,
`\eqref{BUrules}`). -/
def caUEvol (ruleEven ruleOdd : (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ)) :
    ℕ → (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ)
  | 0, u => u
  | t + 1, u =>
    if (t + 1) % 2 = 0 then ruleEven (caUEvol ruleEven ruleOdd t u)
    else ruleOdd (caUEvol ruleEven ruleOdd t u)

@[simp] lemma caUEvol_zero (ruleEven ruleOdd : (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ)) (u : ℕ × ℕ → ℝ) :
    caUEvol ruleEven ruleOdd 0 u = u := rfl

lemma caUEvol_succ_even (ruleEven ruleOdd : (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ))
    (t : ℕ) (ht : (t + 1) % 2 = 0) (u : ℕ × ℕ → ℝ) :
    caUEvol ruleEven ruleOdd (t + 1) u = ruleEven (caUEvol ruleEven ruleOdd t u) := by
  simp [caUEvol, ht]

lemma caUEvol_succ_odd (ruleEven ruleOdd : (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ))
    (t : ℕ) (ht : (t + 1) % 2 ≠ 0) (u : ℕ × ℕ → ℝ) :
    caUEvol ruleEven ruleOdd (t + 1) u = ruleOdd (caUEvol ruleEven ruleOdd t u) := by
  simp [caUEvol, ht]

/-- Coupled `[0, 1]`-valued cellular automaton $U^{\rm AB}_t$. -/
def caUAB : ℕ → (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) := caUEvol stepUA stepUB

/-- Coupled `[0, 1]`-valued cellular automaton $U^{\rm Ab}_t$. -/
def caUAb : ℕ → (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) := caUEvol stepUA stepUb

/-- Coupled `[0, 1]`-valued cellular automaton $U^{\rm aB}_t$. -/
def caUaB : ℕ → (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) := caUEvol stepUa stepUB

/-- Coupled `[0, 1]`-valued cellular automaton $U^{\rm ab}_t$. -/
def caUab : ℕ → (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) := caUEvol stepUa stepUb

lemma caUAB_def (t : ℕ) (u : ℕ × ℕ → ℝ) : caUAB t u = caUEvol stepUA stepUB t u := rfl
lemma caUAb_def (t : ℕ) (u : ℕ × ℕ → ℝ) : caUAb t u = caUEvol stepUA stepUb t u := rfl
lemma caUaB_def (t : ℕ) (u : ℕ × ℕ → ℝ) : caUaB t u = caUEvol stepUa stepUB t u := rfl
lemma caUab_def (t : ℕ) (u : ℕ × ℕ → ℝ) : caUab t u = caUEvol stepUa stepUb t u := rfl

lemma measurable_stepUA : Measurable stepUA :=
  Measurable.of_eval fun q ↦
    (measurable_pi_apply (2 * q.1, q.2)).max (measurable_pi_apply (2 * q.1 + 1, q.2))

lemma measurable_stepUa : Measurable stepUa :=
  Measurable.of_eval fun q ↦
    (measurable_pi_apply (q.1, q.2)).max (measurable_pi_apply (q.1 + 1, q.2))

lemma measurable_stepUB : Measurable stepUB :=
  Measurable.of_eval fun q ↦
    (measurable_pi_apply (q.1, 2 * q.2)).min (measurable_pi_apply (q.1, 2 * q.2 + 1))

lemma measurable_stepUb : Measurable stepUb :=
  Measurable.of_eval fun q ↦
    (measurable_pi_apply (q.1, q.2)).min (measurable_pi_apply (q.1, q.2 + 1))

lemma measurable_caUEvol {ruleEven ruleOdd : (ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ)}
    (hEven : Measurable ruleEven) (hOdd : Measurable ruleOdd) (t : ℕ) :
    Measurable (caUEvol ruleEven ruleOdd t) := by
  induction t with
  | zero => exact measurable_id
  | succ k ih =>
    by_cases hk : (k + 1) % 2 = 0
    · rw [show caUEvol ruleEven ruleOdd (k + 1) = ruleEven ∘ caUEvol ruleEven ruleOdd k from
        funext fun u ↦ by simp [caUEvol, hk]]
      exact hEven.comp ih
    · rw [show caUEvol ruleEven ruleOdd (k + 1) = ruleOdd ∘ caUEvol ruleEven ruleOdd k from
        funext fun u ↦ by simp [caUEvol, hk]]
      exact hOdd.comp ih

/-- Threshold coupling identity (`\eqref{PU}`): thresholding `caUAB`, `caUAb`, `caUaB`, `caUab`
at level $p \in \mathbb{R}$ recovers the Boolean cellular automata `caAB`, `caAb`, `caaB`,
`caab`. -/
theorem decide_caU_le_eq (t : ℕ) (u : ℕ × ℕ → ℝ) (p : ℝ) (x₀ : ℕ × ℕ → Bool)
    (hx₀ : ∀ r, x₀ r = true ↔ u r ≤ p) (q : ℕ × ℕ) :
    (caUAB t u q ≤ p ↔ caAB t x₀ q = true) ∧
    (caUAb t u q ≤ p ↔ caAb t x₀ q = true) ∧
    (caUaB t u q ≤ p ↔ caaB t x₀ q = true) ∧
    (caUab t u q ≤ p ↔ caab t x₀ q = true) := by
  induction t generalizing q with
  | zero => simp [caUAB, caUAb, caUaB, caUab, caUEvol, caAB, caAb, caaB, caab, hx₀]
  | succ k ih =>
    by_cases hk : (k + 1) % 2 = 0
    · simp only [caUAB_def, caUAb_def, caUaB_def, caUab_def, caAB_def, caAb_def, caaB_def,
        caab_def, caUEvol, caEvol, hk, ↓reduceIte] at ih ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [stepUA, stepA, max_le_iff, Bool.and_eq_true]
        exact and_congr (ih (2 * q.1, q.2)).1 (ih (2 * q.1 + 1, q.2)).1
      · simp only [stepUA, stepA, max_le_iff, Bool.and_eq_true]
        exact and_congr (ih (2 * q.1, q.2)).2.1 (ih (2 * q.1 + 1, q.2)).2.1
      · simp only [stepUa, stepa, max_le_iff, Bool.and_eq_true]
        exact and_congr (ih (q.1, q.2)).2.2.1 (ih (q.1 + 1, q.2)).2.2.1
      · simp only [stepUa, stepa, max_le_iff, Bool.and_eq_true]
        exact and_congr (ih (q.1, q.2)).2.2.2 (ih (q.1 + 1, q.2)).2.2.2
    · simp only [caUAB_def, caUAb_def, caUaB_def, caUab_def, caAB_def, caAb_def, caaB_def,
        caab_def, caUEvol, caEvol, hk, ↓reduceIte] at ih ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [stepUB, stepB, min_le_iff, Bool.or_eq_true]
        exact or_congr (ih (q.1, 2 * q.2)).1 (ih (q.1, 2 * q.2 + 1)).1
      · simp only [stepUb, stepb, min_le_iff, Bool.or_eq_true]
        exact or_congr (ih (q.1, q.2)).2.1 (ih (q.1, q.2 + 1)).2.1
      · simp only [stepUB, stepB, min_le_iff, Bool.or_eq_true]
        exact or_congr (ih (q.1, 2 * q.2)).2.2.1 (ih (q.1, 2 * q.2 + 1)).2.2.1
      · simp only [stepUb, stepb, min_le_iff, Bool.or_eq_true]
        exact or_congr (ih (q.1, q.2)).2.2.2 (ih (q.1, q.2 + 1)).2.2.2

end DeterministicCA

end Papers.arxiv_2409_02660
