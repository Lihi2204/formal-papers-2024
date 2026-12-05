module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontally $k$-Decorated Paths and Postfix Stack Semantics

Combinatorial lattice path model and exact bivariate recurrence for relaxed $k$-ary trees,
together with the postfix stack child-tuple evaluator and stack-uniqueness theorem.

## Main declarations
* Horizontally $k$-decorated paths and relaxed recurrence: `PathStep`,
  `HorizDecoratedPath`, `HorizDecoratedPathAt`,
  `relaxedPathCount`, `relaxedPathCount_eq_add`,
  `relaxedPathCount_eq_zero`, `relaxedPathCount_zero_right`,
  `card_horizDecoratedPathAt`.
* Postfix stack semantics and stack uniqueness: `evalPathStackFrom`,
  `evalPathStack`, `evalPathStackFrom_invariant`,
  `evalPathStack_stack_length`, `evalPathStack_at_diag`,
  `pop_mem_emitted_iff_endsWith_horiz`,
  `pop_eq_replicate_zero_endsWith_horiz`.

## Source correspondence
* Section 2, Definition 6 (`main.tex:300–306`): horizontally $k$-decorated paths.
* Section 2, Proposition 8 and Table 1 (`\label{eq:relaxedNEsteps}`,
  `main.tex:368–399`): bivariate recurrence and initial values for horizontally $k$-decorated paths.
* Section 2, postfix stack child-tuple semantics (`main.tex:414–440`): stack invariant and
  uniqueness of emitted child tuples along `evalPathStack`.
-/

public section

namespace Papers.arxiv_2404_08415

/-! ### Horizontally $k$-decorated paths and relaxed bivariate recurrence -/

/-- Elementary step in the tail of a horizontally decorated lattice path: either an upward step
`(0, 1)` or a horizontal step `(1, 0)` decorated by the vertical level `cross` (`0 ≤ cross ≤ y`)
of the marked unit box below it. -/
inductive PathStep where
  /-- Upward step `(0, 1)`. -/
  | up : PathStep
  /-- Horizontal step `(1, 0)` carrying the vertical box index `cross` above `y = -1`. -/
  | horiz (cross : ℕ) : PathStep
  deriving DecidableEq, Repr

/-- Horizontal displacement (`x`-coordinate increment) of a list of path steps. -/
@[expose] def pathEndX : List PathStep → ℕ
  | [] => 0
  | .up :: s => pathEndX s
  | .horiz _ :: s => pathEndX s + 1

@[simp, grind =] theorem pathEndX_nil : pathEndX [] = 0 := by rfl
@[simp, grind =] theorem pathEndX_cons_up (s : List PathStep) :
    pathEndX (.up :: s) = pathEndX s := by rfl
@[simp, grind =] theorem pathEndX_cons_horiz (c : ℕ) (s : List PathStep) :
    pathEndX (.horiz c :: s) = pathEndX s + 1 := by rfl

@[simp, grind =]
theorem pathEndX_append (s₁ s₂ : List PathStep) :
    pathEndX (s₁ ++ s₂) = pathEndX s₁ + pathEndX s₂ := by
  induction s₁ with
  | nil => simp
  | cons step _ ih => cases step <;> simp [ih]; omega

@[simp, grind =]
theorem pathEndX_map_horiz (hs : List ℕ) : pathEndX (hs.map PathStep.horiz) = hs.length := by
  induction hs with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =]
theorem pathEndX_replicate_horiz (n c : ℕ) : pathEndX (List.replicate n (.horiz c)) = n := by
  induction n with | zero => rfl | succ n ih => rw [List.replicate_succ, pathEndX_cons_horiz, ih]

/-- Vertical displacement (`y`-coordinate increment) of a list of path steps. -/
@[expose] def pathEndY : List PathStep → ℕ
  | [] => 0
  | .up :: s => pathEndY s + 1
  | .horiz _ :: s => pathEndY s

@[simp, grind =] theorem pathEndY_nil : pathEndY [] = 0 := by rfl
@[simp, grind =] theorem pathEndY_cons_up (s : List PathStep) :
    pathEndY (.up :: s) = pathEndY s + 1 := by rfl
@[simp, grind =] theorem pathEndY_cons_horiz (c : ℕ) (s : List PathStep) :
    pathEndY (.horiz c :: s) = pathEndY s := by rfl

@[simp, grind =]
theorem pathEndY_append (s₁ s₂ : List PathStep) :
    pathEndY (s₁ ++ s₂) = pathEndY s₁ + pathEndY s₂ := by
  induction s₁ with
  | nil => simp
  | cons step _ ih => cases step <;> simp [ih]; omega

@[simp, grind =]
theorem pathEndY_map_horiz (hs : List ℕ) : pathEndY (hs.map PathStep.horiz) = 0 := by
  induction hs with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =]
theorem pathEndY_replicate_horiz (n c : ℕ) : pathEndY (List.replicate n (.horiz c)) = 0 := by
  induction n with | zero => rfl | succ n ih => rw [List.replicate_succ, pathEndY_cons_horiz, ih]

/-- Step-by-step validity for a `k`-decorated path tail from `(x, y)`. -/
@[expose] def IsHorizDecoratedFrom (k x y : ℕ) : List PathStep → Prop
  | [] => True
  | .up :: s => (k - 1) * (y + 1) ≤ x ∧ IsHorizDecoratedFrom k x (y + 1) s
  | .horiz c :: s => c < y + 1 ∧ IsHorizDecoratedFrom k (x + 1) y s

@[simp] theorem isHorizDecoratedFrom_nil (k x y : ℕ) : IsHorizDecoratedFrom k x y [] := trivial
@[simp, grind =] theorem isHorizDecoratedFrom_cons_up (k x y : ℕ) (s : List PathStep) :
    IsHorizDecoratedFrom k x y (.up :: s) ↔
      (k - 1) * (y + 1) ≤ x ∧ IsHorizDecoratedFrom k x (y + 1) s := by rfl
@[simp, grind =] theorem isHorizDecoratedFrom_cons_horiz (k x y c : ℕ) (s : List PathStep) :
    IsHorizDecoratedFrom k x y (.horiz c :: s) ↔
      c < y + 1 ∧ IsHorizDecoratedFrom k (x + 1) y s := by rfl

/-- Decidability of `IsHorizDecoratedFrom`. -/
@[instance_reducible]
def instDecidableIsHorizDecoratedFrom (k x y : ℕ) :
    ∀ (s : List PathStep), Decidable (IsHorizDecoratedFrom k x y s)
  | [] => isTrue trivial
  | .up :: s =>
    let _ := instDecidableIsHorizDecoratedFrom k x (y + 1) s
    inferInstanceAs (Decidable ((k - 1) * (y + 1) ≤ x ∧ IsHorizDecoratedFrom k x (y + 1) s))
  | .horiz c :: s =>
    let _ := instDecidableIsHorizDecoratedFrom k (x + 1) y s
    inferInstanceAs (Decidable (c < y + 1 ∧ IsHorizDecoratedFrom k (x + 1) y s))

attribute [scoped instance] instDecidableIsHorizDecoratedFrom

@[simp, grind =]
theorem isHorizDecoratedFrom_append (k x y : ℕ) (s₁ s₂ : List PathStep) :
    IsHorizDecoratedFrom k x y (s₁ ++ s₂) ↔
      IsHorizDecoratedFrom k x y s₁ ∧
        IsHorizDecoratedFrom k (x + pathEndX s₁) (y + pathEndY s₁) s₂ := by
  induction s₁ generalizing x y with
  | nil => simp
  | cons step s₁ ih =>
    cases step with
    | up =>
      simp only [List.cons_append, isHorizDecoratedFrom_cons_up, ih, pathEndX_cons_up,
        pathEndY_cons_up, and_assoc]
      rw [show y + 1 + pathEndY s₁ = y + (pathEndY s₁ + 1) by omega]
    | horiz c =>
      simp only [List.cons_append, isHorizDecoratedFrom_cons_horiz, ih, pathEndX_cons_horiz,
        pathEndY_cons_horiz, and_assoc]
      rw [show x + 1 + pathEndX s₁ = x + (pathEndX s₁ + 1) by omega]

/-- Any decorated path segment starting on or below `(k - 1) * y ≤ x` ends on or below the
diagonal `(k - 1) * y' ≤ x'`. -/
theorem diag_le_of_isHorizDecoratedFrom {k x y : ℕ} {s : List PathStep}
    (hxy : (k - 1) * y ≤ x) (hs : IsHorizDecoratedFrom k x y s) :
    (k - 1) * (y + pathEndY s) ≤ x + pathEndX s := by
  induction s generalizing x y with
  | nil => simpa using hxy
  | cons step s ih =>
    cases step with
    | up =>
      rw [pathEndX_cons_up, pathEndY_cons_up,
        show y + (pathEndY s + 1) = y + 1 + pathEndY s by omega]
      exact ih hs.1 hs.2
    | horiz c =>
      rw [pathEndX_cons_horiz, pathEndY_cons_horiz,
        show x + (pathEndX s + 1) = x + 1 + pathEndX s by omega]
      exact ih (by omega) hs.2

theorem isHorizDecoratedFrom_map_horiz {k x y : ℕ} {hs : List ℕ} :
    IsHorizDecoratedFrom k x y (hs.map PathStep.horiz) ↔ ∀ c ∈ hs, c < y + 1 := by
  induction hs generalizing x with | nil => simp | cons c hs ih => simp [ih]

theorem isHorizDecoratedFrom_replicate_horiz_zero (k x y n : ℕ) :
    IsHorizDecoratedFrom k x y (List.replicate n (.horiz 0)) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih => exact ⟨Nat.zero_lt_succ y, ih (x + 1)⟩

/-- Any valid horizontally `k`-decorated path with zero vertical displacement equals
`List.replicate (pathEndX s) (.horiz 0)`. -/
theorem eq_replicate_horiz_zero_of_pathEndY_eq_zero {k x : ℕ} {s : List PathStep}
    (hs : IsHorizDecoratedFrom k x 0 s) (hy : pathEndY s = 0) :
    s = List.replicate (pathEndX s) (.horiz 0) := by
  induction s generalizing x with
  | nil => rfl
  | cons step s ih =>
    cases step with
    | up => simp at hy
    | horiz c =>
      have hc : c = 0 := by have := hs.1; omega
      subst hc; rw [pathEndX_cons_horiz, List.replicate_succ, ← ih hs.2 hy]

/-- A horizontally `k`-decorated path from `(0, -1)` whose mandatory initial step is `.up` to
`(0, 0)`, followed by a valid step sequence `steps` staying on or below `(k - 1) * y ≤ x`. -/
@[ext]
structure HorizDecoratedPath (k : ℕ) where
  /-- Tail of steps from `(0, 0)` after removing the initial `.up` step `(0, -1) → (0, 0)`. -/
  steps : List PathStep
  /-- Step-by-step validity of `steps` starting from `(0, 0)`. -/
  decorated : IsHorizDecoratedFrom k 0 0 steps
  deriving DecidableEq

/-- Full step list from `(0, -1)` of a horizontally `k`-decorated path, beginning with `.up`. -/
@[expose] def HorizDecoratedPath.fullSteps {k : ℕ} (p : HorizDecoratedPath k) : List PathStep :=
  .up :: p.steps

/-- Horizontal endpoint coordinate `x` of a horizontally `k`-decorated path. -/
@[expose] def HorizDecoratedPath.endX {k : ℕ} (p : HorizDecoratedPath k) : ℕ := pathEndX p.steps

theorem HorizDecoratedPath.endX_def {k : ℕ} (p : HorizDecoratedPath k) :
    p.endX = pathEndX p.steps := by rfl

/-- Vertical endpoint coordinate `y` of a horizontally `k`-decorated path. -/
@[expose] def HorizDecoratedPath.endY {k : ℕ} (p : HorizDecoratedPath k) : ℕ := pathEndY p.steps

theorem HorizDecoratedPath.endY_def {k : ℕ} (p : HorizDecoratedPath k) :
    p.endY = pathEndY p.steps := by rfl

/-- Every horizontally `k`-decorated path ends on or below `(k - 1) * y ≤ x`. -/
theorem HorizDecoratedPath.diag_le {k : ℕ} (p : HorizDecoratedPath k) :
    (k - 1) * p.endY ≤ p.endX := by
  simpa [endX, endY] using diag_le_of_isHorizDecoratedFrom (Nat.zero_le 0) p.decorated

/-- Horizontally `k`-decorated paths ending at `(n, m)`. -/
structure HorizDecoratedPathAt (k n m : ℕ) extends HorizDecoratedPath k where
  /-- Horizontal endpoint equals `n`. -/
  endX_eq : toHorizDecoratedPath.endX = n
  /-- Vertical endpoint equals `m`. -/
  endY_eq : toHorizDecoratedPath.endY = m
  deriving DecidableEq

@[ext]
theorem HorizDecoratedPathAt.ext {k n m : ℕ} {p q : HorizDecoratedPathAt k n m}
    (h : p.steps = q.steps) : p = q := by
  cases p; cases q; have hpq := HorizDecoratedPath.ext h; subst hpq; rfl

/-- A horizontally `k`-decorated path ending at `(n, 0)` is uniquely `H^n` with all crosses `0`. -/
def horizDecoratedPathAtZeroEquiv (k n : ℕ) : HorizDecoratedPathAt k n 0 ≃ Unit where
  toFun _ := ()
  invFun _ :=
    { steps := List.replicate n (.horiz 0)
      decorated := isHorizDecoratedFrom_replicate_horiz_zero k 0 0 n
      endX_eq := pathEndX_replicate_horiz n 0
      endY_eq := pathEndY_replicate_horiz n 0 }
  left_inv p := by
    ext1; dsimp only
    have hx : pathEndX p.steps = n := p.endX_eq
    have hy : pathEndY p.steps = 0 := p.endY_eq
    rw [eq_replicate_horiz_zero_of_pathEndY_eq_zero p.decorated hy, hx]
  right_inv _ := rfl

private def peelZeroLeft (k m : ℕ) :
    ∀ (r : List PathStep),
      IsHorizDecoratedFrom k 0 0 r.reverse →
      pathEndX r.reverse = 0 → pathEndY r.reverse = m + 1 →
      { _u : Unit // (k - 1) * (m + 1) ≤ 0 } × HorizDecoratedPathAt k 0 m
  | [], _, _, hy => by simp at hy
  | .horiz _ :: _, _, hx, _ => by simp at hx
  | .up :: rest, hdec, hx, hy =>
    have hx' : pathEndX rest.reverse = 0 := by simpa using hx
    have hy' : pathEndY rest.reverse = m := by simp at hy; omega
    have hv : IsHorizDecoratedFrom k 0 0 rest.reverse ∧ (k - 1) * (m + 1) ≤ 0 := by
      simp only [List.reverse_cons, isHorizDecoratedFrom_append, hx', hy', Nat.zero_add,
        isHorizDecoratedFrom_cons_up, isHorizDecoratedFrom_nil, and_true] at hdec
      exact hdec
    (⟨(), hv.2⟩, ⟨⟨rest.reverse, hv.1⟩, hx', hy'⟩)

/-- Last-step decomposition of horizontally `k`-decorated paths ending at `(0, m + 1)`. -/
def horizDecoratedPathAtZeroLeftEquiv (k m : ℕ) :
    HorizDecoratedPathAt k 0 (m + 1) ≃
      { _u : Unit // (k - 1) * (m + 1) ≤ 0 } × HorizDecoratedPathAt k 0 m where
  toFun p := peelZeroLeft k m p.steps.reverse
    (by simpa using p.decorated)
    (by simpa [HorizDecoratedPath.endX] using p.endX_eq)
    (by simpa [HorizDecoratedPath.endY] using p.endY_eq)
  invFun q :=
    { steps := q.2.steps ++ [.up]
      decorated := by
        rw [isHorizDecoratedFrom_append]
        have hx : pathEndX q.2.steps = 0 := q.2.endX_eq
        have hy : pathEndY q.2.steps = m := q.2.endY_eq
        simpa [hx, hy] using And.intro q.2.decorated q.1.2
      endX_eq := by
        have hx : pathEndX q.2.steps = 0 := q.2.endX_eq; simp [HorizDecoratedPath.endX, hx]
      endY_eq := by
        have hy : pathEndY q.2.steps = m := q.2.endY_eq; simp [HorizDecoratedPath.endY, hy] }
  left_inv p := by
    ext1; dsimp only
    have hgen : ∀ (r : List PathStep) hdec hx hy,
        (peelZeroLeft k m r hdec hx hy).2.steps ++ [.up] = r.reverse := by
      intro r hdec hx hy
      cases r with
      | nil => simp at hy
      | cons step rest => cases step with | horiz c => simp at hx | up => simp [peelZeroLeft]
    exact (hgen p.steps.reverse _ _ _).trans (List.reverse_reverse p.steps)
  right_inv := by
    rintro ⟨⟨⟨⟩, hdiag⟩, q⟩; dsimp only
    have hconcat : (q.steps ++ [PathStep.up]).reverse = .up :: q.steps.reverse :=
      List.reverse_concat
    have hgen : ∀ (r : List PathStep) hdec hx hy, r = .up :: q.steps.reverse →
        peelZeroLeft k m r hdec hx hy = (⟨(), hdiag⟩, q) := by
      rintro _ hdec hx hy rfl
      simp only [peelZeroLeft]
      exact Prod.ext rfl (HorizDecoratedPathAt.ext (List.reverse_reverse q.steps))
    exact hgen _ _ _ _ hconcat

private def peelSucc (k n m : ℕ) :
    ∀ (r : List PathStep),
      IsHorizDecoratedFrom k 0 0 r.reverse →
      pathEndX r.reverse = n + 1 → pathEndY r.reverse = m + 1 →
      ({ _u : Unit // (k - 1) * (m + 1) ≤ n + 1 } × HorizDecoratedPathAt k (n + 1) m) ⊕
        (Fin (m + 2) × HorizDecoratedPathAt k n (m + 1))
  | [], _, _, hy => by simp at hy
  | .up :: rest, hdec, hx, hy =>
    have hx' : pathEndX rest.reverse = n + 1 := by simpa using hx
    have hy' : pathEndY rest.reverse = m := by simp at hy; omega
    have hv : IsHorizDecoratedFrom k 0 0 rest.reverse ∧ (k - 1) * (m + 1) ≤ n + 1 := by
      simp only [List.reverse_cons, isHorizDecoratedFrom_append, hx', hy', Nat.zero_add,
        isHorizDecoratedFrom_cons_up, isHorizDecoratedFrom_nil, and_true] at hdec
      exact hdec
    Sum.inl (⟨(), hv.2⟩, ⟨⟨rest.reverse, hv.1⟩, hx', hy'⟩)
  | .horiz c :: rest, hdec, hx, hy =>
    have hx' : pathEndX rest.reverse = n := by simp at hx; omega
    have hy' : pathEndY rest.reverse = m + 1 := by simpa using hy
    have hv : IsHorizDecoratedFrom k 0 0 rest.reverse ∧ c < m + 2 := by
      simp only [List.reverse_cons, isHorizDecoratedFrom_append, hx', hy', Nat.zero_add,
        isHorizDecoratedFrom_cons_horiz, isHorizDecoratedFrom_nil, and_true] at hdec
      exact hdec
    Sum.inr (⟨c, hv.2⟩, ⟨⟨rest.reverse, hv.1⟩, hx', hy'⟩)

private def unpeelSucc (k n m : ℕ) :
    ({ _u : Unit // (k - 1) * (m + 1) ≤ n + 1 } × HorizDecoratedPathAt k (n + 1) m) ⊕
      (Fin (m + 2) × HorizDecoratedPathAt k n (m + 1)) →
      HorizDecoratedPathAt k (n + 1) (m + 1)
  | Sum.inl (hdiag, q) =>
    { steps := q.steps ++ [.up]
      decorated := by
        rw [isHorizDecoratedFrom_append]
        have hx : pathEndX q.steps = n + 1 := q.endX_eq
        have hy : pathEndY q.steps = m := q.endY_eq
        simpa [hx, hy] using And.intro q.decorated hdiag.2
      endX_eq := by
        have hx : pathEndX q.steps = n + 1 := q.endX_eq; simp [HorizDecoratedPath.endX, hx]
      endY_eq := by
        have hy : pathEndY q.steps = m := q.endY_eq; simp [HorizDecoratedPath.endY, hy] }
  | Sum.inr (c, q) =>
    { steps := q.steps ++ [.horiz c.val]
      decorated := by
        rw [isHorizDecoratedFrom_append]
        have hy : pathEndY q.steps = m + 1 := q.endY_eq
        refine ⟨q.decorated, ?_⟩
        simp only [hy, Nat.zero_add, isHorizDecoratedFrom_cons_horiz, isHorizDecoratedFrom_nil,
          and_true]
        exact c.isLt
      endX_eq := by
        have hx : pathEndX q.steps = n := q.endX_eq; simp [HorizDecoratedPath.endX, hx]
      endY_eq := by
        have hy : pathEndY q.steps = m + 1 := q.endY_eq; simp [HorizDecoratedPath.endY, hy] }

/-- Last-step decomposition of horizontally `k`-decorated paths ending at `(n + 1, m + 1)`. -/
def horizDecoratedPathAtSuccEquiv (k n m : ℕ) :
    HorizDecoratedPathAt k (n + 1) (m + 1) ≃
      ({ _u : Unit // (k - 1) * (m + 1) ≤ n + 1 } × HorizDecoratedPathAt k (n + 1) m) ⊕
        (Fin (m + 2) × HorizDecoratedPathAt k n (m + 1)) where
  toFun p := peelSucc k n m p.steps.reverse
    (by simpa using p.decorated)
    (by simpa [HorizDecoratedPath.endX] using p.endX_eq)
    (by simpa [HorizDecoratedPath.endY] using p.endY_eq)
  invFun := unpeelSucc k n m
  left_inv p := by
    ext1; dsimp only
    have hgen : ∀ (r : List PathStep) hdec hx hy,
        (unpeelSucc k n m (peelSucc k n m r hdec hx hy)).steps = r.reverse := by
      intro r hdec hx hy
      cases r with
      | nil => simp at hy
      | cons step rest => cases step <;> simp [peelSucc, unpeelSucc]
    exact (hgen p.steps.reverse _ _ _).trans (List.reverse_reverse p.steps)
  right_inv := by
    rintro (⟨⟨⟨⟩, hdiag⟩, q⟩ | ⟨c, q⟩)
    · dsimp only [unpeelSucc]
      have hconcat : (q.steps ++ [PathStep.up]).reverse = .up :: q.steps.reverse :=
        List.reverse_concat
      have hgen : ∀ (r : List PathStep) hdec hx hy, r = .up :: q.steps.reverse →
          peelSucc k n m r hdec hx hy = Sum.inl (⟨(), hdiag⟩, q) := by
        rintro _ hdec hx hy rfl; simp only [peelSucc]; apply congrArg Sum.inl
        exact Prod.ext rfl (HorizDecoratedPathAt.ext (List.reverse_reverse q.steps))
      exact hgen _ _ _ _ hconcat
    · dsimp only [unpeelSucc]
      have hconcat : (q.steps ++ [PathStep.horiz c.val]).reverse =
          .horiz c.val :: q.steps.reverse := List.reverse_concat
      have hgen : ∀ (r : List PathStep) hdec hx hy, r = .horiz c.val :: q.steps.reverse →
          peelSucc k n m r hdec hx hy = Sum.inr (c, q) := by
        rintro _ hdec hx hy rfl; simp only [peelSucc]; apply congrArg Sum.inr
        exact Prod.ext rfl (HorizDecoratedPathAt.ext (List.reverse_reverse q.steps))
      exact hgen _ _ _ _ hconcat

@[instance_reducible]
private def fintypeHorizAtLen (k : ℕ) :
    ∀ (L n m : ℕ), n + m = L → Fintype (HorizDecoratedPathAt k n m)
  | 0, n, 0, _ => Fintype.ofEquiv Unit (horizDecoratedPathAtZeroEquiv k n).symm
  | 0, _, _ + 1, h => absurd h (by omega)
  | _ + 1, n, 0, _ => Fintype.ofEquiv Unit (horizDecoratedPathAtZeroEquiv k n).symm
  | L + 1, 0, m + 1, h =>
    let _ := fintypeHorizAtLen k L 0 m (by omega)
    Fintype.ofEquiv _ (horizDecoratedPathAtZeroLeftEquiv k m).symm
  | L + 1, n + 1, m + 1, h =>
    let _ := fintypeHorizAtLen k L (n + 1) m (by omega)
    let _ := fintypeHorizAtLen k L n (m + 1) (by omega)
    Fintype.ofEquiv _ (horizDecoratedPathAtSuccEquiv k n m).symm

/-- Finite enumeration instance for horizontally `k`-decorated paths ending at `(n, m)`. -/
@[instance_reducible]
def instFintypeHorizDecoratedPathAt (k n m : ℕ) : Fintype (HorizDecoratedPathAt k n m) :=
  fintypeHorizAtLen k (n + m) n m rfl

attribute [scoped instance] instFintypeHorizDecoratedPathAt

/-- Number `r_{n, m}` of horizontally `k`-decorated paths ending at `(n, m)` for `2 ≤ k`. -/
def relaxedPathCount (k : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 =>
    if n + 1 < (k - 1) * (m + 1) then 0
    else relaxedPathCount k (n + 1) m + (m + 2) * relaxedPathCount k n (m + 1)
termination_by n m => n + m

@[simp, grind =]
theorem relaxedPathCount_zero_right (k n : ℕ) : relaxedPathCount k n 0 = 1 := by
  rw [relaxedPathCount]

/-- Vanishing `r_{n, m} = 0` strictly above the diagonal `y = x / (k - 1)`. -/
theorem relaxedPathCount_eq_zero {k n m : ℕ} (h : n < (k - 1) * m) :
    relaxedPathCount k n m = 0 := by
  cases m with
  | zero => simp at h
  | succ m =>
    cases n with | zero => rw [relaxedPathCount] | succ n => rw [relaxedPathCount, ite_eq_left h]

/-- Bivariate step recurrence `r_{n, m} = r_{n, m - 1} + (m + 1) r_{n - 1, m}` on or below the
diagonal `(k - 1) * m ≤ n` for `1 ≤ m` and `1 ≤ n`. -/
theorem relaxedPathCount_eq_add {k n m : ℕ} (hm : 1 ≤ m) (hdiag : (k - 1) * m ≤ n)
    (hn : 1 ≤ n) :
    relaxedPathCount k n m =
      relaxedPathCount k n (m - 1) + (m + 1) * relaxedPathCount k (n - 1) m := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [relaxedPathCount, ite_eq_right (by omega)]; rfl

/-- Bijective enumeration: for `2 ≤ k`, the number of horizontally `k`-decorated paths ending at
`(n, m)` equals `relaxedPathCount k n m`. -/
theorem card_horizDecoratedPathAt {k : ℕ} (hk : 2 ≤ k) (n m : ℕ) :
    Fintype.card (HorizDecoratedPathAt k n m) = relaxedPathCount k n m := by
  induction hsum : n + m using Nat.strong_induction_on generalizing n m with
  | _ s ih =>
    subst hsum
    cases m with
    | zero =>
      rw [Fintype.card_congr (horizDecoratedPathAtZeroEquiv k n), Fintype.card_unit,
        relaxedPathCount_zero_right]
    | succ m =>
      cases n with
      | zero =>
        rw [Fintype.card_congr (horizDecoratedPathAtZeroLeftEquiv k m), Fintype.card_prod,
          relaxedPathCount]
        have hfalse : ¬ (k - 1) * (m + 1) ≤ 0 := by
          have h1 : 1 * 1 ≤ (k - 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega); omega
        have hc0 : Fintype.card { _u : Unit // (k - 1) * (m + 1) ≤ 0 } = 0 :=
          Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ hfalse x.2⟩
        rw [hc0, zero_mul]
      | succ n =>
        rw [Fintype.card_congr (horizDecoratedPathAtSuccEquiv k n m), Fintype.card_sum,
          Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
          ih (n + 1 + m) (by omega) (n + 1) m rfl,
          ih (n + (m + 1)) (by omega) n (m + 1) rfl]
        by_cases hlt : n + 1 < (k - 1) * (m + 1)
        · have hc0 : Fintype.card { _u : Unit // (k - 1) * (m + 1) ≤ n + 1 } = 0 :=
            Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ Nat.not_le_of_gt hlt x.2⟩
          rw [relaxedPathCount, ite_eq_left hlt, hc0, zero_mul,
            relaxedPathCount_eq_zero (by omega), mul_zero, add_zero]
        · have hle : (k - 1) * (m + 1) ≤ n + 1 := Nat.le_of_not_lt hlt
          have hc1 : Fintype.card { _u : Unit // (k - 1) * (m + 1) ≤ n + 1 } = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨(), hle⟩, fun ⟨⟨⟩, _⟩ ↦ rfl⟩
          rw [relaxedPathCount, ite_eq_right hlt, hc1, one_mul]

private def genericNextRow (stepFn : ℕ → ℤ → ℤ → ℤ → ℤ) (x : ℕ) (acc : ℤ) :
    List ℤ → List ℤ → List ℤ
  | prevX :: rest, prevKm :: restKm =>
    let val := stepFn x acc prevX prevKm
    val :: genericNextRow stepFn (x + 1) val rest restKm
  | _, _ => []

private lemma genericNextRow_spec (f : ℕ → ℤ) (stepFn : ℕ → ℤ → ℤ → ℤ → ℤ)
    (g h : ℕ → ℤ) (hrec : ∀ x : ℕ, stepFn x (f (x - 1)) (g x) (h x) = f x)
    (N x : ℕ) (hx : 1 ≤ x) :
    genericNextRow stepFn x (f (x - 1))
      ((List.range N).map (fun i ↦ g (x + i))) ((List.range N).map (fun i ↦ h (x + i))) =
      (List.range N).map (fun i ↦ f (x + i)) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero, genericNextRow, hrec]
    congr 1
    have h1 : ((fun i ↦ g (x + i)) ∘ Nat.succ) = fun i ↦ g (x + 1 + i) := by
      funext i; dsimp only [Function.comp_apply]; congr 1; omega
    have h2 : ((fun i ↦ h (x + i)) ∘ Nat.succ) = fun i ↦ h (x + 1 + i) := by
      funext i; dsimp only [Function.comp_apply]; congr 1; omega
    have h3 : ((fun i ↦ f (x + i)) ∘ Nat.succ) = fun i ↦ f (x + 1 + i) := by
      funext i; dsimp only [Function.comp_apply]; congr 1; omega
    rw [h1, h2, h3]
    simpa [Nat.add_sub_cancel] using ih (x + 1) (by omega)

private lemma genericNextRow_take_eq (stepFn : ℕ → ℤ → ℤ → ℤ → ℤ) :
    ∀ (N : ℕ) (a b : List ℤ) (x : ℕ) (acc : ℤ),
      a.length = N → b.length ≥ N →
      genericNextRow stepFn x acc a b = genericNextRow stepFn x acc a (b.take N) := by
  intro N a
  induction a generalizing N with
  | nil => intro b x acc ha _; cases N with | zero => simp [genericNextRow] | succ _ => simp at ha
  | cons a0 ar iha =>
    intro b x acc ha hb
    cases N with
    | zero => simp at ha
    | succ N' =>
      cases b with
      | nil => simp at hb
      | cons b0 br =>
        simp only [List.take_succ_cons, genericNextRow]
        congr 1; exact iha N' br (x + 1) _ (by simp at ha; omega) (by simp at hb; omega)

private def relaxedRowDP (k N : ℕ) : ℕ → List ℤ
  | 0 => List.replicate (N + 1) 1
  | m + 1 =>
    let prev := relaxedRowDP k N m
    0 :: genericNextRow
      (fun x acc prevX _ ↦ if x < (k - 1) * (m + 1) then 0 else prevX + ((m : ℤ) + 2) * acc)
      1 0 prev.tail prev.tail

private lemma relaxedRowDP_spec {k : ℕ} (hk : 2 ≤ k) (N m : ℕ) :
    relaxedRowDP k N m = (List.range (N + 1)).map (fun x ↦ (relaxedPathCount k x m : ℤ)) := by
  induction m with
  | zero => apply List.ext_getElem <;> simp [relaxedRowDP]
  | succ m ih =>
    rw [relaxedRowDP, ih]
    have h0 : (relaxedPathCount k 0 (m + 1) : ℤ) = 0 := by rw [relaxedPathCount]; rfl
    have hstep := genericNextRow_spec
      (fun x ↦ (relaxedPathCount k x (m + 1) : ℤ))
      (fun x acc prevX _ ↦ if x < (k - 1) * (m + 1) then 0 else prevX + ((m : ℤ) + 2) * acc)
      (fun x ↦ (relaxedPathCount k x m : ℤ)) (fun x ↦ (relaxedPathCount k x m : ℤ))
      (fun x ↦ by
        cases x with
        | zero =>
          have hlt0 : 0 < (k - 1) * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
          rw [ite_eq_left hlt0, relaxedPathCount]; rfl
        | succ x =>
          rw [relaxedPathCount]
          split_ifs <;> [rfl; (simp only [Nat.add_sub_cancel]; push_cast; ring)])
      N 1 (by omega)
    rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    simp only [List.map_cons, List.map_map]
    rw [h0]; congr 1
    have hf : ((fun x ↦ (relaxedPathCount k x m : ℤ)) ∘ Nat.succ) =
        fun i ↦ (relaxedPathCount k (1 + i) m : ℤ) := by
      funext i; dsimp only [Function.comp_apply]; congr 2; omega
    have hg : ((fun x ↦ (relaxedPathCount k x (m + 1) : ℤ)) ∘ Nat.succ) =
        fun i ↦ (relaxedPathCount k (1 + i) (m + 1) : ℤ) := by
      funext i; dsimp only [Function.comp_apply]; congr 2; omega
    rw [hf, hg]; simpa [h0] using hstep

private lemma relaxedPathCount_eq_dp {k : ℕ} (hk : 2 ≤ k) (n m : ℕ) :
    (relaxedPathCount k n m : ℤ) = (relaxedRowDP k n m).getLastD 0 := by
  have hspec := relaxedRowDP_spec hk n m
  rw [List.range_succ, List.map_append, List.map_singleton] at hspec
  rw [hspec, List.getLastD_concat]

/-- Initial values of `r_{(2 - 1) n, n}` for binary relaxed trees (`k = 2`, `n = 0..6`). -/
theorem relaxedPathCount_table_k2 :
    (List.range 7).map (fun n ↦ relaxedPathCount 2 ((2 - 1) * n) n) =
      [1, 1, 3, 16, 127, 1363, 18628] := by
  apply List.map_injective_iff.mpr (Nat.cast_injective (R := ℤ))
  simp_rw [List.map_map, Function.comp_def, relaxedPathCount_eq_dp (k := 2) (by omega)]
  decide

/-- Initial values of `r_{(3 - 1) n, n}` for ternary relaxed trees (`k = 3`, `n = 0..5`). -/
theorem relaxedPathCount_table_k3 :
    (List.range 6).map (fun n ↦ relaxedPathCount 3 ((3 - 1) * n) n) =
      [1, 1, 7, 139, 5711, 408354] := by
  apply List.map_injective_iff.mpr (Nat.cast_injective (R := ℤ))
  simp_rw [List.map_map, Function.comp_def, relaxedPathCount_eq_dp (k := 3) (by omega)]
  decide

/-- Initial values of `r_{(4 - 1) n, n}` for quaternary relaxed trees (`k = 4`, `n = 0..5`). -/
theorem relaxedPathCount_table_k4 :
    (List.range 6).map (fun n ↦ relaxedPathCount 4 ((4 - 1) * n) n) =
      [1, 1, 15, 1000, 189035, 79278446] := by
  apply List.map_injective_iff.mpr (Nat.cast_injective (R := ℤ))
  simp_rw [List.map_map, Function.comp_def, relaxedPathCount_eq_dp (k := 4) (by omega)]
  decide

/-- Initial values of `r_{(5 - 1) n, n}` for `5`-ary relaxed trees (`k = 5`, `n = 0..5`). -/
theorem relaxedPathCount_table_k5 :
    (List.range 6).map (fun n ↦ relaxedPathCount 5 ((5 - 1) * n) n) =
      [1, 1, 31, 6631, 5470431, 12703473581] := by
  apply List.map_injective_iff.mpr (Nat.cast_injective (R := ℤ))
  simp_rw [List.map_map, Function.comp_def, relaxedPathCount_eq_dp (k := 5) (by omega)]
  decide

/-! ### Postfix stack child-tuple semantics -/

/-- Postfix stack evaluator tracking `(stack, emitted)` along a path tail starting at height `y`
with active spine stack `stack` and emitted child tuples `emitted`. -/
@[expose] def evalPathStackFrom (k : ℕ) :
    ℕ → List ℕ → List (List ℕ) → List PathStep → List ℕ × List (List ℕ)
  | _, stack, emitted, [] => (stack, emitted)
  | y, stack, emitted, .horiz c :: rest => evalPathStackFrom k y (c :: stack) emitted rest
  | y, stack, emitted, .up :: rest =>
    evalPathStackFrom k (y + 1) ((y + 1) :: stack.drop k)
      (emitted ++ [(stack.take k).reverse]) rest

@[simp, grind =] theorem evalPathStackFrom_nil (k y : ℕ) (stack : List ℕ)
    (emitted : List (List ℕ)) : evalPathStackFrom k y stack emitted [] = (stack, emitted) := by rfl
@[simp, grind =] theorem evalPathStackFrom_cons_horiz (k y c : ℕ) (stack : List ℕ)
    (emitted : List (List ℕ)) (rest : List PathStep) :
    evalPathStackFrom k y stack emitted (.horiz c :: rest) =
      evalPathStackFrom k y (c :: stack) emitted rest := by rfl
@[simp, grind =] theorem evalPathStackFrom_cons_up (k y : ℕ) (stack : List ℕ)
    (emitted : List (List ℕ)) (rest : List PathStep) :
    evalPathStackFrom k y stack emitted (.up :: rest) =
      evalPathStackFrom k (y + 1) ((y + 1) :: stack.drop k)
        (emitted ++ [(stack.take k).reverse]) rest := by rfl

@[simp, grind =]
theorem evalPathStackFrom_append (k y : ℕ) (stack : List ℕ) (emitted : List (List ℕ))
    (s₁ s₂ : List PathStep) :
    evalPathStackFrom k y stack emitted (s₁ ++ s₂) =
      let res := evalPathStackFrom k y stack emitted s₁
      evalPathStackFrom k (y + pathEndY s₁) res.1 res.2 s₂ := by
  induction s₁ generalizing y stack emitted with
  | nil => simp
  | cons step s₁ ih =>
    cases step with
    | horiz c => simp [ih]
    | up =>
      simp only [List.cons_append, evalPathStackFrom_cons_up, ih, pathEndY_cons_up]
      rw [show y + 1 + pathEndY s₁ = y + (pathEndY s₁ + 1) by omega]

/-- Postfix stack evaluator starting from `([0], [])` at `(0, 0)`. -/
@[expose] def evalPathStack (k : ℕ) (s : List PathStep) : List ℕ × List (List ℕ) :=
  evalPathStackFrom k 0 [0] [] s

theorem evalPathStack_def (k : ℕ) (s : List PathStep) :
    evalPathStack k s = evalPathStackFrom k 0 [0] [] s := by rfl

/-- Stack-length, entry-bound, and emitted-length invariants along any valid decorated segment. -/
theorem evalPathStackFrom_invariant {k x y : ℕ} (hk : 2 ≤ k) (stack : List ℕ)
    (emitted : List (List ℕ)) (s : List PathStep)
    (hdiag : (k - 1) * y ≤ x) (hlen : stack.length + (k - 1) * y = 1 + x)
    (hle : ∀ w ∈ stack, w ≤ y) (hs : IsHorizDecoratedFrom k x y s) :
    let res := evalPathStackFrom k y stack emitted s
    res.1.length + (k - 1) * (y + pathEndY s) = 1 + (x + pathEndX s) ∧
      1 ≤ res.1.length ∧
      (∀ w ∈ res.1, w ≤ y + pathEndY s) ∧
      res.2.length = emitted.length + pathEndY s ∧
      (∀ tup ∈ res.2, tup ∈ emitted ∨ (tup.length = k ∧ ∀ w ∈ tup, w ≤ y + pathEndY s)) := by
  induction s generalizing x y stack emitted with
  | nil =>
    dsimp only; simp only [evalPathStackFrom_nil, pathEndX_nil, pathEndY_nil, Nat.add_zero]
    exact ⟨hlen, by omega, hle, trivial, fun _ ht ↦ Or.inl ht⟩
  | cons step s ih =>
    cases step with
    | horiz c =>
      have hc : c < y + 1 := hs.1
      have hle' : ∀ w ∈ c :: stack, w ≤ y := fun w hw ↦ by
        rcases List.mem_cons.mp hw with rfl | hw'
        · omega
        · exact hle w hw'
      simpa [Nat.add_assoc, Nat.add_comm 1] using
        ih (c :: stack) emitted (x := x + 1) (y := y) (by omega) (by simp; omega) hle' hs.2
    | up =>
      dsimp only
      have hup : (k - 1) * (y + 1) ≤ x := hs.1
      have hmul : (k - 1) * (y + 1) = (k - 1) * y + (k - 1) := by ring
      have hk_le : k ≤ stack.length := by omega
      have htake_len : (stack.take k).reverse.length = k := by
        rw [List.length_reverse, List.length_take, Nat.min_eq_left hk_le]
      have hlen' : ((y + 1) :: stack.drop k).length + (k - 1) * (y + 1) = 1 + x := by
        rw [List.length_cons, List.length_drop]; omega
      have hle' : ∀ w ∈ (y + 1) :: stack.drop k, w ≤ y + 1 := fun w hw ↦ by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact le_rfl
        · exact (hle w (List.mem_of_mem_drop hw')).trans (Nat.le_succ y)
      rcases ih ((y + 1) :: stack.drop k) (emitted ++ [(stack.take k).reverse])
        (x := x) (y := y + 1) hup hlen' hle' hs.2 with ⟨h1, h2, h3, h4, h5⟩
      have hy_comm : y + (pathEndY s + 1) = y + 1 + pathEndY s := by omega
      refine ⟨by simpa [hy_comm] using h1, h2, fun w hw ↦ ?_, by simp at h4 ⊢; omega, ?_⟩
      · simpa [pathEndY_cons_up, hy_comm] using h3 w hw
      · intro tup htup
        rcases h5 tup htup with hmem | ⟨htlen, htle⟩
        · rcases List.mem_append.mp hmem with hold | hnew
          · exact Or.inl hold
          · rw [List.mem_singleton] at hnew; subst hnew
            exact Or.inr ⟨htake_len, fun w hw ↦ by
              rw [pathEndY_cons_up]
              exact (hle w (List.mem_of_mem_take (List.mem_reverse.mp hw))).trans (by omega)⟩
        · exact Or.inr ⟨htlen, fun w hw ↦ by simpa [pathEndY_cons_up, hy_comm] using htle w hw⟩

theorem evalPathStack_stack_length {k : ℕ} (hk : 2 ≤ k) (p : HorizDecoratedPath k) :
    (evalPathStack k p.steps).1.length + (k - 1) * p.endY = 1 + p.endX ∧
      1 ≤ (evalPathStack k p.steps).1.length := by
  have h := evalPathStackFrom_invariant hk [0] [] p.steps (Nat.zero_le 0) (by simp)
    (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact le_rfl) p.decorated
  simpa [evalPathStack, HorizDecoratedPath.endX, HorizDecoratedPath.endY] using And.intro h.1 h.2.1

/-- At the diagonal endpoint `(n, m) = ((k - 1) * n₀, n₀)`, the postfix stack collapses to `[n₀]`
and the emitted list has length `n₀`. -/
theorem evalPathStack_at_diag {k n₀ : ℕ} (hk : 2 ≤ k)
    (p : HorizDecoratedPathAt k ((k - 1) * n₀) n₀) :
    (evalPathStack k p.steps).1 = [n₀] ∧ (evalPathStack k p.steps).2.length = n₀ := by
  have hinv := evalPathStackFrom_invariant hk [0] [] p.steps (Nat.zero_le 0) (by simp)
    (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact le_rfl) p.decorated
  rcases hinv with ⟨hlen, _, _, hemit, _⟩
  have hx : pathEndX p.steps = (k - 1) * n₀ := p.endX_eq
  have hy : pathEndY p.steps = n₀ := p.endY_eq
  rw [hx, hy, Nat.zero_add] at hlen; rw [hy, List.length_nil, Nat.zero_add] at hemit
  have hlen1 : (evalPathStack k p.steps).1.length = 1 := by
    change (evalPathStackFrom k 0 [0] [] p.steps).1.length = 1; omega
  refine ⟨?_, by simpa [evalPathStack] using hemit⟩
  cases n₀ with
  | zero =>
    have hrep := eq_replicate_horiz_zero_of_pathEndY_eq_zero p.decorated hy
    have hxn : pathEndX p.steps = 0 := by simpa using hx
    rw [hxn, List.replicate_zero] at hrep; rw [hrep]; rfl
  | succ n₀ =>
    have hne : p.steps ≠ [] := fun hnil ↦ by simp [hnil] at hy
    have hsplit := (List.dropLast_append_getLast hne).symm
    cases hlast : p.steps.getLast hne with
    | up =>
      have hup : p.steps = p.steps.dropLast ++ [.up] := by rw [← hlast]; exact hsplit
      have hy' : pathEndY p.steps.dropLast = n₀ := by
        have hy0 := hy; rw [hup, pathEndY_append, pathEndY_cons_up, pathEndY_nil] at hy0; omega
      have hhead : (evalPathStack k p.steps).1.head? = some (n₀ + 1) := by
        rw [evalPathStack, hup]
        simp only [evalPathStackFrom_append, evalPathStackFrom_cons_up, evalPathStackFrom_nil,
          List.head?_cons, Option.some.injEq]
        omega
      cases hstk : (evalPathStack k p.steps).1 with
      | nil => rw [hstk] at hlen1; simp at hlen1
      | cons a t =>
        cases t with
        | nil => rw [hstk, List.head?_cons, Option.some.injEq] at hhead; subst hhead; rfl
        | cons _ _ => rw [hstk] at hlen1; simp at hlen1
    | horiz c =>
      have hh : p.steps = p.steps.dropLast ++ [.horiz c] := by rw [← hlast]; exact hsplit
      have hx' : pathEndX p.steps.dropLast + 1 = (k - 1) * (n₀ + 1) := by
        have hx0 := hx
        rw [hh, pathEndX_append, pathEndX_cons_horiz, pathEndX_nil] at hx0; exact hx0
      have hy' : pathEndY p.steps.dropLast = n₀ + 1 := by
        have hy0 := hy
        rw [hh, pathEndY_append, pathEndY_cons_horiz, pathEndY_nil] at hy0; exact hy0
      have hdec' : IsHorizDecoratedFrom k 0 0 p.steps.dropLast := by
        have hv := p.decorated; rw [hh, isHorizDecoratedFrom_append] at hv; exact hv.1
      have hdiag' := diag_le_of_isHorizDecoratedFrom (Nat.zero_le 0) hdec'
      rw [Nat.zero_add, Nat.zero_add, hy'] at hdiag'; omega

private def evalTaggedStackFrom (k : ℕ) :
    ℕ → List (ℕ ⊕ ℕ) → List (List ℕ) → List PathStep → List (ℕ ⊕ ℕ) × List (List ℕ)
  | _, stk, emitted, [] => (stk, emitted)
  | y, stk, emitted, .horiz c :: rest => evalTaggedStackFrom k y (Sum.inl c :: stk) emitted rest
  | y, stk, emitted, .up :: rest =>
    evalTaggedStackFrom k (y + 1) (Sum.inr (y + 1) :: stk.drop k)
      (emitted ++ [(stk.take k).reverse.map (Sum.elim id id)]) rest

@[simp, grind =] private lemma evalTaggedStackFrom_nil (k y : ℕ) (stk : List (ℕ ⊕ ℕ))
    (em : List (List ℕ)) : evalTaggedStackFrom k y stk em [] = (stk, em) := by rfl
@[simp, grind =] private lemma evalTaggedStackFrom_cons_horiz (k y c : ℕ) (stk : List (ℕ ⊕ ℕ))
    (em : List (List ℕ)) (rest : List PathStep) :
    evalTaggedStackFrom k y stk em (.horiz c :: rest) =
      evalTaggedStackFrom k y (Sum.inl c :: stk) em rest := by rfl
@[simp, grind =] private lemma evalTaggedStackFrom_cons_up (k y : ℕ) (stk : List (ℕ ⊕ ℕ))
    (em : List (List ℕ)) (rest : List PathStep) :
    evalTaggedStackFrom k y stk em (.up :: rest) =
      evalTaggedStackFrom k (y + 1) (Sum.inr (y + 1) :: stk.drop k)
        (em ++ [(stk.take k).reverse.map (Sum.elim id id)]) rest := by rfl

@[simp, grind =]
private lemma evalTaggedStackFrom_append (k y : ℕ) (stk : List (ℕ ⊕ ℕ))
    (em : List (List ℕ)) (s₁ s₂ : List PathStep) :
    evalTaggedStackFrom k y stk em (s₁ ++ s₂) =
      let res := evalTaggedStackFrom k y stk em s₁
      evalTaggedStackFrom k (y + pathEndY s₁) res.1 res.2 s₂ := by
  induction s₁ generalizing y stk em with
  | nil => simp
  | cons step s₁ ih =>
    cases step with
    | horiz c => simp [ih]
    | up =>
      simp only [List.cons_append, evalTaggedStackFrom_cons_up, ih, pathEndY_cons_up]
      rw [show y + 1 + pathEndY s₁ = y + (pathEndY s₁ + 1) by omega]

private lemma evalTaggedStackFrom_eq_evalPathStackFrom (k y : ℕ) (stk : List (ℕ ⊕ ℕ))
    (em : List (List ℕ)) (s : List PathStep) :
    ((evalTaggedStackFrom k y stk em s).1.map (Sum.elim id id),
      (evalTaggedStackFrom k y stk em s).2) =
      evalPathStackFrom k y (stk.map (Sum.elim id id)) em s := by
  induction s generalizing y stk em with
  | nil => simp
  | cons step s ih =>
    cases step with
    | horiz c => simpa using ih y (Sum.inl c :: stk) em
    | up =>
      simp only [evalTaggedStackFrom_cons_up, evalPathStackFrom_cons_up]
      have htake : (stk.take k).reverse.map (Sum.elim id id) =
          ((stk.map (Sum.elim id id)).take k).reverse := by rw [List.map_reverse, List.map_take]
      have hdrop : (Sum.inr (y + 1) :: stk.drop k).map (Sum.elim id id) =
          (y + 1) :: (stk.map (Sum.elim id id)).drop k := by simp [List.map_drop]
      rw [htake, ← hdrop]; exact ih (y + 1) (Sum.inr (y + 1) :: stk.drop k) _

private def HasGuard (u : ℕ) (stk : List (ℕ ⊕ ℕ)) : Prop :=
  ∃ L R : List (ℕ ⊕ ℕ), stk = L ++ R ∧ (∀ w, Sum.inr w ∈ L → u ≤ w) ∧
    ((∀ x ∈ R, x.isLeft) ∨ (∃ v, Sum.inr v ∈ L ∧ u ≤ v))

private lemma hasGuard_horiz {u c : ℕ} {stk : List (ℕ ⊕ ℕ)} (h : HasGuard u stk) :
    HasGuard u (Sum.inl c :: stk) := by
  rcases h with ⟨L, R, rfl, hL, hR⟩
  refine ⟨Sum.inl c :: L, R, rfl, fun w hw ↦ ?_, ?_⟩
  · rcases List.mem_cons.mp hw with h1 | h2
    · cases h1
    · exact hL w h2
  · rcases hR with hleft | ⟨v, hv, huv⟩
    · exact Or.inl hleft
    · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, huv⟩

private lemma hasGuard_up {k u y : ℕ} {stk : List (ℕ ⊕ ℕ)} (hu : u ≤ y + 1)
    (h : HasGuard u stk) : HasGuard u (Sum.inr (y + 1) :: stk.drop k) := by
  rcases h with ⟨L, R, rfl, hL, _⟩
  by_cases hkL : k ≤ L.length
  · refine ⟨Sum.inr (y + 1) :: L.drop k, R,
      by rw [List.cons_append, List.drop_append_of_le_length hkL],
      fun w hw ↦ ?_, Or.inr ⟨y + 1, List.mem_cons_self, hu⟩⟩
    rcases List.mem_cons.mp hw with h1 | h2
    · injection h1 with h1'; omega
    · exact hL w (List.mem_of_mem_drop h2)
  · have hLt : L.length < k := Nat.lt_of_not_le hkL
    refine ⟨[Sum.inr (y + 1)], R.drop (k - L.length), ?_, fun w hw ↦ ?_,
      Or.inr ⟨y + 1, List.mem_cons_self, hu⟩⟩
    · rw [List.singleton_append, List.drop_append, List.drop_of_length_le hLt.le, List.nil_append]
    · rw [List.mem_singleton] at hw; injection hw with hw'; omega

private lemma hasGuard_steps {k u y : ℕ} {stk : List (ℕ ⊕ ℕ)} {em : List (List ℕ)}
    (s : List PathStep) (h : HasGuard u stk) (hu : u ≤ y + 1) :
    HasGuard u (evalTaggedStackFrom k y stk em s).1 := by
  induction s generalizing y stk em with
  | nil => simpa using h
  | cons step s ih =>
    cases step with
    | horiz c => exact ih (hasGuard_horiz h) hu
    | up => simp only [evalTaggedStackFrom_cons_up]; exact ih (hasGuard_up hu h) (by omega)

private lemma hasGuard_take_isLeft {k u : ℕ} {stk : List (ℕ ⊕ ℕ)} (h : HasGuard u stk)
    (hpop : ∀ w ∈ (stk.take k).reverse.map (Sum.elim id id), w < u) :
    ∀ x ∈ stk.take k, x.isLeft := by
  intro x hx
  rcases x with c | w
  · rfl
  · exfalso
    have hw_lt : w < u := hpop w (List.mem_map.mpr ⟨Sum.inr w, List.mem_reverse.mpr hx, rfl⟩)
    rcases h with ⟨L, R, hstk, hL, hR⟩
    rw [hstk, List.take_append] at hx
    rcases List.mem_append.mp hx with hxL | hxR
    · have := hL w (List.mem_of_mem_take hxL); omega
    · have hLt : L.length < k := by
        by_contra hkL
        rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hkL), List.take_zero] at hxR; simp at hxR
      rcases hR with hleft | ⟨v, hvL, huv⟩
      · have hxl := hleft (Sum.inr w) (List.mem_of_mem_take hxR); simp at hxl
      · have hv_take : Sum.inr v ∈ stk.take k := by
          rw [hstk, List.take_append, List.take_of_length_le hLt.le]
          exact List.mem_append_left _ hvL
        have hv_lt : v < u :=
          hpop v (List.mem_map.mpr ⟨Sum.inr v, List.mem_reverse.mpr hv_take, rfl⟩)
        omega

private lemma taggedStack_pop_isLeft_iff_endsWithHoriz {k y : ℕ} (stk : List (ℕ ⊕ ℕ))
    (em : List (List ℕ)) (s : List PathStep) (hstk : ∀ x ∈ stk, ¬ x.isLeft) :
    ∀ j : ℕ, j ≤ (evalTaggedStackFrom k y stk em s).1.length →
      ((∀ x ∈ (evalTaggedStackFrom k y stk em s).1.take j, x.isLeft) ↔
        ∃ (s₀ : List PathStep) (hs : List ℕ), s = s₀ ++ hs.map PathStep.horiz ∧ hs.length = j) := by
  intro j hj
  constructor
  · intro hisl
    induction j generalizing s y stk em with
    | zero => exact ⟨s, [], by simp, rfl⟩
    | succ j' ih =>
      have hne : s ≠ [] := by
        intro hnil; subst hnil
        simp only [evalTaggedStackFrom_nil] at hisl hj
        cases stk with
        | nil => simp at hj
        | cons a t =>
          rw [List.take_succ_cons] at hisl
          exact hstk a List.mem_cons_self (hisl a List.mem_cons_self)
      have hsplit := (List.dropLast_append_getLast hne).symm
      cases hlast : s.getLast hne with
      | up =>
        exfalso
        have hup : s = s.dropLast ++ [.up] := by rw [← hlast]; exact hsplit
        rw [hup, evalTaggedStackFrom_append, evalTaggedStackFrom_cons_up,
          evalTaggedStackFrom_nil, List.take_succ_cons] at hisl
        have := hisl (Sum.inr _) List.mem_cons_self; simp at this
      | horiz c =>
        have hh : s = s.dropLast ++ [.horiz c] := by rw [← hlast]; exact hsplit
        rw [hh, evalTaggedStackFrom_append, evalTaggedStackFrom_cons_horiz,
          evalTaggedStackFrom_nil] at hisl hj
        rw [List.length_cons] at hj; rw [List.take_succ_cons] at hisl
        obtain ⟨s₀, hs, hs_eq, hs_len⟩ :=
          ih (y := y) stk em s.dropLast hstk (by omega)
            (fun x hx ↦ hisl x (List.mem_cons_of_mem _ hx))
        exact ⟨s₀, hs ++ [c], by rw [hh, hs_eq, List.map_append, List.map_singleton,
          List.append_assoc], by simp [hs_len]⟩
  · rintro ⟨s₀, hs, rfl, rfl⟩
    rw [evalTaggedStackFrom_append]; generalize evalTaggedStackFrom k y stk em s₀ = res; clear hj
    induction hs using List.reverseRecOn with
    | nil => simp
    | append_singleton hs c ih =>
      simp only [List.map_append, List.map_singleton, List.length_append, List.length_singleton,
        evalTaggedStackFrom_append, evalTaggedStackFrom_cons_horiz, evalTaggedStackFrom_nil,
        pathEndY_map_horiz, Nat.add_zero, List.take_succ_cons]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact ih x hx'

private lemma evalTaggedStackFrom_take_map_horiz {k y : ℕ} (stk : List (ℕ ⊕ ℕ))
    (em : List (List ℕ)) (hs : List ℕ) (hk : hs.length = k) :
    (((evalTaggedStackFrom k y stk em (hs.map PathStep.horiz)).1.take k).reverse.map
      (Sum.elim id id)) = hs := by
  have hpush : ∀ (l : List ℕ) (stk' : List (ℕ ⊕ ℕ)),
      (evalTaggedStackFrom k y stk' em (l.map PathStep.horiz)).1 =
        l.reverse.map Sum.inl ++ stk' := by
    intro l; induction l with
    | nil => intro stk'; simp
    | cons c l ih =>
      intro stk'; simp only [List.map_cons, evalTaggedStackFrom_cons_horiz, ih, List.reverse_cons,
        List.map_append, List.append_assoc]; rfl
  have hid : (Sum.elim id id ∘ (Sum.inl : ℕ → ℕ ⊕ ℕ)) = id := rfl
  rw [hpush hs stk, List.take_left' (by simp [hk]), List.map_reverse, List.map_map, hid,
    List.map_id, List.reverse_reverse]

private lemma evalTaggedStackFrom_emitted_guarded {k : ℕ} (hk : 2 ≤ k) :
    ∀ (s : List PathStep) (x y : ℕ) (stk : List (ℕ ⊕ ℕ)) (em : List (List ℕ)),
      (k - 1) * y ≤ x → stk.length + (k - 1) * y = 1 + x →
      (∀ w, Sum.inl w ∈ stk → w ≤ y) → (∀ w, Sum.inr w ∈ stk → w ≤ y) →
      IsHorizDecoratedFrom k x y s →
      (∀ tup ∈ em, ∃ u : ℕ, 1 ≤ u ∧ u ≤ y ∧ (∀ w ∈ tup, w < u) ∧ HasGuard u stk) →
      let res := evalTaggedStackFrom k y stk em s
      ∀ tup ∈ res.2, ∃ u : ℕ,
        1 ≤ u ∧ u ≤ y + pathEndY s ∧ (∀ w ∈ tup, w < u) ∧ HasGuard u res.1 := by
  intro s
  induction s with
  | nil => intro x y stk em _ _ _ _ _ hguard; simpa using hguard
  | cons step s ih =>
    intro x y stk em hdiag hlen hleL hleR hdec hguard
    cases step with
    | horiz c =>
      have hc : c < y + 1 := hdec.1
      have hleL' : ∀ w, Sum.inl w ∈ Sum.inl c :: stk → w ≤ y := fun w hw ↦ by
        rcases List.mem_cons.mp hw with h1 | h2
        · injection h1 with h1'; omega
        · exact hleL w h2
      have hleR' : ∀ w, Sum.inr w ∈ Sum.inl c :: stk → w ≤ y := fun w hw ↦ by
        rcases List.mem_cons.mp hw with h1 | h2
        · cases h1
        · exact hleR w h2
      have hguard' : ∀ tup ∈ em, ∃ u : ℕ, 1 ≤ u ∧ u ≤ y ∧ (∀ w ∈ tup, w < u) ∧
          HasGuard u (Sum.inl c :: stk) := fun tup htup ↦ by
        rcases hguard tup htup with ⟨u, h1, huy, hw, hg⟩
        exact ⟨u, h1, huy, hw, hasGuard_horiz hg⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using
        ih (x + 1) y (Sum.inl c :: stk) em (by omega) (by simp; omega) hleL' hleR' hdec.2 hguard'
    | up =>
      have hup : (k - 1) * (y + 1) ≤ x := hdec.1
      have hmul : (k - 1) * (y + 1) = (k - 1) * y + (k - 1) := by ring
      have hk_le : k ≤ stk.length := by omega
      have hlen' : (Sum.inr (y + 1) :: stk.drop k).length + (k - 1) * (y + 1) = 1 + x := by
        rw [List.length_cons, List.length_drop]; omega
      have hleL' : ∀ w, Sum.inl w ∈ Sum.inr (y + 1) :: stk.drop k → w ≤ y + 1 := fun w hw ↦ by
        rcases List.mem_cons.mp hw with h1 | h2
        · cases h1
        · exact (hleL w (List.mem_of_mem_drop h2)).trans (Nat.le_succ y)
      have hleR' : ∀ w, Sum.inr w ∈ Sum.inr (y + 1) :: stk.drop k → w ≤ y + 1 := fun w hw ↦ by
        rcases List.mem_cons.mp hw with h1 | h2
        · injection h1 with h1'; omega
        · exact (hleR w (List.mem_of_mem_drop h2)).trans (Nat.le_succ y)
      let newTup := (stk.take k).reverse.map (Sum.elim id id)
      have hnew_lt : ∀ w ∈ newTup, w < y + 1 := fun w hw ↦ by
        rcases List.mem_map.mp hw with ⟨x0, hx0, rfl⟩
        rcases x0 with c | v
        · exact Nat.lt_succ_of_le (hleL c (List.mem_of_mem_take (List.mem_reverse.mp hx0)))
        · exact Nat.lt_succ_of_le (hleR v (List.mem_of_mem_take (List.mem_reverse.mp hx0)))
      have hnew_guard : HasGuard (y + 1) (Sum.inr (y + 1) :: stk.drop k) :=
        ⟨[Sum.inr (y + 1)], stk.drop k, rfl,
          fun w hw ↦ by rw [List.mem_singleton] at hw; injection hw with hw'; omega,
          Or.inr ⟨y + 1, List.mem_cons_self, le_rfl⟩⟩
      have hguard' : ∀ tup ∈ em ++ [newTup], ∃ u : ℕ, 1 ≤ u ∧ u ≤ y + 1 ∧ (∀ w ∈ tup, w < u) ∧
          HasGuard u (Sum.inr (y + 1) :: stk.drop k) := fun tup htup ↦ by
        rcases List.mem_append.mp htup with hold | hnew
        · rcases hguard tup hold with ⟨u, h1, huy, hw, hg⟩
          exact ⟨u, h1, huy.trans (Nat.le_succ y), hw, hasGuard_up (huy.trans (Nat.le_succ y)) hg⟩
        · rw [List.mem_singleton] at hnew; subst hnew
          exact ⟨y + 1, by omega, le_rfl, hnew_lt, hnew_guard⟩
      have hrec := ih x (y + 1) (Sum.inr (y + 1) :: stk.drop k) (em ++ [newTup])
        hup hlen' hleL' hleR' hdec.2 hguard'
      have hpath : pathEndY (PathStep.up :: s) = pathEndY s + 1 := pathEndY_cons_up s
      have hcomm : y + (pathEndY s + 1) = y + 1 + pathEndY s := by omega
      change ∀ tup ∈ (evalTaggedStackFrom k (y + 1) (Sum.inr (y + 1) :: stk.drop k)
          (em ++ [newTup]) s).2,
        ∃ u, 1 ≤ u ∧ u ≤ y + pathEndY (PathStep.up :: s) ∧ (∀ w ∈ tup, w < u) ∧
          HasGuard u (evalTaggedStackFrom k (y + 1) (Sum.inr (y + 1) :: stk.drop k)
            (em ++ [newTup]) s).1
      rw [hpath, hcomm]; exact hrec

/-- Shared helper: if `HasGuard u` holds on the tagged stack of `s` and all entries of
`tup = ((evalPathStack k s).1.take k).reverse` are `< u`, then `s` ends with
`tup.map PathStep.horiz`. -/
private lemma endsWith_horiz_of_hasGuard {k u : ℕ} {s : List PathStep}
    (hk_len : k ≤ (evalPathStack k s).1.length)
    (hg : HasGuard u (evalTaggedStackFrom k 0 [Sum.inr 0] [] s).1)
    (hlt : ∀ w ∈ ((evalPathStack k s).1.take k).reverse, w < u) :
    ∃ s₀ : List PathStep,
      s = s₀ ++ (((evalPathStack k s).1.take k).reverse).map PathStep.horiz := by
  let tup := ((evalPathStack k s).1.take k).reverse
  have htag_eq := evalTaggedStackFrom_eq_evalPathStackFrom k 0 [Sum.inr 0] [] s
  have h1 := congrArg Prod.fst htag_eq; dsimp only at h1
  have htake_eq : ((evalTaggedStackFrom k 0 [Sum.inr 0] [] s).1.take k).reverse.map
      (Sum.elim id id) = tup := by rw [List.map_reverse, List.map_take, h1]; rfl
  have hisL := hasGuard_take_isLeft hg (by rw [htake_eq]; exact hlt)
  have hlen_tag : k ≤ (evalTaggedStackFrom k 0 [Sum.inr 0] [] s).1.length := by
    have hmap : ([Sum.inr 0] : List (ℕ ⊕ ℕ)).map (Sum.elim id id) = [0] := rfl
    rw [evalPathStack, ← hmap, ← h1, List.length_map] at hk_len; exact hk_len
  obtain ⟨s₀, hs_list, hs_eq, hlen_hs⟩ := (taggedStack_pop_isLeft_iff_endsWithHoriz [Sum.inr 0] [] s
    (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; simp) k hlen_tag).mp hisL
  have hres_s : evalTaggedStackFrom k 0 [Sum.inr 0] [] s =
      let res := evalTaggedStackFrom k 0 [Sum.inr 0] [] s₀
      evalTaggedStackFrom k (0 + pathEndY s₀) res.1 res.2 (hs_list.map PathStep.horiz) := by
    conv_lhs => rw [hs_eq]; exact evalTaggedStackFrom_append k 0 [Sum.inr 0] [] s₀ _
  have htake_hs :
      (((evalTaggedStackFrom k 0 [Sum.inr 0] [] s).1.take k).reverse.map (Sum.elim id id)) =
        hs_list := by
    rw [hres_s]; exact evalTaggedStackFrom_take_map_horiz _ _ hs_list hlen_hs
  have htup_eq : hs_list = tup := by rw [← htake_hs, htake_eq]
  subst htup_eq; exact ⟨s₀, hs_eq⟩

/-- Main stack-uniqueness theorem for `evalPathStack`: if `(evalPathStack k s).2` contains
`tup` (`2 ≤ k`) along a valid decorated prefix `s`, then the top `k` items of
`(evalPathStack k s).1` match `tup` only if `s` ends with `tup.map PathStep.horiz`. -/
theorem pop_mem_emitted_iff_endsWith_horiz {k : ℕ} (hk : 2 ≤ k) {s : List PathStep}
    (hs : IsHorizDecoratedFrom k 0 0 s) (hk_len : k ≤ (evalPathStack k s).1.length) :
    let tup := ((evalPathStack k s).1.take k).reverse
    tup ∈ (evalPathStack k s).2 ↔
      tup ∈ (evalPathStack k s).2 ∧ ∃ s₀ : List PathStep, s = s₀ ++ tup.map PathStep.horiz := by
  intro tup; refine ⟨fun hmem ↦ ⟨hmem, ?_⟩, fun h ↦ h.1⟩
  have htag_eq := evalTaggedStackFrom_eq_evalPathStackFrom k 0 [Sum.inr 0] [] s
  have hguard_all := evalTaggedStackFrom_emitted_guarded hk s 0 0 [Sum.inr 0] []
    (Nat.zero_le 0) (by simp) (fun _ hw ↦ by simp at hw)
    (fun _ hw ↦ by rw [List.mem_singleton] at hw; injection hw with hw'; omega)
    hs (fun _ h ↦ by simp at h)
  have hmem_tag : tup ∈ (evalTaggedStackFrom k 0 [Sum.inr 0] [] s).2 := by
    have h2 := congrArg Prod.snd htag_eq; dsimp only at h2; rw [h2]; exact hmem
  obtain ⟨u, _, _, hlt_u, hg⟩ := hguard_all tup hmem_tag
  exact endsWith_horiz_of_hasGuard hk_len hg hlt_u

/-- If `s` has at least one upward step, `k ≤ (evalPathStack k s).1.length`, and the top `k`
entries of `(evalPathStack k s).1` are all `0`, then `s` ends with `k` horizontal `0`-steps. -/
theorem pop_eq_replicate_zero_endsWith_horiz {k : ℕ} {s : List PathStep}
    (hk_len : k ≤ (evalPathStack k s).1.length) (hhy : 1 ≤ pathEndY s)
    (hzero : ((evalPathStack k s).1.take k).reverse = List.replicate k 0) :
    ∃ s₀ : List PathStep, s = s₀ ++ (List.replicate k 0).map PathStep.horiz := by
  have hguard_first : HasGuard 1 (evalTaggedStackFrom k 0 [Sum.inr 0] [] s).1 := by
    have h_first : ∀ (t : List PathStep) (y : ℕ) (stk : List (ℕ ⊕ ℕ)) (em : List (List ℕ)),
        1 ≤ pathEndY t → HasGuard 1 (evalTaggedStackFrom k y stk em t).1 := by
      intro t; induction t with
      | nil => intro _ _ _ h; simp at h
      | cons step t ih =>
        intro y stk em h; cases step with
        | horiz c => exact ih y (Sum.inl c :: stk) em h
        | up =>
          simp only [evalTaggedStackFrom_cons_up]
          exact hasGuard_steps t ⟨[Sum.inr (y + 1)], stk.drop k, rfl,
            fun w hw ↦ by rw [List.mem_singleton] at hw; injection hw with hw'; omega,
            Or.inr ⟨y + 1, List.mem_cons_self, by omega⟩⟩ (by omega)
    exact h_first s 0 [Sum.inr 0] [] hhy
  rw [← hzero]
  exact endsWith_horiz_of_hasGuard hk_len hguard_first (fun w hw ↦ by
    rw [hzero, List.mem_replicate] at hw; omega)

/-- Evaluating `hs.map PathStep.horiz` pushes `hs` onto the stack and leaves it as top `k` items. -/
theorem evalPathStackFrom_take_map_horiz {k y : ℕ} (stk : List ℕ) (em : List (List ℕ))
    (hs : List ℕ) (hk : hs.length = k) :
    ((evalPathStackFrom k y stk em (hs.map PathStep.horiz)).1.take k).reverse = hs := by
  have hpush : ∀ (l : List ℕ) (stk' : List ℕ),
      (evalPathStackFrom k y stk' em (l.map PathStep.horiz)).1 = l.reverse ++ stk' := by
    intro l; induction l with
    | nil => intro stk'; simp
    | cons c l ih =>
      intro stk'; simp only [List.map_cons, evalPathStackFrom_cons_horiz, ih, List.reverse_cons,
        List.append_assoc, List.singleton_append]
  rw [hpush hs stk, List.take_left' (by simp [hk]), List.reverse_reverse]

/-- Appending `hs.map PathStep.horiz` (`hs.length = k`) yields top `k` stack entries `hs`. -/
theorem evalPathStack_append_map_horiz_take {k : ℕ} (p₁ : List PathStep) (hs : List ℕ)
    (hk : hs.length = k) :
    ((evalPathStack k (p₁ ++ hs.map PathStep.horiz)).1.take k).reverse = hs := by
  rw [evalPathStack, evalPathStackFrom_append]; exact evalPathStackFrom_take_map_horiz _ _ hs hk

/-- Appending horizontal steps leaves the emitted child-tuple list unchanged. -/
@[simp, grind =]
theorem evalPathStack_append_map_horiz_snd {k : ℕ} (p₁ : List PathStep) (hs : List ℕ) :
    (evalPathStack k (p₁ ++ hs.map PathStep.horiz)).2 = (evalPathStack k p₁).2 := by
  rw [evalPathStack, evalPathStackFrom_append]; dsimp only
  have hgen : ∀ (l : List ℕ) (y : ℕ) (stk : List ℕ) (em : List (List ℕ)),
      (evalPathStackFrom k y stk em (l.map PathStep.horiz)).2 = em := by
    intro l; induction l with | nil => intros; simp | cons c l ih => intros; simp [ih]
  exact hgen hs _ _ _

end Papers.arxiv_2404_08415
