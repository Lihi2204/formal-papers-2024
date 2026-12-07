module

/- Source paper attribution (adapted work):
   Adapted from: Maciej Radziejewski, "Forbidden conductors and sequences of ±1s",
   arXiv:2408.10385 (v2), https://arxiv.org/abs/2408.10385v2 (DOI: 10.7169/facm/2121;
   Funct. Approx. Comment. Math. 71(1): 127-136, 2024). Copyright (c) 2024 Maciej
   Radziejewski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries on Conductor Continued Fractions and Continuant Polynomials

This module formalizes the foundational definitions and Section 1 preliminaries of Maciej
Radziejewski, *Forbidden conductors and sequences of $\pm 1$s* (`arXiv:2408.10385v2`), studying the
algebraic continued-fraction criterion of Kaczorowski, Perelli, and Radziejewski for conductors of
degree-$2$ $L$-functions in the extended Selberg class.

## Main declarations

- **Exact continued-fraction evaluation and loops**:
  - `Papers.arxiv_2408_10385.contFracInnerDenom`, `Papers.arxiv_2408_10385.contFracOption`:
    `Option`-valued bottom-up evaluation of the nested fraction $c(q, \mathbf{m})$, returning
    `none` whenever any intermediate denominator vanishes so totalized division by zero
    (`1 / 0 = 0`) never creates spurious paths or loops.
  - `Papers.arxiv_2408_10385.IsConductorPath`, `Papers.arxiv_2408_10385.contFracVal`,
    `Papers.arxiv_2408_10385.IsConductorLoop`, `Papers.arxiv_2408_10385.conductorLoopSet`: paths,
    continued-fraction values $c(q, \mathbf{m})$, loops, and the loop set $L(q)$, together with
    step recurrences (`isConductorPath_concat_iff`, `contFracVal_concat`), prefix loop
    characterization (`isConductorPath_iff_forall_prefix_not_loop`), and benchmark checks
    (`zero_singleton_mem_conductorLoopSet`, `double_zero_notMem_conductorLoopSet`).
- **Path weights, forbidden conductors, and proper loops**:
  - `Papers.arxiv_2408_10385.pathWeight`: path weight $w(q, \mathbf{m}) = q^{k/2}
    \prod_{j=0}^{k-1} |c(q, \mathbf{m}_j)|$ and its singleton/concatenation formulas
    (`pathWeight_singleton`, `pathWeight_concat`).
  - `Papers.arxiv_2408_10385.HasUnitLoopWeights`, `Papers.arxiv_2408_10385.IsForbiddenConductor`,
    `Papers.arxiv_2408_10385.forbiddenConductorSet`,
    `Papers.arxiv_2408_10385.forbiddenRatConductorSet`: unit loop-weight condition
    $w(q, \mathbf{m}) = 1$ on $L(q)$, forbidden real/rational conductors, and concrete non-vacuity
    benchmark `one_half_mem_forbiddenRatConductorSet`.
  - `Papers.arxiv_2408_10385.IsProperConductorLoop`,
    `Papers.arxiv_2408_10385.IsNonzeroProperConductorLoop`,
    `Papers.arxiv_2408_10385.isNonzeroProperConductorLoop_iff`: proper and non-zero proper loops.
- **Parity-index sets and continuant polynomials $f_n$**:
  - `Papers.arxiv_2408_10385.IsParityIndexSet`, `Papers.arxiv_2408_10385.parityIndexFinsets`:
    finite subsets $I \subseteq \mathbb{N}$ satisfying $i \equiv |I \cap [0, i)| \pmod{2}$ for
    all $i \in I$.
  - `Papers.arxiv_2408_10385.contPoly`, `Papers.arxiv_2408_10385.contPolyList`,
    `Papers.arxiv_2408_10385.mvContPoly`: explicit continuant-type polynomials
    $f_n(\lambda, m_0, \dots, m_{n-1})$, degree and leading-coefficient formulas
    (`mvContPoly_natDegree`, `mvContPoly_leadingCoeff`, `contPoly_natDegree_eq`,
    `contPoly_leadingCoeff`), and the three-term recurrence (`contPoly_zero`, `contPoly_one`,
    `contPoly_add_two`, `contPoly_succ_of_one_le`, `contPolyList_concat`).
  - `Papers.arxiv_2408_10385.contFracVal_sq_eq_contPoly_div`,
    `Papers.arxiv_2408_10385.pathWeight_sq_eq_abs_contPoly`,
    `Papers.arxiv_2408_10385.isConductorPath_sq_iff`,
    `Papers.arxiv_2408_10385.isConductorLoop_sq_iff` (and their `Real.sqrt q` specializations for
    $q > 0$): representation of $c(\lambda^2, \mathbf{m})$ and $w(\lambda^2, \mathbf{m})$ via
    $f_n$.

## Source correspondence

- Introduction, Eqs. `\label{eq:cqm}`, `\label{eq:wqm}`, `\label{eq:unit-weight-on-L(q)}`
  (lines 65–94): `contFracInnerDenom`, `contFracOption`, `IsConductorPath`, `contFracVal`,
  `IsConductorLoop`, `conductorLoopSet`, `isConductorPath_iff_forall_prefix_not_loop`, `pathWeight`,
  `HasUnitLoopWeights`, `IsForbiddenConductor`, `forbiddenConductorSet`, `forbiddenRatConductorSet`.
- Section 1, proper loops (lines 173–174): `IsProperConductorLoop`, `IsNonzeroProperConductorLoop`,
  `isNonzeroProperConductorLoop_iff`.
- Section 1, Eq. `\label{eq:fn-explicit}` and Fact 3 `\label{fact:f-degree}` (lines 180–205):
  `IsParityIndexSet`, `parityIndexFinsets`, `contPoly`, `contPolyList`, `mvContPoly`,
  `mvContPoly_natDegree`, `mvContPoly_degree`, `mvContPoly_leadingCoeff`, `contPoly_coeff_self`,
  `contPoly_natDegree_eq`, `contPoly_leadingCoeff`.
- Section 1, Lemma 4 `\label{lem:fn-recurrence}` and Eq. `\label{eq:fn-recurrence}` (lines 207–231):
  `contPoly_zero`, `contPoly_one`, `contPoly_add_two`, `contPoly_succ_of_one_le`,
  `contPolyList_concat`.
- Section 1, Lemma 5, Eqs. `\label{eq:c-by-continuants}`, `\label{eq:w-by-continuants}`, and
  `\label{eq:fn-ratio-shift}` (lines 232–252): `aeval_contPoly_div_mul_eq`,
  `aeval_contPoly_div_mul_eq_inv`, `contFracVal_sq_eq_contPoly_div`,
  `pathWeight_sq_eq_abs_contPoly`, `isConductorPath_sq_iff`, `isConductorLoop_sq_iff`,
  `contFracVal_eq_contPoly_div`, `pathWeight_eq_abs_contPoly`.
-/

public section

namespace Papers.arxiv_2408_10385

/-! ### 1. Exact continued-fraction evaluation, paths, and loops -/

section ContFrac

/-- Bottom-up evaluation of the inner denominator chain of the continued fraction $c(q, \mathbf{m})$
from `m₀` outward: returns `none` on `[]` or whenever an intermediate denominator `q * m₀` or
`q * b + q / d` vanishes. -/
noncomputable def contFracInnerDenom (q : ℝ) : List ℤ → Option ℝ
  | [] => none
  | m₀ :: rest =>
    rest.foldl
      (fun acc b ↦ acc.bind fun d ↦
        let d' := q * (b : ℝ) + q / d
        if d' = 0 then none else some d')
      (if q * (m₀ : ℝ) = 0 then none else some (q * (m₀ : ℝ)))

@[simp, grind =]
theorem contFracInnerDenom_nil (q : ℝ) : contFracInnerDenom q [] = none := by rfl

@[simp, grind =]
theorem contFracInnerDenom_singleton (q : ℝ) (m₀ : ℤ) :
    contFracInnerDenom q [m₀] = if q * (m₀ : ℝ) = 0 then none else some (q * (m₀ : ℝ)) := by rfl

/-- Appending an entry `b` to a nonempty tuple updates `contFracInnerDenom` by `d ↦ q * b + q / d`,
aborting with `none` if that denominator is zero. -/
theorem contFracInnerDenom_concat {q : ℝ} {m : List ℤ} (hm : m ≠ []) (b : ℤ) :
    contFracInnerDenom q (m ++ [b]) =
      (contFracInnerDenom q m).bind fun d ↦
        let d' := q * (b : ℝ) + q / d
        if d' = 0 then none else some d' := by
  rcases List.exists_cons_of_ne_nil hm with ⟨m₀, rest, rfl⟩
  simp [contFracInnerDenom, List.foldl_append]

/-- Exact `Option`-valued evaluation of the continued fraction $c(q, \mathbf{m})$: returns `none`
on `[]` or whenever any denominator in the nested fraction vanishes, `some m₀` on `[m₀]`, and
`some (m_k + 1 / d)` on tuples of length at least `2` whose prefix `dropLast` has inner denominator
`some d`. -/
noncomputable def contFracOption (q : ℝ) : List ℤ → Option ℝ
  | [] => none
  | [m₀] => some (m₀ : ℝ)
  | x :: y :: ys =>
    match contFracInnerDenom q (x :: y :: ys).dropLast with
    | none => none
    | some d => some (((x :: y :: ys).getLast (List.cons_ne_nil _ _) : ℝ) + 1 / d)

@[simp, grind =]
theorem contFracOption_nil (q : ℝ) : contFracOption q [] = none := by rfl

@[simp, grind =]
theorem contFracOption_singleton (q : ℝ) (m₀ : ℤ) :
    contFracOption q [m₀] = some (m₀ : ℝ) := by rfl

/-- On `m ++ [a]` with `m ≠ []`, `contFracOption` adds `1 / d` to `a` when `contFracInnerDenom q m`
evaluates to `some d`, and returns `none` otherwise. -/
theorem contFracOption_concat_eq_innerDenom (q : ℝ) {m : List ℤ} (hm : m ≠ []) (a : ℤ) :
    contFracOption q (m ++ [a]) =
      match contFracInnerDenom q m with
      | none => none
      | some d => some ((a : ℝ) + 1 / d) := by
  rcases List.exists_cons_of_ne_nil hm with ⟨x, xs, rfl⟩
  cases xs with
  | nil => rfl
  | cons y ys =>
    have hdrop : (x :: y :: (ys ++ [a])).dropLast = x :: y :: ys := by
      simpa only [List.cons_append] using List.dropLast_concat (l₁ := x :: y :: ys) (b := a)
    have hlast : (x :: y :: (ys ++ [a])).getLast (List.cons_ne_nil _ _) = a := by simp
    change (match contFracInnerDenom q (x :: y :: (ys ++ [a])).dropLast with
      | none => none
      | some d => some (((x :: y :: (ys ++ [a])).getLast (List.cons_ne_nil _ _) : ℝ) + 1 / d)) = _
    rw [hdrop, hlast]
    cases contFracInnerDenom q (x :: y :: ys) <;> rfl

/-- For any nonempty integer tuple `m`, the inner denominator `contFracInnerDenom q m` agrees with
multiplying `contFracOption q m` by `q` and rejecting zero. -/
theorem contFracInnerDenom_eq_bind_contFracOption {q : ℝ} {m : List ℤ} (hm : m ≠ []) :
    contFracInnerDenom q m =
      (contFracOption q m).bind fun v ↦ if q * v = 0 then none else some (q * v) := by
  rcases List.exists_cons_of_ne_nil hm with ⟨x, xs, rfl⟩
  cases xs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys b _ =>
    have hne : x :: ys ≠ [] := List.cons_ne_nil x ys
    have hcat : x :: (ys ++ [b]) = (x :: ys) ++ [b] := (List.cons_append ..).symm
    rw [hcat, contFracInnerDenom_concat hne b, contFracOption_concat_eq_innerDenom q hne b]
    cases contFracInnerDenom q (x :: ys) with
    | none => rfl
    | some d =>
      have hmul : q * ((b : ℝ) + 1 / d) = q * (b : ℝ) + q / d := by ring
      simp only [Option.bind_some, hmul]

/-- Recursive step for `contFracOption`: for `m ≠ []`, `contFracOption q (m ++ [a])` evaluates
`contFracOption q m` to `v`, aborts if `q * v = 0`, and otherwise returns `a + 1 / (q * v)`. -/
theorem contFracOption_concat {q : ℝ} {m : List ℤ} (hm : m ≠ []) (a : ℤ) :
    contFracOption q (m ++ [a]) =
      (contFracOption q m).bind fun v ↦
        if q * v = 0 then none else some ((a : ℝ) + 1 / (q * v)) := by
  rw [contFracOption_concat_eq_innerDenom q hm a, contFracInnerDenom_eq_bind_contFracOption hm]
  cases contFracOption q m with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    split_ifs <;> rfl

/-- Predicate asserting that $\mathbf{m}$ is a valid path for parameter $q$, i.e., the continued
fraction $c(q, \mathbf{m})$ is nonempty and has no zero denominators. -/
def IsConductorPath (q : ℝ) (m : List ℤ) : Prop :=
  (contFracOption q m).isSome

theorem isConductorPath_def (q : ℝ) (m : List ℤ) :
    IsConductorPath q m ↔ (contFracOption q m).isSome := Iff.rfl

@[simp]
theorem not_isConductorPath_nil (q : ℝ) : ¬ IsConductorPath q [] := by
  simp [IsConductorPath]

@[simp]
theorem isConductorPath_singleton (q : ℝ) (a : ℤ) : IsConductorPath q [a] := by
  simp [IsConductorPath]

/-- Real value $c(q, \mathbf{m})$ of the continued fraction, defaulting to `0` outside paths (with
all path/loop predicates gated by `IsConductorPath`). -/
noncomputable def contFracVal (q : ℝ) (m : List ℤ) : ℝ :=
  (contFracOption q m).getD 0

theorem contFracVal_def (q : ℝ) (m : List ℤ) :
    contFracVal q m = (contFracOption q m).getD 0 := by rfl

@[simp, grind =]
theorem contFracVal_nil (q : ℝ) : contFracVal q [] = 0 := by rfl

@[simp, grind =]
theorem contFracVal_singleton (q : ℝ) (a : ℤ) : contFracVal q [a] = (a : ℝ) := by rfl

theorem IsConductorPath.ne_nil {q : ℝ} {m : List ℤ} (h : IsConductorPath q m) : m ≠ [] := by
  rintro rfl
  exact not_isConductorPath_nil q h

theorem IsConductorPath.contFracOption_eq_some {q : ℝ} {m : List ℤ} (h : IsConductorPath q m) :
    contFracOption q m = some (contFracVal q m) := by
  rw [IsConductorPath, Option.isSome_iff_exists] at h
  rcases h with ⟨v, hv⟩
  simp [contFracVal, hv]

theorem IsConductorPath.of_append_left {q : ℝ} {m₁ m₂ : List ℤ}
    (h : IsConductorPath q (m₁ ++ m₂)) (hm₁ : m₁ ≠ []) : IsConductorPath q m₁ := by
  induction m₂ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton ys b ih =>
    rw [← List.append_assoc] at h
    have hne : m₁ ++ ys ≠ [] := List.append_ne_nil_of_left_ne_nil hm₁ ys
    rw [IsConductorPath, contFracOption_concat hne b] at h
    cases hopt : contFracOption q (m₁ ++ ys) with
    | none => simp [hopt] at h
    | some v =>
      apply ih
      simp [IsConductorPath, hopt]

/-- Every nonempty prefix `m.take j` (`1 ≤ j`) of a conductor path `m` is itself a conductor
path. -/
theorem IsConductorPath.take {q : ℝ} {m : List ℤ} (h : IsConductorPath q m)
    {j : ℕ} (hj : 1 ≤ j) : IsConductorPath q (m.take j) := by
  have hm : m ≠ [] := h.ne_nil
  have htake_ne : m.take j ≠ [] := by
    simp only [ne_eq, List.take_eq_nil_iff, not_or]
    exact ⟨by omega, hm⟩
  rw [← List.take_append_drop j m] at h
  exact h.of_append_left htake_ne

theorem IsConductorPath.dropLast {q : ℝ} {m : List ℤ} (h : IsConductorPath q m)
    (hlen : 2 ≤ m.length) : IsConductorPath q m.dropLast := by
  rw [List.dropLast_eq_take]
  exact h.take (by omega)

/-- For $q \neq 0$ and nonempty `m`, `m ++ [a]` is a conductor path if and only if `m` is a
conductor path with $c(q, \mathbf{m}) \neq 0$. -/
theorem isConductorPath_concat_iff {q : ℝ} (hq : q ≠ 0) {m : List ℤ} (hm : m ≠ []) (a : ℤ) :
    IsConductorPath q (m ++ [a]) ↔ IsConductorPath q m ∧ contFracVal q m ≠ 0 := by
  rw [IsConductorPath, contFracOption_concat hm a]
  cases hopt : contFracOption q m with
  | none => simp [IsConductorPath, hopt]
  | some v =>
    simp [IsConductorPath, contFracVal, hopt, mul_eq_zero, hq]

/-- Step evaluation formula for $c(q, \mathbf{m})$: on a valid path `m ++ [a]` with `m ≠ []`,
$c(q, \mathbf{m} \mathbin{+\!\!+} [a]) = a + 1 / (q \cdot c(q, \mathbf{m}))$. -/
theorem contFracVal_concat {q : ℝ} {m : List ℤ} (hm : m ≠ []) {a : ℤ}
    (h : IsConductorPath q (m ++ [a])) :
    contFracVal q (m ++ [a]) = (a : ℝ) + 1 / (q * contFracVal q m) := by
  have hm_path : IsConductorPath q m := h.of_append_left hm
  have hopt := hm_path.contFracOption_eq_some
  rw [IsConductorPath, contFracOption_concat hm a, hopt] at h
  simp only [Option.bind_some] at h
  split_ifs at h with hqv
  · simp at h
  · rw [contFracVal_def, contFracOption_concat hm a, hopt, Option.bind_some]
    simp only [hqv, ↓reduceIte]
    rfl

/-- Predicate asserting that $\mathbf{m}$ is a loop for parameter $q$, i.e., $\mathbf{m}$ is a
conductor path and $c(q, \mathbf{m}) = 0$. -/
def IsConductorLoop (q : ℝ) (m : List ℤ) : Prop :=
  IsConductorPath q m ∧ contFracVal q m = 0

theorem isConductorLoop_def (q : ℝ) (m : List ℤ) :
    IsConductorLoop q m ↔ IsConductorPath q m ∧ contFracVal q m = 0 := Iff.rfl

theorem IsConductorLoop.isConductorPath {q : ℝ} {m : List ℤ} (h : IsConductorLoop q m) :
    IsConductorPath q m := h.1

theorem IsConductorLoop.contFracVal_eq_zero {q : ℝ} {m : List ℤ} (h : IsConductorLoop q m) :
    contFracVal q m = 0 := h.2

theorem IsConductorLoop.ne_nil {q : ℝ} {m : List ℤ} (h : IsConductorLoop q m) : m ≠ [] :=
  h.1.ne_nil

@[simp]
theorem not_isConductorLoop_nil (q : ℝ) : ¬ IsConductorLoop q [] := by
  simp [IsConductorLoop]

@[simp, grind =]
theorem isConductorLoop_singleton_iff (q : ℝ) (a : ℤ) :
    IsConductorLoop q [a] ↔ a = 0 := by
  simp [IsConductorLoop]

/-- The set $L(q)$ of all integer tuples that form loops for parameter $q$. -/
def conductorLoopSet (q : ℝ) : Set (List ℤ) :=
  {m | IsConductorLoop q m}

theorem conductorLoopSet_def (q : ℝ) : conductorLoopSet q = {m | IsConductorLoop q m} := by rfl

@[simp, grind =]
theorem mem_conductorLoopSet_iff (q : ℝ) (m : List ℤ) :
    m ∈ conductorLoopSet q ↔ IsConductorLoop q m := Iff.rfl

/-- For $q \neq 0$, a tuple $\mathbf{m}$ is a conductor path if and only if it is nonempty and none
of its proper nonempty prefixes $(m_0, \dots, m_j)$ ($0 \le j < k$) belongs to $L(q)$. -/
theorem isConductorPath_iff_forall_prefix_not_loop {q : ℝ} (hq : q ≠ 0) (m : List ℤ) :
    IsConductorPath q m ↔
      m ≠ [] ∧ ∀ j < m.length - 1, m.take (j + 1) ∉ conductorLoopSet q := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    by_cases hxs : xs = []
    · subst hxs
      simp
    · have hlen_pos : 0 < xs.length := List.length_pos_of_ne_nil hxs
      have hlen_sub : (xs ++ [a]).length - 1 = xs.length := by simp
      have hcat_ne : xs ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a [])
      rw [isConductorPath_concat_iff hq hxs a, hlen_sub]
      constructor
      · rintro ⟨hpath_xs, hval⟩
        obtain ⟨_, hprev⟩ := ih.mp hpath_xs
        refine ⟨hcat_ne, fun j hj ↦ ?_⟩
        by_cases hj' : j < xs.length - 1
        · rw [List.take_append_of_le_length (by omega)]
          exact hprev j hj'
        · have hjeq : j + 1 = xs.length := by omega
          rw [hjeq, List.take_append_of_le_length le_rfl, List.take_length,
            mem_conductorLoopSet_iff, isConductorLoop_def]
          exact fun hloop ↦ hval hloop.2
      · rintro ⟨_, hall⟩
        have hprev : ∀ j < xs.length - 1, xs.take (j + 1) ∉ conductorLoopSet q := by
          intro j hj
          have := hall j (by omega)
          rwa [List.take_append_of_le_length (by omega)] at this
        have hpath_xs : IsConductorPath q xs := ih.mpr ⟨hxs, hprev⟩
        refine ⟨hpath_xs, ?_⟩
        have hlast := hall (xs.length - 1) (by omega)
        rw [Nat.sub_add_cancel hlen_pos, List.take_append_of_le_length le_rfl,
          List.take_length, mem_conductorLoopSet_iff, isConductorLoop_def] at hlast
        exact fun hzero ↦ hlast ⟨hpath_xs, hzero⟩

/-- The singleton tuple `[0]` belongs to $L(q)$ for every $q$. -/
theorem zero_singleton_mem_conductorLoopSet (q : ℝ) :
    ([0] : List ℤ) ∈ conductorLoopSet q := by
  simp

/-- The length-two tuple `[0, 0]` is never a loop (its inner denominator $q \cdot 0 = 0$ vanishes,
confirming that totalized division `1 / 0 = 0` cannot manufacture spurious loops). -/
theorem double_zero_notMem_conductorLoopSet (q : ℝ) :
    ([0, 0] : List ℤ) ∉ conductorLoopSet q := by
  simp [IsConductorLoop, IsConductorPath, contFracOption]

end ContFrac

/-! ### 2. Path weights, unit-weight criterion, forbidden conductors, and proper loops -/

section WeightsAndLoops

/-- Weight $w(q, \mathbf{m}) = q^{k/2} \prod_{j=0}^{k-1} |c(q, \mathbf{m}_j)|$ of an integer tuple
$\mathbf{m} = (m_0, \dots, m_k)$. -/
noncomputable def pathWeight (q : ℝ) (m : List ℤ) : ℝ :=
  q ^ (((m.length - 1 : ℕ) : ℝ) / 2) *
    ∏ j ∈ Finset.range (m.length - 1), |contFracVal q (m.take (j + 1))|

theorem pathWeight_def (q : ℝ) (m : List ℤ) :
    pathWeight q m =
      q ^ (((m.length - 1 : ℕ) : ℝ) / 2) *
        ∏ j ∈ Finset.range (m.length - 1), |contFracVal q (m.take (j + 1))| := by rfl

@[simp, grind =]
theorem pathWeight_nil (q : ℝ) : pathWeight q [] = 1 := by
  simp [pathWeight]

/-- Every singleton tuple `[a]` (in particular `[0]`) has unit weight $w(q, [a]) = 1$. -/
@[simp, grind =]
theorem pathWeight_singleton (q : ℝ) (a : ℤ) : pathWeight q [a] = 1 := by
  simp [pathWeight]

/-- Multiplicative concatenation step for path weights: for $q \ge 0$ and nonempty `m`,
$w(q, \mathbf{m} \mathbin{+\!\!+} [a]) = \sqrt{q} \, |c(q, \mathbf{m})| \, w(q, \mathbf{m})$. -/
theorem pathWeight_concat {q : ℝ} (hq : 0 ≤ q) {m : List ℤ} (hm : m ≠ []) (a : ℤ) :
    pathWeight q (m ++ [a]) = Real.sqrt q * |contFracVal q m| * pathWeight q m := by
  have hlen : 1 ≤ m.length := List.length_pos_of_ne_nil hm
  set k := m.length - 1
  have hmk : m.length = k + 1 := (Nat.sub_add_cancel hlen).symm
  have hlen_cat : (m ++ [a]).length - 1 = k + 1 := by simp [hmk]
  rw [pathWeight_def, pathWeight_def, hlen_cat, show m.length - 1 = k from rfl,
    Finset.prod_range_succ]
  have hprod :
      (∏ j ∈ Finset.range k, |contFracVal q ((m ++ [a]).take (j + 1))|) =
        ∏ j ∈ Finset.range k, |contFracVal q (m.take (j + 1))| := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [List.take_append_of_le_length (by omega)]
  have hlast : (m ++ [a]).take (k + 1) = m := by
    rw [← hmk, List.take_append_of_le_length le_rfl, List.take_length]
  rw [hprod, hlast]
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · have hexp : (((k + 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
    rw [Real.zero_rpow hexp, Real.sqrt_zero]
    ring
  · have hpow : q ^ (((k + 1 : ℕ) : ℝ) / 2) = Real.sqrt q * q ^ (((k : ℕ) : ℝ) / 2) := by
      rw [Nat.cast_add, Nat.cast_one, add_div, Real.rpow_add hq_pos, Real.sqrt_eq_rpow]
      ring
    rw [hpow]
    ring

/-- The unit-weight condition requiring $w(q, \mathbf{m}) = 1$ for every loop $\mathbf{m} \in L(q)$,
satisfied by every conductor of a degree-$2$ $L$-function in the extended Selberg class. -/
def HasUnitLoopWeights (q : ℝ) : Prop :=
  ∀ m ∈ conductorLoopSet q, pathWeight q m = 1

theorem hasUnitLoopWeights_def (q : ℝ) :
    HasUnitLoopWeights q ↔ ∀ m ∈ conductorLoopSet q, pathWeight q m = 1 := Iff.rfl

/-- A real number $q$ is a forbidden conductor if $q > 0$ and there exists a loop in $L(q)$ whose
weight is not equal to $1$. -/
def IsForbiddenConductor (q : ℝ) : Prop :=
  0 < q ∧ ¬ HasUnitLoopWeights q

theorem isForbiddenConductor_def (q : ℝ) :
    IsForbiddenConductor q ↔ 0 < q ∧ ¬ HasUnitLoopWeights q := Iff.rfl

theorem IsForbiddenConductor.pos {q : ℝ} (h : IsForbiddenConductor q) : 0 < q := h.1

/-- Explicit existential characterization of forbidden conductors: $q > 0$ and some loop
$\mathbf{m} \in L(q)$ satisfies $w(q, \mathbf{m}) \neq 1$. -/
theorem isForbiddenConductor_iff (q : ℝ) :
    IsForbiddenConductor q ↔ 0 < q ∧ ∃ m ∈ conductorLoopSet q, pathWeight q m ≠ 1 := by
  simp [IsForbiddenConductor, HasUnitLoopWeights]

/-- The set of all real forbidden conductors. -/
def forbiddenConductorSet : Set ℝ :=
  {q | IsForbiddenConductor q}

theorem forbiddenConductorSet_def : forbiddenConductorSet = {q | IsForbiddenConductor q} := by rfl

@[simp, grind =]
theorem mem_forbiddenConductorSet_iff (q : ℝ) :
    q ∈ forbiddenConductorSet ↔ IsForbiddenConductor q := Iff.rfl

/-- The set of all rational forbidden conductors (viewed as a subset of $\mathbb{R}$). -/
def forbiddenRatConductorSet : Set ℝ :=
  {q | (∃ r : ℚ, (r : ℝ) = q) ∧ IsForbiddenConductor q}

theorem forbiddenRatConductorSet_def :
    forbiddenRatConductorSet = {q | (∃ r : ℚ, (r : ℝ) = q) ∧ IsForbiddenConductor q} := by rfl

@[simp, grind =]
theorem mem_forbiddenRatConductorSet_iff (q : ℝ) :
    q ∈ forbiddenRatConductorSet ↔ (∃ r : ℚ, (r : ℝ) = q) ∧ IsForbiddenConductor q := Iff.rfl

theorem forbiddenRatConductorSet_subset_forbiddenConductorSet :
    forbiddenRatConductorSet ⊆ forbiddenConductorSet :=
  fun _ h ↦ h.2

/-- A loop $\mathbf{m} = (m_0, \dots, m_n) \in L(q)$ is proper if $n = 0$ (length $1$) or every
entry $m_j$ is nonzero. -/
def IsProperConductorLoop (q : ℝ) (m : List ℤ) : Prop :=
  IsConductorLoop q m ∧ (m.length = 1 ∨ ∀ x ∈ m, x ≠ 0)

theorem isProperConductorLoop_def (q : ℝ) (m : List ℤ) :
    IsProperConductorLoop q m ↔ IsConductorLoop q m ∧ (m.length = 1 ∨ ∀ x ∈ m, x ≠ 0) := Iff.rfl

theorem IsProperConductorLoop.isConductorLoop {q : ℝ} {m : List ℤ}
    (h : IsProperConductorLoop q m) : IsConductorLoop q m := h.1

theorem zero_singleton_isProperConductorLoop (q : ℝ) : IsProperConductorLoop q [0] := by
  simp [IsProperConductorLoop]

/-- A non-zero proper loop is a proper loop distinct from the trivial singleton loop `[0]`. -/
def IsNonzeroProperConductorLoop (q : ℝ) (m : List ℤ) : Prop :=
  IsProperConductorLoop q m ∧ m ≠ [0]

theorem isNonzeroProperConductorLoop_def (q : ℝ) (m : List ℤ) :
    IsNonzeroProperConductorLoop q m ↔ IsProperConductorLoop q m ∧ m ≠ [0] := Iff.rfl

theorem IsNonzeroProperConductorLoop.isProperConductorLoop {q : ℝ} {m : List ℤ}
    (h : IsNonzeroProperConductorLoop q m) : IsProperConductorLoop q m := h.1

theorem IsNonzeroProperConductorLoop.isConductorLoop {q : ℝ} {m : List ℤ}
    (h : IsNonzeroProperConductorLoop q m) : IsConductorLoop q m := h.1.1

/-- Since `[0]` is the unique loop of length `1`, a tuple `m` is a non-zero proper loop if and only
if `m` is a loop of length at least `2` with all entries nonzero. -/
theorem isNonzeroProperConductorLoop_iff (q : ℝ) (m : List ℤ) :
    IsNonzeroProperConductorLoop q m ↔
      IsConductorLoop q m ∧ 2 ≤ m.length ∧ ∀ x ∈ m, x ≠ 0 := by
  constructor
  · rintro ⟨⟨hloop, hlen1 | hall⟩, hne0⟩
    · rcases List.length_eq_one_iff.mp hlen1 with ⟨a, rfl⟩
      rw [isConductorLoop_singleton_iff] at hloop
      subst hloop
      exact False.elim (hne0 rfl)
    · refine ⟨hloop, ?_, hall⟩
      have hpos : 1 ≤ m.length := List.length_pos_of_ne_nil hloop.ne_nil
      by_contra! hlt
      have h1 : m.length = 1 := by omega
      rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩
      rw [isConductorLoop_singleton_iff] at hloop
      subst hloop
      exact hne0 rfl
  · rintro ⟨hloop, hlen, hall⟩
    refine ⟨⟨hloop, Or.inr hall⟩, ?_⟩
    rintro rfl
    simp at hlen

end WeightsAndLoops

/-! ### 3. Parity-index sets and continuant polynomials $f_n$ -/

section ContPoly

/-- A finite set $I \subseteq \mathbb{N}$ belongs to the parity-index family $\mathcal{I}$ if
$i \equiv |I \cap [0, i)| \pmod{2}$ for every $i \in I$. -/
def IsParityIndexSet (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, i % 2 = (I.filter (· < i)).card % 2

theorem isParityIndexSet_def (I : Finset ℕ) :
    IsParityIndexSet I ↔ ∀ i ∈ I, i % 2 = (I.filter (· < i)).card % 2 := Iff.rfl

instance instDecidablePredIsParityIndexSet : DecidablePred IsParityIndexSet :=
  fun I ↦ decidable_of_iff (∀ i ∈ I, i % 2 = (I.filter (· < i)).card % 2)
    (isParityIndexSet_def I).symm

@[simp]
theorem isParityIndexSet_empty : IsParityIndexSet ∅ := by
  simp [IsParityIndexSet]

@[simp]
theorem isParityIndexSet_range (n : ℕ) : IsParityIndexSet (Finset.range n) := by
  intro i hi
  rw [Finset.mem_range] at hi
  have hflt : (Finset.range n).filter (· < i) = Finset.range i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hflt]

/-- Finite family of $k$-element subsets $I \subseteq [0, n)$ belonging to $\mathcal{I}$. -/
def parityIndexFinsets (n k : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range n).powersetCard k).filter IsParityIndexSet

theorem parityIndexFinsets_def (n k : ℕ) :
    parityIndexFinsets n k = ((Finset.range n).powersetCard k).filter IsParityIndexSet := by rfl

@[simp, grind =]
theorem mem_parityIndexFinsets {n k : ℕ} {I : Finset ℕ} :
    I ∈ parityIndexFinsets n k ↔
      (I ⊆ Finset.range n ∧ I.card = k) ∧ IsParityIndexSet I := by
  simp [parityIndexFinsets]

@[simp]
theorem parityIndexFinsets_zero_right (n : ℕ) : parityIndexFinsets n 0 = {∅} := by
  ext I
  simp only [mem_parityIndexFinsets, Finset.card_eq_zero, Finset.mem_singleton]
  constructor
  · exact fun h ↦ h.1.2
  · rintro rfl
    exact ⟨⟨Finset.empty_subset _, rfl⟩, isParityIndexSet_empty⟩

theorem parityIndexFinsets_eq_empty_of_lt {n k : ℕ} (h : n < k) :
    parityIndexFinsets n k = ∅ := by
  ext I
  simp only [mem_parityIndexFinsets, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hsub, hcard⟩ _
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_range, hcard] at hle
  omega

@[simp]
theorem parityIndexFinsets_self (n : ℕ) : parityIndexFinsets n n = {Finset.range n} := by
  ext I
  simp only [mem_parityIndexFinsets, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, _⟩
    exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  · rintro rfl
    exact ⟨⟨Finset.Subset.refl _, Finset.card_range n⟩, isParityIndexSet_range n⟩

private theorem isParityIndexSet_insert_iff {n : ℕ} {I : Finset ℕ}
    (hsub : I ⊆ Finset.range n) :
    IsParityIndexSet (insert n I) ↔ IsParityIndexSet I ∧ n % 2 = I.card % 2 := by
  have hnotMem : n ∉ I := fun hn ↦ (Finset.mem_range.mp (hsub hn)).false
  have hflt_n : (insert n I).filter (· < n) = I := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩
      · exact (lt_irrefl _ hlt).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, Finset.mem_range.mp (hsub hx)⟩
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi_lt : i < n := Finset.mem_range.mp (hsub hi)
      have hflt_i : (insert n I).filter (· < i) = I.filter (· < i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hlt⟩
          · omega
          · exact ⟨hx, hlt⟩
        · rintro ⟨hx, hlt⟩
          exact ⟨Or.inr hx, hlt⟩
      simpa [hflt_i] using h i (Finset.mem_insert_of_mem hi)
    · simpa [hflt_n] using h n (Finset.mem_insert_self n I)
  · rintro ⟨hI, hpar⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simpa [hflt_n] using hpar
    · have hi_lt : i < n := Finset.mem_range.mp (hsub hi')
      have hflt_i : (insert n I).filter (· < i) = I.filter (· < i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hlt⟩
          · omega
          · exact ⟨hx, hlt⟩
        · rintro ⟨hx, hlt⟩
          exact ⟨Or.inr hx, hlt⟩
      simpa [hflt_i] using hI i hi'

/-- Continuant-type polynomial $f_n(\lambda, m_0, \dots, m_{n-1}) \in R[\lambda]$ defined directly
by summing $\left(\sum_{I \in \mathcal{I},\, I \subseteq [0, n),\, |I| = k}
\prod_{i \in I} m_i\right) \lambda^k$ over $0 \le k \le n$ with $k \equiv n \pmod{2}$. -/
noncomputable def contPoly {R : Type*} [CommRing R] (n : ℕ) (m : ℕ → R) : Polynomial R :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ k % 2 = n % 2),
    Polynomial.C (∑ I ∈ parityIndexFinsets n k, ∏ i ∈ I, m i) * Polynomial.X ^ k

theorem contPoly_def {R : Type*} [CommRing R] (n : ℕ) (m : ℕ → R) :
    contPoly n m =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ k % 2 = n % 2),
        Polynomial.C (∑ I ∈ parityIndexFinsets n k, ∏ i ∈ I, m i) * Polynomial.X ^ k := by rfl

/-- `contPoly n m` depends only on the first `n` entries `m 0, ..., m (n - 1)`. -/
theorem contPoly_congr {R : Type*} [CommRing R] {n : ℕ} {m₁ m₂ : ℕ → R}
    (h : ∀ i < n, m₁ i = m₂ i) : contPoly n m₁ = contPoly n m₂ := by
  unfold contPoly
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hsub : I ⊆ Finset.range n := (mem_parityIndexFinsets.mp hI).1.1
  exact Finset.prod_congr rfl fun i hi ↦ h i (Finset.mem_range.mp (hsub hi))

/-- `contPoly` commutes with ring homomorphisms `R →+* S`. -/
@[simp]
theorem map_contPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (m : ℕ → R) :
    Polynomial.map f (contPoly n m) = contPoly n (f ∘ m) := by
  unfold contPoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  simp only [map_sum, map_prod, Function.comp_apply]

/-- Explicit coefficient formula for `contPoly n m` at degree `k`. -/
theorem contPoly_coeff {R : Type*} [CommRing R] (n : ℕ) (m : ℕ → R) (k : ℕ) :
    (contPoly n m).coeff k =
      if k ≤ n ∧ k % 2 = n % 2 then ∑ I ∈ parityIndexFinsets n k, ∏ i ∈ I, m i else 0 := by
  unfold contPoly
  simp only [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  split_ifs with hk
  · have hmem : k ∈ (Finset.range (n + 1)).filter (fun j ↦ j % 2 = n % 2) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk]
    · intro hnot
      exact (hnot hmem).elim
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    have hbk : b ≠ k := by
      rintro rfl
      exact hk ⟨by omega, hb.2⟩
    simp [hbk]

/-- The degree-`n` coefficient of $f_n(\lambda, m_0, \dots, m_{n-1})$ equals
$\prod_{i=0}^{n-1} m_i$. -/
@[simp]
theorem contPoly_coeff_self {R : Type*} [CommRing R] (n : ℕ) (m : ℕ → R) :
    (contPoly n m).coeff n = ∏ i ∈ Finset.range n, m i := by
  simp [contPoly_coeff]

/-- The $\lambda$-degree (`natDegree`) of `contPoly n m` is at most `n`. -/
theorem contPoly_natDegree_le {R : Type*} [CommRing R] (n : ℕ) (m : ℕ → R) :
    (contPoly n m).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  rw [Nat.cast_lt] at hk
  rw [contPoly_coeff]
  split_ifs with h
  · omega
  · rfl

/-- The $\lambda$-degree (`degree`) of `contPoly n m` is at most `n`. -/
theorem contPoly_degree_le {R : Type*} [CommRing R] (n : ℕ) (m : ℕ → R) :
    (contPoly n m).degree ≤ n :=
  Polynomial.degree_le_of_natDegree_le (contPoly_natDegree_le n m)

/-- When $\prod_{i=0}^{n-1} m_i \neq 0$, `contPoly n m` has exact `natDegree` equal to `n`. -/
theorem contPoly_natDegree_eq {R : Type*} [CommRing R] {n : ℕ} {m : ℕ → R}
    (h : ∏ i ∈ Finset.range n, m i ≠ 0) :
    (contPoly n m).natDegree = n := by
  apply le_antisymm (contPoly_natDegree_le n m)
  apply Polynomial.le_natDegree_of_ne_zero
  rwa [contPoly_coeff_self]

/-- When $\prod_{i=0}^{n-1} m_i \neq 0$, `contPoly n m` has exact `degree` equal to `n`. -/
theorem contPoly_degree_eq {R : Type*} [CommRing R] {n : ℕ} {m : ℕ → R}
    (h : ∏ i ∈ Finset.range n, m i ≠ 0) :
    (contPoly n m).degree = n := by
  have hne : contPoly n m ≠ 0 := by
    intro h0
    apply h
    rw [← contPoly_coeff_self n m, h0, Polynomial.coeff_zero]
  rw [Polynomial.degree_eq_natDegree hne, contPoly_natDegree_eq h]

/-- When $\prod_{i=0}^{n-1} m_i \neq 0$, the leading coefficient of `contPoly n m` is
$\prod_{i=0}^{n-1} m_i$. -/
theorem contPoly_leadingCoeff {R : Type*} [CommRing R] {n : ℕ} {m : ℕ → R}
    (h : ∏ i ∈ Finset.range n, m i ≠ 0) :
    (contPoly n m).leadingCoeff = ∏ i ∈ Finset.range n, m i := by
  rw [Polynomial.leadingCoeff, contPoly_natDegree_eq h, contPoly_coeff_self]

/-- Formal multivariate polynomial $f_n(\lambda, X_0, \dots, X_{n-1}) \in
(\mathbb{Z}[X_0, X_1, \dots])[\lambda]$ in formal indeterminates $m_i = X_i$. -/
noncomputable def mvContPoly (n : ℕ) : Polynomial (MvPolynomial ℕ ℤ) :=
  contPoly n MvPolynomial.X

theorem mvContPoly_def (n : ℕ) : mvContPoly n = contPoly n MvPolynomial.X := by rfl

private theorem prod_mvPolynomial_X_ne_zero (n : ℕ) :
    ∏ i ∈ Finset.range n, (MvPolynomial.X i : MvPolynomial ℕ ℤ) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact MvPolynomial.X_ne_zero i

/-- As a polynomial in $\lambda$ over $\mathbb{Z}[m_0, m_1, \dots]$, $f_n$ unconditionally has
`natDegree` equal to $n$. -/
@[simp]
theorem mvContPoly_natDegree (n : ℕ) : (mvContPoly n).natDegree = n :=
  contPoly_natDegree_eq (prod_mvPolynomial_X_ne_zero n)

/-- As a polynomial in $\lambda$ over $\mathbb{Z}[m_0, m_1, \dots]$, $f_n$ unconditionally has
`degree` equal to $n$. -/
@[simp]
theorem mvContPoly_degree (n : ℕ) : (mvContPoly n).degree = n :=
  contPoly_degree_eq (prod_mvPolynomial_X_ne_zero n)

/-- As a polynomial in $\lambda$ over $\mathbb{Z}[m_0, m_1, \dots]$, $f_n$ unconditionally has
leading coefficient $\prod_{i=0}^{n-1} m_i$. -/
@[simp]
theorem mvContPoly_leadingCoeff (n : ℕ) :
    (mvContPoly n).leadingCoeff = ∏ i ∈ Finset.range n, MvPolynomial.X i :=
  contPoly_leadingCoeff (prod_mvPolynomial_X_ne_zero n)

/-- Base case $f_0 = 1$. -/
@[simp, grind =]
theorem contPoly_zero {R : Type*} [CommRing R] (m : ℕ → R) : contPoly 0 m = 1 := by
  ext k
  rw [contPoly_coeff, Polynomial.coeff_one]
  cases k with
  | zero => simp
  | succ k => simp

/-- Base case $f_1 = m_0 \lambda$. -/
@[simp, grind =]
theorem contPoly_one {R : Type*} [CommRing R] (m : ℕ → R) :
    contPoly 1 m = Polynomial.C (m 0) * Polynomial.X := by
  ext k
  rw [contPoly_coeff, Polynomial.C_mul_X_eq_monomial, Polynomial.coeff_monomial]
  rcases k with _ | _ | k
  · simp
  · simp [Finset.range_one]
  · simp [show ¬ (k + 2 ≤ 1) by omega]

private theorem parityIndexFinsets_step_sum {R : Type*} [CommRing R]
    (n k : ℕ) (hpar : (k + 1) % 2 = n % 2) (m : ℕ → R) :
    (∑ I ∈ parityIndexFinsets (n + 2) (k + 1), ∏ i ∈ I, m i) =
      m (n + 1) * (∑ I' ∈ parityIndexFinsets (n + 1) k, ∏ i ∈ I', m i) +
        ∑ I ∈ parityIndexFinsets n (k + 1), ∏ i ∈ I, m i := by
  rw [← Finset.sum_filter_add_sum_filter_not (parityIndexFinsets (n + 2) (k + 1)) (n + 1 ∈ ·)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun I _ ↦ I.erase (n + 1)) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, mem_parityIndexFinsets] at hI ⊢
      rcases hI with ⟨⟨⟨hsub, hcard⟩, hparity⟩, hn1⟩
      have hsub' : I.erase (n + 1) ⊆ Finset.range (n + 1) := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxne, hxm⟩
        have hxlt := Finset.mem_range.mp (hsub hxm)
        exact Finset.mem_range.mpr (by omega)
      have hins : insert (n + 1) (I.erase (n + 1)) = I := Finset.insert_erase hn1
      rw [← hins] at hparity
      exact ⟨⟨hsub', by rw [Finset.card_erase_of_mem hn1, hcard]; simp⟩,
        ((isParityIndexSet_insert_iff hsub').mp hparity).1⟩
    · intro I₁ hI₁ I₂ hI₂ heq
      simp only [Finset.mem_filter] at hI₁ hI₂
      rw [← Finset.insert_erase hI₁.2, ← Finset.insert_erase hI₂.2, heq]
    · intro I' hI'
      simp only [mem_parityIndexFinsets] at hI'
      rcases hI' with ⟨⟨hsub', hcard'⟩, hparity'⟩
      have hnotMem : n + 1 ∉ I' := fun hn1 ↦ (Finset.mem_range.mp (hsub' hn1)).false
      refine ⟨insert (n + 1) I', ?_, Finset.erase_insert hnotMem⟩
      simp only [Finset.mem_filter, mem_parityIndexFinsets, Finset.mem_insert_self, and_true]
      refine ⟨⟨?_, by rw [Finset.card_insert_of_notMem hnotMem, hcard']⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hsub' hx')) (by omega))
      · rw [isParityIndexSet_insert_iff hsub']
        exact ⟨hparity', by omega⟩
    · intro I hI
      simp only [Finset.mem_filter] at hI
      rw [← Finset.mul_prod_erase I m hI.2]
  · have hset : (parityIndexFinsets (n + 2) (k + 1)).filter (fun I ↦ n + 1 ∉ I) =
        parityIndexFinsets n (k + 1) := by
      ext I
      simp only [Finset.mem_filter, mem_parityIndexFinsets]
      constructor
      · rintro ⟨⟨⟨hsub, hcard⟩, hparity⟩, hn1⟩
        have hsub1 : I ⊆ Finset.range (n + 1) := by
          intro x hx
          have hxlt := Finset.mem_range.mp (hsub hx)
          have hxne : x ≠ n + 1 := fun h ↦ hn1 (h ▸ hx)
          exact Finset.mem_range.mpr (by omega)
        have hn : n ∉ I := by
          intro hn_mem
          have hsub_er : I.erase n ⊆ Finset.range n := by
            intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hxne, hxm⟩
            have hxlt := Finset.mem_range.mp (hsub1 hxm)
            exact Finset.mem_range.mpr (by omega)
          have hins : insert n (I.erase n) = I := Finset.insert_erase hn_mem
          have hp := hparity
          rw [← hins, isParityIndexSet_insert_iff hsub_er] at hp
          have hcard_er : (I.erase n).card = k := by
            rw [Finset.card_erase_of_mem hn_mem, hcard]
            simp
          rw [hcard_er] at hp
          omega
        refine ⟨⟨?_, hcard⟩, hparity⟩
        intro x hx
        have hxlt := Finset.mem_range.mp (hsub1 hx)
        have hxne : x ≠ n := fun h ↦ hn (h ▸ hx)
        exact Finset.mem_range.mpr (by omega)
      · rintro ⟨⟨hsub, hcard⟩, hparity⟩
        refine ⟨⟨⟨?_, hcard⟩, hparity⟩, ?_⟩
        · exact fun x hx ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp (hsub hx); omega)
        · intro hn1
          have := Finset.mem_range.mp (hsub hn1)
          omega
    rw [hset]

/-- Three-term continuant recurrence $f_{n+2} = m_{n+1} \lambda f_{n+1} + f_n$ for all $n \ge 0$. -/
theorem contPoly_add_two {R : Type*} [CommRing R] (n : ℕ) (m : ℕ → R) :
    contPoly (n + 2) m =
      Polynomial.C (m (n + 1)) * Polynomial.X * contPoly (n + 1) m + contPoly n m := by
  ext k
  rw [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, mul_zero, zero_add, contPoly_coeff, contPoly_coeff]
    have hmod : (n + 2) % 2 = n % 2 := Nat.add_mod_right n 2
    by_cases h0 : 0 % 2 = n % 2 <;> simp [hmod, h0]
  | succ k =>
    rw [Polynomial.coeff_X_mul, contPoly_coeff, contPoly_coeff, contPoly_coeff]
    have hmod2 : (n + 2) % 2 = n % 2 := Nat.add_mod_right n 2
    have hpar_iff : k % 2 = (n + 1) % 2 ↔ (k + 1) % 2 = n % 2 := by omega
    by_cases hpar : (k + 1) % 2 = n % 2
    · have hpar' : k % 2 = (n + 1) % 2 := hpar_iff.mpr hpar
      by_cases hle2 : k + 1 ≤ n + 2
      · have hle1 : k ≤ n + 1 := by omega
        have hc2 : k + 1 ≤ n + 2 ∧ (k + 1) % 2 = (n + 2) % 2 := ⟨hle2, by rw [hmod2]; exact hpar⟩
        have hc1 : k ≤ n + 1 ∧ k % 2 = (n + 1) % 2 := ⟨hle1, hpar'⟩
        simp only [hc2, hc1, and_self, ↓reduceIte, parityIndexFinsets_step_sum n k hpar m]
        by_cases hlen : k + 1 ≤ n
        · simp [hlen]
        · simp [hlen, parityIndexFinsets_eq_empty_of_lt (by omega : n < k + 1)]
      · have h1 : ¬ (k ≤ n + 1) := by omega
        have h0 : ¬ (k + 1 ≤ n) := by omega
        simp [hle2, h1, h0]
    · have hpar' : ¬ (k % 2 = (n + 1) % 2) := fun h ↦ hpar (hpar_iff.mp h)
      simp [hmod2, hpar', hpar]

/-- Three-term continuant recurrence $f_{n+1} = m_n \lambda f_n + f_{n-1}$ for $n \ge 1$. -/
theorem contPoly_succ_of_one_le {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (m : ℕ → R) :
    contPoly (n + 1) m =
      Polynomial.C (m n) * Polynomial.X * contPoly n m + contPoly (n - 1) m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using contPoly_add_two k m

/-- Tuple-indexed continuant polynomial $f_{|\mathbf{m}|}(\lambda, m_0, \dots, m_{|\mathbf{m}|-1})$
associated to a finite list `m : List R`. -/
noncomputable def contPolyList {R : Type*} [CommRing R] (m : List R) : Polynomial R :=
  contPoly m.length (fun i ↦ m.getD i 0)

theorem contPolyList_def {R : Type*} [CommRing R] (m : List R) :
    contPolyList m = contPoly m.length (fun i ↦ m.getD i 0) := by rfl

/-- For `j ≤ m.length`, `contPoly j (fun i ↦ m.getD i 0)` agrees with `contPolyList (m.take j)`. -/
theorem contPoly_getD_eq_contPolyList_take {R : Type*} [CommRing R] (m : List R) {j : ℕ}
    (hj : j ≤ m.length) :
    contPoly j (fun i ↦ m.getD i 0) = contPolyList (m.take j) := by
  rw [contPolyList_def, List.length_take_of_le hj]
  refine contPoly_congr fun i hi ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

/-- At index `m.length - 1`, `contPoly (m.length - 1) (fun i ↦ m.getD i 0)` equals
`contPolyList m.dropLast`. -/
theorem contPoly_pred_length_eq_contPolyList_dropLast {R : Type*} [CommRing R] (m : List R) :
    contPoly (m.length - 1) (fun i ↦ m.getD i 0) = contPolyList m.dropLast := by
  rw [List.dropLast_eq_take]
  exact contPoly_getD_eq_contPolyList_take m (Nat.sub_le _ _)

@[simp]
theorem map_contPolyList {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : List R) :
    Polynomial.map f (contPolyList m) = contPolyList (m.map f) := by
  rw [contPolyList_def, contPolyList_def, map_contPoly, List.length_map]
  refine contPoly_congr fun i hi ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

@[simp, grind =]
theorem contPolyList_nil {R : Type*} [CommRing R] : contPolyList ([] : List R) = 1 := by
  simp [contPolyList]

@[simp, grind =]
theorem contPolyList_singleton {R : Type*} [CommRing R] (a : R) :
    contPolyList [a] = Polynomial.C a * Polynomial.X := by
  simp [contPolyList]

/-- List concatenation recurrence: for `m ≠ []`, `contPolyList (m ++ [a]) = C a * X * contPolyList m
+ contPolyList m.dropLast`. -/
theorem contPolyList_concat {R : Type*} [CommRing R] {m : List R} (hm : m ≠ []) (a : R) :
    contPolyList (m ++ [a]) =
      Polynomial.C a * Polynomial.X * contPolyList m + contPolyList m.dropLast := by
  have hn : 1 ≤ m.length := List.length_pos_of_ne_nil hm
  rw [contPolyList_def, List.length_append, List.length_singleton,
    contPoly_succ_of_one_le hn]
  have hlast : (m ++ [a]).getD m.length 0 = a := by
    simp [List.getD_eq_getElem?_getD]
  have h1 : contPoly m.length (fun i ↦ (m ++ [a]).getD i 0) = contPolyList m := by
    rw [contPolyList_def]
    refine contPoly_congr fun i hi ↦ ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have h2 : contPoly (m.length - 1) (fun i ↦ (m ++ [a]).getD i 0) = contPolyList m.dropLast := by
    rw [← contPoly_pred_length_eq_contPolyList_dropLast]
    refine contPoly_congr fun i hi ↦ ?_
    have hi' : i < m.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  rw [hlast, h1, h2]

/-- Two-step list concatenation recurrence valid for every list `m` (including `[]`). -/
theorem contPolyList_concat_concat {R : Type*} [CommRing R] (m : List R) (a b : R) :
    contPolyList (m ++ [a, b]) =
      Polynomial.C b * Polynomial.X * contPolyList (m ++ [a]) + contPolyList m := by
  have hcat : m ++ [a, b] = (m ++ [a]) ++ [b] := by simp
  have hne : m ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil m (List.cons_ne_nil a [])
  rw [hcat, contPolyList_concat hne b, List.dropLast_concat]

/-- Shifting the final entry of `m ++ [a]` by `c` adds `C c * X * contPolyList m`. -/
theorem contPolyList_concat_add {R : Type*} [CommRing R] (m : List R) (a c : R) :
    contPolyList (m ++ [a + c]) =
      contPolyList (m ++ [a]) + Polynomial.C c * Polynomial.X * contPolyList m := by
  by_cases hm : m = []
  · subst hm
    simp [map_add, add_mul]
  · rw [contPolyList_concat hm (a + c), contPolyList_concat hm a, map_add]
    ring

@[simp]
theorem contPolyList_coeff_length {R : Type*} [CommRing R] (m : List R) :
    (contPolyList m).coeff m.length = m.prod := by
  rw [contPolyList_def, contPoly_coeff_self]
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ, List.prod_append,
      List.prod_singleton, ← ih]
    have h1 : (∏ i ∈ Finset.range xs.length, (xs ++ [a]).getD i 0) =
        ∏ i ∈ Finset.range xs.length, xs.getD i 0 := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    have h2 : (xs ++ [a]).getD xs.length 0 = a := by
      simp [List.getD_eq_getElem?_getD]
    rw [h1, h2]

theorem contPolyList_natDegree_le {R : Type*} [CommRing R] (m : List R) :
    (contPolyList m).natDegree ≤ m.length :=
  contPoly_natDegree_le m.length _

theorem contPolyList_natDegree_eq {R : Type*} [CommRing R] {m : List R} (h : m.prod ≠ 0) :
    (contPolyList m).natDegree = m.length := by
  apply le_antisymm (contPolyList_natDegree_le m)
  apply Polynomial.le_natDegree_of_ne_zero
  rwa [contPolyList_coeff_length]

theorem contPolyList_leadingCoeff {R : Type*} [CommRing R] {m : List R} (h : m.prod ≠ 0) :
    (contPolyList m).leadingCoeff = m.prod := by
  rw [Polynomial.leadingCoeff, contPolyList_natDegree_eq h, contPolyList_coeff_length]

end ContPoly

/-! ### 4. Real evaluation of $f_n$ and representation of $c(\lambda^2, \mathbf{m})$ and
$w(\lambda^2, \mathbf{m})$ -/

section RealEvalAndContinuants

/-- Real evaluation $f_n(\lambda, m_0, \dots, m_{n-1}) \in \mathbb{R}$ for $\lambda \in \mathbb{R}$
and integer sequence $m : \mathbb{N} \to \mathbb{Z}$. -/
noncomputable def contPolyRealEval (lam : ℝ) (n : ℕ) (m : ℕ → ℤ) : ℝ :=
  Polynomial.aeval lam (contPoly n m)

theorem contPolyRealEval_def (lam : ℝ) (n : ℕ) (m : ℕ → ℤ) :
    contPolyRealEval lam n m = Polynomial.aeval lam (contPoly n m) := by rfl

@[simp]
theorem eval_contPoly_intCast (lam : ℝ) (n : ℕ) (m : ℕ → ℤ) :
    Polynomial.eval lam (contPoly n (fun i ↦ (m i : ℝ))) =
      Polynomial.aeval lam (contPoly n m) := by
  have hmap : contPoly n (fun i ↦ (m i : ℝ)) =
      Polynomial.map (algebraMap ℤ ℝ) (contPoly n m) := by
    symm
    exact map_contPoly (algebraMap ℤ ℝ) n m
  rw [hmap, Polynomial.eval_map_algebraMap]

theorem eval_map_intCast_contPoly (lam : ℝ) (n : ℕ) (m : ℕ → ℤ) :
    Polynomial.eval lam (Polynomial.map (Int.castRingHom ℝ) (contPoly n m)) =
      Polynomial.aeval lam (contPoly n m) :=
  Polynomial.eval_map_algebraMap (contPoly n m) lam

@[simp]
theorem eval_contPolyList_intCast (lam : ℝ) (m : List ℤ) :
    Polynomial.eval lam (contPolyList (m.map (Int.cast : ℤ → ℝ))) =
      Polynomial.aeval lam (contPolyList m) := by
  have hmap : contPolyList (m.map (Int.cast : ℤ → ℝ)) =
      Polynomial.map (algebraMap ℤ ℝ) (contPolyList m) := by
    symm
    exact map_contPolyList (algebraMap ℤ ℝ) m
  rw [hmap, Polynomial.eval_map_algebraMap]

theorem eval_map_intCast_contPolyList (lam : ℝ) (m : List ℤ) :
    Polynomial.eval lam (Polynomial.map (Int.castRingHom ℝ) (contPolyList m)) =
      Polynomial.aeval lam (contPolyList m) :=
  Polynomial.eval_map_algebraMap (contPolyList m) lam

theorem aeval_contPoly_add_two (lam : ℝ) (n : ℕ) (m : ℕ → ℤ) :
    Polynomial.aeval lam (contPoly (n + 2) m) =
      (m (n + 1) : ℝ) * lam * Polynomial.aeval lam (contPoly (n + 1) m) +
        Polynomial.aeval lam (contPoly n m) := by
  simp [contPoly_add_two]

theorem aeval_contPoly_succ_of_one_le (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ → ℤ) :
    Polynomial.aeval lam (contPoly (n + 1) m) =
      (m n : ℝ) * lam * Polynomial.aeval lam (contPoly n m) +
        Polynomial.aeval lam (contPoly (n - 1) m) := by
  simp [contPoly_succ_of_one_le hn]

theorem aeval_contPolyList_concat (lam : ℝ) {m : List ℤ} (hm : m ≠ []) (a : ℤ) :
    Polynomial.aeval lam (contPolyList (m ++ [a])) =
      (a : ℝ) * lam * Polynomial.aeval lam (contPolyList m) +
        Polynomial.aeval lam (contPolyList m.dropLast) := by
  simp [contPolyList_concat hm]

/-- Ratio shift identity $\frac{f_{n+1}(\lambda)}{\lambda f_n(\lambda)} = m_n +
\frac{f_{n-1}(\lambda)}{\lambda f_n(\lambda)}$ for $\lambda \neq 0$, $n \ge 1$, and
$f_n(\lambda) \neq 0$. -/
theorem aeval_contPoly_div_mul_eq {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) (m : ℕ → ℤ)
    (hfn : Polynomial.aeval lam (contPoly n m) ≠ 0) :
    Polynomial.aeval lam (contPoly (n + 1) m) / (lam * Polynomial.aeval lam (contPoly n m)) =
      (m n : ℝ) + Polynomial.aeval lam (contPoly (n - 1) m) /
        (lam * Polynomial.aeval lam (contPoly n m)) := by
  rw [aeval_contPoly_succ_of_one_le lam hn m, add_div, mul_assoc,
    mul_div_cancel_right₀ _ (mul_ne_zero hlam hfn)]

/-- Continued-fraction step identity for the ratio $\frac{f_{n+1}(\lambda)}{\lambda f_n(\lambda)}$:
when $\lambda \neq 0$, $n \ge 1$, $f_n(\lambda) \neq 0$, and $f_{n-1}(\lambda) \neq 0$,
$\frac{f_{n+1}(\lambda)}{\lambda f_n(\lambda)} = m_n + \frac{1}{\lambda^2 \cdot
\frac{f_n(\lambda)}{\lambda f_{n-1}(\lambda)}}$. -/
theorem aeval_contPoly_div_mul_eq_inv {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) (m : ℕ → ℤ)
    (hfn : Polynomial.aeval lam (contPoly n m) ≠ 0)
    (hfn_prev : Polynomial.aeval lam (contPoly (n - 1) m) ≠ 0) :
    Polynomial.aeval lam (contPoly (n + 1) m) / (lam * Polynomial.aeval lam (contPoly n m)) =
      (m n : ℝ) + 1 / (lam ^ 2 * (Polynomial.aeval lam (contPoly n m) /
        (lam * Polynomial.aeval lam (contPoly (n - 1) m)))) := by
  rw [aeval_contPoly_div_mul_eq hlam hn m hfn]
  congr 1
  field_simp [hlam, hfn, hfn_prev]

/-- Shifting the last entry of `m ++ [a]` by `c` shifts the ratio
$\frac{f_{|\mathbf{m}|+1}(\lambda)}{\lambda f_{|\mathbf{m}|}(\lambda)}$ additively by $c$. -/
theorem aeval_contPolyList_concat_add_div {lam : ℝ} (hlam : lam ≠ 0) (m : List ℤ) (a c : ℤ)
    (hfm : Polynomial.aeval lam (contPolyList m) ≠ 0) :
    Polynomial.aeval lam (contPolyList (m ++ [a + c])) /
        (lam * Polynomial.aeval lam (contPolyList m)) =
      Polynomial.aeval lam (contPolyList (m ++ [a])) /
        (lam * Polynomial.aeval lam (contPolyList m)) + (c : ℝ) := by
  have hadd : Polynomial.aeval lam (contPolyList (m ++ [a + c])) =
      Polynomial.aeval lam (contPolyList (m ++ [a])) +
        (c : ℝ) * (lam * Polynomial.aeval lam (contPolyList m)) := by
    simp [contPolyList_concat_add, mul_assoc]
  rw [hadd, add_div, mul_div_cancel_right₀ _ (mul_ne_zero hlam hfm)]

private theorem path_sq_bundle {lam : ℝ} (hlam : 0 < lam) :
    ∀ {m : List ℤ}, IsConductorPath (lam ^ 2) m →
      (∀ j ≤ m.length - 1, Polynomial.aeval lam (contPolyList (m.take j)) ≠ 0) ∧
      contFracVal (lam ^ 2) m =
        Polynomial.aeval lam (contPolyList m) /
          (lam * Polynomial.aeval lam (contPolyList m.dropLast)) ∧
      pathWeight (lam ^ 2) m = |Polynomial.aeval lam (contPolyList m.dropLast)| := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hq_ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_ne
  intro m hm_path
  induction m using List.reverseRecOn with
  | nil => exact (not_isConductorPath_nil _ hm_path).elim
  | append_singleton xs a ih =>
    by_cases hxs : xs = []
    · subst hxs
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by simpa using hj
        subst hj0
        simp
      · simp [mul_div_cancel_right₀ _ hlam_ne]
      · simp
    · obtain ⟨hpath_xs, hc_xs_ne⟩ := (isConductorPath_concat_iff hq_ne hxs a).mp hm_path
      obtain ⟨hpref_xs, hc_xs, hw_xs⟩ := ih hpath_xs
      have hlen_xs : 1 ≤ xs.length := List.length_pos_of_ne_nil hxs
      have hf_xs_ne : Polynomial.aeval lam (contPolyList xs) ≠ 0 := by
        intro hf0
        apply hc_xs_ne
        rw [hc_xs, hf0, zero_div]
      have hf_drop_ne : Polynomial.aeval lam (contPolyList xs.dropLast) ≠ 0 := by
        rw [List.dropLast_eq_take]
        exact hpref_xs (xs.length - 1) le_rfl
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        have hlen_sub : (xs ++ [a]).length - 1 = xs.length := by simp
        rw [hlen_sub] at hj
        rw [List.take_append_of_le_length hj]
        rcases eq_or_lt_of_le hj with rfl | hj_lt
        · simpa using hf_xs_ne
        · exact hpref_xs j (by omega)
      · rw [contFracVal_concat hxs hm_path, List.dropLast_concat,
          aeval_contPolyList_concat lam hxs a, hc_xs]
        field_simp [hlam_ne, hf_xs_ne, hf_drop_ne]
      · rw [pathWeight_concat (sq_nonneg lam) hxs a, List.dropLast_concat,
          Real.sqrt_sq hlam.le, hc_xs, hw_xs, abs_div, abs_mul, abs_of_pos hlam]
        have habs_drop : |Polynomial.aeval lam (contPolyList xs.dropLast)| ≠ 0 :=
          abs_ne_zero.mpr hf_drop_ne
        field_simp [hlam_ne, habs_drop]

/-- If $\lambda > 0$ and $\mathbf{m}$ is a path for $q = \lambda^2$, then every proper prefix
continuant $f_j(\lambda, \mathbf{m})$ ($0 \le j \le |\mathbf{m}| - 1$) is nonzero. -/
theorem IsConductorPath.aeval_contPoly_ne_zero {lam : ℝ} (hlam : 0 < lam) {m : List ℤ}
    (h : IsConductorPath (lam ^ 2) m) {j : ℕ} (hj : j ≤ m.length - 1) :
    Polynomial.aeval lam (contPoly j (fun i ↦ m.getD i 0)) ≠ 0 := by
  rw [contPoly_getD_eq_contPolyList_take m (le_trans hj (Nat.sub_le _ _))]
  exact (path_sq_bundle hlam h).1 j hj

theorem IsConductorPath.aeval_contPolyList_take_ne_zero {lam : ℝ} (hlam : 0 < lam) {m : List ℤ}
    (h : IsConductorPath (lam ^ 2) m) {j : ℕ} (hj : j ≤ m.length - 1) :
    Polynomial.aeval lam (contPolyList (m.take j)) ≠ 0 :=
  (path_sq_bundle hlam h).1 j hj

theorem IsConductorPath.aeval_contPolyList_dropLast_ne_zero {lam : ℝ} (hlam : 0 < lam) {m : List ℤ}
    (h : IsConductorPath (lam ^ 2) m) :
    Polynomial.aeval lam (contPolyList m.dropLast) ≠ 0 := by
  rw [List.dropLast_eq_take]
  exact (path_sq_bundle hlam h).1 (m.length - 1) le_rfl

/-- Continuant quotient formula for $c(\lambda^2, \mathbf{m})$: if $\lambda > 0$ and $\mathbf{m}$ is
a conductor path for $q = \lambda^2$, then $c(\lambda^2, \mathbf{m}) = \frac{f_{n+1}(\lambda,
\mathbf{m})}{\lambda f_n(\lambda, \mathbf{m}_{n-1})}$. -/
theorem contFracVal_sq_eq_contPoly_div {lam : ℝ} (hlam : 0 < lam) {m : List ℤ}
    (h : IsConductorPath (lam ^ 2) m) :
    contFracVal (lam ^ 2) m =
      Polynomial.aeval lam (contPoly m.length (fun i ↦ m.getD i 0)) /
        (lam * Polynomial.aeval lam (contPoly (m.length - 1) (fun i ↦ m.getD i 0))) := by
  rw [← contPolyList_def, contPoly_pred_length_eq_contPolyList_dropLast]
  exact (path_sq_bundle hlam h).2.1

/-- List-form continuant quotient formula for $c(\lambda^2, \mathbf{m})$. -/
theorem contFracVal_sq_eq_contPolyList_div {lam : ℝ} (hlam : 0 < lam) {m : List ℤ}
    (h : IsConductorPath (lam ^ 2) m) :
    contFracVal (lam ^ 2) m =
      Polynomial.aeval lam (contPolyList m) /
        (lam * Polynomial.aeval lam (contPolyList m.dropLast)) :=
  (path_sq_bundle hlam h).2.1

/-- Continuant weight formula for $w(\lambda^2, \mathbf{m})$: if $\lambda > 0$ and $\mathbf{m}$ is a
conductor path for $q = \lambda^2$, then $w(\lambda^2, \mathbf{m}) = |f_n(\lambda,
\mathbf{m}_{n-1})|$. -/
theorem pathWeight_sq_eq_abs_contPoly {lam : ℝ} (hlam : 0 < lam) {m : List ℤ}
    (h : IsConductorPath (lam ^ 2) m) :
    pathWeight (lam ^ 2) m =
      |Polynomial.aeval lam (contPoly (m.length - 1) (fun i ↦ m.getD i 0))| := by
  rw [contPoly_pred_length_eq_contPolyList_dropLast]
  exact (path_sq_bundle hlam h).2.2

/-- List-form continuant weight formula for $w(\lambda^2, \mathbf{m})$. -/
theorem pathWeight_sq_eq_abs_contPolyList {lam : ℝ} (hlam : 0 < lam) {m : List ℤ}
    (h : IsConductorPath (lam ^ 2) m) :
    pathWeight (lam ^ 2) m = |Polynomial.aeval lam (contPolyList m.dropLast)| :=
  (path_sq_bundle hlam h).2.2

/-- Necessary and sufficient continuant criterion for `IsConductorPath (lam ^ 2) m` ($\lambda > 0$):
`m` is nonempty and $f_j(\lambda, \mathbf{m}) \neq 0$ for all $1 \le j \le |\mathbf{m}| - 1$. -/
theorem isConductorPath_sq_iff {lam : ℝ} (hlam : 0 < lam) (m : List ℤ) :
    IsConductorPath (lam ^ 2) m ↔
      m ≠ [] ∧ ∀ j ∈ Finset.Icc 1 (m.length - 1),
        Polynomial.aeval lam (contPoly j (fun i ↦ m.getD i 0)) ≠ 0 := by
  constructor
  · intro h
    refine ⟨h.ne_nil, fun j hj ↦ ?_⟩
    exact h.aeval_contPoly_ne_zero hlam (Finset.mem_Icc.mp hj).2
  · induction m using List.reverseRecOn with
    | nil =>
      rintro ⟨hne, _⟩
      exact (hne rfl).elim
    | append_singleton xs a ih =>
      rintro ⟨_, hall⟩
      by_cases hxs : xs = []
      · subst hxs
        exact isConductorPath_singleton _ a
      · have hq_ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
        have hlen_xs : 1 ≤ xs.length := List.length_pos_of_ne_nil hxs
        have hlen_sub : (xs ++ [a]).length - 1 = xs.length := by simp
        have hpath_xs : IsConductorPath (lam ^ 2) xs := by
          apply ih
          refine ⟨hxs, fun j hj ↦ ?_⟩
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
          have hj_mem : j ∈ Finset.Icc 1 ((xs ++ [a]).length - 1) := by
            rw [hlen_sub]
            exact Finset.mem_Icc.mpr ⟨hj1, le_trans hj2 (Nat.sub_le _ _)⟩
          have hcongr : contPoly j (fun i ↦ xs.getD i 0) =
              contPoly j (fun i ↦ (xs ++ [a]).getD i 0) := by
            refine contPoly_congr fun i hi ↦ ?_
            have hi_lt : i < xs.length := by omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_lt]
          rw [hcongr]
          exact hall j hj_mem
        rw [isConductorPath_concat_iff hq_ne hxs a]
        refine ⟨hpath_xs, ?_⟩
        rw [contFracVal_sq_eq_contPoly_div hlam hpath_xs]
        have hnum : Polynomial.aeval lam (contPoly xs.length (fun i ↦ xs.getD i 0)) ≠ 0 := by
          have hmem : xs.length ∈ Finset.Icc 1 ((xs ++ [a]).length - 1) := by
            rw [hlen_sub]
            exact Finset.mem_Icc.mpr ⟨hlen_xs, le_rfl⟩
          have hcongr : contPoly xs.length (fun i ↦ xs.getD i 0) =
              contPoly xs.length (fun i ↦ (xs ++ [a]).getD i 0) := by
            refine contPoly_congr fun i hi ↦ ?_
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
          rw [hcongr]
          exact hall xs.length hmem
        have hden : lam * Polynomial.aeval lam
            (contPoly (xs.length - 1) (fun i ↦ xs.getD i 0)) ≠ 0 :=
          mul_ne_zero hlam.ne' (hpath_xs.aeval_contPoly_ne_zero hlam le_rfl)
        exact div_ne_zero hnum hden

theorem isConductorPath_sq_iff_contPolyList {lam : ℝ} (hlam : 0 < lam) (m : List ℤ) :
    IsConductorPath (lam ^ 2) m ↔
      m ≠ [] ∧ ∀ j ∈ Finset.Icc 1 (m.length - 1),
        Polynomial.aeval lam (contPolyList (m.take j)) ≠ 0 := by
  rw [isConductorPath_sq_iff hlam m]
  refine and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ ?_
  have hj_le : j ≤ m.length := le_trans (Finset.mem_Icc.mp hj).2 (Nat.sub_le _ _)
  rw [contPoly_getD_eq_contPolyList_take m hj_le]

/-- Necessary and sufficient continuant criterion for `IsConductorLoop (lam ^ 2) m` ($\lambda > 0$):
`m` is nonempty, $f_j(\lambda, \mathbf{m}) \neq 0$ for $1 \le j \le |\mathbf{m}| - 1$, and
$f_{|\mathbf{m}|}(\lambda, \mathbf{m}) = 0$. -/
theorem isConductorLoop_sq_iff {lam : ℝ} (hlam : 0 < lam) (m : List ℤ) :
    IsConductorLoop (lam ^ 2) m ↔
      m ≠ [] ∧
        (∀ j ∈ Finset.Icc 1 (m.length - 1),
          Polynomial.aeval lam (contPoly j (fun i ↦ m.getD i 0)) ≠ 0) ∧
        Polynomial.aeval lam (contPoly m.length (fun i ↦ m.getD i 0)) = 0 := by
  constructor
  · rintro ⟨hpath, hval⟩
    obtain ⟨hne, hall⟩ := (isConductorPath_sq_iff hlam m).mp hpath
    refine ⟨hne, hall, ?_⟩
    rw [contFracVal_sq_eq_contPoly_div hlam hpath] at hval
    have hden : lam * Polynomial.aeval lam
        (contPoly (m.length - 1) (fun i ↦ m.getD i 0)) ≠ 0 :=
      mul_ne_zero hlam.ne' (hpath.aeval_contPoly_ne_zero hlam le_rfl)
    exact (div_eq_zero_iff.mp hval).resolve_right hden
  · rintro ⟨hne, hall, hzero⟩
    have hpath : IsConductorPath (lam ^ 2) m := (isConductorPath_sq_iff hlam m).mpr ⟨hne, hall⟩
    refine ⟨hpath, ?_⟩
    rw [contFracVal_sq_eq_contPoly_div hlam hpath, hzero, zero_div]

theorem isConductorLoop_sq_iff_contPolyList {lam : ℝ} (hlam : 0 < lam) (m : List ℤ) :
    IsConductorLoop (lam ^ 2) m ↔
      m ≠ [] ∧
        (∀ j ∈ Finset.Icc 1 (m.length - 1),
          Polynomial.aeval lam (contPolyList (m.take j)) ≠ 0) ∧
        Polynomial.aeval lam (contPolyList m) = 0 := by
  rw [isConductorLoop_sq_iff hlam m, ← contPolyList_def]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun j hj ↦ ?_
  have hj_le : j ≤ m.length := le_trans (Finset.mem_Icc.mp hj).2 (Nat.sub_le _ _)
  rw [contPoly_getD_eq_contPolyList_take m hj_le]

/-- For $q > 0$, `m` is a conductor path for `q` iff `m ≠ []` and $f_j(\sqrt{q}, \mathbf{m}) \neq 0$
for all $1 \le j \le |\mathbf{m}| - 1$. -/
theorem isConductorPath_iff_contPoly {q : ℝ} (hq : 0 < q) (m : List ℤ) :
    IsConductorPath q m ↔
      m ≠ [] ∧ ∀ j ∈ Finset.Icc 1 (m.length - 1),
        Polynomial.aeval (Real.sqrt q) (contPoly j (fun i ↦ m.getD i 0)) ≠ 0 := by
  conv_lhs => rw [← Real.sq_sqrt hq.le]
  exact isConductorPath_sq_iff (Real.sqrt_pos_of_pos hq) m

theorem isConductorPath_iff_contPolyList {q : ℝ} (hq : 0 < q) (m : List ℤ) :
    IsConductorPath q m ↔
      m ≠ [] ∧ ∀ j ∈ Finset.Icc 1 (m.length - 1),
        Polynomial.aeval (Real.sqrt q) (contPolyList (m.take j)) ≠ 0 := by
  conv_lhs => rw [← Real.sq_sqrt hq.le]
  exact isConductorPath_sq_iff_contPolyList (Real.sqrt_pos_of_pos hq) m

/-- For $q > 0$, `m` is a loop in $L(q)$ iff `m ≠ []`, $f_j(\sqrt{q}, \mathbf{m}) \neq 0$ for
$1 \le j \le |\mathbf{m}| - 1$, and $f_{|\mathbf{m}|}(\sqrt{q}, \mathbf{m}) = 0$. -/
theorem isConductorLoop_iff_contPoly {q : ℝ} (hq : 0 < q) (m : List ℤ) :
    IsConductorLoop q m ↔
      m ≠ [] ∧
        (∀ j ∈ Finset.Icc 1 (m.length - 1),
          Polynomial.aeval (Real.sqrt q) (contPoly j (fun i ↦ m.getD i 0)) ≠ 0) ∧
        Polynomial.aeval (Real.sqrt q) (contPoly m.length (fun i ↦ m.getD i 0)) = 0 := by
  conv_lhs => rw [← Real.sq_sqrt hq.le]
  exact isConductorLoop_sq_iff (Real.sqrt_pos_of_pos hq) m

theorem isConductorLoop_iff_contPolyList {q : ℝ} (hq : 0 < q) (m : List ℤ) :
    IsConductorLoop q m ↔
      m ≠ [] ∧
        (∀ j ∈ Finset.Icc 1 (m.length - 1),
          Polynomial.aeval (Real.sqrt q) (contPolyList (m.take j)) ≠ 0) ∧
        Polynomial.aeval (Real.sqrt q) (contPolyList m) = 0 := by
  conv_lhs => rw [← Real.sq_sqrt hq.le]
  exact isConductorLoop_sq_iff_contPolyList (Real.sqrt_pos_of_pos hq) m

theorem IsConductorPath.aeval_sqrt_contPoly_ne_zero {q : ℝ} (hq : 0 < q) {m : List ℤ}
    (h : IsConductorPath q m) {j : ℕ} (hj : j ≤ m.length - 1) :
    Polynomial.aeval (Real.sqrt q) (contPoly j (fun i ↦ m.getD i 0)) ≠ 0 := by
  rw [← Real.sq_sqrt hq.le] at h
  exact h.aeval_contPoly_ne_zero (Real.sqrt_pos_of_pos hq) hj

theorem IsConductorPath.aeval_sqrt_contPolyList_dropLast_ne_zero {q : ℝ} (hq : 0 < q) {m : List ℤ}
    (h : IsConductorPath q m) :
    Polynomial.aeval (Real.sqrt q) (contPolyList m.dropLast) ≠ 0 := by
  rw [← Real.sq_sqrt hq.le] at h
  exact h.aeval_contPolyList_dropLast_ne_zero (Real.sqrt_pos_of_pos hq)

/-- For $q > 0$ and a conductor path `m`, $c(q, \mathbf{m}) =
\frac{f_{|\mathbf{m}|}(\sqrt{q}, \mathbf{m})}{\sqrt{q} \, f_{|\mathbf{m}|-1}(\sqrt{q},
\mathbf{m}_{|\mathbf{m}|-2})}$. -/
theorem contFracVal_eq_contPoly_div {q : ℝ} (hq : 0 < q) {m : List ℤ}
    (h : IsConductorPath q m) :
    contFracVal q m =
      Polynomial.aeval (Real.sqrt q) (contPoly m.length (fun i ↦ m.getD i 0)) /
        (Real.sqrt q *
          Polynomial.aeval (Real.sqrt q) (contPoly (m.length - 1) (fun i ↦ m.getD i 0))) := by
  have hpath : IsConductorPath ((Real.sqrt q) ^ 2) m := by rwa [Real.sq_sqrt hq.le]
  simpa [Real.sq_sqrt hq.le] using contFracVal_sq_eq_contPoly_div (Real.sqrt_pos_of_pos hq) hpath

theorem contFracVal_eq_contPolyList_div {q : ℝ} (hq : 0 < q) {m : List ℤ}
    (h : IsConductorPath q m) :
    contFracVal q m =
      Polynomial.aeval (Real.sqrt q) (contPolyList m) /
        (Real.sqrt q * Polynomial.aeval (Real.sqrt q) (contPolyList m.dropLast)) := by
  have hpath : IsConductorPath ((Real.sqrt q) ^ 2) m := by rwa [Real.sq_sqrt hq.le]
  simpa [Real.sq_sqrt hq.le] using
    contFracVal_sq_eq_contPolyList_div (Real.sqrt_pos_of_pos hq) hpath

/-- For $q > 0$ and a conductor path `m`, $w(q, \mathbf{m}) =
|f_{|\mathbf{m}|-1}(\sqrt{q}, \mathbf{m}_{|\mathbf{m}|-2})|$. -/
theorem pathWeight_eq_abs_contPoly {q : ℝ} (hq : 0 < q) {m : List ℤ}
    (h : IsConductorPath q m) :
    pathWeight q m =
      |Polynomial.aeval (Real.sqrt q) (contPoly (m.length - 1) (fun i ↦ m.getD i 0))| := by
  have hpath : IsConductorPath ((Real.sqrt q) ^ 2) m := by rwa [Real.sq_sqrt hq.le]
  simpa [Real.sq_sqrt hq.le] using pathWeight_sq_eq_abs_contPoly (Real.sqrt_pos_of_pos hq) hpath

theorem pathWeight_eq_abs_contPolyList {q : ℝ} (hq : 0 < q) {m : List ℤ}
    (h : IsConductorPath q m) :
    pathWeight q m =
      |Polynomial.aeval (Real.sqrt q) (contPolyList m.dropLast)| := by
  have hpath : IsConductorPath ((Real.sqrt q) ^ 2) m := by rwa [Real.sq_sqrt hq.le]
  simpa [Real.sq_sqrt hq.le] using
    pathWeight_sq_eq_abs_contPolyList (Real.sqrt_pos_of_pos hq) hpath

/-- Concrete non-vacuity benchmark: `[1, -2]` is a non-zero proper loop for $q = 1 / 2$ of weight
$\sqrt{1 / 2} \neq 1$, witnessing $(1 / 2 : \mathbb{R}) \in \mathrm{forbiddenRatConductorSet}$. -/
theorem one_half_mem_forbiddenRatConductorSet :
    (1 / 2 : ℝ) ∈ forbiddenRatConductorSet ∧ IsNonzeroProperConductorLoop (1 / 2) [1, -2] := by
  have hcat : ([1, -2] : List ℤ) = [1] ++ [-2] := rfl
  have hpath12 : IsConductorPath (1 / 2) [1, -2] := by
    rw [hcat, isConductorPath_concat_iff (by norm_num) (List.cons_ne_nil _ _) (-2)]
    exact ⟨isConductorPath_singleton _ 1, by simp⟩
  have hval12 : contFracVal (1 / 2) [1, -2] = 0 := by
    have hpath12' : IsConductorPath (1 / 2) ([1] ++ [-2]) := hpath12
    rw [hcat, contFracVal_concat (List.cons_ne_nil _ _) hpath12', contFracVal_singleton]
    norm_num
  have hloop : IsConductorLoop (1 / 2) [1, -2] := ⟨hpath12, hval12⟩
  have hnz : IsNonzeroProperConductorLoop (1 / 2) [1, -2] := by
    rw [isNonzeroProperConductorLoop_iff]
    refine ⟨hloop, by simp, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  rw [mem_forbiddenRatConductorSet_iff, isForbiddenConductor_iff]
  refine ⟨⟨⟨1 / 2, by norm_num⟩, by norm_num, [1, -2],
    (mem_conductorLoopSet_iff _ _).mpr hloop, ?_⟩, hnz⟩
  rw [hcat, pathWeight_concat (by norm_num) (List.cons_ne_nil _ _) (-2), contFracVal_singleton,
    pathWeight_singleton]
  simp

end RealEvalAndContinuants

end Papers.arxiv_2408_10385

end
