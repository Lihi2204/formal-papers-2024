module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Z. Wan, "Finding a Shortest $M$-link
   Path in a Monge Directed Acyclic Graph", arXiv:2408.00227, https://arxiv.org/abs/2408.00227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00227.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Linear-Time SMAWK Algorithm for Upper-Triangular and Rectangular Monge Matrices

This module provides a self-contained, cost-tracked (`CostM`) implementation and verification of
the SMAWK algorithm (Aggarwal–Klawe–Moran–Shor–Wilber 1987) for computing column minima (under
either least-row or greatest-row tie-breaking) of Monge matrices restricted to strictly
upper-triangular valid entries $i < j$. This single routine powers all four SMAWK call sites in
Joy Z. Wan (`arXiv:2408.00227`):

* Parsimonious Bellman-Ford `PBF(s, m, n)` (Section 2, lines 321–383);
* Wilber's linear-time 1D concave DP and optimal parent trees $\pi_s^{\min}, \pi_s^{\max}$
  (Section 3, lines 599–606);
* Contraction edge computation $h(j) = \min_{s + m \le i < r} (f_s(m, i) + c_s(i, j))$
  (Section 5, lines 1165–1188).

## Main definitions and results

* `IsUpperMonge`: Monge inequality on valid pairs $i_1 < i_2 < j_1 < j_2$.
* `IsOptRow`: specification of the unique least (`TieBreak.first`) or greatest (`TieBreak.last`)
  valid minimizer in a column.
* `smawkColMin`: recursive SMAWK algorithm in `CostM (Array ℕ)`.
* `smawkColMin_spec`: exact correctness of `smawkColMin`.
* `smawkColMin_steps_le` and `smawkColMin_space_le`: explicit linear bounds
  `steps ≤ 2 * rows.length + 20 * cols.size + 1` and
  `space ≤ 2 * rows.length + 16 * cols.size + 4`.
-/

public section

namespace Papers.arxiv_2408_00227

open Cslib.Algorithms.Lean

/-! ### Specification: Upper-Triangular Monge Matrices and Column Minimizers -/

/-- Tie-breaking rule for column minimizers: `first` selects the least row index ($\pi^{\min}$),
and `last` selects the greatest row index ($\pi^{\max}$). -/
inductive TieBreak where
  /-- Choose the smallest row index attaining the minimum. -/
  | first
  /-- Choose the largest row index attaining the minimum. -/
  | last
  deriving DecidableEq, Repr

/-- Matrix `A : ℕ → ℕ → ℝ` satisfies the Monge (submodularity) inequality on strictly
upper-triangular valid pairs $i_1 < i_2 < j_1 < j_2$ drawn from `rows` and `cols`. -/
def IsUpperMonge (A : ℕ → ℕ → ℝ) (rows : List ℕ) (cols : Array ℕ) : Prop :=
  ∀ i₁ ∈ rows, ∀ i₂ ∈ rows, ∀ j₁ ∈ cols.toList, ∀ j₂ ∈ cols.toList,
    i₁ < i₂ → i₂ < j₁ → j₁ < j₂ →
      A i₁ j₁ + A i₂ j₂ ≤ A i₁ j₂ + A i₂ j₁

theorem isUpperMonge_iff {A : ℕ → ℕ → ℝ} {rows : List ℕ} {cols : Array ℕ} :
    IsUpperMonge A rows cols ↔
      ∀ i₁ ∈ rows, ∀ i₂ ∈ rows, ∀ j₁ ∈ cols.toList, ∀ j₂ ∈ cols.toList,
        i₁ < i₂ → i₂ < j₁ → j₁ < j₂ →
          A i₁ j₁ + A i₂ j₂ ≤ A i₁ j₂ + A i₂ j₁ := by
  rfl

theorem IsUpperMonge.subset {A : ℕ → ℕ → ℝ} {rows rows' : List ℕ} {cols cols' : Array ℕ}
    (h : IsUpperMonge A rows cols)
    (hr : ∀ i ∈ rows', i ∈ rows) (hc : ∀ j ∈ cols'.toList, j ∈ cols.toList) :
    IsUpperMonge A rows' cols' :=
  fun i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ h1 h2 h3 ↦
    h i₁ (hr i₁ hi₁) i₂ (hr i₂ hi₂) j₁ (hc j₁ hj₁) j₂ (hc j₂ hj₂) h1 h2 h3

/-- For any `G : MongeDAG s N` and row offset `g : ℕ → ℝ`, the matrix `A i j = g i + G.c i j`
is `IsUpperMonge` whenever all rows are $\ge s$ and all columns are $\le N$. -/
theorem isUpperMonge_of_mongeDAG {s N : ℕ} (G : MongeDAG s N) (g : ℕ → ℝ)
    (rows : List ℕ) (cols : Array ℕ)
    (hr : ∀ i ∈ rows, s ≤ i) (hc : ∀ j ∈ cols.toList, j ≤ N) :
    IsUpperMonge (fun i j ↦ g i + G.c i j) rows cols := by
  intro i₁ hi₁ i₂ _ j₁ _ j₂ hj₂ h1 h2 h3
  have hm := G.monge (hr i₁ hi₁) h1 h2 h3 (hc j₂ hj₂)
  linarith

/-- `IsOptRow tb A rows j r` states that `r` is the unique `tb`-optimal valid row (`r < j`) in
`rows` minimizing `A · j`. -/
def IsOptRow (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : List ℕ) (j r : ℕ) : Prop :=
  r ∈ rows ∧ r < j ∧
  (∀ i ∈ rows, i < j → A r j ≤ A i j) ∧
  (match tb with
   | .first => ∀ i ∈ rows, i < j → A i j = A r j → r ≤ i
   | .last => ∀ i ∈ rows, i < j → A i j = A r j → i ≤ r)

theorem isOptRow_iff {tb : TieBreak} {A : ℕ → ℕ → ℝ} {rows : List ℕ} {j r : ℕ} :
    IsOptRow tb A rows j r ↔
      r ∈ rows ∧ r < j ∧
      (∀ i ∈ rows, i < j → A r j ≤ A i j) ∧
      (match tb with
       | .first => ∀ i ∈ rows, i < j → A i j = A r j → r ≤ i
       | .last => ∀ i ∈ rows, i < j → A i j = A r j → i ≤ r) := by
  rfl

theorem IsOptRow.unique {tb : TieBreak} {A : ℕ → ℕ → ℝ} {rows : List ℕ} {j r₁ r₂ : ℕ}
    (h₁ : IsOptRow tb A rows j r₁) (h₂ : IsOptRow tb A rows j r₂) : r₁ = r₂ := by
  have heq : A r₁ j = A r₂ j := le_antisymm (h₁.2.2.1 r₂ h₂.1 h₂.2.1) (h₂.2.2.1 r₁ h₁.1 h₁.2.1)
  cases tb with
  | first =>
    exact le_antisymm (h₁.2.2.2 r₂ h₂.1 h₂.2.1 heq.symm) (h₂.2.2.2 r₁ h₁.1 h₁.2.1 heq)
  | last =>
    exact le_antisymm (h₂.2.2.2 r₁ h₁.1 h₁.2.1 heq) (h₁.2.2.2 r₂ h₂.1 h₂.2.1 heq.symm)

theorem exists_isOptRow (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : List ℕ) (j : ℕ)
    (hne : ∃ i ∈ rows, i < j) : ∃ r, IsOptRow tb A rows j r := by
  let V : Finset ℕ := rows.toFinset.filter (· < j)
  have hVne : V.Nonempty := by
    rcases hne with ⟨i, hi, hij⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hij⟩⟩
  let mVal : ℝ := V.inf' hVne (fun i ↦ A i j)
  let O : Finset ℕ := V.filter (fun i ↦ A i j = mVal)
  have hOne : O.Nonempty := by
    obtain ⟨i, hi, hieq⟩ := Finset.exists_mem_eq_inf' hVne (fun u ↦ A u j)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hieq.symm⟩⟩
  cases tb with
  | first =>
    refine ⟨O.min' hOne, ?_⟩
    have hmem := Finset.mem_filter.mp (Finset.min'_mem O hOne)
    have hVmem := Finset.mem_filter.mp hmem.1
    refine ⟨List.mem_toFinset.mp hVmem.1, hVmem.2, ?_, ?_⟩
    · intro i hi hij
      rw [hmem.2]
      exact Finset.inf'_le (f := fun u ↦ A u j)
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hij⟩)
    · intro i hi hij heq
      have hiO : i ∈ O := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hij⟩, heq.trans hmem.2⟩
      exact Finset.min'_le O i hiO
  | last =>
    refine ⟨O.max' hOne, ?_⟩
    have hmem := Finset.mem_filter.mp (Finset.max'_mem O hOne)
    have hVmem := Finset.mem_filter.mp hmem.1
    refine ⟨List.mem_toFinset.mp hVmem.1, hVmem.2, ?_, ?_⟩
    · intro i hi hij
      rw [hmem.2]
      exact Finset.inf'_le (f := fun u ↦ A u j)
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hij⟩)
    · intro i hi hij heq
      have hiO : i ∈ O := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hij⟩, heq.trans hmem.2⟩
      exact Finset.le_max' O i hiO

theorem IsOptRow.of_subset {tb : TieBreak} {A : ℕ → ℕ → ℝ} {rows rows' : List ℕ} {j r : ℕ}
    (hsub : ∀ i ∈ rows', i ∈ rows) (hopt : IsOptRow tb A rows j r) (hr' : r ∈ rows') :
    IsOptRow tb A rows' j r := by
  refine ⟨hr', hopt.2.1, fun i hi hij ↦ hopt.2.2.1 i (hsub i hi) hij, ?_⟩
  cases tb with
  | first => exact fun i hi hij heq ↦ hopt.2.2.2 i (hsub i hi) hij heq
  | last => exact fun i hi hij heq ↦ hopt.2.2.2 i (hsub i hi) hij heq

/-- Dominance comparison for `r₁ < r₂` at column `j`: returns `true` iff `r₂ < j` and row `r₂`
strictly beats `r₁` under tie-breaking `tb`. -/
noncomputable def beats (tb : TieBreak) (A : ℕ → ℕ → ℝ) (r₁ r₂ j : ℕ) : Bool :=
  match tb with
  | .first => decide (r₂ < j ∧ A r₂ j < A r₁ j)
  | .last => decide (r₂ < j ∧ A r₂ j ≤ A r₁ j)

private theorem beats_rightward {tb : TieBreak} {A : ℕ → ℕ → ℝ} {rows : List ℕ} {cols : Array ℕ}
    (hM : IsUpperMonge A rows cols)
    {r₁ r₂ j₁ j₂ : ℕ} (hr₁ : r₁ ∈ rows) (hr₂ : r₂ ∈ rows)
    (hj₁ : j₁ ∈ cols.toList) (hj₂ : j₂ ∈ cols.toList)
    (hr : r₁ < r₂) (hj : j₁ ≤ j₂) (hb : beats tb A r₁ r₂ j₁ = true) :
    ¬ IsOptRow tb A rows j₂ r₁ := by
  intro hopt
  cases tb with
  | first =>
    simp only [beats, decide_eq_true_eq] at hb
    rcases eq_or_lt_of_le hj with rfl | hj'
    · exact not_lt_of_ge (hopt.2.2.1 r₂ hr₂ hb.1) hb.2
    · have hm := hM r₁ hr₁ r₂ hr₂ j₁ hj₁ j₂ hj₂ hr hb.1 hj'
      have hle := hopt.2.2.1 r₂ hr₂ (lt_trans hb.1 hj')
      linarith
  | last =>
    simp only [beats, decide_eq_true_eq] at hb
    rcases eq_or_lt_of_le hj with rfl | hj'
    · have hle := hopt.2.2.1 r₂ hr₂ hb.1
      have heq : A r₂ j₁ = A r₁ j₁ := le_antisymm hb.2 hle
      exact not_le_of_gt hr (hopt.2.2.2 r₂ hr₂ hb.1 heq)
    · have hm := hM r₁ hr₁ r₂ hr₂ j₁ hj₁ j₂ hj₂ hr hb.1 hj'
      have hle := hopt.2.2.1 r₂ hr₂ (lt_trans hb.1 hj')
      have heq : A r₂ j₂ = A r₁ j₂ := by linarith
      exact not_le_of_gt hr (hopt.2.2.2 r₂ hr₂ (lt_trans hb.1 hj') heq)

private theorem not_beats_leftward {tb : TieBreak} {A : ℕ → ℕ → ℝ} {rows : List ℕ} {cols : Array ℕ}
    (hM : IsUpperMonge A rows cols)
    {r₁ r₂ j₁ j₂ : ℕ} (hr₁ : r₁ ∈ rows) (hr₂ : r₂ ∈ rows)
    (hj₁ : j₁ ∈ cols.toList) (hj₂ : j₂ ∈ cols.toList)
    (hr : r₁ < r₂) (hj : j₁ ≤ j₂) (hb : beats tb A r₁ r₂ j₂ = false) :
    ¬ IsOptRow tb A rows j₁ r₂ := by
  intro hopt
  have hr₂_lt : r₂ < j₁ := hopt.2.1
  have hr₁_lt : r₁ < j₁ := lt_trans hr hr₂_lt
  have hr₂_lt2 : r₂ < j₂ := lt_of_lt_of_le hr₂_lt hj
  cases tb with
  | first =>
    simp only [beats, decide_eq_false_iff_not, not_and, not_lt] at hb
    have hle2 := hb hr₂_lt2
    rcases eq_or_lt_of_le hj with rfl | hj'
    · have hle1 := hopt.2.2.1 r₁ hr₁ hr₁_lt
      have heq : A r₁ j₁ = A r₂ j₁ := le_antisymm hle2 hle1
      exact not_le_of_gt hr (hopt.2.2.2 r₁ hr₁ hr₁_lt heq)
    · have hm := hM r₁ hr₁ r₂ hr₂ j₁ hj₁ j₂ hj₂ hr hr₂_lt hj'
      have hle1 := hopt.2.2.1 r₁ hr₁ hr₁_lt
      have heq : A r₁ j₁ = A r₂ j₁ := by linarith
      exact not_le_of_gt hr (hopt.2.2.2 r₁ hr₁ hr₁_lt heq)
  | last =>
    simp only [beats, decide_eq_false_iff_not, not_and, not_le] at hb
    have hlt2 := hb hr₂_lt2
    rcases eq_or_lt_of_le hj with rfl | hj'
    · exact not_lt_of_ge (hopt.2.2.1 r₁ hr₁ hr₁_lt) hlt2
    · have hm := hM r₁ hr₁ r₂ hr₂ j₁ hj₁ j₂ hj₂ hr hr₂_lt hj'
      have hle1 := hopt.2.2.1 r₁ hr₁ hr₁_lt
      linarith

/-- Monotonicity of column minimizers in an upper-triangular Monge matrix. -/
theorem isOptRow_mono {tb : TieBreak} {A : ℕ → ℕ → ℝ} {rows : List ℕ} {cols : Array ℕ}
    (hM : IsUpperMonge A rows cols)
    {j₁ j₂ r₁ r₂ : ℕ} (hj₁ : j₁ ∈ cols.toList) (hj₂ : j₂ ∈ cols.toList)
    (hj : j₁ ≤ j₂) (h₁ : IsOptRow tb A rows j₁ r₁) (h₂ : IsOptRow tb A rows j₂ r₂) :
    r₁ ≤ r₂ := by
  by_contra hlt
  push Not at hlt
  cases hb : beats tb A r₂ r₁ j₁
  · exact not_beats_leftward hM h₂.1 h₁.1 hj₁ hj₁ hlt le_rfl hb h₁
  · exact beats_rightward hM h₂.1 h₁.1 hj₁ hj₂ hlt hj hb h₂

/-! ### Phase 1: `REDUCE` (`smawkReduce`) -/

/-- Stack-based `REDUCE` loop eliminating dead rows until at most `cols.size` rows remain. -/
noncomputable def smawkReduceLoop (tb : TieBreak) (A : ℕ → ℕ → ℝ) (cols : Array ℕ)
    (st : List ℕ) (rem : List ℕ) (hst : st.length ≤ cols.size) : CostM (List ℕ) :=
  match rem with
  | [] => do
    CostM.tickBoth 1 (st.length + cols.size)
    pure st.reverse
  | r :: rs =>
    match st with
    | [] =>
      if h0 : 0 < cols.size then do
        CostM.tickBoth 1 (1 + cols.size)
        smawkReduceLoop tb A cols [r] rs (by simp; omega)
      else do
        CostM.tickBoth 1 0
        pure []
    | top :: rest =>
      have hlt : rest.length < cols.size := by simp at hst; omega
      if beats tb A top r cols[rest.length] then do
        CostM.tickBoth 1 (rest.length + 1 + cols.size)
        smawkReduceLoop tb A cols rest (r :: rs) (Nat.le_of_lt hlt)
      else if hpush : rest.length + 1 < cols.size then do
        CostM.tickBoth 1 (rest.length + 2 + cols.size)
        smawkReduceLoop tb A cols (r :: top :: rest) rs (by simp; omega)
      else do
        CostM.tickBoth 1 (rest.length + 1 + cols.size)
        smawkReduceLoop tb A cols (top :: rest) rs hst
termination_by 2 * rem.length + st.length

/-- Reduce candidate rows to at most `cols.size` rows while preserving every column minimizer. -/
noncomputable def smawkReduce (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : List ℕ) (cols : Array ℕ) :
    CostM (List ℕ) :=
  smawkReduceLoop tb A cols [] rows (Nat.zero_le _)

private theorem smawkReduceLoop_steps_le (tb : TieBreak) (A : ℕ → ℕ → ℝ) (cols : Array ℕ)
    (st rem : List ℕ) (hst : st.length ≤ cols.size) :
    (smawkReduceLoop tb A cols st rem hst).time.steps ≤ 2 * rem.length + st.length + 1 := by
  induction hmeas : 2 * rem.length + st.length using Nat.strong_induction_on
      generalizing st rem with
  | ind m ih =>
    unfold smawkReduceLoop
    cases rem with
    | nil => simp
    | cons r rs =>
      cases st with
      | nil =>
        by_cases h0 : 0 < cols.size
        · simp only [h0, dite_true, CostM.steps_bind, CostM.steps_tickBoth]
          have h := ih (2 * rs.length + [r].length) (by simp at hmeas ⊢; omega) [r] rs
            (by simp; omega) rfl
          simp only [List.length_cons, List.length_nil] at h hmeas ⊢; omega
        · simp [h0]
      | cons top rest =>
        have hlt : rest.length < cols.size := by simp at hst; omega
        cases hb : beats tb A top r cols[rest.length] with
        | true =>
          simp only [hb, ite_true, CostM.steps_bind, CostM.steps_tickBoth]
          have h := ih (2 * (r :: rs).length + rest.length) (by simp at hmeas ⊢; omega)
            rest (r :: rs) (Nat.le_of_lt hlt) rfl
          simp only [List.length_cons] at h hmeas ⊢; omega
        | false =>
          by_cases hpush : rest.length + 1 < cols.size
          · simp only [hb, Bool.false_eq_true, ite_false, hpush, dite_true,
              CostM.steps_bind, CostM.steps_tickBoth]
            have h := ih (2 * rs.length + (r :: top :: rest).length) (by simp at hmeas ⊢; omega)
              (r :: top :: rest) rs (by simp; omega) rfl
            simp only [List.length_cons] at h hmeas ⊢; omega
          · simp only [hb, Bool.false_eq_true, ite_false, hpush, dite_false,
              CostM.steps_bind, CostM.steps_tickBoth]
            have h := ih (2 * rs.length + (top :: rest).length) (by simp at hmeas ⊢; omega)
              (top :: rest) rs hst rfl
            simp only [List.length_cons] at h hmeas ⊢; omega

private theorem smawkReduceLoop_space_le (tb : TieBreak) (A : ℕ → ℕ → ℝ) (cols : Array ℕ)
    (st rem : List ℕ) (hst : st.length ≤ cols.size) :
    (smawkReduceLoop tb A cols st rem hst).time.space ≤ 2 * cols.size + 1 := by
  induction hmeas : 2 * rem.length + st.length using Nat.strong_induction_on
      generalizing st rem with
  | ind m ih =>
    unfold smawkReduceLoop
    cases rem with
    | nil => simp; omega
    | cons r rs =>
      cases st with
      | nil =>
        by_cases h0 : 0 < cols.size
        · simp only [h0, dite_true, CostM.space_bind, CostM.space_tickBoth]
          have h := ih (2 * rs.length + [r].length) (by simp at hmeas ⊢; omega) [r] rs
            (by simp; omega) rfl
          omega
        · simp [h0]
      | cons top rest =>
        have hlt : rest.length < cols.size := by simp at hst; omega
        cases hb : beats tb A top r cols[rest.length] with
        | true =>
          simp only [hb, ite_true, CostM.space_bind, CostM.space_tickBoth]
          have h := ih (2 * (r :: rs).length + rest.length) (by simp at hmeas ⊢; omega)
            rest (r :: rs) (Nat.le_of_lt hlt) rfl
          omega
        | false =>
          by_cases hpush : rest.length + 1 < cols.size
          · simp only [hb, Bool.false_eq_true, ite_false, hpush, dite_true,
              CostM.space_bind, CostM.space_tickBoth]
            have h := ih (2 * rs.length + (r :: top :: rest).length) (by simp at hmeas ⊢; omega)
              (r :: top :: rest) rs (by simp; omega) rfl
            omega
          · simp only [hb, Bool.false_eq_true, ite_false, hpush, dite_false,
              CostM.space_bind, CostM.space_tickBoth]
            have h := ih (2 * rs.length + (top :: rest).length) (by simp at hmeas ⊢; omega)
              (top :: rest) rs hst rfl
            omega

theorem smawkReduce_steps_le (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : List ℕ) (cols : Array ℕ) :
    (smawkReduce tb A rows cols).time.steps ≤ 2 * rows.length + 1 := by
  simpa [smawkReduce] using smawkReduceLoop_steps_le tb A cols [] rows (Nat.zero_le _)

theorem smawkReduce_space_le (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : List ℕ) (cols : Array ℕ) :
    (smawkReduce tb A rows cols).time.space ≤ 2 * cols.size + 1 :=
  smawkReduceLoop_space_le tb A cols [] rows (Nat.zero_le _)

private theorem array_getElem_mem_toList {α : Type*} (a : Array α) (i : ℕ) (hi : i < a.size) :
    a[i] ∈ a.toList := by
  rw [← Array.getElem_toList (h := hi)]
  exact List.getElem_mem _

private theorem array_pairwise_lt {cols : Array ℕ} (hc : cols.toList.Pairwise (· < ·))
    {i j : ℕ} (hi : i < cols.size) (hj : j < cols.size) (hij : i < j) :
    cols[i] < cols[j] := by
  rw [← Array.getElem_toList (h := hi), ← Array.getElem_toList (h := hj)]
  exact List.pairwise_iff_getElem.mp hc i j (by simpa using hi) (by simpa using hj) hij

private theorem array_pairwise_le {cols : Array ℕ} (hc : cols.toList.Pairwise (· < ·))
    {i j : ℕ} (hi : i < cols.size) (hj : j < cols.size) (hij : i ≤ j) :
    cols[i] ≤ cols[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (array_pairwise_lt hc hi hj hlt)

private theorem getElem_reverse_cons_lt {α : Type*} (a : α) (l : List α) {i : ℕ}
    (hi : i < l.length) :
    (a :: l).reverse[i]'(by simp; omega) = l.reverse[i]'(by simpa using hi) := by
  simp only [List.getElem_reverse, List.length_cons]
  have h : l.length - i = (l.length - 1 - i) + 1 := by omega
  simp [h]

private theorem smawkReduceLoop_spec (tb : TieBreak) (A : ℕ → ℕ → ℝ)
    (rows : List ℕ) (cols : Array ℕ)
    (hM : IsUpperMonge A rows cols)
    (hcols : cols.toList.Pairwise (· < ·))
    (st rem : List ℕ) (hst : st.length ≤ cols.size)
    (hsub : ∀ x ∈ st.reverse ++ rem, x ∈ rows)
    (hpw : (st.reverse ++ rem).Pairwise (· < ·))
    (hkeep : ∀ (k : ℕ) (hk : k < cols.size) (r : ℕ),
      IsOptRow tb A rows cols[k] r → r ∈ st.reverse ++ rem)
    (hdead : ∀ (i : ℕ) (hi : i < st.length) (k : ℕ) (hk : k < cols.size),
      k < i → ¬ IsOptRow tb A rows cols[k] (st.reverse[i]'(by simpa using hi))) :
    let res := (smawkReduceLoop tb A cols st rem hst).ret
    res.length ≤ cols.size ∧ res.Pairwise (· < ·) ∧ (∀ x ∈ res, x ∈ rows) ∧
    (∀ (k : ℕ) (hk : k < cols.size) (r : ℕ), IsOptRow tb A rows cols[k] r → r ∈ res) := by
  induction hmeas : 2 * rem.length + st.length using Nat.strong_induction_on
      generalizing st rem with
  | ind m ih =>
    unfold smawkReduceLoop
    cases rem with
    | nil =>
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      simp only [List.append_nil] at hsub hpw hkeep
      exact ⟨by simpa using hst, hpw, hsub, hkeep⟩
    | cons r rs =>
      cases st with
      | nil =>
        by_cases h0 : 0 < cols.size
        · simp only [h0, dite_true, TimeM.ret_bind]
          refine ih (2 * rs.length + [r].length) (by simp at hmeas ⊢; omega) [r] rs
            (by simp; omega) (by simpa using hsub) (by simpa using hpw) (by simpa using hkeep)
            ?_ rfl
          intro i hi k _ hki
          simp at hi; omega
        · simp only [h0, dite_false, TimeM.ret_bind, TimeM.ret_pure]
          exact ⟨by simp, List.Pairwise.nil, by simp, fun k hk ↦ absurd hk (by omega)⟩
      | cons top rest =>
        have hlt : rest.length < cols.size := by simp at hst; omega
        have hsplit : (top :: rest).reverse ++ r :: rs = rest.reverse ++ [top] ++ (r :: rs) := by
          simp [List.reverse_cons]
        have htop_lt_r : top < r := by
          rw [hsplit] at hpw
          exact (List.pairwise_append.mp hpw).2.2 top (by simp) r (by simp)
        have htop_mem : top ∈ rows := hsub top (by simp)
        have hr_mem : r ∈ rows := hsub r (by simp)
        cases hbeat : beats tb A top r cols[rest.length] with
        | true =>
          simp only [hbeat, ite_true, TimeM.ret_bind]
          have htop_dead : ∀ (k : ℕ) (hk : k < cols.size), ¬ IsOptRow tb A rows cols[k] top := by
            intro k hk
            by_cases hki : k < rest.length
            · have h := hdead rest.length (by simp) k hk hki
              have hidx : (top :: rest).reverse[rest.length]'(by simp) = top := by
                simp [List.reverse_cons]
              rwa [hidx] at h
            · have hle : rest.length ≤ k := by omega
              exact beats_rightward hM htop_mem hr_mem
                (array_getElem_mem_toList cols rest.length hlt)
                (array_getElem_mem_toList cols k hk)
                htop_lt_r (array_pairwise_le hcols hlt hk hle) hbeat
          refine ih (2 * (r :: rs).length + rest.length) (by simp at hmeas ⊢; omega)
            rest (r :: rs) (Nat.le_of_lt hlt) ?_ ?_ ?_ ?_ rfl
          · intro x hx
            refine hsub x ?_
            rw [hsplit]
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact List.mem_append_left _ (List.mem_append_left _ hx1)
            · exact List.mem_append_right _ hx2
          · rw [hsplit, List.append_assoc] at hpw
            have h1 := List.pairwise_append.mp hpw
            rw [List.pairwise_append]
            refine ⟨h1.1, (List.pairwise_cons.mp h1.2.1).2,
              fun a ha b hb ↦ h1.2.2 a ha b (by simp [hb])⟩
          · intro k hk rOpt hopt
            have hmem := hkeep k hk rOpt hopt
            rw [hsplit] at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact List.mem_append_left _ h1a
              · rw [List.mem_singleton] at h1b
                subst h1b
                exact absurd hopt (htop_dead k hk)
            · exact List.mem_append_right _ h2
          · intro i hi k hk hki
            have h := hdead i (by simp; omega) k hk hki
            rwa [getElem_reverse_cons_lt top rest hi] at h
        | false =>
          by_cases hpush : rest.length + 1 < cols.size
          · simp only [hbeat, Bool.false_eq_true, ite_false, hpush, dite_true, TimeM.ret_bind]
            have heq_list :
                (r :: top :: rest).reverse ++ rs = (top :: rest).reverse ++ r :: rs := by
              simp [List.reverse_cons, List.append_assoc]
            refine ih (2 * rs.length + (r :: top :: rest).length) (by simp at hmeas ⊢; omega)
              (r :: top :: rest) rs (by simp; omega)
              (by rw [heq_list]; exact hsub) (by rw [heq_list]; exact hpw)
              (by intro k hk rOpt hopt; rw [heq_list]; exact hkeep k hk rOpt hopt) ?_ rfl
            intro i hi k hk hki
            by_cases hilt : i < rest.length + 1
            · have h := hdead i (by simp; omega) k hk hki
              rwa [getElem_reverse_cons_lt r (top :: rest) (by simp; omega)]
            · have hieq : i = rest.length + 1 := by simp at hi; omega
              have hidx : (r :: top :: rest).reverse[i]'(by simp; omega) = r := by
                subst hieq; simp [List.reverse_cons]
              rw [hidx]
              exact not_beats_leftward hM htop_mem hr_mem
                (array_getElem_mem_toList cols k hk)
                (array_getElem_mem_toList cols rest.length hlt)
                htop_lt_r (array_pairwise_le hcols hk hlt (by omega)) hbeat
          · simp only [hbeat, Bool.false_eq_true, ite_false, hpush, dite_false, TimeM.ret_bind]
            have hrest_eq : rest.length + 1 = cols.size := by simp at hst; omega
            have hr_dead : ∀ (k : ℕ) (hk : k < cols.size), ¬ IsOptRow tb A rows cols[k] r := by
              intro k hk
              exact not_beats_leftward hM htop_mem hr_mem
                (array_getElem_mem_toList cols k hk)
                (array_getElem_mem_toList cols rest.length hlt)
                htop_lt_r (array_pairwise_le hcols hk hlt (by omega)) hbeat
            refine ih (2 * rs.length + (top :: rest).length) (by simp at hmeas ⊢; omega)
              (top :: rest) rs hst ?_ ?_ ?_ hdead rfl
            · intro x hx
              refine hsub x ?_
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact List.mem_append_left _ hx1
              · exact List.mem_append_right _ (List.mem_cons_of_mem r hx2)
            · have h1 := List.pairwise_append.mp hpw
              rw [List.pairwise_append]
              exact ⟨h1.1, (List.pairwise_cons.mp h1.2.1).2,
                fun a ha b hb ↦ h1.2.2 a ha b (List.mem_cons_of_mem r hb)⟩
            · intro k hk rOpt hopt
              have hmem := hkeep k hk rOpt hopt
              rcases List.mem_append.mp hmem with h1 | h2
              · exact List.mem_append_left _ h1
              · rcases List.mem_cons.mp h2 with rfl | h2'
                · exact absurd hopt (hr_dead k hk)
                · exact List.mem_append_right _ h2'

theorem smawkReduce_spec (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : List ℕ) (cols : Array ℕ)
    (hM : IsUpperMonge A rows cols)
    (hrows : rows.Pairwise (· < ·)) (hcols : cols.toList.Pairwise (· < ·)) :
    let res := (smawkReduce tb A rows cols).ret
    res.length ≤ cols.size ∧ res.Pairwise (· < ·) ∧ (∀ x ∈ res, x ∈ rows) ∧
    (∀ (k : ℕ) (hk : k < cols.size) (r : ℕ), IsOptRow tb A rows cols[k] r → r ∈ res) := by
  exact smawkReduceLoop_spec tb A rows cols hM hcols [] rows (Nat.zero_le _)
    (by simp) (by simpa using hrows) (by intro k hk r hopt; simpa using hopt.1)
    (by intro i hi; simp at hi)

/-! ### Phase 2: Linear-Time Even-Column Interpolation (`smawkInterp`) -/

/-- Update the running `tb`-optimal row with a strictly larger candidate `r`. -/
noncomputable def pickBetter (tb : TieBreak) (A : ℕ → ℕ → ℝ) (j : ℕ)
    (best : Option ℕ) (r : ℕ) : Option ℕ :=
  if r < j then
    match best with
    | none => some r
    | some b => if beats tb A b r j then some r else some b
  else best

/-- Scan `rows` from pointer `p` until reaching `hiVal` (if `some hi`) or the end of `rows`,
returning `(bestRow, finalPointer)`. -/
noncomputable def smawkScanBracket (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : Array ℕ)
    (j : ℕ) (hiVal : Option ℕ) (p : ℕ) (best : Option ℕ) : CostM (ℕ × ℕ) :=
  if hp : p < rows.size then
    let r := rows[p]
    let best' := pickBetter tb A j best r
    let stopHere : Bool := match hiVal with | some hi => decide (hi ≤ r) | none => false
    if stopHere then do
      CostM.tickBoth 1 1
      pure (best'.getD 0, p)
    else do
      CostM.tickBoth 1 1
      smawkScanBracket tb A rows j hiVal (p + 1) best'
  else do
    CostM.tickBoth 1 1
    pure (best.getD 0, p)
termination_by rows.size - p

private theorem smawkScanBracket_cost (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : Array ℕ)
    (j : ℕ) (hiVal : Option ℕ) (p : ℕ) (best : Option ℕ) (hp_le : p ≤ rows.size) :
    let out := smawkScanBracket tb A rows j hiVal p best
    p ≤ out.ret.2 ∧ out.ret.2 ≤ rows.size ∧
    out.time.steps ≤ (out.ret.2 - p) + 1 ∧ out.time.space ≤ 1 := by
  induction hmeas : rows.size - p using Nat.strong_induction_on generalizing p best with
  | ind m ih =>
    unfold smawkScanBracket
    by_cases hp : p < rows.size
    · simp only [hp, dite_true]
      split_ifs with hstop
      · simp only [TimeM.ret_bind, TimeM.ret_pure,
          CostM.steps_bind, CostM.steps_tickBoth, CostM.steps_pure,
          CostM.space_bind, CostM.space_tickBoth, CostM.space_pure]
        omega
      · simp only [TimeM.ret_bind, CostM.steps_bind, CostM.steps_tickBoth,
          CostM.space_bind, CostM.space_tickBoth]
        have hih := ih (rows.size - (p + 1)) (by omega) (p + 1) (pickBetter tb A j best rows[p])
          (by omega) rfl
        omega
    · simp only [hp, dite_false, TimeM.ret_bind, TimeM.ret_pure,
        CostM.steps_bind, CostM.steps_tickBoth, CostM.steps_pure,
        CostM.space_bind, CostM.space_tickBoth, CostM.space_pure]
      omega

private theorem pickBetter_eq_some_opt_of_some_opt {tb : TieBreak} {A : ℕ → ℕ → ℝ}
    {rows : List ℕ} {j rOpt r : ℕ} (hopt : IsOptRow tb A rows j rOpt)
    (hr : r ∈ rows) (hlt : rOpt < r) :
    pickBetter tb A j (some rOpt) r = some rOpt := by
  simp only [pickBetter]
  split_ifs with hrj hbeat
  · cases tb with
    | first =>
      simp only [beats, decide_eq_true_eq] at hbeat
      exact absurd hbeat.2 (not_lt_of_ge (hopt.2.2.1 r hr hrj))
    | last =>
      simp only [beats, decide_eq_true_eq] at hbeat
      have hle := hopt.2.2.1 r hr hrj
      have heq : A r j = A rOpt j := le_antisymm hbeat.2 hle
      exact absurd (hopt.2.2.2 r hr hrj heq) (not_le_of_gt hlt)
  · rfl
  · rfl

private theorem pickBetter_eq_some_opt_at_opt {tb : TieBreak} {A : ℕ → ℕ → ℝ}
    {rows : List ℕ} {j rOpt : ℕ} (hopt : IsOptRow tb A rows j rOpt)
    (best : Option ℕ) (hbest : ∀ b, best = some b → b ∈ rows ∧ b < rOpt) :
    pickBetter tb A j best rOpt = some rOpt := by
  simp only [pickBetter, hopt.2.1, ite_true]
  cases best with
  | none => rfl
  | some b =>
    rcases hbest b rfl with ⟨hb_mem, hb_lt⟩
    have hbeat : beats tb A b rOpt j = true := by
      cases tb with
      | first =>
        simp only [beats, decide_eq_true_eq]
        refine ⟨hopt.2.1, lt_of_le_of_ne (hopt.2.2.1 b hb_mem (lt_trans hb_lt hopt.2.1)) ?_⟩
        intro heq
        exact not_le_of_gt hb_lt (hopt.2.2.2 b hb_mem (lt_trans hb_lt hopt.2.1) heq.symm)
      | last =>
        simp only [beats, decide_eq_true_eq]
        exact ⟨hopt.2.1, hopt.2.2.1 b hb_mem (lt_trans hb_lt hopt.2.1)⟩
    simp [hbeat]

private theorem pickBetter_lt_preserved {tb : TieBreak} {A : ℕ → ℕ → ℝ}
    {rows : List ℕ} {j rOpt r : ℕ} (hr : r ∈ rows) (hr_lt : r < rOpt)
    (best : Option ℕ) (hbest : ∀ b, best = some b → b ∈ rows ∧ b < rOpt) :
    ∀ b, pickBetter tb A j best r = some b → b ∈ rows ∧ b < rOpt := by
  intro b hb
  simp only [pickBetter] at hb
  split_ifs at hb with hrj
  · cases best with
    | none =>
      simp only [Option.some.injEq] at hb
      subst hb; exact ⟨hr, hr_lt⟩
    | some b0 =>
      dsimp only at hb
      split_ifs at hb
      · simp only [Option.some.injEq] at hb; subst hb; exact ⟨hr, hr_lt⟩
      · simp only [Option.some.injEq] at hb; subst hb; exact hbest b0 rfl
  · exact hbest b hb

private theorem smawkScanBracket_spec (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : Array ℕ)
    (hrows : rows.toList.Pairwise (· < ·))
    (j rOpt : ℕ) (hopt : IsOptRow tb A rows.toList j rOpt)
    (hiVal : Option ℕ)
    (hhi : ∀ hi, hiVal = some hi → rOpt ≤ hi ∧ ∃ q : ℕ, ∃ hq : q < rows.size, rows[q] = hi)
    (p : ℕ) (best : Option ℕ)
    (hinv :
      (best = some rOpt ∧ (∀ hp : p < rows.size, rOpt < rows[p])) ∨
      ((∀ b, best = some b → b ∈ rows.toList ∧ b < rOpt) ∧
        ∃ q : ℕ, ∃ hq : q < rows.size, p ≤ q ∧ rows[q] = rOpt))
    (hstart_le : ∀ hi, hiVal = some hi → ∃ hp : p < rows.size, rows[p] ≤ hi) :
    let out := smawkScanBracket tb A rows j hiVal p best
    out.ret.1 = rOpt ∧
    (∀ hi, hiVal = some hi → ∃ hp' : out.ret.2 < rows.size, rows[out.ret.2]'hp' = hi) := by
  induction hmeas : rows.size - p using Nat.strong_induction_on generalizing p best with
  | ind m ih =>
    unfold smawkScanBracket
    by_cases hp : p < rows.size
    · simp only [hp, dite_true]
      set r := rows[p]
      set best' := pickBetter tb A j best r
      split_ifs with hstop
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        have hhi_some : ∃ hi, hiVal = some hi ∧ hi ≤ r := by
          cases hiVal with
          | none => simp at hstop
          | some hi =>
            simp only [decide_eq_true_eq] at hstop
            exact ⟨hi, rfl, hstop⟩
        rcases hhi_some with ⟨hi, hhiEq, hhi_le⟩
        have hr_le_hi : r ≤ hi := (hstart_le hi hhiEq).2
        have hr_eq_hi : r = hi := le_antisymm hr_le_hi hhi_le
        have hopt_le_r : rOpt ≤ r := hr_eq_hi ▸ (hhi hi hhiEq).1
        have hbest'_eq : best' = some rOpt := by
          rcases hinv with ⟨rfl, hgt⟩ | ⟨hblt, q, hq, hpq, hqeq⟩
          · exact pickBetter_eq_some_opt_of_some_opt hopt (array_getElem_mem_toList rows p hp)
              (hgt hp)
          · have hqle : q ≤ p := by
              by_contra hgt
              push Not at hgt
              have hlt := array_pairwise_lt hrows hp hq (by omega)
              change r < rows[q] at hlt
              omega
            have hqp : q = p := le_antisymm hqle hpq
            have hr_eq_opt : r = rOpt := by subst hqp; exact hqeq
            rw [show best' = pickBetter tb A j best r from rfl, hr_eq_opt]
            exact pickBetter_eq_some_opt_at_opt hopt best hblt
        refine ⟨?_, fun hi' hhi' ↦ ⟨hp, ?_⟩⟩
        · change best'.getD 0 = rOpt
          simp [hbest'_eq]
        · rw [hhiEq] at hhi'
          cases hhi'
          exact hr_eq_hi
      · simp only [TimeM.ret_bind]
        have hr_lt_hi : ∀ hi, hiVal = some hi → r < hi := by
          intro hi hhiEq
          subst hhiEq
          simp only [decide_eq_true_eq, not_le] at hstop
          exact hstop
        have hr_mem : r ∈ rows.toList := array_getElem_mem_toList rows p hp
        have hnext_inv :
            (best' = some rOpt ∧ (∀ hp1 : p + 1 < rows.size, rOpt < rows[p + 1])) ∨
            ((∀ b, best' = some b → b ∈ rows.toList ∧ b < rOpt) ∧
              ∃ q : ℕ, ∃ hq : q < rows.size, p + 1 ≤ q ∧ rows[q] = rOpt) := by
          rcases hinv with ⟨rfl, hgt⟩ | ⟨hblt, q, hq, hpq, hqeq⟩
          · left
            refine ⟨pickBetter_eq_some_opt_of_some_opt hopt hr_mem (hgt hp), fun hp1 ↦ ?_⟩
            exact lt_trans (hgt hp) (array_pairwise_lt hrows hp hp1 (Nat.lt_succ_self p))
          · rcases eq_or_lt_of_le hpq with rfl | hlt
            · left
              have hr_eq : r = rOpt := hqeq
              refine ⟨by rw [show best' = pickBetter tb A j best r from rfl, hr_eq]
                         exact pickBetter_eq_some_opt_at_opt hopt best hblt,
                fun hp1 ↦ by
                  rw [← hr_eq]
                  exact array_pairwise_lt hrows hp hp1 (Nat.lt_succ_self p)⟩
            · right
              have hr_lt_opt : r < rOpt := by
                rw [← hqeq]
                exact array_pairwise_lt hrows hp hq hlt
              exact ⟨pickBetter_lt_preserved hr_mem hr_lt_opt best hblt, q, hq, by omega, hqeq⟩
        have hnext_le : ∀ hi, hiVal = some hi → ∃ hp1 : p + 1 < rows.size, rows[p + 1] ≤ hi := by
          intro hi hhiEq
          rcases (hhi hi hhiEq).2 with ⟨q, hq, hqeq⟩
          have hp_lt_q : p < q := by
            by_contra hle
            push Not at hle
            have hle' := array_pairwise_le hrows hq hp (by omega)
            rw [hqeq] at hle'
            exact not_lt_of_ge hle' (hr_lt_hi hi hhiEq)
          refine ⟨by omega, ?_⟩
          rw [← hqeq]
          exact array_pairwise_le hrows (by omega) hq (by omega)
        exact ih (rows.size - (p + 1)) (by omega) (p + 1) best' hnext_inv hnext_le rfl
    · simp only [hp, dite_false, TimeM.ret_bind, TimeM.ret_pure]
      rcases hinv with ⟨rfl, _⟩ | ⟨_, q, hq, hpq, _⟩
      · exact ⟨rfl, fun hi hhiEq ↦ absurd (hstart_le hi hhiEq).1 hp⟩
      · omega

/-- Loop interpolating even columns `2 * k` from odd-column answers `oddAns`. -/
noncomputable def smawkInterpLoop (tb : TieBreak) (A : ℕ → ℕ → ℝ)
    (rows : Array ℕ) (cols : Array ℕ) (oddAns : Array ℕ)
    (k p : ℕ) (acc : Array ℕ) : CostM (Array ℕ) :=
  if hk : 2 * k < cols.size then do
    let hiVal : Option ℕ := if hodd : k < oddAns.size then some oddAns[k] else none
    let (rEven, p') ← smawkScanBracket tb A rows cols[2 * k] hiVal p none
    let acc1 := acc.push rEven
    let acc2 := if hodd : k < oddAns.size then acc1.push oddAns[k] else acc1
    CostM.tickBoth 2 (acc2.size + rows.size + cols.size)
    smawkInterpLoop tb A rows cols oddAns (k + 1) p' acc2
  else do
    CostM.tickBoth 1 acc.size
    pure acc
termination_by cols.size - 2 * k

/-- Interpolate all column minima of `cols` given the minima `oddAns` on odd-indexed columns. -/
noncomputable def smawkInterp (tb : TieBreak) (A : ℕ → ℕ → ℝ)
    (rows : Array ℕ) (cols : Array ℕ) (oddAns : Array ℕ) : CostM (Array ℕ) :=
  smawkInterpLoop tb A rows cols oddAns 0 0 #[]

private theorem smawkInterpLoop_cost (tb : TieBreak) (A : ℕ → ℕ → ℝ)
    (rows cols oddAns : Array ℕ) (hodd_sz : oddAns.size = cols.size / 2)
    (k p : ℕ) (acc : Array ℕ) (hp : p ≤ rows.size) (hacc : acc.size = min (2 * k) cols.size) :
    let out := smawkInterpLoop tb A rows cols oddAns k p acc
    out.ret.size = cols.size ∧
    out.time.steps ≤ (rows.size - p) + 3 * (cols.size - 2 * k) + 1 ∧
    out.time.space ≤ rows.size + 2 * cols.size + 2 := by
  induction hmeas : cols.size - 2 * k using Nat.strong_induction_on generalizing k p acc with
  | ind m ih =>
    unfold smawkInterpLoop
    by_cases hk : 2 * k < cols.size
    · simp only [hk, dite_true]
      set hiVal : Option ℕ := if hodd : k < oddAns.size then some oddAns[k] else none
      have hscan := smawkScanBracket_cost tb A rows cols[2 * k] hiVal p none hp
      set scanOut := smawkScanBracket tb A rows cols[2 * k] hiVal p none
      set acc1 := acc.push scanOut.ret.1
      set acc2 := if hodd : k < oddAns.size then acc1.push oddAns[k] else acc1
      have hacc2_sz : acc2.size = min (2 * (k + 1)) cols.size := by
        simp only [acc2, acc1]
        split_ifs with hodd <;> simp only [Array.size_push] <;> omega
      have hih := ih (cols.size - 2 * (k + 1)) (by omega) (k + 1) scanOut.ret.2 acc2
        hscan.2.1 hacc2_sz rfl
      simp only [TimeM.ret_bind, CostM.steps_bind, CostM.steps_tickBoth,
        CostM.space_bind, CostM.space_tickBoth] at hih ⊢
      change (smawkInterpLoop tb A rows cols oddAns (k + 1) scanOut.ret.2 acc2).ret.size =
          cols.size ∧
        scanOut.time.steps + (2 +
          (smawkInterpLoop tb A rows cols oddAns (k + 1) scanOut.ret.2 acc2).time.steps) ≤
          rows.size - p + 3 * m + 1 ∧
        max scanOut.time.space (max (acc2.size + rows.size + cols.size)
          (smawkInterpLoop tb A rows cols oddAns (k + 1) scanOut.ret.2 acc2).time.space) ≤
          rows.size + 2 * cols.size + 2
      refine ⟨hih.1, ?_, ?_⟩ <;> omega
    · simp only [hk, dite_false, TimeM.ret_bind, TimeM.ret_pure,
        CostM.steps_bind, CostM.steps_tickBoth, CostM.steps_pure,
        CostM.space_bind, CostM.space_tickBoth, CostM.space_pure]
      omega

private theorem smawkInterpLoop_spec (tb : TieBreak) (A : ℕ → ℕ → ℝ)
    (rows cols oddAns : Array ℕ)
    (hM : IsUpperMonge A rows.toList cols)
    (hrows : rows.toList.Pairwise (· < ·))
    (hcols : cols.toList.Pairwise (· < ·))
    (hvalid : ∀ j ∈ cols.toList, ∃ i ∈ rows.toList, i < j)
    (hodd_sz : oddAns.size = cols.size / 2)
    (hodd_opt : ∀ (i : ℕ) (hi : i < oddAns.size),
      IsOptRow tb A rows.toList (cols[2 * i + 1]'(by omega)) oddAns[i])
    (k p : ℕ) (acc : Array ℕ) (hp : p ≤ rows.size)
    (hacc_sz : acc.size = min (2 * k) cols.size)
    (hacc_opt : ∀ (c : ℕ) (hc : c < acc.size),
      IsOptRow tb A rows.toList (cols[c]'(by omega)) acc[c])
    (hp_bound : ∀ (hk' : 2 * k < cols.size),
      (k = 0 ∧ p = 0) ∨
      (∃ (_ : 0 < k) (hp' : p < rows.size),
        rows[p]'hp' = oddAns[k - 1]'(by rw [hodd_sz]; omega))) :
    let out := (smawkInterpLoop tb A rows cols oddAns k p acc).ret
    ∃ hsz : out.size = cols.size,
      ∀ (c : ℕ) (hc : c < cols.size),
        IsOptRow tb A rows.toList cols[c] (out[c]'(hsz ▸ hc)) := by
  induction hmeas : cols.size - 2 * k using Nat.strong_induction_on generalizing k p acc with
  | ind m ih =>
    unfold smawkInterpLoop
    by_cases hk : 2 * k < cols.size
    · simp only [hk, dite_true]
      set hiVal : Option ℕ := if hodd : k < oddAns.size then some oddAns[k] else none
      obtain ⟨rEvenOpt, hEvenOpt⟩ :=
        exists_isOptRow tb A rows.toList cols[2 * k]
          (hvalid cols[2 * k] (array_getElem_mem_toList cols (2 * k) hk))
      have hhi_spec : ∀ hi, hiVal = some hi →
          rEvenOpt ≤ hi ∧ ∃ q : ℕ, ∃ hq : q < rows.size, rows[q] = hi := by
        intro hi hhiEq
        by_cases hodd : k < oddAns.size
        · simp only [hiVal, hodd, dite_true, Option.some.injEq] at hhiEq
          subst hhiEq
          have hodd_k := hodd_opt k hodd
          have hle := isOptRow_mono hM
            (array_getElem_mem_toList cols (2 * k) hk)
            (array_getElem_mem_toList cols (2 * k + 1) (by omega))
            (array_pairwise_le hcols hk (by omega) (by omega))
            hEvenOpt hodd_k
          obtain ⟨q, hq, hqeq⟩ := List.getElem_of_mem hodd_k.1
          refine ⟨hle, q, by simpa using hq, ?_⟩
          simpa [Array.getElem_toList] using hqeq
        · simp [hiVal, hodd] at hhiEq
      obtain ⟨qOpt, hqOpt, hqOptEq⟩ := List.getElem_of_mem hEvenOpt.1
      have hqOpt' : qOpt < rows.size := by simpa using hqOpt
      have hqOptEq' : rows[qOpt]'hqOpt' = rEvenOpt := by simpa [Array.getElem_toList] using hqOptEq
      have hp_le_qOpt : p ≤ qOpt := by
        rcases hp_bound hk with ⟨_, rfl⟩ | ⟨hkpos, hp', hpeq⟩
        · exact Nat.zero_le _
        · have hprev := hodd_opt (k - 1) (by omega)
          have hprev_le : oddAns[k - 1]'(by omega) ≤ rEvenOpt :=
            isOptRow_mono hM
              (array_getElem_mem_toList cols (2 * (k - 1) + 1) (by omega))
              (array_getElem_mem_toList cols (2 * k) hk)
              (array_pairwise_le hcols (by omega) hk (by omega))
              hprev hEvenOpt
          by_contra hgt
          push Not at hgt
          have hlt := array_pairwise_lt hrows hqOpt' hp' (by omega)
          omega
      have hstart_le : ∀ hi, hiVal = some hi → ∃ hp' : p < rows.size, rows[p]'hp' ≤ hi := by
        intro hi hhiEq
        have hle_opt := (hhi_spec hi hhiEq).1
        refine ⟨by omega, ?_⟩
        exact le_trans
          (by rw [← hqOptEq']; exact array_pairwise_le hrows (by omega) hqOpt' hp_le_qOpt)
          hle_opt
      have hscan_spec := smawkScanBracket_spec tb A rows hrows cols[2 * k] rEvenOpt hEvenOpt
        hiVal hhi_spec p none
        (Or.inr ⟨(fun _ h ↦ by cases h), qOpt, hqOpt', hp_le_qOpt, hqOptEq'⟩) hstart_le
      have hscan_cost := smawkScanBracket_cost tb A rows cols[2 * k] hiVal p none hp
      set scanOut := smawkScanBracket tb A rows cols[2 * k] hiVal p none
      set acc1 := acc.push scanOut.ret.1
      set acc2 := if hodd : k < oddAns.size then acc1.push oddAns[k] else acc1
      have hacc2_sz : acc2.size = min (2 * (k + 1)) cols.size := by
        simp only [acc2, acc1]
        split_ifs with hodd <;> simp only [Array.size_push] <;> omega
      have hacc2_opt : ∀ (c : ℕ) (hc : c < acc2.size),
          IsOptRow tb A rows.toList (cols[c]'(by omega)) acc2[c] := by
        intro c hc
        have hrEq : scanOut.ret.1 = rEvenOpt := hscan_spec.1
        by_cases hodd : k < oddAns.size
        · simp only [acc2, hodd, dite_true] at hc ⊢
          by_cases hc1 : c < acc.size
          · have hc_acc1 : c < acc1.size := by simp [acc1]; omega
            rw [Array.getElem_push_lt hc_acc1, Array.getElem_push_lt hc1]
            exact hacc_opt c hc1
          · by_cases hc2 : c = acc.size
            · have hc_eq : c = 2 * k := by omega
              have hc_acc1 : c < acc1.size := by simp [acc1]; omega
              rw [Array.getElem_push_lt hc_acc1]
              have hget : acc1[c]'hc_acc1 = scanOut.ret.1 := by
                subst hc2; exact Array.getElem_push_eq
              rw [hget, hrEq]
              simpa [hc_eq] using hEvenOpt
            · have hc_eq : c = 2 * k + 1 := by simp [acc1] at hc; omega
              have hc_sz : c = acc1.size := by simp [acc1]; omega
              have hget : (acc1.push oddAns[k])[c]'hc = oddAns[k] := by
                subst hc_sz; exact Array.getElem_push_eq
              rw [hget]
              simpa [hc_eq] using hodd_opt k hodd
        · simp only [acc2, hodd, dite_false] at hc ⊢
          by_cases hc1 : c < acc.size
          · rw [Array.getElem_push_lt hc1]
            exact hacc_opt c hc1
          · have hc_eq : c = 2 * k := by simp [acc1] at hc; omega
            have hc_sz : c = acc.size := by simp [acc1] at hc; omega
            have hget : acc1[c]'hc = scanOut.ret.1 := by
              subst hc_sz; exact Array.getElem_push_eq
            rw [hget, hrEq]
            simpa [hc_eq] using hEvenOpt
      have hp'_bound : ∀ (hk' : 2 * (k + 1) < cols.size),
          (k + 1 = 0 ∧ scanOut.ret.2 = 0) ∨
          (∃ (_ : 0 < k + 1) (hp' : scanOut.ret.2 < rows.size),
            rows[scanOut.ret.2]'hp' = oddAns[k + 1 - 1]'(by rw [hodd_sz]; omega)) := by
        intro hk'
        right
        have hodd : k < oddAns.size := by omega
        have hhiEq : hiVal = some oddAns[k] := by simp [hiVal, hodd]
        obtain ⟨hp', hpeq⟩ := hscan_spec.2 oddAns[k] hhiEq
        exact ⟨Nat.succ_pos k, hp', by simpa using hpeq⟩
      simpa only [TimeM.ret_bind] using
        ih (cols.size - 2 * (k + 1)) (by omega) (k + 1) scanOut.ret.2 acc2
          hscan_cost.2.1 hacc2_sz hacc2_opt hp'_bound rfl
    · simp only [hk, dite_false, TimeM.ret_bind, TimeM.ret_pure]
      have hsz : acc.size = cols.size := by omega
      exact ⟨hsz, fun c hc ↦ hacc_opt c (hsz ▸ hc)⟩

/-! ### Full Recursive SMAWK Algorithm (`smawkColMin`) -/

/-- Recursive SMAWK algorithm computing the unique `tb`-optimal valid row (`r < j`) in `rows`
for every column `j ∈ cols` of an upper-triangular Monge matrix `A`. -/
noncomputable def smawkColMin (tb : TieBreak) (A : ℕ → ℕ → ℝ)
    (rows : List ℕ) (cols : Array ℕ) : CostM (Array ℕ) :=
  if h0 : cols.size = 0 then do
    CostM.tickBoth 1 0
    pure #[]
  else if h1 : cols.size = 1 then do
    let rows' ← smawkReduce tb A rows cols
    let (r, _) ← CostM.withLiveSpace (rows.length + 1)
      (smawkScanBracket tb A rows'.toArray cols[0] none 0 none)
    CostM.tickBoth 1 (rows.length + 2)
    pure #[r]
  else do
    let rows' ← smawkReduce tb A rows cols
    let oddCols : Array ℕ := Array.ofFn (fun i : Fin (cols.size / 2) ↦ cols[2 * i.val + 1])
    CostM.tickBoth cols.size (rows.length + cols.size + rows'.length + oddCols.size)
    let oddAns ← CostM.withLiveSpace (rows.length + cols.size + rows'.length)
      (smawkColMin tb A rows' oddCols)
    CostM.withLiveSpace (rows.length + cols.size + rows'.length + oddAns.size)
      (smawkInterp tb A rows'.toArray cols oddAns)
termination_by cols.size
decreasing_by
  simp only [Array.size_ofFn]
  omega

private theorem smawkColMin_full (tb : TieBreak) (A : ℕ → ℕ → ℝ)
    (rows : List ℕ) (cols : Array ℕ)
    (hM : IsUpperMonge A rows cols)
    (hrows : rows.Pairwise (· < ·))
    (hcols : cols.toList.Pairwise (· < ·))
    (hvalid : ∀ j ∈ cols.toList, ∃ i ∈ rows, i < j) :
    let out := smawkColMin tb A rows cols
    (∃ hsz : out.ret.size = cols.size,
      ∀ (c : ℕ) (hc : c < cols.size), IsOptRow tb A rows cols[c] (out.ret[c]'(hsz ▸ hc))) ∧
    out.time.steps ≤ 2 * rows.length + 20 * cols.size + 1 ∧
    out.time.space ≤ 2 * rows.length + 16 * cols.size + 4 := by
  suffices ∀ (n : ℕ) (rows : List ℕ) (cols : Array ℕ), cols.size = n →
      IsUpperMonge A rows cols → rows.Pairwise (· < ·) → cols.toList.Pairwise (· < ·) →
      (∀ j ∈ cols.toList, ∃ i ∈ rows, i < j) →
      let out := smawkColMin tb A rows cols
      (∃ hsz : out.ret.size = cols.size,
        ∀ (c : ℕ) (hc : c < cols.size), IsOptRow tb A rows cols[c] (out.ret[c]'(hsz ▸ hc))) ∧
      out.time.steps ≤ 2 * rows.length + 20 * cols.size + 1 ∧
      out.time.space ≤ 2 * rows.length + 16 * cols.size + 4 by
    exact this cols.size rows cols rfl hM hrows hcols hvalid
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro rows cols hmeas hM hrows hcols hvalid
    by_cases h0 : cols.size = 0
    · have hret : (smawkColMin tb A rows cols).ret = #[] := by
        unfold smawkColMin; simp [h0]
      have hst : (smawkColMin tb A rows cols).time.steps = 1 := by
        unfold smawkColMin; simp [h0]
      have hsp : (smawkColMin tb A rows cols).time.space = 0 := by
        unfold smawkColMin; simp [h0]
      refine ⟨⟨by rw [hret]; simp [h0], fun c hc ↦ absurd hc (by omega)⟩,
        by rw [hst]; omega, by rw [hsp]; omega⟩
    · by_cases h1 : cols.size = 1
      · have hred_spec := smawkReduce_spec tb A rows cols hM hrows hcols
        have hred_steps := smawkReduce_steps_le tb A rows cols
        have hred_space := smawkReduce_space_le tb A rows cols
        obtain ⟨rows', hrows'_eq⟩ : ∃ r, (smawkReduce tb A rows cols).ret = r := ⟨_, rfl⟩
        rw [hrows'_eq] at hred_spec
        have hrows'_len : rows'.length ≤ 1 := by omega
        have hscan_cost :=
          smawkScanBracket_cost tb A rows'.toArray cols[0] none 0 none (Nat.zero_le _)
        obtain ⟨rOpt, hrOpt⟩ :=
          exists_isOptRow tb A rows cols[0]
            (hvalid cols[0] (array_getElem_mem_toList cols 0 (by omega)))
        have hrOpt_mem : rOpt ∈ rows' := hred_spec.2.2.2 0 (by omega) rOpt hrOpt
        have hrOpt' : IsOptRow tb A rows'.toArray.toList cols[0] rOpt := by
          simpa using hrOpt.of_subset hred_spec.2.2.1 hrOpt_mem
        obtain ⟨qOpt, hqOpt, hqOptEq⟩ := List.getElem_of_mem hrOpt_mem
        have hscan_spec := smawkScanBracket_spec tb A rows'.toArray (by simpa using hred_spec.2.1)
          cols[0] rOpt hrOpt' none (fun _ h ↦ by cases h) 0 none
          (Or.inr ⟨(fun _ h ↦ by cases h), qOpt, by simpa using hqOpt, Nat.zero_le _,
            by simpa using hqOptEq⟩)
          (fun _ h ↦ by cases h)
        have hret : (smawkColMin tb A rows cols).ret =
            #[(smawkScanBracket tb A rows'.toArray cols[0] none 0 none).ret.1] := by
          unfold smawkColMin
          simp only [h0, dite_false]
          simp only [h1, dite_true, TimeM.ret_bind, CostM.ret_withLiveSpace, TimeM.ret_pure,
            hrows'_eq]
        have hst : (smawkColMin tb A rows cols).time.steps =
            (smawkReduce tb A rows cols).time.steps +
            ((smawkScanBracket tb A rows'.toArray cols[0] none 0 none).time.steps + 1) := by
          unfold smawkColMin
          simp only [h0, dite_false]
          simp only [h1, dite_true, CostM.steps_bind, CostM.steps_withLiveSpace,
            CostM.steps_tickBoth, CostM.steps_pure, hrows'_eq, Nat.add_zero]
        have hsp : (smawkColMin tb A rows cols).time.space =
            max (smawkReduce tb A rows cols).time.space
              (max (rows.length + 1 +
                (smawkScanBracket tb A rows'.toArray cols[0] none 0 none).time.space)
                (rows.length + 2)) := by
          unfold smawkColMin
          simp only [h0, dite_false]
          simp only [h1, dite_true, CostM.space_bind, CostM.space_withLiveSpace,
            CostM.space_tickBoth, CostM.space_pure, hrows'_eq, Nat.max_zero]
        refine ⟨⟨by rw [hret]; simp [h1], ?_⟩, ?_, ?_⟩
        · intro c hc
          have hc0 : c = 0 := by omega
          subst hc0
          simp only [hret, Array.getElem_singleton, hscan_spec.1]
          exact hrOpt
        · rw [hst]
          simp only [List.size_toArray] at hscan_cost
          omega
        · rw [hsp]
          omega
      · have hred_spec := smawkReduce_spec tb A rows cols hM hrows hcols
        have hred_steps := smawkReduce_steps_le tb A rows cols
        have hred_space := smawkReduce_space_le tb A rows cols
        obtain ⟨rows', hrows'_eq⟩ : ∃ r, (smawkReduce tb A rows cols).ret = r := ⟨_, rfl⟩
        rw [hrows'_eq] at hred_spec
        obtain ⟨oddCols, hoddCols_eq⟩ :
            ∃ a, Array.ofFn (fun i : Fin (cols.size / 2) ↦ cols[2 * i.val + 1]) = a := ⟨_, rfl⟩
        have hoddCols_sz : oddCols.size = cols.size / 2 := by rw [← hoddCols_eq]; simp
        have hoddCols_get : ∀ (i : ℕ) (hi : i < oddCols.size),
            oddCols[i]'hi = cols[2 * i + 1]'(by omega) := by
          intro i hi
          have hi' : i < cols.size / 2 := by omega
          simp [← hoddCols_eq]
        have hoddCols_sub : ∀ j ∈ oddCols.toList, j ∈ cols.toList := by
          intro j hj
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
          have hi' : i < oddCols.size := by simpa using hi
          have hget : oddCols.toList[i]'hi = cols[2 * i + 1]'(by omega) := by
            simpa [Array.getElem_toList] using hoddCols_get i hi'
          rw [hget]
          exact array_getElem_mem_toList cols (2 * i + 1) (by omega)
        have hoddCols_pw : oddCols.toList.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          have ha' : a < oddCols.size := by simpa using ha
          have hb' : b < oddCols.size := by simpa using hb
          have hga : oddCols.toList[a]'ha = cols[2 * a + 1]'(by omega) := by
            simpa [Array.getElem_toList] using hoddCols_get a ha'
          have hgb : oddCols.toList[b]'hb = cols[2 * b + 1]'(by omega) := by
            simpa [Array.getElem_toList] using hoddCols_get b hb'
          rw [hga, hgb]
          exact array_pairwise_lt hcols (by omega) (by omega) (by omega)
        have hM' : IsUpperMonge A rows' cols := hM.subset hred_spec.2.2.1 (fun _ h ↦ h)
        have hM_odd : IsUpperMonge A rows' oddCols := hM'.subset (fun _ h ↦ h) hoddCols_sub
        have hvalid' : ∀ j ∈ cols.toList, ∃ i ∈ rows', i < j := by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
          have hk' : k < cols.size := by simpa using hk
          obtain ⟨rOpt, hrOpt⟩ := exists_isOptRow tb A rows (cols[k]'hk')
            (hvalid (cols[k]'hk') (array_getElem_mem_toList cols k hk'))
          have hrMem : rOpt ∈ rows' := hred_spec.2.2.2 k hk' rOpt hrOpt
          exact ⟨rOpt, hrMem, by simpa [Array.getElem_toList] using hrOpt.2.1⟩
        have hvalid_odd : ∀ j ∈ oddCols.toList, ∃ i ∈ rows', i < j :=
          fun j hj ↦ hvalid' j (hoddCols_sub j hj)
        have hrec := ih oddCols.size (by omega) rows' oddCols rfl hM_odd hred_spec.2.1
          hoddCols_pw hvalid_odd
        obtain ⟨oddAns, hoddAns_eq⟩ : ∃ a, (smawkColMin tb A rows' oddCols).ret = a := ⟨_, rfl⟩
        dsimp only at hrec
        simp only [hoddAns_eq] at hrec
        have hoddAns_sz : oddAns.size = cols.size / 2 := by rw [hrec.1.1, hoddCols_sz]
        have hoddAns_opt : ∀ (i : ℕ) (hi : i < oddAns.size),
            IsOptRow tb A rows'.toArray.toList (cols[2 * i + 1]'(by omega)) oddAns[i] := by
          intro i hi
          have hi' : i < oddCols.size := by omega
          have h := hrec.1.2 i hi'
          have hcolEq := hoddCols_get i hi'
          simpa [hcolEq] using h
        have hinterp_cost := smawkInterpLoop_cost tb A rows'.toArray cols oddAns hoddAns_sz 0 0 #[]
          (Nat.zero_le _) (by simp)
        have hinterp_spec := smawkInterpLoop_spec tb A rows'.toArray cols oddAns
          (by simpa using hM') (by simpa using hred_spec.2.1) hcols
          (by simpa using hvalid') hoddAns_sz hoddAns_opt 0 0 #[] (Nat.zero_le _) (by simp)
          (fun c hc ↦ absurd hc (by simp)) (fun _ ↦ Or.inl ⟨rfl, rfl⟩)
        have hret : (smawkColMin tb A rows cols).ret =
            (smawkInterpLoop tb A rows'.toArray cols oddAns 0 0 #[]).ret := by
          unfold smawkColMin
          simp only [h0, h1, dite_false, TimeM.ret_bind, CostM.ret_withLiveSpace, smawkInterp,
            hrows'_eq, hoddCols_eq, hoddAns_eq]
        have hst : (smawkColMin tb A rows cols).time.steps =
            (smawkReduce tb A rows cols).time.steps +
            (cols.size + ((smawkColMin tb A rows' oddCols).time.steps +
              (smawkInterpLoop tb A rows'.toArray cols oddAns 0 0 #[]).time.steps)) := by
          conv_lhs => unfold smawkColMin
          simp only [h0, h1, dite_false, CostM.steps_bind, CostM.steps_withLiveSpace,
            CostM.steps_tickBoth, CostM.ret_withLiveSpace, smawkInterp, hrows'_eq, hoddCols_eq,
            hoddAns_eq]
        have hsp : (smawkColMin tb A rows cols).time.space =
            max (smawkReduce tb A rows cols).time.space
              (max (rows.length + cols.size + rows'.length + oddCols.size)
                (max (rows.length + cols.size + rows'.length +
                    (smawkColMin tb A rows' oddCols).time.space)
                  (rows.length + cols.size + rows'.length + oddAns.size +
                    (smawkInterpLoop tb A rows'.toArray cols oddAns 0 0 #[]).time.space))) := by
          conv_lhs => unfold smawkColMin
          simp only [h0, h1, dite_false, CostM.space_bind, CostM.space_withLiveSpace,
            CostM.space_tickBoth, CostM.ret_withLiveSpace, smawkInterp, hrows'_eq, hoddCols_eq,
            hoddAns_eq]
        refine ⟨⟨by rw [hret]; exact hinterp_spec.1, ?_⟩, ?_, ?_⟩
        · intro c hc
          have hopt' := hinterp_spec.2 c hc
          obtain ⟨rOpt, hrOpt⟩ := exists_isOptRow tb A rows cols[c]
            (hvalid cols[c] (array_getElem_mem_toList cols c hc))
          have hrOpt' : IsOptRow tb A rows'.toArray.toList cols[c] rOpt := by
            simpa using hrOpt.of_subset hred_spec.2.2.1 (hred_spec.2.2.2 c hc rOpt hrOpt)
          have heq :
              (smawkInterpLoop tb A rows'.toArray cols oddAns 0 0 #[]).ret[c]'(
                hinterp_spec.1 ▸ hc) = rOpt := hopt'.unique hrOpt'
          simp only [hret, heq]
          exact hrOpt
        · rw [hst]
          simp only [List.size_toArray, Nat.sub_zero, Nat.mul_zero] at hinterp_cost
          have hrec_steps := hrec.2.1
          rw [hoddCols_sz] at hrec_steps
          have hrl := hred_spec.1
          omega
        · rw [hsp]
          simp only [List.size_toArray] at hinterp_cost
          have hrec_space := hrec.2.2
          rw [hoddCols_sz] at hrec_space
          have hrl := hred_spec.1
          omega

/-- Exact correctness of `smawkColMin` on any upper-triangular Monge matrix. -/
theorem smawkColMin_spec (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : List ℕ) (cols : Array ℕ)
    (hM : IsUpperMonge A rows cols)
    (hrows : rows.Pairwise (· < ·)) (hcols : cols.toList.Pairwise (· < ·))
    (hvalid : ∀ j ∈ cols.toList, ∃ i ∈ rows, i < j) :
    let out := (smawkColMin tb A rows cols).ret
    ∃ hsz : out.size = cols.size,
      ∀ (c : ℕ) (hc : c < cols.size), IsOptRow tb A rows cols[c] (out[c]'(hsz ▸ hc)) :=
  (smawkColMin_full tb A rows cols hM hrows hcols hvalid).1

/-- Linear time complexity bound for `smawkColMin`:
`steps ≤ 2 * rows.length + 20 * cols.size + 1`. -/
theorem smawkColMin_steps_le (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : List ℕ) (cols : Array ℕ)
    (hM : IsUpperMonge A rows cols)
    (hrows : rows.Pairwise (· < ·)) (hcols : cols.toList.Pairwise (· < ·))
    (hvalid : ∀ j ∈ cols.toList, ∃ i ∈ rows, i < j) :
    (smawkColMin tb A rows cols).time.steps ≤ 2 * rows.length + 20 * cols.size + 1 :=
  (smawkColMin_full tb A rows cols hM hrows hcols hvalid).2.1

/-- Linear peak working space bound (including recursion stack) for `smawkColMin`:
`space ≤ 2 * rows.length + 16 * cols.size + 4`. -/
theorem smawkColMin_space_le (tb : TieBreak) (A : ℕ → ℕ → ℝ) (rows : List ℕ) (cols : Array ℕ)
    (hM : IsUpperMonge A rows cols)
    (hrows : rows.Pairwise (· < ·)) (hcols : cols.toList.Pairwise (· < ·))
    (hvalid : ∀ j ∈ cols.toList, ∃ i ∈ rows, i < j) :
    (smawkColMin tb A rows cols).time.space ≤ 2 * rows.length + 16 * cols.size + 4 :=
  (smawkColMin_full tb A rows cols hM hrows hcols hvalid).2.2

end Papers.arxiv_2408_00227
