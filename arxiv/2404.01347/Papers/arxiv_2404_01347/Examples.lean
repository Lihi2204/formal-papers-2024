module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashob Kumar Roy, Md Hasibul Haque Moon, Md
   Mahmudur Rahman, Chowdhury Farhan Ahmed, Carson K. Leung, "Mining Sequential Patterns in
   Uncertain Databases Using Hierarchical Index Structure", arXiv:2404.01347,
   https://arxiv.org/abs/2404.01347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_01347.Algorithms
public import Papers.arxiv_2404_01347.Database
public import Papers.arxiv_2404_01347.Defs
public import Papers.arxiv_2404_01347.Projection
public import Papers.arxiv_2404_01347.SupCalc
public import Papers.arxiv_2404_01347.UpperBounds
public import Papers.arxiv_2404_01347.USeqTrie

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tables 1–2 Worked Examples and Joint Non-Vacuity Witnesses

Concrete formalization of Table 1 (`\label{tab:initial_db}`, `main.tex:145-158`), Table 2
(`\label{tab:wgt}`, `main.tex:164-175`), all numerical worked examples from Sections 2–3
(`main.tex:201-207, 224, 257`), and unconditional non-degenerate joint-hypothesis non-vacuity
witnesses for all main theorems (Lemmas 1–4, `SupCalc`, `FUSP`, and `InUSP`).

## Main definitions

- `itemA`, `itemB`, `itemC`, `itemD`, `itemE`, `itemF`, `itemG`: item encodings `0..6`.
- `table1S1`..`table1S6`, `table1DB`: exact formalization of the 6 uncertain sequences in Table 1.
- `table2Weight`: exact formalization of the item weights in Table 2.
- `patAB`, `patAC`, `patCA`: the example patterns `⟨(a)(b)⟩`, `⟨(a, c)⟩`, `⟨(c)(a)⟩`.

## Main results

- `table1_example_ab` (`main.tex:201-207, 224, 257`): `support(⟨(a)(b)⟩) = 5`,
  `maxPr_{S₁}(⟨(a)(b)⟩) = 27/100`, `expSup(⟨(a)(b)⟩) = 57/100`, `sWeight(⟨(a)(b)⟩) = 9/10`,
  and `WES(⟨(a)(b)⟩) = 513/1000`.
- `table1_example_maxPr` (`main.tex:224`): `maxPr(⟨(a, c)⟩) = 54/100` (`0.9 × 0.6 = 0.54`) and
  `maxPr(⟨(c)(a)⟩) = 42/100` (`0.6 × 0.7 = 0.42`, verifying the arithmetic slip in `main.tex:224`).
- `joint_nonvacuity_table1`: unconditional non-degenerate joint witness on `table1DB` and
  `table2Weight` satisfying every precondition of Lemmas 1–4, `SupCalc`, `FUSP`, and `InUSP`.
-/

public section

namespace Papers.arxiv_2404_01347

/-! ### Tables 1 and 2 (`main.tex:145-176`) -/

/-- Item encoding `a = 0` from Tables 1–2. -/
public abbrev itemA : ℕ := 0
/-- Item encoding `b = 1` from Tables 1–2. -/
public abbrev itemB : ℕ := 1
/-- Item encoding `c = 2` from Tables 1–2. -/
public abbrev itemC : ℕ := 2
/-- Item encoding `d = 3` from Tables 1–2. -/
public abbrev itemD : ℕ := 3
/-- Item encoding `e = 4` from Tables 1–2. -/
public abbrev itemE : ℕ := 4
/-- Item encoding `f = 5` from Tables 1–2. -/
public abbrev itemF : ℕ := 5
/-- Item encoding `g = 6` from Tables 1–2. -/
public abbrev itemG : ℕ := 6

/-- Helper constructing a 1-item uncertain event `(i : p)`. -/
private noncomputable def ev1 (i : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : UncertainEvent ℕ where
  prob := Finsupp.onFinset {i} (fun x ↦ if x = i then p else 0) (fun x hx ↦ by
    by_contra h
    simp only [Finset.mem_singleton] at h
    simp [h] at hx)
  prob_nonneg x := by
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> linarith
  prob_le_one x := by
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> linarith

/-- Helper constructing a 2-item uncertain event `(i : p, j : q)`. -/
private noncomputable def ev2 (i j : ℕ) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : UncertainEvent ℕ where
  prob := Finsupp.onFinset {i, j} (fun x ↦ if x = i then p else if x = j then q else 0)
    (fun x hx ↦ by
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp [h.1, h.2] at hx)
  prob_nonneg x := by
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> linarith
  prob_le_one x := by
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> linarith

/-- Helper constructing a 3-item uncertain event `(i : p, j : q, k : r)`. -/
private noncomputable def ev3 (i j k : ℕ) (p q r : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : UncertainEvent ℕ where
  prob := Finsupp.onFinset {i, j, k}
    (fun x ↦ if x = i then p else if x = j then q else if x = k then r else 0)
    (fun x hx ↦ by
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp [h.1, h.2.1, h.2.2] at hx)
  prob_nonneg x := by
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> linarith
  prob_le_one x := by
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> linarith

private theorem ev1_prob (i : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : ℕ) :
    (ev1 i p h0 h1).prob x = if x = i then p else 0 := by
  simp [ev1]

private theorem ev2_prob (i j : ℕ) (p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : ℕ) :
    (ev2 i j p q hp0 hp1 hq0 hq1).prob x =
      if x = i then p else if x = j then q else 0 := by
  simp [ev2]

private theorem ev3_prob (i j k : ℕ) (p q r : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : ℕ) :
    (ev3 i j k p q r hp0 hp1 hq0 hq1 hr0 hr1).prob x =
      if x = i then p else if x = j then q else if x = k then r else 0 := by
  simp [ev3]

/-- Sequence 1 of Table 1: `(a:0.9, c:0.6)(a:0.7)(b:0.3)(d:0.7)`. -/
public noncomputable def table1S1 : UncertainSeq ℕ :=
  ⟨[ev2 itemA itemC (9 / 10) (6 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ev1 itemA (7 / 10) (by norm_num) (by norm_num),
    ev1 itemB (3 / 10) (by norm_num) (by norm_num),
    ev1 itemD (7 / 10) (by norm_num) (by norm_num)]⟩

/-- Sequence 2 of Table 1: `(a:0.6, c:0.4)(a:0.5)(a:0.4, b:0.3)`. -/
public noncomputable def table1S2 : UncertainSeq ℕ :=
  ⟨[ev2 itemA itemC (6 / 10) (4 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ev1 itemA (5 / 10) (by norm_num) (by norm_num),
    ev2 itemA itemB (4 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]⟩

/-- Sequence 3 of Table 1: `(a:0.3)(a:0.2, b:0.2)(a:0.4, b:0.3, g:0.5)`. -/
public noncomputable def table1S3 : UncertainSeq ℕ :=
  ⟨[ev1 itemA (3 / 10) (by norm_num) (by norm_num),
    ev2 itemA itemB (2 / 10) (2 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ev3 itemA itemB itemG (4 / 10) (3 / 10) (5 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]⟩

/-- Sequence 4 of Table 1: `(a:0.1, c:0.1)(a:0.3, b:0.1, c:0.4)`. -/
public noncomputable def table1S4 : UncertainSeq ℕ :=
  ⟨[ev2 itemA itemC (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ev3 itemA itemB itemC (3 / 10) (1 / 10) (4 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]⟩

/-- Sequence 5 of Table 1: `(d:0.1)(a:0.4)(d:0.1)(a:0.5, c:0.6)`. -/
public noncomputable def table1S5 : UncertainSeq ℕ :=
  ⟨[ev1 itemD (1 / 10) (by norm_num) (by norm_num),
    ev1 itemA (4 / 10) (by norm_num) (by norm_num),
    ev1 itemD (1 / 10) (by norm_num) (by norm_num),
    ev2 itemA itemC (5 / 10) (6 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]⟩

/-- Sequence 6 of Table 1: `(b:0.3)(b:0.4)(a:0.1)(a:0.1, b:0.2)`. -/
public noncomputable def table1S6 : UncertainSeq ℕ :=
  ⟨[ev1 itemB (3 / 10) (by norm_num) (by norm_num),
    ev1 itemB (4 / 10) (by norm_num) (by norm_num),
    ev1 itemA (1 / 10) (by norm_num) (by norm_num),
    ev2 itemA itemB (1 / 10) (2 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]⟩

/-- Complete Initial Database `DB` from Table 1 (`\label{tab:initial_db}`, `main.tex:145-158`). -/
public noncomputable def table1DB : UncertainDB ℕ :=
  [table1S1, table1S2, table1S3, table1S4, table1S5, table1S6]

/-- Weight function from Table 2 (`\label{tab:wgt}`, `main.tex:164-175`):
`a ↦ 0.8, b ↦ 1.0, c ↦ 0.9, d ↦ 0.9, e ↦ 0.7, f ↦ 0.9, g ↦ 0.8` (default `1.0`). -/
public noncomputable def table2Weight (i : ℕ) : ℝ :=
  match i with
  | 0 => 8 / 10
  | 1 => 1
  | 2 => 9 / 10
  | 3 => 9 / 10
  | 4 => 7 / 10
  | 5 => 9 / 10
  | 6 => 8 / 10
  | _ => 1

/-- Every item weight in Table 2 lies strictly in `(0, 1]`. -/
public theorem table2Weight_bounds (i : ℕ) : 0 < table2Weight i ∧ table2Weight i ≤ 1 := by
  unfold table2Weight
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => constructor <;> norm_num

/-- Example pattern `⟨(a)(b)⟩` (`main.tex:201-207, 224, 257`). -/
public def patAB : Pattern ℕ := (Pattern.singleton itemA).extend ⟨.sExt, itemB⟩

/-- Example pattern `⟨(a, c)⟩` (`main.tex:224`). -/
public def patAC : Pattern ℕ := (Pattern.singleton itemA).extend ⟨.iExt, itemC⟩

/-- Example pattern `⟨(c)(a)⟩` (`main.tex:224`). -/
public def patCA : Pattern ℕ := (Pattern.singleton itemC).extend ⟨.sExt, itemA⟩

private theorem patAB_toSteps : patAB.toSteps = [⟨.sExt, itemA⟩, ⟨.sExt, itemB⟩] := by
  unfold patAB
  have hcan : Pattern.IsCanonicalSteps ((Pattern.singleton itemA).toSteps ++ [⟨.sExt, itemB⟩]) := by
    rw [Pattern.toSteps_singleton]
    exact Pattern.isCanonicalSteps_pair_sExt itemA itemB
  rw [Pattern.toSteps_extend_of_canonical _ _ hcan, Pattern.toSteps_singleton]
  rfl

private theorem patCA_toSteps : patCA.toSteps = [⟨.sExt, itemC⟩, ⟨.sExt, itemA⟩] := by
  unfold patCA
  have hcan : Pattern.IsCanonicalSteps ((Pattern.singleton itemC).toSteps ++ [⟨.sExt, itemA⟩]) := by
    rw [Pattern.toSteps_singleton]
    exact Pattern.isCanonicalSteps_pair_sExt itemC itemA
  rw [Pattern.toSteps_extend_of_canonical _ _ hcan, Pattern.toSteps_singleton]
  rfl

private theorem patAC_toSteps : patAC.toSteps = [⟨.sExt, itemA⟩, ⟨.iExt, itemC⟩] := by
  unfold patAC
  have hcan : Pattern.IsCanonicalSteps ((Pattern.singleton itemA).toSteps ++ [⟨.iExt, itemC⟩]) := by
    rw [Pattern.toSteps_singleton]
    exact Pattern.isCanonicalSteps_pair_iExt (by norm_num : itemA < itemC)
  rw [Pattern.toSteps_extend_of_canonical _ _ hcan, Pattern.toSteps_singleton]
  rfl

private theorem finRange_two : List.finRange 2 = [0, 1] := by decide
private theorem finRange_three : List.finRange 3 = [0, 1, 2] := by decide
private theorem finRange_four : List.finRange 4 = [0, 1, 2, 3] := by decide

private theorem maxPrSeq_table1S1_ab : table1S1.maxPrSeq patAB = 27 / 100 := by
  have hne : patAB.Nonempty := Pattern.extend_nonempty _ _
  rw [← supCalcDP_max_eq_maxPrSeq table1S1 hne, patAB_toSteps, supCalcDP_pair]
  have hfr : List.finRange table1S1.events.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := finRange_four
  rw [hfr]
  simp only [List.map_cons, List.map_nil, supCalcStep_sExt, prefixMaxRec_zero, prefixMaxRec_succ,
    Bool.false_eq_true, ↓reduceIte, table1S1, itemA, itemB, itemC, itemD, listMaxReal_cons,
    listMaxReal_nil, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
    ev1_prob, ev2_prob]
  norm_num

private theorem maxPrSeq_table1S2_ab : table1S2.maxPrSeq patAB = 18 / 100 := by
  have hne : patAB.Nonempty := Pattern.extend_nonempty _ _
  rw [← supCalcDP_max_eq_maxPrSeq table1S2 hne, patAB_toSteps, supCalcDP_pair]
  have hfr : List.finRange table1S2.events.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := finRange_three
  rw [hfr]
  simp only [List.map_cons, List.map_nil, supCalcStep_sExt, prefixMaxRec_zero, prefixMaxRec_succ,
    Bool.false_eq_true, ↓reduceIte, table1S2, itemA, itemB, itemC, listMaxReal_cons,
    listMaxReal_nil, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
    ev1_prob, ev2_prob]
  norm_num

private theorem maxPrSeq_table1S3_ab : table1S3.maxPrSeq patAB = 9 / 100 := by
  have hne : patAB.Nonempty := Pattern.extend_nonempty _ _
  rw [← supCalcDP_max_eq_maxPrSeq table1S3 hne, patAB_toSteps, supCalcDP_pair]
  have hfr : List.finRange table1S3.events.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := finRange_three
  rw [hfr]
  simp only [List.map_cons, List.map_nil, supCalcStep_sExt, prefixMaxRec_zero, prefixMaxRec_succ,
    Bool.false_eq_true, ↓reduceIte, table1S3, itemA, itemB, itemG, listMaxReal_cons,
    listMaxReal_nil, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
    ev1_prob, ev2_prob, ev3_prob]
  norm_num

private theorem maxPrSeq_table1S4_ab : table1S4.maxPrSeq patAB = 1 / 100 := by
  have hne : patAB.Nonempty := Pattern.extend_nonempty _ _
  rw [← supCalcDP_max_eq_maxPrSeq table1S4 hne, patAB_toSteps, supCalcDP_pair]
  have hfr : List.finRange table1S4.events.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩] := finRange_two
  rw [hfr]
  simp only [List.map_cons, List.map_nil, supCalcStep_sExt, prefixMaxRec_zero, prefixMaxRec_succ,
    Bool.false_eq_true, ↓reduceIte, table1S4, itemA, itemB, itemC, listMaxReal_cons,
    listMaxReal_nil, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
    ev2_prob, ev3_prob]
  norm_num

private theorem maxPrSeq_table1S5_ab : table1S5.maxPrSeq patAB = 0 := by
  have hne : patAB.Nonempty := Pattern.extend_nonempty _ _
  rw [← supCalcDP_max_eq_maxPrSeq table1S5 hne, patAB_toSteps, supCalcDP_pair]
  have hfr : List.finRange table1S5.events.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := finRange_four
  rw [hfr]
  simp only [List.map_cons, List.map_nil, supCalcStep_sExt, prefixMaxRec_zero, prefixMaxRec_succ,
    Bool.false_eq_true, ↓reduceIte, table1S5, itemA, itemB, itemC, itemD, listMaxReal_cons,
    listMaxReal_nil, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ,
    ev1_prob, ev2_prob]
  norm_num

private theorem maxPrSeq_table1S6_ab : table1S6.maxPrSeq patAB = 2 / 100 := by
  have hne : patAB.Nonempty := Pattern.extend_nonempty _ _
  rw [← supCalcDP_max_eq_maxPrSeq table1S6 hne, patAB_toSteps, supCalcDP_pair]
  have hfr : List.finRange table1S6.events.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := finRange_four
  rw [hfr]
  simp only [List.map_cons, List.map_nil, supCalcStep_sExt, prefixMaxRec_zero, prefixMaxRec_succ,
    Bool.false_eq_true, ↓reduceIte, table1S6, itemA, itemB, listMaxReal_cons, listMaxReal_nil,
    Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ, ev1_prob, ev2_prob]
  norm_num

/-- **Exact verification of the Table 1 & Table 2 worked example for `α = ⟨(a)(b)⟩`**
(`main.tex:201-207, 224, 257`):
- `maxPr_{S₁}(⟨(a)(b)⟩) = 27/100` (`0.27`),
- `support(⟨(a)(b)⟩) = 5`,
- `expSup(⟨(a)(b)⟩) = 57/100` (`0.57`),
- `sWeight(⟨(a)(b)⟩) = 9/10` (`0.9`),
- `WES(⟨(a)(b)⟩) = 513/1000` (`0.513`). -/
public theorem table1_example_ab :
    table1S1.maxPrSeq patAB = 27 / 100 ∧
      support table1DB patAB = 5 ∧
      expSup table1DB patAB = 57 / 100 ∧
      sWeight table2Weight patAB = 9 / 10 ∧
      WES table1DB table2Weight patAB = 513 / 1000 := by
  have hexp : expSup table1DB patAB = 57 / 100 := by
    rw [expSup_eq]
    simp only [table1DB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      maxPrSeq_table1S1_ab, maxPrSeq_table1S2_ab, maxPrSeq_table1S3_ab, maxPrSeq_table1S4_ab,
      maxPrSeq_table1S5_ab, maxPrSeq_table1S6_ab]
    norm_num
  have hsw : sWeight table2Weight patAB = 9 / 10 := by
    rw [sWeight_eq]
    have hlen : patAB.itemLength = 2 := by rw [Pattern.itemLength_eq]; simp [patAB]
    rw [hlen]
    simp [patAB, table2Weight, itemA, itemB]
    norm_num
  have hwes : WES table1DB table2Weight patAB = 513 / 1000 := by
    rw [wes_eq, hexp, hsw]
    norm_num
  have hsup : support table1DB patAB = 5 := by
    have h1 : table1S1.OccursIn patAB := (table1S1.maxPrSeq_pos_iff patAB).mp
      (by rw [maxPrSeq_table1S1_ab]; norm_num)
    have h2 : table1S2.OccursIn patAB := (table1S2.maxPrSeq_pos_iff patAB).mp
      (by rw [maxPrSeq_table1S2_ab]; norm_num)
    have h3 : table1S3.OccursIn patAB := (table1S3.maxPrSeq_pos_iff patAB).mp
      (by rw [maxPrSeq_table1S3_ab]; norm_num)
    have h4 : table1S4.OccursIn patAB := (table1S4.maxPrSeq_pos_iff patAB).mp
      (by rw [maxPrSeq_table1S4_ab]; norm_num)
    have h5 : ¬ table1S5.OccursIn patAB := (table1S5.maxPrSeq_eq_zero_iff patAB).mp
      maxPrSeq_table1S5_ab
    have h6 : table1S6.OccursIn patAB := (table1S6.maxPrSeq_pos_iff patAB).mp
      (by rw [maxPrSeq_table1S6_ab]; norm_num)
    unfold table1DB
    rw [support_cons_of_occurs h1, support_cons_of_occurs h2, support_cons_of_occurs h3,
      support_cons_of_occurs h4, support_cons_of_not_occurs h5, support_cons_of_occurs h6,
      support_nil]
  exact ⟨maxPrSeq_table1S1_ab, hsup, hexp, hsw, hwes⟩

/-- Helper characterizing `projSeq S (Pattern.singleton i)` when `S.events[0]` contains `i`. -/
private theorem projSeq_singleton_at_zero {S : UncertainSeq ℕ} {i : ℕ}
    (hne : 0 < S.events.length) (hi : i ∈ (S.events[0]'hne).items) :
    projSeq S (Pattern.singleton i) =
      some ⟨(S.events[0]'hne).restrictAbove i, S.events.drop 1⟩ := by
  have hocc : S.OccursIn (Pattern.singleton i) := by
    rw [UncertainSeq.occursIn_iff_exists_strictMono]
    refine ⟨fun _ ↦ ⟨0, hne⟩, fun a b hab ↦ by
      have ha : a.val < 1 := by simpa using a.isLt
      have hb : b.val < 1 := by simpa using b.isLt
      have hlt : a.val < b.val := hab
      omega, fun k ↦ by
        have hk : k.val = 0 := by have := k.isLt; simp at this; omega
        have hk' : k = ⟨0, by simp⟩ := Fin.ext hk
        subst hk'
        simpa using Finset.singleton_subset_iff.mpr hi⟩
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp
    ((projSeq_isSome_iff S (Pattern.singleton i)).mpr hocc)
  have hne_p : (Pattern.singleton i).Nonempty := by rw [Pattern.nonempty_iff]; simp
  obtain ⟨t, ht, hpart, hsuf, hmin⟩ := projSeq_spec_nonempty hne_p hps
  have ht0 : t = 0 := by
    have hf0 := hmin (fun _ ↦ ⟨0, hne⟩)
      (fun a b hab ↦ by
        have ha : a.val < 1 := by simpa using a.isLt
        have hb : b.val < 1 := by simpa using b.isLt
        have hlt : a.val < b.val := hab
        omega)
      (fun k ↦ by
        have hk : k.val = 0 := by have := k.isLt; simp at this; omega
        have hk' : k = ⟨0, by simp⟩ := Fin.ext hk
        subst hk'
        simpa using Finset.singleton_subset_iff.mpr hi)
    dsimp only at hf0
    omega
  subst ht0
  have hlast : (Pattern.singleton i).lastEvent = some {i} := by
    rw [Pattern.lastEvent_eq]; simp
  have hp_eq := hpart {i} hlast (Finset.singleton_nonempty i)
  have hmax : ({i} : Finset ℕ).max' (Finset.singleton_nonempty i) = i := by simp
  rw [hmax] at hp_eq
  rw [hps]
  congr 1
  cases ps
  simp only [ProjectedSeq.mk.injEq]
  exact ⟨hp_eq, hsuf⟩

/-- **Exact verification of `maxPr` on Table 1 (`main.tex:224`)**:
- `maxPr table1DB ⟨(a, c)⟩ = 54/100` (`0.9 × 0.6 = 0.54`, matching `main.tex:224`),
- `maxPr table1DB ⟨(c)(a)⟩ = 42/100` (`0.6 × 0.7 = 0.42`, verifying the arithmetic typo where
  `main.tex:224` wrote `0.6 × 0.7 = 0.54`). -/
public theorem table1_example_maxPr :
    maxPr table1DB patAC = 54 / 100 ∧ maxPr table1DB patCA = 42 / 100 := by
  have hS1_a : itemA ∈ (table1S1.events[0]'(by simp [table1S1])).items := by
    rw [← UncertainEvent.prob_pos_iff]; simp [table1S1, ev2_prob, itemA]
  have hS1_c : itemC ∈ (table1S1.events[0]'(by simp [table1S1])).items := by
    rw [← UncertainEvent.prob_pos_iff]; simp [table1S1, ev2_prob, itemA, itemC]
  have hS2_c : itemC ∈ (table1S2.events[0]'(by simp [table1S2])).items := by
    rw [← UncertainEvent.prob_pos_iff]; simp [table1S2, ev2_prob, itemA, itemC]
  have hS4_c : itemC ∈ (table1S4.events[0]'(by simp [table1S4])).items := by
    rw [← UncertainEvent.prob_pos_iff]; simp [table1S4, ev2_prob, itemA, itemC]
  -- Part 1: `maxPr table1DB patAC = 54 / 100`
  have hlast_ac : patAC.lastStep? = some ⟨.iExt, itemC⟩ := by
    rw [Pattern.lastStep?_eq, patAC_toSteps]; rfl
  have hinit_ac : patAC.init = Pattern.singleton itemA := by
    apply Pattern.toSteps_injective
    have := Pattern.toSteps_eq_init_append hlast_ac
    rw [patAC_toSteps] at this
    rw [Pattern.toSteps_singleton]
    exact (List.append_inj_left' this rfl).symm
  have hlast_a : (Pattern.singleton itemA).lastStep? = some ⟨.sExt, itemA⟩ := by
    rw [Pattern.lastStep?_eq, Pattern.toSteps_singleton]; rfl
  have hinit_a : (Pattern.singleton itemA).init = Pattern.empty := by
    apply Pattern.toSteps_injective
    have := Pattern.toSteps_eq_init_append hlast_a
    rw [Pattern.toSteps_singleton] at this
    rw [Pattern.toSteps_empty]
    exact (List.append_inj_left' this rfl).symm
  have hmaxPr_a : maxPr table1DB (Pattern.singleton itemA) = 9 / 10 := by
    rw [maxPr_eq_init_mul_pHat hlast_a, hinit_a, maxPr_empty, one_mul, pHat_eq]
    have hopt : ∀ S : UncertainSeq ℕ,
        maxProbInProjOpt S Pattern.empty ⟨.sExt, itemA⟩ =
          listMaxReal (S.events.map (fun e ↦ e.prob itemA)) := fun S ↦ by
      rw [maxProbInProjOpt_of_some (projSeq_empty S), maxProbInProj_sExt]
    simp only [table1DB, List.map_cons, List.map_nil, hopt, table1S1, table1S2, table1S3,
      table1S4, table1S5, table1S6, ev1_prob, ev2_prob, ev3_prob, itemA, itemB, itemC, itemD,
      itemG, listMaxReal_cons, listMaxReal_nil]
    norm_num
  have hpHat_ac : pHat table1DB (Pattern.singleton itemA) ⟨.iExt, itemC⟩ = 6 / 10 := by
    apply le_antisymm
    · apply pHat_le (by norm_num)
      intro S hS
      calc
        maxProbInProjOpt S (Pattern.singleton itemA) ⟨.iExt, itemC⟩
            ≤ maxItemProb table1DB itemC :=
              le_trans (maxProbInProjOpt_le_pHat hS _ _) (pHat_le_maxItemProb table1DB _ _)
        _ = 6 / 10 := by
              rw [maxItemProb_eq]
              simp only [table1DB, List.map_cons, List.map_nil, table1S1, table1S2, table1S3,
                table1S4, table1S5, table1S6, ev1_prob, ev2_prob, ev3_prob, itemA, itemB, itemC,
                itemD, itemG, listMaxReal_cons, listMaxReal_nil]
              norm_num
    · have hS1_mem : table1S1 ∈ table1DB := List.mem_cons_self
      refine le_trans ?_
        (maxProbInProjOpt_le_pHat hS1_mem (Pattern.singleton itemA) ⟨.iExt, itemC⟩)
      rw [maxProbInProjOpt_of_some (projSeq_singleton_at_zero (by simp [table1S1]) hS1_a)]
      apply le_trans _ (partialEvent_le_maxProbInProj_iExt _ _ itemC)
      rw [UncertainEvent.restrictAbove_prob]
      simp [table1S1, ev2_prob, itemA, itemC]
  have hmaxPr_ac : maxPr table1DB patAC = 54 / 100 := by
    rw [maxPr_eq_init_mul_pHat hlast_ac, hinit_ac, hmaxPr_a, hpHat_ac]
    norm_num
  -- Part 2: `maxPr table1DB patCA = 42 / 100`
  have hlast_ca : patCA.lastStep? = some ⟨.sExt, itemA⟩ := by
    rw [Pattern.lastStep?_eq, patCA_toSteps]; rfl
  have hinit_ca : patCA.init = Pattern.singleton itemC := by
    apply Pattern.toSteps_injective
    have := Pattern.toSteps_eq_init_append hlast_ca
    rw [patCA_toSteps] at this
    rw [Pattern.toSteps_singleton]
    exact (List.append_inj_left' this rfl).symm
  have hlast_c : (Pattern.singleton itemC).lastStep? = some ⟨.sExt, itemC⟩ := by
    rw [Pattern.lastStep?_eq, Pattern.toSteps_singleton]; rfl
  have hinit_c : (Pattern.singleton itemC).init = Pattern.empty := by
    apply Pattern.toSteps_injective
    have := Pattern.toSteps_eq_init_append hlast_c
    rw [Pattern.toSteps_singleton] at this
    rw [Pattern.toSteps_empty]
    exact (List.append_inj_left' this rfl).symm
  have hmaxPr_c : maxPr table1DB (Pattern.singleton itemC) = 6 / 10 := by
    rw [maxPr_eq_init_mul_pHat hlast_c, hinit_c, maxPr_empty, one_mul, pHat_eq]
    have hopt : ∀ S : UncertainSeq ℕ,
        maxProbInProjOpt S Pattern.empty ⟨.sExt, itemC⟩ =
          listMaxReal (S.events.map (fun e ↦ e.prob itemC)) := fun S ↦ by
      rw [maxProbInProjOpt_of_some (projSeq_empty S), maxProbInProj_sExt]
    simp only [table1DB, List.map_cons, List.map_nil, hopt, table1S1, table1S2, table1S3,
      table1S4, table1S5, table1S6, ev1_prob, ev2_prob, ev3_prob, itemA, itemB, itemC, itemD,
      itemG, listMaxReal_cons, listMaxReal_nil]
    norm_num
  have hS3_le : maxProbInProjOpt table1S3 (Pattern.singleton itemC) ⟨.sExt, itemA⟩ ≤ 7 / 10 := by
    calc
      maxProbInProjOpt table1S3 (Pattern.singleton itemC) ⟨.sExt, itemA⟩
          ≤ pHat [table1S3] (Pattern.singleton itemC) ⟨.sExt, itemA⟩ :=
            maxProbInProjOpt_le_pHat List.mem_cons_self _ _
      _ ≤ maxItemProb [table1S3] itemA := pHat_le_maxItemProb [table1S3] _ _
      _ = 4 / 10 := by
            rw [maxItemProb_eq]
            simp only [List.map_cons, List.map_nil, table1S3, ev1_prob, ev2_prob, ev3_prob,
              itemA, itemB, itemG, listMaxReal_cons, listMaxReal_nil]
            norm_num
      _ ≤ 7 / 10 := by norm_num
  have hS5_le : maxProbInProjOpt table1S5 (Pattern.singleton itemC) ⟨.sExt, itemA⟩ ≤ 7 / 10 := by
    calc
      maxProbInProjOpt table1S5 (Pattern.singleton itemC) ⟨.sExt, itemA⟩
          ≤ pHat [table1S5] (Pattern.singleton itemC) ⟨.sExt, itemA⟩ :=
            maxProbInProjOpt_le_pHat List.mem_cons_self _ _
      _ ≤ maxItemProb [table1S5] itemA := pHat_le_maxItemProb [table1S5] _ _
      _ = 5 / 10 := by
            rw [maxItemProb_eq]
            simp only [List.map_cons, List.map_nil, table1S5, ev1_prob, ev2_prob, itemA, itemC,
              itemD, listMaxReal_cons, listMaxReal_nil]
            norm_num
      _ ≤ 7 / 10 := by norm_num
  have hS6_le : maxProbInProjOpt table1S6 (Pattern.singleton itemC) ⟨.sExt, itemA⟩ ≤ 7 / 10 := by
    calc
      maxProbInProjOpt table1S6 (Pattern.singleton itemC) ⟨.sExt, itemA⟩
          ≤ pHat [table1S6] (Pattern.singleton itemC) ⟨.sExt, itemA⟩ :=
            maxProbInProjOpt_le_pHat List.mem_cons_self _ _
      _ ≤ maxItemProb [table1S6] itemA := pHat_le_maxItemProb [table1S6] _ _
      _ = 1 / 10 := by
            rw [maxItemProb_eq]
            simp only [List.map_cons, List.map_nil, table1S6, ev1_prob, ev2_prob, itemA, itemB,
              listMaxReal_cons, listMaxReal_nil]
            norm_num
      _ ≤ 7 / 10 := by norm_num
  have hpHat_ca : pHat table1DB (Pattern.singleton itemC) ⟨.sExt, itemA⟩ = 7 / 10 := by
    apply le_antisymm
    · apply pHat_le (by norm_num)
      intro S hS
      simp only [table1DB, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [maxProbInProjOpt_of_some (projSeq_singleton_at_zero (by simp [table1S1]) hS1_c),
          maxProbInProj_sExt]
        simp only [table1S1, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil,
          ev1_prob, itemA, itemB, itemD, listMaxReal_cons, listMaxReal_nil]
        norm_num
      · rw [maxProbInProjOpt_of_some (projSeq_singleton_at_zero (by simp [table1S2]) hS2_c),
          maxProbInProj_sExt]
        simp only [table1S2, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil,
          ev1_prob, ev2_prob, itemA, itemB, listMaxReal_cons, listMaxReal_nil]
        norm_num
      · exact hS3_le
      · rw [maxProbInProjOpt_of_some (projSeq_singleton_at_zero (by simp [table1S4]) hS4_c),
          maxProbInProj_sExt]
        simp only [table1S4, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil,
          ev3_prob, itemA, itemB, itemC, listMaxReal_cons, listMaxReal_nil]
        norm_num
      · exact hS5_le
      · exact hS6_le
    · have hS1_mem : table1S1 ∈ table1DB := List.mem_cons_self
      refine le_trans ?_
        (maxProbInProjOpt_le_pHat hS1_mem (Pattern.singleton itemC) ⟨.sExt, itemA⟩)
      rw [maxProbInProjOpt_of_some (projSeq_singleton_at_zero (by simp [table1S1]) hS1_c),
        maxProbInProj_sExt]
      simp only [table1S1, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil,
        ev1_prob, itemA, itemB, itemD, listMaxReal_cons, listMaxReal_nil]
      norm_num
  have hmaxPr_ca : maxPr table1DB patCA = 42 / 100 := by
    rw [maxPr_eq_init_mul_pHat hlast_ca, hinit_ca, hmaxPr_c, hpHat_ca]
    norm_num
  exact ⟨hmaxPr_ac, hmaxPr_ca⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- **Unconditional non-degenerate joint non-vacuity witness** on Table 1 (`table1DB`, 6 sequences)
and Table 2 (`table2Weight` in `(0, 1]`), simultaneously instantiating all main theorems
(Lemmas 1–4, `SupCalc` on `USeq-Trie`, `FUSP`, and `InUSP`) on genuine multi-event patterns
`⟨(a)⟩ ≼_pref ⟨(a)(b)⟩` with positive `WES = 513/1000`. -/
public theorem joint_nonvacuity_table1 :
    let α := Pattern.singleton itemA
    let α' := patAB
    let T := USeqTrie.ofPatterns [α, α']
    let st₀ := inUSPInit table1DB table2Weight (1 / 2) (4 / 5)
    let st₁ := inUSPStep st₀ [table1S1] table2Weight (1 / 2) (2 / 5) (1 / 5)
    table1DB.length = 6 ∧
      (∀ i, 0 < table2Weight i ∧ table2Weight i ≤ 1) ∧
      α.Nonempty ∧ α'.Nonempty ∧ α.IsPrefixExt α' ∧
      (∃ S ∈ table1DB, S.OccursIn α') ∧
      expSup table1DB α' ≤ expSupCap table1DB α ∧
      expSupCap table1DB α ≤ expSupportTopProj table1DB α ∧
      sWeight table2Weight α' ≤ wgtCap table1DB table2Weight α ∧
      WES table1DB table2Weight α' ≤ wExpSupCap table1DB table2Weight α ∧
      T.WellFormed ∧
      (USeqTrie.supCalcDB table1DB table2Weight T).lookup? α'.toSteps = some (513 / 1000) ∧
      USeqTrie.supCalcSeqWork table1S1 T = T.nonRootCount * table1S1.events.length ∧
      α' ∈ fusp table1DB table2Weight (1 / 2) ∧
      InUSPValid table1DB table2Weight st₀ ∧
      α' ∈ st₀.fs ∧
      InUSPValid (table1DB ++ [table1S1]) table2Weight st₁ ∧
      α' ∈ st₁.fs := by
  have hwnn : ∀ i, 0 ≤ table2Weight i := fun i ↦ le_of_lt (table2Weight_bounds i).1
  have hα_ne : (Pattern.singleton itemA).Nonempty := by rw [Pattern.nonempty_iff]; simp
  have hα'_ne : patAB.Nonempty := Pattern.extend_nonempty _ _
  have hpref : (Pattern.singleton itemA).IsPrefixExt patAB :=
    Pattern.isPrefixExt_extend_sExt (Pattern.singleton itemA) itemB
  have hocc : ∃ S ∈ table1DB, S.OccursIn patAB :=
    ⟨table1S1, List.mem_cons_self, (table1S1.maxPrSeq_pos_iff patAB).mp
      (by rw [maxPrSeq_table1S1_ab]; norm_num)⟩
  have hwes_ab : WES table1DB table2Weight patAB = 513 / 1000 := table1_example_ab.2.2.2.2
  have hts_ne : patAB.toSteps ≠ [] := (Pattern.toSteps_ne_nil_iff patAB).mpr hα'_ne
  have hT_wf := USeqTrie.wellFormed_ofPatterns [Pattern.singleton itemA, patAB]
  have hT_z := USeqTrie.allZero_ofPatterns [Pattern.singleton itemA, patAB]
  have hT_mem : (USeqTrie.ofPatterns [Pattern.singleton itemA, patAB]).contains patAB.toSteps :=
    USeqTrie.contains_ofPatterns_of_mem (by simp)
  have hsup_eq :
      (USeqTrie.supCalcDB table1DB table2Weight
        (USeqTrie.ofPatterns [Pattern.singleton itemA, patAB])).lookup? patAB.toSteps =
        some (513 / 1000) := by
    rw [USeqTrie.supCalcDB_lookup_of_allZero table1DB table2Weight hT_wf hT_z hts_ne hT_mem,
      Pattern.ofSteps_toSteps, hwes_ab]
  have hfusp_mem : patAB ∈ fusp table1DB table2Weight (1 / 2) :=
    (fusp_sound_and_complete table1DB hwnn (by norm_num) patAB).mpr ⟨hα'_ne, by linarith⟩
  have hinit := inUSPInit_exact table1DB hwnn (minWES₀ := 1 / 2) (μ := 4 / 5)
    (by rw [semiMinWES_eq]; norm_num) (by rw [semiMinWES_eq]; norm_num)
  have hst0_fs : patAB ∈ (inUSPInit table1DB table2Weight (1 / 2) (4 / 5)).fs :=
    (hinit.2.1 patAB).mpr ⟨hα'_ne, by linarith⟩
  have hstep := inUSPStep_valid hwnn hinit.1 [table1S1] (minWES₁ := 1 / 2) (minWES'₁ := 2 / 5)
    (lwes := 1 / 5) (by norm_num)
  have hst1_fs :
      patAB ∈ (inUSPStep (inUSPInit table1DB table2Weight (1 / 2) (4 / 5)) [table1S1]
        table2Weight (1 / 2) (2 / 5) (1 / 5)).fs := by
    have hmem_sfs : patAB ∈ fusp table1DB table2Weight (semiMinWES (1 / 2) (4 / 5)) :=
      (fusp_sound_and_complete table1DB hwnn (by rw [semiMinWES_eq]; norm_num) patAB).mpr
        ⟨hα'_ne, by rw [semiMinWES_eq]; linarith⟩
    have htr0 := inUSPInit_tracked_of_mem hmem_sfs
    have hsurv : (1 / 5 : ℝ) ≤ WES (table1DB ++ [table1S1]) table2Weight patAB := by
      rw [wes_append, hwes_ab]
      linarith [wes_nonneg hwnn [table1S1] patAB]
    have htr1 := inUSPStep_exact_survivor (minWES₁ := 1 / 2) (minWES'₁ := 2 / 5) htr0 hsurv
    exact mem_inUSPStep_fs_of_tracked htr1 (by
      rw [wes_append, hwes_ab]
      linarith [wes_nonneg hwnn [table1S1] patAB])
  exact ⟨rfl, table2Weight_bounds, hα_ne, hα'_ne, hpref, hocc,
    ((lemma_es01 table1DB (Pattern.singleton itemA) 0).1.2 patAB hpref.isSubsequence).2,
    (lemma_capLessTop table1DB (Pattern.singleton itemA)).1,
    ((lemma_mw table1DB table2Weight (Pattern.singleton itemA)).2 patAB hpref hocc).2,
    (lemma_pruning table1DB hwnn (Pattern.singleton itemA) 0).1.2 patAB hpref,
    hT_wf, hsup_eq, USeqTrie.supCalcSeqWork_eq table1S1 _, hfusp_mem,
    hinit.1, hst0_fs, hstep.1, hst1_fs⟩

end Papers.arxiv_2404_01347
