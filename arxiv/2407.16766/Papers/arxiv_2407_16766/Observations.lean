module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carles Cardó, "A note on the probability of a groupoid having deficient sets", arXiv:2407.16766
(v1, 2024-07-23), https://arxiv.org/abs/2407.16766v1. Original paper copyright (c) 2024 Carles
Cardó,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2407_16766.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Section 1 Observations: Type-$T_0$ Vanishing and Proper-Type Union Bounds

Formalizes Observations (i) and (ii) of Section 1 of `anotedef.tex`
(`arXiv:2407.16766v1`, 2024-07-23): exact fixed-pair probabilities $1 / n^3$ (type $T_0$) and
$(n - 1) / n^3$ (proper types $T_1, \dots, T_7$), asymptotic vanishing $\Pr(X_{0, n} \ge 1) \to 0$
and $\Pr(X_{0, n} = 0) \to 1$, equivalence of $\Pr(X_n \ge 1)$ and $\Pr(X_n = m)$ after dropping
type $T_0$, and the $1 / 2$ union bound for proper types.

## Main declarations

- `Papers.arxiv_2407_16766.probReal_hasTwoSetType_zero`,
  `Papers.arxiv_2407_16766.probReal_exists_typeZero_le`,
  `Papers.arxiv_2407_16766.tendsto_probReal_exists_typeZero_zero`,
  `Papers.arxiv_2407_16766.tendsto_probReal_typeZero_eq_zero_one`: Observation (i) on
  type-$T_0$ probability $1 / n^3$, union bound $\binom{n}{2} / n^3 \to 0$, and
  $\Pr(X_{0, n} = 0) \to 1$.
- `Papers.arxiv_2407_16766.tendsto_probReal_deficientTwo_sub_proper`,
  `Papers.arxiv_2407_16766.tendsto_probReal_countDeficientTwo_eq_sub_sum_proper`:
  asymptotic equivalence between $X_n = \sum_{t=0}^7 X_{t, n}$ and $\sum_{t=0}^6 X_{t+1, n}$
  both for positivity ($X_n \ge 1$) and for every fixed count $m : \mathbb{N}$ ($X_n = m$).
- `Papers.arxiv_2407_16766.probReal_hasProperType`,
  `Papers.arxiv_2407_16766.probReal_exists_properType_le`,
  `Papers.arxiv_2407_16766.tendsto_probReal_properType_bound`: Observation (ii) on proper-type
  probability $(n - 1) / n^3$ and the union bound $\binom{n}{2} \frac{n - 1}{n^3} \to \frac{1}{2}$.

## Source correspondence

Source file: `anotedef.tex` (`arXiv:2407.16766v1`), Section 1:
- Observation (i) (lines 148--153): `probReal_hasTwoSetType_zero`, `probReal_exists_typeZero_le`,
  `tendsto_probReal_exists_typeZero_zero`, `tendsto_probReal_typeZero_eq_zero_one`,
  `tendsto_probReal_deficientTwo_sub_proper`,
  `tendsto_probReal_countDeficientTwo_eq_sub_sum_proper`.
- Observation (ii) (lines 154--159): `probReal_hasProperType`, `probReal_exists_properType_le`,
  `tendsto_probReal_properType_bound`.

## Formalization Notes

None for Section 1 Observations (i)--(ii).
-/

@[expose] public section

namespace Papers.arxiv_2407_16766

open Filter Finset MeasureTheory ProbabilityTheory Topology

/-! ### Cayley-table splitting for a fixed 2-element subset -/

private def pairCells {n : ℕ} (i j : Fin n) : Finset (Fin n × Fin n) :=
  {(i, i), (i, j), (j, i), (j, j)}

private lemma card_pairCells {n : ℕ} {i j : Fin n} (hij : i < j) :
    (pairCells i j).card = 4 := by
  have hne : i ≠ j := hij.ne
  rw [pairCells, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · simp [hne]
  · simp [hne]
  · simp [hne]

private def joinOp {n : ℕ} (i j : Fin n)
    (inside : Fin 4 → Fin n) (outside : {p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) :
    Fin n → Fin n → Fin n :=
  fun a b ↦
    if h : (a, b) ∈ pairCells i j then
      if a = i ∧ b = i then inside 0
      else if a = i ∧ b = j then inside 1
      else if a = j ∧ b = i then inside 2
      else inside 3
    else outside ⟨(a, b), h⟩

private lemma joinOp_apply_0 {n : ℕ} (i j : Fin n)
    (inside : Fin 4 → Fin n) (outside : {p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) :
    joinOp i j inside outside i i = inside 0 := by
  have hm : (i, i) ∈ pairCells i j := by simp [pairCells]
  simp [joinOp, hm]

private lemma joinOp_apply_1 {n : ℕ} {i j : Fin n} (hij : i < j)
    (inside : Fin 4 → Fin n) (outside : {p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) :
    joinOp i j inside outside i j = inside 1 := by
  have hm : (i, j) ∈ pairCells i j := by simp [pairCells]
  have hne : i ≠ j := hij.ne
  simp [joinOp, hm, hne.symm]

private lemma joinOp_apply_2 {n : ℕ} {i j : Fin n} (hij : i < j)
    (inside : Fin 4 → Fin n) (outside : {p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) :
    joinOp i j inside outside j i = inside 2 := by
  have hm : (j, i) ∈ pairCells i j := by simp [pairCells]
  have hne : i ≠ j := hij.ne
  simp [joinOp, hm, hne.symm]

private lemma joinOp_apply_3 {n : ℕ} {i j : Fin n} (hij : i < j)
    (inside : Fin 4 → Fin n) (outside : {p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) :
    joinOp i j inside outside j j = inside 3 := by
  have hm : (j, j) ∈ pairCells i j := by simp [pairCells]
  have hne : i ≠ j := hij.ne
  simp [joinOp, hm, hne.symm]

private def binaryOpSplitEquiv {n : ℕ} {i j : Fin n} (hij : i < j) :
    (Fin n → Fin n → Fin n) ≃
      (Fin 4 → Fin n) × ({p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) where
  toFun op :=
    (![op i i, op i j, op j i, op j j], fun p ↦ op p.1.1 p.1.2)
  invFun q := joinOp i j q.1 q.2
  left_inv op := by
    refine funext fun a ↦ funext fun b ↦ ?_
    by_cases h : (a, b) ∈ pairCells i j
    · simp only [pairCells, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact joinOp_apply_0 i j _ _
      · rw [ha, hb]; exact joinOp_apply_1 hij _ _
      · rw [ha, hb]; exact joinOp_apply_2 hij _ _
      · rw [ha, hb]; exact joinOp_apply_3 hij _ _
    · simp [joinOp, h]
  right_inv q := by
    rcases q with ⟨v, out⟩
    refine Prod.ext (funext fun k ↦ ?_) (funext fun p ↦ ?_)
    · fin_cases k
      · exact joinOp_apply_0 i j v out
      · exact joinOp_apply_1 hij v out
      · exact joinOp_apply_2 hij v out
      · exact joinOp_apply_3 hij v out
    · simp [joinOp, p.2]

private lemma card_outside_pairCells {n : ℕ} {i j : Fin n} (hij : i < j) :
    Fintype.card {p : Fin n × Fin n // p ∉ pairCells i j} = n ^ 2 - 4 := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, ← sq,
    Fintype.card_coe, card_pairCells hij]

private lemma card_filter_hasPairType_zero {n : ℕ} {i j : Fin n} (hij : i < j)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦ HasPairType op i j 0)] :
    #{op : Fin n → Fin n → Fin n | HasPairType op i j 0} = n * n ^ (n ^ 2 - 4) := by
  classical
  let e := binaryOpSplitEquiv hij
  have hiff (op : Fin n → Fin n → Fin n) :
      HasPairType op i j 0 ↔
        ∃ x : Fin n, (e op).1 0 = x ∧ (e op).1 1 = x ∧ (e op).1 2 = x ∧ (e op).1 3 = x := by
    simp [e, binaryOpSplitEquiv, hasPairType_zero_iff]
  have hprod : #{op : Fin n → Fin n → Fin n | HasPairType op i j 0} =
      #{v : Fin 4 → Fin n | ∃ x : Fin n, v 0 = x ∧ v 1 = x ∧ v 2 = x ∧ v 3 = x} *
        Fintype.card ({p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have e2 : {op : Fin n → Fin n → Fin n // HasPairType op i j 0} ≃
        {v : Fin 4 → Fin n // ∃ x : Fin n, v 0 = x ∧ v 1 = x ∧ v 2 = x ∧ v 3 = x} ×
          ({p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) :=
      { toFun := fun op ↦ ⟨⟨(e op.1).1, (hiff op.1).mp op.2⟩, (e op.1).2⟩
        invFun := fun q ↦ ⟨e.symm (q.1.1, q.2), (hiff (e.symm (q.1.1, q.2))).mpr (by
          simpa [e.apply_symm_apply] using q.1.2)⟩
        left_inv := fun op ↦ Subtype.ext (e.symm_apply_apply op.1)
        right_inv := fun q ↦ by ext <;> simp [e.apply_symm_apply] }
    rw [Fintype.card_congr e2, Fintype.card_prod]
  have hv : #{v : Fin 4 → Fin n | ∃ x : Fin n, v 0 = x ∧ v 1 = x ∧ v 2 = x ∧ v 3 = x} = n := by
    rw [← Fintype.card_subtype]
    have ev : {v : Fin 4 → Fin n // ∃ x : Fin n, v 0 = x ∧ v 1 = x ∧ v 2 = x ∧ v 3 = x} ≃ Fin n :=
      { toFun := fun v ↦ v.1 0
        invFun := fun x ↦ ⟨fun _ ↦ x, ⟨x, rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨v, x, h0, h1, h2, h3⟩ ↦ Subtype.ext (funext fun k ↦ by
          fin_cases k <;> simp [h0, h1, h2, h3])
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr ev, Fintype.card_fin]
  have hout : Fintype.card ({p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) =
      n ^ (n ^ 2 - 4) := by
    rw [Fintype.card_fun, Fintype.card_fin, card_outside_pairCells hij]
  rw [hprod, hv, hout]

private lemma card_filter_hasPairType_succ {n : ℕ} {i j : Fin n} (hij : i < j) (t : Fin 7)
    [DecidablePred (fun op : Fin n → Fin n → Fin n ↦ HasPairType op i j t.succ)] :
    #{op : Fin n → Fin n → Fin n | HasPairType op i j t.succ} =
      n * (n - 1) * n ^ (n ^ 2 - 4) := by
  classical
  let e := binaryOpSplitEquiv hij
  have hiff (op : Fin n → Fin n → Fin n) :
      HasPairType op i j t.succ ↔
        ∃ x y : Fin n, x ≠ y ∧
          (e op).1 0 = (if twoTypePattern t.succ 0 0 = 0 then x else y) ∧
          (e op).1 1 = (if twoTypePattern t.succ 0 1 = 0 then x else y) ∧
          (e op).1 2 = (if twoTypePattern t.succ 1 0 = 0 then x else y) ∧
          (e op).1 3 = (if twoTypePattern t.succ 1 1 = 0 then x else y) := by
    simp [e, binaryOpSplitEquiv, hasPairType_iff, Fin.succ_ne_zero]
  let P (v : Fin 4 → Fin n) : Prop :=
    ∃ x y : Fin n, x ≠ y ∧
      v 0 = (if twoTypePattern t.succ 0 0 = 0 then x else y) ∧
      v 1 = (if twoTypePattern t.succ 0 1 = 0 then x else y) ∧
      v 2 = (if twoTypePattern t.succ 1 0 = 0 then x else y) ∧
      v 3 = (if twoTypePattern t.succ 1 1 = 0 then x else y)
  have hprod : #{op : Fin n → Fin n → Fin n | HasPairType op i j t.succ} =
      #{v : Fin 4 → Fin n | P v} *
        Fintype.card ({p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have e2 : {op : Fin n → Fin n → Fin n // HasPairType op i j t.succ} ≃
        {v : Fin 4 → Fin n // P v} × ({p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) :=
      { toFun := fun op ↦ ⟨⟨(e op.1).1, (hiff op.1).mp op.2⟩, (e op.1).2⟩
        invFun := fun q ↦ ⟨e.symm (q.1.1, q.2), (hiff (e.symm (q.1.1, q.2))).mpr (by
          simpa [e.apply_symm_apply] using q.1.2)⟩
        left_inv := fun op ↦ Subtype.ext (e.symm_apply_apply op.1)
        right_inv := fun q ↦ by ext <;> simp [e.apply_symm_apply] }
    rw [Fintype.card_congr e2, Fintype.card_prod]
  have huniq : ∀ s : Fin 7,
      ∃ a b : Fin 4,
        (if a = 0 then twoTypePattern s.succ 0 0
          else if a = 1 then twoTypePattern s.succ 0 1
          else if a = 2 then twoTypePattern s.succ 1 0
          else twoTypePattern s.succ 1 1) = 0 ∧
        (if b = 0 then twoTypePattern s.succ 0 0
          else if b = 1 then twoTypePattern s.succ 0 1
          else if b = 2 then twoTypePattern s.succ 1 0
          else twoTypePattern s.succ 1 1) = 1 := by
    intro s
    fin_cases s <;> decide
  obtain ⟨a, b, ha0, hb1⟩ := huniq t
  let g : Fin 4 → Fin 2 := fun k ↦
    if k = 0 then twoTypePattern t.succ 0 0
    else if k = 1 then twoTypePattern t.succ 0 1
    else if k = 2 then twoTypePattern t.succ 1 0
    else twoTypePattern t.succ 1 1
  have hga : g a = 0 := ha0
  have hgb : g b = 1 := hb1
  have hv : #{v : Fin 4 → Fin n | P v} = n * (n - 1) := by
    rw [← Fintype.card_subtype]
    have ev : {v : Fin 4 → Fin n // P v} ≃ {p : Fin n × Fin n // p.1 ≠ p.2} :=
      { toFun := fun v ↦ ⟨(v.1 a, v.1 b), by
          obtain ⟨x, y, hxy, h0, h1, h2, h3⟩ := v.2
          have hval (k : Fin 4) : v.1 k = if g k = 0 then x else y := by
            fin_cases k <;> simp [g, h0, h1, h2, h3]
          rw [hval a, hval b, hga, hgb]
          simpa using hxy⟩
        invFun := fun p ↦ ⟨fun k ↦ if g k = 0 then p.1.1 else p.1.2, ⟨p.1.1, p.1.2, p.2,
          rfl, rfl, rfl, rfl⟩⟩
        left_inv := fun ⟨v, x, y, hxy, h0, h1, h2, h3⟩ ↦ by
          refine Subtype.ext (funext fun k ↦ ?_)
          dsimp only
          have hval (m : Fin 4) : v m = if g m = 0 then x else y := by
            fin_cases m <;> simp [g, h0, h1, h2, h3]
          rw [hval a, hval b, hga, hgb, hval k]
          simp
        right_inv := fun p ↦ Subtype.ext (Prod.ext (by simp [hga]) (by simp [hgb])) }
    rw [Fintype.card_congr ev, Fintype.card_subtype_compl]
    have hdiag : #{p : Fin n × Fin n | p.1 = p.2} = n := by
      rw [← Fintype.card_subtype]
      let ed : {p : Fin n × Fin n // p.1 = p.2} ≃ Fin n :=
        ⟨fun p ↦ p.1.1, fun x ↦ ⟨(x, x), rfl⟩, fun p ↦ Subtype.ext (Prod.ext rfl p.2),
          fun _ ↦ rfl⟩
      rw [Fintype.card_congr ed, Fintype.card_fin]
    have hsub : #{p : Fin n × Fin n | p.1 = p.2} =
        Fintype.card {p : Fin n × Fin n // p.1 = p.2} := (Fintype.card_subtype _).symm
    have hcompl : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n := by
      rw [← hsub, hdiag]
    rw [Fintype.card_prod, Fintype.card_fin, hcompl]
    cases n with
    | zero => simp
    | succ m => simp [mul_comm, Nat.succ_mul]
  have hout : Fintype.card ({p : Fin n × Fin n // p ∉ pairCells i j} → Fin n) =
      n ^ (n ^ 2 - 4) := by
    rw [Fintype.card_fun, Fintype.card_fin, card_outside_pairCells hij]
  rw [hprod, hv, hout]

/-! ### Section 1 Observations (i) and (ii) -/

section Observations

/-- For `2 ≤ n` and any 2-element subset `X` of `Fin n`, the probability that `X` has type
$T_0$ is $1 / n^3$. -/
theorem probReal_hasTwoSetType_zero {n : ℕ} (hn : 2 ≤ n) {X : Finset (Fin n)} (hX : X.card = 2) :
    (uniformGroupoidMeasure n).real {op | HasTwoSetType op X 0} = 1 / (n : ℝ) ^ 3 := by
  classical
  obtain ⟨i, j, hij, rfl⟩ := exists_pair_lt_of_card_eq_two hX
  have hset : {op : Fin n → Fin n → Fin n | HasTwoSetType op {i, j} 0} =
      {op | HasPairType op i j 0} := by
    ext op
    simp only [Set.mem_ofPred_eq, hasTwoSetType_pair_iff op hij]
  rw [hset, uniformGroupoidMeasure_real_apply]
  have hfilt : #(Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n | HasPairType op i j 0})) =
      #{op : Fin n → Fin n → Fin n | HasPairType op i j 0} :=
    rfl
  rw [hfilt, card_filter_hasPairType_zero hij]
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hpow : ((n ^ (n ^ 2) : ℕ) : ℝ) = (n : ℝ) ^ 4 * (n : ℝ) ^ (n ^ 2 - 4) := by
    rw [Nat.cast_pow, ← pow_add, Nat.add_sub_of_le hn2]
  rw [Nat.cast_mul, Nat.cast_pow, hpow]
  field_simp [hn0]

/-- For `2 ≤ n`, the probability that a random groupoid of order `n` has a 2-element set of
type $T_0$ is at most $\binom{n}{2} / n^3$. -/
theorem probReal_exists_typeZero_le {n : ℕ} (hn : 2 ≤ n) :
    (uniformGroupoidMeasure n).real {op | 1 ≤ countTwoSetType n op 0} ≤
      ((n.choose 2 : ℕ) : ℝ) / (n : ℝ) ^ 3 := by
  classical
  let s : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hsub : {op : Fin n → Fin n → Fin n | 1 ≤ countTwoSetType n op 0} ⊆
      ⋃ X ∈ s, {op | HasTwoSetType op X 0} := by
    intro op hop
    simp only [Set.mem_ofPred_eq, countTwoSetType_pos_iff] at hop
    obtain ⟨X, hXs, hXt⟩ := hop
    exact Set.mem_biUnion hXs hXt
  have hm := measureReal_mono (μ := uniformGroupoidMeasure n) hsub
    (measure_ne_top (uniformGroupoidMeasure n) _)
  have hu := measureReal_biUnion_finset_le (μ := uniformGroupoidMeasure n) s
    (fun X ↦ {op | HasTwoSetType op X 0})
  have hsum : ∑ X ∈ s, (uniformGroupoidMeasure n).real {op | HasTwoSetType op X 0} =
      ((n.choose 2 : ℕ) : ℝ) / (n : ℝ) ^ 3 := by
    have hterm : ∀ X ∈ s, (uniformGroupoidMeasure n).real {op | HasTwoSetType op X 0} =
        1 / (n : ℝ) ^ 3 := fun X hX ↦
      probReal_hasTwoSetType_zero hn (Finset.mem_powersetCard.mp hX).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  exact (hm.trans hu).trans_eq hsum

/-- Asymptotic vanishing of type-$T_0$ deficient sets:
$\lim_{n \to \infty} \Pr(X_{0, n} \ge 1) = 0$. -/
theorem tendsto_probReal_exists_typeZero_zero :
    Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real {op | 1 ≤ countTwoSetType n op 0})
      atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ ↦ ((n.choose 2 : ℕ) : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [one_div, mul_comm] using h0.const_mul (1 / 2 : ℝ)
    refine squeeze_zero (fun n ↦ by positivity) ?_ hinv
    intro n
    rcases le_or_gt 2 n with hn | hn
    · have hn0 : (0 : ℝ) < n := by positivity
      have hch : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right, Nat.cast_div]
        · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
        · exact Nat.even_mul_pred_self n |>.two_dvd
        · norm_num
      rw [hch]
      have h1 : (n : ℝ) * ((n : ℝ) - 1) / 2 / (n : ℝ) ^ 3 = ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
        field_simp [hn0.ne']
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · interval_cases n <;> simp
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_ge_atTop 2 |>.mono fun _ hn ↦ probReal_exists_typeZero_le hn) hbound

/-- Asymptotic certainty of zero type-$T_0$ deficient sets:
$\lim_{n \to \infty} \Pr(X_{0, n} = 0) = 1$. -/
theorem tendsto_probReal_typeZero_eq_zero_one :
    Tendsto (fun n : ℕ ↦ (uniformGroupoidMeasure n).real {op | countTwoSetType n op 0 = 0})
      atTop (𝓝 1) := by
  have hcompl (n : ℕ) :
      (uniformGroupoidMeasure n).real {op | countTwoSetType n op 0 = 0} =
        1 - (uniformGroupoidMeasure n).real {op | 1 ≤ countTwoSetType n op 0} := by
    have hset : {op : Fin n → Fin n → Fin n | countTwoSetType n op 0 = 0} =
        {op : Fin n → Fin n → Fin n | 1 ≤ countTwoSetType n op 0}ᶜ := by
      ext op
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      omega
    rw [hset, measureReal_compl (Set.Finite.measurableSet (Set.toFinite _)), probReal_univ]
  simp_rw [hcompl]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_probReal_exists_typeZero_zero

/-- Excluding type $T_0$ leaves the asymptotic probability of having a deficient 2-element set
unchanged. -/
theorem tendsto_probReal_deficientTwo_sub_proper :
    Tendsto (fun n : ℕ ↦
        (uniformGroupoidMeasure n).real
            {op | ∃ X : Finset (Fin n), X.card = 2 ∧ IsDeficientOp op X} -
          (uniformGroupoidMeasure n).real
            {op | ∃ X : Finset (Fin n), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    tendsto_probReal_exists_typeZero_zero
  · rw [sub_nonneg]
    refine measureReal_mono (fun op ⟨X, hX, t, ht⟩ ↦ ⟨X, hX, ?_⟩)
      (measure_ne_top (uniformGroupoidMeasure n) _)
    exact (isDeficientOp_two_iff_typeZero_or_proper op hX).mpr (Or.inr ⟨t, ht⟩)
  · have hsub : {op : Fin n → Fin n → Fin n |
        ∃ X : Finset (Fin n), X.card = 2 ∧ IsDeficientOp op X} ⊆
        {op | ∃ X : Finset (Fin n), X.card = 2 ∧ ∃ t : Fin 7, HasProperType op X t} ∪
          {op | 1 ≤ countTwoSetType n op 0} := by
      intro op ⟨X, hX, hdef⟩
      rcases (isDeficientOp_two_iff_typeZero_or_proper op hX).mp hdef with h0 | ⟨t, ht⟩
      · right
        rw [Set.mem_ofPred_eq, countTwoSetType_pos_iff]
        exact ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hX⟩, h0⟩
      · left
        exact ⟨X, hX, t, ht⟩
    have hm := (measureReal_mono hsub (measure_ne_top (uniformGroupoidMeasure n) _)).trans
      (measureReal_union_le _ _)
    linarith

/-- For every fixed `m : ℕ`,
$\lim_{n \to \infty} (\Pr(X_n = m) - \Pr(\sum_{t=0}^6 X_{t+1, n} = m)) = 0$. -/
theorem tendsto_probReal_countDeficientTwo_eq_sub_sum_proper (m : ℕ) :
    Tendsto (fun n : ℕ ↦
        (uniformGroupoidMeasure n).real {op | countDeficientTwo n op = m} -
          (uniformGroupoidMeasure n).real
            {op | ∑ t : Fin 7, countProperType n op t = m})
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
    tendsto_probReal_exists_typeZero_zero
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have h1 :
      {op : Fin n → Fin n → Fin n | countDeficientTwo n op = m} ⊆
        {op | ∑ t : Fin 7, countProperType n op t = m} ∪
          {op | 1 ≤ countTwoSetType n op 0} := by
    intro op hop
    rw [Set.mem_ofPred_eq] at hop
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases h0 : countTwoSetType n op 0 = 0
    · left
      have hdecomp := countDeficientTwo_eq_typeZero_add_sum_proper n op
      omega
    · right
      omega
  have h2 :
      {op : Fin n → Fin n → Fin n | ∑ t : Fin 7, countProperType n op t = m} ⊆
        {op | countDeficientTwo n op = m} ∪ {op | 1 ≤ countTwoSetType n op 0} := by
    intro op hop
    rw [Set.mem_ofPred_eq] at hop
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases h0 : countTwoSetType n op 0 = 0
    · left
      have hdecomp := countDeficientTwo_eq_typeZero_add_sum_proper n op
      omega
    · right
      omega
  have hm1 := (measureReal_mono h1 (measure_ne_top (uniformGroupoidMeasure n) _)).trans
    (measureReal_union_le _ _)
  have hm2 := (measureReal_mono h2 (measure_ne_top (uniformGroupoidMeasure n) _)).trans
    (measureReal_union_le _ _)
  constructor <;> linarith

/-- For `2 ≤ n`, any 2-element subset `X` of `Fin n`, and any proper type `t : Fin 7`
($T_1, \dots, T_7$), the probability that `X` has type `t` is $(n - 1) / n^3$. -/
theorem probReal_hasProperType {n : ℕ} (hn : 2 ≤ n) {X : Finset (Fin n)} (hX : X.card = 2)
    (t : Fin 7) :
    (uniformGroupoidMeasure n).real {op | HasProperType op X t} =
      ((n : ℝ) - 1) / (n : ℝ) ^ 3 := by
  classical
  obtain ⟨i, j, hij, rfl⟩ := exists_pair_lt_of_card_eq_two hX
  have hset : {op : Fin n → Fin n → Fin n | HasProperType op {i, j} t} =
      {op | HasPairType op i j t.succ} := by
    ext op
    simp only [Set.mem_ofPred_eq, hasProperType_pair_iff op hij]
  rw [hset, uniformGroupoidMeasure_real_apply]
  have hfilt : #(Finset.univ.filter (· ∈ {op : Fin n → Fin n → Fin n |
      HasPairType op i j t.succ})) =
      #{op : Fin n → Fin n → Fin n | HasPairType op i j t.succ} :=
    rfl
  rw [hfilt, card_filter_hasPairType_succ hij t]
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hpow : ((n ^ (n ^ 2) : ℕ) : ℝ) = (n : ℝ) ^ 4 * (n : ℝ) ^ (n ^ 2 - 4) := by
    rw [Nat.cast_pow, ← pow_add, Nat.add_sub_of_le hn2]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    hpow]
  field_simp [hn0]

/-- For `2 ≤ n` and any proper type `t : Fin 7`,
$\Pr(X_{t+1, n} \ge 1) \le \binom{n}{2} \frac{n - 1}{n^3}$. -/
theorem probReal_exists_properType_le {n : ℕ} (hn : 2 ≤ n) (t : Fin 7) :
    (uniformGroupoidMeasure n).real {op | 1 ≤ countProperType n op t} ≤
      ((n.choose 2 : ℕ) : ℝ) * (((n : ℝ) - 1) / (n : ℝ) ^ 3) := by
  classical
  let s : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hsub : {op : Fin n → Fin n → Fin n | 1 ≤ countProperType n op t} ⊆
      ⋃ X ∈ s, {op | HasProperType op X t} := by
    intro op hop
    simp only [Set.mem_ofPred_eq, countProperType_pos_iff] at hop
    obtain ⟨X, hXs, hXt⟩ := hop
    exact Set.mem_biUnion hXs hXt
  have hm := measureReal_mono (μ := uniformGroupoidMeasure n) hsub
    (measure_ne_top (uniformGroupoidMeasure n) _)
  have hu := measureReal_biUnion_finset_le (μ := uniformGroupoidMeasure n) s
    (fun X ↦ {op | HasProperType op X t})
  have hsum : ∑ X ∈ s, (uniformGroupoidMeasure n).real {op | HasProperType op X t} =
      ((n.choose 2 : ℕ) : ℝ) * (((n : ℝ) - 1) / (n : ℝ) ^ 3) := by
    have hterm : ∀ X ∈ s, (uniformGroupoidMeasure n).real {op | HasProperType op X t} =
        ((n : ℝ) - 1) / (n : ℝ) ^ 3 := fun X hX ↦
      probReal_hasProperType hn (Finset.mem_powersetCard.mp hX).2 t
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (hm.trans hu).trans_eq hsum

/-- Asymptotic value of the single-type union bound:
$\lim_{n \to \infty} \binom{n}{2} \frac{n - 1}{n^3} = \frac{1}{2}$. -/
theorem tendsto_probReal_properType_bound :
    Tendsto (fun n : ℕ ↦ ((n.choose 2 : ℕ) : ℝ) * (((n : ℝ) - 1) / (n : ℝ) ^ 3))
      atTop (𝓝 (1 / 2)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [one_div] using h0
  have hsq : Tendsto (fun n : ℕ ↦ ((1 - 1 / (n : ℝ)) ^ 2) / 2) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1
    simpa using (h1.pow 2).div_const 2
  refine hsq.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hch : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div]
    · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
    · exact Nat.even_mul_pred_self n |>.two_dvd
    · norm_num
  dsimp only
  rw [hch]
  field_simp [hn0]

end Observations

end Papers.arxiv_2407_16766
