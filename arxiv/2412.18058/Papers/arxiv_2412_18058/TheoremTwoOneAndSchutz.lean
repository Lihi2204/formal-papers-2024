module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha Du Preez, William Q. Erickson,
   Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski,
   Kyle Rosengartner, "Robinson-Schensted shapes arising from cycle decompositions",
   arXiv:2412.18058 (v1), https://arxiv.org/abs/2412.18058. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.InvolutionColumns
public import Papers.arxiv_2412_18058.BoundingBox
public import Papers.arxiv_2412_18058.ColoringsSmallCycles
public import Papers.arxiv_2412_18058.UnattainableShapes

/-!
# Theorem 2.1(2)--(3) and Proposition 6.4 (Schützenberger's Involution Case)

Formalizes the remaining parts of Theorem 2.1 (`\label{thm: original paper main result}`,
`main.tex:406-408`) together with Proposition 6.4 (`\label{prop:schutz}`, `main.tex:1779-1786`) of
`arXiv:2412.18058v1` under standard Lean axioms inside `namespace Papers.arxiv_2412_18058`.

## Main declarations

- `Papers.arxiv_2412_18058.attainableShapes_two_one`,
  `Papers.arxiv_2412_18058.attainableShapes_hook_odd`,
  `Papers.arxiv_2412_18058.thm_original_part_two`: Theorem 2.1(2).
- `Papers.arxiv_2412_18058.attainableShapes_one_one`,
  `Papers.arxiv_2412_18058.attainableShapes_hook_even`,
  `Papers.arxiv_2412_18058.thm_original_part_three`: Theorem 2.1(3).
- `Papers.arxiv_2412_18058.thm_original_paper_main_result`: full Theorem 2.1 (`parts (1)-(3)`).
- `Papers.arxiv_2412_18058.prop_schutz`: Proposition 6.4.

## Source correspondence

- `\label{thm: original paper main result}` (`main.tex:401-409`):
  `thm_original_part_two`, `thm_original_part_three`, `thm_original_paper_main_result`.
- `\label{prop:schutz}` (`main.tex:1779-1786`): `prop_schutz`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_18058

open TauCeti

/-! ### Private partition and bounding-box helpers -/

private theorem colLen_zero_le_self {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).colLen 0 ≤ n := by
  rw [YoungDiagram.colLen_zero_ofPartition]
  exact lam.card_parts_le

private theorem rowLen_zero_le_self {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rowLen 0 ≤ n := by
  rw [YoungDiagram.rowLen_ofPartition]
  cases h : lam.parts.sort (· ≥ ·) with
  | nil => simp
  | cons a t =>
    have hsum : (a :: t).sum = n := h ▸ lam.sum_sort_parts
    simp only [List.getD_cons_zero, List.sum_cons] at hsum ⊢
    omega

private theorem colLen_zero_eq_self_iff {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).colLen 0 = n ↔ lam = TauCeti.Nat.Partition.ones n := by
  rw [YoungDiagram.colLen_zero_ofPartition]
  refine ⟨fun hcard ↦ _root_.Nat.Partition.ext ?_, fun h ↦ by subst h; simp⟩
  rw [TauCeti.Nat.Partition.ones_parts, Multiset.eq_replicate]
  refine ⟨hcard, fun x hx ↦ ?_⟩
  by_contra hx1
  have hsum := congrArg Multiset.sum (Multiset.cons_erase hx)
  rw [Multiset.sum_cons, lam.parts_sum] at hsum
  have herase : (lam.parts.erase x).card • 1 ≤ (lam.parts.erase x).sum :=
    Multiset.card_nsmul_le_sum fun y hy ↦ lam.parts_pos (Multiset.mem_of_mem_erase hy)
  have hcard_e : (lam.parts.erase x).card = n - 1 := by
    rw [Multiset.card_erase_of_mem hx, hcard, Nat.pred_eq_sub_one]
  rw [smul_eq_mul, mul_one, hcard_e] at herase
  have hxpos : 0 < x := lam.parts_pos hx
  omega

private theorem rowLen_zero_eq_self_iff {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rowLen 0 = n ↔ lam = _root_.Nat.Partition.indiscrete n := by
  refine ⟨fun hrow ↦ _root_.Nat.Partition.ext ?_, fun h ↦ ?_⟩
  · rw [YoungDiagram.rowLen_ofPartition] at hrow
    have hsum : (lam.parts.sort (· ≥ ·)).sum = n := lam.sum_sort_parts
    cases hs : lam.parts.sort (· ≥ ·) with
    | nil => rw [hs, List.getD_nil] at hrow; omega
    | cons a t =>
      rw [hs] at hrow hsum
      simp only [List.getD_cons_zero] at hrow
      subst hrow
      have htsum : t.sum = 0 := by simp only [List.sum_cons] at hsum; omega
      have ht : t = [] := by
        cases t with
        | nil => rfl
        | cons b u =>
          have hb : 0 < b := lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (by simp [hs]))
          simp only [List.sum_cons] at htsum
          omega
      subst ht
      have hparts : lam.parts = {a} := by
        simpa [hs] using (lam.parts.sort_eq (· ≥ ·)).symm
      rw [hparts, _root_.Nat.Partition.indiscrete_parts hn.ne']
  · subst h
    rw [YoungDiagram.rowLen_ofPartition, _root_.Nat.Partition.indiscrete_parts hn.ne',
      Multiset.sort_singleton]
    rfl

private theorem mem_boundingBox_hook_iff {n : ℕ} (hn : 4 ≤ n)
    {α : n.Partition} (hα : α.parts = (([n - 1, 1] : List ℕ) : Multiset ℕ)) (lam : n.Partition) :
    lam ∈ boundingBox α ↔
      lam ≠ TauCeti.Nat.Partition.ones n ∧ lam ≠ _root_.Nat.Partition.indiscrete n := by
  have hpos : 0 < n := by omega
  have hne1 : n - 1 ≠ 1 := by omega
  have hne2 : n - 1 ≠ 2 := by omega
  have hcard : α.parts.card = 2 := by rw [hα]; simp
  have hcnt1 : α.parts.count 1 = 1 := by
    rw [hα, Multiset.coe_count, List.count_cons, List.count_singleton]
    simp [beq_false_of_ne hne1]
  have hcnt2 : α.parts.count 2 = 0 := by
    rw [hα, Multiset.coe_count, List.count_eq_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hmem1 : (1 : ℕ) ∈ α.parts := by rw [hα]; simp
  simp only [mem_boundingBox_iff, boundingRowBound_apply, boundingColBound_apply,
    hcard, hcnt1, hcnt2, hmem1, ↓reduceIte, add_zero]
  have hrow_bd : n - 2 + 1 = n - 1 := by omega
  rw [hrow_bd]
  have hc_le := colLen_zero_le_self lam
  have hr_le := rowLen_zero_le_self lam
  rw [ne_eq, ne_eq, ← (colLen_zero_eq_self_iff hpos lam).not,
    ← (rowLen_zero_eq_self_iff hpos lam).not]
  omega

private theorem partition_three_cases (lam : (3 : ℕ).Partition) :
    lam = _root_.Nat.Partition.indiscrete 3 ∨
      lam = partitionOfList [2, 1] (by decide) (by decide) ∨
      lam = TauCeti.Nat.Partition.ones 3 := by
  have hsum : (lam.parts.sort (· ≥ ·)).sum = 3 := lam.sum_sort_parts
  have hpw := lam.parts.pairwise_sort (· ≥ ·)
  have hpos : ∀ x ∈ lam.parts.sort (· ≥ ·), 0 < x :=
    fun x hx ↦ lam.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hparts_of_sort : ∀ l : List ℕ, lam.parts.sort (· ≥ ·) = l →
      lam.parts = (l : Multiset ℕ) := by
    intro l hl; rw [← lam.parts.sort_eq (· ≥ ·), hl]
  cases hs : lam.parts.sort (· ≥ ·) with
  | nil => rw [hs] at hsum; simp at hsum
  | cons a t =>
    rw [hs] at hsum hpw hpos
    cases t with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      subst hsum
      left; apply _root_.Nat.Partition.ext
      rw [hparts_of_sort [3] hs, _root_.Nat.Partition.indiscrete_parts (by decide)]
      rfl
    | cons b u =>
      cases u with
      | nil =>
        have ha := hpos a (by simp)
        have hb := hpos b (by simp)
        have hab : b ≤ a := by simpa using hpw
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by omega
        right; left; apply _root_.Nat.Partition.ext
        rw [hparts_of_sort [2, 1] hs, parts_partitionOfList]
      | cons c v =>
        have ha := hpos a (by simp)
        have hb := hpos b (by simp)
        have hc := hpos c (by simp)
        simp only [List.sum_cons] at hsum
        have hv : v = [] := by
          cases v with
          | nil => rfl
          | cons d w =>
            have hd := hpos d (by simp)
            simp only [List.sum_cons] at hsum; omega
        subst hv
        simp only [List.sum_nil, add_zero] at hsum
        obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega
        right; right; apply _root_.Nat.Partition.ext
        rw [hparts_of_sort [1, 1, 1] hs, TauCeti.Nat.Partition.ones_parts]
        rfl

private theorem ne_half_parts_of_odd {n : ℕ} (hodd : Odd n) (lam : n.Partition) :
    lam.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ) := by
  intro h
  have hsum := lam.parts_sum
  rw [h] at hsum
  simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero] at hsum
  obtain ⟨k, rfl⟩ := hodd
  omega

/-! ### Theorem 2.1(2) and (3) -/

/-- Theorem 2.1(2), $n = 3$ case: $\mathcal{S}_{(2, 1)} = \{(2, 1), (1^3)\}$. -/
theorem attainableShapes_two_one :
    attainableShapes (partitionOfList [2, 1] (by decide) (by decide)) =
      {partitionOfList [2, 1] (by decide) (by decide), TauCeti.Nat.Partition.ones 3} := by
  let α : (3 : ℕ).Partition := partitionOfList [2, 1] (by decide) (by decide)
  have hα : α.parts.sort (· ≥ ·) = [2, 1] := sort_parts_partitionOfList [2, 1] _ _ (by decide)
  have hbox_eq : ∀ lam : (3 : ℕ).Partition,
      lam ∈ boundingBox α ↔
        lam = partitionOfList [2, 1] (by decide) (by decide) ∨
          lam = TauCeti.Nat.Partition.ones 3 := by
    intro lam
    have hbd : boundingRowBound α = 3 ∧ boundingColBound α = 2 := by
      simp [boundingRowBound_apply, boundingColBound_apply, α]
    rw [mem_boundingBox_iff, hbd.1, hbd.2]
    rcases partition_three_cases lam with rfl | rfl | rfl
    · constructor
      · intro ⟨_, hr⟩
        have hrow0 : (YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete 3)).rowLen 0 = 3 :=
          (rowLen_zero_eq_self_iff (by decide) _).mpr rfl
        omega
      · rintro (h | h)
        · have := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.card) h
          simp at this
        · have := congrArg (fun p : (3 : ℕ).Partition ↦ p.parts.card) h
          simp [TauCeti.Nat.Partition.ones_parts] at this
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨colLen_zero_le_self _, ?_⟩⟩
      rw [YoungDiagram.rowLen_ofPartition, sort_parts_partitionOfList [2, 1] _ _ (by decide)]
      decide
    · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨colLen_zero_le_self _, ?_⟩⟩
      exact (YoungDiagram.rowLen_ofPartition_ones_le_one 3 0).trans (by decide)
  ext lam
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← hbox_eq lam]
  refine ⟨fun h ↦ attainableShapes_subset_boundingBox α h, fun hBox ↦ ?_⟩
  exact mem_attainableShapes_of_alpha_one hα hBox rfl (ne_half_parts_of_odd (by decide) lam)

/-- Theorem 2.1(2), odd $n \ge 5$ case:
$\mathcal{S}_{(n-1, 1)} = \{\lambda \vdash n\} \setminus \{(1^n), (n)\}$. -/
theorem attainableShapes_hook_odd {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    attainableShapes (partitionOfList [n - 1, 1]
      (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr Nat.one_pos⟩)
      (by simp; omega)) =
      Set.univ \ {TauCeti.Nat.Partition.ones n, _root_.Nat.Partition.indiscrete n} := by
  let α : n.Partition := partitionOfList [n - 1, 1]
    (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr Nat.one_pos⟩)
    (by simp; omega)
  have hsort_list : ([n - 1, 1] : List ℕ).Pairwise (· ≥ ·) := by simp; omega
  have hα : α.parts.sort (· ≥ ·) = [n - 1, 1] :=
    sort_parts_partitionOfList [n - 1, 1] _ _ hsort_list
  have hα_parts : α.parts = (([n - 1, 1] : List ℕ) : Multiset ℕ) :=
    parts_partitionOfList [n - 1, 1] _ _
  ext lam
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and,
    not_or]
  rw [← mem_boundingBox_hook_iff (by omega) hα_parts lam]
  exact ⟨fun h ↦ attainableShapes_subset_boundingBox α h,
    fun hBox ↦ mem_attainableShapes_of_alpha_one hα hBox rfl (ne_half_parts_of_odd hodd lam)⟩

/-- Bundled Theorem 2.1(2) (`\label{thm: original paper main result}`, part (2)). -/
theorem thm_original_part_two (n : ℕ) :
    (n = 3 → attainableShapes (partitionOfList [2, 1] (by decide) (by decide)) =
      {partitionOfList [2, 1] (by decide) (by decide), TauCeti.Nat.Partition.ones 3}) ∧
    (Odd n → ∀ hn : 5 ≤ n, attainableShapes (partitionOfList [n - 1, 1]
      (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr Nat.one_pos⟩)
      (by simp; omega)) =
      Set.univ \ {TauCeti.Nat.Partition.ones n, _root_.Nat.Partition.indiscrete n}) :=
  ⟨fun _ ↦ attainableShapes_two_one, fun hodd hn ↦ attainableShapes_hook_odd hodd hn⟩

/-- Theorem 2.1(3), $n = 2$ case: $\mathcal{S}_{(1, 1)} = \{(2)\}$. -/
theorem attainableShapes_one_one :
    attainableShapes (partitionOfList [1, 1] (by decide) (by decide)) =
      {_root_.Nat.Partition.indiscrete 2} := by
  let α : (2 : ℕ).Partition := partitionOfList [1, 1] (by decide) (by decide)
  have hα : α.parts.sort (· ≥ ·) = [1, 1] := sort_parts_partitionOfList [1, 1] _ _ (by decide)
  have hbox_eq : ∀ lam : (2 : ℕ).Partition,
      lam ∈ boundingBox α ↔ lam = _root_.Nat.Partition.indiscrete 2 := by
    intro lam
    have hbd : boundingRowBound α = 1 ∧ boundingColBound α = 2 := by
      simp [boundingRowBound_apply, boundingColBound_apply, α]
    rw [mem_boundingBox_iff, hbd.1, hbd.2]
    refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [YoungDiagram.colLen_zero_ofPartition] at hc
      have hcard1 : lam.parts.card = 1 := by
        rcases Nat.eq_zero_or_pos lam.parts.card with h0 | hpos
        · have hemp : lam.parts = 0 := Multiset.card_eq_zero.mp h0
          have hsum := lam.parts_sum
          rw [hemp] at hsum; simp at hsum
        · omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard1
      have hsum := lam.parts_sum
      rw [ha, Multiset.sum_singleton] at hsum
      subst hsum
      exact _root_.Nat.Partition.ext
        (by rw [ha, _root_.Nat.Partition.indiscrete_parts (by decide)])
    · subst h
      refine ⟨?_, rowLen_zero_le_self _⟩
      rw [YoungDiagram.colLen_zero_ofPartition, _root_.Nat.Partition.indiscrete_parts (by decide),
        Multiset.card_singleton]
  ext lam
  rw [Set.mem_singleton_iff, ← hbox_eq lam]
  refine ⟨fun h ↦ attainableShapes_subset_boundingBox α h, fun hBox ↦ ?_⟩
  have hne : lam.parts ≠ (([2 / 2, 2 / 2] : List ℕ) : Multiset ℕ) := by
    rw [hbox_eq lam |>.mp hBox, _root_.Nat.Partition.indiscrete_parts (by decide)]
    decide
  exact mem_attainableShapes_of_alpha_one hα hBox rfl hne

/-- Theorem 2.1(3), even $n \ge 4$ case:
$\mathcal{S}_{(n-1, 1)} = \{\lambda \vdash n\} \setminus \{(1^n), (n), (n/2, n/2)\}$. -/
theorem attainableShapes_hook_even {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    attainableShapes (partitionOfList [n - 1, 1]
      (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr Nat.one_pos⟩)
      (by simp; omega)) =
      Set.univ \ {TauCeti.Nat.Partition.ones n, _root_.Nat.Partition.indiscrete n,
        partitionOfList [n / 2, n / 2]
          (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr (by omega)⟩)
          (by obtain ⟨m, rfl⟩ := heven; simp; omega)} := by
  let α : n.Partition := partitionOfList [n - 1, 1]
    (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr Nat.one_pos⟩)
    (by simp; omega)
  have hsort_list : ([n - 1, 1] : List ℕ).Pairwise (· ≥ ·) := by simp; omega
  have hα : α.parts.sort (· ≥ ·) = [n - 1, 1] :=
    sort_parts_partitionOfList [n - 1, 1] _ _ hsort_list
  have hdvd : 2 ∣ n := even_iff_two_dvd.mp heven
  ext lam
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and,
    not_or]
  constructor
  · intro hmem
    have hbox := (mem_boundingBox_hook_iff hn (parts_partitionOfList [n - 1, 1] _ _) lam).mp
      (attainableShapes_subset_boundingBox α hmem)
    refine ⟨hbox.1, hbox.2, fun heq ↦ ?_⟩
    subst heq
    exact unattainable_one_fixed_balanced hdvd (parts_partitionOfList [n - 1, 1] _ _)
      (parts_partitionOfList [n / 2, n / 2] _ _) hmem
  · rintro ⟨h1, h2, h3⟩
    have hBox : lam ∈ boundingBox α :=
      (mem_boundingBox_hook_iff hn (parts_partitionOfList [n - 1, 1] _ _) lam).mpr ⟨h1, h2⟩
    have hne_half : lam.parts ≠ (([n / 2, n / 2] : List ℕ) : Multiset ℕ) := by
      intro hp
      exact h3 (_root_.Nat.Partition.ext (hp.trans (parts_partitionOfList [n / 2, n / 2] _ _).symm))
    exact mem_attainableShapes_of_alpha_one hα hBox rfl hne_half

/-- Bundled Theorem 2.1(3) (`\label{thm: original paper main result}`, part (3)). -/
theorem thm_original_part_three (n : ℕ) :
    (n = 2 → attainableShapes (partitionOfList [1, 1] (by decide) (by decide)) =
      {_root_.Nat.Partition.indiscrete 2}) ∧
    (∀ heven : Even n, ∀ hn : 4 ≤ n, attainableShapes (partitionOfList [n - 1, 1]
      (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr Nat.one_pos⟩)
      (by simp; omega)) =
      Set.univ \ {TauCeti.Nat.Partition.ones n, _root_.Nat.Partition.indiscrete n,
        partitionOfList [n / 2, n / 2]
          (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr (by omega)⟩)
          (by obtain ⟨m, rfl⟩ := heven; simp; omega)}) :=
  ⟨fun _ ↦ attainableShapes_one_one, fun heven hn ↦ attainableShapes_hook_even heven hn⟩

/-- Complete Theorem 2.1 (`\label{thm: original paper main result}`, `main.tex:401-409`),
combining parts (1), (2), and (3). -/
theorem thm_original_paper_main_result (n : ℕ) :
    ((n = 1 → attainableShapes (_root_.Nat.Partition.indiscrete n) =
        {_root_.Nat.Partition.indiscrete n}) ∧
      (n = 2 → attainableShapes (_root_.Nat.Partition.indiscrete n) =
        {TauCeti.Nat.Partition.ones n}) ∧
      (3 ≤ n → attainableShapes (_root_.Nat.Partition.indiscrete n) =
        Set.univ \ {_root_.Nat.Partition.indiscrete n, TauCeti.Nat.Partition.ones n})) ∧
    ((n = 3 → attainableShapes (partitionOfList [2, 1] (by decide) (by decide)) =
        {partitionOfList [2, 1] (by decide) (by decide), TauCeti.Nat.Partition.ones 3}) ∧
      (Odd n → ∀ hn : 5 ≤ n, attainableShapes (partitionOfList [n - 1, 1]
        (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr Nat.one_pos⟩)
        (by simp; omega)) =
        Set.univ \ {TauCeti.Nat.Partition.ones n, _root_.Nat.Partition.indiscrete n})) ∧
    ((n = 2 → attainableShapes (partitionOfList [1, 1] (by decide) (by decide)) =
        {_root_.Nat.Partition.indiscrete 2}) ∧
      (∀ heven : Even n, ∀ hn : 4 ≤ n, attainableShapes (partitionOfList [n - 1, 1]
        (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr Nat.one_pos⟩)
        (by simp; omega)) =
        Set.univ \ {TauCeti.Nat.Partition.ones n, _root_.Nat.Partition.indiscrete n,
          partitionOfList [n / 2, n / 2]
            (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_singleton.mpr (by omega)⟩)
            (by obtain ⟨m, rfl⟩ := heven; simp; omega)})) :=
  ⟨thm_original_part_one n, thm_original_part_two n, thm_original_part_three n⟩

/-! ### Proposition 6.4 -/

private theorem mul_self_eq_one_of_fullCycleType_two_one {n a b : ℕ} {σ : Equiv.Perm (Fin n)}
    (hct : σ.fullCycleType = Multiset.replicate a 2 + Multiset.replicate b 1) :
    σ * σ = 1 := by
  have hdvd : orderOf σ ∣ 2 := by
    rw [← Equiv.Perm.lcm_parts_partition, ← Equiv.Perm.fullCycleType_def, hct]
    refine Multiset.lcm_dvd.mpr fun m hm ↦ ?_
    rcases Multiset.mem_add.mp hm with hm2 | hm1
    · rw [Multiset.eq_of_mem_replicate hm2]
    · rw [Multiset.eq_of_mem_replicate hm1]; exact one_dvd 2
  have hsq : σ ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
  rwa [sq] at hsq

private theorem fullCycleType_eq_replicate_two_add_replicate_one {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ * σ = 1) :
    σ.fullCycleType =
      Multiset.replicate (σ.fullCycleType.count 2) 2 +
        Multiset.replicate (σ.fullCycleType.count 1) 1 := by
  have hsq : σ ^ 2 = 1 := by rwa [sq]
  have hord : orderOf σ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hsq
  have hmem : ∀ m ∈ σ.fullCycleType, m = 1 ∨ m = 2 := by
    intro m hm
    have hpos := Equiv.Perm.pos_of_mem_fullCycleType hm
    have hd : m ∣ 2 :=
      (Equiv.Perm.dvd_of_mem_parts_partition (Equiv.Perm.fullCycleType_def σ ▸ hm)).trans hord
    have hle : m ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  ext x
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hx2 : x = 2
  · subst hx2; simp
  · by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [Ne.symm hx2, Ne.symm hx1, ↓reduceIte, add_zero]
      exact Multiset.count_eq_zero.mpr fun hx ↦ (hmem x hx).elim hx1 hx2

/-- Proposition 6.4 (`\label{prop:schutz}`, `main.tex:1779-1786`): for $\alpha = (2^{r-k}, 1^k)$,
$\mathcal{S}_\alpha$ consists of all partitions $\lambda \vdash n$ having exactly $k$ columns of
odd length. -/
theorem prop_schutz {n r k : ℕ} (_hk : k ≤ r) (hn : 2 * (r - k) + k = n) {α : n.Partition}
    (hα : α.parts = Multiset.replicate (r - k) 2 + Multiset.replicate k 1) :
    attainableShapes α = {lam : n.Partition | (YoungDiagram.ofPartition lam).numOddCols = k} := by
  ext lam
  rw [mem_attainableShapes_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ_ct, rfl⟩
    have hinv : σ * σ = 1 := mul_self_eq_one_of_fullCycleType_two_one (hσ_ct.trans hα)
    rw [rskShape_apply, Equiv.Perm.numOddCols_rsk_eq_count_one_fullCycleType hinv, hσ_ct, hα,
      Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    simp
  · intro hodd
    let T : StandardYoungTableau (YoungDiagram.ofPartition lam) :=
      StandardYoungTableau.colSuperstandard (YoungDiagram.ofPartition lam)
    let σ : Equiv.Perm (Fin n) := ((TauCeti.rskInvolutionShapeEquiv lam).symm T).1
    have hspec := ((TauCeti.rskInvolutionShapeEquiv lam).symm T).2
    have hinv : σ * σ = 1 := hspec.1
    have hsh : rskShape σ = lam := by rw [rskShape_apply]; exact hspec.2
    have hcnt1 : σ.fullCycleType.count 1 = k := by
      rw [← Equiv.Perm.numOddCols_rsk_eq_count_one_fullCycleType hinv, hspec.2, hodd]
    have hsum : σ.fullCycleType.sum = n := by
      rw [Equiv.Perm.sum_fullCycleType, Fintype.card_fin]
    have hdecomp := fullCycleType_eq_replicate_two_add_replicate_one hinv
    have hcnt2 : σ.fullCycleType.count 2 = r - k := by
      have hs := hsum
      rw [hdecomp, hcnt1, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
        smul_eq_mul, smul_eq_mul, mul_one, mul_comm _ 2] at hs
      omega
    refine ⟨σ, ?_, hsh⟩
    rw [hdecomp, hcnt2, hcnt1, ← hα]

end Papers.arxiv_2412_18058
