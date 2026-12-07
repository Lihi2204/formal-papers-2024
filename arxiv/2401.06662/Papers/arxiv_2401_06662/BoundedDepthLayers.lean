module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v6), https://arxiv.org/abs/2401.06662v6,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.BoundedDepth

/-!
# Layered Weakly Decreasing Words `WD_k` and Inversion Sequences `LDI_k`

Formalizes the layered weakly decreasing word and inversion-sequence sets `WD_k(n, a)` and
`LDI_k(n)` in Section 3.1 of Mansour, Skogman, and Smith, *Sorting inversion sequences*
(`arXiv:2401.06662v6`), under standard Lean axioms (the first-zero-run sets `LDI_k(n, m_1)` and
`LDI_k(n, m_1, a_2)` and equation `(E2)` are formalized in `BoundedDepthRecursion.lean`):
1. Exact binomial enumeration of `WD_k(n, a)` (`card_wdWords`):
   `|WD_k(n, a)| = 1 + ∑_{j=1}^k \binom{n - 1}{j} \binom{a}{j}` for all `1 ≤ n`.
2. Canonical layer characterization (`isLayeredDepthWord_iff_wordLayers`,
   `isInversionSeq_flatten_iff_head_le_prefix_sum`) and the depth-index shift between `LDI_k(n)`
   (at most `k` descents, i.e. `≤ k + 1` distinct values per layer) and pop stacks of depth `k`
   (`≤ k` distinct values per layer): concrete disproof at `k = 1, n = 3` and sharp repaired
   theorem `(inversionSeqs n).filter (IsDepthPopStackSortableWord k) = ldiSeqs (k - 1) n` for all
   `1 ≤ k`.
3. Disproof of the unrestricted composition formula `(E1)` at `k = 1, n = 2` together with the
   sharp repaired product formula `card_ldiSeqs_eq_repairedE1Sum` enforcing non-constant preceding
   layers across zero-increment boundaries `a_{i+1} = 0`.

## Main declarations

- **Bounded-descent weakly decreasing words**: `strictDescentCount`, `wdWords`, `mem_wdWords`,
  `mem_wdWords_iff_descents`, `card_wdWords`.
- **Layered depth-`k` words and inversion sequences**: `IsLayeredDepthWord`,
  `isLayeredDepthWord_iff_wordLayers`, `isInversionSeq_flatten_iff_head_le_prefix_sum`, `ldiSeqs`.
- **Depth-`k` pop-stack correspondence (Statement discrepancy 1 disproof & repair)**:
  `ldiSeqs_one_three_counterexample_mem`, `ldiSeqs_one_three_counterexample_not_depthPopStack`,
  `ldiSeqs_ne_depthPopStackSortable`, `card_ldiSeqs_one_three_ne_catalan`,
  `filter_isDepthPopStackSortableWord_eq_ldiSeqs_pred`.
- **Composition formula `(E1)` (Statement discrepancy 2 disproof & repair)**: `posCompositions`,
  `weakCompositions`, `ldiIncrements`, `printedE1ProdSum`,
  `printedE1ProdSum_ne_card_ldiSeqs`, `printedE1WeakSum`,
  `printedE1WeakSum_eq_printedE1ProdSum`, `printedE1WeakSum_ne_card_ldiSeqs`,
  `ldiLayerFactor`, `repairedE1Sum`, `card_ldiSeqs_eq_repairedE1Sum`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v6), Section 3.1:
- Lines 476–484 (`WD_k(n, a)` definition and binomial lemma): `wdWords`, `card_wdWords`.
- Lines 486–491 (`LDI_k(n)` definition and depth-`k` pop-stack lemma): `IsLayeredDepthWord`,
  `ldiSeqs`, `ldiSeqs_ne_depthPopStackSortable`,
  `filter_isDepthPopStackSortableWord_eq_ldiSeqs_pred`.
- Lines 493–502 (Proposition `(E1)`): `printedE1ProdSum`, `printedE1WeakSum`,
  `printedE1ProdSum_ne_card_ldiSeqs`, `printedE1WeakSum_ne_card_ldiSeqs`,
  `repairedE1Sum`, `card_ldiSeqs_eq_repairedE1Sum`.

## Formalization Notes

Documents and repairs two statement discrepancies in Section 3.1 (see `README.md` and
`BoundedDepthRecursion.lean` for `(E2)`):
1. Lines 488–489: `LDI_k(n)` allows `k` descents (`≤ k + 1` distinct values per layer), whereas a
   pop stack of depth `k` allows `≤ k` distinct values (`LDI_{k-1}(n)` for `1 ≤ k`).
2. Lines 497–502 `(E1)`: omits `\prod_{i=1}^t`, allows `m_i = 0` (which contributes `0` since
   `WD_k(0, a) = ∅`, as proved in `printedE1WeakSum_eq_printedE1ProdSum`), and overcounts
   non-maximal splits when `a_{i+1} = 0` unless layer `i` is non-constant
   (`|WD_k(m_i, a_i)| - 1`).
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 1. Weakly decreasing words `WD_k(n, a)` of depth at most `k` -/

/-- Number of strict descents `w[i + 1] < w[i]` in a word `w : List ℕ`. -/
def strictDescentCount : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if b < a then 1 else 0) + strictDescentCount (b :: rest)

@[simp, grind =] theorem strictDescentCount_nil : strictDescentCount [] = 0 := rfl
@[simp, grind =] theorem strictDescentCount_singleton (a : ℕ) : strictDescentCount [a] = 0 := rfl

theorem strictDescentCount_cons_cons (a b : ℕ) (rest : List ℕ) :
    strictDescentCount (a :: b :: rest) =
      (if b < a then 1 else 0) + strictDescentCount (b :: rest) := rfl

/-- In any nonempty weakly decreasing word `w`, the number of distinct letters equals one plus its
number of strict descents. -/
theorem toFinset_card_eq_strictDescentCount_succ {w : List ℕ} (hne : w ≠ [])
    (hpw : w.Pairwise (· ≥ ·)) : w.toFinset.card = strictDescentCount w + 1 := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      have hba : b ≤ a := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      have iht := ih (by simp) (List.pairwise_cons.mp hpw).2
      rw [strictDescentCount_cons_cons]
      rcases lt_or_eq_of_le hba with hlt | rfl
      · have hnot : a ∉ (b :: rest).toFinset := by
          rw [List.mem_toFinset]
          intro ha
          rcases List.mem_cons.mp ha with rfl | har
          · exact lt_irrefl a hlt
          · have hle := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 a har
            omega
        rw [List.toFinset_cons, Finset.card_insert_of_notMem hnot, iht,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        omega
      · have hmem : b ∈ (b :: rest).toFinset := by simp
        rw [List.toFinset_cons, Finset.insert_eq_of_mem hmem, iht,
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl b), Nat.zero_add]

/-- The finset `WD_k(n, a)` of weakly decreasing words of length `n` in `ℕ` with first entry `a`
and at most `k` strict descents (equivalently at most `k + 1` distinct values). -/
def wdWords (k n a : ℕ) : Finset (List ℕ) :=
  (List.wordsOn (Finset.range (a + 1)) n).filter fun w ↦
    w.head? = some a ∧ w.Pairwise (· ≥ ·) ∧ w.toFinset.card ≤ k + 1

theorem wdWords_def (k n a : ℕ) :
    wdWords k n a = (List.wordsOn (Finset.range (a + 1)) n).filter fun w ↦
      w.head? = some a ∧ w.Pairwise (· ≥ ·) ∧ w.toFinset.card ≤ k + 1 := rfl

@[simp, grind =] theorem mem_wdWords {k n a : ℕ} {w : List ℕ} :
    w ∈ wdWords k n a ↔
      w.length = n ∧ w.head? = some a ∧ w.Pairwise (· ≥ ·) ∧ w.toFinset.card ≤ k + 1 := by
  simp only [wdWords, Finset.mem_filter, List.mem_wordsOn, Finset.mem_range]
  refine ⟨fun ⟨⟨hl, _⟩, hhd, hpw, hcard⟩ ↦ ⟨hl, hhd, hpw, hcard⟩,
    fun ⟨hl, hhd, hpw, hcard⟩ ↦ ⟨⟨hl, fun x hx ↦ ?_⟩, hhd, hpw, hcard⟩⟩
  cases w with
  | nil => simp at hhd
  | cons c rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    rcases List.mem_cons.mp hx with rfl | hxr
    · omega
    · have := (List.pairwise_cons.mp hpw).1 x hxr; omega

/-- Characterization of `wdWords k n a` directly via `strictDescentCount w ≤ k`. -/
theorem mem_wdWords_iff_descents {k n a : ℕ} {w : List ℕ} :
    w ∈ wdWords k n a ↔
      w.length = n ∧ w.head? = some a ∧ w.Pairwise (· ≥ ·) ∧ strictDescentCount w ≤ k := by
  rw [mem_wdWords]
  refine and_congr_right fun _ ↦ and_congr_right fun hhd ↦ and_congr_right fun hpw ↦ ?_
  have hne : w ≠ [] := by rintro rfl; simp at hhd
  rw [toFinset_card_eq_strictDescentCount_succ hne hpw]
  omega

@[simp] theorem wdWords_zero_length (k a : ℕ) : wdWords k 0 a = ∅ := by
  ext w
  simp only [mem_wdWords, Finset.notMem_empty, iff_false, not_and]
  intro hl hhd
  rw [List.length_eq_zero_iff] at hl; subst hl; simp at hhd

theorem replicate_mem_wdWords (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    List.replicate n a ∈ wdWords k n a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mem_wdWords]
  refine ⟨by simp, by rw [List.replicate_succ]; rfl,
    List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ by simp, ?_⟩
  have hsub : (List.replicate (m + 1) a).toFinset ⊆ {a} := fun x hx ↦ by
    rw [List.mem_toFinset] at hx
    exact Finset.mem_singleton.mpr (List.eq_of_mem_replicate hx)
  exact (Finset.card_le_card hsub).trans (by simp)

theorem mem_wdWords_eq_replicate_iff {k n a : ℕ} {w : List ℕ} (hw : w ∈ wdWords k n a) :
    w = List.replicate n a ↔ ∀ x ∈ w, a ≤ x := by
  obtain ⟨hl, hhd, hpw, _⟩ := mem_wdWords.mp hw
  refine ⟨fun h x hx ↦ by rw [h] at hx; rw [List.eq_of_mem_replicate hx], fun hge ↦ ?_⟩
  cases w with
  | nil => simp at hhd
  | cons c rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    refine List.ext_getElem (by simp [hl]) fun i hi _ ↦ ?_
    rw [List.getElem_replicate]
    have hmem : (c :: rest)[i] ∈ c :: rest := List.getElem_mem hi
    have hle : (c :: rest)[i] ≤ c := by
      rcases List.mem_cons.mp hmem with heq | hmr
      · exact heq.le
      · exact (List.pairwise_cons.mp hpw).1 _ hmr
    exact le_antisymm hle (hge _ hmem)

theorem getLast_lt_of_mem_wdWords_ne_replicate {k n a : ℕ} {w : List ℕ}
    (hw : w ∈ wdWords k n a) (hne_rep : w ≠ List.replicate n a) (hne : w ≠ []) :
    w.getLast hne < a := by
  obtain ⟨_, hhd, hpw, _⟩ := mem_wdWords.mp hw
  have hlast_le : ∀ x ∈ w, w.getLast hne ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hpos_len := List.length_pos_of_ne_nil hne
    have hlast_idx : w.getLast hne = w[w.length - 1]'(by omega) := List.getLast_eq_getElem hne
    rw [hlast_idx]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
    · exact (List.pairwise_iff_getElem.mp hpw) i (w.length - 1) hi _ hlt
    · simp [heq]
  have ha_mem : a ∈ w := by
    cases w with
    | nil => exact absurd rfl hne
    | cons c rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd; exact List.mem_cons_self
  have hle_a : w.getLast hne ≤ a := hlast_le a ha_mem
  refine lt_of_le_of_ne hle_a fun heq ↦ hne_rep ?_
  exact (mem_wdWords_eq_replicate_iff hw).mpr fun x hx ↦ heq ▸ hlast_le x hx

private lemma sum_range_choose_bottom (a j : ℕ) :
    (∑ b ∈ Finset.range a, b.choose j) = a.choose (j + 1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]

/-- For every `1 ≤ n` and all `k, a : ℕ`,
`|WD_k(n, a)| = 1 + ∑_{j=1}^k \binom{n - 1}{j} \binom{a}{j}`. -/
theorem card_wdWords (k n a : ℕ) (hn : 1 ≤ n) :
    (wdWords k n a).card = 1 + ∑ j ∈ Finset.Icc 1 k, (n - 1).choose j * a.choose j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing k a with
  | zero =>
    have heq : wdWords k 1 a = {[a]} := by
      ext w
      simp only [mem_wdWords, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hhd, _, _⟩
        rcases w with _ | ⟨x, _ | _⟩
        · simp at hlen
        · simp only [List.head?_cons, Option.some.injEq] at hhd; simp [hhd]
        · simp at hlen
      · rintro rfl; simp
    rw [heq, Finset.card_singleton, Nat.add_sub_cancel]
    have hzero : (∑ j ∈ Finset.Icc 1 k, Nat.choose 0 j * a.choose j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_Icc.mp hj).1, zero_mul]
    omega
  | succ m ihm =>
    cases k with
    | zero =>
      have heq : wdWords 0 (m + 2) a = {List.replicate (m + 2) a} := by
        ext w
        simp only [Finset.mem_singleton]
        refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ replicate_mem_wdWords 0 (by omega) a⟩
        obtain ⟨hl, hhd, hpw, hcard⟩ := mem_wdWords.mp hw
        have hne : w ≠ [] := by rintro rfl; simp at hl
        rw [toFinset_card_eq_strictDescentCount_succ hne hpw] at hcard
        have hdesc : strictDescentCount w = 0 := by omega
        apply (mem_wdWords_eq_replicate_iff hw).mpr
        clear hw hcard hl
        induction w with
        | nil => exact absurd rfl hne
        | cons c rest ihw =>
          simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
          cases rest with
          | nil => intro x hx; rw [List.mem_singleton.mp hx]
          | cons b r =>
            rw [strictDescentCount_cons_cons] at hdesc
            have hba : b ≤ c := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
            have hbc : b = c := by split_ifs at hdesc <;> omega
            subst hbc
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact le_rfl
            · exact ihw rfl (List.pairwise_cons.mp hpw).2 (by simp) (by omega) x hxr
      rw [heq, Finset.card_singleton]; simp
    | succ k =>
      let S := wdWords (k + 1) (m + 2) a
      let S_eq := S.filter fun w ↦ w.getD 1 0 = a
      let S_lt := S.filter fun w ↦ w.getD 1 0 ≠ a
      have hsplit : S.card = S_eq.card + S_lt.card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hSeq : S_eq.card = (wdWords (k + 1) (m + 1) a).card := by
        refine Finset.card_nbij' List.tail (fun u ↦ a :: u)
          (fun w hw ↦ ?_) (fun u hu ↦ ?_) (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
        · obtain ⟨hwS, hd1⟩ := Finset.mem_filter.mp hw
          obtain ⟨hl, hhd, hpw, hcard⟩ := mem_wdWords.mp hwS
          rcases w with _ | ⟨c, _ | ⟨b, r⟩⟩
          · simp at hl
          · simp at hl
          · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            simp only [List.getD_cons_succ, List.getD_cons_zero] at hd1; subst hd1
            have htf : (b :: b :: r).toFinset = (b :: r).toFinset := by ext z; simp
            exact mem_wdWords.mpr ⟨by simpa using hl, rfl, (List.pairwise_cons.mp hpw).2,
              htf ▸ hcard⟩
        · obtain ⟨hl, hhd, hpw, hcard⟩ := mem_wdWords.mp hu
          rcases u with _ | ⟨c, r⟩
          · simp at hl
          · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            have htf : (c :: c :: r).toFinset = (c :: r).toFinset := by ext z; simp
            refine Finset.mem_filter.mpr ⟨mem_wdWords.mpr ⟨by simp [hl], rfl,
              List.pairwise_cons.mpr ⟨fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hzr
                · exact le_rfl
                · exact (List.pairwise_cons.mp hpw).1 z hzr, hpw⟩, htf.symm ▸ hcard⟩, rfl⟩
        · obtain ⟨hwS, _⟩ := Finset.mem_filter.mp hw
          obtain ⟨hl, hhd, _, _⟩ := mem_wdWords.mp hwS
          rcases w with _ | ⟨c, r⟩
          · simp at hl
          · simp only [List.head?_cons, Option.some.injEq] at hhd; simp [hhd]
      have hSlt_eq : S_lt = (Finset.range a).biUnion fun b ↦
          (wdWords k (m + 1) b).image (a :: ·) := by
        ext w
        simp only [S_lt, S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_image]
        constructor
        · rintro ⟨hwS, hne_a⟩
          obtain ⟨hl, hhd, hpw, hcard⟩ := mem_wdWords.mp hwS
          rcases w with _ | ⟨c, _ | ⟨b, r⟩⟩
          · simp at hl
          · simp at hl
          · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            simp only [List.getD_cons_succ, List.getD_cons_zero] at hne_a
            have hba : b < c := lt_of_le_of_ne ((List.pairwise_cons.mp hpw).1 b List.mem_cons_self)
              hne_a
            have hnot : c ∉ (b :: r).toFinset := by
              rw [List.mem_toFinset]
              intro hc
              rcases List.mem_cons.mp hc with rfl | hcr
              · exact lt_irrefl c hba
              · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c hcr; omega
            rw [List.toFinset_cons, Finset.card_insert_of_notMem hnot] at hcard
            exact ⟨b, hba, b :: r, mem_wdWords.mpr
              ⟨by simpa using hl, rfl, (List.pairwise_cons.mp hpw).2, by omega⟩, rfl⟩
        · rintro ⟨b, hba, u, hu, rfl⟩
          obtain ⟨hl, hhd, hpw, hcard⟩ := mem_wdWords.mp hu
          rcases u with _ | ⟨c, r⟩
          · simp at hl
          · simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
            have hnot : a ∉ (c :: r).toFinset := by
              rw [List.mem_toFinset]
              intro ha
              rcases List.mem_cons.mp ha with rfl | har
              · exact lt_irrefl a hba
              · have := (List.pairwise_cons.mp hpw).1 a har; omega
            refine ⟨mem_wdWords.mpr ⟨by simp [hl], rfl,
              List.pairwise_cons.mpr ⟨fun z hz ↦ by
                rcases List.mem_cons.mp hz with rfl | hzr
                · exact hba.le
                · exact ((List.pairwise_cons.mp hpw).1 z hzr).trans hba.le, hpw⟩, ?_⟩, ne_of_lt hba⟩
            rw [List.toFinset_cons, Finset.card_insert_of_notMem hnot]; omega
      have hSlt : S_lt.card = ∑ b ∈ Finset.range a, (wdWords k (m + 1) b).card := by
        rw [hSlt_eq, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun b _ ↦
            Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
        · intro b₁ _ b₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro w hw₁ hw₂; simp only [Finset.mem_image] at hw₁ hw₂
          rcases hw₁ with ⟨u₁, hu₁, rfl⟩; rcases hw₂ with ⟨u₂, hu₂, heq⟩
          have hu_eq : u₁ = u₂ := (List.cons.inj heq).2.symm; subst hu_eq
          have hh₁ := (mem_wdWords.mp hu₁).2.1
          have hh₂ := (mem_wdWords.mp hu₂).2.1
          exact hne (Option.some.inj (hh₁.symm.trans hh₂))
      change S.card = _
      rw [hsplit, hSeq, hSlt, ihm (k + 1) a]
      have hsum_ih : (∑ b ∈ Finset.range a, (wdWords k (m + 1) b).card) =
          a + ∑ j ∈ Finset.Icc 1 k, m.choose j * a.choose (j + 1) := by
        have hcongr : (∑ b ∈ Finset.range a, (wdWords k (m + 1) b).card) =
            ∑ b ∈ Finset.range a, (1 + ∑ j ∈ Finset.Icc 1 k, m.choose j * b.choose j) :=
          Finset.sum_congr rfl fun b _ ↦ ihm k b
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum, sum_range_choose_bottom]
      rw [hsum_ih, Nat.add_sub_cancel]
      have hshift : (∑ j ∈ Finset.Icc 1 k, m.choose j * a.choose (j + 1)) =
          ∑ j ∈ Finset.Icc 2 (k + 1), m.choose (j - 1) * a.choose j := by
        refine Finset.sum_nbij' (· + 1) (· - 1)
          (fun j hj ↦ by have := Finset.mem_Icc.mp hj; rw [Finset.mem_Icc]; omega)
          (fun j hj ↦ by have := Finset.mem_Icc.mp hj; rw [Finset.mem_Icc]; omega)
          (fun _ _ ↦ by omega)
          (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega)
          (fun _ _ ↦ by simp)
      rw [hshift]
      have hsplit_icc : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit_icc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.choose_one_right, show m + 2 - 1 = m + 1 by omega]
      have hcomb : (∑ x ∈ Finset.Icc 2 (k + 1), m.choose x * a.choose x) +
          (∑ x ∈ Finset.Icc 2 (k + 1), m.choose (x - 1) * a.choose x) =
          ∑ x ∈ Finset.Icc 2 (k + 1), (m + 1).choose x * a.choose x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx2 := (Finset.mem_Icc.mp hx).1
        obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        rw [Nat.add_sub_cancel, ← add_mul, add_comm (m.choose (y + 1)), ← Nat.choose_succ_succ]
      rw [← hcomb]; ring

/-! ### 2. Layered weakly decreasing words and `LDI_k(n)` -/

/-- A word `w : List ℕ` is a layered weakly decreasing word of depth at most `k` when `w` splits
into nonempty factors `w_1, ..., w_t` with `w_i ∈ WD_k(m_i, a_i)` and `min(w_{i+1}) ≥ max(w_i)`
(i.e. `∀ x ∈ w_i, ∀ y ∈ w_{i+1}, x ≤ y`). -/
def IsLayeredDepthWord (k : ℕ) (w : List ℕ) : Prop :=
  ∃ L : List (List ℕ), L.flatten = w ∧
    (∀ τ ∈ L, ∃ m a, 1 ≤ m ∧ τ ∈ wdWords k m a) ∧
    L.IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁, ∀ y ∈ τ₂, x ≤ y

theorem isLayeredDepthWord_def (k : ℕ) (w : List ℕ) :
    IsLayeredDepthWord k w ↔
      ∃ L : List (List ℕ), L.flatten = w ∧
        (∀ τ ∈ L, ∃ m a, 1 ≤ m ∧ τ ∈ wdWords k m a) ∧
        L.IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁, ∀ y ∈ τ₂, x ≤ y := Iff.rfl

private lemma exists_adj_not_isChain {γ : Type*} {R : γ → γ → Prop} {L : List γ}
    (h : ¬ L.IsChain R) : ∃ p s : List γ, ∃ a b : γ, L = p ++ a :: b :: s ∧ ¬ R a b := by
  induction L with
  | nil => exact absurd .nil h
  | cons a t ih =>
    cases t with
    | nil => exact absurd (List.isChain_singleton a) h
    | cons b s =>
      rw [List.isChain_cons_cons, not_and] at h
      by_cases hab : R a b
      · obtain ⟨p, s', x, y, hL, hxy⟩ := ih (h hab)
        exact ⟨a :: p, s', x, y, by simp [hL], hxy⟩
      · exact ⟨[], s, a, b, rfl, hab⟩

private lemma isChain_forall_le_flatten {τ₀ : List ℕ} {R : List (List ℕ)}
    (hne : ∀ σ ∈ R, σ ≠ [])
    (hch : (τ₀ :: R).IsChain fun u v ↦ ∀ x ∈ u, ∀ y ∈ v, x ≤ y) :
    ∀ x ∈ τ₀, ∀ y ∈ R.flatten, x ≤ y := by
  induction R generalizing τ₀ with
  | nil => simp
  | cons τ₁ R' ih =>
    rw [List.isChain_cons_cons] at hch
    intro x hx y hy
    rcases List.mem_append.mp hy with hy₁ | hyR
    · exact hch.1 x hx y hy₁
    · obtain ⟨z, hz₁⟩ := List.exists_mem_of_ne_nil τ₁ (hne τ₁ List.mem_cons_self)
      exact (hch.1 x hx z hz₁).trans
        (ih (fun σ hσ ↦ hne σ (List.mem_cons_of_mem _ hσ)) hch.2 z hz₁ y hyR)

private lemma wordLayers_isChain_le_of_isLayeredWord {w : List ℕ} (hlw : IsLayeredWord w) :
    (wordLayers w).IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁, ∀ y ∈ τ₂, x ≤ y := by
  have hch := isLayeredWord_iff.mp hlw
  have hmem : ∀ τ ∈ wordLayers w, τ ≠ [] ∧ τ.Pairwise (· ≥ ·) := fun τ hτ ↦
    ⟨mem_wordLayers_nonempty hτ, mem_wordLayers_pairwise_ge hτ⟩
  generalize wordLayers w = L at hch hmem
  induction L with
  | nil => exact .nil
  | cons τ₁ L' ih =>
    cases L' with
    | nil => exact List.isChain_singleton τ₁
    | cons τ₂ L'' =>
      rw [List.isChain_cons_cons] at hch ⊢
      obtain ⟨hne₁, hpw₁⟩ := hmem τ₁ List.mem_cons_self
      obtain ⟨hne₂, hpw₂⟩ := hmem τ₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨fun x hx y hy ↦ ?_, ih hch.2 fun σ hσ ↦ hmem σ (List.mem_cons_of_mem _ hσ)⟩
      rcases List.exists_cons_of_ne_nil hne₁ with ⟨a₁, r₁, rfl⟩
      have hxa₁ : x ≤ a₁ :=
        (List.mem_cons.mp hx).elim (fun h ↦ h.le) ((List.pairwise_cons.mp hpw₁).1 x)
      have hb₂y : τ₂.getLast hne₂ ≤ y := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        rw [List.getLast_eq_getElem hne₂]
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
        · exact (List.pairwise_iff_getElem.mp hpw₂) i (τ₂.length - 1) hi _ hlt
        · simp [heq]
      exact hxa₁.trans ((hch.1 a₁ rfl (τ₂.getLast hne₂)
        (List.getLast?_eq_some_getLast hne₂)).trans hb₂y)

/-- Canonical characterization of `IsLayeredDepthWord k w` in terms of `IsLayeredWord w` and the
maximal weakly decreasing runs `wordLayers w`. -/
theorem isLayeredDepthWord_iff_wordLayers {k : ℕ} {w : List ℕ} :
    IsLayeredDepthWord k w ↔
      IsLayeredWord w ∧ ∀ τ ∈ wordLayers w, τ.toFinset.card ≤ k + 1 := by
  constructor
  · rintro ⟨L, hflat, hwd, hchain⟩
    have hnorm : ∀ (M : List (List ℕ)),
        (∀ τ ∈ M, ∃ m a, 1 ≤ m ∧ τ ∈ wdWords k m a) →
        M.IsChain (fun τ₁ τ₂ ↦ ∀ x ∈ τ₁, ∀ y ∈ τ₂, x ≤ y) →
        IsLayeredWord M.flatten ∧ ∀ τ ∈ wordLayers M.flatten, τ.toFinset.card ≤ k + 1 := by
      intro M
      induction hlen_M : M.length using Nat.strongRecOn generalizing M with
      | ind len ih =>
        subst hlen_M
        intro hM hchM
        by_cases hmax : M.IsChain (fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y)
        · have hruns : ∀ τ ∈ M, τ ≠ [] ∧ τ.Pairwise (· ≥ ·) := fun τ hτ ↦ by
            obtain ⟨m, a, hm, hmem⟩ := hM τ hτ
            obtain ⟨hl, _, hpw, _⟩ := mem_wdWords.mp hmem
            exact ⟨by rintro rfl; simp at hl; omega, hpw⟩
          have heq := wordLayers_eq_of_decomp rfl hruns hmax
          refine ⟨isLayeredWord_iff.mpr ?_, fun τ hτ ↦ ?_⟩
          · rw [← heq]
            exact hchM.imp fun τ₁ τ₂ hle x hx y hy ↦
              hle x (List.mem_of_mem_head? hx) y (List.mem_of_mem_getLast? hy)
          · rw [← heq] at hτ
            obtain ⟨_, _, _, hmem⟩ := hM τ hτ
            exact (mem_wdWords.mp hmem).2.2.2
        · obtain ⟨pfx, sfx, τ₁, τ₂, hM_eq, hnot_lt⟩ := exists_adj_not_isChain hmax
          obtain ⟨m₁, a₁, hm₁, hτ₁⟩ := hM τ₁ (by simp [hM_eq])
          obtain ⟨m₂, a₂, hm₂, hτ₂⟩ := hM τ₂ (by simp [hM_eq])
          obtain ⟨hl₁, hhd₁, hpw₁, _⟩ := mem_wdWords.mp hτ₁
          obtain ⟨hl₂, hhd₂, hpw₂, _⟩ := mem_wdWords.mp hτ₂
          have hne₁ : τ₁ ≠ [] := by rintro rfl; simp at hl₁; omega
          have hne₂ : τ₂ ≠ [] := by rintro rfl; simp at hl₂; omega
          have hpair_le : ∀ x ∈ τ₁, ∀ y ∈ τ₂, x ≤ y := by
            rw [hM_eq, List.isChain_append] at hchM
            exact (List.isChain_cons_cons.mp hchM.2.1).1
          have ha₂_mem : a₂ ∈ τ₂ := List.mem_of_mem_head? hhd₂
          have hlast_mem : τ₁.getLast hne₁ ∈ τ₁ := List.getLast_mem hne₁
          have hlast_eq : τ₁.getLast hne₁ = a₂ := by
            have hle := hpair_le (τ₁.getLast hne₁) hlast_mem a₂ ha₂_mem
            by_contra hne_eq
            apply hnot_lt
            intro x hx y hy
            rw [List.getLast?_eq_some_getLast hne₁, Option.mem_def, Option.some.injEq] at hx
            rw [hhd₂, Option.mem_def, Option.some.injEq] at hy
            subst hx hy; exact lt_of_le_of_ne hle hne_eq
          have hconst₁ : ∀ x ∈ τ₁, x = a₂ := fun x hx ↦ by
            have hle : x ≤ a₂ := hpair_le x hx a₂ ha₂_mem
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
            have hge : a₂ ≤ τ₁[i] := by
              rw [← hlast_eq, List.getLast_eq_getElem hne₁]
              rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
              · exact (List.pairwise_iff_getElem.mp hpw₁) i (τ₁.length - 1) hi _ hlt
              · simp [heq]
            omega
          have hconst₂ : ∀ y ∈ τ₂, y = a₂ := fun y hy ↦ by
            have hge : a₂ ≤ y := hlast_eq ▸ hpair_le (τ₁.getLast hne₁) hlast_mem y hy
            have hle : y ≤ a₂ := by
              cases τ₂ with
              | nil => exact absurd rfl hne₂
              | cons c₂ r₂ =>
                simp only [List.head?_cons, Option.some.injEq] at hhd₂; subst hhd₂
                rcases List.mem_cons.mp hy with rfl | hyr
                · exact le_rfl
                · exact (List.pairwise_cons.mp hpw₂).1 y hyr
            omega
          have hrep : τ₁ ++ τ₂ = List.replicate (m₁ + m₂) a₂ :=
            List.ext_getElem (by simp [hl₁, hl₂]) fun i hi _ ↦ by
              rw [List.getElem_replicate]
              rcases List.mem_append.mp (List.getElem_mem hi) with h₁ | h₂
              · exact hconst₁ _ h₁
              · exact hconst₂ _ h₂
          let M' := pfx ++ (τ₁ ++ τ₂) :: sfx
          have hflat_eq : M'.flatten = M.flatten := by
            simp [M', hM_eq, List.flatten_append, List.append_assoc]
          have hlen_lt : M'.length < M.length := by simp [M', hM_eq]
          have hM'_wd : ∀ τ ∈ M', ∃ m a, 1 ≤ m ∧ τ ∈ wdWords k m a := fun τ hτ ↦ by
            rcases List.mem_append.mp hτ with hp | hs
            · exact hM τ (by rw [hM_eq]; exact List.mem_append_left _ hp)
            · rcases List.mem_cons.mp hs with rfl | hs'
              · exact ⟨m₁ + m₂, a₂, by omega, hrep ▸ replicate_mem_wdWords k (by omega) a₂⟩
              · exact hM τ (by
                  rw [hM_eq]
                  exact List.mem_append_right _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ hs')))
          have hM'_ch : M'.IsChain (fun u v ↦ ∀ x ∈ u, ∀ y ∈ v, x ≤ y) := by
            rw [hM_eq, List.isChain_append] at hchM
            rcases hchM with ⟨hch_p, hch_mid, hlink⟩
            rw [List.isChain_cons_cons] at hch_mid
            refine List.isChain_append.mpr ⟨hch_p, ?_, fun u hu v hv ↦ ?_⟩
            · cases sfx with
              | nil => exact List.isChain_singleton _
              | cons τ₃ sfx' =>
                rw [List.isChain_cons_cons] at hch_mid ⊢
                refine ⟨fun x hx y hy ↦ ?_, hch_mid.2.2⟩
                have hxa : x = a₂ := by
                  rcases List.mem_append.mp hx with h₁ | h₂
                  · exact hconst₁ x h₁
                  · exact hconst₂ x h₂
                rw [hxa]
                exact hch_mid.2.1 a₂ ha₂_mem y hy
            · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
              subst hv
              intro x hx y hy
              have hya : y = a₂ := by
                rcases List.mem_append.mp hy with h₁ | h₂
                · exact hconst₁ y h₁
                · exact hconst₂ y h₂
              rw [hya]
              exact hlink u hu τ₁ rfl x hx (τ₁.getLast hne₁) hlast_mem |>.trans hlast_eq.le
          rw [← hflat_eq]
          exact ih M'.length hlen_lt M' rfl hM'_wd hM'_ch
    rw [← hflat]
    exact hnorm L hwd hchain
  · rintro ⟨hlw, hcards⟩
    refine ⟨wordLayers w, wordLayers_flatten w, fun τ hτ ↦ ?_,
      wordLayers_isChain_le_of_isLayeredWord hlw⟩
    rcases List.exists_cons_of_ne_nil (mem_wordLayers_nonempty hτ) with ⟨a, r, rfl⟩
    exact ⟨(a :: r).length, a, by simp,
      mem_wdWords.mpr ⟨rfl, rfl, mem_wordLayers_pairwise_ge hτ, hcards (a :: r) hτ⟩⟩

instance instDecidablePredIsLayeredDepthWord (k : ℕ) :
    DecidablePred (IsLayeredDepthWord k) :=
  fun w ↦ decidable_of_iff
    (IsLayeredWord w ∧ ∀ τ ∈ wordLayers w, τ.toFinset.card ≤ k + 1)
    isLayeredDepthWord_iff_wordLayers.symm

/-- For any factor decomposition `L` of a word into nonempty weakly decreasing factors,
`IsInversionSeq L.flatten` holds if and only if each factor's maximum (first) entry is at most the
sum of the lengths of the preceding factors (`max(w_i) ≤ ∑_{j < i} m_j`). -/
theorem isInversionSeq_flatten_iff_head_le_prefix_sum {L : List (List ℕ)}
    (hruns : ∀ τ ∈ L, τ ≠ [] ∧ τ.Pairwise (· ≥ ·)) :
    IsInversionSeq L.flatten ↔
      ∀ (i : ℕ) (hi : i < L.length), L[i].headD 0 ≤ ((L.take i).map List.length).sum := by
  have haux : ∀ (M : List (List ℕ)) (off : ℕ),
      (∀ τ ∈ M, τ ≠ [] ∧ τ.Pairwise (· ≥ ·)) →
      ((∀ (j : ℕ) (hj : j < M.flatten.length), M.flatten[j] ≤ off + j) ↔
        ∀ (i : ℕ) (hi : i < M.length),
          M[i].headD 0 ≤ off + ((M.take i).map List.length).sum) := by
    intro M
    induction M with
    | nil => intro off _; simp
    | cons τ M' ih =>
      intro off hM
      obtain ⟨hne, hpw⟩ := hM τ List.mem_cons_self
      rcases List.exists_cons_of_ne_nil hne with ⟨a, r, rfl⟩
      have ih' := ih (off + (a :: r).length) fun σ hσ ↦ hM σ (List.mem_cons_of_mem _ hσ)
      simp only [List.flatten_cons]
      constructor
      · intro hall i hi
        rcases i with _ | i'
        · simpa using hall 0 (by simp)
        · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          have htail : ∀ (j : ℕ) (hj : j < M'.flatten.length),
              M'.flatten[j] ≤ off + (a :: r).length + j := fun j hj ↦ by
            have hidx : (a :: r).length + j < ((a :: r) ++ M'.flatten).length := by
              rw [List.length_append]; omega
            have hval := hall ((a :: r).length + j) hidx
            rw [List.getElem_append_right (by omega)] at hval
            simp only [Nat.add_sub_cancel_left] at hval
            simpa [Nat.add_assoc] using hval
          have hres := ih'.mp htail i' hi
          simpa [List.take_succ_cons, Nat.add_assoc] using hres
      · intro hheads j hj
        simp only [List.length_append] at hj
        rcases lt_or_ge j (a :: r).length with hj_left | hj_right
        · rw [List.getElem_append_left hj_left]
          have ha_off : a ≤ off := by
            have hh0 := hheads 0 (by simp)
            simpa using hh0
          have hle_a : (a :: r)[j] ≤ a := by
            rcases j with _ | j'
            · exact le_rfl
            · exact (List.pairwise_cons.mp hpw).1 _ (List.getElem_mem (by simpa using hj_left))
          omega
        · rw [List.getElem_append_right hj_right]
          have htail := ih'.mpr fun i' hi' ↦ by
            have hh := hheads (i' + 1) (by simp [hi'])
            simpa [List.take_succ_cons, Nat.add_assoc] using hh
          have hres := htail (j - (a :: r).length) (by omega)
          omega
  simpa [isInversionSeq_iff_getElem] using haux L 0 hruns

/-- The finset `LDI_k(n)` of layered weakly decreasing inversion sequences of depth at most `k` and
length `n`. -/
def ldiSeqs (k n : ℕ) : Finset (List ℕ) :=
  (inversionSeqs n).filter (IsLayeredDepthWord k)

theorem ldiSeqs_def (k n : ℕ) :
    ldiSeqs k n = (inversionSeqs n).filter (IsLayeredDepthWord k) := rfl

@[simp, grind =] theorem mem_ldiSeqs {k n : ℕ} {w : List ℕ} :
    w ∈ ldiSeqs k n ↔ w.length = n ∧ IsInversionSeq w ∧ IsLayeredDepthWord k w := by
  simp [ldiSeqs, and_assoc]

/-! ### 3. Depth-`k` pop-stack correspondence (Statement discrepancy 1: disproof & repair) -/

/-- Concrete counterexample `[0, 1, 0] ∈ LDI_1(3)` (`w_1 = [0] ∈ WD_1(1, 0)` and
`w_2 = [1, 0] ∈ WD_1(2, 1)`). -/
theorem ldiSeqs_one_three_counterexample_mem : [0, 1, 0] ∈ ldiSeqs 1 3 := by decide

/-- `[0, 1, 0]` contains `10` and is therefore not sortable by a pop stack of depth `1`. -/
theorem ldiSeqs_one_three_counterexample_not_depthPopStack :
    ¬ IsDepthPopStackSortableWord 1 [0, 1, 0] := by decide

/-- Exact cardinality `|LDI_1(3)| = 6` (all `6` inversion sequences of length `3`). -/
theorem card_ldiSeqs_one_three : (ldiSeqs 1 3).card = 6 := by decide

/-- Disproof of the unshifted statement at `k = 1, n = 3`: `LDI_1(3)` strictly contains the
depth-`1` pop-stack sortable inversion sequences of length `3`. -/
theorem ldiSeqs_ne_depthPopStackSortable :
    ldiSeqs 1 3 ≠ (inversionSeqs 3).filter (IsDepthPopStackSortableWord 1) := by
  intro heq
  exact ldiSeqs_one_three_counterexample_not_depthPopStack
    (Finset.mem_filter.mp (heq ▸ ldiSeqs_one_three_counterexample_mem)).2

/-- Quantitative disproof at `k = 1, n = 3`: `|LDI_1(3)| = 6 ≠ 5 = C_3`. -/
theorem card_ldiSeqs_one_three_ne_catalan : (ldiSeqs 1 3).card ≠ catalan 3 := by
  rw [card_ldiSeqs_one_three, ← card_depthOnePopStackInvSeqs_eq_catalan]
  decide

private lemma sublist_single_layer_of_strictAnti {L : List (List ℕ)}
    (hne : ∀ τ ∈ L, τ ≠ [])
    (hch : L.IsChain fun τ₁ τ₂ ↦ ∀ x ∈ τ₁, ∀ y ∈ τ₂, x ≤ y)
    {u : List ℕ} (hsub : u <+ L.flatten) (hpw : u.Pairwise (· > ·)) :
    u = [] ∨ ∃ τ ∈ L, u <+ τ := by
  induction L generalizing u with
  | nil => exact Or.inl (List.eq_nil_of_sublist_nil hsub)
  | cons τ₀ L' ih =>
    rw [List.flatten_cons] at hsub
    obtain ⟨u₁, u₂, rfl, hsub₁, hsub₂⟩ := List.sublist_append_iff.mp hsub
    cases u₁ with
    | nil =>
      rw [List.nil_append]
      rcases ih (fun σ hσ ↦ hne σ (List.mem_cons_of_mem _ hσ))
        (by cases L' with | nil => exact .nil | cons _ _ => exact (List.isChain_cons_cons.mp hch).2)
        hsub₂ (by simpa using hpw) with rfl | ⟨τ, hτ, hs⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨τ, List.mem_cons_of_mem _ hτ, hs⟩
    | cons a r₁ =>
      cases u₂ with
      | nil =>
        rw [List.append_nil]
        exact Or.inr ⟨τ₀, List.mem_cons_self, hsub₁⟩
      | cons b r₂ =>
        have ha : a ∈ τ₀ := hsub₁.subset List.mem_cons_self
        have hb : b ∈ L'.flatten := hsub₂.subset List.mem_cons_self
        have hab_le : a ≤ b :=
          isChain_forall_le_flatten (fun σ hσ ↦ hne σ (List.mem_cons_of_mem _ hσ)) hch a ha b hb
        have hab_gt : b < a :=
          (List.pairwise_append.mp hpw).2.2 a List.mem_cons_self b List.mem_cons_self
        omega

/-- Sharp repaired correspondence: for every `n : ℕ` and `1 ≤ k`, the inversion sequences of
length `n` sortable by a pop stack of depth `k` are precisely `LDI_{k - 1}(n)`. -/
theorem filter_isDepthPopStackSortableWord_eq_ldiSeqs_pred (n k : ℕ) (hk : 1 ≤ k) :
    (inversionSeqs n).filter (IsDepthPopStackSortableWord k) = ldiSeqs (k - 1) n := by
  ext e
  simp only [Finset.mem_filter, mem_inversionSeqs, mem_ldiSeqs, isLayeredDepthWord_iff_wordLayers,
    Nat.sub_add_cancel hk]
  refine ⟨fun ⟨⟨hl, his⟩, hps⟩ ↦ ?_, fun ⟨hl, his, hlw, hcards⟩ ↦ ⟨⟨hl, his⟩, ?_⟩⟩
  · obtain ⟨h120, h201, h1010, hdec⟩ := isDepthPopStackSortableWord_iff_avoids.mp hps
    have hlw : IsLayeredWord e := isLayeredWord_iff_avoids.mpr ⟨h120, h201, h1010⟩
    refine ⟨hl, his, hlw, fun τ hτ ↦ ?_⟩
    by_contra hgt
    have htf : τ.toFinset = τ.dedup.toFinset := by ext z; simp
    have hge : k + 1 ≤ τ.dedup.length := by
      have hc : τ.toFinset.card = τ.dedup.length := by
        rw [htf, List.toFinset_card_of_nodup (List.nodup_dedup τ)]
      omega
    let d := τ.dedup.take (k + 1)
    have hd_len : d.length = k + 1 := List.length_take_of_le hge
    have hτ_sub_e : τ <+ e := by
      obtain ⟨p, s, hsplit⟩ := List.append_of_mem hτ
      have hfl := wordLayers_flatten e
      rw [hsplit, List.flatten_append, List.flatten_cons] at hfl
      rw [← hfl]
      exact (List.sublist_append_left τ s.flatten).trans
        (List.sublist_append_right p.flatten (τ ++ s.flatten))
    have hd_sub_e : d <+ e :=
      (List.take_sublist (k + 1) _).trans ((List.dedup_sublist τ).trans hτ_sub_e)
    have hτ_gt : τ.dedup.Pairwise (· > ·) :=
      List.Pairwise.imp₂ (fun _ _ hne hge' ↦ lt_of_le_of_ne hge' hne.symm)
        (List.nodup_dedup τ) ((mem_wordLayers_pairwise_ge hτ).sublist (List.dedup_sublist τ))
    have hd_gt : d.Pairwise (· > ·) := hτ_gt.sublist (List.take_sublist (k + 1) _)
    apply hdec
    rw [wordContains_iff_sublist_or_indices]
    refine ⟨d, hd_sub_e, hd_len.trans (length_decPat k).symm, fun i j ↦ ?_⟩
    have hi : i.1 < k + 1 := by simpa using i.isLt
    have hj : j.1 < k + 1 := by simpa using j.isLt
    have hd_anti : StrictAnti (fun r : Fin (k + 1) ↦ d[r.1]'(by rw [hd_len]; exact r.isLt)) :=
      fun r s hrs ↦ (List.pairwise_iff_getElem.mp hd_gt) r.1 s.1
        (by rw [hd_len]; exact r.isLt) (by rw [hd_len]; exact s.isLt) hrs
    change d[(⟨i.1, hi⟩ : Fin (k + 1)).1] < d[(⟨j.1, hj⟩ : Fin (k + 1)).1] ↔ _
    rw [hd_anti.lt_iff_gt]
    simp only [decPat_def, List.getElem_reverse, List.length_range, List.getElem_range, Fin.lt_def]
    omega
  · obtain ⟨h120, h201, h1010⟩ := isLayeredWord_iff_avoids.mp hlw
    refine isDepthPopStackSortableWord_iff_avoids.mpr ⟨h120, h201, h1010, fun hc ↦ ?_⟩
    rw [wordContains_iff_sublist_or_indices] at hc
    rcases hc with ⟨u, hu_sub, hlen, hord⟩
    have hu_len : u.length = k + 1 := hlen.trans (length_decPat k)
    have hu_pw : u.Pairwise (· > ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hlen_p : (decPat k).length = k + 1 := length_decPat k
      exact (hord ⟨j, by omega⟩ ⟨i, by omega⟩).mpr (by
        simp only [decPat_def, List.getElem_reverse, List.length_range, List.getElem_range]
        omega)
    have hch_all : (wordLayers e).IsChain (fun τ₁ τ₂ ↦ ∀ x ∈ τ₁, ∀ y ∈ τ₂, x ≤ y) :=
      wordLayers_isChain_le_of_isLayeredWord hlw
    rw [← wordLayers_flatten e] at hu_sub
    rcases sublist_single_layer_of_strictAnti (fun _ hτ ↦ mem_wordLayers_nonempty hτ)
      hch_all hu_sub hu_pw with rfl | ⟨τ, hτ, hu_τ⟩
    · simp at hu_len
    · have hu_nodup : u.Nodup := hu_pw.imp ne_of_gt
      have hsub_fs : u.toFinset ⊆ τ.toFinset := fun z hz ↦
        List.mem_toFinset.mpr (hu_τ.subset (List.mem_toFinset.mp hz))
      have hcard_u : u.toFinset.card = k + 1 := by
        rw [List.toFinset_card_of_nodup hu_nodup, hu_len]
      have hle_k := (Finset.card_le_card hsub_fs).trans (hcards τ hτ)
      omega

/-! ### 4. Composition formula `(E1)` (Statement discrepancy 2: disproof & repair) -/

/-- Structural-fuel enumeration of positive compositions of `n` of length at most `fuel`. -/
def posCompositionsAux : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | 0, _ + 1 => ∅
  | fuel + 1, n + 1 =>
    (Finset.Icc 1 (n + 1)).biUnion fun m ↦
      (posCompositionsAux fuel (n + 1 - m)).image (m :: ·)

/-- Positive compositions `m_1 + ... + m_t = n` with each part `1 ≤ m_i`. -/
def posCompositions (n : ℕ) : Finset (List ℕ) :=
  posCompositionsAux n n

private lemma mem_posCompositionsAux {fuel n : ℕ} {ms : List ℕ} :
    ms ∈ posCompositionsAux fuel n ↔
      ms.length ≤ fuel ∧ ms.sum = n ∧ ∀ m ∈ ms, 1 ≤ m := by
  induction fuel generalizing n ms with
  | zero =>
    rcases n with _ | n
    · simp only [posCompositionsAux, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
      exact ⟨fun h ↦ ⟨h, by simp [h], by simp [h]⟩, fun ⟨h, _, _⟩ ↦ h⟩
    · simp only [posCompositionsAux, Finset.notMem_empty, Nat.le_zero, List.length_eq_zero_iff,
        false_iff, not_and]
      rintro rfl hs; simp at hs
  | succ fuel ih =>
    rcases n with _ | n
    · simp only [posCompositionsAux, Finset.mem_singleton]
      refine ⟨fun h ↦ by simp [h], fun ⟨_, hs, hpos⟩ ↦ ?_⟩
      cases ms with
      | nil => rfl
      | cons m r => have := hpos m List.mem_cons_self; simp at hs; omega
    · cases ms with
      | nil => simp [posCompositionsAux]
      | cons m r =>
        simp only [posCompositionsAux, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
          List.length_cons, Nat.add_le_add_iff_right, List.sum_cons, List.mem_cons,
          forall_eq_or_imp]
        constructor
        · rintro ⟨m', ⟨hm1, hmn⟩, r', hr', heq⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          obtain ⟨hl, hs, hpr⟩ := ih.mp hr'
          exact ⟨hl, by omega, hm1, hpr⟩
        · rintro ⟨hl, hs, hm1, hpr⟩
          exact ⟨m, ⟨hm1, by omega⟩, r, ih.mpr ⟨hl, by omega, hpr⟩, rfl⟩

@[simp, grind =] theorem mem_posCompositions {n : ℕ} {ms : List ℕ} :
    ms ∈ posCompositions n ↔ ms.sum = n ∧ ∀ m ∈ ms, 1 ≤ m := by
  rw [posCompositions, mem_posCompositionsAux]
  refine ⟨fun ⟨_, hs, hp⟩ ↦ ⟨hs, hp⟩, fun ⟨hs, hp⟩ ↦ ⟨?_, hs, hp⟩⟩
  have hle_sum : ∀ L : List ℕ, (∀ m ∈ L, 1 ≤ m) → L.length ≤ L.sum := by
    intro L; induction L with
    | nil => simp
    | cons x R ihr =>
      intro hR
      have hx := hR x List.mem_cons_self
      have htl := ihr fun y hy ↦ hR y (List.mem_cons_of_mem _ hy)
      simp; omega
  exact hs ▸ hle_sum ms hp

/-- Auxiliary increment tuples `(a_2, ..., a_t)` given current slack `∑_{h < j} (m_h - a_h)`. -/
def auxIncrements : ℕ → List ℕ → Finset (List ℕ)
  | _, [] => {[]}
  | slack, m :: rest =>
    (Finset.range (slack + 1)).biUnion fun a ↦
      (auxIncrements (slack - a + m) rest).image (a :: ·)

/-- Admissible head-increment sequences `(a_1, ..., a_t)` for a composition `ms`, satisfying
`a_1 = 0` and `0 ≤ a_j ≤ ∑_{h < j} (m_h - a_h)` for all `j > 1`. -/
def ldiIncrements : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | m₀ :: rest => (auxIncrements m₀ rest).image (0 :: ·)

private lemma mem_auxIncrements_iff {slack : ℕ} {ms as : List ℕ} :
    as ∈ auxIncrements slack ms ↔
      as.length = ms.length ∧
      ∀ (j : ℕ) (hj : j < as.length),
        as[j] + ((as.take j).sum) ≤ slack + ((ms.take j).sum) := by
  induction ms generalizing slack as with
  | nil =>
    simp only [auxIncrements, Finset.mem_singleton, List.length_nil, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun ⟨h, _⟩ ↦ h⟩
  | cons m rest ih =>
    cases as with
    | nil => simp [auxIncrements]
    | cons a r =>
      simp only [auxIncrements, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a', ha', r', hr', heq⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        obtain ⟨hl, hbd⟩ := ih.mp hr'
        refine ⟨hl, fun j hj ↦ ?_⟩
        rcases j with _ | j'
        · simp; omega
        · have hj' : j' < r'.length := Nat.lt_of_succ_lt_succ hj
          have h := hbd j' hj'
          simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
          omega
      · rintro ⟨hl, hbd⟩
        have ha : a ≤ slack := by simpa using hbd 0 (by simp)
        refine ⟨a, by omega, r, ih.mpr ⟨hl, fun j' hj' ↦ ?_⟩, rfl⟩
        have h := hbd (j' + 1) (by simp [hj'])
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at h
        omega

/-- Characterization of `as ∈ ldiIncrements ms` (`ms ≠ []`) by `a_0 = 0` and
`∑_{h ≤ j} a_h ≤ ∑_{h < j} m_h` (equivalently `a_j ≤ ∑_{h < j} (m_h - a_h)`). -/
theorem mem_ldiIncrements_iff {ms as : List ℕ} (hms : ms ≠ []) :
    as ∈ ldiIncrements ms ↔
      as.length = ms.length ∧ as.head? = some 0 ∧
      ∀ (j : ℕ), j < as.length → (as.take (j + 1)).sum ≤ (ms.take j).sum := by
  cases ms with
  | nil => exact absurd rfl hms
  | cons m₀ rest =>
    cases as with
    | nil => simp [ldiIncrements]
    | cons a₀ r =>
      simp only [ldiIncrements, Finset.mem_image, List.cons.injEq, List.length_cons,
        Nat.add_right_cancel_iff, List.head?_cons, Option.some.injEq]
      constructor
      · rintro ⟨r', hr', rfl, rfl⟩
        obtain ⟨hl, hbd⟩ := mem_auxIncrements_iff.mp hr'
        refine ⟨hl, rfl, fun j hj ↦ ?_⟩
        rcases j with _ | j'
        · simp
        · have hj' : j' < r'.length := Nat.lt_of_succ_lt_succ hj
          have h := hbd j' hj'
          have htake_eq : r'[j'] + (r'.take j').sum = (r'.take (j' + 1)).sum := by
            rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some,
              List.sum_append, List.sum_singleton, add_comm]
          simp only [List.take_succ_cons, List.sum_cons, Nat.zero_add]
          omega
      · rintro ⟨hl, rfl, hbd⟩
        refine ⟨r, mem_auxIncrements_iff.mpr ⟨hl, fun j' hj' ↦ ?_⟩, rfl, rfl⟩
        have h := hbd (j' + 1) (by simp [hj'])
        have htake_eq : r[j'] + (r.take j').sum = (r.take (j' + 1)).sum := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some,
            List.sum_append, List.sum_singleton, add_comm]
        simp only [List.take_succ_cons, List.sum_cons, Nat.zero_add] at h
        omega

/-- Unrestricted product interpretation of equation `(E1)` over positive compositions `m_i ≥ 1`
without the non-constant boundary correction when `a_{i+1} = 0`. -/
def printedE1ProdSum (k n : ℕ) : ℕ :=
  ∑ ms ∈ posCompositions n, ∑ as ∈ ldiIncrements ms,
    ∏ i ∈ Finset.range ms.length, (wdWords k (ms.getD i 0) (as.getD i 0)).card

/-- At `k = 1, n = 2`, `printedE1ProdSum 1 2 = 3`, whereas `|LDI_1(2)| = 2` (double-counting
`[0, 0]` as both `([0, 0])` and `([0], [0])`). -/
theorem printedE1ProdSum_one_two : printedE1ProdSum 1 2 = 3 := by decide

theorem card_ldiSeqs_one_two : (ldiSeqs 1 2).card = 2 := by decide

/-- Disproof of the unrestricted composition sum `(E1)` at `k = 1, n = 2`. -/
theorem printedE1ProdSum_ne_card_ldiSeqs :
    printedE1ProdSum 1 2 ≠ (ldiSeqs 1 2).card := by
  rw [printedE1ProdSum_one_two, card_ldiSeqs_one_two]; decide

/-- Weak compositions `m_1 + ... + m_t = n` (`m_i ≥ 0`) of length `t ≤ tMax`. -/
def weakCompositions (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => if n = 0 then {[]} else ∅
  | tMax + 1 => (if n = 0 then {[]} else ∅) ∪
      (Finset.range (n + 1)).biUnion fun m ↦ (weakCompositions (n - m) tMax).image (m :: ·)

@[simp, grind =] theorem mem_weakCompositions {n tMax : ℕ} {ms : List ℕ} :
    ms ∈ weakCompositions n tMax ↔ ms.length ≤ tMax ∧ ms.sum = n := by
  induction tMax generalizing n ms with
  | zero =>
    cases ms with
    | nil =>
      simp only [weakCompositions, List.length_nil, Nat.zero_le, List.sum_nil, true_and]
      rw [eq_comm (a := 0)]; split_ifs with hn <;> simp [hn]
    | cons _ _ => simp only [weakCompositions]; split_ifs <;> simp
  | succ tMax ih =>
    cases ms with
    | nil =>
      simp only [weakCompositions, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, List.cons_ne_nil, and_false, exists_false, or_false, List.length_nil,
        Nat.zero_le, List.sum_nil, true_and]
      rw [eq_comm (a := 0)]; split_ifs with hn <;> simp [hn]
    | cons m r =>
      have hnot : m :: r ∉ (if n = 0 then ({[]} : Finset (List ℕ)) else ∅) := by split_ifs <;> simp
      simp only [weakCompositions, Finset.mem_union, hnot, false_or, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_image, List.length_cons, Nat.add_le_add_iff_right,
        List.sum_cons, ih]
      refine ⟨fun ⟨m', _, r', ⟨hl, hs⟩, heq⟩ ↦ ?_,
        fun ⟨hl, hs⟩ ↦ ⟨m, by omega, r, ⟨hl, by omega⟩, rfl⟩⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq; exact ⟨hl, by omega⟩

/-- Weak-composition product interpretation of `(E1)` allowing `m_i ≥ 0` up to length `tMax`. -/
def printedE1WeakSum (k n tMax : ℕ) : ℕ :=
  ∑ ms ∈ weakCompositions n tMax, ∑ as ∈ ldiIncrements ms,
    ∏ i ∈ Finset.range ms.length, (wdWords k (ms.getD i 0) (as.getD i 0)).card

/-- Weak compositions with a zero part contribute `0` since `WD_k(0, a) = ∅`, so
`printedE1WeakSum k n tMax = printedE1ProdSum k n` whenever `n ≤ tMax`. -/
theorem printedE1WeakSum_eq_printedE1ProdSum (k n tMax : ℕ) (ht : n ≤ tMax) :
    printedE1WeakSum k n tMax = printedE1ProdSum k n := by
  refine (Finset.sum_subset (fun ms hms ↦ ?_) fun ms hms hnot ↦ ?_).symm
  · obtain ⟨hl, hs, _⟩ := mem_posCompositionsAux.mp hms
    exact mem_weakCompositions.mpr ⟨hl.trans ht, hs⟩
  · have hmem0 : ∃ m ∈ ms, ¬ 1 ≤ m := by
      by_contra hall; push Not at hall
      exact hnot (mem_posCompositions.mpr ⟨(mem_weakCompositions.mp hms).2, hall⟩)
    obtain ⟨m, hm, hm0⟩ := hmem0
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have h0 : ms.getD i 0 = 0 := by rw [List.getD_eq_getElem _ _ hi]; omega
    refine Finset.sum_eq_zero fun as _ ↦ Finset.prod_eq_zero (Finset.mem_range.mpr hi) ?_
    rw [h0, wdWords_zero_length, Finset.card_empty]

/-- Disproof of `(E1)` allowing `m_i ≥ 0` at `k = 1, n = 2` for all `2 ≤ tMax`. -/
theorem printedE1WeakSum_ne_card_ldiSeqs (tMax : ℕ) (ht : 2 ≤ tMax) :
    printedE1WeakSum 1 2 tMax ≠ (ldiSeqs 1 2).card := by
  rw [printedE1WeakSum_eq_printedE1ProdSum 1 2 tMax ht]
  exact printedE1ProdSum_ne_card_ldiSeqs

/-- Per-layer factor in the repaired composition formula for `|LDI_k(n)|`: when `i + 1 < t` and
`a_{i+1} = 0`, the `i`-th shifted layer must be non-constant (`|WD_k(m_i, a_i)| - 1`) so that
layers `i` and `i + 1` have a strict ascent between them and do not merge. -/
def ldiLayerFactor (k : ℕ) (ms as : List ℕ) (i : ℕ) : ℕ :=
  if i + 1 < ms.length ∧ as.getD (i + 1) 0 = 0 then
    (wdWords k (ms.getD i 0) (as.getD i 0)).card - 1
  else
    (wdWords k (ms.getD i 0) (as.getD i 0)).card

/-- Sharp repaired composition formula for `|LDI_k(n)|`. -/
def repairedE1Sum (k n : ℕ) : ℕ :=
  ∑ ms ∈ posCompositions n, ∑ as ∈ ldiIncrements ms,
    ∏ i ∈ Finset.range ms.length, ldiLayerFactor k ms as i

private def allowedWdWords (k m a : ℕ) (nonConst : Bool) : Finset (List ℕ) :=
  if nonConst then (wdWords k m a).erase (List.replicate m a) else wdWords k m a

private def offsetLayerLists (k : ℕ) : ℕ → List ℕ → List ℕ → Finset (List (List ℕ))
  | _, [], [] => {[]}
  | b₀, m :: ms, a :: as =>
    let nc := decide (ms ≠ [] ∧ as.headD 0 = 0)
    (allowedWdWords k m a nc).biUnion fun u ↦
      (offsetLayerLists k (b₀ + a) ms as).image fun L' ↦ (u.map (· + b₀)) :: L'
  | _, _, _ => ∅

private lemma card_offsetLayerLists (k b₀ : ℕ) :
    ∀ (ms as : List ℕ), as.length = ms.length → (∀ m ∈ ms, 1 ≤ m) →
      (offsetLayerLists k b₀ ms as).card =
        ∏ i ∈ Finset.range ms.length, ldiLayerFactor k ms as i
  | [], [], _, _ => by simp [offsetLayerLists]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | m :: ms, a :: as, hl, hpos => by
    have hl' : as.length = ms.length := Nat.succ.inj hl
    have hm1 : 1 ≤ m := hpos m List.mem_cons_self
    have hpos' : ∀ x ∈ ms, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
    have hshift_inj : Function.Injective (fun u : List ℕ ↦ u.map (· + b₀)) :=
      fun u₁ u₂ h ↦ List.ext_getElem (by simpa using congrArg List.length h) fun i hi₁ hi₂ ↦ by
        have heq_i : u₁[i] + b₀ = u₂[i] + b₀ := by
          have := congrArg (fun l : List ℕ ↦ l[i]?) h
          simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using this
        omega
    dsimp only [offsetLayerLists]
    rw [Finset.card_biUnion]
    · have hinner : ∀ u ∈ allowedWdWords k m a (decide (ms ≠ [] ∧ as.headD 0 = 0)),
          ((offsetLayerLists k (b₀ + a) ms as).image
            (fun L' ↦ (u.map (· + b₀)) :: L')).card =
            ∏ i ∈ Finset.range ms.length, ldiLayerFactor k ms as i := fun u _ ↦ by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2]
        exact card_offsetLayerLists k (b₀ + a) ms as hl' hpos'
      dsimp only [List.length_cons]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
        Finset.prod_range_succ']
      have hfac_tail : (∏ i ∈ Finset.range ms.length,
          ldiLayerFactor k (m :: ms) (a :: as) (i + 1)) =
          ∏ i ∈ Finset.range ms.length, ldiLayerFactor k ms as i :=
        Finset.prod_congr rfl fun i _ ↦ by simp [ldiLayerFactor]
      have hfac0 : (allowedWdWords k m a (decide (ms ≠ [] ∧ as.headD 0 = 0))).card =
          ldiLayerFactor k (m :: ms) (a :: as) 0 := by
        rcases ms with _ | ⟨m₁, ms₁⟩ <;> rcases as with _ | ⟨a₁, as₁⟩
        · simp [allowedWdWords, ldiLayerFactor]
        · simp at hl'
        · simp at hl'
        · by_cases ha1 : a₁ = 0 <;>
            simp [allowedWdWords, ldiLayerFactor, ha1,
              Finset.card_erase_of_mem (replicate_mem_wdWords k hm1 a)]
      rw [hfac0, hfac_tail, mul_comm]
    · intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro L hL₁ hL₂; simp only [Finset.mem_image] at hL₁ hL₂
      rcases hL₁ with ⟨_, _, rfl⟩; rcases hL₂ with ⟨_, _, heq⟩
      exact hne (hshift_inj (List.cons.inj heq).1.symm)

private lemma mem_offsetLayerLists_props {k b₀ : ℕ} {ms as : List ℕ} {L : List (List ℕ)}
    (hpos : ∀ m ∈ ms, 1 ≤ m) (hmem : L ∈ offsetLayerLists k b₀ ms as) :
    L.map List.length = ms ∧
    (∀ τ ∈ L, τ ≠ [] ∧ τ.Pairwise (· ≥ ·) ∧ τ.toFinset.card ≤ k + 1) ∧
    (∀ τ ∈ L.head?, τ.headD 0 = b₀ + as.headD 0) ∧
    L.IsChain (fun τ₁ τ₂ ↦ (∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) ∧
      (∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y)) ∧
    ∀ (i : ℕ) (hi : i < L.length), L[i].headD 0 = b₀ + (as.take (i + 1)).sum := by
  induction ms generalizing b₀ as L with
  | nil =>
    cases as with
    | nil =>
      simp only [offsetLayerLists, Finset.mem_singleton] at hmem; subst hmem; simp
    | cons _ _ => simp [offsetLayerLists] at hmem
  | cons m ms ih =>
    cases as with
    | nil => simp [offsetLayerLists] at hmem
    | cons a as =>
      dsimp only [offsetLayerLists] at hmem
      simp only [Finset.mem_biUnion, Finset.mem_image] at hmem
      rcases hmem with ⟨u, hu_allow, L', hL', rfl⟩
      have hm1 : 1 ≤ m := hpos m List.mem_cons_self
      have hpos' : ∀ x ∈ ms, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
      have hu_wd : u ∈ wdWords k m a := by
        dsimp only [allowedWdWords] at hu_allow
        split_ifs at hu_allow with hnc
        · exact Finset.mem_of_mem_erase hu_allow
        · exact hu_allow
      obtain ⟨hu_len, hu_hd, hu_pw, hu_card⟩ := mem_wdWords.mp hu_wd
      have hu_ne : u ≠ [] := by rintro rfl; simp at hu_len; omega
      obtain ⟨hmap', hruns', hhd', hch', hidx'⟩ := ih hpos' hL'
      let τ₀ := u.map (· + b₀)
      have hτ₀_ne : τ₀ ≠ [] := by simp [τ₀, hu_ne]
      have hτ₀_pw : τ₀.Pairwise (· ≥ ·) :=
        List.Pairwise.map _ (fun _ _ h ↦ Nat.add_le_add_right h b₀) hu_pw
      have hτ₀_tf : τ₀.toFinset.card = u.toFinset.card := by
        have heq_fs : τ₀.toFinset = u.toFinset.image (· + b₀) := by ext z; simp [τ₀]
        rw [heq_fs, Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_right_cancel h]
      have hτ₀_hd : τ₀.head? = some (b₀ + a) := by
        rcases u with _ | ⟨c, r⟩
        · exact absurd rfl hu_ne
        · simp only [List.head?_cons, Option.some.injEq] at hu_hd; subst hu_hd
          simp [τ₀, add_comm]
      have hτ₀_hdD : τ₀.headD 0 = b₀ + a := by
        rcases u with _ | ⟨c, r⟩
        · exact absurd rfl hu_ne
        · simp only [List.head?_cons, Option.some.injEq] at hu_hd; subst hu_hd
          simp [τ₀, add_comm]
      refine ⟨by simp [hu_len, hmap'],
        fun σ hσ ↦ ?_,
        fun σ hσ ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hσ
          subst hσ; exact hτ₀_hdD,
        ?_,
        fun i hi ↦ ?_⟩
      · rcases List.mem_cons.mp hσ with rfl | hσ'
        · exact ⟨hτ₀_ne, hτ₀_pw, hτ₀_tf ▸ hu_card⟩
        · exact hruns' σ hσ'
      · cases L' with
        | nil => exact List.isChain_singleton τ₀
        | cons τ₁ L'' =>
          have hms_ne : ms ≠ [] := by intro h; simp [h] at hmap'
          have hτ₁_ne : τ₁ ≠ [] := (hruns' τ₁ List.mem_cons_self).1
          have hτ₁_hdD : τ₁.headD 0 = b₀ + a + as.headD 0 := hhd' τ₁ rfl
          have hτ₁_hd : τ₁.head? = some (b₀ + a + as.headD 0) := by
            rcases List.exists_cons_of_ne_nil hτ₁_ne with ⟨d, rd, rfl⟩
            simp at hτ₁_hdD; simp [hτ₁_hdD]
          have hτ₀_last : τ₀.getLast hτ₀_ne = b₀ + u.getLast hu_ne := by
            rw [List.getLast_map, add_comm]
          rw [List.isChain_cons_cons]
          refine ⟨⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩, hch'⟩
          · rw [List.getLast?_eq_some_getLast hτ₀_ne, Option.mem_def, Option.some.injEq] at hx
            rw [hτ₁_hd, Option.mem_def, Option.some.injEq] at hy
            subst hx hy; rw [hτ₀_last]
            by_cases ha1 : as.headD 0 = 0
            · have hnc : decide (ms ≠ [] ∧ as.headD 0 = 0) = true :=
                decide_eq_true ⟨hms_ne, ha1⟩
              dsimp only [allowedWdWords] at hu_allow
              rw [hnc] at hu_allow; simp only [↓reduceIte, Finset.mem_erase] at hu_allow
              have hlt_a := getLast_lt_of_mem_wdWords_ne_replicate hu_wd hu_allow.1 hu_ne
              omega
            · have hle_a : u.getLast hu_ne ≤ a := by
                rcases u with _ | ⟨c, r⟩
                · exact absurd rfl hu_ne
                · simp only [List.head?_cons, Option.some.injEq] at hu_hd; subst hu_hd
                  rcases List.mem_cons.mp (List.getLast_mem hu_ne) with heq | hmr
                  · exact heq.le
                  · exact (List.pairwise_cons.mp hu_pw).1 _ hmr
              omega
          · rw [hτ₀_hd, Option.mem_def, Option.some.injEq] at hx; subst hx
            have hy_ge : b₀ + a ≤ y := by
              -- τ₁ ∈ offsetLayerLists k (b₀ + a) ms as has all entries ≥ b₀ + a:
              clear hidx' hch' hhd'
              cases ms with
              | nil => exact absurd rfl hms_ne
              | cons m₁ ms₁ =>
                cases as with
                | nil => simp [offsetLayerLists] at hL'
                | cons a₁ as₁ =>
                  dsimp only [offsetLayerLists] at hL'
                  simp only [Finset.mem_biUnion, Finset.mem_image] at hL'
                  rcases hL' with ⟨u₁, _, L₁', _, heq₁⟩
                  injection heq₁ with hτ₁_eq _
                  have hy_mem : y ∈ τ₁ := List.mem_of_mem_getLast? hy
                  rw [← hτ₁_eq] at hy_mem
                  rcases List.mem_map.mp hy_mem with ⟨z, _, rfl⟩
                  omega
            exact hy_ge
      · rcases i with _ | i'
        · rw [List.getElem_cons_zero, List.take_succ_cons, List.take_zero, List.sum_singleton]
          exact hτ₀_hdD
        · simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          have h := hidx' i' hi
          simpa [List.take_succ_cons, Nat.add_assoc] using h

private def layerIncrementsAux : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | prev, τ :: rest => (τ.headD 0 - prev) :: layerIncrementsAux (τ.headD 0) rest

private def layerIncrements : List (List ℕ) → List ℕ
  | [] => []
  | τ₀ :: rest => 0 :: layerIncrementsAux (τ₀.headD 0) rest

private lemma layerIncrementsAux_offsetLayerLists {k : ℕ} :
    ∀ (ms as : List ℕ) (b₀ : ℕ) {L : List (List ℕ)},
      (∀ m ∈ ms, 1 ≤ m) → L ∈ offsetLayerLists k b₀ ms as →
      layerIncrementsAux b₀ L = as
  | [], [], _, _, _, hL => by
    simp only [offsetLayerLists, Finset.mem_singleton] at hL; subst hL; rfl
  | [], _ :: _, _, _, _, hL => by simp [offsetLayerLists] at hL
  | _ :: _, [], _, _, _, hL => by simp [offsetLayerLists] at hL
  | m :: ms, a :: as, b₀, _, hpos, hL => by
    dsimp only [offsetLayerLists] at hL
    simp only [Finset.mem_biUnion, Finset.mem_image] at hL
    rcases hL with ⟨u, hu_allow, L', hL', rfl⟩
    have hu_wd : u ∈ wdWords k m a := by
      dsimp only [allowedWdWords] at hu_allow
      split_ifs at hu_allow <;> [exact Finset.mem_of_mem_erase hu_allow; exact hu_allow]
    obtain ⟨hu_len, hu_hd, _, _⟩ := mem_wdWords.mp hu_wd
    have hm1 : 1 ≤ m := hpos m List.mem_cons_self
    have hhdD : (u.map (· + b₀)).headD 0 = b₀ + a := by
      rcases u with _ | ⟨c, r⟩
      · simp at hu_len; omega
      · simp only [List.head?_cons, Option.some.injEq] at hu_hd; subst hu_hd
        simp [add_comm]
    dsimp only [layerIncrementsAux]
    rw [hhdD, show b₀ + a - b₀ = a by omega]
    congr 1
    exact layerIncrementsAux_offsetLayerLists ms as (b₀ + a)
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) hL'

private lemma length_layerIncrementsAux (prev : ℕ) (R : List (List ℕ)) :
    (layerIncrementsAux prev R).length = R.length := by
  induction R generalizing prev with
  | nil => rfl
  | cons τ R' ih => simp [layerIncrementsAux, ih]

private lemma reconstruct_offsetLayerLists {k : ℕ} :
    ∀ (L : List (List ℕ)) (b₀ : ℕ),
      (∀ τ ∈ L, τ ≠ [] ∧ τ.Pairwise (· ≥ ·) ∧ τ.toFinset.card ≤ k + 1) →
      (∀ τ ∈ L.head?, ∀ x ∈ τ.getLast?, b₀ ≤ x) →
      L.IsChain (fun τ₁ τ₂ ↦ (∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) ∧
        (∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y)) →
      L ∈ offsetLayerLists k b₀ (L.map List.length) (layerIncrementsAux b₀ L)
  | [], _, _, _, _ => by simp [layerIncrementsAux, offsetLayerLists]
  | τ :: L', b₀, hruns, hge_b₀, hch => by
    obtain ⟨hne, hpw, hcard⟩ := hruns τ List.mem_cons_self
    have hlast_ge : b₀ ≤ τ.getLast hne :=
      hge_b₀ τ rfl (τ.getLast hne) (List.getLast?_eq_some_getLast hne)
    have hall_ge : ∀ x ∈ τ, b₀ ≤ x := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hle : τ.getLast hne ≤ τ[i] := by
        rw [List.getLast_eq_getElem hne]
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
        · exact (List.pairwise_iff_getElem.mp hpw) i (τ.length - 1) hi _ hlt
        · simp [heq]
      exact hlast_ge.trans hle
    let a := τ.headD 0 - b₀
    have hhd_eq : τ.headD 0 = b₀ + a := by
      rcases List.exists_cons_of_ne_nil hne with ⟨c, r, rfl⟩
      have := hall_ge c List.mem_cons_self; simp [a]; omega
    let u := τ.map (· - b₀)
    have hu_map : u.map (· + b₀) = τ :=
      List.ext_getElem (by simp [u]) fun i hi _ ↦ by
        have hi' : i < τ.length := by simpa [u] using hi
        have := hall_ge τ[i] (List.getElem_mem hi')
        simp only [u, List.getElem_map]; omega
    have hu_wd : u ∈ wdWords k τ.length a := by
      rw [mem_wdWords]
      have hu_tf : u.toFinset.card = τ.toFinset.card := by
        have hfs : τ.toFinset = u.toFinset.image (· + b₀) := by
          conv_lhs => rw [← hu_map]
          ext z; simp
        rw [hfs, Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_right_cancel h]
      refine ⟨by simp [u], ?_,
        List.Pairwise.map _ (fun x y hxy ↦ Nat.sub_le_sub_right hxy b₀) hpw,
        hu_tf ▸ hcard⟩
      rcases List.exists_cons_of_ne_nil hne with ⟨c, r, rfl⟩
      simp [u, a]
    have hL'_mem : L' ∈ offsetLayerLists k (b₀ + a) (L'.map List.length)
        (layerIncrementsAux (τ.headD 0) L') := by
      rw [← hhd_eq]
      refine reconstruct_offsetLayerLists L' (τ.headD 0)
        (fun σ hσ ↦ hruns σ (List.mem_cons_of_mem _ hσ)) (fun σ hσ x hx ↦ ?_)
        (by cases L' with | nil => exact .nil | cons _ _ => exact (List.isChain_cons_cons.mp hch).2)
      cases L' with
      | nil => simp at hσ
      | cons τ₁ L'' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hσ; subst hσ
        rcases List.exists_cons_of_ne_nil hne with ⟨c, r, rfl⟩
        exact (List.isChain_cons_cons.mp hch).1.2 c rfl x hx
    have hu_allow : u ∈ allowedWdWords k τ.length a
        (decide (L'.map List.length ≠ [] ∧
          (layerIncrementsAux (τ.headD 0) L').headD 0 = 0)) := by
      dsimp only [allowedWdWords]
      split_ifs with hnc
      · obtain ⟨hL'_ne, hinc0⟩ := of_decide_eq_true hnc
        refine Finset.mem_erase.mpr ⟨fun hrep ↦ ?_, hu_wd⟩
        cases L' with
        | nil => simp at hL'_ne
        | cons τ₁ L'' =>
          obtain ⟨hne₁, _, _⟩ := hruns τ₁ (List.mem_cons_of_mem _ List.mem_cons_self)
          rcases List.exists_cons_of_ne_nil hne₁ with ⟨c₁, r₁, rfl⟩
          rcases List.exists_cons_of_ne_nil hne with ⟨c₀, r₀, rfl⟩
          dsimp only [layerIncrementsAux, List.headD_cons] at hinc0
          have hle_c : c₀ ≤ (c₁ :: r₁).getLast hne₁ :=
            (List.isChain_cons_cons.mp hch).1.2 c₀ rfl _ (List.getLast?_eq_some_getLast hne₁)
          have hlast_le_c₁ : (c₁ :: r₁).getLast hne₁ ≤ c₁ := by
            rcases List.mem_cons.mp (List.getLast_mem hne₁) with heq | hmr
            · exact heq.le
            · exact (List.pairwise_cons.mp
                (hruns _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.1).1 _ hmr
          have hc_eq : c₁ = c₀ := by omega
          have hlt_brk : (c₀ :: r₀).getLast hne < c₁ :=
            (List.isChain_cons_cons.mp hch).1.1 _ (List.getLast?_eq_some_getLast hne) c₁ rfl
          have hlast_u : u.getLast (by simp [u]) = a := by
            rw [List.getLast_eq_getElem]
            simp only [hrep, List.length_replicate, List.getElem_replicate]
          have hlast_τ : (c₀ :: r₀).getLast hne = b₀ + a := by
            have := congrArg (fun l : List ℕ ↦ l.getLast?) hu_map
            rw [List.getLast?_map, List.getLast?_eq_some_getLast (by simp [u]),
              List.getLast?_eq_some_getLast hne, Option.map_some, Option.some.injEq,
              hlast_u, add_comm] at this
            exact this.symm
          dsimp only [List.headD_cons] at hhd_eq
          omega
      · exact hu_wd
    dsimp only [List.map_cons, layerIncrementsAux, offsetLayerLists]
    exact Finset.mem_biUnion.mpr ⟨u, hu_allow,
      Finset.mem_image.mpr ⟨L', hL'_mem, by rw [hu_map]⟩⟩

private lemma map_take_eq {α β : Type*} (f : α → β) (l : List α) (i : ℕ) :
    (l.take i).map f = (l.map f).take i := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp [ih]

/-- Sharp repaired Proposition `(E1)`: for all `k : ℕ` and `1 ≤ n`,
`|LDI_k(n)| = repairedE1Sum k n`. -/
theorem card_ldiSeqs_eq_repairedE1Sum (k n : ℕ) (hn : 1 ≤ n) :
    (ldiSeqs k n).card = repairedE1Sum k n := by
  let fiber (ms as : List ℕ) : Finset (List ℕ) :=
    (offsetLayerLists k 0 ms as).image List.flatten
  have hpart : ldiSeqs k n =
      (posCompositions n).biUnion fun ms ↦ (ldiIncrements ms).biUnion (fiber ms) := by
    ext w
    simp only [Finset.mem_biUnion, fiber, Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨hlen, his, hldw⟩ := mem_ldiSeqs.mp hw
      obtain ⟨hlw, hcards⟩ := isLayeredDepthWord_iff_wordLayers.mp hldw
      let L := wordLayers w
      have hw_ne : w ≠ [] := by rintro rfl; simp at hlen; omega
      have hL_ne : L ≠ [] := wordLayers_eq_nil_iff.not.mpr hw_ne
      have hms_mem : L.map List.length ∈ posCompositions n := by
        rw [mem_posCompositions]
        refine ⟨?_, fun m hm ↦ ?_⟩
        · have hfl := wordLayers_flatten w
          have hsum : (L.map List.length).sum = L.flatten.length := List.length_flatten.symm
          rw [hsum, hfl, hlen]
        · rcases List.mem_map.mp hm with ⟨τ, hτ, rfl⟩
          exact List.length_pos_of_ne_nil (mem_wordLayers_nonempty hτ)
      have hruns : ∀ τ ∈ L, τ ≠ [] ∧ τ.Pairwise (· ≥ ·) ∧ τ.toFinset.card ≤ k + 1 :=
        fun τ hτ ↦ ⟨mem_wordLayers_nonempty hτ, mem_wordLayers_pairwise_ge hτ, hcards τ hτ⟩
      have hch_both : L.IsChain (fun τ₁ τ₂ ↦ (∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) ∧
          (∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y)) := by
        have hjoin : ∀ M : List (List ℕ),
            M.IsChain (fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) →
            M.IsChain (fun τ₁ τ₂ ↦ ∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y) →
            M.IsChain (fun τ₁ τ₂ ↦ (∀ x ∈ τ₁.getLast?, ∀ y ∈ τ₂.head?, x < y) ∧
              (∀ x ∈ τ₁.head?, ∀ y ∈ τ₂.getLast?, x ≤ y)) := by
          intro M; induction M with
          | nil => intros; exact .nil
          | cons τ₁ R ihr =>
            intro h1 h2
            cases R with
            | nil => exact List.isChain_singleton τ₁
            | cons τ₂ R' =>
              rw [List.isChain_cons_cons] at h1 h2 ⊢
              exact ⟨⟨h1.1, h2.1⟩, ihr h1.2 h2.2⟩
        exact hjoin L (wordLayers_isChain_last_lt_head w) (isLayeredWord_iff.mp hlw)
      have hL_off : L ∈ offsetLayerLists k 0 (L.map List.length) (layerIncrementsAux 0 L) :=
        reconstruct_offsetLayerLists L 0 hruns (fun _ _ _ _ ↦ Nat.zero_le _) hch_both
      have hinc_eq : layerIncrementsAux 0 L = layerIncrements L := by
        rcases L_eq : wordLayers w with _ | ⟨τ₀, R⟩
        · exact absurd L_eq hL_ne
        · have hne₀ : τ₀ ≠ [] := mem_wordLayers_nonempty (L_eq ▸ List.mem_cons_self)
          rcases List.exists_cons_of_ne_nil hne₀ with ⟨a₀, r₀, rfl⟩
          have hfl := wordLayers_flatten w
          rw [L_eq, List.flatten_cons, List.cons_append] at hfl
          rw [← hfl] at his
          have ha₀ : a₀ = 0 := his.head_eq_zero
          change layerIncrementsAux 0 (wordLayers w) = layerIncrements (wordLayers w)
          rw [L_eq, ha₀]
          rfl
      rw [hinc_eq] at hL_off
      have has_mem : layerIncrements L ∈ ldiIncrements (L.map List.length) := by
        rw [mem_ldiIncrements_iff (by simp [hL_ne])]
        obtain ⟨_, _, _, _, hidx⟩ := mem_offsetLayerLists_props
          (mem_posCompositions.mp hms_mem).2 hL_off
        have hlen_inc : (layerIncrements L).length = L.length := by
          rcases L_eq : wordLayers w with _ | ⟨τ₀, R⟩
          · exact absurd L_eq hL_ne
          · change (layerIncrements (wordLayers w)).length = (wordLayers w).length
            rw [L_eq]; dsimp only [layerIncrements, List.length_cons]
            exact congrArg (· + 1) (length_layerIncrementsAux _ R)
        refine ⟨by simp [hlen_inc],
          by rcases L_eq : wordLayers w with _ | _ <;>
            [exact absurd L_eq hL_ne;
             (change (layerIncrements (wordLayers w)).head? = some 0; rw [L_eq]; rfl)],
          fun j hj ↦ ?_⟩
        rw [hlen_inc] at hj
        have hhd_le := (isInversionSeq_flatten_iff_head_le_prefix_sum
          (L := L) (fun τ hτ ↦ ⟨(hruns τ hτ).1, (hruns τ hτ).2.1⟩)).mp
          (by simpa [L, wordLayers_flatten] using his) j hj
        have hidx_j := hidx j hj
        rw [Nat.zero_add] at hidx_j
        rw [← hidx_j, ← map_take_eq]
        exact hhd_le
      exact ⟨L.map List.length, hms_mem, layerIncrements L, has_mem, L, hL_off,
        wordLayers_flatten w⟩
    · rintro ⟨ms, hms, as, has, L, hL, rfl⟩
      obtain ⟨hms_sum, hms_pos⟩ := mem_posCompositions.mp hms
      have hms_ne : ms ≠ [] := by rintro rfl; simp at hms_sum; omega
      obtain ⟨has_len, has_hd, has_bd⟩ := (mem_ldiIncrements_iff hms_ne).mp has
      obtain ⟨hmap, hruns, _, hch, hidx⟩ := mem_offsetLayerLists_props hms_pos hL
      have hlen_flat : L.flatten.length = n := by
        rw [List.length_flatten, hmap, hms_sum]
      have hwl_eq : L = wordLayers L.flatten :=
        wordLayers_eq_of_decomp rfl (fun τ hτ ↦ ⟨(hruns τ hτ).1, (hruns τ hτ).2.1⟩)
          (hch.imp fun _ _ h ↦ h.1)
      have his : IsInversionSeq L.flatten := by
        rw [isInversionSeq_flatten_iff_head_le_prefix_sum
          (fun τ hτ ↦ ⟨(hruns τ hτ).1, (hruns τ hτ).2.1⟩)]
        intro i hi
        rw [hidx i hi, Nat.zero_add, map_take_eq, hmap]
        exact has_bd i (by rw [has_len, ← hmap, List.length_map]; exact hi)
      have hlw : IsLayeredWord L.flatten := by
        rw [isLayeredWord_iff, ← hwl_eq]
        exact hch.imp fun _ _ h ↦ h.2
      exact mem_ldiSeqs.mpr ⟨hlen_flat, his, isLayeredDepthWord_iff_wordLayers.mpr
        ⟨hlw, fun τ hτ ↦ by rw [← hwl_eq] at hτ; exact (hruns τ hτ).2.2⟩⟩
  have hrec_L : ∀ {ms as : List ℕ} {L : List (List ℕ)},
      ms ∈ posCompositions n → as ∈ ldiIncrements ms → L ∈ offsetLayerLists k 0 ms as →
      wordLayers L.flatten = L ∧ L.map List.length = ms ∧ layerIncrementsAux 0 L = as := by
    intro ms as L hms _ hL
    have hpos := (mem_posCompositions.mp hms).2
    obtain ⟨hmap, hruns, _, hch, _⟩ := mem_offsetLayerLists_props hpos hL
    exact ⟨(wordLayers_eq_of_decomp rfl (fun τ hτ ↦ ⟨(hruns τ hτ).1, (hruns τ hτ).2.1⟩)
      (hch.imp fun _ _ h ↦ h.1)).symm, hmap, layerIncrementsAux_offsetLayerLists ms as 0 hpos hL⟩
  rw [hpart, Finset.card_biUnion]
  · rw [repairedE1Sum]
    refine Finset.sum_congr rfl fun ms hms ↦ ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun as has ↦ ?_
      dsimp only [fiber]
      have hpos := (mem_posCompositions.mp hms).2
      have hms_ne : ms ≠ [] := by
        have hs := (mem_posCompositions.mp hms).1; rintro rfl; simp at hs; omega
      have has_len := ((mem_ldiIncrements_iff hms_ne).mp has).1
      rw [Finset.card_image_of_injOn]
      · exact card_offsetLayerLists k 0 ms as has_len hpos
      · intro L₁ hL₁ L₂ hL₂ hfl_eq
        have h1 := (hrec_L hms has hL₁).1
        have h2 := (hrec_L hms has hL₂).1
        exact h1.symm.trans ((congrArg wordLayers hfl_eq).trans h2)
    · intro as₁ has₁ as₂ has₂ hne; dsimp only [Function.onFun, fiber]; rw [Finset.disjoint_left]
      intro w hw₁ hw₂; simp only [Finset.mem_image] at hw₁ hw₂
      rcases hw₁ with ⟨L₁, hL₁, rfl⟩; rcases hw₂ with ⟨L₂, hL₂, heq⟩
      obtain ⟨hwl₁, _, hinc₁⟩ := hrec_L hms has₁ hL₁
      obtain ⟨hwl₂, _, hinc₂⟩ := hrec_L hms has₂ hL₂
      have hL_eq : L₁ = L₂ := hwl₂.symm.trans ((congrArg wordLayers heq).trans hwl₁) |>.symm
      subst hL_eq
      exact hne (hinc₁.symm.trans hinc₂)
  · intro ms₁ hms₁ ms₂ hms₂ hne; dsimp only [Function.onFun, fiber]; rw [Finset.disjoint_left]
    intro w hw₁ hw₂; simp only [Finset.mem_biUnion, Finset.mem_image] at hw₁ hw₂
    rcases hw₁ with ⟨as₁, has₁, L₁, hL₁, rfl⟩
    rcases hw₂ with ⟨as₂, has₂, L₂, hL₂, heq⟩
    obtain ⟨hwl₁, hmap₁, _⟩ := hrec_L hms₁ has₁ hL₁
    obtain ⟨hwl₂, hmap₂, _⟩ := hrec_L hms₂ has₂ hL₂
    have hL_eq : L₁ = L₂ := hwl₂.symm.trans ((congrArg wordLayers heq).trans hwl₁) |>.symm
    subst hL_eq
    exact hne (hmap₁.symm.trans hmap₂)

end Papers.arxiv_2401_06662
