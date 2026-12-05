module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.TriangularInsertion
public import Papers.arxiv_2404_04014.GrowthTraceability

/-!
# Remark 3.5: Burge's `INSERT1`–`INSERT4` and `INSERT*` Correspondences

Formalization of Remark 3.5 Items (1), (3), (4), and (5) (`L1992–2006`) of Florian Schreier-Aigner,
*Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 3.2):
- Item (3): exact equality of `colGrowthRules` on symmetric matrices with even diagonal entries
  (`INSERT*`) and triangular growth / insertion for `evenRowTriangularRules colGrowthRules`
  (`INSERT2`), proved via the doubling + odd-row predecessor invariance of `colBumpList`.
- Items (1), (4), and (5): two-step insertion characterizations and sequential-insertion
  correspondences via traceability (`rowGrowthRules_isTraceable`,
  `dualRowGrowthRules_isDualReverseTraceable`, `dualColGrowthRules_isDualTraceable`) matching
  Burge's `INSERT1` (`ℙ_e'`, `rowGrowthRules`), `INSERT3` (`ℙ_asym^1`, `dualRowGrowthRules`,
  `asymOneRowStarBij`), and `INSERT4` (`ℙ_asym^{-1}`, `dualColGrowthRules`,
  `asymNegOneRowStarBij`).

All declarations in this module rely only on standard Lean axioms.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2404_04014

/-! ### Helper Lemmas on `colBumpList` and Sorted Multisets -/

private theorem colBumpList_add_replicate_zero {d : ℕ} (m : ℕ) :
    ∀ (B : Multiset (Fin (d + 1))) (xs : List (WithTop (Fin (d + 1)))),
      xs.length ≤ B.count 0 → (∀ x ∈ xs, WithTop.some (0 : Fin (d + 1)) < x) →
      (colBumpList (B + Multiset.replicate m 0) xs).1 = (colBumpList B xs).1
  | _, [], _, _ => by simp
  | B, x :: xs, hlen, hpos => by
    simp only [List.length_cons] at hlen
    have h0 : (0 : Fin (d + 1)) ∈ B := Multiset.count_pos.mp (by omega)
    have hto : (B + Multiset.replicate m 0).toFinset = B.toFinset := by
      ext z; simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate]
      exact ⟨fun h ↦ h.elim id fun ⟨_, hz⟩ ↦ hz ▸ h0, Or.inl⟩
    have hpick : colStepPick (B + Multiset.replicate m 0) x = colStepPick B x := by
      rw [colStepPick_def, colStepPick_def, hto]
    have hyB := (colStepPick_spec h0 (hpos x List.mem_cons_self)).1
    have herase : (B + Multiset.replicate m 0).erase (colStepPick B x) =
        B.erase (colStepPick B x) + Multiset.replicate m 0 := Multiset.erase_add_left_pos _ hyB
    have hcnt : xs.length ≤ (B.erase (colStepPick B x)).count 0 := by
      by_cases hy : colStepPick B x = 0
      · rw [hy, Multiset.count_erase_self]; omega
      · rw [Multiset.count_erase_of_ne (Ne.symm hy)]; omega
    simp only [colBumpList_cons, hpick, herase]
    rw [colBumpList_add_replicate_zero m (B.erase (colStepPick B x)) xs hcnt
      (fun z hz ↦ hpos z (List.mem_cons_of_mem x hz))]

private theorem colBumpList_double {d : ℕ} :
    ∀ (B : Multiset (Fin (d + 1))) (xs : List (WithTop (Fin (d + 1)))),
      xs.length ≤ B.count 0 → (∀ x ∈ xs, WithTop.some (0 : Fin (d + 1)) < x) →
      (colBumpList (B + B) (xs.flatMap fun x ↦ [x, x])).1 =
        (colBumpList B xs).1 + (colBumpList B xs).1
  | _, [], _, _ => by simp
  | B, x :: xs, hlen, hpos => by
    simp only [List.length_cons] at hlen
    have h0 : (0 : Fin (d + 1)) ∈ B := Multiset.count_pos.mp (by omega)
    have hto1 : (B + B).toFinset = B.toFinset := by
      ext z; simp only [Multiset.mem_toFinset, Multiset.mem_add, or_self]
    have hpick1 : colStepPick (B + B) x = colStepPick B x := by
      rw [colStepPick_def, colStepPick_def, hto1]
    set y := colStepPick B x
    have hyB := (colStepPick_spec h0 (hpos x List.mem_cons_self)).1
    have he1 : (B + B).erase y = B.erase y + B := Multiset.erase_add_left_pos _ hyB
    have hto2 : (B.erase y + B).toFinset = B.toFinset := by
      ext z; simp only [Multiset.mem_toFinset, Multiset.mem_add]
      exact ⟨fun h ↦ h.elim (fun hz ↦ Multiset.mem_of_mem_erase hz) id, Or.inr⟩
    have hpick2 : colStepPick (B.erase y + B) x = y := by
      rw [colStepPick_def, hto2]; dsimp [y]; rw [colStepPick_def]
    have he2 : (B.erase y + B).erase y = B.erase y + B.erase y :=
      Multiset.erase_add_right_pos _ hyB
    have hcnt : xs.length ≤ (B.erase y).count 0 := by
      by_cases hy : y = 0
      · rw [hy, Multiset.count_erase_self]; omega
      · rw [Multiset.count_erase_of_ne (Ne.symm hy)]; omega
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, colBumpList_cons,
      hpick1, he1, hpick2, he2]
    rw [colBumpList_double (B.erase y) xs hcnt (fun z hz ↦ hpos z (List.mem_cons_of_mem x hz))]
    rw [Multiset.cons_add, Multiset.add_cons]

private theorem colBumpList_insert_pred {d : ℕ} (t : Fin d) :
    ∀ (B : Multiset (Fin (d + 1))) (xs₁ xs₂ : List (WithTop (Fin (d + 1)))),
      xs₁.length ≤ B.count 0 →
      (∀ x ∈ xs₁, WithTop.some (0 : Fin (d + 1)) < x ∧ x ≤ WithTop.some t.castSucc) →
      (colBumpList (t.castSucc ::ₘ B) (xs₁ ++ WithTop.some t.succ :: xs₂)).1 =
        t.castSucc ::ₘ (colBumpList B (xs₁ ++ xs₂)).1
  | B, [], xs₂, _, _ => by
    simp only [List.nil_append, colBumpList_cons]
    have hpick : colStepPick (t.castSucc ::ₘ B) (WithTop.some t.succ) = t.castSucc := by
      rw [colStepPick_def]; refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun z hz ↦ ?_
        have hlt : z < t.succ := WithTop.coe_lt_coe.mp (Finset.mem_filter.mp hz).2
        exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hlt)
      · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.mem_cons_self _ _),
           WithTop.coe_lt_coe.mpr (Fin.castSucc_lt_succ (i := t))⟩)
    rw [hpick, Multiset.erase_cons_head]
  | B, x :: xs₁, xs₂, hlen, h1 => by
    simp only [List.length_cons] at hlen
    have h0 : (0 : Fin (d + 1)) ∈ B := Multiset.count_pos.mp (by omega)
    have hx := h1 x List.mem_cons_self
    have hfilt : ((t.castSucc ::ₘ B).toFinset.filter fun z ↦ WithTop.some z < x) =
        (B.toFinset.filter fun z ↦ WithTop.some z < x) := by
      ext z; simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons]
      refine ⟨fun ⟨hz, hlt⟩ ↦ ⟨hz.resolve_left fun hEq ↦ ?_, hlt⟩, fun ⟨hz, hlt⟩ ↦ ⟨Or.inr hz, hlt⟩⟩
      subst hEq; exact not_lt.mpr hx.2 hlt
    have hpick : colStepPick (t.castSucc ::ₘ B) x = colStepPick B x := by
      rw [colStepPick_def, colStepPick_def, hfilt]
    set y := colStepPick B x
    have hy_spec := colStepPick_spec h0 hx.1
    have hyne : y ≠ t.castSucc := fun hEq ↦ not_lt.mpr hx.2 (hEq ▸ hy_spec.2.1)
    have herase : (t.castSucc ::ₘ B).erase y = t.castSucc ::ₘ (B.erase y) :=
      Multiset.erase_cons_tail _ hyne.symm
    have hcnt : xs₁.length ≤ (B.erase y).count 0 := by
      by_cases hy0 : y = 0
      · rw [hy0, Multiset.count_erase_self]; omega
      · rw [Multiset.count_erase_of_ne (Ne.symm hy0)]; omega
    simp only [List.cons_append, colBumpList_cons, hpick, herase]
    rw [colBumpList_insert_pred t (B.erase y) xs₁ xs₂ hcnt
      (fun z hz ↦ h1 z (List.mem_cons_of_mem x hz)), Multiset.cons_swap]

private theorem colBumpList_map_orderEmb {d₁ d₂ : ℕ} (e : Fin (d₁ + 1) ↪o Fin (d₂ + 1)) :
    ∀ (B : Multiset (Fin (d₁ + 1))) (xs : List (WithTop (Fin (d₁ + 1)))),
      xs.length ≤ B.count 0 → (∀ x ∈ xs, WithTop.some (0 : Fin (d₁ + 1)) < x) →
      (colBumpList (B.map e) (xs.map (WithTop.map e))).1 = (colBumpList B xs).1.map e
  | _, [], _, _ => by simp
  | B, x :: xs, hlen, hpos => by
    simp only [List.length_cons] at hlen
    have h0 : (0 : Fin (d₁ + 1)) ∈ B := Multiset.count_pos.mp (by omega)
    have hy_spec := colStepPick_spec h0 (hpos x List.mem_cons_self)
    set y := colStepPick B x
    have hpick : colStepPick (B.map e) (WithTop.map e x) = e y := by
      rw [colStepPick_def]; refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun z hz ↦ ?_
        obtain ⟨hzM, hzx⟩ := Finset.mem_filter.mp hz
        obtain ⟨w, hwB, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hzM)
        have hwx : WithTop.some w < x := by
          cases x with
          | top => exact WithTop.coe_lt_top w
          | coe u => exact WithTop.coe_lt_coe.mpr (e.lt_iff_lt.mp (WithTop.coe_lt_coe.mp hzx))
        exact e.monotone (hy_spec.2.2 w hwB hwx)
      · refine Finset.le_sup (f := id) (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem e hy_spec.1), ?_⟩)
        cases x with
        | top => exact WithTop.coe_lt_top _
        | coe u =>
          exact WithTop.coe_lt_coe.mpr (e.lt_iff_lt.mpr (WithTop.coe_lt_coe.mp hy_spec.2.1))
    have herase : (B.map e).erase (e y) = (B.erase y).map e :=
      (Multiset.map_erase e e.injective y B).symm
    have hcnt : xs.length ≤ (B.erase y).count 0 := by
      by_cases hy0 : y = 0
      · rw [hy0, Multiset.count_erase_self]; omega
      · rw [Multiset.count_erase_of_ne (Ne.symm hy0)]; omega
    simp only [List.map_cons, colBumpList_cons, hpick, herase, Multiset.map_cons]
    rw [colBumpList_map_orderEmb e (B.erase y) xs hcnt
      (fun z hz ↦ hpos z (List.mem_cons_of_mem x hz))]

private theorem mem_of_mem_takeWhile {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    dsimp [List.takeWhile] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · assumption
      · exact mem_of_mem_takeWhile h'
    · simp at h

private theorem multiset_sort_insert_split {α : Type*} [LinearOrder α]
    (M : Multiset α) (a : α) :
    ∃ xs₁ xs₂ : List α, M.sort (· ≤ ·) = xs₁ ++ xs₂ ∧
      (a ::ₘ M).sort (· ≤ ·) = xs₁ ++ a :: xs₂ ∧
      (∀ x ∈ xs₁, x < a) ∧ (∀ x ∈ xs₂, a ≤ x) := by
  let l := M.sort (· ≤ ·)
  have hpw : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort M (· ≤ ·)
  refine ⟨l.takeWhile (· < a), l.dropWhile (· < a), List.takeWhile_append_dropWhile.symm,
    ?_, fun x hx ↦ of_decide_eq_true (mem_of_mem_takeWhile (p := fun y ↦ decide (y < a)) hx),
    fun x hx ↦ ?_⟩
  · have hperm : List.Perm ((a ::ₘ M).sort (· ≤ ·))
        (l.takeWhile (· < a) ++ a :: l.dropWhile (· < a)) := by
      refine List.Perm.trans ?_ List.perm_middle.symm
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.cons_coe,
        List.takeWhile_append_dropWhile]
      dsimp only [l]; rw [Multiset.sort_eq]
    have hpw2 : (l.takeWhile (· < a) ++ a :: l.dropWhile (· < a)).Pairwise (· ≤ ·) := by
      rw [← List.takeWhile_append_dropWhile (p := (· < a)) (l := l)] at hpw
      have ⟨hpw1, hpw2, hrel⟩ := List.pairwise_append.mp hpw
      rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hpw1, ⟨fun y hy ↦ ?_, hpw2⟩, fun x hx y hy ↦ ?_⟩
      · cases hd : l.dropWhile (· < a) with
        | nil => rw [hd] at hy; simp at hy
        | cons z zs =>
          have hnz : ¬ (z < a) := by
            simpa [hd] using List.head_dropWhile_not (l := l) (fun x ↦ decide (x < a))
              (by simp [hd])
          rw [hd] at hy hpw2
          rcases List.mem_cons.mp hy with rfl | hys
          · exact not_lt.mp hnz
          · exact (not_lt.mp hnz).trans ((List.pairwise_cons.mp hpw2).1 y hys)
      · rcases List.mem_cons.mp hy with hy_eq | hy'
        · rw [hy_eq]
          exact le_of_lt (of_decide_eq_true (mem_of_mem_takeWhile (p := fun y ↦ decide (y < a)) hx))
        · exact hrel x hx y hy'
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpw2
  · cases hd : l.dropWhile (· < a) with
    | nil => rw [hd] at hx; simp at hx
    | cons z zs =>
      have hnz : ¬ (z < a) := by
        simpa [hd] using List.head_dropWhile_not (l := l) (fun x ↦ decide (x < a)) (by simp [hd])
      rw [← List.takeWhile_append_dropWhile (p := (· < a)) (l := l), hd] at hpw
      have hpw2 := (List.pairwise_append.mp hpw).2.1
      rw [hd] at hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact not_lt.mp hnz
      · exact (not_lt.mp hnz).trans ((List.pairwise_cons.mp hpw2).1 x hxs)

private theorem multiset_sort_add_self {α : Type*} [LinearOrder α] (M : Multiset α) :
    (M + M).sort (· ≤ ·) = (M.sort (· ≤ ·)).flatMap fun x ↦ [x, x] := by
  let l := M.sort (· ≤ ·)
  have hperm_l : (↑(l.flatMap fun x ↦ [x, x]) : Multiset α) = M + M := by
    have hlist : ∀ L : List α,
        (↑(L.flatMap fun x ↦ [x, x]) : Multiset α) = (↑L : Multiset α) + (↑L : Multiset α) := by
      intro L; induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, ← Multiset.cons_coe, ih]
        rw [Multiset.cons_add, Multiset.add_cons]
    dsimp only [l]; rw [hlist, Multiset.sort_eq]
  have hperm : List.Perm ((M + M).sort (· ≤ ·)) (l.flatMap fun x ↦ [x, x]) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hperm_l]
  have hpw_double : ∀ L : List α, L.Pairwise (· ≤ ·) →
      (L.flatMap fun x ↦ [x, x]).Pairwise (· ≤ ·) := by
    intro L hpw; induction L with
    | nil => simp
    | cons a tl ih =>
      obtain ⟨ha, htl⟩ := List.pairwise_cons.mp hpw
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.pairwise_cons]
      have hmem : ∀ y ∈ tl.flatMap (fun x ↦ [x, x]), a ≤ y := fun y hy ↦ by
        obtain ⟨b, hb, hby⟩ := List.mem_flatMap.mp hy
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hby
        exact hby ▸ ha b hb
      refine ⟨fun y hy ↦ ?_, hmem, ih htl⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact le_rfl
      · exact hmem y hy'
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
    (hpw_double l (Multiset.pairwise_sort M (· ≤ ·)))

private theorem multiset_sort_map_orderEmb {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (M : Multiset α) :
    (M.map f).sort (· ≤ ·) = (M.sort (· ≤ ·)).map f := by
  have hperm : List.Perm ((M.map f).sort (· ≤ ·)) ((M.sort (· ≤ ·)).map f) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.sort_eq]
  have hpw : ((M.sort (· ≤ ·)).map f).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((Multiset.pairwise_sort M (· ≤ ·)).imp fun h ↦ f.monotone h)
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpw

private theorem colBumpList_add_preds {d : ℕ} :
    ∀ (n : ℕ) (E : Finset (Fin d)), E.card = n →
      ∀ (B : Multiset (Fin (d + 1))) (M : Multiset (WithTop (Fin (d + 1)))),
        M.card ≤ B.count 0 → (∀ x ∈ M, WithTop.some (0 : Fin (d + 1)) < x) →
        (colBumpList (B + ∑ t ∈ E, ({t.castSucc} : Multiset (Fin (d + 1))))
          ((M + ∑ t ∈ E, ({WithTop.some t.succ} : Multiset (WithTop (Fin (d + 1))))).sort
            (· ≤ ·))).1 =
          (colBumpList B (M.sort (· ≤ ·))).1 +
            ∑ t ∈ E, ({t.castSucc} : Multiset (Fin (d + 1)))
  | 0, E, hcard, B, M, _, _ => by
    rw [Finset.card_eq_zero.mp hcard]; simp
  | n + 1, E, hcard, B, M, hlen, hpos => by
    classical
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    let t := E.min' hne
    have htE : t ∈ E := Finset.min'_mem E hne
    let s := E.erase t
    have hts : t ∉ s := Finset.notMem_erase t E
    have hE : insert t s = E := Finset.insert_erase htE
    have hscard : s.card = n := by rw [Finset.card_erase_of_mem htE, hcard]; omega
    rw [← hE, Finset.sum_insert hts, Finset.sum_insert hts]
    set B' := B + ∑ u ∈ s, ({u.castSucc} : Multiset (Fin (d + 1)))
    set S_s := ∑ u ∈ s, ({WithTop.some u.succ} : Multiset (WithTop (Fin (d + 1))))
    set M' := M + S_s
    have hB_eq : B + ({t.castSucc} + ∑ u ∈ s, ({u.castSucc} : Multiset (Fin (d + 1)))) =
        t.castSucc ::ₘ B' := by
      simp only [B', Multiset.singleton_add, Multiset.add_cons]
    have hM_eq : M + ({WithTop.some t.succ} + S_s) = WithTop.some t.succ ::ₘ M' := by
      simp only [M', Multiset.singleton_add, Multiset.add_cons]
    rw [hB_eq, hM_eq]
    obtain ⟨xs₁, xs₂, hsort, hsort_ins, hlt, _⟩ :=
      multiset_sort_insert_split M' (WithTop.some t.succ)
    rw [hsort_ins]
    have hdisj : ∀ x ∈ xs₁, x ∉ S_s := fun x hx hmem ↦ by
      obtain ⟨u, hus, hxu⟩ := Multiset.mem_sum.mp hmem
      rw [Multiset.mem_singleton] at hxu
      have htu : t < u := lt_of_le_of_ne (Finset.min'_le E u (Finset.mem_of_mem_erase hus))
        (Finset.ne_of_mem_erase hus).symm
      have h1 : x < WithTop.some t.succ := hlt x hx
      rw [hxu] at h1
      exact not_lt.mpr (WithTop.coe_lt_coe.mpr (Fin.succ_lt_succ_iff.mpr htu)).le h1
    have hle_M : (↑xs₁ : Multiset (WithTop (Fin (d + 1)))) ≤ M := by
      rw [Multiset.le_iff_count]; intro a
      by_cases ha : a ∈ xs₁
      · have hzero : S_s.count a = 0 := Multiset.count_eq_zero.mpr (hdisj a ha)
        have hle_M' : (↑xs₁ : Multiset _).count a ≤ M'.count a := by
          have heq : (↑xs₁ : Multiset _) + (↑xs₂ : Multiset _) = M' := by
            rw [Multiset.coe_add, ← hsort, Multiset.sort_eq]
          rw [← heq, Multiset.count_add]; omega
        rw [Multiset.count_add, hzero, add_zero] at hle_M'; exact hle_M'
      · rw [Multiset.coe_count, List.count_eq_zero.mpr ha]; exact Nat.zero_le _
    have hxs₁_len : xs₁.length ≤ B'.count 0 := by
      have hc1 : xs₁.length ≤ M.card := by
        simpa only [Multiset.coe_card] using Multiset.card_le_card hle_M
      have hB0 : B.count 0 ≤ B'.count 0 := by simp [B']
      omega
    have hxs₁_spec : ∀ x ∈ xs₁, WithTop.some (0 : Fin (d + 1)) < x ∧ x ≤ WithTop.some t.castSucc :=
      fun x hx ↦ by
        have hxM : x ∈ M := Multiset.mem_of_le hle_M hx
        refine ⟨hpos x hxM, ?_⟩
        have h1 := hlt x hx
        cases x with
        | top => exact absurd h1 (not_lt.mpr le_top)
        | coe w =>
          have hw : w < t.succ := WithTop.coe_lt_coe.mp h1
          exact WithTop.coe_le_coe.mpr (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hw))
    rw [colBumpList_insert_pred t B' xs₁ xs₂ hxs₁_len hxs₁_spec, ← hsort,
      colBumpList_add_preds n s hscard B M hlen hpos]
    simp only [Multiset.singleton_add, Multiset.add_cons]

/-! ### Remark 3.5 Item (3): `X = ℙ_e`, `colGrowthRules` (`INSERT*`), and `INSERT2` -/

private theorem odd_row_mem_removableRows {lam μ : YoungDiagram} (hμ : μ ∈ evenRowPartitions)
    (hint : lam.InterlacedBy μ) {r : ℕ} (hodd : Odd (lam.rowLen r)) :
    r ∈ removableRows lam lam ∧ (0 < r → r - 1 ∈ removableRows lam lam) := by
  have h1 := YoungDiagram.interlacedBy_iff.mp hint r
  obtain ⟨m, hm⟩ := mem_evenRowPartitions.mp hμ r
  obtain ⟨k, hk⟩ := hodd
  have hr : r ∈ removableRows lam lam := by
    rw [mem_removableRows]; simp only [min_self, max_self]; omega
  refine ⟨hr, fun hpos ↦ ?_⟩
  rw [mem_removableRows]; simp only [min_self, max_self]
  have h2 := YoungDiagram.interlacedBy_iff.mp hint (r - 1)
  obtain ⟨m', hm'⟩ := mem_evenRowPartitions.mp hμ (r - 1)
  rw [show r - 1 + 1 = r by omega] at h2 ⊢; omega

private theorem removableRows_half_subset (lam : YoungDiagram) :
    removableRows (lamMinus lam) (lamPlus lam) ⊆ removableRows lam lam := by
  intro r hr
  rw [mem_removableRows] at hr ⊢
  simp only [min_self, max_self, rowLen_lamMinus, rowLen_lamPlus] at hr ⊢
  omega

private theorem remRowAt_mem (lam rho : YoungDiagram) (t : Fin (removableRows lam rho).card) :
    remRowAt lam rho t ∈ removableRows lam rho := by
  rw [remRowAt_def]; exact Finset.orderEmbOfFin_mem (removableRows lam rho) rfl t

private theorem remRowAt_strictMono (lam rho : YoungDiagram) :
    StrictMono (remRowAt lam rho) :=
  (remRowAt lam rho).strictMono

private theorem projDownUnion_evenRow_eq_empty_of_not {lam : YoungDiagram} {K : ℕ}
    (h : ¬ (oddRowCount lam ≤ K ∧ Even (K - oddRowCount lam))) :
    projDownUnion evenRowPartitions evenRowIndexSet lam K = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hμ ↦ by
    obtain ⟨j, hj, hμj⟩ := mem_projDownUnion.mp hμ; rw [mem_evenRowIndexSet] at hj
    have hj_odd : oddRowCount lam ≤ j ∧ Even (j - oddRowCount lam) := by
      by_contra hnot; rw [projDownSet_evenRow_eq_empty_of_not hnot] at hμj; simp at hμj
    obtain ⟨a, _⟩ := hj_odd.2; obtain ⟨b, _⟩ := hj.2; exact h ⟨by omega, ⟨a + b, by omega⟩⟩

private theorem boundedSSYT_heq {n : ℕ} {μ₁ μ₂ : YoungDiagram} (hμ : μ₁ = μ₂)
    {T₁ : TauCeti.BoundedSSYT n μ₁} {T₂ : TauCeti.BoundedSSYT n μ₂}
    (h : ∀ r c, T₁.1 r c = T₂.1 r c) : HEq T₁ T₂ := by
  subst hμ; exact heq_of_eq (Subtype.ext (DFunLike.ext _ _ fun r ↦ funext fun c ↦ h r c))

/-- Pointwise agreement on `ℙ_e`: for every `lam`, `k`, and `μ ∈ projDownUnion ℙ_e ...`, the
projection rule of `evenRowTriangularRules colGrowthRules` equals `colGrowthRules.rule lam lam`. -/
theorem colGrowthRules_eq_evenRowTriangularRules (lam : YoungDiagram) (k : ℕ)
    (μ : YoungDiagram)
    (hμ : μ ∈ projDownUnion evenRowPartitions evenRowIndexSet lam (2 * k + oddRowCount lam))
    (hμ' : μ ∈ downSetUpTo lam lam (2 * k + oddRowCount lam)) :
    ((evenRowTriangularRules colGrowthRules).projRule lam (2 * k + oddRowCount lam) ⟨μ, hμ⟩).1 =
      (colGrowthRules.rule lam lam (2 * k + oddRowCount lam) ⟨μ, hμ'⟩).1 := by
  classical
  let K := 2 * k + oddRowCount lam
  rw [evenRowTriangularRules_projRule_apply]
  set gSub := (evenRowDownUnionEquiv lam k).symm ⟨μ, hμ⟩
  set g := gSub.1
  have hμ_ev : μ ∈ evenRowPartitions := (mem_projDownUnion_iff_card.mp hμ).1
  have hμ_int : lam.InterlacedBy μ := (mem_projDownUnion_iff_card.mp hμ).2.1
  have hμ_eq : μ = doubleRows g :=
    (congrArg Subtype.val ((evenRowDownUnionEquiv lam k).apply_symm_apply ⟨μ, hμ⟩)).symm.trans
      (evenRowDownUnionEquiv_apply lam k gSub)
  have hμ_row : ∀ r, μ.rowLen r = 2 * g.rowLen r := fun r ↦ by rw [hμ_eq, rowLen_doubleRows]
  have hrem_sub : removableRows (lamMinus lam) (lamPlus lam) ⊆ removableRows lam lam :=
    removableRows_half_subset lam
  set dH := (removableRows (lamMinus lam) (lamPlus lam)).card
  set dF := (removableRows lam lam).card
  have hmap_ex : ∀ t : Fin dH, ∃ s : Fin dF,
      remRowAt lam lam s = remRowAt (lamMinus lam) (lamPlus lam) t := fun t ↦
    exists_remRowAt_of_mem (hrem_sub (remRowAt_mem _ _ t))
  let embInner : Fin dH → Fin dF := fun t ↦ (hmap_ex t).choose
  have hembInner_row : ∀ t, remRowAt lam lam (embInner t) =
      remRowAt (lamMinus lam) (lamPlus lam) t := fun t ↦ (hmap_ex t).choose_spec
  have hembInner_strict : StrictMono embInner := fun a b hab ↦
    (remRowAt_strictMono lam lam).lt_iff_lt.mp <| by
      rw [hembInner_row, hembInner_row]; exact remRowAt_strictMono _ _ hab
  let e : Fin (dH + 1) ↪o Fin (dF + 1) :=
    OrderEmbedding.ofStrictMono (Fin.cases 0 fun t ↦ (embInner t).succ) (by
      intro a b hab
      revert hab
      refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro hab
      · exact absurd hab (lt_irrefl _)
      · exact Fin.succ_pos _
      · exact absurd hab (not_lt.mpr (Fin.zero_le _))
      · exact Fin.succ_lt_succ_iff.mpr (hembInner_strict (Fin.succ_lt_succ_iff.mp hab)))
  have he0 : e 0 = 0 := rfl
  have he_succ : ∀ t : Fin dH, e t.succ = (embInner t).succ := fun _ ↦ rfl
  let E : Finset (Fin dF) := Finset.univ.filter fun s ↦ Odd (lam.rowLen (remRowAt lam lam s))
  have hE_card : E.card = oddRowCount lam := by
    rw [oddRowCount_def]
    refine Finset.card_bij (fun s _ ↦ remRowAt lam lam s) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_range.mpr ?_, hs.2⟩
      have hlt : 0 < lam.rowLen (remRowAt lam lam s) := by obtain ⟨m, hm⟩ := hs.2; omega
      exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
    · intro s₁ _ s₂ _ h; exact (remRowAt_strictMono lam lam).injective h
    · intro r hr; rw [Finset.mem_filter] at hr
      obtain ⟨s, hs⟩ := exists_remRowAt_of_mem (odd_row_mem_removableRows hμ_ev hμ_int hr.2).1
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs ▸ hr.2⟩, hs⟩
  have hE_zero_iff : ∀ h0 : 0 < dF,
      (⟨0, h0⟩ : Fin dF) ∈ E ↔ Odd (lam.rowLen 0) := fun h0 ↦ by
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmem := odd_row_mem_removableRows hμ_ev hμ_int h
      by_cases hr0 : remRowAt lam lam ⟨0, h0⟩ = 0
      · rwa [← hr0]
      · exfalso
        obtain ⟨s, hs⟩ := exists_remRowAt_of_mem (hmem.2 (Nat.pos_of_ne_zero hr0))
        have hlt : remRowAt lam lam s < remRowAt lam lam ⟨0, h0⟩ := by rw [hs]; omega
        have := (remRowAt_strictMono lam lam).lt_iff_lt.mp hlt
        exact Nat.not_lt_zero s.1 this
    · obtain ⟨s, hs⟩ := exists_remRowAt_of_mem (odd_row_mem_removableRows hμ_ev hμ_int h).1
      have hs0 : s = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero <| by
        by_contra hpos; push Not at hpos
        have := remRowAt_strictMono lam lam (Fin.lt_def.mpr hpos : (⟨0, h0⟩ : Fin dF) < s)
        omega)
      rwa [← hs0, hs]
  have hE_succ_iff : ∀ s : Fin dF,
      (∃ t ∈ E, t.castSucc = s.succ) ↔ Odd (lam.rowLen (remRowAt lam lam s + 1)) := fun s ↦ by
    refine ⟨?_, fun hodd ↦ ?_⟩
    · rintro ⟨t, htE, hts⟩
      have hodd := (Finset.mem_filter.mp htE).2
      have hpos : 0 < remRowAt lam lam t := by
        have hlt : s.1 < t.1 := by
          have := congrArg Fin.val hts; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
        have := remRowAt_strictMono lam lam (Fin.lt_def.mpr hlt : s < t); omega
      obtain ⟨s', hs'⟩ := exists_remRowAt_of_mem ((odd_row_mem_removableRows hμ_ev hμ_int hodd).2
        hpos)
      have hs'_lt : s' < t := (remRowAt_strictMono lam lam).lt_iff_lt.mp (by rw [hs']; omega)
      have hs_le : s ≤ s' := by
        by_contra hlt; push Not at hlt
        have hst : s < t := Fin.lt_def.mpr (by
          have := congrArg Fin.val hts; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega)
        have h1 := remRowAt_strictMono lam lam hlt
        have h2 := remRowAt_strictMono lam lam hst
        rw [hs'] at h1; omega
      have hs'_eq : s = s' := le_antisymm hs_le (by
        have := congrArg Fin.val hts; simp only [Fin.val_castSucc, Fin.val_succ] at this
        exact Fin.le_iff_val_le_val.mpr (by omega))
      rw [hs'_eq, hs', show remRowAt lam lam t - 1 + 1 = remRowAt lam lam t by omega]; exact hodd
    · obtain ⟨t, ht⟩ := exists_remRowAt_of_mem (odd_row_mem_removableRows hμ_ev hμ_int hodd).1
      have hst : s < t := (remRowAt_strictMono lam lam).lt_iff_lt.mp (by rw [ht]; omega)
      have hts : t.1 = s.1 + 1 := by
        by_contra hne
        have hmid : s.1 + 1 < t.1 := by omega
        let u : Fin dF := ⟨s.1 + 1, by omega⟩
        have h1 := remRowAt_strictMono lam lam (Fin.lt_def.mpr (by dsimp [u]; omega) : s < u)
        have h2 := remRowAt_strictMono lam lam (Fin.lt_def.mpr (by dsimp [u]; omega) : u < t)
        omega
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht ▸ hodd⟩,
        Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ, hts])⟩
  -- Compare B_full and M_full with doubled/embedded B_half and M_half plus odd-row pairs
  let capH := remRowCap (lamMinus lam) (lamPlus lam)
  let capF := remRowCap lam lam
  let RH := remMultiset (lamMinus lam) (lamPlus lam) g
  let RF := remMultiset lam lam μ
  let BH := colBumpingPool capH k - RH
  let BF := colBumpingPool capF K - RF
  let MH := RH.map WithTop.some + Multiset.replicate (k - RH.card) ⊤
  let MF := RF.map WithTop.some + Multiset.replicate (K - RF.card) ⊤
  have hRF_eq : RF = (RH + RH).map e + ∑ t ∈ E, ({t.succ} : Multiset (Fin (dF + 1))) := by
    refine Multiset.ext.mpr (Fin.cases ?_ (fun s ↦ ?_))
    · rw [count_remMultiset_zero, Multiset.count_add, Multiset.count_sum']
      have hsum0 : (∑ t ∈ E, ({t.succ} : Multiset (Fin (dF + 1))).count 0) = 0 :=
        Finset.sum_eq_zero fun t _ ↦
          Multiset.count_eq_zero.mpr (Multiset.mem_singleton.not.mpr (Fin.succ_ne_zero t).symm)
      rw [hsum0, add_zero, ← he0, Multiset.count_map_eq_count' _ _ e.injective 0,
        Multiset.count_add, count_remMultiset_zero]
    · rw [count_remMultiset_succ, Multiset.count_add, Multiset.count_sum']
      have hE_cnt : (∑ t ∈ E, ({t.succ} : Multiset (Fin (dF + 1))).count s.succ) =
          if s ∈ E then 1 else 0 := by
        have h1 : ∀ t ∈ E, ({t.succ} : Multiset (Fin (dF + 1))).count s.succ =
            if t = s then 1 else 0 := fun t _ ↦ by
          by_cases hts : t = s
          · subst hts; simp
          · rw [Multiset.count_singleton, ite_eq_right (fun h ↦ hts (Fin.succ_injective _ h.symm)),
              ite_eq_right hts]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      rw [hE_cnt]
      have hmap_cnt : ((RH + RH).map e).count s.succ =
          if h : remRowAt lam lam s ∈ removableRows (lamMinus lam) (lamPlus lam) then
            2 * ((lamMinus lam).rowLen (remRowAt lam lam s) - g.rowLen (remRowAt lam lam s))
          else 0 := by
        by_cases hr : remRowAt lam lam s ∈ removableRows (lamMinus lam) (lamPlus lam)
        · obtain ⟨t, ht⟩ := exists_remRowAt_of_mem hr
          have hs_eq : s.succ = e t.succ := by
            rw [he_succ]; congr 1
            exact (remRowAt_strictMono lam lam).injective ((hembInner_row t).trans ht).symm
          rw [dite_eq_left hr, hs_eq, Multiset.count_map_eq_count' _ _ e.injective t.succ,
            Multiset.count_add, count_remMultiset_succ, ht, rowLen_lamMinus, rowLen_lamPlus]
          have hmin : min (lam.rowLen (remRowAt lam lam s) / 2)
              ((lam.rowLen (remRowAt lam lam s) + 1) / 2) =
              lam.rowLen (remRowAt lam lam s) / 2 := by
            omega
          rw [hmin]; omega
        · rw [dite_eq_right hr, Multiset.count_eq_zero]
          intro hmem; obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp hmem
          refine Fin.cases ?_ (fun t ↦ ?_) w hw
          · intro h0; exact Fin.succ_ne_zero s h0.symm
          · intro ht
            have hs_eq : s = embInner t := Fin.succ_injective _ ht.symm
            exact hr (hs_eq ▸ (hembInner_row t).symm ▸ remRowAt_mem _ _ t)
      rw [hmap_cnt]; simp only [min_self, hμ_row]
      set r := remRowAt lam lam s
      have hlam_r := YoungDiagram.interlacedBy_iff.mp hμ_int r
      rw [hμ_row] at hlam_r
      by_cases hr : r ∈ removableRows (lamMinus lam) (lamPlus lam)
      · rw [dite_eq_left hr, rowLen_lamMinus]
        by_cases hsE : s ∈ E
        · rw [ite_eq_left hsE]
          have hodd_r : Odd (lam.rowLen r) := (Finset.mem_filter.mp hsE).2
          obtain ⟨q, hq⟩ := hodd_r; omega
        · rw [ite_eq_right hsE]
          have hev : Even (lam.rowLen r) := Nat.not_odd_iff_even.mp fun h ↦
            hsE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          obtain ⟨q, hq⟩ := hev; omega
      · rw [dite_eq_right hr]
        simp only [mem_removableRows, rowLen_lamMinus, rowLen_lamPlus] at hr
        have hg_eq : g.rowLen r = lam.rowLen r / 2 := by omega
        by_cases hsE : s ∈ E
        · rw [ite_eq_left hsE]
          have hodd_r : Odd (lam.rowLen r) := (Finset.mem_filter.mp hsE).2
          obtain ⟨q, hq⟩ := hodd_r; omega
        · rw [ite_eq_right hsE]
          have hev : Even (lam.rowLen r) := Nat.not_odd_iff_even.mp fun h ↦
            hsE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          obtain ⟨q, hq⟩ := hev; omega
  have hRF_card : RF.card = 2 * RH.card + oddRowCount lam := by
    rw [hRF_eq, Multiset.card_add, Multiset.card_map, Multiset.card_add, Multiset.card_sum]
    simp only [Multiset.card_singleton, Finset.sum_const, smul_eq_mul, mul_one, hE_card]; omega
  have hRH_le : RH.card ≤ k := by
    have := (remMultisetUpToEquiv (downSetUpTo_nonempty_iff.mp ⟨g, gSub.2⟩) k gSub).2.1
    simpa [RH, remMultisetUpToEquiv_apply_val] using this
  have hMF_eq : MF = (MH + MH).map (WithTop.map e) +
      ∑ t ∈ E, ({WithTop.some t.succ} : Multiset (WithTop (Fin (dF + 1)))) := by
    have hK_sub : K - RF.card = 2 * (k - RH.card) := by omega
    have hmap_sum : (∑ t ∈ E, ({t.succ} : Multiset (Fin (dF + 1)))).map WithTop.some =
        ∑ t ∈ E, ({WithTop.some t.succ} : Multiset (WithTop (Fin (dF + 1)))) := by
      induction E using Finset.induction_on with
      | empty => simp
      | @insert t s hts ih => simp [Finset.sum_insert hts, ih]
    have hmap_comp : ((RH + RH).map e).map WithTop.some =
        ((RH + RH).map WithTop.some).map (WithTop.map e) := by
      rw [Multiset.map_map, Multiset.map_map]; rfl
    have hrep : Multiset.replicate (K - RF.card) (⊤ : WithTop (Fin (dF + 1))) =
        (Multiset.replicate (k - RH.card) (⊤ : WithTop (Fin (dH + 1))) +
          Multiset.replicate (k - RH.card) ⊤).map (WithTop.map e) := by
      rw [← Multiset.replicate_add, Multiset.map_replicate, hK_sub, two_mul]; rfl
    dsimp only [MF, MH]
    rw [hrep, hRF_eq, Multiset.map_add, hmap_sum, hmap_comp]
    simp only [Multiset.map_add]; ac_rfl
  -- Now compare BF with (BH + BH).map e + replicate m0 0 + ∑ t ∈ E, {t.castSucc}
  let c0 : ℕ := (∑ t ∈ E, ({t.castSucc} : Multiset (Fin (dF + 1)))).count 0
  have hc0_le : c0 ≤ oddRowCount lam := by
    have : c0 ≤ (∑ t ∈ E, ({t.castSucc} : Multiset (Fin (dF + 1)))).card :=
      Multiset.count_le_card _ _
    simp only [Multiset.card_sum, Multiset.card_singleton, Finset.sum_const, smul_eq_mul, mul_one,
      hE_card] at this
    exact this
  let m0 : ℕ := oddRowCount lam - c0
  have hBF_eq : BF = (BH + BH).map e + Multiset.replicate m0 0 +
      ∑ t ∈ E, ({t.castSucc} : Multiset (Fin (dF + 1))) := by
    refine Multiset.ext.mpr (Fin.cases ?_ (fun s ↦ ?_))
    · rw [Multiset.count_sub, count_colBumpingPool_zero, count_remMultiset_zero, Nat.sub_zero,
        Multiset.count_add, Multiset.count_add, ← he0,
        Multiset.count_map_eq_count' _ _ e.injective 0, Multiset.count_add, Multiset.count_sub,
        count_colBumpingPool_zero, count_remMultiset_zero, Nat.sub_zero,
        Multiset.count_replicate_self]
      change K = k + k + m0 + c0; omega
    · dsimp only [capF, BF, RF]
      rw [Multiset.count_sub, count_colBumpingPool_succ, remRowCap_apply, count_remMultiset_succ,
        Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
        ite_eq_right (Fin.succ_ne_zero s).symm, add_zero, Multiset.count_sum']
      have hE_pred : (∑ t ∈ E, ({t.castSucc} : Multiset (Fin (dF + 1))).count s.succ) =
          if Odd (lam.rowLen (remRowAt lam lam s + 1)) then 1 else 0 := by
        by_cases hodd : Odd (lam.rowLen (remRowAt lam lam s + 1))
        · rw [ite_eq_left hodd]
          obtain ⟨t0, ht0E, ht0s⟩ := (hE_succ_iff s).mpr hodd
          rw [Finset.sum_eq_single t0 (fun t _ hne ↦ by
              rw [Multiset.count_singleton, ite_eq_right fun heq ↦ hne (Fin.castSucc_injective _
                (heq.symm.trans ht0s.symm))])
            (fun hn ↦ absurd ht0E hn), ht0s, Multiset.count_singleton_self]
        · rw [ite_eq_right hodd]
          refine Finset.sum_eq_zero fun t htE ↦ Multiset.count_eq_zero.mpr fun hmem ↦ ?_
          rw [Multiset.mem_singleton] at hmem
          exact hodd ((hE_succ_iff s).mp ⟨t, htE, hmem.symm⟩)
      rw [hE_pred]
      have hmap_cnt : ((BH + BH).map e).count s.succ =
          if h : remRowAt lam lam s ∈ removableRows (lamMinus lam) (lamPlus lam) then
            2 * (g.rowLen (remRowAt lam lam s) - (lamPlus lam).rowLen (remRowAt lam lam s + 1))
          else 0 := by
        by_cases hr : remRowAt lam lam s ∈ removableRows (lamMinus lam) (lamPlus lam)
        · obtain ⟨t, ht⟩ := exists_remRowAt_of_mem hr
          have hs_eq : s.succ = e t.succ := by
            rw [he_succ]; congr 1
            exact (remRowAt_strictMono lam lam).injective ((hembInner_row t).trans ht).symm
          dsimp only [capH, BH, RH]
          simp only [dite_eq_left hr, hs_eq, Multiset.count_map_eq_count' _ _ e.injective t.succ,
            Multiset.count_add, Multiset.count_sub, count_colBumpingPool_succ, remRowCap_apply,
            count_remMultiset_succ, ht, rowLen_lamMinus, rowLen_lamPlus]
          have h1 := YoungDiagram.interlacedBy_iff.mp hμ_int (remRowAt lam lam s)
          rw [hμ_row] at h1
          have hmin : min (lam.rowLen (remRowAt lam lam s) / 2)
              ((lam.rowLen (remRowAt lam lam s) + 1) / 2) =
              lam.rowLen (remRowAt lam lam s) / 2 := by
            omega
          have hmax : max (lam.rowLen (remRowAt lam lam s + 1) / 2)
              ((lam.rowLen (remRowAt lam lam s + 1) + 1) / 2) =
              (lam.rowLen (remRowAt lam lam s + 1) + 1) / 2 := by omega
          rw [hmin, hmax]; omega
        · rw [dite_eq_right hr, Multiset.count_eq_zero]
          intro hmem; obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp hmem
          refine Fin.cases ?_ (fun t ↦ ?_) w hw
          · intro h0; exact Fin.succ_ne_zero s h0.symm
          · intro ht
            have hs_eq : s = embInner t := Fin.succ_injective _ ht.symm
            exact hr (hs_eq ▸ (hembInner_row t).symm ▸ remRowAt_mem _ _ t)
      rw [hmap_cnt]; simp only [min_self, max_self, hμ_row]
      set r := remRowAt lam lam s
      have hlam_r := YoungDiagram.interlacedBy_iff.mp hμ_int r
      rw [hμ_row] at hlam_r
      by_cases hr : r ∈ removableRows (lamMinus lam) (lamPlus lam)
      · rw [dite_eq_left hr, rowLen_lamPlus]
        by_cases hodd : Odd (lam.rowLen (r + 1))
        · rw [ite_eq_left hodd]; obtain ⟨q, hq⟩ := hodd; omega
        · rw [ite_eq_right hodd]; obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp hodd; omega
      · rw [dite_eq_right hr]
        simp only [mem_removableRows, rowLen_lamMinus, rowLen_lamPlus] at hr
        by_cases hodd : Odd (lam.rowLen (r + 1))
        · rw [ite_eq_left hodd]; obtain ⟨q, hq⟩ := hodd; omega
        · rw [ite_eq_right hodd]; obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp hodd; omega
  -- Apply the colBumpList chain!
  have hMH_card : MH.card = k := by
    simp only [MH, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega
  have hBH_zero : BH.count 0 = k := by
    rw [Multiset.count_sub, count_colBumpingPool_zero, count_remMultiset_zero, Nat.sub_zero]
  have hMH_pos : ∀ x ∈ MH, WithTop.some (0 : Fin (dH + 1)) < x := fun x hx ↦ by
    rcases Multiset.mem_add.mp hx with hx1 | hx2
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx1
      refine WithTop.coe_lt_coe.mpr (Fin.pos_of_ne_zero fun h0 ↦ ?_)
      subst h0; exact (Multiset.count_eq_zero.mp (count_remMultiset_zero _ _ _)) hw
    · rw [Multiset.eq_of_mem_replicate hx2]; exact WithTop.coe_lt_top 0
  have hMH2_pos : ∀ x ∈ (MH + MH).map (WithTop.map e), WithTop.some (0 : Fin (dF + 1)) < x := by
    intro x hx; obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    have hw0 : WithTop.some (0 : Fin (dH + 1)) < w :=
      (Multiset.mem_add.mp hw).elim (hMH_pos w) (hMH_pos w)
    cases w with
    | top => exact WithTop.coe_lt_top 0
    | coe u => exact WithTop.coe_lt_coe.mpr (he0 ▸ e.lt_iff_lt.mpr (WithTop.coe_lt_coe.mp hw0))
  have hMH2_card : ((MH + MH).map (WithTop.map e)).card ≤
      ((BH + BH).map e + Multiset.replicate m0 0).count 0 := by
    rw [Multiset.card_map, Multiset.card_add, hMH_card, Multiset.count_add, ← he0,
      Multiset.count_map_eq_count' _ _ e.injective 0, Multiset.count_add, hBH_zero]
    omega
  have hcol_eq : colInsertMultiset capF K RF =
      (colInsertMultiset capH k RH + colInsertMultiset capH k RH).map e +
        ∑ t ∈ E, ({t.castSucc} : Multiset (Fin (dF + 1))) := by
    rw [colInsertMultiset_def, colInsertMultiset_def]
    change (colBumpList BF (MF.sort (· ≤ ·))).1 = _
    rw [hBF_eq, hMF_eq, colBumpList_add_preds E.card E rfl _ _ hMH2_card hMH2_pos]
    congr 1
    rw [colBumpList_add_replicate_zero m0 ((BH + BH).map e) _ (by
        rw [Multiset.length_sort, Multiset.card_map, Multiset.card_add, hMH_card, ← he0,
          Multiset.count_map_eq_count' _ _ e.injective 0, Multiset.count_add, hBH_zero])
        (fun x hx ↦ hMH2_pos x ((Multiset.mem_sort (· ≤ ·)).mp hx))]
    let eTop : WithTop (Fin (dH + 1)) ↪o WithTop (Fin (dF + 1)) :=
      OrderEmbedding.ofStrictMono (WithTop.map e) fun a b hab ↦ by
        cases a <;> cases b
        · exact absurd hab (lt_irrefl _)
        · exact absurd hab (not_lt.mpr le_top)
        · exact WithTop.coe_lt_top _
        · exact WithTop.coe_lt_coe.mpr (e.lt_iff_lt.mpr (WithTop.coe_lt_coe.mp hab))
    have hsort_map : ((MH + MH).map (WithTop.map e)).sort (· ≤ ·) =
        ((MH + MH).sort (· ≤ ·)).map (WithTop.map e) := multiset_sort_map_orderEmb eTop (MH + MH)
    rw [hsort_map, colBumpList_map_orderEmb e (BH + BH) _ (by
        rw [Multiset.length_sort, Multiset.card_add, hMH_card, Multiset.count_add, hBH_zero])
        (fun x hx ↦ (Multiset.mem_add.mp ((Multiset.mem_sort (· ≤ ·)).mp hx)).elim
          (hMH_pos x) (hMH_pos x)),
      multiset_sort_add_self MH, colBumpList_double BH _ (by
        rw [Multiset.length_sort, hMH_card, hBH_zero])
        (fun x hx ↦ hMH_pos x ((Multiset.mem_sort (· ≤ ·)).mp hx))]
  -- Compare row lengths for every r : ℕ
  apply YoungDiagram.rowLen_injective; ext r; rcases r with _ | r
  · rw [rowLen_doubleRows, rowLen_colGrowthRules_zero gSub.2, rowLen_colGrowthRules_zero hμ',
      max_self, rowLen_lamMinus, rowLen_lamPlus]
    change 2 * (max _ _ + (colInsertMultiset capH k RH).count 0) =
      lam.rowLen 0 + (colInsertMultiset capF K RF).count 0
    rw [hcol_eq, Multiset.count_add, ← he0, Multiset.count_map_eq_count' _ _ e.injective 0,
      Multiset.count_add, Multiset.count_sum']
    have hsum0 : (∑ t ∈ E, ({t.castSucc} : Multiset (Fin (dF + 1))).count 0) =
        if Odd (lam.rowLen 0) then 1 else 0 := by
      by_cases hodd : Odd (lam.rowLen 0)
      · rw [ite_eq_left hodd]
        have hpos : 0 < dF := Finset.card_pos.mpr
          ⟨0, (odd_row_mem_removableRows hμ_ev hμ_int hodd).1⟩
        have h0E : (⟨0, hpos⟩ : Fin dF) ∈ E := (hE_zero_iff hpos).mpr hodd
        rw [Finset.sum_eq_single ⟨0, hpos⟩ (fun t _ hne ↦ by
            rw [Multiset.count_singleton, ite_eq_right fun heq ↦ hne (Fin.ext <| by
              have hv := congrArg Fin.val heq
              rw [Fin.val_zero, Fin.val_castSucc] at hv
              exact hv.symm)])
          (fun hn ↦ absurd h0E hn)]
        simp
      · rw [ite_eq_right hodd]
        refine Finset.sum_eq_zero fun t htE ↦ Multiset.count_eq_zero.mpr fun hmem ↦ ?_
        rw [Multiset.mem_singleton] at hmem
        have ht0 : t = ⟨0, Nat.pos_of_ne_zero (Fin.pos t).ne'⟩ := Fin.ext (by
          have hv := congrArg Fin.val hmem
          rw [Fin.val_zero, Fin.val_castSucc] at hv
          exact hv.symm)
        exact hodd ((hE_zero_iff _).mp (ht0 ▸ htE))
    rw [he0, hsum0]
    by_cases hodd : Odd (lam.rowLen 0)
    · rw [ite_eq_left hodd]; obtain ⟨q, hq⟩ := hodd; omega
    · rw [ite_eq_right hodd]; obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp hodd; omega
  · rw [rowLen_doubleRows, rowLen_colGrowthRules_succ gSub.2 r, rowLen_colGrowthRules_succ hμ' r,
      max_self, rowLen_lamMinus, rowLen_lamPlus]
    change 2 * (max _ _ +
        rowPosDelta (lamMinus lam) (lamPlus lam) (colInsertMultiset capH k RH) r) =
      lam.rowLen (r + 1) + rowPosDelta lam lam (colInsertMultiset capF K RF) r
    have hdelta : rowPosDelta lam lam (colInsertMultiset capF K RF) r =
        2 * rowPosDelta (lamMinus lam) (lamPlus lam) (colInsertMultiset capH k RH) r +
          (if Odd (lam.rowLen (r + 1)) then 1 else 0) := by
      by_cases hrF : r ∈ removableRows lam lam
      · obtain ⟨s, rfl⟩ := exists_remRowAt_of_mem hrF
        rw [rowPosDelta_remRowAt, hcol_eq, Multiset.count_add, Multiset.count_sum']
        have hE_pred : (∑ t ∈ E, ({t.castSucc} : Multiset (Fin (dF + 1))).count s.succ) =
            if Odd (lam.rowLen (remRowAt lam lam s + 1)) then 1 else 0 := by
          by_cases hodd : Odd (lam.rowLen (remRowAt lam lam s + 1))
          · rw [ite_eq_left hodd]
            obtain ⟨t0, ht0E, ht0s⟩ := (hE_succ_iff s).mpr hodd
            rw [Finset.sum_eq_single t0 (fun t _ hne ↦ by
                rw [Multiset.count_singleton, ite_eq_right fun heq ↦ hne (Fin.castSucc_injective _
                  (heq.symm.trans ht0s.symm))])
              (fun hn ↦ absurd ht0E hn), ht0s, Multiset.count_singleton_self]
          · rw [ite_eq_right hodd]
            refine Finset.sum_eq_zero fun t htE ↦ Multiset.count_eq_zero.mpr fun hmem ↦ ?_
            rw [Multiset.mem_singleton] at hmem
            exact hodd ((hE_succ_iff s).mp ⟨t, htE, hmem.symm⟩)
        rw [hE_pred]; congr 1
        by_cases hrH : remRowAt lam lam s ∈ removableRows (lamMinus lam) (lamPlus lam)
        · obtain ⟨t, ht⟩ := exists_remRowAt_of_mem hrH
          have hs_eq : s.succ = e t.succ := by
            rw [he_succ]; congr 1
            exact (remRowAt_strictMono lam lam).injective ((hembInner_row t).trans ht).symm
          rw [hs_eq, Multiset.count_map_eq_count' _ _ e.injective t.succ, Multiset.count_add,
            ← ht, rowPosDelta_remRowAt, two_mul]
        · rw [rowPosDelta_of_notMem _ hrH, mul_zero, Multiset.count_eq_zero]
          intro hmem; obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp hmem
          refine Fin.cases ?_ (fun t ↦ ?_) w hw
          · intro h0; exact Fin.succ_ne_zero s h0.symm
          · intro ht
            have hs_eq : s = embInner t := Fin.succ_injective _ ht.symm
            exact hrH (hs_eq ▸ (hembInner_row t).symm ▸ remRowAt_mem _ _ t)
      · have hrH : r ∉ removableRows (lamMinus lam) (lamPlus lam) := fun h ↦ hrF (hrem_sub h)
        have hnotodd : ¬ Odd (lam.rowLen (r + 1)) := fun hodd ↦
          hrF ((odd_row_mem_removableRows hμ_ev hμ_int hodd).2 (Nat.succ_pos r))
        rw [rowPosDelta_of_notMem _ hrF, rowPosDelta_of_notMem _ hrH, ite_eq_right hnotodd]
    rw [hdelta]
    by_cases hodd : Odd (lam.rowLen (r + 1))
    · rw [ite_eq_left hodd]; obtain ⟨q, hq⟩ := hodd; omega
    · rw [ite_eq_right hodd]; obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp hodd; omega

/-- For any upper-triangular array `C` with even diagonal entries, the rectangular
`colGrowthRules`-growth diagram of `symMatrix C` is a straight triangular
`(evenRowTriangularRules colGrowthRules)`-growth diagram of `C`. -/
theorem isTriangularGrowthDiagram_evenRow_symMatrix {n : ℕ} (C : Fin n → Fin n → ℕ)
    (heven : ∀ i, Even (C i i)) :
    let Λ := skewRSKDiagram colGrowthRules (symMatrix C)
      (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
    IsTriangularGrowthDiagram (evenRowTriangularRules colGrowthRules) C Λ ∧ ∀ j, Λ 0 j = ⊥ := by
  intro Λ
  obtain ⟨hAll, h0⟩ := isTriangularGrowthDiagram_allPart_symMatrix colGrowthRules_isSymmetric C
  have hAll' := (isTriangularGrowthDiagram_def _ _ _).mp hAll
  have hskAll := (isSkewTriangularGrowth_def _ _ _).mp hAll.isSkewTriangularGrowth
  have hbot : (⊥ : YoungDiagram) ∈ evenRowPartitions := bot_mem_evenRowPartitions
  have hdiag : ∀ i : Fin (n + 1), Λ i i ∈ evenRowPartitions := by
    intro i; induction i using Fin.induction with
    | zero => dsimp only [Λ]; rw [h0 0]; exact hbot
    | succ i ih =>
      obtain ⟨hμ', hν'⟩ := hAll'.2.2 i
      rw [projDownUnion_allPartitions] at hμ'
      rw [allPartTriangularRules_projRule_apply] at hν'
      have hlam_int : (Λ i.castSucc i.succ).InterlacedBy (Λ i.castSucc i.castSucc) :=
        hskAll.2.2.1 i.castSucc i le_rfl
      have hcard_le : (Λ i.castSucc i.castSucc).card ≤ (Λ i.castSucc i.succ).card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hlam_int.le)
      change (Λ i.castSucc i.castSucc).card ≤ (Λ i.castSucc i.succ).card at hcard_le
      set K := (Λ i.castSucc i.succ).card - (Λ i.castSucc i.castSucc).card + C i i
      have hμ_ev : Λ i.castSucc i.castSucc ∈
          projDownUnion evenRowPartitions evenRowIndexSet (Λ i.castSucc i.succ) K :=
        mem_projDownUnion_iff_card.mpr ⟨ih, hlam_int,
          (Λ i.castSucc i.succ).card - (Λ i.castSucc i.castSucc).card,
          mem_evenRowIndexSet.mpr ⟨by omega, by
            have := heven i; rwa [show K - ((Λ i.castSucc i.succ).card -
              (Λ i.castSucc i.castSucc).card) = C i i by omega]⟩, by omega⟩
      have hodd_le : oddRowCount (Λ i.castSucc i.succ) ≤ K ∧
          Even (K - oddRowCount (Λ i.castSucc i.succ)) := by
        by_contra hnot
        have hempty := projDownUnion_evenRow_eq_empty_of_not hnot
        rw [hempty] at hμ_ev; exact Finset.notMem_empty _ hμ_ev
      obtain ⟨_, m, hm⟩ := hodd_le
      have hK_eq : K = 2 * m + oddRowCount (Λ i.castSucc i.succ) := by omega
      have hμ_ev' : Λ i.castSucc i.castSucc ∈ projDownUnion evenRowPartitions evenRowIndexSet
          (Λ i.castSucc i.succ) (2 * m + oddRowCount (Λ i.castSucc i.succ)) := hK_eq ▸ hμ_ev
      have hμ'' : Λ i.castSucc i.castSucc ∈ downSetUpTo (Λ i.castSucc i.succ) (Λ i.castSucc i.succ)
          (2 * m + oddRowCount (Λ i.castSucc i.succ)) := hK_eq ▸ hμ'
      have heq := colGrowthRules_eq_evenRowTriangularRules (Λ i.castSucc i.succ) m
        (Λ i.castSucc i.castSucc) hμ_ev' hμ''
      have hmem := (mem_projUpSet.mp ((evenRowTriangularRules colGrowthRules).projRule
        (Λ i.castSucc i.succ) (2 * m + oddRowCount (Λ i.castSucc i.succ)) ⟨_, hμ_ev'⟩).2).1
      have hrule_eq : (colGrowthRules.rule (Λ i.castSucc i.succ) (Λ i.castSucc i.succ)
            (2 * m + oddRowCount (Λ i.castSucc i.succ)) ⟨_, hμ''⟩).1 = Λ i.succ i.succ := by
        have hcongr : ∀ {a b : ℕ} (hab : a = b)
            (h1 : Λ i.castSucc i.castSucc ∈
              downSetUpTo (Λ i.castSucc i.succ) (Λ i.castSucc i.succ) a)
            (h2 : Λ i.castSucc i.castSucc ∈
              downSetUpTo (Λ i.castSucc i.succ) (Λ i.castSucc i.succ) b),
            (colGrowthRules.rule (Λ i.castSucc i.succ) (Λ i.castSucc i.succ) a ⟨_, h1⟩).1 =
            (colGrowthRules.rule (Λ i.castSucc i.succ) (Λ i.castSucc i.succ) b ⟨_, h2⟩).1 := by
          rintro _ _ rfl _ _; rfl
        exact (hcongr hK_eq.symm hμ'' hμ').trans (by simpa only [Λ] using hν'.symm)
      rwa [heq, hrule_eq] at hmem
  rw [isTriangularGrowthDiagram_def]
  refine ⟨⟨by dsimp only [Λ]; rw [h0 0]; exact hbot,
      by simpa only [allPartTriangularRules_toLocalGrowthRules,
        evenRowTriangularRules_toLocalGrowthRules] using hAll'.2.1,
      fun i ↦ ?_⟩, h0⟩
  obtain ⟨hμ', hν'⟩ := hAll'.2.2 i
  rw [projDownUnion_allPartitions] at hμ'
  rw [allPartTriangularRules_projRule_apply] at hν'
  have hlam_int : (Λ i.castSucc i.succ).InterlacedBy (Λ i.castSucc i.castSucc) :=
    hskAll.2.2.1 i.castSucc i le_rfl
  have hcard_le : (Λ i.castSucc i.castSucc).card ≤ (Λ i.castSucc i.succ).card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hlam_int.le)
  change (Λ i.castSucc i.castSucc).card ≤ (Λ i.castSucc i.succ).card at hcard_le
  set K := (Λ i.castSucc i.succ).card - (Λ i.castSucc i.castSucc).card + C i i
  have hμ_ev : Λ i.castSucc i.castSucc ∈
      projDownUnion evenRowPartitions evenRowIndexSet (Λ i.castSucc i.succ) K :=
    mem_projDownUnion_iff_card.mpr ⟨hdiag i.castSucc, hlam_int,
      (Λ i.castSucc i.succ).card - (Λ i.castSucc i.castSucc).card,
      mem_evenRowIndexSet.mpr ⟨by omega, by
        have := heven i; rwa [show K - ((Λ i.castSucc i.succ).card -
          (Λ i.castSucc i.castSucc).card) = C i i by omega]⟩, by omega⟩
  refine ⟨hμ_ev, ?_⟩
  have hodd_le : oddRowCount (Λ i.castSucc i.succ) ≤ K ∧
      Even (K - oddRowCount (Λ i.castSucc i.succ)) := by
    by_contra hnot
    have hempty := projDownUnion_evenRow_eq_empty_of_not hnot
    rw [hempty] at hμ_ev; exact Finset.notMem_empty _ hμ_ev
  obtain ⟨_, m, hm⟩ := hodd_le
  have hK_eq : K = 2 * m + oddRowCount (Λ i.castSucc i.succ) := by omega
  have hcongr1 : ∀ {a b : ℕ} (hab : a = b)
      (h1 : Λ i.castSucc i.castSucc ∈ projDownUnion evenRowPartitions evenRowIndexSet
        (Λ i.castSucc i.succ) a)
      (h2 : Λ i.castSucc i.castSucc ∈ projDownUnion evenRowPartitions evenRowIndexSet
        (Λ i.castSucc i.succ) b),
      ((evenRowTriangularRules colGrowthRules).projRule (Λ i.castSucc i.succ) a ⟨_, h1⟩).1 =
      ((evenRowTriangularRules colGrowthRules).projRule (Λ i.castSucc i.succ) b ⟨_, h2⟩).1 := by
    rintro _ _ rfl _ _; rfl
  have hcongr2 : ∀ {a b : ℕ} (hab : a = b)
      (h1 : Λ i.castSucc i.castSucc ∈ downSetUpTo (Λ i.castSucc i.succ) (Λ i.castSucc i.succ) a)
      (h2 : Λ i.castSucc i.castSucc ∈ downSetUpTo (Λ i.castSucc i.succ) (Λ i.castSucc i.succ) b),
      (colGrowthRules.rule (Λ i.castSucc i.succ) (Λ i.castSucc i.succ) a ⟨_, h1⟩).1 =
      (colGrowthRules.rule (Λ i.castSucc i.succ) (Λ i.castSucc i.succ) b ⟨_, h2⟩).1 := by
    rintro _ _ rfl _ _; rfl
  exact ((hcongr1 hK_eq hμ_ev (hK_eq ▸ hμ_ev)).trans
    ((colGrowthRules_eq_evenRowTriangularRules (Λ i.castSucc i.succ) m _ (hK_eq ▸ hμ_ev)
      (hK_eq ▸ hμ')).trans
      ((hcongr2 hK_eq.symm (hK_eq ▸ hμ') hμ').trans (by simpa only [Λ] using hν'.symm)))).symm

/-- **Remark 3.5, Item (3) (`L2000`)**: for any upper-triangular array `C` with even diagonal
entries, applying column insertion (`colGrowthRules`, Burge's `INSERT*`) to `symMatrix C` produces
an even-row shape `ν ∈ ℙ_e` and coincides identically on the upper triangle `i ≤ j` and final
`P`-tableau with `evenRowTriangularRules colGrowthRules` (Burge's `INSERT2`). -/
theorem remark_3_5_item3 {n : ℕ} (C : Fin n → Fin n → ℕ) (heven : ∀ i, Even (C i i))
    {Λ_tri : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularGrowthDiagram (evenRowTriangularRules colGrowthRules) C Λ_tri)
    (h0 : ∀ j, Λ_tri 0 j = ⊥) :
    let Λ_rect := skewRSKDiagram colGrowthRules (symMatrix C)
      (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
    let rsk := rskEquiv colGrowthRules n n (symMatrix C)
    let tri := triInsertAll (evenRowTriangularRules colGrowthRules) bot_mem_evenRowPartitions C
      ((isValidTriDiag_evenRow C).mpr heven)
    rsk.1 ∈ evenRowPartitions ∧
    (∀ i j : Fin (n + 1), i.1 ≤ j.1 → Λ_tri i j = Λ_rect i j) ∧
    tri.1.1 = rsk.1 ∧ HEq tri.2 rsk.2.1 ∧ rsk.2.1 = rsk.2.2 := by
  intro Λ_rect rsk tri
  have ⟨hRectTri, h0Rect⟩ := isTriangularGrowthDiagram_evenRow_symMatrix C heven
  have hvalid := (isValidTriDiag_evenRow C).mpr heven
  have hupper := isTriangularGrowthDiagram_unique_upper hΛ hRectTri h0 h0Rect hvalid
  have ⟨hsh, hT⟩ := triInsertAll_eq_diagram bot_mem_evenRowPartitions hvalid hRectTri h0Rect
  have ⟨hGR, _, _, hνR, hPR, _⟩ := skewRSKDiagram_spec colGrowthRules (symMatrix C)
    (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥) (default : TauCeti.BoundedSkewSSYT n ⊥ ⊥)
  have hGRsk := (isSkewGrowth_def _ _ _ _).mp ((isGrowthDiagram_def _ _ _).mp hGR).1
  have hPQ : rsk.2.1 = rsk.2.2 := by
    have ht := rskEquiv_transpose colGrowthRules_isSymmetric n n (symMatrix C)
    rw [symMatrix_transpose] at ht
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp ht).2)
  have hν_eq : Λ_rect (Fin.last n) (Fin.last n) = rsk.1 := by
    dsimp only [rsk]; rw [rskEquiv_def]; exact hνR.symm
  have hPeq : HEq tri.2 rsk.2.1 := by
    refine hT.trans (boundedSSYT_heq hν_eq fun r c ↦ ?_)
    have hPspec := hPR (fun i ↦ hGRsk.2.2.1 i (Fin.last n))
    have hrskP : rsk.2.1.1 r c = (TauCeti.BoundedSkewSSYT.botEquiv n _
        (skewRSKEquiv colGrowthRules n n ⊥ ⊥ ⟨⊥, symMatrix C, default, default⟩).2.1).1 r c :=
      congrArg
        (fun x : Σ ν, TauCeti.BoundedSSYT n ν × TauCeti.BoundedSSYT n ν ↦ x.2.1.1 r c)
        (rskEquiv_def colGrowthRules n n (symMatrix C))
    rw [readStraightP_apply, hrskP, TauCeti.BoundedSkewSSYT.botEquiv_apply, hPspec.1 r c,
      readP_apply, h0Rect (Fin.last n)]
    simp [YoungDiagram.mem_cells]
  have hshape_eq : tri.1.1 = rsk.1 := hsh.trans hν_eq
  exact ⟨hshape_eq ▸ tri.1.2, hupper, hshape_eq, hPeq, hPQ⟩

/-! ### Remark 3.5 Items (1), (4), and (5): Burge's `INSERT1`, `INSERT3`, and `INSERT4` -/

private theorem triInsertStep1_eq_insertMultiset (F : LocalGrowthRules) {m : ℕ}
    {μ : YoungDiagram} (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (I : Multiset (Fin m))
    (hI : ∀ r : Fin m, I.count r = col r) :
    (⟨(triInsertStep1 F T col).1.1, (triInsertStep1 F T col).2⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
      ⟨(insertMultiset F T I).1.1, (insertMultiset F T I).2⟩ := by
  have h1 := triInsertStep1Grid_spec F T col
  have h2 := insertMultisetGrid_spec F T I
  have hA : (fun r (_ : Fin 1) ↦ I.count r) = fun r _ ↦ col r := funext fun r ↦ funext fun _ ↦ hI r
  rw [hA] at h2
  have hgrid := isGrowthDiagram_unique_of_top_left h1.1 h2.1
    (fun r ↦ (h1.2.1 r).trans (h2.2.1 r).symm) (fun b ↦ (h1.2.2 b).trans (h2.2.2 b).symm)
  have hchain : ∀ r : Fin (m + 1),
      (ssytToChain (triInsertStep1 F T col).2).1 r =
        (ssytToChain (insertMultiset F T I).2).1 r := fun r ↦ by
    rw [ssytToChain_triInsertStep1, ssytToChain_insertMultiset]
    exact congrFun (congrFun hgrid r) (Fin.last 1)
  have hsh : (triInsertStep1 F T col).1.1 = (insertMultiset F T I).1.1 := by
    have := hchain (Fin.last m)
    rwa [(ssytToChain _).2.2.1, (ssytToChain _).2.2.1] at this
  exact Sigma.ext hsh (boundedSSYT_heq_of_chain hsh _ _ hchain)

private theorem triDualInsertStep1_eq_dualInsertSet (Fstar : LocalDualGrowthRules) {m : ℕ}
    {μ : YoungDiagram} (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1)
    (S : Finset (Fin m)) (hS : ∀ r : Fin m, (if r ∈ S then 1 else 0) = col r) :
    (⟨(triDualInsertStep1 Fstar T col hcol).1.1, (triDualInsertStep1 Fstar T col hcol).2⟩ :
      Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
      ⟨(dualInsertSet Fstar T S).1.1, (dualInsertSet Fstar T S).2⟩ := by
  have h1 := triDualInsertStep1Grid_spec Fstar T col hcol
  have h2 := dualInsertSetGrid_spec Fstar T S
  have hA : (fun r (_ : Fin 1) ↦ if r ∈ S then 1 else 0) = fun r _ ↦ col r :=
    funext fun r ↦ funext fun _ ↦ hS r
  rw [hA] at h2
  have hgrid := isDualGrowthDiagram_unique_of_top_left h1.1 h2.1
    (fun r ↦ (h1.2.1 r).trans (h2.2.1 r).symm) (fun b ↦ (h1.2.2 b).trans (h2.2.2 b).symm)
  have hchain : ∀ r : Fin (m + 1),
      (ssytToChain (triDualInsertStep1 Fstar T col hcol).2).1 r =
        (ssytToChain (dualInsertSet Fstar T S).2).1 r := fun r ↦ by
    rw [ssytToChain_triDualInsertStep1, ssytToChain_dualInsertSet]
    exact congrFun (congrFun hgrid r) (Fin.last 1)
  have hsh : (triDualInsertStep1 Fstar T col hcol).1.1 = (dualInsertSet Fstar T S).1.1 := by
    have := hchain (Fin.last m)
    rwa [(ssytToChain _).2.2.1, (ssytToChain _).2.2.1] at this
  exact Sigma.ext hsh (boundedSSYT_heq_of_chain hsh _ _ hchain)

private theorem finset_sort_pairwise_lt {m : ℕ} (S : Finset (Fin m)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2

private theorem finset_sort_toFinset {m : ℕ} (S : Finset (Fin m)) :
    (S.sort (· ≤ ·)).toFinset = S := by
  ext x; simp only [List.mem_toFinset, Finset.mem_sort]

/-- **Remark 3.5, Item (1) (`L1995`)**: Burge's `INSERT1` algorithm on zero-diagonal arrays `C`
agrees with straight triangular `(evenColTriangularRules rowGrowthRules)`-growth diagrams: each
column step first row-inserts `col` (Step 1) and then uniquely extends `lam` to the even-column
shape `(doubleRows (lamPlus lamᵀ))ᵀ` by placing entry `m` in the horizontal strip of size
`oddRowCount lamᵀ = ∑ r, col r`. -/
theorem remark_3_5_item1 {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ evenColPartitions)
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) :
    let F := evenColTriangularRules rowGrowthRules
    let s1 := triInsertStep1 rowGrowthRules T col
    let res := triInsertColumn F hμ T col 0 (fun _ _ ↦ by simp)
    res.1.1 = (doubleRows (lamPlus s1.1.1.transpose)).transpose ∧
    oddRowCount s1.1.1.transpose = ∑ r : Fin m, col r ∧
    (∀ r c, (r, c) ∈ s1.1.1 → res.2.1 r c = s1.2.1 r c) ∧
    (∀ r c, (r, c) ∈ res.1.1.cells \ s1.1.1.cells → res.2.1 r c = m) := by
  intro F s1 res
  have hsp := triInsertColumn_step2_spec F hμ T col 0 (fun _ _ ↦ by simp)
  dsimp only [F, s1, res] at hsp ⊢
  simp only [evenColTriangularRules_toLocalGrowthRules] at hsp
  have hmem : (triInsertColumn (evenColTriangularRules rowGrowthRules) hμ T col 0
      (fun _ _ ↦ by simp)).1.1 ∈
      projUpSet evenColPartitions (triInsertStep1 rowGrowthRules T col).1.1
        ((triInsertStep1 rowGrowthRules T col).1.1.card - μ.card + 0) :=
    mem_projUpSet_iff_sdiff.mpr
      ⟨(triInsertColumn (evenColTriangularRules rowGrowthRules) hμ T col 0
        (fun _ _ ↦ by simp)).1.2, hsp.2.1, hsp.2.2.1⟩
  rw [projUpSet_evenCol_eq] at hmem
  split_ifs at hmem with hk
  · rw [Finset.mem_singleton] at hmem
    have hs1_eq : ∀ r c, (triInsertStep1
          (evenColTriangularRules rowGrowthRules).toLocalGrowthRules T col).2.1 r c =
        (triInsertStep1 rowGrowthRules T col).2.1 r c := fun r c ↦
      congrArg (fun x : Σ lam : {lam // lam.InterlacedBy μ}, TauCeti.BoundedSSYT m lam.1 ↦
          x.2.1 r c)
        (by rw [evenColTriangularRules_toLocalGrowthRules])
    exact ⟨hmem, hk.symm.trans (hsp.1.trans (add_zero _)),
      fun r c hrc ↦ (hsp.2.2.2.2.1 r c hrc).trans (hs1_eq r c),
      hsp.2.2.2.2.2⟩
  · exact absurd hmem (Finset.notMem_empty _)

/-- Step 1 of Remark 3.5 Item (1) (`INSERT1`): because `rowGrowthRules` is traceable, the
1-column growth step `triInsertStep1` equals sequential row insertion `insertListSeq` of the
column multiset in nondecreasing order. -/
theorem remark_3_5_item1_step_seq {m : ℕ} {μ : YoungDiagram} (T : TauCeti.BoundedSSYT m μ)
    (col : Fin m → ℕ) :
    let I : Multiset (Fin m) := ∑ r : Fin m, Multiset.replicate (col r) r
    let l : List (Fin m) := I.sort (· ≤ ·)
    let s1 := triInsertStep1
      (evenColTriangularRules rowGrowthRules).toLocalGrowthRules T col
    (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
      insertListSeq rowGrowthRules ⟨μ, T⟩ l := by
  intro I l s1
  have hcnt : ∀ r : Fin m, I.count r = col r := fun r ↦ by
    dsimp only [I]
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs1 : (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
      ⟨(triInsertStep1 rowGrowthRules T col).1.1, (triInsertStep1 rowGrowthRules T col).2⟩ := by
    dsimp only [s1]; rw [evenColTriangularRules_toLocalGrowthRules]
  rw [hs1, triInsertStep1_eq_insertMultiset rowGrowthRules T col I hcnt,
    ← Multiset.sort_eq I (· ≤ ·)]
  exact rowGrowthRules_isTraceable T l (Multiset.pairwise_sort I (· ≤ ·))

/-- Full agreement for Remark 3.5 Item (1) (`INSERT1`): iterating `triInsertColumn` with
`evenColTriangularRules rowGrowthRules` matches every straight triangular `ℙ_e'`-growth diagram. -/
theorem remark_3_5_item1_all {n : ℕ} (C : Fin n → Fin n → ℕ) (hzero : ∀ i, C i i = 0)
    {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularGrowthDiagram (evenColTriangularRules rowGrowthRules) C Λ)
    (h0 : ∀ j, Λ 0 j = ⊥) :
    (triInsertAll (evenColTriangularRules rowGrowthRules) bot_mem_evenColPartitions C
      ((isValidTriDiag_zeroDiag C).mpr hzero)).1.1 = Λ (Fin.last n) (Fin.last n) ∧
    HEq (triInsertAll (evenColTriangularRules rowGrowthRules) bot_mem_evenColPartitions C
      ((isValidTriDiag_zeroDiag C).mpr hzero)).2
      (readStraightP Λ (h0 (Fin.last n)) fun i ↦
        ((isSkewTriangularGrowth_def _ _ _).mp hΛ.isSkewTriangularGrowth).2.1 i
          (Fin.last n) i.isLt) :=
  triInsertAll_eq_diagram bot_mem_evenColPartitions ((isValidTriDiag_zeroDiag C).mpr hzero) hΛ h0

/-- Single-column step for Remark 3.5 Item (4) (`L2002`, `INSERT3`): because `dualRowGrowthRules`
is reverse traceable, Step 1 of `triDualInsertColumn` for `oneAsymTriangularRules
dualRowGrowthRules` equals sequential dual row insertion `dualInsertListSeq` of the `{0, 1}`
column entries in strictly decreasing order (`l.reverse`), followed by Step 2 (`asymOneRowStarBij`)
placing `m` in the resulting horizontal strip of size `∑ r, col r`. -/
theorem remark_3_5_item4_step {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ kAsymPartitions 1)
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1) :
    let Fstar := oneAsymTriangularRules dualRowGrowthRules
    let l : List (Fin m) := (Finset.univ.filter fun r : Fin m ↦ col r = 1).sort (· ≤ ·)
    let s1 := triDualInsertStep1 Fstar.toLocalDualGrowthRules T col hcol
    let res := triDualInsertColumn Fstar hμ T col hcol 0 (fun _ _ ↦ by simp)
    (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
      dualInsertListSeq dualRowGrowthRules ⟨μ, T⟩ l.reverse ∧
    res.1.1.InterlacedBy s1.1.1 ∧
    (res.1.1.cells \ s1.1.1.cells).card = ∑ r : Fin m, col r ∧
    (∀ r c, (r, c) ∈ s1.1.1 → res.2.1 r c = s1.2.1 r c) ∧
    (∀ r c, (r, c) ∈ res.1.1.cells \ s1.1.1.cells → res.2.1 r c = m) := by
  intro Fstar l s1 res
  set S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ col r = 1
  have hS : ∀ r : Fin m, (if r ∈ S then 1 else 0) = col r := fun r ↦ by
    have h1 := hcol r
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hr <;> omega
  have hstep1 : (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
      dualInsertListSeq dualRowGrowthRules ⟨μ, T⟩ l.reverse := by
    have hs1 : (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
        ⟨(triDualInsertStep1 dualRowGrowthRules T col hcol).1.1,
          (triDualInsertStep1 dualRowGrowthRules T col hcol).2⟩ := by
      dsimp only [s1, Fstar]; rw [oneAsymTriangularRules_toLocalDualGrowthRules]
    rw [hs1, triDualInsertStep1_eq_dualInsertSet dualRowGrowthRules T col hcol S hS,
      ← finset_sort_toFinset S]
    exact dualRowGrowthRules_isDualReverseTraceable T l (finset_sort_pairwise_lt S)
  have hsp := triDualInsertColumn_step2_spec Fstar hμ T col hcol 0 (fun _ _ ↦ by simp)
  exact ⟨hstep1, hsp.2.1, hsp.2.2.1.trans (hsp.1.trans (add_zero _)),
    hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩

/-- **Remark 3.5, Item (4) (`L2002`)**: Burge's `INSERT3` algorithm on zero-diagonal `{0, 1}`
arrays `C` agrees with straight triangular dual `(oneAsymTriangularRules dualRowGrowthRules)`-growth
diagrams: full iteration matches the straight `readStraightP` tableau, `dualRowGrowthRules` is
reverse traceable, and at every column `k`, Step 1 sequentially dual-row-inserts `{r < k | C r k =
1}` in strictly decreasing order (`l.reverse`), followed by Step 2 (`asymOneRowStarBij`). -/
theorem remark_3_5_item4 {n : ℕ} (C : Fin n → Fin n → ℕ)
    (hoff : ∀ i j : Fin n, i.1 < j.1 → C i j ≤ 1) (hzero : ∀ i, C i i = 0)
    {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularDualGrowthDiagram (oneAsymTriangularRules dualRowGrowthRules) C Λ)
    (h0 : ∀ j, Λ 0 j = ⊥) :
    (triDualInsertAll (oneAsymTriangularRules dualRowGrowthRules) (bot_mem_kAsymPartitions 1) C
      hoff ((isValidTriDiag_zeroDiag C).mpr hzero)).1.1 = Λ (Fin.last n) (Fin.last n) ∧
    HEq (triDualInsertAll (oneAsymTriangularRules dualRowGrowthRules) (bot_mem_kAsymPartitions 1) C
      hoff ((isValidTriDiag_zeroDiag C).mpr hzero)).2
      (readStraightP Λ (h0 (Fin.last n)) fun i ↦
        ((isSkewTriangularDualGrowth_def _ _ _).mp hΛ.isSkewTriangularDualGrowth).2.1 i
          (Fin.last n) i.isLt) ∧
    IsDualReverseTraceable dualRowGrowthRules ∧
    ∀ k : Fin n,
      let prev := triDualInsertPrefix (oneAsymTriangularRules dualRowGrowthRules)
        (bot_mem_kAsymPartitions 1) C hoff ((isValidTriDiag_zeroDiag C).mpr hzero) k.1
        (Nat.le_of_lt k.isLt)
      let col : Fin k.1 → ℕ := fun r ↦ C ⟨r.1, lt_trans r.isLt k.isLt⟩ k
      let hcol : ∀ r, col r ≤ 1 := fun r ↦ hoff ⟨r.1, lt_trans r.isLt k.isLt⟩ k r.isLt
      let l : List (Fin k.1) := (Finset.univ.filter fun r : Fin k.1 ↦ col r = 1).sort (· ≤ ·)
      let s1 := triDualInsertStep1
        (oneAsymTriangularRules dualRowGrowthRules).toLocalDualGrowthRules prev.2 col hcol
      (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT k.1 ν) =
        dualInsertListSeq dualRowGrowthRules ⟨prev.1.1, prev.2⟩ l.reverse := by
  have hall := triDualInsertAll_eq_diagram (bot_mem_kAsymPartitions 1) hoff
    ((isValidTriDiag_zeroDiag C).mpr hzero) hΛ h0
  refine ⟨hall.1, hall.2, dualRowGrowthRules_isDualReverseTraceable, fun k ↦ ?_⟩
  exact (remark_3_5_item4_step
    (triDualInsertPrefix (oneAsymTriangularRules dualRowGrowthRules) (bot_mem_kAsymPartitions 1) C
      hoff ((isValidTriDiag_zeroDiag C).mpr hzero) k.1 (Nat.le_of_lt k.isLt)).1.2
    _ (fun r ↦ C ⟨r.1, lt_trans r.isLt k.isLt⟩ k)
    (fun r ↦ hoff ⟨r.1, lt_trans r.isLt k.isLt⟩ k r.isLt)).1

/-- Single-column step for Remark 3.5 Item (5) (`L2004`, `INSERT4`): because `dualColGrowthRules`
is traceable, Step 1 of `triDualInsertColumn` for `negOneAsymRowTriangularRules dualColGrowthRules`
equals sequential dual column insertion `dualInsertListSeq` of the `{0, 1}` column entries in
strictly increasing order (`l`), followed by Step 2 (`asymNegOneRowStarBij`) placing `m` in the
resulting horizontal strip of size `(∑ r, col r) + diag`. -/
theorem remark_3_5_item5_step {m : ℕ} {μ : YoungDiagram} (hμ : μ ∈ kAsymPartitions (-1))
    (T : TauCeti.BoundedSSYT m μ) (col : Fin m → ℕ) (hcol : ∀ r, col r ≤ 1)
    (diag : ℕ) (hdiag : diag = 0 ∨ diag = 2) :
    let Fstar := negOneAsymRowTriangularRules dualColGrowthRules
    let l : List (Fin m) := (Finset.univ.filter fun r : Fin m ↦ col r = 1).sort (· ≤ ·)
    let s1 := triDualInsertStep1 Fstar.toLocalDualGrowthRules T col hcol
    let hidx : ∀ lam d, d ∈ negOneAsymIndexSet lam (d + diag) := fun _ _ ↦
      mem_negOneAsymIndexSet.mpr (by rcases hdiag with rfl | rfl <;> [left; right] <;> omega)
    let res := triDualInsertColumn Fstar hμ T col hcol diag hidx
    (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
      dualInsertListSeq dualColGrowthRules ⟨μ, T⟩ l ∧
    res.1.1.InterlacedBy s1.1.1 ∧
    (res.1.1.cells \ s1.1.1.cells).card = (∑ r : Fin m, col r) + diag ∧
    (∀ r c, (r, c) ∈ s1.1.1 → res.2.1 r c = s1.2.1 r c) ∧
    (∀ r c, (r, c) ∈ res.1.1.cells \ s1.1.1.cells → res.2.1 r c = m) := by
  intro Fstar l s1 hidx res
  set S : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ col r = 1
  have hS : ∀ r : Fin m, (if r ∈ S then 1 else 0) = col r := fun r ↦ by
    have h1 := hcol r
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hr <;> omega
  have hstep1 : (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
      dualInsertListSeq dualColGrowthRules ⟨μ, T⟩ l := by
    have hs1 : (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT m ν) =
        ⟨(triDualInsertStep1 dualColGrowthRules T col hcol).1.1,
          (triDualInsertStep1 dualColGrowthRules T col hcol).2⟩ := by
      dsimp only [s1, Fstar]; rw [negOneAsymRowTriangularRules_toLocalDualGrowthRules]
    rw [hs1, triDualInsertStep1_eq_dualInsertSet dualColGrowthRules T col hcol S hS,
      ← finset_sort_toFinset S]
    exact dualColGrowthRules_isDualTraceable T l (finset_sort_pairwise_lt S)
  have hsp := triDualInsertColumn_step2_spec Fstar hμ T col hcol diag hidx
  exact ⟨hstep1, hsp.2.1, hsp.2.2.1.trans hsp.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩

/-- **Remark 3.5, Item (5) (`L2004`)**: Burge's `INSERT4` algorithm on `{0, 1}` off-diagonal and
`{0, 2}` diagonal arrays `C` agrees with straight triangular dual
`(negOneAsymRowTriangularRules dualColGrowthRules)`-growth diagrams: full iteration matches the
straight `readStraightP` tableau, `dualColGrowthRules` is traceable, and at every column `k`,
Step 1 sequentially dual-column-inserts `{r < k | C r k = 1}` in strictly increasing order (`l`),
followed by Step 2 (`asymNegOneRowStarBij`). -/
theorem remark_3_5_item5 {n : ℕ} (C : Fin n → Fin n → ℕ)
    (hoff : ∀ i j : Fin n, i.1 < j.1 → C i j ≤ 1) (hdiag : ∀ i, C i i = 0 ∨ C i i = 2)
    {Λ : Fin (n + 1) → Fin (n + 1) → YoungDiagram}
    (hΛ : IsTriangularDualGrowthDiagram (negOneAsymRowTriangularRules dualColGrowthRules) C Λ)
    (h0 : ∀ j, Λ 0 j = ⊥) :
    (triDualInsertAll (negOneAsymRowTriangularRules dualColGrowthRules)
      (bot_mem_kAsymPartitions (-1)) C hoff ((isValidTriDiag_negOneAsym C).mpr hdiag)).1.1 =
      Λ (Fin.last n) (Fin.last n) ∧
    HEq (triDualInsertAll (negOneAsymRowTriangularRules dualColGrowthRules)
      (bot_mem_kAsymPartitions (-1)) C hoff ((isValidTriDiag_negOneAsym C).mpr hdiag)).2
      (readStraightP Λ (h0 (Fin.last n)) fun i ↦
        ((isSkewTriangularDualGrowth_def _ _ _).mp hΛ.isSkewTriangularDualGrowth).2.1 i
          (Fin.last n) i.isLt) ∧
    IsDualTraceable dualColGrowthRules ∧
    ∀ k : Fin n,
      let prev := triDualInsertPrefix (negOneAsymRowTriangularRules dualColGrowthRules)
        (bot_mem_kAsymPartitions (-1)) C hoff ((isValidTriDiag_negOneAsym C).mpr hdiag) k.1
        (Nat.le_of_lt k.isLt)
      let col : Fin k.1 → ℕ := fun r ↦ C ⟨r.1, lt_trans r.isLt k.isLt⟩ k
      let hcol : ∀ r, col r ≤ 1 := fun r ↦ hoff ⟨r.1, lt_trans r.isLt k.isLt⟩ k r.isLt
      let l : List (Fin k.1) := (Finset.univ.filter fun r : Fin k.1 ↦ col r = 1).sort (· ≤ ·)
      let s1 := triDualInsertStep1
        (negOneAsymRowTriangularRules dualColGrowthRules).toLocalDualGrowthRules prev.2 col hcol
      (⟨s1.1.1, s1.2⟩ : Σ ν : YoungDiagram, TauCeti.BoundedSSYT k.1 ν) =
        dualInsertListSeq dualColGrowthRules ⟨prev.1.1, prev.2⟩ l := by
  have hall := triDualInsertAll_eq_diagram (bot_mem_kAsymPartitions (-1)) hoff
    ((isValidTriDiag_negOneAsym C).mpr hdiag) hΛ h0
  refine ⟨hall.1, hall.2, dualColGrowthRules_isDualTraceable, fun k ↦ ?_⟩
  exact (remark_3_5_item5_step
    (triDualInsertPrefix (negOneAsymRowTriangularRules dualColGrowthRules)
      (bot_mem_kAsymPartitions (-1)) C hoff ((isValidTriDiag_negOneAsym C).mpr hdiag) k.1
      (Nat.le_of_lt k.isLt)).1.2
    _ (fun r ↦ C ⟨r.1, lt_trans r.isLt k.isLt⟩ k)
    (fun r ↦ hoff ⟨r.1, lt_trans r.isLt k.isLt⟩ k r.isLt) (C k k) (hdiag k)).1

end Papers.arxiv_2404_04014
