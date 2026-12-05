module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16417.HeapSplitting

/-!
# Singleton Upper-Cone Splitting and `dropOnTop` Gluing

Formalizes reusable singleton-cone splitting and `dropOnTop` gluing invariants for strict
heaps of dimers (`arXiv:2406.16417v2`, Sections 1.3 and 3), together with origin-anchored
half-pyramid helpers and singleton pyramids, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16417

/-- If `minimalDimers H = {(x₀, 0)}`, then `(x₀, 0)` belongs to `H`. -/
theorem mem_origin_of_min {H : Finset (ℤ × ℕ)} {x₀ : ℤ}
    (hmin : minimalDimers H = {(x₀, 0)}) : (x₀, 0) ∈ H :=
  (mem_minimalDimers.mp (hmin ▸ Finset.mem_singleton_self _)).1

/-- Any height-`0` dimer in a heap with unique minimal dimer `(x₀, 0)` equals `(x₀, 0)`. -/
theorem eq_min_of_snd_zero {H : Finset (ℤ × ℕ)} {x₀ : ℤ}
    (hmin : minimalDimers H = {(x₀, 0)}) {p : ℤ × ℕ} (hp : p ∈ H) (hp0 : p.2 = 0) :
    p = (x₀, 0) := by
  have := mem_minimalDimers.mpr ⟨hp, hp0⟩; rwa [hmin, Finset.mem_singleton] at this

/-- A heap of cardinality at most `1` with minimal dimer `(0, 0)` equals `{(0, 0)}`. -/
theorem eq_singleton_zero {H : Finset (ℤ × ℕ)} (hmin : minimalDimers H = {(0, 0)})
    (hc : H.card ≤ 1) : H = {(0, 0)} :=
  Finset.Subset.antisymm (fun x hp ↦ Finset.mem_singleton.mpr
    (Finset.card_le_one.mp hc x hp (0, 0) (mem_origin_of_min hmin)))
    (Finset.singleton_subset_iff.mpr (mem_origin_of_min hmin))

/-- Every occupied column of a half-pyramid anchored at `(0, 0)` is non-positive. -/
theorem halfPyramid_le_zero {H : Finset (ℤ × ℕ)} (hHP : IsHalfPyramid H)
    (hmin : minimalDimers H = {(0, 0)}) {x : ℤ} (hx : x ∈ heapCols H) : x ≤ 0 :=
  (isHalfPyramid_iff.mp hHP).2 x hx 0 (mem_minimalCols.mpr (mem_origin_of_min hmin))

/-- A dimer heap with minimal dimer `(0, 0)` and non-positive columns is a half-pyramid. -/
theorem isHalfPyramid_of_nonpos {H : Finset (ℤ × ℕ)} (hD : IsDimerHeap H)
    (hmin : minimalDimers H = {(0, 0)}) (hle : ∀ x ∈ heapCols H, x ≤ 0) :
    IsHalfPyramid H :=
  isHalfPyramid_iff.mpr ⟨isPyramid_iff.mpr ⟨hD, by simp [hmin]⟩, fun x hx _ hm ↦ by
    have hm0 := mem_minimalDimers.mpr ⟨mem_minimalCols.mp hm, rfl⟩
    rw [hmin, Finset.mem_singleton, Prod.mk.injEq] at hm0; rw [hm0.1]; exact hle x hx⟩

/-- Canonical singleton strict pyramid `{(0, 0)}` of size `1`. -/
def singletonStrictPyramid : StrictPyramid 1 :=
  ⟨{(0, 0)}, isStrictHeap_iff.mpr ⟨isDimerHeap_iff.mpr ⟨fun p hp q hq hpq _ ↦ by
    simp only [Finset.mem_singleton] at hp hq; subst hp hq; exact absurd rfl hpq,
    fun p hp hy ↦ by simp only [Finset.mem_singleton] at hp; subst hp; simp at hy⟩,
    fun p hp hup ↦ by simp at hp hup⟩, by simp [minimalDimers_def], Finset.card_singleton _⟩

/-- Underlying dimer set of `singletonStrictPyramid`. -/
@[simp] theorem singletonStrictPyramid_val : singletonStrictPyramid.1 = {(0, 0)} := by rfl

/-- Canonical singleton strict half-pyramid `{(0, 0)}` of size `1`. -/
def singletonStrictHalfPyramid : StrictHalfPyramid 1 :=
  ⟨singletonStrictPyramid, isHalfPyramid_of_nonpos singletonStrictPyramid.2.1.isDimerHeap
    singletonStrictPyramid.2.2.1 fun _ hx ↦ by
      obtain ⟨y, hy⟩ := mem_heapCols.mp hx
      rw [(Prod.mk.inj (Finset.mem_singleton.mp hy)).1]⟩

/-- Underlying strict pyramid of `singletonStrictHalfPyramid`. -/
@[simp] theorem singletonStrictHalfPyramid_val :
    singletonStrictHalfPyramid.1 = singletonStrictPyramid := by rfl

/-! ### Reusable Singleton Upper-Cone Splitting and `dropOnTop` Gluing -/

private theorem upperCone_mem_eq_or_lt {H : Finset (ℤ × ℕ)} {p₀ q : ℤ × ℕ}
    (hq : q ∈ upperCone H {p₀}) : q = p₀ ∨ p₀.2 < q.2 := by
  obtain ⟨hmem, hr⟩ := mem_upperCone.mp hq; clear hq hmem; induction hr with
  | base _ hS => exact Or.inl (Finset.mem_singleton.mp hS)
  | step _ _ hy _ ih => rcases ih with rfl | hlt; exacts [Or.inr hy, Or.inr (hlt.trans hy)]

private theorem mem_sdiff_upperCone_col_le {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    {x₀ : ℤ} {y₀ : ℕ} (hp₀ : (x₀, y₀) ∈ H) {y : ℕ}
    (hy : (x₀, y) ∈ H \ upperCone H {(x₀, y₀)}) : y + 2 ≤ y₀ := by
  obtain ⟨hyH, hnotU⟩ := Finset.mem_sdiff.mp hy
  have hne : y ≠ y₀ := fun h ↦ hnotU (mem_upperCone.mpr
    ⟨hyH, .base hyH (Finset.mem_singleton.mpr (Prod.ext rfl h))⟩)
  have hlt : y < y₀ := lt_of_le_of_ne (not_lt.mp fun hgt ↦ hnotU (mem_upperCone.mpr
    ⟨hyH, .step (.base hp₀ (Finset.mem_singleton_self _)) hyH hgt (by simp)⟩)) hne
  have hne1 : y + 1 ≠ y₀ := fun h ↦ (isStrictHeap_iff.mp hS).2 (x₀, y) hyH (h ▸ hp₀)
  omega

private theorem dropHeight_sdiff_upperCone_singleton {H : Finset (ℤ × ℕ)} (hH : IsDimerHeap H)
    {x₀ : ℤ} {y₀ : ℕ} (hp₀ : (x₀, y₀) ∈ H) (hy₀ : 0 < y₀) :
    dropHeight (H \ upperCone H {(x₀, y₀)}) x₀ = y₀ := by
  refine le_antisymm ?_ ?_
  · rw [dropHeight_def]; refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨hpL, hpx⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpH, hnotU⟩ := Finset.mem_sdiff.mp hpL
    have hlt : p.2 < y₀ := by
      by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · have hpeq : p = (x₀, y₀) := by_contra fun hne ↦ by
          have := (isDimerHeap_iff.mp hH).1 p hpH (x₀, y₀) hp₀ hne heq.symm
          dsimp at this hpx; omega
        exact hnotU (mem_upperCone.mpr ⟨hpH, .base hpH (Finset.mem_singleton.mpr hpeq)⟩)
      · exact hnotU (mem_upperCone.mpr
          ⟨hpH, .step (.base hp₀ (Finset.mem_singleton_self _)) hpH hgt hpx⟩)
    omega
  · obtain ⟨q, hqH, hqy, hqx⟩ := (isDimerHeap_iff.mp hH).2 (x₀, y₀) hp₀ hy₀
    have hqL : q ∈ H \ upperCone H {(x₀, y₀)} := Finset.mem_sdiff.mpr ⟨hqH, fun hqU ↦ by
      rcases upperCone_mem_eq_or_lt hqU with rfl | _ <;> dsimp at hqy <;> omega⟩
    have := le_dropHeight_of_mem hqL (x := x₀) (by dsimp at hqx ⊢; omega); omega

private theorem dropDimers_take_subset (xs : List ℤ) {a b : ℕ} (hab : a ≤ b) :
    dropDimers (xs.take a) ⊆ dropDimers (xs.take b) := by
  have heq : xs.take b = xs.take a ++ (xs.take b).drop a := by
    have h := (List.take_append_drop a (xs.take b)).symm
    rwa [List.take_take, min_eq_left hab] at h
  rw [heq, ← dropOnTop_empty, ← dropOnTop_empty, dropOnTop_append, dropOnTop_empty]
  exact subset_dropOnTop _ _

private theorem minimalDimers_reDrop_upperCone_singleton {H : Finset (ℤ × ℕ)} (hH : IsDimerHeap H)
    {x₀ : ℤ} {y₀ : ℕ} (hp₀ : (x₀, y₀) ∈ H) :
    minimalDimers (reDrop (upperCone H {(x₀, y₀)})) = {(x₀, 0)} := by
  set U := upperCone H {(x₀, y₀)}; set M := heapSortedPairs U
  obtain ⟨hMmap, hMnod, hMmem, _⟩ := heapSortedPairs_subset_spec hH (upperCone_subset H _)
  have hMle := heapSortedPairs_pairwise_le U
  have hidx0 : ∀ k, ∀ hk : k < M.length, M[k] = (x₀, y₀) → k = 0 := fun k hk hr0 ↦ by
    by_contra hkpos; have h0M : 0 < M.length := by omega
    have hle : M[0].2 ≤ M[k].2 := (List.pairwise_iff_getElem.mp hMle) 0 k h0M hk (by omega)
    rcases upperCone_mem_eq_or_lt ((hMmem M[0]).mp (List.getElem_mem h0M)) with h | hlt
    · exact (List.pairwise_iff_getElem.mp hMnod) 0 k h0M hk (by omega) (h.trans hr0.symm)
    · rw [hr0] at hle; dsimp at hle; omega
  have hmin_sub : ∀ k ≤ M.length,
      minimalDimers (dropDimers ((M.take k).map Prod.fst)) ⊆ {(x₀, 0)} := by
    intro k hk; induction k with
    | zero => simp [minimalDimers_def]
    | succ k ih =>
      have hkM : k < M.length := by omega
      simp only [List.take_add_one, List.getElem?_eq_getElem hkM, Option.toList_some,
        List.map_append, List.map_singleton, dropDimers_append_singleton]
      by_cases hr0 : M[k] = (x₀, y₀)
      · obtain rfl : k = 0 := hidx0 k hkM hr0
        rw [List.take_zero, List.map_nil, dropDimers_nil, dropOneDimer_empty, hr0]
        simp [minimalDimers_def]
      · have hpred : ∃ p ∈ U, p.2 < M[k].2 ∧ (M[k].1 - p.1).natAbs ≤ 1 := by
          cases (mem_upperCone.mp ((hMmem M[k]).mp (List.getElem_mem hkM))).2 with
          | base _ hS => exact absurd (Finset.mem_singleton.mp hS) hr0
          | @step p _ hrp _ hy hx => exact ⟨p, mem_upperCone.mpr ⟨hrp.mem, hrp⟩, hy, hx⟩
        obtain ⟨p, hpU, hpy, hpx⟩ := hpred
        obtain ⟨j, hjM, hjp⟩ := List.mem_iff_getElem.mp ((hMmem p).mpr hpU)
        have hjk : j < k := lt_of_not_ge fun hkj ↦ by
          rcases eq_or_lt_of_le hkj with rfl | hlt
          · rw [hjp] at hpy; exact lt_irrefl _ hpy
          · have hle := (List.pairwise_iff_getElem.mp hMle) k j hkM hjM hlt
            change M[k].2 ≤ M[j].2 at hle; rw [hjp] at hle; omega
        have hp_col : p.1 ∈ heapCols (dropDimers ((M.take k).map Prod.fst)) := by
          rw [heapCols_dropDimers, List.mem_toFinset, List.mem_map]
          exact ⟨p, List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega,
            by rw [List.getElem_take, hjp]⟩, rfl⟩
        obtain ⟨y, hy⟩ := mem_heapCols.mp hp_col
        have hdh : 0 < dropHeight (dropDimers ((M.take k).map Prod.fst)) M[k].1 :=
          Nat.lt_of_lt_of_le (Nat.succ_pos y)
            (le_dropHeight_of_mem hy (x := M[k].1) (by dsimp; omega))
        intro q hq; simp only [mem_minimalDimers, mem_dropOneDimer] at hq
        rcases hq with ⟨rfl | hD, hq0⟩
        · exact absurd hq0 (Nat.ne_of_gt hdh)
        · exact ih (by omega) (mem_minimalDimers.mpr ⟨hD, hq0⟩)
  have h0U : (x₀, y₀) ∈ U := mem_upperCone.mpr ⟨hp₀, .base hp₀ (Finset.mem_singleton_self _)⟩
  obtain ⟨j, hjM, hj⟩ := List.mem_iff_getElem.mp ((hMmem _).mpr h0U)
  obtain rfl : j = 0 := hidx0 j hjM hj
  have hmemR : (x₀, 0) ∈ reDrop U := by
    have h1 : (M.map Prod.fst).take 1 = [x₀] := by
      rw [← List.map_take, List.take_one,
        List.head?_eq_some_head (List.ne_nil_of_length_pos hjM),
        Option.toList_some, ← List.getElem_zero hjM, hj, List.map_singleton]
    have hsub := dropDimers_take_subset (M.map Prod.fst) (a := 1)
      (b := (M.map Prod.fst).length) (by rw [List.length_map]; exact hjM)
    rw [h1] at hsub
    rw [List.take_length, hMmap, ← reDrop_def] at hsub
    exact hsub (by simp)
  refine Finset.Subset.antisymm ?_
    (Finset.singleton_subset_iff.mpr (mem_minimalDimers.mpr ⟨hmemR, rfl⟩))
  have hminR := hmin_sub M.length le_rfl
  rwa [List.take_length, hMmap, ← reDrop_def] at hminR

/-- Splitting a strict heap `H` at the upper cone generated by `(x₀, y₀) ∈ H` with `0 < y₀`. -/
theorem upperCone_singleton_spec {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    {x₀ : ℤ} {y₀ : ℕ} (hp₀ : (x₀, y₀) ∈ H) (hy₀ : 0 < y₀) :
    let U := upperCone H {(x₀, y₀)}
    let L := H \ U
    let R := reDrop U
    IsStrictHeap L ∧ minimalDimers L = minimalDimers H ∧
      dropHeight L x₀ = y₀ ∧ (∀ y, (x₀, y) ∈ L → y + 2 ≤ y₀) ∧
      IsStrictHeap R ∧ minimalDimers R = {(x₀, 0)} ∧
      R.card = U.card ∧ L.card + R.card = H.card ∧
      heapCols R = heapCols U ∧ heapCols H = heapCols L ∪ heapCols R ∧
      dropOnTop L (heapSortedCols R) = H := by
  intro U L R; have hU : U ⊆ H := upperCone_subset H _
  have hLmin : minimalDimers L = minimalDimers H := by
    rw [minimalDimers_sdiff_upperCone]; ext ⟨x, y⟩
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Prod.mk.injEq, mem_minimalDimers]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hH, hy⟩ ↦ ⟨⟨hH, hy⟩, fun ⟨_, hy'⟩ ↦ by omega⟩⟩
  have hRcard : R.card = U.card := card_reDrop hS.isDimerHeap hU
  have hcard : L.card + R.card = H.card := by
    rw [hRcard, Finset.card_sdiff_of_subset hU]; have := Finset.card_le_card hU; omega
  have hRcols : heapCols R = heapCols U := heapCols_reDrop hS.isDimerHeap hU
  have hcols : heapCols H = heapCols L ∪ heapCols R := by
    rw [hRcols]; ext x; simp only [mem_heapCols, Finset.mem_union]
    exact ⟨fun ⟨y, hy⟩ ↦ by
        by_cases hyU : (x, y) ∈ U
        · exact Or.inr ⟨y, hyU⟩
        · exact Or.inl ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyU⟩⟩,
      fun h ↦ h.elim (fun ⟨y, hy⟩ ↦ ⟨y, (Finset.mem_sdiff.mp hy).1⟩)
        fun ⟨y, hy⟩ ↦ ⟨y, hU hy⟩⟩
  have hdrop : dropOnTop L (heapSortedCols R) = H := by
    rw [show R = dropDimers (heapSortedCols U) from reDrop_def U,
      ← dropOnTop_eq_dropOnTop_heapSortedCols, dropOnTop_sdiff_upperCone hS.isDimerHeap]
  exact ⟨isStrictHeap_sdiff_upperCone hS, hLmin,
    dropHeight_sdiff_upperCone_singleton hS.isDimerHeap hp₀ hy₀,
    fun _ hy ↦ mem_sdiff_upperCone_col_le hS hp₀ hy, isStrictHeap_reDrop_upperCone hS,
    minimalDimers_reDrop_upperCone_singleton hS.isDimerHeap hp₀, hRcard, hcard, hRcols, hcols,
    hdrop⟩

private def dropTraceStep (st : Finset (ℤ × ℕ) × List ((ℤ × ℕ) × ℕ)) (q : ℤ × ℕ) :
    Finset (ℤ × ℕ) × List ((ℤ × ℕ) × ℕ) :=
  (dropOneDimer st.1 q.1, st.2 ++ [(q, dropHeight st.1 q.1)])

private theorem mem_dropOnTop_of_forall_ne {x : ℤ} {y : ℕ} {H₀ : Finset (ℤ × ℕ)} :
    ∀ {xs : List ℤ}, (∀ z ∈ xs, z ≠ x) → (x, y) ∈ dropOnTop H₀ xs → (x, y) ∈ H₀
  | [], _, h => by simpa using h
  | z :: xs, hne, h => by
    rw [dropOnTop_cons] at h
    rcases mem_dropOneDimer.mp (mem_dropOnTop_of_forall_ne
        (fun w hw ↦ hne w (List.mem_cons_of_mem z hw)) h) with heq | hH
    · exact absurd (Prod.mk.inj heq).1.symm (hne z (List.mem_cons_self ..))
    · exact hH

private theorem dropTrace_idx_lt {l : List ((ℤ × ℕ) × ℕ)} {a b : (ℤ × ℕ) × ℕ}
    (hle : (l.map Prod.fst).Pairwise (fun u v ↦ u.2 ≤ v.2))
    (hpair : l.Pairwise (fun u v ↦ (u.1.1 - v.1.1).natAbs ≤ 1 → u.2 < v.2))
    (ha : a ∈ l) (hb : b ∈ l) (hlt : a.1.2 < b.1.2) (hab : (a.1.1 - b.1.1).natAbs ≤ 1) :
    a.2 < b.2 := by
  induction l with
  | nil => contradiction
  | cons c l ih =>
    rw [List.map_cons, List.pairwise_cons] at hle; rw [List.pairwise_cons] at hpair
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · omega
    · exact hpair.1 b hb' hab
    · have := hle.1 a.1 (List.mem_map_of_mem ha'); omega
    · exact ih hle.2 hpair.2 ha' hb'

private theorem nodup_of_pairwise_relOrder {l : List (ℤ × ℕ)}
    (hp : l.Pairwise fun a b ↦ (a.1 - b.1).natAbs ≤ 1 → a.2 < b.2) : l.Nodup := by
  have hpair := List.pairwise_iff_getElem.mp hp; rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj heq; have hiL : i < l.length := by omega
  have hget : l[i] = l[j] := by
    rw [List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hj] at heq
    exact Option.some.inj heq
  have := hpair i j hiL hj hij (by rw [hget]; simp); rw [hget] at this; exact lt_irrefl _ this

private theorem dropOnTop_cone_trace_inv {L P₁ : Finset (ℤ × ℕ)} (hLS : IsStrictHeap L)
    (hPS : IsStrictHeap P₁) {x₀ : ℤ} (hPmin : minimalDimers P₁ = {(x₀, 0)})
    (hgap : ∀ y, (x₀, y) ∈ L → y + 2 ≤ dropHeight L x₀) :
    let M := heapSortedPairs P₁; let h₀ := dropHeight L x₀
    ∀ k ≤ M.length,
      let st := (M.take k).foldl dropTraceStep (L, [])
      st.1 = dropOnTop L ((M.take k).map Prod.fst) ∧ IsStrictHeap st.1 ∧
        st.2.map Prod.fst = M.take k ∧
        (∀ p, p ∈ st.1 ↔ p ∈ L ∨ ∃ e ∈ st.2, (e.1.1, e.2) = p) ∧
        (∀ e ∈ st.2, (e.1 = (x₀, 0) → e.2 = h₀) ∧ (0 < e.1.2 → h₀ < e.2)) ∧
        (∀ e ∈ st.2, ∀ b ∈ L, (e.1.1 - b.1).natAbs ≤ 1 → b.2 < e.2) ∧
        st.2.Pairwise (fun e₁ e₂ ↦ (e₁.1.1 - e₂.1.1).natAbs ≤ 1 → e₁.2 < e₂.2) := by
  intro M h₀
  obtain ⟨_, hMnod, hMmem, hMpair⟩ :=
    heapSortedPairs_subset_spec hPS.isDimerHeap Finset.Subset.rfl
  have hMle := heapSortedPairs_pairwise_le P₁
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · exact ⟨by simp, hLS, rfl, fun _ ↦ by simp, fun _ h ↦ False.elim (by simp at h),
        fun _ h ↦ False.elim (by simp at h), .nil⟩
    · have hkM : k < M.length := by omega
      have htake : M.take (k + 1) = M.take k ++ [M[k]] :=
        List.take_add_one ▸ by simp [List.getElem?_eq_getElem hkM]
      obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7⟩ := ih k (Nat.lt_succ_self k) (by omega)
      set r := M[k]; set st := (M.take k).foldl dropTraceStep (L, [])
      have hrP : r ∈ P₁ := (hMmem r).mp (List.getElem_mem hkM)
      have hdrop_spec : (r = (x₀, 0) → dropHeight st.1 r.1 = h₀) ∧
          (∀ y : ℕ, (r.1, y) ∈ st.1 → y + 2 ≤ dropHeight st.1 r.1) ∧
          (0 < r.2 → h₀ < dropHeight st.1 r.1) := by
        rcases Nat.eq_zero_or_pos r.2 with hr0 | hrpos
        · have hr_eq := eq_min_of_snd_zero hPmin hrP hr0
          have hk0 : k = 0 := by
            by_contra hkpos; have h0M : 0 < M.length := by omega
            have hle0 : M[0].2 ≤ r.2 := (List.pairwise_iff_getElem.mp hMle) 0 k h0M hkM (by omega)
            have h0m := eq_min_of_snd_zero hPmin ((hMmem M[0]).mp (List.getElem_mem h0M))
              (by rw [hr_eq] at hle0; omega)
            exact (List.pairwise_iff_getElem.mp hMnod) 0 k h0M hkM (by omega)
              (h0m.trans hr_eq.symm)
          subst hk0; simp only [st, List.take_zero, List.foldl_nil]; rw [hr_eq]
          exact ⟨fun _ ↦ rfl, hgap, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
        · obtain ⟨s, hsP, hsy, hsx⟩ := (isDimerHeap_iff.mp hPS.isDimerHeap).2 r hrP hrpos
          have hs_ne : s.1 ≠ r.1 := fun h ↦ (isStrictHeap_iff.mp hPS).2 s hsP
            (by rw [show (s.1, s.2 + 1) = r from Prod.ext h hsy]; exact hrP)
          obtain ⟨j, hjM, hs_eq⟩ := List.mem_iff_getElem.mp ((hMmem s).mpr hsP)
          have hjk : j < k := lt_of_not_ge fun hkj ↦ by
            rcases eq_or_lt_of_le hkj with rfl | hlt
            · change r = s at hs_eq; rw [hs_eq] at hsy; omega
            · have hle : r.2 ≤ M[j].2 := (List.pairwise_iff_getElem.mp hMle) k j hkM hjM hlt
              rw [hs_eq] at hle; omega
          obtain ⟨hJ1, _⟩ := ih j (by omega) (by omega)
          set stJ := (M.take j).foldl dropTraceStep (L, [])
          have hl_eq : M.take k = M.take j ++ s :: (M.take k).drop (j + 1) := by
            have hdrop := (List.take_append_drop j (M.take k)).symm
            rw [List.take_take, min_eq_left (by omega)] at hdrop
            rwa [List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take,
              hs_eq] at hdrop
          have hst_eq : st.1 = dropOnTop (dropOneDimer stJ.1 s.1)
              (((M.take k).drop (j + 1)).map Prod.fst) := by
            conv_lhs => rw [hI1, hl_eq, List.map_append, List.map_cons, dropOnTop_append,
              dropOnTop_cons, ← hJ1]
          have hsup_s : dropHeight stJ.1 s.1 + 1 ≤ dropHeight st.1 r.1 :=
            le_dropHeight_of_mem
              (hst_eq ▸ subset_dropOnTop _ _ (mem_dropOneDimer.mpr (Or.inl rfl)))
              (by dsimp; omega)
          have h0_le_s : h₀ ≤ dropHeight stJ.1 s.1 := by
            have hj_take : M.take (j + 1) = M.take j ++ [s] := by
              change (heapSortedPairs P₁).take (j + 1) = _
              rw [List.take_add_one, List.getElem?_eq_getElem hjM, hs_eq]; rfl
            have hmem_s : (s, dropHeight stJ.1 s.1) ∈
                ((M.take (j + 1)).foldl dropTraceStep (L, [])).2 := by
              rw [hj_take, List.foldl_append]
              simp only [List.foldl_cons, List.foldl_nil, dropTraceStep,
                List.mem_append, List.mem_singleton]
              right; rfl
            have h5 := (ih (j + 1) (by omega) (by omega)).2.2.2.2.1 _ hmem_s
            rcases Nat.eq_zero_or_pos s.2 with hs0 | hspos
            · exact (h5.1 (eq_min_of_snd_zero hPmin hsP hs0)).ge
            · exact (h5.2 hspos).le
          refine ⟨fun h ↦ by rw [h] at hrpos; omega, fun y hy ↦ ?_, fun _ ↦ by omega⟩
          have hne_cols : ∀ z ∈ ((M.take k).drop (j + 1)).map Prod.fst, z ≠ r.1 := by
            rintro z hz rfl; obtain ⟨q, hq, hqr⟩ := List.mem_map.mp hz
            obtain ⟨m, hm, hqm⟩ := List.mem_iff_getElem.mp hq
            have hlen : j + 1 + m < k := by rw [List.length_drop, List.length_take] at hm; omega
            have hjmM : j + 1 + m < M.length := hlen.trans hkM
            have hget : M[j + 1 + m] = q := by rw [← hqm, List.getElem_drop, List.getElem_take]
            have h1 := (List.pairwise_iff_getElem.mp hMpair) j (j + 1 + m) hjM hjmM (by omega)
            have h2 := (List.pairwise_iff_getElem.mp hMpair) (j + 1 + m) k hjmM hkM hlen
            change (M[j].1 - M[j + 1 + m].1).natAbs ≤ 1 → (M[j].2 : ℤ) < M[j + 1 + m].2 at h1
            change (M[j + 1 + m].1 - r.1).natAbs ≤ 1 → (M[j + 1 + m].2 : ℤ) < r.2 at h2
            rw [hs_eq, hget] at h1; rw [hget] at h2
            have := h1 (by omega); have := h2 (by omega); omega
          have hy_J : (r.1, y) ∈ stJ.1 :=
            (mem_dropOneDimer.mp (mem_dropOnTop_of_forall_ne hne_cols (hst_eq ▸ hy))).elim
              (fun h ↦ absurd (Prod.mk.inj h).1 hs_ne.symm) id
          have hle_s : y + 1 ≤ dropHeight stJ.1 s.1 := le_dropHeight_of_mem hy_J (by dsimp; omega)
          omega
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only [dropTraceStep]
      refine ⟨by rw [List.map_append, List.map_singleton, dropOnTop_append, dropOnTop_cons,
          dropOnTop_nil, hI1],
        isStrictHeap_iff.mpr ⟨hI2.isDimerHeap.dropOneDimer r.1, fun p hp hup ↦ by
          rcases mem_dropOneDimer.mp hp with rfl | hp' <;>
            rcases mem_dropOneDimer.mp hup with hup' | hup'
          · simp at hup'
          · have := le_dropHeight_of_mem hup' (x := r.1) (by simp); omega
          · obtain ⟨hpx, _⟩ := Prod.mk.inj hup'
            have h1 := hdrop_spec.2.1 p.2 (by dsimp only [st]; rw [← hpx]; exact hp')
            dsimp only [st] at h1; omega
          · exact (isStrictHeap_iff.mp hI2).2 p hp' hup'⟩,
        by rw [List.map_append, List.map_singleton, hI3],
        fun p ↦ by
          rw [mem_dropOneDimer, hI4 p]
          constructor
          · rintro (rfl | hpL | ⟨e, he, rfl⟩)
            · exact Or.inr ⟨(r, dropHeight st.1 r.1),
                List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
            · exact Or.inl hpL
            · exact Or.inr ⟨e, List.mem_append_left _ he, rfl⟩
          · rintro (hpL | ⟨e, he, rfl⟩)
            · exact Or.inr (Or.inl hpL)
            · rcases List.mem_append.mp he with he' | he'
              · exact Or.inr (Or.inr ⟨e, he', rfl⟩)
              · rw [List.mem_singleton.mp he']; exact Or.inl rfl,
        fun e he ↦ (List.mem_append.mp he).elim (hI5 e) fun h ↦
          List.mem_singleton.mp h ▸ ⟨hdrop_spec.1, hdrop_spec.2.2⟩,
        fun e he b hb hbx ↦ (List.mem_append.mp he).elim (fun h ↦ hI6 e h b hb hbx) fun h ↦ by
          rw [List.mem_singleton.mp h] at hbx ⊢
          have := le_dropHeight_of_mem ((hI4 b).mpr (Or.inl hb)) (x := r.1)
            (by dsimp at hbx; omega)
          change b.2 < dropHeight st.1 r.1; omega,
        List.pairwise_append.mpr ⟨hI7, List.pairwise_singleton _ _, fun e₁ he₁ e₂ he₂ hx ↦ by
          rw [List.mem_singleton.mp he₂] at hx ⊢
          have := le_dropHeight_of_mem ((hI4 _).mpr (Or.inr ⟨e₁, he₁, rfl⟩)) (x := r.1)
            (by dsimp at hx ⊢; omega)
          change e₁.2 < dropHeight st.1 r.1; omega⟩⟩

/-- Gluing a single-minimal-dimer strict heap `P₁` onto a strict heap `L` at
`(x₀, dropHeight L x₀)` preserves strictness and inverts singleton upper-cone splitting. -/
theorem dropOnTop_cone_spec {L P₁ : Finset (ℤ × ℕ)} (hLS : IsStrictHeap L) (hPS : IsStrictHeap P₁)
    {x₀ : ℤ} (hPmin : minimalDimers P₁ = {(x₀, 0)}) (hpos : 0 < dropHeight L x₀)
    (hgap : ∀ y, (x₀, y) ∈ L → y + 2 ≤ dropHeight L x₀) :
    let H := dropOnTop L (heapSortedCols P₁)
    let h₀ := dropHeight L x₀
    IsStrictHeap H ∧ H.card = L.card + P₁.card ∧ heapCols H = heapCols L ∪ heapCols P₁ ∧
      minimalDimers H = minimalDimers L ∧ (x₀, h₀) ∈ H ∧
      (∀ y, (x₀, y) ∈ H → (x₀, y) ∈ L ∨ h₀ ≤ y) ∧
      H \ upperCone H {(x₀, h₀)} = L ∧ reDrop (upperCone H {(x₀, h₀)}) = P₁ := by
  intro H h₀; set M := heapSortedPairs P₁
  obtain ⟨hMmap, _, hMmem, _⟩ := heapSortedPairs_subset_spec hPS.isDimerHeap Finset.Subset.rfl
  have hMle := heapSortedPairs_pairwise_le P₁
  obtain ⟨hI1, hI2, hI3, hI4, hI5, hI6, hI7⟩ :=
    dropOnTop_cone_trace_inv hLS hPS hPmin hgap M.length le_rfl
  rw [List.take_length] at hI1 hI2 hI3 hI4 hI5 hI6 hI7
  set T := (M.foldl dropTraceStep (L, [])).2
  have hH_eq : (M.foldl dropTraceStep (L, [])).1 = H := by rw [hI1, hMmap]
  rw [hH_eq] at hI2 hI4
  have he_ge_h0 : ∀ e ∈ T, h₀ ≤ e.2 := fun e he ↦ by
    have heP := (hMmem e.1).mp (show e.1 ∈ M from hI3 ▸ List.mem_map_of_mem he)
    rcases Nat.eq_zero_or_pos e.1.2 with hy0 | hypos
    · exact ((hI5 e he).1 (eq_min_of_snd_zero hPmin heP hy0)).ge
    · exact (hI5 e he).2 hypos |>.le
  have hmin : minimalDimers H = minimalDimers L := by
    ext ⟨x, y⟩; simp only [mem_minimalDimers, hI4]
    exact ⟨fun ⟨h, hy⟩ ↦ ⟨h.elim id fun ⟨e, he, heq⟩ ↦ by
        have := he_ge_h0 e he; have := (Prod.mk.inj heq).2; omega, hy⟩,
      fun ⟨hL, hy⟩ ↦ ⟨Or.inl hL, hy⟩⟩
  set Hdrop := (T.map fun e ↦ (e.1.1, e.2)).toFinset
  have hdisj : Disjoint L Hdrop := Finset.disjoint_left.mpr fun p hpL hpD ↦ by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hpD)
    have := hI6 e he _ hpL (by simp); omega
  have hH_union : H = L ∪ Hdrop := by
    ext p; dsimp only [Hdrop]; simp only [hI4, Finset.mem_union, List.mem_toFinset, List.mem_map]
  have hmem_h0 : (x₀, h₀) ∈ Hdrop := by
    have h0M : (x₀, 0) ∈ M := (hMmem _).mpr (mem_origin_of_min hPmin)
    rw [← hI3, List.mem_map] at h0M
    obtain ⟨e, he, heq⟩ := h0M
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨e, he, Prod.ext (by rw [heq]) ((hI5 e he).1 heq)⟩)
  have hU_eq : upperCone H {(x₀, h₀)} = Hdrop := by
    ext p; rw [mem_upperCone]; refine ⟨?_, fun hpD ↦ ?_⟩
    · rintro ⟨hmem, hr⟩; clear hmem; induction hr with
      | @base q _ hS => rw [Finset.mem_singleton.mp hS]; exact hmem_h0
      | @step a b _ hbH _ _ ih =>
        rcases Finset.mem_union.mp (hH_union ▸ hbH) with hbL | hbD
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ih)
          have := hI6 e he b hbL (by dsimp at *; omega); omega
        · exact hbD
    · refine ⟨hH_union ▸ Finset.mem_union_right L hpD, ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hpD)
      have hreach_aux : ∀ y : ℕ, ∀ e : (ℤ × ℕ) × ℕ, e ∈ T → e.1.2 = y →
          ReachableInHeap H {(x₀, h₀)} (e.1.1, e.2) := fun y ↦ by
        induction y using Nat.strong_induction_on with
        | ind y ih =>
          rintro e he rfl
          have heP := (hMmem e.1).mp (show e.1 ∈ M from hI3 ▸ List.mem_map_of_mem he)
          rcases Nat.eq_zero_or_pos e.1.2 with hy0 | hypos
          · have he0 := eq_min_of_snd_zero hPmin heP hy0
            have he_eq : (e.1.1, e.2) = (x₀, h₀) :=
              Prod.ext (by rw [he0]) ((hI5 e he).1 he0)
            rw [he_eq]
            exact .base (hH_union ▸ Finset.mem_union_right L hmem_h0)
              (Finset.mem_singleton_self _)
          · obtain ⟨s, hsP, hsy, hsx⟩ := (isDimerHeap_iff.mp hPS.isDimerHeap).2 e.1 heP hypos
            obtain ⟨e_s, he_s, hse⟩ := List.mem_map.mp (by rw [hI3]; exact (hMmem s).mpr hsP)
            exact .step (ih s.2 (by omega) e_s he_s (congrArg Prod.snd hse))
              (hH_union ▸ Finset.mem_union_right L
                (List.mem_toFinset.mpr (List.mem_map_of_mem he)))
              (dropTrace_idx_lt (hI3.symm ▸ hMle) hI7 he_s he (by rw [hse]; omega)
                (by rw [hse]; omega)) (by rw [hse]; exact hsx)
      exact hreach_aux e.1.2 e he rfl
  have hreDrop : reDrop (upperCone H {(x₀, h₀)}) = P₁ := by
    rw [hU_eq, reDrop_def]; set Ldrop := T.map fun e ↦ (e.1.1, e.2)
    have hLmap : Ldrop.map Prod.fst = heapSortedCols P₁ := by
      have h1 : Ldrop.map Prod.fst = (T.map Prod.fst).map Prod.fst := by
        rw [List.map_map, List.map_map]; rfl
      rw [h1, hI3]; exact hMmap
    have hLpair : Ldrop.Pairwise (fun a b ↦ (a.1 - b.1).natAbs ≤ 1 → (a.2 : ℤ) < b.2) := by
      rw [List.pairwise_map]; exact hI7.imp fun h hab ↦ by exact_mod_cast h hab
    obtain ⟨hDmap, hDnod, hDmem, hDpair⟩ :=
      heapSortedPairs_subset_spec hI2.isDimerHeap (hH_union ▸ Finset.subset_union_right)
    have hdrop_eq := dropOnTop_eq_of_relOrder Prod.fst (fun p : ℤ × ℕ ↦ (p.2 : ℤ))
      (nodup_of_pairwise_relOrder (by rw [List.pairwise_map]; exact hI7)) hDnod
      (fun p ↦ List.mem_toFinset.symm.trans (hDmem p).symm) hLpair hDpair ∅
    rw [dropOnTop_empty, dropOnTop_empty, hLmap, hDmap] at hdrop_eq
    rw [← hdrop_eq, dropDimers_sorted_eq_self hPS.isDimerHeap]
  have hcol_x0 : ∀ y, (x₀, y) ∈ H → (x₀, y) ∈ L ∨ h₀ ≤ y := fun y hy ↦
    (Finset.mem_union.mp (hH_union ▸ hy)).imp id fun hyD ↦ by
      obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hyD)
      exact (Prod.mk.inj heq).2 ▸ he_ge_h0 e he
  exact ⟨hI2, by rw [dropOnTop_card, length_heapSortedCols_of_isDimerHeap hPS.isDimerHeap],
    by rw [heapCols_dropOnTop, toFinset_heapSortedCols_of_isDimerHeap hPS.isDimerHeap],
    hmin, hH_union ▸ Finset.mem_union_right L hmem_h0, hcol_x0,
    by rw [hU_eq, hH_union, Finset.union_sdiff_cancel_right hdisj], hreDrop⟩

end Papers.arxiv_2406_16417
