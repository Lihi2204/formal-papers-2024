module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schager, Michael Wallner, "A
   Bijection between Stacked Directed Polyominoes and Motzkin Paths with Alternative
   Catastrophes", arXiv:2406.16417 (v2), https://arxiv.org/abs/2406.16417, DOI:
   https://doi.org/10.4204/EPTCS.403.34. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16417.HeapSplitting
public import Mathlib.Data.List.Chain

/-!
# Multi-Directed Animals, Stacked Pyramids, and Recursive Decomposition

Formalizes the recursive inverse $\overline{V}$ defining multi-directed animals, pyramidal
factors, stacked pyramids, stacked directed animals, the size-$6$ separating witness, and the
one-step recursive decomposition equivalence for stacked pyramids (`arXiv:2406.16417v2`,
Definitions 12–13), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_16417

open Combinatorics.Grid

/-! ### Recursive Inverse $\overline{V}$ and Multi-Directed Animals -/

/-- Two finite lattice sets are edge-adjacent in `gridGraphZ2`. -/
def SetsGridAdj (A B : Finset (ℤ × ℤ)) : Prop := ∃ u ∈ A, ∃ v ∈ B, gridGraphZ2.Adj u v
theorem setsGridAdj_def (A B : Finset (ℤ × ℤ)) :
    SetsGridAdj A B = ∃ u ∈ A, ∃ v ∈ B, gridGraphZ2.Adj u v := by rfl
@[simp, grind =] theorem setsGridAdj_iff {A B : Finset (ℤ × ℤ)} :
    SetsGridAdj A B ↔ ∃ u ∈ A, ∃ v ∈ B, gridGraphZ2.Adj u v := by rfl
instance instDecidableSetsGridAdj (A B : Finset (ℤ × ℤ)) : Decidable (SetsGridAdj A B) :=
  decidable_of_iff _ setsGridAdj_iff.symm

/-- Largest diagonal shift $s \in \mathbb{Z}$ making `translateAnimal (s, s) A'` edge-adjacent to
`Ak` when pushed downward from large positive shifts. -/
def pushDownShift (A' Ak : Finset (ℤ × ℤ)) : ℤ :=
  let S : Finset ℤ :=
    ((A' ×ˢ Ak).image fun pq ↦ pq.2.1 - pq.1.1) ∪
    ((A' ×ˢ Ak).image fun pq ↦ pq.2.2 - pq.1.2)
  let cand : Finset ℤ := S.filter fun s ↦ SetsGridAdj (translateAnimal (s, s) A') Ak
  if h : cand.Nonempty then cand.max' h else 0
theorem pushDownShift_def (A' Ak : Finset (ℤ × ℤ)) :
    pushDownShift A' Ak =
      let S : Finset ℤ :=
        ((A' ×ˢ Ak).image fun pq ↦ pq.2.1 - pq.1.1) ∪
        ((A' ×ˢ Ak).image fun pq ↦ pq.2.2 - pq.1.2)
      let cand : Finset ℤ := S.filter fun s ↦ SetsGridAdj (translateAnimal (s, s) A') Ak
      if h : cand.Nonempty then cand.max' h else 0 := by rfl

private theorem pushDownShift_spec {A' Ak : Finset (ℤ × ℤ)}
    (hex : ∃ p ∈ A', ∃ q ∈ Ak, ((p.1 - p.2) - (q.1 - q.2)).natAbs = 1) :
    SetsGridAdj (translateAnimal (pushDownShift A' Ak, pushDownShift A' Ak) A') Ak ∧
      ∀ t : ℤ, pushDownShift A' Ak < t → ¬SetsGridAdj (translateAnimal (t, t) A') Ak := by
  set S : Finset ℤ :=
    ((A' ×ˢ Ak).image fun pq ↦ pq.2.1 - pq.1.1) ∪
    ((A' ×ˢ Ak).image fun pq ↦ pq.2.2 - pq.1.2)
  set cand : Finset ℤ := S.filter fun s ↦ SetsGridAdj (translateAnimal (s, s) A') Ak
  have hmem_cand : ∀ s : ℤ, SetsGridAdj (translateAnimal (s, s) A') Ak → s ∈ cand := by
    intro s hs; rw [setsGridAdj_iff] at hs; obtain ⟨u, hu, v, hv, hadj⟩ := hs
    rw [mem_translateAnimal] at hu; rw [gridGraphZ2_adj] at hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_,
      setsGridAdj_iff.mpr ⟨u, mem_translateAnimal.mpr hu, v, hv, gridGraphZ2_adj.mpr hadj⟩⟩
    rcases (show u.1 = v.1 ∨ u.2 = v.2 by omega) with h1 | h2
    · left; refine Finset.mem_image.mpr ⟨(u - (s, s), v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
      simp only [Prod.fst_sub]; omega
    · right; refine Finset.mem_image.mpr ⟨(u - (s, s), v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
      simp only [Prod.snd_sub]; omega
  have hne : cand.Nonempty := by
    obtain ⟨p, hp, q, hq, hdiff⟩ := hex
    rcases (show p.1 - p.2 = q.1 - q.2 + 1 ∨ p.1 - p.2 = q.1 - q.2 - 1 by omega) with h | h
    · refine ⟨q.2 - p.2, hmem_cand (q.2 - p.2) (setsGridAdj_iff.mpr ⟨p + (q.2 - p.2, q.2 - p.2),
        mem_translateAnimal.mpr (by simpa using hp), q, hq, gridGraphZ2_adj.mpr ?_⟩)⟩
      simp only [Prod.fst_add, Prod.snd_add]; omega
    · refine ⟨q.1 - p.1, hmem_cand (q.1 - p.1) (setsGridAdj_iff.mpr ⟨p + (q.1 - p.1, q.1 - p.1),
        mem_translateAnimal.mpr (by simpa using hp), q, hq, gridGraphZ2_adj.mpr ?_⟩)⟩
      simp only [Prod.fst_add, Prod.snd_add]; omega
  have hpush : pushDownShift A' Ak = cand.max' hne := by
    rw [pushDownShift_def]; simp only [S, cand, hne, ↓reduceDIte]
  rw [hpush]; exact ⟨(Finset.mem_filter.mp (Finset.max'_mem cand hne)).2,
    fun t ht hadj ↦ absurd (Finset.le_max' cand t (hmem_cand t hadj)) (not_le.mpr ht)⟩

private theorem latticeAnimal_union_of_adj {A B : Finset (ℤ × ℤ)} (hA : IsLatticeAnimal A)
    (hB : IsLatticeAnimal B) (hadj : SetsGridAdj A B) : IsLatticeAnimal (A ∪ B) := by
  rw [isLatticeAnimal_iff, isPolyomino_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := setsGridAdj_iff.mp hadj
  have hwalkA : ∀ {a b : { u // u ∈ A }}, (polyominoGraph A).Walk a b →
      (polyominoGraph (A ∪ B)).Reachable ⟨a.1, Finset.mem_union_left B a.2⟩
        ⟨b.1, Finset.mem_union_left B b.2⟩ := by
    intro a b w; induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z h _ ih =>
      exact (SimpleGraph.Adj.reachable (by rw [polyominoGraph_adj] at h ⊢; exact h)).trans ih
  have hwalkB : ∀ {a b : { u // u ∈ B }}, (polyominoGraph B).Walk a b →
      (polyominoGraph (A ∪ B)).Reachable ⟨a.1, Finset.mem_union_right A a.2⟩
        ⟨b.1, Finset.mem_union_right A b.2⟩ := by
    intro a b w; induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z h _ ih =>
      exact (SimpleGraph.Adj.reachable (by rw [polyominoGraph_adj] at h ⊢; exact h)).trans ih
  have hsubA : ∀ {x y : ℤ × ℤ} (hx : x ∈ A) (hy : y ∈ A),
      (polyominoGraph (A ∪ B)).Reachable ⟨x, Finset.mem_union_left B hx⟩
        ⟨y, Finset.mem_union_left B hy⟩ := fun {x y} hx hy ↦ by
    obtain ⟨p⟩ := (isLatticeAnimal_iff.mp hA).connected ⟨x, hx⟩ ⟨y, hy⟩
    exact hwalkA p
  have hsubB : ∀ {x y : ℤ × ℤ} (hx : x ∈ B) (hy : y ∈ B),
      (polyominoGraph (A ∪ B)).Reachable ⟨x, Finset.mem_union_right A hx⟩
        ⟨y, Finset.mem_union_right A hy⟩ := fun {x y} hx hy ↦ by
    obtain ⟨p⟩ := (isLatticeAnimal_iff.mp hB).connected ⟨x, hx⟩ ⟨y, hy⟩
    exact hwalkB p
  have hbridge : (polyominoGraph (A ∪ B)).Reachable ⟨u₀, Finset.mem_union_left B hu₀⟩
      ⟨v₀, Finset.mem_union_right A hv₀⟩ :=
    SimpleGraph.Adj.reachable (by rw [polyominoGraph_adj]; exact huv)
  refine ⟨⟨u₀, Finset.mem_union_left B hu₀⟩, ⟨⟨u₀, Finset.mem_union_left B hu₀⟩, fun ⟨w, hw⟩ ↦ ?_⟩⟩
  rcases Finset.mem_union.mp hw with hwA | hwB
  · exact hsubA hu₀ hwA
  · exact hbridge.trans (hsubB hv₀ hwB)

/-- Fuel-bounded recursive inverse $\overline{V}$ from strict connected heaps to lattice animals. -/
def strictConnHeapToAnimalAux : ℕ → Finset (ℤ × ℕ) → Finset (ℤ × ℤ)
  | 0, _ => ∅
  | k + 1, H =>
    if hne : (minimalCols H).Nonempty then
      if (minimalDimers H).card ≤ 1 then
        let m := (minimalCols H).max' hne
        translateAnimal (m, 0) (pyramidToDirectedAnimalSet (translateHeap (-m) H))
      else
        let A' := strictConnHeapToAnimalAux k (leftSubHeap H)
        let Ak := strictConnHeapToAnimalAux k (rightPyramidFactor H)
        translateAnimal (pushDownShift A' Ak, pushDownShift A' Ak) A' ∪ Ak
    else ∅

/-- Recursive inverse $\overline{V}$ from strict connected heaps to square lattice animals. -/
def strictConnHeapToAnimal (H : Finset (ℤ × ℕ)) : Finset (ℤ × ℤ) :=
  strictConnHeapToAnimalAux (minimalDimers H).card H
theorem strictConnHeapToAnimal_def (H : Finset (ℤ × ℕ)) :
    strictConnHeapToAnimal H = strictConnHeapToAnimalAux (minimalDimers H).card H := by rfl

private theorem strictConnHeapToAnimalAux_eq_of_ge :
    ∀ {k₁ k₂ : ℕ} {H : Finset (ℤ × ℕ)}, IsStrictHeap H → IsConnectedHeap H →
      (minimalDimers H).card ≤ k₁ → (minimalDimers H).card ≤ k₂ →
      strictConnHeapToAnimalAux k₁ H = strictConnHeapToAnimalAux k₂ H
  | 0, _, H, hS, hC, h1, _ => by
    have hpos : 0 < (minimalCols H).card :=
      Finset.card_pos.mpr (nonempty_minimalCols_of_isDimerHeap hS.isDimerHeap
        (isConnectedHeap_iff.mp hC).2.1)
    rw [card_minimalCols] at hpos; omega
  | _, 0, H, hS, hC, _, h2 => by
    have hpos : 0 < (minimalCols H).card :=
      Finset.card_pos.mpr (nonempty_minimalCols_of_isDimerHeap hS.isDimerHeap
        (isConnectedHeap_iff.mp hC).2.1)
    rw [card_minimalCols] at hpos; omega
  | k₁ + 1, k₂ + 1, H, hS, hC, h1, h2 => by
    simp only [strictConnHeapToAnimalAux]; split_ifs with hne hle
    · rfl
    · have hk : 2 ≤ (minimalDimers H).card := by omega
      obtain ⟨hPkS, hPkMin, hH'S, hH'C, _, hH'Card, _, _⟩ := split_strict_connected_spec hS hC hk
      have hPkC : IsConnectedHeap (rightPyramidFactor H) :=
        (isPyramid_iff.mpr ⟨hPkS.isDimerHeap, by simp [hPkMin]⟩).isConnectedHeap
      have hPkCard : (minimalDimers (rightPyramidFactor H)).card = 1 := by simp [hPkMin]
      rw [strictConnHeapToAnimalAux_eq_of_ge (k₁ := k₁) (k₂ := k₂) hH'S hH'C (by omega) (by omega),
        strictConnHeapToAnimalAux_eq_of_ge (k₁ := k₁) (k₂ := k₂) hPkS hPkC (by omega) (by omega)]
    · rfl

theorem strictConnHeapToAnimal_of_card_one {H : Finset (ℤ × ℕ)} (h1 : (minimalDimers H).card = 1) :
    let hne : (minimalCols H).Nonempty := Finset.card_pos.mp (by rw [card_minimalCols]; omega)
    let m := (minimalCols H).max' hne
    strictConnHeapToAnimal H =
      translateAnimal (m, 0) (pyramidToDirectedAnimalSet (translateHeap (-m) H)) := by
  have hne : (minimalCols H).Nonempty := Finset.card_pos.mp (by rw [card_minimalCols]; omega)
  rw [strictConnHeapToAnimal_def, h1, strictConnHeapToAnimalAux]; simp [hne, h1]

theorem strictConnHeapToAnimal_of_card_ge_two {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    (hC : IsConnectedHeap H) (hk : 2 ≤ (minimalDimers H).card) :
    let A' := strictConnHeapToAnimal (leftSubHeap H)
    let Ak := strictConnHeapToAnimal (rightPyramidFactor H)
    strictConnHeapToAnimal H =
      translateAnimal (pushDownShift A' Ak, pushDownShift A' Ak) A' ∪ Ak := by
  obtain ⟨hPkS, hPkMin, hH'S, hH'C, _, hH'Card, _, _⟩ := split_strict_connected_spec hS hC hk
  have hPkC : IsConnectedHeap (rightPyramidFactor H) :=
    (isPyramid_iff.mpr ⟨hPkS.isDimerHeap, by simp [hPkMin]⟩).isConnectedHeap
  have hPkCard : (minimalDimers (rightPyramidFactor H)).card = 1 := by simp [hPkMin]
  have hne : (minimalCols H).Nonempty := Finset.card_pos.mp (by rw [card_minimalCols]; omega)
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (minimalDimers H).card ≠ 0)
  rw [strictConnHeapToAnimal_def H, hk_eq, strictConnHeapToAnimalAux]
  simp only [hne, ↓reduceDIte, show ¬((minimalDimers H).card ≤ 1) by omega, ↓reduceIte]
  rw [strictConnHeapToAnimal_def (leftSubHeap H),
    strictConnHeapToAnimal_def (rightPyramidFactor H),
    strictConnHeapToAnimalAux_eq_of_ge (k₁ := k) hH'S hH'C (by omega) le_rfl,
    strictConnHeapToAnimalAux_eq_of_ge (k₁ := k) hPkS hPkC (by omega) le_rfl]

theorem strictConnHeapToAnimal_spec :
    ∀ (k : ℕ) {H : Finset (ℤ × ℕ)}, (minimalDimers H).card = k →
      IsStrictHeap H → IsConnectedHeap H →
      IsLatticeAnimal (strictConnHeapToAnimal H) ∧
        animalToHeapRaw (strictConnHeapToAnimal H) = H ∧
        (∀ p ∈ strictConnHeapToAnimal H,
          p.1 - p.2 ∈ minimalCols H ∨ (p.1 - 1, p.2) ∈ strictConnHeapToAnimal H ∨
            (p.1, p.2 - 1) ∈ strictConnHeapToAnimal H)
  | 0, H, hk, hS, hC => by
    have hpos : 0 < (minimalCols H).card :=
      Finset.card_pos.mpr (nonempty_minimalCols_of_isDimerHeap hS.isDimerHeap
        (isConnectedHeap_iff.mp hC).2.1)
    rw [card_minimalCols] at hpos; omega
  | 1, H, hk, hS, hC => by
    have hne : (minimalCols H).Nonempty := Finset.card_pos.mp (by rw [card_minimalCols]; omega)
    set m := (minimalCols H).max' hne
    have hmin_eq : minimalDimers H = {(m, 0)} := by
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hk
      have hp0 := (mem_minimalDimers.mp (hp ▸ Finset.mem_singleton_self p)).2
      have hm_eq : p.1 = m := by
        have hmc : minimalCols H = {p.1} := by simp [minimalCols_def, hp]
        simp [m, hmc]
      rw [hp]; congr 1; exact Prod.ext hm_eq hp0
    have hHt_strict : IsStrictHeap (translateHeap (-m) H) := by
      refine isStrictHeap_iff.mpr
        ⟨isDimerHeap_translateHoriz (-m) hS.isDimerHeap, fun p hp hup ↦ ?_⟩
      exact (isStrictHeap_iff.mp hS).2 (p.1 - -m, p.2) (mem_translateHeap.mp hp)
        (by simpa using mem_translateHeap.mp hup)
    have hHt_min : minimalDimers (translateHeap (-m) H) = {(0, 0)} := by
      ext ⟨x, y⟩; simp only [mem_minimalDimers, mem_translateHeap, Finset.mem_singleton,
        Prod.mk.injEq]
      have := Finset.ext_iff.mp hmin_eq (x - -m, y)
      simp only [mem_minimalDimers, Finset.mem_singleton, Prod.mk.injEq] at this
      rw [this]; omega
    let P : StrictPyramid (translateHeap (-m) H).card := ⟨translateHeap (-m) H, hHt_strict, hHt_min,
      rfl⟩
    let D := pyramidToDirectedAnimal _ P
    have hA : strictConnHeapToAnimal H = translateAnimal (m, 0) D.1 := by
      rw [strictConnHeapToAnimal_of_card_one hk, pyramidToDirectedAnimal_val]
    rw [hA]
    refine ⟨(isLatticeAnimal_translateAnimal_iff (m, 0) D.1).mpr
      (isDirectedAnimalFrom_iff.mp D.2.1).1, ?_, ?_⟩
    · rw [animalToHeapRaw_translateAnimal, animalToHeapRaw_eq_directedAnimalToPyramid D]
      have hinv : directedAnimalToPyramid _ D = P := by
        simpa [D] using (directedAnimalPyramidEquiv _).right_inv P
      rw [hinv]; dsimp [P]; rw [translateHeap_translateHeap]; simp
    · intro p hp; rw [mem_translateAnimal] at hp
      have hreach := (isDirectedAnimalFrom_iff.mp D.2.1).2.2 (p - (m, 0)) hp
      have hreach_aux : ∀ q : ℤ × ℤ, ReachableNE D.1 (0, 0) q →
          (q + (m, 0)).1 - (q + (m, 0)).2 ∈ minimalCols H ∨
            ((q + (m, 0)).1 - 1, (q + (m, 0)).2) ∈ translateAnimal (m, 0) D.1 ∨
            ((q + (m, 0)).1, (q + (m, 0)).2 - 1) ∈ translateAnimal (m, 0) D.1 := by
        intro q hq; induction hq with
        | refl =>
          left; simp only [Prod.fst_add, Prod.snd_add, zero_add, sub_zero]
          exact Finset.max'_mem _ hne
        | @north w hprev _ _ =>
          right; right; rw [mem_translateAnimal]
          convert hprev.mem_right using 1; ext <;> (dsimp; omega)
        | @east w hprev _ _ =>
          right; left; rw [mem_translateAnimal]
          convert hprev.mem_right using 1; ext <;> (dsimp; omega)
      have hsub := hreach_aux (p - (m, 0)) hreach
      simpa [sub_add_cancel] using hsub
  | k + 2, H, hk, hS, hC => by
    obtain ⟨hPkS, hPkMin, hH'S, hH'C, hH'MinCols, hH'Card, hdrop, hsepCol⟩ :=
      split_strict_connected_spec hS hC (by omega)
    have hPkC : IsConnectedHeap (rightPyramidFactor H) :=
      (isPyramid_iff.mpr ⟨hPkS.isDimerHeap, by simp [hPkMin]⟩).isConnectedHeap
    have hPkCard : (minimalDimers (rightPyramidFactor H)).card = 1 := by simp [hPkMin]
    obtain ⟨hA'Lat, hA'Heap, hA'Inv⟩ := strictConnHeapToAnimal_spec (k + 1) (by omega) hH'S hH'C
    obtain ⟨hAkLat, hAkHeap, hAkInv⟩ := strictConnHeapToAnimal_spec 1 hPkCard hPkS hPkC
    set A' := strictConnHeapToAnimal (leftSubHeap H)
    set Ak := strictConnHeapToAnimal (rightPyramidFactor H)
    set s := pushDownShift A' Ak
    have hA_eq : strictConnHeapToAnimal H = translateAnimal (s, s) A' ∪ Ak :=
      strictConnHeapToAnimal_of_card_ge_two hS hC (by omega)
    have hcolsA' : heapCols (leftSubHeap H) = A'.image fun p ↦ p.1 - p.2 := by
      rw [← hA'Heap, heapCols_animalToHeapRaw]
    have hcolsAk : heapCols (rightPyramidFactor H) = Ak.image fun p ↦ p.1 - p.2 := by
      rw [← hAkHeap, heapCols_animalToHeapRaw]
    have hpair_ex : ∃ p ∈ A', ∃ q ∈ Ak, ((p.1 - p.2) - (q.1 - q.2)).natAbs = 1 := by
      obtain ⟨_, a', b', hab', hI'⟩ := isConnectedHeap_iff_icc.mp hH'C
      obtain ⟨_, ak, bk, habk, hIk⟩ := isConnectedHeap_iff_icc.mp hPkC
      obtain ⟨_, aH, bH, _, hIH⟩ := isConnectedHeap_iff_icc.mp hC
      have hU_cols : heapCols H = heapCols (leftSubHeap H) ∪ heapCols (rightPyramidFactor H) := by
        have h1 := congrArg heapCols hdrop.symm
        rwa [heapCols_dropOnTop, ← heapCols_dropDimers, dropDimers_sorted_eq_self
          hH'S.isDimerHeap, Finset.union_comm] at h1
      have hne' : (minimalCols (leftSubHeap H)).Nonempty :=
        Finset.card_pos.mp (by rw [card_minimalCols]; omega)
      obtain ⟨m₀, hm₀⟩ := hne'
      have hm₀_lt : m₀ + 2 ≤ ak := hsepCol ak (hIk ▸ Finset.mem_Icc.mpr ⟨le_rfl, habk⟩) m₀ hm₀
      have ha'_le : a' ≤ m₀ := (Finset.mem_Icc.mp (hI' ▸ minimalCols_subset_heapCols _ hm₀)).1
      have hgap : ak - 1 ≤ b' := by
        by_contra hlt
        have hnotU : ak - 1 ∉ heapCols H := by
          rw [hU_cols, hI', hIk, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
        have ha'_in : a' ∈ heapCols H := by
          rw [hU_cols, Finset.mem_union]; left; rw [hI']; exact Finset.mem_Icc.mpr ⟨le_rfl, hab'⟩
        have hak_in : ak ∈ heapCols H := by
          rw [hU_cols, Finset.mem_union]; right; rw [hIk]; exact Finset.mem_Icc.mpr ⟨le_rfl, habk⟩
        rw [hIH, Finset.mem_Icc] at ha'_in hak_in
        exact hnotU (hIH ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have h1 : ak - 1 ∈ A'.image fun p ↦ p.1 - p.2 := by
        rw [← hcolsA', hI']; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2 : ak ∈ Ak.image fun p ↦ p.1 - p.2 := by
        rw [← hcolsAk, hIk]; exact Finset.mem_Icc.mpr ⟨le_rfl, habk⟩
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp h1
      obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp h2
      exact ⟨p, hp, q, hq, by omega⟩
    obtain ⟨hs_adj, hs_max⟩ := pushDownShift_spec hpair_ex
    have hB_inv : ∀ t : ℤ, ∀ p ∈ translateAnimal (t, t) A',
        p.1 - p.2 ∈ minimalCols (leftSubHeap H) ∨
          (p.1 - 1, p.2) ∈ translateAnimal (t, t) A' ∨
          (p.1, p.2 - 1) ∈ translateAnimal (t, t) A' := by
      intro t p hp; rcases hA'Inv (p - (t, t)) (mem_translateAnimal.mp hp) with hm | hW | hS'
      · left; simpa [Prod.fst_sub, Prod.snd_sub] using hm
      · right; left; rw [mem_translateAnimal]; convert hW using 1
        exact Prod.ext (by dsimp; omega) rfl
      · right; right; rw [mem_translateAnimal]; convert hS' using 1
        exact Prod.ext rfl (by dsimp; omega)
    have hdisj_all : ∀ t : ℤ, s ≤ t → Disjoint (translateAnimal (t, t) A') Ak := by
      have hlarge : ∃ M : ℤ, s ≤ M ∧ ∀ t : ℤ, M ≤ t → Disjoint (translateAnimal (t, t) A') Ak := by
        let M : ℤ := max s (((A' ×ˢ Ak).sup fun pq ↦ (pq.2.1 - pq.1.1).natAbs : ℕ) + 1)
        refine ⟨M, le_max_left _ _, fun t ht ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_⟩
        have hmemP : (v - (t, t), v) ∈ A' ×ˢ Ak :=
          Finset.mem_product.mpr ⟨mem_translateAnimal.mp hv1, hv2⟩
        have hle := Finset.le_sup (f := fun pq : (ℤ × ℤ) × (ℤ × ℤ) ↦ (pq.2.1 - pq.1.1).natAbs) hmemP
        have hMt : ((((A' ×ˢ Ak).sup fun pq ↦ (pq.2.1 - pq.1.1).natAbs : ℕ) : ℤ) + 1) ≤ t :=
          (le_max_right _ _).trans ht
        simp only [Prod.fst_sub] at hle; omega
      obtain ⟨M, hsM, hM⟩ := hlarge; intro t hst
      by_cases hMt : M ≤ t; · exact hM t hMt
      have aux : ∀ d : ℕ, s ≤ M - (d : ℤ) → Disjoint (translateAnimal (M - d, M - d) A') Ak := by
        intro d; induction d with
        | zero => intro _; simpa using hM M le_rfl
        | succ d ih =>
          intro hsd; by_contra hnot
          obtain ⟨v, hv⟩ := Finset.not_disjoint_iff.mp hnot
          set I := translateAnimal (M - (d + 1 : ℕ), M - (d + 1 : ℕ)) A' ∩ Ak
          obtain ⟨u, huI, _⟩ := Finset.exists_min_image I (fun p ↦ p.1 + p.2)
            ⟨v, Finset.mem_inter.mpr hv⟩
          obtain ⟨huB, huAk⟩ := Finset.mem_inter.mp huI
          have hu_notMin : u.1 - u.2 ∉ minimalCols (leftSubHeap H) := by
            intro hm; have huCol : u.1 - u.2 ∈ heapCols (rightPyramidFactor H) := by
              rw [hcolsAk]; exact Finset.mem_image_of_mem _ huAk
            have := hsepCol (u.1 - u.2) huCol (u.1 - u.2) hm; omega
          have hstep : SetsGridAdj (translateAnimal (M - (d : ℕ), M - (d : ℕ)) A') Ak := by
            rcases (hB_inv (M - (d + 1 : ℕ)) u huB).resolve_left hu_notMin with hW | hS'
            · refine setsGridAdj_iff.mpr ⟨(u.1, u.2 + 1), ?_, u, huAk,
                gridGraphZ2_adj.mpr (by dsimp; omega)⟩
              rw [mem_translateAnimal] at hW ⊢; convert hW using 1; ext <;> (dsimp; omega)
            · refine setsGridAdj_iff.mpr ⟨(u.1 + 1, u.2), ?_, u, huAk,
                gridGraphZ2_adj.mpr (by dsimp; omega)⟩
              rw [mem_translateAnimal] at hS' ⊢; convert hS' using 1; ext <;> (dsimp; omega)
          exact hs_max (M - (d : ℕ)) (by omega) hstep
      have hd := aux (M - t).toNat (by omega)
      rwa [show M - ((M - t).toNat : ℤ) = t by omega] at hd
    have hsep_diag : ∀ t : ℤ, s ≤ t → ∀ p ∈ translateAnimal (t, t) A', ∀ q ∈ Ak,
        ((p.1 - p.2) - (q.1 - q.2)).natAbs ≤ 1 → q.1 + q.2 < p.1 + p.2 := by
      have hlarge : ∃ M : ℤ, s ≤ M ∧ ∀ t : ℤ, M ≤ t → ∀ p ∈ translateAnimal (t, t) A', ∀ q ∈ Ak,
          q.1 + q.2 < p.1 + p.2 := by
        let M : ℤ := max s (((A' ×ˢ Ak).sup fun pq ↦
          (pq.2.1 + pq.2.2 - pq.1.1 - pq.1.2).natAbs : ℕ) + 1)
        refine ⟨M, le_max_left _ _, fun t ht p hp q hq ↦ ?_⟩
        have hmemP : (p - (t, t), q) ∈ A' ×ˢ Ak :=
          Finset.mem_product.mpr ⟨mem_translateAnimal.mp hp, hq⟩
        have hle := Finset.le_sup (f := fun pq : (ℤ × ℤ) × (ℤ × ℤ) ↦
          (pq.2.1 + pq.2.2 - pq.1.1 - pq.1.2).natAbs) hmemP
        have hMt : ((((A' ×ˢ Ak).sup fun pq ↦
          (pq.2.1 + pq.2.2 - pq.1.1 - pq.1.2).natAbs : ℕ) : ℤ) + 1) ≤ t :=
          (le_max_right _ _).trans ht
        simp only [Prod.fst_sub, Prod.snd_sub] at hle; omega
      obtain ⟨M, hsM, hM⟩ := hlarge; intro t hst
      by_cases hMt : M ≤ t; · intro p hp q hq _; exact hM t hMt p hp q hq
      have aux : ∀ d : ℕ, s ≤ M - (d : ℤ) → ∀ p ∈ translateAnimal (M - d, M - d) A', ∀ q ∈ Ak,
          ((p.1 - p.2) - (q.1 - q.2)).natAbs ≤ 1 → q.1 + q.2 < p.1 + p.2 := by
        intro d; induction d with
        | zero => intro _ p hp q hq _; exact hM M le_rfl p (by simpa using hp) q hq
        | succ d ih =>
          intro hsd p hp q hq habs
          have hp_up : p + (1, 1) ∈ translateAnimal (M - (d : ℕ), M - (d : ℕ)) A' := by
            rw [mem_translateAnimal] at hp ⊢; convert hp using 1; ext <;> (dsimp; omega)
          have hgt := ih (by omega) (p + (1, 1)) hp_up q hq (by simp; omega)
          simp only [Prod.fst_add, Prod.snd_add] at hgt
          rcases (show p.1 - p.2 = q.1 - q.2 ∨ p.1 - p.2 = q.1 - q.2 + 1 ∨
              p.1 - p.2 = q.1 - q.2 - 1 by omega) with h0 | h1 | h2
          · have hne : p ≠ q := fun heq ↦ Finset.disjoint_left.mp (hdisj_all _ hsd) hp (heq ▸ hq)
            by_contra hle; exact hne (Prod.ext (by omega) (by omega))
          · have hnotadj : ¬gridGraphZ2.Adj (p + (1, 1)) q := fun hadj ↦
              hs_max (M - (d : ℕ)) (by omega) (setsGridAdj_iff.mpr ⟨p + (1, 1), hp_up, q, hq, hadj⟩)
            rw [gridGraphZ2_adj] at hnotadj; simp only [Prod.fst_add, Prod.snd_add] at hnotadj
            by_contra hle; exact hnotadj (by omega)
          · have hnotadj : ¬gridGraphZ2.Adj (p + (1, 1)) q := fun hadj ↦
              hs_max (M - (d : ℕ)) (by omega) (setsGridAdj_iff.mpr ⟨p + (1, 1), hp_up, q, hq, hadj⟩)
            rw [gridGraphZ2_adj] at hnotadj; simp only [Prod.fst_add, Prod.snd_add] at hnotadj
            by_contra hle; exact hnotadj (by omega)
      have hd := aux (M - t).toNat (by omega)
      rwa [show M - ((M - t).toNat : ℤ) = t by omega] at hd
    rw [hA_eq]
    refine ⟨latticeAnimal_union_of_adj ((isLatticeAnimal_translateAnimal_iff (s, s) A').mpr hA'Lat)
      hAkLat hs_adj, ?_, ?_⟩
    · rw [animalToHeapRaw_union_of_sep (hdisj_all s le_rfl) (hsep_diag s le_rfl), hAkHeap,
        dropOnTop_eq_dropOnTop_heapSortedCols, ← animalToHeapRaw_def,
        animalToHeapRaw_translateAnimal, sub_self, translateHeap_zero, hA'Heap, hdrop]
    · intro p hp; rcases Finset.mem_union.mp hp with hpB | hpAk
      · rcases hB_inv s p hpB with hm | hW | hS'
        · left; rw [hH'MinCols] at hm; exact (Finset.mem_erase.mp hm).2
        · right; left; exact Finset.mem_union_left Ak hW
        · right; right; exact Finset.mem_union_left Ak hS'
      · rcases hAkInv p hpAk with hm | hW | hS'
        · left; have hmem0 : (p.1 - p.2, 0) ∈ minimalDimers (rightPyramidFactor H) :=
            mem_minimalDimers.mpr ⟨mem_minimalCols.mp hm, rfl⟩
          rw [hPkMin, Finset.mem_singleton, Prod.mk.injEq] at hmem0
          rw [hmem0.1]
          exact Finset.max'_mem _ (Finset.card_pos.mp (by rw [card_minimalCols]; omega))
        · right; left; exact Finset.mem_union_right _ hW
        · right; right; exact Finset.mem_union_right _ hS'

theorem isLatticeAnimal_strictConnHeapToAnimal {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    (hC : IsConnectedHeap H) : IsLatticeAnimal (strictConnHeapToAnimal H) :=
  (strictConnHeapToAnimal_spec (minimalDimers H).card rfl hS hC).1

theorem animalToHeapRaw_strictConnHeapToAnimal {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    (hC : IsConnectedHeap H) : animalToHeapRaw (strictConnHeapToAnimal H) = H :=
  (strictConnHeapToAnimal_spec (minimalDimers H).card rfl hS hC).2.1

theorem card_strictConnHeapToAnimal {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    (hC : IsConnectedHeap H) : (strictConnHeapToAnimal H).card = H.card := by
  rw [← card_animalToHeapRaw, animalToHeapRaw_strictConnHeapToAnimal hS hC]

/-- Canonical strict connected heap of size $n$ anchored with rightmost minimal dimer at
$(0, 0)$. -/
abbrev MultiDirectedHeap (n : ℕ) : Type :=
  { H : Finset (ℤ × ℕ) // IsStrictHeap H ∧ IsConnectedHeap H ∧ (0, 0) ∈ minimalDimers H ∧
      (∀ x ∈ minimalCols H, x ≤ 0) ∧ H.card = n }

theorem MultiDirectedHeap.subset_box {n : ℕ} (H : MultiDirectedHeap n) :
    H.1 ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.range n := by
  have hH := H.2.1.isDimerHeap
  obtain ⟨_, a, b, hab, hcols⟩ := isConnectedHeap_iff_icc.mp H.2.2.1
  have h0_mem : (0 : ℤ) ∈ Finset.Icc a b :=
    hcols ▸ mem_heapCols.mpr ⟨0, (mem_minimalDimers.mp H.2.2.2.1).1⟩
  have hcol_card : (Finset.Icc a b).card ≤ n := by
    calc (Finset.Icc a b).card = (heapCols H.1).card := by rw [← hcols]
      _ ≤ H.1.card := by rw [heapCols_def]; exact Finset.card_image_le
      _ = n := H.2.2.2.2.2
  rw [Int.card_Icc] at hcol_card; rw [Finset.mem_Icc] at h0_mem
  have hht : ∀ y : ℕ, ∀ x : ℤ, (x, y) ∈ H.1 → ∀ k ≤ y, ∃ xk : ℤ, (xk, k) ∈ H.1 := by
    intro y; induction y with
    | zero => intro x hx k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; exact ⟨x, hx⟩
    | succ y ih =>
      intro x hx k hk; rcases eq_or_lt_of_le hk with rfl | hlt; · exact ⟨x, hx⟩
      obtain ⟨⟨x', y'⟩, hxy', hy', _⟩ := (isDimerHeap_iff.mp hH).2 (x, y + 1) hx (Nat.succ_pos y)
      obtain rfl : y' = y := by dsimp at hy'; omega
      exact ih x' hxy' k (Nat.lt_succ_iff.mp hlt)
  intro ⟨x, y⟩ hxy
  have hx : x ∈ Finset.Icc a b := hcols ▸ mem_heapCols.mpr ⟨y, hxy⟩
  rw [Finset.mem_Icc] at hx
  have hsub : Finset.range (y + 1) ⊆ H.1.image Prod.snd := fun k hk ↦ by
    obtain ⟨xk, hxk⟩ := hht y x hxy k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    exact Finset.mem_image_of_mem Prod.snd hxk
  have hy : y + 1 ≤ n := by
    simpa [H.2.2.2.2.2] using (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]; omega

instance instFintypeMultiDirectedHeap (n : ℕ) : Fintype (MultiDirectedHeap n) :=
  Fintype.ofEquiv
    ((((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.range n).powerset).filter fun H ↦
      IsStrictHeap H ∧ IsConnectedHeap H ∧ (0, 0) ∈ minimalDimers H ∧
        (∀ x ∈ minimalCols H, x ≤ 0) ∧ H.card = n) : Finset (Finset (ℤ × ℕ)))
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun x ↦ ⟨x.1, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (MultiDirectedHeap.subset_box x), x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem normalizeHeapRightMin_multiDirectedHeap {n : ℕ} (H : MultiDirectedHeap n) :
    normalizeHeapRightMin H.1 = H.1 := by
  have h0 : (0 : ℤ) ∈ minimalCols H.1 := mem_minimalCols.mpr (mem_minimalDimers.mp H.2.2.2.1).1
  have hne : (minimalCols H.1).Nonempty := ⟨0, h0⟩
  have hmax : (minimalCols H.1).max' hne = 0 :=
    le_antisymm (H.2.2.2.2.1 _ (Finset.max'_mem _ hne)) (Finset.le_max' _ 0 h0)
  rw [normalizeHeapRightMin_def]; simp [hne, hmax]

/-- A square lattice animal $A$ is *multi-directed* if it is a translate of $\overline{V}(H)$ for
some strict connected heap $H$. -/
def IsMultiDirectedAnimal (A : Finset (ℤ × ℤ)) : Prop :=
  ∃ (H : Finset (ℤ × ℕ)), IsStrictHeap H ∧ IsConnectedHeap H ∧
    AnimalTranslateEquiv (strictConnHeapToAnimal H) A
theorem isMultiDirectedAnimal_def (A : Finset (ℤ × ℤ)) :
    IsMultiDirectedAnimal A = ∃ (H : Finset (ℤ × ℕ)), IsStrictHeap H ∧ IsConnectedHeap H ∧
      AnimalTranslateEquiv (strictConnHeapToAnimal H) A := by rfl
@[simp, grind =] theorem isMultiDirectedAnimal_iff {A : Finset (ℤ × ℤ)} :
    IsMultiDirectedAnimal A ↔ ∃ (H : Finset (ℤ × ℕ)), IsStrictHeap H ∧ IsConnectedHeap H ∧
      AnimalTranslateEquiv (strictConnHeapToAnimal H) A := by rfl

/-- Fixed multi-directed animals of size $n$ as a subtype of `FixedLatticeAnimal n`. -/
abbrev MultiDirectedAnimal (n : ℕ) : Type :=
  { q : FixedLatticeAnimal n // ∃ H : MultiDirectedHeap n,
      q = ⟦⟨strictConnHeapToAnimal H.1,
        ⟨isLatticeAnimal_iff.mp (isLatticeAnimal_strictConnHeapToAnimal H.2.1 H.2.2.1),
          (card_strictConnHeapToAnimal H.2.1 H.2.2.1).trans H.2.2.2.2.2⟩⟩⟧ }

/-- Bijection between `MultiDirectedHeap n` and `MultiDirectedAnimal n` induced by $\overline{V}$
and $V$. -/
def multiDirectedHeapEquiv (n : ℕ) : MultiDirectedHeap n ≃ MultiDirectedAnimal n :=
  let toFun : MultiDirectedHeap n → MultiDirectedAnimal n := fun H ↦
    ⟨⟦⟨strictConnHeapToAnimal H.1,
      ⟨isLatticeAnimal_iff.mp (isLatticeAnimal_strictConnHeapToAnimal H.2.1 H.2.2.1),
        (card_strictConnHeapToAnimal H.2.1 H.2.2.1).trans H.2.2.2.2.2⟩⟩⟧, ⟨H, rfl⟩⟩
  let invFun : MultiDirectedAnimal n → MultiDirectedHeap n := fun q ↦
    ⟨Quotient.lift (fun x ↦ animalToHeap x.1)
      (fun x y hxy ↦ by
        change AnimalTranslateEquiv x.1 y.1 at hxy
        obtain ⟨t, ht⟩ := animalTranslateEquiv_iff.mp hxy
        rw [ht, animalToHeap_translateAnimal]) q.1, by
      obtain ⟨H, hq⟩ := q.2; rw [hq, Quotient.lift_mk]; dsimp only
      rw [animalToHeap_def, animalToHeapRaw_strictConnHeapToAnimal H.2.1 H.2.2.1,
        normalizeHeapRightMin_multiDirectedHeap H]; exact H.2⟩
  have hleft : ∀ H, invFun (toFun H) = H := fun H ↦ Subtype.ext (by
    dsimp only [toFun, invFun]; rw [Quotient.lift_mk]; dsimp only
    rw [animalToHeap_def, animalToHeapRaw_strictConnHeapToAnimal H.2.1 H.2.2.1,
      normalizeHeapRightMin_multiDirectedHeap H])
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := fun q ↦ by
      rcases q with ⟨_, H, rfl⟩
      exact congrArg toFun (hleft H) }
@[simp] theorem multiDirectedHeapEquiv_apply_val {n : ℕ} (H : MultiDirectedHeap n) :
    (multiDirectedHeapEquiv n H).1 = ⟦⟨strictConnHeapToAnimal H.1,
      ⟨isLatticeAnimal_iff.mp (isLatticeAnimal_strictConnHeapToAnimal H.2.1 H.2.2.1),
        (card_strictConnHeapToAnimal H.2.1 H.2.2.1).trans H.2.2.2.2.2⟩⟩⟧ := by rfl

/-! ### Pyramidal Factors, Stacked Pyramids, and Stacked Directed Animals -/

/-- Left-to-right list of pyramidal factors $[P_1, \dots, P_k]$ of a heap $H$ with fuel $k$. -/
def pyramidalFactorsAux : ℕ → Finset (ℤ × ℕ) → List (Finset (ℤ × ℕ))
  | 0, _ => []
  | k + 1, H =>
    if (minimalDimers H).card ≤ 1 then [H]
    else pyramidalFactorsAux k (leftSubHeap H) ++ [rightPyramidFactor H]

/-- Left-to-right pyramidal factorization $[P_1, \dots, P_k]$ of a strict connected heap $H$. -/
def pyramidalFactors (H : Finset (ℤ × ℕ)) : List (Finset (ℤ × ℕ)) :=
  pyramidalFactorsAux (minimalDimers H).card H
theorem pyramidalFactors_def (H : Finset (ℤ × ℕ)) :
    pyramidalFactors H = pyramidalFactorsAux (minimalDimers H).card H := by rfl

private theorem pyramidalFactorsAux_eq_of_ge :
    ∀ {k₁ k₂ : ℕ} {H : Finset (ℤ × ℕ)}, IsStrictHeap H → IsConnectedHeap H →
      (minimalDimers H).card ≤ k₁ → (minimalDimers H).card ≤ k₂ →
      pyramidalFactorsAux k₁ H = pyramidalFactorsAux k₂ H
  | 0, _, H, hS, hC, h1, _ => by
    have hpos : 0 < (minimalCols H).card :=
      Finset.card_pos.mpr (nonempty_minimalCols_of_isDimerHeap hS.isDimerHeap
        (isConnectedHeap_iff.mp hC).2.1)
    rw [card_minimalCols] at hpos; omega
  | _, 0, H, hS, hC, _, h2 => by
    have hpos : 0 < (minimalCols H).card :=
      Finset.card_pos.mpr (nonempty_minimalCols_of_isDimerHeap hS.isDimerHeap
        (isConnectedHeap_iff.mp hC).2.1)
    rw [card_minimalCols] at hpos; omega
  | k₁ + 1, k₂ + 1, H, hS, hC, h1, h2 => by
    simp only [pyramidalFactorsAux]; split_ifs with hle
    · rfl
    · obtain ⟨_, _, hH'S, hH'C, _, hH'Card, _, _⟩ := split_strict_connected_spec hS hC (by omega)
      rw [pyramidalFactorsAux_eq_of_ge (k₁ := k₁) (k₂ := k₂) hH'S hH'C (by omega) (by omega)]

theorem pyramidalFactors_of_card_one {H : Finset (ℤ × ℕ)} (h1 : (minimalDimers H).card = 1) :
    pyramidalFactors H = [H] := by
  rw [pyramidalFactors_def, h1, pyramidalFactorsAux]; simp [h1]

theorem pyramidalFactors_of_card_ge_two {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    (hC : IsConnectedHeap H) (hk : 2 ≤ (minimalDimers H).card) :
    pyramidalFactors H = pyramidalFactors (leftSubHeap H) ++ [rightPyramidFactor H] := by
  obtain ⟨_, _, hH'S, hH'C, _, hH'Card, _, _⟩ := split_strict_connected_spec hS hC hk
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (minimalDimers H).card ≠ 0)
  rw [pyramidalFactors_def, hk_eq, pyramidalFactorsAux]
  simp only [show ¬((minimalDimers H).card ≤ 1) by omega, ↓reduceIte]
  rw [pyramidalFactors_def (leftSubHeap H),
    pyramidalFactorsAux_eq_of_ge (k₁ := k) hH'S hH'C (by omega) le_rfl]

theorem pyramidalFactorsAux_translateHeap :
    ∀ (k : ℕ) (c : ℤ) (H : Finset (ℤ × ℕ)),
      pyramidalFactorsAux k (translateHeap c H) = (pyramidalFactorsAux k H).map (translateHeap c)
  | 0, _, _ => rfl
  | k + 1, c, H => by
    simp only [pyramidalFactorsAux, minimalDimers_translateHeap, card_translateHeap]
    split_ifs with hle
    · simp
    · rw [List.map_append, List.map_singleton, leftSubHeap_translateHeap,
        rightPyramidFactor_translateHeap, pyramidalFactorsAux_translateHeap k c (leftSubHeap H)]

theorem pyramidalFactors_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    pyramidalFactors (translateHeap c H) = (pyramidalFactors H).map (translateHeap c) := by
  rw [pyramidalFactors_def, minimalDimers_translateHeap, card_translateHeap,
    pyramidalFactorsAux_translateHeap, pyramidalFactors_def]

theorem dimerHorizProj_inter_nonempty_iff (P Q : Finset (ℤ × ℕ)) :
    (dimerHorizProj P ∩ dimerHorizProj Q).Nonempty ↔
      ∃ x ∈ heapCols P, ∃ y ∈ heapCols Q, (x - y).natAbs ≤ 1 := by
  constructor
  · rintro ⟨t, htP, htQ⟩
    obtain ⟨x, hx, hx1, hx2⟩ := mem_dimerHorizProj.mp htP
    obtain ⟨y, hy, hy1, hy2⟩ := mem_dimerHorizProj.mp htQ
    have hxy : x ≤ y + 1 := by exact_mod_cast hx1.trans hy2
    have hyx : y ≤ x + 1 := by exact_mod_cast hy1.trans hx2
    exact ⟨x, hx, y, hy, by omega⟩
  · rintro ⟨x, hx, y, hy, habs⟩
    rcases (show x = y ∨ x = y + 1 ∨ y = x + 1 by omega) with rfl | rfl | rfl
    · exact ⟨x, mem_dimerHorizProj.mpr ⟨x, hx, le_rfl, by linarith⟩,
        mem_dimerHorizProj.mpr ⟨x, hy, le_rfl, by linarith⟩⟩
    · exact ⟨(y : ℝ) + 1, mem_dimerHorizProj.mpr ⟨y + 1, hx, by push_cast; linarith,
          by push_cast; linarith⟩,
        mem_dimerHorizProj.mpr ⟨y, hy, by linarith, le_rfl⟩⟩
    · exact ⟨(x : ℝ) + 1, mem_dimerHorizProj.mpr ⟨x, hx, by linarith, le_rfl⟩,
        mem_dimerHorizProj.mpr ⟨x + 1, hy, by push_cast; linarith, by push_cast; linarith⟩⟩

theorem dimerHorizProj_inter_translateHeap_iff (c : ℤ) (P Q : Finset (ℤ × ℕ)) :
    (dimerHorizProj (translateHeap c P) ∩ dimerHorizProj (translateHeap c Q)).Nonempty ↔
      (dimerHorizProj P ∩ dimerHorizProj Q).Nonempty := by
  simp only [dimerHorizProj_inter_nonempty_iff, heapCols_translateHeap, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x, hx, y, hy, by omega⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x + c, ⟨x, hx, rfl⟩, y + c, ⟨y, hy, rfl⟩, by omega⟩⟩

instance instDecidableDimerHorizProjInter (P Q : Finset (ℤ × ℕ)) :
    Decidable (dimerHorizProj P ∩ dimerHorizProj Q).Nonempty :=
  decidable_of_iff _ (dimerHorizProj_inter_nonempty_iff P Q).symm

/-- A strict connected heap $H$ is a *stacked pyramid* if consecutive pyramidal factors $P_{i-1}$
and $P_i$ ($2 \le i \le k$) have intersecting horizontal projections. -/
def IsStackedPyramid (H : Finset (ℤ × ℕ)) : Prop :=
  IsStrictHeap H ∧ IsConnectedHeap H ∧
    (pyramidalFactors H).IsChain fun P₁ P₂ ↦ (dimerHorizProj P₁ ∩ dimerHorizProj P₂).Nonempty
theorem isStackedPyramid_def (H : Finset (ℤ × ℕ)) :
    IsStackedPyramid H = (IsStrictHeap H ∧ IsConnectedHeap H ∧
      (pyramidalFactors H).IsChain fun P₁ P₂ ↦ (dimerHorizProj P₁ ∩ dimerHorizProj P₂).Nonempty) :=
  by rfl
@[simp, grind =] theorem isStackedPyramid_iff {H : Finset (ℤ × ℕ)} :
    IsStackedPyramid H ↔ IsStrictHeap H ∧ IsConnectedHeap H ∧
      (pyramidalFactors H).IsChain fun P₁ P₂ ↦ (dimerHorizProj P₁ ∩ dimerHorizProj P₂).Nonempty :=
  by rfl

theorem isStackedPyramid_translateHeap_iff (c : ℤ) (H : Finset (ℤ × ℕ)) :
    IsStackedPyramid (translateHeap c H) ↔ IsStackedPyramid H := by
  simp only [isStackedPyramid_iff, isStrictHeap_translateHeap_iff,
    isConnectedHeap_translateHeap_iff, pyramidalFactors_translateHeap, List.isChain_map,
    dimerHorizProj_inter_translateHeap_iff]

/-- Computable decidability of `List.IsChain` for horizontal-projection intersections. -/
def isChainProjInterDec : ∀ l : List (Finset (ℤ × ℕ)),
    Decidable (l.IsChain fun P₁ P₂ ↦ (dimerHorizProj P₁ ∩ dimerHorizProj P₂).Nonempty)
  | [] => isTrue List.IsChain.nil
  | [_] => isTrue (List.IsChain.singleton _)
  | _a :: b :: l =>
    let _ := isChainProjInterDec (b :: l)
    decidable_of_iff _ List.isChain_cons_cons.symm

instance instDecidableIsStackedPyramid (H : Finset (ℤ × ℕ)) : Decidable (IsStackedPyramid H) :=
  let _ := isChainProjInterDec (pyramidalFactors H)
  decidable_of_iff _ isStackedPyramid_iff.symm

/-- Right width of a stacked pyramid: right width of its rightmost pyramidal factor $P_k$. -/
def stackedRightWidth (H : Finset (ℤ × ℕ)) : ℕ :=
  match (pyramidalFactors H).getLast? with
  | some Pk => rightWidth Pk
  | none => 0
theorem stackedRightWidth_def (H : Finset (ℤ × ℕ)) :
    stackedRightWidth H = match (pyramidalFactors H).getLast? with
      | some Pk => rightWidth Pk | none => 0 := by rfl

theorem stackedRightWidth_translateHeap (c : ℤ) (H : Finset (ℤ × ℕ)) :
    stackedRightWidth (translateHeap c H) = stackedRightWidth H := by
  rw [stackedRightWidth_def, stackedRightWidth_def, pyramidalFactors_translateHeap,
    List.getLast?_map]
  cases h : (pyramidalFactors H).getLast? with
  | none => rfl
  | some Pk => simp [rightWidth_translateHeap]

@[simp] theorem stackedRightWidth_of_card_one {H : Finset (ℤ × ℕ)}
    (h1 : (minimalDimers H).card = 1) : stackedRightWidth H = rightWidth H := by
  rw [stackedRightWidth_def, pyramidalFactors_of_card_one h1]; rfl

@[simp] theorem stackedRightWidth_strictPyramid {m : ℕ} (P : StrictPyramid m) :
    stackedRightWidth P.1 = rightWidth P.1 :=
  stackedRightWidth_of_card_one (by simp [P.2.2.1])

theorem stackedRightWidth_of_card_ge_two {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    (hC : IsConnectedHeap H) (hk : 2 ≤ (minimalDimers H).card) :
    stackedRightWidth H = rightWidth (rightPyramidFactor H) := by
  rw [stackedRightWidth_def, pyramidalFactors_of_card_ge_two hS hC hk, List.getLast?_concat]

theorem pyramidalFactors_getLast_spec {H : Finset (ℤ × ℕ)} (hS : IsStrictHeap H)
    (hC : IsConnectedHeap H) :
    let hne : (minimalCols H).Nonempty := nonempty_minimalCols_of_isDimerHeap hS.isDimerHeap
      (isConnectedHeap_iff.mp hC).2.1
    let mMax : ℤ := (minimalCols H).max' hne
    ∃ Pk : Finset (ℤ × ℕ),
      (pyramidalFactors H).getLast? = some Pk ∧
        IsPyramid Pk ∧ minimalDimers Pk = {(mMax, 0)} ∧
        rightWidth Pk = stackedRightWidth H ∧ heapCols Pk ⊆ heapCols H := by
  have hne : (minimalCols H).Nonempty :=
    nonempty_minimalCols_of_isDimerHeap hS.isDimerHeap (isConnectedHeap_iff.mp hC).2.1
  have hpos : 1 ≤ (minimalDimers H).card := by
    rw [← card_minimalCols]; exact Finset.card_pos.mpr hne
  rcases eq_or_lt_of_le hpos with h1 | hgt
  · refine ⟨H, ?_, isPyramid_iff.mpr ⟨hS.isDimerHeap, h1.symm⟩, ?_, ?_, Finset.Subset.rfl⟩
    · rw [pyramidalFactors_of_card_one h1.symm]; rfl
    · obtain ⟨⟨px, py⟩, hp⟩ := Finset.card_eq_one.mp h1.symm
      obtain rfl : py = 0 := (mem_minimalDimers.mp (hp ▸ Finset.mem_singleton_self _)).2
      have hmc : minimalCols H = {px} := by simp [minimalCols_def, hp]
      have hmax : (minimalCols H).max' hne = px := by simp [hmc]
      rw [hmax, hp]
    · rw [stackedRightWidth_of_card_one h1.symm]
  · obtain ⟨hPkS, hPkMin, _, _, _, _, _, _⟩ := split_strict_connected_spec hS hC hgt
    refine ⟨rightPyramidFactor H, ?_, isPyramid_iff.mpr ⟨hPkS.isDimerHeap, by simp [hPkMin]⟩,
      hPkMin, (stackedRightWidth_of_card_ge_two hS hC hgt).symm, fun x hx ↦ ?_⟩
    · rw [pyramidalFactors_of_card_ge_two hS hC hgt, List.getLast?_concat]
    · obtain ⟨y, hy⟩ := mem_heapCols.mp hx
      exact mem_heapCols.mpr ⟨y, rightPyramidFactor_subset H hy⟩

/-- Canonical stacked pyramids of size $n$ (anchored with rightmost minimal dimer at $(0, 0)$). -/
abbrev StackedPyramid (n : ℕ) : Type := { H : MultiDirectedHeap n // IsStackedPyramid H.1 }
instance instFintypeStackedPyramid (n : ℕ) : Fintype (StackedPyramid n) :=
  Subtype.fintype fun H : MultiDirectedHeap n ↦ IsStackedPyramid H.1

/-- Stacked directed animals of size $n$ as the image of `StackedPyramid n` inside
`FixedLatticeAnimal n` under $\overline{V}$. -/
abbrev StackedDirectedAnimal (n : ℕ) : Type :=
  { q : FixedLatticeAnimal n // ∃ H : StackedPyramid n,
      q = (multiDirectedHeapEquiv n H.1).1 }

/-- Canonical bijection between `StackedDirectedAnimal n` and `StackedPyramid n`. -/
def stackedDirectedAnimalEquivStackedPyramid (n : ℕ) :
    StackedDirectedAnimal n ≃ StackedPyramid n where
  toFun q := ⟨(multiDirectedHeapEquiv n).symm ⟨q.1, let ⟨H, hH⟩ := q.2; ⟨H.1, hH⟩⟩, by
    obtain ⟨H, hH⟩ := q.2
    have heq : (multiDirectedHeapEquiv n).symm ⟨q.1, ⟨H.1, hH⟩⟩ = H.1 := by
      have : (⟨q.1, ⟨H.1, hH⟩⟩ : MultiDirectedAnimal n) = multiDirectedHeapEquiv n H.1 :=
        Subtype.ext hH
      rw [this, Equiv.symm_apply_apply]
    rw [heq]; exact H.2⟩
  invFun H := ⟨(multiDirectedHeapEquiv n H.1).1, ⟨H, rfl⟩⟩
  left_inv q := Subtype.ext (by
    obtain ⟨H, hH⟩ := q.2; dsimp only
    have heq : (multiDirectedHeapEquiv n).symm ⟨q.1, ⟨H.1, hH⟩⟩ = H.1 := by
      have : (⟨q.1, ⟨H.1, hH⟩⟩ : MultiDirectedAnimal n) = multiDirectedHeapEquiv n H.1 :=
        Subtype.ext hH
      rw [this, Equiv.symm_apply_apply]
    rw [heq, ← hH])
  right_inv H := Subtype.ext (by
    dsimp only
    have : (⟨(multiDirectedHeapEquiv n H.1).1, ⟨H.1, rfl⟩⟩ : MultiDirectedAnimal n) =
        multiDirectedHeapEquiv n H.1 := rfl
    rw [this, Equiv.symm_apply_apply])
@[simp] theorem stackedDirectedAnimalEquivStackedPyramid_symm_apply {n : ℕ}
    (H : StackedPyramid n) :
    ((stackedDirectedAnimalEquivStackedPyramid n).symm H).1 =
      (multiDirectedHeapEquiv n H.1).1 := by rfl

/-! ### Leftmost Minimal Column and Empty-Size Instances -/

/-- Leftmost minimal dimer column of a heap `H` (or `0` if empty). -/
def minMinimalCol (H : Finset (ℤ × ℕ)) : ℤ :=
  if h : (minimalCols H).Nonempty then (minimalCols H).min' h else 0
theorem minMinimalCol_def (H : Finset (ℤ × ℕ)) :
    minMinimalCol H = if h : (minimalCols H).Nonempty then (minimalCols H).min' h else 0 := by rfl

@[simp] theorem minMinimalCol_strictPyramid {n : ℕ} (P : StrictPyramid n) :
    minMinimalCol P.1 = 0 := by
  have hmc : minimalCols P.1 = {0} := by simp [minimalCols_def, P.2.2.1]
  rw [minMinimalCol_def]; simp [hmc]

theorem minMinimalCol_translateHeap {H : Finset (ℤ × ℕ)} (hne : (minimalCols H).Nonempty)
    (c : ℤ) : minMinimalCol (translateHeap c H) = minMinimalCol H + c := by
  have htne : (minimalCols (translateHeap c H)).Nonempty := by
    rw [minimalCols_translateHeap]; exact hne.image _
  rw [minMinimalCol_def, minMinimalCol_def]; simp only [htne, hne, ↓reduceDIte]
  generalize htne = hp; simp_rw [minimalCols_translateHeap]
  exact min'_image_add (minimalCols H) hne c

theorem minMinimalCol_nonpos {n : ℕ} (H : MultiDirectedHeap n) : minMinimalCol H.1 ≤ 0 := by
  have h0 : (0 : ℤ) ∈ minimalCols H.1 := mem_minimalCols.mpr (mem_minimalDimers.mp H.2.2.2.1).1
  have hne : (minimalCols H.1).Nonempty := ⟨0, h0⟩
  rw [minMinimalCol_def]; simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ 0 h0

theorem one_sub_minMinimalCol_le_heapWidth {n : ℕ} (H : MultiDirectedHeap n) :
    1 - minMinimalCol H.1 ≤ (heapWidth H.1 : ℤ) := by
  have h0 : (0 : ℤ) ∈ minimalCols H.1 := mem_minimalCols.mpr (mem_minimalDimers.mp H.2.2.2.1).1
  have hne : (minimalCols H.1).Nonempty := ⟨0, h0⟩
  have hmin_mem : minMinimalCol H.1 ∈ heapCols H.1 := by
    rw [minMinimalCol_def]; simp only [hne, ↓reduceDIte]
    exact minimalCols_subset_heapCols H.1 (Finset.min'_mem _ hne)
  have h0_mem : (0 : ℤ) ∈ heapCols H.1 := minimalCols_subset_heapCols H.1 h0
  obtain ⟨_, a, b, hab, hcols⟩ := isConnectedHeap_iff_icc.mp H.2.2.1
  rw [hcols, Finset.mem_Icc] at hmin_mem h0_mem
  rw [heapWidth_def, hcols, Int.card_Icc]; omega

theorem neg_minMinimalCol_toNat_add_one_le_heapWidth {n : ℕ} (H : MultiDirectedHeap n) :
    (-minMinimalCol H.1).toNat + 1 ≤ heapWidth H.1 := by
  have hle := one_sub_minMinimalCol_le_heapWidth H
  have hnp := minMinimalCol_nonpos H
  omega

instance instIsEmptyStrictPyramidZero : IsEmpty (StrictPyramid 0) :=
  ⟨fun P ↦ by
    have h0 : (0, 0) ∈ P.1 :=
      (mem_minimalDimers.mp (by rw [P.2.2.1]; exact Finset.mem_singleton_self (0, 0))).1
    have hpos := Finset.card_pos.mpr ⟨(0, 0), h0⟩
    rw [P.2.2.2] at hpos; omega⟩

instance instIsEmptyMultiDirectedHeapZero : IsEmpty (MultiDirectedHeap 0) :=
  ⟨fun H ↦ by
    have h0 : (0, 0) ∈ H.1 := (mem_minimalDimers.mp H.2.2.2.1).1
    have hpos := Finset.card_pos.mpr ⟨(0, 0), h0⟩
    rw [H.2.2.2.2.2] at hpos; omega⟩

instance instIsEmptyStackedPyramidZero : IsEmpty (StackedPyramid 0) :=
  ⟨fun H ↦ IsEmpty.false H.1⟩

/-! ### Converse `dropOnTop` Composition and One-Step `StackedPyramid` Decomposition -/

theorem dropOnTop_stackedPyramid_iff {m n' : ℕ} (Pk : StrictPyramid m)
    (H' : MultiDirectedHeap n') (hSt' : IsStackedPyramid H'.1) (d : ℕ) :
    let c : ℤ := -(leftWidth Pk.1 : ℤ) - (d : ℤ) - 2
    let H₁ := translateHeap c H'.1
    let H := dropOnTop Pk.1 (heapSortedCols H₁)
    IsStackedPyramid H ↔ d + 1 ≤ stackedRightWidth H'.1 := by
  intro c H₁ H
  have hP_pyr : IsPyramid Pk.1 := Pk.isPyramid
  have hP_cols : heapCols Pk.1 = Finset.Icc (-(leftWidth Pk.1 : ℤ)) (rightWidth Pk.1 : ℤ) := by
    simpa using hP_pyr.heapCols_eq_Icc Pk.2.2.1
  have hH₁S : IsStrictHeap H₁ := (isStrictHeap_translateHeap_iff c H'.1).mpr H'.2.1
  have hH₁C : IsConnectedHeap H₁ := (isConnectedHeap_translateHeap_iff c H'.1).mpr H'.2.2.1
  have hsep : ∀ x ∈ heapCols Pk.1, ∀ m₀ ∈ minimalCols H₁, m₀ + 2 ≤ x := by
    intro x hx m₀ hm₀
    rw [hP_cols, Finset.mem_Icc] at hx
    rw [minimalCols_translateHeap, Finset.mem_image] at hm₀
    obtain ⟨m', hm', hm'eq⟩ := hm₀
    have hm'le := H'.2.2.2.2.1 m' hm'
    omega
  obtain ⟨hHS, _, hHcols, _, _, _, _, hHminCard, hHPk, hHH₁⟩ :=
    dropOnTop_strictPyramid_spec Pk.2.1 Pk.2.2.1 hH₁S hsep
  have hk2 : 2 ≤ (minimalDimers H).card := by
    have h0 : (0, 0) ∈ minimalDimers H'.1 := H'.2.2.2.1
    have hpos : 0 < (minimalDimers H₁).card := by
      rw [minimalDimers_translateHeap, card_translateHeap]
      exact Finset.card_pos.mpr ⟨(0, 0), h0⟩
    change 2 ≤ (minimalDimers (dropOnTop Pk.1 (heapSortedCols H₁))).card
    omega
  obtain ⟨Q', hQ'last, hQ'pyr, hQ'min, hQ'rw, hQ'cols⟩ :=
    pyramidalFactors_getLast_spec H'.2.1 H'.2.2.1
  have h0' : (0 : ℤ) ∈ minimalCols H'.1 := mem_minimalCols.mpr (mem_minimalDimers.mp H'.2.2.2.1).1
  have hmMax' : (minimalCols H'.1).max' (nonempty_minimalCols_of_isDimerHeap H'.2.1.isDimerHeap
      (isConnectedHeap_iff.mp H'.2.2.1).2.1) = 0 :=
    le_antisymm (H'.2.2.2.2.1 _ (Finset.max'_mem _ _)) (Finset.le_max' _ 0 h0')
  rw [hmMax'] at hQ'min
  have hQ'_cols : heapCols Q' =
      Finset.Icc (-(leftWidth Q' : ℤ)) (stackedRightWidth H'.1 : ℤ) := by
    have h := hQ'pyr.heapCols_eq_Icc hQ'min
    simpa [hQ'rw] using h
  set Q := translateHeap c Q'
  have hQ_cols : heapCols Q =
      Finset.Icc (c - (leftWidth Q' : ℤ)) (c + (stackedRightWidth H'.1 : ℤ)) := by
    rw [heapCols_translateHeap, hQ'_cols]
    ext z; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨by omega, by omega⟩,
      fun hz ↦ ⟨z - c, ⟨by omega, by omega⟩, by omega⟩⟩
  have hQ_last : (pyramidalFactors H₁).getLast? = some Q := by
    rw [pyramidalFactors_translateHeap, List.getLast?_map, hQ'last]; rfl
  have hinter_iff : (dimerHorizProj Q ∩ dimerHorizProj Pk.1).Nonempty ↔
      d + 1 ≤ stackedRightWidth H'.1 := by
    rw [dimerHorizProj_inter_nonempty_iff, hQ_cols, hP_cols]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      rw [Finset.mem_Icc] at hx hy; omega
    · intro hd
      refine ⟨-(leftWidth Pk.1 : ℤ) - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        -(leftWidth Pk.1 : ℤ), Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩
  constructor
  · intro hSt
    have hch := hSt.2.2
    rw [pyramidalFactors_of_card_ge_two hHS hSt.2.1 hk2, hHPk, hHH₁,
      List.isChain_append] at hch
    exact hinter_iff.mp (hch.2.2 Q hQ_last Pk.1 (by simp))
  · intro hd
    have hQ_sub_H₁ : heapCols Q ⊆ heapCols H₁ := by
      rw [heapCols_translateHeap, heapCols_translateHeap]
      exact Finset.image_subset_image hQ'cols
    obtain ⟨x, hxQ, y, hyP, hxy⟩ := (dimerHorizProj_inter_nonempty_iff Q Pk.1).mp
      (hinter_iff.mpr hd)
    obtain ⟨_, a₁, b₁, hab₁, hcols₁⟩ := isConnectedHeap_iff_icc.mp hH₁C
    have hH_conn : IsConnectedHeap H := by
      rw [isConnectedHeap_iff_icc]; refine ⟨hHS.isDimerHeap, a₁, max b₁ (rightWidth Pk.1 : ℤ),
        le_trans hab₁ (le_max_left _ _), ?_⟩
      rw [hHcols, hcols₁, hP_cols]
      have hx_in : x ∈ Finset.Icc a₁ b₁ := hcols₁ ▸ hQ_sub_H₁ hxQ
      have hc_in : c ∈ Finset.Icc a₁ b₁ := hcols₁ ▸ minimalCols_subset_heapCols H₁
        (by rw [minimalCols_translateHeap]; exact Finset.mem_image.mpr ⟨0, h0', by omega⟩)
      have hyP' : y ∈ Finset.Icc (-(leftWidth Pk.1 : ℤ)) (rightWidth Pk.1 : ℤ) := hP_cols ▸ hyP
      have hxQ' : x ∈ Finset.Icc (c - (leftWidth Q' : ℤ)) (c + (stackedRightWidth H'.1 : ℤ)) :=
        hQ_cols ▸ hxQ
      rw [Finset.mem_Icc] at hx_in hyP' hxQ' hc_in
      ext z; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    refine isStackedPyramid_iff.mpr ⟨hHS, hH_conn, ?_⟩
    rw [pyramidalFactors_of_card_ge_two hHS hH_conn hk2, hHPk, hHH₁, List.isChain_append]
    refine ⟨((isStackedPyramid_translateHeap_iff c H'.1).mpr hSt').2.2, List.isChain_singleton _,
      fun q hq p hp ↦ ?_⟩
    rw [hQ_last, Option.mem_some_iff] at hq
    have hp' : p = Pk.1 := (by simpa using hp : Pk.1 = p).symm
    subst hq; subst hp'
    exact hinter_iff.mpr hd

private theorem sigma_inr_eq {n : ℕ} {m₁ m₂ : Fin n}
    {P₁ : StrictPyramid m₁.1} {P₂ : StrictPyramid m₂.1}
    {H₁ : StackedPyramid (n - m₁.1)} {H₂ : StackedPyramid (n - m₂.1)}
    {j₁ : Fin (stackedRightWidth H₁.1.1)} {j₂ : Fin (stackedRightWidth H₂.1.1)}
    (hm : m₁ = m₂) (hP : P₁.1 = P₂.1) (hH : H₁.1.1 = H₂.1.1) (hj : j₁.1 = j₂.1) :
    (⟨m₁, P₁, H₁, j₁⟩ :
      Σ m : Fin n, Σ (_Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1)),
        Fin (stackedRightWidth H'.1.1)) =
      ⟨m₂, P₂, H₂, j₂⟩ := by
  subst hm
  have hPe : P₁ = P₂ := Subtype.ext hP
  have hHe : H₁ = H₂ := Subtype.ext (Subtype.ext hH)
  subst hPe; subst hHe
  rw [Fin.ext hj]

private def stackedPyramidDecompToFun (n : ℕ) (H : StackedPyramid n) :
    StrictPyramid n ⊕
      Σ m : Fin n, Σ (_Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1)),
        Fin (stackedRightWidth H'.1.1) :=
  if h1 : (minimalDimers H.1.1).card ≤ 1 then
    Sum.inl ⟨H.1.1, H.1.2.1, by
      have h0 : (0, 0) ∈ minimalDimers H.1.1 := H.1.2.2.2.1
      have hcard1 : (minimalDimers H.1.1).card = 1 :=
        le_antisymm h1 (Finset.card_pos.mpr ⟨(0, 0), h0⟩)
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
      have hp0 : (0, 0) = p := Finset.mem_singleton.mp (hp ▸ h0)
      rw [hp, ← hp0], H.1.2.2.2.2.2⟩
  else
    let hk2 : 2 ≤ (minimalDimers H.1.1).card := by omega
    let hsp := split_strict_connected_spec H.1.2.1 H.1.2.2.1 hk2
    let Pk_set := rightPyramidFactor H.1.1
    let H'_raw := leftSubHeap H.1.1
    have h0_mem : (0 : ℤ) ∈ minimalCols H.1.1 :=
      mem_minimalCols.mpr (mem_minimalDimers.mp H.1.2.2.2.1).1
    have hne : (minimalCols H.1.1).Nonempty := ⟨0, h0_mem⟩
    have hmMax : (minimalCols H.1.1).max' hne = 0 :=
      le_antisymm (H.1.2.2.2.2.1 _ (Finset.max'_mem _ hne)) (Finset.le_max' _ 0 h0_mem)
    have hPkMin : minimalDimers Pk_set = {(0, 0)} := by
      simpa [hmMax] using hsp.2.1
    have hH'Card_pos : 0 < H'_raw.card :=
      Finset.card_pos.mpr (isConnectedHeap_iff.mp hsp.2.2.2.1).2.1
    have hcard_sum : Pk_set.card + H'_raw.card = n := by
      have h1 := congrArg Finset.card hsp.2.2.2.2.2.2.1
      rw [dropOnTop_card, length_heapSortedCols_of_isDimerHeap hsp.2.2.1.isDimerHeap,
        H.1.2.2.2.2.2] at h1
      exact h1
    have hm_lt : Pk_set.card < n := by omega
    let m : Fin n := ⟨Pk_set.card, hm_lt⟩
    let Pk : StrictPyramid m.1 := ⟨Pk_set, hsp.1, hPkMin, rfl⟩
    have hne' : (minimalCols H'_raw).Nonempty := by
      have hminCard : (minimalDimers (leftSubHeap H.1.1)).card + 1 =
          (minimalDimers H.1.1).card := hsp.2.2.2.2.2.1
      change (minimalCols (leftSubHeap H.1.1)).Nonempty
      exact Finset.card_pos.mp (by rw [card_minimalCols]; omega)
    let m' := (minimalCols H'_raw).max' hne'
    let H'_set := normalizeHeapRightMin H'_raw
    have hH'_eq : H'_set = translateHeap (-m') H'_raw := by
      change normalizeHeapRightMin H'_raw = translateHeap (-m') H'_raw
      rw [normalizeHeapRightMin_def]; simp [hne', m']
    have hH'_strict : IsStrictHeap H'_set := by
      rw [hH'_eq]; exact (isStrictHeap_translateHeap_iff (-m') H'_raw).mpr hsp.2.2.1
    have hH'_conn : IsConnectedHeap H'_set := by
      rw [hH'_eq]; exact (isConnectedHeap_translateHeap_iff (-m') H'_raw).mpr hsp.2.2.2.1
    have hH'_0 : (0, 0) ∈ minimalDimers H'_set := by
      rw [hH'_eq, mem_minimalDimers, mem_translateHeap]
      exact ⟨by simpa using mem_minimalCols.mp (Finset.max'_mem _ hne'), rfl⟩
    have hH'_nonpos : ∀ x ∈ minimalCols H'_set, x ≤ 0 := by
      intro x hx; rw [hH'_eq, minimalCols_translateHeap, Finset.mem_image] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have := Finset.le_max' (minimalCols H'_raw) y hy; omega
    have hH'_card : H'_set.card = n - m.1 := by
      rw [hH'_eq, card_translateHeap]; dsimp [m]; omega
    have hH'_st_raw : IsStackedPyramid H'_raw := by
      have hch := H.2.2.2
      rw [pyramidalFactors_of_card_ge_two H.1.2.1 H.1.2.2.1 hk2, List.isChain_append] at hch
      exact ⟨hsp.2.2.1, hsp.2.2.2.1, hch.1⟩
    have hH'_st : IsStackedPyramid H'_set := by
      rw [hH'_eq]; exact (isStackedPyramid_translateHeap_iff (-m') H'_raw).mpr hH'_st_raw
    let H' : StackedPyramid (n - m.1) :=
      ⟨⟨H'_set, hH'_strict, hH'_conn, hH'_0, hH'_nonpos, hH'_card⟩, hH'_st⟩
    have hj_lt : (-(leftWidth Pk.1 : ℤ) - 2 - m').toNat < stackedRightWidth H'.1.1 := by
      obtain ⟨Q', hQ'last, hQ'pyr, hQ'min, hQ'rw, _⟩ :=
        pyramidalFactors_getLast_spec hsp.2.2.1 hsp.2.2.2.1
      have hQ'_cols : heapCols Q' =
          Finset.Icc (m' - (leftWidth Q' : ℤ)) (m' + (stackedRightWidth H'_raw : ℤ)) := by
        simpa [hQ'rw] using hQ'pyr.heapCols_eq_Icc hQ'min
      have hPk_cols : heapCols Pk.1 =
          Finset.Icc (-(leftWidth Pk.1 : ℤ)) (rightWidth Pk.1 : ℤ) := by
        simpa using Pk.isPyramid.heapCols_eq_Icc Pk.2.2.1
      have hch := H.2.2.2
      rw [pyramidalFactors_of_card_ge_two H.1.2.1 H.1.2.2.1 hk2, List.isChain_append] at hch
      have hinter := hch.2.2 Q' hQ'last (rightPyramidFactor H.1.1) (by simp)
      obtain ⟨x, hxQ', y, hyPk, hxy⟩ :=
        (dimerHorizProj_inter_nonempty_iff Q' (rightPyramidFactor H.1.1)).mp hinter
      rw [hQ'_cols, Finset.mem_Icc] at hxQ'
      have hyPk' : y ∈ Finset.Icc (-(leftWidth Pk.1 : ℤ)) (rightWidth Pk.1 : ℤ) :=
        hPk_cols ▸ hyPk
      rw [Finset.mem_Icc] at hyPk'
      have hm'_sep : m' + 2 ≤ -(leftWidth Pk.1 : ℤ) :=
        hsp.2.2.2.2.2.2.2 (-(leftWidth Pk.1 : ℤ))
          (hPk_cols ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) m' (Finset.max'_mem _ hne')
      have hrw_eq : stackedRightWidth H'.1.1 = stackedRightWidth H'_raw := by
        change stackedRightWidth H'_set = stackedRightWidth H'_raw
        rw [hH'_eq, stackedRightWidth_translateHeap]
      rw [hrw_eq]; omega
    Sum.inr ⟨m, Pk, H', ⟨(-(leftWidth Pk.1 : ℤ) - 2 - m').toNat, hj_lt⟩⟩

private def stackedPyramidDecompInvFun (n : ℕ) :
    (StrictPyramid n ⊕
      Σ m : Fin n, Σ (_Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1)),
        Fin (stackedRightWidth H'.1.1)) →
      StackedPyramid n
  | Sum.inl P =>
    ⟨⟨P.1, P.2.1, P.isPyramid.isConnectedHeap,
      by rw [P.2.2.1]; exact Finset.mem_singleton_self (0, 0),
      fun x hx ↦ by
        have hx0 : (x, 0) ∈ minimalDimers P.1 := mem_minimalDimers.mpr ⟨mem_minimalCols.mp hx, rfl⟩
        rw [P.2.2.1, Finset.mem_singleton, Prod.mk.injEq] at hx0; omega,
      P.2.2.2⟩,
      isStackedPyramid_iff.mpr ⟨P.2.1, P.isPyramid.isConnectedHeap, by
        rw [pyramidalFactors_of_card_one (by simp [P.2.2.1])]
        exact List.isChain_singleton _⟩⟩
  | Sum.inr ⟨m, Pk, H', j⟩ =>
    let c : ℤ := -(leftWidth Pk.1 : ℤ) - (j.1 : ℤ) - 2
    let H₁ := translateHeap c H'.1.1
    let H := dropOnTop Pk.1 (heapSortedCols H₁)
    have hP_cols : heapCols Pk.1 = Finset.Icc (-(leftWidth Pk.1 : ℤ)) (rightWidth Pk.1 : ℤ) := by
      simpa using Pk.isPyramid.heapCols_eq_Icc Pk.2.2.1
    have hH₁S : IsStrictHeap H₁ := (isStrictHeap_translateHeap_iff c H'.1.1).mpr H'.1.2.1
    have hsep : ∀ x ∈ heapCols Pk.1, ∀ m₀ ∈ minimalCols H₁, m₀ + 2 ≤ x := by
      intro x hx m₀ hm₀
      rw [hP_cols, Finset.mem_Icc] at hx
      rw [minimalCols_translateHeap, Finset.mem_image] at hm₀
      obtain ⟨m', hm', _⟩ := hm₀
      have hm'le := H'.1.2.2.2.2.1 m' hm'
      omega
    have hspec := dropOnTop_strictPyramid_spec Pk.2.1 Pk.2.2.1 hH₁S hsep
    have hSt : IsStackedPyramid H :=
      (dropOnTop_stackedPyramid_iff Pk H'.1 H'.2 j.1).mpr j.isLt
    have hcard : H.card = n := by
      rw [hspec.2.1, Pk.2.2.2, card_translateHeap, H'.1.2.2.2.2.2]
      exact Nat.add_sub_of_le m.isLt.le
    ⟨⟨H, hspec.1, hSt.2.1,
      hspec.2.2.2.1.symm ▸ Finset.mem_insert_self _ _,
      hspec.2.2.2.2.2.2.1, hcard⟩, hSt⟩

/-- One-step recursive decomposition equivalence for `StackedPyramid n` into either a single
strict pyramid of size $n$ or a rightmost strict pyramid `Pk`, a normalized stacked pyramid `H'`,
and a column-gap index `j : Fin (stackedRightWidth H'.1.1)`. -/
def stackedPyramidDecompEquiv (n : ℕ) :
    StackedPyramid n ≃
      StrictPyramid n ⊕
        Σ m : Fin n, Σ (_Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1)),
          Fin (stackedRightWidth H'.1.1) where
  toFun := stackedPyramidDecompToFun n
  invFun := stackedPyramidDecompInvFun n
  left_inv H := by
    dsimp only [stackedPyramidDecompToFun, stackedPyramidDecompInvFun]
    split_ifs with h1
    · rfl
    · apply Subtype.ext; apply Subtype.ext
      dsimp only
      set Pk := rightPyramidFactor H.1.1
      set H'_raw := leftSubHeap H.1.1
      have h0_mem : (0 : ℤ) ∈ minimalCols H.1.1 :=
        mem_minimalCols.mpr (mem_minimalDimers.mp H.1.2.2.2.1).1
      have hne : (minimalCols H.1.1).Nonempty := ⟨0, h0_mem⟩
      have hsp := split_strict_connected_spec H.1.2.1 H.1.2.2.1 (by omega)
      have hne' : (minimalCols H'_raw).Nonempty := by
        have hminCard : (minimalDimers H'_raw).card + 1 = (minimalDimers H.1.1).card :=
          hsp.2.2.2.2.2.1
        exact Finset.card_pos.mp (by rw [card_minimalCols]; omega)
      set m' := (minimalCols H'_raw).max' hne'
      have hmMax : (minimalCols H.1.1).max' hne = 0 :=
        le_antisymm (H.1.2.2.2.2.1 _ (Finset.max'_mem _ hne)) (Finset.le_max' _ 0 h0_mem)
      have hPkMin : minimalDimers Pk = {(0, 0)} := by
        have h := hsp.2.1; simpa [hmMax] using h
      have hPk_cols : heapCols Pk = Finset.Icc (-(leftWidth Pk : ℤ)) (rightWidth Pk : ℤ) := by
        have hpyr : IsPyramid Pk := isPyramid_iff.mpr ⟨hsp.1.isDimerHeap, by simp [hPkMin]⟩
        have h := hpyr.heapCols_eq_Icc hPkMin
        rwa [zero_sub, zero_add] at h
      have hm'_sep : m' + 2 ≤ -(leftWidth Pk : ℤ) :=
        hsp.2.2.2.2.2.2.2 (-(leftWidth Pk : ℤ))
          (hPk_cols ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) m' (Finset.max'_mem _ hne')
      have hnorm : normalizeHeapRightMin H'_raw = translateHeap (-m') H'_raw := by
        rw [normalizeHeapRightMin_def]; simp [hne', m']
      rw [hnorm, translateHeap_translateHeap, show -m' + _ = 0 by omega, translateHeap_zero]
      exact hsp.2.2.2.2.2.2.1
  right_inv x := by
    rcases x with P | ⟨m, Pk, H', j⟩
    · dsimp only [stackedPyramidDecompToFun, stackedPyramidDecompInvFun]
      have hcard1 : (minimalDimers P.1).card = 1 := by simp [P.2.2.1]
      simp [hcard1]
    · set K := stackedPyramidDecompInvFun n (Sum.inr ⟨m, Pk, H', j⟩)
      set c : ℤ := -(leftWidth Pk.1 : ℤ) - (j.1 : ℤ) - 2
      set H₁ := translateHeap c H'.1.1
      have hK_val : K.1.1 = dropOnTop Pk.1 (heapSortedCols H₁) := rfl
      have hP_cols : heapCols Pk.1 = Finset.Icc (-(leftWidth Pk.1 : ℤ)) (rightWidth Pk.1 : ℤ) := by
        simpa using Pk.isPyramid.heapCols_eq_Icc Pk.2.2.1
      have hH₁S : IsStrictHeap H₁ := (isStrictHeap_translateHeap_iff c H'.1.1).mpr H'.1.2.1
      have hsep : ∀ x ∈ heapCols Pk.1, ∀ m₀ ∈ minimalCols H₁, m₀ + 2 ≤ x := by
        intro x hx m₀ hm₀
        rw [hP_cols, Finset.mem_Icc] at hx
        rw [minimalCols_translateHeap, Finset.mem_image] at hm₀
        obtain ⟨m', hm', _⟩ := hm₀; have := H'.1.2.2.2.2.1 m' hm'; omega
      obtain ⟨_, _, _, _, _, _, _, hminCard, hHPk, hHH₁⟩ :=
        dropOnTop_strictPyramid_spec Pk.2.1 Pk.2.2.1 hH₁S hsep
      have h0' : (0, 0) ∈ minimalDimers H'.1.1 := H'.1.2.2.2.1
      have hcard_pos : 0 < (minimalDimers H₁).card := by
        rw [minimalDimers_translateHeap, card_translateHeap]
        exact Finset.card_pos.mpr ⟨(0, 0), h0'⟩
      have hnot1 : ¬(minimalDimers K.1.1).card ≤ 1 := by
        rw [hK_val]; omega
      change stackedPyramidDecompToFun n K = Sum.inr ⟨m, Pk, H', j⟩
      rw [stackedPyramidDecompToFun, dite_eq_right hnot1]
      dsimp only
      congr 1
      have hKPk : rightPyramidFactor K.1.1 = Pk.1 := by rw [hK_val]; exact hHPk
      have hKH₁ : leftSubHeap K.1.1 = H₁ := by rw [hK_val]; exact hHH₁
      have hnorm : normalizeHeapRightMin (leftSubHeap K.1.1) = H'.1.1 := by
        rw [hKH₁, normalizeHeapRightMin_translateHeap]
        exact normalizeHeapRightMin_multiDirectedHeap H'.1
      apply sigma_inr_eq
      · exact Fin.ext (by dsimp only; rw [hKPk]; exact Pk.2.2.2)
      · exact hKPk
      · exact hnorm
      · dsimp only
        have hm'_eq : ∀ hneK : (minimalCols (leftSubHeap K.1.1)).Nonempty,
            (minimalCols (leftSubHeap K.1.1)).max' hneK = c := by
          intro hneK
          have h0_mem : (0 : ℤ) ∈ minimalCols H'.1.1 :=
            mem_minimalCols.mpr (mem_minimalDimers.mp h0').1
          have hne' : (minimalCols H'.1.1).Nonempty := ⟨0, h0_mem⟩
          have hmax' : (minimalCols H'.1.1).max' hne' = 0 :=
            le_antisymm (H'.1.2.2.2.2.1 _ (Finset.max'_mem _ hne')) (Finset.le_max' _ 0 h0_mem)
          have hsub : ∀ hne₁ : (minimalCols H₁).Nonempty, (minimalCols H₁).max' hne₁ = c := by
            intro hne₁; generalize hne₁ = hp; simp_rw [H₁, minimalCols_translateHeap]
            rw [max'_image_add (minimalCols H'.1.1) hne' c, hmax', zero_add]
          exact (congrArg (fun S : Finset ℤ ↦ ∀ hS : S.Nonempty, S.max' hS = c)
            (congrArg minimalCols hKH₁)).mpr hsub hneK
        rw [hm'_eq]
        rw [hKPk]; dsimp [c]; omega

@[simp] theorem stackedPyramidDecompEquiv_symm_inl_val {n : ℕ} (P : StrictPyramid n) :
    ((stackedPyramidDecompEquiv n).symm (Sum.inl P)).1.1 = P.1 := by rfl

theorem stackedPyramidDecompEquiv_symm_inr_val {n : ℕ} (m : Fin n) (Pk : StrictPyramid m.1)
    (H' : StackedPyramid (n - m.1)) (j : Fin (stackedRightWidth H'.1.1)) :
    ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1 =
      dropOnTop Pk.1 (heapSortedCols
        (translateHeap (-(leftWidth Pk.1 : ℤ) - (j.1 : ℤ) - 2) H'.1.1)) := by rfl

theorem minimalDimers_stackedPyramidDecompEquiv_symm_inl {n : ℕ} (P : StrictPyramid n) :
    minimalDimers ((stackedPyramidDecompEquiv n).symm (Sum.inl P)).1.1 = {(0, 0)} :=
  P.2.2.1

theorem card_minimalDimers_stackedPyramidDecompEquiv_symm_inl {n : ℕ}
    (P : StrictPyramid n) :
    (minimalDimers ((stackedPyramidDecompEquiv n).symm (Sum.inl P)).1.1).card = 1 := by
  simp [P.2.2.1]

theorem stackedRightWidth_stackedPyramidDecompEquiv_symm_inl {n : ℕ}
    (P : StrictPyramid n) :
    stackedRightWidth ((stackedPyramidDecompEquiv n).symm (Sum.inl P)).1.1 = rightWidth P.1 :=
  stackedRightWidth_strictPyramid P

theorem heapWidth_stackedPyramidDecompEquiv_symm_inl {n : ℕ} (P : StrictPyramid n) :
    heapWidth ((stackedPyramidDecompEquiv n).symm (Sum.inl P)).1.1 = heapWidth P.1 := by rfl

theorem minMinimalCol_stackedPyramidDecompEquiv_symm_inl {n : ℕ} (P : StrictPyramid n) :
    minMinimalCol ((stackedPyramidDecompEquiv n).symm (Sum.inl P)).1.1 = 0 :=
  minMinimalCol_strictPyramid P

private theorem dropOnTop_symm_inr_aux {n : ℕ} (m : Fin n) (Pk : StrictPyramid m.1)
    (H' : StackedPyramid (n - m.1)) (j : Fin (stackedRightWidth H'.1.1)) :
    let c : ℤ := -(leftWidth Pk.1 : ℤ) - (j.1 : ℤ) - 2
    let H₁ := translateHeap c H'.1.1
    let H := ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1
    IsStrictHeap H ∧ H.card = Pk.1.card + H₁.card ∧ heapCols H = heapCols Pk.1 ∪ heapCols H₁ ∧
      minimalDimers H = insert (0, 0) (minimalDimers H₁) ∧ (0, 0) ∉ minimalDimers H₁ ∧
      minimalCols H = insert 0 (minimalCols H₁) ∧ (∀ x ∈ minimalCols H, x ≤ 0) ∧
      (minimalDimers H).card = (minimalDimers H₁).card + 1 ∧
      rightPyramidFactor H = Pk.1 ∧ leftSubHeap H = H₁ := by
  intro c H₁ H
  have hP_cols : heapCols Pk.1 = Finset.Icc (-(leftWidth Pk.1 : ℤ)) (rightWidth Pk.1 : ℤ) := by
    simpa using Pk.isPyramid.heapCols_eq_Icc Pk.2.2.1
  have hH₁S : IsStrictHeap H₁ := (isStrictHeap_translateHeap_iff c H'.1.1).mpr H'.1.2.1
  have hsep : ∀ x ∈ heapCols Pk.1, ∀ m₀ ∈ minimalCols H₁, m₀ + 2 ≤ x := by
    intro x hx m₀ hm₀
    rw [hP_cols, Finset.mem_Icc] at hx
    rw [minimalCols_translateHeap, Finset.mem_image] at hm₀
    obtain ⟨m', hm', _⟩ := hm₀; have := H'.1.2.2.2.2.1 m' hm'; omega
  exact dropOnTop_strictPyramid_spec Pk.2.1 Pk.2.2.1 hH₁S hsep

@[simp] theorem card_minimalDimers_stackedPyramidDecompEquiv_symm_inr {n : ℕ} (m : Fin n)
    (Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1))
    (j : Fin (stackedRightWidth H'.1.1)) :
    (minimalDimers ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1).card =
      (minimalDimers H'.1.1).card + 1 := by
  have h := (dropOnTop_symm_inr_aux m Pk H' j).2.2.2.2.2.2.2.1
  simpa [minimalDimers_translateHeap, card_translateHeap] using h

@[simp] theorem rightPyramidFactor_stackedPyramidDecompEquiv_symm_inr {n : ℕ} (m : Fin n)
    (Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1))
    (j : Fin (stackedRightWidth H'.1.1)) :
    rightPyramidFactor ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1 =
      Pk.1 :=
  (dropOnTop_symm_inr_aux m Pk H' j).2.2.2.2.2.2.2.2.1

theorem leftSubHeap_stackedPyramidDecompEquiv_symm_inr {n : ℕ} (m : Fin n)
    (Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1))
    (j : Fin (stackedRightWidth H'.1.1)) :
    leftSubHeap ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1 =
      translateHeap (-(leftWidth Pk.1 : ℤ) - (j.1 : ℤ) - 2) H'.1.1 :=
  (dropOnTop_symm_inr_aux m Pk H' j).2.2.2.2.2.2.2.2.2

@[simp] theorem stackedRightWidth_stackedPyramidDecompEquiv_symm_inr {n : ℕ} (m : Fin n)
    (Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1))
    (j : Fin (stackedRightWidth H'.1.1)) :
    stackedRightWidth ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1 =
      rightWidth Pk.1 := by
  set H := ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1
  have hk2 : 2 ≤ (minimalDimers H.1).card := by
    have h0 : (0, 0) ∈ minimalDimers H'.1.1 := H'.1.2.2.2.1
    have hpos : 0 < (minimalDimers H'.1.1).card := Finset.card_pos.mpr ⟨(0, 0), h0⟩
    rw [card_minimalDimers_stackedPyramidDecompEquiv_symm_inr]; omega
  rw [stackedRightWidth_of_card_ge_two H.2.1 H.2.2.1 hk2,
    rightPyramidFactor_stackedPyramidDecompEquiv_symm_inr]

theorem heapWidth_stackedPyramidDecompEquiv_symm_inr_le {n : ℕ} (m : Fin n)
    (Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1))
    (j : Fin (stackedRightWidth H'.1.1)) :
    heapWidth ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1 ≤
      heapWidth Pk.1 + heapWidth H'.1.1 := by
  have hcols := (dropOnTop_symm_inr_aux m Pk H' j).2.2.1
  rw [heapWidth_def, hcols]
  calc (heapCols Pk.1 ∪ heapCols (translateHeap _ H'.1.1)).card
      ≤ (heapCols Pk.1).card + (heapCols (translateHeap _ H'.1.1)).card := Finset.card_union_le _ _
    _ = heapWidth Pk.1 + heapWidth H'.1.1 := by
        rw [← heapWidth_def, ← heapWidth_def, heapWidth_translateHeap]

theorem minMinimalCol_stackedPyramidDecompEquiv_symm_inr {n : ℕ} (m : Fin n)
    (Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1))
    (j : Fin (stackedRightWidth H'.1.1)) :
    minMinimalCol ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1 =
      minMinimalCol H'.1.1 - (leftWidth Pk.1 : ℤ) - (j.1 : ℤ) - 2 := by
  set c : ℤ := -(leftWidth Pk.1 : ℤ) - (j.1 : ℤ) - 2
  set H₁ := translateHeap c H'.1.1
  set H := ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1
  have hminCols := (dropOnTop_symm_inr_aux m Pk H' j).2.2.2.2.2.1
  have h0' : (0 : ℤ) ∈ minimalCols H'.1.1 :=
    mem_minimalCols.mpr (mem_minimalDimers.mp H'.1.2.2.2.1).1
  have hne' : (minimalCols H'.1.1).Nonempty := ⟨0, h0'⟩
  have hne₁ : (minimalCols H₁).Nonempty := by
    rw [minimalCols_translateHeap]; exact hne'.image _
  have hneH : (minimalCols H).Nonempty := by rw [hminCols]; exact Finset.insert_nonempty _ _
  have hmin₁_le : minMinimalCol H₁ ≤ 0 := by
    rw [minMinimalCol_translateHeap hne' c]
    have := minMinimalCol_nonpos H'.1; omega
  have hminH : minMinimalCol H = minMinimalCol H₁ := by
    rw [minMinimalCol_def, minMinimalCol_def]; simp only [hneH, hne₁, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le (minimalCols H) _
        (hminCols ▸ Finset.mem_insert_of_mem (Finset.min'_mem (minimalCols H₁) hne₁))
    · refine Finset.le_min' (minimalCols H) hneH _ fun x hx ↦ ?_
      rw [hminCols, Finset.mem_insert] at hx
      rcases hx with rfl | hx₁
      · rw [minMinimalCol_def] at hmin₁_le; simpa [hne₁] using hmin₁_le
      · exact Finset.min'_le (minimalCols H₁) x hx₁
  rw [hminH, minMinimalCol_translateHeap hne' c]
  dsimp [c]; omega

theorem neg_minMinimalCol_stackedPyramidDecompEquiv_symm_inr {n : ℕ} (m : Fin n)
    (Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1))
    (j : Fin (stackedRightWidth H'.1.1)) :
    -minMinimalCol ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1 =
      -minMinimalCol H'.1.1 + (leftWidth Pk.1 : ℤ) + (j.1 : ℤ) + 2 := by
  rw [minMinimalCol_stackedPyramidDecompEquiv_symm_inr]; omega

theorem neg_minMinimalCol_toNat_stackedPyramidDecompEquiv_symm_inr {n : ℕ} (m : Fin n)
    (Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1))
    (j : Fin (stackedRightWidth H'.1.1)) :
    (-minMinimalCol ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1).toNat =
      (-minMinimalCol H'.1.1).toNat + leftWidth Pk.1 + j.1 + 2 := by
  have h := neg_minMinimalCol_stackedPyramidDecompEquiv_symm_inr m Pk H' j
  have hnp := minMinimalCol_nonpos H'.1
  omega

theorem neg_minMinimalCol_toNat_stackedPyramidDecompEquiv_symm_inr_ge {n : ℕ} (m : Fin n)
    (Pk : StrictPyramid m.1) (H' : StackedPyramid (n - m.1))
    (j : Fin (stackedRightWidth H'.1.1)) :
    (-minMinimalCol H'.1.1).toNat + (j.1 + 1) + 1 ≤
      (-minMinimalCol ((stackedPyramidDecompEquiv n).symm (Sum.inr ⟨m, Pk, H', j⟩)).1.1).toNat := by
  rw [neg_minMinimalCol_toNat_stackedPyramidDecompEquiv_symm_inr]; omega

/-! ### Separating Witness ($n = 6$): Multi-Directed but Not Stacked -/

/-- The $6$-dimer strict connected heap $\{(-4,0), (-3,1), (-2,0), (-2,2), (-1,3), (0,0)\}$
whose pyramidal factors $P_2 = \{(-2, 0)\}$ and $P_3 = \{(0, 0)\}$ have disjoint horizontal
projections $[-2, -1]$ and $[0, 1]$. -/
def nonStackedWitness6 : Finset (ℤ × ℕ) :=
  {(-4, 0), (-3, 1), (-2, 0), (-2, 2), (-1, 3), (0, 0)}
theorem nonStackedWitness6_def :
    nonStackedWitness6 = {(-4, 0), (-3, 1), (-2, 0), (-2, 2), (-1, 3), (0, 0)} := by rfl

theorem nonStackedWitness6_isMultiDirected_not_stacked :
    (IsStrictHeap nonStackedWitness6 ∧ IsConnectedHeap nonStackedWitness6 ∧
      (0, 0) ∈ minimalDimers nonStackedWitness6 ∧
      (∀ x ∈ minimalCols nonStackedWitness6, x ≤ 0) ∧ nonStackedWitness6.card = 6) ∧
      ¬IsStackedPyramid nonStackedWitness6 := by
  have hS : IsStrictHeap nonStackedWitness6 := by rw [nonStackedWitness6_def]; decide
  have hcols : heapCols nonStackedWitness6 = Finset.Icc (-4) 0 := by
    rw [nonStackedWitness6_def, heapCols_def]; decide
  have hC : IsConnectedHeap nonStackedWitness6 :=
    isConnectedHeap_iff_icc.mpr ⟨hS.isDimerHeap, -4, 0, by omega, hcols⟩
  have hmin : minimalDimers nonStackedWitness6 = {(-4, 0), (-2, 0), (0, 0)} := by
    rw [nonStackedWitness6_def, minimalDimers_def]; decide
  have hminC : minimalCols nonStackedWitness6 = {-4, -2, 0} := by
    rw [minimalCols_def, hmin]; decide
  have hcard : nonStackedWitness6.card = 6 := by rw [nonStackedWitness6_def]; decide
  refine ⟨⟨hS, hC, by rw [hmin]; decide, fun x hx ↦ by rw [hminC] at hx; revert x hx; decide,
    hcard⟩, fun hSt ↦ ?_⟩
  have hS0 : leftMinDimers nonStackedWitness6 = {(-4, 0), (-2, 0)} := by
    rw [leftMinDimers_def]; have hne : (minimalCols nonStackedWitness6).Nonempty := by
      rw [hminC]; exact ⟨0, by decide⟩
    simp only [hne, ↓reduceDIte, hmin, show (minimalCols nonStackedWitness6).max' hne = 0 by
      simp [hminC]]; decide
  have hU : upperCone nonStackedWitness6 (leftMinDimers nonStackedWitness6) =
      {(-4, 0), (-3, 1), (-2, 0), (-2, 2), (-1, 3)} := by
    rw [upperCone_def, hS0, nonStackedWitness6_def]; decide
  have hPk : rightPyramidFactor nonStackedWitness6 = {(0, 0)} := by
    rw [rightPyramidFactor_def, hU, nonStackedWitness6_def]; decide
  have hH' : leftSubHeap nonStackedWitness6 = {(-4, 0), (-3, 1), (-2, 0), (-2, 2), (-1, 3)} := by
    rw [leftSubHeap_def, hU, reDrop_def, dropDimers_sorted_eq_self]
    decide
  have hS' : IsStrictHeap (leftSubHeap nonStackedWitness6) := by rw [hH']; decide
  have hC' : IsConnectedHeap (leftSubHeap nonStackedWitness6) :=
    isConnectedHeap_iff_icc.mpr ⟨hS'.isDimerHeap, -4, -1, by omega,
      by rw [hH', heapCols_def]; decide⟩
  have hmin' : minimalDimers (leftSubHeap nonStackedWitness6) = {(-4, 0), (-2, 0)} := by
    rw [hH', minimalDimers_def]; decide
  have hminC' : minimalCols (leftSubHeap nonStackedWitness6) = {-4, -2} := by
    rw [minimalCols_def, hmin']; decide
  have hS0' : leftMinDimers (leftSubHeap nonStackedWitness6) = {(-4, 0)} := by
    rw [leftMinDimers_def]
    have hne' : (minimalCols (leftSubHeap nonStackedWitness6)).Nonempty := by
      rw [hminC']; exact ⟨-2, by decide⟩
    simp only [hne', ↓reduceDIte, hmin', show (minimalCols (leftSubHeap nonStackedWitness6)).max'
      hne' = -2 by simp [hminC']]; decide
  have hU' : upperCone (leftSubHeap nonStackedWitness6)
      (leftMinDimers (leftSubHeap nonStackedWitness6)) = {(-4, 0), (-3, 1), (-2, 2), (-1, 3)} := by
    rw [upperCone_def, hS0', hH']; decide
  have hP2 : rightPyramidFactor (leftSubHeap nonStackedWitness6) = {(-2, 0)} := by
    rw [rightPyramidFactor_def, hU', hH']; decide
  have hP1 : leftSubHeap (leftSubHeap nonStackedWitness6) =
      {(-4, 0), (-3, 1), (-2, 2), (-1, 3)} := by
    rw [leftSubHeap_def, hU', reDrop_def, dropDimers_sorted_eq_self]; decide
  have hfac : pyramidalFactors nonStackedWitness6 =
      [{(-4, 0), (-3, 1), (-2, 2), (-1, 3)}, {(-2, 0)}, {(0, 0)}] := by
    rw [pyramidalFactors_of_card_ge_two hS hC (by rw [hmin]; decide),
      pyramidalFactors_of_card_ge_two hS' hC' (by rw [hmin']; decide),
      pyramidalFactors_of_card_one (by rw [hP1, minimalDimers_def]; decide), hP1, hP2, hPk]
    rfl
  have hch := (isStackedPyramid_iff.mp hSt).2.2
  rw [hfac, List.isChain_cons_cons, List.isChain_cons_cons] at hch
  have hdisj : ¬(dimerHorizProj {(-2, 0)} ∩ dimerHorizProj {(0, 0)}).Nonempty := by
    rw [dimerHorizProj_inter_nonempty_iff]; simp [heapCols_def]
  exact hdisj hch.2.1

end Papers.arxiv_2406_16417
