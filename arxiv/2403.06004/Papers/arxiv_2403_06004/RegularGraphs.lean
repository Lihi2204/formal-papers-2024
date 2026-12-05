module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, ANM Salman,
   Pritta Etriana Putri, "Determining the Locating Rainbow Connection Number of
   Vertex-Transitive Graphs", arXiv:2403.06004 (v1), https://arxiv.org/abs/2403.06004. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06004.RegularDiamTwo
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph

import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Locating Rainbow Connection Number of `(n, 2)`-Regular Graphs

Formalizes Subsection 2.2.1 (`advance.tex:254-308`, `\label{fig9}`, `\label{mainteo1}`,
`\label{fig8}`) of Bustan, Salman, and Putri (`arXiv:2403.06004v1`):

1. Explicit `(n, 2)`-regular carrier `regTwoGraph`, its regularity and vertex-transitivity, and the
   antipodal-involution classification
   `exists_antipodal_involution_and_equiv_of_isRegularOfDegree_sub_two` (yielding
   `iso_regTwoGraph_of_isRegularOfDegree_sub_two`).
2. Theorem `mainteo1` proving `rvcl(R_{(n,2)}) = n / 2 + 1` for every `(n - 2)`-regular graph on
   `n ≥ 4` even vertices, plus `mainteo1_regTwoGraph`.
3. Verification of Figure 9 (`fig9`) and Figure 8 (`fig8Coloring` / `fig8` for `R_{(16,2)}`).
-/

public section

namespace Papers.arxiv_2403_06004

open SimpleGraph

/-! ### 1. Explicit `(n, 2)`-Regular Graph `regTwoGraph` & Antipodal Pairing -/

section RegTwoGraph

private lemma regTwoGraph_symm_aux (m : ℕ) {i j : Fin (2 * m)}
    (h : i ≠ j ∧ (i - j).val ≠ m) : j ≠ i ∧ (j - i).val ≠ m := by
  refine ⟨h.1.symm, ?_⟩
  intro hji
  have : NeZero (2 * m) := ⟨by have := i.isLt; omega⟩
  have hsum : (i - j) + (j - i) = 0 := (sub_add_sub_cancel i j i).trans (sub_self i)
  have hm_lt : m < 2 * m := by have := i.isLt; omega
  have hval : ((i - j).val + (j - i).val) % (2 * m) = 0 := by
    have hv := congrArg Fin.val hsum
    rw [Fin.val_add, Fin.val_zero] at hv
    exact hv
  rw [hji] at hval
  have hij_pos : 0 < (i - j).val := by
    by_contra h0
    have h0' : (i - j).val = 0 := by omega
    have hz : (0 : Fin (2 * m)).val = 0 := Fin.val_zero _
    have hij0 : i - j = 0 := Fin.ext (h0'.trans hz.symm)
    exact h.1 (sub_eq_zero.mp hij0)
  have hij_lt : (i - j).val < 2 * m := (i - j).isLt
  have hsum_lt : (i - j).val + m < 2 * m + 2 * m := by omega
  have hsum_eq : (i - j).val + m = 2 * m := by
    by_cases hle : (i - j).val + m < 2 * m
    · rw [Nat.mod_eq_of_lt hle] at hval
      omega
    · have hsub : (i - j).val + m = ((i - j).val + m - 2 * m) + 2 * m := by omega
      have hlt2 : (i - j).val + m - 2 * m < 2 * m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at hval
      omega
  exact h.2 (by omega)

/-- The explicit `(2m, 2)`-regular graph `R_{(2m, 2)}` (`advance.tex:266`, Figure `fig9`),
obtained from `K_{2m}` by removing the `m` antipodal pairs `{i, i + m}`. -/
def regTwoGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj i j := i ≠ j ∧ (i - j).val ≠ m
  symm := ⟨fun _ _ h ↦ regTwoGraph_symm_aux m h⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `(regTwoGraph m).Adj`. -/
theorem regTwoGraph_def (m : ℕ) :
    (regTwoGraph m).Adj = fun i j ↦ i ≠ j ∧ (i - j).val ≠ m := by
  unfold regTwoGraph
  rfl

/-- Adjacency characterization for `regTwoGraph m`. -/
@[simp]
theorem regTwoGraph_adj (m : ℕ) (i j : Fin (2 * m)) :
    (regTwoGraph m).Adj i j ↔ i ≠ j ∧ (i - j).val ≠ m := by
  unfold regTwoGraph
  rfl

/-- Adjacency characterization for `regTwoGraph m` using `Fin.ofNat (2 * m) m` when
`NeZero (2 * m)`. -/
theorem regTwoGraph_adj_ofNat (m : ℕ) [NeZero (2 * m)] (i j : Fin (2 * m)) :
    (regTwoGraph m).Adj i j ↔ i ≠ j ∧ i - j ≠ Fin.ofNat (2 * m) m := by
  have hm_lt : m < 2 * m := by
    have hpos : 0 < 2 * m := Nat.pos_of_ne_zero (NeZero.ne (2 * m))
    omega
  rw [regTwoGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  simp [Fin.ext_iff, Nat.mod_eq_of_lt hm_lt]

/-- Decidable adjacency instance for `regTwoGraph m`. -/
instance instDecidableRelRegTwoGraphAdj (m : ℕ) : DecidableRel (regTwoGraph m).Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j ∧ (i - j).val ≠ m) (regTwoGraph_adj m i j).symm

/-- `regTwoGraph m` is `(2 * m - 2)`-regular for every `m : ℕ`. -/
theorem regTwoGraph_isRegularOfDegree (m : ℕ) :
    (regTwoGraph m).IsRegularOfDegree (2 * m - 2) := by
  intro i
  have hm_pos : 0 < m := by have := i.isLt; omega
  have hi := i.isLt
  have hanti_val : (i.val + m) % (2 * m) = if i.val < m then i.val + m else i.val - m := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt (by omega)
    · have heq : i.val + m = (i.val - m) + 2 * m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let antipode : Fin (2 * m) := ⟨(i.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hanti_ne : antipode ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    change (i.val + m) % (2 * m) = i.val at hv
    rw [hanti_val] at hv
    split_ifs at hv <;> omega
  have hadj_iff : ∀ j : Fin (2 * m), (regTwoGraph m).Adj i j ↔ j ≠ i ∧ j ≠ antipode := by
    intro j
    rw [regTwoGraph_adj]
    refine and_congr ne_comm ?_
    rw [ne_eq, ne_eq, not_iff_not, Fin.ext_iff]
    change (i - j).val = m ↔ j.val = (i.val + m) % (2 * m)
    have hj := j.isLt
    rw [Fin.val_sub, hanti_val]
    have hsub_val : (2 * m - j.val + i.val) % (2 * m) =
        if j.val ≤ i.val then i.val - j.val else 2 * m - j.val + i.val := by
      split_ifs with hle
      · have heq : 2 * m - j.val + i.val = (i.val - j.val) + 2 * m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hsub_val]
    split_ifs <;> omega
  have hns : (regTwoGraph m).neighborFinset i = Finset.univ \ {i, antipode} := by
    ext j
    simp only [mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or]
    exact hadj_iff j
  rw [← card_neighborFinset_eq_degree, hns, Finset.card_sdiff]
  have hsub : ({i, antipode} : Finset (Fin (2 * m))) ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hanti_ne.symm]

/-- `regTwoGraph m` is vertex-transitive for every `m : ℕ`. -/
theorem regTwoGraph_isVertexTransitive (m : ℕ) :
    (regTwoGraph m).IsVertexTransitive := by
  rw [isVertexTransitive_iff]
  intro u v
  have hm_pos : 0 < m := by have := u.isLt; omega
  have : NeZero (2 * m) := ⟨by omega⟩
  let s : Set (Fin (2 * m)) := {0, Fin.ofNat (2 * m) m}ᶜ
  have hcirc : regTwoGraph m = circulantGraph s := by
    ext x y
    rw [regTwoGraph_adj_ofNat, circulantGraph_adj]
    refine and_congr_right fun hxy ↦ ?_
    have hm_lt : m < 2 * m := by omega
    have hneg_m : -(Fin.ofNat (2 * m) m) = Fin.ofNat (2 * m) m := by
      rw [neg_eq_iff_add_eq_zero, Fin.ext_iff, Fin.val_add, Fin.val_zero]
      have hof : (Fin.ofNat (2 * m) m).val = m := by simp [Nat.mod_eq_of_lt hm_lt]
      rw [hof, show m + m = 2 * m by omega, Nat.mod_self]
    have hsym : y - x ∈ s ↔ x - y ∈ s := by
      simp only [s, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      rw [← neg_sub x y, neg_eq_zero, neg_eq_iff_eq_neg, hneg_m]
    simp only [hsym, or_self]
    simp only [s, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ ⟨sub_ne_zero.mpr hxy, h⟩, fun h ↦ h.2⟩
  rw [hcirc]
  exact circulantGraph_isVertexTransitive s u v

/-- Any `(n - 2)`-regular graph `G` on `n ≥ 2` vertices admits a unique fixed-point-free
antipodal involution `mate : V → V` pairing each vertex with its unique non-neighbor, together
with an equivalence `Fin (n / 2) × Fin 2 ≃ V` satisfying `e (i, 1) = mate (e (i, 0))` and
`G.Adj (e (i, a)) (e (j, b)) ↔ i ≠ j` (and forcing `Even n`). -/
theorem exists_antipodal_involution_and_equiv_of_isRegularOfDegree_sub_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 2 ≤ n) (hreg : G.IsRegularOfDegree (n - 2)) :
    Even n ∧ ∃ mate : V → V,
      (∀ v, mate v ≠ v) ∧
      (∀ v, ¬ G.Adj v (mate v)) ∧
      (∀ v, mate (mate v) = v) ∧
      (∀ v u, u ≠ v → ¬ G.Adj v u → u = mate v) ∧
      ∃ e : Fin (n / 2) × Fin 2 ≃ V,
        (∀ i, e (i, 1) = mate (e (i, 0))) ∧
        (∀ i j a b, G.Adj (e (i, a)) (e (j, b)) ↔ i ≠ j) := by
  classical
  have hex_uniq : ∀ v : V, ∃! u : V, u ≠ v ∧ ¬ G.Adj v u := by
    intro v
    have hnc : ({u : V | u ≠ v ∧ ¬ G.Adj v u}).ncard = 1 := by
      rw [ncard_nonneighbors_eq, hcard, hreg v]
      omega
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hnc
    refine ⟨u, ?_, fun w hw ↦ ?_⟩
    · have : u ∈ ({u : V | u ≠ v ∧ ¬ G.Adj v u} : Set V) := hu ▸ Set.mem_singleton u
      exact this
    · have : w ∈ ({u} : Set V) := hu ▸ hw
      exact Set.mem_singleton_iff.mp this
  let mate : V → V := fun v ↦ Classical.choose (hex_uniq v)
  have hmate_spec : ∀ v : V, mate v ≠ v ∧ ¬ G.Adj v (mate v) :=
    fun v ↦ (Classical.choose_spec (hex_uniq v)).1
  have hmate_uniq : ∀ v u : V, u ≠ v → ¬ G.Adj v u → u = mate v :=
    fun v u hne hnadj ↦ (Classical.choose_spec (hex_uniq v)).2 u ⟨hne, hnadj⟩
  have hmate_invol : ∀ v : V, mate (mate v) = v := fun v ↦ by
    have hs := hmate_spec v
    exact (hmate_uniq (mate v) v hs.1.symm (fun hadj ↦ hs.2 hadj.symm)).symm
  let f : V ≃ Fin n := Fintype.equivFin V |>.trans (finCongr hcard)
  let A : Finset V := Finset.univ.filter fun v ↦ f v < f (mate v)
  have hA_iff_not : ∀ v : V, v ∈ A ↔ mate v ∉ A := fun v ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hmate_invol, not_lt]
    have hne : f (mate v) ≠ f v := f.injective.ne (hmate_spec v).1
    omega
  have hA_card_compl : A.card = (Finset.univ \ A).card := by
    refine Finset.card_bij (fun v _ ↦ mate v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, (hA_iff_not v).mp hv⟩
    · intro u _ v _ huv
      simpa only [hmate_invol] using congrArg mate huv
    · intro w hw
      rw [Finset.mem_sdiff] at hw
      refine ⟨mate w, ?_, hmate_invol w⟩
      have hnot : mate (mate w) ∉ A := by simpa only [hmate_invol] using hw.2
      exact (hA_iff_not (mate w)).mpr hnot
  have hA_sum : A.card + (Finset.univ \ A).card = n := by
    have hunion : A ∪ (Finset.univ \ A) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ A)
    have hdisj : Disjoint A (Finset.univ \ A) := disjoint_sdiff_self_right
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hcard] at hc
    exact hc.symm
  have h2A : 2 * A.card = n := by omega
  have heven : Even n := ⟨A.card, by omega⟩
  have hA_half : A.card = n / 2 := by omega
  let eA : Fin (n / 2) ≃ A := (finCongr hA_half.symm).trans A.equivFin.symm
  let eFun : Fin (n / 2) × Fin 2 → V := fun p ↦
    if p.2 = 0 then (eA p.1).1 else mate (eA p.1).1
  have heFun_inj : Function.Injective eFun := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    fin_cases a <;> fin_cases b
    · have : (eA i).1 = (eA j).1 := by simpa [eFun] using hij
      exact Prod.ext (eA.injective (Subtype.ext this)) rfl
    · exfalso
      have hiA : (eA i).1 ∈ A := (eA i).2
      have hjA : (eA j).1 ∈ A := (eA j).2
      have hEq : (eA i).1 = mate (eA j).1 := by simpa [eFun] using hij
      rw [hEq] at hiA
      exact (hA_iff_not (eA j).1).mp hjA hiA
    · exfalso
      have hiA : (eA i).1 ∈ A := (eA i).2
      have hjA : (eA j).1 ∈ A := (eA j).2
      have hEq : mate (eA i).1 = (eA j).1 := by simpa [eFun] using hij
      rw [← hEq] at hjA
      exact (hA_iff_not (eA i).1).mp hiA hjA
    · have : mate (eA i).1 = mate (eA j).1 := by simpa [eFun] using hij
      have heq' : (eA i).1 = (eA j).1 := by simpa only [hmate_invol] using congrArg mate this
      exact Prod.ext (eA.injective (Subtype.ext heq')) rfl
  have hcard_prod : Fintype.card (Fin (n / 2) × Fin 2) = Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard]
    omega
  let e : Fin (n / 2) × Fin 2 ≃ V :=
    Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card eFun).mpr
      ⟨heFun_inj, hcard_prod⟩)
  refine ⟨heven, mate, fun v ↦ (hmate_spec v).1, fun v ↦ (hmate_spec v).2, hmate_invol,
    hmate_uniq, e, fun i ↦ ?_, fun i j a b ↦ ?_⟩
  · simp [e, eFun]
  · refine ⟨fun hadj hij ↦ ?_, fun hij ↦ ?_⟩
    · subst hij
      fin_cases a <;> fin_cases b
      · exact G.loopless.irrefl _ hadj
      · exact (hmate_spec (eA i).1).2 (by simpa [e, eFun] using hadj)
      · exact (hmate_spec (eA i).1).2 (by simpa [e, eFun] using hadj.symm)
      · exact G.loopless.irrefl _ hadj
    · by_contra hnadj
      have hne_pair : (i, a) ≠ (j, b) := fun h ↦ hij (congrArg Prod.fst h)
      have hne_v : e (j, b) ≠ e (i, a) := e.injective.ne hne_pair.symm
      have hmate_eq : e (j, b) = mate (e (i, a)) := hmate_uniq _ _ hne_v hnadj
      have hmate_eval : mate (e (i, a)) = e (i, 1 - a) := by
        fin_cases a <;> simp [e, eFun, hmate_invol]
      have hpair := e.injective (hmate_eq.trans hmate_eval)
      exact hij (congrArg Prod.fst hpair).symm

/-- Every `(n - 2)`-regular graph on `n ≥ 2` vertices is isomorphic to `regTwoGraph (n / 2)`
(and in particular all `(n, 2)`-regular graphs of order `n` are mutually isomorphic, justifying
`advance.tex:391` for the `t = 2` class). -/
theorem iso_regTwoGraph_of_isRegularOfDegree_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 2 ≤ n) (hreg : G.IsRegularOfDegree (n - 2)) :
    Nonempty (G ≃g regTwoGraph (n / 2)) := by
  obtain ⟨heven, _, _, _, _, _, eG, _, hG_adj⟩ :=
    exists_antipodal_involution_and_equiv_of_isRegularOfDegree_sub_two hcard hn hreg
  have h2m : 2 * (n / 2) = n := Nat.mul_div_cancel' heven.two_dvd
  obtain ⟨_, _, _, _, _, _, eR, _, hR_adj⟩ :=
    exists_antipodal_involution_and_equiv_of_isRegularOfDegree_sub_two
      (Fintype.card_fin (2 * (n / 2))) (by omega) (regTwoGraph_isRegularOfDegree (n / 2))
  have hdiv : 2 * (n / 2) / 2 = n / 2 := Nat.mul_div_right _ (by omega)
  let eR' : Fin (n / 2) × Fin 2 ≃ Fin (2 * (n / 2)) :=
    (Equiv.prodCongr (finCongr hdiv.symm) (Equiv.refl (Fin 2))).trans eR
  refine ⟨{ toEquiv := eG.symm.trans eR', map_rel_iff' := ?_ }⟩
  intro u v
  obtain ⟨⟨i, a⟩, rfl⟩ := eG.surjective u
  obtain ⟨⟨j, b⟩, rfl⟩ := eG.surjective v
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, eR', Equiv.prodCongr_apply,
    Prod.map_apply, hR_adj, hG_adj, ne_eq, Equiv.apply_eq_iff_eq]

end RegTwoGraph

/-! ### 2. Theorem `mainteo1` (`advance.tex:270-298`), Figure 8 (`fig8`), and Figure 9 (`fig9`) -/

section MainTheoremOne

/-- **Theorem `mainteo1`** (`advance.tex:270-298`, `\label{mainteo1}`):
every `(n - 2)`-regular graph of even order `n ≥ 4` has locating rainbow connection number
`n / 2 + 1`. -/
theorem mainteo1 {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 4 ≤ n) (heven : Even n)
    (hreg : G.IsRegularOfDegree (n - 2)) :
    G.locatingRainbowConnectionNumber = ↑(n / 2 + 1) := by
  classical
  have h2t : 2 * 2 ≤ n + 1 := by omega
  have hed : G.ediam ≤ 2 := ediam_le_two_of_isRegularOfDegree_sub hcard h2t hreg
  have hhalf : 2 * (n / 2) = n := Nat.mul_div_cancel' heven.two_dvd
  have hlower : ¬ G.IsKLocatingRainbowColored (n / 2) := by
    intro hk
    obtain ⟨c, hc⟩ := isKLocatingRainbowColored_iff.mp hk
    let A : Finset (Fin (n / 2)) := Finset.univ.filter fun w ↦ ∃ v : V, G.colorCode c v w = 2
    have hfiber_le_one : ∀ w ∈ A, (Finset.univ.filter fun v : V ↦ c v = w).card ≤ 1 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨v₀, hv₀⟩ := hw.2
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      rw [Finset.mem_filter] at hu₁ hu₂
      have hs1 := ne_and_not_adj_of_colorCode_eq_two hv₀ hu₁.2
      have hs2 := ne_and_not_adj_of_colorCode_eq_two hv₀ hu₂.2
      have hnc : ({u : V | u ≠ v₀ ∧ ¬ G.Adj v₀ u}).ncard = 1 := by
        rw [ncard_nonneighbors_eq, hcard, hreg v₀]
        omega
      obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp hnc
      have h1 : u₁ ∈ ({u₀} : Set V) := hu₀ ▸ hs1
      have h2 : u₂ ∈ ({u₀} : Set V) := hu₀ ▸ hs2
      exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
    have hA_lt : A.card < n / 2 := by
      by_contra hge
      have hA_le : A.card ≤ n / 2 := by simpa using A.card_le_univ
      have hA_eq : A = Finset.univ := Finset.eq_univ_of_card A (by
        rw [Fintype.card_fin]
        omega)
      have hsum : Fintype.card V =
          ∑ w : Fin (n / 2), (Finset.univ.filter fun v : V ↦ c v = w).card := by
        rw [← Finset.card_univ]
        exact Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ (c v)
      have hle_sum : Fintype.card V ≤ ∑ _w : Fin (n / 2), 1 := by
        rw [hsum]
        refine Finset.sum_le_sum fun w _ ↦ hfiber_le_one w (hA_eq ▸ Finset.mem_univ w)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        hcard] at hle_sum
      omega
    let V₂ : Finset V := Finset.univ.filter fun v : V ↦ ∃ w : Fin (n / 2), G.colorCode c v w = 2
    let V₁ : Finset V := Finset.univ.filter fun v : V ↦ ∀ w : Fin (n / 2), G.colorCode c v w ≠ 2
    have hV₂_le : V₂.card ≤ A.card := by
      have hsub : V₂ ⊆ A.biUnion fun w ↦ Finset.univ.filter fun v : V ↦ G.colorCode c v w = 2 := by
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨w, hw⟩ := hv.2
        exact Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      have hle1 : ∀ w ∈ A, (Finset.univ.filter fun v : V ↦ G.colorCode c v w = 2).card ≤ 1 := by
        intro w _
        have hco3 := co2_part3 hcard hreg c w (t := 2)
        have hcoe : (Finset.univ.filter fun v : V ↦ G.colorCode c v w = 2).card =
            ({v : V | G.colorCode c v w = 2}).ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext v
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        omega
      simpa using Finset.sum_le_sum hle1
    have hV₁_le : V₁.card ≤ n / 2 := by
      have hinj : Set.InjOn c V₁ := by
        intro u hu v hv hc_eq
        rw [Finset.mem_coe, Finset.mem_filter] at hu hv
        refine hc.injective_colorCode (funext fun w ↦ ?_)
        by_cases hwu : w = c u
        · subst hwu
          rw [colorCode_apply, colorCode_apply, colorClassEDist_self, hc_eq, colorClassEDist_self]
        · by_cases hw_range : w ∈ Set.range c
          · have hne_u : c u ≠ w := fun h ↦ hwu h.symm
            have hne_v : c v ≠ w := fun h ↦ hwu (hc_eq.trans h).symm
            have hu1 : G.colorCode c u w = 1 :=
              (colorCode_eq_one_or_two_of_ne hed c u hw_range hne_u).resolve_right (hu.2 w)
            have hv1 : G.colorCode c v w = 1 :=
              (colorCode_eq_one_or_two_of_ne hed c v hw_range hne_v).resolve_right (hv.2 w)
            rw [hu1, hv1]
          · rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_top_of_notMem_range hw_range,
              colorClassEDist_eq_top_of_notMem_range hw_range]
      have hmaps : Set.MapsTo c V₁ (Finset.univ : Finset (Fin (n / 2))) :=
        fun u _ ↦ Finset.mem_univ (c u)
      simpa using Finset.card_le_card_of_injOn c hmaps hinj
    have huniv : Finset.univ ⊆ V₁ ∪ V₂ := fun v _ ↦ by
      by_cases h2 : ∃ w : Fin (n / 2), G.colorCode c v w = 2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      · push Not at h2
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    have htot := (Finset.card_le_card huniv).trans (Finset.card_union_le V₁ V₂)
    rw [Finset.card_univ, hcard] at htot
    omega
  have hupper : G.IsKLocatingRainbowColored (n / 2 + 1) := by
    obtain ⟨_, _, _, _, _, _, e, _, he_adj⟩ :=
      exists_antipodal_involution_and_equiv_of_isRegularOfDegree_sub_two hcard (by omega) hreg
    have : NeZero (n / 2) := ⟨by omega⟩
    let col : Fin (n / 2) × Fin 2 → Fin (n / 2 + 1) := fun p ↦
      if p.2 = 0 then Fin.castSucc p.1
      else if p.1 = 0 then Fin.last (n / 2)
      else 0
    let c : V → Fin (n / 2 + 1) := col ∘ e.symm
    have hc0 : ∀ i : Fin (n / 2), c (e (i, 0)) = Fin.castSucc i := fun i ↦ by
      simp [c, col]
    have hc10 : c (e (0, 1)) = Fin.last (n / 2) := by
      simp [c, col]
    have hc1 : ∀ {i : Fin (n / 2)}, i ≠ 0 → c (e (i, 1)) = 0 := fun {i} hi ↦ by
      simp [c, col, hi]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hrange_last : Fin.last (n / 2) ∈ Set.range c := ⟨e (0, 1), hc10⟩
    have hrange_cast : ∀ i : Fin (n / 2), Fin.castSucc i ∈ Set.range c :=
      fun i ↦ ⟨e (i, 0), hc0 i⟩
    have huniq_last : ∀ u : V, c u = Fin.last (n / 2) ↔ u = e (0, 1) := by
      intro u
      obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective u
      rcases hfin2 a with rfl | rfl
      · rw [hc0]
        refine ⟨fun h ↦ absurd (congrArg Fin.val h) ?_, fun h ↦ ?_⟩
        · simp only [Fin.val_castSucc, Fin.val_last]
          omega
        · exact absurd (congrArg Prod.snd (e.injective h)) h01
      · by_cases hi : i = 0
        · subst hi
          simp [hc10]
        · rw [hc1 hi]
          refine ⟨fun h ↦ absurd (congrArg Fin.val h) ?_, fun h ↦ ?_⟩
          · simp only [Fin.val_zero, Fin.val_last]
            omega
          · exact absurd (congrArg Prod.fst (e.injective h)) hi
    have huniq_cast : ∀ {i : Fin (n / 2)} (_ : i ≠ 0) (u : V),
        c u = Fin.castSucc i ↔ u = e (i, 0) := by
      intro i hi u
      obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective u
      rcases hfin2 b with rfl | rfl
      · rw [hc0]
        exact ⟨fun h ↦ by rw [Fin.castSucc_inj.mp h],
          fun h ↦ congrArg Fin.castSucc (congrArg Prod.fst (e.injective h))⟩
      · by_cases hj : j = 0
        · subst hj
          rw [hc10]
          refine ⟨fun h ↦ absurd (congrArg Fin.val h) ?_, fun h ↦ ?_⟩
          · simp only [Fin.val_last, Fin.val_castSucc]
            omega
          · exact absurd (congrArg Prod.snd (e.injective h)) h10
        · rw [hc1 hj]
          refine ⟨fun h ↦ absurd (Fin.ext ?_) hi, fun h ↦ ?_⟩
          · have hv := congrArg Fin.val h
            simpa only [Fin.val_zero, Fin.val_castSucc] using hv.symm
          · exact absurd (congrArg Prod.snd (e.injective h)) h10
    have hc_inj : Function.Injective (G.colorCode c) := by
      intro u v huv
      have hc_eq : c u = c v := by
        have h0 : G.colorCode c v (c u) = 0 := by
          rw [← congrFun huv (c u), colorCode_apply, colorClassEDist_self]
        exact (colorClassEDist_eq_zero_iff.mp h0).symm
      obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective u
      obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective v
      rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
      · rw [hc0, hc0, Fin.castSucc_inj] at hc_eq
        subst hc_eq; rfl
      · rw [hc0] at hc_eq
        by_cases hj : j = 0
        · subst hj
          rw [hc10] at hc_eq
          have hv := congrArg Fin.val hc_eq
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        · rw [hc1 hj] at hc_eq
          have hi0 : i = 0 := Fin.ext (by
            have hv := congrArg Fin.val hc_eq
            simpa only [Fin.val_castSucc, Fin.val_zero] using hv)
          subst hi0
          have h2 : G.colorCode c (e (0, 0)) (Fin.last (n / 2)) = 2 := by
            refine (colorCode_eq_two_iff_of_ediam_le_two hed c _ hrange_last).mpr ⟨?_, ?_⟩
            · rw [hc0]
              intro h
              have hv := congrArg Fin.val h
              simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last] at hv
              omega
            · intro w hw
              rw [(huniq_last w).mp hw]
              exact (he_adj 0 0 0 1).not.mpr (not_not.mpr rfl)
          have h1 : G.colorCode c (e (j, 1)) (Fin.last (n / 2)) = 1 := by
            rw [colorCode_apply]
            refine colorClassEDist_eq_one_of_adj ((he_adj j 0 1 1).mpr hj) hc10 ?_
            rw [hc1 hj]
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_zero, Fin.val_last] at hv
            omega
          have heq := congrFun huv (Fin.last (n / 2))
          rw [h2, h1] at heq
          exact absurd heq (by decide)
      · rw [hc0] at hc_eq
        by_cases hi : i = 0
        · subst hi
          rw [hc10] at hc_eq
          have hv := congrArg Fin.val hc_eq
          simp only [Fin.val_last, Fin.val_castSucc] at hv
          omega
        · rw [hc1 hi] at hc_eq
          have hj0 : j = 0 := Fin.ext (by
            have hv := congrArg Fin.val hc_eq
            simpa only [Fin.val_zero, Fin.val_castSucc] using hv.symm)
          subst hj0
          have h1 : G.colorCode c (e (i, 1)) (Fin.last (n / 2)) = 1 := by
            rw [colorCode_apply]
            refine colorClassEDist_eq_one_of_adj ((he_adj i 0 1 1).mpr hi) hc10 ?_
            rw [hc1 hi]
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_zero, Fin.val_last] at hv
            omega
          have h2 : G.colorCode c (e (0, 0)) (Fin.last (n / 2)) = 2 := by
            refine (colorCode_eq_two_iff_of_ediam_le_two hed c _ hrange_last).mpr ⟨?_, ?_⟩
            · rw [hc0]
              intro h
              have hv := congrArg Fin.val h
              simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last] at hv
              omega
            · intro w hw
              rw [(huniq_last w).mp hw]
              exact (he_adj 0 0 0 1).not.mpr (not_not.mpr rfl)
          have heq := congrFun huv (Fin.last (n / 2))
          rw [h1, h2] at heq
          exact absurd heq (by decide)
      · by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi; subst hj; rfl
        · subst hi
          rw [hc10, hc1 hj] at hc_eq
          have hv := congrArg Fin.val hc_eq
          simp only [Fin.val_last, Fin.val_zero] at hv
          omega
        · subst hj
          rw [hc1 hi, hc10] at hc_eq
          have hv := congrArg Fin.val hc_eq
          simp only [Fin.val_zero, Fin.val_last] at hv
          omega
        · by_cases hij : i = j
          · subst hij; rfl
          · have h2 : G.colorCode c (e (i, 1)) (Fin.castSucc i) = 2 := by
              refine (colorCode_eq_two_iff_of_ediam_le_two hed c _ (hrange_cast i)).mpr ⟨?_, ?_⟩
              · rw [hc1 hi]
                intro h
                exact hi (Fin.ext (by
                  have hv := congrArg Fin.val h
                  simpa only [Fin.val_zero, Fin.val_castSucc] using hv.symm))
              · intro w hw
                rw [(huniq_cast hi w).mp hw]
                exact (he_adj i i 1 0).not.mpr (not_not.mpr rfl)
            have h1 : G.colorCode c (e (j, 1)) (Fin.castSucc i) = 1 := by
              rw [colorCode_apply]
              refine colorClassEDist_eq_one_of_adj ((he_adj j i 1 0).mpr (Ne.symm hij)) (hc0 i) ?_
              rw [hc1 hj]
              intro h
              exact hi (Fin.ext (by
                have hv := congrArg Fin.val h
                simpa only [Fin.val_zero, Fin.val_castSucc] using hv.symm))
            have heq := congrFun huv (Fin.castSucc i)
            rw [h2, h1] at heq
            exact absurd heq (by decide)
    exact isKLocatingRainbowColored_iff.mpr
      ⟨c, isLocatingRainbowColoring_iff.mpr
        ⟨SimpleGraph.isRainbowVertexColoring_of_ediam_le_two hed c, hc_inj⟩⟩
  exact locatingRainbowConnectionNumber_eq_add_one_iff.mpr ⟨hupper, hlower⟩

/-- Specialization of **Theorem `mainteo1`** (`advance.tex:270-298`, `\label{mainteo1}`) to
`regTwoGraph m` (`R_{(2m, 2)}`) for `m ≥ 2`. -/
theorem mainteo1_regTwoGraph {m : ℕ} (hm : 2 ≤ m) :
    (regTwoGraph m).locatingRainbowConnectionNumber = ↑(m + 1) := by
  have h := mainteo1 (G := regTwoGraph m) (n := 2 * m) (Fintype.card_fin (2 * m))
    (by omega) (even_two_mul m) (regTwoGraph_isRegularOfDegree m)
  simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using h

/-- **Figure 9** (`advance.tex:259-264`, `\label{fig9}`, `Figure/n2reg.png`):
`(a)` `R_{(12,1)}` (`⊤ : SimpleGraph (Fin 12)`) is `11`-regular with `rvcl = 12`, and
`(b)` `R_{(12,2)}` (`regTwoGraph 6`) is `10`-regular, vertex-transitive, and satisfies
`rvcl(R_{(12,2)}) = 7`. -/
theorem fig9 :
    (⊤ : SimpleGraph (Fin 12)).IsRegularOfDegree (12 - 1) ∧
      (⊤ : SimpleGraph (Fin 12)).locatingRainbowConnectionNumber = 12 ∧
      (regTwoGraph 6).IsRegularOfDegree (12 - 2) ∧
      (regTwoGraph 6).IsVertexTransitive ∧
      (regTwoGraph 6).locatingRainbowConnectionNumber = 7 := by
  refine ⟨fun v ↦ ?_, ?_, regTwoGraph_isRegularOfDegree 6, regTwoGraph_isVertexTransitive 6, ?_⟩
  · rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]
  · simp [locatingRainbowConnectionNumber_top]
  · simpa using mainteo1_regTwoGraph (m := 6) (by decide)

/-- Explicit `Fin 9`-coloring of `regTwoGraph 8` (`R_{(16, 2)}`) from Figure 8
(`advance.tex:300-308`, `\label{fig8}`, `Figure/rn14.png`), assigning color `i` (`0..8`) to
vertices `0..8` (`v_1..v_9`) and color `0` (`1` in 1-based indexing) to vertices `9..15`
(`v_10..v_16`). -/
def fig8Coloring : Fin 16 → Fin 9 :=
  fun i ↦ if h : i.val < 9 then ⟨i.val, h⟩ else 0

/-- Definitional expansion of `fig8Coloring`. -/
theorem fig8Coloring_def :
    fig8Coloring = fun i : Fin 16 ↦ if h : i.val < 9 then ⟨i.val, h⟩ else 0 := by
  unfold fig8Coloring
  rfl

/-- Pointwise evaluation of `fig8Coloring`. -/
@[simp]
theorem fig8Coloring_apply (i : Fin 16) :
    fig8Coloring i = if h : i.val < 9 then ⟨i.val, h⟩ else 0 := by
  unfold fig8Coloring
  rfl

/-- `fig8Coloring` is a locating rainbow `Fin 9`-coloring of `regTwoGraph 8` (`R_{(16, 2)}`). -/
theorem fig8Coloring_isLocatingRainbowColoring :
    (regTwoGraph 8).IsLocatingRainbowColoring fig8Coloring := by
  have hed : (regTwoGraph 8).ediam ≤ 2 :=
    ediam_le_two_of_isRegularOfDegree_sub (Fintype.card_fin 16) (by omega)
      (regTwoGraph_isRegularOfDegree 8)
  refine isLocatingRainbowColoring_iff.mpr
    ⟨SimpleGraph.isRainbowVertexColoring_of_ediam_le_two hed fig8Coloring, fun u v huv ↦ ?_⟩
  have hc_eq : fig8Coloring u = fig8Coloring v := by
    have h0 : (regTwoGraph 8).colorCode fig8Coloring v (fig8Coloring u) = 0 := by
      rw [← congrFun huv (fig8Coloring u), colorCode_apply, colorClassEDist_self]
    exact (colorClassEDist_eq_zero_iff.mp h0).symm
  by_cases hu0 : fig8Coloring u = 0
  · have hv0 : fig8Coloring v = 0 := hc_eq.symm.trans hu0
    have h_u_cases : u = 0 ∨ 9 ≤ u.val := by
      by_contra hnot
      push Not at hnot
      have hlt : u.val < 9 := hnot.2
      have hval : (fig8Coloring u).val = u.val := by simp [fig8Coloring_apply, hlt]
      rw [hu0] at hval
      exact hnot.1 (Fin.ext hval.symm)
    let y₀ : Fin 16 := ⟨(u.val + 8) % 16, Nat.mod_lt _ (by decide)⟩
    have hy₀_lt : (u.val + 8) % 16 < 9 := by
      rcases h_u_cases with rfl | hu9
      · decide
      · have := u.isLt
        omega
    have hy₀_pos : 0 < y₀.val := by
      rcases h_u_cases with rfl | hu9
      · decide
      · have := u.isLt
        dsimp only [y₀]
        omega
    let a : Fin 9 := ⟨y₀.val, hy₀_lt⟩
    have ha_range : a ∈ Set.range fig8Coloring := by
      refine ⟨y₀, Fin.ext ?_⟩
      simp [fig8Coloring_apply, hy₀_lt, a, y₀]
    have huniq : ∀ w : Fin 16, fig8Coloring w = a ↔ w = y₀ := by
      intro w
      refine ⟨fun hw ↦ ?_,
        fun hw ↦ hw ▸ Fin.ext (by simp [fig8Coloring_apply, hy₀_lt, a, y₀])⟩
      have hw_val := congrArg Fin.val hw
      by_cases hw9 : w.val < 9
      · simp only [fig8Coloring_apply, hw9, ↓reduceDIte, a, y₀] at hw_val
        exact Fin.ext hw_val
      · simp only [fig8Coloring_apply, hw9, ↓reduceDIte, Fin.val_zero] at hw_val
        change 0 = y₀.val at hw_val
        omega
    have hu_nadj : ∀ x : Fin 16,
        ¬ (regTwoGraph 8).Adj x ⟨(x.val + 8) % 16, Nat.mod_lt _ (by decide)⟩ := by
      decide
    have hanti_inv : ∀ x y : Fin 16,
        y ≠ ⟨(x.val + 8) % 16, Nat.mod_lt _ (by decide)⟩ →
          ¬ (regTwoGraph 8).Adj y ⟨(x.val + 8) % 16, Nat.mod_lt _ (by decide)⟩ → y = x := by
      intro x
      fin_cases x <;> decide
    have hc_u_ne : fig8Coloring u ≠ a := by
      rw [hu0, ne_eq, Fin.ext_iff]
      change 0 ≠ y₀.val
      omega
    have h2u : (regTwoGraph 8).colorCode fig8Coloring u a = 2 := by
      refine (colorCode_eq_two_iff_of_ediam_le_two hed fig8Coloring u ha_range).mpr ⟨hc_u_ne, ?_⟩
      intro w hw
      rw [(huniq w).mp hw]
      exact hu_nadj u
    have h2v : (regTwoGraph 8).colorCode fig8Coloring v a = 2 := by
      rw [← congrFun huv a, h2u]
    have hv_nadj_raw := ne_and_not_adj_of_colorCode_eq_two h2v ((huniq y₀).mpr rfl)
    exact (hanti_inv u v hv_nadj_raw.1.symm hv_nadj_raw.2).symm
  · have hu_lt : u.val < 9 := by
      by_contra hnot
      exact hu0 (by simp [fig8Coloring_apply, hnot])
    have hv_lt : v.val < 9 := by
      by_contra hnot
      have hv0 : fig8Coloring v = 0 := by simp [fig8Coloring_apply, hnot]
      exact hu0 (hc_eq.trans hv0)
    have hval := congrArg Fin.val hc_eq
    simp only [fig8Coloring_apply, hu_lt, ↓reduceDIte, hv_lt] at hval
    exact Fin.ext hval

/-- **Figure 8** (`advance.tex:300-308`, `\label{fig8}`):
`fig8Coloring` is a locating rainbow `Fin 9`-coloring of `regTwoGraph 8` (`R_{(16, 2)}`),
witnessing `(regTwoGraph 8).locatingRainbowConnectionNumber = 9`. -/
theorem fig8 :
    (regTwoGraph 8).IsLocatingRainbowColoring fig8Coloring ∧
      (regTwoGraph 8).locatingRainbowConnectionNumber = 9 :=
  ⟨fig8Coloring_isLocatingRainbowColoring, by
    simpa using mainteo1_regTwoGraph (m := 8) (by decide)⟩

end MainTheoremOne

end Papers.arxiv_2403_06004
