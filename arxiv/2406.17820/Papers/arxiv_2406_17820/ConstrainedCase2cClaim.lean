module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedCase12

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 4 Claim 4.10 Subcases (`Y = ∅`, `Y₂' ≠ ∅`, `|Y₁| = 1`)

First part of the proof of Claim 4.10 in Section 4 Case 2(c) of Xu and Zhou
(`arXiv:2406.17820`, lines 844–892) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-- Cut-vertex contradiction when `w` has unique neighbor `c ≠ u` and `w ∉ {u, c}`. -/
lemma false_of_unique_neighbor_ne {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u c w : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hcu : c ≠ u) (hwu : w ≠ u) (hwc : w ≠ c) (huniq : ∀ z : V, G.Adj w z → z = c) : False := by
  refine hcut c hcu (isCutVertex_iff.mpr ⟨hconn, ⟨w, hwc⟩, ⟨u, hcu.symm⟩, ?_⟩)
  rintro ⟨p⟩
  cases p with
  | nil => exact hwu rfl
  | @cons _ v' _ hadj _ => exact absurd (huniq _ hadj) v'.2

/-- Eliminate `Y = ∅` when `x₀ ∈ partX0Star` and `(partX1 G X).Nonempty ∨ (partX2 G X).Nonempty`. -/
lemma claim410_Y_empty_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    {u x₀ : V} (hx₀ : x₀ ∈ partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)))
    (hY0 : partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hY : Finset.univ \ insert u (G.neighborFinset u) = ∅)
    (h12 : (partX1 G (G.neighborFinset u)).Nonempty ∨
      (partX2 G (G.neighborFinset u)).Nonempty) : False := by
  classical
  let X := G.neighborFinset u
  have hP4 := isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u
  have hx₀X : x₀ ∈ X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).1
  have hx₀_adj : ∀ {z : V}, G.Adj x₀ z → z = u :=
    fun h ↦ adj_eq_u_of_mem_partX0Star_of_partY0_empty hDCC1 hY0 hx₀ h
  have hX_univ : ∀ z : V, z ≠ u → z ∈ X := fun z hzu ↦ by
    by_contra hzX
    exact (hY ▸ Finset.notMem_empty z)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, Finset.mem_insert.not.mpr (not_or.mpr ⟨hzu, hzX⟩)⟩)
  have run_C : ∀ {v : V} {C : Finset V}, v ∈ C → C ⊆ X → x₀ ∉ C →
      (∀ a ∈ C, ∀ b ∈ X, G.Adj a b → b ∈ C) →
      (¬ HasDCC1 ((G ⊔ SimpleGraph.edge x₀ v).induce
        ((insert u (insert x₀ C) : Finset V) : Set V))) → False := by
    intro v C hvC hCX hx₀C hclosed hDCC_A
    have hvX : v ∈ X := hCX hvC
    have hx₀v : x₀ ≠ v := fun h ↦ hx₀C (h ▸ hvC)
    have hnadj : ¬ G.Adj x₀ v := fun h ↦ by
      rw [hx₀_adj h] at hvX
      exact G.notMem_neighborFinset_self u hvX
    let A : Set V := ((insert u (insert x₀ C) : Finset V) : Set V)
    let B : Set V := {z : V | z = u ∨ (z ≠ x₀ ∧ z ∉ C)}
    have huA : u ∈ A := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    have hx₀A : x₀ ∈ A :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hvA : v ∈ A :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvC))
    have hinter : (A ∩ B).Subsingleton := by
      have mem_u : ∀ {z : V}, z ∈ A → z ∈ B → z = u := fun {z} hzA hzB ↦ by
        rcases Finset.mem_insert.mp hzA with rfl | hz'
        · rfl
        · rcases Finset.mem_insert.mp hz' with rfl | hzC
          · exact hzB.elim id fun h ↦ absurd rfl h.1
          · exact hzB.elim id fun h ↦ absurd hzC h.2
      intro a ha b hb; exact (mem_u ha.1 ha.2).trans (mem_u hb.1 hb.2).symm
    have hsep : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := fun a b hab ↦ by
      have side : ∀ {p q : V}, G.Adj p q → (p = x₀ ∨ p ∈ C) → q ∈ A := fun {p q} hpq hp ↦ by
        rcases hp with rfl | hpC
        · rw [hx₀_adj hpq]; exact huA
        · by_cases hqu : q = u
          · rw [hqu]; exact huA
          · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (hclosed p hpC q (hX_univ q hqu) hpq)))
      by_cases ha : a = x₀ ∨ a ∈ C
      · refine Or.inl ⟨?_, side hab ha⟩
        rcases ha with rfl | haC
        · exact hx₀A
        · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem haC))
      · by_cases hb : b = x₀ ∨ b ∈ C
        · refine Or.inl ⟨side hab.symm hb, ?_⟩
          rcases hb with rfl | hbC
          · exact hx₀A
          · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbC))
        · push Not at ha hb
          exact Or.inr ⟨Or.inr ha, Or.inr hb⟩
    exact false_of_add_edge_split hDCC1 hconn hmax hx₀v hnadj hinter hx₀A hvA hsep hDCC_A
  rcases h12 with ⟨v, hv1⟩ | ⟨w, hw2⟩
  · obtain ⟨v', ⟨hv'X, hvv'⟩, _⟩ := existsUnique_adj_of_mem_partX1 hv1
    have hvX : v ∈ X := (mem_partX1_iff.mp hv1).1
    obtain ⟨_, hfv, hfv'⟩ := mem_partX1_of_mem_partX1_adj hv1 hv'X hvv'
    have hx₀_not : x₀ ∉ ({v, v'} : Finset V) := fun h ↦ by
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact degIn_eq_zero_iff.mp (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).2
          v' hv'X hvv'
      · exact degIn_eq_zero_iff.mp (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).2
          v hvX (Finset.mem_singleton.mp h' ▸ hvv'.symm)
    refine run_C (v := v) (C := {v, v'}) (Finset.mem_insert_self _ _)
      (Finset.insert_subset hvX (Finset.singleton_subset_iff.mpr hv'X)) hx₀_not
      (fun a ha b hb hab ↦ ?_) (not_hasDCC1_of_card_le_four ?_)
    · rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Finset.mem_insert_of_mem (hfv ▸ Finset.mem_filter.mpr ⟨hb, hab⟩)
      · rw [Finset.mem_singleton.mp ha'] at hab
        have hbm : b ∈ ({v} : Finset V) := hfv' ▸ Finset.mem_filter.mpr ⟨hb, hab⟩
        rw [Finset.mem_singleton.mp hbm]; exact Finset.mem_insert_self _ _
    · have hcard : Fintype.card ((insert u (insert x₀ ({v, v'} : Finset V)) : Finset V) : Set V) =
          (insert u (insert x₀ ({v, v'} : Finset V))).card :=
        Fintype.card_ofFinset _ fun _ ↦ Iff.rfl
      rw [hcard]
      exact (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ Finset.card_le_two)))
  · have hC_ne : (partX2Center G X).Nonempty := by
      by_cases hwC : w ∈ partX2Center G X
      · exact ⟨w, hwC⟩
      · obtain ⟨_, c, ⟨hcC, _⟩, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff
          hP4 (Finset.mem_sdiff.mpr ⟨hw2, hwC⟩)
        exact ⟨c, hcC⟩
    obtain ⟨c, hcC⟩ := hC_ne
    have hcX : c ∈ X := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hcC).1).1
    let S : Finset V := X.filter (G.Adj c)
    let C : Finset V := insert c S
    have hSX : S ⊆ X := Finset.filter_subset _ _
    have hx₀_notC : x₀ ∉ C := fun h ↦ by
      rcases Finset.mem_insert.mp h with rfl | hS
      · have hdeg := (mem_partX2Center_iff.mp hcC).2
        have h0 := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).2
        dsimp only [X] at hdeg h0; omega
      · exact degIn_eq_zero_iff.mp (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).2
          c hcX (Finset.mem_filter.mp hS).2.symm
    have hclosed : ∀ a ∈ C, ∀ b ∈ X, G.Adj a b → b ∈ C := fun a ha b hb hab ↦ by
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb, hab⟩)
      · have hs := mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hcC
          (Finset.mem_filter.mp haS).1 (Finset.mem_filter.mp haS).2
        obtain ⟨hd1, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hs
        have hle1 : (X.filter (G.Adj a)).card ≤ 1 := (degIn_apply G X a ▸ hd1).le
        have hbc : b = c := Finset.card_le_one.mp hle1 b (Finset.mem_filter.mpr ⟨hb, hab⟩)
          c (Finset.mem_filter.mpr ⟨hcX, (Finset.mem_filter.mp haS).2.symm⟩)
        exact hbc ▸ Finset.mem_insert_self _ _
    refine run_C (v := c) (C := C) (Finset.mem_insert_self _ _)
      (Finset.insert_subset hcX hSX) hx₀_notC hclosed ?_
    let A : Set V := ((insert u (insert x₀ C) : Finset V) : Set V)
    have huA : u ∈ A := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    have hcA : c ∈ A := Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have huc : (⟨u, huA⟩ : A) ≠ ⟨c, hcA⟩ := fun h ↦ by
      have h' : u = c := Subtype.mk.inj h
      rw [← h'] at hcX
      exact G.notMem_neighborFinset_self u hcX
    refine not_hasDCC1_of_indep_sdiff_pair huc fun a b hau hbc hbu hac hadj ↦ ?_
    have mem_S_of : ∀ z : A, z ≠ ⟨u, huA⟩ → z ≠ ⟨c, hcA⟩ → z.1 = x₀ ∨ z.1 ∈ S := by
      intro z hzu hzc
      have hz' : z.1 ∈ insert u (insert x₀ (insert c S)) := z.2
      rcases Finset.mem_insert.mp hz' with h | h
      · exact absurd (Subtype.ext h) hzu
      · rcases Finset.mem_insert.mp h with h | h
        · exact Or.inl h
        · rcases Finset.mem_insert.mp h with h | h
          · exact absurd (Subtype.ext h) hzc
          · exact Or.inr h
    change (G ⊔ SimpleGraph.edge x₀ c).Adj a.1 b.1 at hadj
    rcases hadj with hG | he
    · rcases mem_S_of a hau hbc with ha0 | haS <;> rcases mem_S_of b hbu hac with hb0 | hbS
      · exact (G.loopless.irrefl x₀) (by rwa [ha0, hb0] at hG)
      · have hGx : G.Adj x₀ b.1 := (congrArg (fun t ↦ G.Adj t b.1) ha0).mp hG
        exact hbu (Subtype.ext (hx₀_adj hGx))
      · have hGx : G.Adj x₀ a.1 := (congrArg (fun t ↦ G.Adj t a.1) hb0).mp hG.symm
        exact hau (Subtype.ext (hx₀_adj hGx))
      · have hs := mem_sdiff_partX2Center_of_mem_partX2Center_adj hP4 hcC
          (Finset.mem_filter.mp haS).1 (Finset.mem_filter.mp haS).2
        obtain ⟨hd1, _⟩ := degIn_eq_one_and_existsUnique_center_of_mem_partX2_sdiff hP4 hs
        have hle1 : (X.filter (G.Adj a.1)).card ≤ 1 := (degIn_apply G X a.1 ▸ hd1).le
        have hbc' : b.1 = c := Finset.card_le_one.mp hle1 b.1
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbS).1, hG⟩)
          c (Finset.mem_filter.mpr ⟨hcX, (Finset.mem_filter.mp haS).2.symm⟩)
        exact hac (Subtype.ext hbc')
    · rw [SimpleGraph.edge_adj] at he
      rcases he.1 with ⟨_, hbc'⟩ | ⟨hac', _⟩
      · exact hac (Subtype.ext hbc')
      · exact hbc (Subtype.ext hac')

/-- Eliminate `(partY2Prime G X Y).Nonempty` when `|X₀*| = 1` and `Y₀ = ∅`. -/
lemma claim410_Y2Prime_nonempty_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : (partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card = 1)
    (hY0 : partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hY2p : (partY2Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty) : False := by
  classical
  let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
  obtain ⟨heq1, _⟩ :=
    case2_crossEdgeCount_eq1_and_mul hDCC1 hconn h5 hspec hx_eig (hx_pos u) hx_max hcut
  have hcross0 : crossEdgeCount G (partX0Star G X Y) (partY0 G X Y) = 0 := by
    rw [hY0, crossEdgeCount_comm, crossEdgeCount_eq_sum_degIn_left]; simp
  have hY0c : (partY0 G X Y).card = 0 := by rw [hY0, Finset.card_empty]
  obtain ⟨w₀, hw₀⟩ := hY2p
  obtain ⟨hw₀Y, c₀, hc₀C, hc₀w₀⟩ := mem_partY2Prime_iff.mp hw₀
  have h1leX2c : 1 ≤ (partX2Center G X).card := Finset.card_pos.mpr ⟨c₀, hc₀C⟩
  have h1leY2p : 1 ≤ (partY2Prime G X Y).card := Finset.card_pos.mpr ⟨w₀, hw₀⟩
  obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X
  have hX1_c : (partX1 G X).card = 0 := by dsimp only [X, Y] at *; omega
  have hY0p_c : (partY0Prime G X Y).card = 0 := by dsimp only [X, Y] at *; omega
  have hX1_e : partX1 G X = ∅ := Finset.card_eq_zero.mp hX1_c
  have hY0p_e : partY0Prime G X Y = ∅ := Finset.card_eq_zero.mp hY0p_c
  have hYc : Y.card = (partY1 G X Y).card + (partY2Prime G X Y).card + (partY2 G X Y).card := by
    have h := card_partY_eq hDCC1 u
    dsimp only [X, Y] at *; omega
  have heXY_le : crossEdgeCount G X Y ≤
      (partX0Prime G X Y).card + (partY2Prime G X Y).card + 2 * (partY2 G X Y).card := by
    have he1 : crossEdgeCount G X Y =
        crossEdgeCount G (partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X) Y +
          crossEdgeCount G (partX2 G X \ partX2Center G X) Y := by
      have hsp := crossEdgeCount_partX0Star_eq hDCC1 u
      have hx3 := crossEdgeCount_partX3_eq_zero hDCC1 hconn hcut
      have h0s : crossEdgeCount G (partX0Star G X Y) Y = 0 := by rw [hsp, hcross0]
      have hX_split : X = partX0Star G X Y ∪ (partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X) ∪
          (partX2 G X \ partX2Center G X) ∪ partX3 G X := by
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff, mem_partX0Star_iff]
        refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
        · have hv' := partX_union_eq G X ▸ hv
          simp only [Finset.mem_union] at hv'
          rcases hv' with ((hv0 | hv1) | hv2) | hv3
          · exact if h0p : v ∈ partX0Prime G X Y then .inl (.inl (.inr (.inl (.inl h0p))))
              else .inl (.inl (.inl ⟨hv0, h0p⟩))
          · exact .inl (.inl (.inr (.inl (.inr hv1))))
          · exact if h2c : v ∈ partX2Center G X then .inl (.inl (.inr (.inr h2c)))
              else .inl (.inr ⟨hv2, h2c⟩)
          · exact .inr hv3
        · rcases hv with ((⟨hv0, _⟩ | ((hv0p | hv1) | hv2c)) | ⟨hv2, _⟩) | hv3
          exacts [(mem_partX0_iff.mp hv0).1, (mem_partX0_iff.mp (partX0Prime_subset_partX0 hv0p)).1,
            (mem_partX1_iff.mp hv1).1, (mem_partX2_iff.mp (mem_partX2Center_iff.mp hv2c).1).1,
            (mem_partX2_iff.mp hv2).1, (mem_partX3_iff.mp hv3).1]
      obtain ⟨d01, d03, d13, d2⟩ := disjoint_partX G X
      have hA0_A1 :
          Disjoint (partX0Star G X Y) (partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X) :=
        Finset.disjoint_left.mpr fun a ha0 ha1 ↦ by
          have ha0' : a ∈ partX0 G X := (mem_partX0Star_iff.mp ha0).1
          rcases Finset.mem_union.mp ha1 with ha01 | ha2c
          · rcases Finset.mem_union.mp ha01 with ha0p | ha1'
            · exact Finset.disjoint_left.mp (disjoint_partX0Star_partX0Prime G X Y) ha0 ha0p
            · exact Finset.disjoint_left.mp d01 ha0' ha1'
          · exact Finset.disjoint_left.mp d2
              (Finset.mem_union_left _ (Finset.mem_union_left _ ha0'))
              (mem_partX2Center_iff.mp ha2c).1
      have hA01_A2 : Disjoint (partX0Star G X Y ∪
          (partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X))
          (partX2 G X \ partX2Center G X) := Finset.disjoint_left.mpr fun a h01 ha2 ↦ by
        rcases Finset.mem_union.mp h01 with ha0 | ha1
        · exact Finset.disjoint_left.mp d2 (Finset.mem_union_left _ (Finset.mem_union_left _
            (mem_partX0Star_iff.mp ha0).1)) (Finset.mem_sdiff.mp ha2).1
        · rcases Finset.mem_union.mp ha1 with ha01 | ha2c
          · rcases Finset.mem_union.mp ha01 with ha0p | ha1'
            · exact Finset.disjoint_left.mp d2 (Finset.mem_union_left _ (Finset.mem_union_left _
                (partX0Prime_subset_partX0 ha0p))) (Finset.mem_sdiff.mp ha2).1
            · exact Finset.disjoint_left.mp d2 (Finset.mem_union_left _ (Finset.mem_union_right _
                ha1')) (Finset.mem_sdiff.mp ha2).1
          · exact (Finset.mem_sdiff.mp ha2).2 ha2c
      have hA012_A3 : Disjoint (partX0Star G X Y ∪
          (partX0Prime G X Y ∪ partX1 G X ∪ partX2Center G X) ∪ (partX2 G X \ partX2Center G X))
          (partX3 G X) := Finset.disjoint_left.mpr fun a h012 ha3 ↦ by
        rcases Finset.mem_union.mp h012 with h01 | ha2
        · rcases Finset.mem_union.mp h01 with ha0 | ha1
          · exact Finset.disjoint_left.mp d03 (mem_partX0Star_iff.mp ha0).1 ha3
          · rcases Finset.mem_union.mp ha1 with ha01 | ha2c
            · rcases Finset.mem_union.mp ha01 with ha0p | ha1'
              · exact Finset.disjoint_left.mp d03 (partX0Prime_subset_partX0 ha0p) ha3
              · exact Finset.disjoint_left.mp d13 ha1' ha3
            · exact Finset.disjoint_left.mp d2 (Finset.mem_union_right _ ha3)
                (mem_partX2Center_iff.mp ha2c).1
        · exact Finset.disjoint_left.mp d2 (Finset.mem_union_right _ ha3)
            (Finset.mem_sdiff.mp ha2).1
      conv_lhs => rw [hX_split]
      rw [crossEdgeCount_union_left G hA012_A3, crossEdgeCount_union_left G hA01_A2,
        crossEdgeCount_union_left G hA0_A1]
      rw [hx3, add_zero, h0s, zero_add]
    have hx2 := crossEdgeCount_partX2_sdiff_center_eq hDCC1 hconn hcut
    have hx2c := crossEdgeCount_partX2Center_eq hDCC1 hconn hcut
    have hd_0p_1 : Disjoint (partX0Prime G X Y) (partX1 G X) :=
      Finset.disjoint_left.mpr fun a ha0 ha1 ↦
        Finset.disjoint_left.mp (disjoint_partX G X).1 (partX0Prime_subset_partX0 ha0) ha1
    have hd_0p1_2c : Disjoint (partX0Prime G X Y ∪ partX1 G X) (partX2Center G X) :=
      Finset.disjoint_left.mpr fun a h01 ha2c ↦ by
        rcases Finset.mem_union.mp h01 with ha0p | ha1
        · exact Finset.disjoint_left.mp (disjoint_partX G X).2.2.2
            (Finset.mem_union_left _ (Finset.mem_union_left _ (partX0Prime_subset_partX0 ha0p)))
            (mem_partX2Center_iff.mp ha2c).1
        · exact Finset.disjoint_left.mp (disjoint_partX G X).2.2.2
            (Finset.mem_union_left _ (Finset.mem_union_right _ ha1))
            (mem_partX2Center_iff.mp ha2c).1
    have h0p_mul : crossEdgeCount G (partX0Prime G X Y) Y ≤ (partX0Prime G X Y).card := by
      by_cases h0p : (partX0Prime G X Y).card = 0
      · have h0pe : partX0Prime G X Y = ∅ := Finset.card_eq_zero.mp h0p
        rw [h0pe, crossEdgeCount_eq_sum_degIn_left]; simp
      · have hYc1 : Y.card ≤ 1 := by dsimp only [X, Y] at *; omega
        have hle_m : crossEdgeCount G (partX0Prime G X Y) Y ≤
            (partX0Prime G X Y).card * Y.card := by
          rw [crossEdgeCount_def, ← Finset.card_product]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        exact hle_m.trans (by
          calc (partX0Prime G X Y).card * Y.card ≤ (partX0Prime G X Y).card * 1 :=
                Nat.mul_le_mul_left _ hYc1
            _ = (partX0Prime G X Y).card := mul_one _)
    have heX1 : crossEdgeCount G (partX1 G X) Y = 0 := by
      rw [hX1_e, crossEdgeCount_eq_sum_degIn_left]; simp
    rw [crossEdgeCount_union_left G hd_0p1_2c, crossEdgeCount_union_left G hd_0p_1] at he1
    dsimp only [X, Y] at *; omega
  have heq_nb := neighborhood_bound_parts h5 hDCC1 hspec hx_pos hx_eig hx_max
  have hX0p_c : (partX0Prime G X Y).card = 0 := by dsimp only [X, Y] at *; omega
  have hY1_c : (partY1 G X Y).card = 0 := by dsimp only [X, Y] at *; omega
  have hY2_c : (partY2 G X Y).card = 0 := by dsimp only [X, Y] at *; omega
  have hY2p_c : (partY2Prime G X Y).card = 1 := by dsimp only [X, Y] at *; omega
  have hX0p_e : partX0Prime G X Y = ∅ := Finset.card_eq_zero.mp hX0p_c
  have hY_eq_w₀ : Y = {w₀} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hw₀Y) (by
      rw [Finset.card_singleton]; dsimp only [X, Y] at *; omega)).symm
  have hc₀u : c₀ ≠ u := ((G.mem_neighborFinset u c₀).mp
    (mem_partX2_iff.mp (mem_partX2Center_iff.mp hc₀C).1).1).ne.symm
  have hw₀u : w₀ ≠ u := fun h ↦
    (Finset.mem_sdiff.mp hw₀Y).2 (Finset.mem_insert.mpr (.inl h))
  have hw₀c₀ : w₀ ≠ c₀ := hc₀w₀.ne.symm
  refine false_of_unique_neighbor_ne hconn hcut hc₀u hw₀u hw₀c₀ fun z hwz ↦ ?_
  by_cases hzY : z ∈ Y
  · rw [hY_eq_w₀, Finset.mem_singleton] at hzY; exact absurd (hzY ▸ hwz) (G.loopless.irrefl w₀)
  · by_cases hzu : z = u
    · exact absurd (hzu ▸ hwz.symm) fun h ↦
        (Finset.mem_sdiff.mp hw₀Y).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w₀).mpr h))
    · have hzX : z ∈ X := by
        by_contra hn; exact hzY (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzu, hn]⟩)
      have hsub :=
        filter_adj_sdiff_subset_partX0_of_mem_partX2Center hDCC1 hconn hcut hc₀C hw₀Y hc₀w₀
      by_contra hzc
      have hz0 := hsub (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hzX, hwz⟩, Finset.notMem_singleton.mpr hzc⟩)
      rw [← partX0Star_union_partX0Prime G X Y, Finset.mem_union] at hz0
      rcases hz0 with hz0s | hz0p
      · have := crossEdgeCount_partX0Star_eq hDCC1 u
        have hzero : crossEdgeCount G (partX0Star G X Y) Y = 0 := by rw [this, hcross0]
        rw [crossEdgeCount_eq_sum_degIn_left, Finset.sum_eq_zero_iff] at hzero
        exact degIn_eq_zero_iff.mp (hzero z hz0s) w₀ hw₀Y hwz.symm
      · exact (hX0p_e ▸ Finset.notMem_empty z) hz0p

/-- Eliminate `|Y₁| = 1`, `X₀* = {x₀}`, `Y₀ = ∅`, `X₁ = {v₁, v₂}`, `X₂ = ∅`, `|X₀'| ≤ 1`. -/
lemma claim410_Y1_eq_one_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    {u x₀ v₁ v₂ w : V} (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s_eq : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = {x₀})
    (hY0 : partY0 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hX1 : partX1 G (G.neighborFinset u) = {v₁, v₂})
    (hX2 : partX2 G (G.neighborFinset u) = ∅)
    (hX0p_le : (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).card ≤ 1)
    (hY_eq : Finset.univ \ insert u (G.neighborFinset u) = {w}) : False := by
  classical
  let X := G.neighborFinset u; let Y := Finset.univ \ insert u X
  have hx₀ : x₀ ∈ partX0Star G X Y := hX0s_eq ▸ Finset.mem_singleton_self x₀
  have hx₀_adj : ∀ {z : V}, G.Adj x₀ z → z = u :=
    fun h ↦ adj_eq_u_of_mem_partX0Star_of_partY0_empty hDCC1 hY0 hx₀ h
  have hwY : w ∈ Y := by dsimp only [Y, X]; rw [hY_eq]; exact Finset.mem_singleton_self w
  have hx₀w : x₀ ≠ w := fun h ↦
    (Finset.mem_sdiff.mp hwY).2 (Finset.mem_insert_of_mem
      (h ▸ (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).1))
  have hn_adj : ¬ G.Adj x₀ w := fun h ↦
    (Finset.mem_sdiff.mp hwY).2 (hx₀_adj h ▸ Finset.mem_insert_self u X)
  let A : Set V := {z : V | z ∉ partX3 G X}
  let B : Set V := {z : V | z = u ∨ z ∈ partX3 G X}
  have hx₀A : x₀ ∈ A := Finset.disjoint_left.mp (disjoint_partX G X).2.1
    (mem_partX0Star_iff.mp hx₀).1
  have hwA : w ∈ A := fun h ↦ (Finset.mem_sdiff.mp hwY).2
    (Finset.mem_insert_of_mem (mem_partX3_iff.mp h).1)
  have huA : u ∈ A := fun h ↦ G.notMem_neighborFinset_self u (mem_partX3_iff.mp h).1
  have hinter : (A ∩ B).Subsingleton := fun a ha b hb ↦
    (ha.2.resolve_right ha.1).trans (hb.2.resolve_right hb.1).symm
  have hsep : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := fun a b hab ↦ by
    by_cases ha3 : a ∈ partX3 G X
    · exact Or.inr ⟨Or.inr ha3, adj_mem_insert_partX3_of_mem_partX3 hDCC1 hconn hcut ha3 hab⟩
    · by_cases hb3 : b ∈ partX3 G X
      · exact Or.inr ⟨adj_mem_insert_partX3_of_mem_partX3 hDCC1 hconn hcut hb3 hab.symm, Or.inr hb3⟩
      · exact Or.inl ⟨ha3, hb3⟩
  refine false_of_add_edge_split hDCC1 hconn hmax hx₀w hn_adj hinter hx₀A hwA hsep ?_
  intro hDCC
  let G' := G ⊔ SimpleGraph.edge x₀ w
  obtain ⟨_, c, hc⟩ := hasDCC1_iff.mp hDCC
  obtain ⟨z₀, hz₀⟩ := isDCC1_iff.mp hc
  have hcyc : c.IsCycle := (isDCC1At_iff.mp hz₀).1
  obtain ⟨s, hs4, hs⟩ := (isDCC1At_iff_exists_finset_four_neighbors hcyc hz₀.mem_support).mp hz₀
  have hmem_A : ∀ z : V, z ∈ A →
      z = u ∨ z = x₀ ∨ z = v₁ ∨ z = v₂ ∨ z = w ∨ z ∈ partX0Prime G X Y := fun z hzA ↦ by
    by_cases hzu : z = u
    · exact Or.inl hzu
    · by_cases hzX : z ∈ X
      · have hm := partX_union_eq G X ▸ hzX; simp only [Finset.mem_union] at hm
        rcases hm with ((hz0 | hz1) | hz2) | hz3
        · rw [← partX0Star_union_partX0Prime G X Y, Finset.mem_union, hX0s_eq,
            Finset.mem_singleton] at hz0
          exact hz0.elim (fun h ↦ .inr (.inl h)) (fun h ↦ .inr (.inr (.inr (.inr (.inr h)))))
        · rw [hX1, Finset.mem_insert, Finset.mem_singleton] at hz1
          rcases hz1 with rfl | rfl <;> tauto
        · exact absurd hz2 (hX2 ▸ Finset.notMem_empty z)
        · exact absurd hz3 hzA
      · have hzY : z ∈ Y := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ z, Finset.mem_insert.not.mpr (not_or.mpr ⟨hzu, hzX⟩)⟩
        dsimp only [Y, X] at hzY; rw [hY_eq, Finset.mem_singleton] at hzY; tauto
  have hx₀_only : ∀ {y : A}, G'.Adj x₀ y.1 → y.1 = u ∨ y.1 = w := fun {y} hy ↦ by
    rcases hy with hG | he
    · exact .inl (hx₀_adj hG)
    · rw [SimpleGraph.edge_adj] at he
      exact .inr (he.1.elim (·.2) fun h ↦ absurd h.1 hx₀w)
  have hX0p_only : ∀ {x' : V}, x' ∈ partX0Prime G X Y → ∀ {y : A},
      G'.Adj x' y.1 → y.1 = u ∨ y.1 = w := fun {x'} hx' {y} hy ↦ by
    have hx'X0 : x' ∈ partX0 G X := partX0Prime_subset_partX0 hx'
    have hx'x₀ : x' ≠ x₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_partX0Star_partX0Prime G X Y) (h ▸ hx₀) hx'
    have hx'w : x' ≠ w := fun h ↦
      (Finset.mem_sdiff.mp hwY).2 (Finset.mem_insert_of_mem (h ▸ (mem_partX0_iff.mp hx'X0).1))
    rcases hy with hG | he
    · by_cases hyu : y.1 = u
      · exact .inl hyu
      · by_cases hyX : y.1 ∈ X
        · exact absurd hG (degIn_eq_zero_iff.mp (mem_partX0_iff.mp hx'X0).2 y.1 hyX)
        · have hyY : y.1 ∈ Y := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ y.1, Finset.mem_insert.not.mpr (not_or.mpr ⟨hyu, hyX⟩)⟩
          dsimp only [Y, X] at hyY
          exact .inr (Finset.mem_singleton.mp (hY_eq ▸ hyY))
    · rw [SimpleGraph.edge_adj] at he
      rcases he.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hx'x₀
      · exact absurd h1 hx'w
  have hv₁_only : ∀ {y : A}, G'.Adj v₁ y.1 → y.1 = u ∨ y.1 = v₂ ∨ y.1 = w := fun {y} hy ↦ by
    have hv₁1 : v₁ ∈ partX1 G X := hX1 ▸ Finset.mem_insert_self _ _
    have hv₁_notY : v₁ ∉ Y := fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (mem_partX1_iff.mp hv₁1).1)
    have hv₁x₀ : v₁ ≠ x₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_partX G X).1 (h ▸ (mem_partX0Star_iff.mp hx₀).1) hv₁1
    rcases hy with hG | he
    · by_cases hyu : y.1 = u
      · exact .inl hyu
      · by_cases hyX : y.1 ∈ X
        · obtain ⟨v', ⟨hv'X, hvv'⟩, huniq⟩ := existsUnique_adj_of_mem_partX1 hv₁1
          obtain ⟨hv'1, _, _⟩ := mem_partX1_of_mem_partX1_adj hv₁1 hv'X hvv'
          have hvy : y.1 = v' := huniq y.1 ⟨hyX, hG⟩
          have hv'mem : v' ∈ ({v₁, v₂} : Finset V) := hX1 ▸ hv'1
          rcases Finset.mem_insert.mp hv'mem with h1 | h2
          · exact absurd (h1 ▸ hvv') (G.loopless.irrefl v₁)
          · exact .inr (.inl (hvy.trans (Finset.mem_singleton.mp h2)))
        · have hyY : y.1 ∈ Y := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ y.1, Finset.mem_insert.not.mpr (not_or.mpr ⟨hyu, hyX⟩)⟩
          dsimp only [Y, X] at hyY
          exact .inr (.inr (Finset.mem_singleton.mp (hY_eq ▸ hyY)))
    · rw [SimpleGraph.edge_adj] at he
      rcases he.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hv₁x₀
      · exact absurd (h1 ▸ hwY) hv₁_notY
  have hv₂_only : ∀ {y : A}, G'.Adj v₂ y.1 → y.1 = u ∨ y.1 = v₁ ∨ y.1 = w := fun {y} hy ↦ by
    have hv₂1 : v₂ ∈ partX1 G X := hX1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hv₂_notY : v₂ ∉ Y := fun h ↦
      (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (mem_partX1_iff.mp hv₂1).1)
    have hv₂x₀ : v₂ ≠ x₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_partX G X).1 (h ▸ (mem_partX0Star_iff.mp hx₀).1) hv₂1
    rcases hy with hG | he
    · by_cases hyu : y.1 = u
      · exact .inl hyu
      · by_cases hyX : y.1 ∈ X
        · obtain ⟨v', ⟨hv'X, hvv'⟩, huniq⟩ := existsUnique_adj_of_mem_partX1 hv₂1
          obtain ⟨hv'1, _, _⟩ := mem_partX1_of_mem_partX1_adj hv₂1 hv'X hvv'
          have hvy : y.1 = v' := huniq y.1 ⟨hyX, hG⟩
          have hv'mem : v' ∈ ({v₁, v₂} : Finset V) := hX1 ▸ hv'1
          rcases Finset.mem_insert.mp hv'mem with h1 | h2
          · exact .inr (.inl (hvy.trans h1))
          · exact absurd ((Finset.mem_singleton.mp h2) ▸ hvv') (G.loopless.irrefl v₂)
        · have hyY : y.1 ∈ Y := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ y.1, Finset.mem_insert.not.mpr (not_or.mpr ⟨hyu, hyX⟩)⟩
          dsimp only [Y, X] at hyY
          exact .inr (.inr (Finset.mem_singleton.mp (hY_eq ▸ hyY)))
    · rw [SimpleGraph.edge_adj] at he
      rcases he.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hv₂x₀
      · exact absurd (h1 ▸ hwY) hv₂_notY
  have hle_three : ∀ S' : Finset A, (∀ y ∈ S', y.1 = u ∨ y.1 = v₂ ∨ y.1 = w) → S'.card ≤ 3 :=
    fun S' hS' ↦ by
      have him : (S'.image Subtype.val).card ≤ ({u, v₂, w} : Finset V).card :=
        Finset.card_le_card fun z hz ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          rcases hS' y hy with h | h | h <;> simp [h]
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at him
      exact him.trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
  have hz₀_uw : z₀.1 = u ∨ z₀.1 = w := by
    have hG_adj : ∀ {a : A}, a ∈ s → G'.Adj z₀.1 a.1 := fun ha ↦ (hs _ ha).2
    rcases hmem_A z₀.1 z₀.2 with h | h | h | h | h | h
    · exact .inl h
    · exfalso
      have him : (s.image Subtype.val).card ≤ ({u, w} : Finset V).card :=
        Finset.card_le_card fun y hy ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          rcases hx₀_only (h ▸ hG_adj ha) with ha' | ha' <;> simp [ha']
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at him
      have := Finset.card_le_two (a := u) (b := w); omega
    · exfalso; have := hle_three s fun y hy ↦ hv₁_only (h ▸ hG_adj hy); omega
    · exfalso
      have him : (s.image Subtype.val).card ≤ ({u, v₁, w} : Finset V).card :=
        Finset.card_le_card fun y hy ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          rcases hv₂_only (h ▸ hG_adj ha) with ha' | ha' | ha' <;> simp [ha']
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at him
      have := (Finset.card_insert_le u {v₁, w}).trans (Nat.succ_le_succ Finset.card_le_two); omega
    · exact .inr h
    · exfalso
      have him : (s.image Subtype.val).card ≤ ({u, w} : Finset V).card :=
        Finset.card_le_card fun y hy ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
          rcases hX0p_only h (hG_adj ha) with ha' | ha' <;> simp [ha']
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at him
      have := Finset.card_le_two (a := u) (b := w); omega
  have avoid_five : ∀ T : Finset V, T.card ≤ 5 → u ∈ T → w ∈ T → ¬ (s.image Subtype.val ⊆ T) := by
    intro T hT5 huT hwT hsub
    have hz₀_not : z₀.1 ∉ s.image Subtype.val := fun hz ↦ by
      obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hz
      exact (G'.induce A).loopless.irrefl z₀ (Subtype.ext ha_eq ▸ (hs a ha).2)
    have hz₀T : z₀.1 ∈ T := hz₀_uw.elim (· ▸ huT) (· ▸ hwT)
    have him : s.image Subtype.val ⊆ T.erase z₀.1 := Finset.subset_erase.mpr ⟨hsub, hz₀_not⟩
    have h4 : 4 ≤ (s.image Subtype.val).card := by
      rwa [Finset.card_image_of_injective _ Subtype.val_injective]
    have he := Finset.card_erase_add_one hz₀T
    have heq_set : s.image Subtype.val = T.erase z₀.1 :=
      Finset.eq_of_subset_of_card_le him (by omega)
    have hwu : w ≠ u := fun h ↦
      (Finset.mem_sdiff.mp hwY).2 (Finset.mem_insert.mpr (.inl h))
    have hbad_uw : ¬ G'.Adj u w := by
      rintro (huw | he')
      · exact (Finset.mem_sdiff.mp hwY).2
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr huw))
      · rw [SimpleGraph.edge_adj] at he'
        rcases he'.1 with ⟨hux, _⟩ | ⟨huw, _⟩
        · have hx₀X := (mem_partX0_iff.mp (mem_partX0Star_iff.mp hx₀).1).1
          rw [← hux] at hx₀X
          exact G.notMem_neighborFinset_self u hx₀X
        · exact (Finset.mem_sdiff.mp hwY).2 (by subst huw; exact Finset.mem_insert_self u X)
    rcases hz₀_uw with hzu | hzw
    · have hw_in : w ∈ s.image Subtype.val := by
        rw [heq_set, Finset.mem_erase]; exact ⟨hzu ▸ hwu, hwT⟩
      obtain ⟨a, ha, haw⟩ := Finset.mem_image.mp hw_in
      exact hbad_uw (hzu ▸ haw ▸ (hs a ha).2)
    · have hu_in : u ∈ s.image Subtype.val := by
        rw [heq_set, Finset.mem_erase]; exact ⟨hzw ▸ hwu.symm, huT⟩
      obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp hu_in
      exact hbad_uw (hzw ▸ hau ▸ (hs a ha).2.symm)
  have hcard_five : ∀ a b c d e : V, ({a, b, c, d, e} : Finset V).card ≤ 5 := fun a b c d e ↦
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ Finset.card_le_two)))))
  have hX0p_ne : (partX0Prime G X Y).Nonempty := by
    by_contra! hX0p_e
    refine avoid_five {u, x₀, v₁, v₂, w} (hcard_five _ _ _ _ _) (by simp) (by simp) fun y hy ↦ ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    rcases hmem_A a.1 a.2 with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · exact absurd h (hX0p_e ▸ Finset.notMem_empty a.1)
  obtain ⟨x₀', hx₀'⟩ := hX0p_ne
  have hX0p_eq : partX0Prime G X Y = {x₀'} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hx₀') (by rw [Finset.card_singleton]; exact hX0p_le)).symm
  have hx₀'A : x₀' ∈ A := Finset.disjoint_left.mp (disjoint_partX G X).2.1
    (partX0Prime_subset_partX0 hx₀')
  have hx₀_ne_x₀' : x₀ ≠ x₀' := fun h ↦
    Finset.disjoint_left.mp (disjoint_partX0Star_partX0Prime G X Y) hx₀ (h ▸ hx₀')
  have hx₀'_ne_u : x₀' ≠ u :=
    ((G.mem_neighborFinset u x₀').mp (mem_partX0_iff.mp (partX0Prime_subset_partX0 hx₀')).1).ne.symm
  have hx₀'_ne_w : x₀' ≠ w := fun h ↦ (Finset.mem_sdiff.mp hwY).2
    (Finset.mem_insert_of_mem (h ▸ (mem_partX0_iff.mp (partX0Prime_subset_partX0 hx₀')).1))
  have hx₀_in_s : (⟨x₀, hx₀A⟩ : A) ∈ s := by
    by_contra hx₀_not
    refine avoid_five {u, v₁, v₂, w, x₀'} (hcard_five _ _ _ _ _) (by simp) (by simp) fun y hy ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    rcases hmem_A a.1 a.2 with h | h | h | h | h | h
    · simp [h]
    · have ha_eq : a = ⟨x₀, hx₀A⟩ := Subtype.ext h
      exact absurd (ha_eq ▸ ha) hx₀_not
    · simp [h]
    · simp [h]
    · simp [h]
    · rw [hX0p_eq, Finset.mem_singleton] at h; simp [h]
  have hx₀'_in_s : (⟨x₀', hx₀'A⟩ : A) ∈ s := by
    by_contra hx₀'_not
    refine avoid_five {u, x₀, v₁, v₂, w} (hcard_five _ _ _ _ _) (by simp) (by simp) fun y hy ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    rcases hmem_A a.1 a.2 with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · rw [hX0p_eq, Finset.mem_singleton] at h
      have ha_eq : a = ⟨x₀', hx₀'A⟩ := Subtype.ext h
      exact absurd (ha_eq ▸ ha) hx₀'_not
  -- Rotate `c` to start at `x₀`; `x₀` and `x₀'` share cycle neighbors `{u, w}`, forcing `len = 4`.
  have hx₀_sup : (⟨x₀, hx₀A⟩ : A) ∈ c.support := (hs _ hx₀_in_s).1
  have hx₀'_sup : (⟨x₀', hx₀'A⟩ : A) ∈ c.support := (hs _ hx₀'_in_s).1
  let c' := c.rotate ⟨x₀, hx₀A⟩ hx₀_sup
  have hc' : c'.IsCycle := hcyc.rotate hx₀_sup
  have hlen5 : 5 ≤ c'.length := by rw [c.length_rotate]; exact hz₀.five_le_length
  have h1_adj : (G'.induce A).Adj ⟨x₀, hx₀A⟩ (c'.getVert 1) := by
    simpa only [Walk.getVert_zero] using c'.adj_getVert_succ (i := 0) (by omega)
  have hL_adj : (G'.induce A).Adj ⟨x₀, hx₀A⟩ (c'.getVert (c'.length - 1)) := by
    have h := (c'.adj_getVert_succ (i := c'.length - 1) (by omega)).symm
    rw [show c'.length - 1 + 1 = c'.length by omega, Walk.getVert_length] at h
    exact h
  have h1_ne_L : c'.getVert 1 ≠ c'.getVert (c'.length - 1) := fun h ↦ by
    have hinj := hc'.getVert_injOn (x₁ := 1) (x₂ := c'.length - 1)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h
    omega
  have h1_uw := hx₀_only h1_adj
  have hL_uw := hx₀_only hL_adj
  have hx₀'_sup' : (⟨x₀', hx₀'A⟩ : A) ∈ c'.support :=
    (c.mem_support_rotate_iff ⟨x₀, hx₀A⟩ hx₀_sup).mpr hx₀'_sup
  obtain ⟨i, hi_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx₀'_sup'
  have hi_ne0 : i ≠ 0 := fun h0 ↦
    hx₀_ne_x₀' (congrArg Subtype.val ((Walk.getVert_zero c').symm.trans (h0 ▸ hi_eq)))
  have hi_neL : i ≠ c'.length := fun hL ↦
    hx₀_ne_x₀' (congrArg Subtype.val ((Walk.getVert_length c').symm.trans (hL ▸ hi_eq)))
  have hi_ne1 : i ≠ 1 := fun h1 ↦ by
    have hval := congrArg Subtype.val (h1 ▸ hi_eq)
    rcases h1_uw with hu1 | hw1
    · exact hx₀'_ne_u (hval.symm.trans hu1)
    · exact hx₀'_ne_w (hval.symm.trans hw1)
  have hi_neL1 : i ≠ c'.length - 1 := fun hL1 ↦ by
    have hval := congrArg Subtype.val (hL1 ▸ hi_eq)
    rcases hL_uw with huL | hwL
    · exact hx₀'_ne_u (hval.symm.trans huL)
    · exact hx₀'_ne_w (hval.symm.trans hwL)
  have hi2 : 2 ≤ i ∧ i + 2 ≤ c'.length := by omega
  have hi_prev : (G'.induce A).Adj ⟨x₀', hx₀'A⟩ (c'.getVert (i - 1)) := by
    have h := (c'.adj_getVert_succ (i := i - 1) (by omega)).symm
    rwa [show i - 1 + 1 = i by omega, hi_eq] at h
  have hi_next : (G'.induce A).Adj ⟨x₀', hx₀'A⟩ (c'.getVert (i + 1)) := by
    have h := c'.adj_getVert_succ (i := i) (by omega)
    rwa [hi_eq] at h
  have hp_uw := hX0p_only hx₀' hi_prev
  have hn_uw := hX0p_only hx₀' hi_next
  have hmatch : ∀ k : ℕ, 1 ≤ k → k < c'.length →
      ((c'.getVert k).1 = u ∨ (c'.getVert k).1 = w) → k = 1 ∨ k = c'.length - 1 := by
    intro k hk1 hk hkw
    rcases h1_uw with hu1 | hw1 <;> rcases hL_uw with huL | hwL
    · exact absurd (hu1.trans huL.symm) fun h ↦ h1_ne_L (Subtype.ext h)
    · rcases hkw with hu | hw
      · exact .inl (hc'.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (Subtype.ext (hu.trans hu1.symm)))
      · exact .inr (hc'.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (Subtype.ext (hw.trans hwL.symm)))
    · rcases hkw with hu | hw
      · exact .inr (hc'.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (Subtype.ext (hu.trans huL.symm)))
      · exact .inl (hc'.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (Subtype.ext (hw.trans hw1.symm)))
    · exact absurd (hw1.trans hwL.symm) fun h ↦ h1_ne_L (Subtype.ext h)
  have hm_prev := hmatch (i - 1) (by omega) (by omega) hp_uw
  have hm_next := hmatch (i + 1) (by omega) (by omega) hn_uw
  omega

end Papers.arxiv_2406_17820

end
