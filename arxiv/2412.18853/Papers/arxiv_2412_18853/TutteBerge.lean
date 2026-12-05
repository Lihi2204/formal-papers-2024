module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Mei Lu, "Generalized Tur\'an
   problems for a matching and long cycles", arXiv:2412.18853, https://arxiv.org/abs/2412.18853.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2412_18853.Defs
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tutte–Berge Characterization from the Gallai–Edmonds Structure Theorem

Derives the Tutte–Berge matching characterization (`tutte_berge_le_iff`, Lemma 2.4 of
`arXiv:2412.18853`) directly from `PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds` under
standard Lean axioms, along with the separator matching upper bound
`matchingNumber_le_card_add_sum_div_two`.
-/

public section

namespace Papers.arxiv_2412_18853

open SimpleGraph Finset

/-! ### Section 5: Tutte–Berge Characterization from Gallai–Edmonds -/

private lemma two_mul_ncard_edgeSet_eq_card_verts_of_isMatching {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.coe.edgeSet.ncard = Nat.card M.verts := by
  have hsupp : M.coe.support = Set.univ := by
    ext ⟨v, hv⟩; simp only [Set.mem_univ, iff_true, SimpleGraph.mem_support]
    obtain ⟨w, hvw, _⟩ := hM hv; exact ⟨⟨w, M.edge_vert hvw.symm⟩, hvw⟩
  have hdeg : ∀ v : M.verts, (M.coe.neighborSet v).ncard ≤ 1 := fun ⟨v, hv⟩ ↦ by
    obtain ⟨w, hvw, huniq⟩ := hM hv
    exact le_trans (Set.ncard_le_ncard
      (s := M.coe.neighborSet ⟨v, hv⟩) (t := {⟨w, M.edge_vert hvw.symm⟩})
      fun ⟨z, _⟩ hzv ↦ Subtype.ext (huniq z hzv)) (by simp)
  rw [SimpleGraph.ncard_edgeSet_eq_matchingNumber_of_forall_degree_le_one_of_support_univ
    hsupp hdeg,
    SimpleGraph.two_mul_matchingNumber_eq_card_of_forall_degree_le_one_of_support_univ
    hsupp hdeg]

/-- Twice the matching number equals `maxMatchedOn Finset.univ`. -/
theorem two_mul_matchingNumber_eq_maxMatchedOn {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * G.matchingNumber = G.maxMatchedOn Finset.univ := by
  classical
  apply le_antisymm
  · obtain ⟨M, hM, _, hcard⟩ := SimpleGraph.cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (SimpleGraph.cliqueUnion_two_isContained_matchingNumber G)
    let m : V → Option V := fun v ↦
      if hv : v ∈ M.verts then some (Classical.choose (hM hv)) else none
    have hm : G.IsMatchOn Finset.univ m := by
      rw [SimpleGraph.isMatchOn_def]; refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · simp only [m] at huv; split_ifs at huv with hu; injection huv with hv; subst hv
        exact ⟨Finset.mem_univ u, Finset.mem_univ _, M.adj_sub (Classical.choose_spec (hM hu)).1⟩
      · simp only [m] at huv ⊢; split_ifs at huv with hu; injection huv with hv; subst hv
        have hadj := (Classical.choose_spec (hM hu)).1
        have hvmem : Classical.choose (hM hu) ∈ M.verts := M.edge_vert hadj.symm
        simp only [hvmem, dite_true]
        exact congrArg some ((Classical.choose_spec (hM hvmem)).2 u hadj.symm).symm
    have hmatched : matchedOn Finset.univ m = Nat.card M.verts := by
      rw [SimpleGraph.matchedOn_def, show (Finset.univ.filter fun v ↦ (m v).isSome) =
        M.verts.toFinset by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_toFinset, m]; split_ifs with hv <;> simp [hv],
        Nat.card_eq_fintype_card, Set.toFinset_card]
    calc 2 * G.matchingNumber = 2 * M.coe.edgeSet.ncard := by rw [hcard]
      _ = Nat.card M.verts := two_mul_ncard_edgeSet_eq_card_verts_of_isMatching hM
      _ = matchedOn Finset.univ m := hmatched.symm
      _ ≤ G.maxMatchedOn Finset.univ := SimpleGraph.matchedOn_le_maxMatchedOn hm
  · obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    let M : G.Subgraph :=
      { verts := {v | (m v).isSome}, Adj := fun u v ↦ m u = some v
        adj_sub := fun h ↦ ((SimpleGraph.isMatchOn_def G Finset.univ m).mp hm).1 _ _ h |>.2.2
        edge_vert := fun h ↦ by simp [h]
        symm := ⟨fun u v h ↦ ((SimpleGraph.isMatchOn_def G Finset.univ m).mp hm).2 u v h⟩ }
    have hM : M.IsMatching := fun v hv ↦ by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
      exact ⟨w, hw, fun w' hw' ↦ (Option.some.inj (hw.symm.trans hw')).symm⟩
    have hmatched : matchedOn Finset.univ m = Nat.card M.verts := by
      rw [SimpleGraph.matchedOn_def, show (Finset.univ.filter fun v ↦ (m v).isSome) =
        M.verts.toFinset by ext v; simp [M], Nat.card_eq_fintype_card, Set.toFinset_card]
    calc G.maxMatchedOn Finset.univ = matchedOn Finset.univ m := hmax.symm
      _ = Nat.card M.verts := hmatched
      _ = 2 * M.coe.edgeSet.ncard := (two_mul_ncard_edgeSet_eq_card_verts_of_isMatching hM).symm
      _ ≤ 2 * G.matchingNumber := Nat.mul_le_mul_left 2 hM.ncard_coe_edgeSet_le_matchingNumber

/-- The Tutte–Berge upper-bound sum $|X| + \sum_C \lfloor |V(C)|/2 \rfloor$ over the connected
components `C` of `G - X`. -/
noncomputable def tutteBergeSum {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) : ℕ :=
  let _ : Fintype (G.induce (X : Set V)ᶜ).ConnectedComponent := Fintype.ofFinite _
  X.card + ∑ C : (G.induce (X : Set V)ᶜ).ConnectedComponent, Nat.card C.supp / 2

/-- Definitional expansion of `tutteBergeSum`. -/
theorem tutteBergeSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V)
    [Fintype (G.induce (X : Set V)ᶜ).ConnectedComponent] :
    tutteBergeSum G X =
      X.card + ∑ C : (G.induce (X : Set V)ᶜ).ConnectedComponent, Nat.card C.supp / 2 := by
  dsimp only [tutteBergeSum]; congr 1; exact Finset.sum_congr (by ext C; simp) fun _ _ ↦ rfl

/-- General separator upper bound on the matching number for any family `F` covering and closed
under edges of `G - X`. -/
theorem matchingNumber_le_card_add_sum_div_two {V ι : Type*} [Finite V] [Fintype ι]
    (G : SimpleGraph V) (X : Finset V) (F : ι → Finset V)
    (hcover : ∀ u w, u ∉ X → w ∉ X → G.Adj u w → ∃ i, u ∈ F i ∧ w ∈ F i)
    (hclosed : ∀ i u w, u ∉ X → w ∉ X → G.Adj u w → u ∈ F i → w ∈ F i) :
    G.matchingNumber ≤ X.card + ∑ i, (F i).card / 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h2 : G.maxMatchedOn Finset.univ ≤ 2 * (X.card + ∑ i, (F i).card / 2) by
    have := two_mul_matchingNumber_eq_maxMatchedOn G; omega
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
  rw [← hmax, SimpleGraph.matchedOn_def]
  have hm_def := (SimpleGraph.isMatchOn_def G Finset.univ m).mp hm
  let M := Finset.univ.filter fun v ↦ (m v).isSome
  let M1 := M.filter fun v ↦ v ∈ X
  let M2 := M.filter fun v ↦ v ∉ X ∧ ∃ w ∈ X, m v = some w
  let M3 := M.filter fun v ↦ v ∉ X ∧ ∃ w ∉ X, m v = some w
  have hMsub : M ⊆ M1 ∪ (M2 ∪ M3) := fun v hv ↦ by
    by_cases hvX : v ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hvX⟩)
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hv).2
      exact if hwX : w ∈ X then Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hv, hvX, w, hwX, hw⟩))
        else Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hv, hvX, w, hwX, hw⟩))
  have hM1 : M1.card ≤ X.card := Finset.card_le_card fun _ hv ↦ (Finset.mem_filter.mp hv).2
  have hM2 : M2.card ≤ X.card := Finset.card_le_card_of_injOn (fun v ↦ (m v).getD v)
    (fun _ hv ↦ by
      obtain ⟨_, _, _, huX, hu⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
      simpa [hu] using huX)
    (fun u hu v hv heq ↦ by
      obtain ⟨_, _, w1, _, hw1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      obtain ⟨_, _, w2, _, hw2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
      simp only [hw1, hw2, Option.getD_some] at heq; subst heq
      exact Option.some.inj ((hm_def.2 u w1 hw1).symm.trans (hm_def.2 v w1 hw2)))
  have hM3sub : M3 ⊆ Finset.univ.biUnion fun i ↦ M3 ∩ F i := fun u hu ↦ by
    obtain ⟨_, huX, w, hwX, hmw⟩ := Finset.mem_filter.mp hu
    obtain ⟨i, hui, _⟩ := hcover u w huX hwX (hm_def.1 u w hmw).2.2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hu, hui⟩⟩
  have hM3i : ∀ i, (M3 ∩ F i).card ≤ 2 * ((F i).card / 2) := fun i ↦ by
    let mi : V → Option V := fun v ↦ if v ∈ M3 ∩ F i then m v else none
    have hmi : G.IsMatchOn (F i) mi := by
      rw [SimpleGraph.isMatchOn_def]; refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · simp only [mi] at huv; split_ifs at huv with hu
        obtain ⟨huM3, huF⟩ := Finset.mem_inter.mp hu
        obtain ⟨_, huX, w, hwX, hmw⟩ := Finset.mem_filter.mp huM3
        rw [hmw] at huv; injection huv with hv; subst hv
        have hadj := (hm_def.1 u w hmw).2.2
        exact ⟨huF, hclosed i u w huX hwX hadj huF, hadj⟩
      · simp only [mi] at huv ⊢; split_ifs at huv with hu
        obtain ⟨huM3, huF⟩ := Finset.mem_inter.mp hu
        obtain ⟨_, huX, w, hwX, hmw⟩ := Finset.mem_filter.mp huM3
        rw [hmw] at huv; injection huv with hv; subst hv; have hmv := hm_def.2 u w hmw
        have hwM3 : w ∈ M3 := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, by simp [hmv]⟩, hwX, u, huX, hmv⟩
        simp only [Finset.mem_inter.mpr
          ⟨hwM3, hclosed i u w huX hwX (hm_def.1 u w hmw).2.2 huF⟩, ite_true, hmv]
    have hcard_eq : matchedOn (F i) mi = (M3 ∩ F i).card := by
      rw [SimpleGraph.matchedOn_def]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_inter, mi]
      refine ⟨fun ⟨_, hv⟩ ↦ if h : v ∈ M3 ∧ v ∈ F i then h else by simp [h] at hv,
        fun ⟨hvM, hvF⟩ ↦ ⟨hvF, by
          simp only [hvM, hvF, and_self, ite_true]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hvM).1).2⟩⟩
    have hle := SimpleGraph.matchedOn_le_card (F i) mi
    obtain ⟨t, ht⟩ := SimpleGraph.even_matchedOn hmi; rw [hcard_eq] at hle ht; omega
  have hM3 : M3.card ≤ ∑ i, 2 * ((F i).card / 2) :=
    le_trans (Finset.card_le_card hM3sub)
      (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ ↦ hM3i i))
  calc M.card ≤ (M1 ∪ (M2 ∪ M3)).card := Finset.card_le_card hMsub
    _ ≤ M1.card + (M2.card + M3.card) :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ X.card + (X.card + ∑ i, 2 * ((F i).card / 2)) := by omega
    _ = 2 * (X.card + ∑ i, (F i).card / 2) := by rw [mul_add, Finset.mul_sum]; ring

/-- Tutte–Berge upper bound: for every subset `X`, `G.matchingNumber ≤ tutteBergeSum G X`. -/
theorem matchingNumber_le_tutteBergeSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Finset V) : G.matchingNumber ≤ tutteBergeSum G X := by
  classical
  let H := G.induce (X : Set V)ᶜ; have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [tutteBergeSum_def]
  let compSet (C : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v ↦ ∃ hv : v ∈ (X : Set V)ᶜ, H.connectedComponentMk ⟨v, hv⟩ = C
  have hcomp_card : ∀ C : H.ConnectedComponent, (compSet C).card = Nat.card C.supp := fun C ↦ by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_bij
      (fun v hv ↦
        ⟨⟨v, (Finset.mem_filter.mp hv).2.choose⟩, (Finset.mem_filter.mp hv).2.choose_spec⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg (fun x : C.supp ↦ x.1.1) heq)
      (fun ⟨⟨v, hv⟩, hC⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hC⟩, rfl⟩)
  have hle := matchingNumber_le_card_add_sum_div_two G X compSet
    (fun u w hu hw hadj ↦ by
      have hu' : u ∈ (X : Set V)ᶜ := by simpa using hu
      have hw' : w ∈ (X : Set V)ᶜ := by simpa using hw
      have hr : H.Reachable ⟨u, hu'⟩ ⟨w, hw'⟩ := SimpleGraph.Adj.reachable hadj
      exact ⟨H.connectedComponentMk ⟨u, hu'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu', rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw',
          SimpleGraph.ConnectedComponent.eq.mpr hr.symm⟩⟩)
    (fun _ u w _ hw hadj huC ↦ by
      obtain ⟨hu', hCu⟩ := (Finset.mem_filter.mp huC).2
      have hw' : w ∈ (X : Set V)ᶜ := by simpa using hw
      have hr : H.Reachable ⟨u, hu'⟩ ⟨w, hw'⟩ := SimpleGraph.Adj.reachable hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw',
        hCu ▸ SimpleGraph.ConnectedComponent.eq.mpr hr.symm⟩)
  simpa [hcomp_card] using hle

/-- The Gallai–Edmonds separator `A(G, univ)` attains exact equality in the Tutte–Berge sum. -/
theorem tutteBergeSum_gallaiEdmondsA {V : Type*} [Fintype V] (G : SimpleGraph V) :
    tutteBergeSum G (G.gallaiEdmondsA Finset.univ) = G.matchingNumber := by
  classical
  let A := G.gallaiEdmondsA Finset.univ; let D := G.gallaiEdmondsD Finset.univ
  let comps := G.gallaiEdmondsComps Finset.univ; let complA : Set V := (A : Set V)ᶜ
  let H := G.induce complA; have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  apply le_antisymm _ (matchingNumber_le_tutteBergeSum G A)
  change tutteBergeSum G A ≤ G.matchingNumber; rw [tutteBergeSum_def]
  suffices h2 : 2 * (A.card + ∑ C : H.ConnectedComponent, Nat.card C.supp / 2) ≤
      G.maxMatchedOn Finset.univ by
    have hmul := two_mul_matchingNumber_eq_maxMatchedOn G
    change A.card + ∑ C : H.ConnectedComponent, Nat.card C.supp / 2 ≤ G.matchingNumber; omega
  obtain ⟨hodd, hge⟩ := G.gallai_edmonds_structure Finset.univ
  obtain ⟨hCbasic, hCclosed, _, _⟩ := G.gallaiEdmondsComps_props Finset.univ
  have hDA : Disjoint D A := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  let oddComps : Finset H.ConnectedComponent := Finset.univ.filter fun C ↦ Odd (Nat.card C.supp)
  have hsum_supp : ∑ C : H.ConnectedComponent, Nat.card C.supp = Fintype.card V - A.card := by
    have hcard_compl : (Finset.univ : Finset complA).card = Fintype.card V - A.card := by
      rw [Finset.card_univ, Fintype.card_subtype, ← Finset.card_compl A]
      congr 1; ext x; simp [complA]
    rw [← hcard_compl]
    have hbi : (Finset.univ : Finset complA) = Finset.univ.biUnion fun C : H.ConnectedComponent ↦
        Finset.univ.filter fun x : complA ↦ H.connectedComponentMk x = C := by ext x; simp
    symm; rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    · intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hsum_div : 2 * (∑ C : H.ConnectedComponent, Nat.card C.supp / 2) + oddComps.card =
      ∑ C : H.ConnectedComponent, Nat.card C.supp := by
    rw [Finset.mul_sum, show oddComps.card =
      ∑ C : H.ConnectedComponent, if Odd (Nat.card C.supp) then 1 else 0 by simp [oddComps],
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    split_ifs with ho
    · obtain ⟨k, hk⟩ := ho; omega
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho; omega
  have hcomps_le : comps.card ≤ oddComps.card := by
    have hex : ∀ K ∈ comps, ∃ C ∈ oddComps,
        ∀ v : V, v ∈ K ↔ ∃ hv : v ∈ complA, ⟨v, hv⟩ ∈ C.supp := fun K hK ↦ by
      obtain ⟨⟨u₀, hu₀K⟩, hKD, hKconn⟩ := hCbasic K hK
      have hu₀A : u₀ ∈ complA := by simpa [complA] using Finset.disjoint_left.mp hDA (hKD hu₀K)
      let C : H.ConnectedComponent := H.connectedComponentMk ⟨u₀, hu₀A⟩
      have hiff : ∀ v : V, v ∈ K ↔ ∃ hv : v ∈ complA, ⟨v, hv⟩ ∈ C.supp := fun v ↦ by
        constructor
        · intro hvK
          have hvA : v ∈ complA := by simpa [complA] using Finset.disjoint_left.mp hDA (hKD hvK)
          refine ⟨hvA, ?_⟩; rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          obtain ⟨p⟩ := hKconn ⟨u₀, hu₀K⟩ ⟨v, hvK⟩
          let fHom : G.induce (K : Set V) →g H :=
            { toFun := fun x ↦ ⟨x.1, by
                simpa [complA] using Finset.disjoint_left.mp hDA (hKD x.2)⟩
              map_rel' := fun h ↦ h }
          exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Reachable.symm ⟨p.map fHom⟩)
        · rintro ⟨hvA, hvC⟩
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvC
          obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.eq.mp hvC).symm
          suffices hwalk : ∀ {a b : complA} (q : H.Walk a b), a.1 ∈ K → b.1 ∈ K from hwalk p hu₀K
          intro a b q; induction q with
          | nil => exact id
          | @cons x y _ hxy _ ih =>
            intro hxK; apply ih
            have hyD : y.1 ∈ D := by
              by_contra hyD
              exact y.2 ((SimpleGraph.mem_gallaiEdmondsA).mpr
                ⟨Finset.mem_univ _, hyD, x.1, hKD hxK, hxy⟩)
            exact hCclosed K hK x.1 hxK y.1 hyD hxy
      have hcardC : Nat.card C.supp = K.card := by
        rw [Nat.card_eq_fintype_card]; symm
        exact Finset.card_bij
          (fun v hv ↦ ⟨⟨v, ((hiff v).mp hv).choose⟩, ((hiff v).mp hv).choose_spec⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ congrArg (fun x : C.supp ↦ x.1.1) heq)
          (fun ⟨⟨v, hv⟩, hmem⟩ _ ↦ ⟨v, (hiff v).mpr ⟨hv, hmem⟩, rfl⟩)
      exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hcardC ▸ hodd K hK⟩, hiff⟩
    choose f hfmem hfiff using hex
    by_cases hne : comps.Nonempty
    · obtain ⟨K₀, hK₀⟩ := hne
      refine Finset.card_le_card_of_injOn (fun K ↦ if hK : K ∈ comps then f K hK else f K₀ hK₀)
        (fun K hK ↦ by
          simp only [Finset.mem_coe] at hK ⊢; simp only [hK, dite_true]; exact hfmem K hK)
        (fun K₁ hK₁ K₂ hK₂ heq ↦ by
          simp only [Finset.mem_coe] at hK₁ hK₂; simp only [hK₁, hK₂, dite_true] at heq
          ext v; rw [hfiff K₁ hK₁ v, hfiff K₂ hK₂ v, heq])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; exact Nat.zero_le _
  have hA_le : A.card ≤ Fintype.card V := Finset.card_le_univ A
  have hge' : Fintype.card V + A.card = G.maxMatchedOn Finset.univ + comps.card := by
    simpa using hge
  omega

/-- **Tutte–Berge theorem**: `G.matchingNumber ≤ s` iff there exists a vertex subset `X` with
`tutteBergeSum G X ≤ s`. -/
theorem tutte_berge_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {s : ℕ} :
    G.matchingNumber ≤ s ↔ ∃ X : Finset V, tutteBergeSum G X ≤ s :=
  ⟨fun h ↦ ⟨G.gallaiEdmondsA Finset.univ, (tutteBergeSum_gallaiEdmondsA G).symm ▸ h⟩,
    fun ⟨X, hX⟩ ↦ le_trans (matchingNumber_le_tutteBergeSum G X) hX⟩

end Papers.arxiv_2412_18853

