module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Hamann, Karl Heuer, "An End Degree
   for Digraphs", arXiv:2412.01514, https://arxiv.org/abs/2412.01514, DOI:
   https://doi.org/10.1002/jgt.70084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Papers.arxiv_2412_01514.ExhaustingSequencesUpperStep

/-!
# Upper Bound Construction for Theorem `\label{thm:exhausting}`

Inductive separator assembly and construction of `exists_sep_and_exhausting_of_partition` for the
upper bound half of Theorem `\label{thm:exhausting}` (Section 5, lines 887–984) of Matthias
Hamann and Karl Heuer, *"An end degree for digraphs"* (`arXiv:2412.01514v2`).
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section ExhaustingUpper
variable {V : Type*}

private lemma exists_inductive_separators {D : Digraph V} {ω : D.End}
    {B' : Set D.End} (hωB' : ω ∈ B') {S : Set V} (hS : S.Finite)
    (hS_ends' : SeparatesEnds D ((strictlyDominatedRayEnds ω) \ B') B' S)
    (hS_dom' : SeparatesSetFromEnds D (dominatingVertices ω) B' S)
    {n : ℕ} (η : Fin n → D.End) (hη_inj : Function.Injective η)
    (hη_range : Set.range η = B')
    (hη_ord : ∀ i j : Fin n, η i ≤ η j → i ≤ j)
    (hη_pos : ∀ j : Fin n, 1 ≤ (η j).inDegree)
    (hη_lt_top : ∀ j : Fin n, (η j).inDegree < ⊤)
    (hη_not_sep : ∀ j : Fin n, ¬SeparatesEnds D {η j} {ω} S)
    (hη_lt : ∀ j : Fin n, j.1 < n - 1 → η j < ω)
    (R : ParamRay D) (hR : R.toSubgraph ∈ ω.rays)
    (r_init : Fin n → ParamRay D)
    (hr_init_mem : ∀ j : Fin n, (r_init j).toSubgraph ∈ (η j).rays)
    (hr_init_reach : ∀ (j : Fin n) (m K : ℕ),
      ∃ u ∈ (R.toSubgraph.rayTail (R K)).verts,
        TauCeti.ReachableAvoiding D.AdjHom S u (r_init j m)) :
    ∀ (m : ℕ) (hm : m ≤ n - 1),
      ∃ U_top : Fin m → Finset V,
        (∀ k : Fin m, ((U_top k).card : ℕ∞) = (η ⟨k.1, by have := k.2; omega⟩).inDegree) ∧
        (∀ k : Fin m, ∀ ℓ : Fin n, k.1 < ℓ.1 →
          SeparatesEnds D {η ⟨k.1, by have := k.2; omega⟩} {η ℓ}
            (S ∪ ⋃ (i : Fin m) (_ : i.1 ≤ k.1), (U_top i : Set V))) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | succ m ih =>
    intro hm_le
    obtain ⟨U_prev, hU_card, hU_sep⟩ := ih (by omega)
    let j : Fin n := ⟨m, by omega⟩
    let S_pref : Set V := S ∪ ⋃ k : Fin m, (U_prev k : Set V)
    have hS_pref_fin : S_pref.Finite :=
      hS.union (Set.finite_iUnion fun k ↦ (U_prev k).finite_toSet)
    have hSp_sep_ends : SeparatesEnds D (strictlyDominatedRayEnds (η j)) {η j} S_pref := by
      rintro _ hmem R' hR'
      rw [Set.mem_singleton_iff] at hmem; subst hmem
      let r' := (paramRayEquiv D).symm ⟨R', hR'.1⟩
      have hr'_eq : r'.toSubgraph = R' :=
        congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R', hR'.1⟩)
      have hjB' : η j ∈ B' := hη_range ▸ ⟨j, rfl⟩
      obtain ⟨xA, hxA, hxA_sep⟩ := hS_ends' (η j) hjB' R' hR'
      rcases (hr'_eq.symm ▸ hxA : xA ∈ r'.toSubgraph.verts) with ⟨mA, rfl⟩
      have hex_mk : ∀ k : Fin m, ∃ mk : ℕ,
          ∀ P ∈ (η ⟨k.1, by omega⟩).rays,
            (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R'.rayTail (r' mk)).verts) →
            (P.verts ∩ S_pref).Nonempty := fun k ↦ by
        obtain ⟨xk, hxk, hxk_sep⟩ := hU_sep k j (by dsimp [j]; omega) (η j) rfl R' hR'
        rcases (hr'_eq.symm ▸ hxk : xk ∈ r'.toSubgraph.verts) with ⟨mk, rfl⟩
        refine ⟨mk, fun P hP hst ↦ ?_⟩
        obtain ⟨v, hvP, hvU⟩ := hxk_sep _ rfl P hP hst
        refine ⟨v, hvP, ?_⟩
        rcases hvU with hvS | hvU'
        · exact Or.inl hvS
        · rcases Set.mem_iUnion.mp hvU' with ⟨i', hi'⟩
          rcases Set.mem_iUnion.mp hi' with ⟨_, hvUi⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨i', hvUi⟩)
      choose mk_of hmk_of using hex_mk
      let m_all : ℕ := max mA (Finset.univ.sup mk_of)
      refine ⟨r' m_all, hr'_eq ▸ ⟨m_all, rfl⟩, fun μ hμ P hP ⟨v₀, hv₀P, hv₀in, hv₀tail⟩ ↦ ?_⟩
      have hμ_ω : μ ∈ strictlyDominatedRayEnds ω :=
        ⟨lt_trans hμ.1 (hη_lt j (by dsimp [j]; omega)), hμ.2⟩
      by_cases hμB' : μ ∈ B'
      · rw [← hη_range] at hμB'; rcases hμB' with ⟨k, rfl⟩
        have hk_lt : k.1 < m := by
          have hle : k ≤ j := hη_ord k j (le_of_lt hμ.1)
          have hne : k ≠ j := fun h ↦ ne_of_lt hμ.1 (congrArg η h)
          have hlt : k.1 < j.1 := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
          exact hlt
        let k' : Fin m := ⟨k.1, hk_lt⟩
        have hv₀_k : v₀ ∈ (R'.rayTail (r' (mk_of k'))).verts := by
          rw [← hr'_eq] at hv₀tail ⊢
          exact paramRay_rayTail_mono_idx r'
            (le_trans (Finset.le_sup (Finset.mem_univ k')) (le_max_right _ _)) hv₀tail
        exact hmk_of k' P hP ⟨v₀, hv₀P, hv₀in, hv₀_k⟩
      · have hv₀_A : v₀ ∈ (R'.rayTail (r' mA)).verts := by
          rw [← hr'_eq] at hv₀tail ⊢
          exact paramRay_rayTail_mono_idx r' (le_max_left _ _) hv₀tail
        obtain ⟨v, hvP, hvS⟩ := hxA_sep μ ⟨hμ_ω, hμB'⟩ P hP ⟨v₀, hv₀P, hv₀in, hv₀_A⟩
        exact ⟨v, hvP, Or.inl hvS⟩
    have hSp_sep_dom : SeparatesSetFromEnds D (dominatingVertices (η j)) {η j} S_pref :=
      separatesSetFromEnds_mono_sep
        (fun _ hv ↦ mem_dominatingVertices_of_le_of_not_separatesEnds
          (le_of_lt (hη_lt j (by dsimp [j]; omega))) (hη_not_sep j) hv)
        (Set.singleton_subset_iff.mpr (hη_range ▸ ⟨j, rfl⟩))
        Set.subset_union_left hS_dom'
    obtain ⟨U_j, d_j, r_j, t_j, hd_eq, hr_j_mem, hr_j_disj, _, ht_j_mono, hU_j_coe,
      hU_j_card, hU_j_hit, hU_j_step⟩ :=
      lem_weakExh_with_rays (hη_pos j) (hη_lt_top j) hS_pref_fin hSp_sep_ends hSp_sep_dom
    have hd_pos : 1 ≤ d_j := by
      have h1 := hη_pos j; rw [hd_eq] at h1; exact Nat.cast_le.mp h1
    obtain ⟨i_star, hi_star⟩ := exists_separator_step_of_weakExh hωB' hS hS_ends' hS_dom'
      η hη_inj hη_range hη_ord hη_lt R hR r_init hr_init_mem hr_init_reach (by omega)
      U_prev hU_sep hd_eq hd_pos r_j hr_j_mem hr_j_disj t_j ht_j_mono hU_j_coe hU_j_hit hU_j_step
    let U_next : Fin (m + 1) → Finset V := Fin.snoc U_prev (U_j i_star)
    refine ⟨U_next, fun k ↦ ?_, fun k ℓ hkℓ ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · simp only [U_next, Fin.snoc_last]; exact hU_j_card i_star
      · simp only [U_next, Fin.snoc_castSucc]; exact hU_card k'
    · refine Fin.lastCases (fun hkℓ ↦ ?_) (fun k' hkℓ ↦ ?_) k hkℓ
      · refine separatesEnds_mono_sep (S₁ := S_pref ∪ (U_j i_star : Set V)) ?_
          (hi_star ℓ (by simpa using hkℓ))
        rintro v (hvS | hvU)
        · rcases hvS with hvS0 | hvPrev
          · exact Or.inl hvS0
          · rcases Set.mem_iUnion.mp hvPrev with ⟨i', hvUi⟩
            refine Or.inr (Set.mem_iUnion.mpr ⟨i'.castSucc, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩)
            · exact Nat.le_of_lt i'.2
            · simpa [U_next] using hvUi
        · refine Or.inr (Set.mem_iUnion.mpr ⟨Fin.last m, Set.mem_iUnion.mpr ⟨le_rfl, ?_⟩⟩)
          simpa [U_next] using hvU
      · refine separatesEnds_mono_sep ?_ (hU_sep k' ℓ (by simpa using hkℓ))
        rintro v (hvS | hvU)
        · exact Or.inl hvS
        · rcases Set.mem_iUnion.mp hvU with ⟨i', hi'⟩
          rcases Set.mem_iUnion.mp hi' with ⟨hle, hvUi⟩
          refine Or.inr (Set.mem_iUnion.mpr ⟨i'.castSucc, Set.mem_iUnion.mpr ⟨hle, ?_⟩⟩)
          simpa [U_next] using hvUi

private lemma exhausting_of_sep_and_weakExh [DecidableEq V] {D : Digraph V} {ω : D.End}
    {S_new : Finset V} {W : ℕ → Finset V}
    (hW_hit : ∀ Q ∈ ω.rays, ∃ i : ℕ, (Q.verts ∩ (W i : Set V)).Nonempty)
    (hW_step : ∀ Q ∈ ω.rays, ∀ i : ℕ,
      (Q.verts ∩ (W i : Set V)).Nonempty → Disjoint Q.verts (S_new : Set V) →
      (Q.verts ∩ (W (i + 1) : Set V)).Nonempty) :
    IsExhaustingSequence ω (fun i ↦ S_new ∪ W i) := by
  rw [isExhaustingSequence_def]
  refine ⟨fun Q hQ ↦ ?_, fun Q hQ i hi ↦ ?_⟩
  · obtain ⟨i, v, hvQ, hvW⟩ := hW_hit Q hQ
    exact ⟨i, v, hvQ, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hvW))⟩
  · by_cases hhitS : (Q.verts ∩ (S_new : Set V)).Nonempty
    · obtain ⟨v, hvQ, hvS⟩ := hhitS
      exact ⟨v, hvQ, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hvS))⟩
    · have hdisjS : Disjoint Q.verts (S_new : Set V) :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hhitS)
      obtain ⟨v, hvQ, hvU⟩ := hi
      have hvW : v ∈ (W i : Set V) := by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hvU) with hvS | hvW
        · exact (Set.disjoint_left.mp hdisjS hvQ (Finset.mem_coe.mpr hvS)).elim
        · exact Finset.mem_coe.mpr hvW
      obtain ⟨w, hwQ, hwW⟩ := hW_step Q hQ i ⟨v, hvQ, hvW⟩ hdisjS
      exact ⟨w, hwQ, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hwW))⟩

/-- Core upper-bound construction for Theorem `\label{thm:exhausting}` (`arXiv:2412.01514v2`,
lines 887–984): from any partition `(A, B)` of `ω⁻ ∪ {ω}` with `ω ∈ B` and finite-cost separator
`S` of `A ∪ dom(ω)` from `B`, constructs a finite separator `S_new` of `ω⁻ ∪ dom(ω)` from `{ω}`
and an `ω`-exhausting sequence `U_exh` whose sizes are bounded by
`S.encard + ∑' η : B, η.1.inDegree`. -/
lemma exists_sep_and_exhausting_of_partition {D : Digraph V} {ω : D.End}
    (hω_pos : 1 ≤ ω.inDegree)
    {B : Set D.End} (hωB : ω ∈ B) (hB_sub : B ⊆ strictlyDominatedRayEnds ω ∪ {ω})
    {S : Set V}
    (hS_ends : SeparatesEnds D ((strictlyDominatedRayEnds ω) \ B) B S)
    (hS_dom : SeparatesSetFromEnds D (dominatingVertices ω) B S)
    (hfin : S.encard + ∑' η : B, η.1.inDegree < ⊤) :
    ∃ (S_new : Finset V) (U_exh : ℕ → Finset V),
      SeparatesEnds D (strictlyDominatedRayEnds ω) {ω} (S_new : Set V) ∧
      SeparatesSetFromEnds D (dominatingVertices ω) {ω} (S_new : Set V) ∧
      IsExhaustingSequence ω U_exh ∧
      ((S_new.card : ℕ∞) + ω.inDegree ≤ S.encard + ∑' η : B, η.1.inDegree) ∧
      (∀ i : ℕ, ((U_exh i).card : ℕ∞) ≤ S.encard + ∑' η : B, η.1.inDegree) := by
  classical
  have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (lt_of_le_of_lt le_self_add hfin)
  have hsum_lt_top : (∑' η : B, η.1.inDegree) < ⊤ := lt_of_le_of_lt le_add_self hfin
  have hB_pos : ∀ η ∈ B, 1 ≤ η.inDegree := fun η hη ↦ by
    rcases hB_sub hη with hlt | rfl
    · exact hlt.2
    · exact hω_pos
  have hB_lt_top : ∀ η ∈ B, η.inDegree < ⊤ := fun η hη ↦
    lt_of_le_of_lt (le_tsum (f := fun x : B ↦ x.1.inDegree) ⟨η, hη⟩) hsum_lt_top
  have hB_fin : B.Finite := by
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hsum_lt_top)
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    let F_sub : Finset B := F.attach.map
      ⟨fun x ↦ ⟨x.1, hF_sub (Finset.mem_coe.mpr x.2)⟩,
        fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hle1 : ((N + 1 : ℕ) : ℕ∞) ≤ ∑ x ∈ F_sub, x.1.inDegree := by
      calc ((N + 1 : ℕ) : ℕ∞) = (F_sub.card : ℕ∞) := by simp [F_sub, hF_card]
        _ = ∑ _x ∈ F_sub, (1 : ℕ∞) := by simp
        _ ≤ ∑ x ∈ F_sub, x.1.inDegree := Finset.sum_le_sum fun x _ ↦ hB_pos x.1 x.2
    have hle2 : ∑ x ∈ F_sub, x.1.inDegree ≤ ∑' x : B, x.1.inDegree :=
      sum_le_tsum F_sub
    have hle3 := le_trans hle1 hle2
    rw [← hN] at hle3
    exact Nat.not_succ_le_self N (Nat.cast_le.mp hle3)
  have hω_ne : ω.rays.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : ω.inDegree = 0 := by rw [end_inDegree_eq]; simp [hemp]
    rw [h0] at hω_pos; exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) hω_pos
  let B' : Set D.End := {η ∈ B | ¬SeparatesEnds D {η} {ω} S}
  have hωB' : ω ∈ B' := ⟨hωB, not_separatesEnds_self_of_finite hω_ne hS_fin⟩
  have hB'_sub : B' ⊆ B := fun _ h ↦ h.1
  have hB'_fin : B'.Finite := hB_fin.subset hB'_sub
  have htsum_B'_le : (∑' η : B', η.1.inDegree) ≤ ∑' η : B, η.1.inDegree :=
    tsum_mono_subtype (fun η : D.End ↦ η.inDegree) hB'_sub
  have hS_dom' : SeparatesSetFromEnds D (dominatingVertices ω) B' S :=
    separatesSetFromEnds_mono_sep le_rfl hB'_sub le_rfl hS_dom
  have hS_ends' : SeparatesEnds D ((strictlyDominatedRayEnds ω) \ B') B' S := by
    intro η hη R hR
    let r := (paramRayEquiv D).symm ⟨R, hR.1⟩
    have hr_eq : r.toSubgraph = R :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
    obtain ⟨xA, hxA, hxA_sep⟩ := hS_ends η hη.1 R hR
    rcases (hr_eq.symm ▸ hxA : xA ∈ r.toSubgraph.verts) with ⟨mA, rfl⟩
    let D_diff : Set D.End := B \ B'
    have hD_fin : D_diff.Finite := hB_fin.sdiff
    let _ : Fintype D_diff := hD_fin.fintype
    have hex_mμ : ∀ μ : D_diff, ∃ mμ : ℕ,
        ∀ P ∈ μ.1.rays,
          (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.rayTail (r mμ)).verts) →
          (P.verts ∩ S).Nonempty := fun μ ↦ by
      have hsep_μω : SeparatesEnds D {μ.1} {ω} S := by
        by_contra hnot; exact μ.2.2 ⟨μ.2.1, hnot⟩
      have hsep_μη : SeparatesEnds D {μ.1} {η} S :=
        separatesEnds_trans_of_not_separatesEnds hS_fin hsep_μω hη.2
      obtain ⟨xμ, hxμ, hxμ_sep⟩ := hsep_μη η rfl R hR
      rcases (hr_eq.symm ▸ hxμ : xμ ∈ r.toSubgraph.verts) with ⟨mμ, rfl⟩
      exact ⟨mμ, fun P hP hst ↦ hxμ_sep μ.1 rfl P hP hst⟩
    choose mμ_of hmμ_of using hex_mμ
    let m_all : ℕ := max mA (Finset.univ.sup mμ_of)
    refine ⟨r m_all, hr_eq ▸ ⟨m_all, rfl⟩, fun μ hμ P hP ⟨v₀, hv₀P, hv₀in, hv₀tail⟩ ↦ ?_⟩
    by_cases hμB : μ ∈ B
    · let μ' : D_diff := ⟨μ, hμB, hμ.2⟩
      have hv₀_μ : v₀ ∈ (R.rayTail (r (mμ_of μ'))).verts := by
        rw [← hr_eq] at hv₀tail ⊢
        exact paramRay_rayTail_mono_idx r
          (le_trans (Finset.le_sup (Finset.mem_univ μ')) (le_max_right _ _)) hv₀tail
      exact hmμ_of μ' P hP ⟨v₀, hv₀P, hv₀in, hv₀_μ⟩
    · have hv₀_A : v₀ ∈ (R.rayTail (r mA)).verts := by
        rw [← hr_eq] at hv₀tail ⊢
        exact paramRay_rayTail_mono_idx r (le_max_left _ _) hv₀tail
      exact hxA_sep μ ⟨hμ.1, hμB⟩ P hP ⟨v₀, hv₀P, hv₀in, hv₀_A⟩
  let S_fin : Finset V := hS_fin.toFinset
  have hS_fin_coe : (S_fin : Set V) = S := hS_fin.coe_toFinset
  let B'_fin : Finset D.End := hB'_fin.toFinset
  have hB'_fin_coe : (B'_fin : Set D.End) = B' := hB'_fin.coe_toFinset
  let n : ℕ := B'_fin.card
  have hn_pos : 1 ≤ n :=
    Finset.card_pos.mpr ⟨ω, hB'_fin.mem_toFinset.mpr hωB'⟩
  by_cases hn1 : n = 1
  · have hB'_eq : B' = {ω} := by
      have hcard : B'_fin.card = 1 := hn1
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have hω_in : ω ∈ B'_fin := hB'_fin.mem_toFinset.mpr hωB'
      rw [hx, Finset.mem_singleton] at hω_in
      rw [← hB'_fin_coe, hx, hω_in, Finset.coe_singleton]
    have hω_not_lt : ω ∉ strictlyDominatedRayEnds ω := fun h ↦ lt_irrefl ω h.1
    have hdiff_eq : (strictlyDominatedRayEnds ω) \ B' = strictlyDominatedRayEnds ω := by
      rw [hB'_eq]; exact Set.sdiff_singleton_eq_self hω_not_lt
    have hS_sep_ends : SeparatesEnds D (strictlyDominatedRayEnds ω) {ω} (S_fin : Set V) := by
      rw [hS_fin_coe, ← hdiff_eq, ← hB'_eq]; exact hS_ends'
    have hS_sep_dom : SeparatesSetFromEnds D (dominatingVertices ω) {ω} (S_fin : Set V) := by
      rw [hS_fin_coe, ← hB'_eq]; exact hS_dom'
    obtain ⟨W, hW_card, hW_hit, hW_step⟩ := lem_weakExh hω_pos (hB_lt_top ω hωB)
      S_fin.finite_toSet hS_sep_ends hS_sep_dom
    have hcard_bound : (S_fin.card : ℕ∞) + ω.inDegree ≤ S.encard + ∑' η : B, η.1.inDegree := by
      have hS_card : (S_fin.card : ℕ∞) = S.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hS_fin_coe]
      have hω_le : ω.inDegree ≤ ∑' η : B, η.1.inDegree :=
        le_tsum (f := fun x : B ↦ x.1.inDegree) ⟨ω, hωB⟩
      rw [hS_card]; exact add_le_add le_rfl hω_le
    refine ⟨S_fin, fun i ↦ S_fin ∪ W i, hS_sep_ends, hS_sep_dom,
      exhausting_of_sep_and_weakExh hW_hit hW_step, hcard_bound, fun i ↦ ?_⟩
    calc (((S_fin ∪ W i).card : ℕ∞)) ≤ ((S_fin.card + (W i).card : ℕ) : ℕ∞) :=
          Nat.cast_le.mpr (Finset.card_union_le S_fin (W i))
      _ = (S_fin.card : ℕ∞) + ((W i).card : ℕ∞) := Nat.cast_add _ _
      _ = (S_fin.card : ℕ∞) + ω.inDegree := by rw [hW_card i]
      _ ≤ S.encard + ∑' η : B, η.1.inDegree := hcard_bound
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨η, hη_inj, hη_range_fin, hη_ord⟩ := exists_topological_enum n B'_fin rfl
    have hη_range : Set.range η = B' := by rw [hη_range_fin, hB'_fin_coe]
    have hη_mem_B' : ∀ j : Fin n, η j ∈ B' := fun j ↦ hη_range ▸ ⟨j, rfl⟩
    have hη_le_ω : ∀ j : Fin n, η j ≤ ω := fun j ↦ by
      rcases hB_sub (hη_mem_B' j).1 with hlt | heq
      · exact le_of_lt hlt.1
      · exact le_of_eq heq
    have hη_last : η ⟨n - 1, by omega⟩ = ω := by
      have hω_r : ω ∈ Set.range η := hη_range.symm ▸ hωB'
      rcases hω_r with ⟨i_ω, hi_ω⟩
      have hle : (⟨n - 1, by omega⟩ : Fin n) ≤ i_ω :=
        hη_ord _ i_ω (hi_ω.symm ▸ hη_le_ω _)
      have heq : (⟨n - 1, by omega⟩ : Fin n) = i_ω := Fin.ext (by
        have h1 : (⟨n - 1, by omega⟩ : Fin n).1 ≤ i_ω.1 := hle
        dsimp only at h1 ⊢; have h2 := i_ω.2; omega)
      rw [heq, hi_ω]
    have hη_lt : ∀ j : Fin n, j.1 < n - 1 → η j < ω := fun j hj ↦
      lt_of_le_of_ne (hη_le_ω j) fun heq ↦ by
        have h1 := congrArg Fin.val (hη_inj (heq.trans hη_last.symm))
        dsimp only at h1; omega
    obtain ⟨R₀, hR₀⟩ := hω_ne
    let R : ParamRay D := (paramRayEquiv D).symm ⟨R₀, hR₀.1⟩
    have hR_eq : R.toSubgraph = R₀ :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R₀, hR₀.1⟩)
    have hR : R.toSubgraph ∈ ω.rays := hR_eq.symm ▸ hR₀
    obtain ⟨r_init, hr_init_mem, _, hr_init_reach⟩ := exists_tail_reachable_rays hS_fin hn2 η
      (fun j ↦ hB_pos _ (hη_mem_B' j).1) (fun j ↦ (hη_mem_B' j).2) hη_lt hη_last R hR
    obtain ⟨U_top, hU_card, hU_sep⟩ := exists_inductive_separators hωB' hS_fin hS_ends' hS_dom'
      η hη_inj hη_range hη_ord (fun j ↦ hB_pos _ (hη_mem_B' j).1)
      (fun j ↦ hB_lt_top _ (hη_mem_B' j).1) (fun j ↦ (hη_mem_B' j).2) hη_lt
      R hR r_init hr_init_mem hr_init_reach (n - 1) le_rfl
    let S_new : Finset V := S_fin ∪ Finset.univ.biUnion U_top
    have hS_sub_new : S ⊆ (S_new : Set V) := by
      rw [← hS_fin_coe]; exact Finset.coe_subset.mpr Finset.subset_union_left
    have hS_new_ends : SeparatesEnds D (strictlyDominatedRayEnds ω) {ω} (S_new : Set V) := by
      rintro ω' hmem R' hR'
      rw [Set.mem_singleton_iff] at hmem; subst ω'
      let r' := (paramRayEquiv D).symm ⟨R', hR'.1⟩
      have hr'_eq : r'.toSubgraph = R' :=
        congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R', hR'.1⟩)
      obtain ⟨xA, hxA, hxA_sep⟩ := hS_ends' ω hωB' R' hR'
      rcases (hr'_eq.symm ▸ hxA : xA ∈ r'.toSubgraph.verts) with ⟨mA, rfl⟩
      have hex_mk : ∀ k : Fin (n - 1), ∃ mk : ℕ,
          ∀ P ∈ (η ⟨k.1, by omega⟩).rays,
            (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R'.rayTail (r' mk)).verts) →
            (P.verts ∩ (S_new : Set V)).Nonempty := fun k ↦ by
        obtain ⟨xk, hxk, hxk_sep⟩ := hU_sep k ⟨n - 1, by omega⟩ k.2 ω hη_last.symm R' hR'
        rcases (hr'_eq.symm ▸ hxk : xk ∈ r'.toSubgraph.verts) with ⟨mk, rfl⟩
        refine ⟨mk, fun P hP hst ↦ ?_⟩
        obtain ⟨v, hvP, hvU⟩ := hxk_sep _ rfl P hP hst
        refine ⟨v, hvP, ?_⟩
        rcases hvU with hvS | hvU'
        · exact hS_sub_new hvS
        · rcases Set.mem_iUnion.mp hvU' with ⟨i', hi'⟩
          rcases Set.mem_iUnion.mp hi' with ⟨_, hvUi⟩
          exact Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, Finset.mem_coe.mp hvUi⟩))
      choose mk_of hmk_of using hex_mk
      let m_all : ℕ := max mA (Finset.univ.sup mk_of)
      refine ⟨r' m_all, hr'_eq ▸ ⟨m_all, rfl⟩, fun μ hμ P hP ⟨v₀, hv₀P, hv₀in, hv₀tail⟩ ↦ ?_⟩
      by_cases hμB' : μ ∈ B'
      · rw [← hη_range] at hμB'; rcases hμB' with ⟨k, rfl⟩
        have hk_lt : k.1 < n - 1 := by
          have hne : η k ≠ ω := ne_of_lt hμ.1
          have hne' : k ≠ ⟨n - 1, by omega⟩ := fun h ↦ hne (h ▸ hη_last)
          have := k.2
          have : k.1 ≠ n - 1 := fun h ↦ hne' (Fin.ext h)
          omega
        let k' : Fin (n - 1) := ⟨k.1, hk_lt⟩
        have hv₀_k : v₀ ∈ (R'.rayTail (r' (mk_of k'))).verts := by
          rw [← hr'_eq] at hv₀tail ⊢
          exact paramRay_rayTail_mono_idx r'
            (le_trans (Finset.le_sup (Finset.mem_univ k')) (le_max_right _ _)) hv₀tail
        exact hmk_of k' P hP ⟨v₀, hv₀P, hv₀in, hv₀_k⟩
      · have hv₀_A : v₀ ∈ (R'.rayTail (r' mA)).verts := by
          rw [← hr'_eq] at hv₀tail ⊢
          exact paramRay_rayTail_mono_idx r' (le_max_left _ _) hv₀tail
        obtain ⟨v, hvP, hvS⟩ := hxA_sep μ ⟨hμ, hμB'⟩ P hP ⟨v₀, hv₀P, hv₀in, hv₀_A⟩
        exact ⟨v, hvP, hS_sub_new hvS⟩
    have hS_new_dom : SeparatesSetFromEnds D (dominatingVertices ω) {ω} (S_new : Set V) :=
      separatesSetFromEnds_mono_sep le_rfl (Set.singleton_subset_iff.mpr hωB') hS_sub_new hS_dom'
    obtain ⟨W, hW_card, hW_hit, hW_step⟩ := lem_weakExh hω_pos (hB_lt_top ω hωB)
      S_new.finite_toSet hS_new_ends hS_new_dom
    have hcard_bound : (S_new.card : ℕ∞) + ω.inDegree ≤ S.encard + ∑' μ : B, μ.1.inDegree := by
      have hSn_le : S_new.card ≤ S_fin.card + ∑ k : Fin (n - 1), (U_top k).card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _)
      have hSn_cast : (S_new.card : ℕ∞) ≤
        S.encard + ∑ k : Fin (n - 1), (η ⟨k.1, by omega⟩).inDegree := by
        calc (S_new.card : ℕ∞)
            ≤ ((S_fin.card + ∑ k : Fin (n - 1), (U_top k).card : ℕ) : ℕ∞) := Nat.cast_le.mpr hSn_le
          _ = (S_fin.card : ℕ∞) + ∑ k : Fin (n - 1), ((U_top k).card : ℕ∞) := by
              rw [Nat.cast_add, Nat.cast_sum]
          _ = S.encard + ∑ k : Fin (n - 1), (η ⟨k.1, by omega⟩).inDegree := by
              rw [← Set.encard_coe_eq_coe_finsetCard, hS_fin_coe]
              exact congrArg (S.encard + ·) (Finset.sum_congr rfl fun k _ ↦ hU_card k)
      have hsum_all : (∑ k : Fin (n - 1), (η ⟨k.1, by omega⟩).inDegree) + ω.inDegree =
          ∑ k : Fin n, (η k).inDegree := by
        have hn_eq : n - 1 + 1 = n := by omega
        let e : Fin (n - 1 + 1) ≃ Fin n := finCongr hn_eq
        rw [← Equiv.sum_comp e (fun k : Fin n ↦ (η k).inDegree), Fin.sum_univ_castSucc]
        congr 1
        exact congrArg Digraph.End.inDegree hη_last.symm
      have hsum_tsum : (∑ k : Fin n, (η k).inDegree) = ∑' μ : B', μ.1.inDegree := by
        let _ : Fintype B' := hB'_fin.fintype
        rw [tsum_fintype]
        let e : Fin n ≃ B' := Equiv.ofBijective (fun k ↦ ⟨η k, hη_mem_B' k⟩)
          ⟨fun _ _ h ↦ hη_inj (congrArg Subtype.val h),
            fun ⟨y, hy⟩ ↦ by
              rw [← hη_range] at hy; rcases hy with ⟨k, rfl⟩; exact ⟨k, rfl⟩⟩
        exact (Equiv.sum_comp e (fun μ : B' ↦ μ.1.inDegree))
      calc (S_new.card : ℕ∞) + ω.inDegree
          ≤ (S.encard + ∑ k : Fin (n - 1), (η ⟨k.1, by omega⟩).inDegree) + ω.inDegree :=
            add_le_add hSn_cast le_rfl
        _ = S.encard + ((∑ k : Fin (n - 1), (η ⟨k.1, by omega⟩).inDegree) + ω.inDegree) :=
            add_assoc _ _ _
        _ = S.encard + ∑' μ : B', μ.1.inDegree := by rw [hsum_all, hsum_tsum]
        _ ≤ S.encard + ∑' μ : B, μ.1.inDegree := add_le_add le_rfl htsum_B'_le
    refine ⟨S_new, fun i ↦ S_new ∪ W i, hS_new_ends, hS_new_dom,
      exhausting_of_sep_and_weakExh hW_hit hW_step, hcard_bound, fun i ↦ ?_⟩
    calc (((S_new ∪ W i).card : ℕ∞)) ≤ ((S_new.card + (W i).card : ℕ) : ℕ∞) :=
          Nat.cast_le.mpr (Finset.card_union_le S_new (W i))
      _ = (S_new.card : ℕ∞) + ((W i).card : ℕ∞) := Nat.cast_add _ _
      _ = (S_new.card : ℕ∞) + ω.inDegree := by rw [hW_card i]
      _ ≤ S.encard + ∑' μ : B, μ.1.inDegree := hcard_bound

end ExhaustingUpper

end Papers.arxiv_2412_01514
