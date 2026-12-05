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


public import Papers.arxiv_2412_01514.ExhaustingSequencesUpperHelpers

/-!
# Star-Comb Separation Step for Theorem `\label{thm:exhausting}`

Proof of Claim 1 (`exists_separator_step_of_weakExh`) in the upper bound of Theorem
`\label{thm:exhausting}` (Section 5, lines 887–984) of Matthias Hamann and Karl Heuer,
*"An end degree for digraphs"* (`arXiv:2412.01514v2`): some member of the weakly exhausting
sequence for `η j` separates `η j` from every strictly later end `η ℓ` in the topological order.
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section ExhaustingUpperStep
variable {V : Type*}

/-- Claim 1 in Theorem `\label{thm:exhausting}`: given a weakly exhausting sequence `(U_j i)`
along maximal disjoint rays `r_j` for `η m`, some index `i_star` separates `{η m}` from every
later end `{η ℓ}` (`m < ℓ`) over `S_pref ∪ U_j i_star`. -/
lemma exists_separator_step_of_weakExh {D : Digraph V} {ω : D.End}
    {B' : Set D.End} (hωB' : ω ∈ B') {S : Set V} (hS : S.Finite)
    (hS_ends' : SeparatesEnds D ((strictlyDominatedRayEnds ω) \ B') B' S)
    (hS_dom' : SeparatesSetFromEnds D (dominatingVertices ω) B' S)
    {n : ℕ} (η : Fin n → D.End) (hη_inj : Function.Injective η)
    (hη_range : Set.range η = B')
    (hη_ord : ∀ i j : Fin n, η i ≤ η j → i ≤ j)
    (hη_lt : ∀ j : Fin n, j.1 < n - 1 → η j < ω)
    (R : ParamRay D) (hR : R.toSubgraph ∈ ω.rays)
    (r_init : Fin n → ParamRay D)
    (hr_init_mem : ∀ j : Fin n, (r_init j).toSubgraph ∈ (η j).rays)
    (hr_init_reach : ∀ (j : Fin n) (m K : ℕ),
      ∃ u ∈ (R.toSubgraph.rayTail (R K)).verts,
        TauCeti.ReachableAvoiding D.AdjHom S u (r_init j m))
    {m : ℕ} (hm : m < n - 1) (U_top : Fin m → Finset V)
    (hU_sep : ∀ k : Fin m, ∀ ℓ : Fin n, k.1 < ℓ.1 →
      SeparatesEnds D {η ⟨k.1, by omega⟩} {η ℓ}
        (S ∪ ⋃ (i : Fin m) (_ : i.1 ≤ k.1), (U_top i : Set V)))
    {U_j : ℕ → Finset V} {d_j : ℕ} (hd_eq : (η ⟨m, by omega⟩).inDegree = d_j)
    (hd_pos : 1 ≤ d_j) (r_j : Fin d_j → ParamRay D)
    (hr_j_mem : ∀ a : Fin d_j, (r_j a).toSubgraph ∈ (η ⟨m, by omega⟩).rays)
    (hr_j_disj : Pairwise fun a b : Fin d_j ↦
      (r_j a).toSubgraph.VertexDisjoint (r_j b).toSubgraph)
    (t_j : ℕ → Fin d_j → ℕ)
    (ht_j_mono : ∀ (i : ℕ) (a : Fin d_j), t_j i a < t_j (i + 1) a)
    (hU_j_coe : ∀ i : ℕ, (U_j i : Set V) = Set.range (fun a : Fin d_j ↦ r_j a (t_j i a)))
    (hU_j_hit : ∀ Q ∈ (η ⟨m, by omega⟩).rays, ∃ i : ℕ, (Q.verts ∩ (U_j i : Set V)).Nonempty)
    (hU_j_step : ∀ Q ∈ (η ⟨m, by omega⟩).rays, ∀ i : ℕ,
      (Q.verts ∩ (U_j i : Set V)).Nonempty →
      Disjoint Q.verts (S ∪ ⋃ k : Fin m, (U_top k : Set V)) →
      (Q.verts ∩ (U_j (i + 1) : Set V)).Nonempty) :
    ∃ i_star : ℕ, ∀ ℓ : Fin n, m < ℓ.1 →
      SeparatesEnds D {η ⟨m, by omega⟩} {η ℓ}
        ((S ∪ ⋃ k : Fin m, (U_top k : Set V)) ∪ (U_j i_star : Set V)) := by
  classical
  let j : Fin n := ⟨m, by omega⟩
  let S_pref : Set V := S ∪ ⋃ k : Fin m, (U_top k : Set V)
  have hS_pref_fin : S_pref.Finite :=
    hS.union (Set.finite_iUnion fun k ↦ (U_top k).finite_toSet)
  by_contra hno
  push Not at hno
  choose ℓ_of hℓ_gt hℓ_not_sep using hno
  obtain ⟨ℓ_star, hℓ_inf⟩ := Finite.exists_infinite_fiber ℓ_of
  let I : Set ℕ := ℓ_of ⁻¹' {ℓ_star}
  have hI_inf : I.Infinite := Set.infinite_coe_iff.mp hℓ_inf
  obtain ⟨i_ex, hi_ex⟩ := hI_inf.nonempty
  have hℓ_star_gt : m < ℓ_star.1 := by
    have : ℓ_of i_ex = ℓ_star := hi_ex
    rw [← this]; exact hℓ_gt i_ex
  have hη_ne : η ℓ_star ≠ η j := fun h ↦ by
    have := congrArg Fin.val (hη_inj h); dsimp [j] at this; omega
  let R_ℓ : ParamRay D := r_init ℓ_star
  have hR_ℓ_mem : R_ℓ.toSubgraph ∈ (η ℓ_star).rays := hr_init_mem ℓ_star
  have hinter_fin : ∀ a : Fin d_j,
      (R_ℓ.toSubgraph.verts ∩ (r_j a).toSubgraph.verts).Finite := by
    intro a; by_contra hinf
    rw [Set.not_finite] at hinf
    have hdom12 : RayDominates D R_ℓ.toSubgraph (r_j a).toSubgraph := by
      rw [rayDominates_iff_forall_finite_reachableAvoiding]
      intro F hF
      obtain ⟨v, ⟨hv1, hv2⟩, hvF⟩ := (hinf.sdiff hF).nonempty
      exact ⟨v, ⟨hv1, hvF⟩, v, ⟨hv2, hvF⟩, TauCeti.ReachableAvoiding.refl hvF⟩
    have hdom21 : RayDominates D (r_j a).toSubgraph R_ℓ.toSubgraph := by
      rw [rayDominates_iff_forall_finite_reachableAvoiding]
      intro F hF
      obtain ⟨v, ⟨hv1, hv2⟩, hvF⟩ := (hinf.sdiff hF).nonempty
      exact ⟨v, ⟨hv2, hvF⟩, v, ⟨hv1, hvF⟩, TauCeti.ReachableAvoiding.refl hvF⟩
    rcases hR_ℓ_mem with ⟨_, h1, heq1⟩
    rcases hr_j_mem a with ⟨_, h2, heq2⟩
    have hle12 : η ℓ_star ≤ η j := by
      rw [← heq1, ← heq2]; exact (End.mk_le_mk_iff h1 h2).mpr hdom12
    have hle21 : η j ≤ η ℓ_star := by
      rw [← heq1, ← heq2]; exact (End.mk_le_mk_iff h2 h1).mpr hdom21
    exact hη_ne (le_antisymm hle12 hle21)
  have hF_avoid_fin : (S_pref ∪ ⋃ a : Fin d_j,
      (R_ℓ.toSubgraph.verts ∩ (r_j a).toSubgraph.verts)).Finite :=
    hS_pref_fin.union (Set.finite_iUnion hinter_fin)
  obtain ⟨m_avoid, _, hm_avoid⟩ := exists_paramRay_index_gt_finite R_ℓ _ hF_avoid_fin 0
  have hex_xk : ∀ k : Fin m, ∃ mk : ℕ,
      ∀ P ∈ (η ⟨k.1, by omega⟩).rays,
        (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R_ℓ.toSubgraph.rayTail (R_ℓ mk)).verts) →
        (P.verts ∩ (S ∪ ⋃ (i : Fin m) (_ : i.1 ≤ k.1), (U_top i : Set V))).Nonempty := fun k ↦ by
    obtain ⟨x, hx, hx_sep⟩ := hU_sep k ℓ_star (by omega) (η ℓ_star) rfl R_ℓ.toSubgraph hR_ℓ_mem
    rcases hx with ⟨mk, rfl⟩
    exact ⟨mk, fun P hP hst ↦ hx_sep _ rfl P hP hst⟩
  choose mk_of hmk_of using hex_xk
  let m₀ : ℕ := max m_avoid (Finset.univ.sup mk_of)
  let x₀ : V := R_ℓ m₀
  have hR_ℓ_tail_disj_S : Disjoint (R_ℓ.toSubgraph.rayTail x₀).verts S_pref := by
    rw [Set.disjoint_left]; intro v hv hvS
    rw [ParamRay.rayTail_eq] at hv; rcases hv with ⟨s, rfl⟩
    have := hm_avoid (s + m₀) (Or.inl hvS); omega
  have hR_ℓ_tail_disj_rj : ∀ a : Fin d_j,
      Disjoint (R_ℓ.toSubgraph.rayTail x₀).verts (r_j a).toSubgraph.verts := by
    intro a; rw [Set.disjoint_left]; intro v hv hva
    rw [ParamRay.rayTail_eq] at hv; rcases hv with ⟨s, rfl⟩
    have := hm_avoid (s + m₀) (Or.inr (Set.mem_iUnion.mpr ⟨a, ⟨s + m₀, rfl⟩, hva⟩)); omega
  have ht_j_strict : ∀ a : Fin d_j, StrictMono (fun i ↦ t_j i a) :=
    fun a ↦ strictMono_nat_of_lt_succ fun i ↦ ht_j_mono i a
  have hex_pi : ∀ i : I, ∃ p : ParamDipath D,
      p.startVertex = x₀ ∧
      (∃ (a : Fin d_j) (s : ℕ), t_j i.1 a < s ∧ r_j a s = p.endVertex) ∧
      Disjoint p.toSubgraph.verts S_pref ∧
      (∀ (k : Fin p.len) (r : ℕ), p.toFun k.castSucc ∉ (U_j r : Set V)) := by
    intro i
    have hi_not_sep : ¬SeparatesEnds D {η j} {η ℓ_star} (S_pref ∪ (U_j i.1 : Set V)) := by
      have heq : ℓ_of i.1 = ℓ_star := i.2
      rw [← heq]; exact hℓ_not_sep i.1
    have hS_i_fin : (S_pref ∪ (U_j i.1 : Set V)).Finite :=
      hS_pref_fin.union (U_j i.1).finite_toSet
    have hnot_Rℓ : ¬∀ Q ∈ (η j).rays,
        (∃ v₀ ∈ Q.verts, Q.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R_ℓ.toSubgraph.rayTail x₀).verts) →
        (Q.verts ∩ (S_pref ∪ (U_j i.1 : Set V))).Nonempty := fun h ↦
      hi_not_sep (separatesEnds_of_single_ray hS_i_fin hR_ℓ_mem ⟨x₀, ⟨m₀, rfl⟩, h⟩)
    push Not at hnot_Rℓ
    obtain ⟨Q, hQ, ⟨v₀, hv₀Q, hv₀in, hv₀tail⟩, hQ_emp⟩ := hnot_Rℓ
    rw [← Set.disjoint_iff_inter_eq_empty] at hQ_emp
    let q := (paramRayEquiv D).symm ⟨Q, hQ.1⟩
    have hq_eq : q.toSubgraph = Q :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q, hQ.1⟩)
    have hv₀_q0 : v₀ = q 0 := (isRay_startVertex_iff q v₀).mp (hq_eq ▸ ⟨hv₀Q, hv₀in⟩)
    rw [ParamRay.rayTail_eq] at hv₀tail
    rcases hv₀tail with ⟨dv, hdv⟩
    have htail_avoid : ∀ s, m₀ ≤ s → R_ℓ s ∉ S_pref ∪ (U_j i.1 : Set V) := by
      intro s hs hmem
      have hvs : R_ℓ s ∈ (R_ℓ.toSubgraph.rayTail x₀).verts := by
        rw [ParamRay.rayTail_eq]; exact ⟨s - m₀, congrArg R_ℓ.toFun (by omega)⟩
      rcases hmem with hSp | hUj
      · exact Set.disjoint_left.mp hR_ℓ_tail_disj_S hvs hSp
      · rw [hU_j_coe] at hUj; rcases hUj with ⟨a, ha⟩
        exact Set.disjoint_left.mp (hR_ℓ_tail_disj_rj a) hvs ⟨t_j i.1 a, ha⟩
    have hwalk_x₀_v₀ :
        ReflTransGen (Subgraph.deleteVertices D (S_pref ∪ (U_j i.1 : Set V))).Adj x₀ (q 0) := by
      rw [← hv₀_q0, ← hdv]
      exact reachableAvoiding_to_reflTransGen_deleteVertices
        (paramRay_avoid_step_walk R_ℓ (Nat.le_add_left m₀ dv) fun s hs _ ↦ htail_avoid s hs)
    obtain ⟨q', mq', hq'0, hq'_sub, hq'_end⟩ := exists_ray_starting_at_of_walk_to_ray
      (htail_avoid m₀ le_rfl) hwalk_x₀_v₀ q ⟨0, rfl⟩
    have hq'_mem : q'.toSubgraph ∈ (η j).rays := by
      rcases hQ with ⟨_, hq_or, hQ_eq⟩
      refine ⟨q'.isRay_toSubgraph, .inl q'.isRay_toSubgraph, ?_⟩
      exact hq'_end.trans ((congrArg (Quotient.mk (raySetoid D)) (Subtype.ext hq_eq)).trans hQ_eq)
    have hq'_disj : Disjoint q'.toSubgraph.verts (S_pref ∪ (U_j i.1 : Set V)) := by
      rw [Set.disjoint_left]; intro z hz hzS
      rcases hq'_sub hz with hzdel | hztail
      · exact hzdel hzS
      · exact Set.disjoint_left.mp hQ_emp (hq_eq ▸ (q.toSubgraph.rayTail_le (q mq')).1 hztail) hzS
    have hq'_disj_Sp : Disjoint q'.toSubgraph.verts S_pref :=
      hq'_disj.mono_right Set.subset_union_left
    have hq'_disj_le : ∀ r ≤ i.1, Disjoint q'.toSubgraph.verts (U_j r : Set V) := by
      intro r hr
      by_contra hnot_disj
      rw [Set.not_disjoint_iff_nonempty_inter] at hnot_disj
      have hhit_i : (q'.toSubgraph.verts ∩ (U_j i.1 : Set V)).Nonempty := by
        obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le hr
        rw [hδ]; clear hr hδ
        induction δ with
        | zero => exact hnot_disj
        | succ d ih => exact hU_j_step q'.toSubgraph hq'_mem (r + d) ih hq'_disj_Sp
      obtain ⟨v, hvq, hvU⟩ := hhit_i
      exact Set.disjoint_left.mp hq'_disj hvq (Or.inr hvU)
    let T_i : Set V := ⋃ a : Fin d_j, {v | ∃ s : ℕ, t_j i.1 a < s ∧ r_j a s = v}
    have hq'_hit_Ti : ∃ idx : ℕ, q' idx ∈ T_i := by
      have hinf := ray_inter_union_maximal_rays_infinite hd_eq r_j hr_j_mem hr_j_disj hq'_mem
      have hdiff_fin : ((⋃ a : Fin d_j, (r_j a).toSubgraph.verts) \ T_i).Finite := by
        refine (Set.finite_iUnion fun a : Fin d_j ↦
          (Set.finite_le_nat (t_j i.1 a)).image (r_j a).toFun).subset ?_
        rintro v ⟨hvU, hvTi⟩
        rcases Set.mem_iUnion.mp hvU with ⟨a, s, rfl⟩
        refine Set.mem_iUnion.mpr ⟨a, s, ?_, rfl⟩
        by_contra hgt
        exact hvTi (Set.mem_iUnion.mpr ⟨a, s, not_le.mp hgt, rfl⟩)
      obtain ⟨v, ⟨⟨idx, rfl⟩, hvU⟩, hv_not⟩ := (hinf.sdiff hdiff_fin).nonempty
      refine ⟨idx, ?_⟩
      by_contra hnot_Ti
      exact hv_not ⟨hvU, hnot_Ti⟩
    let idx_i : ℕ := Nat.find hq'_hit_Ti
    have hidx_spec : q' idx_i ∈ T_i := Nat.find_spec hq'_hit_Ti
    let p_i : ParamDipath D :=
      { len := idx_i,
        toFun := fun k ↦ q' k.1,
        injective' := fun _ _ h ↦ Fin.ext (q'.injective' h),
        adj' := fun k ↦ q'.adj' k.1 }
    refine ⟨p_i, hq'0, ?_, ?_, ?_⟩
    · rcases Set.mem_iUnion.mp hidx_spec with ⟨a, s, hs, hse⟩
      exact ⟨a, s, hs, hse⟩
    · exact hq'_disj_Sp.mono_left (by rintro _ ⟨k, rfl⟩; exact ⟨k.1, rfl⟩)
    · intro k r hmem
      by_cases hri : r ≤ i.1
      · exact Set.disjoint_left.mp (hq'_disj_le r hri) ⟨k.1, rfl⟩ hmem
      · rw [hU_j_coe] at hmem; rcases hmem with ⟨a, ha⟩
        have hlt_t : t_j i.1 a < t_j r a := ht_j_strict a (not_le.mp hri)
        have hmem_Ti : q' k.1 ∈ T_i := Set.mem_iUnion.mpr ⟨a, t_j r a, hlt_t, ha⟩
        exact Nat.find_min hq'_hit_Ti k.2 hmem_Ti
  choose p_i hp_start hp_end hp_disj_Sp hp_no_U using hex_pi
  let H : Subgraph D :=
    { verts := {v | ∃ i : I, v ∈ (p_i i).toSubgraph.verts},
      Adj := fun u v ↦ ∃ i : I, (p_i i).toSubgraph.Adj u v,
      adj_sub := fun ⟨i, h⟩ ↦ (p_i i).toSubgraph.adj_sub h,
      head_vert := fun ⟨i, h⟩ ↦ ⟨i, ((p_i i).toSubgraph.adj_verts h).1⟩,
      tail_vert := fun ⟨i, h⟩ ↦ ⟨i, ((p_i i).toSubgraph.adj_verts h).2⟩ }
  have hH_disj_Sp : Disjoint H.verts S_pref := by
    rw [Set.disjoint_left]; rintro v ⟨i, hv⟩ hvS
    exact Set.disjoint_left.mp (hp_disj_Sp i) hv hvS
  have hH_adj_no_U : ∀ {u v}, H.Adj u v → ∀ r : ℕ, u ∉ (U_j r : Set V) := by
    rintro u v ⟨i, k, rfl, _⟩ r
    exact hp_no_U i k r
  have hH_reach : ∀ v ∈ H.verts, ReflTransGen H.Adj x₀ v := by
    rintro v ⟨i, k, rfl⟩
    rw [← hp_start i]
    exact reflTransGen_mono_rel (fun _ _ h ↦ ⟨i, h⟩)
      (paramDipath_reflTransGen_sub (p_i i) (Fin.zero_le k))
  let X : Set V := Set.range fun i : I ↦ (p_i i).endVertex
  have hX_sub_rays : X ⊆ ⋃ a : Fin d_j, (r_j a).toSubgraph.verts := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, s, _, hse⟩ := hp_end i
    exact Set.mem_iUnion.mpr ⟨a, s, hse⟩
  have hX_inf : X.Infinite := by
    by_contra hX_fin
    rw [Set.not_infinite] at hX_fin
    choose mX _ hmX using fun a : Fin d_j ↦ exists_paramRay_index_gt_finite (r_j a) X hX_fin 0
    let M : ℕ := Finset.univ.sup mX
    obtain ⟨i_big, hi_big_I, hi_big_ge⟩ := (hI_inf.sdiff (Set.finite_lt_nat M)).nonempty
    have hM_le : M ≤ i_big := not_lt.mp hi_big_ge
    obtain ⟨a, s, hs_gt, hse⟩ := hp_end ⟨i_big, hi_big_I⟩
    dsimp only at hs_gt
    have hti_ge : i_big ≤ t_j i_big a := (ht_j_strict a).id_le i_big
    have hmX_le : mX a ≤ M := Finset.le_sup (Finset.mem_univ a)
    have hlt := hmX a s (hse ▸ ⟨⟨i_big, hi_big_I⟩, rfl⟩)
    omega
  have hX_walk : ∀ x ∈ X, Nonempty (TauCeti.ArrowWalk H.spanningCoe.AdjHom x₀ x) := by
    rintro _ ⟨i, rfl⟩
    exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr
      (hH_reach _ ⟨i, Fin.last (p_i i).len, rfl⟩)
  rcases Digraph.exists_outComb_or_subdividedOutStar H.spanningCoe hX_inf hX_walk with
    ⟨C, T, hTX, hC⟩ | ⟨H_star, c, L, hLX, hstar⟩
  · -- Case B: Out-comb in `H`
    rcases hC with ⟨_, hT_inf, R_sp, P_t, _, hR_ray, _, _, _, hP_ab, hP_disj⟩
    let r_sp_H : ParamRay H.spanningCoe := (paramRayEquiv H.spanningCoe).symm ⟨R_sp, hR_ray⟩
    let r_sp : ParamRay D :=
      { toFun := r_sp_H.toFun, injective' := r_sp_H.injective',
        adj' := fun k ↦ H.adj_sub (r_sp_H.adj' k) }
    have hr_sp_eq : r_sp.toSubgraph.verts = R_sp.verts :=
      congrArg (fun x : {G : Subgraph H.spanningCoe // G.IsRay} ↦ x.1.verts)
        ((paramRayEquiv H.spanningCoe).apply_symm_apply ⟨R_sp, hR_ray⟩)
    have hr_sp_sub_H : r_sp.toSubgraph.verts ⊆ H.verts := by
      rintro _ ⟨k, rfl⟩; exact (H.adj_verts (r_sp_H.adj' k)).1
    have hr_sp_adj_H : ∀ ⦃u v⦄, r_sp.toSubgraph.Adj u v → H.Adj u v := by
      rintro _ _ ⟨k, rfl, rfl⟩; exact r_sp_H.adj' k
    have hex_a : ∃ a₀ : Fin d_j, (T ∩ (r_j a₀).toSubgraph.verts).Infinite := by
      by_contra hall; push Not at hall
      have hunion : T = ⋃ a : Fin d_j, T ∩ (r_j a).toSubgraph.verts := by
        ext z; simp only [Set.mem_iUnion, Set.mem_inter_iff]
        refine ⟨fun hz ↦ ?_, fun ⟨_, hz, _⟩ ↦ hz⟩
        rcases Set.mem_iUnion.mp (hX_sub_rays (hTX hz)) with ⟨a, hza⟩
        exact ⟨a, hz, hza⟩
      rw [hunion] at hT_inf; exact hT_inf (Set.finite_iUnion hall)
    obtain ⟨a₀, hTa₀_inf⟩ := hex_a
    have hdom : RayDominates D r_sp.toSubgraph (r_j a₀).toSubgraph := by
      rw [rayDominates_iff_not_finite_separator]
      intro F hF_fin hF_sep
      let T₀ := T ∩ (r_j a₀).toSubgraph.verts
      have hT_coe_inf : Infinite T₀ := Set.infinite_coe_iff.mpr hTa₀_inf
      have hbad_fin : {t : T₀ | ((P_t ⟨t.1, t.2.1⟩).verts ∩ F).Nonempty}.Finite := by
        have hsub : {t : T₀ | ((P_t ⟨t.1, t.2.1⟩).verts ∩ F).Nonempty} ⊆
            ⋃ f ∈ F, {t : T₀ | f ∈ (P_t ⟨t.1, t.2.1⟩).verts} := by
          rintro t ⟨f, hfP, hfF⟩; exact Set.mem_iUnion₂.mpr ⟨f, hfF, hfP⟩
        refine (hF_fin.biUnion fun f _ ↦ ?_).subset hsub
        refine Set.Subsingleton.finite fun t₁ h1 t₂ h2 ↦ ?_
        by_contra hne
        have hne' : (⟨t₁.1, t₁.2.1⟩ : T) ≠ ⟨t₂.1, t₂.2.1⟩ :=
          fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : T → V) h))
        exact Set.disjoint_left.mp (hP_disj hne') h1 h2
      obtain ⟨t₀, ht₀⟩ := ((Set.infinite_univ_iff.mpr hT_coe_inf).sdiff hbad_fin).nonempty
      have ht₀_empty : (P_t ⟨t₀.1, t₀.2.1⟩).verts ∩ F = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp ht₀.2
      rcases hP_ab ⟨t₀.1, t₀.2.1⟩ with ⟨p₀, hp₀_eq, hp₀_s, hp₀_e, _⟩
      let liftP : ParamDipath D :=
        { len := p₀.len, toFun := p₀.toFun, injective' := p₀.injective',
          adj' := fun k ↦ H.adj_sub (p₀.adj' k) }
      obtain ⟨liftP', hlift'_ab, hlift'_le⟩ := exists_abDipath_of_walk (H := liftP.toSubgraph)
        (A := r_sp.toSubgraph.verts) (B := (r_j a₀).toSubgraph.verts)
        (hr_sp_eq ▸ hp₀_s) ⟨0, rfl⟩ ((Set.mem_singleton_iff.mp hp₀_e) ▸ t₀.2.2)
        (paramDipath_reflTransGen_sub liftP (Fin.zero_le _))
      obtain ⟨f, hfP', hfF⟩ := hF_sep liftP' hlift'_ab
      have hfP : f ∈ (P_t ⟨t₀.1, t₀.2.1⟩).verts := by rw [← hp₀_eq]; exact hlift'_le.1 hfP'
      have hm_inter : f ∈ (P_t ⟨t₀.1, t₀.2.1⟩).verts ∩ F := ⟨hfP, hfF⟩
      rw [ht₀_empty] at hm_inter; exact hm_inter
    let μ : D.End := End.mk r_sp.toSubgraph (.inl r_sp.isRay_toSubgraph)
    have hμ_mem : r_sp.toSubgraph ∈ μ.rays :=
      ⟨r_sp.isRay_toSubgraph, .inl r_sp.isRay_toSubgraph, rfl⟩
    have hμ_le_j : μ ≤ η j := by
      rcases hr_j_mem a₀ with ⟨_, _, hmk_a₀⟩
      rw [← hmk_a₀]; exact (End.mk_le_mk_iff _ _).mpr hdom
    have hμ_strict : μ ∈ strictlyDominatedRayEnds ω :=
      ⟨lt_of_le_of_lt hμ_le_j (hη_lt j hm), by
        have h1 : ({r_sp.toSubgraph} : Set (Subgraph D)).encard ≤ μ.inDegree :=
          le_trans (le_iSup (fun _ : ({r_sp.toSubgraph} : Set (Subgraph D)).Pairwise
            Subgraph.VertexDisjoint ↦ ({r_sp.toSubgraph} : Set (Subgraph D)).encard)
            (Set.pairwise_singleton _ _))
            (le_iSup₂ (f := fun (G : Set (Subgraph D)) (_ : G ⊆ μ.rays) ↦
              ⨆ (_ : G.Pairwise Subgraph.VertexDisjoint), G.encard)
              {r_sp.toSubgraph} (Set.singleton_subset_iff.mpr hμ_mem))
        simpa using h1⟩
    have hx₀_H : x₀ ∈ H.verts := ⟨⟨i_ex, hi_ex⟩, 0, hp_start ⟨i_ex, hi_ex⟩⟩
    obtain ⟨T', _, hT'0, hT'_sub, hT'_end⟩ := exists_ray_starting_at_of_walk_to_ray
      hx₀_H (hH_reach (r_sp 0) (hr_sp_sub_H ⟨0, rfl⟩)) r_sp ⟨0, rfl⟩
    have hT'_sub_H : T'.toSubgraph.verts ⊆ H.verts :=
      hT'_sub.trans (Set.union_subset le_rfl
        ((r_sp.toSubgraph.rayTail_le _).1.trans hr_sp_sub_H))
    have hT'_disj_Sp : Disjoint T'.toSubgraph.verts S_pref := hH_disj_Sp.mono_left hT'_sub_H
    have hT'_mem : T'.toSubgraph ∈ μ.rays :=
      ⟨T'.isRay_toSubgraph, .inl T'.isRay_toSubgraph, hT'_end⟩
    by_cases hμB' : μ ∈ B'
    · rw [← hη_range] at hμB'
      rcases hμB' with ⟨k, hk_eq⟩
      have hk_le_j : k ≤ j := hη_ord k j (hk_eq.symm ▸ hμ_le_j)
      by_cases hk_lt : k.1 < m
      · let k' : Fin m := ⟨k.1, hk_lt⟩
        have hx₀_tail_k : x₀ ∈ (R_ℓ.toSubgraph.rayTail (R_ℓ (mk_of k'))).verts :=
          paramRay_rayTail_mono_idx R_ℓ
            (le_trans (Finset.le_sup (Finset.mem_univ k')) (le_max_right m_avoid _))
            (by rw [ParamRay.rayTail_eq]; exact ⟨0, by simp [x₀, m₀]⟩)
        have hT'_mem_k : T'.toSubgraph ∈ (η ⟨k'.1, by omega⟩).rays := by
          have : (⟨k'.1, by omega⟩ : Fin n) = k := Fin.ext rfl
          rw [this, hk_eq]; exact hT'_mem
        obtain ⟨s, hsT', hsU⟩ := hmk_of k' T'.toSubgraph hT'_mem_k
          ⟨x₀, ⟨0, hT'0⟩, ((isRay_startVertex_iff T' x₀).mpr hT'0.symm).2, hx₀_tail_k⟩
        have hsSp : s ∈ S_pref := by
          rcases hsU with hsS | hsU'
          · exact Or.inl hsS
          · rcases Set.mem_iUnion.mp hsU' with ⟨i', hi'⟩
            rcases Set.mem_iUnion.mp hi' with ⟨_, hsUi⟩
            exact Or.inr (Set.mem_iUnion.mpr ⟨i', hsUi⟩)
        exact Set.disjoint_left.mp hT'_disj_Sp hsT' hsSp
      · have hkj : k = j := Fin.ext (by have : k.1 ≤ j.1 := hk_le_j; dsimp [j] at *; omega)
        have hμ_eq_j : μ = η j := hk_eq.symm.trans (congrArg η hkj)
        obtain ⟨r, v, hv_rsp, hv_U⟩ := hU_j_hit r_sp.toSubgraph (hμ_eq_j ▸ hμ_mem)
        rcases hv_rsp with ⟨idx, rfl⟩
        exact hH_adj_no_U (hr_sp_adj_H ⟨idx, rfl, rfl⟩) r hv_U
    · obtain ⟨x_A, hx_A, hx_A_sep⟩ := hS_ends' ω hωB' R.toSubgraph hR
      rcases hx_A with ⟨K_A, rfl⟩
      obtain ⟨u, hu_tail, hu_reach⟩ := hr_init_reach ℓ_star m₀ K_A
      have hu_del : u ∈ (Subgraph.deleteVertices D S).verts := by
        rcases TauCeti.reachableAvoiding_def.mp hu_reach with ⟨w, hw⟩
        exact hw u (@Quiver.Path.start_mem_vertices _ ⟨D.AdjHom⟩ _ _ w)
      obtain ⟨T'', mT'', hT''0, hT''_sub, hT''_end⟩ := exists_ray_starting_at_of_walk_to_ray
        hu_del (reachableAvoiding_to_reflTransGen_deleteVertices hu_reach) T' ⟨0, hT'0⟩
      have hT''_mem : T''.toSubgraph ∈ μ.rays :=
        ⟨T''.isRay_toSubgraph, .inl T''.isRay_toSubgraph, hT''_end.trans hT'_end⟩
      have hT''_disj_S : Disjoint T''.toSubgraph.verts S := by
        rw [Set.disjoint_left]; intro z hz hzS
        rcases hT''_sub hz with hzdel | hztail
        · exact hzdel hzS
        · exact Set.disjoint_left.mp (hT'_disj_Sp.mono_right Set.subset_union_left)
            ((T'.toSubgraph.rayTail_le (T' mT'')).1 hztail) hzS
      obtain ⟨s, hs1, hs2⟩ := hx_A_sep μ ⟨hμ_strict, hμB'⟩ T''.toSubgraph hT''_mem
        ⟨u, ⟨0, hT''0⟩, ((isRay_startVertex_iff T'' u).mpr hT''0.symm).2, hu_tail⟩
      exact Set.disjoint_left.mp hT''_disj_S hs1 hs2
  · -- Case A: Subdivided infinite out-star in `H`
    have hc_wdom_j : c ∈ weakDominatingVertices (η j) :=
      mem_weakDom_of_subdividedOutStar_leaves_in_rays hd_pos r_j hr_j_mem
        (fun _ _ h ↦ H.adj_sub h) hstar (hLX.trans hX_sub_rays)
    have hc_wdom_ω : c ∈ weakDominatingVertices ω :=
      weakDominatingVertices_mono (le_of_lt (hη_lt j hm)) ⟨R.toSubgraph, hR⟩ hc_wdom_j
    have hc_H : c ∈ H.verts := by
      rcases hstar with ⟨hL_inf, hc_not_L, P, _, hP_ab, _⟩
      obtain ⟨ℓ₀, hℓ₀⟩ := hL_inf.nonempty
      rcases hP_ab ⟨ℓ₀, hℓ₀⟩ with ⟨p₀, _, hp₀_s, hp₀_e, _⟩
      have hlen_pos : 0 < p₀.len := by
        by_contra h0
        have hlen0 : p₀.len = 0 := by omega
        have heq : p₀.startVertex = p₀.endVertex :=
          congrArg p₀.toFun (Fin.ext (by dsimp [Fin.last]; omega))
        rw [Set.mem_singleton_iff.mp hp₀_s, Set.mem_singleton_iff.mp hp₀_e] at heq
        exact hc_not_L (heq ▸ hℓ₀)
      have hadj : H.Adj (p₀.toFun 0) (p₀.toFun ⟨1, by omega⟩) := p₀.adj' ⟨0, hlen_pos⟩
      have hc_eq : p₀.toFun 0 = c := Set.mem_singleton_iff.mp hp₀_s
      exact hc_eq ▸ (H.adj_verts hadj).1
    have hreach_x₀_c : TauCeti.ReachableAvoiding D.AdjHom S x₀ c := by
      have hrt_H : ReflTransGen H.Adj x₀ c := hH_reach c hc_H
      have hx₀_H : x₀ ∈ H.verts := ⟨⟨i_ex, hi_ex⟩, 0, hp_start ⟨i_ex, hi_ex⟩⟩
      obtain ⟨p_xc, hp_le, hps, hpe⟩ := Subgraph.exists_paramDipath_of_reflTransGen hx₀_H hrt_H
      have hp_disj_S : Disjoint p_xc.toSubgraph.verts S :=
        (hH_disj_Sp.mono_right Set.subset_union_left).mono_left hp_le.1
      rw [← hps, ← hpe]
      exact paramDipath_reachableAvoiding p_xc hp_disj_S (Fin.zero_le _)
    have hc_dom_ω : c ∈ dominatingVertices ω :=
      mem_dom_of_weakDom_of_forall_tail_reachable hR hc_wdom_ω fun x hx ↦ by
        rcases hx with ⟨K, rfl⟩
        obtain ⟨u, hu_tail, hu_reach⟩ := hr_init_reach ℓ_star m₀ K
        exact ⟨u, hu_tail, reflTransGen_mono_rel (fun _ _ h ↦ h.2.2)
          (reachableAvoiding_to_reflTransGen_deleteVertices (hu_reach.trans hreach_x₀_c))⟩
    obtain ⟨x_d, hx_d, hx_d_sep⟩ := hS_dom' ω hωB' R.toSubgraph hR
    rcases hx_d with ⟨K_d, rfl⟩
    obtain ⟨u, hu_tail, hu_reach⟩ := hr_init_reach ℓ_star m₀ K_d
    exact (separatesVertices_iff_not_reachableAvoiding D
      (R.toSubgraph.rayTail (R K_d)).verts (dominatingVertices ω) S).mp
      hx_d_sep u hu_tail c hc_dom_ω (hu_reach.trans hreach_x₀_c)


end ExhaustingUpperStep

end Papers.arxiv_2412_01514
