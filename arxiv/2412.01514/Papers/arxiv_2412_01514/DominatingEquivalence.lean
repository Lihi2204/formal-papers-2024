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

public import Papers.arxiv_2412_01514.WeakExhaustingHelpers

/-!
# Equivalence of Finite Separators for Dominating and Weakly Dominating Vertices

Bridges `weakDominatingVertices ω` and `dominatingVertices ω` for ends `ω` with `1 ≤ ω.inDegree < ⊤`
(`arXiv:2412.01514v2`, standard Lean axioms): ray-to-end separation lifting, the leapfrogging
existence of a finite separator for `weakDominatingVertices ω`, tail-reachability promotion to
`dominatingVertices ω`, and equivalence of finite separators.
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section DominatingEquivalence
variable {V : Type*}

private lemma paramRay_rayTail_mono {D : Digraph V} (r : ParamRay D) {m₀ m₁ : ℕ}
    (hle : m₀ ≤ m₁) :
    (r.toSubgraph.rayTail (r m₁)).verts ⊆ (r.toSubgraph.rayTail (r m₀)).verts := by
  rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]
  rintro _ ⟨d, rfl⟩
  exact ⟨d + (m₁ - m₀), congrArg r.toFun (by omega)⟩

private lemma paramDipath_reflTransGen_sub {D : Digraph V} (p : ParamDipath D)
    {a b : Fin (p.len + 1)} (hab : a ≤ b) :
    ReflTransGen p.toSubgraph.Adj (p.toFun a) (p.toFun b) := by
  obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  have hall : ∀ (k : ℕ) (hk : a.1 + k < p.len + 1),
      ReflTransGen p.toSubgraph.Adj (p.toFun a) (p.toFun ⟨a.1 + k, hk⟩) := fun k ↦
    Nat.rec (fun _ ↦ .refl)
      (fun s ih hs ↦ (ih (by omega)).tail ⟨⟨a.1 + s, by omega⟩, rfl, rfl⟩) k
  rw [← (Fin.ext hδ.symm : (⟨a.1 + δ, by omega⟩ : Fin (p.len + 1)) = b)]
  exact hall δ (by omega)

private lemma reflTransGen_sub_reachableAvoiding {D : Digraph V} {H : Subgraph D}
    {S : Set V} (hdisj : Disjoint H.verts S) {a b : V} (ha : a ∈ H.verts)
    (hrt : ReflTransGen H.Adj a b) :
    TauCeti.ReachableAvoiding D.AdjHom S a b := by
  induction hrt with
  | refl => exact TauCeti.ReachableAvoiding.refl (Set.disjoint_left.mp hdisj ha)
  | @tail _ c _ hadj ih =>
    exact ih.tail ⟨H.adj_sub hadj⟩ (Set.disjoint_left.mp hdisj (H.adj_verts hadj).2)

private lemma exists_ray_of_one_le_inDegree {D : Digraph V} {ω : D.End}
    (hω_pos : 1 ≤ ω.inDegree) : ∃ R : Subgraph D, R ∈ ω.rays := by
  obtain ⟨ℱ, hℱ_sub, _, hℱ_card⟩ := inDegree_attained D ω
  obtain ⟨R, hR⟩ : ℱ.Nonempty := by_contra fun he ↦ by
    rw [Set.not_nonempty_iff_eq_empty] at he; rw [he, Set.encard_empty] at hℱ_card
    exact absurd (hℱ_card ▸ hω_pos) (by decide)
  exact ⟨R, hℱ_sub hR⟩

/-- Lifting a vertex separator from one ray tail `R₀.rayTail x₀` of `ω` to `SeparatesSetFromEnds`
for `{ω}`. -/
lemma separatesSetFromEnds_of_separatesVertices_ray {D : Digraph V} {ω : D.End}
    {R₀ : Subgraph D} (hR₀ : R₀ ∈ ω.rays) {x₀ : V} (hx₀ : x₀ ∈ R₀.verts)
    {W S : Set V} (hS : S.Finite)
    (hsep : SeparatesVertices D (R₀.rayTail x₀).verts W S) :
    SeparatesSetFromEnds D W {ω} S := by
  classical
  intro ω' hω' R hR
  rw [Set.mem_singleton_iff] at hω'; subst hω'
  let r := (paramRayEquiv D).symm ⟨R, hR.1⟩
  have hr_eq : r.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
  let r₀ := (paramRayEquiv D).symm ⟨R₀, hR₀.1⟩
  have hr₀_eq : r₀.toSubgraph = R₀ :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R₀, hR₀.1⟩)
  rcases (hr₀_eq.symm ▸ hx₀ : x₀ ∈ r₀.toSubgraph.verts) with ⟨m₀, hm₀⟩
  obtain ⟨k_S, _, hk_S⟩ := exists_paramRay_index_gt_finite r S hS 0
  let F : Set V := S ∪ (r₀ '' {j | j < m₀}) ∪ (r '' {j | j < k_S})
  have hF_fin : F.Finite :=
    (hS.union ((Set.finite_lt_nat m₀).image r₀)).union ((Set.finite_lt_nat k_S).image r)
  obtain ⟨a, ha, b, hb, hab⟩ := (rayDominates_iff_forall_finite_reachableAvoiding D R₀ R).mp
    (end_rays_dominate hR₀ hR) F hF_fin
  rcases (hr₀_eq.symm ▸ ha.1 : a ∈ r₀.toSubgraph.verts) with ⟨m_a, rfl⟩
  have hm₀_le_ma : m₀ ≤ m_a := not_lt.mp fun hlt ↦ ha.2 (Or.inl (Or.inr ⟨m_a, hlt, rfl⟩))
  have ha_tail : r₀ m_a ∈ (R₀.rayTail x₀).verts := by
    rw [← hr₀_eq, ← hm₀]
    exact paramRay_rayTail_mono r₀ hm₀_le_ma (by rw [ParamRay.rayTail_eq]; exact ⟨0, by simp⟩)
  rcases (hr_eq.symm ▸ hb.1 : b ∈ r.toSubgraph.verts) with ⟨m_b, rfl⟩
  have hkS_le_mb : k_S ≤ m_b := not_lt.mp fun hlt ↦ hb.2 (Or.inr ⟨m_b, hlt, rfl⟩)
  refine ⟨r m_b, hb.1, ?_⟩
  rw [separatesVertices_iff_not_reachableAvoiding]
  intro y hy_tail w hw hyw
  have hy_tail' : y ∈ (r.toSubgraph.rayTail (r m_b)).verts := hr_eq ▸ hy_tail
  rw [ParamRay.rayTail_eq] at hy_tail'; rcases hy_tail' with ⟨d_y, rfl⟩
  have hby : TauCeti.ReachableAvoiding D.AdjHom S (r m_b) (r (d_y + m_b)) :=
    paramRay_avoid_step_walk r (Nat.le_add_left m_b d_y) fun s _ _ hsS ↦ by
      have := hk_S s hsS; omega
  have habS : TauCeti.ReachableAvoiding D.AdjHom S (r₀ m_a) (r m_b) :=
    hab.mono (Set.subset_union_left.trans Set.subset_union_left)
  exact (separatesVertices_iff_not_reachableAvoiding D (R₀.rayTail x₀).verts W S).mp
    hsep (r₀ m_a) ha_tail w hw ((habS.trans hby).trans hyw)

private lemma exists_dipath_tail_to_weakDom {D : Digraph V} {ω : D.End}
    (r₀ : ParamRay D) (hr₀_mem : r₀.toSubgraph ∈ ω.rays)
    (hno_sep : ∀ S : Set V, S.Finite → ¬SeparatesSetFromEnds D (weakDominatingVertices ω) {ω} S)
    (F : Set V) (hF : F.Finite) (M : ℕ) :
    ∃ (s : ℕ) (w : V) (p : ParamDipath D),
      M ≤ s ∧ w ∈ weakDominatingVertices ω ∧
      p.startVertex = r₀ s ∧ p.endVertex = w ∧ Disjoint p.toSubgraph.verts F := by
  classical
  let F' : Set V := F ∪ (r₀ '' {j | j < M})
  have hF' : F'.Finite := hF.union ((Set.finite_lt_nat M).image r₀)
  have hnot := hno_sep F' hF'
  obtain ⟨R, hR, hx_not⟩ : ∃ R ∈ ω.rays, ∀ x ∈ R.verts,
      ¬SeparatesVertices D (R.rayTail x).verts (weakDominatingVertices ω) F' := by
    by_contra h; push Not at h; exact hnot fun _ hω ↦ hω ▸ h
  let r_R := (paramRayEquiv D).symm ⟨R, hR.1⟩
  have hr_R_eq : r_R.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
  obtain ⟨k_R, _, hk_R⟩ := exists_paramRay_index_gt_finite r_R F' hF' 0
  let F'' : Set V := F' ∪ (r_R '' {j | j < k_R})
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (rayDominates_iff_forall_finite_reachableAvoiding D r₀.toSubgraph R).mp
      (end_rays_dominate hr₀_mem hR) F'' (hF'.union ((Set.finite_lt_nat k_R).image r_R))
  rcases ha.1 with ⟨s, rfl⟩
  have hM_le_s : M ≤ s := not_lt.mp fun hlt ↦ ha.2 (Or.inl (Or.inr ⟨s, hlt, rfl⟩))
  have hs_notF : r₀ s ∉ F := fun hmem ↦ ha.2 (Or.inl (Or.inl hmem))
  rcases (hr_R_eq.symm ▸ hb.1 : b ∈ r_R.toSubgraph.verts) with ⟨t_b, rfl⟩
  have hkR_le_tb : k_R ≤ t_b := not_lt.mp fun hlt ↦ hb.2 (Or.inr ⟨t_b, hlt, rfl⟩)
  have hnot_sep := hx_not (r_R t_b) hb.1
  rw [separatesVertices_iff_not_reachableAvoiding] at hnot_sep; push Not at hnot_sep
  obtain ⟨y, hy_tail, w, hw_weak, hyw⟩ := hnot_sep
  have hy_tail' : y ∈ (r_R.toSubgraph.rayTail (r_R t_b)).verts := hr_R_eq ▸ hy_tail
  rw [ParamRay.rayTail_eq] at hy_tail'; rcases hy_tail' with ⟨d_y, rfl⟩
  have hby : TauCeti.ReachableAvoiding D.AdjHom F' (r_R t_b) (r_R (d_y + t_b)) :=
    paramRay_avoid_step_walk r_R (Nat.le_add_left t_b d_y) fun u _ _ huF' ↦ by
      have := hk_R u huF'; omega
  have hsw : TauCeti.ReachableAvoiding D.AdjHom F (r₀ s) w :=
    (((hab.mono Set.subset_union_left).trans hby).trans hyw).mono Set.subset_union_left
  obtain ⟨P, ⟨p, rfl, hps, hpe, _⟩, hP_le⟩ := exists_abDipath_of_walk
    (H := Subgraph.deleteVertices D F) (A := {r₀ s}) (B := {w})
    rfl hs_notF rfl (reachableAvoiding_to_reflTransGen_deleteVertices hsw)
  refine ⟨s, w, p, hM_le_s, hw_weak, Set.mem_singleton_iff.mp hps,
    Set.mem_singleton_iff.mp hpe, Set.disjoint_left.mpr fun v hv hvF ↦ hP_le.1 hv hvF⟩

private lemma appendParamDipath_apply {G : Digraph V} (p₁ p₂ : ParamDipath G)
    (hend : p₁.endVertex = p₂.startVertex)
    (hinter : p₁.toSubgraph.verts ∩ p₂.toSubgraph.verts = {p₁.endVertex})
    (i : Fin ((appendParamDipath p₁ p₂ hend hinter).len + 1)) :
    (appendParamDipath p₁ p₂ hend hinter).toFun i =
      if h : i.1 ≤ p₁.len then p₁.toFun ⟨i.1, Nat.lt_succ_of_le h⟩
      else p₂.toFun ⟨i.1 - p₁.len, by
        have := i.2; change i.1 < p₁.len + p₂.len + 1 at this; omega⟩ := rfl

private lemma exists_stage_step {D : Digraph V} {ω : D.End}
    (r₀ : ParamRay D) (hr₀_mem : r₀.toSubgraph ∈ ω.rays)
    (hno_sep : ∀ S : Set V, S.Finite → ¬SeparatesSetFromEnds D (weakDominatingVertices ω) {ω} S)
    (n : ℕ) (w_in : V) (hw_dom : w_in ∈ weakDominatingVertices ω) (used : Finset V) :
    ∃ (p : ParamDipath D) (t : ℕ),
      p.startVertex = w_in ∧ p.endVertex ∈ weakDominatingVertices ω ∧
      1 ≤ p.len ∧ n + 1 ≤ t ∧ r₀ t ∈ p.toSubgraph.verts ∧
      ∀ i : Fin (p.len + 1), i ≠ 0 → p.toFun i ∉ (used : Set V) := by
  classical
  obtain ⟨m_used, _, hm_used⟩ :=
    exists_paramRay_index_gt_finite r₀ (used : Set V) used.finite_toSet 0
  let M : ℕ := max (n + 1) m_used
  have hr₀_not_used : ∀ j, M ≤ j → r₀ j ∉ (used : Set V) := fun j hj hm ↦ by
    have := hm_used j hm; omega
  let S_A : Set V := ((used : Set V) ∪ (r₀ '' {j | j < M})) \ {w_in}
  have hw_not_SA : w_in ∉ S_A := fun h ↦ h.2 rfl
  rw [weakDominatingVertices_def] at hw_dom
  obtain ⟨y_A, ⟨⟨t₀, rfl⟩, hyA_ne⟩, hyA_reach⟩ :=
    (exists_infiniteFan_iff D w_in r₀.toSubgraph.verts).mp (hw_dom.2 r₀.toSubgraph hr₀_mem)
      S_A (used.finite_toSet.union ((Set.finite_lt_nat M).image r₀)).sdiff hw_not_SA
  obtain ⟨P_A, ⟨p_A, rfl, hpa_s, hpa_e, _⟩, hPA_le⟩ := exists_abDipath_of_walk
    (H := Subgraph.deleteVertices D S_A) (A := {w_in}) (B := {r₀ t₀})
    rfl hw_not_SA rfl (reachableAvoiding_to_reflTransGen_deleteVertices hyA_reach)
  have hpa_s' : p_A.startVertex = w_in := Set.mem_singleton_iff.mp hpa_s
  have hpa_e' : p_A.endVertex = r₀ t₀ := Set.mem_singleton_iff.mp hpa_e
  have hpA_not_SA : ∀ i : Fin (p_A.len + 1), p_A.toFun i ∉ S_A := fun i ↦ hPA_le.1 ⟨i, rfl⟩
  have hM_le_t₀ : M ≤ t₀ := not_lt.mp fun hlt ↦ hpA_not_SA (Fin.last p_A.len)
    ⟨Or.inr ⟨t₀, hlt, hpa_e'.symm⟩, fun h ↦ hyA_ne (hpa_e'.symm.trans h)⟩
  let s_A : Finset (Fin (p_A.len + 1)) :=
    Finset.univ.filter fun i ↦ ∃ j : ℕ, M ≤ j ∧ r₀ j = p_A.toFun i
  have hs_A : s_A.Nonempty :=
    ⟨Fin.last p_A.len, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t₀, hM_le_t₀, hpa_e'.symm⟩⟩
  let k_A := s_A.min' hs_A
  obtain ⟨t_b, hM_le_tb, htb_eq⟩ := (Finset.mem_filter.mp (Finset.min'_mem s_A hs_A)).2
  let A_b := paramDipathTake p_A k_A
  have hAb_e : A_b.endVertex = r₀ t_b := htb_eq.symm
  have hAb_avoid : ∀ i : Fin (A_b.len + 1), i ≠ 0 → A_b.toFun i ∉ (used : Set V) :=
    fun i hi0 hm ↦ hpA_not_SA ⟨i.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.2) k_A.2⟩
      ⟨Or.inl hm, fun h ↦ hi0 (Fin.ext (show i.1 = 0 from
        congrArg Fin.val (p_A.injective' (h.trans hpa_s'.symm))))⟩
  have hAb_before : ∀ i : Fin (A_b.len + 1), i.1 < A_b.len →
      ∀ j : ℕ, M ≤ j → r₀ j ≠ A_b.toFun i := fun i hilt j hj heq ↦ by
    have hle : k_A.1 ≤ i.1 := Finset.min'_le s_A
      ⟨i.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.2) k_A.2⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, heq⟩)
    have hlt : i.1 < k_A.1 := hilt; omega
  let F : Set V := (used : Set V) ∪ A_b.toSubgraph.verts ∪ (r₀ '' {j | j ≤ t_b})
  obtain ⟨s₀, w_out, p_B, _, hw_out_dom, hpB_s, hpB_e, hpB_disj⟩ :=
    exists_dipath_tail_to_weakDom r₀ hr₀_mem hno_sep F
      ((used.finite_toSet.union (Set.finite_range A_b.toFun)).union
        ((Set.finite_le_nat t_b).image r₀)) (t_b + 1)
  let s_B : Finset (Fin (p_B.len + 1)) :=
    Finset.univ.filter fun i ↦ p_B.toFun i ∈ r₀.toSubgraph.verts
  have hs_B : s_B.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s₀, hpB_s.symm⟩⟩⟩
  let k_B := s_B.max' hs_B
  obtain ⟨s_b, hsb_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem s_B hs_B)).2
  let B_b := paramDipathDrop p_B k_B
  have hBb_s : B_b.startVertex = r₀ s_b := hsb_eq.symm
  have hBb_e : B_b.endVertex = w_out :=
    (congrArg p_B.toFun (Fin.ext (by
      change k_B.1 + (p_B.len - k_B.1) = p_B.len; omega))).trans hpB_e
  have hBb_disj_F : Disjoint B_b.toSubgraph.verts F :=
    hpB_disj.mono_left (paramDipathDrop_toSubgraph_le p_B k_B).1
  have htb_lt_sb : t_b < s_b := not_le.mp fun hle ↦
    Set.disjoint_left.mp hBb_disj_F ⟨0, hBb_s⟩ (Or.inr ⟨s_b, hle, rfl⟩)
  have hBb_after : ∀ i : Fin (B_b.len + 1), i ≠ 0 →
      B_b.toFun i ∉ r₀.toSubgraph.verts := fun i hi0 hm ↦ by
    have hi_pos : 0 < i.1 := Fin.pos_of_ne_zero hi0
    have hle : k_B.1 + i.1 ≤ k_B.1 := Finset.le_max' s_B
      ⟨k_B.1 + i.1, by have h2 : i.1 ≤ p_B.len - k_B.1 := Nat.le_of_lt_succ i.2; omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    omega
  let P_mid : ParamDipath D :=
    { len := s_b - t_b, toFun := fun i ↦ r₀ (t_b + i.1),
      injective' := fun _ _ h ↦ Fin.ext (by have := r₀.injective' h; omega),
      adj' := fun i ↦ by simpa [Nat.add_assoc] using r₀.adj' (t_b + i.1) }
  have hPmid_s : P_mid.startVertex = r₀ t_b := rfl
  have hPmid_e : P_mid.endVertex = r₀ s_b :=
    congrArg r₀ (by change t_b + (s_b - t_b) = s_b; omega)
  have hinter₁ : A_b.toSubgraph.verts ∩ P_mid.toSubgraph.verts = {A_b.endVertex} := by
    ext v; simp only [ParamDipath.toSubgraph_verts, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff]
    refine ⟨?_, by rintro rfl; exact ⟨⟨Fin.last A_b.len, rfl⟩, ⟨0, hAb_e.symm⟩⟩⟩
    rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    by_cases hil : i = Fin.last A_b.len
    · rw [hil]; rfl
    · exact (hAb_before i (lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hil (Fin.ext h))
        (t_b + j.1) (by omega) hj).elim
  let AB_mid := appendParamDipath A_b P_mid (hAb_e.trans hPmid_s.symm) hinter₁
  have hAB_e : AB_mid.endVertex = B_b.startVertex :=
    (appendParamDipath_endVertex _ _ _ _).trans (hPmid_e.trans hBb_s.symm)
  have hinter₂ : AB_mid.toSubgraph.verts ∩ B_b.toSubgraph.verts = {AB_mid.endVertex} := by
    ext v; refine ⟨fun ⟨hv1, hv2⟩ ↦ ?_, fun hv ↦ ?_⟩
    · rcases appendParamDipath_verts_sub _ _ _ _ hv1 with hvA | ⟨j, rfl⟩
      · exact (Set.disjoint_left.mp hBb_disj_F hv2 (Or.inl (Or.inr hvA))).elim
      · rcases hv2 with ⟨i, hi⟩
        by_cases hi0 : i = 0
        · rw [hi0] at hi; exact Set.mem_singleton_iff.mpr (hi.symm.trans hAB_e.symm)
        · exact (hBb_after i hi0 (hi.symm ▸ ⟨t_b + j.1, rfl⟩)).elim
    · rw [Set.mem_singleton_iff] at hv; subst hv
      exact ⟨⟨Fin.last AB_mid.len, rfl⟩, ⟨0, hAB_e.symm⟩⟩
  let p := appendParamDipath AB_mid B_b hAB_e hinter₂
  have hAB_len : AB_mid.len = A_b.len + (s_b - t_b) := rfl
  refine ⟨p, t_b, ?_, ?_, ?_, by omega, ?_, fun i hi0 hm ↦ ?_⟩
  · exact (appendParamDipath_startVertex _ _ _ _).trans
      ((appendParamDipath_startVertex _ _ _ _).trans hpa_s')
  · rw [(appendParamDipath_endVertex _ _ _ _).trans hBb_e]; exact hw_out_dom
  · change 1 ≤ (A_b.len + (s_b - t_b)) + B_b.len; omega
  · refine ⟨⟨A_b.len, by change A_b.len < (A_b.len + (s_b - t_b)) + B_b.len + 1; omega⟩, ?_⟩
    rw [appendParamDipath_apply]; split_ifs with h1
    · dsimp only [AB_mid]; rw [appendParamDipath_apply]
      split_ifs with h2 <;> [exact hAb_e; (dsimp only at h2; omega)]
    · dsimp only at h1; omega
  · rw [appendParamDipath_apply] at hm; split_ifs at hm with h1
    · dsimp only [AB_mid] at hm; rw [appendParamDipath_apply] at hm; split_ifs at hm with h2
      · exact hAb_avoid _ (fun h ↦ hi0 (Fin.ext (show i.1 = 0 from congrArg Fin.val h))) hm
      · dsimp only at h2; exact hr₀_not_used (t_b + (i.1 - A_b.len)) (by omega) hm
    · have hi_lt : i.1 < AB_mid.len + B_b.len + 1 := i.2
      exact Set.disjoint_left.mp hBb_disj_F
        ⟨⟨i.1 - AB_mid.len, by omega⟩, rfl⟩ (Or.inl (Or.inl hm))

private structure StageState (weakDom : Set V) (d : ℕ) where
  w : Fin (d + 1) → V
  used : Finset V
  hw_dom : ∀ b, w b ∈ weakDom
  hw_inj : Function.Injective w
  hw_used : ∀ b, w b ∈ used

private structure StagePrefix {D : Digraph V} (d n : ℕ) (r₀ : ParamRay D)
    (weakDom : Set V) (w_in : Fin (d + 1) → V) (used_init : Finset V) (k : ℕ) where
  used : Finset V
  seg : ∀ b : Fin (d + 1), b.1 < k → ParamDipath D
  t_hit : ∀ b : Fin (d + 1), b.1 < k → ℕ
  hused : used_init ⊆ used
  hprop : ∀ b (hb : b.1 < k),
    (seg b hb).toSubgraph.verts ⊆ (used : Set V) ∧
    (seg b hb).startVertex = w_in b ∧
    (seg b hb).endVertex ∈ weakDom ∧
    1 ≤ (seg b hb).len ∧
    (n + 1 ≤ t_hit b hb ∧ r₀ (t_hit b hb) ∈ (seg b hb).toSubgraph.verts) ∧
    (∀ i : Fin ((seg b hb).len + 1), i ≠ 0 → (seg b hb).toFun i ∉ (used_init : Set V))
  hdisj : ∀ b₁ (h1 : b₁.1 < k) b₂ (h2 : b₂.1 < k), b₁ ≠ b₂ →
    (seg b₁ h1).toSubgraph.VertexDisjoint (seg b₂ h2).toSubgraph

private lemma exists_next_stage {D : Digraph V} {ω : D.End} {d : ℕ}
    (r₀ : ParamRay D) (hr₀_mem : r₀.toSubgraph ∈ ω.rays)
    (hno_sep : ∀ S : Set V, S.Finite → ¬SeparatesSetFromEnds D (weakDominatingVertices ω) {ω} S)
    (n : ℕ) (w_in : Fin (d + 1) → V) (hw_dom : ∀ b, w_in b ∈ weakDominatingVertices ω)
    (hw_inj : Function.Injective w_in) (used_init : Finset V)
    (hw_used : ∀ b, w_in b ∈ used_init) :
    Nonempty (StagePrefix d n r₀ (weakDominatingVertices ω) w_in used_init (d + 1)) := by
  classical
  have hprefix : ∀ k ≤ d + 1,
      Nonempty (StagePrefix d n r₀ (weakDominatingVertices ω) w_in used_init k) := by
    intro k hk; induction k with
    | zero => exact ⟨⟨used_init, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun _ h ↦ (Nat.not_lt_zero _ h).elim, Finset.Subset.refl _,
        fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩⟩
    | succ k ih =>
      obtain ⟨st⟩ := ih (Nat.le_of_succ_le hk)
      let b₀ : Fin (d + 1) := ⟨k, hk⟩
      obtain ⟨p, t_p, hp_s, hw_p, hp_len, hn_tp, htp_mem, hp_avoid⟩ :=
        exists_stage_step r₀ hr₀_mem hno_sep n (w_in b₀) (hw_dom b₀) st.used
      have hdisj_prev : ∀ b (hb : b.1 < k),
          p.toSubgraph.VertexDisjoint (st.seg b hb).toSubgraph := by
        intro b hb
        rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
        rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
        by_cases hi0 : i = 0
        · subst hi0
          by_cases hj0 : j = 0
          · subst hj0
            have hbeq := hw_inj (hp_s.symm.trans (hj.symm.trans (st.hprop b hb).2.1))
            have : b.1 = k := congrArg Fin.val hbeq.symm; omega
          · exact (st.hprop b hb).2.2.2.2.2 j hj0
              ((hj.trans hp_s) ▸ Finset.mem_coe.mpr (hw_used b₀))
        · exact hp_avoid i hi0 (Finset.mem_coe.mpr ((st.hprop b hb).1 ⟨j, hj⟩))
      refine ⟨⟨st.used ∪ Finset.univ.image p.toFun,
        fun b _ ↦ if h : b.1 < k then st.seg b h else p,
        fun b _ ↦ if h : b.1 < k then st.t_hit b h else t_p,
        st.hused.trans Finset.subset_union_left, fun b _ ↦ ?_, fun b₁ h1 b₂ h2 hne ↦ ?_⟩⟩
      · by_cases h : b.1 < k
        · have hs : (if h' : b.1 < k then st.seg b h' else p) = st.seg b h := by
            simp only [h, ↓reduceDIte]
          have ht : (if h' : b.1 < k then st.t_hit b h' else t_p) = st.t_hit b h := by
            simp only [h, ↓reduceDIte]
          rw [hs, ht]; have hp := st.hprop b h
          exact ⟨hp.1.trans (Finset.coe_subset.mpr Finset.subset_union_left),
            hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
        · have hs : (if h' : b.1 < k then st.seg b h' else p) = p := by
            simp only [h, ↓reduceDIte]
          have ht : (if h' : b.1 < k then st.t_hit b h' else t_p) = t_p := by
            simp only [h, ↓reduceDIte]
          rw [hs, ht]
          refine ⟨?_, ?_, hw_p, hp_len, ⟨hn_tp, htp_mem⟩,
            fun i hi0 hm ↦ hp_avoid i hi0 (st.hused hm)⟩
          · rintro _ ⟨i, rfl⟩; exact Finset.mem_coe.mpr
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · rw [show b = b₀ from Fin.ext (by dsimp [b₀]; omega)]; exact hp_s
      · by_cases hb1 : b₁.1 < k <;> by_cases hb2 : b₂.1 < k <;>
          simp only [hb1, hb2, ↓reduceDIte]
        · exact st.hdisj b₁ hb1 b₂ hb2 hne
        · exact (hdisj_prev b₁ hb1).symm
        · exact hdisj_prev b₂ hb2
        · exact (hne (Fin.ext (by omega))).elim
  exact hprefix (d + 1) le_rfl

private lemma glue_segments_to_rays {D : Digraph V} {d : ℕ}
    (Seg : ℕ → Fin (d + 1) → ParamDipath D)
    (hSeg_conn : ∀ n b, (Seg n b).endVertex = (Seg (n + 1) b).startVertex)
    (hSeg_disj : ∀ n, Pairwise fun b₁ b₂ ↦
      (Seg n b₁).toSubgraph.VertexDisjoint (Seg n b₂).toSubgraph)
    (hSeg_sep : ∀ (n₁ n₂ : ℕ), n₁ < n₂ → ∀ (b₁ b₂ : Fin (d + 1))
      (i₁ : Fin ((Seg n₁ b₁).len + 1)) (i₂ : Fin ((Seg n₂ b₂).len + 1)),
      i₁ ≠ Fin.last (Seg n₁ b₁).len → (Seg n₁ b₁).toFun i₁ ≠ (Seg n₂ b₂).toFun i₂)
    (hSeg_len_pos : ∀ n b, 1 ≤ (Seg n b).len)
    (hSeg_end_ne : ∀ (n₁ n₂ : ℕ), n₁ < n₂ → ∀ (b₁ b₂ : Fin (d + 1))
      (i₂ : Fin ((Seg n₂ b₂).len + 1)),
      (n₁ + 1 = n₂ → b₁ = b₂ → i₂ ≠ 0) →
      (Seg n₁ b₁).toFun (Fin.last (Seg n₁ b₁).len) ≠ (Seg n₂ b₂).toFun i₂) :
    ∃ R : Fin (d + 1) → ParamRay D,
      (∀ b n, (Seg n b).toSubgraph.verts ⊆ (R b).toSubgraph.verts) ∧
      Pairwise fun b₁ b₂ ↦ (R b₁).toSubgraph.VertexDisjoint (R b₂).toSubgraph := by
  classical
  let cumLen (b : Fin (d + 1)) : ℕ → ℕ := Nat.rec 0 fun n acc ↦ acc + (Seg n b).len
  have hcum_succ : ∀ b n, cumLen b (n + 1) = cumLen b n + (Seg n b).len := fun _ _ ↦ rfl
  have hcum_ge : ∀ b n, n ≤ cumLen b n := fun b ↦ Nat.rec le_rfl
    (fun s ih ↦ by rw [hcum_succ]; have := hSeg_len_pos s b; omega)
  have hcum_mono : ∀ b {m₁ m₂}, m₁ ≤ m₂ → cumLen b m₁ ≤ cumLen b m₂ := fun b m₁ m₂ h ↦ by
    obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Nat.rec le_rfl (fun s ih ↦ by rw [Nat.add_succ, hcum_succ]; omega) δ
  have hex_block : ∀ (b : Fin (d + 1)) (t : ℕ),
      ∃ n : ℕ, cumLen b n ≤ t ∧ t < cumLen b (n + 1) := fun b t ↦ by
    have hex_gt : ∃ m : ℕ, t < cumLen b (m + 1) :=
      ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (hcum_ge b (t + 1))⟩
    refine ⟨Nat.find hex_gt, ?_, Nat.find_spec hex_gt⟩
    rcases hn_eq : Nat.find hex_gt with _ | m
    · exact Nat.zero_le t
    · exact not_lt.mp fun hlt ↦ Nat.find_min hex_gt (hn_eq ▸ Nat.lt_succ_self m) hlt
  have hblock_unique : ∀ (b : Fin (d + 1)) {t n₁ n₂ : ℕ},
      cumLen b n₁ ≤ t → t < cumLen b (n₁ + 1) →
      cumLen b n₂ ≤ t → t < cumLen b (n₂ + 1) → n₁ = n₂ := fun b t n₁ n₂ h1l h1u h2l h2u ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hcum_mono b (show n₁ + 1 ≤ n₂ from hlt); omega
    · have := hcum_mono b (show n₂ + 1 ≤ n₁ from hgt); omega
  let blockOf (b : Fin (d + 1)) (t : ℕ) : ℕ := Classical.choose (hex_block b t)
  have hblock_spec : ∀ b t, cumLen b (blockOf b t) ≤ t ∧ t < cumLen b (blockOf b t + 1) :=
    fun b t ↦ Classical.choose_spec (hex_block b t)
  have hblock_eq : ∀ {b t k}, cumLen b k ≤ t → t < cumLen b (k + 1) → blockOf b t = k :=
    fun h1 h2 ↦ hblock_unique _ (hblock_spec _ _).1 (hblock_spec _ _).2 h1 h2
  have hidx_lt : ∀ b t, t - cumLen b (blockOf b t) < (Seg (blockOf b t) b).len + 1 := fun b t ↦ by
    have hb := hblock_spec b t; rw [hcum_succ] at hb; omega
  have hstep_at : ∀ (b : Fin (d + 1)) (t k : ℕ) (hk : blockOf b t = k)
      (hi : t - cumLen b k < (Seg k b).len + 1),
      (Seg (blockOf b t) b).toFun ⟨t - cumLen b (blockOf b t), hidx_lt b t⟩ =
        (Seg k b).toFun ⟨t - cumLen b k, hi⟩ := fun _ _ _ hk _ ↦ by subst hk; rfl
  let R (b : Fin (d + 1)) : ParamRay D :=
    { toFun := fun t ↦ (Seg (blockOf b t) b).toFun ⟨t - cumLen b (blockOf b t), hidx_lt b t⟩,
      injective' := fun t₁ t₂ heq ↦ by
        dsimp only at heq
        have hsym : ∀ {u₁ u₂ : ℕ}, blockOf b u₁ < blockOf b u₂ →
            (Seg (blockOf b u₁) b).toFun ⟨u₁ - cumLen b (blockOf b u₁), hidx_lt b u₁⟩ ≠
            (Seg (blockOf b u₂) b).toFun ⟨u₂ - cumLen b (blockOf b u₂), hidx_lt b u₂⟩ := by
          intro u₁ u₂ hlt
          have hm1 := hblock_spec b u₁; rw [hcum_succ] at hm1
          exact hSeg_sep _ _ hlt b b _ _ (Fin.ne_of_val_ne (by dsimp [Fin.last]; omega))
        rcases lt_trichotomy (blockOf b t₁) (blockOf b t₂) with hlt | heqn | hgt
        · exact (hsym hlt heq).elim
        · have h1 := (hblock_spec b t₁).1; have h2 := hblock_spec b t₂
          rw [← heqn] at h2; rw [hcum_succ] at h2
          have heq' := heq.trans (hstep_at b t₂ (blockOf b t₁) heqn.symm (by omega))
          have hval := congrArg Fin.val ((Seg (blockOf b t₁) b).injective' heq')
          dsimp at hval; omega
        · exact (hsym hgt heq.symm).elim,
      adj' := fun t ↦ by
        set n := blockOf b t
        have hb : cumLen b n ≤ t ∧ t < cumLen b (n + 1) := hblock_spec b t
        have hcs := hcum_succ b n
        by_cases hsame : t + 1 < cumLen b (n + 1)
        · have hbn1 : blockOf b (t + 1) = n := hblock_eq (Nat.le_succ_of_le hb.1) hsame
          have hstep := (Seg n b).adj' ⟨t - cumLen b n, by omega⟩
          have hr : (Seg (blockOf b (t + 1)) b).toFun
              ⟨t + 1 - cumLen b (blockOf b (t + 1)), hidx_lt b (t + 1)⟩ =
              (Seg n b).toFun (⟨t - cumLen b n, by omega⟩ : Fin (Seg n b).len).succ :=
            (hstep_at b (t + 1) n hbn1 (by omega)).trans
              (congrArg (Seg n b).toFun (Fin.ext (by dsimp; omega)))
          rwa [← hr] at hstep
        · have ht1_eq : t + 1 = cumLen b (n + 1) := by omega
          have hbn1 : blockOf b (t + 1) = n + 1 := hblock_eq (le_of_eq ht1_eq.symm)
            (by rw [ht1_eq, hcum_succ]; exact Nat.lt_add_of_pos_right (hSeg_len_pos (n + 1) b))
          let lastIdx : Fin (Seg n b).len :=
            ⟨(Seg n b).len - 1, Nat.sub_lt (hSeg_len_pos n b) zero_lt_one⟩
          have hl : (Seg n b).toFun lastIdx.castSucc =
              (Seg n b).toFun ⟨t - cumLen b n, by omega⟩ :=
            congrArg (Seg n b).toFun (Fin.ext (by dsimp [lastIdx]; omega))
          have hr1 : (Seg n b).toFun lastIdx.succ = (Seg n b).endVertex :=
            congrArg (Seg n b).toFun (Fin.ext (by dsimp [lastIdx, Fin.last]; omega))
          have hr2 : (Seg (blockOf b (t + 1)) b).toFun
              ⟨t + 1 - cumLen b (blockOf b (t + 1)), hidx_lt b (t + 1)⟩ =
              (Seg (n + 1) b).startVertex :=
            (hstep_at b (t + 1) (n + 1) hbn1 (by omega)).trans
              (congrArg (Seg (n + 1) b).toFun (Fin.ext (by dsimp; omega)))
          rw [← hl, hr2, ← hSeg_conn n b, ← hr1]; exact (Seg n b).adj' lastIdx }
  refine ⟨R, fun b n ↦ ?_, fun b₁ b₂ hne ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i.1 < (Seg n b).len
    · refine ⟨cumLen b n + i.1, ?_⟩
      have hbn := hblock_eq (Nat.le_add_right (cumLen b n) i.1) (by rw [hcum_succ]; omega)
      exact (hstep_at b (cumLen b n + i.1) n hbn (by omega)).trans
        (congrArg (Seg n b).toFun (Fin.ext (by dsimp; omega)))
    · rw [show i = Fin.last (Seg n b).len from
        Fin.ext (by have := i.2; dsimp [Fin.last]; omega)]
      refine ⟨cumLen b (n + 1), ?_⟩
      have hbn := hblock_eq le_rfl
        (by rw [hcum_succ]; exact Nat.lt_add_of_pos_right (hSeg_len_pos (n + 1) b))
      exact ((hstep_at b (cumLen b (n + 1)) (n + 1) hbn (by omega)).trans
        (congrArg (Seg (n + 1) b).toFun (Fin.ext (by dsimp; omega)))).trans (hSeg_conn n b).symm
  · dsimp only; rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, heq⟩
    dsimp [R] at heq
    have hcross : ∀ {a₁ a₂ : Fin (d + 1)} {u₁ u₂ : ℕ},
        a₁ ≠ a₂ → blockOf a₁ u₁ < blockOf a₂ u₂ →
        (Seg (blockOf a₁ u₁) a₁).toFun ⟨u₁ - cumLen a₁ (blockOf a₁ u₁), hidx_lt a₁ u₁⟩ ≠
        (Seg (blockOf a₂ u₂) a₂).toFun ⟨u₂ - cumLen a₂ (blockOf a₂ u₂), hidx_lt a₂ u₂⟩ := by
      intro a₁ a₂ u₁ u₂ hne_a hlt_m
      by_cases hlast : (⟨u₁ - cumLen a₁ (blockOf a₁ u₁), hidx_lt a₁ u₁⟩ :
          Fin ((Seg (blockOf a₁ u₁) a₁).len + 1)) = Fin.last (Seg (blockOf a₁ u₁) a₁).len
      · rw [hlast]; exact hSeg_end_ne _ _ hlt_m a₁ a₂ _ fun _ h ↦ (hne_a h).elim
      · exact hSeg_sep _ _ hlt_m a₁ a₂ _ _ hlast
    rcases lt_trichotomy (blockOf b₁ t₁) (blockOf b₂ t₂) with hlt | heqm | hgt
    · exact hcross hne hlt heq.symm
    · have hmem1 : (Seg (blockOf b₁ t₁) b₁).toFun
          ⟨t₁ - cumLen b₁ (blockOf b₁ t₁), hidx_lt b₁ t₁⟩ ∈
          (Seg (blockOf b₁ t₁) b₁).toSubgraph.verts := ⟨_, rfl⟩
      have hmem2 : (Seg (blockOf b₂ t₂) b₂).toFun
          ⟨t₂ - cumLen b₂ (blockOf b₂ t₂), hidx_lt b₂ t₂⟩ ∈
          (Seg (blockOf b₂ t₂) b₂).toSubgraph.verts := ⟨_, rfl⟩
      rw [heq, ← heqm] at hmem2
      exact Set.disjoint_left.mp (hSeg_disj (blockOf b₁ t₁) hne) hmem1 hmem2
    · exact hcross hne.symm hgt heq

/-- Leapfrogging separation lemma: if `1 ≤ ω.inDegree < ⊤`, then some finite vertex set separates
`weakDominatingVertices ω` from `{ω}`. -/
lemma exists_finite_separatesSetFromEnds_weakDom {D : Digraph V} {ω : D.End}
    (hω_pos : 1 ≤ ω.inDegree) (hω_lt_top : ω.inDegree < ⊤) :
    ∃ S_w : Set V, S_w.Finite ∧ SeparatesSetFromEnds D (weakDominatingVertices ω) {ω} S_w := by
  classical
  by_cases hW_fin : (weakDominatingVertices ω).Finite
  · refine ⟨weakDominatingVertices ω, hW_fin, fun ω' hω' R hR ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hω'; subst hω'
    obtain ⟨x, hx⟩ := hR.1.verts_infinite.nonempty
    refine ⟨x, hx, fun P hP ↦ ?_⟩
    rcases hP with ⟨p, rfl, _, hpe, _⟩; exact ⟨p.endVertex, ⟨Fin.last p.len, rfl⟩, hpe⟩
  · have hW_inf : (weakDominatingVertices ω).Infinite := hW_fin
    obtain ⟨d, hd_eq⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hω_lt_top)
    obtain ⟨R₀, hR₀⟩ := exists_ray_of_one_le_inDegree hω_pos
    let r₀ := (paramRayEquiv D).symm ⟨R₀, hR₀.1⟩
    have hr₀_eq : r₀.toSubgraph = R₀ :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R₀, hR₀.1⟩)
    have hr₀_mem : r₀.toSubgraph ∈ ω.rays := hr₀_eq.symm ▸ hR₀
    by_contra hno_sep; push Not at hno_sep
    obtain ⟨W₀, hW₀_sub, hW₀_card⟩ := hW_inf.exists_subset_card_eq (d + 1)
    let e₀ := (W₀.equivFinOfCardEq hW₀_card).symm
    let nextOf (n : ℕ) (st : StageState (weakDominatingVertices ω) d) :
        StagePrefix d n r₀ (weakDominatingVertices ω) st.w st.used (d + 1) :=
      Classical.choice (exists_next_stage r₀ hr₀_mem hno_sep n st.w st.hw_dom st.hw_inj
        st.used st.hw_used)
    let stageSeq : ℕ → StageState (weakDominatingVertices ω) d :=
      Nat.rec ⟨fun b ↦ (e₀ b).1, W₀, fun b ↦ hW₀_sub (e₀ b).2,
          fun _ _ h ↦ e₀.injective (Subtype.ext h), fun b ↦ (e₀ b).2⟩ fun n st ↦
        let nx := nextOf n st
        ⟨fun b ↦ (nx.seg b b.2).endVertex, nx.used, fun b ↦ (nx.hprop b b.2).2.2.1,
          fun b₁ b₂ heq ↦ by
            dsimp only at heq; by_contra hne
            exact Set.disjoint_left.mp (nx.hdisj b₁ b₁.2 b₂ b₂.2 hne)
              ⟨Fin.last _, rfl⟩ ⟨Fin.last _, heq.symm⟩,
          fun b ↦ Finset.mem_coe.mp ((nx.hprop b b.2).1 ⟨Fin.last _, rfl⟩)⟩
    let stepAt (n : ℕ) := nextOf n (stageSeq n)
    let Seg (n : ℕ) (b : Fin (d + 1)) : ParamDipath D := (stepAt n).seg b b.2
    let t_hit (n : ℕ) (b : Fin (d + 1)) : ℕ := (stepAt n).t_hit b b.2
    have hseg_p (n : ℕ) (b : Fin (d + 1)) := (stepAt n).hprop b b.2
    have hused_mono : ∀ {a b : ℕ}, a ≤ b → (stageSeq a).used ⊆ (stageSeq b).used := fun h ↦ by
      obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le h
      exact Nat.rec (Finset.Subset.refl _) (fun s ih ↦ ih.trans (stepAt (_ + s)).hused) δ
    have hinter_stage : ∀ (n₁ n₂ : ℕ) (hlt : n₁ < n₂) (b₁ b₂ : Fin (d + 1))
        (i₁ : Fin ((Seg n₁ b₁).len + 1)) (i₂ : Fin ((Seg n₂ b₂).len + 1)),
        (Seg n₁ b₁).toFun i₁ = (Seg n₂ b₂).toFun i₂ →
        i₂ = 0 ∧ n₁ + 1 = n₂ ∧ b₁ = b₂ ∧ i₁ = Fin.last (Seg n₁ b₁).len := by
      intro n₁ n₂ hlt b₁ b₂ i₁ i₂ heq
      have hmem_used : (Seg n₂ b₂).toFun i₂ ∈ ((stageSeq n₂).used : Set V) := by
        rw [← heq]; exact hused_mono (Nat.succ_le_of_lt hlt) ((hseg_p n₁ b₁).1 ⟨i₁, rfl⟩)
      have hi₂ : i₂ = 0 := by
        by_contra hne; exact (hseg_p n₂ b₂).2.2.2.2.2 i₂ hne hmem_used
      subst hi₂
      rcases n₂ with _ | k
      · omega
      · have hw_eq : (Seg n₁ b₁).toFun i₁ = (Seg k b₂).endVertex :=
          heq.trans (hseg_p (k + 1) b₂).2.1
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt_k | rfl
        · have hmem_k : (Seg k b₂).endVertex ∈ ((stageSeq k).used : Set V) := hw_eq ▸
            hused_mono (Nat.succ_le_of_lt hlt_k) ((hseg_p n₁ b₁).1 ⟨i₁, rfl⟩)
          have hpos := (hseg_p k b₂).2.2.2.1
          exact ((hseg_p k b₂).2.2.2.2.2 (Fin.last _)
            (Fin.ne_of_val_ne (by dsimp [Fin.last]; omega)) hmem_k).elim
        · have hbe : b₁ = b₂ := by
            by_contra hne
            exact Set.disjoint_left.mp ((stepAt n₁).hdisj b₁ b₁.2 b₂ b₂.2 hne)
              ⟨i₁, rfl⟩ (hw_eq ▸ ⟨Fin.last _, rfl⟩)
          subst hbe; exact ⟨rfl, rfl, rfl, (Seg n₁ b₁).injective' hw_eq⟩
    obtain ⟨Q, hQ_sub, hQ_disj⟩ := glue_segments_to_rays Seg
      (fun n b ↦ ((hseg_p (n + 1) b).2.1).symm)
      (fun n b₁ b₂ hne ↦ (stepAt n).hdisj b₁ b₁.2 b₂ b₂.2 hne)
      (fun n₁ n₂ hlt b₁ b₂ i₁ i₂ hi₁ heq ↦ hi₁ (hinter_stage n₁ n₂ hlt b₁ b₂ i₁ i₂ heq).2.2.2)
      (fun n b ↦ (hseg_p n b).2.2.2.1)
      (fun n₁ n₂ hlt b₁ b₂ i₂ hcond heq ↦ by
        obtain ⟨rfl, rfl, rfl, _⟩ := hinter_stage n₁ n₂ hlt b₁ b₂ _ i₂ heq
        exact hcond rfl rfl rfl)
    have hQ_mem : ∀ b : Fin (d + 1), (Q b).toSubgraph ∈ ω.rays := fun b ↦ by
      have hinf : ((Q b).toSubgraph.verts ∩ r₀.toSubgraph.verts).Infinite := fun hfin ↦ by
        obtain ⟨m_bd, _, hm_bd⟩ := exists_paramRay_index_gt_finite r₀ _ hfin 0
        have hth := (hseg_p m_bd b).2.2.2.2.1; have hle_t : m_bd + 1 ≤ t_hit m_bd b := hth.1
        have hlt := hm_bd (t_hit m_bd b) ⟨hQ_sub b m_bd hth.2, ⟨t_hit m_bd b, rfl⟩⟩; omega
      exact mem_rays_of_rayEquiv hr₀_mem (Q b).isRay_toSubgraph
        ⟨RayDominates.of_infinite_inter (by rwa [Set.inter_comm]),
          RayDominates.of_infinite_inter hinf⟩
    let ℱ : Set (Subgraph D) := Set.range fun b : Fin (d + 1) ↦ (Q b).toSubgraph
    have hinj_Q : Function.Injective (fun b : Fin (d + 1) ↦ (Q b).toSubgraph) := by
      intro b₁ b₂ hab; dsimp only at hab; by_contra hne
      have hdisj := (Subgraph.vertexDisjoint_def _ _).mp (hQ_disj hne)
      rw [hab] at hdisj
      exact (Set.range_nonempty (Q b₂)).ne_empty (_root_.disjoint_self.mp hdisj)
    have hle : ((d + 1 : ℕ) : ℕ∞) ≤ ω.inDegree := by
      rw [← (by rw [hinj_Q.encard_range]; simp : ℱ.encard = ((d + 1 : ℕ) : ℕ∞))]
      refine le_trans (le_iSup (fun _ : ℱ.Pairwise Subgraph.VertexDisjoint ↦ ℱ.encard) ?_)
        (le_iSup₂ (f := fun (G : Set (Subgraph D)) (_ : G ⊆ ω.rays) ↦
          ⨆ (_ : G.Pairwise Subgraph.VertexDisjoint), G.encard) ℱ
          (by rintro _ ⟨b, rfl⟩; exact hQ_mem b))
      rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ hne
      exact hQ_disj fun h ↦ hne (congrArg (fun x : Fin (d + 1) ↦ (Q x).toSubgraph) h)
    rw [← hd_eq] at hle
    exact Nat.not_succ_le_self d (Nat.cast_le.mp hle)

/-- A vertex in `weakDominatingVertices ω` reachable from every tail of some ray `R ∈ ω.rays`
belongs to `dominatingVertices ω`. -/
lemma mem_dom_of_weakDom_of_forall_tail_reachable {D : Digraph V} {ω : D.End}
    {R : Subgraph D} (hR : R ∈ ω.rays) {v : V} (hv : v ∈ weakDominatingVertices ω)
    (hreach : ∀ x ∈ R.verts, ∃ y ∈ (R.rayTail x).verts, ReflTransGen D.Adj y v) :
    v ∈ dominatingVertices ω := by
  rw [weakDominatingVertices_def] at hv; rw [dominatingVertices_def]
  refine ⟨hv.1, fun R' hR' ↦ ⟨hv.2 R' hR', ?_⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := (rayDominates_iff_forall_finite_reachableAvoiding D R' R).mp
    (end_rays_dominate hR' hR) ∅ Set.finite_empty
  have hab_rt : ReflTransGen D.Adj a b :=
    reflTransGen_mono_rel (fun _ _ h ↦ h.2.2) (reachableAvoiding_to_reflTransGen_deleteVertices hab)
  obtain ⟨y, hy_tail, hyv⟩ := hreach b hb.1
  let r := (paramRayEquiv D).symm ⟨R, hR.1⟩
  have hr_eq : r.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
  rcases (hr_eq.symm ▸ hb.1 : b ∈ r.toSubgraph.verts) with ⟨m_b, rfl⟩
  have hy_r : y ∈ (r.toSubgraph.rayTail (r m_b)).verts := hr_eq ▸ hy_tail
  rw [ParamRay.rayTail_eq] at hy_r; rcases hy_r with ⟨d_y, rfl⟩
  have hby_rt : ReflTransGen D.Adj (r m_b) (r (d_y + m_b)) :=
    reflTransGen_mono_rel (fun _ _ h ↦ Subgraph.adj_sub _ h)
      ((paramRay_reflTransGen_iff r m_b (d_y + m_b)).mpr (Nat.le_add_left m_b d_y))
  obtain ⟨P, hP, _⟩ := exists_abDipath_of_walk (H := (⊤ : Subgraph D)) ha.1 (Set.mem_univ a)
    (Set.mem_singleton v) ((hab_rt.trans hby_rt).trans hyv)
  exact ⟨P, hP⟩

/-- For an end `ω` with `1 ≤ ω.inDegree < ⊤`, any finite separator of `dominatingVertices ω` from
`{ω}` also separates `weakDominatingVertices ω` from `{ω}`. -/
lemma separatesSetFromEnds_weakDom_of_dom {D : Digraph V} {ω : D.End}
    (hω_pos : 1 ≤ ω.inDegree) (hω_lt_top : ω.inDegree < ⊤)
    {S : Set V} (hS : S.Finite)
    (hsep : SeparatesSetFromEnds D (dominatingVertices ω) {ω} S) :
    SeparatesSetFromEnds D (weakDominatingVertices ω) {ω} S := by
  classical
  obtain ⟨S_w, hS_w, hsep_w⟩ := exists_finite_separatesSetFromEnds_weakDom hω_pos hω_lt_top
  obtain ⟨R, hR⟩ := exists_ray_of_one_le_inDegree hω_pos
  let r := (paramRayEquiv D).symm ⟨R, hR.1⟩
  have hr_eq : r.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
  obtain ⟨x_w, hx_w, hsep_w_R⟩ := hsep_w ω (Set.mem_singleton ω) R hR
  obtain ⟨x_0, hx_0, hsep_0_R⟩ := hsep ω (Set.mem_singleton ω) R hR
  rcases (hr_eq.symm ▸ hx_w : x_w ∈ r.toSubgraph.verts) with ⟨m_w, rfl⟩
  rcases (hr_eq.symm ▸ hx_0 : x_0 ∈ r.toSubgraph.verts) with ⟨m_0, rfl⟩
  let S_bad : Set V := {s ∈ S_w | ∃ x ∈ R.verts, ∀ y ∈ (R.rayTail x).verts,
    ¬TauCeti.ReachableAvoiding D.AdjHom S y s}
  have : Fintype S_bad := (hS_w.sep _).fintype
  choose x_of hx_of_R hx_of_no using fun s : S_bad ↦ s.2.2
  choose m_of hm_of using fun s : S_bad ↦ (hr_eq ▸ hx_of_R s : x_of s ∈ r.toSubgraph.verts)
  let m₁ : ℕ := max (max m_w m_0) (Finset.univ.sup m_of)
  refine separatesSetFromEnds_of_separatesVertices_ray hR
    (hr_eq ▸ ⟨m₁, rfl⟩ : r m₁ ∈ R.verts) hS fun P hP ↦ ?_
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hempty
  rcases hP with ⟨p, rfl, hps, hpe, _⟩
  have hsub_w : (R.rayTail (r m₁)).verts ⊆ (R.rayTail (r m_w)).verts := by
    rw [← hr_eq]; exact paramRay_rayTail_mono r (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨P_w, hPw_ab, hPw_le⟩ := exists_abDipath_of_walk (H := p.toSubgraph)
    (hsub_w hps) ⟨0, rfl⟩ hpe (paramDipath_reflTransGen_sub p (Fin.zero_le _))
  obtain ⟨s, hs_Pw, hs_Sw⟩ := hsep_w_R P_w hPw_ab
  rcases hPw_le.1 hs_Pw with ⟨i_s, his⟩
  have hs_not_bad : s ∉ S_bad := fun hs_bad ↦ by
    have hsub_s : (R.rayTail (r m₁)).verts ⊆ (R.rayTail (x_of ⟨s, hs_bad⟩)).verts := by
      rw [← hm_of ⟨s, hs_bad⟩, ← hr_eq]
      exact paramRay_rayTail_mono r
        (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_max_right _ _))
    have hreach_ps : TauCeti.ReachableAvoiding D.AdjHom S p.startVertex s := by
      rw [← his]; exact reflTransGen_sub_reachableAvoiding hempty ⟨0, rfl⟩
        (paramDipath_reflTransGen_sub p (Fin.zero_le i_s))
    exact hx_of_no ⟨s, hs_bad⟩ p.startVertex (hsub_s hps) hreach_ps
  have hs_reach_all : ∀ x ∈ R.verts, ∃ y ∈ (R.rayTail x).verts, ReflTransGen D.Adj y s := by
    intro x hx
    have hnot : ¬∀ y ∈ (R.rayTail x).verts, ¬TauCeti.ReachableAvoiding D.AdjHom S y s :=
      fun h ↦ hs_not_bad ⟨hs_Sw, x, hx, h⟩
    push Not at hnot; obtain ⟨y, hy_tail, hys⟩ := hnot
    exact ⟨y, hy_tail, reflTransGen_mono_rel (fun _ _ h ↦ h.2.2)
      (reachableAvoiding_to_reflTransGen_deleteVertices hys)⟩
  have hsw_rt : ReflTransGen D.Adj s p.endVertex := by
    rw [← his]; exact reflTransGen_mono_rel (fun _ _ h ↦ p.toSubgraph.adj_sub h)
      (paramDipath_reflTransGen_sub p (Fin.le_last i_s))
  have hw_dom : p.endVertex ∈ dominatingVertices ω :=
    mem_dom_of_weakDom_of_forall_tail_reachable hR hpe fun x hx ↦
      let ⟨y, hy_tail, hys⟩ := hs_reach_all x hx; ⟨y, hy_tail, hys.trans hsw_rt⟩
  have hsub_0 : (R.rayTail (r m₁)).verts ⊆ (R.rayTail (r m_0)).verts := by
    rw [← hr_eq]; exact paramRay_rayTail_mono r (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨P_0, hP0_ab, hP0_le⟩ := exists_abDipath_of_walk (H := p.toSubgraph)
    (hsub_0 hps) ⟨0, rfl⟩ hw_dom (paramDipath_reflTransGen_sub p (Fin.zero_le _))
  obtain ⟨s₀, hs₀_P0, hs₀_S⟩ := hsep_0_R P_0 hP0_ab
  exact Set.disjoint_left.mp hempty (hP0_le.1 hs₀_P0) hs₀_S

end DominatingEquivalence

end Papers.arxiv_2412_01514
