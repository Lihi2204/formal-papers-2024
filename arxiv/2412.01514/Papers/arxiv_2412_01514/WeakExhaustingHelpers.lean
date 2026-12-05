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

public import PaperLib.Combinatorics.Digraph.StarComb
public import Papers.arxiv_2412_01514.EndSequenceLemmas

/-!
# Helper Lemmas for Weakly Exhausting Sequences

Reusable internal constructions (ray shifting, infinite-fan transfer across rays in an end,
star-comb extraction in subgraphs, and projective-limit König selection) supporting Lemma
`\label{lem:weakExh}` of Matthias Hamann and Karl Heuer, *"An end degree for digraphs"*
(`arXiv:2412.01514v2`).
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section WeakExhaustingHelpers
variable {V : Type*}

/-- Internal auxiliary set of vertices sending an infinite fan to every ray in `ω` (used as an
intermediate stepping stone before proving equivalence of finite separators with
`dominatingVertices ω`). -/
@[expose] def weakDominatingVertices {D : Digraph V} (ω : D.End) : Set V :=
  {v | ω.rays.Nonempty ∧ ∀ R ∈ ω.rays, ∃ ℱ, IsInfiniteFan D v R.verts ℱ}

/-- Definitional unfolding of `weakDominatingVertices`. -/
lemma weakDominatingVertices_def {D : Digraph V} (ω : D.End) :
    weakDominatingVertices ω =
      {v | ω.rays.Nonempty ∧ ∀ R ∈ ω.rays, ∃ ℱ, IsInfiniteFan D v R.verts ℱ} :=
  rfl

/-- Every vertex in `dominatingVertices ω` lies in `weakDominatingVertices ω`. -/
lemma dominatingVertices_subset_weakDominatingVertices {D : Digraph V} (ω : D.End) :
    dominatingVertices ω ⊆ weakDominatingVertices ω :=
  fun _ hv ↦ ⟨hv.1, fun R hR ↦ (hv.2 R hR).1⟩

/-- Tail of a parameterized ray `r` obtained by shifting indices by `k`. -/
@[expose] def shiftParamRay {D : Digraph V} (r : ParamRay D) (k : ℕ) : ParamRay D where
  toFun n := r (k + n)
  injective' _ _ h := by have := r.injective' h; omega
  adj' n := by simpa [Nat.add_assoc] using r.adj' (k + n)

@[simp] lemma shiftParamRay_apply {D : Digraph V} (r : ParamRay D) (k n : ℕ) :
    shiftParamRay r k n = r (k + n) := rfl

lemma shiftParamRay_toSubgraph {D : Digraph V} (r : ParamRay D) (k : ℕ) :
    (shiftParamRay r k).toSubgraph = r.toSubgraph.rayTail (r k) := by
  rw [ParamRay.rayTail_eq]
  ext u v
  · simp only [ParamRay.toSubgraph_verts, Set.mem_range, shiftParamRay]
    exact ⟨by rintro ⟨n, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm n k)⟩,
      by rintro ⟨n, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm k n)⟩⟩
  · simp only [ParamRay.toSubgraph_adj, shiftParamRay]
    exact ⟨by rintro ⟨n, rfl, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm n k),
        congrArg r.toFun (by omega)⟩,
      by rintro ⟨n, rfl, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm k n),
        congrArg r.toFun (by omega)⟩⟩

lemma paramRay_avoid_step_walk {D : Digraph V} (r : ParamRay D) {S : Set V}
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hnotS : ∀ s, t₁ ≤ s → s ≤ t₂ → r s ∉ S) :
    TauCeti.ReachableAvoiding D.AdjHom S (r t₁) (r t₂) := by
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction δ with
  | zero => exact TauCeti.ReachableAvoiding.refl (hnotS t₁ le_rfl le_rfl)
  | succ s ih =>
    have h1 : ∀ u, t₁ ≤ u → u ≤ t₁ + s → r u ∉ S := fun u h1 h2 ↦ hnotS u h1 (by omega)
    have h2 : r (t₁ + s + 1) ∉ S := hnotS (t₁ + s + 1) (by omega) (by omega)
    exact (ih h1).tail ⟨r.adj' (t₁ + s)⟩ h2

lemma infiniteFan_union_rays_to_ray {D : Digraph V} {ω : D.End}
    {d : ℕ} (r : Fin d → ParamRay D)
    (hr_mem : ∀ a : Fin d, (r a).toSubgraph ∈ ω.rays)
    {v : V}
    (hfan : ∃ ℱ₀ : Set (Subgraph D),
      IsInfiniteFan D v (⋃ a : Fin d, (r a).toSubgraph.verts) ℱ₀) :
    ∀ R ∈ ω.rays, ∃ ℱ : Set (Subgraph D), IsInfiniteFan D v R.verts ℱ := by
  classical
  rw [Digraph.exists_infiniteFan_iff] at hfan
  intro R hR
  rw [Digraph.exists_infiniteFan_iff]
  intro S hS hvS
  choose k_S _ hk_S using fun a : Fin d ↦ exists_paramRay_index_gt_finite (r a) S hS 0
  let S_init_all : Set V :=
    (S ∪ ⋃ a : Fin d, ((r a).toSubgraph.rayInit (r a (k_S a))).verts) \ {v}
  have hS_init_fin : S_init_all.Finite :=
    (hS.union (Set.finite_iUnion fun a ↦ paramRay_rayInit_verts_finite (r a) (k_S a))).sdiff
  have hv_not_Sinit : v ∉ S_init_all := fun hm ↦ hm.2 rfl
  obtain ⟨y, ⟨hy_union, hyv⟩, hvy⟩ := hfan S_init_all hS_init_fin hv_not_Sinit
  rcases Set.mem_iUnion.mp hy_union with ⟨a₀, hy_ra₀⟩
  rcases hy_ra₀ with ⟨ty, rfl⟩
  have hty_gt_kS : k_S a₀ < ty := by
    by_contra hle; push Not at hle
    have hmem_in : r a₀ ty ∈ S ∪ ⋃ a : Fin d, ((r a).toSubgraph.rayInit (r a (k_S a))).verts :=
      Or.inr (Set.mem_iUnion.mpr ⟨a₀, by rw [paramRay_rayInit_verts]; exact ⟨ty, hle, rfl⟩⟩)
    rcases TauCeti.reachableAvoiding_def.mp hvy with ⟨w_vy, hw_vy⟩
    exact hw_vy (r a₀ ty) (@Quiver.Path.end_mem_vertices _ ⟨D.AdjHom⟩ _ _ w_vy) ⟨hmem_in, hyv⟩
  have hdom : RayDominates D (r a₀).toSubgraph R := end_rays_dominate (hr_mem a₀) hR
  rw [rayDominates_iff_forall_finite_reachableAvoiding] at hdom
  let S' : Set V := S ∪ ({v} ∪ ((r a₀).toSubgraph.rayInit (r a₀ ty)).verts \ {r a₀ ty})
  have hS'_fin : S'.Finite :=
    hS.union ((Set.finite_singleton v).union ((paramRay_rayInit_verts_finite (r a₀) ty).sdiff))
  obtain ⟨w, hw, z, hz, hwz⟩ := hdom S' hS'_fin
  rcases hw.1 with ⟨tw, rfl⟩
  have hty_le_tw : ty ≤ tw := by
    by_contra hlt
    apply hw.2; right; right
    refine ⟨?_, fun heq ↦ hlt (le_of_eq ((r a₀).injective' (Set.mem_singleton_iff.mp heq)).symm)⟩
    rw [paramRay_rayInit_verts]; exact ⟨tw, Nat.le_of_lt (not_le.mp hlt), rfl⟩
  have hyw_avoid : TauCeti.ReachableAvoiding D.AdjHom S (r a₀ ty) (r a₀ tw) :=
    paramRay_avoid_step_walk (r a₀) hty_le_tw fun s _ _ hm ↦
      by have := hk_S a₀ s hm; omega
  have hS_sub : S ⊆ S_init_all := fun x hx ↦ ⟨Or.inl hx, fun hxv ↦ hvS (hxv ▸ hx)⟩
  refine ⟨z, ⟨hz.1, fun hzv ↦ hz.2 (Or.inr (Or.inl hzv))⟩,
    ((hvy.mono hS_sub).trans hyw_avoid).trans (hwz.mono Set.subset_union_left)⟩

lemma ray_inter_union_maximal_rays_infinite {D : Digraph V} {ω : D.End}
    {d : ℕ} (hd_eq : ω.inDegree = d) (r : Fin d → ParamRay D)
    (hr_mem : ∀ a : Fin d, (r a).toSubgraph ∈ ω.rays)
    (hr_disj : Pairwise fun a b : Fin d ↦ (r a).toSubgraph.VertexDisjoint (r b).toSubgraph)
    {R : Subgraph D} (hR : R ∈ ω.rays) :
    (R.verts ∩ (⋃ a : Fin d, (r a).toSubgraph.verts)).Infinite := by
  by_contra hnot
  rw [Set.not_infinite] at hnot
  let r_R := (paramRayEquiv D).symm ⟨R, hR.1⟩
  have hr_R_eq : r_R.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
  obtain ⟨k, _, hk_disj⟩ := exists_paramRay_tail_disjoint_finite r_R (hr_R_eq ▸ hnot) 0
  let r_tail := shiftParamRay r_R k
  have hr_tail_eq : r_tail.toSubgraph = R.rayTail (r_R k) := by
    rw [← hr_R_eq]; exact shiftParamRay_toSubgraph r_R k
  have htail_mem : r_tail.toSubgraph ∈ ω.rays := by
    rw [hr_tail_eq, ← hr_R_eq]; exact rayTail_mem_rays (hr_R_eq.symm ▸ hR) k
  have htail_disj : ∀ a : Fin d, Disjoint r_tail.toSubgraph.verts (r a).toSubgraph.verts := by
    intro a
    rw [Set.disjoint_left]
    rintro v ⟨n, rfl⟩ hva
    apply Set.disjoint_left.mp hk_disj
    · rw [ParamRay.rayTail_eq]; exact ⟨n, congrArg r_R.toFun (Nat.add_comm n k)⟩
    · exact ⟨⟨k + n, rfl⟩, Set.mem_iUnion.mpr ⟨a, hva⟩⟩
  let ℱ : Set (Subgraph D) :=
    insert r_tail.toSubgraph (Set.range fun a : Fin d ↦ (r a).toSubgraph)
  have hℱ_sub : ℱ ⊆ ω.rays := by
    rintro H (rfl | ⟨a, rfl⟩)
    · exact htail_mem
    · exact hr_mem a
  have hℱ_pair : ℱ.Pairwise Subgraph.VertexDisjoint := by
    rintro H₁ (rfl | ⟨a, rfl⟩) H₂ (rfl | ⟨b, rfl⟩) hne
    · exact (hne rfl).elim
    · exact htail_disj b
    · exact (htail_disj a).symm
    · exact hr_disj fun hab ↦ hne (congrArg (fun x : Fin d ↦ (r x).toSubgraph) hab)
  have hnot_mem : r_tail.toSubgraph ∉ Set.range fun a : Fin d ↦ (r a).toSubgraph := by
    rintro ⟨a, ha⟩
    dsimp only at ha
    have hdisj_self := htail_disj a
    rw [← ha] at hdisj_self
    exact (Set.range_nonempty (r a)).ne_empty (_root_.disjoint_self.mp hdisj_self)
  have hinj_r : Function.Injective (fun a : Fin d ↦ (r a).toSubgraph) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    have hdisj_ab := hr_disj hne
    change (r a).toSubgraph.VertexDisjoint (r b).toSubgraph at hdisj_ab
    rw [Subgraph.vertexDisjoint_def, hab] at hdisj_ab
    exact (Set.range_nonempty (r b)).ne_empty (_root_.disjoint_self.mp hdisj_ab)
  have hcard : ℱ.encard = ((d + 1 : ℕ) : ℕ∞) := by
    rw [Set.encard_insert_of_notMem hnot_mem, hinj_r.encard_range]
    simp
  have hle : ((d + 1 : ℕ) : ℕ∞) ≤ ω.inDegree := by
    rw [← hcard]
    exact le_trans (le_iSup (fun _ : ℱ.Pairwise Subgraph.VertexDisjoint ↦ ℱ.encard) hℱ_pair)
      (le_iSup₂ (f := fun (G : Set (Subgraph D)) (_ : G ⊆ ω.rays) ↦
        ⨆ (_ : G.Pairwise Subgraph.VertexDisjoint), G.encard) ℱ hℱ_sub)
  rw [hd_eq] at hle
  exact Nat.not_succ_le_self d (Nat.cast_le.mp hle)

/-- Auxiliary step digraph for constructing `d + 1` internally disjoint dipaths from `U_set`. -/
def weakExhStepDigraph (D : Digraph V) (S : Set V) {d : ℕ}
    (r : Fin d → ParamRay D) (t_curr : Fin d → ℕ) :
    Digraph (V ⊕ (Fin d × Fin (d + 1))) where
  Adj u v :=
    let U_set : Set V := Set.range fun a : Fin d ↦ r a (t_curr a)
    match u, v with
    | .inr (a, _), .inl y => y ∉ S ∧ y ∉ U_set ∧ D.Adj (r a (t_curr a)) y
    | .inl x, .inl y => x ∉ S ∧ x ∉ U_set ∧ y ∉ S ∧ y ∉ U_set ∧ D.Adj x y
    | _, .inr _ => False

@[simp]
lemma weakExhStepDigraph_adj_inr_inl (D : Digraph V) (S : Set V) {d : ℕ}
    (r : Fin d → ParamRay D) (t_curr : Fin d → ℕ)
    (a : Fin d) (m : Fin (d + 1)) (y : V) :
    (weakExhStepDigraph D S r t_curr).Adj (.inr (a, m)) (.inl y) ↔
      y ∉ S ∧ y ∉ (Set.range fun a : Fin d ↦ r a (t_curr a)) ∧ D.Adj (r a (t_curr a)) y :=
  Iff.rfl

@[simp]
lemma weakExhStepDigraph_adj_inl_inl (D : Digraph V) (S : Set V) {d : ℕ}
    (r : Fin d → ParamRay D) (t_curr : Fin d → ℕ) (x y : V) :
    (weakExhStepDigraph D S r t_curr).Adj (.inl x) (.inl y) ↔
      x ∉ S ∧ x ∉ (Set.range fun a : Fin d ↦ r a (t_curr a)) ∧
      y ∉ S ∧ y ∉ (Set.range fun a : Fin d ↦ r a (t_curr a)) ∧ D.Adj x y :=
  Iff.rfl

lemma mem_weakDom_of_subdividedOutStar_leaves_in_rays {D : Digraph V} {ω : D.End}
    {d : ℕ} (hd_pos : 1 ≤ d) (r : Fin d → ParamRay D)
    (hr_mem : ∀ a : Fin d, (r a).toSubgraph ∈ ω.rays)
    {G : Digraph V} (hG_sub : ∀ u v, G.Adj u v → D.Adj u v)
    {H : Subgraph G}
    {c : V} {L : Set V}
    (hstar : H.IsSubdividedInfiniteOutStar c L)
    (hL_sub : L ⊆ ⋃ a : Fin d, (r a).toSubgraph.verts) :
    c ∈ weakDominatingVertices ω := by
  classical
  rw [weakDominatingVertices_def]
  refine ⟨⟨(r ⟨0, hd_pos⟩).toSubgraph, hr_mem ⟨0, hd_pos⟩⟩,
    infiniteFan_union_rays_to_ray r hr_mem ?_⟩
  rw [Digraph.exists_infiniteFan_iff]
  intro F hF hcF
  rcases hstar with ⟨hL_inf, hc_not_L, P, _, hP_ab, hP_inter⟩
  have hL_coe_inf : Infinite L := Set.infinite_coe_iff.mpr hL_inf
  have hbad_fin : {ℓ : L | ((P ℓ).verts ∩ (F \ {c})).Nonempty}.Finite := by
    have hsub : {ℓ : L | ((P ℓ).verts ∩ (F \ {c})).Nonempty} ⊆
        ⋃ f ∈ (F \ {c}), {ℓ : L | f ∈ (P ℓ).verts} := by
      rintro ℓ ⟨f, hfP, hfF⟩
      exact Set.mem_iUnion₂.mpr ⟨f, hfF, hfP⟩
    refine (hF.sdiff.biUnion fun f hfF ↦ ?_).subset hsub
    refine Set.Subsingleton.finite fun ℓ₁ h1 ℓ₂ h2 ↦ ?_
    by_contra hne
    have hinter := hP_inter hne
    have hfc : f ∈ (P ℓ₁).verts ∩ (P ℓ₂).verts := ⟨h1, h2⟩
    rw [hinter, Set.mem_singleton_iff] at hfc
    exact hfF.2 hfc
  obtain ⟨ℓ₀, hℓ₀_not_bad⟩ := ((Set.infinite_univ_iff.mpr hL_coe_inf).sdiff hbad_fin).nonempty
  have hℓ₀_empty : (P ℓ₀).verts ∩ (F \ {c}) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp hℓ₀_not_bad.2
  rcases hP_ab ℓ₀ with ⟨p₀, hp₀_eq, hp₀_s, hp₀_e, _⟩
  have hp₀s_eq : p₀.startVertex = c := Set.mem_singleton_iff.mp hp₀_s
  have hp₀e_eq : p₀.endVertex = ℓ₀.1 := Set.mem_singleton_iff.mp hp₀_e
  have hp₀_avoid_F : ∀ i : Fin (p₀.len + 1), p₀.toFun i ∉ F := by
    intro i hiF
    by_cases hic : p₀.toFun i = c
    · exact hcF (hic ▸ hiF)
    · have hm : p₀.toFun i ∈ (P ℓ₀).verts ∩ (F \ {c}) :=
        ⟨hp₀_eq ▸ ⟨i, rfl⟩, hiF, hic⟩
      rw [hℓ₀_empty] at hm
      exact hm
  have hc_to_ℓ₀ : TauCeti.ReachableAvoiding D.AdjHom F c ℓ₀.1 := by
    rw [← hp₀s_eq, ← hp₀e_eq]
    have hstep : ∀ (a b : Fin (p₀.len + 1)), a ≤ b →
        TauCeti.ReachableAvoiding D.AdjHom F (p₀.toFun a) (p₀.toFun b) := by
      intro a b hab
      obtain ⟨δ, hd⟩ := Nat.exists_eq_add_of_le (show a.1 ≤ b.1 from hab)
      induction δ generalizing b with
      | zero =>
        have heq : a = b := Fin.ext (by omega); subst heq
        exact TauCeti.ReachableAvoiding.refl (hp₀_avoid_F a)
      | succ s ih =>
        let prev : Fin (p₀.len + 1) := ⟨a.1 + s, by omega⟩
        have hadj_D : D.Adj (p₀.toFun prev) (p₀.toFun b) := by
          have h := p₀.adj' ⟨a.1 + s, by omega⟩
          have hb_eq : (⟨a.1 + s, by omega⟩ : Fin p₀.len).succ = b := Fin.ext (by dsimp; omega)
          rw [hb_eq] at h
          exact hG_sub _ _ h
        exact (ih prev (by change a.1 ≤ a.1 + s; omega) rfl).tail ⟨hadj_D⟩ (hp₀_avoid_F b)
    exact hstep 0 (Fin.last p₀.len) (Fin.zero_le _)
  exact ⟨ℓ₀.1, ⟨hL_sub ℓ₀.2, fun hlc ↦ hc_not_L (hlc ▸ ℓ₀.2)⟩, hc_to_ℓ₀⟩

lemma exists_ray_in_end_of_infinite_reach_subgraph {D : Digraph V} {ω : D.End}
    {d : ℕ} (hd_pos : 1 ≤ d) (r : Fin d → ParamRay D)
    (hr_mem : ∀ a : Fin d, (r a).toSubgraph ∈ ω.rays)
    {S : Set V} (_hS_fin : S.Finite) (hr_notS : ∀ a : Fin d, ∀ n : ℕ, r a n ∉ S)
    (hS_sep_ends : ∀ (a : Fin d) (η : D.End), η ∈ strictlyDominatedRayEnds ω →
      ∀ P ∈ η.rays, (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (r a).toSubgraph.verts) →
      (P.verts ∩ S).Nonempty)
    (hS_sep_dom : ∀ a : Fin d,
      SeparatesVertices D (r a).toSubgraph.verts (weakDominatingVertices ω) S)
    {H : Subgraph (Subgraph.deleteVertices D S).spanningCoe}
    {v₀ : V}
    (hv₀_from_rays : ∃ a : Fin d,
      ReflTransGen (Subgraph.deleteVertices D S).Adj (r a 0) v₀)
    (hH_reach_all : ∀ x ∈ H.verts, ReflTransGen H.Adj v₀ x)
    {U : Set V} (hU_inf : U.Infinite)
    (hU_sub : U ⊆ ⋃ a : Fin d, (r a).toSubgraph.verts)
    (hU_reach : ∀ u ∈ U, ReflTransGen H.Adj v₀ u) :
    ∃ R : ParamRay D, R.toSubgraph.verts ⊆ H.verts ∧
      (∀ ⦃u v⦄, R.toSubgraph.Adj u v → H.Adj u v) ∧
      R.toSubgraph ∈ ω.rays := by
  classical
  have hU_walk : ∀ u ∈ U, Nonempty (TauCeti.ArrowWalk H.spanningCoe.AdjHom v₀ u) :=
    fun u hu ↦ Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hU_reach u hu)
  rcases Digraph.exists_outComb_or_subdividedOutStar H.spanningCoe hU_inf hU_walk with
    ⟨C, T, hTU, hC⟩ | ⟨H_star, c, L, hLU, hstar⟩
  · rcases hC with ⟨_, hT_inf, R_sp, P_t, _, hR_ray, _, _, _, hP_ab, hP_disj⟩
    let r_sp_H : ParamRay H.spanningCoe := (paramRayEquiv H.spanningCoe).symm ⟨R_sp, hR_ray⟩
    let r_sp : ParamRay D :=
      { toFun := r_sp_H.toFun,
        injective' := r_sp_H.injective',
        adj' := fun n ↦ (H.adj_sub (r_sp_H.adj' n)).2.2 }
    have hr_sp_eq : r_sp.toSubgraph.verts = R_sp.verts :=
      congrArg (fun x : {G : Subgraph H.spanningCoe // G.IsRay} ↦ x.1.verts)
        ((paramRayEquiv H.spanningCoe).apply_symm_apply ⟨R_sp, hR_ray⟩)
    have hr_sp_sub_H : r_sp.toSubgraph.verts ⊆ H.verts := by
      rintro _ ⟨n, rfl⟩
      exact (H.adj_verts (r_sp_H.adj' n)).1
    have hr_sp_adj_H : ∀ ⦃u v⦄, r_sp.toSubgraph.Adj u v → H.Adj u v := by
      rintro _ _ ⟨n, rfl, rfl⟩
      exact r_sp_H.adj' n
    have hr_sp_notS : ∀ n, r_sp n ∉ S := fun n ↦
      (H.adj_sub (r_sp_H.adj' n)).1
    have hex_a : ∃ a₀ : Fin d, (T ∩ (r a₀).toSubgraph.verts).Infinite := by
      by_contra hall; push Not at hall
      have hunion : T = ⋃ a : Fin d, T ∩ (r a).toSubgraph.verts := by
        ext z; simp only [Set.mem_iUnion, Set.mem_inter_iff]
        refine ⟨fun hz ↦ ?_, fun ⟨a, hz, _⟩ ↦ hz⟩
        rcases Set.mem_iUnion.mp (hU_sub (hTU hz)) with ⟨a, hza⟩
        exact ⟨a, hz, hza⟩
      rw [hunion] at hT_inf
      exact hT_inf (Set.finite_iUnion hall)
    obtain ⟨a₀, hTa₀_inf⟩ := hex_a
    have hdom : RayDominates D r_sp.toSubgraph (r a₀).toSubgraph := by
      rw [rayDominates_iff_not_finite_separator]
      intro F hF_fin hF_sep
      let T₀ := T ∩ (r a₀).toSubgraph.verts
      have hT_coe_inf : Infinite T₀ := Set.infinite_coe_iff.mpr hTa₀_inf
      have hbad_fin : {t : T₀ | ((P_t ⟨t.1, t.2.1⟩).verts ∩ F).Nonempty}.Finite := by
        have hsub : {t : T₀ | ((P_t ⟨t.1, t.2.1⟩).verts ∩ F).Nonempty} ⊆
            ⋃ f ∈ F, {t : T₀ | f ∈ (P_t ⟨t.1, t.2.1⟩).verts} := by
          rintro t ⟨f, hfP, hfF⟩
          exact Set.mem_iUnion₂.mpr ⟨f, hfF, hfP⟩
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
          adj' := fun i ↦ (H.adj_sub (p₀.adj' i)).2.2 }
      have hp₀_rt : ReflTransGen D.Adj liftP.startVertex liftP.endVertex := by
        have hall : ∀ (n : ℕ) (hn : n < liftP.len + 1),
            ReflTransGen D.Adj (liftP.toFun 0) (liftP.toFun ⟨n, hn⟩) := by
          intro n; induction n with
          | zero => intro _; exact .refl
          | succ s ih =>
            intro hs
            exact (ih (Nat.lt_of_succ_lt hs)).tail (liftP.adj' ⟨s, Nat.lt_of_succ_lt_succ hs⟩)
        exact hall liftP.len (Nat.lt_succ_self _)
      obtain ⟨liftP', hlift'_ab, hlift'_le⟩ := exists_abDipath_of_walk (H := liftP.toSubgraph)
        (A := r_sp.toSubgraph.verts) (B := (r a₀).toSubgraph.verts)
        (hr_sp_eq ▸ hp₀_s) ⟨0, rfl⟩ ((Set.mem_singleton_iff.mp hp₀_e) ▸ t₀.2.2)
        (reflTransGen_mono_rel (fun _ _ h ↦ h) (by
          have hall : ∀ (n : ℕ) (hn : n < liftP.len + 1),
              ReflTransGen liftP.toSubgraph.Adj (liftP.toFun 0) (liftP.toFun ⟨n, hn⟩) := by
            intro n; induction n with
            | zero => intro _; exact .refl
            | succ s ih =>
              intro hs
              exact (ih (Nat.lt_of_succ_lt hs)).tail ⟨⟨s, Nat.lt_of_succ_lt_succ hs⟩, rfl, rfl⟩
          exact hall liftP.len (Nat.lt_succ_self _)))
      obtain ⟨f, hfP', hfF⟩ := hF_sep liftP' hlift'_ab
      have hfP : f ∈ (P_t ⟨t₀.1, t₀.2.1⟩).verts := by
        rw [← hp₀_eq]; exact hlift'_le.1 hfP'
      have hm_inter : f ∈ (P_t ⟨t₀.1, t₀.2.1⟩).verts ∩ F := ⟨hfP, hfF⟩
      rw [ht₀_empty] at hm_inter
      exact hm_inter
    let η : D.End := End.mk r_sp.toSubgraph (.inl r_sp.isRay_toSubgraph)
    have hη_mem : r_sp.toSubgraph ∈ η.rays :=
      ⟨r_sp.isRay_toSubgraph, .inl r_sp.isRay_toSubgraph, rfl⟩
    have hη_le : η ≤ ω := by
      rcases hr_mem a₀ with ⟨_, _, hmk_a₀⟩
      rw [← hmk_a₀]
      exact (End.mk_le_mk_iff _ _).mpr hdom
    by_cases hη_eq : η = ω
    · refine ⟨r_sp, hr_sp_sub_H, hr_sp_adj_H, ?_⟩
      rw [← hη_eq]; exact hη_mem
    · exfalso
      have hη_strict : η ∈ strictlyDominatedRayEnds ω :=
        ⟨lt_of_le_of_ne hη_le hη_eq, by
          have h1 : ({r_sp.toSubgraph} : Set (Subgraph D)).encard ≤ η.inDegree :=
            le_trans (le_iSup (fun _ : ({r_sp.toSubgraph} : Set (Subgraph D)).Pairwise
              Subgraph.VertexDisjoint ↦ ({r_sp.toSubgraph} : Set (Subgraph D)).encard)
              (Set.pairwise_singleton _ _))
              (le_iSup₂ (f := fun (G : Set (Subgraph D)) (_ : G ⊆ η.rays) ↦
                ⨆ (_ : G.Pairwise Subgraph.VertexDisjoint), G.encard)
                {r_sp.toSubgraph} (Set.singleton_subset_iff.mpr hη_mem))
          simpa using h1⟩
      obtain ⟨a₁, ha₁_walk⟩ := hv₀_from_rays
      have hv₀_rsp : v₀ ∈ r_sp.toSubgraph.verts := by
        rw [hr_sp_eq]; exact ‹v₀ ∈ R_sp.verts›
      obtain ⟨q, _, hq0, hq_sub, hq_end⟩ := exists_ray_starting_at_of_walk_to_ray
        (H := Subgraph.deleteVertices D S)
        (hr_notS a₁ 0) ha₁_walk r_sp hv₀_rsp
      have hq_mem_η : q.toSubgraph ∈ η.rays :=
        ⟨q.isRay_toSubgraph, .inl q.isRay_toSubgraph, hq_end⟩
      have hq0_in : q.toSubgraph.inNeighborSet (r a₁ 0) = ∅ := by
        rw [← hq0]; exact ((isRay_startVertex_iff q (q 0)).mpr rfl).2
      obtain ⟨s, hs_q, hs_S⟩ := hS_sep_ends a₁ η hη_strict q.toSubgraph hq_mem_η
        ⟨r a₁ 0, ⟨0, hq0⟩, hq0_in, ⟨0, rfl⟩⟩
      rcases hq_sub hs_q with hdel | htail
      · exact hdel hs_S
      · rcases (r_sp.toSubgraph.rayTail_le _).1 htail with ⟨n, rfl⟩
        exact hr_sp_notS n hs_S
  · exfalso
    have hc_dom : c ∈ weakDominatingVertices ω :=
      mem_weakDom_of_subdividedOutStar_leaves_in_rays (G := H.spanningCoe)
        hd_pos r hr_mem (fun _ _ h ↦ (H.adj_sub h).2.2) (H := H_star)
        hstar (hLU.trans hU_sub)
    obtain ⟨a₀, ha₀v⟩ := hv₀_from_rays
    have hcH : c ∈ H.verts := by
      rcases hstar with ⟨hL_inf, hc_not_L, P, hP_sup, hP_ab, _⟩
      have hL_coe : Infinite L := Set.infinite_coe_iff.mpr hL_inf
      obtain ⟨ℓ⟩ := hL_coe.nonempty
      rcases hP_ab ℓ with ⟨p, hp_eq, hp_s, hp_e, _⟩
      have hps : p.startVertex = c := Set.mem_singleton_iff.mp hp_s
      have hpe : p.endVertex = ℓ.1 := Set.mem_singleton_iff.mp hp_e
      have hp_pos : 0 < p.len := by
        by_contra h0; have hlen0 : p.len = 0 := Nat.eq_zero_of_not_pos h0
        have heq_se : p.startVertex = p.endVertex :=
          congrArg p.toFun (Fin.ext (show (0 : ℕ) = p.len by omega))
        exact hc_not_L ((hps.symm.trans (heq_se.trans hpe)) ▸ ℓ.2)
      have hadj0_p : p.toSubgraph.Adj (p.toFun (⟨0, hp_pos⟩ : Fin p.len).castSucc)
          (p.toFun (⟨0, hp_pos⟩ : Fin p.len).succ) := ⟨⟨0, hp_pos⟩, rfl, rfl⟩
      rw [hp_eq] at hadj0_p
      have hle_ℓ : P ℓ ≤ H_star := hP_sup ▸ le_iSup P ℓ
      exact hps ▸ (H.adj_verts (H_star.adj_sub (hle_ℓ.2 hadj0_p))).1
    have hvc : ReflTransGen (Subgraph.deleteVertices D S).Adj v₀ c :=
      reflTransGen_mono_rel (fun _ _ h ↦ H.adj_sub h) (hH_reach_all c hcH)
    have ha₀c : ReflTransGen (Subgraph.deleteVertices D S).Adj (r a₀ 0) c :=
      ha₀v.trans hvc
    obtain ⟨P_dom, hP_dom_ab, hP_dom_le⟩ := exists_abDipath_of_walk
      (H := Subgraph.deleteVertices D S)
      (A := (r a₀).toSubgraph.verts) (B := weakDominatingVertices ω)
      ⟨0, rfl⟩ (hr_notS a₀ 0) hc_dom ha₀c
    obtain ⟨s, hsP, hsS⟩ := hS_sep_dom a₀ P_dom hP_dom_ab
    exact (hP_dom_le.1 hsP) hsS

lemma exists_seq_of_finite_nonempty_proj {α : ℕ → Type*}
    [∀ L, Finite (α L)] [∀ L, Nonempty (α L)]
    (π : ∀ L, α (L + 1) → α L) :
    ∃ x : ∀ L, α L, ∀ L, π L (x (L + 1)) = x L := by
  classical
  let proj : ∀ (m δ : ℕ), α (m + δ) → α m := fun m δ ↦
    Nat.rec id (fun s ih y ↦ ih (π (m + s) y)) δ
  have pi_cast : ∀ {L₁ L₂ : ℕ} (h : L₁ = L₂) (w : α (L₁ + 1)),
      h ▸ π L₁ w = π L₂ ((congrArg (· + 1) h) ▸ w) := by
    intro L₁ L₂ h w; subst h; rfl
  have proj_cast : ∀ {m δ₁ δ₂ : ℕ} (h : δ₁ = δ₂) (w : α (m + δ₁)),
      proj m δ₁ w = proj m δ₂ ((congrArg (m + ·) h) ▸ w) := by
    intro m δ₁ δ₂ h w; subst h; rfl
  have hproj_trans : ∀ (a δ₁ δ₂ : ℕ) (z : α (a + δ₁ + δ₂)),
      proj a δ₁ (proj (a + δ₁) δ₂ z) =
      proj a (δ₁ + δ₂) ((Nat.add_assoc a δ₁ δ₂) ▸ z) := by
    intro a δ₁ δ₂
    induction δ₂ with
    | zero => intro z; rfl
    | succ s ih =>
      intro z
      change proj a δ₁ (proj (a + δ₁) s (π (a + δ₁ + s) z)) =
        proj a (δ₁ + s) (π (a + (δ₁ + s)) ((Nat.add_assoc a δ₁ (s + 1)) ▸ z))
      rw [ih (π (a + δ₁ + s) z), pi_cast (Nat.add_assoc a δ₁ s) z]
  let Good (L : ℕ) (x : α L) : Prop :=
    ∀ δ : ℕ, ∃ y : α (L + δ), proj L δ y = x
  have hGood0 : ∃ x₀ : α 0, Good 0 x₀ := by
    refine Classical.not_not.mp fun hall ↦ ?_
    have hall' : ∀ x₀ : α 0, ∃ N : ℕ, ∀ y : α (0 + N), proj 0 N y ≠ x₀ := fun x₀ ↦ by
      have h : ¬ ∀ δ : ℕ, ∃ y : α (0 + δ), proj 0 δ y = x₀ := fun hg ↦ hall ⟨x₀, hg⟩
      push Not at h; exact h
    choose N hno using hall'
    have : Fintype (α 0) := Fintype.ofFinite _
    let M : ℕ := Finset.univ.sup N
    obtain ⟨y⟩ := ‹∀ L, Nonempty (α L)› (0 + M)
    let x₀ : α 0 := proj 0 M y
    have hle : N x₀ ≤ M := Finset.le_sup (Finset.mem_univ x₀)
    obtain ⟨δ, hM⟩ := Nat.exists_eq_add_of_le hle
    have h1 := hproj_trans 0 (N x₀) δ
      ((Nat.add_assoc 0 (N x₀) δ).symm ▸ ((congrArg (0 + ·) hM) ▸ y))
    have hy_cast : (Nat.add_assoc 0 (N x₀) δ) ▸
        ((Nat.add_assoc 0 (N x₀) δ).symm ▸ ((congrArg (0 + ·) hM) ▸ y)) =
        (congrArg (0 + ·) hM) ▸ y :=
      eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
    rw [hy_cast] at h1
    exact hno x₀ _ (h1.trans (proj_cast hM y).symm)
  have hGood_step : ∀ L (x : α L), Good L x → ∃ x' : α (L + 1), Good (L + 1) x' ∧ π L x' = x := by
    intro L x hx
    refine Classical.not_not.mp fun hall ↦ ?_
    have hfin : ∀ x' : {x' : α (L + 1) // π L x' = x},
        ∃ δ : ℕ, ∀ y : α (L + 1 + δ), proj (L + 1) δ y ≠ x'.1 := by
      intro x'
      have h : ¬ ∀ δ : ℕ, ∃ y : α (L + 1 + δ), proj (L + 1) δ y = x'.1 :=
        fun hg ↦ hall ⟨x'.1, hg, x'.2⟩
      push Not at h; exact h
    have : Fintype {x' : α (L + 1) // π L x' = x} := Fintype.ofFinite _
    choose D_fn hno using hfin
    let M : ℕ := Finset.univ.sup D_fn
    obtain ⟨y, hy⟩ := hx (1 + M)
    let x' : α (L + 1) := proj (L + 1) M ((Nat.add_assoc L 1 M).symm ▸ y)
    have hx'_eq : π L x' = x := by
      have h1 := hproj_trans L 1 M ((Nat.add_assoc L 1 M).symm ▸ y)
      have hy_cast : (Nat.add_assoc L 1 M) ▸ ((Nat.add_assoc L 1 M).symm ▸ y) = y :=
        eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
      rw [hy_cast] at h1
      exact h1.trans hy
    let idx : {x' : α (L + 1) // π L x' = x} := ⟨x', hx'_eq⟩
    have hle : D_fn idx ≤ M := Finset.le_sup (Finset.mem_univ idx)
    obtain ⟨δ, hM⟩ := Nat.exists_eq_add_of_le hle
    have h1 := hproj_trans (L + 1) (D_fn idx) δ
      ((Nat.add_assoc (L + 1) (D_fn idx) δ).symm ▸
        ((congrArg ((L + 1) + ·) hM) ▸ ((Nat.add_assoc L 1 M).symm ▸ y)))
    have hy''_cast : (Nat.add_assoc (L + 1) (D_fn idx) δ) ▸
        ((Nat.add_assoc (L + 1) (D_fn idx) δ).symm ▸
          ((congrArg ((L + 1) + ·) hM) ▸ ((Nat.add_assoc L 1 M).symm ▸ y))) =
        (congrArg ((L + 1) + ·) hM) ▸ ((Nat.add_assoc L 1 M).symm ▸ y) :=
      eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
    rw [hy''_cast] at h1
    exact hno idx _ (h1.trans (proj_cast hM ((Nat.add_assoc L 1 M).symm ▸ y)).symm)
  choose x₀ hx₀ using hGood0
  let step : ∀ L, {x : α L // Good L x} → {x : α (L + 1) // Good (L + 1) x} :=
    fun L p ↦ ⟨(hGood_step L p.1 p.2).choose, (hGood_step L p.1 p.2).choose_spec.1⟩
  let seq : ∀ L, {x : α L // Good L x} := Nat.rec ⟨x₀, hx₀⟩ step
  exact ⟨fun L ↦ (seq L).1, fun L ↦ (hGood_step L (seq L).1 (seq L).2).choose_spec.2⟩

/-- Concatenate two parameterized dipaths `p₁` and `p₂` meeting only at
`p₁.endVertex = p₂.startVertex`. -/
@[expose] def appendParamDipath {G : Digraph V} (p₁ p₂ : ParamDipath G)
    (hend : p₁.endVertex = p₂.startVertex)
    (hinter : p₁.toSubgraph.verts ∩ p₂.toSubgraph.verts = {p₁.endVertex}) :
    ParamDipath G where
  len := p₁.len + p₂.len
  toFun i := if h : i.1 ≤ p₁.len then p₁.toFun ⟨i.1, Nat.lt_succ_of_le h⟩
    else p₂.toFun ⟨i.1 - p₁.len, by have := i.2; omega⟩
  injective' i j hij := by
    dsimp only at hij
    by_cases hi : i.1 ≤ p₁.len <;> by_cases hj : j.1 ≤ p₁.len <;>
      simp only [hi, hj, ↓reduceDIte] at hij
    · have := congrArg Fin.val (p₁.injective' hij); exact Fin.ext (by dsimp at this; omega)
    · have hin : p₁.toFun ⟨i.1, Nat.lt_succ_of_le hi⟩ ∈ ({p₁.endVertex} : Set V) := by
        rw [← hinter]; exact ⟨⟨_, rfl⟩, ⟨_, hij.symm⟩⟩
      rw [Set.mem_singleton_iff] at hin
      have hi_eq := congrArg Fin.val (p₁.injective' hin); dsimp [Fin.last] at hi_eq
      have hj_eq := congrArg Fin.val (p₂.injective' (hij.symm.trans (hin.trans hend)))
      dsimp at hj_eq; exact Fin.ext (by omega)
    · have hin : p₁.toFun ⟨j.1, Nat.lt_succ_of_le hj⟩ ∈ ({p₁.endVertex} : Set V) := by
        rw [← hinter]; exact ⟨⟨_, rfl⟩, ⟨_, hij⟩⟩
      rw [Set.mem_singleton_iff] at hin
      have hj_eq := congrArg Fin.val (p₁.injective' hin); dsimp [Fin.last] at hj_eq
      have hi_eq := congrArg Fin.val (p₂.injective' (hij.trans (hin.trans hend)))
      dsimp at hi_eq; exact Fin.ext (by omega)
    · have := congrArg Fin.val (p₂.injective' hij); dsimp at this; exact Fin.ext (by omega)
  adj' i := by
    by_cases h1 : i.1 ≤ p₁.len
    · simp only [Fin.val_castSucc, h1, ↓reduceDIte]
      by_cases h2 : i.1 + 1 ≤ p₁.len
      · simp only [Fin.val_succ, h2, ↓reduceDIte]; exact p₁.adj' ⟨i.1, by omega⟩
      · have hi_eq : i.1 = p₁.len := by omega
        simp only [Fin.val_succ, h2, ↓reduceDIte]
        have hl : p₁.toFun ⟨i.1, Nat.lt_succ_of_le h1⟩ = p₂.toFun 0 :=
          (congrArg p₁.toFun (Fin.ext (show i.1 = p₁.len from hi_eq))).trans hend
        have hp2_pos : 0 < p₂.len := by have := i.2; omega
        have hr : (⟨i.1 + 1 - p₁.len, by have := i.2; omega⟩ : Fin (p₂.len + 1)) =
            (⟨0, hp2_pos⟩ : Fin p₂.len).succ := Fin.ext (by simp; omega)
        rw [hl, hr]; exact p₂.adj' ⟨0, hp2_pos⟩
    · have h2 : ¬(i.1 + 1 ≤ p₁.len) := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      have hstep := p₂.adj' ⟨i.1 - p₁.len, by have := i.2; omega⟩
      have hr : (⟨i.1 - p₁.len, by have := i.2; omega⟩ : Fin p₂.len).succ =
          ⟨i.1 + 1 - p₁.len, by have := i.2; omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hr] at hstep

lemma appendParamDipath_startVertex {G : Digraph V} (p₁ p₂ : ParamDipath G)
    (hend : p₁.endVertex = p₂.startVertex)
    (hinter : p₁.toSubgraph.verts ∩ p₂.toSubgraph.verts = {p₁.endVertex}) :
    (appendParamDipath p₁ p₂ hend hinter).startVertex = p₁.startVertex :=
  rfl

lemma appendParamDipath_endVertex {G : Digraph V} (p₁ p₂ : ParamDipath G)
    (hend : p₁.endVertex = p₂.startVertex)
    (hinter : p₁.toSubgraph.verts ∩ p₂.toSubgraph.verts = {p₁.endVertex}) :
    (appendParamDipath p₁ p₂ hend hinter).endVertex = p₂.endVertex := by
  change (appendParamDipath p₁ p₂ hend hinter).toFun (Fin.last _) = _
  dsimp [appendParamDipath, Fin.last]
  split_ifs with h
  · have hlen0 : p₂.len = 0 := by omega
    have hlast : (⟨p₁.len + p₂.len, by omega⟩ : Fin (p₁.len + 1)) = Fin.last p₁.len :=
      Fin.ext (by dsimp; omega)
    rw [hlast]; exact hend.trans (congrArg p₂.toFun (Fin.ext (by dsimp; omega)))
  · exact congrArg p₂.toFun (Fin.ext (by dsimp; omega))

lemma appendParamDipath_verts_sub {G : Digraph V} (p₁ p₂ : ParamDipath G)
    (hend : p₁.endVertex = p₂.startVertex)
    (hinter : p₁.toSubgraph.verts ∩ p₂.toSubgraph.verts = {p₁.endVertex}) :
    (appendParamDipath p₁ p₂ hend hinter).toSubgraph.verts ⊆
      p₁.toSubgraph.verts ∪ p₂.toSubgraph.verts := by
  rintro _ ⟨i, rfl⟩; dsimp [appendParamDipath]
  split_ifs with h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- Concatenate two pairwise vertex-disjoint dipath families `P₁` (`a → b`) and `P₂` (`b → c`)
whenever `P₁ i` and `P₂ j` are disjoint for `i ≠ j` and meet only at `b i` when `i = j`. -/
lemma concatDisjointDipathFamilies {G : Digraph V} {m : ℕ}
    {a b c : Fin m → V}
    (P₁ P₂ : Fin m → ParamDipath G)
    (hP₁_s : ∀ idx, (P₁ idx).startVertex = a idx)
    (hP₁_e : ∀ idx, (P₁ idx).endVertex = b idx)
    (hP₁_disj : Pairwise fun i j ↦ (P₁ i).toSubgraph.VertexDisjoint (P₁ j).toSubgraph)
    (hP₂_s : ∀ idx, (P₂ idx).startVertex = b idx)
    (hP₂_e : ∀ idx, (P₂ idx).endVertex = c idx)
    (hP₂_disj : Pairwise fun i j ↦ (P₂ i).toSubgraph.VertexDisjoint (P₂ j).toSubgraph)
    (hcross_ne : Pairwise fun i j ↦ Disjoint (P₁ i).toSubgraph.verts (P₂ j).toSubgraph.verts)
    (hcross_eq : ∀ idx, (P₁ idx).toSubgraph.verts ∩ (P₂ idx).toSubgraph.verts ⊆ {b idx}) :
    ∃ P : Fin m → ParamDipath G,
      (∀ idx, (P idx).startVertex = a idx) ∧
      (∀ idx, (P idx).endVertex = c idx) ∧
      (∀ idx, (P idx).toSubgraph.verts ⊆
        (P₁ idx).toSubgraph.verts ∪ (P₂ idx).toSubgraph.verts) ∧
      Pairwise fun i j ↦ (P i).toSubgraph.VertexDisjoint (P j).toSubgraph := by
  let P : Fin m → ParamDipath G := fun idx ↦
    appendParamDipath (P₁ idx) (P₂ idx) ((hP₁_e idx).trans (hP₂_s idx).symm)
      (Set.Subset.antisymm (hP₁_e idx ▸ hcross_eq idx)
        (Set.singleton_subset_iff.mpr
          ⟨⟨Fin.last _, rfl⟩, ⟨0, ((hP₁_e idx).trans (hP₂_s idx).symm).symm⟩⟩))
  refine ⟨P,
    fun idx ↦ (appendParamDipath_startVertex _ _ _ _).trans (hP₁_s idx),
    fun idx ↦ (appendParamDipath_endVertex _ _ _ _).trans (hP₂_e idx),
    fun idx ↦ appendParamDipath_verts_sub _ _ _ _,
    fun i j hne ↦ ?_⟩
  dsimp only
  rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
  intro v hvi hvj
  rcases appendParamDipath_verts_sub _ _ _ _ hvi with hv1i | hv2i <;>
    rcases appendParamDipath_verts_sub _ _ _ _ hvj with hv1j | hv2j
  · exact Set.disjoint_left.mp (hP₁_disj hne) hv1i hv1j
  · exact Set.disjoint_left.mp (hcross_ne hne) hv1i hv2j
  · exact Set.disjoint_left.mp (hcross_ne hne.symm) hv1j hv2i
  · exact Set.disjoint_left.mp (hP₂_disj hne) hv2i hv2j

end WeakExhaustingHelpers

end Papers.arxiv_2412_01514
