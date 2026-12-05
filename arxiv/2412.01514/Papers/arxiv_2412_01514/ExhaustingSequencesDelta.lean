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

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.ENat
public import Papers.arxiv_2412_01514.SequenceSeparation

/-!
# Auxiliary Partition Infimum `δ⁻(ω)` and Lower Bound on `K(ω)`

Formalization of the auxiliary partition infimum `δ⁻(ω)` and the first two inequalities
`δ⁻(ω) ≤ Δ⁻(ω)` and `δ⁻(ω) ≤ K(ω)` in the proof of Theorem `\label{thm:exhausting}`
(Section 5, lines 857–884) of Matthias Hamann and Karl Heuer, *"An end degree for digraphs"*
(`arXiv:2412.01514v2`).

## Main declarations

- `Papers.«arxiv-2412.01514».deltaInDegree` and
  `Papers.«arxiv-2412.01514».deltaInDegree_def`:
  The auxiliary partition infimum `δ⁻(ω)` over partitions `(A, B)` of `ω⁻ ∪ {ω}` with `ω ∈ B`
  and separators `S` of `A ∪ dom(ω)` from `B`.
- `Papers.«arxiv-2412.01514».deltaInDegree_le_combinedInDegree`:
  The inequality `δ⁻(ω) ≤ Δ⁻(ω)`.
- `Papers.«arxiv-2412.01514».separatesSetFromEnds_of_not_separatesEnds`,
  `Papers.«arxiv-2412.01514».separatesEnds_trans_of_not_separatesEnds_set`, and
  `Papers.«arxiv-2412.01514».not_separatesEnds_self_of_finite`:
  Separation transfer lemmas for finite separators.
- `Papers.«arxiv-2412.01514».deltaInDegree_le_exhaustingLimitInf`:
  The inequality `δ⁻(ω) ≤ K(ω)` for any end `ω` with `1 ≤ ω.inDegree`.
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section ExhaustingDelta
variable {V : Type*}

/-- Auxiliary partition infimum `δ⁻(ω)` from the proof of Theorem `\label{thm:exhausting}`:
the infimum in `ℕ∞` of `S.encard + ∑' η : B, η.1.inDegree` over subsets
`B ⊆ strictlyDominatedRayEnds ω ∪ {ω}` with `ω ∈ B` and vertex sets `S : Set V` separating
`(strictlyDominatedRayEnds ω) \ B` and `dominatingVertices ω` from `B`. -/
noncomputable def deltaInDegree {D : Digraph V} (ω : D.End) : ℕ∞ :=
  ⨅ (B : Set D.End) (_ : ω ∈ B) (_ : B ⊆ strictlyDominatedRayEnds ω ∪ {ω})
    (S : Set V) (_ : SeparatesEnds D ((strictlyDominatedRayEnds ω) \ B) B S)
    (_ : SeparatesSetFromEnds D (dominatingVertices ω) B S),
    S.encard + ∑' η : B, η.1.inDegree

/-- Definitional unfolding of `deltaInDegree`. -/
lemma deltaInDegree_def {D : Digraph V} (ω : D.End) :
    deltaInDegree ω =
      ⨅ (B : Set D.End) (_ : ω ∈ B) (_ : B ⊆ strictlyDominatedRayEnds ω ∪ {ω})
        (S : Set V) (_ : SeparatesEnds D ((strictlyDominatedRayEnds ω) \ B) B S)
        (_ : SeparatesSetFromEnds D (dominatingVertices ω) B S),
        S.encard + ∑' η : B, η.1.inDegree := by
  rfl

/-- First inequality in the proof of Theorem `\label{thm:exhausting}`: `δ⁻(ω) ≤ Δ⁻(ω)`. -/
lemma deltaInDegree_le_combinedInDegree {D : Digraph V} (ω : D.End) :
    deltaInDegree ω ≤ combinedInDegree ω := by
  rw [deltaInDegree_def, combinedInDegree_def]
  have hω_not_lt : ω ∉ strictlyDominatedRayEnds ω := fun h ↦ lt_irrefl ω h.1
  have hdiff_eq : (strictlyDominatedRayEnds ω) \ {ω} = strictlyDominatedRayEnds ω :=
    Set.sdiff_singleton_eq_self hω_not_lt
  rw [ENat.add_iInf]
  refine le_iInf fun S ↦ ?_
  rw [ENat.add_iInf]
  refine le_iInf fun ⟨hS_ends, hS_dom⟩ ↦ ?_
  refine le_trans (iInf₂_le {ω} (Set.mem_singleton ω)) ?_
  refine le_trans (iInf_le _ Set.subset_union_right) ?_
  refine le_trans (iInf₂_le S (by rw [hdiff_eq]; exact hS_ends)) ?_
  refine le_trans (iInf_le _ hS_dom) ?_
  have htsum : (∑' η : ({ω} : Set D.End), η.1.inDegree) = ω.inDegree := by
    rw [tsum_fintype]
    simp
  rw [htsum, add_comm]

private def shiftParamRayDelta {D : Digraph V} (r : ParamRay D) (k : ℕ) : ParamRay D where
  toFun n := r (k + n)
  injective' _ _ h := by have := r.injective' h; omega
  adj' n := by simpa [Nat.add_assoc] using r.adj' (k + n)

private lemma shiftParamRayDelta_toSubgraph {D : Digraph V} (r : ParamRay D) (k : ℕ) :
    (shiftParamRayDelta r k).toSubgraph = r.toSubgraph.rayTail (r k) := by
  rw [ParamRay.rayTail_eq]
  ext u v
  · simp only [ParamRay.toSubgraph_verts, Set.mem_range, shiftParamRayDelta]
    exact ⟨by rintro ⟨n, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm n k)⟩,
      by rintro ⟨n, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm k n)⟩⟩
  · simp only [ParamRay.toSubgraph_adj, shiftParamRayDelta]
    exact ⟨by rintro ⟨n, rfl, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm n k),
        congrArg r.toFun (by omega)⟩,
      by rintro ⟨n, rfl, rfl⟩; exact ⟨n, congrArg r.toFun (Nat.add_comm k n),
        congrArg r.toFun (by omega)⟩⟩

private lemma paramRay_walk_deleteVertices {D : Digraph V} (r : ParamRay D) {S : Set V}
    {a b : ℕ} (hab : a ≤ b) (hnotS : ∀ t, a ≤ t → t ≤ b → r t ∉ S) :
    ReflTransGen (Subgraph.deleteVertices D S).Adj (r a) (r b) := by
  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction δ with
  | zero => exact .refl
  | succ s ih =>
    refine (ih fun t h1 h2 ↦ hnotS t h1 (by omega)).tail
      ⟨hnotS (a + s) (by omega) (by omega), hnotS (a + s + 1) (by omega) (by omega), r.adj' (a + s)⟩

private lemma paramDipath_walk_deleteVertices {D : Digraph V} (p : ParamDipath D) {S : Set V}
    (hdisj : Disjoint p.toSubgraph.verts S) :
    ReflTransGen (Subgraph.deleteVertices D S).Adj p.startVertex p.endVertex := by
  have hall : ∀ (n : ℕ) (hn : n < p.len + 1),
      ReflTransGen (Subgraph.deleteVertices D S).Adj (p.toFun 0) (p.toFun ⟨n, hn⟩) := by
    intro n; induction n with
    | zero => intro _; exact .refl
    | succ s ih =>
      intro hs
      let idx : Fin p.len := ⟨s, Nat.lt_of_succ_lt_succ hs⟩
      exact (ih (Nat.lt_of_succ_lt hs)).tail
        ⟨Set.disjoint_left.mp hdisj ⟨idx.castSucc, rfl⟩,
         Set.disjoint_left.mp hdisj ⟨idx.succ, rfl⟩, p.adj' idx⟩
  exact hall p.len (Nat.lt_succ_self _)

private lemma rays_nonempty_of_one_le_inDegree {D : Digraph V} {ω : D.End}
    (h : 1 ≤ ω.inDegree) : ω.rays.Nonempty := by
  obtain ⟨ℱ, hℱ_sub, _, hℱ_card⟩ := inDegree_attained D ω
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hℱ_eq : ℱ = ∅ := Set.subset_empty_iff.mp (hemp ▸ hℱ_sub)
  rw [hℱ_eq, Set.encard_empty] at hℱ_card
  rw [← hℱ_card] at h
  exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) h

private lemma separatesEnds_mono_sep {D : Digraph V} {X Y : Set D.End} {S₁ S₂ : Set V}
    (hsub : S₁ ⊆ S₂) (hsep : SeparatesEnds D X Y S₁) : SeparatesEnds D X Y S₂ := by
  intro ω hω R hR
  obtain ⟨x, hxR, h⟩ := hsep ω hω R hR
  refine ⟨x, hxR, fun η hη P hP hst ↦ ?_⟩
  obtain ⟨v, hvP, hvS⟩ := h η hη P hP hst
  exact ⟨v, hvP, hsub hvS⟩

private lemma separatesSetFromEnds_mono_sep {D : Digraph V} {W : Set V} {Y : Set D.End}
    {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) (hsep : SeparatesSetFromEnds D W Y S₁) :
    SeparatesSetFromEnds D W Y S₂ := by
  intro ω hω R hR
  obtain ⟨x, hxR, h⟩ := hsep ω hω R hR
  refine ⟨x, hxR, ?_⟩
  rw [separatesVertices_def] at h ⊢
  intro P hP
  obtain ⟨v, hvP, hvS⟩ := h P hP
  exact ⟨v, hvP, hsub hvS⟩

/-- A finite vertex set `S` never separates an end `ω` (with `ω.rays.Nonempty`) from `{ω}`. -/
lemma not_separatesEnds_self_of_finite {D : Digraph V} {ω : D.End}
    (hω_ne : ω.rays.Nonempty) {S : Set V} (hS : S.Finite) :
    ¬SeparatesEnds D {ω} {ω} S := by
  intro hsep
  obtain ⟨R, hR⟩ := hω_ne
  obtain ⟨x, hxR, hx_sep⟩ := hsep ω (Set.mem_singleton ω) R hR
  let r := (paramRayEquiv D).symm ⟨R, hR.1⟩
  have hr_eq : r.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
  have hxr : x ∈ r.toSubgraph.verts := by rw [hr_eq]; exact hxR
  rcases hxr with ⟨mx, hmx⟩
  obtain ⟨mS, _, hmS⟩ := exists_paramRay_index_gt_finite r S hS 0
  let m := max mx mS
  let Q := shiftParamRayDelta r m
  have hQ_eq : Q.toSubgraph = R.rayTail (r m) := by
    rw [shiftParamRayDelta_toSubgraph, hr_eq]
  have hQ_mem : Q.toSubgraph ∈ ω.rays := by
    rw [hQ_eq, ← hr_eq]; exact rayTail_mem_rays (hr_eq.symm ▸ hR) m
  have hQ_in : Q.toSubgraph.inNeighborSet (Q 0) = ∅ :=
    ((isRay_startVertex_iff Q (Q 0)).mpr rfl).2
  have hQ_tail : Q 0 ∈ (R.rayTail x).verts := by
    rw [← hr_eq, ← hmx, ParamRay.rayTail_eq]
    exact ⟨m - mx, congrArg r.toFun (by dsimp [Q, shiftParamRayDelta]; omega)⟩
  obtain ⟨s, hsQ, hsS⟩ := hx_sep ω (Set.mem_singleton ω) Q.toSubgraph hQ_mem
    ⟨Q 0, ⟨0, rfl⟩, hQ_in, hQ_tail⟩
  rcases hsQ with ⟨n, rfl⟩
  have hlt := hmS (m + n) hsS
  omega

/-- If a finite vertex set `S` separates a vertex set `W` from `{ω}` and does not separate `{η}`
from `{ω}`, then `S` also separates `W` from `{η}`. -/
lemma separatesSetFromEnds_of_not_separatesEnds {D : Digraph V} {W S : Set V} (hS : S.Finite)
    {η ω : D.End} (hsep : SeparatesSetFromEnds D W {ω} S)
    (hnot : ¬SeparatesEnds D {η} {ω} S) :
    SeparatesSetFromEnds D W {η} S := by
  classical
  change ¬∀ ω' ∈ ({ω} : Set D.End), ∀ R ∈ ω'.rays, ∃ x ∈ R.verts,
    ∀ η' ∈ ({η} : Set D.End), ∀ P ∈ η'.rays,
      (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.rayTail x).verts) →
      (P.verts ∩ S).Nonempty at hnot
  push Not at hnot
  simp only [Set.mem_singleton_iff, exists_eq_left, ← Set.disjoint_iff_inter_eq_empty] at hnot
  obtain ⟨R, hR, hR_ex⟩ := hnot
  obtain ⟨x, hxR, hx_sep⟩ := hsep ω (Set.mem_singleton ω) R hR
  obtain ⟨Q, hQ, ⟨v₀, hv₀Q, hv₀in, hv₀tail⟩, hQ_disj⟩ := hR_ex x hxR
  let q := (paramRayEquiv D).symm ⟨Q, hQ.1⟩
  have hq_eq : q.toSubgraph = Q :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q, hQ.1⟩)
  have hv₀_q0 : v₀ = q 0 := (isRay_startVertex_iff q v₀).mp (hq_eq ▸ ⟨hv₀Q, hv₀in⟩)
  rintro _ hη_mem Q' hQ'
  rw [Set.mem_singleton_iff] at hη_mem; subst hη_mem
  let q' := (paramRayEquiv D).symm ⟨Q', hQ'.1⟩
  have hq'_eq : q'.toSubgraph = Q' :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q', hQ'.1⟩)
  have hQQ' : RayDominates D Q Q' := end_rays_dominate hQ hQ'
  rw [rayDominates_iff_forall_finite_reachableAvoiding] at hQQ'
  obtain ⟨k_q', _, hk_q'_disj⟩ := exists_paramRay_tail_disjoint_finite q' hS 0
  let S' : Set V := S ∪ (q' '' {t | t < k_q'})
  have hS'_fin : S'.Finite := hS.union ((Set.finite_lt_nat k_q').image q'.toFun)
  obtain ⟨a, ha, b, hb, hab⟩ := hQQ' S' hS'_fin
  have ha_q : a ∈ q.toSubgraph.verts := by rw [hq_eq]; exact ha.1
  rcases ha_q with ⟨ma, hma⟩
  have hb_q' : b ∈ q'.toSubgraph.verts := by rw [hq'_eq]; exact hb.1
  rcases hb_q' with ⟨mb, hmb⟩
  have hkq'_le_mb : k_q' ≤ mb := by
    by_contra hlt_k
    exact hb.2 (Or.inr ⟨mb, not_le.mp hlt_k, hmb⟩)
  refine ⟨b, hb.1, ?_⟩
  rw [separatesVertices_def]
  intro P ⟨p, hp_eq, hps, hpe, _⟩
  by_contra hnoS
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnoS
  have hp_disj : Disjoint p.toSubgraph.verts S := hp_eq.symm ▸ hnoS
  have hps_q' : p.startVertex ∈ (q'.toSubgraph.rayTail (q' mb)).verts := by
    rw [hq'_eq, hmb]; exact hps
  rw [ParamRay.rayTail_eq] at hps_q'
  rcases hps_q' with ⟨dw, hdw⟩
  have hwalk1 : ReflTransGen (Subgraph.deleteVertices D S).Adj (q 0) (q ma) :=
    paramRay_walk_deleteVertices q (Nat.zero_le ma) fun t _ _ hS_t ↦
      Set.disjoint_left.mp hQ_disj (hq_eq ▸ ⟨t, rfl⟩) hS_t
  have hwalk2 : ReflTransGen (Subgraph.deleteVertices D S).Adj (q ma) (q' mb) := by
    rw [hma, hmb]
    exact reachableAvoiding_to_reflTransGen_deleteVertices (hab.mono Set.subset_union_left)
  have hwalk3 : ReflTransGen (Subgraph.deleteVertices D S).Adj (q' mb) (q' (dw + mb)) :=
    paramRay_walk_deleteVertices q' (Nat.le_add_left mb dw) fun t ht _ hS_t ↦
      Set.disjoint_left.mp hk_q'_disj
        (by rw [ParamRay.rayTail_eq]; exact ⟨t - k_q', congrArg q'.toFun (by omega)⟩) hS_t
  have hwalk4 : ReflTransGen (Subgraph.deleteVertices D S).Adj p.startVertex p.endVertex :=
    paramDipath_walk_deleteVertices p hp_disj
  have hwalk_all : ReflTransGen (Subgraph.deleteVertices D S).Adj v₀ p.endVertex := by
    rw [hv₀_q0]
    exact ((hwalk1.trans hwalk2).trans (hdw ▸ hwalk3)).trans hwalk4
  have hv₀_del : v₀ ∈ (Subgraph.deleteVertices D S).verts :=
    fun hvS ↦ Set.disjoint_left.mp hQ_disj hv₀Q hvS
  obtain ⟨P', hP'_ab, hP'_le⟩ := exists_abDipath_of_walk
    (H := Subgraph.deleteVertices D S) hv₀tail hv₀_del hpe hwalk_all
  rw [separatesVertices_def] at hx_sep
  obtain ⟨s, hsP', hsS⟩ := hx_sep P' hP'_ab
  exact (hP'_le.1 hsP') hsS

/-- Set-valued separation transfer: if a finite vertex set `S` separates a set of ends `A` from
`{ω}` and does not separate `{η}` from `{ω}`, then `S` separates `A` from `{η}`. -/
lemma separatesEnds_trans_of_not_separatesEnds_set {D : Digraph V} {A : Set D.End} {η ω : D.End}
    {S : Set V} (hS : S.Finite) (h1 : SeparatesEnds D A {ω} S)
    (h2 : ¬SeparatesEnds D {η} {ω} S) :
    SeparatesEnds D A {η} S := by
  classical
  by_contra hnot
  change ¬∀ ω' ∈ ({ω} : Set D.End), ∀ R ∈ ω'.rays, ∃ x ∈ R.verts,
    ∀ η' ∈ ({η} : Set D.End), ∀ P ∈ η'.rays,
      (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.rayTail x).verts) →
      (P.verts ∩ S).Nonempty at h2
  change ¬∀ η' ∈ ({η} : Set D.End), ∀ R ∈ η'.rays, ∃ x ∈ R.verts,
    ∀ μ ∈ A, ∀ P ∈ μ.rays,
      (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.rayTail x).verts) →
      (P.verts ∩ S).Nonempty at hnot
  push Not at h2 hnot
  simp only [Set.mem_singleton_iff, exists_eq_left, ← Set.disjoint_iff_inter_eq_empty] at h2 hnot
  obtain ⟨R, hR, hR_ex⟩ := h2
  obtain ⟨x, hxR, hx_sep⟩ := h1 ω (Set.mem_singleton ω) R hR
  obtain ⟨Q, hQ, ⟨v₀, hv₀Q, hv₀in, hv₀tail⟩, hQ_disj⟩ := hR_ex x hxR
  obtain ⟨Q', hQ', hQ'_ex⟩ := hnot
  let q := (paramRayEquiv D).symm ⟨Q, hQ.1⟩
  have hq_eq : q.toSubgraph = Q :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q, hQ.1⟩)
  let q' := (paramRayEquiv D).symm ⟨Q', hQ'.1⟩
  have hq'_eq : q'.toSubgraph = Q' :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q', hQ'.1⟩)
  have hQQ' : RayDominates D Q Q' := end_rays_dominate hQ hQ'
  rw [rayDominates_iff_forall_finite_reachableAvoiding] at hQQ'
  obtain ⟨k_q', _, hk_q'_disj⟩ := exists_paramRay_tail_disjoint_finite q' hS 0
  let S' : Set V := S ∪ (q' '' {t | t < k_q'})
  have hS'_fin : S'.Finite := hS.union ((Set.finite_lt_nat k_q').image q'.toFun)
  obtain ⟨a, ha, b, hb, hab⟩ := hQQ' S' hS'_fin
  obtain ⟨μ, hμ_A, P, hP, ⟨w₀, hw₀P, hw₀in, hw₀tail⟩, hP_disj⟩ := hQ'_ex b hb.1
  let p := (paramRayEquiv D).symm ⟨P, hP.1⟩
  have hp_eq : p.toSubgraph = P :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨P, hP.1⟩)
  have hw₀_p0 : w₀ = p 0 := (isRay_startVertex_iff p w₀).mp (hp_eq ▸ ⟨hw₀P, hw₀in⟩)
  have hv₀_q0 : v₀ = q 0 := (isRay_startVertex_iff q v₀).mp (hq_eq ▸ ⟨hv₀Q, hv₀in⟩)
  have ha_q : a ∈ q.toSubgraph.verts := by rw [hq_eq]; exact ha.1
  rcases ha_q with ⟨ma, hma⟩
  have hb_q' : b ∈ q'.toSubgraph.verts := by rw [hq'_eq]; exact hb.1
  rcases hb_q' with ⟨mb, hmb⟩
  have hkq'_le_mb : k_q' ≤ mb := by
    by_contra hlt_k
    exact hb.2 (Or.inr ⟨mb, not_le.mp hlt_k, hmb⟩)
  have hw₀_q' : w₀ ∈ (q'.toSubgraph.rayTail (q' mb)).verts := by rw [hq'_eq, hmb]; exact hw₀tail
  rw [ParamRay.rayTail_eq] at hw₀_q'
  rcases hw₀_q' with ⟨dw, hdw⟩
  have hwalk_S : ReflTransGen (Subgraph.deleteVertices D S).Adj v₀ (p 0) := by
    have h1_w : ReflTransGen (Subgraph.deleteVertices D S).Adj (q 0) (q ma) :=
      paramRay_walk_deleteVertices q (Nat.zero_le ma) fun t _ _ hS_t ↦
        Set.disjoint_left.mp hQ_disj (hq_eq ▸ ⟨t, rfl⟩) hS_t
    have h2_w : ReflTransGen (Subgraph.deleteVertices D S).Adj (q ma) (q' mb) := by
      rw [hma, hmb]
      exact reachableAvoiding_to_reflTransGen_deleteVertices (hab.mono Set.subset_union_left)
    have h3_w : ReflTransGen (Subgraph.deleteVertices D S).Adj (q' mb) (q' (dw + mb)) :=
      paramRay_walk_deleteVertices q' (Nat.le_add_left mb dw) fun t ht _ hS_t ↦
        Set.disjoint_left.mp hk_q'_disj
          (by rw [ParamRay.rayTail_eq]; exact ⟨t - k_q', congrArg q'.toFun (by omega)⟩) hS_t
    rw [hv₀_q0, ← hw₀_p0, ← hdw]
    exact (h1_w.trans h2_w).trans h3_w
  obtain ⟨pNew, mp, hpNew0, hpNew_sub, hpNew_end⟩ :=
    exists_ray_starting_at_of_walk_to_ray
      (fun hS_v ↦ Set.disjoint_left.mp hQ_disj hv₀Q hS_v) hwalk_S p
      (⟨0, rfl⟩ : p 0 ∈ p.toSubgraph.verts)
  have hpNew_mem : pNew.toSubgraph ∈ μ.rays := by
    rcases hP with ⟨_, hp_or, rfl⟩
    refine ⟨pNew.isRay_toSubgraph, .inl pNew.isRay_toSubgraph, ?_⟩
    have hsub : (⟨p.toSubgraph, .inl p.isRay_toSubgraph⟩ :
        {H : Subgraph D // H.IsRay ∨ H.IsAntiRay}) = ⟨P, hp_or⟩ :=
      Subtype.ext hp_eq
    exact hpNew_end.trans (congrArg (Quotient.mk (raySetoid D)) hsub)
  have hpNew_disj : Disjoint pNew.toSubgraph.verts S := by
    rw [Set.disjoint_left]
    intro z hz hzS
    rcases hpNew_sub hz with hzdel | hztail
    · exact hzdel hzS
    · have hzP : z ∈ P.verts := by rw [← hp_eq]; exact (p.toSubgraph.rayTail_le (p mp)).1 hztail
      exact Set.disjoint_left.mp hP_disj hzP hzS
  have hstart_new : ∃ w₀ ∈ pNew.toSubgraph.verts,
      pNew.toSubgraph.inNeighborSet w₀ = ∅ ∧ w₀ ∈ (R.rayTail x).verts :=
    ⟨v₀, ⟨0, hpNew0⟩, ((isRay_startVertex_iff pNew v₀).mpr hpNew0.symm).2, hv₀tail⟩
  obtain ⟨z, hz1, hz2⟩ := hx_sep μ hμ_A pNew.toSubgraph hpNew_mem hstart_new
  exact Set.disjoint_left.mp hpNew_disj hz1 hz2

/-- Core extraction: given a sequence of `k`-element finsets `U₀`, extract a strictly increasing
subsequence `U₀ ∘ φ` and a core finset `S_core` contained in every `U₀ (φ i)` such that every
vertex outside `S_core` lies outside `U₀ (φ i)` eventually. -/
private lemma exists_core_subseq {U₀ : ℕ → Finset V} {k : ℕ}
    (hU₀_card : ∀ i : ℕ, (U₀ i).card = k) :
    ∃ (S_core : Finset V) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ i : ℕ, S_core ⊆ U₀ (φ i)) ∧
      (∀ v : V, v ∉ S_core → ∀ᶠ i in Filter.atTop, v ∉ U₀ (φ i)) := by
  classical
  have aux : ∀ (m : ℕ) (S : Finset V) (φ : ℕ → ℕ),
      k - S.card ≤ m → StrictMono φ → (∀ i : ℕ, S ⊆ U₀ (φ i)) →
      ∃ (S_core : Finset V) (ψ : ℕ → ℕ),
        StrictMono ψ ∧ (∀ i : ℕ, S_core ⊆ U₀ (ψ i)) ∧
        (∀ v : V, v ∉ S_core → ∀ᶠ i in Filter.atTop, v ∉ U₀ (ψ i)) := by
    intro m
    induction m with
    | zero =>
      intro S φ hm hφ_mono hS_sub
      have hSc_le : S.card ≤ k := by
        have := Finset.card_le_card (hS_sub 0); rw [hU₀_card] at this; exact this
      have hEq : ∀ i : ℕ, U₀ (φ i) = S := fun i ↦
        (Finset.eq_of_subset_of_card_le (hS_sub i) (by rw [hU₀_card]; omega)).symm
      exact ⟨S, φ, hφ_mono, hS_sub, fun v hvS ↦
        Filter.Eventually.of_forall fun i hvU ↦ hvS (hEq i ▸ hvU)⟩
    | succ m ih =>
      intro S φ hm hφ_mono hS_sub
      by_cases hex : ∃ v : V, v ∉ S ∧ ∃ᶠ i in Filter.atTop, v ∈ U₀ (φ i)
      · obtain ⟨v, hvS, hfreq⟩ := hex
        obtain ⟨θ, hθ_mono, hθ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
        have hcard : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hvS
        have hsub : ∀ i : ℕ, insert v S ⊆ U₀ ((φ ∘ θ) i) := fun i ↦
          Finset.insert_subset_iff.mpr ⟨hθ_mem i, hS_sub (θ i)⟩
        exact ih (insert v S) (φ ∘ θ) (by omega) (hφ_mono.comp hθ_mono) hsub
      · push Not at hex
        exact ⟨S, φ, hφ_mono, hS_sub, fun v hvS ↦ hex v hvS⟩
  exact aux k ∅ id (by simp) strictMono_id (fun _ ↦ Finset.empty_subset _)

private lemma uniform_separation_core {D : Digraph V} {ω : D.End}
    {U' : ℕ → Finset V} {S_core : Finset V} {k : ℕ} {A : Set D.End}
    (hU'_exh : IsExhaustingSequence ω U')
    (hU'_card : ∀ i : ℕ, (U' i).card = k)
    (hcore_out : ∀ v : V, v ∉ S_core → ∀ᶠ i in Filter.atTop, v ∉ U' i)
    (hA_sub : A ⊆ strictlyDominatedRayEnds ω)
    (hA_sep : ∀ μ ∈ A, SeparatesEnds D {μ} {ω} (S_core : Set V)) :
    SeparatesEnds D A {ω} (S_core : Set V) := by
  classical
  by_contra hnot
  change ¬∀ ω' ∈ ({ω} : Set D.End), ∀ R ∈ ω'.rays, ∃ x ∈ R.verts,
    ∀ μ ∈ A, ∀ P ∈ μ.rays,
      (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.rayTail x).verts) →
      (P.verts ∩ (S_core : Set V)).Nonempty at hnot
  push Not at hnot
  simp only [Set.mem_singleton_iff, exists_eq_left, ← Set.disjoint_iff_inter_eq_empty] at hnot
  obtain ⟨R, hR, hR_bad⟩ := hnot
  let r := (paramRayEquiv D).symm ⟨R, hR.1⟩
  have hr_eq : r.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
  obtain ⟨m_S, _, hm_S_disj⟩ := exists_paramRay_tail_disjoint_finite r S_core.finite_toSet 0
  have hR_tail_mem : R.rayTail (r m_S) ∈ ω.rays := by
    rw [← hr_eq]; exact rayTail_mem_rays (hr_eq.symm ▸ hR) m_S
  obtain ⟨n₀, v_hit, hv_tail, hv_Un₀⟩ := hU'_exh.1 (R.rayTail (r m_S)) hR_tail_mem
  rw [← hr_eq, ParamRay.rayTail_eq] at hv_tail
  rcases hv_tail with ⟨δ₀, hv_eq⟩
  let m₀ := δ₀ + m_S
  have hm_S_le : m_S ≤ m₀ := Nat.le_add_left m_S δ₀
  have hrm₀_Un₀ : r m₀ ∈ (U' n₀ : Set V) := hv_eq ▸ hv_Un₀
  have hbuild : ∀ t : ℕ,
      ∃ (μ : Fin t → D.End) (P : Fin t → Subgraph D) (s : Fin t → ℕ),
        (∀ a, μ a ∈ A) ∧ (∀ a, P a ∈ (μ a).rays) ∧ (∀ a, m₀ ≤ s a) ∧
        (∀ a, r (s a) ∈ (P a).verts ∧ (P a).inNeighborSet (r (s a)) = ∅) ∧
        (∀ a, Disjoint (P a).verts (S_core : Set V)) ∧
        Pairwise fun a b ↦ (P a).VertexDisjoint (P b) := by
    intro t
    induction t with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0,
        fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0,
        fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
    | succ t ih =>
      obtain ⟨μ, P, s, hμA, hP, hs, hst, hdisjS, hpw⟩ := ih
      have hsep_ex : ∀ a : Fin t, ∃ ma : ℕ,
          ∀ Q ∈ (μ a).rays,
            (∃ v₀ ∈ Q.verts, Q.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.rayTail (r ma)).verts) →
            (Q.verts ∩ (S_core : Set V)).Nonempty := by
        intro a
        obtain ⟨xa, hxaR, hxa_sep⟩ := hA_sep (μ a) (hμA a) ω (Set.mem_singleton ω) R hR
        have hxa_r : xa ∈ r.toSubgraph.verts := by rw [hr_eq]; exact hxaR
        rcases hxa_r with ⟨ma, rfl⟩
        exact ⟨ma, fun Q hQ hQst ↦ hxa_sep (μ a) (Set.mem_singleton _) Q hQ hQst⟩
      choose ma hma_sep using hsep_ex
      let t_next : ℕ := max m₀ (Finset.univ.sup ma)
      obtain ⟨μ_new, hμ_new_A, P_new, hP_new, ⟨v₀, hv₀P, hv₀in, hv₀tail⟩, hP_new_disj⟩ :=
        hR_bad (r t_next) (hr_eq ▸ ⟨t_next, rfl⟩)
      rw [← hr_eq, ParamRay.rayTail_eq] at hv₀tail
      rcases hv₀tail with ⟨δ_new, hδ_new⟩
      let s_new := δ_new + t_next
      have hs_new_ge : t_next ≤ s_new := Nat.le_add_left t_next δ_new
      have hP_new_disj_prev : ∀ a : Fin t, (P_new).VertexDisjoint (P a) := by
        intro a
        refine Set.disjoint_left.mpr fun z hz_new hz_a ↦ ?_
        let p_new := (paramRayEquiv D).symm ⟨P_new, hP_new.1⟩
        have hp_new_eq : p_new.toSubgraph = P_new :=
          congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨P_new, hP_new.1⟩)
        let p_a := (paramRayEquiv D).symm ⟨P a, (hP a).1⟩
        have hp_a_eq : p_a.toSubgraph = P a :=
          congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨P a, (hP a).1⟩)
        have hv₀_p0 : v₀ = p_new 0 :=
          (isRay_startVertex_iff p_new v₀).mp (hp_new_eq ▸ ⟨hv₀P, hv₀in⟩)
        have hz_pnew : z ∈ p_new.toSubgraph.verts := by rw [hp_new_eq]; exact hz_new
        rcases hz_pnew with ⟨jz, hjz⟩
        have hwalk : ReflTransGen (Subgraph.deleteVertices D (S_core : Set V)).Adj v₀ z := by
          rw [hv₀_p0, ← hjz]
          exact paramRay_walk_deleteVertices p_new (Nat.zero_le jz) fun j _ _ hS_j ↦
            Set.disjoint_left.mp hP_new_disj (hp_new_eq ▸ ⟨j, rfl⟩) hS_j
        have hv₀_del : v₀ ∈ (Subgraph.deleteVertices D (S_core : Set V)).verts :=
          fun hvS ↦ Set.disjoint_left.mp hP_new_disj hv₀P hvS
        obtain ⟨q, mq, hq0, hq_sub, hq_end⟩ := exists_ray_starting_at_of_walk_to_ray
          hv₀_del hwalk p_a (hp_a_eq ▸ hz_a)
        have hq_mem : q.toSubgraph ∈ (μ a).rays := by
          rcases hP a with ⟨_, hp_or, hPa_eq⟩
          refine ⟨q.isRay_toSubgraph, .inl q.isRay_toSubgraph, ?_⟩
          have hsub : (⟨p_a.toSubgraph, .inl p_a.isRay_toSubgraph⟩ :
              {H : Subgraph D // H.IsRay ∨ H.IsAntiRay}) = ⟨P a, hp_or⟩ :=
            Subtype.ext hp_a_eq
          exact (hq_end.trans (congrArg (Quotient.mk (raySetoid D)) hsub)).trans hPa_eq
        have hq_disj : Disjoint q.toSubgraph.verts (S_core : Set V) := by
          rw [Set.disjoint_left]
          intro u hu huS
          rcases hq_sub hu with hdel | htail
          · exact hdel huS
          · have huPa : u ∈ (P a).verts := by
              rw [← hp_a_eq]; exact (p_a.toSubgraph.rayTail_le (p_a mq)).1 htail
            exact Set.disjoint_left.mp (hdisjS a) huPa huS
        have hv₀_tail_a : v₀ ∈ (R.rayTail (r (ma a))).verts := by
          rw [← hr_eq, ParamRay.rayTail_eq]
          have hma_le : ma a ≤ s_new := le_trans (le_trans
            (Finset.le_sup (f := ma) (Finset.mem_univ a)) (le_max_right _ _)) hs_new_ge
          exact ⟨s_new - ma a, by rw [← hδ_new]; exact congrArg r.toFun (by omega)⟩
        obtain ⟨w, hwq, hwS⟩ := hma_sep a q.toSubgraph hq_mem
          ⟨v₀, ⟨0, hq0⟩, ((isRay_startVertex_iff q v₀).mpr hq0.symm).2, hv₀_tail_a⟩
        exact Set.disjoint_left.mp hq_disj hwq hwS
      refine ⟨Fin.snoc μ μ_new, Fin.snoc P P_new, Fin.snoc s s_new, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a; refine Fin.lastCases ?_ ?_ a
        · simpa using hμ_new_A
        · intro i; simpa using hμA i
      · intro a; refine Fin.lastCases ?_ ?_ a
        · simpa using hP_new
        · intro i; simpa using hP i
      · intro a; refine Fin.lastCases ?_ ?_ a
        · simpa using le_trans (le_max_left _ _) hs_new_ge
        · intro i; simpa using hs i
      · intro a; refine Fin.lastCases ?_ ?_ a
        · simp only [Fin.snoc_last]; rw [show r s_new = v₀ from hδ_new]; exact ⟨hv₀P, hv₀in⟩
        · intro i; simpa only [Fin.snoc_castSucc] using hst i
      · intro a; refine Fin.lastCases ?_ ?_ a
        · simpa only [Fin.snoc_last] using hP_new_disj
        · intro i; simpa only [Fin.snoc_castSucc] using hdisjS i
      · intro a b
        refine Fin.lastCases ?_ (fun i ↦ ?_) a
        · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j _ ↦ ?_) b
          simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hP_new_disj_prev j
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j hij ↦ ?_) b
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact (hP_new_disj_prev i).symm
          · have hij' : i ≠ j := fun h ↦ hij (congrArg Fin.castSucc h)
            simpa only [Fin.snoc_castSucc] using hpw hij'
  obtain ⟨μ, P, s, hμA, hP, hs, hst, _, hpw⟩ := hbuild (k + 1)
  let s_max : ℕ := Finset.univ.sup s
  let F : Finset V := (Finset.Icc m₀ s_max).image r.toFun
  have hF_disj : ∀ v ∈ F, v ∉ S_core := by
    intro v hvF hvS
    rcases Finset.mem_image.mp hvF with ⟨t, ht_Icc, rfl⟩
    have hm_le_t : m_S ≤ t := le_trans hm_S_le (Finset.mem_Icc.mp ht_Icc).1
    exact Set.disjoint_left.mp hm_S_disj
      (by rw [ParamRay.rayTail_eq]; exact ⟨t - m_S, congrArg r.toFun (by omega)⟩)
      (Finset.mem_coe.mpr hvS)
  have hF_ev : ∀ᶠ M in Filter.atTop, Disjoint (F : Set V) (U' M : Set V) := by
    have hall : ∀ᶠ M in Filter.atTop, ∀ v ∈ F, v ∉ U' M := by
      rw [Filter.eventually_all_finset]
      intro v hvF; exact hcore_out v (hF_disj v hvF)
    exact hall.mono fun M hM ↦ Set.disjoint_left.mpr fun v hvF hvU ↦
      hM v (Finset.mem_coe.mp hvF) (Finset.mem_coe.mp hvU)
  obtain ⟨M, hF_disj_M, hM_gt⟩ := (hF_ev.and (Filter.eventually_gt_atTop n₀)).exists
  have hPa_meets : ∀ a : Fin (k + 1), ((P a).verts ∩ (U' M : Set V)).Nonempty := by
    intro a
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hno
    let p_a := (paramRayEquiv D).symm ⟨P a, (hP a).1⟩
    have hp_a_eq : p_a.toSubgraph = P a :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨P a, (hP a).1⟩)
    have hp_a_0 : r (s a) = p_a 0 :=
      (isRay_startVertex_iff p_a (r (s a))).mp (hp_a_eq ▸ hst a)
    have hμa_le : μ a ≤ ω := le_of_lt (hA_sub (hμA a)).1
    have hdom : RayDominates D (P a) R :=
      (End.le_iff_forall (μ a) ω).mp hμa_le (P a) (Or.inl (hP a)) R (Or.inl hR)
    rw [rayDominates_iff_forall_finite_reachableAvoiding] at hdom
    obtain ⟨m_UM, _, hm_UM⟩ := exists_paramRay_index_gt_finite r (U' M : Set V)
      (U' M).finite_toSet 0
    let S_av : Set V := (U' M : Set V) ∪ (r.toFun '' {t | t < m_UM})
    have hS_av_fin : S_av.Finite :=
      (U' M).finite_toSet.union ((Set.finite_lt_nat m_UM).image r.toFun)
    obtain ⟨u, hu, z, hz, huz⟩ := hdom S_av hS_av_fin
    have hu_pa : u ∈ p_a.toSubgraph.verts := by rw [hp_a_eq]; exact hu.1
    rcases hu_pa with ⟨ju, hju⟩
    have hz_r : z ∈ r.toSubgraph.verts := by rw [hr_eq]; exact hz.1
    rcases hz_r with ⟨tz, htz⟩
    have hm_UM_le : m_UM ≤ tz := by
      by_contra hlt; exact hz.2 (Or.inr ⟨tz, not_le.mp hlt, htz⟩)
    have hwalk1 : ReflTransGen (Subgraph.deleteVertices D (U' M : Set V)).Adj
        (r m₀) (r (s a)) :=
      paramRay_walk_deleteVertices r (hs a) fun t ht1 ht2 htU ↦ by
        have ht_le_max : t ≤ s_max := le_trans ht2 (Finset.le_sup (f := s) (Finset.mem_univ a))
        have hrt_F : r t ∈ (F : Set V) :=
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le_max⟩, rfl⟩)
        exact Set.disjoint_left.mp hF_disj_M hrt_F htU
    have hwalk2 : ReflTransGen (Subgraph.deleteVertices D (U' M : Set V)).Adj (r (s a)) u := by
      rw [hp_a_0, ← hju]
      exact paramRay_walk_deleteVertices p_a (Nat.zero_le ju) fun j _ _ hjU ↦
        Set.disjoint_left.mp hno (hp_a_eq ▸ ⟨j, rfl⟩) hjU
    have hwalk3 : ReflTransGen (Subgraph.deleteVertices D (U' M : Set V)).Adj u z :=
      reachableAvoiding_to_reflTransGen_deleteVertices (huz.mono Set.subset_union_left)
    have hrm₀_notM : r m₀ ∉ (U' M : Set V) := by
      have hm₀_le_max : m₀ ≤ s_max :=
        le_trans (hs 0) (Finset.le_sup (f := s) (Finset.mem_univ 0))
      have hrm₀_F : r m₀ ∈ (F : Set V) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m₀, Finset.mem_Icc.mpr ⟨le_rfl, hm₀_le_max⟩, rfl⟩)
      exact Set.disjoint_left.mp hF_disj_M hrm₀_F
    have hz_shift : z ∈ (shiftParamRayDelta r m_UM).toSubgraph.verts :=
      ⟨tz - m_UM, by dsimp [shiftParamRayDelta]; rw [← htz]; exact congrArg r.toFun (by omega)⟩
    obtain ⟨ray_bad, m_tail, hray0, hray_sub, hray_end⟩ :=
      exists_ray_starting_at_of_walk_to_ray
        (H := Subgraph.deleteVertices D (U' M : Set V))
        hrm₀_notM ((hwalk1.trans hwalk2).trans hwalk3) (shiftParamRayDelta r m_UM) hz_shift
    have hray_ω : ray_bad.toSubgraph ∈ ω.rays := by
      refine ⟨ray_bad.isRay_toSubgraph, .inl ray_bad.isRay_toSubgraph, ?_⟩
      have htail_mem : (shiftParamRayDelta r m_UM).toSubgraph ∈ ω.rays := by
        rw [shiftParamRayDelta_toSubgraph]; exact rayTail_mem_rays (hr_eq.symm ▸ hR) m_UM
      rcases htail_mem with ⟨_, _, hmk_t⟩
      exact hray_end.trans hmk_t
    obtain ⟨w_M, hw_ray, hw_M⟩ :=
      hU'_exh.mem_of_le hray_ω ⟨r m₀, ⟨0, hray0⟩, hrm₀_Un₀⟩ (le_of_lt hM_gt)
    rcases hray_sub hw_ray with hdel | htail
    · exact hdel hw_M
    · rw [ParamRay.rayTail_eq] at htail
      rcases htail with ⟨δ_r, rfl⟩
      dsimp [shiftParamRayDelta] at hw_M
      have hlt := hm_UM (m_UM + (δ_r + m_tail)) hw_M
      omega
  choose v hv_P hv_M using hPa_meets
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hpw hne) (hv_P a) (hab ▸ hv_P b)
  let f : Fin (k + 1) → U' M := fun a ↦ ⟨v a, Finset.mem_coe.mp (hv_M a)⟩
  have hf_inj : Function.Injective f := fun a b h ↦ hv_inj (congrArg Subtype.val h)
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin, Fintype.card_coe, hU'_card M] at hcard_le
  omega

private lemma card_core_add_sum_rays_le {D : Digraph V} {U' : ℕ → Finset V}
    {S_core : Finset V} {k : ℕ} {B : Set D.End}
    (hU'_card : ∀ i : ℕ, (U' i).card = k)
    (hS_sub : ∀ i : ℕ, S_core ⊆ U' i)
    (hB_exh : ∀ η ∈ B, IsExhaustingSequence η U')
    (B₀ : Finset D.End) (hB₀ : (B₀ : Set D.End) ⊆ B)
    (ℱ : D.End → Finset (Subgraph D))
    (hℱ_mem : ∀ η ∈ B₀, ∀ R ∈ ℱ η, R ∈ η.rays)
    (hℱ_disj : ∀ η ∈ B₀, (ℱ η : Set (Subgraph D)).Pairwise Subgraph.VertexDisjoint) :
    S_core.card + ∑ η ∈ B₀, (ℱ η).card ≤ k := by
  classical
  let I := Σ η : B₀, ℱ η
  have hR_mem : ∀ α : I, α.2.1 ∈ α.1.1.rays := fun α ↦ hℱ_mem α.1.1 α.1.2 α.2.1 α.2.2
  let r : I → ParamRay D := fun α ↦ (paramRayEquiv D).symm ⟨α.2.1, (hR_mem α).1⟩
  have hr_eq : ∀ α : I, (r α).toSubgraph = α.2.1 := fun α ↦
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨α.2.1, (hR_mem α).1⟩)
  have hinter_fin : ∀ α β : I, α ≠ β → (α.2.1.verts ∩ β.2.1.verts).Finite := by
    intro α β hne
    by_cases hη : α.1 = β.1
    · have hR_ne : α.2.1 ≠ β.2.1 := by
        intro heq; apply hne
        cases α; cases β; dsimp at hη heq; subst hη; congr; exact Subtype.ext heq
      have hβ_mem : β.2.1 ∈ ℱ α.1.1 := by rw [hη]; exact β.2.2
      have hdisj : Disjoint α.2.1.verts β.2.1.verts :=
        hℱ_disj α.1.1 α.1.2 α.2.2 hβ_mem hR_ne
      rw [Set.disjoint_iff_inter_eq_empty.mp hdisj]
      exact Set.finite_empty
    · by_contra hinf
      have hdom1 : RayDominates D α.2.1 β.2.1 := RayDominates.of_infinite_inter hinf
      have hdom2 : RayDominates D β.2.1 α.2.1 :=
        RayDominates.of_infinite_inter (by rwa [Set.inter_comm])
      rcases hR_mem α with ⟨_, hα_or, hα_eq⟩
      rcases hR_mem β with ⟨_, hβ_or, hβ_eq⟩
      have hle1 : α.1.1 ≤ β.1.1 := by
        rw [← hα_eq, ← hβ_eq]; exact (End.mk_le_mk_iff hα_or hβ_or).mpr hdom1
      have hle2 : β.1.1 ≤ α.1.1 := by
        rw [← hα_eq, ← hβ_eq]; exact (End.mk_le_mk_iff hβ_or hα_or).mpr hdom2
      exact hη (Subtype.ext (le_antisymm hle1 hle2))
  let bad : Set V :=
    (S_core : Set V) ∪ ⋃ (α : I), ⋃ (β : I), if α ≠ β then (α.2.1.verts ∩ β.2.1.verts) else ∅
  have hbad_fin : bad.Finite := by
    refine S_core.finite_toSet.union (Set.finite_iUnion fun α ↦ Set.finite_iUnion fun β ↦ ?_)
    split_ifs with hne
    · exact hinter_fin α β hne
    · exact Set.finite_empty
  have htail_ex : ∀ α : I, ∃ t : ℕ, Disjoint ((r α).toSubgraph.rayTail (r α t)).verts bad :=
    fun α ↦ let ⟨t, _, ht⟩ := exists_paramRay_tail_disjoint_finite (r α) hbad_fin 0; ⟨t, ht⟩
  choose t ht_disj using htail_ex
  let T : I → Subgraph D := fun α ↦ (r α).toSubgraph.rayTail (r α (t α))
  have hT_mem : ∀ α : I, T α ∈ α.1.1.rays := fun α ↦
    rayTail_mem_rays (hr_eq α ▸ hR_mem α) (t α)
  have hT_meets_ex : ∀ α : I, ∃ i : ℕ, ((T α).verts ∩ (U' i : Set V)).Nonempty :=
    fun α ↦ (hB_exh α.1.1 (hB₀ α.1.2)).1 (T α) (hT_mem α)
  choose idx hidx using hT_meets_ex
  let M : ℕ := Finset.univ.sup idx
  have hT_meets_M : ∀ α : I, ∃ v : V, v ∈ (T α).verts ∧ v ∈ U' M := fun α ↦ by
    obtain ⟨v, hvT, hvU⟩ := (hB_exh α.1.1 (hB₀ α.1.2)).mem_of_le (hT_mem α) (hidx α)
      (Finset.le_sup (f := idx) (Finset.mem_univ α))
    exact ⟨v, hvT, Finset.mem_coe.mp hvU⟩
  choose v hvT hvM using hT_meets_M
  let f : S_core ⊕ I → U' M :=
    Sum.elim (fun x ↦ ⟨x.1, hS_sub M x.2⟩) (fun α ↦ ⟨v α, hvM α⟩)
  have hf_inj : Function.Injective f := by
    rintro (x | α) (y | β) h
    · have heq : x.1 = y.1 := congrArg (fun z : U' M ↦ z.1) h
      exact congrArg Sum.inl (Subtype.ext heq)
    · exfalso
      have heq : x.1 = v β := congrArg (fun z : U' M ↦ z.1) h
      exact Set.disjoint_left.mp (ht_disj β) (heq ▸ hvT β) (Or.inl (Finset.mem_coe.mpr x.2))
    · exfalso
      have heq : v α = y.1 := congrArg (fun z : U' M ↦ z.1) h
      exact Set.disjoint_left.mp (ht_disj α) (hvT α) (Or.inl (Finset.mem_coe.mpr (heq ▸ y.2)))
    · congr 1
      by_contra hne
      have heq : v α = v β := congrArg (fun z : U' M ↦ z.1) h
      have hv_α : v α ∈ α.2.1.verts := by
        rw [← hr_eq α]; exact ((r α).toSubgraph.rayTail_le (r α (t α))).1 (hvT α)
      have hv_β : v α ∈ β.2.1.verts := by
        rw [heq, ← hr_eq β]; exact ((r β).toSubgraph.rayTail_le (r β (t β))).1 (hvT β)
      have hv_bad : v α ∈ bad :=
        Or.inr (Set.mem_iUnion.mpr ⟨α, Set.mem_iUnion.mpr ⟨β, by
          rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]; exact ⟨hv_α, hv_β⟩⟩⟩)
      exact Set.disjoint_left.mp (ht_disj α) (hvT α) hv_bad
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_sum, Fintype.card_coe, hU'_card M, I, Fintype.card_sigma] at hcard_le
  rw [Finset.sum_coe_sort B₀ (fun η ↦ (ℱ η).card)] at hcard_le
  exact hcard_le

/-- Second inequality in the proof of Theorem `\label{thm:exhausting}`: `δ⁻(ω) ≤ K(ω)`. -/
lemma deltaInDegree_le_exhaustingLimitInf {D : Digraph V} (ω : D.End)
    (hω_pos : 1 ≤ ω.inDegree) :
    deltaInDegree ω ≤ exhaustingLimitInf ω := by
  classical
  rw [exhaustingLimitInf_def]
  refine le_iInf₂ fun U hU_exh ↦ ?_
  by_cases htop : Filter.liminf (fun i ↦ ((U i).card : ℕ∞)) Filter.atTop = ⊤
  · rw [htop]; exact le_top
  · have hlt : Filter.liminf (fun i ↦ ((U i).card : ℕ∞)) Filter.atTop < ⊤ :=
      lt_top_iff_ne_top.mpr htop
    obtain ⟨k, φ₀, hk_eq, hφ₀_mono, hφ₀_card⟩ := exists_subseq_card_eq_of_liminf_lt_top hlt
    rw [← hk_eq]
    let U₀ : ℕ → Finset V := U ∘ φ₀
    have hU₀_exh : IsExhaustingSequence ω U₀ := hU_exh.comp_strictMono hφ₀_mono
    obtain ⟨S_core, φ, hφ_mono, hS_sub, hcore_out⟩ := exists_core_subseq hφ₀_card
    let U' : ℕ → Finset V := U₀ ∘ φ
    have hU'_exh : IsExhaustingSequence ω U' := hU₀_exh.comp_strictMono hφ_mono
    have hU'_card : ∀ i : ℕ, (U' i).card = k := fun i ↦ hφ₀_card (φ i)
    have hsub_core : ∀ S : Finset V,
        (∀ᶠ i in Filter.atTop, (S : Set V) ⊆ (U' i : Set V)) →
        (S : Set V) ⊆ (S_core : Set V) := by
      intro S hS_ev v hvS
      by_contra hv_not
      obtain ⟨i, hi1, hi2⟩ := (hS_ev.and (hcore_out v hv_not)).exists
      exact hi2 (Finset.mem_coe.mp (hi1 hvS))
    obtain ⟨hseq1, S_dom, hS_dom_sep, hS_dom_ev⟩ :=
      lem_sequence hU'_exh ⟨k, fun i ↦ le_of_eq (hU'_card i)⟩
    have hS_core_dom_ω : SeparatesSetFromEnds D (dominatingVertices ω) {ω} (S_core : Set V) :=
      separatesSetFromEnds_mono_sep (hsub_core S_dom hS_dom_ev) hS_dom_sep
    have hω_ne : ω.rays.Nonempty := rays_nonempty_of_one_le_inDegree hω_pos
    let B : Set D.End :=
      {η ∈ strictlyDominatedRayEnds ω ∪ {ω} |
        IsExhaustingSequence η U' ∧ ¬SeparatesEnds D {η} {ω} (S_core : Set V)}
    have hω_B : ω ∈ B :=
      ⟨Or.inr rfl, hU'_exh, not_separatesEnds_self_of_finite hω_ne S_core.finite_toSet⟩
    have hB_sub : B ⊆ strictlyDominatedRayEnds ω ∪ {ω} := fun _ h ↦ h.1
    let A : Set D.End := (strictlyDominatedRayEnds ω) \ B
    have hA_sep_single : ∀ μ ∈ A, SeparatesEnds D {μ} {ω} (S_core : Set V) := by
      intro μ ⟨hμ_dom, hμ_notB⟩
      rcases hseq1 μ hμ_dom with ⟨S_μ, hS_μ_sep, hS_μ_ev⟩ | hμ_exh
      · exact separatesEnds_mono_sep (hsub_core S_μ hS_μ_ev) hS_μ_sep
      · by_contra hnot_sep
        exact hμ_notB ⟨Or.inl hμ_dom, hμ_exh, hnot_sep⟩
    have hA_sep_ω : SeparatesEnds D A {ω} (S_core : Set V) :=
      uniform_separation_core hU'_exh hU'_card hcore_out Set.sdiff_subset hA_sep_single
    have hA_sep_B : SeparatesEnds D A B (S_core : Set V) := by
      intro η hη R hR
      exact separatesEnds_trans_of_not_separatesEnds_set S_core.finite_toSet hA_sep_ω hη.2.2
        η (Set.mem_singleton η) R hR
    have hdom_sep_B : SeparatesSetFromEnds D (dominatingVertices ω) B (S_core : Set V) := by
      intro η hη R hR
      exact separatesSetFromEnds_of_not_separatesEnds S_core.finite_toSet hS_core_dom_ω hη.2.2
        η (Set.mem_singleton η) R hR
    have hbound := card_core_add_sum_rays_le (B := B) hU'_card hS_sub (fun η hη ↦ hη.2.1)
    have hB_rays_ne : ∀ η ∈ B, η.rays.Nonempty := fun η hη ↦ by
      rcases hη.1 with hlt | rfl
      · exact rays_nonempty_of_one_le_inDegree hlt.2
      · exact hω_ne
    have hB_fin : B.Finite := by
      by_contra hinf
      obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
      let ℱ : D.End → Finset (Subgraph D) := fun η ↦
        if h : η ∈ B then {(hB_rays_ne η h).choose} else ∅
      have hle := hbound B₀ hB₀_sub ℱ
        (fun η hη R hR ↦ by
          have hηB : η ∈ B := hB₀_sub (Finset.mem_coe.mpr hη)
          simp only [ℱ, hηB, ↓reduceDIte, Finset.mem_singleton] at hR
          rw [hR]; exact (hB_rays_ne η hηB).choose_spec)
        (fun η hη ↦ by
          have hηB : η ∈ B := hB₀_sub (Finset.mem_coe.mpr hη)
          simp only [ℱ, hηB, ↓reduceDIte, Finset.coe_singleton]
          exact Set.pairwise_singleton _ _)
      have hsum : ∑ η ∈ B₀, (ℱ η).card = k + 1 := by
        have h1 : ∀ η ∈ B₀, (ℱ η).card = 1 := fun η hη ↦ by
          have hηB : η ∈ B := hB₀_sub (Finset.mem_coe.mpr hη)
          simp only [ℱ, hηB, ↓reduceDIte, Finset.card_singleton]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hB₀_card]
      omega
    have hB_deg_ne_top : ∀ η ∈ B, η.inDegree ≠ ⊤ := by
      intro η hη hdeg_top
      obtain ⟨𝒢, h𝒢_sub, h𝒢_inf, h𝒢_disj⟩ := (inDegree_eq_top_iff D η).mp hdeg_top
      obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_card⟩ := h𝒢_inf.exists_subset_card_eq (k + 1)
      have hle := hbound {η} (by simp [hη]) (fun _ ↦ ℱ₀)
        (fun μ hμ R hR ↦ by
          rw [Finset.mem_singleton.mp hμ]
          exact h𝒢_sub (hℱ₀_sub (Finset.mem_coe.mpr hR)))
        (fun _ _ ↦ h𝒢_disj.mono hℱ₀_sub)
      simp only [Finset.sum_singleton, hℱ₀_card] at hle
      omega
    let B_fin : Finset D.End := hB_fin.toFinset
    have hB_fin_coe : (B_fin : Set D.End) = B := hB_fin.coe_toFinset
    have hex_fin_rays : ∀ η : D.End, η ∈ B →
        ∃ ℱ : Finset (Subgraph D),
          (∀ R ∈ ℱ, R ∈ η.rays) ∧
          (ℱ : Set (Subgraph D)).Pairwise Subgraph.VertexDisjoint ∧
          (ℱ.card : ℕ∞) = η.inDegree := by
      intro η hη
      obtain ⟨𝒢, h𝒢_sub, h𝒢_disj, h𝒢_card⟩ := inDegree_attained D η
      have h𝒢_fin : 𝒢.Finite :=
        Set.encard_lt_top_iff.mp (h𝒢_card ▸ lt_top_iff_ne_top.mpr (hB_deg_ne_top η hη))
      refine ⟨h𝒢_fin.toFinset, fun R hR ↦ h𝒢_sub (h𝒢_fin.mem_toFinset.mp hR),
        by rw [h𝒢_fin.coe_toFinset]; exact h𝒢_disj, ?_⟩
      rw [← Set.encard_coe_eq_coe_finsetCard, h𝒢_fin.coe_toFinset, h𝒢_card]
    let ℱ : D.End → Finset (Subgraph D) := fun η ↦
      if h : η ∈ B then (hex_fin_rays η h).choose else ∅
    have hcard_nat : S_core.card + ∑ η ∈ B_fin, (ℱ η).card ≤ k :=
      hbound B_fin (hB_fin_coe ▸ le_rfl) ℱ
        (fun η hη R hR ↦ by
          have hηB : η ∈ B := hB_fin.mem_toFinset.mp hη
          simp only [ℱ, hηB, ↓reduceDIte] at hR
          exact (hex_fin_rays η hηB).choose_spec.1 R hR)
        (fun η hη ↦ by
          have hηB : η ∈ B := hB_fin.mem_toFinset.mp hη
          simp only [ℱ, hηB, ↓reduceDIte]
          exact (hex_fin_rays η hηB).choose_spec.2.1)
    have htsum_eq : (∑' η : B, η.1.inDegree) = ((∑ η ∈ B_fin, (ℱ η).card : ℕ) : ℕ∞) := by
      let _ : Fintype B := hB_fin.fintype
      rw [tsum_fintype, Nat.cast_sum]
      have hsum_B : (∑ η : B, η.1.inDegree) = ∑ η ∈ B_fin, η.inDegree := by
        rw [← Finset.sum_coe_sort B_fin]
        refine Finset.sum_equiv (Equiv.subtypeEquivRight fun η ↦ hB_fin.mem_toFinset.symm)
          (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      rw [hsum_B]
      refine Finset.sum_congr rfl fun η hη ↦ ?_
      have hηB : η ∈ B := hB_fin.mem_toFinset.mp hη
      simp only [ℱ, hηB, ↓reduceDIte]
      exact (hex_fin_rays η hηB).choose_spec.2.2.symm
    rw [deltaInDegree_def]
    refine le_trans (iInf₂_le B hω_B) ?_
    refine le_trans (iInf_le _ hB_sub) ?_
    refine le_trans (iInf₂_le (S_core : Set V) hA_sep_B) ?_
    refine le_trans (iInf_le _ hdom_sep_B) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, htsum_eq, ← Nat.cast_add]
    exact Nat.cast_le.mpr hcard_nat

end ExhaustingDelta

end Papers.arxiv_2412_01514
