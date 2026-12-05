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


public import Papers.arxiv_2412_01514.ExhaustingSequencesDelta
public import Papers.arxiv_2412_01514.WeakExhausting

/-!
# Helper Lemmas for the Upper Bound of Theorem `\label{thm:exhausting}`

Monotonicity lemmas, single-ray separation, topological enumeration of finite end sets, and
tail-reachability rays (Claim 0) supporting the upper bound construction for Theorem
`\label{thm:exhausting}` of Matthias Hamann and Karl Heuer, *"An end degree for digraphs"*
(`arXiv:2412.01514v2`).
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section ExhaustingUpperHelpers
variable {V : Type*}

/-- Advancing the index along a parameterized ray shrinks the vertex set of its tail. -/
lemma paramRay_rayTail_mono_idx {D : Digraph V} (r : ParamRay D) {a b : ℕ} (hab : a ≤ b) :
    (r.toSubgraph.rayTail (r b)).verts ⊆ (r.toSubgraph.rayTail (r a)).verts := by
  rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]
  rintro _ ⟨s, rfl⟩
  exact ⟨s + (b - a), congrArg r.toFun (by omega)⟩

/-- Monotonicity of `SeparatesEnds` with respect to enlarging the separator set. -/
lemma separatesEnds_mono_sep {D : Digraph V}
    {A B : Set D.End} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) (hsep : SeparatesEnds D A B S₁) :
    SeparatesEnds D A B S₂ := by
  intro ω hω R hR
  obtain ⟨x, hx, hx_sep⟩ := hsep ω hω R hR
  refine ⟨x, hx, fun η hη P hP hst ↦ ?_⟩
  obtain ⟨v, hvP, hvS⟩ := hx_sep η hη P hP hst
  exact ⟨v, hvP, hsub hvS⟩

/-- Monotonicity of `SeparatesSetFromEnds` in the vertex set, end set, and separator. -/
lemma separatesSetFromEnds_mono_sep {D : Digraph V} {W₁ W₂ : Set V} {B₁ B₂ : Set D.End}
    {S₁ S₂ : Set V} (hW : W₂ ⊆ W₁) (hB : B₂ ⊆ B₁) (hS : S₁ ⊆ S₂)
    (hsep : SeparatesSetFromEnds D W₁ B₁ S₁) :
    SeparatesSetFromEnds D W₂ B₂ S₂ := by
  intro ω hω R hR
  obtain ⟨x, hx, hx_sep⟩ := hsep ω (hB hω) R hR
  refine ⟨x, hx, ?_⟩
  rw [separatesVertices_def] at hx_sep ⊢
  intro P hP
  rcases hP with ⟨p, hp_eq, hps, hpe, _⟩
  obtain ⟨P', hP'_ab, hP'_le⟩ := exists_abDipath_of_walk (H := p.toSubgraph) hps ⟨0, rfl⟩ (hW hpe)
    (by
      have hall : ∀ (n : ℕ) (hn : n < p.len + 1),
          ReflTransGen p.toSubgraph.Adj (p.toFun 0) (p.toFun ⟨n, hn⟩) := by
        intro n; induction n with
        | zero => intro _; exact .refl
        | succ k ih =>
          intro hk
          exact (ih (Nat.lt_of_succ_lt hk)).tail ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, rfl, rfl⟩
      exact hall p.len (Nat.lt_succ_self _))
  obtain ⟨v, hvP', hvS⟩ := hx_sep P' hP'_ab
  exact ⟨v, hp_eq ▸ hP'_le.1 hvP', hS hvS⟩

/-- Any subsegment of a parameterized dipath avoiding `S` witnesses `ReachableAvoiding`. -/
lemma paramDipath_reachableAvoiding {D : Digraph V} (p : ParamDipath D) {S : Set V}
    (hdisj : Disjoint p.toSubgraph.verts S) {a b : Fin (p.len + 1)} (hab : a ≤ b) :
    TauCeti.ReachableAvoiding D.AdjHom S (p.toFun a) (p.toFun b) := by
  obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le (show a.1 ≤ b.1 from hab)
  induction δ generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact TauCeti.ReachableAvoiding.refl fun hS ↦ Set.disjoint_left.mp hdisj ⟨a, rfl⟩ hS
  | succ s ih =>
    let prev : Fin (p.len + 1) := ⟨a.1 + s, by omega⟩
    have hadj : D.Adj (p.toFun prev) (p.toFun b) := by
      have h := p.adj' ⟨a.1 + s, by omega⟩
      have hb_eq : (⟨a.1 + s, by omega⟩ : Fin p.len).succ = b := Fin.ext (by dsimp; omega)
      rwa [hb_eq] at h
    exact (ih (b := prev) (by change a.1 ≤ a.1 + s; omega) rfl).tail ⟨hadj⟩
      fun hS ↦ Set.disjoint_left.mp hdisj ⟨b, rfl⟩ hS

/-- Any subsegment of a parameterized dipath yields reachability inside the dipath. -/
lemma paramDipath_reflTransGen_sub {D : Digraph V} (p : ParamDipath D)
    {a b : Fin (p.len + 1)} (hab : a ≤ b) :
    ReflTransGen p.toSubgraph.Adj (p.toFun a) (p.toFun b) := by
  obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le (show a.1 ≤ b.1 from hab)
  induction δ generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega); subst heq; exact .refl
  | succ s ih =>
    let prev : Fin (p.len + 1) := ⟨a.1 + s, by omega⟩
    have hadj : p.toSubgraph.Adj (p.toFun prev) (p.toFun b) :=
      ⟨⟨a.1 + s, by omega⟩, rfl, congrArg p.toFun (Fin.ext (by dsimp; omega))⟩
    exact (ih (b := prev) (by change a.1 ≤ a.1 + s; omega) rfl).tail hadj

/-- `weakDominatingVertices` is monotone along the end domination order when `ω` has rays. -/
lemma weakDominatingVertices_mono {D : Digraph V} {η ω : D.End}
    (hle : η ≤ ω) (hω_ne : ω.rays.Nonempty) :
    weakDominatingVertices η ⊆ weakDominatingVertices ω := by
  classical
  rw [weakDominatingVertices_def, weakDominatingVertices_def]
  rintro v ⟨⟨P₀, hP₀⟩, hfan_η⟩
  obtain ⟨Q₀, hQ₀⟩ := hω_ne
  have hdom_P₀Q₀ : RayDominates D P₀ Q₀ := by
    rcases hP₀ with ⟨_, h1, hP₀_eq⟩
    rcases hQ₀ with ⟨_, h2, hQ₀_eq⟩
    exact (End.mk_le_mk_iff h1 h2).mp (hP₀_eq.symm ▸ hQ₀_eq.symm ▸ hle)
  refine ⟨⟨Q₀, hQ₀⟩, fun R hR ↦ ?_⟩
  rw [Digraph.exists_infiniteFan_iff]
  intro S hS hvS
  have hℱ := (Digraph.exists_infiniteFan_iff D v P₀.verts).mp (hfan_η P₀ hP₀)
  let p₀ := (paramRayEquiv D).symm ⟨P₀, hP₀.1⟩
  have hp₀_eq : p₀.toSubgraph = P₀ :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨P₀, hP₀.1⟩)
  have hdom : RayDominates D P₀ R := hdom_P₀Q₀.trans (.inl hQ₀.1) (end_rays_dominate hQ₀ hR)
  rw [rayDominates_iff_forall_finite_reachableAvoiding] at hdom
  obtain ⟨k_S, _, hk_S⟩ := exists_paramRay_index_gt_finite p₀ (S ∪ {v})
    (hS.union (Set.finite_singleton v)) 0
  let S_init : Set V := (S ∪ {p₀ s | s < k_S}) \ {v}
  have hS_init_fin : S_init.Finite :=
    (hS.union ((Set.finite_lt_nat k_S).image p₀.toFun)).sdiff
  obtain ⟨y, hyP, hy_walk⟩ := hℱ S_init hS_init_fin fun h ↦ h.2 rfl
  have hy_p₀ : y ∈ p₀.toSubgraph.verts := by rw [hp₀_eq]; exact hyP.1
  rcases hy_p₀ with ⟨ty, rfl⟩
  have hy_not_Sinit : p₀ ty ∉ S_init := by
    rcases TauCeti.reachableAvoiding_def.mp hy_walk with ⟨w, hw⟩
    exact hw (p₀ ty) (@Quiver.Path.end_mem_vertices _ ⟨D.AdjHom⟩ _ _ w)
  have hk_le_ty : k_S ≤ ty := by
    by_contra hlt
    exact hy_not_Sinit ⟨Or.inr ⟨ty, not_le.mp hlt, rfl⟩, hyP.2⟩
  let S' : Set V := S ∪ {v} ∪ {p₀ s | s < ty}
  have hS'_fin : S'.Finite :=
    (hS.union (Set.finite_singleton v)).union ((Set.finite_lt_nat ty).image p₀.toFun)
  obtain ⟨w, hwP, z, hzR, hwz⟩ := hdom S' hS'_fin
  have hw_p₀ : w ∈ p₀.toSubgraph.verts := by rw [hp₀_eq]; exact hwP.1
  rcases hw_p₀ with ⟨tw, htw⟩
  have hty_le : ty ≤ tw := by
    by_contra hlt; exact hwP.2 (Or.inr ⟨tw, not_le.mp hlt, htw⟩)
  have hwalk_yw : TauCeti.ReachableAvoiding D.AdjHom S (p₀ ty) w := by
    rw [← htw]
    exact paramRay_avoid_step_walk p₀ hty_le fun s hs _ hS_s ↦ by
      have := hk_S s (Or.inl hS_s); omega
  have hS_sub_init : S ⊆ S_init := fun x hx ↦ ⟨Or.inl hx, fun hxv ↦ hvS (hxv ▸ hx)⟩
  have hS_sub_S' : S ⊆ S' := fun x hx ↦ Or.inl (Or.inl hx)
  have hwalk_vz : TauCeti.ReachableAvoiding D.AdjHom S v z :=
    ((hy_walk.mono hS_sub_init).trans hwalk_yw).trans (hwz.mono hS_sub_S')
  exact ⟨z, ⟨hzR.1, fun hzv ↦ hzR.2 (Or.inl (Or.inr hzv))⟩, hwalk_vz⟩

/-- A finite separator blocking rays in `μ` from one tail of a ray in `ν` separates `{μ}`
from `{ν}`. -/
lemma separatesEnds_of_single_ray {D : Digraph V} {F : Set V} (hF : F.Finite)
    {μ ν : D.End} {R₀ : Subgraph D} (hR₀ : R₀ ∈ ν.rays)
    (hsep_R₀ : ∃ x₀ ∈ R₀.verts, ∀ Q ∈ μ.rays,
      (∃ v₀ ∈ Q.verts, Q.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R₀.rayTail x₀).verts) →
      (Q.verts ∩ F).Nonempty) :
    SeparatesEnds D {μ} {ν} F := by
  classical
  obtain ⟨x₀, hx₀R, hx₀_sep⟩ := hsep_R₀
  let r₀ := (paramRayEquiv D).symm ⟨R₀, hR₀.1⟩
  have hr₀_eq : r₀.toSubgraph = R₀ :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R₀, hR₀.1⟩)
  rcases (hr₀_eq.symm ▸ hx₀R : x₀ ∈ r₀.toSubgraph.verts) with ⟨m₀, rfl⟩
  rintro ν' hν_mem R' hR'
  rw [Set.mem_singleton_iff] at hν_mem; subst ν'
  let r' := (paramRayEquiv D).symm ⟨R', hR'.1⟩
  have hr'_eq : r'.toSubgraph = R' :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R', hR'.1⟩)
  obtain ⟨k_F, _, hk_F⟩ := exists_paramRay_index_gt_finite r' F hF 0
  have hdom : RayDominates D R₀ R' := end_rays_dominate hR₀ hR'
  rw [rayDominates_iff_forall_finite_reachableAvoiding] at hdom
  let F' : Set V := F ∪ (r₀ '' {t | t < m₀}) ∪ (r' '' {t | t < k_F})
  have hF'_fin : F'.Finite :=
    (hF.union ((Set.finite_lt_nat m₀).image r₀.toFun)).union
      ((Set.finite_lt_nat k_F).image r'.toFun)
  obtain ⟨a, ha, b, hb, hab⟩ := hdom F' hF'_fin
  rcases (hr₀_eq.symm ▸ ha.1 : a ∈ r₀.toSubgraph.verts) with ⟨ta, hta⟩
  rcases (hr'_eq.symm ▸ hb.1 : b ∈ r'.toSubgraph.verts) with ⟨tb, htb⟩
  have hm₀_le : m₀ ≤ ta := by
    by_contra hlt; exact ha.2 (Or.inl (Or.inr ⟨ta, not_le.mp hlt, hta⟩))
  have hkF_le : k_F ≤ tb := by
    by_contra hlt; exact hb.2 (Or.inr ⟨tb, not_le.mp hlt, htb⟩)
  refine ⟨b, hb.1, fun μ' hμ_mem Q hQ hst ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hμ_mem; subst μ'
  by_contra hnoF
  rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hnoF
  obtain ⟨v₀, hv₀Q, hv₀in, hv₀tail⟩ := hst
  let q := (paramRayEquiv D).symm ⟨Q, hQ.1⟩
  have hq_eq : q.toSubgraph = Q :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q, hQ.1⟩)
  have hv₀_q0 : v₀ = q 0 := (isRay_startVertex_iff q v₀).mp (hq_eq ▸ ⟨hv₀Q, hv₀in⟩)
  have hv₀_r' : v₀ ∈ (r'.toSubgraph.rayTail (r' tb)).verts := by rwa [hr'_eq, htb]
  rw [ParamRay.rayTail_eq] at hv₀_r'
  rcases hv₀_r' with ⟨dv, hdv⟩
  have hwalk1 : ReflTransGen (Subgraph.deleteVertices D F).Adj a b :=
    reachableAvoiding_to_reflTransGen_deleteVertices
      (hab.mono fun _ h ↦ Or.inl (Or.inl h))
  have hwalk2 : ReflTransGen (Subgraph.deleteVertices D F).Adj b (q 0) := by
    rw [← htb, ← hv₀_q0, ← hdv]
    exact reachableAvoiding_to_reflTransGen_deleteVertices
      (paramRay_avoid_step_walk r' (Nat.le_add_left tb dv) fun s hs _ hFs ↦ by
        have := hk_F s hFs; omega)
  have ha_del : a ∈ (Subgraph.deleteVertices D F).verts := fun haF ↦ ha.2 (Or.inl (Or.inl haF))
  obtain ⟨qNew, m_q, hqNew0, hqNew_sub, hqNew_end⟩ :=
    exists_ray_starting_at_of_walk_to_ray ha_del (hwalk1.trans hwalk2) q ⟨0, rfl⟩
  have hqNew_mem : qNew.toSubgraph ∈ μ.rays := by
    rcases hQ with ⟨_, hq_or, hQ_eq⟩
    refine ⟨qNew.isRay_toSubgraph, .inl qNew.isRay_toSubgraph, ?_⟩
    exact hqNew_end.trans ((congrArg (Quotient.mk (raySetoid D)) (Subtype.ext hq_eq)).trans hQ_eq)
  have hqNew_disj : Disjoint qNew.toSubgraph.verts F := by
    rw [Set.disjoint_left]
    intro z hz hzF
    rcases hqNew_sub hz with hzdel | hztail
    · exact hzdel hzF
    · exact Set.disjoint_left.mp hnoF (hq_eq ▸ (q.toSubgraph.rayTail_le (q m_q)).1 hztail) hzF
  have ha_tail : a ∈ (R₀.rayTail (r₀ m₀)).verts := by
    rw [← hr₀_eq, ← hta, ParamRay.rayTail_eq]
    exact ⟨ta - m₀, congrArg r₀.toFun (by omega)⟩
  obtain ⟨s, hs1, hs2⟩ := hx₀_sep qNew.toSubgraph hqNew_mem
    ⟨a, ⟨0, hqNew0⟩, ((isRay_startVertex_iff qNew a).mpr hqNew0.symm).2, ha_tail⟩
  exact Set.disjoint_left.mp hqNew_disj hs1 hs2

/-- Any finite subset of a partial order admits a linear-extension enumeration. -/
lemma exists_topological_enum {α : Type*} [PartialOrder α] :
    ∀ (n : ℕ) (s : Finset α), s.card = n →
      ∃ η : Fin n → α, Function.Injective η ∧ Set.range η = (s : Set α) ∧
        ∀ i j : Fin n, η i ≤ η j → i ≤ j := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs
    have hs_eq : s = ∅ := Finset.card_eq_zero.mp hs
    subst hs_eq
    refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_, fun i ↦ i.elim0⟩
    ext x; simp
  | succ m ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx_mem, hx_min⟩ := s.exists_minimal hne
    have hcard_erase : (s.erase x).card = m := by
      rw [Finset.card_erase_of_mem hx_mem, hs]; omega
    obtain ⟨η', hη'_inj, hη'_range, hη'_ord⟩ := ih (s.erase x) hcard_erase
    let η : Fin (m + 1) → α := Fin.cons x η'
    have hη'_mem : ∀ i : Fin m, η' i ∈ s.erase x := fun i ↦ by
      have : η' i ∈ (s.erase x : Set α) := by rw [← hη'_range]; exact ⟨i, rfl⟩
      exact Finset.mem_coe.mp this
    refine ⟨η, ?_, ?_, ?_⟩
    · intro i j hij
      refine Fin.cases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i hij
      · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j hij
        exfalso
        have hmem := hη'_mem j'
        have heq : x = η' j' := hij
        exact (Finset.mem_erase.mp hmem).1 heq.symm
      · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j hij
        · exfalso
          have hmem := hη'_mem i'
          have heq : η' i' = x := hij
          exact (Finset.mem_erase.mp hmem).1 heq
        · exact congrArg Fin.succ (hη'_inj hij)
    · ext y
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases hx_mem (fun i' ↦ (Finset.mem_erase.mp (hη'_mem i')).2) i
      · intro hy
        by_cases hyx : y = x
        · exact ⟨0, hyx.symm⟩
        · have hy_er : y ∈ (s.erase x : Set α) :=
          Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyx, hy⟩)
          rw [← hη'_range] at hy_er
          rcases hy_er with ⟨i', rfl⟩
          exact ⟨i'.succ, rfl⟩
    · intro i j hle
      refine Fin.cases (fun _ ↦ Fin.zero_le j) (fun i' ↦ ?_) i hle
      refine Fin.cases (fun hle' ↦ ?_) (fun j' hle' ↦ ?_) j
      · exfalso
        have hmem := hη'_mem i'
        have hx_le : x ≤ η' i' := hx_min (Finset.mem_erase.mp hmem).2 hle'
        exact (Finset.mem_erase.mp hmem).1 (le_antisymm hle' hx_le)
      · exact Fin.succ_le_succ_iff.mpr (hη'_ord i' j' hle')

private lemma reachableAvoiding_split_of_separatesVertices {D : Digraph V} {A B S F : Set V}
    {a b : V} (haA : a ∈ A) (hbB : b ∈ B) (hsep : SeparatesVertices D A B F)
    (hreach : TauCeti.ReachableAvoiding D.AdjHom S a b) :
    ∃ z ∈ F, TauCeti.ReachableAvoiding D.AdjHom S a z ∧
      TauCeti.ReachableAvoiding D.AdjHom S z b := by
  have haS : a ∉ S := by
    rcases TauCeti.reachableAvoiding_def.mp hreach with ⟨w, hw⟩
    exact hw a (@Quiver.Path.start_mem_vertices _ ⟨D.AdjHom⟩ _ _ w)
  have hrt : ReflTransGen (Subgraph.deleteVertices D S).Adj a b :=
    reachableAvoiding_to_reflTransGen_deleteVertices hreach
  obtain ⟨p, hp_le, hps, hpe⟩ := Subgraph.exists_paramDipath_of_reflTransGen haS hrt
  have hp_disj : Disjoint p.toSubgraph.verts S :=
    Set.disjoint_left.mpr fun v hv hvS ↦ hp_le.1 hv hvS
  obtain ⟨P, hP_ab, hP_le⟩ := exists_abDipath_of_walk (H := p.toSubgraph) (hps ▸ haA)
    ⟨0, rfl⟩ (hpe ▸ hbB) (paramDipath_reflTransGen_sub p (Fin.zero_le _))
  rw [separatesVertices_def] at hsep
  obtain ⟨z, hzP, hzF⟩ := hsep P hP_ab
  rcases hP_le.1 hzP with ⟨k, rfl⟩
  refine ⟨p.toFun k, hzF, ?_, ?_⟩
  · rw [← hps]; exact paramDipath_reachableAvoiding p hp_disj (Fin.zero_le k)
  · rw [← hpe]; exact paramDipath_reachableAvoiding p hp_disj (Fin.le_last k)

/-- Claim 0 in Theorem `\label{thm:exhausting}`: each end in `B'` has a ray avoiding `S`
every vertex of which is reachable avoiding `S` from every tail of a fixed ray `R ∈ ω.rays`. -/
lemma exists_tail_reachable_rays {D : Digraph V} {ω : D.End}
    {S : Set V} (hS : S.Finite)
    {n : ℕ} (hn : 2 ≤ n) (η : Fin n → D.End)
    (hη_pos : ∀ j : Fin n, 1 ≤ (η j).inDegree)
    (hη_not_sep : ∀ j : Fin n, ¬SeparatesEnds D {η j} {ω} S)
    (hη_lt : ∀ j : Fin n, j.1 < n - 1 → η j < ω)
    (hη_last : η ⟨n - 1, by omega⟩ = ω)
    (R : ParamRay D) (hR : R.toSubgraph ∈ ω.rays) :
    ∃ r_init : Fin n → ParamRay D,
      (∀ j : Fin n, (r_init j).toSubgraph ∈ (η j).rays) ∧
      (∀ (j : Fin n) (t : ℕ), r_init j t ∉ S) ∧
      (∀ (j : Fin n) (m K : ℕ),
        ∃ u ∈ (R.toSubgraph.rayTail (R K)).verts,
          TauCeti.ReachableAvoiding D.AdjHom S u (r_init j m)) := by
  classical
  have hex_r0 : ∀ j : Fin n, ∃ r : ParamRay D,
      r.toSubgraph ∈ (η j).rays ∧ ∀ t : ℕ, r t ∉ S := fun j ↦ by
    have hne : (η j).rays.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : (η j).inDegree = 0 := by rw [end_inDegree_eq]; simp [hemp]
      have h1 := hη_pos j; rw [h0] at h1; exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) h1
    obtain ⟨Q, hQ⟩ := hne
    let q := (paramRayEquiv D).symm ⟨Q, hQ.1⟩
    have hq_eq : q.toSubgraph = Q :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q, hQ.1⟩)
    obtain ⟨k, _, hk⟩ := exists_paramRay_index_gt_finite q S hS 0
    refine ⟨shiftParamRay q k, ?_, fun t htS ↦ by have := hk (k + t) htS; omega⟩
    rw [shiftParamRay_toSubgraph]; exact rayTail_mem_rays (hq_eq.symm ▸ hQ) k
  choose r₀ hr₀_mem hr₀_notS using hex_r0
  have hex_lt : ∀ j : Fin n, j.1 < n - 1 →
      ∃ r : ParamRay D, r.toSubgraph ∈ (η j).rays ∧ (∀ t : ℕ, r t ∉ S) ∧
        (∀ m K : ℕ, ∃ u ∈ (R.toSubgraph.rayTail (R K)).verts,
          TauCeti.ReachableAvoiding D.AdjHom S u (r m)) := by
    intro j hj
    have hnot_dom : ¬RayDominates D R.toSubgraph (r₀ j).toSubgraph := by
      intro hdom
      rcases hR with ⟨_, hR_or, hR_eq⟩
      rcases hr₀_mem j with ⟨_, hr_or, hr_eq⟩
      have hle : ω ≤ η j := by
        rw [← hR_eq, ← hr_eq]; exact (End.mk_le_mk_iff hR_or hr_or).mpr hdom
      exact not_le_of_gt (hη_lt j hj) hle
    rw [rayDominates_iff_not_finite_separator] at hnot_dom
    push Not at hnot_dom
    obtain ⟨F, hF_fin, hF_sep⟩ := hnot_dom
    have hwalk_k : ∀ k : ℕ, ∃ (u : V) (t : ℕ),
        u ∈ (R.toSubgraph.rayTail (R k)).verts ∧
        TauCeti.ReachableAvoiding D.AdjHom S u (r₀ j t) := by
      intro k
      have hnot_R : ¬∀ Q ∈ (η j).rays,
          (∃ v₀ ∈ Q.verts, Q.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (R.toSubgraph.rayTail (R k)).verts) →
          (Q.verts ∩ S).Nonempty := fun h ↦
        hη_not_sep j (separatesEnds_of_single_ray hS hR ⟨R k, ⟨k, rfl⟩, h⟩)
      push Not at hnot_R
      obtain ⟨Q, hQ, ⟨v₀, hv₀Q, hv₀in, hv₀tail⟩, hQ_emp⟩ := hnot_R
      rw [← Set.disjoint_iff_inter_eq_empty] at hQ_emp
      let q := (paramRayEquiv D).symm ⟨Q, hQ.1⟩
      have hq_eq : q.toSubgraph = Q :=
        congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q, hQ.1⟩)
      have hv₀_q0 : v₀ = q 0 := (isRay_startVertex_iff q v₀).mp (hq_eq ▸ ⟨hv₀Q, hv₀in⟩)
      have hdom_Q : RayDominates D Q (r₀ j).toSubgraph := end_rays_dominate hQ (hr₀_mem j)
      rw [rayDominates_iff_forall_finite_reachableAvoiding] at hdom_Q
      obtain ⟨a, ha, b, hb, hab⟩ := hdom_Q S hS
      rcases (hq_eq.symm ▸ ha.1 : a ∈ q.toSubgraph.verts) with ⟨ma, hma⟩
      rcases hb.1 with ⟨tb, htb⟩
      have hq_walk : TauCeti.ReachableAvoiding D.AdjHom S v₀ a := by
        rw [hv₀_q0, ← hma]
        exact paramRay_avoid_step_walk q (Nat.zero_le ma) fun s _ _ hSs ↦
          Set.disjoint_left.mp hQ_emp (hq_eq ▸ ⟨s, rfl⟩) hSs
      exact ⟨v₀, tb, hv₀tail, htb.symm ▸ (hq_walk.trans hab)⟩
    choose u_k t_k hu_k hw_k using hwalk_k
    have hsplit : ∀ k : ℕ, ∃ z : F,
        TauCeti.ReachableAvoiding D.AdjHom S (u_k k) z.1 ∧
        TauCeti.ReachableAvoiding D.AdjHom S z.1 (r₀ j (t_k k)) := fun k ↦ by
      have hu_R : u_k k ∈ R.toSubgraph.verts := (R.toSubgraph.rayTail_le (R k)).1 (hu_k k)
      obtain ⟨z, hzF, h1, h2⟩ :=
        reachableAvoiding_split_of_separatesVertices hu_R
          (⟨t_k k, rfl⟩ : r₀ j (t_k k) ∈ (r₀ j).toSubgraph.verts) hF_sep (hw_k k)
      exact ⟨⟨z, hzF⟩, h1, h2⟩
    choose z_k hz_left hz_right using hsplit
    have : Finite F := hF_fin.to_subtype
    obtain ⟨z_star, hz_inf⟩ := Finite.exists_infinite_fiber z_k
    have hfib_inf : (z_k ⁻¹' {z_star}).Infinite := Set.infinite_coe_iff.mp hz_inf
    obtain ⟨k₀, hk₀⟩ := hfib_inf.nonempty
    have hz_k₀ : z_k k₀ = z_star := hk₀
    let r_new := shiftParamRay (r₀ j) (t_k k₀)
    refine ⟨r_new, ?_, fun t ↦ hr₀_notS j _, fun m K ↦ ?_⟩
    · rw [shiftParamRay_toSubgraph]; exact rayTail_mem_rays (hr₀_mem j) (t_k k₀)
    · obtain ⟨k, hk_fib, hk_ge⟩ := (hfib_inf.sdiff (Set.finite_lt_nat K)).nonempty
      have hKk : K ≤ k := not_lt.mp hk_ge
      have hzk_eq : z_k k = z_star := hk_fib
      refine ⟨u_k k, paramRay_rayTail_mono_idx R hKk (hu_k k), ?_⟩
      have h1 : TauCeti.ReachableAvoiding D.AdjHom S (u_k k) z_star.1 := hzk_eq ▸ hz_left k
      have h2 : TauCeti.ReachableAvoiding D.AdjHom S z_star.1 (r₀ j (t_k k₀)) :=
        hz_k₀ ▸ hz_right k₀
      have h3 : TauCeti.ReachableAvoiding D.AdjHom S (r₀ j (t_k k₀)) (r_new m) :=
        paramRay_avoid_step_walk (r₀ j) (Nat.le_add_right (t_k k₀) m) fun s _ _ ↦ hr₀_notS j s
      exact (h1.trans h2).trans h3
  let j₀ : Fin n := ⟨0, by omega⟩
  have hj₀ : j₀.1 < n - 1 := by dsimp [j₀]; omega
  obtain ⟨r_j0, hr_j0_mem, _, hr_j0_reach⟩ := hex_lt j₀ hj₀
  have hex_last : ∃ r : ParamRay D, r.toSubgraph ∈ (η ⟨n - 1, by omega⟩).rays ∧
      (∀ t : ℕ, r t ∉ S) ∧ (∀ m K : ℕ, ∃ u ∈ (R.toSubgraph.rayTail (R K)).verts,
        TauCeti.ReachableAvoiding D.AdjHom S u (r m)) := by
    let jL : Fin n := ⟨n - 1, by omega⟩
    have hdom : RayDominates D r_j0.toSubgraph (r₀ jL).toSubgraph := by
      rcases hr_j0_mem with ⟨_, h1, heq1⟩
      rcases hr₀_mem jL with ⟨_, h2, heq2⟩
      exact (End.mk_le_mk_iff h1 h2).mp
        (heq1.symm ▸ heq2.symm ▸ (hη_last.symm ▸ le_of_lt (hη_lt j₀ hj₀)))
    rw [rayDominates_iff_forall_finite_reachableAvoiding] at hdom
    obtain ⟨a, ha, b, hb, hab⟩ := hdom S hS
    rcases ha.1 with ⟨ma, hma⟩
    rcases hb.1 with ⟨tb, htb⟩
    let r_new := shiftParamRay (r₀ jL) tb
    refine ⟨r_new, ?_, fun t ↦ hr₀_notS jL _, fun m K ↦ ?_⟩
    · rw [shiftParamRay_toSubgraph]; exact rayTail_mem_rays (hr₀_mem jL) tb
    · obtain ⟨u, hu, hura⟩ := hr_j0_reach ma K
      have h3 : TauCeti.ReachableAvoiding D.AdjHom S (r₀ jL tb) (r_new m) :=
        paramRay_avoid_step_walk (r₀ jL) (Nat.le_add_right tb m) fun s _ _ ↦ hr₀_notS jL s
      exact ⟨u, hu, (hura.trans (hma ▸ htb ▸ hab)).trans h3⟩
  let r_init : Fin n → ParamRay D := fun j ↦
    if h : j.1 < n - 1 then (hex_lt j h).choose else hex_last.choose
  refine ⟨r_init, fun j ↦ ?_, fun j t ↦ ?_, fun j m K ↦ ?_⟩
  · by_cases h : j.1 < n - 1
    · simp only [r_init, h, ↓reduceDIte]; exact (hex_lt j h).choose_spec.1
    · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by have := j.2; dsimp only; omega)
      simp only [r_init, h, ↓reduceDIte]; rw [hj_eq]; exact hex_last.choose_spec.1
  · by_cases h : j.1 < n - 1
    · simp only [r_init, h, ↓reduceDIte]; exact (hex_lt j h).choose_spec.2.1 t
    · simp only [r_init, h, ↓reduceDIte]; exact hex_last.choose_spec.2.1 t
  · by_cases h : j.1 < n - 1
    · simp only [r_init, h, ↓reduceDIte]; exact (hex_lt j h).choose_spec.2.2 m K
    · simp only [r_init, h, ↓reduceDIte]; exact hex_last.choose_spec.2.2 m K


end ExhaustingUpperHelpers

end Papers.arxiv_2412_01514
