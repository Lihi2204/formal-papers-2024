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

public import Papers.arxiv_2412_01514.DominatingEquivalence
public import Papers.arxiv_2412_01514.WeakExhaustingCut

/-!
# Weakly Exhausting Sequences (`\label{lem:weakExh}`)

Formalization of Lemma `\label{lem:weakExh}` (lines 761–791) from Section 5
(`\label{sec:endsequence}`) of Matthias Hamann and Karl Heuer, *"An end degree for digraphs"*
(`arXiv:2412.01514v2`).
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section MainLemmas
variable {V : Type*}

private lemma lem_weakExh_with_rays_weakDom {D : Digraph V} {ω : D.End}
    (hω_pos : 1 ≤ ω.inDegree) (hω_lt_top : ω.inDegree < ⊤)
    {S : Set V} (hS_fin : S.Finite)
    (hS_sep_ends : SeparatesEnds D (strictlyDominatedRayEnds ω) {ω} S)
    (hS_sep_dom : SeparatesSetFromEnds D (weakDominatingVertices ω) {ω} S) :
    ∃ (U : ℕ → Finset V) (d : ℕ) (r : Fin d → ParamRay D) (t_seq : ℕ → Fin d → ℕ),
      ω.inDegree = d ∧
      (∀ a : Fin d, (r a).toSubgraph ∈ ω.rays) ∧
      (Pairwise fun a b : Fin d ↦ (r a).toSubgraph.VertexDisjoint (r b).toSubgraph) ∧
      (∀ (a : Fin d) (n : ℕ), r a n ∉ S) ∧
      (∀ (i : ℕ) (a : Fin d), t_seq i a < t_seq (i + 1) a) ∧
      (∀ i : ℕ, (U i : Set V) = Set.range (fun a : Fin d ↦ r a (t_seq i a))) ∧
      (∀ i : ℕ, ((U i).card : ℕ∞) = ω.inDegree) ∧
      (∀ R ∈ ω.rays, ∃ i : ℕ, (R.verts ∩ (U i : Set V)).Nonempty) ∧
      (∀ R ∈ ω.rays, ∀ i : ℕ,
        (R.verts ∩ (U i : Set V)).Nonempty → Disjoint R.verts S →
        (R.verts ∩ (U (i + 1) : Set V)).Nonempty) := by
  classical
  obtain ⟨d, hd_eq_symm⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hω_lt_top)
  have hd_eq : ω.inDegree = d := hd_eq_symm.symm
  have hd_pos : 1 ≤ d := by
    rw [hd_eq] at hω_pos; exact Nat.cast_le.mp hω_pos
  obtain ⟨ℱ, hℱ_sub, hℱ_disj, hℱ_card⟩ := inDegree_attained D ω
  rw [hd_eq] at hℱ_card
  have hℱ_fin : ℱ.Finite := Set.finite_of_encard_eq_coe hℱ_card
  let ℱ_finset : Finset (Subgraph D) := hℱ_fin.toFinset
  have hℱ_finset_card : ℱ_finset.card = d := by
    have : (ℱ_finset.card : ℕ∞) = d := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]; exact hℱ_card
    exact Nat.cast_injective this
  let equiv_ℱ : Fin d ≃ ℱ_finset := (ℱ_finset.equivFinOfCardEq hℱ_finset_card).symm
  let r₀ : Fin d → ParamRay D := fun a ↦
    (paramRayEquiv D).symm ⟨(equiv_ℱ a).1, (hℱ_sub (hℱ_fin.mem_toFinset.mp (equiv_ℱ a).2)).1⟩
  have hr₀_eq : ∀ a : Fin d, (r₀ a).toSubgraph = (equiv_ℱ a).1 := fun a ↦
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply _)
  have hr₀_mem : ∀ a : Fin d, (r₀ a).toSubgraph ∈ ω.rays := fun a ↦ by
    rw [hr₀_eq]; exact hℱ_sub (hℱ_fin.mem_toFinset.mp (equiv_ℱ a).2)
  have hr₀_disj : Pairwise fun a b : Fin d ↦
      (r₀ a).toSubgraph.VertexDisjoint (r₀ b).toSubgraph := by
    intro a b hne
    rw [hr₀_eq, hr₀_eq]
    refine hℱ_disj (hℱ_fin.mem_toFinset.mp (equiv_ℱ a).2) (hℱ_fin.mem_toFinset.mp (equiv_ℱ b).2) ?_
    intro heq
    exact hne (equiv_ℱ.injective (Subtype.ext heq))
  have hex_shift_S : ∀ a : Fin d, ∃ m : ℕ, ∀ n ≥ m, r₀ a n ∉ S := fun a ↦ by
    obtain ⟨m, _, hm⟩ := exists_paramRay_index_gt_finite (r₀ a) S hS_fin 0
    exact ⟨m, fun n hn hS ↦ by have := hm n hS; omega⟩
  choose m_S hm_S using hex_shift_S
  let r₁ : Fin d → ParamRay D := fun a ↦ shiftParamRay (r₀ a) (m_S a)
  have hr₁_eq : ∀ a : Fin d, (r₁ a).toSubgraph = (r₀ a).toSubgraph.rayTail (r₀ a (m_S a)) :=
    fun a ↦ shiftParamRay_toSubgraph (r₀ a) (m_S a)
  have hr₁_mem : ∀ a : Fin d, (r₁ a).toSubgraph ∈ ω.rays := fun a ↦ by
    rw [hr₁_eq]; exact rayTail_mem_rays (hr₀_mem a) (m_S a)
  have hr₁_notS : ∀ (a : Fin d) (n : ℕ), r₁ a n ∉ S := fun a n ↦
    hm_S a (m_S a + n) (Nat.le_add_right _ _)
  have hr₁_disj : Pairwise fun a b : Fin d ↦
      (r₁ a).toSubgraph.VertexDisjoint (r₁ b).toSubgraph := by
    intro a b hne
    rw [Subgraph.vertexDisjoint_def, hr₁_eq, hr₁_eq]
    exact (hr₀_disj hne).mono ((r₀ a).toSubgraph.rayTail_le _).1
      ((r₀ b).toSubgraph.rayTail_le _).1
  have hex_shift_both : ∀ a : Fin d, ∃ m : ℕ,
      SeparatesVertices D ((r₁ a).toSubgraph.rayTail (r₁ a m)).verts
        (weakDominatingVertices ω) S ∧
      ∀ η ∈ strictlyDominatedRayEnds ω, ∀ P ∈ η.rays,
        (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ ((r₁ a).toSubgraph.rayTail (r₁ a m)).verts) →
        (P.verts ∩ S).Nonempty := by
    intro a
    obtain ⟨v₁, hv₁, hsep_dom⟩ := hS_sep_dom ω (Set.mem_singleton ω) (r₁ a).toSubgraph (hr₁_mem a)
    obtain ⟨v₂, hv₂, hsep_end⟩ :=
      hS_sep_ends ω (Set.mem_singleton ω) (r₁ a).toSubgraph (hr₁_mem a)
    rcases hv₁ with ⟨m₁, rfl⟩
    rcases hv₂ with ⟨m₂, rfl⟩
    refine ⟨max m₁ m₂, ?_, fun η hη P hP ⟨v₀, hv₀P, hv₀in, hv₀r⟩ ↦ ?_⟩
    · intro P hP
      rcases hP with ⟨p, hp_eq, hps, hpe, _⟩
      have hsub : ((r₁ a).toSubgraph.rayTail (r₁ a (max m₁ m₂))).verts ⊆
          ((r₁ a).toSubgraph.rayTail (r₁ a m₁)).verts := by
        rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]
        rintro _ ⟨s, rfl⟩
        exact ⟨s + (max m₁ m₂ - m₁), congrArg (r₁ a).toFun (by omega)⟩
      have hwalk : ReflTransGen P.Adj p.startVertex p.endVertex := by
        have hall : ∀ (n : ℕ) (hn : n < p.len + 1),
            ReflTransGen P.Adj (p.toFun 0) (p.toFun ⟨n, hn⟩) := by
          intro n; induction n with
          | zero => intro _; exact .refl
          | succ s ih =>
            intro hs
            have hadj_p : p.toSubgraph.Adj
                (p.toFun ⟨s, Nat.lt_of_succ_lt hs⟩) (p.toFun ⟨s + 1, hs⟩) :=
              ⟨⟨s, Nat.lt_of_succ_lt_succ hs⟩, rfl, rfl⟩
            exact (ih (Nat.lt_of_succ_lt hs)).tail (hp_eq ▸ hadj_p)
        exact hall p.len (Nat.lt_succ_self _)
      obtain ⟨P', hP'_ab, hP'_le⟩ := exists_abDipath_of_walk (H := P)
        (A := ((r₁ a).toSubgraph.rayTail (r₁ a m₁)).verts)
        (B := weakDominatingVertices ω)
        (hsub hps) (hp_eq ▸ ⟨0, rfl⟩) hpe hwalk
      obtain ⟨s, hsP', hsS⟩ := hsep_dom P' hP'_ab
      exact ⟨s, hP'_le.1 hsP', hsS⟩
    · have hsub : ((r₁ a).toSubgraph.rayTail (r₁ a (max m₁ m₂))).verts ⊆
          ((r₁ a).toSubgraph.rayTail (r₁ a m₂)).verts := by
        rw [ParamRay.rayTail_eq, ParamRay.rayTail_eq]
        rintro _ ⟨s, rfl⟩
        exact ⟨s + (max m₁ m₂ - m₂), congrArg (r₁ a).toFun (by omega)⟩
      exact hsep_end η hη P hP ⟨v₀, hv₀P, hv₀in, hsub hv₀r⟩
  choose m_dom hm_dom hm_end using hex_shift_both
  let r : Fin d → ParamRay D := fun a ↦ shiftParamRay (r₁ a) (m_dom a)
  have hr_eq : ∀ a : Fin d, (r a).toSubgraph = (r₁ a).toSubgraph.rayTail (r₁ a (m_dom a)) :=
    fun a ↦ shiftParamRay_toSubgraph (r₁ a) (m_dom a)
  have hr_mem : ∀ a : Fin d, (r a).toSubgraph ∈ ω.rays := fun a ↦ by
    rw [hr_eq]; exact rayTail_mem_rays (hr₁_mem a) (m_dom a)
  have hr_notS : ∀ (a : Fin d) (n : ℕ), r a n ∉ S := fun a n ↦
    hr₁_notS a (m_dom a + n)
  have hr_disj : Pairwise fun a b : Fin d ↦
      (r a).toSubgraph.VertexDisjoint (r b).toSubgraph := by
    intro a b hne
    rw [Subgraph.vertexDisjoint_def, hr_eq, hr_eq]
    exact (hr₁_disj hne).mono ((r₁ a).toSubgraph.rayTail_le _).1
      ((r₁ b).toSubgraph.rayTail_le _).1
  have hr_sep_dom : ∀ a : Fin d,
      SeparatesVertices D (r a).toSubgraph.verts (weakDominatingVertices ω) S := fun a ↦ by
    rw [hr_eq]; exact hm_dom a
  have hr_sep_ends : ∀ (a : Fin d) (η : D.End), η ∈ strictlyDominatedRayEnds ω →
      ∀ P ∈ η.rays, (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (r a).toSubgraph.verts) →
      (P.verts ∩ S).Nonempty := fun a η hη P hP ⟨v₀, hv₀P, hv₀in, hv₀r⟩ ↦
    hm_end a η hη P hP ⟨v₀, hv₀P, hv₀in, hr_eq a ▸ hv₀r⟩
  let stepCut : (t_curr : Fin d → ℕ) → { p : ℕ × (Fin d → ℕ) //
      1 + Finset.univ.sup t_curr ≤ p.1 ∧
      (∀ a : Fin d, t_curr a < p.2 a ∧ p.2 a ≤ p.1) ∧
      (Subgraph.deleteVertices D S).spanningCoe.SeparatesVertices
        (Set.range fun a : Fin d ↦ r a (t_curr a))
        {z | ∃ (a : Fin d) (j : ℕ), p.1 ≤ j ∧ r a j = z}
        (Set.range fun a : Fin d ↦ r a (p.2 a)) } := fun t_curr ↦ by
    let h_ex := exists_next_cut_of_rays hd_pos hd_eq r hr_mem hr_disj hS_fin hr_notS
      hr_sep_ends hr_sep_dom t_curr
    let m := Classical.choose h_ex
    have hm_spec := Classical.choose_spec h_ex
    let W := Classical.choose hm_spec.2
    have hW_spec := Classical.choose_spec hm_spec.2
    have hex_tnext : ∀ a : Fin d, ∃ j : ℕ, t_curr a < j ∧ j ≤ m ∧ r a j ∈ W := by
      intro a
      have ht_lt_m : t_curr a < m := by
        have := Finset.le_sup (f := t_curr) (Finset.mem_univ a); omega
      let D_del := (Subgraph.deleteVertices D S).spanningCoe
      let p_seg : ParamDipath D_del :=
        { len := m - t_curr a,
          toFun := fun i ↦ r a (t_curr a + i.1),
          injective' := fun i j h ↦ by
            have := (r a).injective' h; exact Fin.ext (by omega),
          adj' := fun i ↦ ⟨hr_notS a _, hr_notS a _,
            by simpa [Nat.add_assoc] using (r a).adj' (t_curr a + i.1)⟩ }
      have hp_ab : p_seg.toSubgraph.IsABDipath
          (Set.range fun a' : Fin d ↦ r a' (t_curr a'))
          {z | ∃ (a' : Fin d) (j : ℕ), m ≤ j ∧ r a' j = z} := by
        refine ⟨p_seg, rfl, ⟨a, rfl⟩,
          ⟨a, m, le_rfl, congrArg (r a).toFun (by dsimp [p_seg]; omega)⟩,
          fun i hi0 hil ↦ ⟨?_, ?_⟩⟩
        · rintro ⟨a', ha'⟩
          have ha_eq : a' = a := by
            by_contra hne
            exact Set.disjoint_left.mp (hr_disj hne) ⟨t_curr a', ha'⟩ ⟨t_curr a + i.1, rfl⟩
          subst ha_eq
          have hinj : t_curr a' = t_curr a' + i.1 := (r a').injective' ha'
          apply hi0; apply Fin.ext; change i.1 = 0; omega
        · rintro ⟨a', j', hj', ha'⟩
          have ha_eq : a' = a := by
            by_contra hne
            exact Set.disjoint_left.mp (hr_disj hne) ⟨j', ha'⟩ ⟨t_curr a + i.1, rfl⟩
          subst ha_eq
          have hinj : j' = t_curr a' + i.1 := (r a').injective' ha'
          have hi_lt : i.1 < m - t_curr a' + 1 := i.2
          apply hil; apply Fin.ext; change i.1 = m - t_curr a'; omega
      obtain ⟨w_del, hw_seg, hw_W⟩ := hW_spec.2.1 p_seg.toSubgraph hp_ab
      rcases hw_seg with ⟨i, rfl⟩
      refine ⟨t_curr a + i.1, ?_, by have hi_lt : i.1 < m - t_curr a + 1 := i.2; omega, hw_W⟩
      by_contra hle
      have hi0 : i.1 = 0 := by omega
      have hmem_U : r a (t_curr a + i.1) ∈ Set.range fun a' : Fin d ↦ r a' (t_curr a') :=
        ⟨a, by rw [hi0, Nat.add_zero]⟩
      exact (hW_spec.1 hw_W).2 (Or.inr hmem_U)
    let t_next : Fin d → ℕ := fun a ↦ Classical.choose (hex_tnext a)
    have ht_next_spec : ∀ a : Fin d, t_curr a < t_next a ∧ t_next a ≤ m ∧ r a (t_next a) ∈ W :=
      fun a ↦ Classical.choose_spec (hex_tnext a)
    have hinj_next : Function.Injective (fun a : Fin d ↦ r a (t_next a)) := by
      intro a b hab; by_contra hne
      exact Set.disjoint_left.mp (hr_disj hne) ⟨t_next a, rfl⟩ ⟨t_next b, hab.symm⟩
    have hW_eq : W = Set.range (fun a : Fin d ↦ r a (t_next a)) := by
      have hsub : Set.range (fun a : Fin d ↦ r a (t_next a)) ⊆ W := by
        rintro _ ⟨a, rfl⟩; exact (ht_next_spec a).2.2
      have hW_fin : W.Finite := Set.encard_lt_top_iff.mp
        (lt_of_le_of_lt hW_spec.2.2 (ENat.natCast_lt_top d))
      have hcard_le : W.ncard ≤ (Set.range (fun a : Fin d ↦ r a (t_next a))).ncard := by
        rw [Set.ncard_range_of_injective hinj_next, Nat.card_eq_fintype_card, Fintype.card_fin]
        have : (W.ncard : ℕ∞) ≤ (d : ℕ∞) := by
          rw [Set.ncard_def, ENat.natCast_toNat
            (ne_of_lt (lt_of_le_of_lt hW_spec.2.2 (ENat.natCast_lt_top d)))]
          exact hW_spec.2.2
        exact Nat.cast_le.mp this
      exact (Set.eq_of_subset_of_ncard_le hsub hcard_le hW_fin).symm
    refine ⟨⟨m, t_next⟩, hm_spec.1, fun a ↦ ⟨(ht_next_spec a).1, (ht_next_spec a).2.1⟩, ?_⟩
    rw [← hW_eq]; exact hW_spec.2.1
  let t_seq : ℕ → (Fin d → ℕ) := Nat.rec (fun _ ↦ 0) fun _ prev ↦ (stepCut prev).1.2
  let m_seq : ℕ → ℕ := fun i ↦ (stepCut (t_seq i)).1.1
  let U : ℕ → Finset V := fun i ↦ Finset.univ.image (fun a : Fin d ↦ r a (t_seq i a))
  have ht_mono : ∀ (i : ℕ) (a : Fin d), i ≤ t_seq i a := by
    intro i; induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro a
      have hlt := ((stepCut (t_seq i)).2.2.1 a).1
      have hprev := ih a
      change t_seq i a < (stepCut (t_seq i)).1.2 a at hlt
      change i + 1 ≤ (stepCut (t_seq i)).1.2 a
      omega
  have hU_coe : ∀ i : ℕ, (U i : Set V) = Set.range (fun a : Fin d ↦ r a (t_seq i a)) := by
    intro i; ext v; simp [U]
  have hU_card : ∀ i : ℕ, ((U i).card : ℕ∞) = ω.inDegree := by
    intro i; rw [hd_eq]; congr 1
    have hinj : Function.Injective (fun a : Fin d ↦ r a (t_seq i a)) := by
      intro a b hab; by_contra hne
      exact Set.disjoint_left.mp (hr_disj hne) ⟨t_seq i a, rfl⟩ ⟨t_seq i b, hab.symm⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hstep_prop : ∀ R ∈ ω.rays, ∀ i : ℕ,
      (R.verts ∩ (U i : Set V)).Nonempty → Disjoint R.verts S →
      (R.verts ∩ (U (i + 1) : Set V)).Nonempty := by
    intro R hR i ⟨v, hvR, hvUi⟩ hR_disjS
    rw [hU_coe] at hvUi
    rcases hvUi with ⟨a₀, rfl⟩
    let r_R := (paramRayEquiv D).symm ⟨R, hR.1⟩
    have hr_R_eq : r_R.toSubgraph = R :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
    have hvr : r a₀ (t_seq i a₀) ∈ r_R.toSubgraph.verts := by rw [hr_R_eq]; exact hvR
    rcases hvr with ⟨n_v, hn_v⟩
    have hinf_inter : (R.verts ∩ ⋃ a : Fin d, (r a).toSubgraph.verts).Infinite :=
      ray_inter_union_maximal_rays_infinite hd_eq r hr_mem hr_disj hR
    have hex_a0 : ∃ a_w : Fin d, (R.verts ∩ (r a_w).toSubgraph.verts).Infinite := by
      by_contra hall; push Not at hall
      have hunion : R.verts ∩ ⋃ a : Fin d, (r a).toSubgraph.verts =
          ⋃ a : Fin d, (R.verts ∩ (r a).toSubgraph.verts) := Set.inter_iUnion _ _
      rw [hunion] at hinf_inter
      exact hinf_inter (Set.finite_iUnion hall)
    obtain ⟨a_w, hinf_r0⟩ := hex_a0
    let F_bad : Set V := {r_R s | s < n_v} ∪ {r a_w s | s < m_seq i}
    have hF_fin : F_bad.Finite :=
      ((Set.finite_lt_nat n_v).image r_R).union ((Set.finite_lt_nat (m_seq i)).image (r a_w))
    obtain ⟨w, hw_inter, hw_notF⟩ := (hinf_r0.sdiff hF_fin).nonempty
    have hwr : w ∈ r_R.toSubgraph.verts := by rw [hr_R_eq]; exact hw_inter.1
    rcases hwr with ⟨n_w, hn_w⟩
    have hnv_le : n_v ≤ n_w := by
      by_contra hlt; exact hw_notF (Or.inl ⟨n_w, not_le.mp hlt, hn_w⟩)
    rcases hw_inter.2 with ⟨j_w, hj_w⟩
    have hmw_le : m_seq i ≤ j_w := by
      by_contra hlt; exact hw_notF (Or.inr ⟨j_w, not_le.mp hlt, hj_w⟩)
    let D_del := (Subgraph.deleteVertices D S).spanningCoe
    let H_R : Subgraph D_del :=
      { verts := r_R.toSubgraph.verts,
        Adj := fun x y ↦ ∃ idx : ℕ, r_R idx = x ∧ r_R (idx + 1) = y,
        adj_sub := fun ⟨idx, hx, hy⟩ ↦ ⟨Set.disjoint_left.mp hR_disjS (hr_R_eq ▸ ⟨idx, hx⟩),
          Set.disjoint_left.mp hR_disjS (hr_R_eq ▸ ⟨idx + 1, hy⟩), hx ▸ hy ▸ r_R.adj' idx⟩,
        head_vert := fun ⟨idx, hx, _⟩ ↦ ⟨idx, hx⟩,
        tail_vert := fun ⟨idx, _, hy⟩ ↦ ⟨idx + 1, hy⟩ }
    have hwalk_R : ReflTransGen H_R.Adj (r_R n_v) w := by
      rw [← hn_w]; clear hn_w
      obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hnv_le
      clear hnv_le
      induction δ with
      | zero => exact .refl
      | succ s ih => exact ih.tail ⟨n_v + s, rfl, congrArg r_R.toFun (by omega)⟩
    obtain ⟨P_sub, hPsub_ab, hPsub_le⟩ := exists_abDipath_of_walk
      (H := H_R)
      (A := Set.range fun a : Fin d ↦ r a (t_seq i a))
      (B := {z | ∃ (a : Fin d) (j : ℕ), m_seq i ≤ j ∧ r a j = z})
      ⟨a₀, hn_v.symm⟩ ⟨n_v, rfl⟩ ⟨a_w, j_w, hmw_le, hj_w⟩ hwalk_R
    obtain ⟨w_cut, hw_ps, hw_U_next⟩ := (stepCut (t_seq i)).2.2.2 P_sub hPsub_ab
    exact ⟨w_cut, hr_R_eq ▸ hPsub_le.1 hw_ps, (hU_coe (i + 1)).symm ▸ hw_U_next⟩
  refine ⟨U, d, r, t_seq, hd_eq, hr_mem, hr_disj, hr_notS,
    fun i a ↦ ((stepCut (t_seq i)).2.2.1 a).1, hU_coe, hU_card, fun R hR ↦ ?_, hstep_prop⟩
  by_contra hno_meet; push Not at hno_meet
  have hR_disjU : ∀ i : ℕ, Disjoint R.verts (U i : Set V) :=
    fun i ↦ Set.disjoint_iff_inter_eq_empty.mpr (hno_meet i)
  let r_R := (paramRayEquiv D).symm ⟨R, hR.1⟩
  have hr_R_eq : r_R.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R, hR.1⟩)
  obtain ⟨m_S, _, hm_S⟩ := exists_paramRay_index_gt_finite r_R S hS_fin 0
  let R' := shiftParamRay r_R m_S
  have hR'_eq : R'.toSubgraph = R.rayTail (r_R m_S) := by
    rw [shiftParamRay_toSubgraph, hr_R_eq]
  have hR'_mem : R'.toSubgraph ∈ ω.rays := by
    rw [shiftParamRay_toSubgraph]; exact rayTail_mem_rays (hr_R_eq.symm ▸ hR) m_S
  have hR'_sub : R'.toSubgraph.verts ⊆ R.verts := by
    rw [hR'_eq]; exact (R.rayTail_le _).1
  have hR'_disjS : Disjoint R'.toSubgraph.verts S := by
    rw [Set.disjoint_left]; rintro _ ⟨s, rfl⟩ hsS
    have hlt := hm_S (m_S + s) hsS; omega
  have hinf_R' : (R'.toSubgraph.verts ∩ ⋃ a : Fin d, (r a).toSubgraph.verts).Infinite :=
    ray_inter_union_maximal_rays_infinite hd_eq r hr_mem hr_disj hR'_mem
  obtain ⟨x₀, hx₀_R', hx₀_r⟩ := hinf_R'.nonempty
  rcases hx₀_R' with ⟨m_x, hm_x⟩
  rcases Set.mem_iUnion.mp hx₀_r with ⟨a, n_x, hn_x⟩
  let F_pref : Set V := {r a s | s ≤ n_x}
  have hF_pref_fin : F_pref.Finite := (Set.finite_le_nat n_x).image (r a)
  obtain ⟨m_bd, _, hm_bd⟩ := exists_paramRay_index_gt_finite R' F_pref hF_pref_fin 0
  have hmx_lt_bd : m_x < m_bd := by
    by_contra hle; have hlt := hm_bd m_x ⟨n_x, le_rfl, hn_x.trans hm_x.symm⟩; omega
  let hit_R : Finset (Fin m_bd) := Finset.univ.filter fun m ↦ R' m.1 ∈ F_pref
  have hhit_ne : hit_R.Nonempty :=
    ⟨⟨m_x, hmx_lt_bd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨n_x, le_rfl, hn_x.trans hm_x.symm⟩⟩⟩
  let m_last := hit_R.max' hhit_ne
  rcases (Finset.mem_filter.mp (Finset.max'_mem hit_R hhit_ne)).2 with
    ⟨n_last, hn_last_le, hn_last_eq⟩
  let R_tail := shiftParamRay R' m_last.1
  have hRtail_eq : R_tail.toSubgraph = R'.toSubgraph.rayTail (R' m_last.1) :=
    shiftParamRay_toSubgraph R' m_last.1
  have hRtail_sub : R_tail.toSubgraph.verts ⊆ R.verts := by
    rw [hRtail_eq]; exact ((R'.toSubgraph.rayTail_le _).1).trans hR'_sub
  let p_pref : ParamDipath D :=
    { len := n_last, toFun := fun idx ↦ r a idx.1,
      injective' := fun idx₁ idx₂ h ↦ Fin.ext ((r a).injective' h),
      adj' := fun idx ↦ (r a).adj' idx.1 }
  have hp_disj_inter : p_pref.toSubgraph.verts ∩ (R'.toSubgraph.rayTail (R' m_last.1)).verts =
      {R' m_last.1} := by
    ext v; refine ⟨fun ⟨⟨idx, hidx⟩, hvT⟩ ↦ ?_, ?_⟩
    · rw [ParamRay.rayTail_eq] at hvT
      rcases hvT with ⟨s, hs_eq⟩
      dsimp only at hs_eq
      have hmem_F : R' (m_last.1 + s) ∈ F_pref :=
        ⟨idx.1, Nat.le_trans (Nat.le_of_lt_succ idx.2) hn_last_le,
          hidx.trans (hs_eq.symm.trans (congrArg R'.toFun (Nat.add_comm _ _)))⟩
      have hlt_bd : m_last.1 + s < m_bd := by
        by_contra hge; have hlt := hm_bd (m_last.1 + s) hmem_F; omega
      have hle_max := Finset.le_max' hit_R ⟨m_last.1 + s, hlt_bd⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_F⟩)
      have : m_last.1 + s ≤ m_last.1 := hle_max
      have hs0 : s = 0 := by omega
      subst hs0
      rw [Nat.zero_add] at hs_eq
      exact Set.mem_singleton_iff.mpr hs_eq.symm
    · rintro rfl
      refine ⟨⟨Fin.last n_last, hn_last_eq⟩, ?_⟩
      rw [ParamRay.rayTail_eq]; exact ⟨0, congrArg R'.toFun (Nat.zero_add _)⟩
  let Q := prependDipathToParamRay p_pref R' m_last.1 hn_last_eq hp_disj_inter
  have hQ_mem : Q.toSubgraph ∈ ω.rays := by
    have hmk := prependDipathToParamRay_mem_end p_pref R' m_last.1 hn_last_eq hp_disj_inter
    rcases hR'_mem with ⟨_, _, hmk_R'⟩
    exact ⟨Q.isRay_toSubgraph, .inl Q.isRay_toSubgraph, hmk.trans hmk_R'⟩
  have hQ_disjS : Disjoint Q.toSubgraph.verts S := by
    rw [Set.disjoint_left]; intro v hvQ hvS
    rcases prependDipathToParamRay_verts_sub p_pref R' m_last.1 hn_last_eq hp_disj_inter hvQ with
      ⟨idx, rfl⟩ | hvT
    · exact hr_notS a idx.1 hvS
    · exact Set.disjoint_left.mp hR'_disjS ((R'.toSubgraph.rayTail_le _).1 hvT) hvS
  have hQ_all : ∀ i : ℕ, (Q.toSubgraph.verts ∩ (U i : Set V)).Nonempty := by
    intro i; induction i with
    | zero =>
      refine ⟨r a 0, ⟨0, ?_⟩, by rw [hU_coe]; exact ⟨a, rfl⟩⟩
      exact (prependDipathToParamRay_apply p_pref R' m_last.1 hn_last_eq hp_disj_inter 0).trans
        (by simp [p_pref])
    | succ i ih => exact hstep_prop Q.toSubgraph hQ_mem i ih hQ_disjS
  obtain ⟨w_bad, hwQ, hwU⟩ := hQ_all (n_last + 1)
  rcases prependDipathToParamRay_verts_sub p_pref R' m_last.1 hn_last_eq hp_disj_inter hwQ with
    ⟨idx, rfl⟩ | hwT
  · have hwU' : r a idx.1 ∈ Set.range (fun a' : Fin d ↦ r a' (t_seq (n_last + 1) a')) :=
      hU_coe (n_last + 1) ▸ hwU
    rcases hwU' with ⟨a', ha'⟩
    have ha_eq : a' = a := by
      by_contra hne
      exact Set.disjoint_left.mp (hr_disj hne) ⟨t_seq (n_last + 1) a', ha'⟩ ⟨idx.1, rfl⟩
    subst ha_eq
    have hidx_eq : t_seq (n_last + 1) a' = idx.1 := (r a').injective' ha'
    have hmono := ht_mono (n_last + 1) a'
    have hle := Nat.le_of_lt_succ idx.2
    dsimp [p_pref] at hle; omega
  · exact Set.disjoint_left.mp (hR_disjU (n_last + 1)) (hRtail_sub (hRtail_eq ▸ hwT)) hwU

/-- Witnessing-ray refinement of Lemma `\label{lem:weakExh}` (`arXiv:2412.01514v2`,
lines 761–791): returns both `(U_i)_{i ∈ ℕ}` and the `d⁻(ω)` pairwise vertex-disjoint rays
`r : Fin d → ParamRay D` in `ω` avoiding `S` along which `U_i` advances. -/
theorem lem_weakExh_with_rays {D : Digraph V} {ω : D.End}
    (hω_pos : 1 ≤ ω.inDegree) (hω_lt_top : ω.inDegree < ⊤)
    {S : Set V} (hS_fin : S.Finite)
    (hS_sep_ends : SeparatesEnds D (strictlyDominatedRayEnds ω) {ω} S)
    (hS_sep_dom : SeparatesSetFromEnds D (dominatingVertices ω) {ω} S) :
    ∃ (U : ℕ → Finset V) (d : ℕ) (r : Fin d → ParamRay D) (t_seq : ℕ → Fin d → ℕ),
      ω.inDegree = d ∧
      (∀ a : Fin d, (r a).toSubgraph ∈ ω.rays) ∧
      (Pairwise fun a b : Fin d ↦ (r a).toSubgraph.VertexDisjoint (r b).toSubgraph) ∧
      (∀ (a : Fin d) (n : ℕ), r a n ∉ S) ∧
      (∀ (i : ℕ) (a : Fin d), t_seq i a < t_seq (i + 1) a) ∧
      (∀ i : ℕ, (U i : Set V) = Set.range (fun a : Fin d ↦ r a (t_seq i a))) ∧
      (∀ i : ℕ, ((U i).card : ℕ∞) = ω.inDegree) ∧
      (∀ R ∈ ω.rays, ∃ i : ℕ, (R.verts ∩ (U i : Set V)).Nonempty) ∧
      (∀ R ∈ ω.rays, ∀ i : ℕ,
        (R.verts ∩ (U i : Set V)).Nonempty → Disjoint R.verts S →
        (R.verts ∩ (U (i + 1) : Set V)).Nonempty) :=
  lem_weakExh_with_rays_weakDom hω_pos hω_lt_top hS_fin hS_sep_ends
    (separatesSetFromEnds_weakDom_of_dom hω_pos hω_lt_top hS_fin hS_sep_dom)

/-- Lemma `\label{lem:weakExh}` (`arXiv:2412.01514v2`, lines 761–791): if `1 ≤ d⁻(ω) < ∞` and a
finite vertex set `S` separates `dom(ω) ∪ ω⁻` from `ω`, there exists a sequence `(U_i)_{i ∈ ℕ}`
of `Finset`s of size `d⁻(ω)` such that every ray in `ω` meets some `U_i`, and every ray in `ω`
avoiding `S` that meets `U_i` also meets `U_{i + 1}`. -/
theorem lem_weakExh {D : Digraph V} {ω : D.End}
    (hω_pos : 1 ≤ ω.inDegree) (hω_lt_top : ω.inDegree < ⊤)
    {S : Set V} (hS_fin : S.Finite)
    (hS_sep_ends : SeparatesEnds D (strictlyDominatedRayEnds ω) {ω} S)
    (hS_sep_dom : SeparatesSetFromEnds D (dominatingVertices ω) {ω} S) :
    ∃ U : ℕ → Finset V,
      (∀ i : ℕ, ((U i).card : ℕ∞) = ω.inDegree) ∧
      (∀ R ∈ ω.rays, ∃ i : ℕ, (R.verts ∩ (U i : Set V)).Nonempty) ∧
      (∀ R ∈ ω.rays, ∀ i : ℕ,
        (R.verts ∩ (U i : Set V)).Nonempty → Disjoint R.verts S →
        (R.verts ∩ (U (i + 1) : Set V)).Nonempty) := by
  obtain ⟨U, _, _, _, _, _, _, _, _, _, h1, h2, h3⟩ :=
    lem_weakExh_with_rays hω_pos hω_lt_top hS_fin hS_sep_ends hS_sep_dom
  exact ⟨U, h1, h2, h3⟩

end MainLemmas

end Papers.arxiv_2412_01514
