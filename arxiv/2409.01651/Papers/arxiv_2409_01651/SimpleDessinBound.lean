module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.SimpleDessinBase

/-!
# Special-Vertex Bounds on Simple Real Dessins d'Enfant

Proves Lemma 4.2 and Proposition 4.3 of
`arXiv:2409.01651v1` (Section 4) via chord-duplication surgery on `HalfDessin`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2409_01651.CombinatorialDessin.isSpecial_iff_of_areNeighbors_mem_interval`:
  Lemma 4.2, showing that neighbor nodes inside a simple real interval `J`
  have the same specialness status.
* `Papers.arxiv_2409_01651.CombinatorialDessin.card_rVertices_add_one_le_card_specialVertices`:
  Proposition 4.3, proving `# R_J + 1 ≤ # S` whenever every
  special vertex in `J` has valency not divisible by `4`.
* `CombinatorialDessin.card_rVertices_add_one_le_card_specialVertices_of_odd`:
  the odd-`m` specialization of Proposition 4.3.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset TauCeti

/-! ### 1. Chord-Splitting Subinterval Induction for Proposition 4.3 -/

private theorem vProj_vertexOf_liftOuterDart {H : HalfDessin.{0}} (C : ChordData H) (s : Bool)
    (w : OuterDart H) (hc : (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C s) :
    vProj C s ((splitHalf C s).G.vertexOf (liftOuterDart C w hc).1) = H.G.vertexOf w.1 := by
  have h1 : vProj C s ((splitHalf C s).G.vertexOf (liftOuterDart C w hc).1) =
      dupBaseVertex C (splitVal C (liftOuterDart C w hc).1) := vProj_vertexOf C s _
  rw [h1, liftOuterDart_val, splitVal_mkSplit, dupBaseVertex_inl]

private theorem splitHalf_subinterval_props {H : HalfDessin.{0}} (C : ChordData H) (s : Bool)
    (J : H.toCombinatorialDessin.RealInterval) (m : ℕ)
    (hSimple : H.toCombinatorialDessin.IsSimpleWrt J m)
    (hNotDvd4 : ∀ x ∈ J.verts, H.toCombinatorialDessin.IsSpecial x →
      ¬ 4 ∣ H.toCombinatorialDessin.G.vertexDegree x)
    (hdeg_u : H.G.vertexDegree (H.G.vertexOf C.e) = 3)
    (hσ_cj : bdryVert H ⟨C.wu, C.hwu⟩ ∈ cjSet J)
    (ds : List (OuterDart (splitHalf C s)))
    (J' : (splitHalf C s).toCombinatorialDessin.RealInterval)
    (hJ'_verts : J'.verts = ds.map (bdryVert (splitHalf C s)))
    (hds_proj : ∀ d ∈ ds,
      ((vProj C s ((splitHalf C s).G.vertexOf d.1) = H.G.vertexOf C.e ∨
        vProj C s ((splitHalf C s).G.vertexOf d.1) = H.G.vertexOf (H.G.edgeRev C.e)) ∧
        H.G.vertexDegree (vProj C s ((splitHalf C s).G.vertexOf d.1)) = 3 ∧
        H.label (vProj C s ((splitHalf C s).G.vertexOf d.1)) = none) ∨
      (vProj C s ((splitHalf C s).G.vertexOf d.1) ≠ H.G.vertexOf C.e ∧
        vProj C s ((splitHalf C s).G.vertexOf d.1) ≠ H.G.vertexOf (H.G.edgeRev C.e) ∧
        ∃ w : OuterDart H, bdryVert H w ∈ J.verts ∧ splitVal C d.1 = .inl w.1)) :
    (splitHalf C s).toCombinatorialDessin.IsSimpleWrt J' m ∧
      (∀ x' ∈ J'.verts, (splitHalf C s).toCombinatorialDessin.IsSpecial x' →
        ¬ 4 ∣ (splitHalf C s).toCombinatorialDessin.G.vertexDegree x') ∧
      (cjSet J').card < (cjSet J).card := by
  classical
  let Γ := H.toCombinatorialDessin
  let Γ' := (splitHalf C s).toCombinatorialDessin
  have hmem_deg : ∀ x' ∈ J'.verts, Γ'.IsSpecial x' →
      ∃ x ∈ J.verts, Γ.IsSpecial x ∧ Γ'.G.vertexDegree x' = Γ.G.vertexDegree x := by
    intro x' hx' hx'_sp
    rw [hJ'_verts] at hx'
    obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hx'
    have hsp_proj : isSpecH H (vProj C s ((splitHalf C s).G.vertexOf d.1)) := by
      have h :=
        (isSpecial_iff_baseVertOf (splitHalf C s) (bdryVert (splitHalf C s) d)).mp hx'_sp
      rw [baseVertOf_bdryVert] at h
      exact (isSpecH_def H _).mpr h
    rcases hds_proj d hd_mem with ⟨_, _, hnone⟩ | ⟨hzu, hzv, w, hw_J, hval⟩
    · rw [isSpecH_def, hnone] at hsp_proj
      rcases hsp_proj with h | h <;> cases h
    · have hvw : vProj C s ((splitHalf C s).G.vertexOf d.1) = H.G.vertexOf w.1 :=
        (vProj_vertexOf C s d.1).trans (by rw [hval, dupBaseVertex_inl])
      have hw_sp : Γ.IsSpecial (bdryVert H w) :=
        (isSpecial_iff_baseVertOf H _).mpr
          (by rw [baseVertOf_bdryVert, ← hvw]; exact (isSpecH_def H _).mp hsp_proj)
      have hd_eq : Γ'.G.vertexDegree (bdryVert (splitHalf C s) d) =
          Γ.G.vertexDegree (bdryVert H w) := by
        rw [vertexDegree_bdryVert, vertexDegree_bdryVert]
        have hqd : (splitHalf C s).G.vertexDegree ((splitHalf C s).G.vertexOf d.1) =
            H.G.vertexDegree (vProj C s ((splitHalf C s).G.vertexOf d.1)) :=
          vertexDegree_split_of_ne C hzu hzv
        rw [hqd, hvw]
      exact ⟨bdryVert H w, hw_J, hw_sp, hd_eq⟩
  refine ⟨⟨isSimpleDessin_splitHalf C s hSimple.1 hdeg_u, hSimple.2.1,
      fun x' hx'_sp hnr_or_J ↦ ?_⟩,
    fun x' hx' hx'_sp ↦ ?_, ?_⟩
  · by_cases hx'_J : x' ∈ J'.verts
    · obtain ⟨x, hx_J, hx_sp, hd_eq⟩ := hmem_deg x' hx'_J hx'_sp
      exact hd_eq.trans (hSimple.2.2 x hx_sp (Or.inr hx_J))
    · rcases hnr_or_J with hnr | hJ
      · rcases he : halfVertexEquiv (splitHalf C s) x' with v | ⟨b, v⟩
        · have hx'_eq := (halfVertexEquiv (splitHalf C s)).symm_apply_eq.mpr he.symm
          obtain ⟨w, hw, hwv⟩ := v.2
          exact absurd (hx'_eq ▸ (isRealVertex_iff_exists_bdryVert (splitHalf C s) _).mpr
            ⟨⟨w, hw⟩, (bdryVert_def (splitHalf C s) ⟨w, hw⟩).trans (congrArg
              (fun u ↦ (halfVertexEquiv (splitHalf C s)).symm (.inl u))
              (Subtype.ext hwv))⟩) hnr
        · have hx'_eq := (halfVertexEquiv (splitHalf C s)).symm_apply_eq.mpr he.symm
          have hvq : v.1 = baseVertOf (splitHalf C s) x' := by
            rw [← hx'_eq, baseVertOf_halfVertexEquiv_symm_inr]
          have hz_nb : ¬ IsBoundaryVertex H.G H.outerFace
              (vProj C s (baseVertOf (splitHalf C s) x')) :=
            fun hzb ↦ v.2 (hvq.symm ▸ (isBoundaryVertex_split_iff C s _).mpr hzb)
          have hzu : vProj C s (baseVertOf (splitHalf C s) x') ≠ H.G.vertexOf C.e :=
            fun h ↦ hz_nb (h ▸ ⟨C.wu, C.hwu, C.hu⟩)
          have hzv : vProj C s (baseVertOf (splitHalf C s) x') ≠
              H.G.vertexOf (H.G.edgeRev C.e) := fun h ↦ hz_nb (h ▸ ⟨C.wv, C.hwv, C.hv⟩)
          let x₀ : Γ.G.Vertex := (halfVertexEquiv H).symm
            (.inr (true, ⟨vProj C s (baseVertOf (splitHalf C s) x'), hz_nb⟩))
          have hx₀_nr : ¬ Γ.IsRealVertex x₀ := by
            rw [isRealVertex_iff_isBoundaryVertex, baseVertOf_halfVertexEquiv_symm_inr]
            exact hz_nb
          have hx₀_sp : Γ.IsSpecial x₀ := by
            rw [isSpecial_iff_baseVertOf]
            dsimp only [x₀]
            rw [baseVertOf_halfVertexEquiv_symm_inr]
            exact (isSpecial_iff_baseVertOf (splitHalf C s) x').mp hx'_sp
          have hd₀ := hSimple.2.2 x₀ hx₀_sp (Or.inl hx₀_nr)
          have hqd : (splitHalf C s).G.vertexDegree (baseVertOf (splitHalf C s) x') =
              H.G.vertexDegree (vProj C s (baseVertOf (splitHalf C s) x')) :=
            vertexDegree_split_of_ne C hzu hzv
          rw [← hx'_eq, vertexDegree_halfVertexEquiv_inr (splitHalf C s) b v, hvq, hqd]
          rwa [vertexDegree_halfVertexEquiv_inr H true _] at hd₀
      · exact absurd hJ hx'_J
  · obtain ⟨x, hx_J, hx_sp, hd_eq⟩ := hmem_deg x' hx' hx'_sp
    rw [hd_eq]; exact hNotDvd4 x hx_J hx_sp
  · have hmap_cj : ∀ x' ∈ cjSet J',
        ∃ x ∈ (cjSet J).erase (bdryVert H ⟨C.wu, C.hwu⟩),
          baseVertOf H x = vProj C s (baseVertOf (splitHalf C s) x') := by
      intro x' hx'_cj
      have ⟨hx'_verts, hx'_node, hx'_ns⟩ := (mem_cjSet_iff J' x').mp hx'_cj
      rw [hJ'_verts] at hx'_verts
      obtain ⟨d, hd_mem, rfl⟩ := List.mem_map.mp hx'_verts
      obtain ⟨hzu, hzv⟩ := splitHalf_ns_node_ne_ends C s hSimple.1 hdeg_u hx'_node hx'_ns
      rw [baseVertOf_bdryVert] at hzu hzv
      rcases hds_proj d hd_mem with ⟨hend, _, _⟩ | ⟨_, _, w, hw_J, hval⟩
      · rcases hend with h1 | h2 <;> [exact absurd h1 hzu; exact absurd h2 hzv]
      · have hvw : vProj C s ((splitHalf C s).G.vertexOf d.1) = H.G.vertexOf w.1 :=
          (vProj_vertexOf C s d.1).trans (by rw [hval, dupBaseVertex_inl])
        have hw_node : Γ.IsNode (bdryVert H w) := by
          rw [CombinatorialDessin.IsNode_def] at hx'_node ⊢
          rw [vertexDegree_bdryVert] at hx'_node ⊢
          have hqd : (splitHalf C s).G.vertexDegree ((splitHalf C s).G.vertexOf d.1) =
              H.G.vertexDegree (vProj C s ((splitHalf C s).G.vertexOf d.1)) :=
            vertexDegree_split_of_ne C hzu hzv
          rw [hqd, hvw] at hx'_node; exact hx'_node
        have hw_ns : ¬ Γ.IsSpecial (bdryVert H w) := by
          rw [isSpecial_iff_baseVertOf, baseVertOf_bdryVert, ← hvw]
          exact fun h ↦ hx'_ns ((isSpecial_iff_baseVertOf (splitHalf C s) _).mpr
            (by rw [baseVertOf_bdryVert]; exact h))
        have hw_cj : bdryVert H w ∈ cjSet J :=
          (mem_cjSet_iff J (bdryVert H w)).mpr ⟨hw_J, hw_node, hw_ns⟩
        have hw_ne_wu : bdryVert H w ≠ bdryVert H ⟨C.wu, C.hwu⟩ := fun heq ↦
          hzu (hvw.trans ((congrArg (fun z : OuterDart H ↦ H.G.vertexOf z.1)
            (bdryVert_injective H heq)).trans C.hu))
        exact ⟨bdryVert H w, mem_erase.mpr ⟨hw_ne_wu, hw_cj⟩,
          by rw [baseVertOf_bdryVert, baseVertOf_bdryVert]; exact hvw.symm⟩
    let g : {x' // x' ∈ cjSet J'} →
        {x // x ∈ (cjSet J).erase (bdryVert H ⟨C.wu, C.hwu⟩)} :=
      fun ⟨x', hx'⟩ ↦ ⟨(hmap_cj x' hx').choose, (hmap_cj x' hx').choose_spec.1⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
      apply Subtype.ext
      have h1 := (hmap_cj x₁ hx₁).choose_spec.2
      have h2 := (hmap_cj x₂ hx₂).choose_spec.2
      have heq_x : (hmap_cj x₁ hx₁).choose = (hmap_cj x₂ hx₂).choose :=
        congrArg Subtype.val h
      have hvp : vProj C s (baseVertOf (splitHalf C s) x₁) =
          vProj C s (baseVertOf (splitHalf C s) x₂) :=
        h1.symm.trans ((congrArg (baseVertOf H) heq_x).trans h2)
      have hbase := vProj_injective C s hvp
      have hr₁ : Γ'.IsRealVertex x₁ := J'.all_real x₁ ((mem_cjSet_iff J' x₁).mp hx₁).1
      have hr₂ : Γ'.IsRealVertex x₂ := J'.all_real x₂ ((mem_cjSet_iff J' x₂).mp hx₂).1
      obtain ⟨d₁, rfl⟩ := (isRealVertex_iff_exists_bdryVert (splitHalf C s) x₁).mp hr₁
      obtain ⟨d₂, rfl⟩ := (isRealVertex_iff_exists_bdryVert (splitHalf C s) x₂).mp hr₂
      rw [baseVertOf_bdryVert, baseVertOf_bdryVert] at hbase
      exact congrArg (bdryVert (splitHalf C s))
        (Subtype.ext ((splitHalf C s).outerFace_simple d₁.1 d₂.1 d₁.2 d₂.2 hbase))
    have hle := Fintype.card_le_of_injective g hg_inj
    rw [Fintype.card_coe, Fintype.card_coe, card_erase_of_mem hσ_cj] at hle
    have hpos : 0 < (cjSet J).card := card_pos.mpr ⟨_, hσ_cj⟩
    omega

private theorem rVertices_liftInterval_card {H : HalfDessin.{0}} (C : ChordData H) (s : Bool)
    (l : List (OuterDart H)) (hl_nd : l.Nodup)
    (hl_ch : l.IsChain (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1))
    (havoid : ∀ w ∈ l, w.1 ≠ C.wu ∧ w.1 ≠ C.wv)
    (hcomp : ∀ w ∈ l, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C s) :
    (liftInterval C s l hl_nd hl_ch havoid hcomp).rVertices.card =
      (l.filter fun w ↦ H.label (H.G.vertexOf w.1) = some .r).length := by
  let J' := liftInterval C s l hl_nd hl_ch havoid hcomp
  rw [card_rVertices_eq_length_filter J',
    liftInterval_verts C s l hl_nd hl_ch havoid hcomp,
    List.map_map, List.filter_map, List.length_map]
  have hpred : (fun v ↦ decide ((splitHalf C s).toCombinatorialDessin.label v = some .r)) ∘
      ((bdryVert (splitHalf C s)) ∘
        fun w : {x // x ∈ l} ↦ liftOuterDart C w.1 (hcomp w.1 w.2)) =
      fun w : {x // x ∈ l} ↦ decide (H.label (H.G.vertexOf w.1.1) = some .r) := by
    ext ⟨w, hw⟩
    simp only [Function.comp_apply, label_eq_baseVertOf, baseVertOf_bdryVert,
      splitHalf_G, splitHalf_label, liftOuterDart_val, vProj_vertexOf,
      splitVal_mkSplit, dupBaseVertex_inl]
  rw [hpred]
  conv_rhs => rw [← List.attach_map_subtype_val l]
  rw [List.filter_map, List.length_map]; rfl

private theorem card_rVertices_half_bound (H : HalfDessin.{0})
    (J : H.toCombinatorialDessin.RealInterval) (m : ℕ)
    (hSimple : H.toCombinatorialDessin.IsSimpleWrt J m)
    (hNotDvd4 : ∀ x ∈ J.verts, H.toCombinatorialDessin.IsSpecial x →
      ¬ 4 ∣ H.toCombinatorialDessin.G.vertexDegree x) :
    J.rVertices.card + 1 ≤ H.toCombinatorialDessin.specialVertices.card := by
  classical
  suffices h : ∀ (k : ℕ) (H : HalfDessin.{0}) (J : H.toCombinatorialDessin.RealInterval)
      (hSimple : H.toCombinatorialDessin.IsSimpleWrt J m)
      (hNotDvd4 : ∀ x ∈ J.verts, H.toCombinatorialDessin.IsSpecial x →
        ¬ 4 ∣ H.toCombinatorialDessin.G.vertexDegree x),
      (cjSet J).card ≤ k →
      J.rVertices.card + 1 ≤ H.toCombinatorialDessin.specialVertices.card from
    h (cjSet J).card H J hSimple hNotDvd4 le_rfl
  intro k; induction k with
  | zero =>
    intro H J hSimple hNotDvd4 hk0
    exact prop43_base_case H J hSimple.1 (Nat.eq_zero_of_le_zero hk0) hNotDvd4
  | succ k ih =>
    intro H J hSimple hNotDvd4 hkle
    by_cases hcj_empty : (cjSet J).card = 0
    · exact prop43_base_case H J hSimple.1 hcj_empty hNotDvd4
    · obtain ⟨σ, hσ_mem⟩ := card_pos.mp (Nat.pos_of_ne_zero hcj_empty)
      have ⟨hσ_J, hσ_node, hσ_ns⟩ := (mem_cjSet_iff J σ).mp hσ_mem
      obtain ⟨hmap, hws_nd, hws_ch⟩ := intervalOuterDarts_spec H J
      obtain ⟨wu, hwu_mem, rfl⟩ := List.mem_map.mp (hmap.symm ▸ hσ_J)
      have hdeg_σ4 := (hSimple.1.1 _ hσ_node hσ_ns).1
      have hl_σ_nr := (hSimple.1.1 _ hσ_node hσ_ns).2
      have hl_u_none : H.label (H.G.vertexOf wu.1) = none := by
        rcases hl : H.label (H.G.vertexOf wu.1) with _ | L
        · rfl
        · cases L
          · exact absurd ((isSpecial_iff_baseVertOf H _).mpr (Or.inl (by
              rw [baseVertOf_bdryVert]; exact hl))) hσ_ns
          · exact absurd ((isSpecial_iff_baseVertOf H _).mpr (Or.inr (by
              rw [baseVertOf_bdryVert]; exact hl))) hσ_ns
          · rw [label_eq_baseVertOf, baseVertOf_bdryVert] at hl_σ_nr; exact absurd hl hl_σ_nr
      rw [vertexDegree_bdryVert] at hdeg_σ4
      have hdeg_u3 : H.G.vertexDegree (H.G.vertexOf wu.1) = 3 := by
        have := H.G.vertexDegree_pos (H.G.vertexOf wu.1); omega
      obtain ⟨κ, hκ_real, hκ_node, hN⟩ :=
        hSimple.1.2 _ (J.all_real _ hσ_J) hσ_node hσ_ns
      obtain ⟨wv, rfl⟩ := (isRealVertex_iff_exists_bdryVert H κ).mp hκ_real
      have hwu_ne_wv : wu ≠ wv := fun h ↦
        ne_of_areNeighbors_of_deg_three hdeg_u3 (h ▸ hN)
      have hrJ_eq : J.rVertices.card =
          ((intervalOuterDarts H J).filter fun w ↦
            H.label (H.G.vertexOf w.1) = some .r).length := by
        rw [card_rVertices_eq_length_filter J, ← hmap, List.filter_map, List.length_map]
        congr 1; apply List.filter_congr; intro w _
        simp only [Function.comp_apply, label_eq_baseVertOf, baseVertOf_bdryVert]
      by_cases hwv_in : wv ∈ intervalOuterDarts H J
      · -- Case 1: κ ∈ J.verts
        have hκ_J : bdryVert H wv ∈ J.verts := hmap ▸ List.mem_map_of_mem hwv_in
        have hκ_ns : ¬ H.toCombinatorialDessin.IsSpecial (bdryVert H wv) :=
          fun hsp ↦ hσ_ns ((isSpecial_iff_half H J m hSimple hσ_J hκ_J hN).mpr hsp)
        have hdeg_κ4 := (hSimple.1.1 _ hκ_node hκ_ns).1
        have hl_κ_nr := (hSimple.1.1 _ hκ_node hκ_ns).2
        have hl_v_none : H.label (H.G.vertexOf wv.1) = none := by
          rcases hl : H.label (H.G.vertexOf wv.1) with _ | L
          · rfl
          · cases L
            · exact absurd ((isSpecial_iff_baseVertOf H _).mpr (Or.inl (by
                rw [baseVertOf_bdryVert]; exact hl))) hκ_ns
            · exact absurd ((isSpecial_iff_baseVertOf H _).mpr (Or.inr (by
                rw [baseVertOf_bdryVert]; exact hl))) hκ_ns
            · rw [label_eq_baseVertOf, baseVertOf_bdryVert] at hl_κ_nr; exact absurd hl hl_κ_nr
        rw [vertexDegree_bdryVert] at hdeg_κ4
        have hdeg_v3 : H.G.vertexDegree (H.G.vertexOf wv.1) = 3 := by
          have := H.G.vertexDegree_pos (H.G.vertexOf wv.1); omega
        have hord : ∃ (w₁ w₂ : OuterDart H) (pre mid suf : List (OuterDart H)),
            intervalOuterDarts H J = pre ++ [w₁] ++ mid ++ [w₂] ++ suf ∧
            H.toCombinatorialDessin.AreNeighbors (bdryVert H w₁) (bdryVert H w₂) ∧
            bdryVert H w₁ ∈ cjSet J ∧
            H.G.vertexDegree (H.G.vertexOf w₁.1) = 3 ∧
            H.G.vertexDegree (H.G.vertexOf w₂.1) = 3 ∧
            H.label (H.G.vertexOf w₁.1) = none ∧ H.label (H.G.vertexOf w₂.1) = none := by
          have hκ_cj : bdryVert H wv ∈ cjSet J :=
            (mem_cjSet_iff J (bdryVert H wv)).mpr ⟨hκ_J, hκ_node, hκ_ns⟩
          rcases mem_two_split_list hwu_mem hwv_in hwu_ne_wv with
            ⟨p, md, s, heq⟩ | ⟨p, md, s, heq⟩
          · exact ⟨wu, wv, p, md, s, heq, hN, hσ_mem, hdeg_u3, hdeg_v3, hl_u_none, hl_v_none⟩
          · exact ⟨wv, wu, p, md, s, heq, hN.symm, hκ_cj, hdeg_v3, hdeg_u3, hl_v_none, hl_u_none⟩
        obtain ⟨w₁, w₂, pre, mid, suf, hws_eq, hN₁₂, hw₁_cj,
          hdeg₁, hdeg₂, hl₁, hl₂⟩ := hord
        have hw₁_ne_w₂ : w₁ ≠ w₂ := fun h ↦ by
          have hnd := hws_nd; rw [hws_eq, h] at hnd
          simp only [List.append_assoc] at hnd
          have hnd' := (List.nodup_append.mp hnd).2.1
          exact (List.nodup_cons.mp hnd').1 (List.mem_append_right mid List.mem_cons_self)
        obtain ⟨C, hCw₁, hCw₂⟩ := chordData_of_areNeighbors hw₁_ne_w₂ hN₁₂
        have hw₁_eq : (⟨C.wu, C.hwu⟩ : OuterDart H) = w₁ := Subtype.ext hCw₁
        have hCwu_cj : bdryVert H ⟨C.wu, C.hwu⟩ ∈ cjSet J := hw₁_eq ▸ hw₁_cj
        have hdeg_Ce : H.G.vertexDegree (H.G.vertexOf C.e) = 3 := C.hu ▸ hCw₁ ▸ hdeg₁
        have hdeg_Ce' : H.G.vertexDegree (H.G.vertexOf (H.G.edgeRev C.e)) = 3 :=
          C.hv ▸ hCw₂ ▸ hdeg₂
        have hl_Ce : H.label (H.G.vertexOf C.e) = none := C.hu ▸ hCw₁ ▸ hl₁
        have hl_Ce' : H.label (H.G.vertexOf (H.G.edgeRev C.e)) = none := C.hv ▸ hCw₂ ▸ hl₂
        have hnd_all := hws_eq ▸ hws_nd
        have hch_all := hws_eq ▸ hws_ch
        have hnd_assoc : (pre ++ ([w₁] ++ (mid ++ ([w₂] ++ suf)))).Nodup := by
          simp only [List.append_assoc] at hnd_all ⊢; exact hnd_all
        obtain ⟨hpre_nd, hrest1, hd_pre⟩ := List.nodup_append.mp hnd_assoc
        obtain ⟨_, hrest2, hd_w₁⟩ := List.nodup_append.mp hrest1
        obtain ⟨hmid_nd, hrest3, hd_mid⟩ := List.nodup_append.mp hrest2
        obtain ⟨_, hsuf_nd, hd_w₂⟩ := List.nodup_append.mp hrest3
        have hav_part : (∀ w ∈ mid, w.1 ≠ C.wu ∧ w.1 ≠ C.wv) ∧
            (∀ w ∈ pre, w.1 ≠ C.wu ∧ w.1 ≠ C.wv) ∧
            (∀ w ∈ suf, w.1 ≠ C.wu ∧ w.1 ≠ C.wv) ∧
            (∀ w ∈ pre, w ∉ suf) :=
          ⟨fun w hw ↦ ⟨fun h ↦ hd_w₁ w₁ (by simp) w (by simp [hw])
              (Subtype.ext (hCw₁.symm.trans h.symm)),
            fun h ↦ hd_mid w hw w₂ (by simp) (Subtype.ext (h.trans hCw₂))⟩,
            fun w hw ↦ ⟨fun h ↦ hd_pre w hw w₁ (by simp) (Subtype.ext (h.trans hCw₁)),
              fun h ↦ hd_pre w hw w₂ (by simp) (Subtype.ext (h.trans hCw₂))⟩,
            fun w hw ↦ ⟨fun h ↦ hd_w₁ w₁ (by simp) w (by simp [hw])
                (Subtype.ext (hCw₁.symm.trans h.symm)),
              fun h ↦ hd_w₂ w₂ (by simp) w hw (Subtype.ext (hCw₂.symm.trans h.symm))⟩,
            fun w hwp hws ↦ hd_pre w hwp w (by simp [hws]) rfl⟩
        have hmid_ch : mid.IsChain (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
          have hc : ((pre ++ [w₁]) ++ (mid ++ ([w₂] ++ suf))).IsChain
              (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
            simp only [List.append_assoc] at hch_all ⊢; exact hch_all
          exact hc.right_of_append.left_of_append
        have hsub12_ch : ([w₁] ++ mid ++ [w₂]).IsChain
            (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
          have hc : (pre ++ (([w₁] ++ mid ++ [w₂]) ++ suf)).IsChain
              (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
            simp only [List.append_assoc] at hch_all ⊢; exact hch_all
          exact hc.right_of_append.left_of_append
        have hpre_ch : (pre ++ [Subtype.mk C.wu C.hwu]).IsChain
            (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
          rw [hw₁_eq]
          have hc : ((pre ++ [w₁]) ++ (mid ++ [w₂] ++ suf)).IsChain
              (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
            simp only [List.append_assoc] at hch_all ⊢; exact hch_all
          exact hc.left_of_append
        have hsuf_ch : (Subtype.mk C.wv C.hwv :: suf).IsChain
            (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
          have hw₂_eq : Subtype.mk C.wv C.hwv = w₂ := Subtype.ext hCw₂
          rw [hw₂_eq]
          have hc : ((pre ++ [w₁] ++ mid) ++ (w₂ :: suf)).IsChain
              (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
            simp only [List.append_assoc] at hch_all ⊢; exact hch_all
          exact hc.right_of_append
        have hmid_comp : ∀ w ∈ mid,
            (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C false :=
          chain_after_end_comp C false hCw₁.symm hsub12_ch.left_of_append hav_part.1
        let J_f := liftInterval C false mid hmid_nd hmid_ch hav_part.1 hmid_comp
        let J_t := liftOuterBridgeInterval C pre suf hpre_nd hsuf_nd hav_part.2.2.2
          hpre_ch hsuf_ch hav_part.2.1 hav_part.2.2.1
        let ds_f := mid.attach.map fun w ↦ liftOuterDart C w.1 (hmid_comp w.1 w.2)
        let w_br : OuterDart (splitHalf C true) :=
          Subtype.mk (mkSplit C (.inr true) (componentOf_inr C true))
            ((splitOuter_iff C true _).mpr (Or.inl (splitVal_mkSplit _ _ _)))
        have hcp : ∀ w ∈ pre, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C true :=
          chain_before_end_comp C false pre rfl hpre_ch hav_part.2.1
        have hcs : ∀ w ∈ suf, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C true :=
          chain_after_end_comp C true rfl hsuf_ch hav_part.2.2.1
        let ds_t : List (OuterDart (splitHalf C true)) :=
          (pre.attach.map fun w ↦ liftOuterDart C w.1 (hcp w.1 w.2)) ++
          [liftOuterDart C (Subtype.mk C.wu C.hwu) (comp_inl_wu C), w_br] ++
          (suf.attach.map fun w ↦ liftOuterDart C w.1 (hcs w.1 w.2))
        have hJf := splitHalf_subinterval_props C false J m hSimple hNotDvd4 hdeg_Ce hCwu_cj
          ds_f J_f (liftInterval_verts C false mid hmid_nd hmid_ch hav_part.1 hmid_comp)
          fun d hd ↦ by
            obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hd
            refine Or.inr ⟨fun h ↦ (hav_part.1 w hw).1
                (H.outerFace_simple _ _ w.2 C.hwu
                  (((vProj_vertexOf_liftOuterDart C false w _).symm.trans h).trans
                    C.hu.symm)),
              fun h ↦ (hav_part.1 w hw).2
                (H.outerFace_simple _ _ w.2 C.hwv
                  (((vProj_vertexOf_liftOuterDart C false w _).symm.trans h).trans
                    C.hv.symm)),
              w, by rw [← hmap, hws_eq]; exact List.mem_map_of_mem (by simp [hw]),
              by rw [liftOuterDart_val, splitVal_mkSplit]⟩
        have hJt := splitHalf_subinterval_props C true J m hSimple hNotDvd4 hdeg_Ce hCwu_cj
          ds_t J_t (liftOuterBridgeInterval_verts C pre suf hpre_nd hsuf_nd hav_part.2.2.2
            hpre_ch hsuf_ch hav_part.2.1 hav_part.2.2.1)
          fun d hd ↦ by
            simp only [ds_t, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with (hd_p | (rfl | rfl)) | hd_s
            · obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hd_p
              refine Or.inr ⟨fun h ↦ (hav_part.2.1 w hw).1
                  (H.outerFace_simple _ _ w.2 C.hwu
                    (((vProj_vertexOf_liftOuterDart C true w _).symm.trans h).trans
                      C.hu.symm)),
                fun h ↦ (hav_part.2.1 w hw).2
                  (H.outerFace_simple _ _ w.2 C.hwv
                    (((vProj_vertexOf_liftOuterDart C true w _).symm.trans h).trans
                      C.hv.symm)),
                w, by rw [← hmap, hws_eq]; exact List.mem_map_of_mem (by simp [hw]),
                by rw [liftOuterDart_val, splitVal_mkSplit]⟩
            · have hvu : vProj C true ((splitHalf C true).G.vertexOf
                  (liftOuterDart C (Subtype.mk C.wu C.hwu) (comp_inl_wu C)).1) =
                  H.G.vertexOf C.e := by
                change vProj C true ((splitGraph C true).vertexOf
                  (liftOuterDart C (Subtype.mk C.wu C.hwu) (comp_inl_wu C)).1) =
                  H.G.vertexOf C.e
                rw [liftOuterDart_val, vProj_vertexOf, splitVal_mkSplit, dupBaseVertex_inl]
                exact C.hu
              exact Or.inl ⟨Or.inl hvu, hvu ▸ hdeg_Ce, hvu ▸ hl_Ce⟩
            · have hvb : vProj C true ((splitHalf C true).G.vertexOf w_br.1) =
                  H.G.vertexOf (H.G.edgeRev C.e) := by
                change vProj C true ((splitGraph C true).vertexOf w_br.1) =
                  H.G.vertexOf (H.G.edgeRev C.e)
                rw [vProj_vertexOf, splitVal_mkSplit, dupBaseVertex_inr_true]
              exact Or.inl ⟨Or.inr hvb, hvb ▸ hdeg_Ce', hvb ▸ hl_Ce'⟩
            · obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hd_s
              refine Or.inr ⟨fun h ↦ (hav_part.2.2.1 w hw).1
                  (H.outerFace_simple _ _ w.2 C.hwu
                    (((vProj_vertexOf_liftOuterDart C true w _).symm.trans h).trans
                      C.hu.symm)),
                fun h ↦ (hav_part.2.2.1 w hw).2
                  (H.outerFace_simple _ _ w.2 C.hwv
                    (((vProj_vertexOf_liftOuterDart C true w _).symm.trans h).trans
                      C.hv.symm)),
                w, by rw [← hmap, hws_eq]; exact List.mem_map_of_mem (by simp [hw]),
                by rw [liftOuterDart_val, splitVal_mkSplit]⟩
        have hb_f := ih (splitHalf C false) J_f hJf.1 hJf.2.1 (by omega)
        have hb_t := ih (splitHalf C true) J_t hJt.1 hJt.2.1 (by omega)
        have hr_f : J_f.rVertices.card =
            (mid.filter fun w ↦ H.label (H.G.vertexOf w.1) = some .r).length :=
          rVertices_liftInterval_card C false mid hmid_nd hmid_ch hav_part.1 hmid_comp
        have hr_t : J_t.rVertices.card =
            (pre.filter fun w ↦ H.label (H.G.vertexOf w.1) = some .r).length +
            (suf.filter fun w ↦ H.label (H.G.vertexOf w.1) = some .r).length := by
          rw [card_rVertices_eq_length_filter J_t]
          have hJt_v : J_t.verts = ds_t.map (bdryVert (splitHalf C true)) :=
            liftOuterBridgeInterval_verts C pre suf hpre_nd hsuf_nd hav_part.2.2.2
              hpre_ch hsuf_ch hav_part.2.1 hav_part.2.2.1
          rw [hJt_v]
          have hl_wu : (splitHalf C true).toCombinatorialDessin.label
              (bdryVert (splitHalf C true)
                (liftOuterDart C (Subtype.mk C.wu C.hwu) (comp_inl_wu C))) = none := by
            rw [label_eq_baseVertOf, baseVertOf_bdryVert]
            change (splitHalf C true).label ((splitGraph C true).vertexOf
              (liftOuterDart C (Subtype.mk C.wu C.hwu) (comp_inl_wu C)).1) = none
            rw [splitHalf_label, liftOuterDart_val, vProj_vertexOf, splitVal_mkSplit,
              dupBaseVertex_inl]
            exact C.hu.symm ▸ hl_Ce
          have hl_br : (splitHalf C true).toCombinatorialDessin.label
              (bdryVert (splitHalf C true) w_br) = none := by
            rw [label_eq_baseVertOf, baseVertOf_bdryVert]
            change (splitHalf C true).label ((splitGraph C true).vertexOf w_br.1) = none
            rw [splitHalf_label, vProj_vertexOf, splitVal_mkSplit, dupBaseVertex_inr_true]
            exact hl_Ce'
          simp only [ds_t, List.map_append, List.map_cons, List.map_nil, List.filter_append,
            List.length_append]
          have hmid0 : ([bdryVert (splitHalf C true)
                (liftOuterDart C (Subtype.mk C.wu C.hwu) (comp_inl_wu C)),
              bdryVert (splitHalf C true) w_br].filter
              fun v ↦ (splitHalf C true).toCombinatorialDessin.label v = some .r).length = 0 := by
            rw [List.filter_cons_of_neg (by simp [hl_wu]),
              List.filter_cons_of_neg (by simp [hl_br]), List.filter_nil, List.length_nil]
          rw [hmid0, add_zero]
          have hp_eq : (((pre.attach.map fun w ↦ liftOuterDart C w.1 (hcp w.1 w.2)).map
              (bdryVert (splitHalf C true))).filter
              fun v ↦ (splitHalf C true).toCombinatorialDessin.label v = some .r).length =
              (pre.filter fun w ↦ H.label (H.G.vertexOf w.1) = some .r).length := by
            rw [← liftInterval_verts C true pre hpre_nd hpre_ch.left_of_append hav_part.2.1 hcp,
              ← card_rVertices_eq_length_filter
                (liftInterval C true pre hpre_nd hpre_ch.left_of_append hav_part.2.1 hcp)]
            exact rVertices_liftInterval_card C true pre hpre_nd hpre_ch.left_of_append
              hav_part.2.1 hcp
          have hs_eq : (((suf.attach.map fun w ↦ liftOuterDart C w.1 (hcs w.1 w.2)).map
              (bdryVert (splitHalf C true))).filter
              fun v ↦ (splitHalf C true).toCombinatorialDessin.label v = some .r).length =
              (suf.filter fun w ↦ H.label (H.G.vertexOf w.1) = some .r).length := by
            have hsuf_ch' : suf.IsChain (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) :=
              (List.isChain_cons.mp hsuf_ch).2
            rw [← liftInterval_verts C true suf hsuf_nd hsuf_ch' hav_part.2.2.1 hcs,
              ← card_rVertices_eq_length_filter
                (liftInterval C true suf hsuf_nd hsuf_ch' hav_part.2.2.1 hcs)]
            exact rVertices_liftInterval_card C true suf hsuf_nd hsuf_ch' hav_part.2.2.1 hcs
          rw [hp_eq, hs_eq]
        have hr_sum : J.rVertices.card = J_t.rVertices.card + J_f.rVertices.card := by
          rw [hrJ_eq, hws_eq, hr_t, hr_f]
          have hw1_nr : ¬ (H.label (H.G.vertexOf w₁.1) = some .r) := by rw [hl₁]; simp
          have hw2_nr : ¬ (H.label (H.G.vertexOf w₂.1) = some .r) := by rw [hl₂]; simp
          have hw1_f : ([w₁].filter fun w ↦ H.label (H.G.vertexOf w.1) = some .r) = [] := by
            simp [hw1_nr]
          have hw2_f : ([w₂].filter fun w ↦ H.label (H.G.vertexOf w.1) = some .r) = [] := by
            simp [hw2_nr]
          simp only [List.filter_append, List.length_append, hw1_f, hw2_f, List.length_nil]
          omega
        have hns_u : ¬ isSpecH H (H.G.vertexOf C.e) := by
          rw [isSpecH_def, hl_Ce]; rintro (h | h) <;> cases h
        have hns_v : ¬ isSpecH H (H.G.vertexOf (H.G.edgeRev C.e)) := by
          rw [isSpecH_def, hl_Ce']; rintro (h | h) <;> cases h
        have hsp_sum := card_specialVertices_split C
        simp only [hns_u, hns_v, ↓reduceIte, add_zero] at hsp_sum
        omega
      · -- Case 2: κ ∉ J.verts
        obtain ⟨pre, suf, hws_eq⟩ := List.append_of_mem hwu_mem
        obtain ⟨C, hCwu, hCwv⟩ := chordData_of_areNeighbors hwu_ne_wv hN
        have hwu_eq : (⟨C.wu, C.hwu⟩ : OuterDart H) = wu := Subtype.ext hCwu
        have hCwu_cj : bdryVert H ⟨C.wu, C.hwu⟩ ∈ cjSet J := hwu_eq ▸ hσ_mem
        have hdeg_Ce : H.G.vertexDegree (H.G.vertexOf C.e) = 3 := C.hu ▸ hCwu ▸ hdeg_u3
        have hl_Ce : H.label (H.G.vertexOf C.e) = none := C.hu ▸ hCwu ▸ hl_u_none
        have hnd_all : (pre ++ ([wu] ++ suf)).Nodup := hws_eq ▸ hws_nd
        have hch_all : (pre ++ ([wu] ++ suf)).IsChain
            (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := hws_eq ▸ hws_ch
        have ⟨hpre_nd, hrest_nd, hd_pre⟩ := List.nodup_append.mp hnd_all
        have ⟨_, hsuf_nd, hd_wu⟩ := List.nodup_append.mp hrest_nd
        have hpre_av : ∀ w ∈ pre, w.1 ≠ C.wu ∧ w.1 ≠ C.wv := fun w hw ↦
          ⟨fun h ↦ hd_pre w hw wu (by simp) (Subtype.ext (h.trans hCwu)),
           fun h ↦ hwv_in (hws_eq ▸ List.mem_append_left _
             (Subtype.ext (h.trans hCwv) ▸ hw))⟩
        have hsuf_av : ∀ w ∈ suf, w.1 ≠ C.wu ∧ w.1 ≠ C.wv := fun w hw ↦
          ⟨fun h ↦ hd_wu wu (by simp) w hw (Subtype.ext (hCwu.symm.trans h.symm)),
           fun h ↦ hwv_in (hws_eq ▸ List.mem_append_right _
             (List.mem_cons_of_mem _ (Subtype.ext (h.trans hCwv) ▸ hw)))⟩
        have hpre_wu_ch : (pre ++ [Subtype.mk C.wu C.hwu]).IsChain
            (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
          rw [hwu_eq]
          have hc : ((pre ++ [wu]) ++ suf).IsChain
              (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := by
            simp only [List.append_assoc] at hch_all ⊢; exact hch_all
          exact hc.left_of_append
        have hwu_suf_ch : (wu :: suf).IsChain
            (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) := hch_all.right_of_append
        have hcp : ∀ w ∈ pre, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C true :=
          chain_before_end_comp C false pre rfl hpre_wu_ch hpre_av
        have hcs : ∀ w ∈ suf, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C false :=
          chain_after_end_comp C false hCwu.symm hwu_suf_ch hsuf_av
        let J_t := liftInterval C true pre hpre_nd hpre_wu_ch.left_of_append hpre_av hcp
        let J_f :=
          liftInterval C false suf hsuf_nd (List.isChain_cons.mp hwu_suf_ch).2 hsuf_av hcs
        let ds_t := pre.attach.map fun w ↦ liftOuterDart C w.1 (hcp w.1 w.2)
        let ds_f := suf.attach.map fun w ↦ liftOuterDart C w.1 (hcs w.1 w.2)
        have hJt := splitHalf_subinterval_props C true J m hSimple hNotDvd4 hdeg_Ce hCwu_cj
          ds_t J_t (liftInterval_verts C true pre hpre_nd hpre_wu_ch.left_of_append hpre_av hcp)
          fun d hd ↦ by
            obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hd
            refine Or.inr ⟨fun h ↦ (hpre_av w hw).1
                (H.outerFace_simple _ _ w.2 C.hwu
                  (((vProj_vertexOf_liftOuterDart C true w _).symm.trans h).trans
                    C.hu.symm)),
              fun h ↦ (hpre_av w hw).2
                (H.outerFace_simple _ _ w.2 C.hwv
                  (((vProj_vertexOf_liftOuterDart C true w _).symm.trans h).trans
                    C.hv.symm)),
              w, by rw [← hmap, hws_eq]; exact List.mem_map_of_mem (by simp [hw]),
              by rw [liftOuterDart_val, splitVal_mkSplit]⟩
        have hJf := splitHalf_subinterval_props C false J m hSimple hNotDvd4 hdeg_Ce hCwu_cj
          ds_f J_f
          (liftInterval_verts C false suf hsuf_nd (List.isChain_cons.mp hwu_suf_ch).2 hsuf_av hcs)
          fun d hd ↦ by
            obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hd
            refine Or.inr ⟨fun h ↦ (hsuf_av w hw).1
                (H.outerFace_simple _ _ w.2 C.hwu
                  (((vProj_vertexOf_liftOuterDart C false w _).symm.trans h).trans
                    C.hu.symm)),
              fun h ↦ (hsuf_av w hw).2
                (H.outerFace_simple _ _ w.2 C.hwv
                  (((vProj_vertexOf_liftOuterDart C false w _).symm.trans h).trans
                    C.hv.symm)),
              w, by rw [← hmap, hws_eq]; exact List.mem_map_of_mem (by simp [hw]),
              by rw [liftOuterDart_val, splitVal_mkSplit]⟩
        have hb_t := ih (splitHalf C true) J_t hJt.1 hJt.2.1 (by omega)
        have hb_f := ih (splitHalf C false) J_f hJf.1 hJf.2.1 (by omega)
        have hr_t := rVertices_liftInterval_card C true pre hpre_nd hpre_wu_ch.left_of_append
          hpre_av hcp
        have hr_f := rVertices_liftInterval_card C false suf hsuf_nd
          (List.isChain_cons.mp hwu_suf_ch).2 hsuf_av hcs
        have hr_sum : J.rVertices.card = J_t.rVertices.card + J_f.rVertices.card := by
          rw [hrJ_eq, hws_eq, hr_t, hr_f]
          have hwu_nr : ¬ (H.label (H.G.vertexOf wu.1) = some .r) := by rw [hl_u_none]; simp
          rw [List.filter_append, List.filter_cons_of_neg (by simp [hwu_nr]), List.length_append]
        have hns_u : ¬ isSpecH H (H.G.vertexOf C.e) := by
          rw [isSpecH_def, hl_Ce]; rintro (h | h) <;> cases h
        have hv_le : (@ite ℕ (isSpecH H (H.G.vertexOf (H.G.edgeRev C.e)))
            (Classical.propDecidable _) 1 0) ≤ 1 := by
          classical split_ifs <;> omega
        have hsp_sum := card_specialVertices_split C
        simp only [hns_u, ↓reduceIte, add_zero] at hsp_sum
        omega

/-! ### 2. Public Exports for Combinatorial Real Dessins -/

namespace CombinatorialDessin

/-- **Lemma 4.2** of `arXiv:2409.01651v1`: in a combinatorial real dessin `Γ`
that is simple with respect to `J`, if two nodes `α, β ∈ J` are neighbors, then `α` is special if
and only if `β` is special. -/
theorem isSpecial_iff_of_areNeighbors_mem_interval (Γ : CombinatorialDessin.{0})
    (J : Γ.RealInterval) (m : ℕ) (hSimple : Γ.IsSimpleWrt J m)
    {α β : Γ.G.Vertex} (hα : α ∈ J.verts) (hβ : β ∈ J.verts) (hN : Γ.AreNeighbors α β) :
    Γ.IsSpecial α ↔ Γ.IsSpecial β := by
  let e := Γ.isoToHalfToCombinatorial
  let J₀ := unmapInterval e J
  have hS₀ : Γ.toHalfDessin.toCombinatorialDessin.IsSimpleWrt J₀ m :=
    (e.isSimpleWrt_iff J₀ m).mpr ((mapInterval_unmapInterval e J).symm ▸ hSimple)
  have hα₀ : e.iso.vertexEquiv.symm α ∈ J₀.verts := by
    rw [unmapInterval_verts]; exact List.mem_map_of_mem hα
  have hβ₀ : e.iso.vertexEquiv.symm β ∈ J₀.verts := by
    rw [unmapInterval_verts]; exact List.mem_map_of_mem hβ
  have hN₀ : Γ.toHalfDessin.toCombinatorialDessin.AreNeighbors
      (e.iso.vertexEquiv.symm α) (e.iso.vertexEquiv.symm β) := by
    refine (e.areNeighbors_iff _ _).mp ?_
    rwa [e.iso.vertexEquiv.apply_symm_apply, e.iso.vertexEquiv.apply_symm_apply]
  have hiff := isSpecial_iff_half Γ.toHalfDessin J₀ m hS₀ hα₀ hβ₀ hN₀
  have h₁ := e.isSpecial_iff (e.iso.vertexEquiv.symm α)
  rw [e.iso.vertexEquiv.apply_symm_apply] at h₁
  have h₂ := e.isSpecial_iff (e.iso.vertexEquiv.symm β)
  rw [e.iso.vertexEquiv.apply_symm_apply] at h₂
  exact h₁.trans (hiff.trans h₂.symm)

/-- **Proposition 4.3** of `arXiv:2409.01651v1`: in a
combinatorial real dessin `Γ` that is simple with respect to `J` such that every special vertex in
`J` has valency not divisible by `4`, the number of `r`-labeled vertices in `J` satisfies
`# R_J + 1 ≤ # S`. -/
theorem card_rVertices_add_one_le_card_specialVertices (Γ : CombinatorialDessin.{0})
    (J : Γ.RealInterval) (m : ℕ) (hSimple : Γ.IsSimpleWrt J m)
    (hNotDvd4 : ∀ x ∈ J.verts, Γ.IsSpecial x → ¬ 4 ∣ Γ.G.vertexDegree x) :
    J.rVertices.card + 1 ≤ Γ.specialVertices.card := by
  let e := Γ.isoToHalfToCombinatorial
  let J₀ := unmapInterval e J
  have hS₀ : Γ.toHalfDessin.toCombinatorialDessin.IsSimpleWrt J₀ m :=
    (e.isSimpleWrt_iff J₀ m).mpr ((mapInterval_unmapInterval e J).symm ▸ hSimple)
  have hnd₀ : ∀ x ∈ J₀.verts, Γ.toHalfDessin.toCombinatorialDessin.IsSpecial x →
      ¬ 4 ∣ Γ.toHalfDessin.toCombinatorialDessin.G.vertexDegree x := by
    intro x hx hsp
    rw [unmapInterval_verts] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy_sp : Γ.IsSpecial y := by
      have h := (e.isSpecial_iff (e.iso.vertexEquiv.symm y)).mpr hsp
      rwa [e.iso.vertexEquiv.apply_symm_apply] at h
    have hd_eq : Γ.toHalfDessin.toCombinatorialDessin.G.vertexDegree
        (e.iso.vertexEquiv.symm y) = Γ.G.vertexDegree y := by
      have h := e.iso.vertexDegree_eq (e.iso.vertexEquiv.symm y)
      rw [e.iso.vertexEquiv.apply_symm_apply] at h
      exact h.symm
    rw [hd_eq]; exact hNotDvd4 y hy hy_sp
  have hb := card_rVertices_half_bound Γ.toHalfDessin J₀ m hS₀ hnd₀
  have hr_eq : J.rVertices.card = J₀.rVertices.card := by
    have := e.card_rVertices_eq J₀; rwa [mapInterval_unmapInterval] at this
  rw [hr_eq, e.card_specialVertices_eq]; exact hb

/-- Odd-`m` specialization of Proposition 4.3: when `Odd m`,
every special vertex in `J` has valency `2 * m`, which is automatically not divisible by `4`. -/
theorem card_rVertices_add_one_le_card_specialVertices_of_odd (Γ : CombinatorialDessin.{0})
    (J : Γ.RealInterval) (m : ℕ) (hSimple : Γ.IsSimpleWrt J m) (hm : Odd m) :
    J.rVertices.card + 1 ≤ Γ.specialVertices.card :=
  Γ.card_rVertices_add_one_le_card_specialVertices J m hSimple fun x hx hsp ⟨c, hc⟩ ↦ by
    obtain ⟨k, rfl⟩ := hm
    have hd := hSimple.2.2 x hsp (Or.inr hx)
    omega

end CombinatorialDessin

end Papers.arxiv_2409_01651
