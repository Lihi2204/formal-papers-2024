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

public import Papers.arxiv_2409_01651.ChordSplitHalf

/-!
# Chord-Splitting Special-Vertex Count, Simplicity, and Interval Lifts

Proves the special-vertex splitting identity `card_specialVertices_split`, preservation of
simplicity `isSimpleDessin_splitHalf`, and boundary-interval lifts `liftInterval` and
`liftOuterBridgeInterval` for chord surgery on `HalfDessin` (`arXiv:2409.01651v1`, Section 4),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset TauCeti

universe u

/-! ### 1. Special-Vertex Count Under Chord Splitting -/

/-- Predicate asserting that vertex `z` of a half-disk dessin `H` carries label `p` or `q`. -/
def isSpecH (H : HalfDessin.{u}) (z : H.G.Vertex) : Prop :=
  H.label z = some .p ∨ H.label z = some .q

theorem isSpecH_def (H : HalfDessin.{u}) (z : H.G.Vertex) :
    isSpecH H z ↔ H.label z = some .p ∨ H.label z = some .q := by rfl

@[simp] theorem isSpecH_splitHalf {H : HalfDessin.{u}} (C : ChordData H) (s : Bool)
    (q : (splitGraph C s).Vertex) :
    isSpecH (splitHalf C s) q ↔ isSpecH H (vProj C s q) := by
  rw [isSpecH_def (splitHalf C s) q, isSpecH_def H (vProj C s q), splitHalf_label]

private theorem card_specialVertices_half (H : HalfDessin.{0}) :
    H.toCombinatorialDessin.specialVertices.card =
      ∑ z : H.G.Vertex,
        @ite _ (isSpecH H z) (Classical.propDecidable _)
          (@ite _ (IsBoundaryVertex H.G H.outerFace z) (Classical.propDecidable _) 1 2) 0 := by
  classical
  have h1 : H.toCombinatorialDessin.specialVertices.card =
      Fintype.card
        {x : H.toCombinatorialDessin.G.Vertex // H.toCombinatorialDessin.IsSpecial x} := by
    rw [Fintype.card_subtype]; congr 1; ext x
    simp only [mem_filter, mem_univ, true_and, H.toCombinatorialDessin.mem_specialVertices_iff]
  let f1 : {v : {z // IsBoundaryVertex H.G H.outerFace z} // isSpecH H v.1} ⊕
      (Bool × {v : {z // ¬ IsBoundaryVertex H.G H.outerFace z} // isSpecH H v.1}) →
      {x : H.toCombinatorialDessin.G.Vertex // H.toCombinatorialDessin.IsSpecial x}
    | .inl ⟨v, hv⟩ => ⟨(halfVertexEquiv H).symm (.inl v), by
        rw [isSpecial_iff_baseVertOf, baseVertOf_halfVertexEquiv_symm_inl]; exact hv⟩
    | .inr (b, ⟨v, hv⟩) => ⟨(halfVertexEquiv H).symm (.inr (b, v)), by
        rw [isSpecial_iff_baseVertOf, baseVertOf_halfVertexEquiv_symm_inr]; exact hv⟩
  have hf1 : Function.Bijective f1 := ⟨by
      rintro (⟨v₁, _⟩ | ⟨b₁, ⟨v₁, _⟩⟩) (⟨v₂, _⟩ | ⟨b₂, ⟨v₂, _⟩⟩) h
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj
          ((halfVertexEquiv H).symm.injective (congrArg Subtype.val h))))
      · exact absurd ((halfVertexEquiv H).symm.injective (congrArg Subtype.val h)) Sum.inl_ne_inr
      · exact absurd ((halfVertexEquiv H).symm.injective (congrArg Subtype.val h)) Sum.inr_ne_inl
      · have hi := Prod.mk.inj (Sum.inr.inj
          ((halfVertexEquiv H).symm.injective (congrArg Subtype.val h)))
        exact congrArg Sum.inr (Prod.ext hi.1 (Subtype.ext hi.2)),
    fun ⟨x, hx⟩ ↦ by
      rcases he : halfVertexEquiv H x with v | ⟨b, v⟩
      · have hx' := (halfVertexEquiv H).symm_apply_eq.mpr he.symm
        have hsp := (isSpecial_iff_baseVertOf H _).mp (hx'.symm ▸ hx)
        rw [baseVertOf_halfVertexEquiv_symm_inl] at hsp
        exact ⟨.inl ⟨v, hsp⟩, Subtype.ext hx'⟩
      · have hx' := (halfVertexEquiv H).symm_apply_eq.mpr he.symm
        have hsp := (isSpecial_iff_baseVertOf H _).mp (hx'.symm ▸ hx)
        rw [baseVertOf_halfVertexEquiv_symm_inr] at hsp
        exact ⟨.inr (b, ⟨v, hsp⟩), Subtype.ext hx'⟩⟩
  have hc1 := (Fintype.card_congr (Equiv.ofBijective f1 hf1)).symm
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at hc1
  have hP (P : H.G.Vertex → Prop) [DecidablePred P] :
      Fintype.card {v : {z // P z} // isSpecH H v.1} =
        ∑ z : H.G.Vertex, if isSpecH H z ∧ P z then 1 else 0 := by
    rw [Fintype.card_subtype, sum_boole, Nat.cast_id]
    exact card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2, v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      fun z hz ↦ ⟨⟨z, (mem_filter.mp hz).2.2⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩,
        rfl⟩
  rw [h1, hc1, hP (IsBoundaryVertex H.G H.outerFace),
    hP (fun z ↦ ¬ IsBoundaryVertex H.G H.outerFace z), two_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases hs : isSpecH H z <;> by_cases hb : IsBoundaryVertex H.G H.outerFace z <;> simp [hs, hb]

theorem card_specialVertices_split {H : HalfDessin.{0}} (C : ChordData H) :
    (splitHalf C true).toCombinatorialDessin.specialVertices.card +
      (splitHalf C false).toCombinatorialDessin.specialVertices.card =
    H.toCombinatorialDessin.specialVertices.card +
      (@ite _ (isSpecH H (H.G.vertexOf C.e)) (Classical.propDecidable _) 1 0) +
      (@ite _ (isSpecH H (H.G.vertexOf (H.G.edgeRev C.e)))
        (Classical.propDecidable _) 1 0) := by
  classical
  let w (N : HalfDessin.{0}) (z : N.G.Vertex) : ℕ :=
    @ite _ (isSpecH N z) (Classical.propDecidable _)
      (@ite _ (IsBoundaryVertex N.G N.outerFace z) (Classical.propDecidable _) 1 2) 0
  have himg (s : Bool) : ∑ q : (splitGraph C s).Vertex, w (splitHalf C s) q =
      ∑ z ∈ univ.image (vProj C s), w H z := by
    rw [sum_image fun _ _ _ _ h ↦ vProj_injective C s h]
    refine sum_congr rfl fun q _ ↦ ?_
    dsimp only [w]
    simp only [isSpecH_splitHalf, splitHalf_G, splitHalf_outerFace, isBoundaryVertex_split_iff]
  have hmem_end (s b : Bool) : dupBaseVertex C (.inr b) ∈ univ.image (vProj C s) := by
    obtain ⟨qt, qf, hqt, hqf, _⟩ := vertexDegree_split_end C b
    cases s <;> [exact mem_image.mpr ⟨qf, mem_univ _, hqf⟩;
      exact mem_image.mpr ⟨qt, mem_univ _, hqt⟩]
  have hpartition (z : H.G.Vertex) (hzu : z ≠ H.G.vertexOf C.e)
      (hzv : z ≠ H.G.vertexOf (H.G.edgeRev C.e)) :
      (z ∈ univ.image (vProj C true) ↔ ¬ z ∈ univ.image (vProj C false)) := by
    obtain ⟨d, rfl⟩ := H.G.vertexOf_surjective z
    have hc_iff (s : Bool) : H.G.vertexOf d ∈ univ.image (vProj C s) ↔
        (dupRibbonGraph C).componentOf (.inl d) = dupComp C s := by
      refine ⟨fun hm ↦ ?_, fun hc ↦
        mem_image.mpr ⟨(splitGraph C s).vertexOf (mkSplit C (.inl d) hc), mem_univ _, by simp⟩⟩
      obtain ⟨q, _, hq⟩ := mem_image.mp hm
      obtain ⟨y, rfl⟩ := (splitGraph C s).vertexOf_surjective q
      rw [vProj_vertexOf] at hq
      rcases hy : splitVal C y with d' | b'
      · rw [hy, dupBaseVertex_inl] at hq
        exact (eq_of_sameCycle (dupRibbonGraph C).componentOf_rot
          (dupRot_sameCycle_of_ne C hq.symm hzu hzv)).trans (hy ▸ splitComp C y)
      · exfalso; rw [hy] at hq
        cases b' <;> [exact hzu (dupBaseVertex_inr_false C ▸ hq).symm;
          exact hzv (dupBaseVertex_inr_true C ▸ hq).symm]
    rw [hc_iff true, hc_iff false]
    exact ⟨fun ht hf ↦ dupComp_true_ne_false C (ht.symm.trans hf),
      fun hnf ↦ (dupRibbonGraph_componentOf_cases C (.inl d)).resolve_right hnf⟩
  let St := univ.image (vProj C true)
  let Sf := univ.image (vProj C false)
  have hmem_u (s : Bool) : H.G.vertexOf C.e ∈ univ.image (vProj C s) := by
    simpa using hmem_end s false
  have hmem_v (s : Bool) : H.G.vertexOf (H.G.edgeRev C.e) ∈ univ.image (vProj C s) := by
    simpa using hmem_end s true
  have hinter : St ∩ Sf = {H.G.vertexOf C.e, H.G.vertexOf (H.G.edgeRev C.e)} := by
    ext z; simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨fun ⟨ht, hf⟩ ↦ ?_, ?_⟩
    · by_contra hne; rw [not_or] at hne; exact (hpartition z hne.1 hne.2).mp ht hf
    · rintro (rfl | rfl) <;>
        [exact ⟨hmem_u true, hmem_u false⟩;
         exact ⟨hmem_v true, hmem_v false⟩]
  have hunion : St ∪ Sf = univ := by
    ext z; simp only [mem_union, mem_univ, iff_true]
    by_cases hu : z = H.G.vertexOf C.e
    · exact Or.inl (hu ▸ hmem_u true)
    · by_cases hv : z = H.G.vertexOf (H.G.edgeRev C.e)
      · exact Or.inl (hv ▸ hmem_v true)
      · by_cases ht : z ∈ St
        · exact Or.inl ht
        · exact Or.inr (by by_contra hf; exact ht ((hpartition z hu hv).mpr hf))
  have hinc := sum_union_inter (s₁ := St) (s₂ := Sf) (f := w H)
  rw [hunion, hinter, sum_pair C.huv] at hinc
  have hbu : IsBoundaryVertex H.G H.outerFace (H.G.vertexOf C.e) := ⟨C.wu, C.hwu, C.hu⟩
  have hbv : IsBoundaryVertex H.G H.outerFace (H.G.vertexOf (H.G.edgeRev C.e)) :=
    ⟨C.wv, C.hwv, C.hv⟩
  have hwu : w H (H.G.vertexOf C.e) =
      @ite _ (isSpecH H (H.G.vertexOf C.e)) (Classical.propDecidable _) 1 0 := by
    dsimp only [w]; simp [hbu]
  have hwv : w H (H.G.vertexOf (H.G.edgeRev C.e)) =
      @ite _ (isSpecH H (H.G.vertexOf (H.G.edgeRev C.e))) (Classical.propDecidable _) 1 0 := by
    dsimp only [w]; simp [hbv]
  have hbt := (card_specialVertices_half (splitHalf C true)).trans (himg true)
  have hbf := (card_specialVertices_half (splitHalf C false)).trans (himg false)
  have hbH := card_specialVertices_half H
  dsimp only [w] at hbt hbf hbH hinc hwu hwv
  rw [hbt, hbf, hbH]
  change (∑ z ∈ St, _) + (∑ z ∈ Sf, _) = _
  omega

/-! ### 2. Simplicity Preservation Under Chord Splitting -/

theorem ne_of_areNeighbors_of_deg_three {H : HalfDessin.{u}} {wu : OuterDart H}
    (hdeg : H.G.vertexDegree (H.G.vertexOf wu.1) = 3) :
    ¬ H.toCombinatorialDessin.AreNeighbors (bdryVert H wu) (bdryVert H wu) := by
  rintro ⟨_, _, ⟨b, d⟩, hnc, hdu, hdv⟩
  have hd' : H.G.faceOf (H.G.edgeRev d.1) ≠ H.outerFace := fun h ↦
    hnc (doubleConjD_of_eq H.G H.outerFace h)
  have hrev : H.toCombinatorialDessin.G.edgeRev (b, d) = (b, ⟨H.G.edgeRev d.1, hd'⟩) :=
    doubleEdgeRev_of_ne H.G H.outerFace hd'
  have hbvu : doubleBaseVertex H.G H.outerFace (b, d) = H.G.vertexOf wu.1 := by
    rw [← baseVertOf_vertexOf H (b, d), hdu, baseVertOf_bdryVert]
  have hbvv : doubleBaseVertex H.G H.outerFace (b, ⟨H.G.edgeRev d.1, hd'⟩) =
      H.G.vertexOf wu.1 := by
    rw [← baseVertOf_vertexOf H (b, ⟨H.G.edgeRev d.1, hd'⟩), ← hrev, hdv, baseVertOf_bdryVert]
  have he_v : H.G.vertexOf d.1 = H.G.vertexOf wu.1 ∧
      H.G.vertexOf (H.G.edgeRev d.1) = H.G.vertexOf wu.1 := by
    cases b
    · rw [doubleBaseVertex_false] at hbvu hbvv
      rw [H.G.edgeRev_apply_apply] at hbvv; exact ⟨hbvv, hbvu⟩
    · rw [doubleBaseVertex_true] at hbvu hbvv
      exact ⟨hbvu, hbvv⟩
  have hrwu_f : H.G.faceOf (H.G.edgeRev (H.G.rot wu.1)) = H.outerFace :=
    (faceOf_edgeRev_rot_outer wu.2).1
  have h12 : wu.1 ≠ H.G.rot wu.1 := fun h ↦
    (faceOf_edgeRev_rot_outer wu.2).2 ((congrArg H.G.faceOf h).symm.trans wu.2)
  have h13 : wu.1 ≠ d.1 := fun h ↦ d.2 (h ▸ wu.2)
  have h14 : wu.1 ≠ H.G.edgeRev d.1 := fun h ↦ hd' (h ▸ wu.2)
  have h23 : H.G.rot wu.1 ≠ d.1 := fun h ↦ hd' (h ▸ hrwu_f)
  have h24 : H.G.rot wu.1 ≠ H.G.edgeRev d.1 := fun h ↦
    d.2 (by rw [← H.G.edgeRev_apply_apply d.1, ← h]; exact hrwu_f)
  have h34 : d.1 ≠ H.G.edgeRev d.1 := (H.G.edgeRev_ne d.1).symm
  let S : Finset H.G.D := {wu.1, H.G.rot wu.1, d.1, H.G.edgeRev d.1}
  have hScard : S.card = 4 := by simp [S, h12, h13, h14, h23, h24, h34]
  have hSsub : S ⊆ univ.filter fun x : H.G.D ↦ H.G.vertexOf x = H.G.vertexOf wu.1 := by
    intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rw [mem_filter]
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact ⟨mem_univ _, by first | rfl | exact H.G.vertexOf_rot wu.1 | exact he_v.1 | exact he_v.2⟩
  have hle := card_le_card hSsub
  rw [hScard, ← H.G.vertexDegree_def, hdeg] at hle; omega

private theorem bdry_deg_ge_three_of_chord (N : HalfDessin.{u}) {d : N.G.D}
    (hd : N.G.faceOf d ≠ N.outerFace) (hd' : N.G.faceOf (N.G.edgeRev d) ≠ N.outerFace)
    (hb : IsBoundaryVertex N.G N.outerFace (N.G.vertexOf d)) :
    3 ≤ N.G.vertexDegree (N.G.vertexOf d) := by
  obtain ⟨w, hw, hwv⟩ := hb
  have h12 : w ≠ N.G.rot w := fun h ↦
    (faceOf_edgeRev_rot_outer hw).2 ((congrArg N.G.faceOf h).symm.trans hw)
  have h13 : w ≠ d := fun h ↦ hd (h ▸ hw)
  have h23 : N.G.rot w ≠ d := fun h ↦ hd' (h ▸ (faceOf_edgeRev_rot_outer hw).1)
  rw [N.G.vertexDegree_def]
  have hc : ({w, N.G.rot w, d} : Finset N.G.D).card = 3 := by simp [h12, h13, h23]
  rw [← hc]; refine card_le_card fun x hx ↦ ?_
  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
  · exact mem_filter.mpr ⟨mem_univ _, hwv⟩
  · exact mem_filter.mpr ⟨mem_univ _, (N.G.vertexOf_rot w).trans hwv⟩
  · exact mem_filter.mpr ⟨mem_univ _, rfl⟩

private theorem splitHalf_end_deg_two {H : HalfDessin.{0}} (C : ChordData H) (s b : Bool)
    (hdeg : H.G.vertexDegree (dupBaseVertex C (.inr b)) = 3)
    (q : (splitGraph C s).Vertex) (hq : vProj C s q = dupBaseVertex C (.inr b)) :
    (splitHalf C s).G.vertexDegree q = 2 := by
  obtain ⟨qt, qf, hqt, hqf, hsum, hgt, hgf⟩ := vertexDegree_split_end C b
  cases s
  · rw [vProj_injective C false (hq.trans hqf.symm)]
    change (splitGraph C false).vertexDegree qf = 2; omega
  · rw [vProj_injective C true (hq.trans hqt.symm)]
    change (splitGraph C true).vertexDegree qt = 2; omega

theorem splitHalf_ns_node_ne_ends {H : HalfDessin.{0}} (C : ChordData H) (s : Bool)
    (hSimple : H.toCombinatorialDessin.IsSimpleDessin)
    (hdeg_u : H.G.vertexDegree (H.G.vertexOf C.e) = 3)
    {x' : (splitHalf C s).toCombinatorialDessin.G.Vertex}
    (hx'_node : (splitHalf C s).toCombinatorialDessin.IsNode x')
    (hx'_ns : ¬ (splitHalf C s).toCombinatorialDessin.IsSpecial x') :
    vProj C s (baseVertOf (splitHalf C s) x') ≠ H.G.vertexOf C.e ∧
      vProj C s (baseVertOf (splitHalf C s) x') ≠ H.G.vertexOf (H.G.edgeRev C.e) := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · rcases he : halfVertexEquiv (splitHalf C s) x' with v | ⟨b, v⟩
    · have hx' := (halfVertexEquiv (splitHalf C s)).symm_apply_eq.mpr he.symm
      have hvz : vProj C s v.1 = H.G.vertexOf C.e := by
        rw [← baseVertOf_halfVertexEquiv_symm_inl (splitHalf C s) v, hx']; exact hu
      have hd := vertexDegree_halfVertexEquiv_inl (splitHalf C s) v
      rw [hx', splitHalf_end_deg_two C s false (by simpa using hdeg_u) v.1
        (hvz.trans (dupBaseVertex_inr_false C).symm)] at hd
      rw [CombinatorialDessin.IsNode_def] at hx'_node; omega
    · have hx' := (halfVertexEquiv (splitHalf C s)).symm_apply_eq.mpr he.symm
      have hvz : vProj C s v.1 = H.G.vertexOf C.e := by
        rw [← baseVertOf_halfVertexEquiv_symm_inr (splitHalf C s) b v, hx']; exact hu
      exact False.elim (v.2 ((isBoundaryVertex_split_iff C s v.1).mpr
        ⟨C.wu, C.hwu, C.hu.trans hvz.symm⟩))
  · rcases he : halfVertexEquiv (splitHalf C s) x' with v | ⟨b, v⟩
    · have hx' := (halfVertexEquiv (splitHalf C s)).symm_apply_eq.mpr he.symm
      have hvz : vProj C s v.1 = H.G.vertexOf (H.G.edgeRev C.e) := by
        rw [← baseVertOf_halfVertexEquiv_symm_inl (splitHalf C s) v, hx']; exact hv
      obtain ⟨qt, qf, hqt, hqf, hsum, hgt, hgf⟩ := vertexDegree_split_end C true
      rw [dupBaseVertex_inr_true] at hsum hqt hqf
      have hle : (splitHalf C s).G.vertexDegree v.1 ≤
          H.G.vertexDegree (H.G.vertexOf (H.G.edgeRev C.e)) - 1 := by
        cases s
        · rw [vProj_injective C false (hvz.trans hqf.symm)]
          change (splitGraph C false).vertexDegree qf ≤ _; omega
        · rw [vProj_injective C true (hvz.trans hqt.symm)]
          change (splitGraph C true).vertexDegree qt ≤ _; omega
      have hd' := vertexDegree_halfVertexEquiv_inl (splitHalf C s) v; rw [hx'] at hd'
      have hx₀_node : H.toCombinatorialDessin.IsNode (bdryVert H ⟨C.wv, C.hwv⟩) := by
        rw [CombinatorialDessin.IsNode_def] at hx'_node ⊢
        rw [vertexDegree_bdryVert]; change 3 ≤ 2 * (H.G.vertexDegree (H.G.vertexOf C.wv) - 1)
        rw [C.hv]; omega
      have hx₀_ns : ¬ H.toCombinatorialDessin.IsSpecial (bdryVert H ⟨C.wv, C.hwv⟩) := by
        rw [isSpecial_iff_baseVertOf, baseVertOf_bdryVert]
        change ¬ (H.label (H.G.vertexOf C.wv) = _ ∨ _); rw [C.hv, ← hv]
        exact fun hsp ↦ hx'_ns ((isSpecial_iff_baseVertOf (splitHalf C s) x').mpr hsp)
      have ⟨hd₀, _⟩ := hSimple.1 _ hx₀_node hx₀_ns
      rw [vertexDegree_bdryVert] at hd₀
      change 2 * (H.G.vertexDegree (H.G.vertexOf C.wv) - 1) = 4 at hd₀
      rw [C.hv] at hd₀; have := (splitHalf C s).G.vertexDegree_pos v.1
      rw [CombinatorialDessin.IsNode_def] at hx'_node; omega
    · have hx' := (halfVertexEquiv (splitHalf C s)).symm_apply_eq.mpr he.symm
      have hvz : vProj C s v.1 = H.G.vertexOf (H.G.edgeRev C.e) := by
        rw [← baseVertOf_halfVertexEquiv_symm_inr (splitHalf C s) b v, hx']; exact hv
      exact False.elim (v.2 ((isBoundaryVertex_split_iff C s v.1).mpr
        ⟨C.wv, C.hwv, C.hv.trans hvz.symm⟩))

theorem isSimpleDessin_splitHalf {H : HalfDessin.{0}} (C : ChordData H) (s : Bool)
    (hSimple : H.toCombinatorialDessin.IsSimpleDessin)
    (hdeg_u : H.G.vertexDegree (H.G.vertexOf C.e) = 3) :
    (splitHalf C s).toCombinatorialDessin.IsSimpleDessin := by
  refine ⟨fun x' hx'_node hx'_ns ↦ ?_, fun x' hx'_real hx'_node hx'_ns ↦ ?_⟩
  · obtain ⟨hzu, hzv⟩ := splitHalf_ns_node_ne_ends C s hSimple hdeg_u hx'_node hx'_ns
    have hq_deg : (splitHalf C s).G.vertexDegree (baseVertOf (splitHalf C s) x') =
        H.G.vertexDegree (vProj C s (baseVertOf (splitHalf C s) x')) :=
      vertexDegree_split_of_ne C hzu hzv
    rcases he : halfVertexEquiv (splitHalf C s) x' with v | ⟨b, v⟩
    · have hx' := (halfVertexEquiv (splitHalf C s)).symm_apply_eq.mpr he.symm
      have hvq : v.1 = baseVertOf (splitHalf C s) x' := by
        rw [← hx', baseVertOf_halfVertexEquiv_symm_inl]
      obtain ⟨w, hw, hwv⟩ := (isBoundaryVertex_split_iff C s v.1).mp v.2
      let x₀ := bdryVert H ⟨w, hw⟩
      have hd' : (splitHalf C s).toCombinatorialDessin.G.vertexDegree x' =
          H.toCombinatorialDessin.G.vertexDegree x₀ := by
        rw [← hx', vertexDegree_halfVertexEquiv_inl (splitHalf C s) v,
          vertexDegree_bdryVert H ⟨w, hw⟩, hvq, hq_deg]
        change _ = 2 * (H.G.vertexDegree (H.G.vertexOf w) - 1); rw [hwv, hvq]
      have hx₀_ns : ¬ H.toCombinatorialDessin.IsSpecial x₀ := by
        rw [isSpecial_iff_baseVertOf, baseVertOf_bdryVert]
        change ¬ (H.label (H.G.vertexOf w) = _ ∨ _); rw [hwv, hvq]
        exact fun hsp ↦ hx'_ns ((isSpecial_iff_baseVertOf (splitHalf C s) x').mpr hsp)
      have hx₀_node : H.toCombinatorialDessin.IsNode x₀ := by
        rw [CombinatorialDessin.IsNode_def] at hx'_node ⊢; rw [← hd']; exact hx'_node
      have ⟨hd₀, hl₀⟩ := hSimple.1 x₀ hx₀_node hx₀_ns
      refine ⟨hd'.trans hd₀, ?_⟩
      rw [label_eq_baseVertOf]; change H.label (vProj C s (baseVertOf (splitHalf C s) x')) ≠ _
      rwa [← hvq, ← hwv, ← baseVertOf_bdryVert H ⟨w, hw⟩, ← label_eq_baseVertOf]
    · have hx' := (halfVertexEquiv (splitHalf C s)).symm_apply_eq.mpr he.symm
      have hvq : v.1 = baseVertOf (splitHalf C s) x' := by
        rw [← hx', baseVertOf_halfVertexEquiv_symm_inr]
      have hz_nb : ¬ IsBoundaryVertex H.G H.outerFace
          (vProj C s (baseVertOf (splitHalf C s) x')) :=
        fun hzb ↦ v.2 (hvq.symm ▸ (isBoundaryVertex_split_iff C s _).mpr hzb)
      let x₀ := (halfVertexEquiv H).symm
        (.inr (true, ⟨vProj C s (baseVertOf (splitHalf C s) x'), hz_nb⟩))
      have hd' : (splitHalf C s).toCombinatorialDessin.G.vertexDegree x' =
          H.toCombinatorialDessin.G.vertexDegree x₀ := by
        rw [← hx', vertexDegree_halfVertexEquiv_inr (splitHalf C s) b v,
          vertexDegree_halfVertexEquiv_inr H true _, hvq, hq_deg]
      have hx₀_ns : ¬ H.toCombinatorialDessin.IsSpecial x₀ := by
        rw [isSpecial_iff_baseVertOf]; dsimp only [x₀]; rw [baseVertOf_halfVertexEquiv_symm_inr]
        exact fun hsp ↦ hx'_ns ((isSpecial_iff_baseVertOf (splitHalf C s) x').mpr hsp)
      have hx₀_node : H.toCombinatorialDessin.IsNode x₀ := by
        rw [CombinatorialDessin.IsNode_def] at hx'_node ⊢; rw [← hd']; exact hx'_node
      have ⟨hd₀, hl₀⟩ := hSimple.1 x₀ hx₀_node hx₀_ns
      refine ⟨hd'.trans hd₀, ?_⟩
      rw [label_eq_baseVertOf]; change H.label (vProj C s (baseVertOf (splitHalf C s) x')) ≠ _
      rw [label_eq_baseVertOf] at hl₀; dsimp only [x₀] at hl₀
      rwa [baseVertOf_halfVertexEquiv_symm_inr] at hl₀
  · obtain ⟨hzu', hzv'⟩ := splitHalf_ns_node_ne_ends C s hSimple hdeg_u hx'_node hx'_ns
    obtain ⟨w', rfl⟩ := (isRealVertex_iff_exists_bdryVert (splitHalf C s) x').mp hx'_real
    let q' : (splitGraph C s).Vertex := (splitHalf C s).G.vertexOf w'.1
    have hzu : vProj C s q' ≠ H.G.vertexOf C.e := by rwa [baseVertOf_bdryVert] at hzu'
    have hzv : vProj C s q' ≠ H.G.vertexOf (H.G.edgeRev C.e) := by
      rwa [baseVertOf_bdryVert] at hzv'
    obtain ⟨w, hw, hwv⟩ := (isBoundaryVertex_split_iff C s q').mp ⟨w'.1, w'.2, rfl⟩
    let x₀ := bdryVert H ⟨w, hw⟩
    have hx₀_node : H.toCombinatorialDessin.IsNode x₀ := by
      rw [CombinatorialDessin.IsNode_def] at hx'_node ⊢
      rw [vertexDegree_bdryVert H ⟨w, hw⟩]
      change 3 ≤ 2 * (H.G.vertexDegree (H.G.vertexOf w) - 1)
      have hqd : (splitHalf C s).G.vertexDegree q' = H.G.vertexDegree (vProj C s q') :=
        vertexDegree_split_of_ne C hzu hzv
      rw [vertexDegree_bdryVert] at hx'_node; rw [hwv, ← hqd]; omega
    have hx₀_ns : ¬ H.toCombinatorialDessin.IsSpecial x₀ := by
      rw [isSpecial_iff_baseVertOf, baseVertOf_bdryVert]
      change ¬ (H.label (H.G.vertexOf w) = _ ∨ _); rw [hwv]
      exact fun hsp ↦ hx'_ns ((isSpecial_iff_baseVertOf (splitHalf C s)
        (bdryVert (splitHalf C s) w')).mpr (by rw [baseVertOf_bdryVert]; exact hsp))
    have hx₀_real : H.toCombinatorialDessin.IsRealVertex x₀ :=
      (isRealVertex_iff_exists_bdryVert H x₀).mpr ⟨⟨w, hw⟩, rfl⟩
    obtain ⟨y₀, hy₀_real, _, _, _, p₀, hnc, hdu, hdv⟩ := hSimple.2 x₀ hx₀_real hx₀_node hx₀_ns
    obtain ⟨wy, rfl⟩ := (isRealVertex_iff_exists_bdryVert H y₀).mp hy₀_real
    have hbvu : doubleBaseVertex H.G H.outerFace p₀ = H.G.vertexOf w := by
      rw [← baseVertOf_vertexOf, hdu, baseVertOf_bdryVert]
    rcases p₀ with ⟨b, d⟩
    have hd_rev_ne : H.G.faceOf (H.G.edgeRev d.1) ≠ H.outerFace := fun h ↦
      hnc (doubleConjD_of_eq H.G H.outerFace h)
    let p₀_rev : H.toCombinatorialDessin.G.D := (b, ⟨H.G.edgeRev d.1, hd_rev_ne⟩)
    have hrev : H.toCombinatorialDessin.G.edgeRev (b, d) = p₀_rev :=
      doubleEdgeRev_of_ne H.G H.outerFace hd_rev_ne
    have hdv' : H.toCombinatorialDessin.G.vertexOf p₀_rev = bdryVert H wy := hrev ▸ hdv
    have hbvv : doubleBaseVertex H.G H.outerFace p₀_rev = H.G.vertexOf wy.1 := by
      rw [← baseVertOf_vertexOf, hdv', baseVertOf_bdryVert]
    let d₀ : H.G.D := if b then d.1 else H.G.edgeRev d.1
    have hd₀_f : H.G.faceOf d₀ ≠ H.outerFace := by cases b <;> [exact hd_rev_ne; exact d.2]
    have hd₀_rf : H.G.faceOf (H.G.edgeRev d₀) ≠ H.outerFace := by
      cases b <;> simp [d₀, d.2, hd_rev_ne, H.G.edgeRev_apply_apply]
    have hd₀_u : H.G.vertexOf d₀ = vProj C s q' := by rw [← hwv]; cases b <;> exact hbvu
    have hd₀_v : H.G.vertexOf (H.G.edgeRev d₀) = H.G.vertexOf wy.1 := by
      cases b <;> exact hbvv
    have hd₀_ne_e : d₀ ≠ C.e := fun h ↦ hzu (hd₀_u.symm.trans (congrArg H.G.vertexOf h))
    have hd₀_ne_e' : d₀ ≠ H.G.edgeRev C.e :=
      fun h ↦ hzv (hd₀_u.symm.trans (congrArg H.G.vertexOf h))
    rcases hy' : splitVal C w'.1 with d_q | b_q
    · have hd_q_v : H.G.vertexOf d_q = H.G.vertexOf d₀ := by
        have h1 : vProj C s q' = dupBaseVertex C (splitVal C w'.1) :=
          vProj_vertexOf C s w'.1
        rw [hy', dupBaseVertex_inl] at h1; exact h1.symm.trans hd₀_u.symm
      have hsc := dupRot_sameCycle_of_ne C hd_q_v.symm (hd₀_u ▸ hzu) (hd₀_u ▸ hzv)
      have hd₀_c : (dupRibbonGraph C).componentOf (.inl d₀) = dupComp C s :=
        (eq_of_sameCycle (dupRibbonGraph C).componentOf_rot hsc).trans (hy' ▸ splitComp C w'.1)
      let yd' : (splitGraph C s).D := mkSplit C (.inl d₀) hd₀_c
      have hyd'_f : (splitHalf C s).G.faceOf yd' ≠ (splitHalf C s).outerFace :=
        (splitInner_iff C s yd').mpr ⟨d₀, splitVal_mkSplit C _ _, hd₀_f⟩
      have hyd'_rf : (splitHalf C s).G.faceOf ((splitHalf C s).G.edgeRev yd') ≠
          (splitHalf C s).outerFace :=
        (splitInner_iff C s ((splitGraph C s).edgeRev yd')).mpr ⟨H.G.edgeRev d₀, by
          rw [splitGraph_edgeRev_val, splitVal_mkSplit,
            dupEdgeRev_inl_of_ne C hd₀_ne_e hd₀_ne_e'],
          hd₀_rf⟩
      have hyd'_u : (splitHalf C s).G.vertexOf yd' = q' := by
        apply vProj_injective C s
        change vProj C s ((splitGraph C s).vertexOf yd') = _
        rw [vProj_vertexOf, splitVal_mkSplit, dupBaseVertex_inl]
        exact hd₀_u
      let qy' : (splitGraph C s).Vertex :=
        (splitGraph C s).vertexOf ((splitGraph C s).edgeRev yd')
      have hqy'_proj : vProj C s qy' = H.G.vertexOf wy.1 := by
        dsimp only [qy']
        rw [vProj_vertexOf, splitGraph_edgeRev_val, splitVal_mkSplit,
          dupEdgeRev_inl_of_ne C hd₀_ne_e hd₀_ne_e', dupBaseVertex_inl]
        exact hd₀_v
      obtain ⟨wy', hwy'_f, hwy'_v⟩ :=
        (isBoundaryVertex_split_iff C s qy').mpr ⟨wy.1, wy.2, hqy'_proj.symm⟩
      let z' := bdryVert (splitHalf C s) ⟨wy', hwy'_f⟩
      have hz'_real : (splitHalf C s).toCombinatorialDessin.IsRealVertex z' :=
        (isRealVertex_iff_exists_bdryVert (splitHalf C s) z').mpr ⟨⟨wy', hwy'_f⟩, rfl⟩
      have hqy'_deg3 : 3 ≤ (splitGraph C s).vertexDegree qy' :=
        bdry_deg_ge_three_of_chord (splitHalf C s) hyd'_rf
          (by change (splitGraph C s).faceOf
                ((splitGraph C s).edgeRev ((splitGraph C s).edgeRev yd')) ≠ splitOuter C s
              rw [(splitGraph C s).edgeRev_apply_apply]; exact hyd'_f)
          ⟨wy', hwy'_f, hwy'_v⟩
      have hz'_node : (splitHalf C s).toCombinatorialDessin.IsNode z' := by
        rw [CombinatorialDessin.IsNode_def]
        rw [vertexDegree_bdryVert (splitHalf C s) ⟨wy', hwy'_f⟩]
        change 3 ≤ 2 * ((splitGraph C s).vertexDegree ((splitGraph C s).vertexOf wy') - 1)
        rw [hwy'_v]; omega
      let p' : (splitHalf C s).toCombinatorialDessin.G.D := (true, ⟨yd', hyd'_f⟩)
      have hp'_nc : (splitHalf C s).toCombinatorialDessin.conjD p' ≠ p' := by
        change doubleConjD (splitHalf C s).G (splitHalf C s).outerFace p' ≠ p'
        rw [doubleConjD_of_ne (splitHalf C s).G (splitHalf C s).outerFace hyd'_rf]; simp [p']
      have hp'_u : (splitHalf C s).toCombinatorialDessin.G.vertexOf p' =
          bdryVert (splitHalf C s) w' := by
        apply (halfVertexEquiv (splitHalf C s)).injective
        have hbv : doubleBaseVertex (splitHalf C s).G (splitHalf C s).outerFace p' = q' := hyd'_u
        rw [halfVertexEquiv_of_bdry (splitHalf C s) p' ⟨w'.1, w'.2, hbv.symm⟩,
          halfVertexEquiv_bdryVert]
        exact congrArg Sum.inl (Subtype.ext hbv)
      have hp'_v : (splitHalf C s).toCombinatorialDessin.G.vertexOf
          ((splitHalf C s).toCombinatorialDessin.G.edgeRev p') = z' := by
        let p'_rev : (splitHalf C s).toCombinatorialDessin.G.D :=
          (true, ⟨(splitHalf C s).G.edgeRev yd', hyd'_rf⟩)
        have hrev' : (splitHalf C s).toCombinatorialDessin.G.edgeRev p' = p'_rev :=
          doubleEdgeRev_of_ne (splitHalf C s).G (splitHalf C s).outerFace hyd'_rf
        rw [hrev']; apply (halfVertexEquiv (splitHalf C s)).injective
        have hbv : doubleBaseVertex (splitHalf C s).G (splitHalf C s).outerFace p'_rev =
            (splitHalf C s).G.vertexOf wy' := hwy'_v.symm
        dsimp only [z']
        rw [halfVertexEquiv_of_bdry (splitHalf C s) p'_rev ⟨wy', hwy'_f, hbv.symm⟩,
          halfVertexEquiv_bdryVert]
        exact congrArg Sum.inl (Subtype.ext hbv)
      exact ⟨z', hz'_real, hz'_node, hx'_node, hz'_node, p', hp'_nc, hp'_u, hp'_v⟩
    · exfalso
      have h1 : vProj C s q' = dupBaseVertex C (splitVal C w'.1) := vProj_vertexOf C s w'.1
      rw [hy'] at h1
      cases b_q <;> simp only [dupBaseVertex_inr_false, dupBaseVertex_inr_true] at h1 <;>
        [exact hzu h1; exact hzv h1]

/-! ### 3. Boundary-Interval Lifts Along a Chord -/

/-- Lift a boundary dart `w : OuterDart H` whose duplicated dart lies in `dupComp C s` to
`OuterDart (splitHalf C s)`. -/
noncomputable def liftOuterDart {H : HalfDessin.{u}} (C : ChordData H) {s : Bool}
    (w : OuterDart H) (hc : (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C s) :
    OuterDart (splitHalf C s) :=
  ⟨mkSplit C (.inl w.1) hc,
    (splitOuter_iff C s _).mpr (Or.inr ⟨w.1, splitVal_mkSplit C _ _, w.2⟩)⟩

@[simp] theorem liftOuterDart_val {H : HalfDessin.{u}} (C : ChordData H) {s : Bool}
    (w : OuterDart H) (hc : (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C s) :
    (liftOuterDart C w hc).1 = mkSplit C (.inl w.1) hc := by rfl

private theorem dupComp_step_inl {H : HalfDessin.{u}} (C : ChordData H) {a b : OuterDart H}
    (hne : a.1 ≠ C.wu ∧ a.1 ≠ C.wv) (hs : H.G.facePerm⁻¹ a.1 = b.1) :
    (dupRibbonGraph C).componentOf (.inl a.1) = (dupRibbonGraph C).componentOf (.inl b.1) := by
  have hba : H.G.facePerm b.1 = a.1 := by
    rw [← hs, Perm.inv_def, H.G.facePerm.apply_symm_apply]
  have hf := (dupRibbonGraph C).componentOf_facePerm (.inl b.1)
  have hfp : (dupRibbonGraph C).facePerm (.inl b.1) = .inl a.1 := by
    rw [dupRibbonGraph_facePerm]
    exact (dupFacePerm_inl_of_ne C (hba ▸ hne.1) (hba ▸ hne.2)).trans (congrArg Sum.inl hba)
  rwa [hfp] at hf

private theorem chain_walk_comp {H : HalfDessin.{u}} (C : ChordData H) (s : Bool) :
    ∀ {r : List (OuterDart H)} {a : OuterDart H},
      (dupRibbonGraph C).componentOf (.inl a.1) = dupComp C s →
      (a :: r).IsChain (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) →
      (∀ x ∈ a :: r, x.1 ≠ C.wu ∧ x.1 ≠ C.wv) →
      ∀ x ∈ a :: r, (dupRibbonGraph C).componentOf (.inl x.1) = dupComp C s
  | [], a, ha, _, _, x, hx => List.mem_singleton.mp hx ▸ ha
  | x₂ :: r', a, ha, hc, hav, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact chain_walk_comp C s
        ((dupComp_step_inl C (hav a List.mem_cons_self)
          (List.isChain_cons_cons.mp hc).1).symm.trans ha)
        (List.isChain_cons_cons.mp hc).2
        (fun y hy ↦ hav y (List.mem_cons_of_mem _ hy)) x hx'

theorem chain_after_end_comp {H : HalfDessin.{u}} (C : ChordData H) (b : Bool)
    {l : List (OuterDart H)} {w₀ : OuterDart H} (hw₀ : w₀.1 = (if b then C.wv else C.wu))
    (hchain : (w₀ :: l).IsChain (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1))
    (havoid : ∀ w ∈ l, w.1 ≠ C.wu ∧ w.1 ≠ C.wv) :
    ∀ w ∈ l, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C b := by
  rcases l with _ | ⟨w₁, rest⟩
  · intro _ hw; cases hw
  · have hstep : H.G.facePerm⁻¹ w₀.1 = w₁.1 := (List.isChain_cons_cons.mp hchain).1
    have hw₁_comp : (dupRibbonGraph C).componentOf (.inl w₁.1) = dupComp C b := by
      have hf := (dupRibbonGraph C).componentOf_facePerm (.inl w₁.1)
      have hfp : (dupRibbonGraph C).facePerm (.inl w₁.1) = .inr b := by
        rw [dupRibbonGraph_facePerm]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hw₀
          exact (congrArg (dupFacePerm C ∘ Sum.inl) (hstep.symm.trans (congrArg _ hw₀))).trans
            (dupFacePerm_inl_pred_wu C)
        · simp only [↓reduceIte] at hw₀
          exact (congrArg (dupFacePerm C ∘ Sum.inl) (hstep.symm.trans (congrArg _ hw₀))).trans
            (dupFacePerm_inl_pred_wv C)
      rw [hfp, componentOf_inr, eq_comm] at hf; exact hf
    exact chain_walk_comp C b hw₁_comp (List.isChain_cons_cons.mp hchain).2 havoid

theorem chain_before_end_comp {H : HalfDessin.{u}} (C : ChordData H) (b : Bool)
    (l : List (OuterDart H)) {w₀ : OuterDart H}
    (hw₀ : w₀.1 = (if b then C.wv else C.wu))
    (hchain : (l ++ [w₀]).IsChain (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1))
    (havoid : ∀ w ∈ l, w.1 ≠ C.wu ∧ w.1 ≠ C.wv) :
    ∀ w ∈ l, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C (!b) := by
  cases l with
  | nil => intro _ hw; cases hw
  | cons z₁ rest =>
    cases rest with
    | nil =>
      intro w hw; rw [List.mem_singleton.mp hw]
      have hs := (List.isChain_cons_cons.mp hchain).1.trans hw₀
      cases b
      · exact (dupComp_step_inl C (a := z₁) (b := Subtype.mk C.wu C.hwu)
          (havoid z₁ (List.mem_singleton_self _)) hs).trans (comp_inl_wu C)
      · exact (dupComp_step_inl C (a := z₁) (b := Subtype.mk C.wv C.hwv)
          (havoid z₁ (List.mem_singleton_self _)) hs).trans (comp_inl_wv C)
    | cons z₂ rest' =>
      have ih := chain_before_end_comp C b (z₂ :: rest') hw₀ (List.isChain_cons_cons.mp hchain).2
        (fun y hy ↦ havoid y (List.mem_cons_of_mem _ hy))
      intro w hw; rcases List.mem_cons.mp hw with h | hw'
      · rw [h]; exact (dupComp_step_inl C (havoid z₁ List.mem_cons_self)
          (List.isChain_cons_cons.mp hchain).1).trans (ih z₂ List.mem_cons_self)
      · exact ih w hw'

private noncomputable def mkOuterInterval {H : HalfDessin.{u}} (C : ChordData H) (s : Bool)
    (ds : List (OuterDart (splitHalf C s)))
    (hnd : (ds.map fun d ↦ splitVal C d.1).Nodup)
    (hch : (ds.map fun d ↦ splitVal C d.1).IsChain (fun x y ↦ (dupFacePerm C)⁻¹ x = y)) :
    (splitHalf C s).toCombinatorialDessin.RealInterval where
  verts := ds.map (bdryVert (splitHalf C s))
  all_real _ hv := by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hv
    exact (isRealVertex_iff_exists_bdryVert (splitHalf C s) _).mpr ⟨d, rfl⟩
  nodup := (hnd.of_map _).map (bdryVert_injective (splitHalf C s))
  isChain := by
    refine List.isChain_map_of_isChain (bdryVert (splitHalf C s))
      (fun a b h ↦ (nextRealVertex_bdryVert_iff (splitHalf C s) a b).mpr h)
      (List.isChain_of_isChain_map (fun d : OuterDart (splitHalf C s) ↦ splitVal C d.1)
        (fun a b h ↦ ?_) hch)
    have hba : dupFacePerm C (splitVal C b.1) = splitVal C a.1 := by
      rw [← h, Perm.inv_def, (dupFacePerm C).apply_symm_apply]
    have hfp : splitVal C ((splitGraph C s).facePerm b.1) = splitVal C a.1 := by
      refine (splitGraph_facePerm_val C b.1).trans ?_
      rw [dupRibbonGraph_facePerm]; exact hba
    have hb' : (splitHalf C s).G.facePerm b.1 = a.1 := splitDart_ext C hfp
    rw [← hb', Perm.inv_def, (splitHalf C s).G.facePerm.symm_apply_apply]

private theorem isChain_map_inl_of_avoid {H : HalfDessin.{u}} (C : ChordData H) :
    ∀ (l : List (OuterDart H)),
      l.IsChain (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) →
      (∀ w ∈ l, w.1 ≠ C.wu ∧ w.1 ≠ C.wv) →
      (l.map fun w ↦ (.inl w.1 : H.G.D ⊕ Bool)).IsChain (fun x y ↦ (dupFacePerm C)⁻¹ x = y)
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: r, hc, hav =>
    List.isChain_cons_cons.mpr ⟨by
      rw [dupFacePerm_inv_inl_of_ne C (hav a List.mem_cons_self).1 (hav a List.mem_cons_self).2,
        (List.isChain_cons_cons.mp hc).1],
      isChain_map_inl_of_avoid C (b :: r) (List.isChain_cons_cons.mp hc).2
        (fun y hy ↦ hav y (List.mem_cons_of_mem _ hy))⟩

private theorem map_splitVal_liftOuterDart {H : HalfDessin.{u}} (C : ChordData H) (s : Bool)
    (l : List (OuterDart H))
    (hcomp : ∀ w ∈ l, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C s) :
    ((l.attach.map fun w ↦ liftOuterDart C w.1 (hcomp w.1 w.2)).map fun d ↦ splitVal C d.1) =
      l.map fun w ↦ (.inl w.1 : H.G.D ⊕ Bool) := by
  simp only [liftOuterDart_val, List.map_map, Function.comp_def, splitVal_mkSplit]
  conv_rhs => rw [← List.attach_map_subtype_val l]
  rw [List.map_map]; rfl

/-- Lift an open boundary dart list `l` avoiding `C.wu` and `C.wv` into a `RealInterval` of
`splitHalf C s`. -/
noncomputable def liftInterval {H : HalfDessin.{u}} (C : ChordData H) (s : Bool)
    (l : List (OuterDart H)) (hl_nd : l.Nodup)
    (hl_ch : l.IsChain (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1))
    (havoid : ∀ w ∈ l, w.1 ≠ C.wu ∧ w.1 ≠ C.wv)
    (hcomp : ∀ w ∈ l, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C s) :
    (splitHalf C s).toCombinatorialDessin.RealInterval :=
  let hval := map_splitVal_liftOuterDart C s l hcomp
  mkOuterInterval C s (l.attach.map fun w ↦ liftOuterDart C w.1 (hcomp w.1 w.2))
    (hval ▸ hl_nd.map fun _ _ h ↦ Subtype.ext (Sum.inl.inj h))
    (hval ▸ isChain_map_inl_of_avoid C l hl_ch havoid)

theorem liftInterval_verts {H : HalfDessin.{u}} (C : ChordData H) (s : Bool)
    (l : List (OuterDart H)) (hl_nd : l.Nodup)
    (hl_ch : l.IsChain (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1))
    (havoid : ∀ w ∈ l, w.1 ≠ C.wu ∧ w.1 ≠ C.wv)
    (hcomp : ∀ w ∈ l, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C s) :
    (liftInterval C s l hl_nd hl_ch havoid hcomp).verts =
      (l.attach.map fun w ↦ liftOuterDart C w.1 (hcomp w.1 w.2)).map
        (bdryVert (splitHalf C s)) := by rfl

/-- Bridge the prefix `pre` and suffix `suf` around the duplicated chord dart `.inr true` into
a single `RealInterval` of `splitHalf C true`. -/
noncomputable def liftOuterBridgeInterval {H : HalfDessin.{u}} (C : ChordData H)
    (pre suf : List (OuterDart H))
    (hpre_nd : pre.Nodup) (hsuf_nd : suf.Nodup)
    (hdisj : ∀ w ∈ pre, w ∉ suf)
    (hpre_ch : (pre ++ [Subtype.mk C.wu C.hwu]).IsChain
      (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1))
    (hsuf_ch : (Subtype.mk C.wv C.hwv :: suf).IsChain
      (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1))
    (hpre_av : ∀ w ∈ pre, w.1 ≠ C.wu ∧ w.1 ≠ C.wv)
    (hsuf_av : ∀ w ∈ suf, w.1 ≠ C.wu ∧ w.1 ≠ C.wv) :
    (splitHalf C true).toCombinatorialDessin.RealInterval := by
  let w_br : OuterDart (splitHalf C true) :=
    Subtype.mk (mkSplit C (.inr true) (componentOf_inr C true))
      ((splitOuter_iff C true _).mpr (Or.inl (splitVal_mkSplit _ _ _)))
  let hcp : ∀ w ∈ pre, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C true :=
    chain_before_end_comp C false pre rfl hpre_ch hpre_av
  let hcs : ∀ w ∈ suf, (dupRibbonGraph C).componentOf (.inl w.1) = dupComp C true :=
    chain_after_end_comp C true rfl hsuf_ch hsuf_av
  let ds : List (OuterDart (splitHalf C true)) :=
    (pre.attach.map fun w ↦ liftOuterDart C w.1 (hcp w.1 w.2)) ++
    [liftOuterDart C (Subtype.mk C.wu C.hwu) (comp_inl_wu C), w_br] ++
    (suf.attach.map fun w ↦ liftOuterDart C w.1 (hcs w.1 w.2))
  have hd_val : (ds.map fun d ↦ splitVal C d.1) =
      (pre.map fun w ↦ (.inl w.1 : H.G.D ⊕ Bool)) ++ [.inl C.wu, .inr true] ++
      (suf.map fun w ↦ (.inl w.1 : H.G.D ⊕ Bool)) := by
    simp only [ds, List.map_append, map_splitVal_liftOuterDart, List.map_cons, List.map_nil,
      liftOuterDart_val, w_br, splitVal_mkSplit]
  refine mkOuterInterval C true ds (by
    rw [hd_val, List.append_assoc, List.nodup_append]
    refine ⟨hpre_nd.map fun _ _ h ↦ Subtype.ext (Sum.inl.inj h), ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨by simp, hsuf_nd.map fun _ _ h ↦ Subtype.ext (Sum.inl.inj h), fun x hx y hy hxy ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (hsuf_av w hw).1 (Sum.inl.inj hxy).symm
      · rw [List.mem_singleton.mp hx'] at hxy; exact Sum.inr_ne_inl hxy
    · intro x hx y hy hxy
      obtain ⟨wp, hwp, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy_m | hy_s
      · rcases List.mem_cons.mp hy_m with rfl | hy_t
        · exact (hpre_av wp hwp).1 (Sum.inl.inj hxy)
        · rw [List.mem_singleton.mp hy_t] at hxy; exact Sum.inl_ne_inr hxy
      · obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hy_s
        exact hdisj wp hwp (Subtype.ext (Sum.inl.inj hxy) ▸ hws)) (by
    rw [hd_val]
    have hp_ch : (((pre ++ [Subtype.mk C.wu C.hwu]).map fun w : OuterDart H ↦
        (.inl w.1 : H.G.D ⊕ Bool))).IsChain (fun x y ↦ (dupFacePerm C)⁻¹ x = y) := by
      have h1 : ∀ (l : List (OuterDart H)),
          (l ++ [Subtype.mk C.wu C.hwu]).IsChain
            (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1) →
          (∀ w ∈ l, w.1 ≠ C.wu ∧ w.1 ≠ C.wv) →
          (((l ++ [Subtype.mk C.wu C.hwu]).map fun w : OuterDart H ↦
            (.inl w.1 : H.G.D ⊕ Bool))).IsChain (fun x y ↦ (dupFacePerm C)⁻¹ x = y) := by
        intro l; induction l with
        | nil => intros; exact List.isChain_singleton _
        | cons z₁ r ih =>
          intro hc hav
          have hne := hav z₁ List.mem_cons_self
          rcases r with _ | ⟨z₂, r'⟩
          · have hs : H.G.facePerm⁻¹ z₁.1 = C.wu := (List.isChain_cons_cons.mp hc).1
            exact List.isChain_cons_cons.mpr ⟨by
              rw [dupFacePerm_inv_inl_of_ne C hne.1 hne.2, hs], List.isChain_singleton _⟩
          · exact List.isChain_cons_cons.mpr ⟨by
              rw [dupFacePerm_inv_inl_of_ne C hne.1 hne.2, (List.isChain_cons_cons.mp hc).1],
              ih (List.isChain_cons_cons.mp hc).2
                (fun y hy ↦ hav y (List.mem_cons_of_mem _ hy))⟩
      exact h1 pre hpre_ch hpre_av
    rw [List.map_append] at hp_ch
    have hs_ch : ((.inr true : H.G.D ⊕ Bool) ::
        (suf.map fun w : OuterDart H ↦ (.inl w.1 : H.G.D ⊕ Bool))).IsChain
        (fun x y ↦ (dupFacePerm C)⁻¹ x = y) := by
      rcases hsuf : suf with _ | ⟨w₁, r⟩
      · exact List.isChain_singleton _
      · rw [hsuf] at hsuf_ch
        exact List.isChain_cons_cons.mpr ⟨by
          rw [dupFacePerm_inv_inr_true, (List.isChain_cons_cons.mp hsuf_ch).1],
          isChain_map_inl_of_avoid C (w₁ :: r) (List.isChain_cons_cons.mp hsuf_ch).2
            (fun y hy ↦ hsuf_av y (hsuf ▸ hy))⟩
    have hm : (pre.map fun w : OuterDart H ↦ (.inl w.1 : H.G.D ⊕ Bool)) ++
        [.inl C.wu, .inr true] ++ (suf.map fun w : OuterDart H ↦ (.inl w.1 : H.G.D ⊕ Bool)) =
        ((pre.map fun w : OuterDart H ↦ (.inl w.1 : H.G.D ⊕ Bool)) ++ [.inl C.wu]) ++
          ((.inr true : H.G.D ⊕ Bool) ::
            (suf.map fun w : OuterDart H ↦ (.inl w.1 : H.G.D ⊕ Bool))) := by
      simp [List.append_assoc]
    rw [hm]
    refine hp_ch.append hs_ch fun x hx y hy ↦ ?_
    have hx' : x = .inl C.wu := (by simpa [Option.mem_def] using hx : .inl C.wu = x).symm
    have hy' : y = .inr true := (by simpa [Option.mem_def] using hy : .inr true = y).symm
    rw [hx', hy', dupFacePerm_inv_inl_wu])

theorem liftOuterBridgeInterval_verts {H : HalfDessin.{u}} (C : ChordData H)
    (pre suf : List (OuterDart H))
    (hpre_nd : pre.Nodup) (hsuf_nd : suf.Nodup)
    (hdisj : ∀ w ∈ pre, w ∉ suf)
    (hpre_ch : (pre ++ [Subtype.mk C.wu C.hwu]).IsChain
      (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1))
    (hsuf_ch : (Subtype.mk C.wv C.hwv :: suf).IsChain
      (fun x y : OuterDart H ↦ H.G.facePerm⁻¹ x.1 = y.1))
    (hpre_av : ∀ w ∈ pre, w.1 ≠ C.wu ∧ w.1 ≠ C.wv)
    (hsuf_av : ∀ w ∈ suf, w.1 ≠ C.wu ∧ w.1 ≠ C.wv) :
    (liftOuterBridgeInterval C pre suf hpre_nd hsuf_nd hdisj
      hpre_ch hsuf_ch hpre_av hsuf_av).verts =
      ((pre.attach.map fun w ↦
          liftOuterDart C (s := true) w.1
            (chain_before_end_comp C false pre rfl hpre_ch hpre_av w.1 w.2)) ++
        [liftOuterDart C (Subtype.mk C.wu C.hwu) (comp_inl_wu C),
          Subtype.mk (mkSplit C (.inr true) (componentOf_inr C true))
            ((splitOuter_iff C true _).mpr (Or.inl (splitVal_mkSplit _ _ _)))] ++
        (suf.attach.map fun w ↦
          liftOuterDart C (s := true) w.1
            (chain_after_end_comp C true rfl hsuf_ch hsuf_av w.1 w.2))).map
        (bdryVert (splitHalf C true)) := by rfl

end Papers.arxiv_2409_01651
