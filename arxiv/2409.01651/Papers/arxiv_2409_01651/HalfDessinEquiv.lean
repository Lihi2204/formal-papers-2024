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

public import Papers.arxiv_2409_01651.HalfDessin

/-!
# Upper-Hemisphere Extraction and Schwarz Reflection Equivalence

Constructs the upper half-disk ribbon graph `CombinatorialDessin.toHalfDessin` of a combinatorial
real dessin d'enfant `Γ`, the canonical ribbon-graph isomorphism `CombinatorialDessin.doubleHalfIso`
between the Schwarz double of `Γ.toHalfDessin` and `Γ.G`, and the dessin isomorphism
`CombinatorialDessin.isoToHalfToCombinatorial` (`arXiv:2409.01651v1`, Section 3), under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset PaperLib TauCeti

universe u

namespace CombinatorialDessin

variable (Γ : CombinatorialDessin.{u})

/-- Dart set of the upper half-disk ribbon graph extracted from `Γ`: darts in the upper hemisphere
together with westward real darts (`conjD d = d ∧ inUpper d = false`). -/
abbrev HalfDart : Type u :=
  {d : Γ.G.D // Γ.inUpper d = true ∨ Γ.conjD d = d}

theorem halfDart_edgeRev_mem (d : Γ.HalfDart) :
    Γ.inUpper (Γ.G.edgeRev d.1) = true ∨ Γ.conjD (Γ.G.edgeRev d.1) = Γ.G.edgeRev d.1 := by
  by_cases hc : Γ.conjD d.1 = d.1
  · exact Or.inr (by rw [Γ.conjD_edgeRev, hc])
  · have hu : Γ.inUpper d.1 = true := d.2.resolve_right hc
    have heq : Γ.inUpper (Γ.G.edgeRev d.1) = Γ.inUpper d.1 := by
      by_contra hne; exact hc ((Γ.real_dart_iff d.1).mpr hne)
    exact Or.inl (heq.trans hu)

theorem inUpper_edgeRev_of_west {d : Γ.G.D} (hc : Γ.conjD d = d)
    (hu : Γ.inUpper d ≠ true) : Γ.inUpper (Γ.G.edgeRev d) = true := by
  have hne := (Γ.real_dart_iff d).mp hc
  cases h1 : Γ.inUpper d <;> cases h2 : Γ.inUpper (Γ.G.edgeRev d) <;> simp_all

private noncomputable def halfFacePermFun (d : Γ.HalfDart) : Γ.HalfDart :=
  if hu : Γ.inUpper d.1 = true then
    ⟨Γ.G.facePerm d.1, Or.inl ((Γ.inUpper_facePerm d.1).trans hu)⟩
  else
    let e' := Γ.nextReal⁻¹
      ⟨Γ.G.edgeRev d.1, by rw [Γ.conjD_edgeRev, d.2.resolve_left hu],
        Γ.inUpper_edgeRev_of_west (d.2.resolve_left hu) hu⟩
    ⟨Γ.G.edgeRev e'.1, Or.inr (by rw [Γ.conjD_edgeRev, e'.2.1])⟩

private noncomputable def halfFacePermInvFun (d : Γ.HalfDart) : Γ.HalfDart :=
  if hu : Γ.inUpper d.1 = true then
    ⟨Γ.G.facePerm⁻¹ d.1, Or.inl (by
      have hs := Γ.inUpper_facePerm (Γ.G.facePerm⁻¹ d.1)
      rw [Perm.inv_def, Γ.G.facePerm.apply_symm_apply] at hs; exact hs.symm.trans hu)⟩
  else
    let e' := Γ.nextReal
      ⟨Γ.G.edgeRev d.1, by rw [Γ.conjD_edgeRev, d.2.resolve_left hu],
        Γ.inUpper_edgeRev_of_west (d.2.resolve_left hu) hu⟩
    ⟨Γ.G.edgeRev e'.1, Or.inr (by rw [Γ.conjD_edgeRev, e'.2.1])⟩

private theorem halfFacePermFun_val_pos {d : Γ.HalfDart} (hu : Γ.inUpper d.1 = true) :
    (Γ.halfFacePermFun d).1 = Γ.G.facePerm d.1 := by
  dsimp only [halfFacePermFun]; simp [hu]

private theorem halfFacePermFun_val_neg {d : Γ.HalfDart} (hu : Γ.inUpper d.1 ≠ true) :
    (Γ.halfFacePermFun d).1 = Γ.G.edgeRev (Γ.nextReal⁻¹
      ⟨Γ.G.edgeRev d.1, by rw [Γ.conjD_edgeRev, d.2.resolve_left hu],
        Γ.inUpper_edgeRev_of_west (d.2.resolve_left hu) hu⟩).1 := by
  dsimp only [halfFacePermFun]; simp [hu]

private theorem halfFacePermInvFun_val_pos {d : Γ.HalfDart} (hu : Γ.inUpper d.1 = true) :
    (Γ.halfFacePermInvFun d).1 = Γ.G.facePerm⁻¹ d.1 := by
  dsimp only [halfFacePermInvFun]; simp [hu]

private theorem halfFacePermInvFun_val_neg {d : Γ.HalfDart} (hu : Γ.inUpper d.1 ≠ true) :
    (Γ.halfFacePermInvFun d).1 = Γ.G.edgeRev (Γ.nextReal
      ⟨Γ.G.edgeRev d.1, by rw [Γ.conjD_edgeRev, d.2.resolve_left hu],
        Γ.inUpper_edgeRev_of_west (d.2.resolve_left hu) hu⟩).1 := by
  dsimp only [halfFacePermInvFun]; simp [hu]

/-- Face permutation on the upper half-disk extracted from `Γ`. -/
noncomputable def halfFacePerm : Perm Γ.HalfDart where
  toFun := Γ.halfFacePermFun
  invFun := Γ.halfFacePermInvFun
  left_inv d := Subtype.ext <| by
    by_cases h1 : Γ.inUpper d.1 = true
    · have h2 : Γ.inUpper (Γ.halfFacePermFun d).1 = true := by
        rw [Γ.halfFacePermFun_val_pos h1, Γ.inUpper_facePerm, h1]
      rw [Γ.halfFacePermInvFun_val_pos h2, Γ.halfFacePermFun_val_pos h1, Perm.inv_def,
        Γ.G.facePerm.symm_apply_apply]
    · set e₀ : Γ.RealEastDart :=
        ⟨Γ.G.edgeRev d.1, by rw [Γ.conjD_edgeRev, d.2.resolve_left h1],
          Γ.inUpper_edgeRev_of_west (d.2.resolve_left h1) h1⟩
      set e' : Γ.RealEastDart := Γ.nextReal⁻¹ e₀
      have hf1 : (Γ.halfFacePermFun d).1 = Γ.G.edgeRev e'.1 := Γ.halfFacePermFun_val_neg h1
      have h2 : Γ.inUpper (Γ.halfFacePermFun d).1 ≠ true := by
        rw [hf1]; have hne := (Γ.real_dart_iff e'.1).mp e'.2.1; rwa [e'.2.2] at hne
      rw [Γ.halfFacePermInvFun_val_neg h2]
      have hsub : (⟨Γ.G.edgeRev (Γ.halfFacePermFun d).1,
          by rw [Γ.conjD_edgeRev, (Γ.halfFacePermFun d).2.resolve_left h2],
          Γ.inUpper_edgeRev_of_west ((Γ.halfFacePermFun d).2.resolve_left h2) h2⟩ :
          Γ.RealEastDart) = e' :=
        Subtype.ext (by
          change Γ.G.edgeRev (Γ.halfFacePermFun d).1 = e'.1
          rw [hf1, Γ.G.edgeRev_apply_apply])
      have heq := congrArg (fun x : Γ.RealEastDart ↦ Γ.G.edgeRev x.1)
        ((congrArg Γ.nextReal hsub).trans (Γ.nextReal.apply_symm_apply e₀))
      simpa only [e₀, Γ.G.edgeRev_apply_apply] using heq
  right_inv d := Subtype.ext <| by
    by_cases h1 : Γ.inUpper d.1 = true
    · have h2 : Γ.inUpper (Γ.halfFacePermInvFun d).1 = true := by
        rw [Γ.halfFacePermInvFun_val_pos h1]
        have hs := Γ.inUpper_facePerm (Γ.G.facePerm⁻¹ d.1)
        rw [Perm.inv_def, Γ.G.facePerm.apply_symm_apply] at hs; exact hs.symm.trans h1
      rw [Γ.halfFacePermFun_val_pos h2, Γ.halfFacePermInvFun_val_pos h1, Perm.inv_def,
        Γ.G.facePerm.apply_symm_apply]
    · set e₀ : Γ.RealEastDart :=
        ⟨Γ.G.edgeRev d.1, by rw [Γ.conjD_edgeRev, d.2.resolve_left h1],
          Γ.inUpper_edgeRev_of_west (d.2.resolve_left h1) h1⟩
      set e' : Γ.RealEastDart := Γ.nextReal e₀
      have hf1 : (Γ.halfFacePermInvFun d).1 = Γ.G.edgeRev e'.1 := Γ.halfFacePermInvFun_val_neg h1
      have h2 : Γ.inUpper (Γ.halfFacePermInvFun d).1 ≠ true := by
        rw [hf1]; have hne := (Γ.real_dart_iff e'.1).mp e'.2.1; rwa [e'.2.2] at hne
      rw [Γ.halfFacePermFun_val_neg h2]
      have hsub : (⟨Γ.G.edgeRev (Γ.halfFacePermInvFun d).1,
          by rw [Γ.conjD_edgeRev, (Γ.halfFacePermInvFun d).2.resolve_left h2],
          Γ.inUpper_edgeRev_of_west ((Γ.halfFacePermInvFun d).2.resolve_left h2) h2⟩ :
          Γ.RealEastDart) = e' :=
        Subtype.ext (by
          change Γ.G.edgeRev (Γ.halfFacePermInvFun d).1 = e'.1
          rw [hf1, Γ.G.edgeRev_apply_apply])
      have heq := congrArg (fun x : Γ.RealEastDart ↦ Γ.G.edgeRev x.1)
        ((congrArg Γ.nextReal.symm hsub).trans (Γ.nextReal.symm_apply_apply e₀))
      simpa only [e₀, Perm.inv_def, Γ.G.edgeRev_apply_apply] using heq

/-- Edge-reversal involution on the upper half-disk extracted from `Γ`. -/
@[expose] noncomputable def halfEdgeRev : Perm Γ.HalfDart :=
  Γ.G.edgeRev.subtypePerm fun x ↦
    ⟨fun hx ↦ by
      simpa only [Γ.G.edgeRev_apply_apply] using Γ.halfDart_edgeRev_mem ⟨Γ.G.edgeRev x, hx⟩,
     fun hx ↦ Γ.halfDart_edgeRev_mem ⟨x, hx⟩⟩

/-- Underlying ribbon graph of the upper half-disk extracted from `Γ`. -/
@[expose] noncomputable def halfRibbonGraph : RibbonGraph.{u} where
  D := Γ.HalfDart
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Γ.halfEdgeRev * Γ.halfFacePerm⁻¹
  edgeRev := Γ.halfEdgeRev
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    exact ⟨fun x ↦ Subtype.ext (Γ.G.edgeRev_apply_apply x.1),
      fun x h ↦ Γ.G.edgeRev_ne x.1 (congrArg Subtype.val h)⟩

/-- Underlying dart in `Γ.G.D` of a dart of `Γ.halfRibbonGraph`. -/
@[expose] def halfDartVal (x : Γ.halfRibbonGraph.D) : Γ.G.D :=
  Subtype.val (x : Γ.HalfDart)

/-- Construct a dart of `Γ.halfRibbonGraph` from a dart of `Γ.G`. -/
@[expose] def mkHalfDart (z : Γ.G.D) (hz : Γ.inUpper z = true ∨ Γ.conjD z = z) :
    Γ.halfRibbonGraph.D :=
  (⟨z, hz⟩ : Γ.HalfDart)

@[simp] theorem halfDartVal_mkHalfDart (z : Γ.G.D) (hz : Γ.inUpper z = true ∨ Γ.conjD z = z) :
    Γ.halfDartVal (Γ.mkHalfDart z hz) = z := rfl

theorem halfDart_mem (x : Γ.halfRibbonGraph.D) :
    Γ.inUpper (Γ.halfDartVal x) = true ∨ Γ.conjD (Γ.halfDartVal x) = Γ.halfDartVal x :=
  (x : Γ.HalfDart).2

private theorem halfFacePerm_val_of_true {x : Γ.halfRibbonGraph.D}
    (hu : Γ.inUpper (Γ.halfDartVal x) = true) :
    Γ.halfDartVal (Γ.halfFacePerm x) = Γ.G.facePerm (Γ.halfDartVal x) :=
  Γ.halfFacePermFun_val_pos hu

private theorem halfFacePerm_val_of_false {x : Γ.halfRibbonGraph.D}
    (hu : Γ.inUpper (Γ.halfDartVal x) ≠ true) :
    Γ.halfDartVal (Γ.halfFacePerm x) = Γ.G.edgeRev (Γ.nextReal⁻¹
      ⟨Γ.G.edgeRev (Γ.halfDartVal x),
        by rw [Γ.conjD_edgeRev, (Γ.halfDart_mem x).resolve_left hu],
        Γ.inUpper_edgeRev_of_west ((Γ.halfDart_mem x).resolve_left hu) hu⟩).1 :=
  Γ.halfFacePermFun_val_neg hu

private theorem halfFacePerm_inv_val_of_true {x : Γ.halfRibbonGraph.D}
    (hu : Γ.inUpper (Γ.halfDartVal x) = true) :
    Γ.halfDartVal (Γ.halfFacePerm⁻¹ x) = Γ.G.facePerm⁻¹ (Γ.halfDartVal x) :=
  Γ.halfFacePermInvFun_val_pos hu

private theorem halfFacePerm_inv_val_of_false {x : Γ.halfRibbonGraph.D}
    (hu : Γ.inUpper (Γ.halfDartVal x) ≠ true) :
    Γ.halfDartVal (Γ.halfFacePerm⁻¹ x) = Γ.G.edgeRev (Γ.nextReal
      ⟨Γ.G.edgeRev (Γ.halfDartVal x),
        by rw [Γ.conjD_edgeRev, (Γ.halfDart_mem x).resolve_left hu],
        Γ.inUpper_edgeRev_of_west ((Γ.halfDart_mem x).resolve_left hu) hu⟩).1 :=
  Γ.halfFacePermInvFun_val_neg hu

theorem halfRibbonGraph_facePerm : Γ.halfRibbonGraph.facePerm = Γ.halfFacePerm := by
  rw [Γ.halfRibbonGraph.facePerm_def]
  have hmul : Γ.halfEdgeRev * Γ.halfEdgeRev = 1 := Γ.halfRibbonGraph.edgeRev_mul_self
  change (Γ.halfEdgeRev * (Γ.halfEdgeRev * Γ.halfFacePerm⁻¹))⁻¹ = _
  rw [← mul_assoc, hmul, one_mul, inv_inv]

/-- Distinguished outer boundary face of `Γ.halfRibbonGraph`. -/
@[expose] noncomputable def halfOuterFace : Γ.halfRibbonGraph.Face :=
  Γ.halfRibbonGraph.faceOf
    (Γ.mkHalfDart (Γ.G.edgeRev Γ.realEast_nonempty.choose)
      (Or.inr (by rw [Γ.conjD_edgeRev, Γ.realEast_nonempty.choose_spec.1])))

theorem halfOuterFace_iff (x : Γ.halfRibbonGraph.D) :
    Γ.halfRibbonGraph.faceOf x = Γ.halfOuterFace ↔ Γ.inUpper (Γ.halfDartVal x) = false := by
  let d₀ := Γ.realEast_nonempty.choose
  have hd₀ : Γ.conjD d₀ = d₀ ∧ Γ.inUpper d₀ = true := Γ.realEast_nonempty.choose_spec
  let w₀ : Γ.halfRibbonGraph.D :=
    Γ.mkHalfDart (Γ.G.edgeRev d₀) (Or.inr (by rw [Γ.conjD_edgeRev, hd₀.1]))
  have hfp_u : ∀ y : Γ.halfRibbonGraph.D,
      Γ.inUpper (Γ.halfDartVal (Γ.halfRibbonGraph.facePerm y)) =
        Γ.inUpper (Γ.halfDartVal y) := fun y ↦ by
    let y' : Γ.HalfDart := y
    have hfy : Γ.halfDartVal (Γ.halfRibbonGraph.facePerm y) =
        (Γ.halfFacePermFun y').1 := by
      rw [Γ.halfRibbonGraph_facePerm]; rfl
    rw [hfy]
    by_cases hu : Γ.inUpper y'.1 = true
    · rw [Γ.halfFacePermFun_val_pos hu]; exact Γ.inUpper_facePerm _
    · set e' := Γ.nextReal⁻¹
        ⟨Γ.G.edgeRev y'.1,
          by rw [Γ.conjD_edgeRev, y'.2.resolve_left hu],
          Γ.inUpper_edgeRev_of_west (y'.2.resolve_left hu) hu⟩
      rw [Γ.halfFacePermFun_val_neg hu]
      change Γ.inUpper (Γ.G.edgeRev e'.1) = Γ.inUpper y'.1
      have hne := (Γ.real_dart_iff e'.1).mp e'.2.1; rw [e'.2.2] at hne
      cases h1 : Γ.inUpper y'.1 <;> cases h2 : Γ.inUpper (Γ.G.edgeRev e'.1) <;>
        simp_all
  have hw₀_f : Γ.inUpper (Γ.halfDartVal w₀) = false := by
    have hne := (Γ.real_dart_iff d₀).mp hd₀.1; rw [hd₀.2] at hne
    change Γ.inUpper (Γ.G.edgeRev d₀) = false
    cases h : Γ.inUpper (Γ.G.edgeRev d₀) <;> simp_all
  constructor
  · intro hf
    exact (eq_of_sameCycle (f := fun z ↦ Γ.inUpper (Γ.halfDartVal z)) hfp_u
      (Γ.halfRibbonGraph.faceOf_eq_faceOf_iff.mp hf)).trans hw₀_f
  · intro hxf
    have hx_n : Γ.inUpper (Γ.halfDartVal x) ≠ true := by simp [hxf]
    have hx_c : Γ.conjD (Γ.halfDartVal x) = Γ.halfDartVal x :=
      (Γ.halfDart_mem x).resolve_left hx_n
    let ex : Γ.RealEastDart :=
      ⟨Γ.G.edgeRev (Γ.halfDartVal x), by rw [Γ.conjD_edgeRev, hx_c],
        Γ.inUpper_edgeRev_of_west hx_c hx_n⟩
    obtain ⟨k, hk⟩ := Γ.nextReal_sameCycle ex ⟨d₀, hd₀⟩
    apply Γ.halfRibbonGraph.faceOf_eq_faceOf_iff.mpr; rw [Γ.halfRibbonGraph_facePerm]
    let toW (e : Γ.RealEastDart) : Γ.HalfDart :=
      ⟨Γ.G.edgeRev e.1, Or.inr (by rw [Γ.conjD_edgeRev, e.2.1])⟩
    have hsemi (e : Γ.RealEastDart) : toW (Γ.nextReal e) = Γ.halfFacePerm⁻¹ (toW e) := by
      apply Subtype.ext
      have hf : ¬ Γ.inUpper (Γ.halfDartVal (toW e)) = true := by
        have hne := (Γ.real_dart_iff e.1).mp e.2.1; rw [e.2.2] at hne; exact hne
      change (toW (Γ.nextReal e)).1 = Γ.halfDartVal (Γ.halfFacePerm⁻¹ (toW e))
      rw [Γ.halfFacePerm_inv_val_of_false hf]
      exact congrArg (fun z : Γ.RealEastDart ↦ Γ.G.edgeRev z.1)
        (congrArg Γ.nextReal (Subtype.ext (Γ.G.edgeRev_apply_apply e.1))).symm
    refine ⟨-k, ?_⟩
    have hz := semiconj_zpow hsemi k ex
    rw [inv_zpow, ← zpow_neg, hk] at hz
    have htx : toW ex = x := Subtype.ext (Γ.G.edgeRev_apply_apply (Γ.halfDartVal x))
    rw [htx] at hz; exact hz.symm

theorem halfRot_vertexOf (x : Γ.halfRibbonGraph.D) :
    Γ.G.vertexOf (Γ.halfDartVal (Γ.halfRibbonGraph.rot x)) = Γ.G.vertexOf (Γ.halfDartVal x) := by
  change Γ.G.vertexOf (Γ.G.edgeRev (Γ.halfDartVal (Γ.halfFacePerm⁻¹ x))) =
    Γ.G.vertexOf (Γ.halfDartVal x)
  by_cases hu : Γ.inUpper (Γ.halfDartVal x) = true
  · rw [Γ.halfFacePerm_inv_val_of_true hu, facePerm_inv_M, Γ.G.edgeRev_apply_apply,
      Γ.G.vertexOf_rot]
  · rw [Γ.halfFacePerm_inv_val_of_false hu, Γ.G.edgeRev_apply_apply, Γ.vertexOf_nextReal,
      Γ.G.edgeRev_apply_apply]

/-- Forward dart map of `doubleHalfIso`. -/
@[expose] def doubleHalfDartFun
    (q : Bool × InnerDart Γ.halfRibbonGraph Γ.halfOuterFace) : Γ.G.D :=
  if q.1 then Γ.halfDartVal q.2.1 else Γ.G.edgeRev (Γ.conjD (Γ.halfDartVal q.2.1))

/-- Canonical ribbon-graph isomorphism between the Schwarz double of `Γ.halfRibbonGraph` and
`Γ.G`. -/
noncomputable def doubleHalfIso :
    (doubleRibbonGraph Γ.halfRibbonGraph Γ.halfOuterFace).Iso Γ.G where
  dart :=
    { toFun := Γ.doubleHalfDartFun
      invFun := fun z ↦
        if hz : Γ.inUpper z = true then
          (true, ⟨Γ.mkHalfDart z (Or.inl hz), by
            rw [ne_eq, Γ.halfOuterFace_iff]; simp [hz]⟩)
        else
          have hcu : Γ.inUpper (Γ.G.edgeRev (Γ.conjD z)) = true := by
            rw [Γ.inUpper_edgeRev_conjD]; cases h : Γ.inUpper z <;> simp_all
          (false, ⟨Γ.mkHalfDart (Γ.G.edgeRev (Γ.conjD z)) (Or.inl hcu), by
            rw [ne_eq, Γ.halfOuterFace_iff]; simp [hcu]⟩)
      left_inv := fun ⟨b, d⟩ ↦ by
        have hdu : Γ.inUpper (Γ.halfDartVal d.1) = true := by
          have hne := (Γ.halfOuterFace_iff d.1).not.mp d.2
          cases h : Γ.inUpper (Γ.halfDartVal d.1) <;> simp_all
        cases b
        · have hf : ¬ Γ.inUpper (Γ.G.edgeRev (Γ.conjD (Γ.halfDartVal d.1))) = true := by
            rw [Γ.inUpper_edgeRev_conjD, hdu]; decide
          dsimp only [doubleHalfDartFun]
          simp only [Bool.false_eq_true, ↓reduceIte, hf, ↓reduceDIte]
          refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
          change Γ.G.edgeRev (Γ.conjD (Γ.G.edgeRev (Γ.conjD (Γ.halfDartVal d.1)))) =
            Γ.halfDartVal d.1
          rw [Γ.conjD_edgeRev, Γ.conjD_apply_apply, Γ.G.edgeRev_apply_apply]
        · dsimp only [doubleHalfDartFun]; simp only [↓reduceIte, hdu, ↓reduceDIte]
          exact Prod.ext rfl (Subtype.ext (Subtype.ext rfl))
      right_inv := fun z ↦ by
        by_cases hz : Γ.inUpper z = true
        · simp [hz, doubleHalfDartFun]
        · simp [hz, doubleHalfDartFun, Γ.conjD_edgeRev, Γ.G.edgeRev_apply_apply] }
  map_rot := fun ⟨b, d⟩ ↦ by
    have hdu : Γ.inUpper (Γ.halfDartVal d.1) = true := by
      have hne := (Γ.halfOuterFace_iff d.1).not.mp d.2
      cases h : Γ.inUpper (Γ.halfDartVal d.1) <;> simp_all
    change Γ.doubleHalfDartFun (doubleEdgeRev Γ.halfRibbonGraph Γ.halfOuterFace
      ((doubleFacePerm Γ.halfRibbonGraph Γ.halfOuterFace)⁻¹ (b, d))) =
      Γ.G.rot (Γ.doubleHalfDartFun (b, d))
    cases b
    · have hstep : Γ.halfDartVal (innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace d).1 =
          Γ.G.facePerm (Γ.halfDartVal d.1) := by
        let d' : Γ.HalfDart := d.1
        have h1 : Γ.halfDartVal (innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace d).1 =
            (Γ.halfFacePermFun d').1 := by
          change Γ.halfDartVal (Γ.halfRibbonGraph.facePerm d.1) = _
          rw [Γ.halfRibbonGraph_facePerm]; rfl
        rw [h1]; exact Γ.halfFacePermFun_val_pos hdu
      have hgoal : Γ.G.rot (Γ.G.edgeRev (Γ.conjD (Γ.halfDartVal d.1))) =
          Γ.conjD (Γ.G.facePerm (Γ.halfDartVal d.1)) := by
        rw [Γ.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Γ.conjD_rot_inv, Γ.conjD_edgeRev]
      change Γ.doubleHalfDartFun (doubleEdgeRev Γ.halfRibbonGraph Γ.halfOuterFace
        (false, innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace d)) = _
      by_cases h : Γ.halfRibbonGraph.faceOf (Γ.halfRibbonGraph.edgeRev
          (innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace d).1) = Γ.halfOuterFace
      · rw [doubleEdgeRev_of_eq Γ.halfRibbonGraph Γ.halfOuterFace h]
        have hf : Γ.inUpper (Γ.G.edgeRev (Γ.G.facePerm (Γ.halfDartVal d.1))) = false := by
          have h' := (Γ.halfOuterFace_iff _).mp h
          rwa [show Γ.halfDartVal (Γ.halfRibbonGraph.edgeRev
            (innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace d).1) =
            Γ.G.edgeRev (Γ.halfDartVal (innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace d).1) from
            rfl, hstep] at h'
        have hc : Γ.conjD (Γ.G.facePerm (Γ.halfDartVal d.1)) =
            Γ.G.facePerm (Γ.halfDartVal d.1) := by
          rw [Γ.real_dart_iff, hf, Γ.inUpper_facePerm, hdu]; decide
        dsimp only [doubleHalfDartFun]
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hstep, hgoal, hc]
      · rw [doubleEdgeRev_of_ne Γ.halfRibbonGraph Γ.halfOuterFace h]
        dsimp only [doubleHalfDartFun]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change Γ.G.edgeRev (Γ.conjD (Γ.G.edgeRev
          (Γ.halfDartVal (innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace d).1))) = _
        rw [hstep, Γ.conjD_edgeRev, Γ.G.edgeRev_apply_apply, hgoal]
    · have hstep : Γ.halfDartVal ((innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace)⁻¹ d).1 =
          Γ.G.edgeRev (Γ.G.rot (Γ.halfDartVal d.1)) := by
        let d' : Γ.HalfDart := d.1
        have hinv : Γ.halfDartVal ((innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace)⁻¹ d).1 =
            (Γ.halfFacePermInvFun d').1 := by
          change Γ.halfDartVal (Γ.halfRibbonGraph.facePerm⁻¹ d.1) = _
          rw [Γ.halfRibbonGraph_facePerm]; rfl
        rw [hinv, Γ.halfFacePermInvFun_val_pos hdu, facePerm_inv_M]; rfl
      change Γ.doubleHalfDartFun (doubleEdgeRev Γ.halfRibbonGraph Γ.halfOuterFace
        (true, (innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace)⁻¹ d)) = _
      by_cases h : Γ.halfRibbonGraph.faceOf (Γ.halfRibbonGraph.edgeRev
          ((innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace)⁻¹ d).1) = Γ.halfOuterFace
      · rw [doubleEdgeRev_of_eq Γ.halfRibbonGraph Γ.halfOuterFace h]
        have hrot_f : Γ.inUpper (Γ.G.rot (Γ.halfDartVal d.1)) = false := by
          have h' := (Γ.halfOuterFace_iff _).mp h
          change Γ.inUpper (Γ.G.edgeRev
            (Γ.halfDartVal ((innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace)⁻¹ d).1)) = false at h'
          rwa [hstep, Γ.G.edgeRev_apply_apply] at h'
        have hrot_c : Γ.conjD (Γ.G.rot (Γ.halfDartVal d.1)) = Γ.G.rot (Γ.halfDartVal d.1) := by
          rw [Γ.real_dart_iff, Γ.inUpper_edgeRev_rot, hdu, hrot_f]; decide
        dsimp only [doubleHalfDartFun]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, Γ.conjD_edgeRev,
          Γ.G.edgeRev_apply_apply, hrot_c]
      · rw [doubleEdgeRev_of_ne Γ.halfRibbonGraph Γ.halfOuterFace h]
        dsimp only [doubleHalfDartFun]; simp only [↓reduceIte]
        change Γ.G.edgeRev
          (Γ.halfDartVal ((innerFacePerm Γ.halfRibbonGraph Γ.halfOuterFace)⁻¹ d).1) = _
        rw [hstep, Γ.G.edgeRev_apply_apply]
  map_edgeRev := fun ⟨b, d⟩ ↦ by
    have hdu : Γ.inUpper (Γ.halfDartVal d.1) = true := by
      have hne := (Γ.halfOuterFace_iff d.1).not.mp d.2
      cases h : Γ.inUpper (Γ.halfDartVal d.1) <;> simp_all
    change Γ.doubleHalfDartFun (doubleEdgeRev Γ.halfRibbonGraph Γ.halfOuterFace (b, d)) =
      Γ.G.edgeRev (Γ.doubleHalfDartFun (b, d))
    by_cases h : Γ.halfRibbonGraph.faceOf (Γ.halfRibbonGraph.edgeRev d.1) = Γ.halfOuterFace
    · rw [doubleEdgeRev_of_eq Γ.halfRibbonGraph Γ.halfOuterFace h]
      have hf : Γ.inUpper (Γ.G.edgeRev (Γ.halfDartVal d.1)) = false := (Γ.halfOuterFace_iff _).mp h
      have hc : Γ.conjD (Γ.halfDartVal d.1) = Γ.halfDartVal d.1 := by
        rw [Γ.real_dart_iff, hdu, hf]; decide
      cases b <;> simp [doubleHalfDartFun, hc]
    · rw [doubleEdgeRev_of_ne Γ.halfRibbonGraph Γ.halfOuterFace h]
      have hev : Γ.halfDartVal (Γ.halfRibbonGraph.edgeRev d.1) =
          Γ.G.edgeRev (Γ.halfDartVal d.1) := rfl
      cases b <;> simp [doubleHalfDartFun, hev, Γ.conjD_edgeRev]

@[simp] theorem doubleHalfIso_dart_apply
    (q : Bool × InnerDart Γ.halfRibbonGraph Γ.halfOuterFace) :
    Γ.doubleHalfIso.dart q = Γ.doubleHalfDartFun q := by rfl

theorem halfOuterFace_edgeRev_ne (x : Γ.halfRibbonGraph.D)
    (hx : Γ.halfRibbonGraph.faceOf x = Γ.halfOuterFace) :
    Γ.halfRibbonGraph.faceOf (Γ.halfRibbonGraph.edgeRev x) ≠ Γ.halfOuterFace := fun hc ↦ by
  have hxf := (Γ.halfOuterFace_iff x).mp hx
  have hxn : Γ.inUpper (Γ.halfDartVal x) ≠ true := by simp [hxf]
  have hxc : Γ.conjD (Γ.halfDartVal x) = Γ.halfDartVal x := (Γ.halfDart_mem x).resolve_left hxn
  have hu := Γ.inUpper_edgeRev_of_west hxc hxn
  have hcf := (Γ.halfOuterFace_iff (Γ.halfRibbonGraph.edgeRev x)).mp hc
  change Γ.inUpper (Γ.G.edgeRev (Γ.halfDartVal x)) = false at hcf; simp [hu] at hcf

theorem halfOuterFace_simple (d₁ d₂ : Γ.halfRibbonGraph.D)
    (h1 : Γ.halfRibbonGraph.faceOf d₁ = Γ.halfOuterFace)
    (h2 : Γ.halfRibbonGraph.faceOf d₂ = Γ.halfOuterFace)
    (hv : Γ.halfRibbonGraph.vertexOf d₁ = Γ.halfRibbonGraph.vertexOf d₂) : d₁ = d₂ := by
  have hvG : Γ.G.vertexOf (Γ.halfDartVal d₁) = Γ.G.vertexOf (Γ.halfDartVal d₂) :=
    eq_of_sameCycle (f := fun z ↦ Γ.G.vertexOf (Γ.halfDartVal z)) Γ.halfRot_vertexOf
      (Γ.halfRibbonGraph.vertexOf_eq_vertexOf_iff.mp hv)
  have h1f := (Γ.halfOuterFace_iff d₁).mp h1; have h2f := (Γ.halfOuterFace_iff d₂).mp h2
  have hc1 : Γ.conjD (Γ.halfDartVal d₁) = Γ.halfDartVal d₁ :=
    (Γ.halfDart_mem d₁).resolve_left (by simp [h1f])
  have hc2 : Γ.conjD (Γ.halfDartVal d₂) = Γ.halfDartVal d₂ :=
    (Γ.halfDart_mem d₂).resolve_left (by simp [h2f])
  exact Subtype.ext ((Γ.existsUnique_realDart_of_isRealVertex
    ⟨Γ.halfDartVal d₁, hc1, rfl⟩ false).unique ⟨hc1, h1f, rfl⟩ ⟨hc2, h2f, hvG.symm⟩)

theorem halfRibbonGraph_isPlanar : Γ.halfRibbonGraph.IsPlanar := by
  have hdblP := Γ.doubleHalfIso.isPlanar_iff.mpr Γ.isPlanar
  obtain ⟨hconn₂, hχ₂⟩ :=
    (doubleRibbonGraph Γ.halfRibbonGraph Γ.halfOuterFace).isPlanar_iff_eulerChar_eq_two.mp hdblP
  refine Γ.halfRibbonGraph.isPlanar_iff_eulerChar_eq_two.mpr
    ⟨(doubleIsConnected_iff Γ.halfRibbonGraph Γ.halfOuterFace
      Γ.halfOuterFace_edgeRev_ne Γ.halfOuterFace_simple).mp hconn₂, ?_⟩
  have he := doubleEulerChar_eq Γ.halfRibbonGraph Γ.halfOuterFace
    Γ.halfOuterFace_edgeRev_ne Γ.halfOuterFace_simple
  omega

theorem halfInnerFaceConsistent_isFwd :
    Γ.halfRibbonGraph.IsInnerFaceConsistent {Γ.halfOuterFace}
      (fun x ↦ Γ.isFwd (Γ.halfDartVal x)) :=
  ⟨fun x ↦ Γ.isFwd_edgeRev (Γ.halfDartVal x), fun x hx ↦ by
    have hx' : Γ.halfRibbonGraph.faceOf x ≠ Γ.halfOuterFace := by simpa using hx
    have hu : Γ.inUpper (Γ.halfDartVal x) = true := by
      have hne := (Γ.halfOuterFace_iff x).not.mp hx'
      cases h : Γ.inUpper (Γ.halfDartVal x) <;> simp_all
    change Γ.isFwd (Γ.halfDartVal (Γ.halfRibbonGraph.facePerm x)) = Γ.isFwd (Γ.halfDartVal x)
    let x' : Γ.HalfDart := x
    have hfp : Γ.halfDartVal (Γ.halfRibbonGraph.facePerm x) =
        Γ.G.facePerm (Γ.halfDartVal x) := by
      have h1 : Γ.halfDartVal (Γ.halfRibbonGraph.facePerm x) = (Γ.halfFacePermFun x').1 := by
        rw [Γ.halfRibbonGraph_facePerm]; rfl
      rw [h1]; exact Γ.halfFacePermFun_val_pos hu
    rw [hfp]; exact Γ.isFwd_facePerm _⟩

/-- Vertex label induced on `Γ.halfRibbonGraph`. -/
@[expose] noncomputable def halfLabel : Γ.halfRibbonGraph.Vertex → Option DessinLabel :=
  Quotient.lift (fun x : Γ.halfRibbonGraph.D ↦ Γ.label (Γ.G.vertexOf (Γ.halfDartVal x)))
    fun _ _ hsc ↦ congrArg Γ.label
      (eq_of_sameCycle (f := fun z ↦ Γ.G.vertexOf (Γ.halfDartVal z)) Γ.halfRot_vertexOf hsc)

theorem halfEdgeType_unlabeled (x : Γ.halfRibbonGraph.D)
    (hL : Γ.halfLabel (Γ.halfRibbonGraph.vertexOf x) = none)
    (hne : Γ.halfRibbonGraph.faceOf x ≠ Γ.halfOuterFace) :
    Γ.edgeType (Γ.halfDartVal (Γ.halfRibbonGraph.rot x)) = Γ.edgeType (Γ.halfDartVal x) := by
  have hu : Γ.inUpper (Γ.halfDartVal x) = true := by
    have hn := (Γ.halfOuterFace_iff x).not.mp hne
    cases h : Γ.inUpper (Γ.halfDartVal x) <;> simp_all
  change Γ.edgeType (Γ.G.edgeRev (Γ.halfDartVal (Γ.halfFacePerm⁻¹ x))) =
    Γ.edgeType (Γ.halfDartVal x)
  rw [Γ.halfFacePerm_inv_val_of_true hu, facePerm_inv_M, Γ.G.edgeRev_apply_apply]
  exact Γ.edgeType_unlabeled _ hL

theorem halfInner_face_has_labeled (f : Γ.halfRibbonGraph.Face)
    (hf : f ≠ Γ.halfOuterFace) :
    ∃ d : Γ.halfRibbonGraph.D, Γ.halfRibbonGraph.faceOf d = f ∧
      Γ.halfLabel (Γ.halfRibbonGraph.vertexOf d) ≠ none := by
  obtain ⟨x, rfl⟩ := Γ.halfRibbonGraph.faceOf_surjective f
  have hu : Γ.inUpper (Γ.halfDartVal x) = true := by
    have hn := (Γ.halfOuterFace_iff x).not.mp hf
    cases h : Γ.inUpper (Γ.halfDartVal x) <;> simp_all
  obtain ⟨z, hzf, hzl⟩ := Γ.face_has_labeled (Γ.G.faceOf (Γ.halfDartVal x))
  have hzu : Γ.inUpper z = true :=
    (eq_of_sameCycle (f := Γ.inUpper) Γ.inUpper_facePerm
      (Γ.G.faceOf_eq_faceOf_iff.mp hzf)).trans hu
  obtain ⟨k, hk⟩ := Γ.G.faceOf_eq_faceOf_iff.mp hzf
  refine ⟨Γ.mkHalfDart z (Or.inl hzu), Γ.halfRibbonGraph.faceOf_eq_faceOf_iff.mpr ?_, hzl⟩
  rw [Γ.halfRibbonGraph_facePerm]
  let g (u : {d : Γ.G.D // Γ.inUpper d = true}) : Γ.HalfDart := ⟨u.1, Or.inl u.2⟩
  let fpU : Perm {d : Γ.G.D // Γ.inUpper d = true} :=
    Γ.G.facePerm.subtypePerm fun d ↦ by rw [Γ.inUpper_facePerm]
  have hsemi (u : {d : Γ.G.D // Γ.inUpper d = true}) : g (fpU u) = Γ.halfFacePerm (g u) :=
    Subtype.ext (Γ.halfFacePermFun_val_pos (d := g u) u.2).symm
  refine ⟨k, ?_⟩
  have hz := semiconj_zpow (g := g) (σ := fpU) (τ := Γ.halfFacePerm) hsemi k ⟨z, hzu⟩
  change (Γ.halfFacePerm ^ k) (g ⟨z, hzu⟩) = x
  rw [← hz]; apply Subtype.ext
  exact (semiconj_zpow (g := Subtype.val) (fun _ ↦ rfl) k ⟨z, hzu⟩).trans hk

/-- Extract the upper half-disk dessin `Γ.toHalfDessin` from `Γ`. -/
@[expose] noncomputable def toHalfDessin : HalfDessin.{u} where
  G := Γ.halfRibbonGraph
  isPlanar := Γ.halfRibbonGraph_isPlanar
  outerFace := Γ.halfOuterFace
  outerFace_edgeRev_ne := Γ.halfOuterFace_edgeRev_ne
  outerFace_simple := Γ.halfOuterFace_simple
  isFwd := fun x ↦ Γ.isFwd (Γ.halfDartVal x)
  innerFaceConsistent_isFwd := Γ.halfInnerFaceConsistent_isFwd
  label := Γ.halfLabel
  edgeType := fun x ↦ Γ.edgeType (Γ.halfDartVal x)
  edgeType_edgeRev := fun x ↦ Γ.edgeType_edgeRev (Γ.halfDartVal x)
  edgeType_label := fun x L hL ↦ Γ.edgeType_label (Γ.halfDartVal x) L hL
  edgeType_unlabeled := Γ.halfEdgeType_unlabeled
  inner_face_has_labeled := Γ.halfInner_face_has_labeled

/-- Every `CombinatorialDessin` is canonically isomorphic to the Schwarz reflection of its upper
half-disk `Γ.toHalfDessin`. -/
noncomputable def isoToHalfToCombinatorial :
    DessinIso Γ.toHalfDessin.toCombinatorialDessin Γ where
  iso := Γ.doubleHalfIso
  map_conjD := fun ⟨b, d⟩ ↦ by
    have hdu : Γ.inUpper (Γ.halfDartVal d.1) = true := by
      have hne := (Γ.halfOuterFace_iff d.1).not.mp d.2
      cases h : Γ.inUpper (Γ.halfDartVal d.1) <;> simp_all
    change Γ.doubleHalfIso.dart (doubleConjD Γ.halfRibbonGraph Γ.halfOuterFace (b, d)) =
      Γ.conjD (Γ.doubleHalfIso.dart (b, d))
    rw [doubleHalfIso_dart_apply, doubleHalfIso_dart_apply]
    by_cases h : Γ.halfRibbonGraph.faceOf (Γ.halfRibbonGraph.edgeRev d.1) = Γ.halfOuterFace
    · rw [doubleConjD_of_eq Γ.halfRibbonGraph Γ.halfOuterFace h]
      have hf : Γ.inUpper (Γ.G.edgeRev (Γ.halfDartVal d.1)) = false := (Γ.halfOuterFace_iff _).mp h
      have hc : Γ.conjD (Γ.halfDartVal d.1) = Γ.halfDartVal d.1 := by
        rw [Γ.real_dart_iff, hdu, hf]; decide
      cases b
      · simp [doubleHalfDartFun, hc, Γ.conjD_edgeRev]
      · simp [doubleHalfDartFun, hc]
    · rw [doubleConjD_of_ne Γ.halfRibbonGraph Γ.halfOuterFace h]
      have hev : Γ.halfDartVal (Γ.halfRibbonGraph.edgeRev d.1) =
          Γ.G.edgeRev (Γ.halfDartVal d.1) := rfl
      cases b <;> simp [doubleHalfDartFun, hev, Γ.conjD_edgeRev]
  map_inUpper := fun ⟨b, d⟩ ↦ by
    have hdu : Γ.inUpper (Γ.halfDartVal d.1) = true := by
      have hne := (Γ.halfOuterFace_iff d.1).not.mp d.2
      cases h : Γ.inUpper (Γ.halfDartVal d.1) <;> simp_all
    change Γ.inUpper (Γ.doubleHalfIso.dart (b, d)) = b
    rw [doubleHalfIso_dart_apply]
    cases b <;> simp [doubleHalfDartFun, Γ.inUpper_edgeRev_conjD, hdu]
  map_isFwd := fun ⟨b, d⟩ ↦ by
    change Γ.isFwd (Γ.doubleHalfIso.dart (b, d)) =
      if b then Γ.isFwd (Γ.halfDartVal d.1) else !Γ.isFwd (Γ.halfDartVal d.1)
    rw [doubleHalfIso_dart_apply]
    cases b
    · change Γ.isFwd (Γ.G.edgeRev (Γ.conjD (Γ.halfDartVal d.1))) = !Γ.isFwd (Γ.halfDartVal d.1)
      rw [Γ.isFwd_edgeRev, Γ.conjD_isFwd]
    · rfl
  map_label := Quotient.ind
    fun (p : (doubleRibbonGraph Γ.halfRibbonGraph Γ.halfOuterFace).D) ↦ by
      have hv := Γ.doubleHalfIso.vertexEquiv_vertexOf p
      rcases p with ⟨b, d⟩
      change Γ.label (Γ.doubleHalfIso.vertexEquiv
          ((doubleRibbonGraph Γ.halfRibbonGraph Γ.halfOuterFace).vertexOf (b, d))) =
        Γ.halfLabel (doubleBaseVertex Γ.halfRibbonGraph Γ.halfOuterFace (b, d))
      rw [hv, doubleHalfIso_dart_apply]
      cases b
      · change Γ.label (Γ.G.vertexOf (Γ.G.edgeRev (Γ.conjD (Γ.halfDartVal d.1)))) =
          Γ.label (Γ.G.vertexOf (Γ.G.edgeRev (Γ.halfDartVal d.1)))
        rw [← Γ.conjD_edgeRev, Γ.conjD_label]
      · rfl
  map_edgeType := fun ⟨b, d⟩ ↦ by
    change Γ.edgeType (Γ.doubleHalfIso.dart (b, d)) = Γ.edgeType (Γ.halfDartVal d.1)
    rw [doubleHalfIso_dart_apply]
    cases b
    · change Γ.edgeType (Γ.G.edgeRev (Γ.conjD (Γ.halfDartVal d.1))) =
        Γ.edgeType (Γ.halfDartVal d.1)
      rw [Γ.edgeType_edgeRev, Γ.edgeType_conjD]
    · rfl

end CombinatorialDessin

end Papers.arxiv_2409_01651
