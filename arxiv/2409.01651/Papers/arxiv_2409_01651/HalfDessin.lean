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

public import Papers.arxiv_2409_01651.RealDessin

/-!
# Upper Half-Disk Dessins and Schwarz Double

Formalizes the upper half-disk representation `HalfDessin` of a combinatorial real dessin d'enfant,
the Schwarz-doubled ribbon graph `doubleRibbonGraph` with its vertex, face, Euler characteristic,
and connectivity formulas, and the reflection construction `HalfDessin.toCombinatorialDessin`
(`arXiv:2409.01651v1`, Section 3), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset PaperLib TauCeti

universe u

/-- Upper half-disk representation of a real dessin d'enfant on a connected planar ribbon graph
`G` with distinguished boundary face `outerFace` representing the lower hemisphere across `ℝP¹`. -/
structure HalfDessin : Type (u + 1) where
  /-- Underlying connected planar ribbon graph. -/
  G : RibbonGraph.{u}
  /-- Planarity (`IsConnected ∧ genus = 0`). -/
  isPlanar : G.IsPlanar
  /-- Distinguished outer face bounded by `ℝP¹`. -/
  outerFace : G.Face
  /-- Every boundary dart in `outerFace` has its reverse on an interior face (`≠ outerFace`). -/
  outerFace_edgeRev_ne : ∀ d : G.D, G.faceOf d = outerFace → G.faceOf (G.edgeRev d) ≠ outerFace
  /-- `outerFace` visits each boundary vertex at most once. -/
  outerFace_simple : ∀ d₁ d₂ : G.D,
    G.faceOf d₁ = outerFace → G.faceOf d₂ = outerFace → G.vertexOf d₁ = G.vertexOf d₂ → d₁ = d₂
  /-- Edge orientation on `G`. -/
  isFwd : G.D → Bool
  /-- `isFwd` is an edge orientation consistent on all interior faces (`≠ outerFace`). -/
  innerFaceConsistent_isFwd : G.IsInnerFaceConsistent {outerFace} isFwd
  /-- Optional vertex label in `{p, q, r}`. -/
  label : G.Vertex → Option DessinLabel
  /-- `ZMod 3` segment type on darts. -/
  edgeType : G.D → ZMod 3
  /-- Both darts of an edge have the same segment type. -/
  edgeType_edgeRev : ∀ d : G.D, edgeType (G.edgeRev d) = edgeType d
  /-- Outgoing dart segment types at labeled vertices follow `DessinLabel.outEdgeType`. -/
  edgeType_label : ∀ (d : G.D) (L : DessinLabel),
    label (G.vertexOf d) = some L → edgeType d = L.outEdgeType (isFwd d)
  /-- Around unlabeled vertices, `edgeType` is constant across every non-`outerFace` corner. -/
  edgeType_unlabeled : ∀ d : G.D,
    label (G.vertexOf d) = none → G.faceOf d ≠ outerFace → edgeType (G.rot d) = edgeType d
  /-- Every interior face (`≠ outerFace`) visits at least one labeled vertex. -/
  inner_face_has_labeled : ∀ f : G.Face,
    f ≠ outerFace → ∃ d : G.D, G.faceOf d = f ∧ label (G.vertexOf d) ≠ none

section SchwarzDouble

variable (M : RibbonGraph.{u}) (outerFace : M.Face)

/-- Darts of `M` not lying on `outerFace` (interior and eastward boundary darts). -/
abbrev InnerDart : Type u :=
  {d : M.D // M.faceOf d ≠ outerFace}

/-- Restriction of `M.facePerm` to `InnerDart M outerFace`. -/
@[expose] def innerFacePerm : Perm (InnerDart M outerFace) :=
  M.facePerm.subtypePerm fun d ↦ by rw [M.faceOf_facePerm]

theorem innerFacePerm_apply (d : InnerDart M outerFace) :
    (innerFacePerm M outerFace d).1 = M.facePerm d.1 := rfl

/-- Face permutation on the Schwarz double `Bool × InnerDart M outerFace`. -/
@[expose] def doubleFacePerm : Perm (Bool × InnerDart M outerFace) where
  toFun p := if p.1 then (true, innerFacePerm M outerFace p.2)
    else (false, (innerFacePerm M outerFace)⁻¹ p.2)
  invFun p := if p.1 then (true, (innerFacePerm M outerFace)⁻¹ p.2)
    else (false, innerFacePerm M outerFace p.2)
  left_inv p := by rcases p with ⟨b, d⟩; cases b <;> simp
  right_inv p := by rcases p with ⟨b, d⟩; cases b <;> simp

/-- Underlying function of `doubleEdgeRev` on `Bool × InnerDart M outerFace`. -/
@[expose] def doubleEdgeRevFun (p : Bool × InnerDart M outerFace) :
    Bool × InnerDart M outerFace :=
  if h : M.faceOf (M.edgeRev p.2.1) = outerFace then (!p.1, p.2)
  else (p.1, ⟨M.edgeRev p.2.1, h⟩)

theorem doubleEdgeRevFun_invol : Function.Involutive (doubleEdgeRevFun M outerFace) := by
  rintro ⟨b, d⟩
  dsimp only [doubleEdgeRevFun]
  by_cases h : M.faceOf (M.edgeRev d.1) = outerFace
  · simp [h]
  · have h' : M.faceOf (M.edgeRev (M.edgeRev d.1)) ≠ outerFace := by
      rw [M.edgeRev_apply_apply]; exact d.2
    simp only [h, ↓reduceDIte]
    simp only [h', ↓reduceDIte]
    exact Prod.ext rfl (Subtype.ext (M.edgeRev_apply_apply d.1))

/-- Edge-reversal involution on `Bool × InnerDart M outerFace`, flipping `Bool` on boundary edges
(`M.faceOf (M.edgeRev d) = outerFace`) and acting by `M.edgeRev` on interior edges. -/
@[expose] def doubleEdgeRev : Perm (Bool × InnerDart M outerFace) :=
  (doubleEdgeRevFun_invol M outerFace).toPerm

@[simp] theorem doubleEdgeRev_of_eq {b : Bool} {d : InnerDart M outerFace}
    (h : M.faceOf (M.edgeRev d.1) = outerFace) :
    doubleEdgeRev M outerFace (b, d) = (!b, d) := by
  change doubleEdgeRevFun M outerFace (b, d) = (!b, d)
  simp [doubleEdgeRevFun, h]

@[simp] theorem doubleEdgeRev_of_ne {b : Bool} {d : InnerDart M outerFace}
    (h : M.faceOf (M.edgeRev d.1) ≠ outerFace) :
    doubleEdgeRev M outerFace (b, d) = (b, ⟨M.edgeRev d.1, h⟩) := by
  change doubleEdgeRevFun M outerFace (b, d) = (b, ⟨M.edgeRev d.1, h⟩)
  simp [doubleEdgeRevFun, h]

/-- Schwarz-doubled ribbon graph obtained by reflecting `M` across `outerFace`. -/
@[expose] def doubleRibbonGraph : RibbonGraph.{u} where
  D := Bool × InnerDart M outerFace
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := doubleEdgeRev M outerFace * (doubleFacePerm M outerFace)⁻¹
  edgeRev := doubleEdgeRev M outerFace
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    refine ⟨(doubleEdgeRev M outerFace).left_inv, fun ⟨b, d⟩ hp ↦ ?_⟩
    by_cases h : M.faceOf (M.edgeRev d.1) = outerFace
    · rw [doubleEdgeRev_of_eq M outerFace h] at hp
      have hb := congrArg Prod.fst hp; cases b <;> simp at hb
    · rw [doubleEdgeRev_of_ne M outerFace h] at hp
      exact M.edgeRev_ne d.1 (congrArg (fun q ↦ q.2.1) hp)

@[simp] theorem doubleRibbonGraph_edgeRev :
    (doubleRibbonGraph M outerFace).edgeRev = doubleEdgeRev M outerFace := rfl

@[simp] theorem doubleRibbonGraph_rot :
    (doubleRibbonGraph M outerFace).rot =
      doubleEdgeRev M outerFace * (doubleFacePerm M outerFace)⁻¹ := rfl

private theorem doubleEdgeRev_mul_self :
    doubleEdgeRev M outerFace * doubleEdgeRev M outerFace = 1 :=
  Equiv.ext (doubleEdgeRev M outerFace).left_inv

@[simp] theorem doubleRibbonGraph_facePerm :
    (doubleRibbonGraph M outerFace).facePerm = doubleFacePerm M outerFace := by
  change (doubleEdgeRev M outerFace *
    (doubleEdgeRev M outerFace * (doubleFacePerm M outerFace)⁻¹))⁻¹ = _
  rw [← mul_assoc, doubleEdgeRev_mul_self, one_mul, inv_inv]

/-- Complex conjugation involution on `Bool × InnerDart M outerFace`. -/
@[expose] def doubleConjD : Perm (Bool × InnerDart M outerFace) :=
  doubleEdgeRev M outerFace * (Equiv.swap false true).prodCongr (Equiv.refl _)

private theorem doubleConjD_apply (p : Bool × InnerDart M outerFace) :
    doubleConjD M outerFace p = doubleEdgeRev M outerFace (!p.1, p.2) := by
  rcases p with ⟨b, d⟩; cases b <;> rfl

@[simp] theorem doubleConjD_of_eq {b : Bool} {d : InnerDart M outerFace}
    (h : M.faceOf (M.edgeRev d.1) = outerFace) :
    doubleConjD M outerFace (b, d) = (b, d) := by
  rw [doubleConjD_apply, doubleEdgeRev_of_eq M outerFace h, Bool.not_not]

@[simp] theorem doubleConjD_of_ne {b : Bool} {d : InnerDart M outerFace}
    (h : M.faceOf (M.edgeRev d.1) ≠ outerFace) :
    doubleConjD M outerFace (b, d) = (!b, ⟨M.edgeRev d.1, h⟩) := by
  rw [doubleConjD_apply, doubleEdgeRev_of_ne M outerFace h]

private theorem doubleEdgeRev_comm_flip :
    doubleEdgeRev M outerFace * (Equiv.swap false true).prodCongr (Equiv.refl _) =
      (Equiv.swap false true).prodCongr (Equiv.refl _) * doubleEdgeRev M outerFace := by
  ext ⟨b, d⟩
  · by_cases h : M.faceOf (M.edgeRev d.1) = outerFace <;> cases b <;>
      simp [doubleEdgeRev_of_eq, doubleEdgeRev_of_ne, h]
  · by_cases h : M.faceOf (M.edgeRev d.1) = outerFace <;> cases b <;>
      simp [doubleEdgeRev_of_eq, doubleEdgeRev_of_ne, h]

theorem doubleConjD_involutive : Function.Involutive (doubleConjD M outerFace) := fun p ↦ by
  let τ : Perm (Bool × InnerDart M outerFace) := (Equiv.swap false true).prodCongr (Equiv.refl _)
  have hτ2 : τ * τ = 1 := Equiv.ext fun ⟨b, d⟩ ↦ by cases b <;> rfl
  have hc := doubleEdgeRev_comm_flip M outerFace
  have hsq : doubleConjD M outerFace * doubleConjD M outerFace = 1 := by
    change doubleEdgeRev M outerFace * τ * (doubleEdgeRev M outerFace * τ) = 1
    rw [mul_assoc (doubleEdgeRev M outerFace), ← mul_assoc τ, ← hc, mul_assoc,
      ← mul_assoc (doubleEdgeRev M outerFace), doubleEdgeRev_mul_self, one_mul, hτ2]
  exact congrArg (fun σ : Perm _ ↦ σ p) hsq

theorem doubleConjD_edgeRev (p : Bool × InnerDart M outerFace) :
    doubleConjD M outerFace (doubleEdgeRev M outerFace p) =
      doubleEdgeRev M outerFace (doubleConjD M outerFace p) := by
  change (doubleConjD M outerFace * doubleEdgeRev M outerFace) p =
    (doubleEdgeRev M outerFace * doubleConjD M outerFace) p
  simp only [doubleConjD, mul_assoc, ← doubleEdgeRev_comm_flip]

theorem doubleConjD_rot (p : Bool × InnerDart M outerFace) :
    doubleConjD M outerFace ((doubleRibbonGraph M outerFace).rot p) =
      (doubleRibbonGraph M outerFace).rot⁻¹ (doubleConjD M outerFace p) := by
  let τ : Perm (Bool × InnerDart M outerFace) := (Equiv.swap false true).prodCongr (Equiv.refl _)
  have hτ2 : τ * τ = 1 := Equiv.ext fun ⟨b, d⟩ ↦ by cases b <;> rfl
  have hτ_fp : τ * (doubleFacePerm M outerFace)⁻¹ * τ = doubleFacePerm M outerFace :=
    Equiv.ext fun ⟨b, d⟩ ↦ by cases b <;> rfl
  have hrev_inv : (doubleEdgeRev M outerFace)⁻¹ = doubleEdgeRev M outerFace :=
    inv_eq_iff_mul_eq_one.mpr (doubleEdgeRev_mul_self M outerFace)
  have hc : doubleEdgeRev M outerFace * τ = τ * doubleEdgeRev M outerFace :=
    doubleEdgeRev_comm_flip M outerFace
  have hmul : doubleConjD M outerFace *
      (doubleEdgeRev M outerFace * (doubleFacePerm M outerFace)⁻¹) =
      (doubleFacePerm M outerFace * doubleEdgeRev M outerFace) *
        doubleConjD M outerFace := by
    change doubleEdgeRev M outerFace * τ *
        (doubleEdgeRev M outerFace * (doubleFacePerm M outerFace)⁻¹) =
      doubleFacePerm M outerFace * doubleEdgeRev M outerFace * (doubleEdgeRev M outerFace * τ)
    calc doubleEdgeRev M outerFace * τ *
            (doubleEdgeRev M outerFace * (doubleFacePerm M outerFace)⁻¹)
        = doubleEdgeRev M outerFace * (τ * doubleEdgeRev M outerFace) *
            (doubleFacePerm M outerFace)⁻¹ := by simp only [mul_assoc]
      _ = (doubleEdgeRev M outerFace * doubleEdgeRev M outerFace) * τ *
            (doubleFacePerm M outerFace)⁻¹ := by rw [← hc]; simp only [mul_assoc]
      _ = τ * (doubleFacePerm M outerFace)⁻¹ * (τ * τ) := by
          rw [doubleEdgeRev_mul_self, one_mul, hτ2, mul_one]
      _ = (τ * (doubleFacePerm M outerFace)⁻¹ * τ) * τ := by simp only [mul_assoc]
      _ = doubleFacePerm M outerFace * (doubleEdgeRev M outerFace * doubleEdgeRev M outerFace) *
            τ := by rw [hτ_fp, doubleEdgeRev_mul_self, mul_one]
      _ = doubleFacePerm M outerFace * doubleEdgeRev M outerFace *
            (doubleEdgeRev M outerFace * τ) := by simp only [mul_assoc]
  change (doubleConjD M outerFace *
      (doubleEdgeRev M outerFace * (doubleFacePerm M outerFace)⁻¹)) p =
    ((doubleEdgeRev M outerFace * (doubleFacePerm M outerFace)⁻¹)⁻¹ *
      doubleConjD M outerFace) p
  rw [mul_inv_rev, inv_inv, hrev_inv]
  exact congrArg (fun σ : Perm _ ↦ σ p) hmul

private theorem doubleFacePerm_zpow_fst (b : Bool) (d : InnerDart M outerFace) (m : ℤ) :
    ((doubleFacePerm M outerFace ^ (if b then m else -m)) (b, d)) =
      (b, (innerFacePerm M outerFace ^ m) d) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zpow_neg, ← inv_zpow]
    exact (semiconj_zpow (g := fun x : InnerDart M outerFace ↦ (false, x))
      (fun _ ↦ rfl) m d).symm
  · simp only [↓reduceIte]
    exact (semiconj_zpow (g := fun x : InnerDart M outerFace ↦ (true, x))
      (fun _ ↦ rfl) m d).symm

/-- Vertex projection from `Bool × InnerDart M outerFace` to `M.Vertex`. -/
@[expose] def doubleBaseVertex (p : Bool × InnerDart M outerFace) : M.Vertex :=
  if p.1 then M.vertexOf p.2.1 else M.vertexOf (M.edgeRev p.2.1)

theorem doubleBaseVertex_def (p : Bool × InnerDart M outerFace) :
    doubleBaseVertex M outerFace p =
      if p.1 then M.vertexOf p.2.1 else M.vertexOf (M.edgeRev p.2.1) := rfl

@[simp] theorem doubleBaseVertex_true (d : InnerDart M outerFace) :
    doubleBaseVertex M outerFace (true, d) = M.vertexOf d.1 := rfl

@[simp] theorem doubleBaseVertex_false (d : InnerDart M outerFace) :
    doubleBaseVertex M outerFace (false, d) = M.vertexOf (M.edgeRev d.1) := rfl

private theorem vertexOf_facePerm_M (d : M.D) :
    M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
  simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm

theorem facePerm_inv_M (d : M.D) : M.facePerm⁻¹ d = M.edgeRev (M.rot d) := by
  rw [M.facePerm_def, inv_inv, Perm.mul_apply]

theorem doubleBaseVertex_rot (p : Bool × InnerDart M outerFace) :
    doubleBaseVertex M outerFace ((doubleRibbonGraph M outerFace).rot p) =
      doubleBaseVertex M outerFace p := by
  rcases p with ⟨b, d⟩
  change doubleBaseVertex M outerFace
    (doubleEdgeRev M outerFace ((doubleFacePerm M outerFace)⁻¹ (b, d))) = _
  cases b
  · change doubleBaseVertex M outerFace
      (doubleEdgeRev M outerFace (false, innerFacePerm M outerFace d)) = _
    have hv : M.vertexOf (innerFacePerm M outerFace d).1 = M.vertexOf (M.edgeRev d.1) :=
      vertexOf_facePerm_M M d.1
    by_cases h : M.faceOf (M.edgeRev (innerFacePerm M outerFace d).1) = outerFace <;>
      simp [doubleBaseVertex, h, hv]
  · change doubleBaseVertex M outerFace
      (doubleEdgeRev M outerFace (true, (innerFacePerm M outerFace)⁻¹ d)) = _
    have hval : ((innerFacePerm M outerFace)⁻¹ d).1 = M.edgeRev (M.rot d.1) := facePerm_inv_M M d.1
    by_cases h : M.faceOf (M.edgeRev ((innerFacePerm M outerFace)⁻¹ d).1) = outerFace
    · rw [doubleEdgeRev_of_eq M outerFace h]
      dsimp only [doubleBaseVertex]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hval, M.edgeRev_apply_apply,
        M.vertexOf_rot]
    · rw [doubleEdgeRev_of_ne M outerFace h]
      dsimp only [doubleBaseVertex]
      simp only [↓reduceIte, hval, M.edgeRev_apply_apply, M.vertexOf_rot]

theorem doubleBaseVertex_conjD (p : Bool × InnerDart M outerFace) :
    doubleBaseVertex M outerFace (doubleConjD M outerFace p) =
      doubleBaseVertex M outerFace p := by
  rcases p with ⟨b, d⟩
  by_cases h : M.faceOf (M.edgeRev d.1) = outerFace <;> cases b <;> simp [h, doubleBaseVertex]

/-- Predicate on `M.Vertex` characterizing boundary vertices (those incident to `outerFace`). -/
@[expose] def IsBoundaryVertex (v : M.Vertex) : Prop :=
  ∃ w : M.D, M.faceOf w = outerFace ∧ M.vertexOf w = v

theorem IsBoundaryVertex_def (v : M.Vertex) :
    IsBoundaryVertex M outerFace v ↔ ∃ w : M.D, M.faceOf w = outerFace ∧ M.vertexOf w = v :=
  Iff.rfl

private theorem doubleFaceCount_eq :
    (doubleRibbonGraph M outerFace).faceCount = 2 * (M.faceCount - 1) ∧ 1 ≤ M.faceCount := by
  classical
  have hpos : 1 ≤ M.faceCount := by
    rw [M.faceCount_def]; exact Fintype.card_pos_iff.mpr ⟨outerFace⟩
  let fproj (p : Bool × InnerDart M outerFace) : Bool × {f : M.Face // f ≠ outerFace} :=
    (p.1, ⟨M.faceOf p.2.1, p.2.2⟩)
  let eFace : (doubleRibbonGraph M outerFace).Face ≃ Bool × {f : M.Face // f ≠ outerFace} :=
    { toFun := Quotient.lift fproj fun p₁ p₂ hsc ↦ by
        rw [doubleRibbonGraph_facePerm] at hsc
        refine eq_of_sameCycle (f := fproj) (fun ⟨b, d⟩ ↦ ?_) hsc
        cases b
        · refine Prod.ext rfl (Subtype.ext ?_)
          have h := M.faceOf_facePerm (M.facePerm⁻¹ d.1)
          rw [Perm.inv_def, M.facePerm.apply_symm_apply] at h; exact h.symm
        · exact Prod.ext rfl (Subtype.ext (M.faceOf_facePerm d.1))
      invFun := fun ⟨b, f, hf⟩ ↦
        (doubleRibbonGraph M outerFace).faceOf
          (b, ⟨(M.faceOf_surjective f).choose, (M.faceOf_surjective f).choose_spec.trans_ne hf⟩)
      left_inv := Quotient.ind fun ⟨b, d⟩ ↦ by
        let d₀ := (M.faceOf_surjective (M.faceOf d.1)).choose
        have hd₀ : M.faceOf d₀ = M.faceOf d.1 := (M.faceOf_surjective (M.faceOf d.1)).choose_spec
        obtain ⟨k, hk⟩ := M.faceOf_eq_faceOf_iff.mp hd₀
        apply (doubleRibbonGraph M outerFace).faceOf_eq_faceOf_iff.mpr
        rw [doubleRibbonGraph_facePerm]
        refine ⟨if b then k else -k, ?_⟩
        change (doubleFacePerm M outerFace ^ (if b then k else -k))
          (b, ⟨d₀, hd₀.trans_ne d.2⟩) = (b, d)
        rw [doubleFacePerm_zpow_fst M outerFace b ⟨d₀, hd₀.trans_ne d.2⟩ k]
        exact Prod.ext rfl (Subtype.ext
          ((semiconj_zpow (g := Subtype.val) (fun _ ↦ rfl) k ⟨d₀, hd₀.trans_ne d.2⟩).trans hk))
      right_inv := fun ⟨b, f, hf⟩ ↦
        Prod.ext rfl (Subtype.ext (M.faceOf_surjective f).choose_spec) }
  have hcard_sub : Fintype.card {f : M.Face // f ≠ outerFace} = M.faceCount - 1 := by
    rw [M.faceCount_def, Fintype.card_subtype_compl]
    have h1 : Fintype.card {f : M.Face // f = outerFace} = 1 := by
      rw [Fintype.card_eq_one_iff]; exact ⟨⟨outerFace, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
    have := Fintype.card_subtype_le (fun f : M.Face ↦ f = outerFace); omega
  exact ⟨by rw [(doubleRibbonGraph M outerFace).faceCount_def, Fintype.card_congr eFace,
    Fintype.card_prod, Fintype.card_bool, hcard_sub], hpos⟩

/-- Explicit vertex decomposition of `doubleRibbonGraph M outerFace` into boundary vertices and
conjugate pairs of interior vertices, with exact vertex-degree and vertex-count formulas. -/
theorem doubleVertexEquiv_and_count
    (hrev : ∀ d : M.D, M.faceOf d = outerFace → M.faceOf (M.edgeRev d) ≠ outerFace)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂) :
    ∃ eV : (doubleRibbonGraph M outerFace).Vertex ≃
        {v : M.Vertex // IsBoundaryVertex M outerFace v} ⊕
          (Bool × {v : M.Vertex // ¬ IsBoundaryVertex M outerFace v}),
      (∀ p : Bool × InnerDart M outerFace,
        (∀ hv : IsBoundaryVertex M outerFace (doubleBaseVertex M outerFace p),
          eV ((doubleRibbonGraph M outerFace).vertexOf p) =
            Sum.inl ⟨doubleBaseVertex M outerFace p, hv⟩) ∧
        (∀ hv : ¬ IsBoundaryVertex M outerFace (doubleBaseVertex M outerFace p),
          eV ((doubleRibbonGraph M outerFace).vertexOf p) =
            Sum.inr (p.1, ⟨doubleBaseVertex M outerFace p, hv⟩))) ∧
      (∀ v : {v : M.Vertex // IsBoundaryVertex M outerFace v},
        (doubleRibbonGraph M outerFace).vertexDegree (eV.symm (Sum.inl v)) =
          2 * (M.vertexDegree v.1 - 1)) ∧
      (∀ b : Bool, ∀ v : {v : M.Vertex // ¬ IsBoundaryVertex M outerFace v},
        (doubleRibbonGraph M outerFace).vertexDegree (eV.symm (Sum.inr (b, v))) =
          M.vertexDegree v.1) ∧
      (doubleRibbonGraph M outerFace).vertexCount + M.faceDegree outerFace =
        2 * M.vertexCount := by
  classical
  let tag (p : Bool × InnerDart M outerFace) :
      {v : M.Vertex // IsBoundaryVertex M outerFace v} ⊕
        (Bool × {v : M.Vertex // ¬ IsBoundaryVertex M outerFace v}) :=
    if hv : IsBoundaryVertex M outerFace (doubleBaseVertex M outerFace p) then
      Sum.inl ⟨doubleBaseVertex M outerFace p, hv⟩
    else Sum.inr (p.1, ⟨doubleBaseVertex M outerFace p, hv⟩)
  have hrot_out {w : M.D} (hw : M.faceOf w = outerFace) :
      M.faceOf (M.edgeRev (M.rot w)) = outerFace ∧ M.faceOf (M.rot w) ≠ outerFace := by
    have h1 : M.faceOf (M.edgeRev (M.rot w)) = outerFace := by
      rw [← facePerm_inv_M]
      have hs := M.faceOf_facePerm (M.facePerm⁻¹ w)
      rw [Perm.inv_def, M.facePerm.apply_symm_apply] at hs; exact hs.symm.trans hw
    have h2 := hrev _ h1; rw [M.edgeRev_apply_apply] at h2; exact ⟨h1, h2⟩
  have hint_no_e {d : M.D} (hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf d)) :
      M.faceOf d ≠ outerFace ∧ M.faceOf (M.edgeRev d) ≠ outerFace :=
    ⟨fun hf ↦ hnb ⟨d, hf, rfl⟩, fun hf ↦ hnb ⟨M.rot⁻¹ d, by
      have hfp : M.facePerm (M.edgeRev d) = M.rot⁻¹ d := by
        rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply]
      rw [← hfp, M.faceOf_facePerm]; exact hf, by
      have hr := M.vertexOf_rot (M.rot⁻¹ d)
      rw [Perm.inv_def, M.rot.apply_symm_apply] at hr; exact hr.symm⟩⟩
  have hrot_true {d : InnerDart M outerFace} (hne : M.faceOf (M.rot d.1) ≠ outerFace) :
      (doubleRibbonGraph M outerFace).rot ((true, d) : (doubleRibbonGraph M outerFace).D) =
        ((true, ⟨M.rot d.1, hne⟩) : (doubleRibbonGraph M outerFace).D) := by
    change doubleEdgeRev M outerFace ((doubleFacePerm M outerFace)⁻¹ (true, d)) = _
    have hval : ((innerFacePerm M outerFace)⁻¹ d).1 = M.edgeRev (M.rot d.1) := facePerm_inv_M M d.1
    have hne' : M.faceOf (M.edgeRev ((innerFacePerm M outerFace)⁻¹ d).1) ≠ outerFace := by
      rw [hval, M.edgeRev_apply_apply]; exact hne
    change doubleEdgeRev M outerFace (true, (innerFacePerm M outerFace)⁻¹ d) = _
    rw [doubleEdgeRev_of_ne M outerFace hne']
    refine Prod.ext rfl (Subtype.ext ?_)
    change M.edgeRev ((innerFacePerm M outerFace)⁻¹ d).1 = M.rot d.1
    rw [hval, M.edgeRev_apply_apply]
  have hconj_zpow (m : ℤ) (q : Bool × InnerDart M outerFace) :
      doubleConjD M outerFace (((doubleRibbonGraph M outerFace).rot ^ m) q) =
        ((doubleRibbonGraph M outerFace).rot ^ (-m)) (doubleConjD M outerFace q) := by
    rw [zpow_neg, ← inv_zpow]; exact semiconj_zpow (doubleConjD_rot M outerFace) m q
  have htag_rot (p : Bool × InnerDart M outerFace) :
      tag ((doubleRibbonGraph M outerFace).rot p) = tag p := by
    have hbv := doubleBaseVertex_rot M outerFace p
    dsimp only [tag]
    by_cases h1 : IsBoundaryVertex M outerFace (doubleBaseVertex M outerFace p)
    · have h2 : IsBoundaryVertex M outerFace
          (doubleBaseVertex M outerFace ((doubleRibbonGraph M outerFace).rot p)) := hbv.symm ▸ h1
      simp only [h1, h2, ↓reduceDIte]; exact congrArg Sum.inl (Subtype.ext hbv)
    · have h2 : ¬ IsBoundaryVertex M outerFace
          (doubleBaseVertex M outerFace ((doubleRibbonGraph M outerFace).rot p)) :=
        fun h ↦ h1 (hbv ▸ h)
      simp only [h1, h2, ↓reduceDIte]; rcases p with ⟨b, d⟩; cases b
      · have hnb' : ¬ IsBoundaryVertex M outerFace (M.vertexOf (M.facePerm d.1)) := by
          rw [vertexOf_facePerm_M]; exact h1
        have hne := (hint_no_e hnb').2
        have hf : ((doubleRibbonGraph M outerFace).rot (false, d)).1 = false := by
          change (doubleEdgeRev M outerFace ((doubleFacePerm M outerFace)⁻¹ (false, d))).1 = false
          change (doubleEdgeRev M outerFace (false, innerFacePerm M outerFace d)).1 = false
          rw [doubleEdgeRev_of_ne M outerFace hne]
        exact congrArg Sum.inr (Prod.ext hf (Subtype.ext hbv))
      · have hf :
            ((doubleRibbonGraph M outerFace).rot
              ((true, d) : (doubleRibbonGraph M outerFace).D)).1 = true := by
          rw [hrot_true (hint_no_e (by rwa [M.vertexOf_rot])).1]
        exact congrArg Sum.inr (Prod.ext hf (Subtype.ext hbv))
  have hsc_of_tag {p₁ p₂ : Bool × InnerDart M outerFace} (ht : tag p₁ = tag p₂) :
      (doubleRibbonGraph M outerFace).rot.SameCycle p₁ p₂ := by
    have hbdry_reach : ∀ {w : M.D} (hw : M.faceOf w = outerFace)
        (q : Bool × InnerDart M outerFace),
        doubleBaseVertex M outerFace q = M.vertexOf w →
        (doubleRibbonGraph M outerFace).rot.SameCycle (true, ⟨M.rot w, (hrot_out hw).2⟩) q := by
      intro w hw q hqv
      let e_w : InnerDart M outerFace := ⟨M.rot w, (hrot_out hw).2⟩
      have htrue_reach : ∀ u : InnerDart M outerFace, M.vertexOf u.1 = M.vertexOf w →
          (doubleRibbonGraph M outerFace).rot.SameCycle (true, e_w) (true, u) := fun u huv ↦ by
        have hev : M.vertexOf e_w.1 = M.vertexOf w := M.vertexOf_rot w
        obtain ⟨i, hi⟩ := (M.vertexCycleEquiv e_w.1).surjective ⟨u.1, huv.trans hev.symm⟩
        have hu_eq : u.1 = (M.rot ^ i.val) e_w.1 :=
          (congrArg Subtype.val hi).symm.trans (M.vertexCycleEquiv_apply_val e_w.1 i)
        have hnot_w : ∀ j ≤ i.val, M.faceOf ((M.rot ^ j) e_w.1) ≠ outerFace := fun j hj hf ↦ by
          have hvj : M.vertexOf ((M.rot ^ j) e_w.1) = M.vertexOf w :=
            (M.vertexOf_eq_vertexOf_iff.mpr (SameCycle.symm ⟨(j : ℤ), rfl⟩)).trans hev
          have hprev : (M.rot ^ (M.vertexDegree (M.vertexOf e_w.1) - 1)) e_w.1 = w := by
            apply M.rot.injective
            rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (M.vertexDegree_pos _),
              M.rot_pow_vertexDegree]
          have hj_lt : j < Function.minimalPeriod M.rot e_w.1 := by
            rw [← M.vertexDegree_vertexOf_eq_minimalPeriod]; exact lt_of_le_of_lt hj i.2
          have hm_lt : M.vertexDegree (M.vertexOf e_w.1) - 1 <
              Function.minimalPeriod M.rot e_w.1 := by
            rw [← M.vertexDegree_vertexOf_eq_minimalPeriod]
            exact Nat.sub_lt (M.vertexDegree_pos _) Nat.one_pos
          have hj_eq : j = M.vertexDegree (M.vertexOf e_w.1) - 1 :=
            Function.iterate_injOn_Iio_minimalPeriod hj_lt hm_lt
              (by simpa [Perm.coe_pow] using (hsimple _ _ hf hw hvj).trans hprev.symm)
          have : i.val = j := by have := i.2; omega
          exact u.2 (by rw [hu_eq, this]; exact hf)
        have hpow : ∀ j (hj : j ≤ i.val),
            ((doubleRibbonGraph M outerFace).rot ^ j) (true, e_w) =
              (true, ⟨(M.rot ^ j) e_w.1, hnot_w j hj⟩) := by
          intro j hj
          induction j with
          | zero => rfl
          | succ m ih =>
            have hne' : M.faceOf (M.rot ((M.rot ^ m) e_w.1)) ≠ outerFace := by
              simpa [pow_succ', Perm.mul_apply] using hnot_w (m + 1) hj
            rw [pow_succ']
            change (doubleRibbonGraph M outerFace).rot
              (((doubleRibbonGraph M outerFace).rot ^ m) (true, e_w)) = _
            rw [ih (by omega), hrot_true hne']
            exact Prod.ext rfl (Subtype.ext (by simp [pow_succ', Perm.mul_apply]))
        exact ⟨(i.val : ℤ), by
          rw [zpow_natCast, hpow i.val le_rfl]; exact Prod.ext rfl (Subtype.ext hu_eq.symm)⟩
      have he_fix : doubleConjD M outerFace (true, e_w) = (true, e_w) :=
        doubleConjD_of_eq M outerFace (hrot_out hw).1
      rcases q with ⟨b, d⟩; cases b
      · by_cases hro : M.faceOf (M.edgeRev d.1) = outerFace
        · have hw_eq : M.edgeRev d.1 = w := hsimple _ _ hro hw hqv
          let u_prev : InnerDart M outerFace := ⟨M.rot⁻¹ w, fun hcon ↦ by
            have hr := M.vertexOf_rot (M.rot⁻¹ w)
            rw [Perm.inv_def, M.rot.apply_symm_apply] at hr
            have hs := hsimple _ _ hcon hw hr.symm
            have h1 := congrArg M.rot hs; rw [Perm.inv_def, M.rot.apply_symm_apply] at h1
            exact e_w.2 (by change M.faceOf (M.rot w) = outerFace; rw [← h1]; exact hw)⟩
          have hstep : (doubleRibbonGraph M outerFace).rot (true, u_prev) = (false, d) := by
            change doubleEdgeRev M outerFace ((doubleFacePerm M outerFace)⁻¹ (true, u_prev)) = _
            change doubleEdgeRev M outerFace (true, (innerFacePerm M outerFace)⁻¹ u_prev) = _
            have hval : ((innerFacePerm M outerFace)⁻¹ u_prev).1 = d.1 := by
              change M.facePerm⁻¹ (M.rot⁻¹ w) = d.1
              rw [facePerm_inv_M, Perm.inv_def, M.rot.apply_symm_apply, ← hw_eq,
                M.edgeRev_apply_apply]
            have hro' : M.faceOf (M.edgeRev ((innerFacePerm M outerFace)⁻¹ u_prev).1) = outerFace :=
              hval ▸ hro
            rw [doubleEdgeRev_of_eq M outerFace hro']
            exact Prod.ext rfl (Subtype.ext hval)
          have hvu : M.vertexOf u_prev.1 = M.vertexOf w := by
            have hr := M.vertexOf_rot (M.rot⁻¹ w)
            rw [Perm.inv_def, M.rot.apply_symm_apply] at hr; exact hr.symm
          exact (htrue_reach u_prev hvu).trans ⟨1, by rw [zpow_one]; exact hstep⟩
        · obtain ⟨k, hk⟩ := htrue_reach ⟨M.edgeRev d.1, hro⟩ hqv
          have hconj : doubleConjD M outerFace (true, ⟨M.edgeRev d.1, hro⟩) = (false, d) := by
            have hd' : M.faceOf (M.edgeRev (M.edgeRev d.1)) ≠ outerFace := by
              rw [M.edgeRev_apply_apply]; exact d.2
            rw [doubleConjD_of_ne M outerFace hd']
            exact Prod.ext rfl (Subtype.ext (M.edgeRev_apply_apply d.1))
          refine ⟨-k, ?_⟩
          have hck := congrArg (doubleConjD M outerFace) hk
          rwa [hconj_zpow k, he_fix, hconj] at hck
      · exact htrue_reach d hqv
    dsimp only [tag] at ht
    by_cases h1 : IsBoundaryVertex M outerFace (doubleBaseVertex M outerFace p₁) <;>
      by_cases h2 : IsBoundaryVertex M outerFace (doubleBaseVertex M outerFace p₂)
    · simp only [h1, h2, ↓reduceDIte] at ht
      obtain ⟨w, hw, hwv⟩ := h1
      exact (hbdry_reach hw p₁ hwv.symm).symm.trans
        (hbdry_reach hw p₂ ((congrArg Subtype.val (Sum.inl.inj ht)).symm.trans hwv.symm))
    · simp only [h1, h2, ↓reduceDIte] at ht; exact absurd ht Sum.inl_ne_inr
    · simp only [h1, h2, ↓reduceDIte] at ht; exact absurd ht Sum.inr_ne_inl
    · simp only [h1, h2, ↓reduceDIte] at ht
      obtain ⟨hb_eq, hv_sub⟩ := Prod.mk.inj (Sum.inr.inj ht)
      have hv_eq : doubleBaseVertex M outerFace p₁ = doubleBaseVertex M outerFace p₂ :=
        congrArg Subtype.val hv_sub
      have hint_true (a b : InnerDart M outerFace)
          (hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf a.1))
          (hab : M.vertexOf a.1 = M.vertexOf b.1) :
          (doubleRibbonGraph M outerFace).rot.SameCycle (true, a) (true, b) := by
        obtain ⟨n, _, hn⟩ :=
          (M.vertexOf_eq_vertexOf_iff.mp hab).exists_pos_pow_eq_of_mem_periodicPts
            (M.rot.injective.mem_periodicPts a.1)
        have hpow : ∀ m : ℕ, ((doubleRibbonGraph M outerFace).rot ^ m) (true, a) =
            (true, ⟨(M.rot ^ m) a.1, (hint_no_e ((M.vertexOf_eq_vertexOf_iff.mpr
              (SameCycle.symm ⟨(m : ℤ), rfl⟩)).symm ▸ hnb)).1⟩) := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ih =>
            have hnb_m : ¬ IsBoundaryVertex M outerFace (M.vertexOf (M.rot ((M.rot ^ m) a.1))) := by
              rw [M.vertexOf_rot]
              exact (M.vertexOf_eq_vertexOf_iff.mpr (SameCycle.symm ⟨(m : ℤ), rfl⟩)).symm ▸ hnb
            rw [pow_succ']
            change (doubleRibbonGraph M outerFace).rot
              (((doubleRibbonGraph M outerFace).rot ^ m) (true, a)) = _
            rw [ih, hrot_true (hint_no_e hnb_m).1]
            exact Prod.ext rfl (Subtype.ext (by simp [pow_succ', Perm.mul_apply]))
        exact ⟨(n : ℤ), by rw [zpow_natCast, hpow n]; exact Prod.ext rfl (Subtype.ext hn)⟩
      rcases p₁ with ⟨b₁, d₁⟩; rcases p₂ with ⟨b₂, d₂⟩; dsimp only at hb_eq; subst hb_eq
      cases b₁
      · obtain ⟨k, hk⟩ := hint_true ⟨M.edgeRev d₁.1, (hint_no_e h1).1⟩
          ⟨M.edgeRev d₂.1, (hint_no_e h2).1⟩ h1 hv_eq
        have hca : doubleConjD M outerFace (true, ⟨M.edgeRev d₁.1, (hint_no_e h1).1⟩) =
            (false, d₁) := by
          have hd' : M.faceOf (M.edgeRev (M.edgeRev d₁.1)) ≠ outerFace := by
            rw [M.edgeRev_apply_apply]; exact d₁.2
          rw [doubleConjD_of_ne M outerFace hd']
          exact Prod.ext rfl (Subtype.ext (M.edgeRev_apply_apply d₁.1))
        have hcb : doubleConjD M outerFace (true, ⟨M.edgeRev d₂.1, (hint_no_e h2).1⟩) =
            (false, d₂) := by
          have hd' : M.faceOf (M.edgeRev (M.edgeRev d₂.1)) ≠ outerFace := by
            rw [M.edgeRev_apply_apply]; exact d₂.2
          rw [doubleConjD_of_ne M outerFace hd']
          exact Prod.ext rfl (Subtype.ext (M.edgeRev_apply_apply d₂.1))
        exact ⟨-k, by
          have hck := congrArg (doubleConjD M outerFace) hk; rwa [hconj_zpow k, hca, hcb] at hck⟩
      · exact hint_true d₁ d₂ h1 hv_eq
  have htag_surj : Function.Surjective tag := by
    rintro (⟨v, w, hw, rfl⟩ | ⟨b, v, hnb⟩)
    · refine ⟨(true, ⟨M.rot w, (hrot_out hw).2⟩), ?_⟩
      have hbv : IsBoundaryVertex M outerFace (M.vertexOf w) := ⟨w, hw, rfl⟩
      dsimp only [tag]; simp [doubleBaseVertex, M.vertexOf_rot w, hbv]
    · obtain ⟨d, rfl⟩ := M.vertexOf_surjective v; cases b
      · refine ⟨(false, ⟨M.edgeRev d, (hint_no_e hnb).2⟩), ?_⟩
        dsimp only [tag, doubleBaseVertex]; simp [hnb]
      · refine ⟨(true, ⟨d, (hint_no_e hnb).1⟩), ?_⟩
        dsimp only [tag, doubleBaseVertex]; simp [hnb]
  let qLift : (doubleRibbonGraph M outerFace).Vertex → _ :=
    Quotient.lift tag fun _ _ hsc ↦ eq_of_sameCycle htag_rot hsc
  let eV := Equiv.ofBijective qLift ⟨fun v₁ v₂ h ↦ by
    obtain ⟨p₁, rfl⟩ := (doubleRibbonGraph M outerFace).vertexOf_surjective v₁
    obtain ⟨p₂, rfl⟩ := (doubleRibbonGraph M outerFace).vertexOf_surjective v₂
    exact (doubleRibbonGraph M outerFace).vertexOf_eq_vertexOf_iff.mpr (hsc_of_tag h),
    fun y ↦ let ⟨p, hp⟩ := htag_surj y; ⟨(doubleRibbonGraph M outerFace).vertexOf p, hp⟩⟩
  have heV_apply (p : (doubleRibbonGraph M outerFace).D) :
      eV ((doubleRibbonGraph M outerFace).vertexOf p) = tag p := rfl
  have hdeg_bdry (v : {v : M.Vertex // IsBoundaryVertex M outerFace v}) :
      (doubleRibbonGraph M outerFace).vertexDegree (eV.symm (Sum.inl v)) =
        2 * (M.vertexDegree v.1 - 1) := by
    obtain ⟨w, hw, hwv⟩ := v.2
    have hside (b : Bool) (w₀ : M.D) (hw₀v : M.vertexOf w₀ = v.1)
        (hmap : ∀ p : (doubleRibbonGraph M outerFace).D, p.1 = b → tag p = Sum.inl v →
          (if b then p.2.1 else M.edgeRev p.2.1) ≠ w₀ ∧
            M.vertexOf (if b then p.2.1 else M.edgeRev p.2.1) = v.1)
        (hinv : ∀ z : M.D, z ≠ w₀ → M.vertexOf z = v.1 →
          ∃ p : (doubleRibbonGraph M outerFace).D,
            p.1 = b ∧ tag p = Sum.inl v ∧ (if b then p.2.1 else M.edgeRev p.2.1) = z) :
        (univ.filter fun p : (doubleRibbonGraph M outerFace).D ↦
          p.1 = b ∧ tag p = Sum.inl v).card = M.vertexDegree v.1 - 1 := by
      rw [M.vertexDegree_def, ← card_erase_of_mem (mem_filter.mpr ⟨mem_univ w₀, hw₀v⟩)]
      refine card_bij (fun p _ ↦ if b then p.2.1 else M.edgeRev p.2.1)
        (fun p hp ↦ let ⟨_, h1, h2⟩ := mem_filter.mp hp
          mem_erase.mpr ⟨(hmap p h1 h2).1, mem_filter.mpr ⟨mem_univ _, (hmap p h1 h2).2⟩⟩)
        (fun ⟨b₁, d₁⟩ h₁ ⟨b₂, d₂⟩ h₂ h ↦ by
          have hb₁ : b₁ = b := (mem_filter.mp h₁).2.1
          have hb₂ : b₂ = b := (mem_filter.mp h₂).2.1
          subst hb₁; subst hb₂
          cases b₂
          · exact Prod.ext rfl (Subtype.ext (M.edgeRev.injective (by simpa using h)))
          · exact Prod.ext rfl (Subtype.ext (by simpa using h)))
        fun z hz ↦ let ⟨hz1, hz2⟩ := mem_erase.mp hz
          let ⟨p, hp1, hp2, hp3⟩ := hinv z hz1 (mem_filter.mp hz2).2
          ⟨p, mem_filter.mpr ⟨mem_univ _, hp1, hp2⟩, hp3⟩
    have ht := hside true w hwv
      (fun ⟨b, d⟩ hb ht ↦ by
        subst hb; dsimp only [tag] at ht; split_ifs at ht with h
        have hv_eq : M.vertexOf d.1 = v.1 := congrArg Subtype.val (Sum.inl.inj ht)
        exact ⟨fun he ↦ d.2 (by simp only [↓reduceIte] at he; rw [he]; exact hw), hv_eq⟩)
      (fun z hne hzv ↦
        have hzo : M.faceOf z ≠ outerFace := fun hf ↦ hne (hsimple z w hf hw (hzv.trans hwv.symm))
        ⟨(true, ⟨z, hzo⟩), rfl, by
          dsimp only [tag]; simp [doubleBaseVertex, hzv, v.2], rfl⟩)
    have hf := hside false (M.rot w) ((M.vertexOf_rot w).trans hwv)
      (fun ⟨b, d⟩ hb ht ↦ by
        subst hb; dsimp only [tag] at ht; split_ifs at ht with h
        have hv_eq : M.vertexOf (M.edgeRev d.1) = v.1 := congrArg Subtype.val (Sum.inl.inj ht)
        refine ⟨fun he ↦ d.2 ?_, hv_eq⟩
        dsimp only [Bool.false_eq_true, ↓reduceIte] at he
        have hd_eq : d.1 = M.edgeRev (M.rot w) :=
          M.edgeRev.injective (by rwa [M.edgeRev_apply_apply])
        rw [hd_eq]; exact (hrot_out hw).1)
      (fun z hne hzv ↦
        have hre : M.faceOf (M.edgeRev z) ≠ outerFace := fun hfo ↦ by
          have hfp : M.facePerm (M.edgeRev z) = M.rot⁻¹ z := by
            rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply]
          have hw_eq : M.rot⁻¹ z = w := hsimple _ _
            (by rw [← hfp, M.faceOf_facePerm]; exact hfo) hw
            (by
              have hr := M.vertexOf_rot (M.rot⁻¹ z)
              rw [Perm.inv_def, M.rot.apply_symm_apply] at hr
              exact hr.symm.trans (hzv.trans hwv.symm))
          exact hne (by rw [← hw_eq, Perm.inv_def, M.rot.apply_symm_apply])
        ⟨(false, ⟨M.edgeRev z, hre⟩), rfl, by
          dsimp only [tag]; simp [doubleBaseVertex, hzv, v.2], M.edgeRev_apply_apply z⟩)
    rw [(doubleRibbonGraph M outerFace).vertexDegree_def]
    have hsplit := card_filter_add_card_filter_not
      (s := univ.filter fun p : (doubleRibbonGraph M outerFace).D ↦ tag p = Sum.inl v)
      (fun p ↦ p.1 = true)
    have heq0 : (univ.filter fun p : (doubleRibbonGraph M outerFace).D ↦
        (doubleRibbonGraph M outerFace).vertexOf p = eV.symm (Sum.inl v)) =
        univ.filter fun p : (doubleRibbonGraph M outerFace).D ↦ tag p = Sum.inl v := by
      ext p; simp only [mem_filter, mem_univ, true_and]; rw [← heV_apply, Equiv.eq_symm_apply]
    have heq1 : ((univ.filter fun p : (doubleRibbonGraph M outerFace).D ↦ tag p = Sum.inl v).filter
        fun p ↦ p.1 = true) =
        univ.filter fun p : (doubleRibbonGraph M outerFace).D ↦ p.1 = true ∧ tag p = Sum.inl v := by
      ext p; simp [and_comm]
    have heq2 : ((univ.filter fun p : (doubleRibbonGraph M outerFace).D ↦ tag p = Sum.inl v).filter
        fun p ↦ ¬ p.1 = true) = univ.filter
          fun p : (doubleRibbonGraph M outerFace).D ↦ p.1 = false ∧ tag p = Sum.inl v := by
      ext p; simp [and_comm]
    rw [heq0]; rw [heq1, heq2, ht, hf] at hsplit; omega
  have hdeg_int (b : Bool) (v : {v : M.Vertex // ¬ IsBoundaryVertex M outerFace v}) :
      (doubleRibbonGraph M outerFace).vertexDegree (eV.symm (Sum.inr (b, v))) =
        M.vertexDegree v.1 := by
    rw [(doubleRibbonGraph M outerFace).vertexDegree_def, M.vertexDegree_def]
    refine card_bij (fun p _ ↦ if b then p.2.1 else M.edgeRev p.2.1)
      (fun ⟨b', d⟩ hp ↦ by
        have ht : tag (b', d) = Sum.inr (b, v) :=
          (heV_apply (b', d)).symm.trans (by rw [(mem_filter.mp hp).2, eV.apply_symm_apply])
        dsimp only [tag] at ht; split_ifs at ht with hb'
        obtain rfl : b' = b := congrArg Prod.fst (Sum.inr.inj ht)
        have hv_eq : doubleBaseVertex M outerFace (b', d) = v.1 :=
          congrArg Subtype.val (congrArg Prod.snd (Sum.inr.inj ht))
        cases b' <;> simpa [doubleBaseVertex, mem_filter] using hv_eq)
      (fun ⟨b₁, d₁⟩ h₁ ⟨b₂, d₂⟩ h₂ h ↦ by
        have ht₁ : tag (b₁, d₁) = Sum.inr (b, v) :=
          (heV_apply (b₁, d₁)).symm.trans (by rw [(mem_filter.mp h₁).2, eV.apply_symm_apply])
        have ht₂ : tag (b₂, d₂) = Sum.inr (b, v) :=
          (heV_apply (b₂, d₂)).symm.trans (by rw [(mem_filter.mp h₂).2, eV.apply_symm_apply])
        dsimp only [tag] at ht₁ ht₂; split_ifs at ht₁; split_ifs at ht₂
        have hb₁ : b₁ = b := congrArg Prod.fst (Sum.inr.inj ht₁)
        have hb₂ : b₂ = b := congrArg Prod.fst (Sum.inr.inj ht₂)
        subst hb₁; subst hb₂
        cases b₂
        · exact Prod.ext rfl (Subtype.ext (M.edgeRev.injective (by simpa using h)))
        · exact Prod.ext rfl (Subtype.ext (by simpa using h)))
      fun z hz ↦ by
        have hzv : M.vertexOf z = v.1 := (mem_filter.mp hz).2
        have hnb : ¬ IsBoundaryVertex M outerFace (M.vertexOf z) := hzv ▸ v.2
        cases b
        · refine ⟨(false, ⟨M.edgeRev z, (hint_no_e hnb).2⟩),
            mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
          apply eV.injective
          change tag (false, ⟨M.edgeRev z, (hint_no_e hnb).2⟩) = eV (eV.symm (Sum.inr (false, v)))
          rw [eV.apply_symm_apply]
          dsimp only [tag, doubleBaseVertex]; simp [v.2, hzv]
        · refine ⟨(true, ⟨z, (hint_no_e hnb).1⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
          apply eV.injective
          change tag (true, ⟨z, (hint_no_e hnb).1⟩) = eV (eV.symm (Sum.inr (true, v)))
          rw [eV.apply_symm_apply]
          dsimp only [tag, doubleBaseVertex]; simp [v.2, hzv]
  have hbdry_card : Fintype.card {v : M.Vertex // IsBoundaryVertex M outerFace v} =
      M.faceDegree outerFace := by
    rw [M.faceDegree_def, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.ofBijective (fun w : {d : M.D // M.faceOf d = outerFace} ↦
        (⟨M.vertexOf w.1, ⟨w.1, w.2, rfl⟩⟩ : {v : M.Vertex // IsBoundaryVertex M outerFace v}))
      ⟨fun w₁ w₂ h ↦ Subtype.ext (hsimple w₁.1 w₂.1 w₁.2 w₂.2 (congrArg Subtype.val h)),
       fun ⟨v, w, hw, hwv⟩ ↦ ⟨⟨w, hw⟩, Subtype.ext hwv⟩⟩).symm
  have hvcount : (doubleRibbonGraph M outerFace).vertexCount + M.faceDegree outerFace =
      2 * M.vertexCount := by
    have hpart : Fintype.card {v : M.Vertex // IsBoundaryVertex M outerFace v} +
        Fintype.card {v : M.Vertex // ¬ IsBoundaryVertex M outerFace v} = M.vertexCount := by
      rw [M.vertexCount_def, Fintype.card_subtype_compl]
      have := Fintype.card_subtype_le (fun v : M.Vertex ↦ IsBoundaryVertex M outerFace v); omega
    rw [(doubleRibbonGraph M outerFace).vertexCount_def, Fintype.card_congr eV, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_bool]; omega
  refine ⟨eV, fun p ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩, hdeg_bdry, hdeg_int, hvcount⟩
  · change tag p = _; dsimp only [tag]; simp [hv]
  · change tag p = _; dsimp only [tag]; simp [hv]

theorem doubleEulerChar_eq
    (hrev : ∀ d : M.D, M.faceOf d = outerFace → M.faceOf (M.edgeRev d) ≠ outerFace)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂) :
    (doubleRibbonGraph M outerFace).eulerChar = 2 * M.eulerChar - 2 := by
  obtain ⟨_, _, _, _, hv⟩ := doubleVertexEquiv_and_count M outerFace hrev hsimple
  obtain ⟨hf, hfpos⟩ := doubleFaceCount_eq M outerFace
  have he :
      (doubleRibbonGraph M outerFace).edgeCount + M.faceDegree outerFace = 2 * M.edgeCount := by
    have h2d := (doubleRibbonGraph M outerFace).two_mul_edgeCount
    have h2m := M.two_mul_edgeCount
    have hD : Fintype.card (doubleRibbonGraph M outerFace).D =
        2 * Fintype.card (InnerDart M outerFace) := by
      change Fintype.card (Bool × InnerDart M outerFace) = _
      rw [Fintype.card_prod, Fintype.card_bool]
    have hsplit : Fintype.card (InnerDart M outerFace) + M.faceDegree outerFace =
        Fintype.card M.D := by
      rw [M.faceDegree_def, ← Fintype.card_subtype]
      have := Fintype.card_subtype_compl (fun d : M.D ↦ M.faceOf d = outerFace)
      have := Fintype.card_subtype_le (fun d : M.D ↦ M.faceOf d = outerFace)
      change Fintype.card {d : M.D // ¬ M.faceOf d = outerFace} + _ = _; omega
    omega
  rw [(doubleRibbonGraph M outerFace).eulerChar_def, M.eulerChar_def]; omega

theorem doubleIsConnected_iff
    (hrev : ∀ d : M.D, M.faceOf d = outerFace → M.faceOf (M.edgeRev d) ≠ outerFace)
    (hsimple : ∀ d₁ d₂ : M.D, M.faceOf d₁ = outerFace → M.faceOf d₂ = outerFace →
      M.vertexOf d₁ = M.vertexOf d₂ → d₁ = d₂) :
    (doubleRibbonGraph M outerFace).IsConnected ↔ M.IsConnected := by
  obtain ⟨eV, heV_apply, _, _, _⟩ := doubleVertexEquiv_and_count M outerFace hrev hsimple
  constructor
  · intro hconn
    obtain ⟨p₀⟩ := ((doubleRibbonGraph M outerFace).isConnected_iff.mp hconn).1
    let projM (p : (doubleRibbonGraph M outerFace).D) : M.D :=
      if p.1 then p.2.1 else M.edgeRev p.2.1
    have hfp_comp (p : (doubleRibbonGraph M outerFace).D) :
        M.componentOf (projM ((doubleRibbonGraph M outerFace).facePerm p)) =
          M.componentOf (projM p) := by
      rw [doubleRibbonGraph_facePerm]; rcases p with ⟨b, d⟩; cases b
      · change M.componentOf (M.edgeRev ((innerFacePerm M outerFace)⁻¹ d).1) =
          M.componentOf (M.edgeRev d.1)
        have hval : ((innerFacePerm M outerFace)⁻¹ d).1 = M.edgeRev (M.rot d.1) :=
          facePerm_inv_M M d.1
        rw [hval, M.edgeRev_apply_apply, M.componentOf_rot, M.componentOf_edgeRev]
      · exact M.componentOf_facePerm d.1
    have herev_comp (p : (doubleRibbonGraph M outerFace).D) :
        M.componentOf (projM ((doubleRibbonGraph M outerFace).edgeRev p)) =
          M.componentOf (projM p) := by
      rcases p with ⟨b, d⟩
      change M.componentOf (projM (doubleEdgeRev M outerFace (b, d))) = M.componentOf (projM (b, d))
      by_cases h : M.faceOf (M.edgeRev d.1) = outerFace
      · rw [doubleEdgeRev_of_eq M outerFace h]; cases b <;> simp [projM]
      · rw [doubleEdgeRev_of_ne M outerFace h]; cases b <;> simp [projM]
    have hrot_comp (p : (doubleRibbonGraph M outerFace).D) :
        M.componentOf (projM ((doubleRibbonGraph M outerFace).rot p)) =
          M.componentOf (projM p) := by
      have h1 : (doubleRibbonGraph M outerFace).rot p =
          (doubleRibbonGraph M outerFace).edgeRev ((doubleRibbonGraph M outerFace).facePerm⁻¹ p) :=
        by rw [(doubleRibbonGraph M outerFace).facePerm_def, inv_inv, Perm.mul_apply,
             (doubleRibbonGraph M outerFace).edgeRev_apply_apply]
      rw [h1, herev_comp]
      have h := hfp_comp ((doubleRibbonGraph M outerFace).facePerm⁻¹ p)
      rw [Perm.inv_def, (doubleRibbonGraph M outerFace).facePerm.apply_symm_apply] at h
      exact h.symm
    rw [M.isConnected_iff_componentCount_eq_one, M.componentCount_def, ← Nat.card_eq_fintype_card,
      Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨M.componentOf (projM p₀)⟩⟩
    obtain ⟨d₁, rfl⟩ := M.componentOf_surjective c₁; obtain ⟨d₂, rfl⟩ := M.componentOf_surjective c₂
    have hsurj (d : M.D) : ∃ q : (doubleRibbonGraph M outerFace).D, projM q = d := by
      by_cases hd : M.faceOf d = outerFace
      · exact ⟨(false, ⟨M.edgeRev d, hrev d hd⟩), by simp [projM]⟩
      · exact ⟨(true, ⟨d, hd⟩), rfl⟩
    obtain ⟨q₁, rfl⟩ := hsurj d₁; obtain ⟨q₂, rfl⟩ := hsurj d₂
    obtain ⟨g, hg⟩ := ((doubleRibbonGraph M outerFace).isConnected_iff.mp hconn).2.exists_smul_eq
      q₁ q₂
    have hinv : ∀ τ ∈ (doubleRibbonGraph M outerFace).monodromyGroup,
        ∀ q : (doubleRibbonGraph M outerFace).D,
          M.componentOf (projM (τ q)) = M.componentOf (projM q) := by
      intro τ hτ
      rw [(doubleRibbonGraph M outerFace).monodromyGroup_def] at hτ
      induction hτ using Subgroup.closure_induction with
      | mem ρ hρ =>
        intro q
        rcases hρ with rfl | rfl
        · exact hrot_comp q
        · exact herev_comp q
      | one => intro q; rfl
      | mul _ _ _ _ ih₁ ih₂ => intro q; exact (ih₁ _).trans (ih₂ q)
      | inv ρ _ ih =>
        intro q
        exact (ih (ρ⁻¹ q)).symm.trans (congrArg (fun x ↦ M.componentOf (projM x))
          (by rw [Perm.inv_def, ρ.apply_symm_apply]))
    have hg' : (g : Perm (doubleRibbonGraph M outerFace).D) q₁ = q₂ := hg
    rw [← hg', hinv g.1 g.2 q₁]
  · intro hconn
    classical
    obtain ⟨w₀, hw₀⟩ := M.faceOf_surjective outerFace
    let p₀ : (doubleRibbonGraph M outerFace).D := (true, ⟨M.edgeRev w₀, hrev w₀ hw₀⟩)
    let vComp (b : Bool) (v : M.Vertex) : (doubleRibbonGraph M outerFace).ConnectedComponent :=
      if hv : IsBoundaryVertex M outerFace v then
        (doubleRibbonGraph M outerFace).componentOf
          ((doubleRibbonGraph M outerFace).vertexOf_surjective (eV.symm (Sum.inl ⟨v, hv⟩))).choose
      else
        (doubleRibbonGraph M outerFace).componentOf
          ((doubleRibbonGraph M outerFace).vertexOf_surjective
            (eV.symm (Sum.inr (b, ⟨v, hv⟩)))).choose
    have hsameV {q₁ q₂ : (doubleRibbonGraph M outerFace).D}
        (h : (doubleRibbonGraph M outerFace).vertexOf q₁ =
          (doubleRibbonGraph M outerFace).vertexOf q₂) :
        (doubleRibbonGraph M outerFace).componentOf q₁ =
          (doubleRibbonGraph M outerFace).componentOf q₂ := by
      obtain ⟨k, rfl⟩ := (doubleRibbonGraph M outerFace).vertexOf_eq_vertexOf_iff.mp h.symm
      exact (doubleRibbonGraph M outerFace).componentOf_eq_componentOf_iff.mpr
        ⟨⟨(doubleRibbonGraph M outerFace).rot ^ k,
          zpow_mem (doubleRibbonGraph M outerFace).rot_mem_monodromyGroup k⟩, rfl⟩
    have hcomp_eq (p : (doubleRibbonGraph M outerFace).D) :
        (doubleRibbonGraph M outerFace).componentOf p =
          vComp p.1 (doubleBaseVertex M outerFace p) := by
      dsimp only [vComp]; split_ifs with hv
      · exact hsameV (eV.injective (by
          rw [((doubleRibbonGraph M outerFace).vertexOf_surjective _).choose_spec,
            eV.apply_symm_apply, (heV_apply p).1 hv]))
      · exact hsameV (eV.injective (by
          rw [((doubleRibbonGraph M outerFace).vertexOf_surjective _).choose_spec,
            eV.apply_symm_apply, (heV_apply p).2 hv]))
    have hvComp_bdry (b₁ b₂ : Bool) {v : M.Vertex} (hv : IsBoundaryVertex M outerFace v) :
        vComp b₁ v = vComp b₂ v := by simp [vComp, hv]
    have hvComp_edge (b : Bool) (d : M.D) :
        vComp b (M.vertexOf d) = vComp b (M.vertexOf (M.edgeRev d)) := by
      have hbv_of_outer {x : M.D} (hx : M.faceOf x = outerFace) :
          IsBoundaryVertex M outerFace (M.vertexOf x) ∧
            IsBoundaryVertex M outerFace (M.vertexOf (M.edgeRev x)) :=
        ⟨⟨x, hx, rfl⟩, ⟨M.facePerm x, (M.faceOf_facePerm x).trans hx, vertexOf_facePerm_M M x⟩⟩
      by_cases hd : M.faceOf d = outerFace
      · let q : (doubleRibbonGraph M outerFace).D := (true, ⟨M.edgeRev d, hrev d hd⟩)
        have h' : M.faceOf (M.edgeRev (M.edgeRev d)) = outerFace := by
          rw [M.edgeRev_apply_apply]; exact hd
        have hr : (doubleRibbonGraph M outerFace).edgeRev q = (false, ⟨M.edgeRev d, hrev d hd⟩) :=
          doubleEdgeRev_of_eq M outerFace h'
        have hb := hbv_of_outer hd
        rw [hvComp_bdry b false hb.1, hvComp_bdry b true hb.2]
        have h1 : (doubleRibbonGraph M outerFace).componentOf q =
            vComp true (M.vertexOf (M.edgeRev d)) := hcomp_eq q
        have h2 : (doubleRibbonGraph M outerFace).componentOf
            ((doubleRibbonGraph M outerFace).edgeRev q) = vComp false (M.vertexOf d) := by
          rw [hcomp_eq ((doubleRibbonGraph M outerFace).edgeRev q), hr]
          simp [doubleBaseVertex]
        rw [← h2, ← h1]
        exact (doubleRibbonGraph M outerFace).componentOf_edgeRev q
      · by_cases hed : M.faceOf (M.edgeRev d) = outerFace
        · let q : (doubleRibbonGraph M outerFace).D := (true, ⟨d, hd⟩)
          have hr : (doubleRibbonGraph M outerFace).edgeRev q = (false, ⟨d, hd⟩) :=
            doubleEdgeRev_of_eq M outerFace hed
          have hb := hbv_of_outer hed; rw [M.edgeRev_apply_apply] at hb
          rw [hvComp_bdry b true hb.2, hvComp_bdry b false hb.1]
          have h1 : (doubleRibbonGraph M outerFace).componentOf q = vComp true (M.vertexOf d) :=
            hcomp_eq q
          have h2 : (doubleRibbonGraph M outerFace).componentOf
              ((doubleRibbonGraph M outerFace).edgeRev q) =
              vComp false (M.vertexOf (M.edgeRev d)) := by
            rw [hcomp_eq ((doubleRibbonGraph M outerFace).edgeRev q), hr]; rfl
          rw [← h1, ← h2]
          exact ((doubleRibbonGraph M outerFace).componentOf_edgeRev q).symm
        · let q : (doubleRibbonGraph M outerFace).D := (b, ⟨d, hd⟩)
          have hr : (doubleRibbonGraph M outerFace).edgeRev q = (b, ⟨M.edgeRev d, hed⟩) :=
            doubleEdgeRev_of_ne M outerFace hed
          cases b
          · have h1 : (doubleRibbonGraph M outerFace).componentOf q =
                vComp false (M.vertexOf (M.edgeRev d)) := hcomp_eq q
            have h2 : (doubleRibbonGraph M outerFace).componentOf
                ((doubleRibbonGraph M outerFace).edgeRev q) = vComp false (M.vertexOf d) := by
              rw [hcomp_eq ((doubleRibbonGraph M outerFace).edgeRev q), hr]
              simp [doubleBaseVertex]
            rw [← h2, ← h1]; exact (doubleRibbonGraph M outerFace).componentOf_edgeRev q
          · have h1 : (doubleRibbonGraph M outerFace).componentOf q =
                vComp true (M.vertexOf d) := hcomp_eq q
            have h2 : (doubleRibbonGraph M outerFace).componentOf
                ((doubleRibbonGraph M outerFace).edgeRev q) =
                vComp true (M.vertexOf (M.edgeRev d)) := by
              rw [hcomp_eq ((doubleRibbonGraph M outerFace).edgeRev q), hr]; rfl
            rw [← h1, ← h2]; exact ((doubleRibbonGraph M outerFace).componentOf_edgeRev q).symm
    have hvComp_all (b : Bool) (d₁ d₂ : M.D) :
        vComp b (M.vertexOf d₁) = vComp b (M.vertexOf d₂) := by
      obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq d₁ d₂
      have hinv : ∀ τ ∈ M.monodromyGroup, ∀ z,
          vComp b (M.vertexOf (τ z)) = vComp b (M.vertexOf z) := by
        intro τ hτ; rw [M.monodromyGroup_def] at hτ
        induction hτ using Subgroup.closure_induction with
        | mem ρ hρ =>
          intro z; rcases hρ with rfl | rfl
          · rw [M.vertexOf_rot]
          · exact (hvComp_edge b z).symm
        | one => intro z; rfl
        | mul _ _ _ _ ih₁ ih₂ => intro z; exact (ih₁ _).trans (ih₂ z)
        | inv ρ _ ih =>
          intro z
          exact (ih (ρ⁻¹ z)).symm.trans (congrArg (fun x ↦ vComp b (M.vertexOf x))
            (by rw [Perm.inv_def, ρ.apply_symm_apply]))
      have hg' : (g : Perm M.D) d₁ = d₂ := hg
      rw [← hg', hinv g.1 g.2 d₁]
    rw [(doubleRibbonGraph M outerFace).isConnected_iff_componentCount_eq_one,
      (doubleRibbonGraph M outerFace).componentCount_def, ← Nat.card_eq_fintype_card,
      Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨(doubleRibbonGraph M outerFace).componentOf p₀⟩⟩
    obtain ⟨q₁, rfl⟩ := (doubleRibbonGraph M outerFace).componentOf_surjective c₁
    obtain ⟨q₂, rfl⟩ := (doubleRibbonGraph M outerFace).componentOf_surjective c₂
    have hall (q : Bool × InnerDart M outerFace) :
        (doubleRibbonGraph M outerFace).componentOf q = vComp true (M.vertexOf w₀) := by
      obtain ⟨dq, hdq⟩ := M.vertexOf_surjective (doubleBaseVertex M outerFace q)
      rw [hcomp_eq q, ← hdq, hvComp_all q.1 dq w₀]
      exact hvComp_bdry q.1 true ⟨w₀, hw₀, rfl⟩
    exact (hall q₁).trans (hall q₂).symm

end SchwarzDouble

namespace HalfDessin

variable (H : HalfDessin.{u})

theorem toCombinatorialDessin_isPlanar : (doubleRibbonGraph H.G H.outerFace).IsPlanar := by
  obtain ⟨hconn, hχ⟩ := H.G.isPlanar_iff_eulerChar_eq_two.mp H.isPlanar
  refine (doubleRibbonGraph H.G H.outerFace).isPlanar_iff_eulerChar_eq_two.mpr
    ⟨(doubleIsConnected_iff H.G H.outerFace H.outerFace_edgeRev_ne H.outerFace_simple).mpr hconn,
     ?_⟩
  rw [doubleEulerChar_eq H.G H.outerFace H.outerFace_edgeRev_ne H.outerFace_simple, hχ]; rfl

theorem toCombinatorialDessin_realCircle :
    ∀ d₁ d₂ : (doubleRibbonGraph H.G H.outerFace).D,
      doubleConjD H.G H.outerFace d₁ = d₁ → d₁.1 = true →
      doubleConjD H.G H.outerFace d₂ = d₂ → d₂.1 = true →
      Relation.ReflTransGen (fun a b : (doubleRibbonGraph H.G H.outerFace).D ↦
        doubleConjD H.G H.outerFace a = a ∧ a.1 = true ∧
        doubleConjD H.G H.outerFace b = b ∧ b.1 = true ∧
        (doubleRibbonGraph H.G H.outerFace).vertexOf
          ((doubleRibbonGraph H.G H.outerFace).edgeRev a) =
          (doubleRibbonGraph H.G H.outerFace).vertexOf b) d₁ d₂ := by
  rintro ⟨b₁, d₁⟩ ⟨b₂, d₂⟩ hc₁ hi₁ hc₂ hi₂
  dsimp only at hi₁ hi₂; subst hi₁; subst hi₂
  have hout : ∀ d : InnerDart H.G H.outerFace,
      doubleConjD H.G H.outerFace (true, d) = (true, d) →
      H.G.faceOf (H.G.edgeRev d.1) = H.outerFace := fun d hc ↦ by
    by_contra hcon; rw [doubleConjD_of_ne H.G H.outerFace hcon] at hc
    exact Bool.false_ne_true (congrArg Prod.fst hc)
  have hout₁ := hout d₁ hc₁; have hout₂ := hout d₂ hc₂
  obtain ⟨eV, heV, _, _, _⟩ :=
    doubleVertexEquiv_and_count H.G H.outerFace H.outerFace_edgeRev_ne H.outerFace_simple
  let R (a b : (doubleRibbonGraph H.G H.outerFace).D) : Prop :=
    doubleConjD H.G H.outerFace a = a ∧ a.1 = true ∧
    doubleConjD H.G H.outerFace b = b ∧ b.1 = true ∧
    (doubleRibbonGraph H.G H.outerFace).vertexOf ((doubleRibbonGraph H.G H.outerFace).edgeRev a) =
      (doubleRibbonGraph H.G H.outerFace).vertexOf b
  let mkE (w : H.G.D) (hw : H.G.faceOf w = H.outerFace) :
      (doubleRibbonGraph H.G H.outerFace).D :=
    (true, ⟨H.G.edgeRev w, H.outerFace_edgeRev_ne w hw⟩)
  have hmkE_fix (w : H.G.D) (hw : H.G.faceOf w = H.outerFace) :
      doubleConjD H.G H.outerFace (mkE w hw) = mkE w hw :=
    doubleConjD_of_eq H.G H.outerFace (by rw [H.G.edgeRev_apply_apply]; exact hw)
  have hstep (w : H.G.D) (hw : H.G.faceOf w = H.outerFace) :
      let hw' : H.G.faceOf (H.G.facePerm⁻¹ w) = H.outerFace := by
        have hs := H.G.faceOf_facePerm (H.G.facePerm⁻¹ w)
        rw [Perm.inv_def, H.G.facePerm.apply_symm_apply] at hs; exact hs.symm.trans hw
      R (mkE w hw) (mkE (H.G.facePerm⁻¹ w) hw') := by
    intro hw'
    refine ⟨hmkE_fix w hw, rfl, hmkE_fix _ hw', rfl, eV.injective ?_⟩
    have hrev_eq : (doubleRibbonGraph H.G H.outerFace).edgeRev (mkE w hw) =
        (false, ⟨H.G.edgeRev w, H.outerFace_edgeRev_ne w hw⟩) :=
      doubleEdgeRev_of_eq H.G H.outerFace (by rw [H.G.edgeRev_apply_apply]; exact hw)
    rw [hrev_eq]
    have hbv1 : doubleBaseVertex H.G H.outerFace
        (false, ⟨H.G.edgeRev w, H.outerFace_edgeRev_ne w hw⟩) = H.G.vertexOf w := by
      simp [doubleBaseVertex]
    have hbv2 : doubleBaseVertex H.G H.outerFace (mkE (H.G.facePerm⁻¹ w) hw') =
        H.G.vertexOf w := by
      change H.G.vertexOf (H.G.edgeRev (H.G.facePerm⁻¹ w)) = H.G.vertexOf w
      rw [facePerm_inv_M, H.G.edgeRev_apply_apply, H.G.vertexOf_rot]
    rw [(heV _).1 (hbv1.symm ▸ ⟨w, hw, rfl⟩), (heV _).1 (hbv2.symm ▸ ⟨w, hw, rfl⟩)]
    exact congrArg Sum.inl (Subtype.ext (hbv1.trans hbv2.symm))
  obtain ⟨n, _, hn⟩ :=
    (H.G.faceOf_eq_faceOf_iff.mp (hout₂.trans hout₁.symm)).exists_pos_pow_eq_of_mem_periodicPts
      (H.G.facePerm.injective.mem_periodicPts (H.G.edgeRev d₂.1))
  have hwalk : ∀ m : ℕ, ∀ (w : H.G.D) (hw : H.G.faceOf w = H.outerFace)
      (hwm : H.G.faceOf ((H.G.facePerm⁻¹ ^ m) w) = H.outerFace),
      Relation.ReflTransGen R (mkE w hw) (mkE ((H.G.facePerm⁻¹ ^ m) w) hwm) := fun m ↦ by
    induction m with
    | zero => intro w hw _; exact .refl
    | succ m ih =>
      intro w hw hwm
      have hwm' : H.G.faceOf ((H.G.facePerm⁻¹ ^ m) w) = H.outerFace := by
        have heq : H.G.facePerm ((H.G.facePerm⁻¹ ^ (m + 1)) w) = (H.G.facePerm⁻¹ ^ m) w := by
          rw [pow_succ', Perm.mul_apply, Perm.inv_def, H.G.facePerm.apply_symm_apply]
        rw [← heq, H.G.faceOf_facePerm]; exact hwm
      refine (ih w hw hwm').tail ?_
      have hs := hstep ((H.G.facePerm⁻¹ ^ m) w) hwm'
      simpa only [pow_succ', Perm.mul_apply] using hs
  have hn_inv : (H.G.facePerm⁻¹ ^ n) (H.G.edgeRev d₁.1) = H.G.edgeRev d₂.1 := by
    rw [inv_pow, Perm.inv_def, Equiv.symm_apply_eq]; exact hn.symm
  have h1 : mkE (H.G.edgeRev d₁.1) hout₁ = (true, d₁) := by
    dsimp only [mkE]; exact Prod.ext rfl (Subtype.ext (H.G.edgeRev_apply_apply d₁.1))
  have hwm₂ : H.G.faceOf ((H.G.facePerm⁻¹ ^ n) (H.G.edgeRev d₁.1)) = H.outerFace := by
    rw [hn_inv]; exact hout₂
  have h2 : mkE ((H.G.facePerm⁻¹ ^ n) (H.G.edgeRev d₁.1)) hwm₂ = (true, d₂) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change H.G.edgeRev ((H.G.facePerm⁻¹ ^ n) (H.G.edgeRev d₁.1)) = d₂.1
    rw [hn_inv, H.G.edgeRev_apply_apply]
  rw [← h1, ← h2]
  exact hwalk n (H.G.edgeRev d₁.1) hout₁ hwm₂

theorem toCombinatorialDessin_props :
    (∀ p : (doubleRibbonGraph H.G H.outerFace).D,
      ((doubleRibbonGraph H.G H.outerFace).edgeRev (doubleConjD H.G H.outerFace p)).1 = !p.1) ∧
    (∀ p : (doubleRibbonGraph H.G H.outerFace).D,
      doubleConjD H.G H.outerFace p = p ↔
        ((doubleRibbonGraph H.G H.outerFace).edgeRev p).1 ≠ p.1) ∧
    (∃ d : (doubleRibbonGraph H.G H.outerFace).D,
      doubleConjD H.G H.outerFace d = d ∧ d.1 = true) ∧
    (doubleRibbonGraph H.G H.outerFace).IsFaceConsistent
      (fun p ↦ if p.1 then H.isFwd p.2.1 else !H.isFwd p.2.1) ∧
    (∀ p : (doubleRibbonGraph H.G H.outerFace).D,
      (if (doubleConjD H.G H.outerFace p).1 then
        H.isFwd (doubleConjD H.G H.outerFace p).2.1
      else !H.isFwd (doubleConjD H.G H.outerFace p).2.1) =
      if p.1 then H.isFwd p.2.1 else !H.isFwd p.2.1) ∧
    (∀ p : (doubleRibbonGraph H.G H.outerFace).D,
      H.edgeType ((doubleRibbonGraph H.G H.outerFace).edgeRev p).2.1 = H.edgeType p.2.1) ∧
    (∀ p : (doubleRibbonGraph H.G H.outerFace).D,
      H.edgeType (doubleConjD H.G H.outerFace p).2.1 = H.edgeType p.2.1) ∧
    (∀ (p : (doubleRibbonGraph H.G H.outerFace).D) (L : DessinLabel),
      H.label (doubleBaseVertex H.G H.outerFace p) = some L →
      H.edgeType p.2.1 = L.outEdgeType (if p.1 then H.isFwd p.2.1 else !H.isFwd p.2.1)) ∧
    (∀ p : (doubleRibbonGraph H.G H.outerFace).D,
      H.label (doubleBaseVertex H.G H.outerFace p) = none →
      H.edgeType ((doubleRibbonGraph H.G H.outerFace).rot p).2.1 = H.edgeType p.2.1) ∧
    (∀ f : (doubleRibbonGraph H.G H.outerFace).Face,
      ∃ p : (doubleRibbonGraph H.G H.outerFace).D,
        (doubleRibbonGraph H.G H.outerFace).faceOf p = f ∧
        H.label (doubleBaseVertex H.G H.outerFace p) ≠ none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, d⟩
    change (doubleEdgeRev H.G H.outerFace (doubleConjD H.G H.outerFace (b, d))).1 = !b
    by_cases h : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace
    · rw [doubleConjD_of_eq H.G H.outerFace h, doubleEdgeRev_of_eq H.G H.outerFace h]
    · have h' : H.G.faceOf (H.G.edgeRev (H.G.edgeRev d.1)) ≠ H.outerFace := by
        rw [H.G.edgeRev_apply_apply]; exact d.2
      rw [doubleConjD_of_ne H.G H.outerFace h, doubleEdgeRev_of_ne H.G H.outerFace h']
  · rintro ⟨b, d⟩
    change doubleConjD H.G H.outerFace (b, d) = (b, d) ↔
      (doubleEdgeRev H.G H.outerFace (b, d)).1 ≠ b
    by_cases h : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace
    · rw [doubleConjD_of_eq H.G H.outerFace h, doubleEdgeRev_of_eq H.G H.outerFace h]
      cases b <;> simp
    · rw [doubleConjD_of_ne H.G H.outerFace h, doubleEdgeRev_of_ne H.G H.outerFace h]
      cases b <;> simp
  · obtain ⟨w₀, hw₀⟩ := H.G.faceOf_surjective H.outerFace
    refine ⟨(true, ⟨H.G.edgeRev w₀, H.outerFace_edgeRev_ne w₀ hw₀⟩), ?_, rfl⟩
    exact doubleConjD_of_eq H.G H.outerFace (by rw [H.G.edgeRev_apply_apply]; exact hw₀)
  · refine ⟨fun ⟨b, d⟩ ↦ ?_, fun ⟨b, d⟩ ↦ ?_⟩
    · let g (q : Bool × InnerDart H.G H.outerFace) : Bool :=
        if q.1 then H.isFwd q.2.1 else !H.isFwd q.2.1
      change g (doubleEdgeRev H.G H.outerFace (b, d)) = !(g (b, d))
      by_cases h : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace
      · rw [doubleEdgeRev_of_eq H.G H.outerFace h]; cases b <;> simp [g]
      · rw [doubleEdgeRev_of_ne H.G H.outerFace h]
        cases b <;> simp [g, H.innerFaceConsistent_isFwd.1 d.1]
    · rw [doubleRibbonGraph_facePerm]; cases b
      · change (!H.isFwd (H.G.facePerm⁻¹ d.1)) = !H.isFwd d.1
        have h := H.innerFaceConsistent_isFwd.2 (H.G.facePerm⁻¹ d.1) (by
          intro hc
          have heq : H.G.facePerm (H.G.facePerm⁻¹ d.1) = d.1 := by
            rw [Perm.inv_def, H.G.facePerm.apply_symm_apply]
          have hfo := H.G.faceOf_facePerm (H.G.facePerm⁻¹ d.1)
          rw [heq] at hfo
          exact d.2 (hfo.trans (Set.mem_singleton_iff.mp hc)))
        rw [Perm.inv_def, H.G.facePerm.apply_symm_apply] at h; exact congrArg Bool.not h.symm
      · exact H.innerFaceConsistent_isFwd.2 d.1 (by simp [d.2])
  · rintro ⟨b, d⟩
    let g (q : Bool × InnerDart H.G H.outerFace) : Bool :=
      if q.1 then H.isFwd q.2.1 else !H.isFwd q.2.1
    change g (doubleConjD H.G H.outerFace (b, d)) = g (b, d)
    by_cases h : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace
    · rw [doubleConjD_of_eq H.G H.outerFace h]
    · rw [doubleConjD_of_ne H.G H.outerFace h]
      cases b <;> simp [g, H.innerFaceConsistent_isFwd.1 d.1]
  · rintro ⟨b, d⟩
    change H.edgeType (doubleEdgeRev H.G H.outerFace (b, d)).2.1 = H.edgeType d.1
    by_cases h : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace
    · rw [doubleEdgeRev_of_eq H.G H.outerFace h]
    · rw [doubleEdgeRev_of_ne H.G H.outerFace h]; exact H.edgeType_edgeRev d.1
  · rintro ⟨b, d⟩
    change H.edgeType (doubleConjD H.G H.outerFace (b, d)).2.1 = H.edgeType d.1
    by_cases h : H.G.faceOf (H.G.edgeRev d.1) = H.outerFace
    · rw [doubleConjD_of_eq H.G H.outerFace h]
    · rw [doubleConjD_of_ne H.G H.outerFace h]; exact H.edgeType_edgeRev d.1
  · rintro ⟨b, d⟩ L hL
    cases b
    · have h := H.edgeType_label (H.G.edgeRev d.1) L hL
      rwa [H.edgeType_edgeRev, H.innerFaceConsistent_isFwd.1 d.1] at h
    · exact H.edgeType_label d.1 L hL
  · rintro ⟨b, d⟩ hL
    change H.edgeType (doubleEdgeRev H.G H.outerFace
      ((doubleFacePerm H.G H.outerFace)⁻¹ (b, d))).2.1 = H.edgeType d.1
    cases b
    · change H.edgeType
          (doubleEdgeRev H.G H.outerFace (false, innerFacePerm H.G H.outerFace d)).2.1 =
        H.edgeType d.1
      have hrot_eq : H.G.rot (innerFacePerm H.G H.outerFace d).1 = H.G.edgeRev d.1 := by
        change H.G.rot (H.G.facePerm d.1) = _
        rw [H.G.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, Perm.inv_def,
          H.G.rot.apply_symm_apply]
      have hunl := H.edgeType_unlabeled (innerFacePerm H.G H.outerFace d).1
        ((congrArg H.label (vertexOf_facePerm_M H.G d.1)).trans hL)
        (innerFacePerm H.G H.outerFace d).2
      rw [hrot_eq, H.edgeType_edgeRev] at hunl
      by_cases h : H.G.faceOf (H.G.edgeRev (innerFacePerm H.G H.outerFace d).1) = H.outerFace
      · rw [doubleEdgeRev_of_eq H.G H.outerFace h]; exact hunl.symm
      · rw [doubleEdgeRev_of_ne H.G H.outerFace h]; exact (H.edgeType_edgeRev _).trans hunl.symm
    · change H.edgeType (doubleEdgeRev H.G H.outerFace
        (true, (innerFacePerm H.G H.outerFace)⁻¹ d)).2.1 = H.edgeType d.1
      have hval : ((innerFacePerm H.G H.outerFace)⁻¹ d).1 = H.G.edgeRev (H.G.rot d.1) :=
        facePerm_inv_M H.G d.1
      have hunl := H.edgeType_unlabeled d.1 hL d.2
      by_cases h :
          H.G.faceOf (H.G.edgeRev ((innerFacePerm H.G H.outerFace)⁻¹ d).1) = H.outerFace
      · rw [doubleEdgeRev_of_eq H.G H.outerFace h]; dsimp only
        rw [hval, H.edgeType_edgeRev]; exact hunl
      · rw [doubleEdgeRev_of_ne H.G H.outerFace h]; dsimp only
        rw [hval, H.G.edgeRev_apply_apply]; exact hunl
  · intro f
    obtain ⟨⟨b, d⟩, rfl⟩ := (doubleRibbonGraph H.G H.outerFace).faceOf_surjective f
    obtain ⟨u, huf, hul⟩ := H.inner_face_has_labeled (H.G.faceOf d.1) d.2
    obtain ⟨k, hk⟩ := H.G.faceOf_eq_faceOf_iff.mp huf.symm
    cases b
    · let x : InnerDart H.G H.outerFace := ⟨H.G.facePerm⁻¹ u, by
        have hs := H.G.faceOf_facePerm (H.G.facePerm⁻¹ u)
        rw [Perm.inv_def, H.G.facePerm.apply_symm_apply] at hs
        exact hs.symm.trans_ne (huf.trans_ne d.2)⟩
      have hsc : (doubleFacePerm H.G H.outerFace).SameCycle (false, d) (false, x) := by
        refine ⟨-(k - 1), ?_⟩
        have hp := doubleFacePerm_zpow_fst H.G H.outerFace false d (k - 1)
        simp only [Bool.false_eq_true, ↓reduceIte] at hp; rw [hp]
        refine Prod.ext rfl (Subtype.ext ?_)
        change ((innerFacePerm H.G H.outerFace ^ (k - 1)) d).1 = H.G.facePerm⁻¹ u
        rw [semiconj_zpow (g := Subtype.val) (fun _ ↦ rfl) (k - 1) d, sub_eq_add_neg,
          add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, hk]
      refine ⟨(false, x), (doubleRibbonGraph H.G H.outerFace).faceOf_eq_faceOf_iff.mpr
        (by rw [doubleRibbonGraph_facePerm]; exact hsc.symm), ?_⟩
      change H.label (H.G.vertexOf (H.G.edgeRev x.1)) ≠ none
      have hvx : H.G.vertexOf (H.G.edgeRev x.1) = H.G.vertexOf u := by
        have h1 : H.G.facePerm x.1 = u := by
          dsimp only [x]; rw [Perm.inv_def, H.G.facePerm.apply_symm_apply]
        rw [← vertexOf_facePerm_M, h1]
      rwa [hvx]
    · refine ⟨(true, ⟨u, huf.trans_ne d.2⟩),
        (doubleRibbonGraph H.G H.outerFace).faceOf_eq_faceOf_iff.mpr ?_, hul⟩
      rw [doubleRibbonGraph_facePerm]
      refine SameCycle.symm ⟨k, ?_⟩
      have hp := doubleFacePerm_zpow_fst H.G H.outerFace true d k
      simp only [↓reduceIte] at hp
      change (doubleFacePerm H.G H.outerFace ^ k) (true, d) = (true, ⟨u, huf.trans_ne d.2⟩)
      rw [hp]
      exact Prod.ext rfl (Subtype.ext
        ((semiconj_zpow (g := Subtype.val) (fun _ ↦ rfl) k d).trans hk))

/-- Schwarz reflection turning an upper half-disk dessin `H` into a full conjugation-symmetric
`CombinatorialDessin`. -/
@[expose] def toCombinatorialDessin : CombinatorialDessin.{u} where
  G := doubleRibbonGraph H.G H.outerFace
  isPlanar := H.toCombinatorialDessin_isPlanar
  conjD := doubleConjD H.G H.outerFace
  conjD_involutive := doubleConjD_involutive H.G H.outerFace
  conjD_edgeRev := doubleConjD_edgeRev H.G H.outerFace
  conjD_rot := doubleConjD_rot H.G H.outerFace
  inUpper := Prod.fst
  inUpper_facePerm := fun ⟨b, _⟩ ↦ by rw [doubleRibbonGraph_facePerm]; cases b <;> rfl
  inUpper_edgeRev_conjD := H.toCombinatorialDessin_props.1
  real_dart_iff := H.toCombinatorialDessin_props.2.1
  realEast_nonempty := H.toCombinatorialDessin_props.2.2.1
  realCircle := H.toCombinatorialDessin_realCircle
  isFwd := fun p ↦ if p.1 then H.isFwd p.2.1 else !H.isFwd p.2.1
  faceConsistent_isFwd := H.toCombinatorialDessin_props.2.2.2.1
  conjD_isFwd := H.toCombinatorialDessin_props.2.2.2.2.1
  label := Quotient.lift (fun p ↦ H.label (doubleBaseVertex H.G H.outerFace p))
    fun _ _ hsc ↦ congrArg H.label (eq_of_sameCycle (doubleBaseVertex_rot H.G H.outerFace) hsc)
  conjD_label := fun p ↦ congrArg H.label (doubleBaseVertex_conjD H.G H.outerFace p)
  edgeType := fun p ↦ H.edgeType p.2.1
  edgeType_edgeRev := H.toCombinatorialDessin_props.2.2.2.2.2.1
  edgeType_conjD := H.toCombinatorialDessin_props.2.2.2.2.2.2.1
  edgeType_label := fun p L hL ↦ H.toCombinatorialDessin_props.2.2.2.2.2.2.2.1 p L hL
  edgeType_unlabeled := fun p hL ↦ H.toCombinatorialDessin_props.2.2.2.2.2.2.2.2.1 p hL
  face_has_labeled := H.toCombinatorialDessin_props.2.2.2.2.2.2.2.2.2

@[simp] theorem toCombinatorialDessin_G :
    H.toCombinatorialDessin.G = doubleRibbonGraph H.G H.outerFace := rfl

@[simp] theorem toCombinatorialDessin_conjD :
    H.toCombinatorialDessin.conjD = doubleConjD H.G H.outerFace := rfl

@[simp] theorem toCombinatorialDessin_inUpper (p : Bool × InnerDart H.G H.outerFace) :
    H.toCombinatorialDessin.inUpper p = p.1 := rfl

theorem toCombinatorialDessin_label_vertexOf (p : Bool × InnerDart H.G H.outerFace) :
    H.toCombinatorialDessin.label (H.toCombinatorialDessin.G.vertexOf p) =
      H.label (doubleBaseVertex H.G H.outerFace p) := rfl

theorem toCombinatorialDessin_isFwd (p : Bool × InnerDart H.G H.outerFace) :
    H.toCombinatorialDessin.isFwd p = if p.1 then H.isFwd p.2.1 else !H.isFwd p.2.1 := rfl

theorem toCombinatorialDessin_edgeType (p : Bool × InnerDart H.G H.outerFace) :
    H.toCombinatorialDessin.edgeType p = H.edgeType p.2.1 := rfl

end HalfDessin

end Papers.arxiv_2409_01651
