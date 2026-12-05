module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Gruszczyński, Zhiguang Zhao, "Hybrid
   logic for strict betweenness", arXiv:2410.20837 (v1), https://arxiv.org/abs/2410.20837v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Papers.arxiv_2410_20837.HybridSyntax

/-!
# Polyadic Frame Constructions, Generated Subframes, and Ultrafilter Extensions

This module formalizes truth-preserving constructions on polyadic Kripke frames and hybrid models
for `arXiv:2410.20837v1` (Section 4.1), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `IsBoundedMorphism`: bounded morphisms ($p$-morphisms) for arbitrary modal similarity types,
  specialized to ternary betweenness frames (`Frame.ofBetweenness`) and binary frames
  (`Frame.ofBinaryRel`).
- `disjUnionFrame`, `disjUnionPair`: indexed and binary disjoint unions of polyadic frames.
- `IsGeneratedSubcarrier`, `generatedSubcarrier`, `IsGeneratedSubframe`, `IsGeneratedSubmodel`:
  generated subframes and hybrid generated submodels, together with preservation of
  $\mathcal{H}_\tau(@)$-satisfaction and validity (`lem:g-submodels-for-H-at`,
  `lem:g-subframe:for:H:at`).
- `mOp`, `Frame.ultrafilterExtension`, `IsUltrafilterMorphicImage`: modal preimage operators,
  polyadic ultrafilter extensions, and ultrafilter bounded morphic images, together with reflection
  of $\mathcal{L}_\tau$-validity and preservation of $\mathcal{H}_\tau(@, \mathsf{E})$-validity
  (`lem:ultra:image:HE`).
-/

public section

namespace Papers.arxiv_2410_20837

universe u v v' w w' w₁ w₂

section MorphismsDisjointUnionsAndSubframes

/-- A bounded morphism ($p$-morphism) between polyadic Kripke frames of similarity type `τ`. -/
structure IsBoundedMorphism {τ : SimilarityType.{u}} (F : Frame.{u, w₁} τ)
    (G : Frame.{u, w₂} τ) (f : F.World → G.World) : Prop where
  forth : ∀ (Δ : τ.Op) (w : F.World) (xs : Fin (τ.arity Δ) → F.World),
    F.rel Δ w xs → G.rel Δ (f w) (f ∘ xs)
  back : ∀ (Δ : τ.Op) (w : F.World) (ys : Fin (τ.arity Δ) → G.World),
    G.rel Δ (f w) ys →
      ∃ xs : Fin (τ.arity Δ) → F.World, (∀ j, f (xs j) = ys j) ∧ F.rel Δ w xs

theorem isBoundedMorphism_iff {τ : SimilarityType.{u}} (F : Frame.{u, w₁} τ)
    (G : Frame.{u, w₂} τ) (f : F.World → G.World) :
    IsBoundedMorphism F G f ↔
      (∀ (Δ : τ.Op) (w : F.World) (xs : Fin (τ.arity Δ) → F.World),
        F.rel Δ w xs → G.rel Δ (f w) (f ∘ xs)) ∧
      (∀ (Δ : τ.Op) (w : F.World) (ys : Fin (τ.arity Δ) → G.World),
        G.rel Δ (f w) ys →
          ∃ xs : Fin (τ.arity Δ) → F.World, (∀ j, f (xs j) = ys j) ∧ F.rel Δ w xs) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

theorem isBoundedMorphism_id {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) :
    IsBoundedMorphism F F id := ⟨fun _ _ _ h ↦ h, fun _ _ ys h ↦ ⟨ys, fun _ ↦ rfl, h⟩⟩

theorem IsBoundedMorphism.comp {τ : SimilarityType.{u}} {F : Frame.{u, w} τ}
    {G : Frame.{u, w₁} τ} {H : Frame.{u, w₂} τ} {g : G.World → H.World} {f : F.World → G.World}
    (hg : IsBoundedMorphism G H g) (hf : IsBoundedMorphism F G f) :
    IsBoundedMorphism F H (g ∘ f) := by
  refine ⟨fun Δ w xs h ↦ hg.forth Δ (f w) (f ∘ xs) (hf.forth Δ w xs h), fun Δ w zs h ↦ ?_⟩
  obtain ⟨ys, hys, hG⟩ := hg.back Δ (f w) zs h
  obtain ⟨xs, hxs, hF⟩ := hf.back Δ w ys hG
  exact ⟨xs, fun j ↦ by simp [hys j, hxs j], hF⟩

@[simp] theorem isBoundedMorphism_ofBetweenness_iff {W₁ : Type w₁} {W₂ : Type w₂}
    [Nonempty W₁] [Nonempty W₂] (B₁ : W₁ → W₁ → W₁ → Prop) (B₂ : W₂ → W₂ → W₂ → Prop)
    (f : W₁ → W₂) :
    IsBoundedMorphism (Frame.ofBetweenness B₁) (Frame.ofBetweenness B₂) f ↔
      (∀ x y z, B₁ x y z → B₂ (f x) (f y) (f z)) ∧
      (∀ x' y z', B₂ x' (f y) z' → ∃ x z, f x = x' ∧ f z = z' ∧ B₁ x y z) := by
  constructor
  · intro hf
    refine ⟨fun x y z h ↦ hf.forth PUnit.unit y (fun j ↦ if j = 0 then x else z) h,
      fun x' y z' h ↦ ?_⟩
    obtain ⟨xs, hxs, hB₁⟩ := hf.back PUnit.unit y (fun j ↦ if j = 0 then x' else z') h
    exact ⟨xs 0, xs 1, hxs 0, hxs 1, hB₁⟩
  · rintro ⟨hforth, hback⟩
    refine ⟨fun Δ w xs h ↦ ?_, fun Δ w ys h ↦ ?_⟩
    · obtain ⟨⟩ := Δ; exact hforth (xs 0) w (xs 1) h
    · obtain ⟨⟩ := Δ
      obtain ⟨x, z, hx, hz, hB₁⟩ := hback (ys 0) w (ys 1) h
      refine ⟨fun j ↦ if j = 0 then x else z, fun j ↦ ?_, hB₁⟩
      rcases j with ⟨_ | _ | _, hj⟩
      · simpa using hx
      · simpa using hz
      · dsimp at hj; omega

@[simp] theorem isBoundedMorphism_ofBinaryRel_iff {W₁ : Type w₁} {W₂ : Type w₂}
    [Nonempty W₁] [Nonempty W₂] (R₁ : W₁ → W₁ → Prop) (R₂ : W₂ → W₂ → Prop) (f : W₁ → W₂) :
    IsBoundedMorphism (Frame.ofBinaryRel R₁) (Frame.ofBinaryRel R₂) f ↔
      (∀ x y, R₁ x y → R₂ (f x) (f y)) ∧
      (∀ x y', R₂ (f x) y' → ∃ y, f y = y' ∧ R₁ x y) := by
  constructor
  · intro hf
    refine ⟨fun x y h ↦ hf.forth PUnit.unit x (fun _ ↦ y) h, fun x y' h ↦ ?_⟩
    obtain ⟨xs, hxs, hR₁⟩ := hf.back PUnit.unit x (fun _ ↦ y') h
    exact ⟨xs 0, hxs 0, hR₁⟩
  · rintro ⟨hforth, hback⟩
    refine ⟨fun Δ w xs h ↦ ?_, fun Δ w ys h ↦ ?_⟩
    · obtain ⟨⟩ := Δ; exact hforth w (xs 0) h
    · obtain ⟨⟩ := Δ
      obtain ⟨y, hy, hR₁⟩ := hback w (ys 0) h
      exact ⟨fun _ ↦ y, fun j ↦ by rw [Fin.eq_zero j]; exact hy, hR₁⟩

theorem IsBoundedMorphism.satisfies_iff_of_isModalOnly {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {F : Frame.{u, w₁} τ} {G : Frame.{u, w₂} τ}
    {f : F.World → G.World} (hf : IsBoundedMorphism F G f) {VF : Valuation F P Ω}
    {VG : Valuation G P Ω} (hval : ∀ p, VF.propVal p = f ⁻¹' VG.propVal p)
    {φ : PolyFormula τ P Ω} (hmod : φ.IsModalOnly) (w : F.World) :
    PolyFormula.Satisfies ⟨F, VF⟩ w φ ↔ PolyFormula.Satisfies ⟨G, VG⟩ (f w) φ := by
  induction φ generalizing w with
  | top => simp
  | var p => simp [hval p]
  | nom | «at» | ex => simp at hmod
  | neg _ ih => simp [ih (PolyFormula.isModalOnly_neg.mp hmod) w]
  | and _ _ ih₁ ih₂ =>
      obtain ⟨hm₁, hm₂⟩ := PolyFormula.isModalOnly_and.mp hmod
      simp [ih₁ hm₁ w, ih₂ hm₂ w]
  | modal Δ _ ih =>
      have hm := PolyFormula.isModalOnly_modal.mp hmod
      simp only [PolyFormula.satisfies_modal]
      refine ⟨fun ⟨xs, hrel, hxs⟩ ↦
          ⟨f ∘ xs, hf.forth Δ w xs hrel, fun j ↦ (ih j (hm j) (xs j)).1 (hxs j)⟩,
        fun ⟨ys, hrel, hys⟩ ↦ ?_⟩
      obtain ⟨xs, hxs, hF⟩ := hf.back Δ w ys hrel
      exact ⟨xs, hF, fun j ↦ (ih j (hm j) (xs j)).2 (by simpa [hxs j] using hys j)⟩

theorem IsBoundedMorphism.validOnFrame_of_surjective {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {F : Frame.{u, w₁} τ} {G : Frame.{u, w₂} τ}
    {f : F.World → G.World} (hf : IsBoundedMorphism F G f) (hsurj : Function.Surjective f)
    {φ : PolyFormula τ P Ω} (hmod : φ.IsModalOnly) (hF : ValidOnFrame F φ) :
    ValidOnFrame G φ := by
  rw [validOnFrame_iff] at hF ⊢
  intro VG v
  obtain ⟨w, rfl⟩ := hsurj v
  exact (hf.satisfies_iff_of_isModalOnly (VG.preimage_propVal f) hmod w).1 (hF (VG.preimage f) w)

/-- Indexed disjoint union of polyadic Kripke frames. -/
@[expose, reducible] def disjUnionFrame {τ : SimilarityType.{u}} {ι : Type w'} [Nonempty ι]
    (Fs : ι → Frame.{u, w} τ) : Frame.{u, max w' w} τ where
  World := Σ i, (Fs i).World
  nonempty := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  relSet Δ := {p | ∃ xs : Fin (τ.arity Δ) → (Fs p.1.1).World,
    (Fs p.1.1).rel Δ p.1.2 xs ∧ ∀ j, p.2 j = ⟨p.1.1, xs j⟩}

@[simp] theorem disjUnionFrame_rel {τ : SimilarityType.{u}} {ι : Type w'} [Nonempty ι]
    (Fs : ι → Frame.{u, w} τ) (Δ : τ.Op) (w : Σ i, (Fs i).World)
    (args : Fin (τ.arity Δ) → Σ i, (Fs i).World) :
    (disjUnionFrame Fs).rel Δ w args ↔
      ∃ xs : Fin (τ.arity Δ) → (Fs w.1).World,
        (Fs w.1).rel Δ w.2 xs ∧ ∀ j, args j = ⟨w.1, xs j⟩ := by rfl

theorem isBoundedMorphism_sigmaMk {τ : SimilarityType.{u}} {ι : Type w'} [Nonempty ι]
    (Fs : ι → Frame.{u, w} τ) (i : ι) :
    IsBoundedMorphism (Fs i) (disjUnionFrame Fs) (fun x ↦ ⟨i, x⟩) :=
  ⟨fun _ _ xs h ↦ ⟨xs, h, fun _ ↦ rfl⟩,
    fun _ _ _ ⟨xs, hrel, hys⟩ ↦ ⟨xs, fun j ↦ (hys j).symm, hrel⟩⟩

theorem validOnFrame_disjUnionFrame_iff {τ : SimilarityType.{u}} {ι : Type w'} [Nonempty ι]
    {P : Type v} {Ω : Type v'} (Fs : ι → Frame.{u, w} τ) {φ : PolyFormula τ P Ω}
    (hmod : φ.IsModalOnly) :
    ValidOnFrame (disjUnionFrame Fs) φ ↔ ∀ i, ValidOnFrame (Fs i) φ := by
  constructor
  · intro h i
    rw [validOnFrame_iff] at h ⊢
    intro Vi u
    let V : Valuation (disjUnionFrame Fs) P Ω :=
      ⟨fun p ↦ {w | ∃ x ∈ Vi.propVal p, w = ⟨i, x⟩}, fun _ ↦ ⟨i, Classical.arbitrary _⟩⟩
    have hval : ∀ p, Vi.propVal p = (fun x ↦ (⟨i, x⟩ : (disjUnionFrame Fs).World)) ⁻¹'
        V.propVal p := fun p ↦ by
      ext x; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by cases hyx; exact hy⟩
    exact ((isBoundedMorphism_sigmaMk Fs i).satisfies_iff_of_isModalOnly hval hmod u).2
      (h V ⟨i, u⟩)
  · intro h
    rw [validOnFrame_iff]
    intro V ⟨i, u⟩
    exact ((isBoundedMorphism_sigmaMk Fs i).satisfies_iff_of_isModalOnly
      (V.preimage_propVal (fun x ↦ (⟨i, x⟩ : (disjUnionFrame Fs).World))) hmod u).1
        (validOnFrame_iff.mp (h i) (V.preimage (fun x ↦ (⟨i, x⟩ : (disjUnionFrame Fs).World))) u)

/-- Binary disjoint union of two polyadic Kripke frames on `Sum`. -/
@[expose, reducible] def disjUnionPair {τ : SimilarityType.{u}} (F₁ : Frame.{u, w₁} τ)
    (F₂ : Frame.{u, w₂} τ) : Frame.{u, max w₁ w₂} τ where
  World := F₁.World ⊕ F₂.World
  nonempty := ⟨Sum.inl (Classical.arbitrary F₁.World)⟩
  relSet Δ := {p | match p.1 with
    | .inl u => ∃ xs : Fin (τ.arity Δ) → F₁.World, F₁.rel Δ u xs ∧ ∀ j, p.2 j = .inl (xs j)
    | .inr v => ∃ xs : Fin (τ.arity Δ) → F₂.World, F₂.rel Δ v xs ∧ ∀ j, p.2 j = .inr (xs j)}

@[simp] theorem disjUnionPair_rel_inl {τ : SimilarityType.{u}} (F₁ : Frame.{u, w₁} τ)
    (F₂ : Frame.{u, w₂} τ) (Δ : τ.Op) (u : F₁.World)
    (args : Fin (τ.arity Δ) → F₁.World ⊕ F₂.World) :
    (disjUnionPair F₁ F₂).rel Δ (.inl u) args ↔
      ∃ xs : Fin (τ.arity Δ) → F₁.World, F₁.rel Δ u xs ∧ ∀ j, args j = .inl (xs j) := by rfl

@[simp] theorem disjUnionPair_rel_inr {τ : SimilarityType.{u}} (F₁ : Frame.{u, w₁} τ)
    (F₂ : Frame.{u, w₂} τ) (Δ : τ.Op) (v : F₂.World)
    (args : Fin (τ.arity Δ) → F₁.World ⊕ F₂.World) :
    (disjUnionPair F₁ F₂).rel Δ (.inr v) args ↔
      ∃ xs : Fin (τ.arity Δ) → F₂.World, F₂.rel Δ v xs ∧ ∀ j, args j = .inr (xs j) := by rfl

theorem isBoundedMorphism_inl {τ : SimilarityType.{u}} (F₁ : Frame.{u, w₁} τ)
    (F₂ : Frame.{u, w₂} τ) : IsBoundedMorphism F₁ (disjUnionPair F₁ F₂) Sum.inl :=
  ⟨fun _ _ xs h ↦ ⟨xs, h, fun _ ↦ rfl⟩,
    fun _ _ _ ⟨xs, hrel, hys⟩ ↦ ⟨xs, fun j ↦ (hys j).symm, hrel⟩⟩

theorem isBoundedMorphism_inr {τ : SimilarityType.{u}} (F₁ : Frame.{u, w₁} τ)
    (F₂ : Frame.{u, w₂} τ) : IsBoundedMorphism F₂ (disjUnionPair F₁ F₂) Sum.inr :=
  ⟨fun _ _ xs h ↦ ⟨xs, h, fun _ ↦ rfl⟩,
    fun _ _ _ ⟨xs, hrel, hys⟩ ↦ ⟨xs, fun j ↦ (hys j).symm, hrel⟩⟩

theorem validOnFrame_disjUnionPair_iff {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (F₁ : Frame.{u, w₁} τ) (F₂ : Frame.{u, w₂} τ) {φ : PolyFormula τ P Ω}
    (hmod : φ.IsModalOnly) :
    ValidOnFrame (disjUnionPair F₁ F₂) φ ↔ ValidOnFrame F₁ φ ∧ ValidOnFrame F₂ φ := by
  simp only [validOnFrame_iff]
  constructor
  · intro h; refine ⟨fun V₁ u ↦ ?_, fun V₂ v ↦ ?_⟩
    · let V : Valuation (disjUnionPair F₁ F₂) P Ω :=
        ⟨fun p ↦ Sum.inl '' V₁.propVal p, fun _ ↦ .inl (Classical.arbitrary _)⟩
      have hval : ∀ p, V₁.propVal p = Sum.inl ⁻¹' V.propVal p := fun p ↦ by
        ext x; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Sum.inl.inj hyx ▸ hy⟩
      exact ((isBoundedMorphism_inl F₁ F₂).satisfies_iff_of_isModalOnly hval hmod u).2
        (h V (.inl u))
    · let V : Valuation (disjUnionPair F₁ F₂) P Ω :=
        ⟨fun p ↦ Sum.inr '' V₂.propVal p, fun _ ↦ .inl (Classical.arbitrary _)⟩
      have hval : ∀ p, V₂.propVal p = Sum.inr ⁻¹' V.propVal p := fun p ↦ by
        ext x; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Sum.inr.inj hyx ▸ hy⟩
      exact ((isBoundedMorphism_inr F₁ F₂).satisfies_iff_of_isModalOnly hval hmod v).2
        (h V (.inr v))
  · rintro ⟨h₁, h₂⟩ V (u | v)
    · exact ((isBoundedMorphism_inl F₁ F₂).satisfies_iff_of_isModalOnly
        (V.preimage_propVal Sum.inl) hmod u).1 (h₁ (V.preimage Sum.inl) u)
    · exact ((isBoundedMorphism_inr F₁ F₂).satisfies_iff_of_isModalOnly
        (V.preimage_propVal Sum.inr) hmod v).1 (h₂ (V.preimage Sum.inr) v)

/-- Predicate stating that a nonempty subset `W'` is closed under all transitions of `F`. -/
structure IsGeneratedSubcarrier {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (W' : Set F.World) : Prop where
  nonempty : W'.Nonempty
  closed : ∀ (Δ : τ.Op) (w : F.World) (xs : Fin (τ.arity Δ) → F.World),
    w ∈ W' → F.rel Δ w xs → ∀ j, xs j ∈ W'

/-- Restrict a frame `F` to a nonempty subset `W'` of its worlds. -/
@[expose, reducible] def Frame.induce {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (W' : Set F.World) (hW' : W'.Nonempty) : Frame.{u, w} τ where
  World := W'
  nonempty := hW'.to_subtype
  relSet Δ := {p | F.rel Δ p.1.1 (fun j ↦ (p.2 j).1)}

@[simp] theorem Frame.induce_rel {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (W' : Set F.World) (hW' : W'.Nonempty) (Δ : τ.Op) (w : W')
    (xs : Fin (τ.arity Δ) → W') :
    (F.induce W' hW').rel Δ w xs ↔ F.rel Δ w.1 (fun j ↦ (xs j).1) := by rfl

theorem IsGeneratedSubcarrier.isBoundedMorphism_val {τ : SimilarityType.{u}}
    {F : Frame.{u, w} τ} {W' : Set F.World} (hgen : IsGeneratedSubcarrier F W') :
    IsBoundedMorphism (F.induce W' hgen.nonempty) F Subtype.val :=
  ⟨fun _ _ _ h ↦ h, fun Δ w ys h ↦ ⟨fun j ↦ ⟨ys j, hgen.closed Δ w.1 ys w.2 h j⟩,
    fun _ ↦ rfl, h⟩⟩

/-- Single-step reachability in a polyadic frame `F`. -/
def OneStep {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (u v : F.World) : Prop :=
  ∃ (Δ : τ.Op) (xs : Fin (τ.arity Δ) → F.World) (k : Fin (τ.arity Δ)), F.rel Δ u xs ∧ xs k = v
theorem oneStep_def {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (u v : F.World) :
    OneStep F u v = ∃ (Δ : τ.Op) (xs : Fin (τ.arity Δ) → F.World) (k : Fin (τ.arity Δ)),
      F.rel Δ u xs ∧ xs k = v := by rfl

/-- The least generated subworld set of `F` containing `X`. -/
def generatedSubcarrier {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (X : Set F.World) :
    Set F.World :=
  {v : F.World | ∃ x ∈ X, Relation.ReflTransGen (OneStep F) x v}
theorem generatedSubcarrier_def {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (X : Set F.World) :
    generatedSubcarrier F X = {v : F.World | ∃ x ∈ X, Relation.ReflTransGen (OneStep F) x v} :=
  by rfl
@[simp, grind =] theorem mem_generatedSubcarrier_iff {τ : SimilarityType.{u}}
    (F : Frame.{u, w} τ) (X : Set F.World) (v : F.World) :
    v ∈ generatedSubcarrier F X ↔ ∃ x ∈ X, Relation.ReflTransGen (OneStep F) x v := by rfl

theorem subset_generatedSubcarrier {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (X : Set F.World) : X ⊆ generatedSubcarrier F X :=
  fun x hx ↦ ⟨x, hx, Relation.ReflTransGen.refl⟩

theorem generatedSubcarrier_nonempty {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    {X : Set F.World} (hX : X.Nonempty) : (generatedSubcarrier F X).Nonempty :=
  hX.mono (subset_generatedSubcarrier F X)

theorem isGeneratedSubcarrier_generatedSubcarrier {τ : SimilarityType.{u}}
    (F : Frame.{u, w} τ) {X : Set F.World} (hX : X.Nonempty) :
    IsGeneratedSubcarrier F (generatedSubcarrier F X) :=
  ⟨generatedSubcarrier_nonempty F hX, fun Δ _ xs ⟨x, hx, hpath⟩ hrel j ↦
    ⟨x, hx, hpath.tail ⟨Δ, xs, j, hrel, rfl⟩⟩⟩

theorem generatedSubcarrier_subset_of_isGeneratedSubcarrier {τ : SimilarityType.{u}}
    {F : Frame.{u, w} τ} {X W' : Set F.World} (hgen : IsGeneratedSubcarrier F W')
    (hX : X ⊆ W') : generatedSubcarrier F X ⊆ W' := by
  rintro v ⟨x, hx, hpath⟩
  induction hpath with
  | refl => exact hX hx
  | @tail b _ _ hstep ih =>
      obtain ⟨Δ, xs, k, hrel, rfl⟩ := hstep
      exact hgen.closed Δ b xs ih hrel k

/-- Embedding witnessing that `F'` is a generated subframe of `F`. -/
structure IsGeneratedSubframeEmb {τ : SimilarityType.{u}} (F' : Frame.{u, w₁} τ)
    (F : Frame.{u, w₂} τ) (emb : F'.World → F.World) : Prop where
  inj : Function.Injective emb
  isBoundedMorphism : IsBoundedMorphism F' F emb

/-- `F'` is a generated subframe of `F` (up to isomorphism). -/
def IsGeneratedSubframe {τ : SimilarityType.{u}} (F' : Frame.{u, w₁} τ)
    (F : Frame.{u, w₂} τ) : Prop :=
  ∃ emb : F'.World → F.World, IsGeneratedSubframeEmb F' F emb
theorem isGeneratedSubframe_def {τ : SimilarityType.{u}} (F' : Frame.{u, w₁} τ)
    (F : Frame.{u, w₂} τ) :
    IsGeneratedSubframe F' F = ∃ emb : F'.World → F.World, IsGeneratedSubframeEmb F' F emb := by
  rfl

theorem IsGeneratedSubframe.refl {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) :
    IsGeneratedSubframe F F := ⟨id, Function.injective_id, isBoundedMorphism_id F⟩

theorem IsGeneratedSubframe.trans {τ : SimilarityType.{u}} {F₁ : Frame.{u, w} τ}
    {F₂ : Frame.{u, w₁} τ} {F₃ : Frame.{u, w₂} τ}
    (h₁₂ : IsGeneratedSubframe F₁ F₂) (h₂₃ : IsGeneratedSubframe F₂ F₃) :
    IsGeneratedSubframe F₁ F₃ := by
  obtain ⟨e₁, he₁⟩ := h₁₂; obtain ⟨e₂, he₂⟩ := h₂₃
  exact ⟨e₂ ∘ e₁, he₂.inj.comp he₁.inj, he₂.isBoundedMorphism.comp he₁.isBoundedMorphism⟩

theorem IsGeneratedSubcarrier.isGeneratedSubframe_induce {τ : SimilarityType.{u}}
    {F : Frame.{u, w} τ} {W' : Set F.World} (hgen : IsGeneratedSubcarrier F W') :
    IsGeneratedSubframe (F.induce W' hgen.nonempty) F :=
  ⟨Subtype.val, Subtype.val_injective, hgen.isBoundedMorphism_val⟩

/-- Embedding witnessing that `M'` is a hybrid generated submodel of `M`. -/
structure IsGeneratedSubmodelEmb {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (M' : Model.{u, v, v', w₁} τ P Ω) (M : Model.{u, v, v', w₂} τ P Ω)
    (emb : M'.frame.World → M.frame.World) : Prop where
  inj : Function.Injective emb
  isBoundedMorphism : IsBoundedMorphism M'.frame M.frame emb
  prop_compat : ∀ p : P, M'.val.propVal p = emb ⁻¹' M.val.propVal p
  nom_compat : ∀ i : Ω, emb (M'.val.nomVal i) = M.val.nomVal i

/-- `M'` is a hybrid generated submodel of `M`. -/
def IsGeneratedSubmodel {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (M' : Model.{u, v, v', w₁} τ P Ω) (M : Model.{u, v, v', w₂} τ P Ω) : Prop :=
  ∃ emb : M'.frame.World → M.frame.World, IsGeneratedSubmodelEmb M' M emb
theorem isGeneratedSubmodel_def {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (M' : Model.{u, v, v', w₁} τ P Ω) (M : Model.{u, v, v', w₂} τ P Ω) :
    IsGeneratedSubmodel M' M =
      ∃ emb : M'.frame.World → M.frame.World, IsGeneratedSubmodelEmb M' M emb := by rfl

/-- (`lem:g-submodels-for-H-at`) Satisfaction of $\mathcal{H}_\tau(@)$-formulas is invariant
between a generated submodel and its ambient model. -/
theorem IsGeneratedSubmodelEmb.satisfies_iff_of_isHybridAt {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {M' : Model.{u, v, v', w₁} τ P Ω}
    {M : Model.{u, v, v', w₂} τ P Ω} {emb : M'.frame.World → M.frame.World}
    (hsub : IsGeneratedSubmodelEmb M' M emb) {φ : PolyFormula τ P Ω} (hhyb : φ.IsHybridAt)
    (w : M'.frame.World) :
    PolyFormula.Satisfies M' w φ ↔ PolyFormula.Satisfies M (emb w) φ := by
  induction φ generalizing w with
  | top => simp
  | var p => simp [hsub.prop_compat p]
  | nom i => simp only [PolyFormula.satisfies_nom, ← hsub.nom_compat i]; exact hsub.inj.eq_iff.symm
  | neg _ ih => simp [ih (PolyFormula.isHybridAt_neg.mp hhyb) w]
  | and _ _ ih₁ ih₂ =>
      obtain ⟨hh₁, hh₂⟩ := PolyFormula.isHybridAt_and.mp hhyb
      simp [ih₁ hh₁ w, ih₂ hh₂ w]
  | modal Δ _ ih =>
      have hh := PolyFormula.isHybridAt_modal.mp hhyb
      simp only [PolyFormula.satisfies_modal]
      refine ⟨fun ⟨xs, hrel, hxs⟩ ↦ ⟨emb ∘ xs, hsub.isBoundedMorphism.forth Δ w xs hrel,
          fun j ↦ (ih j (hh j) (xs j)).1 (hxs j)⟩, fun ⟨ys, hrel, hys⟩ ↦ ?_⟩
      obtain ⟨xs, hxs, hF⟩ := hsub.isBoundedMorphism.back Δ w ys hrel
      exact ⟨xs, hF, fun j ↦ (ih j (hh j) (xs j)).2 (by simpa [hxs j] using hys j)⟩
  | «at» i _ ih =>
      simp only [PolyFormula.satisfies_at, ← hsub.nom_compat i]
      exact ih (PolyFormula.isHybridAt_at.mp hhyb) (M'.val.nomVal i)
  | ex => simp at hhyb

theorem IsGeneratedSubcarrier.satisfies_induce_iff_of_isHybridAt {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {F : Frame.{u, w} τ} {W' : Set F.World}
    (hgen : IsGeneratedSubcarrier F W') {V' : Valuation (F.induce W' hgen.nonempty) P Ω}
    {V : Valuation F P Ω} (hP : ∀ p, V'.propVal p = Subtype.val ⁻¹' V.propVal p)
    (hΩ : ∀ i, (V'.nomVal i).1 = V.nomVal i) {φ : PolyFormula τ P Ω} (hhyb : φ.IsHybridAt)
    (w : W') :
    PolyFormula.Satisfies ⟨F.induce W' hgen.nonempty, V'⟩ w φ ↔
      PolyFormula.Satisfies ⟨F, V⟩ w.1 φ :=
  IsGeneratedSubmodelEmb.satisfies_iff_of_isHybridAt (M' := ⟨F.induce W' hgen.nonempty, V'⟩)
    (M := ⟨F, V⟩) ⟨Subtype.val_injective, hgen.isBoundedMorphism_val, hP, hΩ⟩ hhyb w

/-- (`lem:g-subframe:for:H:at`) $\mathcal{H}_\tau(@)$-validity is preserved under taking generated
subframes. -/
theorem IsGeneratedSubframe.validOnFrame_of_isHybridAt {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {F' : Frame.{u, w₁} τ} {F : Frame.{u, w₂} τ}
    (hsub : IsGeneratedSubframe F' F) {φ : PolyFormula τ P Ω} (hhyb : φ.IsHybridAt)
    (hF : ValidOnFrame F φ) : ValidOnFrame F' φ := by
  obtain ⟨emb, hemb⟩ := hsub
  rw [validOnFrame_iff] at hF ⊢
  intro V' s
  let V : Valuation F P Ω := ⟨fun p ↦ emb '' V'.propVal p, fun i ↦ emb (V'.nomVal i)⟩
  have hsubM : IsGeneratedSubmodelEmb ⟨F', V'⟩ ⟨F, V⟩ emb :=
    ⟨hemb.inj, hemb.isBoundedMorphism,
      fun p ↦ (Set.preimage_image_eq _ hemb.inj).symm, fun _ ↦ rfl⟩
  exact (hsubM.satisfies_iff_of_isHybridAt hhyb s).2 (hF V (emb s))

theorem IsGeneratedSubframe.validOnFrame_of_isModalOnly {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {F' : Frame.{u, w₁} τ} {F : Frame.{u, w₂} τ}
    (hsub : IsGeneratedSubframe F' F) {φ : PolyFormula τ P Ω} (hmod : φ.IsModalOnly)
    (hF : ValidOnFrame F φ) : ValidOnFrame F' φ :=
  hsub.validOnFrame_of_isHybridAt hmod.isHybridAt hF

theorem IsGeneratedSubcarrier.validOnFrame_induce_of_isHybridAt {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {F : Frame.{u, w} τ} {W' : Set F.World}
    (hgen : IsGeneratedSubcarrier F W') {φ : PolyFormula τ P Ω} (hhyb : φ.IsHybridAt)
    (hF : ValidOnFrame F φ) : ValidOnFrame (F.induce W' hgen.nonempty) φ :=
  (hgen.isGeneratedSubframe_induce).validOnFrame_of_isHybridAt hhyb hF

end MorphismsDisjointUnionsAndSubframes

section UltrafilterExtensionsAndImages

/-- The modal preimage operator $m_\Delta(X_0, \ldots, X_{k-1})$ on a polyadic frame `F`. -/
def mOp {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (Δ : τ.Op)
    (Xs : Fin (τ.arity Δ) → Set F.World) : Set F.World :=
  {w : F.World | ∃ xs : Fin (τ.arity Δ) → F.World, F.rel Δ w xs ∧ ∀ j, xs j ∈ Xs j}
theorem mOp_def {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (Δ : τ.Op)
    (Xs : Fin (τ.arity Δ) → Set F.World) :
    mOp F Δ Xs =
      {w : F.World | ∃ xs : Fin (τ.arity Δ) → F.World, F.rel Δ w xs ∧ ∀ j, xs j ∈ Xs j} := by
  rfl
@[simp, grind =] theorem mem_mOp_iff {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (Δ : τ.Op)
    (Xs : Fin (τ.arity Δ) → Set F.World) (w : F.World) :
    w ∈ mOp F Δ Xs ↔ ∃ xs : Fin (τ.arity Δ) → F.World, F.rel Δ w xs ∧ ∀ j, xs j ∈ Xs j := by rfl

theorem mOp_mono {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (Δ : τ.Op)
    {Xs Ys : Fin (τ.arity Δ) → Set F.World} (hsub : ∀ j, Xs j ⊆ Ys j) :
    mOp F Δ Xs ⊆ mOp F Δ Ys := fun _ ⟨xs, hrel, hxs⟩ ↦ ⟨xs, hrel, fun j ↦ hsub j (hxs j)⟩

/-- The ultrafilter extension $\mathfrak{ue}\mathfrak{F}$ of a polyadic frame `F`. -/
@[expose, reducible] def Frame.ultrafilterExtension {τ : SimilarityType.{u}}
    (F : Frame.{u, w} τ) : Frame.{u, w} τ where
  World := Ultrafilter F.World
  nonempty := ⟨pure (Classical.arbitrary F.World)⟩
  relSet Δ :=
    {p | ∀ Xs : Fin (τ.arity Δ) → Set F.World, (∀ j, Xs j ∈ p.2 j) → mOp F Δ Xs ∈ p.1}

@[simp] theorem Frame.ultrafilterExtension_rel {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (Δ : τ.Op) (u : Ultrafilter F.World) (us : Fin (τ.arity Δ) → Ultrafilter F.World) :
    F.ultrafilterExtension.rel Δ u us ↔
      ∀ Xs : Fin (τ.arity Δ) → Set F.World, (∀ j, Xs j ∈ us j) → mOp F Δ Xs ∈ u := by rfl

/-- Canonical lifting of a valuation `V` to the ultrafilter extension `F.ultrafilterExtension`. -/
def Valuation.ue {τ : SimilarityType.{u}} {F : Frame.{u, w} τ} {P : Type v} {Ω : Type v'}
    (V : Valuation F P Ω) : Valuation F.ultrafilterExtension P Ω where
  propVal p := {u : Ultrafilter F.World | V.propVal p ∈ u}
  nomVal i := pure (V.nomVal i)

@[simp, grind =] theorem Valuation.ue_propVal {τ : SimilarityType.{u}} {F : Frame.{u, w} τ}
    {P : Type v} {Ω : Type v'} (V : Valuation F P Ω) (p : P) :
    V.ue.propVal p = {u : Ultrafilter F.World | V.propVal p ∈ u} := by rfl
@[simp, grind =] theorem Valuation.ue_nomVal {τ : SimilarityType.{u}} {F : Frame.{u, w} τ}
    {P : Type v} {Ω : Type v'} (V : Valuation F P Ω) (i : Ω) :
    V.ue.nomVal i = pure (V.nomVal i) := by rfl

private theorem exists_ultrafilter_update_mOp {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (Δ : τ.Op) (u : Ultrafilter F.World) (ℱ : Fin (τ.arity Δ) → Filter F.World)
    (hGood : ∀ Xs : Fin (τ.arity Δ) → Set F.World, (∀ j, Xs j ∈ ℱ j) → mOp F Δ Xs ∈ u)
    (k : Fin (τ.arity Δ)) :
    ∃ uk : Ultrafilter F.World, (uk : Filter F.World) ≤ ℱ k ∧
      ∀ Xs : Fin (τ.arity Δ) → Set F.World,
        (∀ j, Xs j ∈ Function.update ℱ k (uk : Filter F.World) j) → mOp F Δ Xs ∈ u := by
  classical
  let I : Set (Set F.World) :=
    {A : Set F.World | ∃ Xs : Fin (τ.arity Δ) → Set F.World,
      (∀ j ≠ k, Xs j ∈ ℱ j) ∧ Xs k = A ∧ mOp F Δ Xs ∉ u}
  have hI_empty : ∅ ∈ I := by
    refine ⟨fun j ↦ if j = k then ∅ else Set.univ, fun j hj ↦ by simp [hj], by simp, ?_⟩
    have hm : mOp F Δ (fun j ↦ if j = k then (∅ : Set F.World) else Set.univ) = ∅ := by
      ext w; simp only [mem_mOp_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro xs _ hxs; simpa using hxs k
    rw [hm]; exact u.empty_notMem
  have hI_sub : ∀ ⦃A B : Set F.World⦄, A ⊆ B → B ∈ I → A ∈ I := by
    rintro A B hAB ⟨Xs, hXs, rfl, hnot⟩
    refine ⟨Function.update Xs k A, fun j hj ↦ by simp [hj, hXs j hj], by simp, fun hm ↦ hnot ?_⟩
    refine Filter.mem_of_superset hm (mOp_mono F Δ fun j ↦ ?_)
    by_cases hj : j = k <;> [subst hj; skip] <;> simp_all
  have hI_union : ∀ ⦃A₁ A₂ : Set F.World⦄, A₁ ∈ I → A₂ ∈ I → A₁ ∪ A₂ ∈ I := by
    rintro A₁ A₂ ⟨Xs₁, h₁, h₁k, hnot₁⟩ ⟨Xs₂, h₂, h₂k, hnot₂⟩
    refine ⟨fun j ↦ if j = k then A₁ ∪ A₂ else Xs₁ j ∩ Xs₂ j,
      fun j hj ↦ by simp only [hj, ↓reduceIte]; exact Filter.inter_mem (h₁ j hj) (h₂ j hj),
      by simp, fun hmem ↦ ?_⟩
    have hsub : mOp F Δ (fun j ↦ if j = k then A₁ ∪ A₂ else Xs₁ j ∩ Xs₂ j) ⊆
        mOp F Δ Xs₁ ∪ mOp F Δ Xs₂ := by
      rintro w ⟨xs, hrel, hxs⟩
      have hk := hxs k; simp only [↓reduceIte, Set.mem_union] at hk
      rcases hk with hk₁ | hk₂
      · left; refine ⟨xs, hrel, fun j ↦ ?_⟩
        by_cases hj : j = k
        · subst hj; simpa [h₁k] using hk₁
        · have := hxs j; simp only [hj, ↓reduceIte, Set.mem_inter_iff] at this; exact this.1
      · right; refine ⟨xs, hrel, fun j ↦ ?_⟩
        by_cases hj : j = k
        · subst hj; simpa [h₂k] using hk₂
        · have := hxs j; simp only [hj, ↓reduceIte, Set.mem_inter_iff] at this; exact this.2
    rcases Ultrafilter.union_mem_iff.mp (Filter.mem_of_superset hmem hsub) with h | h
    · exact hnot₁ h
    · exact hnot₂ h
  let G_I : Filter F.World :=
    { sets := {S : Set F.World | Sᶜ ∈ I}
      univ_sets := by simpa using hI_empty
      sets_of_superset := fun hS hSS' ↦ hI_sub (Set.compl_subset_compl.mpr hSS') hS
      inter_sets := fun h₁ h₂ ↦ by simpa [Set.compl_inter] using hI_union h₁ h₂ }
  have hNeBot : (ℱ k ⊓ G_I).NeBot := by
    rw [Filter.neBot_iff, ne_eq, Filter.inf_eq_bot_iff]
    rintro ⟨B, hB, S, hS, hBS⟩
    have hsub : B ⊆ Sᶜ := fun x hx hSx ↦ by
      have : x ∈ B ∩ S := ⟨hx, hSx⟩
      rw [hBS] at this; exact this
    obtain ⟨Xs, hXs, hXk, hnot⟩ := hI_sub hsub hS
    refine hnot (hGood Xs fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj; rwa [hXk]
    · exact hXs j hj
  obtain ⟨uk, huk⟩ := Ultrafilter.exists_le (ℱ k ⊓ G_I)
  refine ⟨uk, huk.trans inf_le_left, fun Xs hXs ↦ ?_⟩
  by_contra hnot
  have hGI : (Xs k)ᶜ ∈ G_I := by
    change (Xs k)ᶜᶜ ∈ I; rw [compl_compl]
    exact ⟨Xs, fun j hj ↦ by have := hXs j; simpa [hj] using this, rfl, hnot⟩
  have hkmem : Xs k ∈ (uk : Filter F.World) := by have := hXs k; simpa using this
  exact uk.empty_notMem (by simpa using Filter.inter_mem hkmem ((huk.trans inf_le_right) hGI))

/-- Multi-arity ultrafilter coordinate extension lemma. -/
theorem exists_ultrafilters_mOp_mem {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (Δ : τ.Op)
    (u : Ultrafilter F.World) (T : Fin (τ.arity Δ) → Set F.World) (hu : mOp F Δ T ∈ u) :
    ∃ us : Fin (τ.arity Δ) → Ultrafilter F.World,
      (∀ j, T j ∈ us j) ∧ F.ultrafilterExtension.rel Δ u us := by
  classical
  let ℱ₀ : Fin (τ.arity Δ) → Filter F.World := fun j ↦ Filter.principal (T j)
  have hGood₀ : ∀ Xs : Fin (τ.arity Δ) → Set F.World, (∀ j, Xs j ∈ ℱ₀ j) → mOp F Δ Xs ∈ u :=
    fun Xs hXs ↦ Filter.mem_of_superset hu (mOp_mono F Δ fun j ↦ Filter.mem_principal.mp (hXs j))
  have hstep : ∀ m : ℕ, m ≤ τ.arity Δ →
      ∃ ℱ : Fin (τ.arity Δ) → Filter F.World,
        (∀ Xs, (∀ j, Xs j ∈ ℱ j) → mOp F Δ Xs ∈ u) ∧ (∀ j, ℱ j ≤ ℱ₀ j) ∧
        (∀ j : Fin (τ.arity Δ), j.1 < m →
          ∃ uj : Ultrafilter F.World, (uj : Filter F.World) = ℱ j) := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨ℱ₀, hGood₀, fun _ ↦ le_rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
        intro hm
        obtain ⟨ℱ₁, hGood₁, hle₁, hult₁⟩ := ih (Nat.le_of_succ_le hm)
        let k : Fin (τ.arity Δ) := ⟨m, hm⟩
        obtain ⟨uk, huk, hGood₂⟩ := exists_ultrafilter_update_mOp F Δ u ℱ₁ hGood₁ k
        refine ⟨Function.update ℱ₁ k (uk : Filter F.World), hGood₂, fun j ↦ ?_, fun j hj ↦ ?_⟩
        · by_cases hjk : j = k
          · subst hjk; simpa using huk.trans (hle₁ k)
          · simpa [hjk] using hle₁ j
        · by_cases hjm : j.1 = m
          · have hjk : j = k := Fin.ext hjm; subst hjk; exact ⟨uk, by simp⟩
          · obtain ⟨uj, huj⟩ := hult₁ j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)
            have hjk : j ≠ k := fun h ↦ hjm (congrArg Fin.val h)
            exact ⟨uj, by simpa [hjk] using huj⟩
  obtain ⟨ℱ, hGood, hle, hult⟩ := hstep (τ.arity Δ) le_rfl
  choose us hus using fun j : Fin (τ.arity Δ) ↦ hult j j.2
  refine ⟨us, fun j ↦ ?_, fun Xs hXs ↦ hGood Xs fun j ↦ by rw [← hus j]; exact hXs j⟩
  have hmem : T j ∈ ℱ j := hle j (Filter.mem_principal_self (T j))
  rwa [← hus j] at hmem

theorem PolyFormula.satisfies_ultrafilterExtension_iff {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {F : Frame.{u, w} τ} (V : Valuation F P Ω)
    {φ : PolyFormula τ P Ω} (hmod : φ.IsModalOnly) (u : Ultrafilter F.World) :
    PolyFormula.Satisfies ⟨F.ultrafilterExtension, V.ue⟩ u φ ↔ φ.truthSet ⟨F, V⟩ ∈ u := by
  induction φ generalizing u with
  | top =>
      have h : (top : PolyFormula τ P Ω).truthSet ⟨F, V⟩ = Set.univ := by
        ext; simp [PolyFormula.truthSet_def]
      rw [h]; exact iff_of_true (by simp) Filter.univ_mem
  | var p =>
      have h : (var p : PolyFormula τ P Ω).truthSet ⟨F, V⟩ = V.propVal p := by
        ext; simp [PolyFormula.truthSet_def]
      rw [h, PolyFormula.satisfies_var, Valuation.ue_propVal]; rfl
  | nom | «at» | ex => simp at hmod
  | neg φ ih =>
      have h : φ.neg.truthSet ⟨F, V⟩ = (φ.truthSet ⟨F, V⟩)ᶜ := by
        ext; simp [PolyFormula.truthSet_def]
      rw [PolyFormula.satisfies_neg, h, Ultrafilter.compl_mem_iff_notMem]
      exact not_congr (ih (PolyFormula.isModalOnly_neg.mp hmod) u)
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨hm₁, hm₂⟩ := PolyFormula.isModalOnly_and.mp hmod
      have h : (φ.and ψ).truthSet ⟨F, V⟩ = φ.truthSet ⟨F, V⟩ ∩ ψ.truthSet ⟨F, V⟩ := by
        ext; simp [PolyFormula.truthSet_def]
      rw [PolyFormula.satisfies_and, h]
      exact (and_congr (ih₁ hm₁ u) (ih₂ hm₂ u)).trans
        (Filter.inter_mem_iff (f := (u : Filter F.World))).symm
  | modal Δ args ih =>
      have hm := PolyFormula.isModalOnly_modal.mp hmod
      have h : (modal Δ args).truthSet ⟨F, V⟩ = mOp F Δ (fun j ↦ (args j).truthSet ⟨F, V⟩) := by
        ext; simp [mOp, PolyFormula.truthSet_def]
      rw [PolyFormula.satisfies_modal, h]
      refine ⟨fun ⟨us, hus, hargs⟩ ↦ hus _ fun j ↦ (ih j (hm j) (us j)).1 (hargs j), fun hu ↦ ?_⟩
      obtain ⟨us, hus_mem, hus_rel⟩ :=
        exists_ultrafilters_mOp_mem F Δ u (fun j ↦ (args j).truthSet ⟨F, V⟩) hu
      exact ⟨us, hus_rel, fun j ↦ (ih j (hm j) (us j)).2 (hus_mem j)⟩

theorem validOnFrame_of_ultrafilterExtension {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {F : Frame.{u, w} τ} {φ : PolyFormula τ P Ω}
    (hmod : φ.IsModalOnly) (hue : ValidOnFrame F.ultrafilterExtension φ) :
    ValidOnFrame F φ := by
  rw [validOnFrame_iff] at hue ⊢
  intro V w
  have h := (PolyFormula.satisfies_ultrafilterExtension_iff V hmod (pure w)).1 (hue V.ue (pure w))
  simpa [PolyFormula.truthSet_def] using h

/-- `G` is an ultrafilter morphic image of `F`. -/
def IsUltrafilterMorphicImage {τ : SimilarityType.{u}} (G : Frame.{u, w₁} τ)
    (F : Frame.{u, w₂} τ) : Prop :=
  ∃ f : F.World → Ultrafilter G.World,
    IsBoundedMorphism F G.ultrafilterExtension f ∧ Function.Surjective f ∧
      ∀ w : G.World, ∃! x : F.World, f x = pure w
theorem isUltrafilterMorphicImage_def {τ : SimilarityType.{u}} (G : Frame.{u, w₁} τ)
    (F : Frame.{u, w₂} τ) :
    IsUltrafilterMorphicImage G F = (∃ f : F.World → Ultrafilter G.World,
      IsBoundedMorphism F G.ultrafilterExtension f ∧ Function.Surjective f ∧
        ∀ w : G.World, ∃! x : F.World, f x = pure w) := by rfl

private theorem singleton_mem_ultrafilter_iff {α : Type*} (u : Ultrafilter α) (w : α) :
    ({w} : Set α) ∈ u ↔ u = pure w := by
  refine ⟨fun hw ↦ ?_, by rintro rfl; simp⟩
  ext s
  refine ⟨fun hs ↦ ?_, fun hws ↦ Filter.mem_of_superset hw (Set.singleton_subset_iff.mpr hws)⟩
  obtain ⟨y, hy, rfl⟩ := u.nonempty_of_mem (Filter.inter_mem hs hw)
  exact hy

theorem PolyFormula.satisfies_ultrafilterMorphicImage_iff {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {G : Frame.{u, w₁} τ} {F : Frame.{u, w₂} τ}
    {f : F.World → Ultrafilter G.World} (hf : IsBoundedMorphism F G.ultrafilterExtension f)
    (hprin : ∀ w : G.World, ∃! x : F.World, f x = pure w) {VG : Valuation G P Ω}
    {VF : Valuation F P Ω} (hP : ∀ p, VF.propVal p = {x : F.World | VG.propVal p ∈ f x})
    (hΩ : ∀ i, f (VF.nomVal i) = pure (VG.nomVal i)) (φ : PolyFormula τ P Ω) (x : F.World) :
    PolyFormula.Satisfies ⟨F, VF⟩ x φ ↔ φ.truthSet ⟨G, VG⟩ ∈ f x := by
  induction φ generalizing x with
  | top =>
      have h : (top : PolyFormula τ P Ω).truthSet ⟨G, VG⟩ = Set.univ := by
        ext; simp [PolyFormula.truthSet_def]
      rw [h]; exact iff_of_true (by simp) Filter.univ_mem
  | var p =>
      have h : (var p : PolyFormula τ P Ω).truthSet ⟨G, VG⟩ = VG.propVal p := by
        ext; simp [PolyFormula.truthSet_def]
      rw [h, PolyFormula.satisfies_var, hP p]; rfl
  | nom i =>
      have h : (nom i : PolyFormula τ P Ω).truthSet ⟨G, VG⟩ = {VG.nomVal i} := by
        ext; simp [PolyFormula.truthSet_def]
      rw [PolyFormula.satisfies_nom, h, singleton_mem_ultrafilter_iff]
      exact ⟨fun heq ↦ heq ▸ hΩ i, fun hfx ↦ (hprin (VG.nomVal i)).unique hfx (hΩ i)⟩
  | neg φ ih =>
      have h : φ.neg.truthSet ⟨G, VG⟩ = (φ.truthSet ⟨G, VG⟩)ᶜ := by
        ext; simp [PolyFormula.truthSet_def]
      rw [PolyFormula.satisfies_neg, h, Ultrafilter.compl_mem_iff_notMem]; exact not_congr (ih x)
  | and φ ψ ih₁ ih₂ =>
      have h : (φ.and ψ).truthSet ⟨G, VG⟩ = φ.truthSet ⟨G, VG⟩ ∩ ψ.truthSet ⟨G, VG⟩ := by
        ext; simp [PolyFormula.truthSet_def]
      rw [PolyFormula.satisfies_and, h]
      exact (and_congr (ih₁ x) (ih₂ x)).trans
        (Filter.inter_mem_iff (f := (f x : Filter G.World))).symm
  | modal Δ args ih =>
      have h : (modal Δ args).truthSet ⟨G, VG⟩ = mOp G Δ (fun j ↦ (args j).truthSet ⟨G, VG⟩) := by
        ext; simp [mOp, PolyFormula.truthSet_def]
      rw [PolyFormula.satisfies_modal, h]
      refine ⟨fun ⟨xs, hrel, hxs⟩ ↦ hf.forth Δ x xs hrel _ fun j ↦ (ih j (xs j)).1 (hxs j),
        fun hmem ↦ ?_⟩
      obtain ⟨us, hus_mem, hus_rel⟩ :=
        exists_ultrafilters_mOp_mem G Δ (f x) (fun j ↦ (args j).truthSet ⟨G, VG⟩) hmem
      obtain ⟨xs, hxs, hFrel⟩ := hf.back Δ x us hus_rel
      exact ⟨xs, hFrel, fun j ↦ (ih j (xs j)).2 (by rw [hxs j]; exact hus_mem j)⟩
  | «at» i φ ih =>
      rw [PolyFormula.satisfies_at, ih (VF.nomVal i), hΩ i, Ultrafilter.mem_pure]
      by_cases hsat : VG.nomVal i ∈ φ.truthSet ⟨G, VG⟩
      · have hsat' : PolyFormula.Satisfies ⟨G, VG⟩ (VG.nomVal i) φ := by
          simpa [PolyFormula.truthSet_def] using hsat
        have heq : (PolyFormula.at i φ).truthSet ⟨G, VG⟩ = Set.univ := by
          ext; simp [PolyFormula.truthSet_def, hsat']
        rw [heq]; exact iff_of_true hsat Filter.univ_mem
      · have hsat' : ¬ PolyFormula.Satisfies ⟨G, VG⟩ (VG.nomVal i) φ := by
          simpa [PolyFormula.truthSet_def] using hsat
        have heq : (PolyFormula.at i φ).truthSet ⟨G, VG⟩ = ∅ := by
          ext; simp [PolyFormula.truthSet_def, hsat']
        rw [heq]; exact iff_of_false hsat (f x).empty_notMem
  | ex φ ih =>
      rw [PolyFormula.satisfies_ex]
      by_cases hne : (φ.truthSet ⟨G, VG⟩).Nonempty
      · obtain ⟨w₀, hw₀⟩ := hne
        have hw₀' : PolyFormula.Satisfies ⟨G, VG⟩ w₀ φ := by
          simpa [PolyFormula.truthSet_def] using hw₀
        have heq : φ.ex.truthSet ⟨G, VG⟩ = Set.univ := by
          ext; simp only [PolyFormula.truthSet_def, Set.mem_ofPred_eq, PolyFormula.satisfies_ex,
            Set.mem_univ, iff_true]
          exact ⟨w₀, hw₀'⟩
        rw [heq]; refine iff_of_true ?_ Filter.univ_mem
        obtain ⟨y, hy, _⟩ := hprin w₀
        exact ⟨y, (ih y).2 (by rw [hy]; exact hw₀)⟩
      · have heq : φ.ex.truthSet ⟨G, VG⟩ = ∅ := by
          ext; simp only [PolyFormula.truthSet_def, Set.mem_ofPred_eq, PolyFormula.satisfies_ex,
            Set.mem_empty_iff_false, iff_false, not_exists]
          exact fun w₀ hw₀ ↦ hne ⟨w₀, by simpa [PolyFormula.truthSet_def] using hw₀⟩
        rw [heq]; refine iff_of_false ?_ (f x).empty_notMem
        rintro ⟨y, hy⟩; rw [ih y] at hy; exact hne ((f y).nonempty_of_mem hy)

/-- (`lem:ultra:image:HE`) Validity of any formula in $\mathcal{H}_\tau(@, \mathsf{E})$ is
preserved under taking ultrafilter morphic images. -/
theorem IsUltrafilterMorphicImage.validOnFrame {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {G : Frame.{u, w₁} τ} {F : Frame.{u, w₂} τ}
    (himg : IsUltrafilterMorphicImage G F) (φ : PolyFormula τ P Ω) (hF : ValidOnFrame F φ) :
    ValidOnFrame G φ := by
  obtain ⟨f, hf, _hsurj, hprin⟩ := himg
  rw [validOnFrame_iff] at hF ⊢
  intro VG w
  let VF : Valuation F P Ω :=
    ⟨fun p ↦ {x : F.World | VG.propVal p ∈ f x}, fun i ↦ (hprin (VG.nomVal i)).choose⟩
  have hΩ : ∀ i, f (VF.nomVal i) = pure (VG.nomVal i) :=
    fun i ↦ (hprin (VG.nomVal i)).choose_spec.1
  obtain ⟨x, hx, _⟩ := hprin w
  have hsat := (PolyFormula.satisfies_ultrafilterMorphicImage_iff hf hprin (fun _ ↦ rfl) hΩ φ x).1
    (hF VF x)
  rw [hx] at hsat; simpa [PolyFormula.truthSet_def] using hsat

theorem IsModalDefinableOn.closed_surjective_boundedMorphism {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} {P : Type v} {Ω : Type v'} (hdef : IsModalDefinableOn K P Ω)
    {F G : Frame.{u, w} τ} {f : F.World → G.World} (hf : IsBoundedMorphism F G f)
    (hsurj : Function.Surjective f) (hF : F ∈ K) : G ∈ K := by
  obtain ⟨Φ, hmod, hspec⟩ := isModalDefinableOn_iff.mp hdef
  exact (hspec G).mpr (validOnFrameSet_iff.mpr fun φ hφ ↦ hf.validOnFrame_of_surjective hsurj
    (hmod φ hφ) (validOnFrameSet_iff.mp ((hspec F).mp hF) φ hφ))

theorem IsModalDefinableOn.closed_generatedSubframe {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} {P : Type v} {Ω : Type v'} (hdef : IsModalDefinableOn K P Ω)
    {F' F : Frame.{u, w} τ} (hsub : IsGeneratedSubframe F' F) (hF : F ∈ K) : F' ∈ K := by
  obtain ⟨Φ, hmod, hspec⟩ := isModalDefinableOn_iff.mp hdef
  exact (hspec F').mpr (validOnFrameSet_iff.mpr fun φ hφ ↦
    hsub.validOnFrame_of_isHybridAt (hmod φ hφ).isHybridAt
      (validOnFrameSet_iff.mp ((hspec F).mp hF) φ hφ))

theorem IsModalDefinableOn.closed_disjUnionPair {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} {P : Type v} {Ω : Type v'} (hdef : IsModalDefinableOn K P Ω)
    {F₁ F₂ : Frame.{u, w} τ} (h₁ : F₁ ∈ K) (h₂ : F₂ ∈ K) : disjUnionPair F₁ F₂ ∈ K := by
  obtain ⟨Φ, hmod, hspec⟩ := isModalDefinableOn_iff.mp hdef
  exact (hspec (disjUnionPair F₁ F₂)).mpr (validOnFrameSet_iff.mpr fun φ hφ ↦
    (validOnFrame_disjUnionPair_iff F₁ F₂ (hmod φ hφ)).mpr
      ⟨validOnFrameSet_iff.mp ((hspec F₁).mp h₁) φ hφ,
       validOnFrameSet_iff.mp ((hspec F₂).mp h₂) φ hφ⟩)

theorem IsModalDefinableOn.reflects_ultrafilterExtension {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} {P : Type v} {Ω : Type v'} (hdef : IsModalDefinableOn K P Ω)
    {F : Frame.{u, w} τ} (hue : F.ultrafilterExtension ∈ K) : F ∈ K := by
  obtain ⟨Φ, hmod, hspec⟩ := isModalDefinableOn_iff.mp hdef
  exact (hspec F).mpr (validOnFrameSet_iff.mpr fun φ hφ ↦
    validOnFrame_of_ultrafilterExtension (hmod φ hφ)
      (validOnFrameSet_iff.mp ((hspec F.ultrafilterExtension).mp hue) φ hφ))

theorem IsHybridAtDefinableOn.closed_generatedSubframe {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} {P : Type v} {Ω : Type v'} (hdef : IsHybridAtDefinableOn K P Ω)
    {F' F : Frame.{u, w} τ} (hsub : IsGeneratedSubframe F' F) (hF : F ∈ K) : F' ∈ K := by
  obtain ⟨Φ, hhyb, hspec⟩ := isHybridAtDefinableOn_iff.mp hdef
  exact (hspec F').mpr (validOnFrameSet_iff.mpr fun φ hφ ↦
    hsub.validOnFrame_of_isHybridAt (hhyb φ hφ)
      (validOnFrameSet_iff.mp ((hspec F).mp hF) φ hφ))

theorem IsHybridAtDefinableOn.closed_ultrafilterMorphicImage {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} {P : Type v} {Ω : Type v'} (hdef : IsHybridAtDefinableOn K P Ω)
    {G F : Frame.{u, w} τ} (himg : IsUltrafilterMorphicImage G F) (hF : F ∈ K) : G ∈ K := by
  obtain ⟨Φ, _, hspec⟩ := isHybridAtDefinableOn_iff.mp hdef
  exact (hspec G).mpr (validOnFrameSet_iff.mpr fun φ hφ ↦
    himg.validOnFrame φ (validOnFrameSet_iff.mp ((hspec F).mp hF) φ hφ))

end UltrafilterExtensionsAndImages

end Papers.arxiv_2410_20837

end
