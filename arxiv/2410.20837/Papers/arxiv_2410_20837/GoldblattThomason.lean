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

public import Papers.arxiv_2410_20837.Betweenness
public import Papers.arxiv_2410_20837.HybridSyntax
public import Papers.arxiv_2410_20837.FrameConstructions
public import Mathlib.ModelTheory.Satisfiability

import Mathlib.ModelTheory.Skolem
import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
import PaperLib.ModelTheory.Saturation.Basic

/-!
# Polyadic Modal and Hybrid Goldblatt--Thomason Theorems and Pure Non-Definability of `CDLBWE`

Model-theoretic translations, polyadic hybrid and modal Goldblatt--Thomason definability theorems
(Section 4.1: Theorems 4.1, 4.8, 4.9, Lemmas 4.13, 4.14), canonical betweenness frame classes,
and pure $\mathcal{H}_\beta(@, \mathsf{E})$ non-definability of `CDLBWE` (Theorem 7.12) for
`arXiv:2410.20837v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_20837

open FirstOrder FirstOrder.Language Cardinal

universe u v v' w w₁ w₂

section FrameLanguageAndElementaryClasses

/-- First-order relational language associated with a modal similarity type `τ`, with an
`(arity Δ + 1)`-ary relation symbol for each modal operator `Δ : τ.Op`. -/
@[expose]
def frameLanguage (τ : SimilarityType.{u}) : FirstOrder.Language.{0, u} where
  Functions _ := PEmpty.{1}
  Relations n := { Δ : τ.Op // τ.arity Δ + 1 = n }

/-- Canonical `(frameLanguage τ)`-structure on the worlds of a polyadic frame `F`. -/
@[instance_reducible]
def Frame.toStructure {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) :
    (frameLanguage τ).Structure F.World where
  funMap f _ := PEmpty.elim f
  RelMap r xs :=
    F.rel r.1 (xs ⟨0, by have := r.2; omega⟩) (fun j ↦ xs ⟨j.1 + 1, by have := r.2; omega⟩)

theorem Frame.relMap_iff {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) {n : ℕ}
    (r : (frameLanguage τ).Relations n) (xs : Fin n → F.World) :
    @Structure.RelMap (frameLanguage τ) F.World F.toStructure n r xs ↔
      F.rel r.1 (xs ⟨0, by have := r.2; omega⟩) (fun j ↦ xs ⟨j.1 + 1, by have := r.2; omega⟩) := by
  rfl

/-- Relation symbol in `frameLanguage τ` associated with `Δ : τ.Op`. -/
def frameRelSym {τ : SimilarityType.{u}} (Δ : τ.Op) :
    (frameLanguage τ).Relations (τ.arity Δ + 1) := ⟨Δ, rfl⟩

theorem Frame.relMap_cons_iff {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) (Δ : τ.Op)
    (x : F.World) (xs : Fin (τ.arity Δ) → F.World) :
    @Structure.RelMap (frameLanguage τ) F.World F.toStructure (τ.arity Δ + 1)
      (frameRelSym Δ) (Fin.cons x xs) ↔ F.rel Δ x xs := by rfl

/-- A class of frames `K` is elementary if membership in `K` is characterized by modeling a
`(frameLanguage τ)`-theory `T`. -/
def IsElementaryFrameClass {τ : SimilarityType.{u}} (K : Set (Frame.{u, w} τ)) : Prop :=
  ∃ T : (frameLanguage τ).Theory, ∀ F : Frame.{u, w} τ,
    F ∈ K ↔ (let _ := F.toStructure; F.World ⊨ T)

theorem isElementaryFrameClass_def {τ : SimilarityType.{u}} (K : Set (Frame.{u, w} τ)) :
    IsElementaryFrameClass K = (∃ T : (frameLanguage τ).Theory, ∀ F : Frame.{u, w} τ,
      F ∈ K ↔ (let _ := F.toStructure; F.World ⊨ T)) := by rfl

@[simp, grind =] theorem isElementaryFrameClass_iff {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} :
    IsElementaryFrameClass K ↔ ∃ T : (frameLanguage τ).Theory, ∀ F : Frame.{u, w} τ,
      F ∈ K ↔ (let _ := F.toStructure; F.World ⊨ T) := by rfl

/-- A class of frames `K` is definable by a single first-order sentence `σ`. -/
def IsFOSentenceFrameClass {τ : SimilarityType.{u}} (K : Set (Frame.{u, w} τ)) : Prop :=
  ∃ σ : (frameLanguage τ).Sentence, ∀ F : Frame.{u, w} τ,
    F ∈ K ↔ (let _ := F.toStructure; F.World ⊨ σ)

theorem isFOSentenceFrameClass_def {τ : SimilarityType.{u}} (K : Set (Frame.{u, w} τ)) :
    IsFOSentenceFrameClass K = (∃ σ : (frameLanguage τ).Sentence, ∀ F : Frame.{u, w} τ,
      F ∈ K ↔ (let _ := F.toStructure; F.World ⊨ σ)) := by rfl

@[simp, grind =] theorem isFOSentenceFrameClass_iff {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} :
    IsFOSentenceFrameClass K ↔ ∃ σ : (frameLanguage τ).Sentence, ∀ F : Frame.{u, w} τ,
      F ∈ K ↔ (let _ := F.toStructure; F.World ⊨ σ) := by rfl

theorem IsFOSentenceFrameClass.isElementaryFrameClass {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} (h : IsFOSentenceFrameClass K) : IsElementaryFrameClass K := by
  obtain ⟨σ, hσ⟩ := isFOSentenceFrameClass_iff.mp h
  refine isElementaryFrameClass_iff.mpr ⟨{σ}, fun F ↦ ?_⟩
  let _ := F.toStructure; rw [hσ F, Theory.model_singleton_iff]

end FrameLanguageAndElementaryClasses

section ModelLanguageAndTranslations

/-- First-order language for hybrid Kripke models, extending `frameLanguage τ` with unary
predicates for `P` and constants for `Ω`. -/
@[expose]
def modelLanguage (τ : SimilarityType.{u}) (P : Type v) (Ω : Type v') :
    FirstOrder.Language.{v', max u v} where
  Functions | 0 => Ω | _ + 1 => PEmpty.{v' + 1}
  Relations n := { Δ : τ.Op // τ.arity Δ + 1 = n } ⊕ Subtype (fun _ : P ↦ n = 1)

/-- Frame relation symbol in `modelLanguage τ P Ω` associated with `Δ : τ.Op`. -/
def modelFrameRelSym {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'} (Δ : τ.Op) :
    (modelLanguage τ P Ω).Relations (τ.arity Δ + 1) := Sum.inl ⟨Δ, rfl⟩

/-- Unary valuation predicate symbol in `modelLanguage τ P Ω` associated with `p : P`. -/
def modelPropRelSym {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'} (p : P) :
    (modelLanguage τ P Ω).Relations 1 := Sum.inr ⟨p, rfl⟩

/-- Canonical language homomorphism from `frameLanguage τ` into `modelLanguage τ P Ω`. -/
def frameToModelLHom (τ : SimilarityType.{u}) (P : Type v) (Ω : Type v') :
    frameLanguage τ →ᴸ modelLanguage τ P Ω where
  onFunction {_} f := PEmpty.elim f
  onRelation {_} r := Sum.inl r

/-- Canonical `(modelLanguage τ P Ω)`-structure on a hybrid model `M`. -/
@[instance_reducible]
def Model.toStructure {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (M : Model.{u, v, v', w} τ P Ω) : (modelLanguage τ P Ω).Structure M.frame.World where
  funMap {n} f _ := match n, f with | 0, i => M.val.nomVal i | _ + 1, f => PEmpty.elim f
  RelMap {_} r xs := match r with
    | Sum.inl ⟨Δ, h⟩ => M.frame.rel Δ (xs ⟨0, by omega⟩) (fun j ↦ xs ⟨j.1 + 1, by omega⟩)
    | Sum.inr ⟨p, h⟩ => xs ⟨0, by omega⟩ ∈ M.val.propVal p

theorem Model.isExpansionOn_frameToModelLHom {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (M : Model.{u, v, v', w} τ P Ω) :
    @LHom.IsExpansionOn (frameLanguage τ) (modelLanguage τ P Ω)
      (frameToModelLHom τ P Ω) M.frame.World M.frame.toStructure M.toStructure :=
  let _ := M.frame.toStructure; let _ := M.toStructure
  ⟨fun f _ ↦ PEmpty.elim f, fun _ _ ↦ rfl⟩

theorem Model.frame_toStructure_eq_reduct {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (M : Model.{u, v, v', w} τ P Ω) :
    M.frame.toStructure = @LHom.reduct (frameLanguage τ) (modelLanguage τ P Ω)
      (frameToModelLHom τ P Ω) M.frame.World M.toStructure :=
  let _ := M.toStructure
  Structure.ext (funext fun _ ↦ funext fun f ↦ PEmpty.elim f)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)

/-- Unpack a nonempty `(modelLanguage τ P Ω)`-structure `M` into a hybrid `Model τ P Ω`. -/
@[expose]
def Model.ofStructure {τ : SimilarityType.{u}} (P : Type v) (Ω : Type v')
    (M : Type w) [Nonempty M] [(modelLanguage τ P Ω).Structure M] : Model.{u, v, v', w} τ P Ω where
  frame :=
    { World := M, nonempty := ‹Nonempty M›
      relSet := fun Δ ↦ {p | Structure.RelMap (L := modelLanguage τ P Ω)
        (modelFrameRelSym (τ := τ) (P := P) (Ω := Ω) Δ) (Fin.cons p.1 p.2)} }
  val :=
    { propVal := fun p ↦ {x : M | Structure.RelMap (L := modelLanguage τ P Ω)
        (modelPropRelSym (τ := τ) (P := P) (Ω := Ω) p) (fun _ ↦ x)}
      nomVal := fun i ↦ Structure.funMap (L := modelLanguage τ P Ω) (n := 0) i Fin.elim0 }

theorem Model.toStructure_ofStructure {τ : SimilarityType.{u}} (P : Type v) (Ω : Type v')
    (M : Type w) [Nonempty M] [str : (modelLanguage τ P Ω).Structure M] :
    (Model.ofStructure (τ := τ) P Ω M).toStructure = str := by
  dsimp only [Model.ofStructure]
  refine Structure.ext (funext fun n ↦ funext fun f ↦ funext fun xs ↦ ?_)
    (funext fun n ↦ funext fun r ↦ funext fun xs ↦ propext ?_)
  · cases n with
    | zero =>
        change @Structure.funMap (modelLanguage τ P Ω) M str 0 f Fin.elim0 =
          @Structure.funMap (modelLanguage τ P Ω) M str 0 f xs
        congr; exact Subsingleton.elim _ _
    | succ _ => exact PEmpty.elim f
  · rcases r with ⟨Δ, h⟩ | ⟨p, h⟩ <;> subst h
    · change @Structure.RelMap (modelLanguage τ P Ω) M str (τ.arity Δ + 1)
          (modelFrameRelSym Δ) (Fin.cons (xs 0) (fun j : Fin (τ.arity Δ) ↦ xs j.succ)) ↔
        @Structure.RelMap (modelLanguage τ P Ω) M str (τ.arity Δ + 1) (modelFrameRelSym Δ) xs
      have hxs : Fin.cons (xs 0) (fun j : Fin (τ.arity Δ) ↦ xs j.succ) = xs :=
        funext (Fin.cases rfl fun _ ↦ rfl)
      rw [hxs]
    · change @Structure.RelMap (modelLanguage τ P Ω) M str 1 (modelPropRelSym p) (fun _ ↦ xs 0) ↔
        @Structure.RelMap (modelLanguage τ P Ω) M str 1 (modelPropRelSym p) xs
      have hxs : (fun _ : Fin 1 ↦ xs 0) = xs := funext fun j ↦ by rw [Fin.eq_zero j]
      rw [hxs]

theorem Model.ofStructure_frame_toStructure_eq_reduct {τ : SimilarityType.{u}}
    (P : Type v) (Ω : Type v') (M : Type w) [Nonempty M] [str : (modelLanguage τ P Ω).Structure M] :
    (Model.ofStructure (τ := τ) P Ω M).frame.toStructure =
      @LHom.reduct (frameLanguage τ) (modelLanguage τ P Ω) (frameToModelLHom τ P Ω) M str := by
  rw [(Model.ofStructure (τ := τ) P Ω M).frame_toStructure_eq_reduct,
    Model.toStructure_ofStructure]; rfl

theorem Model.isExpansionOn_ofStructure {τ : SimilarityType.{u}} (P : Type v) (Ω : Type v')
    (M : Type w) [Nonempty M] [str : (modelLanguage τ P Ω).Structure M] :
    @LHom.IsExpansionOn (frameLanguage τ) (modelLanguage τ P Ω)
      (frameToModelLHom τ P Ω) M (Model.ofStructure (τ := τ) P Ω M).frame.toStructure str := by
  rw [← Model.toStructure_ofStructure (τ := τ) P Ω M]
  exact (Model.ofStructure (τ := τ) P Ω M).isExpansionOn_frameToModelLHom

/-- Standard first-order translation of `φ : PolyFormula τ P Ω` into `(modelLanguage τ P Ω)`. -/
def stdTrans {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'} :
    PolyFormula τ P Ω → (modelLanguage τ P Ω).Formula Unit
  | .top => ⊤ | .var p => Relations.formula₁ (modelPropRelSym p) (Term.var ())
  | .nom i => Term.equal (Term.var ()) (Term.func (L := modelLanguage τ P Ω) (l := 0) i Fin.elim0)
  | .neg φ => (stdTrans φ).not | .and φ ψ => stdTrans φ ⊓ stdTrans ψ
  | .modal Δ args =>
      ((Relations.boundedFormula (modelFrameRelSym (P := P) (Ω := Ω) Δ)
          (Fin.cons (Term.var (Sum.inl ()))
            (fun j : Fin (τ.arity Δ) ↦ Term.var (Sum.inr j))) :
          (modelLanguage τ P Ω).BoundedFormula Unit (τ.arity Δ)) ⊓
        (((List.finRange (τ.arity Δ)).map fun j ↦
          BoundedFormula.relabel (fun _ : Unit ↦ (Sum.inr j : Unit ⊕ Fin (τ.arity Δ)))
            (stdTrans (args j))).foldr (· ⊓ ·) ⊤)).exs
  | .at i φ => BoundedFormula.subst (stdTrans φ)
      (fun _ : Unit ↦ Term.func (L := modelLanguage τ P Ω) (l := 0) i Fin.elim0)
  | .ex φ => (BoundedFormula.relabel (fun _ : Unit ↦ (Sum.inr 0 : Unit ⊕ Fin 1)) (stdTrans φ)).ex

theorem realize_stdTrans_iff {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (M : Model.{u, v, v', w} τ P Ω) (w : M.frame.World) (φ : PolyFormula τ P Ω) :
    (let _ := M.toStructure; (stdTrans φ).Realize (fun _ ↦ w)) ↔ PolyFormula.Satisfies M w φ := by
  let _ := M.toStructure; induction φ generalizing w with
  | top => rw [stdTrans]; simp
  | var p => rw [stdTrans, Formula.realize_rel₁, PolyFormula.satisfies_var]; rfl
  | nom i => rw [stdTrans, Formula.realize_equal, PolyFormula.satisfies_nom]; rfl
  | neg φ ih =>
      rw [stdTrans, Formula.realize_not, PolyFormula.satisfies_neg]; exact not_congr (ih w)
  | and φ ψ ih₁ ih₂ =>
      rw [stdTrans, Formula.realize_inf, PolyFormula.satisfies_and]; exact and_congr (ih₁ w) (ih₂ w)
  | modal Δ args ih =>
      rw [stdTrans, BoundedFormula.realize_exs, PolyFormula.satisfies_modal]
      refine exists_congr fun xs ↦ ?_
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_rel, BoundedFormula.realize_foldr_inf]
      refine and_congr ?_ ?_
      · have hcons : (fun i : Fin (τ.arity Δ + 1) ↦
            Term.realize (L := modelLanguage τ P Ω) (Sum.elim (fun _ : Unit ↦ w) xs)
              ((Fin.cons (Term.var (Sum.inl ()))
                (fun j : Fin (τ.arity Δ) ↦ Term.var (Sum.inr j)) :
                  Fin (τ.arity Δ + 1) → (modelLanguage τ P Ω).Term _) i)) =
            Fin.cons w xs := funext (Fin.cases (by simp) fun _ ↦ by simp)
        rw [hcons]; rfl
      · simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
          forall_apply_eq_imp_iff]
        refine forall_congr' fun j ↦ ?_
        have hsub0 : xs ∘ Fin.natAdd (τ.arity Δ) = (default : Fin 0 → M.frame.World) :=
          Subsingleton.elim _ _
        rw [BoundedFormula.realize_relabel, hsub0]; exact ih j (xs j)
  | «at» i φ ih =>
      rw [stdTrans, Formula.Realize, BoundedFormula.realize_subst, PolyFormula.satisfies_at]
      exact ih (M.val.nomVal i)
  | ex φ ih =>
      rw [stdTrans, Formula.Realize, BoundedFormula.realize_ex, PolyFormula.satisfies_ex]
      refine exists_congr fun u ↦ ?_
      rw [BoundedFormula.realize_relabel]
      let xs₀ : Fin 0 → M.frame.World := default
      have hcomp : ((Sum.elim (fun _ : Unit ↦ w) (Fin.snoc xs₀ u ∘ Fin.castAdd 0)) ∘
          fun _ : Unit ↦ (Sum.inr 0 : Unit ⊕ Fin 1)) = fun _ : Unit ↦ u := by ext; simp [Fin.snoc]
      rw [hcomp, Subsingleton.elim (Fin.snoc xs₀ u ∘ Fin.natAdd 1) xs₀]; exact ih u

theorem realize_stdTrans_ofStructure_iff {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {M : Type w} [Nonempty M] [(modelLanguage τ P Ω).Structure M] (x : M) (φ : PolyFormula τ P Ω) :
    (stdTrans φ).Realize (fun _ ↦ x) ↔
      PolyFormula.Satisfies (Model.ofStructure (τ := τ) P Ω M) x φ := by
  have h := realize_stdTrans_iff (Model.ofStructure (τ := τ) P Ω M) x φ
  rwa [Model.toStructure_ofStructure] at h

private theorem subset_of_imp {α : Type*} {s t : Set α} (h : ∀ x ∈ s, x ∈ t) : s ⊆ t := h

private def pureFormulaAux {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'} {S : Set Ω} :
    ∀ {α : Type*} (_ : ↥S → α) (φ : PolyFormula τ P Ω), φ.IsPure → φ.noms ⊆ S → α →
      (frameLanguage τ).Formula α
  | _, _, .top, _, _, _ => ⊤
  | _, _, .var p, hpure, _, _ => False.elim (PolyFormula.isPure_var p hpure)
  | _, ν, .nom i, _, hsub, cur => Term.equal (Term.var cur) (Term.var (ν ⟨i, hsub (by simp)⟩))
  | _, ν, .neg φ, hpure, hsub, cur =>
      (pureFormulaAux ν φ (PolyFormula.isPure_neg.mp hpure)
        (subset_of_imp fun _ hx ↦ hsub (by simp [hx])) cur).not
  | _, ν, .and φ ψ, hpure, hsub, cur =>
      pureFormulaAux ν φ (PolyFormula.isPure_and.mp hpure).1
        (subset_of_imp fun _ hx ↦ hsub (by simp [hx])) cur ⊓
      pureFormulaAux ν ψ (PolyFormula.isPure_and.mp hpure).2
        (subset_of_imp fun _ hx ↦ hsub (by simp [hx])) cur
  | α, ν, .modal Δ args, hpure, hsub, cur =>
      ((Relations.boundedFormula (frameRelSym Δ)
          (Fin.cons (Term.var (Sum.inl cur))
            (fun j : Fin (τ.arity Δ) ↦ Term.var (Sum.inr j))) :
          (frameLanguage τ).BoundedFormula α (τ.arity Δ)) ⊓
        (((List.finRange (τ.arity Δ)).map fun j ↦
          BoundedFormula.relabel (id : α ⊕ Fin (τ.arity Δ) → α ⊕ Fin (τ.arity Δ))
            (pureFormulaAux (Sum.inl ∘ ν) (args j) (PolyFormula.isPure_modal.mp hpure j)
              (subset_of_imp fun _ hx ↦
                hsub (PolyFormula.noms_modal Δ args ▸ Set.mem_iUnion.mpr ⟨j, hx⟩))
              (Sum.inr j))).foldr (· ⊓ ·) ⊤)).exs
  | _, ν, .at i φ, hpure, hsub, _ =>
      pureFormulaAux ν φ (PolyFormula.isPure_at.mp hpure)
        (subset_of_imp fun _ hx ↦ hsub (by simp [hx])) (ν ⟨i, hsub (by simp)⟩)
  | α, ν, .ex φ, hpure, hsub, _ =>
      (BoundedFormula.relabel (id : α ⊕ Fin 1 → α ⊕ Fin 1)
        (pureFormulaAux (Sum.inl ∘ ν) φ (PolyFormula.isPure_ex.mp hpure)
          (subset_of_imp fun _ hx ↦ hsub (by simp [hx])) (Sum.inr 0))).ex

private theorem realize_pureFormulaAux_iff {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {S : Set Ω} {M : Model.{u, v, v', w} τ P Ω} {α : Type*} (ν : ↥S → α)
    (φ : PolyFormula τ P Ω) (hpure : φ.IsPure) (hsub : φ.noms ⊆ S) (cur : α)
    (env : α → M.frame.World) (hν : ∀ x : ↥S, env (ν x) = M.val.nomVal x.1) :
    (let _ := M.frame.toStructure; (pureFormulaAux ν φ hpure hsub cur).Realize env) ↔
      PolyFormula.Satisfies M (env cur) φ := by
  let _ := M.frame.toStructure; induction φ generalizing α cur with
  | top => rw [pureFormulaAux]; simp
  | var p => exact False.elim (PolyFormula.isPure_var p hpure)
  | nom i =>
      rw [pureFormulaAux, Formula.realize_equal, Term.realize_var, Term.realize_var,
        PolyFormula.satisfies_nom, hν ⟨i, hsub (by simp)⟩]
  | neg φ ih =>
      rw [pureFormulaAux, Formula.realize_not, PolyFormula.satisfies_neg]
      exact not_congr (ih ν _ _ cur env hν)
  | and φ ψ ih₁ ih₂ =>
      rw [pureFormulaAux, Formula.realize_inf, PolyFormula.satisfies_and]
      exact and_congr (ih₁ ν _ _ cur env hν) (ih₂ ν _ _ cur env hν)
  | modal Δ args ih =>
      rw [pureFormulaAux, BoundedFormula.realize_exs, PolyFormula.satisfies_modal]
      refine exists_congr fun xs ↦ ?_
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_rel, BoundedFormula.realize_foldr_inf]
      refine and_congr ?_ ?_
      · have hcons : (fun i : Fin (τ.arity Δ + 1) ↦
            Term.realize (L := frameLanguage τ) (Sum.elim env xs)
              ((Fin.cons (Term.var (Sum.inl cur))
                (fun j : Fin (τ.arity Δ) ↦ Term.var (Sum.inr j)) :
                  Fin (τ.arity Δ + 1) → (frameLanguage τ).Term _) i)) =
            Fin.cons (env cur) xs := funext (Fin.cases (by simp) fun _ ↦ by simp)
        rw [hcons, Frame.relMap_cons_iff]
      · simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
          forall_apply_eq_imp_iff]
        refine forall_congr' fun j ↦ ?_
        have hcomp : Sum.elim env (xs ∘ Fin.castAdd 0) ∘ id = Sum.elim env xs :=
          funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
        have hsub0 : xs ∘ Fin.natAdd (τ.arity Δ) = (default : Fin 0 → M.frame.World) :=
          Subsingleton.elim _ _
        rw [BoundedFormula.realize_relabel, hcomp, hsub0]
        exact ih j (Sum.inl ∘ ν) _ _ (Sum.inr j) (Sum.elim env xs) (fun x ↦ hν x)
  | «at» i φ ih =>
      rw [pureFormulaAux, PolyFormula.satisfies_at, ← hν ⟨i, hsub (by simp)⟩]
      exact ih ν _ _ _ env hν
  | ex φ ih =>
      rw [pureFormulaAux, Formula.Realize, BoundedFormula.realize_ex, PolyFormula.satisfies_ex]
      refine exists_congr fun u ↦ ?_
      rw [BoundedFormula.realize_relabel]
      let xs₀ : Fin 0 → M.frame.World := default
      have hcomp : Sum.elim env (Fin.snoc xs₀ u ∘ Fin.castAdd 0) ∘ id =
          Sum.elim env (fun _ : Fin 1 ↦ u) :=
        funext fun | Sum.inl _ => rfl | Sum.inr b => by rw [Fin.eq_zero b]; simp [Fin.snoc]
      rw [hcomp, Subsingleton.elim (Fin.snoc xs₀ u ∘ Fin.natAdd 1) xs₀]
      exact ih (Sum.inl ∘ ν) _ _ (Sum.inr 0) (Sum.elim env (fun _ : Fin 1 ↦ u)) (fun x ↦ hν x)

/-- Universal first-order sentence in `frameLanguage τ` expressing frame validity of a pure
formula `φ : PolyFormula τ P Ω`. -/
noncomputable def pureFrameSentence {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (φ : PolyFormula τ P Ω) (hpure : φ.IsPure) : (frameLanguage τ).Sentence :=
  have _ : Finite ↥φ.noms := φ.finite_noms.to_subtype
  Formula.iAlls (↥φ.noms ⊕ Unit)
    (Formula.relabel Sum.inr (pureFormulaAux Sum.inl φ hpure Set.Subset.rfl (Sum.inr ())))

theorem realize_pureFrameSentence_iff {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (F : Frame.{u, w} τ) (φ : PolyFormula τ P Ω) (hpure : φ.IsPure) :
    (let _ := F.toStructure; F.World ⊨ pureFrameSentence φ hpure) ↔ ValidOnFrame F φ := by
  classical
  let _ := F.toStructure; have _ : Finite ↥φ.noms := φ.finite_noms.to_subtype
  dsimp [pureFrameSentence, Sentence.Realize]
  rw [Formula.realize_iAlls, validOnFrame_iff]; simp only [Formula.realize_relabel]
  refine ⟨fun h V w ↦ ?_, fun h env ↦ ?_⟩
  · let env : ↥φ.noms ⊕ Unit → F.World :=
      Sum.elim (fun x : ↥φ.noms ↦ V.nomVal x.1) (fun _ : Unit ↦ w)
    exact (realize_pureFormulaAux_iff (M := ⟨F, V⟩) Sum.inl φ hpure Set.Subset.rfl
      (Sum.inr ()) env (fun _ ↦ rfl)).mp (h env)
  · let w₀ : F.World := Classical.choice F.nonempty
    let V : Valuation F P Ω := ⟨fun _ ↦ ∅, fun i ↦ if hi : i ∈ φ.noms then env (Sum.inl ⟨i, hi⟩)
      else w₀⟩
    refine (realize_pureFormulaAux_iff (M := ⟨F, V⟩) Sum.inl φ hpure Set.Subset.rfl
      (Sum.inr ()) env fun ⟨i, hi⟩ ↦ by simp [V, hi]).mpr (h V (env (Sum.inr ())))

end ModelLanguageAndTranslations

section DiagramsAndSaturationTools

private def univSentence {L : FirstOrder.Language} (θ : L.Formula Unit) : L.Sentence :=
  (BoundedFormula.relabel (fun _ : Unit ↦ (Sum.inr 0 : Empty ⊕ Fin 1)) θ).all

private theorem realize_univSentence {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    (θ : L.Formula Unit) : M ⊨ univSentence θ ↔ ∀ x : M, θ.Realize (fun _ ↦ x) := by
  simp only [univSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_relabel]
  refine forall_congr' fun x ↦ ?_
  let xs₀ : Fin 0 → M := default
  have hcomp : ((Sum.elim (default : Empty → M) (Fin.snoc xs₀ x ∘ Fin.castAdd 0)) ∘
      fun _ : Unit ↦ (Sum.inr 0 : Empty ⊕ Fin 1)) = fun _ : Unit ↦ x := by ext; simp [Fin.snoc]
  rw [hcomp, Subsingleton.elim (Fin.snoc xs₀ x ∘ Fin.natAdd 1) xs₀]

private theorem isSatisfiable_union_image_of_finset {L : FirstOrder.Language} {α : Type*}
    (T_base : L.Theory) (f : α → L.Sentence) (Γ : Set α)
    (hfin : ∀ Ψ : Finset α, (↑Ψ : Set α) ⊆ Γ → (T_base ∪ f '' (↑Ψ : Set α)).IsSatisfiable) :
    (T_base ∪ f '' Γ).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro T₀ hT₀
  have hch : ∀ s ∈ T₀, s ∉ T_base → ∃ a ∈ Γ, f a = s := fun s hs hn ↦ by
    rcases hT₀ hs with hsB | ⟨a, ha, rfl⟩
    · exact False.elim (hn hsB)
    · exact ⟨a, ha, rfl⟩
  let pick : ∀ s ∈ T₀, s ∉ T_base → α := fun s hs hn ↦ Classical.choose (hch s hs hn)
  let Ψ : Finset α := T₀.attach.biUnion fun s ↦ if hn : s.1 ∈ T_base then ∅ else {pick s.1 s.2 hn}
  have hΨ : (↑Ψ : Set α) ⊆ Γ := fun a ha ↦ by
    simp only [Ψ, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and] at ha
    obtain ⟨⟨s, hs⟩, hm⟩ := ha; split_ifs at hm with hn
    · exact False.elim (Finset.notMem_empty _ hm)
    · exact Finset.mem_singleton.mp hm ▸ (Classical.choose_spec (hch s hs hn)).1
  refine (hfin Ψ hΨ).mono fun s hs ↦ ?_
  by_cases hsB : s ∈ T_base
  · exact Or.inl hsB
  · refine Or.inr ⟨pick s hs hsB, ?_, (Classical.choose_spec (hch s hs hsB)).2⟩
    simp only [Ψ, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and]
    exact ⟨⟨s, hs⟩, by simp [hsB]⟩

/-- The natural valuation `N` on `F` sending `A : Set F.World` to `A` and `w : F.World` to `w`. -/
def natVal {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) :
    Valuation F (Set F.World) F.World := ⟨id, id⟩
@[simp] theorem natVal_propVal {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (A : Set F.World) : (natVal F).propVal A = A := by rfl
@[simp] theorem natVal_nomVal {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    (w : F.World) : (natVal F).nomVal w = w := by rfl

/-- Iterated application of coordinate-wise necessity boxes along a path `bs`. -/
def applyBoxes {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'} :
    List (Σ Δ : τ.Op, Fin (τ.arity Δ)) → PolyFormula τ P Ω → PolyFormula τ P Ω
  | [], φ => φ | ⟨Δ, k⟩ :: bs, φ => PolyFormula.boxAt Δ k (applyBoxes bs φ)
@[simp] theorem applyBoxes_nil {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (φ : PolyFormula τ P Ω) : applyBoxes [] φ = φ := by rfl
@[simp] theorem applyBoxes_cons {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (b : Σ Δ : τ.Op, Fin (τ.arity Δ)) (bs : List (Σ Δ : τ.Op, Fin (τ.arity Δ)))
    (φ : PolyFormula τ P Ω) :
    applyBoxes (b :: bs) φ = PolyFormula.boxAt b.1 b.2 (applyBoxes bs φ) := by rfl
@[simp] theorem isModalOnly_applyBoxes {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (bs : List (Σ Δ : τ.Op, Fin (τ.arity Δ))) (φ : PolyFormula τ P Ω) :
    (applyBoxes bs φ).IsModalOnly ↔ φ.IsModalOnly := by
  induction bs with | nil => rfl | cons _ _ ih => simp [ih]
@[simp] theorem isHybridAt_applyBoxes {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (bs : List (Σ Δ : τ.Op, Fin (τ.arity Δ))) (φ : PolyFormula τ P Ω) :
    (applyBoxes bs φ).IsHybridAt ↔ φ.IsHybridAt := by
  induction bs with | nil => rfl | cons _ _ ih => simp [ih]

private theorem satisfies_applyBoxes_of_global {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {M : Model.{u, v, v', w} τ P Ω} {φ : PolyFormula τ P Ω}
    (hglob : ∀ u : M.frame.World, PolyFormula.Satisfies M u φ)
    (bs : List (Σ Δ : τ.Op, Fin (τ.arity Δ))) (x : M.frame.World) :
    PolyFormula.Satisfies M x (applyBoxes bs φ) := by
  induction bs generalizing x with
  | nil => exact hglob x
  | cons b _ ih =>
      simp only [applyBoxes_cons, PolyFormula.satisfies_boxAt]; exact fun xs _ ↦ ih (xs b.2)

private theorem satisfies_of_reflTransGen_applyBoxes {τ : SimilarityType.{u}}
    {P : Type v} {Ω : Type v'} {M : Model.{u, v, v', w} τ P Ω} {φ : PolyFormula τ P Ω}
    {x y : M.frame.World} (hpath : Relation.ReflTransGen (OneStep M.frame) x y)
    (hbs : ∀ bs : List (Σ Δ : τ.Op, Fin (τ.arity Δ)),
      PolyFormula.Satisfies M x (applyBoxes bs φ)) : PolyFormula.Satisfies M y φ := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact hbs []
  | @head _ _ hstep _ ih =>
      rw [oneStep_def] at hstep; obtain ⟨Δ, xs, k, hrel, rfl⟩ := hstep
      refine ih fun bs ↦ ?_
      have hbox := hbs (⟨Δ, k⟩ :: bs)
      simp only [applyBoxes_cons, PolyFormula.satisfies_boxAt] at hbox; exact hbox xs hrel

/-- The hybrid diagram $\mathbf{\Delta}$ of a polyadic frame `F` (`main.tex:520-525`). -/
def hybridDiagram {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) :
    Set (PolyFormula τ (Set F.World) F.World) :=
  {δ | (∃ A : Set F.World, δ = PolyFormula.iff (.var Aᶜ) (.neg (.var A))) ∨
    (∃ A B : Set F.World, δ = PolyFormula.iff (.var (A ∩ B)) (.and (.var A) (.var B))) ∨
    (∃ (Δ : τ.Op) (As : Fin (τ.arity Δ) → Set F.World),
      δ = PolyFormula.iff (.var (mOp F Δ As)) (.modal Δ (fun j ↦ .var (As j)))) ∨
    (∃ w : F.World, δ = PolyFormula.iff (.nom w) (.var {w}))}
theorem isHybridAt_of_mem_hybridDiagram {τ : SimilarityType.{u}} {F : Frame.{u, w} τ}
    {δ : PolyFormula τ (Set F.World) F.World} (hδ : δ ∈ hybridDiagram F) : δ.IsHybridAt := by
  rcases hδ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp
theorem satisfies_natVal_of_mem_hybridDiagram {τ : SimilarityType.{u}} (F : Frame.{u, w} τ)
    {δ : PolyFormula τ (Set F.World) F.World} (hδ : δ ∈ hybridDiagram F) (x : F.World) :
    PolyFormula.Satisfies ⟨F, natVal F⟩ x δ := by
  rcases hδ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [mem_mOp_iff]

/-- The reachable hybrid diagram $\mathbf{\Delta}_{\mathfrak{F}}$ of `F` (`main.tex:538-540`). -/
def reachableHybridDiagram {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) :
    Set (PolyFormula τ (Set F.World) F.World) :=
  {ψ | ∃ (v : F.World) (bs : List (Σ Δ : τ.Op, Fin (τ.arity Δ)))
    (δ : PolyFormula τ (Set F.World) F.World),
    δ ∈ hybridDiagram F ∧ ψ = PolyFormula.at v (applyBoxes bs δ)}
theorem isHybridAt_of_mem_reachableHybridDiagram {τ : SimilarityType.{u}} {F : Frame.{u, w} τ}
    {ψ : PolyFormula τ (Set F.World) F.World} (hψ : ψ ∈ reachableHybridDiagram F) :
    ψ.IsHybridAt := by obtain ⟨_, _, δ, hδ, rfl⟩ := hψ; simp [isHybridAt_of_mem_hybridDiagram hδ]
theorem satisfies_natVal_of_mem_reachableHybridDiagram {τ : SimilarityType.{u}}
    (F : Frame.{u, w} τ) {ψ : PolyFormula τ (Set F.World) F.World}
    (hψ : ψ ∈ reachableHybridDiagram F) (x : F.World) :
    PolyFormula.Satisfies ⟨F, natVal F⟩ x ψ := by
  obtain ⟨v, bs, δ, hδ, rfl⟩ := hψ; simp only [PolyFormula.satisfies_at, natVal_nomVal]
  exact satisfies_applyBoxes_of_global (M := ⟨F, natVal F⟩)
    (satisfies_natVal_of_mem_hybridDiagram F hδ) bs v

private def ultrafilterOfBoolDiagram {τ : SimilarityType.{u}} {Ω' : Type v'}
    (F : Frame.{u, w₁} τ) (M : Model.{u, w₁, v', w₂} τ (Set F.World) Ω')
    (hcompl : ∀ (x : M.frame.World) (A : Set F.World),
      PolyFormula.Satisfies M x (.var Aᶜ) ↔ ¬ PolyFormula.Satisfies M x (.var A))
    (hinter : ∀ (x : M.frame.World) (A B : Set F.World),
      PolyFormula.Satisfies M x (.var (A ∩ B)) ↔
        PolyFormula.Satisfies M x (.var A) ∧ PolyFormula.Satisfies M x (.var B))
    (x : M.frame.World) : Ultrafilter F.World :=
  have hnot_empty : ¬ PolyFormula.Satisfies M x (.var ∅) := fun hemp ↦ by
    have hboth : PolyFormula.Satisfies M x (.var ∅) ∧ PolyFormula.Satisfies M x (.var ∅ᶜ) := by
      rw [← hinter x ∅ ∅ᶜ, Set.empty_inter]; exact hemp
    exact (hcompl x ∅).mp hboth.2 hboth.1
  let flt : Filter F.World :=
    { sets := {A : Set F.World | PolyFormula.Satisfies M x (.var A)}
      univ_sets := by
        change PolyFormula.Satisfies M x (.var Set.univ)
        rw [← Set.compl_empty, hcompl x ∅]; exact hnot_empty
      sets_of_superset := fun {A B} hA hAB ↦
        ((hinter x A B).mp (by rwa [Set.inter_eq_left.mpr hAB])).2
      inter_sets := fun {A B} hA hB ↦ (hinter x A B).mpr ⟨hA, hB⟩ }
  Ultrafilter.ofComplNotMemIff flt fun A ↦ by
    change ¬ PolyFormula.Satisfies M x (.var Aᶜ) ↔ PolyFormula.Satisfies M x (.var A)
    rw [hcompl x A, Classical.not_not]

@[simp] private theorem mem_ultrafilterOfBoolDiagram_iff {τ : SimilarityType.{u}} {Ω' : Type v'}
    {F : Frame.{u, w₁} τ} {M : Model.{u, w₁, v', w₂} τ (Set F.World) Ω'}
    {hcompl : ∀ (x : M.frame.World) (A : Set F.World),
      PolyFormula.Satisfies M x (.var Aᶜ) ↔ ¬ PolyFormula.Satisfies M x (.var A)}
    {hinter : ∀ (x : M.frame.World) (A B : Set F.World),
      PolyFormula.Satisfies M x (.var (A ∩ B)) ↔
        PolyFormula.Satisfies M x (.var A) ∧ PolyFormula.Satisfies M x (.var B)}
    {x : M.frame.World} {A : Set F.World} :
    A ∈ ultrafilterOfBoolDiagram F M hcompl hinter x ↔ PolyFormula.Satisfies M x (.var A) := Iff.rfl

private def backStepFormula {τ : SimilarityType.{u}} {W : Type w₁} {Ω' : Type v'}
    (Δ : τ.Op) {k : ℕ} (hk1 : k + 1 ≤ τ.arity Δ) (Bs : Fin (τ.arity Δ) → Set W) :
    (modelLanguage τ (Set W) Ω').Formula (ULift.{w₂} (Fin (k + 1)) ⊕ Unit) :=
  let hk : k ≤ τ.arity Δ := Nat.le_of_succ_le hk1
  let L := modelLanguage τ (Set W) Ω'
  let relPart : L.BoundedFormula (ULift.{w₂} (Fin (k + 1)) ⊕ Unit) (τ.arity Δ) :=
    Relations.boundedFormula (modelFrameRelSym (τ := τ) (P := Set W) (Ω := Ω') Δ)
      (Fin.cons (Term.var (Sum.inl (Sum.inl (ULift.up 0))))
        (fun j : Fin (τ.arity Δ) ↦ Term.var (Sum.inr j)))
  let prevEqPart : L.BoundedFormula (ULift.{w₂} (Fin (k + 1)) ⊕ Unit) (τ.arity Δ) :=
    (((List.finRange k).map fun j : Fin k ↦
      Term.bdEqual (Term.var (Sum.inr (j.castLE hk)))
        (Term.var (Sum.inl (Sum.inl (ULift.up j.succ))))).foldr (· ⊓ ·) ⊤)
  let curEqPart : L.BoundedFormula (ULift.{w₂} (Fin (k + 1)) ⊕ Unit) (τ.arity Δ) :=
    Term.bdEqual (Term.var (Sum.inr ⟨k, hk1⟩)) (Term.var (Sum.inl (Sum.inr ())))
  let tailVarPart : L.BoundedFormula (ULift.{w₂} (Fin (k + 1)) ⊕ Unit) (τ.arity Δ) :=
    (((List.finRange (τ.arity Δ)).map fun j : Fin (τ.arity Δ) ↦
      if k + 1 ≤ j.1 then
        BoundedFormula.relabel
          (fun _ : Unit ↦ (Sum.inr j : (ULift.{w₂} (Fin (k + 1)) ⊕ Unit) ⊕ Fin (τ.arity Δ)))
          (stdTrans (τ := τ) (P := Set W) (Ω := Ω') (.var (Bs j)))
      else ⊤).foldr (· ⊓ ·) ⊤)
  (relPart ⊓ prevEqPart ⊓ curEqPart ⊓ tailVarPart).exs

private theorem realize_backStepFormula_iff {τ : SimilarityType.{u}} {Ω' : Type v'}
    {F : Frame.{u, w₁} τ} (M : Model.{u, w₁, v', w₂} τ (Set F.World) Ω')
    (Δ : τ.Op) {k : ℕ} (hk1 : k + 1 ≤ τ.arity Δ) (Bs : Fin (τ.arity Δ) → Set F.World)
    (v : M.frame.World) (vs : Fin k → M.frame.World) (c : M.frame.World) :
    (let _ := M.toStructure;
      (backStepFormula.{u, v', w₁, w₂} (τ := τ) (Ω' := Ω') Δ hk1 Bs).Realize
        (Sum.elim (fun i : ULift.{w₂} (Fin (k + 1)) ↦
            @Fin.cons k (fun _ ↦ M.frame.World) v vs i.down) (fun _ : Unit ↦ c))) ↔
      ∃ ws : Fin (τ.arity Δ) → M.frame.World, M.frame.rel Δ v ws ∧
        (∀ j : Fin k, ws (j.castLE (Nat.le_of_succ_le hk1)) = vs j) ∧ ws ⟨k, hk1⟩ = c ∧
        (∀ j : Fin (τ.arity Δ), k + 1 ≤ j.1 → PolyFormula.Satisfies M (ws j) (.var (Bs j))) := by
  let _ := M.toStructure
  let a : ULift.{w₂} (Fin (k + 1)) → M.frame.World :=
    fun i ↦ @Fin.cons k (fun _ ↦ M.frame.World) v vs i.down
  rw [backStepFormula, BoundedFormula.realize_exs]; refine exists_congr fun ws ↦ ?_
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel, BoundedFormula.realize_foldr_inf, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_foldr_inf]
  have hcons : (fun i : Fin (τ.arity Δ + 1) ↦ Term.realize (L := modelLanguage τ (Set F.World) Ω')
      (Sum.elim (Sum.elim a (fun _ : Unit ↦ c)) ws)
      ((Fin.cons (Term.var (Sum.inl (Sum.inl (ULift.up 0)))) (fun j : Fin (τ.arity Δ) ↦
        Term.var (Sum.inr j)) : Fin (τ.arity Δ + 1) →
          (modelLanguage τ (Set F.World) Ω').Term _) i)) =
      Fin.cons v ws := funext (Fin.cases (by simp [a]) fun _ ↦ by simp)
  have hrel : Structure.RelMap (L := modelLanguage τ (Set F.World) Ω')
      (modelFrameRelSym (τ := τ) (P := Set F.World) (Ω := Ω') Δ) (Fin.cons v ws) ↔
      M.frame.rel Δ v ws := Iff.rfl
  have hprev : (∀ φ ∈ (List.finRange k).map (fun j : Fin k ↦
      Term.bdEqual (L := modelLanguage τ (Set F.World) Ω')
        (Term.var (Sum.inr (j.castLE (Nat.le_of_succ_le hk1))))
        (Term.var (Sum.inl (Sum.inl (ULift.up j.succ))))),
      φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) ws) ↔
      (∀ j : Fin k, ws (j.castLE (Nat.le_of_succ_le hk1)) = vs j) := by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inr, Sum.elim_inl, a, Fin.cons_succ]
  have hcur : (Term.var (L := modelLanguage τ (Set F.World) Ω')
        (Sum.inr (⟨k, hk1⟩ : Fin (τ.arity Δ)))).realize
        (Sum.elim (Sum.elim a (fun _ : Unit ↦ c)) ws) =
      (Term.var (L := modelLanguage τ (Set F.World) Ω') (Sum.inl (Sum.inr ()))).realize
        (Sum.elim (Sum.elim a (fun _ : Unit ↦ c)) ws) ↔ ws ⟨k, hk1⟩ = c := Iff.rfl
  have htail : (∀ φ ∈ (List.finRange (τ.arity Δ)).map (fun j : Fin (τ.arity Δ) ↦
      if k + 1 ≤ j.1 then
        BoundedFormula.relabel
          (fun _ : Unit ↦ (Sum.inr j : (ULift.{w₂} (Fin (k + 1)) ⊕ Unit) ⊕ Fin (τ.arity Δ)))
          (stdTrans (τ := τ) (P := Set F.World) (Ω := Ω') (.var (Bs j)))
      else ⊤), φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) ws) ↔
      ∀ j : Fin (τ.arity Δ), k + 1 ≤ j.1 → PolyFormula.Satisfies M (ws j) (.var (Bs j)) := by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]; refine forall_congr' fun j ↦ ?_
    split_ifs with hj
    · have hsub : ws ∘ Fin.natAdd (τ.arity Δ) = (default : Fin 0 → M.frame.World) :=
        Subsingleton.elim _ _
      rw [BoundedFormula.realize_relabel, hsub, show (k + 1 ≤ j.1) ↔ True from iff_of_true hj ⟨⟩,
        true_implies]
      exact realize_stdTrans_iff M (ws j) (.var (Bs j))
    · simp [hj]
  rw [hcons, hrel, hprev, hcur]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, htail.mp h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, htail.mpr h4⟩⟩

private theorem isBoundedMorphism_ultrafilterOfBoolDiagram {τ : SimilarityType.{u}}
    {Ω' : Type v'} (F : Frame.{u, w₁} τ) (M : Model.{u, w₁, v', w₂} τ (Set F.World) Ω')
    (hsat : (let _ := M.toStructure;
      (modelLanguage τ (Set F.World) Ω').IsLambdaSaturated M.frame.World (ℵ₀ : Cardinal.{w₂})))
    (hcompl : ∀ (x : M.frame.World) (A : Set F.World),
      PolyFormula.Satisfies M x (.var Aᶜ) ↔ ¬ PolyFormula.Satisfies M x (.var A))
    (hinter : ∀ (x : M.frame.World) (A B : Set F.World),
      PolyFormula.Satisfies M x (.var (A ∩ B)) ↔
        PolyFormula.Satisfies M x (.var A) ∧ PolyFormula.Satisfies M x (.var B))
    (hmOp : ∀ (x : M.frame.World) (Δ : τ.Op) (As : Fin (τ.arity Δ) → Set F.World),
      PolyFormula.Satisfies M x (.var (mOp F Δ As)) ↔
        PolyFormula.Satisfies M x (.modal Δ (fun j ↦ .var (As j)))) :
    IsBoundedMorphism M.frame F.ultrafilterExtension
      (ultrafilterOfBoolDiagram F M hcompl hinter) := by
  let _ := M.toStructure
  let f := ultrafilterOfBoolDiagram F M hcompl hinter
  refine ⟨fun Δ x xs hrel As hAs ↦ ?_, fun Δ v us hrel ↦ ?_⟩
  · change PolyFormula.Satisfies M x (.var (mOp F Δ As))
    rw [hmOp x Δ As, PolyFormula.satisfies_modal]; exact ⟨xs, hrel, fun j ↦ hAs j⟩
  · have hstep : ∀ k : ℕ, ∀ hk : k ≤ τ.arity Δ,
        ∃ vs : Fin k → M.frame.World, (∀ j : Fin k, f (vs j) = us (j.castLE hk)) ∧
          ∀ Bs : Fin (τ.arity Δ) → Set F.World, (∀ j : Fin (τ.arity Δ), k ≤ j.1 → Bs j ∈ us j) →
            ∃ ws : Fin (τ.arity Δ) → M.frame.World,
              (∀ j : Fin k, ws (j.castLE hk) = vs j) ∧
              (∀ j : Fin (τ.arity Δ), k ≤ j.1 → PolyFormula.Satisfies M (ws j) (.var (Bs j))) ∧
              M.frame.rel Δ v ws := by
      intro k; induction k with
      | zero =>
          intro _; refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun Bs hBs ↦ ?_⟩
          have hm : PolyFormula.Satisfies M v (.var (mOp F Δ Bs)) :=
            hrel Bs fun j ↦ hBs j (Nat.zero_le _)
          rw [hmOp v Δ Bs, PolyFormula.satisfies_modal] at hm
          obtain ⟨ws, hwrel, hws⟩ := hm
          exact ⟨ws, fun j ↦ Fin.elim0 j, fun j _ ↦ by simpa using hws j, hwrel⟩
      | succ k ih =>
          intro hk1; have hk : k ≤ τ.arity Δ := Nat.le_of_succ_le hk1
          obtain ⟨vs, h_eq, h_wit⟩ := ih hk
          let I : Type w₂ := ULift.{w₂} (Fin (k + 1))
          have hI : #I < (ℵ₀ : Cardinal.{w₂}) := Cardinal.lt_aleph0_of_finite I
          let a : I → M.frame.World := fun i ↦ @Fin.cons k (fun _ ↦ M.frame.World) v vs i.down
          let p : Set ((modelLanguage τ (Set F.World) Ω').Formula (I ⊕ Unit)) :=
            {ψ | ∃ (A : Set F.World) (Bs : Fin (τ.arity Δ) → Set F.World),
              A ∈ us ⟨k, hk1⟩ ∧ (∀ j : Fin (τ.arity Δ), k + 1 ≤ j.1 → Bs j ∈ us j) ∧
              ∀ c : M.frame.World, PolyFormula.Satisfies M c (.var A) →
                (backStepFormula.{u, v', w₁, w₂} (τ := τ) (Ω' := Ω') Δ hk1 Bs).Realize
                  (Sum.elim a (fun _ : Unit ↦ c)) → ψ.Realize (Sum.elim a (fun _ : Unit ↦ c))}
          have h_top : ⊤ ∈ p := ⟨Set.univ, fun _ ↦ Set.univ, Filter.univ_mem,
            fun _ _ ↦ Filter.univ_mem, fun _ _ _ ↦ by simp⟩
          have h_inf : ∀ ψ₁ ∈ p, ∀ ψ₂ ∈ p, ψ₁ ⊓ ψ₂ ∈ p := by
            rintro ψ₁ ⟨A₁, Bs₁, hA₁, hBs₁, h₁⟩ ψ₂ ⟨A₂, Bs₂, hA₂, hBs₂, h₂⟩
            refine ⟨A₁ ∩ A₂, fun j ↦ Bs₁ j ∩ Bs₂ j, Filter.inter_mem hA₁ hA₂,
              fun j hj ↦ Filter.inter_mem (hBs₁ j hj) (hBs₂ j hj), fun c hc hstepc ↦ ?_⟩
            obtain ⟨hc₁, hc₂⟩ := (hinter c A₁ A₂).mp hc
            obtain ⟨ws, hwrel, hwprev, hwcur, hwtail⟩ :=
              (realize_backStepFormula_iff M Δ hk1 _ v vs c).mp hstepc
            exact Formula.realize_inf.mpr
              ⟨h₁ c hc₁ ((realize_backStepFormula_iff M Δ hk1 Bs₁ v vs c).mpr ⟨ws, hwrel, hwprev,
                hwcur, fun j hj ↦ ((hinter (ws j) (Bs₁ j) (Bs₂ j)).mp (hwtail j hj)).1⟩),
               h₂ c hc₂ ((realize_backStepFormula_iff M Δ hk1 Bs₂ v vs c).mpr ⟨ws, hwrel, hwprev,
                hwcur, fun j hj ↦ ((hinter (ws j) (Bs₁ j) (Bs₂ j)).mp (hwtail j hj)).2⟩)⟩
          have h_fsat : ∀ ψ ∈ p, ∃ c : M.frame.World, ψ.Realize (Sum.elim a (fun _ ↦ c)) := by
            rintro ψ ⟨A, Bs, hA, hBs, hψ⟩
            let Bs' : Fin (τ.arity Δ) → Set F.World := fun j ↦ if j.1 = k then A else Bs j
            obtain ⟨ws, hwprev, hwtail, hwrel⟩ := h_wit Bs' fun j hj ↦ by
              dsimp [Bs']; split_ifs with hjk
              · rwa [show j = ⟨k, hk1⟩ from Fin.ext hjk]
              · exact hBs j (by omega)
            refine ⟨ws ⟨k, hk1⟩, hψ (ws ⟨k, hk1⟩) (by simpa [Bs'] using hwtail ⟨k, hk1⟩ le_rfl) ?_⟩
            refine (realize_backStepFormula_iff M Δ hk1 Bs v vs (ws ⟨k, hk1⟩)).mpr
              ⟨ws, hwrel, hwprev, rfl, fun j hj ↦ ?_⟩
            simpa [Bs', show j.1 ≠ k by omega] using hwtail j (Nat.le_of_succ_le hj)
          obtain ⟨vk, hvk⟩ := hsat.exists_realize_of_directed_one_type hI a p h_top h_inf h_fsat
          have hvk_ult : f vk = us ⟨k, hk1⟩ := Ultrafilter.eq_of_le fun A hA ↦ by
            let φA : (modelLanguage τ (Set F.World) Ω').Formula (I ⊕ Unit) :=
              Formula.relabel Sum.inr (stdTrans (τ := τ) (P := Set F.World) (Ω := Ω') (.var A))
            have hreal := hvk φA ⟨A, fun _ ↦ Set.univ, hA, fun _ _ ↦ Filter.univ_mem,
              fun c hc _ ↦ by rw [Formula.realize_relabel]; exact
                (realize_stdTrans_iff M c (.var A)).mpr hc⟩
            rw [Formula.realize_relabel] at hreal
            exact (realize_stdTrans_iff M vk (.var A)).mp hreal
          refine ⟨Fin.snoc vs vk, fun j ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hvk_ult)
            (fun i ↦ by rw [Fin.snoc_castSucc]; exact h_eq i) j, fun Bs hBs ↦ ?_⟩
          have hmem_p : backStepFormula.{u, v', w₁, w₂} (τ := τ) (Ω' := Ω') Δ hk1 Bs ∈ p :=
            ⟨Set.univ, Bs, Filter.univ_mem, hBs, fun _ _ h ↦ h⟩
          obtain ⟨ws, hwrel, hwprev, hwcur, hwtail⟩ :=
            (realize_backStepFormula_iff M Δ hk1 Bs v vs vk).mp (hvk _ hmem_p)
          exact ⟨ws, fun j ↦ Fin.lastCases (by rw [Fin.snoc_last]; exact hwcur)
            (fun i ↦ by rw [Fin.snoc_castSucc]; exact hwprev i) j, hwtail, hwrel⟩
    obtain ⟨vs, h_eq, h_wit⟩ := hstep (τ.arity Δ) le_rfl
    obtain ⟨ws, hw_eq, _, hwrel⟩ := h_wit (fun _ ↦ Set.univ) (fun _ _ ↦ Filter.univ_mem)
    have hws_eq : ws = vs := funext fun j ↦ hw_eq j
    subst hws_eq; exact ⟨ws, fun j ↦ h_eq j, hwrel⟩

private def listConj {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'} :
    List (PolyFormula τ P Ω) → PolyFormula τ P Ω | [] => .top | a :: l => a.and (listConj l)

private theorem satisfies_listConj {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    (M : Model.{u, v, v', w} τ P Ω) (x : M.frame.World) (l : List (PolyFormula τ P Ω)) :
    PolyFormula.Satisfies M x (listConj l) ↔ ∀ ψ ∈ l, PolyFormula.Satisfies M x ψ := by
  induction l with | nil => simp [listConj] | cons _ _ ih => rw [listConj]; simp [ih]

private theorem isHybridAt_listConj {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {l : List (PolyFormula τ P Ω)} (hl : ∀ ψ ∈ l, ψ.IsHybridAt) : (listConj l).IsHybridAt := by
  induction l with
  | nil => simp [listConj]
  | cons a l ih =>
      rw [listConj, PolyFormula.isHybridAt_and]
      exact ⟨hl a List.mem_cons_self, ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)⟩

private theorem isModalOnly_listConj {τ : SimilarityType.{u}} {P : Type v} {Ω : Type v'}
    {l : List (PolyFormula τ P Ω)} (hl : ∀ ψ ∈ l, ψ.IsModalOnly) : (listConj l).IsModalOnly := by
  induction l with
  | nil => simp [listConj]
  | cons a l ih =>
      rw [listConj, PolyFormula.isModalOnly_and]
      exact ⟨hl a List.mem_cons_self, ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)⟩

private theorem exists_model_of_finset_satisfiable_on_class {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, max u w} τ)} (hK : IsElementaryFrameClass K)
    {P' : Type (max u w)} {Ω' : Type (max u w)} (S : Set (PolyFormula τ P' Ω'))
    (hfin : ∀ Ψ : Finset (PolyFormula τ P' Ω'), (↑Ψ : Set (PolyFormula τ P' Ω')) ⊆ S →
      ∃ G ∈ K, ∃ V : Valuation G P' Ω', ∀ ψ ∈ Ψ, ∀ x : G.World, PolyFormula.Satisfies ⟨G, V⟩ x ψ) :
    ∃ G ∈ K, ∃ V : Valuation G P' Ω', ∀ ψ ∈ S, ∀ x : G.World, PolyFormula.Satisfies ⟨G, V⟩ x ψ := by
  classical
  obtain ⟨T_K, hT_K⟩ := isElementaryFrameClass_iff.mp hK
  let L_d := modelLanguage τ P' Ω'; let ι := frameToModelLHom τ P' Ω'
  let toSent : PolyFormula τ P' Ω' → L_d.Sentence := fun ψ ↦ univSentence (stdTrans ψ)
  have hT_sat : (ι.onTheory T_K ∪ toSent '' S).IsSatisfiable := by
    refine isSatisfiable_union_image_of_finset (ι.onTheory T_K) toSent S fun Ψ hΨ ↦ ?_
    obtain ⟨G, hGK, V, hGV⟩ := hfin Ψ hΨ; let M_G : Model τ P' Ω' := ⟨G, V⟩
    let _ : L_d.Structure G.World := M_G.toStructure
    let _ : (frameLanguage τ).Structure G.World := G.toStructure
    have _ : ι.IsExpansionOn G.World := M_G.isExpansionOn_frameToModelLHom
    have hmod : G.World ⊨ (ι.onTheory T_K ∪ toSent '' (↑Ψ : Set _)) := by
      rw [Theory.model_union_iff]; refine ⟨(ι.onTheory_model T_K).mpr ((hT_K G).mp hGK), ?_⟩
      rw [Theory.model_iff]; rintro _ ⟨ψ, hψ_mem, rfl⟩
      rw [realize_univSentence]; exact fun x ↦ (realize_stdTrans_iff M_G x ψ).mpr (hGV ψ hψ_mem x)
    exact @Theory.Model.isSatisfiable L_d _ G.World G.nonempty M_G.toStructure hmod
  obtain ⟨M_sat⟩ := hT_sat
  let M_mod : Model.{u, max u w, max u w, max u w} τ P' Ω' := Model.ofStructure P' Ω' M_sat
  have hmod_full : (M_sat : Type (max u w)) ⊨ (ι.onTheory T_K ∪ toSent '' S) := M_sat.is_model
  rw [Theory.model_union_iff] at hmod_full
  have hN_TK : @Theory.Model (frameLanguage τ) M_sat M_mod.frame.toStructure T_K := by
    let _ : (frameLanguage τ).Structure M_sat := M_mod.frame.toStructure
    have _ : ι.IsExpansionOn M_sat := Model.isExpansionOn_ofStructure P' Ω' M_sat
    exact (ι.onTheory_model T_K).mp hmod_full.1
  refine ⟨M_mod.frame, (hT_K M_mod.frame).mpr hN_TK, M_mod.val, fun ψ hψ x ↦ ?_⟩
  have hsent : (M_sat : Type (max u w)) ⊨ toSent ψ := hmod_full.2.realize_of_mem _ ⟨ψ, hψ, rfl⟩
  rw [realize_univSentence] at hsent
  exact (realize_stdTrans_ofStructure_iff (M := M_sat) x ψ).mp (hsent x)

private theorem exists_saturated_extension_on_class {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, max u w} τ)} (hK : IsElementaryFrameClass K)
    {P' : Type (max u w)} {Ω' : Type (max u w)}
    (M₀ : Model.{u, max u w, max u w, max u w} τ P' Ω') (hM₀K : M₀.frame ∈ K) :
    ∃ (M_star : Model.{u, max u w, max u w, max u w} τ P' Ω')
      (e : M₀.frame.World → M_star.frame.World), M_star.frame ∈ K ∧
      (let _ := M_star.toStructure;
        (modelLanguage τ P' Ω').IsLambdaSaturated M_star.frame.World (ℵ₀ : Cardinal.{max u w})) ∧
      (∀ φ : PolyFormula τ P' Ω', (∀ y : M₀.frame.World, PolyFormula.Satisfies M₀ y φ) →
        ∀ x : M_star.frame.World, PolyFormula.Satisfies M_star x φ) ∧
      (∀ (y : M₀.frame.World) (φ : PolyFormula τ P' Ω'),
        PolyFormula.Satisfies M₀ y φ ↔ PolyFormula.Satisfies M_star (e y) φ) := by
  obtain ⟨T_K, hT_K⟩ := isElementaryFrameClass_iff.mp hK
  let L_d := modelLanguage τ P' Ω'; let ι := frameToModelLHom τ P' Ω'
  let _ : L_d.Structure M₀.frame.World := M₀.toStructure
  obtain ⟨N, strN, emb, hsat⟩ := FirstOrder.Language.exists_elementaryEmbedding_isLambdaSaturated
    L_d M₀.frame.World (ℵ₀ : Cardinal.{max u w})
  have _ : Nonempty N := emb.nonempty_iff.mpr M₀.frame.nonempty
  let M_star : Model.{u, max u w, max u w, max u w} τ P' Ω' := Model.ofStructure P' Ω' N
  have hM₀_onTK : M₀.frame.World ⊨ ι.onTheory T_K := by
    let _ : (frameLanguage τ).Structure M₀.frame.World := M₀.frame.toStructure
    have _ : ι.IsExpansionOn M₀.frame.World := M₀.isExpansionOn_frameToModelLHom
    exact (ι.onTheory_model T_K).mpr ((hT_K M₀.frame).mp hM₀K)
  have hN_onTK : N ⊨ ι.onTheory T_K := by
    rw [Theory.model_iff] at hM₀_onTK ⊢
    exact fun σ hσ ↦ (emb.map_sentence σ).mp (hM₀_onTK σ hσ)
  have hN_TK : @Theory.Model (frameLanguage τ) N M_star.frame.toStructure T_K := by
    let _ : (frameLanguage τ).Structure N := M_star.frame.toStructure
    have _ : ι.IsExpansionOn N := Model.isExpansionOn_ofStructure P' Ω' N
    exact (ι.onTheory_model T_K).mp hN_onTK
  have hsat' : (let _ := M_star.toStructure;
      L_d.IsLambdaSaturated M_star.frame.World (ℵ₀ : Cardinal.{max u w})) := by
    change @IsLambdaSaturated L_d N M_star.toStructure (ℵ₀ : Cardinal.{max u w})
    rw [Model.toStructure_ofStructure]; exact hsat
  refine ⟨M_star, fun y ↦ emb y, (hT_K M_star.frame).mpr hN_TK, hsat',
    fun φ hφ x ↦ ?_, fun y φ ↦ ?_⟩
  · have hM₀_sent : M₀.frame.World ⊨ univSentence (stdTrans φ) := by
      rw [realize_univSentence]; exact fun y ↦ (realize_stdTrans_iff M₀ y φ).mpr (hφ y)
    have hN_sent := (emb.map_sentence (univSentence (stdTrans φ))).mp hM₀_sent
    rw [realize_univSentence] at hN_sent
    exact (realize_stdTrans_ofStructure_iff (M := N) x φ).mp (hN_sent x)
  · rw [← realize_stdTrans_iff M₀ y φ, ← emb.map_formula (stdTrans φ) (fun _ : Unit ↦ y)]
    exact realize_stdTrans_ofStructure_iff (M := N) (emb y) φ

end DiagramsAndSaturationTools

section HybridGoldblattThomason

/-- **Lemma 4.13**: If an elementary frame class `K` validates no $\mathcal{H}_\tau(@)$-formula
refuted on `F`, then `reachableHybridDiagram F` is globally satisfiable on some `G ∈ K`. -/
theorem reachableHybridDiagram_satisfiable_on_class {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, max u w} τ)} (hK : IsElementaryFrameClass K)
    {P : Type v} {Ω : Type v'} [Infinite P] [Infinite Ω] (F : Frame.{u, max u w} τ)
    (hTh : ∀ φ : PolyFormula τ P Ω, φ.IsHybridAt →
      (∀ G ∈ K, ValidOnFrame G φ) → ValidOnFrame F φ) :
    ∃ G ∈ K, ∃ V : Valuation G (Set F.World) F.World,
      ∀ ψ ∈ reachableHybridDiagram F, ∀ x : G.World, PolyFormula.Satisfies ⟨G, V⟩ x ψ := by
  classical
  refine exists_model_of_finset_satisfiable_on_class hK (reachableHybridDiagram F) fun Ψ hΨ ↦ ?_
  let κ : PolyFormula τ (Set F.World) F.World := listConj Ψ.toList
  have hκ_hyb : κ.IsHybridAt := isHybridAt_listConj fun ψ hψ ↦
    isHybridAt_of_mem_reachableHybridDiagram (hΨ (Finset.mem_toList.mp hψ))
  have hnot_F : ¬ ValidOnFrame F κ.neg := by
    rw [validOnFrame_iff]; push Not; let w₀ : F.World := Classical.choice F.nonempty
    refine ⟨natVal F, w₀, ?_⟩
    rw [PolyFormula.satisfies_neg, Classical.not_not, satisfies_listConj]
    exact fun ψ hψ ↦ satisfies_natVal_of_mem_reachableHybridDiagram F (hΨ (Finset.mem_toList.mp hψ))
      w₀
  obtain ⟨φ₀, hφ₀_val, _, hφ₀_hyb, _, _⟩ :=
    exists_mapSymbols_validOnFrame_iff.{u, v, v', max u w} (P := P) (Ω := Ω) κ.neg
  have hnot_K : ¬ ∀ G ∈ K, ValidOnFrame G φ₀ := fun hall ↦
    hnot_F ((hφ₀_val F).mp (hTh φ₀ (hφ₀_hyb.mpr (PolyFormula.isHybridAt_neg.mpr hκ_hyb)) hall))
  push Not at hnot_K; obtain ⟨G, hGK, hnot_G⟩ := hnot_K
  have hnot_G' : ¬ ValidOnFrame G κ.neg := fun hGκ ↦ hnot_G ((hφ₀_val G).mpr hGκ)
  rw [validOnFrame_iff] at hnot_G'; push Not at hnot_G'; obtain ⟨V, x₀, hx₀⟩ := hnot_G'
  rw [PolyFormula.satisfies_neg, Classical.not_not, satisfies_listConj] at hx₀
  refine ⟨G, hGK, V, fun ψ hψ_mem x ↦ ?_⟩
  obtain ⟨v, bs, δ, _, rfl⟩ := hΨ hψ_mem
  simpa [PolyFormula.satisfies_at] using hx₀ _ (Finset.mem_toList.mpr hψ_mem)

/-- **Lemma 4.14**: If an $\aleph_0$-saturated model `M_star` globally satisfies `hybridDiagram F`,
then `F` is an ultrafilter morphic image of `M_star.frame`. -/
private theorem isUltrafilterMorphicImage_of_saturated_hybridDiagram {τ : SimilarityType.{u}}
    (F : Frame.{u, w₁} τ) (M_star : Model.{u, w₁, w₁, w₂} τ (Set F.World) F.World)
    (hsat : (let _ := M_star.toStructure;
      (modelLanguage τ (Set F.World) F.World).IsLambdaSaturated
        M_star.frame.World (ℵ₀ : Cardinal.{w₂})))
    (hdiag : ∀ δ ∈ hybridDiagram F, ∀ x : M_star.frame.World,
      PolyFormula.Satisfies M_star x δ) :
    IsUltrafilterMorphicImage F M_star.frame := by
  let _ := M_star.toStructure
  have hcompl (x : M_star.frame.World) (A : Set F.World) :
      PolyFormula.Satisfies M_star x (.var Aᶜ) ↔ ¬ PolyFormula.Satisfies M_star x (.var A) := by
    simpa using hdiag (PolyFormula.iff (.var Aᶜ) (.neg (.var A))) (Or.inl ⟨A, rfl⟩) x
  have hinter (x : M_star.frame.World) (A B : Set F.World) :
      PolyFormula.Satisfies M_star x (.var (A ∩ B)) ↔
        PolyFormula.Satisfies M_star x (.var A) ∧ PolyFormula.Satisfies M_star x (.var B) := by
    simpa using hdiag (PolyFormula.iff (.var (A ∩ B)) (.and (.var A) (.var B)))
      (Or.inr (Or.inl ⟨A, B, rfl⟩)) x
  have hmOp (x : M_star.frame.World) (Δ : τ.Op) (As : Fin (τ.arity Δ) → Set F.World) :
      PolyFormula.Satisfies M_star x (.var (mOp F Δ As)) ↔
        PolyFormula.Satisfies M_star x (.modal Δ (fun j ↦ .var (As j))) := by
    simpa using hdiag (PolyFormula.iff (.var (mOp F Δ As)) (.modal Δ (fun j ↦ .var (As j))))
      (Or.inr (Or.inr (Or.inl ⟨Δ, As, rfl⟩))) x
  have hnom (x : M_star.frame.World) (w : F.World) :
      x = M_star.val.nomVal w ↔ PolyFormula.Satisfies M_star x (.var {w}) := by
    simpa using hdiag (PolyFormula.iff (.nom w) (.var {w})) (Or.inr (Or.inr (Or.inr ⟨w, rfl⟩))) x
  have hnom_mem (v : F.World) (A : Set F.World) (hv : v ∈ A) :
      PolyFormula.Satisfies M_star (M_star.val.nomVal v) (.var A) := by
    have hsing : PolyFormula.Satisfies M_star (M_star.val.nomVal v) (.var ({v} ∩ A)) := by
      rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hv)]
      exact (hnom (M_star.val.nomVal v) v).mp rfl
    exact ((hinter (M_star.val.nomVal v) {v} A).mp hsing).2
  let f := ultrafilterOfBoolDiagram F M_star hcompl hinter
  have hbm := isBoundedMorphism_ultrafilterOfBoolDiagram F M_star hsat hcompl hinter hmOp
  have hsurj : Function.Surjective f := fun u ↦ by
    let I : Type w₂ := PEmpty.{w₂ + 1}
    have hI : #I < (ℵ₀ : Cardinal.{w₂}) := Cardinal.lt_aleph0_of_finite I
    let a : I → M_star.frame.World := PEmpty.elim
    let p : Set ((modelLanguage τ (Set F.World) F.World).Formula (I ⊕ Unit)) :=
      {ψ | ∃ A ∈ u, ∀ y : M_star.frame.World, PolyFormula.Satisfies M_star y (.var A) →
        ψ.Realize (Sum.elim a (fun _ : Unit ↦ y))}
    have h_top : ⊤ ∈ p := ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ by simp⟩
    have h_inf : ∀ ψ₁ ∈ p, ∀ ψ₂ ∈ p, ψ₁ ⊓ ψ₂ ∈ p := by
      rintro ψ₁ ⟨A₁, hA₁, h₁⟩ ψ₂ ⟨A₂, hA₂, h₂⟩
      refine ⟨A₁ ∩ A₂, Filter.inter_mem hA₁ hA₂, fun y hy ↦ ?_⟩
      obtain ⟨hy₁, hy₂⟩ := (hinter y A₁ A₂).mp hy
      exact Formula.realize_inf.mpr ⟨h₁ y hy₁, h₂ y hy₂⟩
    have h_fsat : ∀ ψ ∈ p, ∃ y : M_star.frame.World, ψ.Realize (Sum.elim a (fun _ ↦ y)) := by
      rintro ψ ⟨A, hA, hψ⟩; obtain ⟨v, hv⟩ := u.nonempty_of_mem hA
      exact ⟨M_star.val.nomVal v, hψ (M_star.val.nomVal v) (hnom_mem v A hv)⟩
    obtain ⟨y, hy⟩ := hsat.exists_realize_of_directed_one_type hI a p h_top h_inf h_fsat
    refine ⟨y, Ultrafilter.eq_of_le fun A hA ↦ ?_⟩
    let φA : (modelLanguage τ (Set F.World) F.World).Formula (I ⊕ Unit) :=
      Formula.relabel Sum.inr (stdTrans (τ := τ) (P := Set F.World) (Ω := F.World) (.var A))
    have hreal := hy φA ⟨A, hA, fun z hz ↦ by
      rw [Formula.realize_relabel]; exact (realize_stdTrans_iff M_star z (.var A)).mpr hz⟩
    rw [Formula.realize_relabel] at hreal
    exact (realize_stdTrans_iff M_star y (.var A)).mp hreal
  have hprin : ∀ w : F.World, ∃! x : M_star.frame.World, f x = pure w := fun w ↦
    ⟨M_star.val.nomVal w,
      Ultrafilter.eq_of_le fun A hA ↦ hnom_mem w A (Ultrafilter.mem_pure.mp hA),
      fun y hy ↦ (hnom y w).mpr (by change ({w} : Set F.World) ∈ f y; rw [hy]; simp)⟩
  rw [isUltrafilterMorphicImage_def]; exact ⟨f, hbm, hsurj, hprin⟩

/-- **Theorem 4.9** (`th:Goldblatt:Thomason:Hybrid`): An elementary class `K` of polyadic
`τ`-frames is $\mathcal{H}_\tau(@)$-definable if and only if it is closed under ultrafilter
morphic images and generated subframes. -/
theorem isHybridAtDefinableOn_iff_closed {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, max u w} τ)} (hK : IsElementaryFrameClass K)
    (P : Type v) (Ω : Type v') [Infinite P] [Infinite Ω] :
    IsHybridAtDefinableOn K P Ω ↔
      (∀ ⦃G F : Frame.{u, max u w} τ⦄, IsUltrafilterMorphicImage G F → F ∈ K → G ∈ K) ∧
      (∀ ⦃F' F : Frame.{u, max u w} τ⦄, IsGeneratedSubframe F' F → F ∈ K → F' ∈ K) := by
  refine ⟨fun hdef ↦ ⟨fun _ _ himg hF ↦ hdef.closed_ultrafilterMorphicImage himg hF,
      fun _ _ hsub hF ↦ hdef.closed_generatedSubframe hsub hF⟩, ?_⟩
  rintro ⟨h_ue, h_gsub⟩; rw [isHybridAtDefinableOn_iff]
  let Φ : Set (PolyFormula τ P Ω) := {φ | φ.IsHybridAt ∧ ValidOnClass K φ}
  refine ⟨Φ, fun _ hφ ↦ hφ.1, fun F ↦
    ⟨fun hFK ↦ validOnFrameSet_iff.mpr fun φ hφ ↦ validOnClass_iff.mp hφ.2 F hFK, fun hFΦ ↦ ?_⟩⟩
  have hTh : ∀ φ : PolyFormula τ P Ω, φ.IsHybridAt →
      (∀ G ∈ K, ValidOnFrame G φ) → ValidOnFrame F φ :=
    fun φ hhyb hall ↦ validOnFrameSet_iff.mp hFΦ φ ⟨hhyb, validOnClass_iff.mpr hall⟩
  obtain ⟨G, hGK, V, hGV⟩ := reachableHybridDiagram_satisfiable_on_class hK F hTh
  let W := F.World
  let hgen : IsGeneratedSubcarrier G (generatedSubcarrier G (Set.range V.nomVal)) :=
    isGeneratedSubcarrier_generatedSubcarrier G (Set.range_nonempty V.nomVal)
  let G' : Frame.{u, max u w} τ := G.induce _ hgen.nonempty
  let V' : Valuation G' (Set W) W := ⟨fun A ↦ Subtype.val ⁻¹' V.propVal A,
    fun w ↦ ⟨V.nomVal w, subset_generatedSubcarrier G _ ⟨w, rfl⟩⟩⟩
  let M' : Model.{u, max u w, max u w, max u w} τ (Set W) W := ⟨G', V'⟩
  have hM'_diag : ∀ δ ∈ hybridDiagram F, ∀ y : G'.World, PolyFormula.Satisfies M' y δ := by
    intro δ hδ y
    obtain ⟨_, ⟨v, rfl⟩, hpath⟩ := (mem_generatedSubcarrier_iff G _ y.1).mp y.2
    have hyG : PolyFormula.Satisfies ⟨G, V⟩ y.1 δ :=
      satisfies_of_reflTransGen_applyBoxes (M := ⟨G, V⟩) hpath fun bs ↦ by
        simpa [PolyFormula.satisfies_at] using
          hGV (PolyFormula.at v (applyBoxes bs δ)) ⟨v, bs, δ, hδ, rfl⟩ (V.nomVal v)
    exact (hgen.satisfies_induce_iff_of_isHybridAt (fun _ ↦ rfl) (fun _ ↦ rfl)
      (isHybridAt_of_mem_hybridDiagram hδ) y).mpr hyG
  obtain ⟨M_star, _, hG_star_K, hsat', hglob, _⟩ :=
    exists_saturated_extension_on_class hK M' (h_gsub hgen.isGeneratedSubframe_induce hGK)
  exact h_ue (isUltrafilterMorphicImage_of_saturated_hybridDiagram F M_star hsat'
    (fun δ hδ ↦ hglob δ (hM'_diag δ hδ))) hG_star_K

/-- **Theorem 4.1** (`th:tenCate-at-definable`, ten Cate 2005): An elementary class of binary
Kripke frames (`unaryType`) is $\mathcal{H}(@)$-definable if and only if it is closed under
ultrafilter morphic images and generated subframes. -/
theorem tenCate_isHybridAtDefinableOn_iff {K : Set (Frame.{0, w} unaryType)}
    (hK : IsElementaryFrameClass K) (P : Type v) (Ω : Type v') [Infinite P] [Infinite Ω] :
    IsHybridAtDefinableOn K P Ω ↔
      (∀ ⦃G F : Frame.{0, w} unaryType⦄, IsUltrafilterMorphicImage G F → F ∈ K → G ∈ K) ∧
      (∀ ⦃F' F : Frame.{0, w} unaryType⦄, IsGeneratedSubframe F' F → F ∈ K → F' ∈ K) :=
  isHybridAtDefinableOn_iff_closed.{0, v, v', w} hK P Ω

end HybridGoldblattThomason

section ModalGoldblattThomason

theorem IsModalDefinableOn.closed_disjUnionFrame {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, w} τ)} {P : Type v} {Ω : Type v'} (hdef : IsModalDefinableOn K P Ω)
    {ι : Type w} [Nonempty ι] {Fs : ι → Frame.{u, w} τ} (hFs : ∀ i, Fs i ∈ K) :
    disjUnionFrame Fs ∈ K := by
  obtain ⟨Φ, hmod, hspec⟩ := isModalDefinableOn_iff.mp hdef
  exact (hspec (disjUnionFrame Fs)).mpr (validOnFrameSet_iff.mpr fun φ hφ ↦
    (validOnFrame_disjUnionFrame_iff Fs (hmod φ hφ)).mpr
      fun i ↦ validOnFrameSet_iff.mp ((hspec (Fs i)).mp (hFs i)) φ hφ)

private def modalDiagram {τ : SimilarityType.{u}} (F : Frame.{u, w} τ) :
    Set (PolyFormula τ (Set F.World) PEmpty.{1}) :=
  {δ | (∃ A : Set F.World, δ = PolyFormula.iff (.var Aᶜ) (.neg (.var A))) ∨
    (∃ A B : Set F.World, δ = PolyFormula.iff (.var (A ∩ B)) (.and (.var A) (.var B))) ∨
    (∃ (Δ : τ.Op) (As : Fin (τ.arity Δ) → Set F.World),
      δ = PolyFormula.iff (.var (mOp F Δ As)) (.modal Δ (fun j ↦ .var (As j))))}

private theorem isModalOnly_of_mem_modalDiagram {τ : SimilarityType.{u}} {F : Frame.{u, w} τ}
    {δ : PolyFormula τ (Set F.World) PEmpty.{1}} (hδ : δ ∈ modalDiagram F) : δ.IsModalOnly := by
  rcases hδ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

private theorem satisfies_modalNatVal_of_mem_modalDiagram {τ : SimilarityType.{u}}
    (F : Frame.{u, w} τ) {δ : PolyFormula τ (Set F.World) PEmpty.{1}}
    (hδ : δ ∈ modalDiagram F) (x : F.World) :
    PolyFormula.Satisfies ⟨F, ⟨id, PEmpty.elim⟩⟩ x δ := by
  rcases hδ with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [mem_mOp_iff]

@[simp] private theorem mapSymbols_iff {τ : SimilarityType.{u}} {P₁ P₂ Ω₁ Ω₂ : Type*}
    (fP : P₁ → P₂) (fΩ : Ω₁ → Ω₂) (φ ψ : PolyFormula τ P₁ Ω₁) :
    (PolyFormula.iff φ ψ).mapSymbols fP fΩ =
      PolyFormula.iff (φ.mapSymbols fP fΩ) (ψ.mapSymbols fP fΩ) := by
  simp [PolyFormula.iff_def, PolyFormula.imp_def]

private theorem exists_injOn_vars_of_finite {α β : Type*} [Infinite α] {s : Set β}
    (hs : s.Finite) : ∃ f : β → α, Set.InjOn f s := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary α, Set.injOn_empty _⟩
  | @insert x s hx hs ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨a, ha⟩ := (Set.infinite_univ.sdiff (hs.image f)).nonempty
      refine ⟨fun y ↦ if y = x then a else f y, fun y hy z hz hyz ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hys <;>
        rcases Set.mem_insert_iff.mp hz with rfl | hzs
      · rfl
      · exfalso; have hne : z ≠ y := fun h ↦ hx (h ▸ hzs)
        simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hyz
        exact ha.2 ⟨z, hzs, hyz.symm⟩
      · exfalso; have hne : y ≠ z := fun h ↦ hx (h ▸ hys)
        simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ↓reduceIte] at hyz
        exact ha.2 ⟨y, hys, hyz⟩
      · simp only [ite_eq_right_iff.mpr fun h : y = x ↦ False.elim (hx (h ▸ hys)),
          ite_eq_right_iff.mpr fun h : z = x ↦ False.elim (hx (h ▸ hzs))] at hyz
        exact hf hys hzs hyz

private theorem exists_pointed_model_for_ultrafilter {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, max u w} τ)} (hK : IsElementaryFrameClass K)
    {P : Type v} {Ω : Type v'} [Infinite P] (F : Frame.{u, max u w} τ)
    (hTh : ∀ φ : PolyFormula τ P Ω, φ.IsModalOnly →
      (∀ G ∈ K, ValidOnFrame G φ) → ValidOnFrame F φ)
    (u : Ultrafilter F.World) :
    ∃ (G : Frame.{u, max u w} τ) (_ : G ∈ K)
      (V : Valuation G (Set F.World) PEmpty.{1}) (r : G.World),
      (∀ A ∈ u, PolyFormula.Satisfies ⟨G, V⟩ r (.var A)) ∧
      (∀ (bs : List (Σ Δ : τ.Op, Fin (τ.arity Δ)))
        (δ : PolyFormula τ (Set F.World) PEmpty.{1}),
        δ ∈ modalDiagram F → PolyFormula.Satisfies ⟨G, V⟩ r (applyBoxes bs δ)) := by
  classical
  let W := F.World; let Ω_r := ULift.{max u w} Unit; let rSym : Ω_r := ULift.up ()
  let Γ_u : Set (PolyFormula τ (Set W) PEmpty.{1}) :=
    {θ | (∃ A ∈ u, θ = .var A) ∨
      (∃ (bs : List (Σ Δ : τ.Op, Fin (τ.arity Δ))) (δ : PolyFormula τ (Set W) PEmpty.{1}),
        δ ∈ modalDiagram F ∧ θ = applyBoxes bs δ)}
  have hΓ_mod : ∀ θ ∈ Γ_u, θ.IsModalOnly := by
    rintro θ (⟨_, _, rfl⟩ | ⟨_, _, hδ, rfl⟩)
    · simp
    · simp [isModalOnly_of_mem_modalDiagram hδ]
  have hΓ_mem_u : ∀ θ ∈ Γ_u, θ.truthSet ⟨F, ⟨id, PEmpty.elim⟩⟩ ∈ u := by
    rintro θ (⟨A, hA, rfl⟩ | ⟨bs, δ, hδ, rfl⟩)
    · suffices heq : (PolyFormula.var A : PolyFormula τ (Set W) PEmpty.{1}).truthSet
          ⟨F, ⟨id, PEmpty.elim⟩⟩ = A by rw [heq]; exact hA
      ext x; simp [PolyFormula.truthSet_def]
    · suffices heq : (applyBoxes bs δ).truthSet ⟨F, ⟨id, PEmpty.elim⟩⟩ = Set.univ by
        rw [heq]; exact Filter.univ_mem
      ext x; simp only [PolyFormula.truthSet_def, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact satisfies_applyBoxes_of_global (M := ⟨F, ⟨id, PEmpty.elim⟩⟩)
        (satisfies_modalNatVal_of_mem_modalDiagram F hδ) bs x
  let toRoot : PolyFormula τ (Set W) PEmpty.{1} → PolyFormula τ (Set W) Ω_r :=
    fun θ ↦ PolyFormula.at rSym (θ.mapSymbols id PEmpty.elim)
  obtain ⟨G, hGK, V_mod, hGV⟩ :=
    exists_model_of_finset_satisfiable_on_class hK (toRoot '' Γ_u) fun Ψ hΨ ↦ by
      let pick : ∀ ψ ∈ Ψ, PolyFormula τ (Set W) PEmpty.{1} :=
        fun ψ hψ ↦ Classical.choose (hΨ hψ)
      let Θ : List (PolyFormula τ (Set W) PEmpty.{1}) :=
        Ψ.attach.toList.map fun s ↦ pick s.1 s.2
      have hΘ_mem : ∀ θ ∈ Θ, θ ∈ Γ_u := fun θ hθ ↦ by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hθ
        exact (Classical.choose_spec (hΨ s.2)).1
      let κ : PolyFormula τ (Set W) PEmpty.{1} := listConj Θ
      have hκ_mod : κ.IsModalOnly := isModalOnly_listConj fun θ hθ ↦ hΓ_mod θ (hΘ_mem θ hθ)
      have hκ_mem_u : κ.truthSet ⟨F, ⟨id, PEmpty.elim⟩⟩ ∈ u := by
        have hlist : ∀ l : List (PolyFormula τ (Set W) PEmpty.{1}), (∀ θ ∈ l, θ ∈ Γ_u) →
            (listConj l).truthSet ⟨F, ⟨id, PEmpty.elim⟩⟩ ∈ u := by
          intro l hl; induction l with
          | nil =>
              suffices heq : (listConj ([] : List (PolyFormula τ (Set W) PEmpty.{1}))).truthSet
                  ⟨F, ⟨id, PEmpty.elim⟩⟩ = Set.univ by rw [heq]; exact Filter.univ_mem
              ext; simp [listConj, PolyFormula.truthSet_def]
          | cons a l ih =>
              suffices heq : (listConj (a :: l)).truthSet ⟨F, ⟨id, PEmpty.elim⟩⟩ =
                  a.truthSet ⟨F, ⟨id, PEmpty.elim⟩⟩ ∩
                    (listConj l).truthSet ⟨F, ⟨id, PEmpty.elim⟩⟩ by
                rw [heq]; exact Filter.inter_mem (hΓ_mem_u a (hl a List.mem_cons_self))
                  (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))
              ext; simp [listConj, PolyFormula.truthSet_def]
        exact hlist Θ hΘ_mem
      obtain ⟨w₀, hw₀⟩ := u.nonempty_of_mem hκ_mem_u
      have hnot_F : ¬ ValidOnFrame F κ.neg := by
        rw [validOnFrame_iff]; push Not; refine ⟨⟨id, PEmpty.elim⟩, w₀, ?_⟩
        rw [PolyFormula.satisfies_neg, Classical.not_not]
        simpa [PolyFormula.truthSet_def] using hw₀
      obtain ⟨fP, hfP⟩ := exists_injOn_vars_of_finite (α := P) κ.neg.finite_vars
      have hfΩ : Set.InjOn (PEmpty.elim : PEmpty.{1} → Ω) κ.neg.noms := fun x _ ↦ PEmpty.elim x
      let φ₀ : PolyFormula τ P Ω := κ.neg.mapSymbols fP PEmpty.elim
      have hnot_K : ¬ ∀ G ∈ K, ValidOnFrame G φ₀ := fun hall ↦
        hnot_F ((validOnFrame_mapSymbols_of_injOn hfP hfΩ).mp
          (hTh φ₀ (by simp [φ₀, hκ_mod]) hall))
      push Not at hnot_K; obtain ⟨G₀, hG₀K, hnot_G₀⟩ := hnot_K
      have hnot_G₀' : ¬ ValidOnFrame G₀ κ.neg := fun hGκ ↦
        hnot_G₀ ((validOnFrame_mapSymbols_of_injOn hfP hfΩ).mpr hGκ)
      rw [validOnFrame_iff] at hnot_G₀'; push Not at hnot_G₀'
      obtain ⟨V₀, r₀, hr₀⟩ := hnot_G₀'
      rw [PolyFormula.satisfies_neg, Classical.not_not, satisfies_listConj] at hr₀
      let V_r : Valuation G₀ (Set W) Ω_r := ⟨V₀.propVal, fun _ ↦ r₀⟩
      refine ⟨G₀, hG₀K, V_r, fun ψ hψ x ↦ ?_⟩
      rw [← (Classical.choose_spec (hΨ hψ)).2]; dsimp only [toRoot]; rw [PolyFormula.satisfies_at]
      have hcomap : V_r.comap id PEmpty.elim = V₀ :=
        Valuation.ext (funext fun p ↦ Valuation.comap_propVal V_r id PEmpty.elim p)
          (funext fun i ↦ PEmpty.elim i)
      rw [← PolyFormula.satisfies_mapSymbols_comap V_r id PEmpty.elim r₀ (pick ψ hψ), hcomap]
      exact hr₀ (pick ψ hψ)
        (List.mem_map.mpr ⟨⟨ψ, hψ⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
  let V_out : Valuation G (Set W) PEmpty.{1} := V_mod.comap id PEmpty.elim
  let r_out : G.World := V_mod.nomVal rSym
  have hreal_θ : ∀ θ ∈ Γ_u, PolyFormula.Satisfies ⟨G, V_out⟩ r_out θ := fun θ hθ ↦ by
    have hsat_r := hGV (toRoot θ) ⟨θ, hθ, rfl⟩ r_out
    rw [PolyFormula.satisfies_at] at hsat_r
    exact (PolyFormula.satisfies_mapSymbols_comap V_mod id PEmpty.elim r_out θ).mpr hsat_r
  exact ⟨G, hGK, V_out, r_out, fun A hA ↦ hreal_θ (.var A) (Or.inl ⟨A, hA, rfl⟩),
    fun bs δ hδ ↦ hreal_θ (applyBoxes bs δ) (Or.inr ⟨bs, δ, hδ, rfl⟩)⟩

/-- **Theorem 4.8** (`th:GT`, Goldblatt--Thomason 1975): An elementary class `K` of polyadic
`τ`-frames is $\mathcal{L}_\tau$-definable if and only if it is closed under surjective bounded
morphisms, generated subframes, and nonempty disjoint unions, and reflects ultrafilter
extensions. -/
theorem isModalDefinableOn_iff_closed {τ : SimilarityType.{u}}
    {K : Set (Frame.{u, max u w} τ)} (hK : IsElementaryFrameClass K)
    (P : Type v) (Ω : Type v') [Infinite P] :
    IsModalDefinableOn K P Ω ↔
      (∀ ⦃F G : Frame.{u, max u w} τ⦄ (f : F.World → G.World),
        IsBoundedMorphism F G f → Function.Surjective f → F ∈ K → G ∈ K) ∧
      (∀ ⦃F' F : Frame.{u, max u w} τ⦄, IsGeneratedSubframe F' F → F ∈ K → F' ∈ K) ∧
      (∀ ⦃ι : Type (max u w)⦄ [Nonempty ι] (Fs : ι → Frame.{u, max u w} τ),
        (∀ i, Fs i ∈ K) → disjUnionFrame Fs ∈ K) ∧
      (∀ ⦃F : Frame.{u, max u w} τ⦄, F.ultrafilterExtension ∈ K → F ∈ K) := by
  refine ⟨fun hdef ↦
    ⟨fun _ _ _ hf hsurj hF ↦ hdef.closed_surjective_boundedMorphism hf hsurj hF,
     fun _ _ hsub hF ↦ hdef.closed_generatedSubframe hsub hF,
     fun _ _ _ hFs ↦ hdef.closed_disjUnionFrame hFs,
     fun _ hue ↦ hdef.reflects_ultrafilterExtension hue⟩, ?_⟩
  rintro ⟨h_bm, h_gsub, h_disj, h_ue_refl⟩; rw [isModalDefinableOn_iff]
  let Φ : Set (PolyFormula τ P Ω) := {φ | φ.IsModalOnly ∧ ValidOnClass K φ}
  refine ⟨Φ, fun _ hφ ↦ hφ.1, fun F ↦
    ⟨fun hFK ↦ validOnFrameSet_iff.mpr fun φ hφ ↦ validOnClass_iff.mp hφ.2 F hFK, fun hFΦ ↦ ?_⟩⟩
  have hTh : ∀ φ : PolyFormula τ P Ω, φ.IsModalOnly →
      (∀ G ∈ K, ValidOnFrame G φ) → ValidOnFrame F φ :=
    fun φ hmod hall ↦ validOnFrameSet_iff.mp hFΦ φ ⟨hmod, validOnClass_iff.mpr hall⟩
  let W := F.World
  choose G_u hG_uK V_u r_u hu_var hu_box using
    fun u : Ultrafilter W ↦ exists_pointed_model_for_ultrafilter hK F hTh u
  let hgen_u (u : Ultrafilter W) :
      IsGeneratedSubcarrier (G_u u) (generatedSubcarrier (G_u u) {r_u u}) :=
    isGeneratedSubcarrier_generatedSubcarrier (G_u u) (Set.singleton_nonempty (r_u u))
  let G'_u (u : Ultrafilter W) : Frame.{u, max u w} τ :=
    (G_u u).induce (generatedSubcarrier (G_u u) {r_u u}) (hgen_u u).nonempty
  let V'_u (u : Ultrafilter W) : Valuation (G'_u u) (Set W) PEmpty.{1} :=
    ⟨fun A ↦ Subtype.val ⁻¹' (V_u u).propVal A, PEmpty.elim⟩
  let r'_u (u : Ultrafilter W) : (G'_u u).World :=
    ⟨r_u u, subset_generatedSubcarrier (G_u u) {r_u u} rfl⟩
  have hG'_diag (u : Ultrafilter W) (δ : PolyFormula τ (Set W) PEmpty.{1})
      (hδ : δ ∈ modalDiagram F) (y : (G'_u u).World) :
      PolyFormula.Satisfies ⟨G'_u u, V'_u u⟩ y δ := by
    obtain ⟨_, rfl, hpath⟩ := (mem_generatedSubcarrier_iff (G_u u) _ y.1).mp y.2
    exact ((hgen_u u).satisfies_induce_iff_of_isHybridAt (fun _ ↦ rfl) (fun i ↦ PEmpty.elim i)
      (isModalOnly_of_mem_modalDiagram hδ).isHybridAt y).mpr
      (satisfies_of_reflTransGen_applyBoxes (M := ⟨G_u u, V_u u⟩) hpath fun bs ↦ hu_box u bs δ hδ)
  have _ : Nonempty (Ultrafilter W) := ⟨pure (Classical.choice F.nonempty)⟩
  let G_sum : Frame.{u, max u w} τ := disjUnionFrame G'_u
  have hG_sumK : G_sum ∈ K :=
    h_disj G'_u fun u ↦ h_gsub (hgen_u u).isGeneratedSubframe_induce (hG_uK u)
  let Ω_d := ULift.{max u w} Unit
  let V_sum : Valuation G_sum (Set W) Ω_d :=
    ⟨fun A ↦ {p : Σ u : Ultrafilter W, (G'_u u).World | p.2 ∈ (V'_u p.1).propVal A},
      fun _ ↦ Classical.choice G_sum.nonempty⟩
  let M_sum : Model.{u, max u w, max u w, max u w} τ (Set W) Ω_d := ⟨G_sum, V_sum⟩
  have hM_sum_diag : ∀ δ ∈ modalDiagram F, ∀ p : G_sum.World,
      PolyFormula.Satisfies M_sum p (δ.mapSymbols id PEmpty.elim) := by
    rintro δ hδ ⟨u, y⟩
    let V'_u_d : Valuation (G'_u u) (Set W) Ω_d :=
      ⟨(V'_u u).propVal, fun _ ↦ Classical.choice (G'_u u).nonempty⟩
    have hcomap : V'_u_d.comap id PEmpty.elim = V'_u u :=
      Valuation.ext (funext fun p ↦ Valuation.comap_propVal V'_u_d id PEmpty.elim p)
        (funext fun i ↦ PEmpty.elim i)
    have hsat_u : PolyFormula.Satisfies ⟨G'_u u, V'_u_d⟩ y (δ.mapSymbols id PEmpty.elim) := by
      rw [← PolyFormula.satisfies_mapSymbols_comap V'_u_d id PEmpty.elim y δ, hcomap]
      exact hG'_diag u δ hδ y
    exact ((isBoundedMorphism_sigmaMk G'_u u).satisfies_iff_of_isModalOnly (VG := V_sum)
      (VF := V'_u_d) (fun _ ↦ rfl) (by simp [isModalOnly_of_mem_modalDiagram hδ]) y).mp hsat_u
  have hM_sum_root (u : Ultrafilter W) (A : Set W) (hA : A ∈ u) :
      PolyFormula.Satisfies M_sum ⟨u, r'_u u⟩ (.var A) := by
    have huA := hu_var u A hA; rw [PolyFormula.satisfies_var] at huA ⊢; exact huA
  obtain ⟨M_star, e, hG_star_K, hsat', hglob, hpt⟩ :=
    exists_saturated_extension_on_class hK M_sum hG_sumK
  have hM_star_diag := fun δ (hδ : δ ∈ modalDiagram F) ↦ hglob _ (hM_sum_diag δ hδ)
  have hcompl (x : M_star.frame.World) (A : Set W) :
      PolyFormula.Satisfies M_star x (.var Aᶜ) ↔ ¬ PolyFormula.Satisfies M_star x (.var A) := by
    simpa using hM_star_diag (PolyFormula.iff (.var Aᶜ) (.neg (.var A))) (Or.inl ⟨A, rfl⟩) x
  have hinter (x : M_star.frame.World) (A B : Set W) :
      PolyFormula.Satisfies M_star x (.var (A ∩ B)) ↔
        PolyFormula.Satisfies M_star x (.var A) ∧ PolyFormula.Satisfies M_star x (.var B) := by
    simpa using hM_star_diag (PolyFormula.iff (.var (A ∩ B)) (.and (.var A) (.var B)))
      (Or.inr (Or.inl ⟨A, B, rfl⟩)) x
  have hmOp (x : M_star.frame.World) (Δ : τ.Op) (As : Fin (τ.arity Δ) → Set W) :
      PolyFormula.Satisfies M_star x (.var (mOp F Δ As)) ↔
        PolyFormula.Satisfies M_star x (.modal Δ (fun j ↦ .var (As j))) := by
    simpa using hM_star_diag (PolyFormula.iff (.var (mOp F Δ As)) (.modal Δ (fun j ↦ .var (As j))))
      (Or.inr (Or.inr ⟨Δ, As, rfl⟩)) x
  let f := ultrafilterOfBoolDiagram F M_star hcompl hinter
  have hbm := isBoundedMorphism_ultrafilterOfBoolDiagram F M_star hsat' hcompl hinter hmOp
  have hsurj : Function.Surjective f := fun u ↦
    ⟨e ⟨u, r'_u u⟩, Ultrafilter.eq_of_le fun A hA ↦
      (hpt ⟨u, r'_u u⟩ (.var A)).mp (hM_sum_root u A hA)⟩
  exact h_ue_refl (h_bm f hbm hsurj hG_star_K)

end ModalGoldblattThomason

section BetweennessFrameClassesAndTheorem712

/-- Extract the ternary betweenness relation `B x y z := F.rel PUnit.unit y ![x, z]` from a
`betaType`-frame `F`. -/
@[expose, reducible]
def Frame.toBetweenness (F : Frame.{0, w} betaType) :
    F.World → F.World → F.World → Prop := fun x y z ↦ F.rel PUnit.unit y ![x, z]

@[simp] theorem Frame.toBetweenness_ofBetweenness {W : Type w} [Nonempty W]
    (B : W → W → W → Prop) : (Frame.ofBetweenness B).toBetweenness = B := by rfl
@[simp] theorem Frame.ofBetweenness_toBetweenness (F : Frame.{0, w} betaType) :
    Frame.ofBetweenness F.toBetweenness = F := by
  cases F with | mk World relSet =>
    rw [Frame.ofBetweenness_def]; dsimp [Frame.toBetweenness]; congr; ext Δ ⟨w, args⟩; cases Δ
    have h : ![args 0, args 1] = args := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    simp only [Set.mem_ofPred_eq, Frame.rel_def, h]

/-- The class `LBWE` of linear betweenness `betaType`-frames without endpoints. -/
def lbweFrameClass : Set (Frame.{0, w} betaType) := {F | IsLBWE F.toBetweenness}
theorem lbweFrameClass_def :
    lbweFrameClass.{w} = {F : Frame.{0, w} betaType | IsLBWE F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_lbweFrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ lbweFrameClass ↔ IsLBWE F.toBetweenness := by rfl

/-- The class `DLBWE` of dense linear betweenness `betaType`-frames without endpoints. -/
def dlbweFrameClass : Set (Frame.{0, w} betaType) := {F | IsDLBWE F.toBetweenness}
theorem dlbweFrameClass_def :
    dlbweFrameClass.{w} = {F : Frame.{0, w} betaType | IsDLBWE F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_dlbweFrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ dlbweFrameClass ↔ IsDLBWE F.toBetweenness := by rfl

/-- The class `CDLBWE` of Dedekind-complete dense linear betweenness `betaType`-frames without
endpoints. -/
def cdlbweFrameClass : Set (Frame.{0, w} betaType) := {F | IsCDLBWE F.toBetweenness}
theorem cdlbweFrameClass_def :
    cdlbweFrameClass.{w} = {F : Frame.{0, w} betaType | IsCDLBWE F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_cdlbweFrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ cdlbweFrameClass ↔ IsCDLBWE F.toBetweenness := by rfl

/-- The class `SCDLBWE` of separable Dedekind-complete dense linear betweenness `betaType`-frames
without endpoints. -/
def scdlbweFrameClass : Set (Frame.{0, w} betaType) := {F | IsSCDLBWE F.toBetweenness}
theorem scdlbweFrameClass_def :
    scdlbweFrameClass.{w} = {F : Frame.{0, w} betaType | IsSCDLBWE F.toBetweenness} := by rfl
@[simp, grind =] theorem mem_scdlbweFrameClass_iff {F : Frame.{0, w} betaType} :
    F ∈ scdlbweFrameClass ↔ IsSCDLBWE F.toBetweenness := by rfl

private def betaRelSym : (frameLanguage betaType).Relations 3 := ⟨PUnit.unit, rfl⟩
private def relBet {α : Type} (a b c : α) : (frameLanguage betaType).Formula α :=
  Relations.formula betaRelSym ![Term.var b, Term.var a, Term.var c]
private def eqVar {α : Type} (a b : α) : (frameLanguage betaType).Formula α :=
  Term.equal (Term.var a) (Term.var b)

private theorem realize_relBet (F : Frame.{0, w} betaType) {α : Type} (a b c : α)
    (v : α → F.World) : @Formula.Realize (frameLanguage betaType) F.World F.toStructure α
      (relBet a b c) v ↔ F.toBetweenness (v a) (v b) (v c) := by
  let _ := F.toStructure; rw [relBet, Formula.realize_rel, Frame.relMap_iff]
  have hargs : (fun j : Fin 2 ↦ Term.realize (L := frameLanguage betaType) v
      ((![Term.var b, Term.var a, Term.var c] : Fin 3 → (frameLanguage betaType).Term α)
        ⟨j.1 + 1, by omega⟩)) = ![v a, v c] := funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  rw [hargs]; rfl
private theorem realize_eqVar (F : Frame.{0, w} betaType) {α : Type} (a b : α) (v : α → F.World) :
    @Formula.Realize (frameLanguage betaType) F.World F.toStructure α (eqVar a b) v ↔ v a = v b :=
  by let _ := F.toStructure; rw [eqVar, Formula.realize_equal, Term.realize_var, Term.realize_var]
private noncomputable def univClosure {β : Type} [Finite β]
    (φ : (frameLanguage betaType).Formula β) : (frameLanguage betaType).Sentence :=
  Formula.iAlls β (φ.relabel Sum.inr)
private theorem realize_univClosure (F : Frame.{0, w} betaType) {β : Type} [Finite β]
    (φ : (frameLanguage betaType).Formula β) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure (univClosure φ) ↔
      ∀ v : β → F.World, @Formula.Realize (frameLanguage betaType) F.World F.toStructure β φ v := by
  let _ := F.toStructure; rw [univClosure, Sentence.Realize, Formula.realize_iAlls]
  exact forall_congr' fun v ↦ by rw [Formula.realize_relabel]; rfl
private theorem realize_frameSent_inf (F : Frame.{0, w} betaType)
    (σ₁ σ₂ : (frameLanguage betaType).Sentence) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure (σ₁ ⊓ σ₂) ↔
      @Sentence.Realize (frameLanguage betaType) F.World F.toStructure σ₁ ∧
      @Sentence.Realize (frameLanguage betaType) F.World F.toStructure σ₂ := by
  let _ := F.toStructure; exact Sentence.realize_inf F.World

private noncomputable def sentB1 : (frameLanguage betaType).Sentence := univClosure (β := Fin 3)
  ((relBet 0 1 2).imp ((eqVar 0 1).not ⊓ ((eqVar 0 2).not ⊓ (eqVar 1 2).not)))
private noncomputable def sentB2 : (frameLanguage betaType).Sentence :=
  univClosure (β := Fin 3) ((relBet 0 1 2).imp (relBet 2 1 0))
private noncomputable def sentB3 : (frameLanguage betaType).Sentence :=
  univClosure (β := Fin 3) ((relBet 0 1 2).imp (relBet 0 2 1).not)
private noncomputable def sentB4 : (frameLanguage betaType).Sentence :=
  univClosure (β := Fin 4) ((relBet 0 1 2).imp ((relBet 1 2 3).imp (relBet 0 1 3)))
private noncomputable def sentB5 : (frameLanguage betaType).Sentence :=
  univClosure (β := Fin 4) ((relBet 0 1 2).imp ((relBet 1 3 2).imp (relBet 0 1 3)))
private noncomputable def sentB6 : (frameLanguage betaType).Sentence :=
  univClosure (β := Fin 3) (((eqVar 0 1).not ⊓ ((eqVar 0 2).not ⊓ (eqVar 1 2).not)).imp
    (relBet 0 1 2 ⊔ (relBet 0 2 1 ⊔ relBet 1 0 2)))
private noncomputable def sentB7 : (frameLanguage betaType).Sentence :=
  univClosure (β := Unit) (Formula.iExs (Fin 2) (relBet (Sum.inr 0) (Sum.inl ()) (Sum.inr 1)))
private noncomputable def sentB8 : (frameLanguage betaType).Sentence := univClosure (β := Fin 2)
  ((eqVar 0 1).not.imp (Formula.iExs Unit (relBet (Sum.inl 0) (Sum.inr ()) (Sum.inl 1))))
private noncomputable def sentLBWE : (frameLanguage betaType).Sentence :=
  sentB1 ⊓ (sentB2 ⊓ (sentB3 ⊓ (sentB4 ⊓ (sentB5 ⊓ (sentB6 ⊓ sentB7)))))

private theorem realize_sentB1_iff (F : Frame.{0, w} betaType) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure sentB1 ↔
      IsB1 F.toBetweenness := by
  let _ := F.toStructure; rw [sentB1, realize_univClosure F, isB1_iff]
  have hF (v : Fin 3 → F.World) :
      ((relBet 0 1 2).imp ((eqVar 0 1).not ⊓ ((eqVar 0 2).not ⊓ (eqVar 1 2).not))).Realize v ↔
        (F.toBetweenness (v 0) (v 1) (v 2) → PairwiseDistinct (v 0) (v 1) (v 2)) := by
    rw [Formula.realize_imp, realize_relBet F, Formula.realize_inf, Formula.realize_inf,
      Formula.realize_not, Formula.realize_not, Formula.realize_not, realize_eqVar F,
      realize_eqVar F, realize_eqVar F, pairwiseDistinct_iff]
  simp only [hF]; exact ⟨fun h x y z ↦ h ![x, y, z], fun h xs ↦ h (xs 0) (xs 1) (xs 2)⟩
private theorem realize_sentB2_iff (F : Frame.{0, w} betaType) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure sentB2 ↔
      IsB2 F.toBetweenness := by
  let _ := F.toStructure; rw [sentB2, realize_univClosure F, isB2_iff]
  simp only [Formula.realize_imp, realize_relBet F]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h xs ↦ h (xs 0) (xs 1) (xs 2)⟩
private theorem realize_sentB3_iff (F : Frame.{0, w} betaType) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure sentB3 ↔
      IsB3 F.toBetweenness := by
  let _ := F.toStructure; rw [sentB3, realize_univClosure F, isB3_iff]
  simp only [Formula.realize_imp, Formula.realize_not, realize_relBet F]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h xs ↦ h (xs 0) (xs 1) (xs 2)⟩
private theorem realize_sentB4_iff (F : Frame.{0, w} betaType) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure sentB4 ↔
      IsB4 F.toBetweenness := by
  let _ := F.toStructure; rw [sentB4, realize_univClosure F, isB4_iff]
  simp only [Formula.realize_imp, realize_relBet F]
  exact ⟨fun h x y z u ↦ h ![x, y, z, u], fun h xs ↦ h (xs 0) (xs 1) (xs 2) (xs 3)⟩
private theorem realize_sentB5_iff (F : Frame.{0, w} betaType) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure sentB5 ↔
      IsB5 F.toBetweenness := by
  let _ := F.toStructure; rw [sentB5, realize_univClosure F, isB5_iff]
  simp only [Formula.realize_imp, realize_relBet F]
  exact ⟨fun h x y z u ↦ h ![x, y, z, u], fun h xs ↦ h (xs 0) (xs 1) (xs 2) (xs 3)⟩
private theorem realize_sentB6_iff (F : Frame.{0, w} betaType) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure sentB6 ↔
      IsB6 F.toBetweenness := by
  let _ := F.toStructure; rw [sentB6, realize_univClosure F, isB6_iff]
  have hF (v : Fin 3 → F.World) :
      (((eqVar 0 1).not ⊓ ((eqVar 0 2).not ⊓ (eqVar 1 2).not)).imp
        (relBet 0 1 2 ⊔ (relBet 0 2 1 ⊔ relBet 1 0 2))).Realize v ↔
        (PairwiseDistinct (v 0) (v 1) (v 2) → F.toBetweenness (v 0) (v 1) (v 2) ∨
          F.toBetweenness (v 0) (v 2) (v 1) ∨ F.toBetweenness (v 1) (v 0) (v 2)) := by
    rw [Formula.realize_imp, Formula.realize_inf, Formula.realize_inf, Formula.realize_not,
      Formula.realize_not, Formula.realize_not, realize_eqVar F, realize_eqVar F, realize_eqVar F,
      Formula.realize_sup, Formula.realize_sup, realize_relBet F, realize_relBet F,
      realize_relBet F, pairwiseDistinct_iff]
  simp only [hF]; exact ⟨fun h x y z ↦ h ![x, y, z], fun h xs ↦ h (xs 0) (xs 1) (xs 2)⟩
private theorem realize_sentB7_iff (F : Frame.{0, w} betaType) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure sentB7 ↔
      IsB7 F.toBetweenness := by
  let _ := F.toStructure; rw [sentB7, realize_univClosure F, isB7_iff]
  simp only [Formula.realize_iExs, realize_relBet F, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h y ↦ let ⟨w, hw⟩ := h (fun _ ↦ y); ⟨w 0, w 1, hw⟩,
    fun h v ↦ let ⟨x, z, hB⟩ := h (v ()); ⟨![x, z], hB⟩⟩

private theorem realize_sentLBWE_iff (F : Frame.{0, w} betaType) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure sentLBWE ↔
      IsLBWE F.toBetweenness := by
  rw [sentLBWE, realize_frameSent_inf, realize_frameSent_inf, realize_frameSent_inf,
    realize_frameSent_inf, realize_frameSent_inf, realize_frameSent_inf,
    realize_sentB1_iff, realize_sentB2_iff, realize_sentB3_iff, realize_sentB4_iff,
    realize_sentB5_iff, realize_sentB6_iff, realize_sentB7_iff, isLBWE_iff]

private theorem realize_sentB8_iff (F : Frame.{0, w} betaType) :
    @Sentence.Realize (frameLanguage betaType) F.World F.toStructure sentB8 ↔
      IsB8 F.toBetweenness := by
  let _ := F.toStructure; rw [sentB8, realize_univClosure F, isB8_iff]
  simp only [Formula.realize_imp, Formula.realize_not, Formula.realize_iExs,
    realize_eqVar F, realize_relBet F, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h x z hxz ↦ let ⟨w, hw⟩ := h ![x, z] hxz; ⟨w (), hw⟩,
    fun h v hv ↦ let ⟨y, hy⟩ := h (v 0) (v 1) hv; ⟨fun _ ↦ y, hy⟩⟩

theorem isFOSentenceFrameClass_lbweFrameClass : IsFOSentenceFrameClass (lbweFrameClass.{w}) :=
  isFOSentenceFrameClass_iff.mpr ⟨sentLBWE, fun F ↦ (realize_sentLBWE_iff F).symm⟩
theorem isElementaryFrameClass_lbweFrameClass : IsElementaryFrameClass (lbweFrameClass.{w}) :=
  isFOSentenceFrameClass_lbweFrameClass.isElementaryFrameClass
theorem isFOSentenceFrameClass_dlbweFrameClass : IsFOSentenceFrameClass (dlbweFrameClass.{w}) :=
  isFOSentenceFrameClass_iff.mpr ⟨sentLBWE ⊓ sentB8, fun F ↦ by
    rw [mem_dlbweFrameClass_iff, isDLBWE_iff]
    exact ((realize_frameSent_inf F _ _).trans
      (and_congr (realize_sentLBWE_iff F) (realize_sentB8_iff F))).symm⟩
theorem isElementaryFrameClass_dlbweFrameClass : IsElementaryFrameClass (dlbweFrameClass.{w}) :=
  isFOSentenceFrameClass_dlbweFrameClass.isElementaryFrameClass

private theorem isCDLBWE_of_equiv {W₁ : Type*} {W₂ : Type*} {B₁ : W₁ → W₁ → W₁ → Prop}
    {B₂ : W₂ → W₂ → W₂ → Prop} (e : W₁ ≃ W₂) (hB : ∀ x y z, B₁ x y z ↔ B₂ (e x) (e y) (e z))
    (h : IsCDLBWE B₂) : IsCDLBWE B₁ := by
  simp only [isCDLBWE_iff, isDLBWE_iff, isLBWE_iff, isB1_iff, isB2_iff, isB3_iff, isB4_iff,
    isB5_iff, isB6_iff, isB7_iff, isB8_iff, isB9_iff, pairwiseDistinct_iff] at h ⊢
  rcases h with ⟨⟨⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩, hb8⟩, hb9⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y z hxyz; obtain ⟨h1, h2, h3⟩ := hb1 _ _ _ ((hB x y z).mp hxyz)
    exact ⟨fun q ↦ h1 (congrArg e q), fun q ↦ h2 (congrArg e q), fun q ↦ h3 (congrArg e q)⟩
  · exact fun x y z hxyz ↦ (hB z y x).mpr (hb2 _ _ _ ((hB x y z).mp hxyz))
  · exact fun x y z h1 h2 ↦ hb3 _ _ _ ((hB x y z).mp h1) ((hB x z y).mp h2)
  · exact fun x y z u h1 h2 ↦ (hB x y u).mpr (hb4 _ _ _ _ ((hB x y z).mp h1) ((hB y z u).mp h2))
  · exact fun x y z u h1 h2 ↦ (hB x y u).mpr (hb5 _ _ _ _ ((hB x y z).mp h1) ((hB y u z).mp h2))
  · intro x y z ⟨h1, h2, h3⟩
    rcases hb6 (e x) (e y) (e z) ⟨e.injective.ne h1, e.injective.ne h2, e.injective.ne h3⟩ with
      hb | hb | hb
    · exact Or.inl ((hB x y z).mpr hb)
    · exact Or.inr (Or.inl ((hB x z y).mpr hb))
    · exact Or.inr (Or.inr ((hB y x z).mpr hb))
  · intro y; obtain ⟨x', z', hxz'⟩ := hb7 (e y)
    exact ⟨e.symm x', e.symm z', (hB _ _ _).mpr (by simpa using hxz')⟩
  · intro x z hxz; obtain ⟨y', hy'⟩ := hb8 (e x) (e z) (e.injective.ne hxz)
    exact ⟨e.symm y', (hB _ _ _).mpr (by simpa using hy')⟩
  · intro X Y ⟨w₀, hw₀⟩
    obtain ⟨u', hu'⟩ := hb9 (e '' X) (e '' Y) ⟨e w₀, by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (hB w₀ x y).mp (hw₀ x hx y hy)⟩
    refine ⟨e.symm u', fun x hx y hy hxu hyu ↦ (hB x (e.symm u') y).mpr ?_⟩
    simpa using hu' (e x) ⟨x, hx, rfl⟩ (e y) ⟨y, hy, rfl⟩
      (fun q ↦ hxu (by simp [← q])) (fun q ↦ hyu (by simp [← q]))

/-- **Theorem 7.12**: The class `CDLBWE` is not definable in $\mathcal{H}_\beta(@, \mathsf{E})$ by
pure formulas (`main.tex:1078-1080`). -/
theorem not_isPureHybridAtExDefinableOn_cdlbweFrameClass (P : Type v) (Ω : Type v') :
    ¬ IsPureHybridAtExDefinableOn (cdlbweFrameClass.{w}) P Ω := by
  intro hdef; obtain ⟨Φ, hPure, hspec⟩ := isPureHybridAtExDefinableOn_iff.mp hdef
  let L := frameLanguage betaType
  let T_Φ : L.Theory := {σ | ∃ (φ : PolyFormula betaType P Ω) (hφ : φ ∈ Φ),
    σ = pureFrameSentence φ (hPure φ hφ)}
  have hT_Φ_iff (F : Frame.{0, w} betaType) :
      (let _ := F.toStructure; F.World ⊨ T_Φ) ↔ F ∈ cdlbweFrameClass.{w} := by
    let _ := F.toStructure; rw [Theory.model_iff, hspec F, validOnFrameSet_iff]
    exact ⟨fun h φ hφ ↦ (realize_pureFrameSentence_iff F φ (hPure φ hφ)).mp (h _ ⟨φ, hφ, rfl⟩),
      by rintro h _ ⟨φ, hφ, rfl⟩; exact (realize_pureFrameSentence_iff F φ _).mpr (h φ hφ)⟩
  let M : Type w := ULift.{w} ℝ
  have _ : Nonempty M := ⟨ULift.up 0⟩
  have _ : Infinite M := Infinite.of_injective (fun n : ℕ ↦ ULift.up (n : ℝ))
    fun _ _ h ↦ Nat.cast_injective (ULift.up.inj h)
  let B_M : M → M → M → Prop := fun x y z ↦ betweenOfLt x.down y.down z.down
  have hCD_M : IsCDLBWE B_M := isCDLBWE_of_equiv
    ⟨ULift.down, ULift.up, fun _ ↦ rfl, fun _ ↦ rfl⟩ (fun _ _ _ ↦ Iff.rfl) isSCDLBWE_real.toIsCDLBWE
  let F_M : Frame.{0, w} betaType := Frame.ofBetweenness B_M
  let _ : L.Structure M := F_M.toStructure
  have hM_mod : M ⊨ T_Φ := (hT_Φ_iff F_M).mpr hCD_M
  have _ : Subsingleton L.Symbols := ⟨fun
    | Sum.inl ⟨_, f⟩, _ => PEmpty.elim f | _, Sum.inl ⟨_, g⟩ => PEmpty.elim g
    | Sum.inr ⟨_, ⟨⟨⟩, rfl⟩⟩, Sum.inr ⟨_, ⟨⟨⟩, rfl⟩⟩ => rfl⟩
  have hL_card : L.card ≤ (ℵ₀ : Cardinal.{0}) := (Cardinal.lt_aleph0_of_finite L.Symbols).le
  obtain ⟨S, _, hS_card⟩ := FirstOrder.Language.exists_elementarySubstructure_card_eq
    (L := L) (M := M) (∅ : Set M) (ℵ₀ : Cardinal.{w}) le_rfl (by simp)
    (by simpa [Cardinal.lift_le_aleph0] using hL_card) (by simp [Cardinal.aleph0_le_mk])
  have hS_card' : #(S : Type w) = (ℵ₀ : Cardinal.{w}) := by simpa [Cardinal.lift_id] using hS_card
  have _ : Nonempty S :=
    Cardinal.mk_ne_zero_iff.mp (by rw [hS_card']; exact Cardinal.aleph0_ne_zero)
  have hS_cnt : Countable S := Cardinal.mk_le_aleph0_iff.mp hS_card'.le
  let F_S : Frame.{0, w} betaType := Frame.ofBetweenness (fun x y z : S ↦ B_M x.1 y.1 z.1)
  have hF_S_str : F_S.toStructure = (inferInstance : L.Structure S) :=
    Structure.ext (funext fun _ ↦ funext fun f ↦ PEmpty.elim f)
      (funext fun _ ↦ funext fun ⟨⟨⟩, h⟩ ↦ funext fun _ ↦ by subst h; rfl)
  have hS_mod : (let _ := F_S.toStructure; (S : Type w) ⊨ T_Φ) := by
    rw [hF_S_str, Theory.model_iff]; exact fun σ hσ ↦
      (S.subtype.map_sentence σ).mpr (hM_mod.realize_of_mem σ hσ)
  exact not_countable_of_isCDLBWE ((hT_Φ_iff F_S).mp hS_mod) hS_cnt

end BetweennessFrameClassesAndTheorem712

end Papers.arxiv_2410_20837

end
