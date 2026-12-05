module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrea Montoli,
   Diana Rodelo, Tim Van der Linden, "A comparison between weakly protomodular and protomodular
   objects in unital categories", arXiv:2409.19076, https://arxiv.org/abs/2409.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19076.Rewriting

/-!
# Free-Generator Coproduct of Left Pseudocancellative Magmas (`arXiv:2409.19076`, §2)

Term rewriting construction of the coproduct `CoprodFreeOneLPM X` (`F(z) + X`) of a left
pseudocancellative magma `X` with a single free generator, canonical normal forms, and universal
property (`arXiv:2409.19076`, L264–283):

1. **Coproduct term algebra (`CoprodLPMTerm`, `CoprodLPMTerm.embedX`, `CoprodLPMTerm.eval`,
   `CoprodLPMTerm.weight`, `CoprodLPMTerm.numGen`)**:
   syntax trees over `(1, gen, ofX a, *, ldiv)` where `a : {x : X // x ≠ 1}`, canonical embedding
   `embedX : X → CoprodLPMTerm X`, universal evaluation into arbitrary LPMs, and operation weight.
2. **Terminating and confluent rewriting (`CoprodLPMTerm.Step`)**:
   one-step reduction orienting LPM cancellation and unit laws together with multiplication and
   left-division tables on `ofX` (including `ofX a \ 1 → embedX (ldiv a 1)`); evaluation invariance,
   strict weight decrease, strong normalization (`isTerminating_step`), local confluence
   (`isLocallyConfluent_step`), global confluence (`isConfluent_step`), and canonical normal forms
   (`CoprodLPMTerm.nf`).
3. **Free-generator coproduct (`CoprodFreeOneLPM`)**:
   quotient construction `CoprodFreeOneLPM X := Quot (CoprodLPMTerm.Step (X := X))` with its
   `LeftPseudocancellativeMagma` structure, canonical injections `inl : FreeLPM Unit →ₗₚₘ
   CoprodFreeOneLPM X` and `inr : X →ₗₚₘ CoprodFreeOneLPM X`, universal copairing `coprodDesc`,
   generator-evaluation homomorphism `fold`, and canonical normal forms.

## Main declarations

- `Papers.arxiv_2409_19076.CoprodLPMTerm`, `Papers.arxiv_2409_19076.CoprodLPMTerm.Step`,
  `Papers.arxiv_2409_19076.CoprodLPMTerm.isTerminating_step`,
  `Papers.arxiv_2409_19076.CoprodLPMTerm.isLocallyConfluent_step`,
  `Papers.arxiv_2409_19076.CoprodLPMTerm.isConfluent_step`,
  `Papers.arxiv_2409_19076.CoprodLPMTerm.nf`: terminating and confluent coproduct rewriting
  system.
- `Papers.arxiv_2409_19076.CoprodFreeOneLPM`, `Papers.arxiv_2409_19076.CoprodFreeOneLPM.gen`,
  `Papers.arxiv_2409_19076.CoprodFreeOneLPM.inl`,
  `Papers.arxiv_2409_19076.CoprodFreeOneLPM.inr`,
  `Papers.arxiv_2409_19076.CoprodFreeOneLPM.coprodDesc`,
  `Papers.arxiv_2409_19076.CoprodFreeOneLPM.coprodHom_ext`,
  `Papers.arxiv_2409_19076.CoprodFreeOneLPM.fold`,
  `Papers.arxiv_2409_19076.CoprodFreeOneLPM.nf`: free-generator coproduct, universal property,
  and normal forms.

## Source correspondence

`Weakly_protomodular.tex` (`arXiv:2409.19076`):
- Proof of `\label{T:wprot}` (L264–283), normal forms in `F(z) + X`:
  `CoprodLPMTerm`, `CoprodLPMTerm.Step`, `CoprodLPMTerm.isConfluent_step`, `CoprodFreeOneLPM`,
  `CoprodFreeOneLPM.coprodDesc`, `CoprodFreeOneLPM.fold`, `CoprodFreeOneLPM.nf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19076

open scoped _root_.Papers.arxiv_2409_19076.LPMHom

universe u

/-! ### Coproduct Term Algebra -/

/-- Syntax trees of terms in the coproduct `FreeLPM Unit ⨿ X` of a left pseudocancellative magma
`X` with one free generator. -/
inductive CoprodLPMTerm (X : Type u) [LeftPseudocancellativeMagma X] : Type u where
  /-- The identity constant `1`. -/
  | one : CoprodLPMTerm X
  /-- The adjoined free generator. -/
  | gen : CoprodLPMTerm X
  /-- A non-identity element of `X`. -/
  | ofX : {x : X // x ≠ 1} → CoprodLPMTerm X
  /-- Binary multiplication `mul u v`. -/
  | mul : CoprodLPMTerm X → CoprodLPMTerm X → CoprodLPMTerm X
  /-- Binary left division `ldiv u v`. -/
  | ldiv : CoprodLPMTerm X → CoprodLPMTerm X → CoprodLPMTerm X

namespace CoprodLPMTerm

section Basic

variable {X : Type u} [LeftPseudocancellativeMagma X]

/-- Canonical embedding of an element `x : X` into `CoprodLPMTerm X`, sending `1` to `one` and
non-identity elements to `ofX`. -/
noncomputable def embedX (x : X) : CoprodLPMTerm X := by
  classical
  exact if h : x = 1 then .one else .ofX ⟨x, h⟩

/-- Embedding `1 : X` via `embedX` yields `CoprodLPMTerm.one`. -/
@[simp, grind =] theorem embedX_one : embedX (1 : X) = .one := by
  classical
  change (if h : (1 : X) = 1 then (.one : CoprodLPMTerm X) else .ofX ⟨1, h⟩) = .one
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Embedding a non-identity element `x ≠ 1` via `embedX` yields `CoprodLPMTerm.ofX ⟨x, hx⟩`. -/
@[simp, grind =] theorem embedX_of_ne {x : X} (hx : x ≠ 1) :
    embedX x = .ofX ⟨x, hx⟩ := by
  classical
  change (if h : x = 1 then (.one : CoprodLPMTerm X) else .ofX ⟨x, h⟩) = .ofX ⟨x, hx⟩
  split_ifs with h
  · exact absurd h hx
  · rfl

/-- Embedding the underlying value of `a : {x : X // x ≠ 1}` via `embedX` yields `ofX a`. -/
@[simp, grind =] theorem embedX_coe (a : {x : X // x ≠ 1}) : embedX a.1 = .ofX a :=
  embedX_of_ne a.2

/-- Evaluates a `CoprodLPMTerm X` in a left pseudocancellative magma `M` under generator value
`z : M` and homomorphism `g : X →ₗₚₘ M`. -/
def eval {M : Type*} [LeftPseudocancellativeMagma M] (z : M) (g : X →ₗₚₘ M) :
    CoprodLPMTerm X → M
  | .one => 1
  | .gen => z
  | .ofX a => g a.1
  | .mul u v => eval z g u * eval z g v
  | .ldiv u v => LeftPseudocancellativeMagma.ldiv (eval z g u) (eval z g v)

/-- Evaluating `CoprodLPMTerm.one` yields `1`. -/
@[simp, grind =] theorem eval_one {M : Type*} [LeftPseudocancellativeMagma M] (z : M)
    (g : X →ₗₚₘ M) : eval z g .one = 1 := rfl

/-- Evaluating `CoprodLPMTerm.gen` yields `z`. -/
@[simp, grind =] theorem eval_gen {M : Type*} [LeftPseudocancellativeMagma M] (z : M)
    (g : X →ₗₚₘ M) : eval z g .gen = z := rfl

/-- Evaluating `CoprodLPMTerm.ofX a` yields `g a.1`. -/
@[simp, grind =] theorem eval_ofX {M : Type*} [LeftPseudocancellativeMagma M] (z : M)
    (g : X →ₗₚₘ M) (a : {x : X // x ≠ 1}) : eval z g (.ofX a) = g a.1 := rfl

/-- Evaluating `CoprodLPMTerm.mul u v` yields `eval z g u * eval z g v`. -/
@[simp, grind =] theorem eval_mul {M : Type*} [LeftPseudocancellativeMagma M] (z : M)
    (g : X →ₗₚₘ M) (u v : CoprodLPMTerm X) : eval z g (.mul u v) = eval z g u * eval z g v := rfl

/-- Evaluating `CoprodLPMTerm.ldiv u v` yields `ldiv (eval z g u) (eval z g v)`. -/
@[simp, grind =] theorem eval_ldiv {M : Type*} [LeftPseudocancellativeMagma M]
    (z : M) (g : X →ₗₚₘ M) (u v : CoprodLPMTerm X) :
    eval z g (.ldiv u v) = LeftPseudocancellativeMagma.ldiv (eval z g u) (eval z g v) := rfl

/-- Evaluating `embedX x` under `z` and `g` recovers `g x`. -/
@[simp, grind =] theorem eval_embedX {M : Type*} [LeftPseudocancellativeMagma M]
    (z : M) (g : X →ₗₚₘ M) (x : X) : eval z g (embedX x) = g x := by
  by_cases hx : x = 1
  · subst hx; simp only [embedX_one, eval_one, map_one]
  · simp only [embedX_of_ne hx, eval_ofX]

/-- Termination weight of a `CoprodLPMTerm X`. -/
def weight : CoprodLPMTerm X → ℕ
  | .one => 0
  | .gen => 1
  | .ofX _ => 1
  | .mul u v => 1 + weight u + weight v
  | .ldiv u v => 1 + weight u + weight v

/-- `weight` of `CoprodLPMTerm.one` is `0`. -/
@[simp, grind =] theorem weight_one : (one : CoprodLPMTerm X).weight = 0 := rfl

/-- `weight` of `CoprodLPMTerm.gen` is `1`. -/
@[simp, grind =] theorem weight_gen : (gen : CoprodLPMTerm X).weight = 1 := rfl

/-- `weight` of `CoprodLPMTerm.ofX a` is `1`. -/
@[simp, grind =] theorem weight_ofX (a : {x : X // x ≠ 1}) : (ofX a).weight = 1 := rfl

/-- `weight` of `CoprodLPMTerm.mul u v` is `1 + u.weight + v.weight`. -/
@[simp, grind =] theorem weight_mul (u v : CoprodLPMTerm X) :
    (mul u v).weight = 1 + u.weight + v.weight := rfl

/-- `weight` of `CoprodLPMTerm.ldiv u v` is `1 + u.weight + v.weight`. -/
@[simp, grind =] theorem weight_ldiv (u v : CoprodLPMTerm X) :
    (ldiv u v).weight = 1 + u.weight + v.weight := rfl

/-- Every embedded element `embedX x` has weight at most `1`. -/
theorem weight_embedX_le (x : X) : (embedX x).weight ≤ 1 := by
  by_cases hx : x = 1
  · subst hx; simp only [embedX_one, weight_one]; omega
  · simp only [embedX_of_ne hx, weight_ofX, le_rfl]

/-- Number of `gen` leaves occurring in a `CoprodLPMTerm X`. -/
def numGen : CoprodLPMTerm X → ℕ
  | .one => 0
  | .gen => 1
  | .ofX _ => 0
  | .mul u v => numGen u + numGen v
  | .ldiv u v => numGen u + numGen v

/-- `numGen` of `CoprodLPMTerm.one` is `0`. -/
@[simp, grind =] theorem numGen_one : (one : CoprodLPMTerm X).numGen = 0 := rfl

/-- `numGen` of `CoprodLPMTerm.gen` is `1`. -/
@[simp, grind =] theorem numGen_gen : (gen : CoprodLPMTerm X).numGen = 1 := rfl

/-- `numGen` of `CoprodLPMTerm.ofX a` is `0`. -/
@[simp, grind =] theorem numGen_ofX (a : {x : X // x ≠ 1}) : (ofX a).numGen = 0 := rfl

/-- `numGen` of `CoprodLPMTerm.mul u v` is `u.numGen + v.numGen`. -/
@[simp, grind =] theorem numGen_mul (u v : CoprodLPMTerm X) :
    (mul u v).numGen = u.numGen + v.numGen := rfl

/-- `numGen` of `CoprodLPMTerm.ldiv u v` is `u.numGen + v.numGen`. -/
@[simp, grind =] theorem numGen_ldiv (u v : CoprodLPMTerm X) :
    (ldiv u v).numGen = u.numGen + v.numGen := rfl

/-- `numGen` of `embedX x` is `0`. -/
@[simp, grind =] theorem numGen_embedX (x : X) : (embedX x).numGen = 0 := by
  by_cases hx : x = 1
  · subst hx; simp only [embedX_one, numGen_one]
  · simp only [embedX_of_ne hx, numGen_ofX]

end Basic

/-! ### Terminating and Confluent Coproduct Rewriting -/

section Rewriting

variable {X : Type u} [LeftPseudocancellativeMagma X]

/-- One-step rewriting relation on `CoprodLPMTerm X`. -/
inductive Step : CoprodLPMTerm X → CoprodLPMTerm X → Prop where
  /-- Cancellation reduction `u * (u \ v) → v`. -/
  | mul_ldiv (u v : CoprodLPMTerm X) : Step (.mul u (.ldiv u v)) v
  /-- Left unit reduction `1 * u → u`. -/
  | one_mul (u : CoprodLPMTerm X) : Step (.mul .one u) u
  /-- Right unit reduction `u * 1 → u`. -/
  | mul_one (u : CoprodLPMTerm X) : Step (.mul u .one) u
  /-- Left unit division reduction `1 \ v → v`. -/
  | one_ldiv (v : CoprodLPMTerm X) : Step (.ldiv .one v) v
  /-- Multiplication table reduction for non-identity elements of `X`. -/
  | ofX_mul (a b : {x : X // x ≠ 1}) :
      Step (.mul (.ofX a) (.ofX b)) (embedX (a.1 * b.1))
  /-- Left division table reduction for non-identity elements of `X`. -/
  | ofX_ldiv (a b : {x : X // x ≠ 1}) :
      Step (.ldiv (.ofX a) (.ofX b)) (embedX (LeftPseudocancellativeMagma.ldiv a.1 b.1))
  /-- Right unit division reduction for non-identity elements of `X`. -/
  | ofX_ldiv_one (a : {x : X // x ≠ 1}) :
      Step (.ldiv (.ofX a) .one) (embedX (LeftPseudocancellativeMagma.ldiv a.1 1))
  /-- Congruence in the left factor of multiplication. -/
  | mul_left {u u' : CoprodLPMTerm X} (v : CoprodLPMTerm X) :
      Step u u' → Step (.mul u v) (.mul u' v)
  /-- Congruence in the right factor of multiplication. -/
  | mul_right (u : CoprodLPMTerm X) {v v' : CoprodLPMTerm X} :
      Step v v' → Step (.mul u v) (.mul u v')
  /-- Congruence in the left argument of left division. -/
  | ldiv_left {u u' : CoprodLPMTerm X} (v : CoprodLPMTerm X) :
      Step u u' → Step (.ldiv u v) (.ldiv u' v)
  /-- Congruence in the right argument of left division. -/
  | ldiv_right (u : CoprodLPMTerm X) {v v' : CoprodLPMTerm X} :
      Step v v' → Step (.ldiv u v) (.ldiv u v')

/-- One-step rewriting preserves evaluation in every left pseudocancellative magma. -/
theorem eval_eq_of_step {M : Type*} [LeftPseudocancellativeMagma M]
    (z : M) (g : X →ₗₚₘ M) {t t' : CoprodLPMTerm X} (h : Step t t') :
    eval z g t = eval z g t' := by
  induction h with
  | mul_ldiv u v => simp only [eval_mul, eval_ldiv, LeftPseudocancellativeMagma.mul_ldiv_cancel]
  | one_mul u => simp only [eval_mul, eval_one, one_mul]
  | mul_one u => simp only [eval_mul, eval_one, mul_one]
  | one_ldiv v => simp only [eval_ldiv, eval_one, LeftPseudocancellativeMagma.one_ldiv]
  | ofX_mul a b => simp only [eval_mul, eval_ofX, eval_embedX, map_mul]
  | ofX_ldiv a b => simp only [eval_ldiv, eval_ofX, eval_embedX, LPMHom.map_ldiv]
  | ofX_ldiv_one a => simp only [eval_ldiv, eval_ofX, eval_one, eval_embedX, LPMHom.map_ldiv,
      map_one]
  | mul_left v _ ih => simp only [eval_mul, ih]
  | mul_right u _ ih => simp only [eval_mul, ih]
  | ldiv_left v _ ih => simp only [eval_ldiv, ih]
  | ldiv_right u _ ih => simp only [eval_ldiv, ih]

/-- Conversion under `Relation.EqvGen Step` preserves evaluation in every left pseudocancellative
magma. -/
theorem eval_eq_of_eqvGen {M : Type*} [LeftPseudocancellativeMagma M]
    (z : M) (g : X →ₗₚₘ M) {t t' : CoprodLPMTerm X} (h : Relation.EqvGen Step t t') :
    eval z g t = eval z g t' := by
  induction h with
  | rel _ _ hs => exact eval_eq_of_step z g hs
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every one-step reduction strictly decreases term weight. -/
theorem weight_lt_of_step {t t' : CoprodLPMTerm X} (h : Step t t') :
    t'.weight < t.weight := by
  induction h with
  | mul_ldiv u v => simp only [weight_mul, weight_ldiv]; omega
  | one_mul u => simp only [weight_mul, weight_one]; omega
  | mul_one u => simp only [weight_mul, weight_one]; omega
  | one_ldiv v => simp only [weight_ldiv, weight_one]; omega
  | ofX_mul a b =>
      have hw := weight_embedX_le (a.1 * b.1)
      simp only [weight_mul, weight_ofX]; omega
  | ofX_ldiv a b =>
      have hw := weight_embedX_le (LeftPseudocancellativeMagma.ldiv a.1 b.1)
      simp only [weight_ldiv, weight_ofX]; omega
  | ofX_ldiv_one a =>
      have hw := weight_embedX_le (LeftPseudocancellativeMagma.ldiv a.1 1)
      simp only [weight_ldiv, weight_ofX, weight_one]; omega
  | mul_left v _ ih => simp only [weight_mul]; omega
  | mul_right u _ ih => simp only [weight_mul]; omega
  | ldiv_left v _ ih => simp only [weight_ldiv]; omega
  | ldiv_right u _ ih => simp only [weight_ldiv]; omega

/-- The one-step rewriting relation `CoprodLPMTerm.Step` is terminating. -/
theorem isTerminating_step : Relation.IsTerminating (Step (X := X)) :=
  Subrelation.wf (fun {_ _} h ↦ weight_lt_of_step h) (InvImage.wf weight wellFounded_lt)

private lemma step_one_false {u : CoprodLPMTerm X} (h : Step .one u) : False := by cases h

private lemma step_gen_false {u : CoprodLPMTerm X} (h : Step .gen u) : False := by cases h

private lemma step_ofX_false {a : {x : X // x ≠ 1}} {u : CoprodLPMTerm X} (h : Step (.ofX a) u) :
    False := by cases h

/-- Congruence of multi-step reduction in the left factor of multiplication. -/
theorem reflTransGen_mul_left {u u' : CoprodLPMTerm X} (v : CoprodLPMTerm X)
    (h : Relation.ReflTransGen Step u u') :
    Relation.ReflTransGen Step (.mul u v) (.mul u' v) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.mul_left v hs)

/-- Congruence of multi-step reduction in the right factor of multiplication. -/
theorem reflTransGen_mul_right (u : CoprodLPMTerm X) {v v' : CoprodLPMTerm X}
    (h : Relation.ReflTransGen Step v v') :
    Relation.ReflTransGen Step (.mul u v) (.mul u v') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.mul_right u hs)

/-- Congruence of multi-step reduction in the left argument of left division. -/
theorem reflTransGen_ldiv_left {u u' : CoprodLPMTerm X} (v : CoprodLPMTerm X)
    (h : Relation.ReflTransGen Step u u') :
    Relation.ReflTransGen Step (.ldiv u v) (.ldiv u' v) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.ldiv_left v hs)

/-- Congruence of multi-step reduction in the right argument of left division. -/
theorem reflTransGen_ldiv_right (u : CoprodLPMTerm X) {v v' : CoprodLPMTerm X}
    (h : Relation.ReflTransGen Step v v') :
    Relation.ReflTransGen Step (.ldiv u v) (.ldiv u v') := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (.ldiv_right u hs)

private lemma joinable_mul_left {u u' : CoprodLPMTerm X} (v : CoprodLPMTerm X)
    (h : Relation.Joinable Step u u') : Relation.Joinable Step (.mul u v) (.mul u' v) :=
  let ⟨d, hx, hx'⟩ := h
  ⟨.mul d v, reflTransGen_mul_left v hx, reflTransGen_mul_left v hx'⟩

private lemma joinable_mul_right (u : CoprodLPMTerm X) {v v' : CoprodLPMTerm X}
    (h : Relation.Joinable Step v v') : Relation.Joinable Step (.mul u v) (.mul u v') :=
  let ⟨d, hy, hy'⟩ := h
  ⟨.mul u d, reflTransGen_mul_right u hy, reflTransGen_mul_right u hy'⟩

private lemma joinable_ldiv_left {u u' : CoprodLPMTerm X} (v : CoprodLPMTerm X)
    (h : Relation.Joinable Step u u') : Relation.Joinable Step (.ldiv u v) (.ldiv u' v) :=
  let ⟨d, hx, hx'⟩ := h
  ⟨.ldiv d v, reflTransGen_ldiv_left v hx, reflTransGen_ldiv_left v hx'⟩

private lemma joinable_ldiv_right (u : CoprodLPMTerm X) {v v' : CoprodLPMTerm X}
    (h : Relation.Joinable Step v v') : Relation.Joinable Step (.ldiv u v) (.ldiv u v') :=
  let ⟨d, hy, hy'⟩ := h
  ⟨.ldiv u d, reflTransGen_ldiv_right u hy, reflTransGen_ldiv_right u hy'⟩

private lemma joinable_mul_ldiv_right_step {u v c : CoprodLPMTerm X}
    (hc : Step (.mul u (.ldiv u v)) c) : Relation.Joinable Step v c := by
  cases hc with
  | mul_ldiv => exact .refl Step v
  | one_mul => exact ⟨v, .refl, .single (.one_ldiv v)⟩
  | mul_left _ huu' =>
    exact ⟨v, .refl, .head (.mul_right _ (.ldiv_left v huu')) (.single (.mul_ldiv _ v))⟩
  | mul_right _ hdiv =>
    cases hdiv with
    | one_ldiv => exact ⟨v, .refl, .single (.one_mul v)⟩
    | ofX_ldiv a b =>
      by_cases h : LeftPseudocancellativeMagma.ldiv a.1 b.1 = 1
      · have hab : a = b := Subtype.ext (LeftPseudocancellativeMagma.eq_of_ldiv_eq_one h)
        subst hab; rw [h, embedX_one]; exact ⟨.ofX a, .refl, .single (.mul_one (.ofX a))⟩
      · rw [embedX_of_ne h]
        have hmul : a.1 * LeftPseudocancellativeMagma.ldiv a.1 b.1 = b.1 :=
          LeftPseudocancellativeMagma.mul_ldiv_cancel a.1 b.1
        exact ⟨.ofX b, .refl,
          .single (by simpa only [hmul, embedX_coe] using Step.ofX_mul a ⟨_, h⟩)⟩
    | ofX_ldiv_one a =>
      have hne : LeftPseudocancellativeMagma.ldiv a.1 1 ≠ 1 :=
        fun h ↦ a.2 (LeftPseudocancellativeMagma.eq_of_ldiv_eq_one h)
      rw [embedX_of_ne hne]
      have hmul : a.1 * LeftPseudocancellativeMagma.ldiv a.1 1 = 1 :=
        LeftPseudocancellativeMagma.mul_ldiv_cancel a.1 1
      exact ⟨.one, .refl, .single (by simpa only [hmul, embedX_one] using Step.ofX_mul a ⟨_, hne⟩)⟩
    | ldiv_left _ huu' => exact ⟨v, .refl, .head (.mul_left _ huu') (.single (.mul_ldiv _ v))⟩
    | ldiv_right _ hvv' => exact ⟨_, .single hvv', .single (.mul_ldiv u _)⟩

/-- The one-step rewriting relation `CoprodLPMTerm.Step` is locally confluent. -/
theorem isLocallyConfluent_step : Relation.IsLocallyConfluent (Step (X := X)) := by
  intro a b c hab hac
  induction hab generalizing c with
  | mul_ldiv => exact joinable_mul_ldiv_right_step hac
  | one_mul u => cases hac with
    | mul_ldiv => exact ⟨c, .single (.one_ldiv c), .refl⟩
    | one_mul => exact .refl Step u
    | mul_one => exact .refl Step .one
    | mul_left _ h1 => exact absurd h1 step_one_false
    | mul_right _ huu' => exact ⟨_, .single huu', .single (.one_mul _)⟩
  | mul_one u => cases hac with
    | one_mul => exact .refl Step .one
    | mul_one => exact .refl Step u
    | mul_left _ huu' => exact ⟨_, .single huu', .single (.mul_one _)⟩
    | mul_right _ h1 => exact absurd h1 step_one_false
  | one_ldiv v => cases hac with
    | one_ldiv => exact .refl Step v
    | ldiv_left _ h1 => exact absurd h1 step_one_false
    | ldiv_right _ hvv' => exact ⟨_, .single hvv', .single (.one_ldiv _)⟩
  | ofX_mul => cases hac with
    | ofX_mul => exact .refl Step _
    | mul_left _ ha | mul_right _ ha => exact absurd ha step_ofX_false
  | ofX_ldiv => cases hac with
    | ofX_ldiv => exact .refl Step _
    | ldiv_left _ ha | ldiv_right _ ha => exact absurd ha step_ofX_false
  | ofX_ldiv_one => cases hac with
    | ofX_ldiv_one => exact .refl Step _
    | ldiv_left _ ha => exact absurd ha step_ofX_false
    | ldiv_right _ h1 => exact absurd h1 step_one_false
  | mul_left _ huu' ih => cases hac with
    | mul_ldiv => exact (joinable_mul_ldiv_right_step (.mul_left _ huu')).symm
    | one_mul => exact absurd huu' step_one_false
    | mul_one => exact ⟨_, .single (.mul_one _), .single huu'⟩
    | ofX_mul => exact absurd huu' step_ofX_false
    | mul_left _ huu'' => exact joinable_mul_left _ (ih _ huu'')
    | mul_right _ hvv' => exact ⟨_, .single (.mul_right _ hvv'), .single (.mul_left _ huu')⟩
  | mul_right _ hvv' ih => cases hac with
    | mul_ldiv => exact (joinable_mul_ldiv_right_step (.mul_right _ hvv')).symm
    | one_mul => exact ⟨_, .single (.one_mul _), .single hvv'⟩
    | mul_one => exact absurd hvv' step_one_false
    | ofX_mul => exact absurd hvv' step_ofX_false
    | mul_left _ huu' => exact ⟨_, .single (.mul_left _ huu'), .single (.mul_right _ hvv')⟩
    | mul_right _ hvv'' => exact joinable_mul_right _ (ih _ hvv'')
  | ldiv_left _ huu' ih => cases hac with
    | one_ldiv => exact absurd huu' step_one_false
    | ofX_ldiv | ofX_ldiv_one => exact absurd huu' step_ofX_false
    | ldiv_left _ huu'' => exact joinable_ldiv_left _ (ih _ huu'')
    | ldiv_right _ hvv' => exact ⟨_, .single (.ldiv_right _ hvv'), .single (.ldiv_left _ huu')⟩
  | ldiv_right _ hvv' ih => cases hac with
    | one_ldiv => exact ⟨_, .single (.one_ldiv _), .single hvv'⟩
    | ofX_ldiv => exact absurd hvv' step_ofX_false
    | ofX_ldiv_one => exact absurd hvv' step_one_false
    | ldiv_left _ huu' => exact ⟨_, .single (.ldiv_left _ huu'), .single (.ldiv_right _ hvv')⟩
    | ldiv_right _ hvv'' => exact joinable_ldiv_right _ (ih _ hvv'')

/-- The one-step rewriting relation `CoprodLPMTerm.Step` is confluent. -/
theorem isConfluent_step : Relation.IsConfluent (Step (X := X)) :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
    isTerminating_step isLocallyConfluent_step

/-- Every `CoprodLPMTerm X` reduces to a unique normal form under `CoprodLPMTerm.Step`. -/
theorem existsUnique_normalForm (t : CoprodLPMTerm X) :
    ∃! nf : CoprodLPMTerm X, Relation.HasNormalForm Step t nf :=
  existsUnique_of_exists_of_unique
    (Relation.exists_hasNormalForm_of_isTerminating isTerminating_step t)
    (fun _ _ h₁ h₂ ↦ Relation.normalForm_unique_of_isConfluent isConfluent_step h₁ h₂)

/-- Chosen normal form representative in `CoprodLPMTerm X` under `CoprodLPMTerm.Step`. -/
noncomputable def nf (t : CoprodLPMTerm X) : CoprodLPMTerm X :=
  isTerminating_step.normalForm t

/-- `nf t` is a normal form of `t` under `CoprodLPMTerm.Step`. -/
theorem hasNormalForm_nf (t : CoprodLPMTerm X) : Relation.HasNormalForm Step t (nf t) :=
  isTerminating_step.hasNormalForm_normalForm t

/-- `t` reduces in zero or more steps to `nf t`. -/
theorem reflTransGen_nf (t : CoprodLPMTerm X) : Relation.ReflTransGen Step t (nf t) :=
  (hasNormalForm_nf t).1

/-- `nf t` is in normal form under `CoprodLPMTerm.Step`. -/
theorem isNormalForm_nf (t : CoprodLPMTerm X) : Relation.IsNormalForm Step (nf t) :=
  (hasNormalForm_nf t).2

/-- Any normal form `u` reachable from `t` equals `nf t`. -/
theorem nf_eq_of_reflTransGen_of_isNormalForm {t u : CoprodLPMTerm X}
    (h : Relation.ReflTransGen Step t u) (hu : Relation.IsNormalForm Step u) : nf t = u :=
  Relation.normalForm_unique_of_isConfluent isConfluent_step (hasNormalForm_nf t) ⟨h, hu⟩

/-- Convertible terms under `Relation.EqvGen Step` have equal normal forms. -/
theorem nf_eq_of_eqvGen {t u : CoprodLPMTerm X} (h : Relation.EqvGen Step t u) :
    nf t = nf u :=
  (isTerminating_step.eqvGen_iff_normalForm_eq isConfluent_step).mp h

/-- `CoprodLPMTerm.one` is in normal form under `CoprodLPMTerm.Step`. -/
theorem isNormalForm_one : Relation.IsNormalForm (Step (X := X)) .one :=
  fun _ h ↦ step_one_false h

/-- `CoprodLPMTerm.gen` is in normal form under `CoprodLPMTerm.Step`. -/
theorem isNormalForm_gen : Relation.IsNormalForm (Step (X := X)) .gen :=
  fun _ h ↦ step_gen_false h

/-- `CoprodLPMTerm.ofX a` is in normal form under `CoprodLPMTerm.Step`. -/
theorem isNormalForm_ofX (a : {x : X // x ≠ 1}) : Relation.IsNormalForm Step (.ofX a) :=
  fun _ h ↦ step_ofX_false h

/-- `CoprodLPMTerm.embedX x` is in normal form under `CoprodLPMTerm.Step`. -/
theorem isNormalForm_embedX (x : X) : Relation.IsNormalForm Step (embedX x) := by
  by_cases hx : x = 1
  · subst hx; rw [embedX_one]; exact isNormalForm_one
  · rw [embedX_of_ne hx]; exact isNormalForm_ofX ⟨x, hx⟩

end Rewriting

end CoprodLPMTerm

/-! ### Free-Generator Coproduct of Left Pseudocancellative Magmas -/

/-- Coproduct `FreeLPM Unit ⨿ X` of a left pseudocancellative magma `X` with one free generator,
defined as the quotient of `CoprodLPMTerm X` by `CoprodLPMTerm.Step`. -/
def CoprodFreeOneLPM (X : Type u) [LeftPseudocancellativeMagma X] : Type u :=
  Quot (CoprodLPMTerm.Step (X := X))

namespace CoprodFreeOneLPM

section Basic

variable {X : Type u} [LeftPseudocancellativeMagma X]

/-- Canonical quotient projection from `CoprodLPMTerm X` to `CoprodFreeOneLPM X`. -/
def mk : CoprodLPMTerm X → CoprodFreeOneLPM X := Quot.mk CoprodLPMTerm.Step

/-- Induction principle for `CoprodFreeOneLPM X`. -/
@[elab_as_elim]
theorem ind {motive : CoprodFreeOneLPM X → Prop}
    (h : ∀ t : CoprodLPMTerm X, motive (mk t)) (q : CoprodFreeOneLPM X) : motive q :=
  Quot.ind h q

/-- Lifts a binary operation on `CoprodLPMTerm X` respecting `CoprodLPMTerm.Step` in both
arguments to `CoprodFreeOneLPM X`. -/
def lift₂ {β : Type*} (f : CoprodLPMTerm X → CoprodLPMTerm X → β)
    (hl : ∀ a a' b, CoprodLPMTerm.Step a a' → f a b = f a' b)
    (hr : ∀ a b b', CoprodLPMTerm.Step b b' → f a b = f a b') :
    CoprodFreeOneLPM X → CoprodFreeOneLPM X → β :=
  Quot.lift (fun a ↦ Quot.lift (f a) (hr a))
    (fun a a' ha ↦ funext fun y ↦
      ind (motive := fun y ↦ Quot.lift (f a) (hr a) y = Quot.lift (f a') (hr a') y)
        (fun b ↦ hl a a' b ha) y)

/-- Two terms represent the same element of `CoprodFreeOneLPM X` iff they are convertible under
`Relation.EqvGen CoprodLPMTerm.Step`. -/
theorem mk_eq_mk_iff {a b : CoprodLPMTerm X} :
    mk a = mk b ↔ Relation.EqvGen CoprodLPMTerm.Step a b := Quot.eq

/-- Canonical left pseudocancellative magma structure on `CoprodFreeOneLPM X`. -/
instance instLeftPseudocancellativeMagma :
    LeftPseudocancellativeMagma (CoprodFreeOneLPM X) where
  one := mk .one
  mul := lift₂ (fun a b ↦ mk (.mul a b))
    (fun _ _ _ h ↦ Quot.sound (.mul_left _ h)) (fun _ _ _ h ↦ Quot.sound (.mul_right _ h))
  ldiv := lift₂ (fun a b ↦ mk (.ldiv a b))
    (fun _ _ _ h ↦ Quot.sound (.ldiv_left _ h)) (fun _ _ _ h ↦ Quot.sound (.ldiv_right _ h))
  one_mul x := ind (fun a ↦ Quot.sound (.one_mul a)) x
  mul_one x := ind (fun a ↦ Quot.sound (.mul_one a)) x
  mul_ldiv_cancel x y := ind (fun a ↦ ind (fun b ↦ Quot.sound (.mul_ldiv a b)) y) x

/-- Identity element in `CoprodFreeOneLPM X` on quotient representatives. -/
@[simp, grind =] theorem mk_one : (mk .one : CoprodFreeOneLPM X) = 1 := rfl

/-- Multiplication in `CoprodFreeOneLPM X` on quotient representatives. -/
@[simp, grind =] theorem mul_mk (a b : CoprodLPMTerm X) :
    mk a * mk b = mk (.mul a b) := rfl

/-- Left division in `CoprodFreeOneLPM X` on quotient representatives. -/
@[simp, grind =] theorem ldiv_mk (a b : CoprodLPMTerm X) :
    LeftPseudocancellativeMagma.ldiv (mk a) (mk b) = mk (.ldiv a b) := rfl

/-- The distinguished free generator of `CoprodFreeOneLPM X`. -/
def gen : CoprodFreeOneLPM X := mk .gen

/-- Canonical embedding of `X` into `CoprodFreeOneLPM X`. -/
noncomputable def inr : X →ₗₚₘ CoprodFreeOneLPM X where
  toFun x := mk (CoprodLPMTerm.embedX x)
  map_one' := by simp only [CoprodLPMTerm.embedX_one, mk_one]
  map_mul' x y := by
    by_cases hx : x = 1
    · subst hx; simp only [one_mul, CoprodLPMTerm.embedX_one]
      exact (Quot.sound (.one_mul _)).symm
    · by_cases hy : y = 1
      · subst hy; simp only [mul_one, CoprodLPMTerm.embedX_one]
        exact (Quot.sound (.mul_one _)).symm
      · simp only [CoprodLPMTerm.embedX_of_ne hx, CoprodLPMTerm.embedX_of_ne hy]
        exact (Quot.sound (.ofX_mul ⟨x, hx⟩ ⟨y, hy⟩)).symm
  map_ldiv' x y := by
    by_cases hx : x = 1
    · subst hx; simp only [LeftPseudocancellativeMagma.one_ldiv, CoprodLPMTerm.embedX_one]
      exact (Quot.sound (.one_ldiv _)).symm
    · by_cases hy : y = 1
      · subst hy; simp only [CoprodLPMTerm.embedX_of_ne hx, CoprodLPMTerm.embedX_one]
        exact (Quot.sound (.ofX_ldiv_one ⟨x, hx⟩)).symm
      · simp only [CoprodLPMTerm.embedX_of_ne hx, CoprodLPMTerm.embedX_of_ne hy]
        exact (Quot.sound (.ofX_ldiv ⟨x, hx⟩ ⟨y, hy⟩)).symm

/-- Applying `inr` to `x : X` yields `mk (CoprodLPMTerm.embedX x)`. -/
@[simp, grind =] theorem inr_apply (x : X) :
    (inr x : CoprodFreeOneLPM X) = mk (CoprodLPMTerm.embedX x) := rfl

/-- Applying `inr` to `a.1` for `a : {x : X // x ≠ 1}` yields `mk (.ofX a)`. -/
theorem inr_coe (a : {x : X // x ≠ 1}) :
    (inr a.1 : CoprodFreeOneLPM X) = mk (.ofX a) := by
  simp only [inr_apply, CoprodLPMTerm.embedX_coe]

/-- Canonical embedding of `FreeLPM Unit` into `CoprodFreeOneLPM X`, sending `FreeLPM.of ()` to
`gen`. -/
def inl : FreeLPM Unit →ₗₚₘ CoprodFreeOneLPM X :=
  FreeLPM.lift fun _ ↦ gen

/-- Applying `inl` to `FreeLPM.of ()` yields `gen`. -/
@[simp, grind =] theorem inl_of : (inl (FreeLPM.of ()) : CoprodFreeOneLPM X) = gen := rfl

/-- Universal copairing property of `CoprodFreeOneLPM X`: homomorphisms out of
`CoprodFreeOneLPM X` are induced by a homomorphism `FreeLPM Unit →ₗₚₘ M` and a homomorphism
`X →ₗₚₘ M`. -/
def coprodDesc {M : Type*} [LeftPseudocancellativeMagma M]
    (f : FreeLPM Unit →ₗₚₘ M) (g : X →ₗₚₘ M) : CoprodFreeOneLPM X →ₗₚₘ M where
  toFun := Quot.lift (CoprodLPMTerm.eval (f (FreeLPM.of ())) g)
    (fun _ _ h ↦ CoprodLPMTerm.eval_eq_of_step (f (FreeLPM.of ())) g h)
  map_one' := rfl
  map_mul' x y := ind (fun _ ↦ ind (fun _ ↦ rfl) y) x
  map_ldiv' x y := ind (fun _ ↦ ind (fun _ ↦ rfl) y) x

/-- Applying `coprodDesc f g` to `mk t` evaluates `t` under `f (FreeLPM.of ())` and `g`. -/
@[simp, grind =] theorem coprodDesc_mk {M : Type*} [LeftPseudocancellativeMagma M]
    (f : FreeLPM Unit →ₗₚₘ M) (g : X →ₗₚₘ M) (t : CoprodLPMTerm X) :
    coprodDesc f g (mk t) = CoprodLPMTerm.eval (f (FreeLPM.of ())) g t := rfl

/-- Applying `coprodDesc f g` to `gen` yields `f (FreeLPM.of ())`. -/
@[simp, grind =] theorem coprodDesc_gen {M : Type*} [LeftPseudocancellativeMagma M]
    (f : FreeLPM Unit →ₗₚₘ M) (g : X →ₗₚₘ M) :
    coprodDesc f g gen = f (FreeLPM.of ()) := rfl

/-- Applying `coprodDesc f g` to `inl u` yields `f u`. -/
@[simp, grind =] theorem coprodDesc_inl {M : Type*} [LeftPseudocancellativeMagma M]
    (f : FreeLPM Unit →ₗₚₘ M) (g : X →ₗₚₘ M) (u : FreeLPM Unit) :
    coprodDesc f g (inl u) = f u := by
  have hcomp : (coprodDesc f g).comp inl = f := by
    refine FreeLPM.hom_ext fun a ↦ ?_
    cases a; simp only [LPMHom.comp_apply, inl_of, coprodDesc_gen]
  exact DFunLike.congr_fun hcomp u

/-- Applying `coprodDesc f g` to `inr x` yields `g x`. -/
theorem coprodDesc_inr {M : Type*} [LeftPseudocancellativeMagma M]
    (f : FreeLPM Unit →ₗₚₘ M) (g : X →ₗₚₘ M) (x : X) :
    coprodDesc f g (inr x) = g x := by
  simp only [inr_apply, coprodDesc_mk, CoprodLPMTerm.eval_embedX]

/-- Uniqueness of homomorphisms out of `CoprodFreeOneLPM X`: two homomorphisms agree iff they
agree on `gen` and on `inr x` for all `x : X`. -/
theorem coprodHom_ext {M : Type*} [LeftPseudocancellativeMagma M]
    {φ₁ φ₂ : CoprodFreeOneLPM X →ₗₚₘ M}
    (hgen : φ₁ gen = φ₂ gen) (hinr : ∀ x : X, φ₁ (inr x) = φ₂ (inr x)) : φ₁ = φ₂ := by
  ext q; refine ind (fun t ↦ ?_) q
  induction t with
  | one => exact (map_one φ₁).trans (map_one φ₂).symm
  | gen => exact hgen
  | ofX a => simpa only [inr_coe] using hinr a.1
  | mul u v ihu ihv => change φ₁ (mk u * mk v) = φ₂ (mk u * mk v); simp only [map_mul, ihu, ihv]
  | ldiv u v ihu ihv =>
    change φ₁ (LeftPseudocancellativeMagma.ldiv (mk u) (mk v)) =
      φ₂ (LeftPseudocancellativeMagma.ldiv (mk u) (mk v))
    simp only [LPMHom.map_ldiv, ihu, ihv]

/-- Evaluation homomorphism `CoprodFreeOneLPM X →ₗₚₘ X` sending `gen` to `x` and `inr y` to
`y`. -/
def fold (x : X) : CoprodFreeOneLPM X →ₗₚₘ X :=
  coprodDesc (FreeLPM.lift fun _ ↦ x) (LPMHom.id X)

/-- Applying `fold x` to `mk t` evaluates `t` at `x` and `LPMHom.id X`. -/
@[simp, grind =] theorem fold_mk (x : X) (t : CoprodLPMTerm X) :
    fold x (mk t) = CoprodLPMTerm.eval x (LPMHom.id X) t := rfl

/-- Applying `fold x` to `gen` yields `x`. -/
@[simp, grind =] theorem fold_gen (x : X) : fold x gen = x := rfl

/-- Applying `fold x` to `inr y` yields `y`. -/
theorem fold_inr (x y : X) : fold x (inr y) = y := by
  simp only [fold, coprodDesc_inr, LPMHom.id_apply]

end Basic

section NormalForm

variable {X : Type u} [LeftPseudocancellativeMagma X]

/-- Canonical normal form representative in `CoprodLPMTerm X` of an element of
`CoprodFreeOneLPM X`. -/
noncomputable def nf (q : CoprodFreeOneLPM X) : CoprodLPMTerm X :=
  Quot.lift CoprodLPMTerm.nf (fun _ _ h ↦ CoprodLPMTerm.nf_eq_of_eqvGen (.rel _ _ h)) q

/-- The canonical normal form of `mk t` is `CoprodLPMTerm.nf t`. -/
@[simp] theorem nf_mk (t : CoprodLPMTerm X) : nf (mk t) = CoprodLPMTerm.nf t := rfl

/-- `nf q` is in normal form under `CoprodLPMTerm.Step`. -/
theorem isNormalForm_nf (q : CoprodFreeOneLPM X) :
    Relation.IsNormalForm CoprodLPMTerm.Step (nf q) :=
  ind (fun t ↦ CoprodLPMTerm.isNormalForm_nf t) q

/-- Re-injecting `nf q` into `CoprodFreeOneLPM X` recovers `q`. -/
@[simp] theorem mk_nf (q : CoprodFreeOneLPM X) : mk (nf q) = q := by
  refine ind (fun t ↦ ?_) q
  exact Quot.eq.mpr (Relation.EqvGen.reflTransGen_le_eqvGen CoprodLPMTerm.Step _ _
    (CoprodLPMTerm.reflTransGen_nf t)).symm

/-- Two elements of `CoprodFreeOneLPM X` are equal iff their normal forms coincide. -/
theorem eq_iff_nf_eq {q₁ q₂ : CoprodFreeOneLPM X} : q₁ = q₂ ↔ nf q₁ = nf q₂ :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by rw [← mk_nf q₁, ← mk_nf q₂, h]⟩

/-- Characterization of `nf q`: a term `t` equals `nf q` iff `mk t = q` and `t` is in normal
form. -/
theorem nf_eq_iff {q : CoprodFreeOneLPM X} {t : CoprodLPMTerm X} :
    nf q = t ↔ mk t = q ∧ Relation.IsNormalForm CoprodLPMTerm.Step t := by
  refine ⟨fun h ↦ h ▸ ⟨mk_nf q, isNormalForm_nf q⟩, fun ⟨hmk, hnf⟩ ↦ ?_⟩
  have heqv : Relation.EqvGen CoprodLPMTerm.Step t (nf q) := Quot.eq.mp (hmk.trans (mk_nf q).symm)
  exact (Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent
    CoprodLPMTerm.isConfluent_step heqv hnf (isNormalForm_nf q)).symm

/-- The canonical normal form of `gen` is `CoprodLPMTerm.gen`. -/
@[simp] theorem nf_gen : nf (gen : CoprodFreeOneLPM X) = .gen :=
  nf_eq_iff.mpr ⟨rfl, CoprodLPMTerm.isNormalForm_gen⟩

/-- The canonical normal form of `inr x` is `CoprodLPMTerm.embedX x`. -/
theorem nf_inr (x : X) : nf (inr x) = CoprodLPMTerm.embedX x :=
  nf_eq_iff.mpr ⟨rfl, CoprodLPMTerm.isNormalForm_embedX x⟩

/-- The canonical insertion `inr : X →ₗₚₘ CoprodFreeOneLPM X` is injective. -/
theorem inr_injective : Function.Injective (inr (X := X)) := by
  intro x y h
  have hnf : CoprodLPMTerm.embedX x = CoprodLPMTerm.embedX y := by
    simpa only [nf_inr] using eq_iff_nf_eq.mp h
  by_cases hx : x = 1 <;> by_cases hy : y = 1
  · exact hx.trans hy.symm
  · rw [hx, CoprodLPMTerm.embedX_one, CoprodLPMTerm.embedX_of_ne hy] at hnf; cases hnf
  · rw [hy, CoprodLPMTerm.embedX_of_ne hx, CoprodLPMTerm.embedX_one] at hnf; cases hnf
  · simp only [CoprodLPMTerm.embedX_of_ne hx, CoprodLPMTerm.embedX_of_ne hy,
      CoprodLPMTerm.ofX.injEq, Subtype.mk.injEq] at hnf
    exact hnf

/-- Equality of images under `inr : X →ₗₚₘ CoprodFreeOneLPM X`. -/
theorem inr_eq_iff {x y : X} : inr x = inr y ↔ x = y := inr_injective.eq_iff

/-- The adjoined generator `gen` is never equal to `inr x` for any `x : X`. -/
theorem gen_ne_inr (x : X) : (gen : CoprodFreeOneLPM X) ≠ inr x := by
  intro h
  have hnf : CoprodLPMTerm.gen = CoprodLPMTerm.embedX x := by
    simpa only [nf_gen, nf_inr] using eq_iff_nf_eq.mp h
  by_cases hx : x = 1
  · subst hx; rw [CoprodLPMTerm.embedX_one] at hnf; cases hnf
  · rw [CoprodLPMTerm.embedX_of_ne hx] at hnf; cases hnf

end NormalForm

end CoprodFreeOneLPM

end Papers.arxiv_2409_19076
