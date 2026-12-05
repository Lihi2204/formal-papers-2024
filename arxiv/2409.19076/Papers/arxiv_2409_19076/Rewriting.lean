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

public import PaperLib.Logic.ProofTheory.Rewriting
public import Papers.arxiv_2409_19076.LPM

/-!
# Confluent Term Rewriting and Free Left Pseudocancellative Magmas (`arXiv:2409.19076`, §2)

Term algebra, terminating and confluent four-rule rewriting system, and canonical normal forms for
free left pseudocancellative magmas (`\label{rewriting}`, `arXiv:2409.19076`, L200–239):

1. **LPM term algebra (`LPMTerm`, `LPMTerm.eval`, `LPMTerm.subst`, `LPMTerm.weight`)**:
   inductive syntax trees over `(1, *, ldiv)` with evaluation in arbitrary
   `LeftPseudocancellativeMagma`s, simultaneous variable substitution (`LPMTerm.eval_subst`), and
   operation-count weight `weight t = numMul t + numLdiv t` (together with the paper's
   lexicographic pair `lexMeasure t = (numMul t, numLdiv t)`).
2. **Terminating and confluent rewriting (`LPMTerm.Step`)**:
   one-step reduction orienting `x * (x \ y) → y`, `1 * x → x`, `x * 1 → x`, and `1 \ y → y` in
   arbitrary term contexts; evaluation invariance (`eval_eq_of_step`, `eval_eq_of_eqvGen`), strict
   weight decrease (`weight_lt_of_step`), strong normalization (`isTerminating_step`), local
   confluence (`isLocallyConfluent_step`), global confluence (`isConfluent_step`) via Newman's
   Lemma, and unique normal forms (`existsUnique_normalForm`).
3. **Free left pseudocancellative magmas (`FreeLPM`)**:
   quotient construction `FreeLPM α := Quot (LPMTerm.Step (α := α))` with its canonical
   `LeftPseudocancellativeMagma` instance, universal property (`FreeLPM.lift`, `FreeLPM.liftEquiv`),
   chosen normal form map (`FreeLPM.nf`), normal-form characterization of equality
   (`FreeLPM.eq_iff_nf_eq`), unique normal form representatives (`FreeLPM.existsUnique_normalForm`),
   generator injectivity, and non-left-loop witness on `FreeLPM Bool`.

## Main declarations

- `Papers.arxiv_2409_19076.LPMTerm`, `Papers.arxiv_2409_19076.LPMTerm.Step`,
  `Papers.arxiv_2409_19076.LPMTerm.isTerminating_step`,
  `Papers.arxiv_2409_19076.LPMTerm.isLocallyConfluent_step`,
  `Papers.arxiv_2409_19076.LPMTerm.isConfluent_step`,
  `Papers.arxiv_2409_19076.LPMTerm.existsUnique_normalForm`: terminating and confluent LPM
  rewriting system.
- `Papers.arxiv_2409_19076.FreeLPM`, `Papers.arxiv_2409_19076.FreeLPM.lift`,
  `Papers.arxiv_2409_19076.FreeLPM.nf`,
  `Papers.arxiv_2409_19076.FreeLPM.existsUnique_normalForm`,
  `Papers.arxiv_2409_19076.FreeLPM.not_ldiv_mul_cancel_bool`: free left pseudocancellative magma,
  universal property, and canonical normal forms.

## Source correspondence

`Weakly_protomodular.tex` (`arXiv:2409.19076`):
- `\label{rewriting}` (L200–239): `LPMTerm`, `LPMTerm.Step`, `LPMTerm.isTerminating_step`,
  `LPMTerm.isLocallyConfluent_step`, `LPMTerm.isConfluent_step`,
  `LPMTerm.existsUnique_normalForm`, `FreeLPM`, `FreeLPM.nf`, `FreeLPM.existsUnique_normalForm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19076

open scoped _root_.Papers.arxiv_2409_19076.LPMHom

universe u

/-! ### LPM Term Algebra -/

/-- Syntax trees of terms in the signature `(1, *, ldiv)` of left pseudocancellative magmas over a
type `α` of variables. -/
inductive LPMTerm (α : Type u) : Type u where
  /-- The identity constant `1`. -/
  | one : LPMTerm α
  /-- A variable `var a`. -/
  | var : α → LPMTerm α
  /-- Binary multiplication `mul x y`. -/
  | mul : LPMTerm α → LPMTerm α → LPMTerm α
  /-- Binary left division `ldiv x y`. -/
  | ldiv : LPMTerm α → LPMTerm α → LPMTerm α
  deriving DecidableEq

namespace LPMTerm

section EvalAndSubst

/-- Evaluates an `LPMTerm α` in a left pseudocancellative magma `M` under variable assignment
`v : α → M`. -/
def eval {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M] (v : α → M) : LPMTerm α → M
  | .one => 1
  | .var a => v a
  | .mul x y => eval v x * eval v y
  | .ldiv x y => LeftPseudocancellativeMagma.ldiv (eval v x) (eval v y)

/-- Evaluating `LPMTerm.one` yields `1`. -/
@[simp, grind =] theorem eval_one {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (v : α → M) : eval v .one = 1 := rfl

/-- Evaluating `LPMTerm.var a` yields `v a`. -/
@[simp, grind =] theorem eval_var {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (v : α → M) (a : α) : eval v (.var a) = v a := rfl

/-- Evaluating `LPMTerm.mul x y` yields `eval v x * eval v y`. -/
@[simp, grind =] theorem eval_mul {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (v : α → M) (x y : LPMTerm α) : eval v (.mul x y) = eval v x * eval v y := rfl

/-- Evaluating `LPMTerm.ldiv x y` yields `ldiv (eval v x) (eval v y)`. -/
@[simp, grind =] theorem eval_ldiv {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (v : α → M) (x y : LPMTerm α) :
    eval v (.ldiv x y) = LeftPseudocancellativeMagma.ldiv (eval v x) (eval v y) := rfl

/-- Simultaneous variable substitution `t.subst σ` replacing each variable `a : α` in `t` by
`σ a : LPMTerm β`. -/
def subst {α β : Type*} (σ : α → LPMTerm β) : LPMTerm α → LPMTerm β
  | .one => .one
  | .var a => σ a
  | .mul x y => .mul (subst σ x) (subst σ y)
  | .ldiv x y => .ldiv (subst σ x) (subst σ y)

/-- Substituting into `LPMTerm.one` yields `LPMTerm.one`. -/
@[simp, grind =] theorem subst_one {α β : Type*} (σ : α → LPMTerm β) :
    (one : LPMTerm α).subst σ = .one := rfl

/-- Substituting into `LPMTerm.var a` yields `σ a`. -/
@[simp, grind =] theorem subst_var {α β : Type*} (σ : α → LPMTerm β) (a : α) :
    (var a).subst σ = σ a := rfl

/-- Substituting into `LPMTerm.mul x y` distributes over multiplication. -/
@[simp, grind =] theorem subst_mul {α β : Type*} (σ : α → LPMTerm β) (x y : LPMTerm α) :
    (mul x y).subst σ = .mul (x.subst σ) (y.subst σ) := rfl

/-- Substituting into `LPMTerm.ldiv x y` distributes over left division. -/
@[simp, grind =] theorem subst_ldiv {α β : Type*} (σ : α → LPMTerm β) (x y : LPMTerm α) :
    (ldiv x y).subst σ = .ldiv (x.subst σ) (y.subst σ) := rfl

/-- Evaluating a substituted term `t.subst σ` under `v` equals evaluating `t` under the
composed assignment `fun a ↦ eval v (σ a)`. -/
@[simp, grind =] theorem eval_subst {α β M : Type*} [LeftPseudocancellativeMagma M]
    (v : β → M) (σ : α → LPMTerm β) (t : LPMTerm α) :
    eval v (t.subst σ) = eval (fun a ↦ eval v (σ a)) t := by
  induction t with
  | one => rfl
  | var a => rfl
  | mul x y ihx ihy => simp only [subst_mul, eval_mul, ihx, ihy]
  | ldiv x y ihx ihy => simp only [subst_ldiv, eval_ldiv, ihx, ihy]

end EvalAndSubst

section Weight

/-- Number of multiplication nodes occurring in an `LPMTerm`. -/
def numMul {α : Type u} : LPMTerm α → ℕ
  | .one => 0
  | .var _ => 0
  | .mul x y => numMul x + numMul y + 1
  | .ldiv x y => numMul x + numMul y

/-- Number of left-division nodes occurring in an `LPMTerm`. -/
def numLdiv {α : Type u} : LPMTerm α → ℕ
  | .one => 0
  | .var _ => 0
  | .mul x y => numLdiv x + numLdiv y
  | .ldiv x y => numLdiv x + numLdiv y + 1

/-- Total number of binary operation symbols (`mul` and `ldiv`) in an `LPMTerm`. -/
def weight {α : Type u} (t : LPMTerm α) : ℕ := t.numMul + t.numLdiv

/-- `numMul` of `LPMTerm.one` is `0`. -/
@[simp, grind =] theorem numMul_one {α : Type u} : (one : LPMTerm α).numMul = 0 := rfl

/-- `numMul` of `LPMTerm.var a` is `0`. -/
@[simp, grind =] theorem numMul_var {α : Type u} (a : α) : (var a).numMul = 0 := rfl

/-- `numMul` of `LPMTerm.mul x y` is `x.numMul + y.numMul + 1`. -/
@[simp, grind =] theorem numMul_mul {α : Type u} (x y : LPMTerm α) :
    (mul x y).numMul = x.numMul + y.numMul + 1 := rfl

/-- `numMul` of `LPMTerm.ldiv x y` is `x.numMul + y.numMul`. -/
@[simp, grind =] theorem numMul_ldiv {α : Type u} (x y : LPMTerm α) :
    (ldiv x y).numMul = x.numMul + y.numMul := rfl

/-- `numLdiv` of `LPMTerm.one` is `0`. -/
@[simp, grind =] theorem numLdiv_one {α : Type u} : (one : LPMTerm α).numLdiv = 0 := rfl

/-- `numLdiv` of `LPMTerm.var a` is `0`. -/
@[simp, grind =] theorem numLdiv_var {α : Type u} (a : α) : (var a).numLdiv = 0 := rfl

/-- `numLdiv` of `LPMTerm.mul x y` is `x.numLdiv + y.numLdiv`. -/
@[simp, grind =] theorem numLdiv_mul {α : Type u} (x y : LPMTerm α) :
    (mul x y).numLdiv = x.numLdiv + y.numLdiv := rfl

/-- `numLdiv` of `LPMTerm.ldiv x y` is `x.numLdiv + y.numLdiv + 1`. -/
@[simp, grind =] theorem numLdiv_ldiv {α : Type u} (x y : LPMTerm α) :
    (ldiv x y).numLdiv = x.numLdiv + y.numLdiv + 1 := rfl

/-- `weight` of `LPMTerm.one` is `0`. -/
@[simp, grind =] theorem weight_one {α : Type u} : (one : LPMTerm α).weight = 0 := rfl

/-- `weight` of `LPMTerm.var a` is `0`. -/
@[simp, grind =] theorem weight_var {α : Type u} (a : α) : (var a).weight = 0 := rfl

/-- `weight` of `LPMTerm.mul x y` is `x.weight + y.weight + 1`. -/
@[simp, grind =] theorem weight_mul {α : Type u} (x y : LPMTerm α) :
    (mul x y).weight = x.weight + y.weight + 1 := by
  simp only [weight, numMul_mul, numLdiv_mul]
  omega

/-- `weight` of `LPMTerm.ldiv x y` is `x.weight + y.weight + 1`. -/
@[simp, grind =] theorem weight_ldiv {α : Type u} (x y : LPMTerm α) :
    (ldiv x y).weight = x.weight + y.weight + 1 := by
  simp only [weight, numMul_ldiv, numLdiv_ldiv]
  omega

end Weight

/-! ### Term Rewriting System for Left Pseudocancellative Magmas -/

section Rewriting

/-- One-step term rewriting relation on `LPMTerm α` orienting the left pseudocancellative magma
identities together with `1 \ y → y`. -/
inductive Step {α : Type u} : LPMTerm α → LPMTerm α → Prop where
  /-- Cancellation reduction `x * (x \ y) → y`. -/
  | mul_ldiv (x y : LPMTerm α) : Step (.mul x (.ldiv x y)) y
  /-- Left unit reduction `1 * x → x`. -/
  | one_mul (x : LPMTerm α) : Step (.mul .one x) x
  /-- Right unit reduction `x * 1 → x`. -/
  | mul_one (x : LPMTerm α) : Step (.mul x .one) x
  /-- Left unit division reduction `1 \ y → y`. -/
  | one_ldiv (y : LPMTerm α) : Step (.ldiv .one y) y
  /-- Congruence in the left factor of multiplication. -/
  | mul_left {x x' : LPMTerm α} (y : LPMTerm α) : Step x x' → Step (.mul x y) (.mul x' y)
  /-- Congruence in the right factor of multiplication. -/
  | mul_right (x : LPMTerm α) {y y' : LPMTerm α} : Step y y' → Step (.mul x y) (.mul x y')
  /-- Congruence in the left argument of left division. -/
  | ldiv_left {x x' : LPMTerm α} (y : LPMTerm α) : Step x x' → Step (.ldiv x y) (.ldiv x' y)
  /-- Congruence in the right argument of left division. -/
  | ldiv_right (x : LPMTerm α) {y y' : LPMTerm α} : Step y y' → Step (.ldiv x y) (.ldiv x y')

/-- One-step rewriting preserves evaluation in every left pseudocancellative magma. -/
theorem eval_eq_of_step {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (v : α → M) {t t' : LPMTerm α} (h : Step t t') : eval v t = eval v t' := by
  induction h with
  | mul_ldiv x y => simp only [eval_mul, eval_ldiv, LeftPseudocancellativeMagma.mul_ldiv_cancel]
  | one_mul x => simp only [eval_mul, eval_one, one_mul]
  | mul_one x => simp only [eval_mul, eval_one, mul_one]
  | one_ldiv y => simp only [eval_ldiv, eval_one, LeftPseudocancellativeMagma.one_ldiv]
  | mul_left y _ ih => simp only [eval_mul, ih]
  | mul_right x _ ih => simp only [eval_mul, ih]
  | ldiv_left y _ ih => simp only [eval_ldiv, ih]
  | ldiv_right x _ ih => simp only [eval_ldiv, ih]

/-- Conversion under `Relation.EqvGen Step` preserves evaluation in every left pseudocancellative
magma. -/
theorem eval_eq_of_eqvGen {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (v : α → M) {t t' : LPMTerm α} (h : Relation.EqvGen Step t t') :
    eval v t = eval v t' := by
  induction h with
  | rel _ _ hstep => exact eval_eq_of_step v hstep
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every one-step reduction strictly decreases term weight. -/
theorem weight_lt_of_step {α : Type u} {t t' : LPMTerm α} (h : Step t t') :
    t'.weight < t.weight := by
  induction h <;> simp only [weight_one, weight_mul, weight_ldiv] at * <;> omega

/-- The one-step rewriting relation `LPMTerm.Step` is terminating (strongly normalizing). -/
theorem isTerminating_step {α : Type u} : Relation.IsTerminating (Step (α := α)) :=
  Subrelation.wf (fun {_ _} h ↦ weight_lt_of_step h) (InvImage.wf weight wellFounded_lt)

/-- One-step rewriting is preserved under simultaneous variable substitution. -/
theorem Step.subst {α β : Type*} (σ : α → LPMTerm β) {t t' : LPMTerm α} (h : Step t t') :
    Step (t.subst σ) (t'.subst σ) := by
  induction h with
  | mul_ldiv x y => simpa only [subst_mul, subst_ldiv] using Step.mul_ldiv (x.subst σ) (y.subst σ)
  | one_mul x => simpa only [subst_mul, subst_one] using Step.one_mul (x.subst σ)
  | mul_one x => simpa only [subst_mul, subst_one] using Step.mul_one (x.subst σ)
  | one_ldiv y => simpa only [subst_ldiv, subst_one] using Step.one_ldiv (y.subst σ)
  | mul_left y _ ih => simpa only [subst_mul] using Step.mul_left (y.subst σ) ih
  | mul_right x _ ih => simpa only [subst_mul] using Step.mul_right (x.subst σ) ih
  | ldiv_left y _ ih => simpa only [subst_ldiv] using Step.ldiv_left (y.subst σ) ih
  | ldiv_right x _ ih => simpa only [subst_ldiv] using Step.ldiv_right (x.subst σ) ih

private lemma reflTransGen_mul_left {α : Type u} {x x' : LPMTerm α} (y : LPMTerm α)
    (h : Relation.ReflTransGen Step x x') :
    Relation.ReflTransGen Step (.mul x y) (.mul x' y) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.mul_left y hs)

private lemma reflTransGen_mul_right {α : Type u} (x : LPMTerm α) {y y' : LPMTerm α}
    (h : Relation.ReflTransGen Step y y') :
    Relation.ReflTransGen Step (.mul x y) (.mul x y') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.mul_right x hs)

private lemma reflTransGen_ldiv_left {α : Type u} {x x' : LPMTerm α} (y : LPMTerm α)
    (h : Relation.ReflTransGen Step x x') :
    Relation.ReflTransGen Step (.ldiv x y) (.ldiv x' y) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.ldiv_left y hs)

private lemma reflTransGen_ldiv_right {α : Type u} (x : LPMTerm α) {y y' : LPMTerm α}
    (h : Relation.ReflTransGen Step y y') :
    Relation.ReflTransGen Step (.ldiv x y) (.ldiv x y') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (.ldiv_right x hs)

private lemma joinable_mul_left {α : Type u} {x x' : LPMTerm α} (y : LPMTerm α)
    (h : Relation.Joinable Step x x') :
    Relation.Joinable Step (.mul x y) (.mul x' y) :=
  let ⟨d, hx, hx'⟩ := h
  ⟨.mul d y, reflTransGen_mul_left y hx, reflTransGen_mul_left y hx'⟩

private lemma joinable_mul_right {α : Type u} (x : LPMTerm α) {y y' : LPMTerm α}
    (h : Relation.Joinable Step y y') :
    Relation.Joinable Step (.mul x y) (.mul x y') :=
  let ⟨d, hy, hy'⟩ := h
  ⟨.mul x d, reflTransGen_mul_right x hy, reflTransGen_mul_right x hy'⟩

private lemma joinable_ldiv_left {α : Type u} {x x' : LPMTerm α} (y : LPMTerm α)
    (h : Relation.Joinable Step x x') :
    Relation.Joinable Step (.ldiv x y) (.ldiv x' y) :=
  let ⟨d, hx, hx'⟩ := h
  ⟨.ldiv d y, reflTransGen_ldiv_left y hx, reflTransGen_ldiv_left y hx'⟩

private lemma joinable_ldiv_right {α : Type u} (x : LPMTerm α) {y y' : LPMTerm α}
    (h : Relation.Joinable Step y y') :
    Relation.Joinable Step (.ldiv x y) (.ldiv x y') :=
  let ⟨d, hy, hy'⟩ := h
  ⟨.ldiv x d, reflTransGen_ldiv_right x hy, reflTransGen_ldiv_right x hy'⟩

private lemma joinable_mul_ldiv_right_step {α : Type u} {x z c : LPMTerm α}
    (hc : Step (.mul x (.ldiv x z)) c) : Relation.Joinable Step z c := by
  cases hc with
  | mul_ldiv => exact .refl Step z
  | one_mul => exact ⟨z, .refl, .single (.one_ldiv z)⟩
  | mul_left _ hxx' =>
    exact ⟨z, .refl, .head (.mul_right _ (.ldiv_left z hxx')) (.single (.mul_ldiv _ z))⟩
  | mul_right _ hdiv =>
    cases hdiv with
    | one_ldiv => exact ⟨z, .refl, .single (.one_mul z)⟩
    | ldiv_left _ hxx' =>
      exact ⟨z, .refl, .head (.mul_left _ hxx') (.single (.mul_ldiv _ z))⟩
    | ldiv_right _ hzz' => exact ⟨_, .single hzz', .single (.mul_ldiv x _)⟩

/-- The one-step rewriting relation `LPMTerm.Step` is locally confluent. -/
theorem isLocallyConfluent_step {α : Type u} : Relation.IsLocallyConfluent (Step (α := α)) := by
  intro a b c hab hac
  induction hab generalizing c with
  | mul_ldiv x y => exact joinable_mul_ldiv_right_step hac
  | one_mul x =>
    cases hac with
    | mul_ldiv => exact ⟨c, .single (.one_ldiv c), .refl⟩
    | one_mul => exact .refl Step x
    | mul_one => exact .refl Step .one
    | mul_left _ h1 => cases h1
    | mul_right _ hxx' => exact ⟨_, .single hxx', .single (.one_mul _)⟩
  | mul_one x =>
    cases hac with
    | one_mul => exact .refl Step .one
    | mul_one => exact .refl Step x
    | mul_left _ hxx' => exact ⟨_, .single hxx', .single (.mul_one _)⟩
    | mul_right _ h1 => cases h1
  | one_ldiv y =>
    cases hac with
    | one_ldiv => exact .refl Step y
    | ldiv_left _ h1 => cases h1
    | ldiv_right _ hyy' => exact ⟨_, .single hyy', .single (.one_ldiv _)⟩
  | mul_left _ hxx' ih =>
    cases hac with
    | mul_ldiv _ z => exact (joinable_mul_ldiv_right_step (.mul_left _ hxx')).symm
    | one_mul => cases hxx'
    | mul_one => exact ⟨_, .single (.mul_one _), .single hxx'⟩
    | mul_left _ hxx'' => exact joinable_mul_left _ (ih _ hxx'')
    | mul_right _ hyy' => exact ⟨_, .single (.mul_right _ hyy'), .single (.mul_left _ hxx')⟩
  | mul_right _ hyy' ih =>
    cases hac with
    | mul_ldiv _ z => exact (joinable_mul_ldiv_right_step (.mul_right _ hyy')).symm
    | one_mul => exact ⟨_, .single (.one_mul _), .single hyy'⟩
    | mul_one => cases hyy'
    | mul_left _ hxx' => exact ⟨_, .single (.mul_left _ hxx'), .single (.mul_right _ hyy')⟩
    | mul_right _ hyy'' => exact joinable_mul_right _ (ih _ hyy'')
  | ldiv_left _ hxx' ih =>
    cases hac with
    | one_ldiv => cases hxx'
    | ldiv_left _ hxx'' => exact joinable_ldiv_left _ (ih _ hxx'')
    | ldiv_right _ hyy' => exact ⟨_, .single (.ldiv_right _ hyy'), .single (.ldiv_left _ hxx')⟩
  | ldiv_right _ hyy' ih =>
    cases hac with
    | one_ldiv => exact ⟨_, .single (.one_ldiv _), .single hyy'⟩
    | ldiv_left _ hxx' => exact ⟨_, .single (.ldiv_left _ hxx'), .single (.ldiv_right _ hyy')⟩
    | ldiv_right _ hyy'' => exact joinable_ldiv_right _ (ih _ hyy'')

/-- The one-step rewriting relation `LPMTerm.Step` is confluent (by Newman's Lemma). -/
theorem isConfluent_step {α : Type u} : Relation.IsConfluent (Step (α := α)) :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
    isTerminating_step isLocallyConfluent_step

/-- Every `LPMTerm` reduces to a unique normal form under `LPMTerm.Step`. -/
theorem existsUnique_normalForm {α : Type u} (t : LPMTerm α) :
    ∃! nf : LPMTerm α, Relation.HasNormalForm Step t nf :=
  existsUnique_of_exists_of_unique
    (Relation.exists_hasNormalForm_of_isTerminating isTerminating_step t)
    (fun _ _ h₁ h₂ ↦ Relation.normalForm_unique_of_isConfluent isConfluent_step h₁ h₂)

/-- Every variable term `LPMTerm.var a` is in normal form under `LPMTerm.Step`. -/
theorem isNormalForm_var {α : Type u} (a : α) : Relation.IsNormalForm Step (var a) :=
  fun _ h ↦ by cases h

end Rewriting

end LPMTerm

/-! ### Free Left Pseudocancellative Magmas -/

/-- The free left pseudocancellative magma generated by `α`, defined as the quotient of
`LPMTerm α` by the rewriting relation `LPMTerm.Step`. -/
def FreeLPM (α : Type u) : Type u := Quot (LPMTerm.Step (α := α))

namespace FreeLPM

section Basic

/-- Canonical quotient projection from `LPMTerm α` to `FreeLPM α`. -/
def mk {α : Type u} : LPMTerm α → FreeLPM α := Quot.mk LPMTerm.Step

/-- Canonical embedding of a generator `a : α` into `FreeLPM α`. -/
def of {α : Type u} (a : α) : FreeLPM α := mk (.var a)

/-- Induction principle for `FreeLPM α`: to prove a property for all elements of `FreeLPM α`, it
suffices to prove it for `FreeLPM.mk t` for every `t : LPMTerm α`. -/
@[elab_as_elim]
theorem ind {α : Type u} {motive : FreeLPM α → Prop}
    (h : ∀ t : LPMTerm α, motive (mk t)) (x : FreeLPM α) : motive x :=
  Quot.ind h x

/-- Lifts a binary operation on `LPMTerm α` respecting `LPMTerm.Step` in both arguments to
`FreeLPM α`. -/
def lift₂ {α : Type u} {β : Type*} (f : LPMTerm α → LPMTerm α → β)
    (hl : ∀ a a' b, LPMTerm.Step a a' → f a b = f a' b)
    (hr : ∀ a b b', LPMTerm.Step b b' → f a b = f a b') :
    FreeLPM α → FreeLPM α → β :=
  Quot.lift (fun a ↦ Quot.lift (f a) (hr a))
    (fun a a' ha ↦ funext fun y ↦
      ind (motive := fun y ↦ Quot.lift (f a) (hr a) y = Quot.lift (f a') (hr a') y)
        (fun b ↦ hl a a' b ha) y)

/-- Two terms represent the same element of `FreeLPM α` if and only if they are convertible under
`Relation.EqvGen LPMTerm.Step`. -/
theorem mk_eq_mk_iff {α : Type u} {a b : LPMTerm α} :
    mk a = mk b ↔ Relation.EqvGen LPMTerm.Step a b := Quot.eq

/-- Canonical left pseudocancellative magma structure on `FreeLPM α`. -/
instance instLeftPseudocancellativeMagma {α : Type u} :
    LeftPseudocancellativeMagma (FreeLPM α) where
  one := mk .one
  mul := lift₂ (fun a b ↦ mk (.mul a b))
    (fun _ _ _ h ↦ Quot.sound (.mul_left _ h))
    (fun _ _ _ h ↦ Quot.sound (.mul_right _ h))
  ldiv := lift₂ (fun a b ↦ mk (.ldiv a b))
    (fun _ _ _ h ↦ Quot.sound (.ldiv_left _ h))
    (fun _ _ _ h ↦ Quot.sound (.ldiv_right _ h))
  one_mul x := ind (fun a ↦ Quot.sound (.one_mul a)) x
  mul_one x := ind (fun a ↦ Quot.sound (.mul_one a)) x
  mul_ldiv_cancel x y := by
    refine ind (fun a ↦ ?_) x
    refine ind (fun b ↦ ?_) y
    exact Quot.sound (.mul_ldiv a b)

/-- Multiplication in `FreeLPM α` on quotient representatives. -/
@[simp, grind =] theorem mul_mk {α : Type u} (a b : LPMTerm α) :
    mk a * mk b = mk (.mul a b) := rfl

/-- Left division in `FreeLPM α` on quotient representatives. -/
@[simp, grind =] theorem ldiv_mk {α : Type u} (a b : LPMTerm α) :
    LeftPseudocancellativeMagma.ldiv (mk a) (mk b) = mk (.ldiv a b) := rfl

/-- Evaluating a term `t : LPMTerm α` under the generator embedding `FreeLPM.of` recovers `mk t`. -/
@[simp, grind =] theorem eval_of {α : Type u} (t : LPMTerm α) :
    LPMTerm.eval (of (α := α)) t = mk t := by
  induction t with
  | one => rfl
  | var _ => rfl
  | mul x y ihx ihy => simp only [LPMTerm.eval_mul, ihx, ihy, mul_mk]
  | ldiv x y ihx ihy => simp only [LPMTerm.eval_ldiv, ihx, ihy, ldiv_mk]

/-- Universal property of `FreeLPM α`: any function `f : α → M` into a left pseudocancellative
magma extends to a homomorphism `FreeLPM α →ₗₚₘ M`. -/
def lift {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M] (f : α → M) :
    FreeLPM α →ₗₚₘ M where
  toFun := Quot.lift (LPMTerm.eval f) (fun _ _ h ↦ LPMTerm.eval_eq_of_step f h)
  map_one' := rfl
  map_mul' x y := by
    refine ind (fun _ ↦ ?_) x
    refine ind (fun _ ↦ rfl) y
  map_ldiv' x y := by
    refine ind (fun _ ↦ ?_) x
    refine ind (fun _ ↦ rfl) y

/-- Applying `FreeLPM.lift f` to `mk t` evaluates `t` under `f`. -/
@[simp, grind =] theorem lift_mk {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (f : α → M) (t : LPMTerm α) : lift f (mk t) = LPMTerm.eval f t := rfl

/-- Applying `FreeLPM.lift f` to a generator `of a` yields `f a`. -/
@[simp, grind =] theorem lift_of {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (f : α → M) (a : α) : lift f (of a) = f a := rfl

/-- Two homomorphisms out of `FreeLPM α` agree if and only if they agree on all generators. -/
theorem hom_ext {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    {g₁ g₂ : FreeLPM α →ₗₚₘ M} (h : ∀ a : α, g₁ (of a) = g₂ (of a)) : g₁ = g₂ := by
  ext x
  refine ind (fun t ↦ ?_) x
  induction t with
  | one => exact (map_one g₁).trans (map_one g₂).symm
  | var a => exact h a
  | mul x y ihx ihy =>
    change g₁ (mk x * mk y) = g₂ (mk x * mk y)
    simp only [map_mul, ihx, ihy]
  | ldiv x y ihx ihy =>
    change g₁ (LeftPseudocancellativeMagma.ldiv (mk x) (mk y)) =
      g₂ (LeftPseudocancellativeMagma.ldiv (mk x) (mk y))
    simp only [LPMHom.map_ldiv, ihx, ihy]

/-- Equivalence between `LPMHom`s out of `FreeLPM α` and functions `α → M`. -/
def liftEquiv {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M] :
    (FreeLPM α →ₗₚₘ M) ≃ (α → M) where
  toFun φ a := φ (of a)
  invFun := lift
  left_inv _ := hom_ext fun _ ↦ rfl
  right_inv _ := rfl

/-- Applying `FreeLPM.liftEquiv φ` to `a` evaluates `φ` at `of a`. -/
@[simp] theorem liftEquiv_apply {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (φ : FreeLPM α →ₗₚₘ M) (a : α) : liftEquiv φ a = φ (of a) := rfl

/-- The inverse of `FreeLPM.liftEquiv` is `FreeLPM.lift`. -/
@[simp] theorem liftEquiv_symm_apply {α : Type u} {M : Type*} [LeftPseudocancellativeMagma M]
    (f : α → M) : (liftEquiv (α := α) (M := M)).symm f = lift f := rfl

end Basic

section NormalForm

/-- Canonical normal form representative in `LPMTerm α` of an element `x : FreeLPM α`. -/
noncomputable def nf {α : Type u} (x : FreeLPM α) : LPMTerm α :=
  Quot.lift LPMTerm.isTerminating_step.normalForm
    (fun _ _ h ↦ (LPMTerm.isTerminating_step.eqvGen_iff_normalForm_eq
      LPMTerm.isConfluent_step).mp (.rel _ _ h)) x

/-- The canonical normal form of `mk t` is `LPMTerm.isTerminating_step.normalForm t`. -/
@[simp] theorem nf_mk {α : Type u} (t : LPMTerm α) :
    nf (mk t) = LPMTerm.isTerminating_step.normalForm t := rfl

/-- The canonical representative `FreeLPM.nf x` is in normal form under `LPMTerm.Step`. -/
theorem isNormalForm_nf {α : Type u} (x : FreeLPM α) :
    Relation.IsNormalForm LPMTerm.Step (nf x) :=
  ind (fun t ↦ (LPMTerm.isTerminating_step.hasNormalForm_normalForm t).2) x

/-- Re-injecting `FreeLPM.nf x` into `FreeLPM α` recovers `x`. -/
@[simp] theorem mk_nf {α : Type u} (x : FreeLPM α) : mk (nf x) = x := by
  refine ind (fun t ↦ ?_) x
  exact Quot.eq.mpr (Relation.EqvGen.reflTransGen_le_eqvGen LPMTerm.Step _ _
    (LPMTerm.isTerminating_step.hasNormalForm_normalForm t).1).symm

/-- Two elements of `FreeLPM α` are equal if and only if their normal forms coincide. -/
theorem eq_iff_nf_eq {α : Type u} {x y : FreeLPM α} : x = y ↔ nf x = nf y := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [← mk_nf x, ← mk_nf y, h]

/-- Characterization of `FreeLPM.nf x`: a term `t` equals `nf x` if and only if `mk t = x` and
`t` is in normal form. -/
theorem nf_eq_iff {α : Type u} {x : FreeLPM α} {t : LPMTerm α} :
    nf x = t ↔ mk t = x ∧ Relation.IsNormalForm LPMTerm.Step t := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨mk_nf x, isNormalForm_nf x⟩
  · rintro ⟨hmk, hnf⟩
    have heqv : Relation.EqvGen LPMTerm.Step t (nf x) :=
      Quot.eq.mp (hmk.trans (mk_nf x).symm)
    exact (Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent
      LPMTerm.isConfluent_step heqv hnf (isNormalForm_nf x)).symm

/-- Every element of `FreeLPM α` admits a unique normal form representative in `LPMTerm α`. -/
theorem existsUnique_normalForm {α : Type u} (x : FreeLPM α) :
    ∃! t : LPMTerm α, mk t = x ∧ Relation.IsNormalForm LPMTerm.Step t :=
  ⟨nf x, ⟨mk_nf x, isNormalForm_nf x⟩, fun _ h ↦ (nf_eq_iff.mpr h).symm⟩

/-- The canonical normal form of a generator `of a` is `LPMTerm.var a`. -/
@[simp] theorem nf_of {α : Type u} (a : α) : nf (of a) = .var a :=
  nf_eq_iff.mpr ⟨rfl, LPMTerm.isNormalForm_var a⟩

/-- The generator insertion `FreeLPM.of : α → FreeLPM α` is injective. -/
@[simp] theorem of_eq_iff {α : Type u} {a b : α} : of a = of b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hnf : LPMTerm.var a = LPMTerm.var b := by
    simpa only [nf_of] using eq_iff_nf_eq.mp h
  exact LPMTerm.var.inj hnf

end NormalForm

section Witnesses

/-- Non-degeneracy witness: `FreeLPM α` is nontrivial whenever `α` is nontrivial. -/
instance instNontrivial {α : Type u} [Nontrivial α] : Nontrivial (FreeLPM α) :=
  ⟨let ⟨a, b, hab⟩ := exists_pair_ne α; ⟨of a, of b, fun h ↦ hab (of_eq_iff.mp h)⟩⟩

/-- Separating witness on `FreeLPM Bool`: the free left pseudocancellative magma on `Bool` does
not satisfy `ldiv x (x * y) = y`, so it is a proper left pseudocancellative magma rather than a
left loop. -/
theorem not_ldiv_mul_cancel_bool :
    LeftPseudocancellativeMagma.ldiv (of true) (of true * of false) ≠ of false := by
  have hnf : Relation.IsNormalForm LPMTerm.Step
      (.ldiv (.var true) (.mul (.var true) (.var false))) := by
    intro u hu
    cases hu with
    | ldiv_left _ hl => cases hl
    | ldiv_right _ hr =>
      cases hr with
      | mul_left _ hll => cases hll
      | mul_right _ hlr => cases hlr
  intro heq
  have hmk : mk (.ldiv (.var true) (.mul (.var true) (.var false))) = of false := by
    simpa only [of, mul_mk, ldiv_mk] using heq
  have hterm : LPMTerm.ldiv (.var true) (.mul (.var true) (.var false)) = .var false := by
    calc
      LPMTerm.ldiv (.var true) (.mul (.var true) (.var false)) =
          nf (mk (.ldiv (.var true) (.mul (.var true) (.var false)))) :=
        (nf_eq_iff.mpr ⟨rfl, hnf⟩).symm
      _ = nf (of false) := eq_iff_nf_eq.mp hmk
      _ = .var false := nf_of false
  cases hterm

end Witnesses

end FreeLPM

end Papers.arxiv_2409_19076
