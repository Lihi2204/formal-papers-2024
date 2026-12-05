module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Standefer, Shay Allen Logan, Thomas
   Macaulay Ferguson, "Topics, Non-Uniform Substitutions, and Variable Sharing",
   arXiv:2409.08942v1, https://arxiv.org/abs/2409.08942v1, DOI:
   https://doi.org/10.1017/s1755020325100725. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08942.HilbertInvariance

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Classical Lericone Invariant Logic, Skeletons, and Semantic Compactness

Lericone-substitution closure and interior (`IsLericoneSubstClosed`, `lrcnClosure`), substitution
composition (`LericoneSubst.star`) and assignment-substitution action (`LericoneAssign.bullet`),
skeletons and inverse plain substitutions (`IsSkeletonOf`, `IsSkeleton`, `LericoneSubst.invPlain`)
together with classical valuation transfer for both `IsAtomicInjective` and
`IsAtomicFaithfulInjective`, the identity $\mathbf{CL}^{\mathsf{LRCN}} = \mathbf{CLV}$
(`lrcnClosure_classicalLogic_eq_clvLogic`), and semantic compactness of $\vDash_{\mathsf{LRCN}}$
(`exists_finset_subset_of_lericoneEntails`, `lericoneEntails_iff_exists_finset_subset`) under
standard Lean axioms.

## Main declarations

- `IsLericoneSubstClosed`, `lrcnClosure`, `LericoneSubst.star`, `LericoneSubst.apply_star`,
  `isLericoneSubstClosed_lrcnClosure`, `subset_lrcnClosure_of_isLericoneSubstClosed`,
  `LericoneAssign.bullet`, `LericoneAssign.eval_bullet`, `isLericoneSubstClosed_clvLogic`.
- `IsSkeletonOf`, `IsSkeleton`, `LericoneSubst.invPlain`,
  `LericoneSubst.IsAtomicInjective.subst_invPlain`,
  `LericoneSubst.IsAtomicFaithfulInjective.subst_invPlain`,
  `LericoneSubst.IsAtomicFaithfulInjective.exists_classical_evalBool_eq`,
  `mem_lrcnClosure_iff_of_isSkeletonOf`, `exists_classical_eval_eq_of_isSkeleton`,
  `lrcnClosure_classicalLogic_subset_clvLogic`, `lrcnClosure_classicalLogic_eq_clvLogic`.
- `LericoneSubst.applySet`, `LericoneSubst.imageEps`,
  `lericoneEntails_iff_classicalEntails_of_isAtomicInjective`,
  `lericoneEntails_iff_univAtomicSubst`, `exists_isAtomicInjective_self`,
  `lericoneEntails_iff_forall_isAtomicInjective`, `exists_finset_subset_of_lericoneEntails`,
  `lericoneEntails_iff_exists_finset_subset`.

## Source correspondence

Formalizes Sections 4.1 and 4.3 (`main.tex` lines 468–610, 770–835) of Shawn Standefer, Shay Allen
Logan, and Thomas Macaulay Ferguson, *Topics, Non-Uniform Substitutions, and Variable Sharing*
(`arXiv:2409.08942v1`, `main.tex`):

- Section 4.1 (`main.tex` lines 468–610), Definitions 11–16, Lemmas 4–10, & Theorem 3:
  `IsLericoneSubstClosed`, `lrcnClosure`, `LericoneSubst.star`, `LericoneSubst.apply_star`,
  `isLericoneSubstClosed_lrcnClosure`, `subset_lrcnClosure_of_isLericoneSubstClosed`,
  `LericoneAssign.bullet`, `LericoneAssign.eval_bullet`, `isLericoneSubstClosed_clvLogic`,
  `IsSkeletonOf`, `IsSkeleton`, `LericoneSubst.invPlain`,
  `LericoneSubst.IsAtomicInjective.subst_invPlain`, `mem_lrcnClosure_iff_of_isSkeletonOf`,
  `exists_classical_eval_eq_of_isSkeleton`, `lrcnClosure_classicalLogic_subset_clvLogic`,
  `lrcnClosure_classicalLogic_eq_clvLogic`.
- Section 4.3 (`main.tex` lines 770–835), Lemmas 14–16, Corollary
  6, & Theorem 5: `LericoneSubst.applySet`,
  `LericoneSubst.imageEps`, `lericoneEntails_of_classicalEntails_of_isAtomicInjective`,
  `LericoneEntails.classicalEntails`, `lericoneEntails_iff_classicalEntails_of_isAtomicInjective`,
  `lericoneEntails_iff_univAtomicSubst`, `exists_isAtomicInjective_self`,
  `not_isAtomicInjective_of_finite`, `lericoneEntails_iff_forall_isAtomicInjective`,
  `exists_finset_subset_of_lericoneEntails`, `lericoneEntails_iff_exists_finset_subset`.

## Formalization Notes

- Section 4.1, conditional evaluation clause (`main.tex` lines 475–480): under
  `LericoneAssign.evalCFreeVariant` (interpreting the literal "$c$-free" guard with
  $c\overline{x} \mapsto \overline{x}c$), every assignment on $\mathbb{N}$ validates
  $\neg\neg(p_0 \to p_0)$ (`evalCFreeVariant_neg_neg_imp_self_eq_true`), whereas
  $\neg\neg(p_0 \to p_0) \notin \mathbf{CL}^{\mathsf{LRCN}}$
  (`not_mem_lrcnClosure_classicalLogic_neg_neg_imp_self`), refuting Theorem 3 under the literal
  "$c$-free" guard.

## Formalization notes

- Section 2 (`main.tex` line 108) fixes a countably infinite atom set $\mathsf{At}$; generalizing
  to an arbitrary variable carrier `α : Type u`, an endomorphic atomic injective substitution
  exists under `[Infinite α]` (`exists_isAtomicInjective_self`, `not_isAtomicInjective_of_finite`),
  while the polymorphic universal substitution `univAtomicSubst` into `LericoneSeq × α` establishes
  Theorem 3 (`lrcnClosure_classicalLogic_eq_clvLogic`) and Theorem 5
  (`lericoneEntails_iff_exists_finset_subset`) unconditionally over every variable carrier `α`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

/-! ### Lericone Substitution Closure, Operations `⋆` and `•`, Skeletons, and `CL^LRCN = CLV` -/

section ClosureAndSkeletons
variable {α : Type u} {β : Type v} {γ : Type w}

/-- Closure of a formula set `X` under lericone substitutions at root $\varepsilon$. -/
def IsLericoneSubstClosed (X : Set (RelevantFormula α)) : Prop :=
  ∀ ⦃A⦄, A ∈ X → ∀ σ : LericoneSubst α α, σ.apply .eps A ∈ X
lemma isLericoneSubstClosed_def (X : Set (RelevantFormula α)) :
    IsLericoneSubstClosed X =
      ∀ ⦃A⦄, A ∈ X → ∀ σ : LericoneSubst α α, σ.apply .eps A ∈ X := rfl
@[simp, grind =] theorem isLericoneSubstClosed_iff {X : Set (RelevantFormula α)} :
    IsLericoneSubstClosed X ↔
      ∀ ⦃A⦄, A ∈ X → ∀ σ : LericoneSubst α α, σ.apply .eps A ∈ X := Iff.rfl

/-- Every set closed under lericone substitutions is closed under plain uniform substitutions. -/
theorem IsLericoneSubstClosed.isPlainSubstClosed {X : Set (RelevantFormula α)}
    (hX : IsLericoneSubstClosed X) : IsPlainSubstClosed X :=
  isPlainSubstClosed_iff.mpr fun _ hA σ₀ ↦ by simpa using hX hA (LericoneSubst.ofPlain σ₀)

/-- `bmLogic α` is closed under lericone substitutions. -/
theorem isLericoneSubstClosed_bmLogic : IsLericoneSubstClosed (bmLogic α) :=
  fun _ hA σ ↦ bmProvable_lericoneSubst_apply_eps hA σ

/-- Lericone-invariant interior $X^{\mathsf{LRCN}}$ of a formula set `X`. -/
def lrcnClosure (X : Set (RelevantFormula α)) : Set (RelevantFormula α) :=
  {A | ∀ σ : LericoneSubst α α, σ.apply .eps A ∈ X}
lemma lrcnClosure_def (X : Set (RelevantFormula α)) :
    lrcnClosure X = {A | ∀ σ : LericoneSubst α α, σ.apply .eps A ∈ X} := rfl
@[simp, grind =] theorem mem_lrcnClosure_iff {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} :
    A ∈ lrcnClosure X ↔ ∀ σ : LericoneSubst α α, σ.apply .eps A ∈ X := Iff.rfl
theorem lrcnClosure_subset (X : Set (RelevantFormula α)) : lrcnClosure X ⊆ X := fun _ hA ↦ by
  simpa using hA LericoneSubst.id

/-- Under `evalCFreeVariant`, every assignment on `ℕ` evaluates $\neg\neg(p_0 \to p_0)$ to `true`
at `.eps`. -/
theorem evalCFreeVariant_neg_neg_imp_self_eq_true (f : LericoneAssign ℕ) :
    f.evalCFreeVariant .eps (((var 0).imp (var 0)).neg.neg) = true := by
  change !!(!(f (.n (.n .c)) 0) || f (.n (.n .c)) 0) = true
  cases f (.n (.n .c)) 0 <;> rfl

/-- The formula $\neg\neg(p_0 \to p_0)$ does not belong to
`lrcnClosure (classicalLogic ℕ)`. -/
theorem not_mem_lrcnClosure_classicalLogic_neg_neg_imp_self :
    ((var 0).imp (var 0)).neg.neg ∉ lrcnClosure (classicalLogic ℕ) := by
  intro hmem
  let σ : LericoneSubst ℕ ℕ := fun z _ ↦ if z = .l (.n (.n .eps)) then .var 0 else .var 1
  have hv := isClassicalTautology_iff.mp (mem_classicalLogic_iff.mp (hmem σ)) (fun k ↦ k == 0)
  have happ : σ.apply .eps (((var 0).imp (var 0)).neg.neg) = ((var 0).imp (var 1)).neg.neg := rfl
  rw [happ] at hv; simp at hv

/-- Composition $(\sigma \star \tau)(\overline{x}, p) =
\sigma(\overline{x}, \tau(\overline{x}, p))$ of lericone substitutions. -/
def LericoneSubst.star (σ : LericoneSubst β γ) (τ : LericoneSubst α β) : LericoneSubst α γ :=
  fun x a ↦ σ.apply x (τ x a)
lemma LericoneSubst.star_def (σ : LericoneSubst β γ) (τ : LericoneSubst α β) :
    σ.star τ = fun x a ↦ σ.apply x (τ x a) := rfl
@[simp, grind =] theorem LericoneSubst.star_apply (σ : LericoneSubst β γ) (τ : LericoneSubst α β)
    (x : LericoneSeq) (a : α) : (σ.star τ) x a = σ.apply x (τ x a) := rfl

/-- Composition identity $(\sigma \star \tau)(\overline{x}, A) =
\sigma(\overline{x}, \tau(\overline{x}, A))$ for all $\overline{x}$ and $A$. -/
@[simp, grind =] theorem LericoneSubst.apply_star (σ : LericoneSubst β γ) (τ : LericoneSubst α β)
    (x : LericoneSeq) (A : RelevantFormula α) :
    (σ.star τ).apply x A = σ.apply x (τ.apply x A) := by
  induction A generalizing x with
  | var _ | and _ _ _ _ | or _ _ _ _ | neg _ _ => simp [*]
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx; simp [ih₁, ih₂]
    · rw [LericoneSubst.apply_imp_of_ne_eps _ hx, LericoneSubst.apply_imp_of_ne_eps _ hx,
        LericoneSubst.apply_imp_of_ne_eps _ hx, ih₁, ih₂]

/-- `lrcnClosure X` is closed under lericone substitutions. -/
theorem isLericoneSubstClosed_lrcnClosure (X : Set (RelevantFormula α)) :
    IsLericoneSubstClosed (lrcnClosure X) := fun _ hA σ τ ↦ by
  rw [← LericoneSubst.apply_star]; exact hA (τ.star σ)

/-- Every lericone-substitution-closed subset `Y ⊆ X` satisfies `Y ⊆ lrcnClosure X`. -/
theorem subset_lrcnClosure_of_isLericoneSubstClosed {X Y : Set (RelevantFormula α)}
    (hYX : Y ⊆ X) (hY : IsLericoneSubstClosed Y) : Y ⊆ lrcnClosure X :=
  fun _ hA σ ↦ hYX (hY hA σ)

/-- Action $(f \bullet \sigma)(\overline{x}, p) = f(\overline{x}, \sigma(\overline{x}, p))$ of a
lericone substitution on a lericone assignment. -/
def LericoneAssign.bullet (f : LericoneAssign β) (σ : LericoneSubst α β) : LericoneAssign α :=
  fun x a ↦ f.eval x (σ x a)
lemma LericoneAssign.bullet_def (f : LericoneAssign β) (σ : LericoneSubst α β) :
    f.bullet σ = fun x a ↦ f.eval x (σ x a) := rfl
@[simp, grind =] theorem LericoneAssign.bullet_apply (f : LericoneAssign β)
    (σ : LericoneSubst α β) (x : LericoneSeq) (a : α) :
    (f.bullet σ) x a = f.eval x (σ x a) := rfl

/-- Evaluation identity $(f \bullet \sigma)(\overline{x}, A) =
f(\overline{x}, \sigma(\overline{x}, A))$ for all $\overline{x}$ and $A$. -/
@[simp, grind =] theorem LericoneAssign.eval_bullet (f : LericoneAssign β)
    (σ : LericoneSubst α β) (x : LericoneSeq) (A : RelevantFormula α) :
    (f.bullet σ).eval x A = f.eval x (σ.apply x A) := by
  induction A generalizing x with
  | var _ | and _ _ _ _ | or _ _ _ _ | neg _ _ => simp [*]
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx; simp [ih₁, ih₂]
    · rw [LericoneAssign.eval_imp_of_ne_eps _ hx, LericoneSubst.apply_imp_of_ne_eps _ hx,
        LericoneAssign.eval_imp_of_ne_eps _ hx, ih₁, ih₂]

/-- Polymorphic lericone-substitution invariance of classical lericone validity. -/
theorem IsClassicallyLericoneValid.apply_eps {A : RelevantFormula α}
    (hA : IsClassicallyLericoneValid A) (σ : LericoneSubst α β) :
    IsClassicallyLericoneValid (σ.apply .eps A) := by
  rw [isClassicallyLericoneValid_iff_eval] at hA ⊢
  exact fun f ↦ by rw [← f.eval_bullet]; exact hA (f.bullet σ)

/-- `clvLogic α` is closed under lericone substitutions. -/
theorem isLericoneSubstClosed_clvLogic : IsLericoneSubstClosed (clvLogic α) :=
  fun _ hA σ ↦ hA.apply_eps σ

/-- Every classically lericone valid formula is a classical tautology (`clvLogic α ⊆
classicalLogic α`). -/
theorem clvLogic_subset_classicalLogic : clvLogic α ⊆ classicalLogic α := fun _ hA ↦
  mem_classicalLogic_iff.mpr <| isClassicalTautology_iff.mpr fun v ↦ by
    simpa using isClassicallyLericoneValid_iff_eval.mp hA (LericoneAssign.ofClassical v)

/-- `B` is a *skeleton* of `A` when `ι.apply .eps A = B` for some atomic injective `ι`. -/
def IsSkeletonOf (B A : RelevantFormula α) : Prop :=
  ∃ ι : LericoneSubst α α, ι.IsAtomicInjective ∧ ι.apply .eps A = B
lemma isSkeletonOf_def (B A : RelevantFormula α) :
    IsSkeletonOf B A = ∃ ι : LericoneSubst α α, ι.IsAtomicInjective ∧ ι.apply .eps A = B := rfl
@[simp, grind =] theorem isSkeletonOf_iff {B A : RelevantFormula α} :
    IsSkeletonOf B A ↔ ∃ ι : LericoneSubst α α, ι.IsAtomicInjective ∧ ι.apply .eps A = B :=
  Iff.rfl

/-- `B` is a *skeleton* when `B` is a skeleton of some formula `A`. -/
def IsSkeleton (B : RelevantFormula α) : Prop := ∃ A : RelevantFormula α, IsSkeletonOf B A
lemma isSkeleton_def (B : RelevantFormula α) :
    IsSkeleton B = ∃ A : RelevantFormula α, IsSkeletonOf B A := rfl
@[simp, grind =] theorem isSkeleton_iff {B : RelevantFormula α} :
    IsSkeleton B ↔ ∃ A : RelevantFormula α, IsSkeletonOf B A := Iff.rfl

/-- Inverse plain substitution $\iota^{-1}$ recovering the source atom of an atomic
substitution. -/
noncomputable def LericoneSubst.invPlain (ι : LericoneSubst α α) : α → RelevantFormula α :=
  fun p ↦ by
    classical
    exact if h : ∃ q : α, ∃ x : LericoneSeq, ι x q = .var p then .var h.choose else .var p
lemma LericoneSubst.invPlain_def (ι : LericoneSubst α α) (p : α) :
    ι.invPlain p =
      let _ := Classical.propDecidable
      if h : ∃ q : α, ∃ x : LericoneSeq, ι x q = .var p then .var h.choose else .var p := rfl

/-- When `ι` is atomic injective and `ι x q = .var p`, `ι.invPlain p = .var q` independently of
`x`. -/
theorem LericoneSubst.IsAtomicInjective.invPlain_apply_eq_var {ι : LericoneSubst α α}
    (hι : ι.IsAtomicInjective) {x : LericoneSeq} {q p : α} (h : ι x q = .var p) :
    ι.invPlain p = .var q := by
  classical
  have hex : ∃ q' : α, ∃ x' : LericoneSeq, ι x' q' = .var p := ⟨q, x, h⟩
  obtain ⟨_, hx'⟩ := hex.choose_spec
  have hq : hex.choose = q := (hι.eq_iff.mp (hx'.trans h.symm)).2
  simp [LericoneSubst.invPlain_def, hex, hq]

/-- When `ι` is atomic injective, `(ι.apply x A).subst ι.invPlain = A` for all `x` and `A`. -/
@[grind =] theorem LericoneSubst.IsAtomicInjective.subst_invPlain {ι : LericoneSubst α α}
    (hι : ι.IsAtomicInjective) (x : LericoneSeq) (A : RelevantFormula α) :
    (ι.apply x A).subst ι.invPlain = A := by
  induction A generalizing x with
  | var q =>
    obtain ⟨p, hp⟩ := hι.isAtomic x q
    rw [LericoneSubst.apply_var, hp, subst_var, hι.invPlain_apply_eq_var hp]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx; simp [ih₁, ih₂]
    · rw [LericoneSubst.apply_imp_of_ne_eps _ hx, subst_imp, ih₁, ih₂]

/-- When `ι` is atomic faithful injective and `ι x q = .var p`, `ι.invPlain p = .var q`
independently of `x`. -/
theorem LericoneSubst.IsAtomicFaithfulInjective.invPlain_apply_eq_var {ι : LericoneSubst α α}
    (hι : ι.IsAtomicFaithfulInjective) {x : LericoneSeq} {q p : α} (h : ι x q = .var p) :
    ι.invPlain p = .var q := by
  classical
  have hex : ∃ q' : α, ∃ x' : LericoneSeq, ι x' q' = .var p := ⟨q, x, h⟩
  obtain ⟨_, hx'⟩ := hex.choose_spec
  have hq : hex.choose = q := (hι.eq_iff.mp (hx'.trans h.symm)).2
  simp [LericoneSubst.invPlain_def, hex, hq]

/-- When `ι` is atomic faithful injective, `(ι.apply x A).subst ι.invPlain = A` for all `x` and
`A`. -/
@[grind =] theorem LericoneSubst.IsAtomicFaithfulInjective.subst_invPlain {ι : LericoneSubst α α}
    (hι : ι.IsAtomicFaithfulInjective) (x : LericoneSeq) (A : RelevantFormula α) :
    (ι.apply x A).subst ι.invPlain = A := by
  induction A generalizing x with
  | var q =>
    obtain ⟨p, hp⟩ := hι.isAtomic x q
    rw [LericoneSubst.apply_var, hp, subst_var, hι.invPlain_apply_eq_var hp]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx; simp [ih₁, ih₂]
    · rw [LericoneSubst.apply_imp_of_ne_eps _ hx, subst_imp, ih₁, ih₂]

/-- For every `X` and every skeleton `B` of `A`, `A ∈ lrcnClosure X ↔ B ∈ lrcnClosure X`. -/
theorem mem_lrcnClosure_iff_of_isSkeletonOf {X : Set (RelevantFormula α)}
    {A B : RelevantFormula α} (hB : IsSkeletonOf B A) :
    A ∈ lrcnClosure X ↔ B ∈ lrcnClosure X := by
  obtain ⟨ι, hι, rfl⟩ := hB
  refine ⟨fun hA ↦ isLericoneSubstClosed_lrcnClosure X hA ι, fun hιA ↦ ?_⟩
  simpa [hι.subst_invPlain .eps A] using
    (isLericoneSubstClosed_lrcnClosure X).isPlainSubstClosed hιA ι.invPlain

/-- General classical valuation matching lemma for atomic injective substitutions. -/
theorem LericoneSubst.IsAtomicInjective.exists_classical_evalBool_eq {ι : LericoneSubst α β}
    (hι : ι.IsAtomicInjective) (f : LericoneAssign β) :
    ∃ g : β → Bool, ∀ (z : LericoneSeq) (C : RelevantFormula α),
      (ι.apply z C).evalBool g = f.eval z (ι.apply z C) := by
  classical
  let g : β → Bool := fun p ↦
    if h : ∃ x : LericoneSeq, ∃ q : α, ι x q = .var p then f h.choose p else true
  refine ⟨g, fun z C ↦ ?_⟩
  induction C generalizing z with
  | var q =>
    obtain ⟨p, hp⟩ := hι.isAtomic z q
    have hex : ∃ x : LericoneSeq, ∃ q' : α, ι x q' = .var p := ⟨z, q, hp⟩
    obtain ⟨_, hq'⟩ := hex.choose_spec
    have hz : hex.choose = z := (hι.eq_iff.mp (hq'.trans hp.symm)).1
    simp [hp, g, hex, hz]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ =>
    by_cases hz : z = .eps
    · subst hz; simp [ih₁, ih₂]
    · rw [LericoneSubst.apply_imp_of_ne_eps _ hz, LericoneAssign.eval_imp_of_ne_eps _ hz,
        evalBool_imp, ih₁, ih₂]

/-- Classical valuation matching `f.faithfulNormalize` along any atomic faithful injective
substitution `ι`. -/
theorem LericoneSubst.IsAtomicFaithfulInjective.exists_classical_evalBool_eq_faithfulNormalize
    {ι : LericoneSubst α β} (hι : ι.IsAtomicFaithfulInjective) (f : LericoneAssign β) :
    ∃ g : β → Bool, ∀ (z : LericoneSeq) (C : RelevantFormula α),
      (ι.apply z C).evalBool g = f.faithfulNormalize.eval z (ι.apply z C) := by
  classical
  let g : β → Bool := fun p ↦
    if h : ∃ x : LericoneSeq, ∃ q : α, ι x q = .var p then f h.choose.faithfulNorm p else true
  refine ⟨g, fun z C ↦ ?_⟩
  induction C generalizing z with
  | var q =>
    obtain ⟨p, hp⟩ := hι.isAtomic z q
    have hex : ∃ x : LericoneSeq, ∃ q' : α, ι x q' = .var p := ⟨z, q, hp⟩
    obtain ⟨_, hq'⟩ := hex.choose_spec
    have hz : hex.choose.faithfulNorm = z.faithfulNorm := (hι.eq_iff.mp (hq'.trans hp.symm)).1
    simp [hp, g, hex, hz]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ =>
    by_cases hz : z = .eps
    · subst hz; simp [ih₁, ih₂]
    · rw [LericoneSubst.apply_imp_of_ne_eps _ hz, LericoneAssign.eval_imp_of_ne_eps _ hz,
        evalBool_imp, ih₁, ih₂]

/-- Classical valuation matching any faithful assignment `f` along an atomic faithful injective
substitution `ι`. -/
theorem LericoneSubst.IsAtomicFaithfulInjective.exists_classical_evalBool_eq
    {ι : LericoneSubst α β} (hι : ι.IsAtomicFaithfulInjective)
    {f : LericoneAssign β} (hf : f.IsFaithful) :
    ∃ g : β → Bool, ∀ (z : LericoneSeq) (C : RelevantFormula α),
      (ι.apply z C).evalBool g = f.eval z.faithfulNorm (ι.apply z C) := by
  obtain ⟨g, hg⟩ := hι.exists_classical_evalBool_eq_faithfulNormalize f
  exact ⟨g, fun z C ↦ (hg z C).trans (hf.eval_faithfulNormalize z (ι.apply z C))⟩

/-- Every lericone evaluation of a skeleton `B` at `.eps` is realized by a classical Boolean
valuation. -/
theorem exists_classical_eval_eq_of_isSkeleton {B : RelevantFormula α} (hB : IsSkeleton B)
    (f : LericoneAssign α) : ∃ g : α → Bool, B.evalBool g = f.eval .eps B := by
  obtain ⟨A, ι, hι, rfl⟩ := hB
  obtain ⟨g, hg⟩ := hι.exists_classical_evalBool_eq f
  exact ⟨g, hg .eps A⟩

/-- Every formula in `lrcnClosure (classicalLogic α)` is classically lericone valid. -/
theorem lrcnClosure_classicalLogic_subset_clvLogic :
    lrcnClosure (classicalLogic α) ⊆ clvLogic α := by
  intro A hA; rw [mem_clvLogic_iff, isClassicallyLericoneValid_iff_eval]; intro f
  let topF : RelevantFormula α := .imp (.var A.firstVar) (.var A.firstVar)
  let σ : LericoneSubst α α := fun x q ↦ if f x q then topF else .neg topF
  rw [← LericoneAssign.evalBool_if_subst f (fun _ ↦ true) topF (.neg topF) rfl rfl .eps A]
  exact isClassicalTautology_iff.mp (mem_classicalLogic_iff.mp (hA σ)) (fun _ ↦ true)

/-- Equality $\mathbf{CL}^{\mathsf{LRCN}} = \mathbf{CLV}$ over every variable carrier `α`. -/
theorem lrcnClosure_classicalLogic_eq_clvLogic :
    lrcnClosure (classicalLogic α) = clvLogic α :=
  Set.Subset.antisymm lrcnClosure_classicalLogic_subset_clvLogic
    (subset_lrcnClosure_of_isLericoneSubstClosed clvLogic_subset_classicalLogic
      isLericoneSubstClosed_clvLogic)

end ClosureAndSkeletons

/-! ### Semantic Compactness of $\vDash_{\mathsf{LRCN}}$ -/

section Compactness
variable {α : Type u} {β : Type v}

/-- Set-level lericone substitution $\sigma(\overline{x}, X) = \{\sigma(\overline{x}, B) \mid
B \in X\}$. -/
def LericoneSubst.applySet (σ : LericoneSubst α β) (x : LericoneSeq)
    (X : Set (RelevantFormula α)) : Set (RelevantFormula β) :=
  (σ.apply x) '' X
lemma LericoneSubst.applySet_def (σ : LericoneSubst α β) (x : LericoneSeq)
    (X : Set (RelevantFormula α)) : σ.applySet x X = (σ.apply x) '' X := rfl
@[simp, grind =] theorem LericoneSubst.mem_applySet_iff {σ : LericoneSubst α β}
    {x : LericoneSeq} {X : Set (RelevantFormula α)} {D : RelevantFormula β} :
    D ∈ σ.applySet x X ↔ ∃ C ∈ X, σ.apply x C = D := Iff.rfl

/-- Root-level image $X^\sigma = \sigma(\varepsilon, X)$ under a lericone substitution. -/
def LericoneSubst.imageEps (σ : LericoneSubst α β) (X : Set (RelevantFormula α)) :
    Set (RelevantFormula β) :=
  σ.applySet .eps X
lemma LericoneSubst.imageEps_def (σ : LericoneSubst α β) (X : Set (RelevantFormula α)) :
    σ.imageEps X = σ.applySet .eps X := rfl
@[simp, grind =] theorem LericoneSubst.mem_imageEps_iff {σ : LericoneSubst α β}
    {X : Set (RelevantFormula α)} {D : RelevantFormula β} :
    D ∈ σ.imageEps X ↔ ∃ C ∈ X, σ.apply .eps C = D := Iff.rfl
theorem LericoneSubst.imageEps_mono (σ : LericoneSubst α β) {X₁ X₂ : Set (RelevantFormula α)}
    (h : X₁ ⊆ X₂) : σ.imageEps X₁ ⊆ σ.imageEps X₂ := Set.image_mono h

/-- If `ι` is an atomic injective lericone substitution, `X = ι.imageEps Y`, and
`A = ι.apply .eps B`, then `ClassicalEntails X A` implies `LericoneEntails X A`. -/
theorem lericoneEntails_of_classicalEntails_of_isAtomicInjective {ι : LericoneSubst α β}
    (hι : ι.IsAtomicInjective) {X : Set (RelevantFormula β)} {Y : Set (RelevantFormula α)}
    (hX : X = ι.imageEps Y) {A : RelevantFormula β} {B : RelevantFormula α}
    (hA : A = ι.apply .eps B) (hcl : ClassicalEntails X A) : LericoneEntails X A := by
  intro f; rw [LericoneAssign.satisfies_iff_forall_eval_eq_true]; intro hfX
  obtain ⟨g, hg⟩ := hι.exists_classical_evalBool_eq f
  have hgX : ∀ D ∈ X, D.evalBool g = true := by
    intro D hD; rw [hX, LericoneSubst.mem_imageEps_iff] at hD
    obtain ⟨C, hCY, rfl⟩ := hD; rw [hg .eps C]; exact hfX _ (hX ▸ ⟨C, hCY, rfl⟩)
  have hgA := classicalEntails_iff.mp hcl g hgX
  rwa [hA, hg .eps B, ← hA] at hgA

/-- Classical lericone entailment implies classical Boolean entailment (`LericoneEntails X A →
ClassicalEntails X A`). -/
theorem LericoneEntails.classicalEntails {X : Set (RelevantFormula α)} {A : RelevantFormula α}
    (h : LericoneEntails X A) : ClassicalEntails X A := by
  rw [classicalEntails_iff]; intro v hv
  have hsat := LericoneAssign.satisfies_iff_forall_eval_eq_true.mp
    (h (LericoneAssign.ofClassical v))
  simpa using hsat fun ψ hψ ↦ by simpa using hv ψ hψ

/-- Specialization of `LericoneEntails.classicalEntails` to `ι.imageEps Y` and `ι.apply .eps B`. -/
theorem LericoneEntails.classicalEntails_imageEps {ι : LericoneSubst α β}
    {Y : Set (RelevantFormula α)} {B : RelevantFormula α}
    (h : LericoneEntails (ι.imageEps Y) (ι.apply .eps B)) :
    ClassicalEntails (ι.imageEps Y) (ι.apply .eps B) :=
  h.classicalEntails

/-- When `ι` is atomic injective, `X = ι.imageEps Y`, and `A = ι.apply .eps B`,
`LericoneEntails X A` is equivalent to `ClassicalEntails X A`. -/
theorem lericoneEntails_iff_classicalEntails_of_isAtomicInjective {ι : LericoneSubst α β}
    (hι : ι.IsAtomicInjective) {X : Set (RelevantFormula β)} {Y : Set (RelevantFormula α)}
    (hX : X = ι.imageEps Y) {A : RelevantFormula β} {B : RelevantFormula α}
    (hA : A = ι.apply .eps B) : LericoneEntails X A ↔ ClassicalEntails X A :=
  ⟨LericoneEntails.classicalEntails,
    lericoneEntails_of_classicalEntails_of_isAtomicInjective hι hX hA⟩

/-- Lericone entailment is preserved under arbitrary lericone substitutions `σ`. -/
theorem LericoneEntails.imageEps {X : Set (RelevantFormula α)} {A : RelevantFormula α}
    (h : LericoneEntails X A) (σ : LericoneSubst α β) :
    LericoneEntails (σ.imageEps X) (σ.apply .eps A) := by
  intro f; rw [LericoneAssign.satisfies_iff_forall_eval_eq_true]; intro hfX
  have hsat := LericoneAssign.satisfies_iff_forall_eval_eq_true.mp (h (f.bullet σ))
  rw [← f.eval_bullet]
  exact hsat fun C hCX ↦ by rw [f.eval_bullet]; exact hfX (σ.apply .eps C) ⟨C, hCX, rfl⟩

/-- Any atomic injective lericone substitution `ι : LericoneSubst α β` both preserves and reflects
`LericoneEntails`. -/
theorem LericoneSubst.IsAtomicInjective.lericoneEntails_imageEps_iff {ι : LericoneSubst α β}
    (hι : ι.IsAtomicInjective) {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    LericoneEntails X A ↔ LericoneEntails (ι.imageEps X) (ι.apply .eps A) := by
  refine ⟨fun h ↦ h.imageEps ι, fun him f ↦ ?_⟩
  classical
  rw [LericoneAssign.satisfies_iff_forall_eval_eq_true]; intro hfX
  let f' : LericoneAssign β := fun y b ↦
    if h : ∃ q : α, ι y q = .var b then f y h.choose else true
  have hbullet : f'.bullet ι = f := by
    ext x a; obtain ⟨b, hb⟩ := hι.isAtomic x a
    have hex : ∃ q : α, ι x q = .var b := ⟨a, hb⟩
    have ha : hex.choose = a := (hι.eq_iff.mp (hex.choose_spec.trans hb.symm)).2
    rw [LericoneAssign.bullet_apply, hb, LericoneAssign.eval_var]
    dsimp only [f']; simp only [hex, ↓reduceDIte, ha]
  have hsat := LericoneAssign.satisfies_iff_forall_eval_eq_true.mp (him f')
  have hevalA := congrArg (fun g ↦ g.eval .eps A) hbullet.symm
  rw [LericoneAssign.eval_bullet] at hevalA; rw [hevalA]
  refine hsat fun D hD ↦ ?_
  obtain ⟨C, hCX, rfl⟩ := hD
  have hevalC := congrArg (fun g ↦ g.eval .eps C) hbullet.symm
  rw [LericoneAssign.eval_bullet] at hevalC
  rw [← hevalC]; exact hfX C hCX

/-- Over every variable carrier `α`, `LericoneEntails X A` holds if and only if
`LericoneEntails (univAtomicSubst.imageEps X) (univAtomicSubst.apply .eps A)`. -/
theorem lericoneEntails_iff_univAtomicSubst {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} :
    LericoneEntails X A ↔
      LericoneEntails (univAtomicSubst.imageEps X) (univAtomicSubst.apply .eps A) :=
  univAtomicSubst_isAtomicInjective.lericoneEntails_imageEps_iff

/-- Over any infinite variable carrier `α`, there exists an atomic injective endomorphism
`ι : LericoneSubst α α`. -/
theorem exists_isAtomicInjective_self [Infinite α] :
    ∃ ι : LericoneSubst α α, ι.IsAtomicInjective := by
  have hcard : Cardinal.mk (α × α) = Cardinal.mk α := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α)]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let embSeq : LericoneSeq → α := fun x ↦ Infinite.natEmbedding α x.godelCode
  have hembSeq : Function.Injective embSeq :=
    (Infinite.natEmbedding α).injective.comp LericoneSeq.godelCode_injective
  refine ⟨LericoneSubst.ofAtomic (fun x a ↦ e (embSeq x, a)), ?_⟩
  rw [LericoneSubst.isAtomicInjective_iff_exists_ofAtomic]
  refine ⟨fun x a ↦ e (embSeq x, a), ?_, rfl⟩
  rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h
  obtain ⟨hx, ha⟩ := Prod.mk.inj (e.injective h)
  exact Prod.ext (hembSeq hx) ha

private def iterN : ℕ → LericoneSeq | 0 => .eps | k + 1 => .n (iterN k)
private lemma iterN_injective : Function.Injective iterN
  | 0, 0, _ => rfl | _ + 1, _ + 1, h => congrArg Nat.succ (iterN_injective (LericoneSeq.n.inj h))

/-- Over any finite nonempty variable carrier `α`, no endomorphism `ι : LericoneSubst α α` is
atomic injective, because `LericoneSeq` is infinite. -/
theorem not_isAtomicInjective_of_finite [Finite α] [Nonempty α] (ι : LericoneSubst α α) :
    ¬ ι.IsAtomicInjective := fun hι ↦ by
  let ⟨a₀⟩ := ‹Nonempty α›
  have hinf : Infinite LericoneSeq := Infinite.of_injective iterN iterN_injective
  refine not_injective_infinite_finite (fun x : LericoneSeq ↦ (ι x a₀).firstVar) fun x₁ x₂ hfv ↦ ?_
  dsimp only at hfv
  have heq : ι x₁ a₀ = ι x₂ a₀ := by
    rw [hι.isAtomic.eq_var_firstVar x₁ a₀, hι.isAtomic.eq_var_firstVar x₂ a₀, hfv]
  exact (hι.eq_iff.mp heq).1

/-- Over any infinite variable carrier `α`, `LericoneEntails X A` holds if and only if
`LericoneEntails (ι.imageEps X) (ι.apply .eps A)` for every atomic injective `ι`. -/
theorem lericoneEntails_iff_forall_isAtomicInjective [Infinite α] {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} :
    LericoneEntails X A ↔ ∀ ι : LericoneSubst α α, ι.IsAtomicInjective →
      LericoneEntails (ι.imageEps X) (ι.apply .eps A) := by
  refine ⟨fun h ι _ ↦ h.imageEps ι, fun hall ↦ ?_⟩
  obtain ⟨ι₀, hι₀⟩ := exists_isAtomicInjective_self (α := α)
  exact hι₀.lericoneEntails_imageEps_iff.mpr (hall ι₀ hι₀)

/-- Semantic compactness of `LericoneEntails`: if `LericoneEntails X A`, then some finite subset
`Y : Finset (RelevantFormula α)` with `(↑Y : Set (RelevantFormula α)) ⊆ X` satisfies
`LericoneEntails (↑Y) A`. -/
theorem exists_finset_subset_of_lericoneEntails {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} (h : LericoneEntails X A) :
    ∃ Y : Finset (RelevantFormula α),
      (↑Y : Set (RelevantFormula α)) ⊆ X ∧ LericoneEntails (↑Y) A := by
  classical
  have hcl : ClassicalEntails (univAtomicSubst.imageEps X) (univAtomicSubst.apply .eps A) :=
    (lericoneEntails_iff_classicalEntails_of_isAtomicInjective
      univAtomicSubst_isAtomicInjective rfl rfl).mp (lericoneEntails_iff_univAtomicSubst.mp h)
  obtain ⟨Z, hZX, hZcl⟩ := exists_finset_subset_of_classicalEntails hcl
  choose g hgX hgEq using fun D : Z ↦ hZX D.2
  let Y : Finset (RelevantFormula α) := Z.attach.image g
  refine ⟨Y, fun ψ hψ ↦ by rcases Finset.mem_image.mp hψ with ⟨D, -, rfl⟩; exact hgX D, ?_⟩
  rw [lericoneEntails_iff_univAtomicSubst,
    lericoneEntails_iff_classicalEntails_of_isAtomicInjective
      univAtomicSubst_isAtomicInjective rfl rfl]
  refine classicalEntails_mono (fun D₀ hD₀ ↦ ?_) hZcl
  exact ⟨g ⟨D₀, hD₀⟩, Finset.mem_coe.mpr
    (Finset.mem_image_of_mem g (Finset.mem_attach Z ⟨D₀, hD₀⟩)), hgEq ⟨D₀, hD₀⟩⟩

/-- Compactness characterization of `LericoneEntails`: `LericoneEntails X A` holds if and only if
some finite subset `Y ⊆ X` entails `A`. -/
theorem lericoneEntails_iff_exists_finset_subset {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} :
    LericoneEntails X A ↔ ∃ Y : Finset (RelevantFormula α),
      (↑Y : Set (RelevantFormula α)) ⊆ X ∧ LericoneEntails (↑Y) A :=
  ⟨exists_finset_subset_of_lericoneEntails, fun ⟨_, hYX, hY⟩ ↦ lericoneEntails_mono hYX hY⟩
end Compactness
end Papers.arxiv_2409_08942
