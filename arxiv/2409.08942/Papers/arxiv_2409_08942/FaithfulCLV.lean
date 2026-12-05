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

public import Papers.arxiv_2409_08942.VariableSharing

/-!
# Faithful Classical Lericone Invariant Logic, Variable Sharing, and Compactness

Faithful lericone-substitution closure and interior (`IsFaithfulLericoneSubstClosed`,
`faithfulLrcnClosure`), preservation of faithfulness under substitution composition (`⋆`) and
assignment action (`•`) (`LericoneSubst.IsFaithful.star`, `LericoneAssign.IsFaithful.bullet`),
atomic versus full faithfulness of assignments (`LericoneAssign.IsAtomicallyFaithful`,
`exists_isAtomicallyFaithful_not_isFaithful`), faithful skeletons (`IsFaithfulSkeletonOf`,
`IsFaithfulSkeleton`), the identity $\mathbf{CL}^{\mathsf{LRCN}^\sim} = \mathbf{CLV}^\sim$
(`faithfulLrcnClosure_classicalLogic_eq_clvSimLogic`) and strict containments
$\mathbf{CLV} \subsetneq \mathbf{CLV}^\sim$ and $\mathbf{B} \subsetneq \mathbf{CLV}^\sim$,
repaired faithful separating assignments (`faithfulSepAssign`) together with the refutation of the
literal unnormalized variant (`literalFaithfulSepAssign`,
`not_isAtomicallyFaithful_literalFaithfulSepAssign`), variable sharing and faithful lericone
relevance for $\mathbf{CLV}^\sim$ and $\mathbf{B}$ (`hasVariableSharing_clvSimLogic`,
`exists_shared_faithful_lrn_of_imp_mem_clvSimLogic`,
`bProvable_exists_shared_faithful_lrn_of_imp`, `isRelevantLogic_clvSimLogic`), and semantic
compactness of $\vDash_{\mathsf{LRCN}^\sim}$
(`exists_finset_subset_of_faithfulLericoneEntails`,
`faithfulLericoneEntails_iff_exists_finset_subset`) under standard Lean axioms.

## Main declarations

- `IsFaithfulLericoneSubstClosed`, `faithfulLrcnClosure`, `LericoneSubst.IsFaithful.star`,
  `isFaithfulLericoneSubstClosed_faithfulLrcnClosure`,
  `subset_faithfulLrcnClosure_of_isFaithfulLericoneSubstClosed`.
- `LericoneAssign.IsAtomicallyFaithful`, `exists_isAtomicallyFaithful_not_isFaithful`,
  `LericoneAssign.IsFaithful.eval_prepend_n_n`, `LericoneAssign.IsFaithful.bullet`.
- `IsFaithfullyLericoneValid.apply_eps`, `isFaithfulLericoneSubstClosed_clvSimLogic`,
  `IsFaithfulSkeletonOf`, `IsFaithfulSkeleton`,
  `mem_faithfulLrcnClosure_iff_of_isFaithfulSkeletonOf`,
  `faithfulLrcnClosure_classicalLogic_eq_clvSimLogic`, `clvLogic_ssubset_clvSimLogic`,
  `bLogic_ssubset_clvSimLogic`.
- `literalFaithfulSepAssign`, `not_isAtomicallyFaithful_literalFaithfulSepAssign`,
  `faithfulSepAssign`, `isFaithful_faithfulSepAssign`, `faithfulSepAssign_eval_impLeft`,
  `faithfulSepAssign_eval_impRight`, `hasVariableSharing_clvSimLogic`,
  `exists_shared_faithful_lrn_of_imp_mem_clvSimLogic`,
  `bProvable_exists_shared_faithful_lrn_of_imp`, `isRelevantLogic_clvSimLogic`.
- `faithfulLericoneEntails_mono`, `FaithfulLericoneEntails.classicalEntails`,
  `faithfulLericoneEntails_iff_classicalEntails_of_isAtomicFaithfulInjective`,
  `FaithfulLericoneEntails.imageEps`,
  `LericoneSubst.IsAtomicFaithfulInjective.faithfulLericoneEntails_imageEps_iff`,
  `faithfulLericoneEntails_iff_univFaithfulSubst`,
  `exists_finset_subset_of_faithfulLericoneEntails`,
  `faithfulLericoneEntails_iff_exists_finset_subset`.

## Source correspondence

Formalizes Corollary 4, Section 4.4 (`main.tex` lines 838–943), and
semantic compactness for $\vDash_{\mathsf{LRCN}^\sim}$ of Shawn Standefer, Shay Allen Logan, and
Thomas Macaulay Ferguson, *Topics, Non-Uniform Substitutions, and Variable Sharing*
(`arXiv:2409.08942v1`, `main.tex`):

- Corollary 4 (, `main.tex` lines 422–424):
  `bProvable_exists_shared_faithful_lrn_of_imp`.
- Section 4.4 (`main.tex` lines 838–943), Definitions 19–22, Lemmas 17–23 (with Lemma 22 polarity
  invariance proved in `FaithfulLericones.lean`), Theorems 6–7, & Corollary 7:
  `IsFaithfulLericoneSubstClosed`, `faithfulLrcnClosure`, `LericoneSubst.IsFaithful.star`,
  `isFaithfulLericoneSubstClosed_faithfulLrcnClosure`,
  `subset_faithfulLrcnClosure_of_isFaithfulLericoneSubstClosed`,
  `LericoneAssign.IsAtomicallyFaithful`, `exists_isAtomicallyFaithful_not_isFaithful`,
  `LericoneAssign.IsFaithful.eval_prepend_n_n`, `LericoneAssign.IsFaithful.bullet`,
  `isFaithfulLericoneSubstClosed_clvSimLogic`, `IsFaithfulSkeletonOf`,
  `IsFaithfulSkeleton`, `mem_faithfulLrcnClosure_iff_of_isFaithfulSkeletonOf`,
  `faithfulLrcnClosure_classicalLogic_eq_clvSimLogic`, `clvLogic_ssubset_clvSimLogic`,
  `bLogic_ssubset_clvSimLogic`, `literalFaithfulSepAssign`,
  `not_isAtomicallyFaithful_literalFaithfulSepAssign`, `faithfulSepAssign`,
  `isFaithful_faithfulSepAssign`, `faithfulSepAssign_eval_impLeft`,
  `faithfulSepAssign_eval_impRight`, `hasVariableSharing_clvSimLogic`,
  `exists_shared_faithful_lrn_of_imp_mem_clvSimLogic`, `isRelevantLogic_clvSimLogic`.
- Semantic compactness for $\vDash_{\mathsf{LRCN}^\sim}$ (faithful counterpart of Section 4.3):
  `faithfulLericoneEntails_iff_classicalEntails_of_isAtomicFaithfulInjective`,
  `faithfulLericoneEntails_iff_univFaithfulSubst`,
  `exists_finset_subset_of_faithfulLericoneEntails`,
  `faithfulLericoneEntails_iff_exists_finset_subset`.

## Formalization Notes

- Section 4.4, Definition 21 & Lemma 19 (`main.tex` lines 869–878): defining faithfulness of a
  lericone assignment solely on atoms (`LericoneAssign.IsAtomicallyFaithful`) does not lift by
  induction to all formulas because evaluating a conditional $B \to C$ at $\varepsilon$ steps to
  $c$ whereas evaluating it at $nn \sim \varepsilon$ steps to $lnn \sim l$ and $rnn \sim r$. The
  counterexample `exists_isAtomicallyFaithful_not_isFaithful` separates atomic faithfulness from
  full faithfulness (`LericoneAssign.IsFaithful`), while
  `LericoneAssign.IsFaithful.eval_prepend_n_n` establishes the valid double-negation identity for
  faithful assignments.
- Section 4.4, Lemma 23 (, `main.tex` lines 914–926): evaluating
  $f^+_A(\overline{x}, p)$ and $f^-_B(\overline{x}, p)$ directly at an unnormalized sequence
  $\overline{x} \sim \mathsf{lrcn}((A \to B)[p])$ (`literalFaithfulSepAssign`) fails even atomic
  faithfulness (`not_isAtomicallyFaithful_literalFaithfulSepAssign`), because $f^+_A$ checks strict
  equality with $\mathsf{lrcn}((A \to B)[p])$ and vanishes at $nnc \sim c$. Applying canonical
  normalization (`LericoneAssign.faithfulNormalize`) to the polarity assignment
  (`faithfulSepAssign`) yields a genuinely faithful separating assignment satisfying both the
  positive and negative evaluation lemmas.
-/

public section

universe u v w

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

/-! ### Faithful Lericone Substitution Closure and Composition -/

section FaithfulClosure

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Closure of a formula set `X` under faithful lericone substitutions at root $\varepsilon$. -/
def IsFaithfulLericoneSubstClosed (X : Set (RelevantFormula α)) : Prop :=
  ∀ ⦃A⦄, A ∈ X → ∀ σ : LericoneSubst α α, σ.IsFaithful → σ.apply .eps A ∈ X

theorem isFaithfulLericoneSubstClosed_def (X : Set (RelevantFormula α)) :
    IsFaithfulLericoneSubstClosed X =
      ∀ ⦃A⦄, A ∈ X → ∀ σ : LericoneSubst α α, σ.IsFaithful → σ.apply .eps A ∈ X := by rfl

@[simp, grind =] theorem isFaithfulLericoneSubstClosed_iff {X : Set (RelevantFormula α)} :
    IsFaithfulLericoneSubstClosed X ↔
      ∀ ⦃A⦄, A ∈ X → ∀ σ : LericoneSubst α α, σ.IsFaithful → σ.apply .eps A ∈ X := Iff.rfl

/-- Every set closed under faithful lericone substitutions is closed under plain substitutions. -/
theorem IsFaithfulLericoneSubstClosed.isPlainSubstClosed {X : Set (RelevantFormula α)}
    (hX : IsFaithfulLericoneSubstClosed X) : IsPlainSubstClosed X :=
  isPlainSubstClosed_iff.mpr fun _ hA σ₀ ↦ by
    simpa using hX hA (LericoneSubst.ofPlain σ₀) (LericoneSubst.isFaithful_ofPlain σ₀)

/-- `bLogic α` is closed under faithful lericone substitutions. -/
theorem isFaithfulLericoneSubstClosed_bLogic : IsFaithfulLericoneSubstClosed (bLogic α) :=
  fun _ hA _ hσ ↦ bProvable_lericoneSubst_apply_eps hA hσ

/-- Faithful lericone-invariant interior $X^{\mathsf{LRCN}^\sim}$ of a formula set `X`. -/
def faithfulLrcnClosure (X : Set (RelevantFormula α)) : Set (RelevantFormula α) :=
  {A | ∀ σ : LericoneSubst α α, σ.IsFaithful → σ.apply .eps A ∈ X}

theorem faithfulLrcnClosure_def (X : Set (RelevantFormula α)) :
    faithfulLrcnClosure X =
      {A | ∀ σ : LericoneSubst α α, σ.IsFaithful → σ.apply .eps A ∈ X} := by rfl

@[simp, grind =] theorem mem_faithfulLrcnClosure_iff {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} :
    A ∈ faithfulLrcnClosure X ↔
      ∀ σ : LericoneSubst α α, σ.IsFaithful → σ.apply .eps A ∈ X := Iff.rfl

/-- `faithfulLrcnClosure X` is contained in `X`. -/
theorem faithfulLrcnClosure_subset (X : Set (RelevantFormula α)) :
    faithfulLrcnClosure X ⊆ X := fun _ hA ↦ by
  simpa using hA LericoneSubst.id (LericoneSubst.isFaithful_ofPlain RelevantFormula.var)

/-- Every formula in `lrcnClosure X` belongs to `faithfulLrcnClosure X`. -/
theorem lrcnClosure_subset_faithfulLrcnClosure (X : Set (RelevantFormula α)) :
    lrcnClosure X ⊆ faithfulLrcnClosure X := fun _ hA σ _ ↦ hA σ

/-- Composition $\sigma \star \tau$ of two faithful lericone substitutions is faithful. -/
theorem LericoneSubst.IsFaithful.star {σ : LericoneSubst β γ} {τ : LericoneSubst α β}
    (hσ : σ.IsFaithful) (hτ : τ.IsFaithful) : (σ.star τ).IsFaithful := by
  intro x y hxy A
  rw [LericoneSubst.apply_star, LericoneSubst.apply_star, hτ.apply_eq hxy A,
    hσ.apply_eq hxy (τ.apply y A)]

/-- `faithfulLrcnClosure X` is closed under faithful lericone substitutions. -/
theorem isFaithfulLericoneSubstClosed_faithfulLrcnClosure (X : Set (RelevantFormula α)) :
    IsFaithfulLericoneSubstClosed (faithfulLrcnClosure X) := fun _ hA _ hσ _ hτ ↦ by
  rw [← LericoneSubst.apply_star]; exact hA _ (hτ.star hσ)

/-- Every faithful-lericone-substitution-closed subset `Y ⊆ X` satisfies
`Y ⊆ faithfulLrcnClosure X`. -/
theorem subset_faithfulLrcnClosure_of_isFaithfulLericoneSubstClosed {X Y : Set (RelevantFormula α)}
    (hYX : Y ⊆ X) (hY : IsFaithfulLericoneSubstClosed Y) : Y ⊆ faithfulLrcnClosure X :=
  fun _ hA σ hσ ↦ hYX (hY hA σ hσ)

end FaithfulClosure

/-! ### Atomic vs. Full Faithfulness of Assignments -/

section AtomicVsFullFaithful

variable {α : Type u} {β : Type v}

/-- Atomic faithfulness of a lericone assignment: $f(\overline{x}, a) = f(\overline{y}, a)$
whenever $\overline{x} \sim \overline{y}$. -/
def LericoneAssign.IsAtomicallyFaithful (f : LericoneAssign α) : Prop :=
  ∀ ⦃x y : LericoneSeq⦄, FaithfulEquiv x y → ∀ a : α, f x a = f y a

theorem LericoneAssign.isAtomicallyFaithful_def (f : LericoneAssign α) :
    f.IsAtomicallyFaithful =
      ∀ ⦃x y : LericoneSeq⦄, FaithfulEquiv x y → ∀ a : α, f x a = f y a := by rfl

@[simp, grind =] theorem LericoneAssign.isAtomicallyFaithful_iff {f : LericoneAssign α} :
    f.IsAtomicallyFaithful ↔
      ∀ ⦃x y : LericoneSeq⦄, FaithfulEquiv x y → ∀ a : α, f x a = f y a := Iff.rfl

/-- Every faithful lericone assignment is atomically faithful. -/
theorem LericoneAssign.IsFaithful.isAtomicallyFaithful {f : LericoneAssign α}
    (hf : f.IsFaithful) : f.IsAtomicallyFaithful :=
  fun _ _ hxy a ↦ hf.var_eq hxy a

/-- Over any nonempty variable carrier `α`, atomic faithfulness does not imply full faithfulness
of lericone assignments. -/
theorem exists_isAtomicallyFaithful_not_isFaithful [Nonempty α] :
    ∃ f : LericoneAssign α, f.IsAtomicallyFaithful ∧ ¬ f.IsFaithful := by
  let ⟨a⟩ := ‹Nonempty α›
  let f : LericoneAssign α := fun z _ ↦ decide (z.faithfulReduct = .l .eps)
  refine ⟨f, fun x y hxy _ ↦ ?_, fun hf ↦ ?_⟩
  · dsimp only [f]; rw [faithfulEquiv_iff_faithfulReduct_eq.mp hxy]
  · have heq := hf.eval_eq (FaithfulEquiv.n_n .eps) ((var a).imp (var a))
    rw [LericoneAssign.eval_imp_of_ne_eps f (by rintro ⟨⟩), LericoneAssign.eval_imp_eps] at heq
    simp only [LericoneAssign.eval_var] at heq
    have hl : f (.l (.n (.n .eps))) a = true := rfl
    have hr : f (.r (.n (.n .eps))) a = false := rfl
    have hc : f .c a = false := rfl
    rw [hl, hr, hc] at heq
    cases heq

/-- Any faithful lericone assignment evaluates `x.prepend (.n (.n y))` and `x.prepend y`
identically on every formula `A`. -/
theorem LericoneAssign.IsFaithful.eval_prepend_n_n {f : LericoneAssign α} (hf : f.IsFaithful)
    (x : Lrn) (y : LericoneSeq) (A : RelevantFormula α) :
    f.eval (x.prepend (.n (.n y))) A = f.eval (x.prepend y) A :=
  hf.eval_eq (.of_step (.intro x y)) A

end AtomicVsFullFaithful

/-! ### Faithful Bullet Action, Skeletons, `CL^{LRCN~} = CLV~`, and Strict Containments -/

section FaithfulSkeletonsAndCLVSim

variable {α : Type u} {β : Type v}

/-- The action $f \bullet \sigma$ of a faithful lericone substitution on a faithful lericone
assignment is faithful. -/
theorem LericoneAssign.IsFaithful.bullet {f : LericoneAssign β} {σ : LericoneSubst α β}
    (hf : f.IsFaithful) (hσ : σ.IsFaithful) : (f.bullet σ).IsFaithful := by
  intro x y hxy A
  rw [LericoneAssign.eval_bullet, LericoneAssign.eval_bullet, hσ.apply_eq hxy A,
    hf.eval_eq hxy (σ.apply y A)]

/-- Polymorphic faithful-lericone-substitution invariance of faithful lericone validity. -/
theorem IsFaithfullyLericoneValid.apply_eps {A : RelevantFormula α}
    (hA : IsFaithfullyLericoneValid A) {σ : LericoneSubst α β} (hσ : σ.IsFaithful) :
    IsFaithfullyLericoneValid (σ.apply .eps A) := by
  rw [isFaithfullyLericoneValid_iff_eval] at hA ⊢
  exact fun f hf ↦ by rw [← f.eval_bullet]; exact hA (f.bullet σ) (hf.bullet hσ)

/-- `clvSimLogic α` is closed under faithful lericone substitutions. -/
theorem isFaithfulLericoneSubstClosed_clvSimLogic :
    IsFaithfulLericoneSubstClosed (clvSimLogic α) :=
  fun _ hA _ hσ ↦ hA.apply_eps hσ

/-- `clvSimLogic α` is a fixed point of `faithfulLrcnClosure`. -/
theorem faithfulLrcnClosure_clvSimLogic_eq :
    faithfulLrcnClosure (clvSimLogic α) = clvSimLogic α :=
  Set.Subset.antisymm (faithfulLrcnClosure_subset _)
    (subset_faithfulLrcnClosure_of_isFaithfulLericoneSubstClosed Set.Subset.rfl
      isFaithfulLericoneSubstClosed_clvSimLogic)

/-- Every faithfully lericone valid formula is a classical tautology. -/
theorem clvSimLogic_subset_classicalLogic : clvSimLogic α ⊆ classicalLogic α := fun _ hA ↦
  mem_classicalLogic_iff.mpr <| isClassicalTautology_iff.mpr fun v ↦ by
    simpa using isFaithfullyLericoneValid_iff_eval.mp hA (LericoneAssign.ofClassical v)
      (LericoneAssign.isFaithful_ofClassical v)

/-- `B` is a *faithful skeleton* of `A` when `ι.apply .eps A = B` for some atomic faithful
injective `ι`. -/
def IsFaithfulSkeletonOf (B A : RelevantFormula α) : Prop :=
  ∃ ι : LericoneSubst α α, ι.IsAtomicFaithfulInjective ∧ ι.apply .eps A = B

theorem isFaithfulSkeletonOf_def (B A : RelevantFormula α) :
    IsFaithfulSkeletonOf B A =
      ∃ ι : LericoneSubst α α, ι.IsAtomicFaithfulInjective ∧ ι.apply .eps A = B := by rfl

@[simp, grind =] theorem isFaithfulSkeletonOf_iff {B A : RelevantFormula α} :
    IsFaithfulSkeletonOf B A ↔
      ∃ ι : LericoneSubst α α, ι.IsAtomicFaithfulInjective ∧ ι.apply .eps A = B := Iff.rfl

/-- `B` is a *faithful skeleton* when `B` is a faithful skeleton of some formula `A`. -/
def IsFaithfulSkeleton (B : RelevantFormula α) : Prop :=
  ∃ A : RelevantFormula α, IsFaithfulSkeletonOf B A

theorem isFaithfulSkeleton_def (B : RelevantFormula α) :
    IsFaithfulSkeleton B = ∃ A : RelevantFormula α, IsFaithfulSkeletonOf B A := by rfl

@[simp, grind =] theorem isFaithfulSkeleton_iff {B : RelevantFormula α} :
    IsFaithfulSkeleton B ↔ ∃ A : RelevantFormula α, IsFaithfulSkeletonOf B A := Iff.rfl

/-- For every `X` and every faithful skeleton `B` of `A`,
`A ∈ faithfulLrcnClosure X ↔ B ∈ faithfulLrcnClosure X`. -/
theorem mem_faithfulLrcnClosure_iff_of_isFaithfulSkeletonOf {X : Set (RelevantFormula α)}
    {A B : RelevantFormula α} (hB : IsFaithfulSkeletonOf B A) :
    A ∈ faithfulLrcnClosure X ↔ B ∈ faithfulLrcnClosure X := by
  obtain ⟨ι, hι, rfl⟩ := hB
  refine ⟨fun hA ↦ isFaithfulLericoneSubstClosed_faithfulLrcnClosure X hA ι hι.isFaithful,
    fun hιA ↦ ?_⟩
  simpa [hι.subst_invPlain .eps A] using
    (isFaithfulLericoneSubstClosed_faithfulLrcnClosure X).isPlainSubstClosed hιA ι.invPlain

/-- Every faithful lericone evaluation of a faithful skeleton `B` at `.eps` is realized by a
classical Boolean valuation. -/
theorem exists_classical_eval_eq_of_isFaithfulSkeleton {B : RelevantFormula α}
    (hB : IsFaithfulSkeleton B) {f : LericoneAssign α} (hf : f.IsFaithful) :
    ∃ g : α → Bool, B.evalBool g = f.eval .eps B := by
  obtain ⟨A, ι, hι, rfl⟩ := hB
  obtain ⟨g, hg⟩ := hι.exists_classical_evalBool_eq hf
  exact ⟨g, by simpa using hg .eps A⟩

/-- Every formula in `faithfulLrcnClosure (classicalLogic α)` is faithfully lericone valid. -/
theorem faithfulLrcnClosure_classicalLogic_subset_clvSimLogic :
    faithfulLrcnClosure (classicalLogic α) ⊆ clvSimLogic α := by
  intro A hA; rw [mem_clvSimLogic_iff, isFaithfullyLericoneValid_iff_eval]; intro f hf
  let topF : RelevantFormula α := .imp (.var A.firstVar) (.var A.firstVar)
  let σ : LericoneSubst α α := fun z q ↦ if f.faithfulNormalize z q then topF else .neg topF
  have hσ : σ.IsFaithful := LericoneSubst.isFaithful_iff_eq_faithfulNorm.mpr fun z q ↦ by
    dsimp only [σ]
    rw [LericoneAssign.faithfulNormalize_apply, LericoneAssign.faithfulNormalize_apply,
      LericoneSeq.faithfulNorm_faithfulNorm]
  rw [← hf.eval_faithfulNormalize_eps A,
    ← LericoneAssign.evalBool_if_subst f.faithfulNormalize (fun _ ↦ true) topF (.neg topF)
      rfl rfl .eps A]
  exact isClassicalTautology_iff.mp (mem_classicalLogic_iff.mp (hA σ hσ)) (fun _ ↦ true)

/-- Equality $\mathbf{CL}^{\mathsf{LRCN}^\sim} = \mathbf{CLV}^\sim$ over every variable carrier
`α`. -/
theorem faithfulLrcnClosure_classicalLogic_eq_clvSimLogic :
    faithfulLrcnClosure (classicalLogic α) = clvSimLogic α :=
  Set.Subset.antisymm faithfulLrcnClosure_classicalLogic_subset_clvSimLogic
    (subset_faithfulLrcnClosure_of_isFaithfulLericoneSubstClosed
      clvSimLogic_subset_classicalLogic isFaithfulLericoneSubstClosed_clvSimLogic)

/-- Every classically lericone valid formula is faithfully lericone valid:
`clvLogic α ⊆ clvSimLogic α`. -/
theorem clvLogic_subset_clvSimLogic : clvLogic α ⊆ clvSimLogic α :=
  fun _ hA f _ ↦ hA f

/-- Double-negation introduction $p \to \neg\neg p$ does not belong to `clvLogic α`. -/
theorem imp_neg_neg_not_mem_clvLogic (a : α) :
    (var a).imp (var a).neg.neg ∉ clvLogic α := by
  intro hmem
  let f : LericoneAssign α := fun x _ ↦ decide (x = .c)
  have hf := isClassicallyLericoneValid_iff_eval.mp hmem f
  rw [LericoneAssign.eval_imp_eps, LericoneAssign.eval_neg, LericoneAssign.eval_neg,
    LericoneAssign.eval_var, LericoneAssign.eval_var] at hf
  have h1 : f .c a = true := rfl
  have h2 : f (.n (.n .c)) a = false := rfl
  rw [h1, h2] at hf
  cases hf

/-- Double-negation introduction $A \to \neg\neg A$ belongs to `clvSimLogic α`. -/
theorem imp_neg_neg_mem_clvSimLogic (A : RelevantFormula α) :
    A.imp A.neg.neg ∈ clvSimLogic α := by
  rw [mem_clvSimLogic_iff, isFaithfullyLericoneValid_iff_eval]; intro f hf
  simp only [LericoneAssign.eval_imp_eps, LericoneAssign.eval_neg,
    hf.eval_eq (FaithfulEquiv.n_n .c) A]
  cases f.eval .c A <;> rfl

/-- Over any nonempty variable carrier `α`, $\mathbf{CLV} \subsetneq \mathbf{CLV}^\sim$. -/
theorem clvLogic_ssubset_clvSimLogic [Nonempty α] : clvLogic α ⊂ clvSimLogic α := by
  let ⟨a⟩ := ‹Nonempty α›
  refine Set.ssubset_iff_subset_ne.mpr ⟨clvLogic_subset_clvSimLogic, fun heq ↦ ?_⟩
  exact imp_neg_neg_not_mem_clvLogic a (heq.symm ▸ imp_neg_neg_mem_clvSimLogic (.var a))

/-- Every theorem of $\mathbf{B}$ is faithfully lericone valid: `bLogic α ⊆ clvSimLogic α`. -/
theorem bLogic_subset_clvSimLogic : bLogic α ⊆ clvSimLogic α := by
  rw [← faithfulLrcnClosure_classicalLogic_eq_clvSimLogic]
  exact subset_faithfulLrcnClosure_of_isFaithfulLericoneSubstClosed bLogic_subset_classicalLogic
    isFaithfulLericoneSubstClosed_bLogic

/-- Over any nontrivial variable carrier `α`, $\mathbf{B} \subsetneq \mathbf{CLV}^\sim$. -/
theorem bLogic_ssubset_clvSimLogic [Nontrivial α] : bLogic α ⊂ clvSimLogic α := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne α
  refine Set.ssubset_iff_subset_ne.mpr ⟨bLogic_subset_clvSimLogic, fun heq ↦ ?_⟩
  exact not_bProvable_imp_or_imp hpq hpq.symm
    (mem_bLogic_iff.mp (heq.symm ▸ clvLogic_subset_clvSimLogic (imp_or_imp_mem_clvLogic p q p)))

end FaithfulSkeletonsAndCLVSim

/-! ### Faithful Separating Assignment, Variable Sharing, and Relevance -/

section FaithfulVariableSharing

variable {α : Type u}

/-- Unnormalized separating assignment calling `posAssign A B` / `negAssign B A` directly on
sequences faithfully equivalent to an atomic occurrence label. -/
noncomputable def literalFaithfulSepAssign (A B : RelevantFormula α) : LericoneAssign α :=
  fun x p ↦ by
    classical
    exact
      if ∃ occ : SubformulaOcc A (.var p),
          FaithfulEquiv x (lrcn (SubformulaOcc.impLeft (φ₂ := B) occ)) then
        posAssign A B x p
      else if ∃ occ : SubformulaOcc B (.var p),
          FaithfulEquiv x (lrcn (SubformulaOcc.impRight (φ₁ := A) occ)) then
        negAssign B A x p
      else true

theorem literalFaithfulSepAssign_def (A B : RelevantFormula α) (x : LericoneSeq) (p : α) :
    literalFaithfulSepAssign A B x p =
      let _ := Classical.propDecidable
      if ∃ occ : SubformulaOcc A (.var p),
          FaithfulEquiv x (lrcn (SubformulaOcc.impLeft (φ₂ := B) occ)) then
        posAssign A B x p
      else if ∃ occ : SubformulaOcc B (.var p),
          FaithfulEquiv x (lrcn (SubformulaOcc.impRight (φ₁ := A) occ)) then
        negAssign B A x p
      else true := by rfl

/-- The unnormalized `literalFaithfulSepAssign (.var p) (.var q)` fails atomic faithfulness
between `.c` and `.n (.n .c)`. -/
theorem not_isAtomicallyFaithful_literalFaithfulSepAssign (p q : α) :
    ¬ (literalFaithfulSepAssign (.var p) (.var q)).IsAtomicallyFaithful := by
  intro hf
  have h1 : literalFaithfulSepAssign (.var p) (.var q) .c p = true := by
    classical
    have hex : ∃ occ : SubformulaOcc (.var p) (.var p),
        FaithfulEquiv .c (lrcn (SubformulaOcc.impLeft (φ₂ := .var q) occ)) :=
      ⟨.here, .refl .c⟩
    rw [literalFaithfulSepAssign_def]; simp only [hex, ↓reduceIte, posAssign_def]
    exact decide_eq_true ⟨.eps, .impLeft .here, rfl, rfl, rfl⟩
  have h2 : literalFaithfulSepAssign (.var p) (.var q) (.n (.n .c)) p = false := by
    classical
    have hex : ∃ occ : SubformulaOcc (.var p) (.var p),
        FaithfulEquiv (.n (.n .c)) (lrcn (SubformulaOcc.impLeft (φ₂ := .var q) occ)) :=
      ⟨.here, FaithfulEquiv.n_n .c⟩
    rw [literalFaithfulSepAssign_def]; simp only [hex, ↓reduceIte, posAssign_def,
      decide_eq_false_iff_not]
    rintro ⟨x, occ, hx, -, hocc⟩
    cases occ with
    | impLeft o =>
      cases o
      rw [lrcn_impLeft, lrcnFrom_here] at hocc
      have : LericoneSeq.n (.n .c) = .c := hx.trans hocc.symm
      cases this
    | impRight o =>
      cases o
      rw [lrcn_impRight, lrcnFrom_here] at hocc
      have : LericoneSeq.n (.n .c) = .c := hx.trans hocc.symm
      cases this
  have heq := hf (FaithfulEquiv.n_n .c).symm p
  rw [h1, h2] at heq
  cases heq

/-- Over any nontrivial variable carrier `α`, there exist atom-disjoint formulas `A` and `B` for
which `literalFaithfulSepAssign A B` is neither atomically faithful nor faithful. -/
theorem exists_disjoint_not_isFaithful_literalFaithfulSepAssign [Nontrivial α] :
    ∃ A B : RelevantFormula α, Disjoint A.varSet B.varSet ∧
      ¬ (literalFaithfulSepAssign A B).IsAtomicallyFaithful ∧
      ¬ (literalFaithfulSepAssign A B).IsFaithful := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne α
  refine ⟨.var p, .var q, ?_, not_isAtomicallyFaithful_literalFaithfulSepAssign p q, fun hf ↦
    not_isAtomicallyFaithful_literalFaithfulSepAssign p q hf.isAtomicallyFaithful⟩
  simp [hpq]

/-- Repaired faithful separating assignment $h^\sim$ obtained by normalizing the polarity
assignment for `A` and `B` along `LericoneSeq.faithfulNorm`. -/
noncomputable def faithfulSepAssign (A B : RelevantFormula α) : LericoneAssign α :=
  LericoneAssign.faithfulNormalize fun z p ↦ by
    classical
    exact
      if ∃ occ : SubformulaOcc A (.var p),
          FaithfulEquiv z (lrcn (SubformulaOcc.impLeft (φ₂ := B) occ)) then
        z.toLrn.isPos
      else if ∃ occ : SubformulaOcc B (.var p),
          FaithfulEquiv z (lrcn (SubformulaOcc.impRight (φ₁ := A) occ)) then
        !z.toLrn.isPos
      else true

theorem faithfulSepAssign_def (A B : RelevantFormula α) (z : LericoneSeq) (p : α) :
    faithfulSepAssign A B z p =
      let _ := Classical.propDecidable
      if ∃ occ : SubformulaOcc A (.var p),
          FaithfulEquiv z.faithfulNorm (lrcn (SubformulaOcc.impLeft (φ₂ := B) occ)) then
        z.faithfulNorm.toLrn.isPos
      else if ∃ occ : SubformulaOcc B (.var p),
          FaithfulEquiv z.faithfulNorm (lrcn (SubformulaOcc.impRight (φ₁ := A) occ)) then
        !z.faithfulNorm.toLrn.isPos
      else true := by rfl

/-- `faithfulSepAssign A B` is always a faithful lericone assignment. -/
theorem isFaithful_faithfulSepAssign (A B : RelevantFormula α) :
    (faithfulSepAssign A B).IsFaithful :=
  LericoneAssign.isFaithful_faithfulNormalize _

/-- `faithfulSepAssign A B` agrees with `posAssign A B` on every subformula occurrence
`occA : SubformulaOcc A D` at `lrcn (SubformulaOcc.impLeft occA)`. -/
theorem faithfulSepAssign_eval_impLeft {A D : RelevantFormula α} (B : RelevantFormula α)
    (occA : SubformulaOcc A D) :
    (faithfulSepAssign A B).eval (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) D =
      (posAssign A B).eval (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) D := by
  refine LericoneAssign.eval_congr fun {p} occD ↦ ?_
  classical
  let occ : SubformulaOcc A (.var p) := occA.trans occD
  have hz : lrcnFrom (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) occD = (lrn occ).snocC := by
    rw [← lrcn_trans, SubformulaOcc.impLeft_trans, lrcn_impLeft, lrcnFrom_c]
  rw [hz, faithfulSepAssign_def]
  have hex : ∃ o : SubformulaOcc A (.var p),
      FaithfulEquiv (lrn occ).snocC.faithfulNorm (lrcn (SubformulaOcc.impLeft (φ₂ := B) o)) := by
    refine ⟨occ, ?_⟩
    rw [LericoneSeq.faithfulNorm_snocC, lrcn_impLeft, lrcnFrom_c, Lrn.faithfulEquiv_snocC_iff]
    exact (lrn occ).faithfulEquiv_faithfulReduct.symm
  dsimp only
  simp only [hex, ↓reduceIte]
  rw [LericoneSeq.faithfulNorm_snocC, LericoneSeq.toLrn_snocC, Lrn.isPos_faithfulReduct]
  have hpos := posAssign_eval_snocC B occ (x := lrn occ) (by rw [lrcn_impLeft, lrcnFrom_c])
  simpa using hpos.symm

/-- When `A` and `B` share no atoms, `faithfulSepAssign A B` agrees with `negAssign B A` on every
subformula occurrence `occB : SubformulaOcc B D` at `lrcn (SubformulaOcc.impRight occB)`. -/
theorem faithfulSepAssign_eval_impRight {A B D : RelevantFormula α}
    (hdisj : Disjoint A.varSet B.varSet) (occB : SubformulaOcc B D) :
    (faithfulSepAssign A B).eval (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) D =
      (negAssign B A).eval (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) D := by
  refine LericoneAssign.eval_congr fun {p} occD ↦ ?_
  classical
  let occ : SubformulaOcc B (.var p) := occB.trans occD
  have hz : lrcnFrom (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) occD = (lrn occ).snocC := by
    rw [← lrcn_trans, SubformulaOcc.impRight_trans, lrcn_impRight, lrcnFrom_c]
  rw [hz, faithfulSepAssign_def]
  have hnoA : ¬ ∃ o : SubformulaOcc A (.var p),
      FaithfulEquiv (lrn occ).snocC.faithfulNorm (lrcn (SubformulaOcc.impLeft (φ₂ := B) o)) := by
    rintro ⟨occA', -⟩
    exact Set.disjoint_left.mp hdisj occA'.mem_varSet occ.mem_varSet
  have hexB : ∃ o : SubformulaOcc B (.var p),
      FaithfulEquiv (lrn occ).snocC.faithfulNorm (lrcn (SubformulaOcc.impRight (φ₁ := A) o)) := by
    refine ⟨occ, ?_⟩
    rw [LericoneSeq.faithfulNorm_snocC, lrcn_impRight, lrcnFrom_c, Lrn.faithfulEquiv_snocC_iff]
    exact (lrn occ).faithfulEquiv_faithfulReduct.symm
  dsimp only
  simp only [hnoA, hexB, ↓reduceIte]
  rw [LericoneSeq.faithfulNorm_snocC, LericoneSeq.toLrn_snocC, Lrn.isPos_faithfulReduct]
  have hneg := negAssign_eval_snocC A occ (x := lrn occ) (by rw [lrcn_impLeft, lrcnFrom_c])
  simpa using hneg.symm

/-- `clvSimLogic α` enjoys Belnap's variable-sharing property. -/
theorem hasVariableSharing_clvSimLogic : HasVariableSharing (clvSimLogic α) := by
  rw [hasVariableSharing_iff]; intro A B himp
  rw [← Set.not_disjoint_iff_nonempty_inter]; intro hdisj
  have hA : (faithfulSepAssign A B).eval .c A = true := by
    have h₁ := faithfulSepAssign_eval_impLeft B (SubformulaOcc.here (φ := A))
    have h₂ := posAssign_eval_snocC B (SubformulaOcc.here (φ := A)) (x := .eps) rfl
    simpa using h₁.trans h₂
  have hB : (faithfulSepAssign A B).eval .c B = false := by
    have h₁ := faithfulSepAssign_eval_impRight hdisj (SubformulaOcc.here (φ := B))
    have h₂ := negAssign_eval_snocC A (SubformulaOcc.here (φ := B)) (x := .eps) rfl
    simpa using h₁.trans h₂
  have heval := isFaithfullyLericoneValid_iff_eval.mp himp (faithfulSepAssign A B)
    (isFaithful_faithfulSepAssign A B)
  rw [LericoneAssign.eval_imp_eps, hA, hB] at heval; cases heval

/-- If $A \to B \in \mathbf{CLV}^\sim$, then $A$ and $B$ share an atom $p$ occurring under
faithfully equivalent $\mathsf{LRN}$ sequences in both $A$ and $B$. -/
theorem exists_shared_faithful_lrn_of_imp_mem_clvSimLogic {A B : RelevantFormula α}
    (h : .imp A B ∈ clvSimLogic α) :
    ∃ (p : α) (x : Lrn) (occA : SubformulaOcc A (.var p)) (occB : SubformulaOcc B (.var p)),
      FaithfulEquiv (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) x.snocC ∧
      FaithfulEquiv (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) x.snocC ∧
      (lrn occA).FaithfulEquiv (lrn occB) := by
  have hu : .imp (univFaithfulSubst.apply .c A) (univFaithfulSubst.apply .c B) ∈
      clvSimLogic (LericoneSeq × α) := h.apply_eps univFaithfulSubst_isFaithful
  exact exists_shared_lrn_of_univFaithfulSubst (hasVariableSharing_clvSimLogic hu)

/-- If $A \to B$ is provable in $\mathbf{B}$, then $A$ and $B$ share an atom $p$ occurring under
faithfully equivalent $\mathsf{LRN}$ sequences in both $A$ and $B$. -/
theorem bProvable_exists_shared_faithful_lrn_of_imp {A B : RelevantFormula α}
    (h : BProvable (.imp A B)) :
    ∃ (p : α) (x : Lrn) (occA : SubformulaOcc A (.var p)) (occB : SubformulaOcc B (.var p)),
      FaithfulEquiv (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) x.snocC ∧
      FaithfulEquiv (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) x.snocC ∧
      (lrn occA).FaithfulEquiv (lrn occB) :=
  exists_shared_faithful_lrn_of_imp_mem_clvSimLogic (bLogic_subset_clvSimLogic h)

/-- `clvSimLogic α` is closed under plain uniform substitutions. -/
theorem isPlainSubstClosed_clvSimLogic : IsPlainSubstClosed (clvSimLogic α) :=
  isFaithfulLericoneSubstClosed_clvSimLogic.isPlainSubstClosed

/-- `clvSimLogic α` is closed under modus ponens. -/
theorem isClosedModusPonens_clvSimLogic : IsClosedModusPonens (clvSimLogic α) := by
  rw [← faithfulLrcnClosure_classicalLogic_eq_clvSimLogic, isClosedModusPonens_iff]
  intro A B hA hAB σ hσ
  have h₁ : σ.apply .eps A ∈ classicalLogic α := hA σ hσ
  have h₂ : σ.faithfulCTransform.apply .eps (A.imp B) ∈ classicalLogic α :=
    hAB σ.faithfulCTransform (LericoneSubst.isFaithful_faithfulCTransform σ)
  rw [LericoneSubst.apply_imp_eps, show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
    hσ.apply_faithfulCTransform_snocC, hσ.apply_faithfulCTransform_snocC,
    Lrn.cTransform_eps] at h₂
  exact isClosedModusPonens_classicalLogic h₁ h₂

/-- `clvSimLogic α` is closed under adjunction. -/
theorem isClosedAdjunction_clvSimLogic : IsClosedAdjunction (clvSimLogic α) := by
  rw [isClosedAdjunction_iff]; intro A B hA hB
  rw [mem_clvSimLogic_iff, isFaithfullyLericoneValid_iff_eval] at hA hB ⊢
  intro f hf; simp [hA f hf, hB f hf]

/-- `clvSimLogic α` is a proto-relevant logic. -/
theorem isProtoRelevantLogic_clvSimLogic : IsProtoRelevantLogic (clvSimLogic α) :=
  ⟨isPlainSubstClosed_clvSimLogic, hasVariableSharing_clvSimLogic⟩

/-- `clvSimLogic α` is a relevant logic. -/
theorem isRelevantLogic_clvSimLogic : IsRelevantLogic (clvSimLogic α) :=
  ⟨isProtoRelevantLogic_clvSimLogic, isClosedModusPonens_clvSimLogic,
    isClosedAdjunction_clvSimLogic⟩

end FaithfulVariableSharing

/-! ### Semantic Compactness of $\vDash_{\mathsf{LRCN}^\sim}$ -/

section FaithfulCompactness

variable {α : Type u} {β : Type v}

/-- Monotonicity of `FaithfulLericoneEntails` in the premise set. -/
theorem faithfulLericoneEntails_mono {X₁ X₂ : Set (RelevantFormula α)} (hsub : X₁ ⊆ X₂)
    {A : RelevantFormula α} (h : FaithfulLericoneEntails X₁ A) :
    FaithfulLericoneEntails X₂ A := fun f hf ↦ by
  rw [LericoneAssign.satisfies_iff_forall_eval_eq_true]
  exact fun hX₂ ↦ (LericoneAssign.satisfies_iff_forall_eval_eq_true.mp (h f hf))
    fun B hB ↦ hX₂ B (hsub hB)

/-- Faithful lericone entailment implies classical Boolean entailment. -/
theorem FaithfulLericoneEntails.classicalEntails {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} (h : FaithfulLericoneEntails X A) : ClassicalEntails X A := by
  rw [classicalEntails_iff]; intro v hv
  have hsat := LericoneAssign.satisfies_iff_forall_eval_eq_true.mp
    (h (LericoneAssign.ofClassical v) (LericoneAssign.isFaithful_ofClassical v))
  simpa using hsat fun ψ hψ ↦ by simpa using hv ψ hψ

/-- If `ι` is an atomic faithful injective lericone substitution, `X = ι.imageEps Y`, and
`A = ι.apply .eps B`, then `ClassicalEntails X A` implies `FaithfulLericoneEntails X A`. -/
theorem faithfulLericoneEntails_of_classicalEntails_of_isAtomicFaithfulInjective
    {ι : LericoneSubst α β} (hι : ι.IsAtomicFaithfulInjective)
    {X : Set (RelevantFormula β)} {Y : Set (RelevantFormula α)} (hX : X = ι.imageEps Y)
    {A : RelevantFormula β} {B : RelevantFormula α} (hA : A = ι.apply .eps B)
    (hcl : ClassicalEntails X A) : FaithfulLericoneEntails X A := by
  intro f hf; rw [LericoneAssign.satisfies_iff_forall_eval_eq_true]; intro hfX
  obtain ⟨g, hg⟩ := hι.exists_classical_evalBool_eq hf
  have hgX : ∀ D ∈ X, D.evalBool g = true := by
    intro D hD; rw [hX, LericoneSubst.mem_imageEps_iff] at hD
    obtain ⟨C, hCY, rfl⟩ := hD
    have he := hg .eps C; simp only [LericoneSeq.faithfulNorm_eps] at he
    rw [he]; exact hfX _ (hX ▸ ⟨C, hCY, rfl⟩)
  have hgA := classicalEntails_iff.mp hcl g hgX
  have heB := hg .eps B; simp only [LericoneSeq.faithfulNorm_eps] at heB
  rwa [hA, heB, ← hA] at hgA

/-- When `ι` is atomic faithful injective, `X = ι.imageEps Y`, and `A = ι.apply .eps B`,
`FaithfulLericoneEntails X A` is equivalent to `ClassicalEntails X A`. -/
theorem faithfulLericoneEntails_iff_classicalEntails_of_isAtomicFaithfulInjective
    {ι : LericoneSubst α β} (hι : ι.IsAtomicFaithfulInjective)
    {X : Set (RelevantFormula β)} {Y : Set (RelevantFormula α)} (hX : X = ι.imageEps Y)
    {A : RelevantFormula β} {B : RelevantFormula α} (hA : A = ι.apply .eps B) :
    FaithfulLericoneEntails X A ↔ ClassicalEntails X A :=
  ⟨FaithfulLericoneEntails.classicalEntails,
    faithfulLericoneEntails_of_classicalEntails_of_isAtomicFaithfulInjective hι hX hA⟩

/-- Faithful lericone entailment is preserved under arbitrary faithful lericone substitutions
`σ`. -/
theorem FaithfulLericoneEntails.imageEps {X : Set (RelevantFormula α)} {A : RelevantFormula α}
    (h : FaithfulLericoneEntails X A) {σ : LericoneSubst α β} (hσ : σ.IsFaithful) :
    FaithfulLericoneEntails (σ.imageEps X) (σ.apply .eps A) := by
  intro f hf; rw [LericoneAssign.satisfies_iff_forall_eval_eq_true]; intro hfX
  have hsat := LericoneAssign.satisfies_iff_forall_eval_eq_true.mp (h (f.bullet σ) (hf.bullet hσ))
  rw [← f.eval_bullet]
  exact hsat fun C hCX ↦ by rw [f.eval_bullet]; exact hfX (σ.apply .eps C) ⟨C, hCX, rfl⟩

/-- Any atomic faithful injective lericone substitution `ι : LericoneSubst α β` both preserves
and reflects `FaithfulLericoneEntails`. -/
theorem LericoneSubst.IsAtomicFaithfulInjective.faithfulLericoneEntails_imageEps_iff
    {ι : LericoneSubst α β} (hι : ι.IsAtomicFaithfulInjective)
    {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    FaithfulLericoneEntails X A ↔ FaithfulLericoneEntails (ι.imageEps X) (ι.apply .eps A) := by
  refine ⟨fun h ↦ h.imageEps hι.isFaithful, fun him ↦ ?_⟩
  rw [faithfulLericoneEntails_iff_eq_faithfulNorm]; intro f hnorm
  classical
  rw [LericoneAssign.satisfies_iff_forall_eval_eq_true]; intro hfX
  let f' : LericoneAssign β := fun y b ↦
    if h : ∃ q : α, ι y.faithfulNorm q = .var b then f y.faithfulNorm h.choose else true
  have hf' : f'.IsFaithful := LericoneAssign.isFaithful_of_eq_faithfulNorm fun y b ↦ by
    simp [f', LericoneSeq.faithfulNorm_faithfulNorm]
  have hbullet : f'.bullet ι = f := by
    ext x a
    obtain ⟨b, hb⟩ := hι.isAtomic x a
    have hbn : ι x.faithfulNorm a = .var b :=
      ((LericoneSubst.isFaithful_iff_eq_faithfulNorm.mp hι.isFaithful) x a).symm.trans hb
    have hex : ∃ q : α, ι x.faithfulNorm q = .var b := ⟨a, hbn⟩
    have ha : hex.choose = a := (hι.eq_iff.mp (hex.choose_spec.trans hbn.symm)).2
    rw [LericoneAssign.bullet_apply, hb, LericoneAssign.eval_var]
    dsimp only [f']
    simp only [hex, ↓reduceDIte, ha]
    exact (hnorm x a).symm
  have hsat := LericoneAssign.satisfies_iff_forall_eval_eq_true.mp (him f' hf')
  have hevalA := congrArg (fun g ↦ g.eval .eps A) hbullet.symm
  rw [LericoneAssign.eval_bullet] at hevalA; rw [hevalA]
  refine hsat fun D hD ↦ ?_
  obtain ⟨C, hCX, rfl⟩ := hD
  have hevalC := congrArg (fun g ↦ g.eval .eps C) hbullet.symm
  rw [LericoneAssign.eval_bullet] at hevalC
  rw [← hevalC]; exact hfX C hCX

/-- Over every variable carrier `α`, `FaithfulLericoneEntails X A` holds if and only if
`FaithfulLericoneEntails (univFaithfulSubst.imageEps X) (univFaithfulSubst.apply .eps A)`. -/
theorem faithfulLericoneEntails_iff_univFaithfulSubst {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} :
    FaithfulLericoneEntails X A ↔
      FaithfulLericoneEntails (univFaithfulSubst.imageEps X) (univFaithfulSubst.apply .eps A) :=
  univFaithfulSubst_isAtomicFaithfulInjective.faithfulLericoneEntails_imageEps_iff

/-- Semantic compactness of `FaithfulLericoneEntails`: if `FaithfulLericoneEntails X A`, then
some finite subset `Y : Finset (RelevantFormula α)` with `(↑Y : Set (RelevantFormula α)) ⊆ X`
satisfies `FaithfulLericoneEntails (↑Y) A`. -/
theorem exists_finset_subset_of_faithfulLericoneEntails {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} (h : FaithfulLericoneEntails X A) :
    ∃ Y : Finset (RelevantFormula α),
      (↑Y : Set (RelevantFormula α)) ⊆ X ∧ FaithfulLericoneEntails (↑Y) A := by
  classical
  have hcl :
      ClassicalEntails (univFaithfulSubst.imageEps X) (univFaithfulSubst.apply .eps A) :=
    (faithfulLericoneEntails_iff_classicalEntails_of_isAtomicFaithfulInjective
      univFaithfulSubst_isAtomicFaithfulInjective rfl rfl).mp
      (faithfulLericoneEntails_iff_univFaithfulSubst.mp h)
  obtain ⟨Z, hZX, hZcl⟩ := exists_finset_subset_of_classicalEntails hcl
  choose g hgX hgEq using fun D : Z ↦ hZX D.2
  let Y : Finset (RelevantFormula α) := Z.attach.image g
  refine ⟨Y, fun ψ hψ ↦ by rcases Finset.mem_image.mp hψ with ⟨D, -, rfl⟩; exact hgX D, ?_⟩
  rw [faithfulLericoneEntails_iff_univFaithfulSubst,
    faithfulLericoneEntails_iff_classicalEntails_of_isAtomicFaithfulInjective
      univFaithfulSubst_isAtomicFaithfulInjective rfl rfl]
  refine classicalEntails_mono (fun D₀ hD₀ ↦ ?_) hZcl
  exact ⟨g ⟨D₀, hD₀⟩, Finset.mem_coe.mpr
    (Finset.mem_image_of_mem g (Finset.mem_attach Z ⟨D₀, hD₀⟩)), hgEq ⟨D₀, hD₀⟩⟩

/-- Compactness characterization of `FaithfulLericoneEntails`: `FaithfulLericoneEntails X A` holds
if and only if some finite subset `Y ⊆ X` faithfully entails `A`. -/
theorem faithfulLericoneEntails_iff_exists_finset_subset {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} :
    FaithfulLericoneEntails X A ↔ ∃ Y : Finset (RelevantFormula α),
      (↑Y : Set (RelevantFormula α)) ⊆ X ∧ FaithfulLericoneEntails (↑Y) A :=
  ⟨exists_finset_subset_of_faithfulLericoneEntails,
    fun ⟨_, hYX, hY⟩ ↦ faithfulLericoneEntails_mono hYX hY⟩

end FaithfulCompactness

end Papers.arxiv_2409_08942
