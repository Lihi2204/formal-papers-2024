module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.TopologicalDuality
public import Papers.arxiv_2404_13480.SubvarietyCorrespondences

/-!
# Canonicity of Subvarieties of Conditional Algebras

This module formalizes syntactic $\pi$-canonicity of conditional equations, the relational
correspondence equivalences between conditional spaces $\mathfrak{X}$ and their full complex
conditional algebras $\mathsf{Cm}(\mathfrak{X})$, and the closure of the subvarieties
$\mathsf{PSB}$, $\mathsf{PsC}$, $\mathsf{SIA}$, and $\mathsf{S^2IA}$ under canonical extensions
$\mathsf{Em}(\mathfrak{A})$:

1. **Conditional equations and $\pi$-canonicity**: defines universal-algebraic conditional terms
   `CondTerm α`, equations `CondEquation α`, semantic validity `CondEquation.ValidIn`, reflection of
   validity along injective conditional homomorphisms (in particular from `ConditionalAlgebra.Em A`
   to `A`), and universe-polymorphic $\pi$-canonicity `CondEquation.IsPiCanonical`.
2. **Closed-section characterization on conditional spaces**: proves that for any closed subset `Y`
   of a conditional space `X`, `{y | ConditionalSpace.rel x Y y} ⊆ W` holds if and only if
   `x ∈ TFrame.fullTCondi ConditionalSpace.rel Y W`.
3. **Complex-algebra correspondences on conditional spaces**: establishes the relational
   equivalences `(T1*)`, `(T3*)`, and `(T4)`–`(T8)` between any `ConditionalSpace X` and its full
   complex algebra `TFrame.ComplexAlgebra (ConditionalSpace.rel (X := X))`.
4. **Canonicity of subvarieties**: combines the expanded-Stone-space correspondences with the
   conditional-space complex-algebra correspondences on `StoneSpectrum A` to prove conservative
   $\pi$-canonicity of `(C1*)`, `(C3*)`, and `(C4)`–`(C8)`, and deduces closure (and conservativity)
   of $\mathsf{PSB}$, $\mathsf{PsC}$, $\mathsf{SIA}$, and $\mathsf{S^2IA}$ under
   `ConditionalAlgebra.Em` together with non-degenerate separating witnesses.

## Main declarations

- `Papers.arxiv_2404_13480.CondTerm`, `CondTerm.eval`, `CondTerm.map_eval`,
  `CondEquation`, `CondEquation.leEq`, `CondEquation.ValidIn`, `CondEquation.IsPiCanonical`,
  `CondEquation.validIn_of_validIn_em`
- `ConditionalSpace.rel_subset_iff_mem_fullTCondi`,
  `ConditionalSpace.rel_subset_iff_mem_complexCondi`,
  `ConditionalSpace.not_rel_iff_mem_fullTCondi_compl_singleton`
- `ConditionalSpace.complexAlgebra_bot_condi_eq_top_iff`,
  `ConditionalSpace.complexAlgebra_inf_condi_le_sup_condi_iff`,
  `ConditionalSpace.complexAlgebra_condi_le_condi_self_iff`,
  `ConditionalSpace.complexAlgebra_inf_condi_le_iff`,
  `ConditionalSpace.complexAlgebra_condi_le_compl_condi_compl_iff`,
  `ConditionalSpace.complexAlgebra_compl_condi_le_condi_compl_condi_iff`,
  `ConditionalSpace.complexAlgebra_top_condi_compl_sup_inf_condi_le_iff`
- `ConditionalAlgebra.em_bot_condi_eq_top_iff`,
  `ConditionalAlgebra.em_inf_condi_le_sup_condi_iff`,
  `ConditionalAlgebra.em_condi_le_condi_self_iff`,
  `ConditionalAlgebra.em_inf_condi_le_iff`,
  `ConditionalAlgebra.em_condi_le_compl_condi_compl_iff`,
  `ConditionalAlgebra.em_compl_condi_le_condi_compl_condi_iff`,
  `ConditionalAlgebra.em_top_condi_compl_sup_inf_condi_le_iff`
- `CondEquation.isPiCanonical_botCondiEq`,
  `CondEquation.isPiCanonical_infCondiLeSupCondiEq`,
  `CondEquation.isPiCanonical_posIntrospectionEq`,
  `CondEquation.isPiCanonical_detachmentEq`,
  `CondEquation.isPiCanonical_contrapositionEq`,
  `CondEquation.isPiCanonical_negIntrospectionEq`,
  `CondEquation.isPiCanonical_strictTransitivityEq`
- `ConditionalAlgebra.instIsPseudoSubordinationAlgebraEm`,
  `ConditionalAlgebra.instIsPseudoContactAlgebraEm`,
  `ConditionalAlgebra.instIsStrictImplicationAlgebraEm`,
  `ConditionalAlgebra.instIsSymmStrictImplicationAlgebraEm`,
  `ConditionalAlgebra.isPseudoSubordinationAlgebra_em_iff`,
  `ConditionalAlgebra.isPseudoContactAlgebra_em_iff`,
  `ConditionalAlgebra.isStrictImplicationAlgebra_em_iff`,
  `ConditionalAlgebra.isSymmStrictImplicationAlgebra_em_iff`,
  `canonicalExtension_subvarieties_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Subsection 9.3 (lines 1678–1790):

- Definition 9.7 (lines 1685–1691): `CondTerm`, `CondEquation`, `CondEquation.ValidIn`,
  `CondEquation.IsPiCanonical`.
- Lemma 9.8 (`\label{lem:T-via-condi}`, lines 1693–1700):
  `ConditionalSpace.rel_subset_iff_mem_fullTCondi`,
  `ConditionalSpace.rel_subset_iff_mem_complexCondi`.
- Theorem 9.9 (`\label{th:conditions-to-prove-canonicity}`, lines 1702–1785; note that line 1703
  writes $\mathcal{P}(\mathrm{Ul}(X))$ as a benign notation slip for $\mathcal{P}(X) =
  \mathsf{Cm}(\mathfrak{X})$, while Definition 2.7 and the proof on lines 1731–1785 operate on
  subsets $W_1, W_2, W_3 \subseteq X$ in `TFrame.ComplexAlgebra`):
  `ConditionalSpace.complexAlgebra_bot_condi_eq_top_iff` (empty-middle counterpart for `(C1*)`),
  `ConditionalSpace.complexAlgebra_inf_condi_le_sup_condi_iff` (`(T3*)`),
  `ConditionalSpace.complexAlgebra_condi_le_condi_self_iff` (`(T4)`),
  `ConditionalSpace.complexAlgebra_inf_condi_le_iff` (`(T5)`),
  `ConditionalSpace.complexAlgebra_condi_le_compl_condi_compl_iff` (`(T6)`),
  `ConditionalSpace.complexAlgebra_compl_condi_le_condi_compl_condi_iff` (`(T7)`),
  `ConditionalSpace.complexAlgebra_top_condi_compl_sup_inf_condi_le_iff` (`(T8)`), together with
  `CondEquation.isPiCanonical_*`.
- Corollary 9.10 (lines 1787–1789): `ConditionalAlgebra.instIsPseudoSubordinationAlgebraEm`,
  `ConditionalAlgebra.instIsPseudoContactAlgebraEm`,
  `ConditionalAlgebra.instIsStrictImplicationAlgebraEm`,
  `ConditionalAlgebra.instIsSymmStrictImplicationAlgebraEm`, and
  `canonicalExtension_subvarieties_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_13480

open scoped ConditionalAlgebra

/-! ### Universal-algebraic conditional terms, equations, and $\pi$-canonicity -/

/-- Algebraic terms in the signature `(⊤, ⊥, ᶜ, ⊔, ⊓, ▷)` of conditional algebras over a variable
type `α`. -/
inductive CondTerm (α : Type*) : Type _ where
  /-- Variable term. -/
  | var : α → CondTerm α
  /-- Top constant `⊤`. -/
  | top : CondTerm α
  /-- Bottom constant `⊥`. -/
  | bot : CondTerm α
  /-- Boolean complement `ᶜ`. -/
  | compl : CondTerm α → CondTerm α
  /-- Binary join `⊔`. -/
  | sup : CondTerm α → CondTerm α → CondTerm α
  /-- Binary meet `⊓`. -/
  | inf : CondTerm α → CondTerm α → CondTerm α
  /-- Conditional operator `▷`. -/
  | condi : CondTerm α → CondTerm α → CondTerm α

namespace CondTerm

section Eval

variable {α A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]

/-- Evaluate a conditional term `t : CondTerm α` in a conditional algebra `A` under a variable
assignment `val : α → A`. -/
def eval (val : α → A) : CondTerm α → A
  | .var x => val x
  | .top => ⊤
  | .bot => ⊥
  | .compl t => (eval val t)ᶜ
  | .sup t₁ t₂ => eval val t₁ ⊔ eval val t₂
  | .inf t₁ t₂ => eval val t₁ ⊓ eval val t₂
  | .condi t₁ t₂ => eval val t₁ ▷ eval val t₂

/-- Evaluation of a variable term `CondTerm.var x`. -/
@[simp, grind =]
lemma eval_var (val : α → A) (x : α) : (CondTerm.var x).eval val = val x := by rfl

/-- Evaluation of `CondTerm.top`. -/
@[simp, grind =]
lemma eval_top (val : α → A) : (CondTerm.top : CondTerm α).eval val = ⊤ := by rfl

/-- Evaluation of `CondTerm.bot`. -/
@[simp, grind =]
lemma eval_bot (val : α → A) : (CondTerm.bot : CondTerm α).eval val = ⊥ := by rfl

/-- Evaluation of `CondTerm.compl t`. -/
@[simp, grind =]
lemma eval_compl (val : α → A) (t : CondTerm α) : (t.compl).eval val = (t.eval val)ᶜ := by rfl

/-- Evaluation of `CondTerm.sup t₁ t₂`. -/
@[simp, grind =]
lemma eval_sup (val : α → A) (t₁ t₂ : CondTerm α) :
    (t₁.sup t₂).eval val = t₁.eval val ⊔ t₂.eval val := by rfl

/-- Evaluation of `CondTerm.inf t₁ t₂`. -/
@[simp, grind =]
lemma eval_inf (val : α → A) (t₁ t₂ : CondTerm α) :
    (t₁.inf t₂).eval val = t₁.eval val ⊓ t₂.eval val := by rfl

/-- Evaluation of `CondTerm.condi t₁ t₂`. -/
@[simp, grind =]
lemma eval_condi (val : α → A) (t₁ t₂ : CondTerm α) :
    (t₁.condi t₂).eval val = t₁.eval val ▷ t₂.eval val := by rfl

/-- Every conditional algebra homomorphism commutes with term evaluation `CondTerm.eval`. -/
theorem map_eval (f : ConditionalHom A B) (val : α → A) (t : CondTerm α) :
    f (t.eval val) = t.eval (f ∘ val) := by
  induction t with
  | var x => rfl
  | top => exact map_top f
  | bot => exact map_bot f
  | compl t ih => rw [eval_compl, eval_compl, map_compl, ih]
  | sup t₁ t₂ ih₁ ih₂ => rw [eval_sup, eval_sup, map_sup, ih₁, ih₂]
  | inf t₁ t₂ ih₁ ih₂ => rw [eval_inf, eval_inf, map_inf, ih₁, ih₂]
  | condi t₁ t₂ ih₁ ih₂ => rw [eval_condi, eval_condi, f.map_condi, ih₁, ih₂]

end Eval

end CondTerm

/-- An equation `lhs ≈ rhs` in the algebraic language of conditional algebras over variables `α`. -/
structure CondEquation (α : Type*) where
  /-- Left-hand conditional term. -/
  lhs : CondTerm α
  /-- Right-hand conditional term. -/
  rhs : CondTerm α

namespace CondEquation

/-- Encode a formal inequality `t₁ ≤ t₂` as the lattice equation `t₁ ⊓ t₂ ≈ t₁`. -/
def leEq {α : Type*} (t₁ t₂ : CondTerm α) : CondEquation α :=
  { lhs := .inf t₁ t₂, rhs := t₁ }

/-- Left-hand side of `CondEquation.leEq t₁ t₂`. -/
@[simp, grind =]
lemma leEq_lhs {α : Type*} (t₁ t₂ : CondTerm α) : (leEq t₁ t₂).lhs = .inf t₁ t₂ := by rfl

/-- Right-hand side of `CondEquation.leEq t₁ t₂`. -/
@[simp, grind =]
lemma leEq_rhs {α : Type*} (t₁ t₂ : CondTerm α) : (leEq t₁ t₂).rhs = t₁ := by rfl

/-- Semantic validity of a conditional equation `eq` in a conditional algebra `A`: every variable
assignment `val : α → A` equates `eq.lhs` and `eq.rhs`. -/
def ValidIn {α : Type*} (eq : CondEquation α) (A : Type*) [ConditionalAlgebra A] : Prop :=
  ∀ val : α → A, eq.lhs.eval val = eq.rhs.eval val

/-- Definitional unfolding of `CondEquation.ValidIn`. -/
lemma validIn_def {α : Type*} (eq : CondEquation α) (A : Type*) [ConditionalAlgebra A] :
    eq.ValidIn A = ∀ val : α → A, eq.lhs.eval val = eq.rhs.eval val := by rfl

/-- Universal-assignment characterization of `CondEquation.ValidIn`. -/
@[grind =]
lemma validIn_iff {α : Type*} {eq : CondEquation α} {A : Type*} [ConditionalAlgebra A] :
    eq.ValidIn A ↔ ∀ val : α → A, eq.lhs.eval val = eq.rhs.eval val := by rfl

/-- Validity of `CondEquation.leEq t₁ t₂` in `A` is equivalent to `t₁.eval val ≤ t₂.eval val` for
all assignments `val : α → A`. -/
@[simp, grind =]
theorem validIn_leEq_iff {α : Type*} {t₁ t₂ : CondTerm α} {A : Type*} [ConditionalAlgebra A] :
    (leEq t₁ t₂).ValidIn A ↔ ∀ val : α → A, t₁.eval val ≤ t₂.eval val := by
  simp only [validIn_iff, leEq_lhs, leEq_rhs, CondTerm.eval_inf, inf_eq_left]

/-- Any injective conditional homomorphism `f : ConditionalHom A B` reflects validity of conditional
equations from `B` back to `A`. -/
theorem validIn_of_injective_hom {α A B : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]
    {eq : CondEquation α} (f : ConditionalHom A B) (hf : Function.Injective f)
    (hB : eq.ValidIn B) : eq.ValidIn A :=
  validIn_iff.mpr fun val ↦ hf <| by
    rw [CondTerm.map_eval, CondTerm.map_eval, validIn_iff.mp hB (f ∘ val)]

/-- Because `ConditionalAlgebra.stoneCondHom A` embeds `A` into `ConditionalAlgebra.Em A`, every
conditional equation valid in `ConditionalAlgebra.Em A` is valid in `A`. -/
theorem validIn_of_validIn_em {α A : Type*} [ConditionalAlgebra A] {eq : CondEquation α}
    (hEm : eq.ValidIn (ConditionalAlgebra.Em A)) : eq.ValidIn A :=
  validIn_of_injective_hom (ConditionalAlgebra.stoneCondHom A)
    ConditionalAlgebra.stoneCondHom_injective hEm

/-- A conditional equation `eq` is canonical ($\pi$-canonical) at universe level `u` if validity in
any conditional algebra `A : Type u` implies validity in its canonical complex extension
`ConditionalAlgebra.Em A`. -/
def IsPiCanonical.{u, v} {α : Type v} (eq : CondEquation α) : Prop :=
  ∀ (A : Type u) [ConditionalAlgebra A], eq.ValidIn A → eq.ValidIn (ConditionalAlgebra.Em A)

/-- Definitional unfolding of `CondEquation.IsPiCanonical`. -/
lemma isPiCanonical_def.{u, v} {α : Type v} (eq : CondEquation α) :
    IsPiCanonical.{u, v} eq =
      ∀ (A : Type u) [ConditionalAlgebra A],
        eq.ValidIn A → eq.ValidIn (ConditionalAlgebra.Em A) := by rfl

/-- Characterization of `CondEquation.IsPiCanonical`. -/
@[simp, grind =]
lemma isPiCanonical_iff.{u, v} {α : Type v} {eq : CondEquation α} :
    IsPiCanonical.{u, v} eq ↔
      ∀ (A : Type u) [ConditionalAlgebra A],
        eq.ValidIn A → eq.ValidIn (ConditionalAlgebra.Em A) := by rfl

/-- Every $\pi$-canonical conditional equation is conservatively preserved and reflected by
`ConditionalAlgebra.Em`: `eq.ValidIn (ConditionalAlgebra.Em A) ↔ eq.ValidIn A`. -/
theorem validIn_em_iff_of_isPiCanonical.{u, v} {α : Type v} {eq : CondEquation α}
    (hcan : IsPiCanonical.{u, v} eq) (A : Type u) [ConditionalAlgebra A] :
    eq.ValidIn (ConditionalAlgebra.Em A) ↔ eq.ValidIn A :=
  ⟨validIn_of_validIn_em, hcan A⟩

end CondEquation

/-! ### Closed-section inclusion on conditional spaces -/

namespace ConditionalSpace

section ClosedSectionInclusion

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- On any conditional space `X`, for `x : X`, a closed set `Y` (`IsClosed Y`), and an arbitrary
subset `W : Set X`, the relational section `{y | rel x Y y}` is contained in `W` if and only if
`x ∈ TFrame.fullTCondi rel Y W`. -/
theorem rel_subset_iff_mem_fullTCondi {x : X} {Y W : Set X} (hY : IsClosed Y) :
    {y : X | rel x Y y} ⊆ W ↔ x ∈ TFrame.fullTCondi (rel (X := X)) Y W :=
  ⟨fun hsub _ hZY _ hrel ↦ hsub (rel_isUpwardClosedIn_closed hrel hZY hY),
    fun hx _ hrel ↦ hx Y Set.Subset.rfl _ hrel⟩

/-- Complex-algebra reformulation of closed-section inclusion: for `IsClosed Y`,
`{y | rel x Y y} ⊆ W` holds if and only if `x` belongs to `ofSet Y ▷ ofSet W` in
`TFrame.ComplexAlgebra (rel (X := X))`. -/
theorem rel_subset_iff_mem_complexCondi {x : X} {Y W : Set X} (hY : IsClosed Y) :
    {y : X | rel x Y y} ⊆ W ↔
      x ∈ (TFrame.ComplexAlgebra.ofSet (T := rel (X := X)) Y ▷
        TFrame.ComplexAlgebra.ofSet W) :=
  rel_subset_iff_mem_fullTCondi hY

/-- Pointwise separation corollary for closed middle sets: when `IsClosed Y`, `¬ rel x Y y` holds if
and only if `x ∈ TFrame.fullTCondi rel Y ({y} : Set X)ᶜ`. -/
theorem not_rel_iff_mem_fullTCondi_compl_singleton {x y : X} {Y : Set X} (hY : IsClosed Y) :
    ¬ rel x Y y ↔ x ∈ TFrame.fullTCondi (rel (X := X)) Y ({y} : Set X)ᶜ := by
  rw [← rel_subset_iff_mem_fullTCondi hY]
  exact ⟨fun hn w hw hwy ↦ hn ((Set.mem_singleton_iff.mp hwy) ▸ hw),
    fun hsub hrel ↦ hsub hrel (Set.mem_singleton y)⟩

end ClosedSectionInclusion

/-! ### Relational correspondences between conditional spaces and full complex algebras -/

section ComplexAlgebraCorrespondences

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- Empty-middle correspondence between a conditional space `X` and its full complex algebra:
`∀ a, ⊥ ▷ a = ⊤` holds in `TFrame.ComplexAlgebra (rel (X := X))` if and only if
`∀ x y, ¬ rel x ∅ y`. -/
theorem complexAlgebra_bot_condi_eq_top_iff :
    (∀ a : TFrame.ComplexAlgebra (rel (X := X)),
        (⊥ : TFrame.ComplexAlgebra (rel (X := X))) ▷ a = ⊤) ↔
      ∀ x y : X, ¬ rel x ∅ y := by
  refine ⟨fun hc1 x y hrel ↦ ?_, fun hne a ↦ ?_⟩
  · have hx : x ∈ (⊥ : TFrame.ComplexAlgebra (rel (X := X))) ▷ ⊥ := by
      rw [hc1 ⊥]
      trivial
    exact hx ∅ (fun _ hz ↦ hz) y hrel
  · apply TFrame.ComplexAlgebra.ext
    intro x
    simp only [TFrame.ComplexAlgebra.mem_condi_iff, TFrame.ComplexAlgebra.mem_bot_iff,
      TFrame.ComplexAlgebra.mem_top_iff, iff_true]
    intro Z hZ y hrel
    have hZempty : Z = ∅ := Set.eq_empty_iff_forall_notMem.mpr hZ
    exact False.elim (hne x y (hZempty ▸ hrel))

private lemma mem_biUnion_fullTCondi_of_finset
    (hc3 : ∀ a b c : TFrame.ComplexAlgebra (rel (X := X)), (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → Set X) (W : Set X)
    {x : X} (hx : ∀ i ∈ s, x ∈ TFrame.fullTCondi (rel (X := X)) (f i) W) :
    x ∈ TFrame.fullTCondi (rel (X := X)) (⋃ i ∈ s, f i) W := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left] using
      hx i (Finset.mem_singleton_self i)
  | cons i t hit hts ih =>
    have hxi : x ∈ TFrame.ComplexAlgebra.ofSet (T := rel (X := X)) (f i) ▷
        TFrame.ComplexAlgebra.ofSet W := hx i (Finset.mem_cons_self i t)
    have hxt : x ∈ TFrame.ComplexAlgebra.ofSet (T := rel (X := X)) (⋃ j ∈ t, f j) ▷
        TFrame.ComplexAlgebra.ofSet W :=
      ih fun j hj ↦ hx j (Finset.mem_cons_of_mem hj)
    have hstep := hc3 (TFrame.ComplexAlgebra.ofSet (f i))
      (TFrame.ComplexAlgebra.ofSet (⋃ j ∈ t, f j)) (TFrame.ComplexAlgebra.ofSet W) ⟨hxi, hxt⟩
    rw [← TFrame.ComplexAlgebra.ofSet_union, TFrame.ComplexAlgebra.condi_ofSet] at hstep
    have hunion : (⋃ j ∈ Finset.cons i t hit, f j) = f i ∪ ⋃ j ∈ t, f j := by simp
    rw [hunion]
    exact hstep

/-- Antecedent join-supermultiplicativity correspondence between `X` and its full complex algebra:
`∀ a b c, (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c` holds in `TFrame.ComplexAlgebra (rel (X := X))` if and
only if every nonempty middle set in `rel x Y y` admits a singleton witness `z ∈ Y` with
`rel x {z} y`. -/
theorem complexAlgebra_inf_condi_le_sup_condi_iff :
    (∀ a b c : TFrame.ComplexAlgebra (rel (X := X)), (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c) ↔
      ∀ (x y : X) (Y : Set X), Y.Nonempty → rel x Y y → ∃ z ∈ Y, rel x {z} y := by
  refine ⟨fun hc3 x y Y hYne hrel ↦ ?_, fun hsing a b c x hx ↦ ?_⟩
  · classical
    by_contra hno
    push Not at hno
    have hpt : ∀ z : Y, ∃ V : TopologicalSpace.Clopens X, z.1 ∈ V ∧ ¬ rel x V y := fun z ↦ by
      have hnot_all : ¬ ∀ V : TopologicalSpace.Clopens X, ({z.1} : Set X) ⊆ V → rel x V y :=
        fun hall ↦ hno z.1 z.2 ((t3_clopen_approx x y isClosed_singleton).mpr hall)
      push Not at hnot_all
      obtain ⟨V, hzV, hnV⟩ := hnot_all
      exact ⟨V, hzV (Set.mem_singleton z.1), hnV⟩
    choose V hVz hVnrel using hpt
    obtain ⟨t, ht⟩ := (mid_isClosed hrel).isCompact.elim_finite_subcover
      (fun z : Y ↦ (V z : Set X)) (fun z ↦ (V z).isOpen)
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hVz ⟨z, hz⟩⟩)
    obtain ⟨z₀, hz₀⟩ := hYne
    obtain ⟨w₀, hw₀t, -⟩ := Set.mem_iUnion₂.mp (ht hz₀)
    have hts : t.Nonempty := ⟨w₀, hw₀t⟩
    have hxV : ∀ z ∈ t, x ∈ TFrame.fullTCondi (rel (X := X)) (V z : Set X) ({y} : Set X)ᶜ :=
      fun z _ ↦ (not_rel_iff_mem_fullTCondi_compl_singleton (V z).isClosed).mp (hVnrel z)
    have hxU := mem_biUnion_fullTCondi_of_finset hc3 hts (fun z : Y ↦ (V z : Set X))
      ({y} : Set X)ᶜ hxV
    exact hxU Y ht y hrel (Set.mem_singleton y)
  · rcases hx with ⟨hxa, hxb⟩
    change x ∈ TFrame.fullTCondi (rel (X := X))
      (TFrame.ComplexAlgebra.ofSet.symm a ∪ TFrame.ComplexAlgebra.ofSet.symm b)
      (TFrame.ComplexAlgebra.ofSet.symm c)
    intro Y hYab y hrel
    rcases Y.eq_empty_or_nonempty with rfl | hYne
    · exact hxa ∅ (Set.empty_subset _) y hrel
    · obtain ⟨z, hzY, hzrel⟩ := hsing x y Y hYne hrel
      rcases hYab hzY with hza | hzb
      · exact hxa {z} (Set.singleton_subset_iff.mpr hza) y hzrel
      · exact hxb {z} (Set.singleton_subset_iff.mpr hzb) y hzrel

/-- Positive conditional introspection correspondence between `X` and its full complex algebra:
`∀ a b c, a ▷ b ≤ c ▷ (a ▷ b)` holds in `TFrame.ComplexAlgebra (rel (X := X))` if and only if
`rel x Y y` and `rel y Z z` imply `rel x Z z` for all `x, y, z : X` and closed `Y, Z`. -/
theorem complexAlgebra_condi_le_condi_self_iff :
    (∀ a b c : TFrame.ComplexAlgebra (rel (X := X)), a ▷ b ≤ c ▷ (a ▷ b)) ↔
      ∀ (x y z : X) (Y Z : Set X),
        IsClosed Y → IsClosed Z → rel x Y y → rel y Z z → rel x Z z := by
  refine ⟨fun hc4 x y z Y Z _ hZ hxy hyz ↦ ?_, fun hrel a b c x hxab ↦ ?_⟩
  · by_contra hnxz
    have hx : x ∈ TFrame.ComplexAlgebra.ofSet (T := rel (X := X)) Z ▷
        TFrame.ComplexAlgebra.ofSet ({z} : Set X)ᶜ :=
      (not_rel_iff_mem_fullTCondi_compl_singleton hZ).mp hnxz
    have hxY := hc4 (TFrame.ComplexAlgebra.ofSet Z)
      (TFrame.ComplexAlgebra.ofSet ({z} : Set X)ᶜ) (TFrame.ComplexAlgebra.ofSet Y) hx
    have hy : y ∈ TFrame.fullTCondi (rel (X := X)) Z ({z} : Set X)ᶜ :=
      hxY Y (fun _ hw ↦ hw) y hxy
    exact hy Z Set.Subset.rfl z hyz (Set.mem_singleton z)
  · intro Y _ y hxy Z hZa z hyz
    exact hxab Z hZa z (hrel x y z Y Z (mid_isClosed hxy) (mid_isClosed hyz) hxy hyz)

/-- Conditional detachment correspondence between `X` and its full complex algebra:
`∀ a b, a ⊓ (a ▷ b) ≤ b` holds in `TFrame.ComplexAlgebra (rel (X := X))` if and only if
`rel x {x} x` holds for every `x : X`. -/
theorem complexAlgebra_inf_condi_le_iff :
    (∀ a b : TFrame.ComplexAlgebra (rel (X := X)), a ⊓ (a ▷ b) ≤ b) ↔
      ∀ x : X, rel x {x} x := by
  refine ⟨fun hc5 x ↦ ?_, fun hrel a b x hx ↦ ?_⟩
  · by_contra hnx
    have hx : x ∈ TFrame.ComplexAlgebra.ofSet (T := rel (X := X)) {x} ▷
        TFrame.ComplexAlgebra.ofSet ({x} : Set X)ᶜ :=
      (not_rel_iff_mem_fullTCondi_compl_singleton isClosed_singleton).mp hnx
    exact hc5 (TFrame.ComplexAlgebra.ofSet {x})
      (TFrame.ComplexAlgebra.ofSet ({x} : Set X)ᶜ) ⟨Set.mem_singleton x, hx⟩
      (Set.mem_singleton x)
  · rcases hx with ⟨hxa, hxab⟩
    exact hxab {x} (fun _ hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hxa) x (hrel x)

/-- Contraposition correspondence between `X` and its full complex algebra:
`∀ a b, a ▷ b ≤ bᶜ ▷ aᶜ` holds in `TFrame.ComplexAlgebra (rel (X := X))` if and only if
`rel x Y y` at closed `Y` implies `∃ z ∈ Y, rel x {y} z`. -/
theorem complexAlgebra_condi_le_compl_condi_compl_iff :
    (∀ a b : TFrame.ComplexAlgebra (rel (X := X)), a ▷ b ≤ bᶜ ▷ aᶜ) ↔
      ∀ (x y : X) (Y : Set X), IsClosed Y → rel x Y y → ∃ z ∈ Y, rel x {y} z := by
  refine ⟨fun hc6 x y Y _ hxy ↦ ?_, fun hrel a b x hxab ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hsub : {z : X | rel x {y} z} ⊆ Yᶜ := fun z hz hzY ↦ hno z hzY hz
    have hx : x ∈ TFrame.ComplexAlgebra.ofSet (T := rel (X := X)) {y} ▷
        TFrame.ComplexAlgebra.ofSet Yᶜ :=
      (rel_subset_iff_mem_fullTCondi isClosed_singleton).mp hsub
    have hx' := hc6 (TFrame.ComplexAlgebra.ofSet {y}) (TFrame.ComplexAlgebra.ofSet Yᶜ) hx
    rw [← TFrame.ComplexAlgebra.ofSet_compl, ← TFrame.ComplexAlgebra.ofSet_compl, compl_compl]
      at hx'
    exact hx' Y (fun _ hw ↦ hw) y hxy (Set.mem_singleton y)
  · intro Y hYbc y hxy hya
    obtain ⟨z, hzY, hyz⟩ := hrel x y Y (mid_isClosed hxy) hxy
    have hzb : z ∈ b := hxab {y} (fun _ hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hya) z hyz
    exact hYbc hzY hzb

/-- Negative conditional introspection correspondence between `X` and its full complex algebra:
`∀ a b c, (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ` holds in `TFrame.ComplexAlgebra (rel (X := X))` if and only if
`rel x Y y` and `rel x Z z` imply `rel y Z z` for all `x, y, z : X` and closed `Y, Z`. -/
theorem complexAlgebra_compl_condi_le_condi_compl_condi_iff :
    (∀ a b c : TFrame.ComplexAlgebra (rel (X := X)), (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ) ↔
      ∀ (x y z : X) (Y Z : Set X),
        IsClosed Y → IsClosed Z → rel x Y y → rel x Z z → rel y Z z := by
  refine ⟨fun hc7 x y z Y Z _ hZ hxy hxz ↦ ?_, fun hrel a b c x hxnot ↦ ?_⟩
  · by_contra hnyz
    have hy : y ∈ TFrame.ComplexAlgebra.ofSet (T := rel (X := X)) Z ▷
        TFrame.ComplexAlgebra.ofSet ({z} : Set X)ᶜ :=
      (not_rel_iff_mem_fullTCondi_compl_singleton hZ).mp hnyz
    have hxnot : x ∈ (TFrame.ComplexAlgebra.ofSet (T := rel (X := X)) Z ▷
        TFrame.ComplexAlgebra.ofSet ({z} : Set X)ᶜ)ᶜ :=
      fun hx ↦ hx Z (fun _ hw ↦ hw) z hxz (Set.mem_singleton z)
    have hxY := hc7 (TFrame.ComplexAlgebra.ofSet Z)
      (TFrame.ComplexAlgebra.ofSet ({z} : Set X)ᶜ) (TFrame.ComplexAlgebra.ofSet Y) hxnot
    exact hxY Y (fun _ hw ↦ hw) y hxy hy
  · intro Y _ y hxy hyab
    apply hxnot
    intro Z hZa z hxz
    exact hyab Z hZa z (hrel x y z Y Z (mid_isClosed hxy) (mid_isClosed hxz) hxy hxz)

/-- Strict-implication transitivity correspondence between `X` and its full complex algebra:
`∀ a b c, (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c` holds in `TFrame.ComplexAlgebra (rel (X := X))` if and
only if for all `x, y : X` and closed `Y, Z`, `rel x Y y` and `{w | rel x Set.univ w} ∩ Y ⊆ Z`
imply `rel x Z y`. -/
theorem complexAlgebra_top_condi_compl_sup_inf_condi_le_iff :
    (∀ a b c : TFrame.ComplexAlgebra (rel (X := X)), (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c) ↔
      ∀ (x y : X) (Y Z : Set X),
        IsClosed Y → IsClosed Z →
          rel x Y y →
          {w : X | rel x Set.univ w} ∩ Y ⊆ Z →
          rel x Z y := by
  refine ⟨fun hc8 x y Y Z _ hZ hxy hsub ↦ ?_, fun hrel a b c x hx ↦ ?_⟩
  · classical
    have hsec : {w : X | rel x Set.univ w} ⊆ Yᶜ ∪ Z := fun w hw ↦
      if hwY : w ∈ Y then Or.inr (hsub ⟨hw, hwY⟩) else Or.inl hwY
    have hx_top : x ∈ (⊤ : TFrame.ComplexAlgebra (rel (X := X))) ▷
        ((TFrame.ComplexAlgebra.ofSet Y)ᶜ ⊔ TFrame.ComplexAlgebra.ofSet Z) :=
      (rel_subset_iff_mem_fullTCondi isClosed_univ).mp hsec
    have hx_Z : x ∈ TFrame.ComplexAlgebra.ofSet (T := rel (X := X)) Z ▷
        TFrame.ComplexAlgebra.ofSet {w : X | rel x Z w} :=
      (rel_subset_iff_mem_fullTCondi hZ).mp Set.Subset.rfl
    have hx_Y := hc8 (TFrame.ComplexAlgebra.ofSet Y) (TFrame.ComplexAlgebra.ofSet Z)
      (TFrame.ComplexAlgebra.ofSet {w : X | rel x Z w}) ⟨hx_top, hx_Z⟩
    exact hx_Y Y (fun _ hw ↦ hw) y hxy
  · rcases hx with ⟨hx_top, hx_bc⟩
    intro Y hYa y hxy
    have hY : IsClosed Y := mid_isClosed hxy
    have hZ₀ : IsClosed ({w : X | rel x Set.univ w} ∩ Y) :=
      (t1_closed_section x isClosed_univ).inter hY
    have hxy_Z₀ : rel x ({w : X | rel x Set.univ w} ∩ Y) y :=
      hrel x y Y ({w : X | rel x Set.univ w} ∩ Y) hY hZ₀ hxy Set.Subset.rfl
    have hZ₀_sub : ∀ w ∈ {w : X | rel x Set.univ w} ∩ Y, w ∈ b := by
      rintro w ⟨hw_univ, hwY⟩
      have hwab : w ∈ aᶜ ⊔ b := hx_top Set.univ (fun _ _ ↦ trivial) w hw_univ
      exact hwab.resolve_left fun hwna ↦ hwna (hYa hwY)
    exact hx_bc ({w : X | rel x Set.univ w} ∩ Y) hZ₀_sub y hxy_Z₀

end ComplexAlgebraCorrespondences

end ConditionalSpace

/-! ### Conservative $\pi$-canonicity of subvariety axioms and canonical extensions -/

namespace ConditionalAlgebra

section CanonicalAxiomPreservation

variable {A : Type*} [ConditionalAlgebra A]

/-- Conservative preservation of `∀ a, ⊥ ▷ a = ⊤` under `ConditionalAlgebra.Em`. -/
theorem em_bot_condi_eq_top_iff :
    (∀ a : Em A, (⊥ : Em A) ▷ a = ⊤) ↔ ∀ a : A, (⊥ : A) ▷ a = ⊤ :=
  (ConditionalSpace.complexAlgebra_bot_condi_eq_top_iff (X := StoneSpectrum A)).trans
    bot_condi_eq_top_iff_not_ultrafilterRel_empty.symm

/-- Conservative preservation of `∀ a b c, (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c` under
`ConditionalAlgebra.Em`. -/
theorem em_inf_condi_le_sup_condi_iff :
    (∀ a b c : Em A, (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c) ↔
      ∀ a b c : A, (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c :=
  (ConditionalSpace.complexAlgebra_inf_condi_le_sup_condi_iff (X := StoneSpectrum A)).trans
    inf_condi_le_sup_condi_iff_ultrafilterRel_singleton.symm

/-- Conservative preservation of positive conditional introspection
`∀ a b c, a ▷ b ≤ c ▷ (a ▷ b)` under `ConditionalAlgebra.Em`. -/
theorem em_condi_le_condi_self_iff :
    (∀ a b c : Em A, a ▷ b ≤ c ▷ (a ▷ b)) ↔ ∀ a b c : A, a ▷ b ≤ c ▷ (a ▷ b) :=
  (ConditionalSpace.complexAlgebra_condi_le_condi_self_iff (X := StoneSpectrum A)).trans
    condi_le_condi_self_iff_ultrafilterRel.symm

/-- Conservative preservation of conditional detachment `∀ a b, a ⊓ (a ▷ b) ≤ b` under
`ConditionalAlgebra.Em`. -/
theorem em_inf_condi_le_iff :
    (∀ a b : Em A, a ⊓ (a ▷ b) ≤ b) ↔ ∀ a b : A, a ⊓ (a ▷ b) ≤ b :=
  (ConditionalSpace.complexAlgebra_inf_condi_le_iff (X := StoneSpectrum A)).trans
    inf_condi_le_iff_ultrafilterRel.symm

/-- Conservative preservation of contraposition `∀ a b, a ▷ b ≤ bᶜ ▷ aᶜ` under
`ConditionalAlgebra.Em`. -/
theorem em_condi_le_compl_condi_compl_iff :
    (∀ a b : Em A, a ▷ b ≤ bᶜ ▷ aᶜ) ↔ ∀ a b : A, a ▷ b ≤ bᶜ ▷ aᶜ :=
  (ConditionalSpace.complexAlgebra_condi_le_compl_condi_compl_iff (X := StoneSpectrum A)).trans
    condi_le_compl_condi_compl_iff_ultrafilterRel.symm

/-- Conservative preservation of negative conditional introspection
`∀ a b c, (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ` under `ConditionalAlgebra.Em`. -/
theorem em_compl_condi_le_condi_compl_condi_iff :
    (∀ a b c : Em A, (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ) ↔
      ∀ a b c : A, (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ :=
  (ConditionalSpace.complexAlgebra_compl_condi_le_condi_compl_condi_iff
    (X := StoneSpectrum A)).trans compl_condi_le_condi_compl_condi_iff_ultrafilterRel.symm

/-- Conservative preservation of strict-implication transitivity
`∀ a b c, (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c` under `ConditionalAlgebra.Em`. -/
theorem em_top_condi_compl_sup_inf_condi_le_iff :
    (∀ a b c : Em A, (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c) ↔
      ∀ a b c : A, (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c :=
  (ConditionalSpace.complexAlgebra_top_condi_compl_sup_inf_condi_le_iff
    (X := StoneSpectrum A)).trans top_condi_compl_sup_inf_condi_le_iff_ultrafilterRel.symm

end CanonicalAxiomPreservation

end ConditionalAlgebra

namespace CondEquation

/-- Syntactic equation `⊥ ▷ x₀ ≈ ⊤` expressing vacuous truth at bottom antecedent. -/
def botCondiEq : CondEquation Unit :=
  { lhs := .condi .bot (.var ()), rhs := .top }

/-- Semantic characterization of `CondEquation.botCondiEq`. -/
@[simp, grind =]
theorem validIn_botCondiEq_iff {A : Type*} [ConditionalAlgebra A] :
    botCondiEq.ValidIn A ↔ ∀ a : A, (⊥ : A) ▷ a = ⊤ :=
  ⟨fun h a ↦ h fun _ ↦ a, fun h val ↦ h (val ())⟩

/-- The equation `CondEquation.botCondiEq` (`⊥ ▷ a = ⊤`) is $\pi$-canonical. -/
theorem isPiCanonical_botCondiEq.{u} : IsPiCanonical.{u} botCondiEq :=
  fun _ _ h ↦ validIn_botCondiEq_iff.mpr
    (ConditionalAlgebra.em_bot_condi_eq_top_iff.mpr (validIn_botCondiEq_iff.mp h))

/-- Syntactic inequality equation `(x₀ ▷ x₂) ⊓ (x₁ ▷ x₂) ≤ (x₀ ⊔ x₁) ▷ x₂`. -/
def infCondiLeSupCondiEq : CondEquation (Fin 3) :=
  leEq (.inf (.condi (.var 0) (.var 2)) (.condi (.var 1) (.var 2)))
    (.condi (.sup (.var 0) (.var 1)) (.var 2))

/-- Semantic characterization of `CondEquation.infCondiLeSupCondiEq`. -/
@[simp, grind =]
theorem validIn_infCondiLeSupCondiEq_iff {A : Type*} [ConditionalAlgebra A] :
    infCondiLeSupCondiEq.ValidIn A ↔ ∀ a b c : A, (a ▷ c) ⊓ (b ▷ c) ≤ (a ⊔ b) ▷ c := by
  rw [infCondiLeSupCondiEq, validIn_leEq_iff]
  refine ⟨fun h a b c ↦ ?_, fun h val ↦ h (val 0) (val 1) (val 2)⟩
  exact h fun i ↦ if i = 0 then a else if i = 1 then b else c

/-- The equation `CondEquation.infCondiLeSupCondiEq` is $\pi$-canonical. -/
theorem isPiCanonical_infCondiLeSupCondiEq.{u} : IsPiCanonical.{u} infCondiLeSupCondiEq :=
  fun _ _ h ↦ validIn_infCondiLeSupCondiEq_iff.mpr
    (ConditionalAlgebra.em_inf_condi_le_sup_condi_iff.mpr (validIn_infCondiLeSupCondiEq_iff.mp h))

/-- Syntactic inequality equation `x₀ ▷ x₁ ≤ x₂ ▷ (x₀ ▷ x₁)` for positive introspection. -/
def posIntrospectionEq : CondEquation (Fin 3) :=
  leEq (.condi (.var 0) (.var 1)) (.condi (.var 2) (.condi (.var 0) (.var 1)))

/-- Semantic characterization of `CondEquation.posIntrospectionEq`. -/
@[simp, grind =]
theorem validIn_posIntrospectionEq_iff {A : Type*} [ConditionalAlgebra A] :
    posIntrospectionEq.ValidIn A ↔ ∀ a b c : A, a ▷ b ≤ c ▷ (a ▷ b) := by
  rw [posIntrospectionEq, validIn_leEq_iff]
  refine ⟨fun h a b c ↦ ?_, fun h val ↦ h (val 0) (val 1) (val 2)⟩
  exact h fun i ↦ if i = 0 then a else if i = 1 then b else c

/-- The equation `CondEquation.posIntrospectionEq` is $\pi$-canonical. -/
theorem isPiCanonical_posIntrospectionEq.{u} : IsPiCanonical.{u} posIntrospectionEq :=
  fun _ _ h ↦ validIn_posIntrospectionEq_iff.mpr
    (ConditionalAlgebra.em_condi_le_condi_self_iff.mpr (validIn_posIntrospectionEq_iff.mp h))

/-- Syntactic inequality equation `x₀ ⊓ (x₀ ▷ x₁) ≤ x₁` for conditional detachment. -/
def detachmentEq : CondEquation (Fin 2) :=
  leEq (.inf (.var 0) (.condi (.var 0) (.var 1))) (.var 1)

/-- Semantic characterization of `CondEquation.detachmentEq`. -/
@[simp, grind =]
theorem validIn_detachmentEq_iff {A : Type*} [ConditionalAlgebra A] :
    detachmentEq.ValidIn A ↔ ∀ a b : A, a ⊓ (a ▷ b) ≤ b := by
  rw [detachmentEq, validIn_leEq_iff]
  refine ⟨fun h a b ↦ ?_, fun h val ↦ h (val 0) (val 1)⟩
  exact h fun i ↦ if i = 0 then a else b

/-- The equation `CondEquation.detachmentEq` is $\pi$-canonical. -/
theorem isPiCanonical_detachmentEq.{u} : IsPiCanonical.{u} detachmentEq :=
  fun _ _ h ↦ validIn_detachmentEq_iff.mpr
    (ConditionalAlgebra.em_inf_condi_le_iff.mpr (validIn_detachmentEq_iff.mp h))

/-- Syntactic inequality equation `x₀ ▷ x₁ ≤ x₁ᶜ ▷ x₀ᶜ` for contraposition. -/
def contrapositionEq : CondEquation (Fin 2) :=
  leEq (.condi (.var 0) (.var 1)) (.condi (.compl (.var 1)) (.compl (.var 0)))

/-- Semantic characterization of `CondEquation.contrapositionEq`. -/
@[simp, grind =]
theorem validIn_contrapositionEq_iff {A : Type*} [ConditionalAlgebra A] :
    contrapositionEq.ValidIn A ↔ ∀ a b : A, a ▷ b ≤ bᶜ ▷ aᶜ := by
  rw [contrapositionEq, validIn_leEq_iff]
  refine ⟨fun h a b ↦ ?_, fun h val ↦ h (val 0) (val 1)⟩
  exact h fun i ↦ if i = 0 then a else b

/-- The equation `CondEquation.contrapositionEq` is $\pi$-canonical. -/
theorem isPiCanonical_contrapositionEq.{u} : IsPiCanonical.{u} contrapositionEq :=
  fun _ _ h ↦ validIn_contrapositionEq_iff.mpr
    (ConditionalAlgebra.em_condi_le_compl_condi_compl_iff.mpr
      (validIn_contrapositionEq_iff.mp h))

/-- Syntactic inequality equation `(x₀ ▷ x₁)ᶜ ≤ x₂ ▷ (x₀ ▷ x₁)ᶜ` for negative introspection. -/
def negIntrospectionEq : CondEquation (Fin 3) :=
  leEq (.compl (.condi (.var 0) (.var 1))) (.condi (.var 2) (.compl (.condi (.var 0) (.var 1))))

/-- Semantic characterization of `CondEquation.negIntrospectionEq`. -/
@[simp, grind =]
theorem validIn_negIntrospectionEq_iff {A : Type*} [ConditionalAlgebra A] :
    negIntrospectionEq.ValidIn A ↔ ∀ a b c : A, (a ▷ b)ᶜ ≤ c ▷ (a ▷ b)ᶜ := by
  rw [negIntrospectionEq, validIn_leEq_iff]
  refine ⟨fun h a b c ↦ ?_, fun h val ↦ h (val 0) (val 1) (val 2)⟩
  exact h fun i ↦ if i = 0 then a else if i = 1 then b else c

/-- The equation `CondEquation.negIntrospectionEq` is $\pi$-canonical. -/
theorem isPiCanonical_negIntrospectionEq.{u} : IsPiCanonical.{u} negIntrospectionEq :=
  fun _ _ h ↦ validIn_negIntrospectionEq_iff.mpr
    (ConditionalAlgebra.em_compl_condi_le_condi_compl_condi_iff.mpr
      (validIn_negIntrospectionEq_iff.mp h))

/-- Syntactic inequality equation `(⊤ ▷ (x₀ᶜ ⊔ x₁)) ⊓ (x₁ ▷ x₂) ≤ x₀ ▷ x₂` for strict-implication
transitivity. -/
def strictTransitivityEq : CondEquation (Fin 3) :=
  leEq (.inf (.condi .top (.sup (.compl (.var 0)) (.var 1))) (.condi (.var 1) (.var 2)))
    (.condi (.var 0) (.var 2))

/-- Semantic characterization of `CondEquation.strictTransitivityEq`. -/
@[simp, grind =]
theorem validIn_strictTransitivityEq_iff {A : Type*} [ConditionalAlgebra A] :
    strictTransitivityEq.ValidIn A ↔ ∀ a b c : A, (⊤ ▷ (aᶜ ⊔ b)) ⊓ (b ▷ c) ≤ a ▷ c := by
  rw [strictTransitivityEq, validIn_leEq_iff]
  refine ⟨fun h a b c ↦ ?_, fun h val ↦ h (val 0) (val 1) (val 2)⟩
  exact h fun i ↦ if i = 0 then a else if i = 1 then b else c

/-- The equation `CondEquation.strictTransitivityEq` is $\pi$-canonical. -/
theorem isPiCanonical_strictTransitivityEq.{u} : IsPiCanonical.{u} strictTransitivityEq :=
  fun _ _ h ↦ validIn_strictTransitivityEq_iff.mpr
    (ConditionalAlgebra.em_top_condi_compl_sup_inf_condi_le_iff.mpr
      (validIn_strictTransitivityEq_iff.mp h))

end CondEquation

/-! ### Closure of subvarieties under canonical extensions -/

namespace ConditionalAlgebra

/-- The variety $\mathsf{PSB}$ of pseudo-subordination algebras is closed under canonical
extensions `ConditionalAlgebra.Em`. -/
instance instIsPseudoSubordinationAlgebraEm {A : Type*} [ConditionalAlgebra A]
    [IsPseudoSubordinationAlgebra A] : IsPseudoSubordinationAlgebra (Em A) where
  bot_condi := em_bot_condi_eq_top_iff.mpr IsPseudoSubordinationAlgebra.bot_condi
  inf_condi_le_sup_condi :=
    em_inf_condi_le_sup_condi_iff.mpr IsPseudoSubordinationAlgebra.inf_condi_le_sup_condi

/-- Conservative characterization of $\mathsf{PSB}$ under `ConditionalAlgebra.Em`:
`Em A` is a pseudo-subordination algebra if and only if `A` is. -/
theorem isPseudoSubordinationAlgebra_em_iff (A : Type*) [ConditionalAlgebra A] :
    IsPseudoSubordinationAlgebra (Em A) ↔ IsPseudoSubordinationAlgebra A :=
  ⟨fun h ↦
    { bot_condi := em_bot_condi_eq_top_iff.mp h.bot_condi
      inf_condi_le_sup_condi := em_inf_condi_le_sup_condi_iff.mp h.inf_condi_le_sup_condi },
    fun _ ↦ inferInstance⟩

/-- The variety $\mathsf{PsC}$ of pseudo-contact algebras is closed under canonical extensions
`ConditionalAlgebra.Em`. -/
instance instIsPseudoContactAlgebraEm {A : Type*} [ConditionalAlgebra A]
    [IsPseudoContactAlgebra A] : IsPseudoContactAlgebra (Em A) where
  inf_condi_le := em_inf_condi_le_iff.mpr IsPseudoContactAlgebra.inf_condi_le
  condi_le_compl_condi_compl :=
    em_condi_le_compl_condi_compl_iff.mpr IsPseudoContactAlgebra.condi_le_compl_condi_compl

/-- Conservative characterization of $\mathsf{PsC}$ under `ConditionalAlgebra.Em`:
`Em A` is a pseudo-contact algebra if and only if `A` is. -/
theorem isPseudoContactAlgebra_em_iff (A : Type*) [ConditionalAlgebra A] :
    IsPseudoContactAlgebra (Em A) ↔ IsPseudoContactAlgebra A :=
  ⟨fun h ↦
    { toIsPseudoSubordinationAlgebra :=
        (isPseudoSubordinationAlgebra_em_iff A).mp h.toIsPseudoSubordinationAlgebra
      inf_condi_le := em_inf_condi_le_iff.mp h.inf_condi_le
      condi_le_compl_condi_compl :=
        em_condi_le_compl_condi_compl_iff.mp h.condi_le_compl_condi_compl },
    fun _ ↦ inferInstance⟩

/-- The variety $\mathsf{SIA}$ of strict-implication algebras is closed under canonical extensions
`ConditionalAlgebra.Em`. -/
instance instIsStrictImplicationAlgebraEm {A : Type*} [ConditionalAlgebra A]
    [IsStrictImplicationAlgebra A] : IsStrictImplicationAlgebra (Em A) where
  condi_le_condi_self :=
    em_condi_le_condi_self_iff.mpr IsStrictImplicationAlgebra.condi_le_condi_self
  inf_condi_le := em_inf_condi_le_iff.mpr IsStrictImplicationAlgebra.inf_condi_le
  compl_condi_le_condi_compl_condi :=
    em_compl_condi_le_condi_compl_condi_iff.mpr
      IsStrictImplicationAlgebra.compl_condi_le_condi_compl_condi
  top_condi_compl_sup_inf_condi_le :=
    em_top_condi_compl_sup_inf_condi_le_iff.mpr
      IsStrictImplicationAlgebra.top_condi_compl_sup_inf_condi_le

/-- Conservative characterization of $\mathsf{SIA}$ under `ConditionalAlgebra.Em`:
`Em A` is a strict-implication algebra if and only if `A` is. -/
theorem isStrictImplicationAlgebra_em_iff (A : Type*) [ConditionalAlgebra A] :
    IsStrictImplicationAlgebra (Em A) ↔ IsStrictImplicationAlgebra A :=
  ⟨fun h ↦
    { toIsPseudoSubordinationAlgebra :=
        (isPseudoSubordinationAlgebra_em_iff A).mp h.toIsPseudoSubordinationAlgebra
      condi_le_condi_self := em_condi_le_condi_self_iff.mp h.condi_le_condi_self
      inf_condi_le := em_inf_condi_le_iff.mp h.inf_condi_le
      compl_condi_le_condi_compl_condi :=
        em_compl_condi_le_condi_compl_condi_iff.mp h.compl_condi_le_condi_compl_condi
      top_condi_compl_sup_inf_condi_le :=
        em_top_condi_compl_sup_inf_condi_le_iff.mp h.top_condi_compl_sup_inf_condi_le },
    fun _ ↦ inferInstance⟩

/-- The variety $\mathsf{S^2IA}$ of symmetric strict-implication algebras is closed under canonical
extensions `ConditionalAlgebra.Em`. -/
instance instIsSymmStrictImplicationAlgebraEm {A : Type*} [ConditionalAlgebra A]
    [IsSymmStrictImplicationAlgebra A] : IsSymmStrictImplicationAlgebra (Em A) where
  condi_le_condi_self :=
    em_condi_le_condi_self_iff.mpr IsSymmStrictImplicationAlgebra.condi_le_condi_self
  inf_condi_le := em_inf_condi_le_iff.mpr IsSymmStrictImplicationAlgebra.inf_condi_le
  condi_le_compl_condi_compl :=
    em_condi_le_compl_condi_compl_iff.mpr IsSymmStrictImplicationAlgebra.condi_le_compl_condi_compl
  compl_condi_le_condi_compl_condi :=
    em_compl_condi_le_condi_compl_condi_iff.mpr
      IsSymmStrictImplicationAlgebra.compl_condi_le_condi_compl_condi

/-- Conservative characterization of $\mathsf{S^2IA}$ under `ConditionalAlgebra.Em`:
`Em A` is a symmetric strict-implication algebra if and only if `A` is. -/
theorem isSymmStrictImplicationAlgebra_em_iff (A : Type*) [ConditionalAlgebra A] :
    IsSymmStrictImplicationAlgebra (Em A) ↔ IsSymmStrictImplicationAlgebra A := by
  rw [isSymmStrictImplicationAlgebra_iff, isSymmStrictImplicationAlgebra_iff,
    isStrictImplicationAlgebra_em_iff, isPseudoContactAlgebra_em_iff]

end ConditionalAlgebra

/-- Non-degenerate canonical-extension witness across all four subvarieties:
`ConditionalAlgebra.Em` preserves nontriviality and strictly separates $\mathsf{PSB}$,
$\mathsf{SIA}$, $\mathsf{PsC}$, and $\mathsf{S^2IA}$ on `PsbOnlyAlgebra`, `SiaNotPsCAlgebra`,
`PsCNotSiaAlgebra`, and `SymmSiaAlgebra`. -/
theorem canonicalExtension_subvarieties_witness :
    Nontrivial (ConditionalAlgebra.Em SymmSiaAlgebra) ∧
      IsSymmStrictImplicationAlgebra (ConditionalAlgebra.Em SymmSiaAlgebra) ∧
      (IsStrictImplicationAlgebra (ConditionalAlgebra.Em SiaNotPsCAlgebra) ∧
        ¬ IsPseudoContactAlgebra (ConditionalAlgebra.Em SiaNotPsCAlgebra)) ∧
      (IsPseudoContactAlgebra (ConditionalAlgebra.Em PsCNotSiaAlgebra) ∧
        ¬ IsStrictImplicationAlgebra (ConditionalAlgebra.Em PsCNotSiaAlgebra)) ∧
      (IsPseudoSubordinationAlgebra (ConditionalAlgebra.Em PsbOnlyAlgebra) ∧
        ¬ IsStrictImplicationAlgebra (ConditionalAlgebra.Em PsbOnlyAlgebra) ∧
        ¬ IsPseudoContactAlgebra (ConditionalAlgebra.Em PsbOnlyAlgebra)) :=
  ⟨ConditionalAlgebra.stoneCondHom_injective.nontrivial,
    inferInstance,
    ⟨inferInstance, mt (ConditionalAlgebra.isPseudoContactAlgebra_em_iff _).mp
      not_isPseudoContactAlgebra_siaNotPsC⟩,
    ⟨inferInstance, mt (ConditionalAlgebra.isStrictImplicationAlgebra_em_iff _).mp
      not_isStrictImplicationAlgebra_pscNotSia⟩,
    ⟨inferInstance,
      mt (ConditionalAlgebra.isStrictImplicationAlgebra_em_iff _).mp psbOnlyAlgebra_separation.2.1,
      mt (ConditionalAlgebra.isPseudoContactAlgebra_em_iff _).mp psbOnlyAlgebra_separation.2.2⟩⟩

end Papers.arxiv_2404_13480
