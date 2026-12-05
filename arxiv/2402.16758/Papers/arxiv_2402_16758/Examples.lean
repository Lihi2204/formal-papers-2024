module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Globalization of Partial Actions of Ordered Groupoids on Rings",
   arXiv:2402.16758, https://arxiv.org/abs/2402.16758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16758.MinimalGlobalization

/-!
# Concrete Examples of Restrictions, Non-Standard Restrictions, and Globalizations

Formalizes the four concrete algebraic examples in Sections 3 and 4 of Lautenschlaeger and
Tamusiunas (`arXiv:2402.16758`):
- **Standard restriction on the 5-element ordered groupoid** (`Ex1Groupoid`, `ex1PG`,
  `ex1GlobalAction`, `ex1RestrictedAction`, `ex1Restricted_equiv_standardRestriction`):
  $\mathcal{G} = \{s, s^{-1}, r(s), d(s), e\}$ acting globally on $B = R e_1 \oplus R e_2 \oplus
  R e_3$ and its standard restriction $\alpha$ to $A = R e_2 \oplus R e_3$.
- **Non-standard restriction on the 4-element ordered groupoid** (`Ex2Groupoid`, `ex2PG`,
  `ex2Action`, `ex2Action_isUnital`, `ex2Action_admits_globalization`, `ex2Action_not_isStrong`):
  unital partial ordered action on $A = R e_1 \oplus R e_2 \oplus R e_3 \oplus R e_4$ that admits
  an ordered globalization yet is not strong when $R$ is nontrivial (hence cannot arise directly
  as a `standardRestriction`, which is always strong by `isStrong_standardRestriction`).
- **Non-uniqueness of non-minimal globalizations** (`ex1IsGlobalization_original`,
  `ex1_not_poActionEquiv_canonical_of_isDomain`): both `ex1GlobalAction R` and
  `canonicalGlobalization` are globalizations of `ex1RestrictedAction R`, yet over any integral
  domain $R$ they are not `POActionEquiv` because $B'_{r(s)} \cong R^3$ contains three nonzero
  pairwise orthogonal idempotents whereas $B_{r(s)} \cong R^2$ does not.
- **Minimal globalization on the 5-element ordered groupoid** (`ex1_minDomSet_eq_univ`,
  `ex1_minAmbientCarrier_eq_top`, `ex1IsMinimalGlobalization_original`,
  `ex1FuncMinimalGlobalization`, `ex1IsMinimalGlobalization_func`,
  `ex1FuncMinimalGlobalization_equiv`): $\mathcal{E}_g = \mathcal{G}$ and $F_g =
  \mathcal{F}(\mathcal{G}, A)$ for all $g \in \mathcal{G}$, the pseudoproduct function-ring
  construction yields a minimal globalization $\beta'$, and $\beta' \simeq \beta$.

## Main declarations
- `Papers.arxiv_2402_16758.Ex1Groupoid`, `Papers.arxiv_2402_16758.ex1GlobalAction`,
  `Papers.arxiv_2402_16758.ex1RestrictedAction`,
  `Papers.arxiv_2402_16758.ex1Restricted_equiv_standardRestriction`
- `Papers.arxiv_2402_16758.Ex2Groupoid`, `Papers.arxiv_2402_16758.ex2Action`,
  `Papers.arxiv_2402_16758.ex2Action_isUnital`,
  `Papers.arxiv_2402_16758.ex2Action_not_isStrong`
- `Papers.arxiv_2402_16758.ex1IsGlobalization_original`,
  `Papers.arxiv_2402_16758.ex1_not_poActionEquiv_canonical_of_isDomain`
- `Papers.arxiv_2402_16758.ex1_minDomSet_eq_univ`,
  `Papers.arxiv_2402_16758.ex1IsMinimalGlobalization_original`,
  `Papers.arxiv_2402_16758.ex1FuncMinimalGlobalization`,
  `Papers.arxiv_2402_16758.ex1IsMinimalGlobalization_func`,
  `Papers.arxiv_2402_16758.ex1FuncMinimalGlobalization_equiv`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Section 3, Example 3.1 (`\label{exe1glob}`, lines 169–179): `Ex1Groupoid`, `ex1PG`,
    `ex1GlobalAction`, `ex1RestrictedAction`, `ex1Restricted_equiv_standardRestriction`.
  - Section 3, Example 3.4 (`\label{exe2glob}`, lines 203–217): `Ex2Groupoid`, `ex2PG`,
    `ex2Action`, `ex2Action_isUnital`, `ex2Action_admits_globalization`,
    `ex2Action_not_isStrong`.
  - Section 3, Example 3.8 (`\label{exsemunicidade}`, lines 386–410):
    `ex1IsGlobalization_original`, `ex1_not_poActionEquiv_canonical_of_isDomain`.
  - Section 4, Example 4.8 (`\label{exeglobmin}`, lines 668–674): `ex1_minDomSet_eq_univ`,
    `ex1_minAmbientCarrier_eq_top`, `ex1IsMinimalGlobalization_original`,
    `ex1FuncMinimalGlobalization`, `ex1IsMinimalGlobalization_func`,
    `ex1FuncMinimalGlobalization_equiv`.

## Formalization Notes
- In Example 3.8 (`\label{exsemunicidade}`, `main.tex:407–409`), line 407 writes a 6-tuple in
  $B'_{s^{-1}}$ and $f e_3$ instead of $f e_2$ in $B'$, and line 409 concludes $R^2 \not\simeq R^3$
  without excluding commutative rings such as $\mathbb{Z}^\mathbb{N}$ where $R^2 \simeq+* R^3$. We
  establish `ex1_not_poActionEquiv_canonical_of_isDomain` for every integral domain
  `[CommRing R] [IsDomain R]`.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory CategoryTheory.PartialGroupoid

universe u

/-! ### 1. Five-Element Ordered Groupoid and Standard Restriction -/

/-- Carrier of the 5-element ordered groupoid $\mathcal{G} = \{s, s^{-1}, r(s), d(s), e\}$. -/
inductive Ex1Groupoid : Type
  | s | sinv | rs | ds | e
  deriving DecidableEq

/-- `Fintype` instance on `Ex1Groupoid`. -/
instance instFintypeEx1Groupoid : Fintype Ex1Groupoid :=
  ⟨{.s, .sinv, .rs, .ds, .e}, fun x ↦ by cases x <;> simp⟩

/-- Partial-order relation on `Ex1Groupoid` with bottom identity `e`. -/
@[expose] def ex1LE : Ex1Groupoid → Ex1Groupoid → Prop
  | .e, _ => True
  | .s, .s => True
  | .sinv, .sinv => True
  | .rs, .rs => True
  | .ds, .ds => True
  | _, _ => False

/-- Partial order on `Ex1Groupoid` with bottom identity `e`. -/
instance instPartialOrderEx1Groupoid : PartialOrder Ex1Groupoid where
  le := ex1LE
  le_refl x := by cases x <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba

private lemma ex1_le_iff (a b : Ex1Groupoid) : a ≤ b ↔ ex1LE a b := Iff.rfl

private def ex1Mul? : Ex1Groupoid → Ex1Groupoid → Option Ex1Groupoid
  | .e, .e => some .e
  | .rs, .rs => some .rs
  | .rs, .s => some .s
  | .ds, .ds => some .ds
  | .ds, .sinv => some .sinv
  | .s, .ds => some .s
  | .s, .sinv => some .rs
  | .sinv, .rs => some .sinv
  | .sinv, .s => some .ds
  | _, _ => none

private def ex1InvFun : Ex1Groupoid → Ex1Groupoid
  | .s => .sinv
  | .sinv => .s
  | .rs => .rs
  | .ds => .ds
  | .e => .e

private def ex1DomFun : Ex1Groupoid → Ex1Groupoid
  | .s => .ds
  | .sinv => .rs
  | .rs => .rs
  | .ds => .ds
  | .e => .e

private def ex1RanFun : Ex1Groupoid → Ex1Groupoid
  | .s => .rs
  | .sinv => .ds
  | .rs => .rs
  | .ds => .ds
  | .e => .e

private lemma isPartialIdentity_ex1 :
    ∀ x ∈ ({.rs, .ds, .e} : Set Ex1Groupoid), IsPartialIdentity ex1Mul? x := by
  intro x hx
  rcases hx with rfl | rfl | rfl <;>
    exact ⟨fun g hg ↦ by cases g <;> first | rfl | simp [ex1Mul?] at hg,
           fun g hg ↦ by cases g <;> first | rfl | simp [ex1Mul?] at hg⟩

/-- Partial groupoid structure on `Ex1Groupoid`. -/
def ex1PG : PartialGroupoid Ex1Groupoid where
  mul? := ex1Mul?
  mul?_assoc g h l := by cases g <;> cases h <;> cases l <;> rfl
  comp_assoc_iff g h l := by cases g <;> cases h <;> cases l <;> decide
  exists_left_right_id g := by
    refine ⟨⟨ex1RanFun g, ?_, ?_⟩, ⟨ex1DomFun g, ?_, ?_⟩⟩
    · cases g <;> exact isPartialIdentity_ex1 _ (by simp [ex1RanFun])
    · cases g <;> rfl
    · cases g <;> exact isPartialIdentity_ex1 _ (by simp [ex1DomFun])
    · cases g <;> rfl
  exists_inv g := by
    refine ⟨ex1InvFun g, ⟨ex1DomFun g, ?_, ?_⟩, ⟨ex1RanFun g, ?_, ?_⟩⟩
    · cases g <;> exact isPartialIdentity_ex1 _ (by simp [ex1DomFun])
    · cases g <;> rfl
    · cases g <;> exact isPartialIdentity_ex1 _ (by simp [ex1RanFun])
    · cases g <;> rfl

lemma ex1PG_isIdentity_iff (g : Ex1Groupoid) :
    ex1PG.IsIdentity g ↔ g = .rs ∨ g = .ds ∨ g = .e := by
  constructor
  · intro hg
    cases g with
    | rs => exact Or.inl rfl
    | ds => exact Or.inr (Or.inl rfl)
    | e => exact Or.inr (Or.inr rfl)
    | s =>
      have h := hg.1 .sinv (by simp [ex1PG, ex1Mul?])
      simp [ex1PG, ex1Mul?] at h
    | sinv =>
      have h := hg.1 .s (by simp [ex1PG, ex1Mul?])
      simp [ex1PG, ex1Mul?] at h
  · exact isPartialIdentity_ex1 g

private lemma ex1PG_dom (g : Ex1Groupoid) : ex1PG.dom g = ex1DomFun g := by
  symm; refine ex1PG.dom_unique
    (by cases g <;> exact isPartialIdentity_ex1 _ (by simp [ex1DomFun])) ?_
  rw [PartialGroupoid.comp_iff_isSome]; cases g <;> rfl

private lemma ex1PG_ran (g : Ex1Groupoid) : ex1PG.ran g = ex1RanFun g := by
  symm; refine ex1PG.ran_unique
    (by cases g <;> exact isPartialIdentity_ex1 _ (by simp [ex1RanFun])) ?_
  rw [PartialGroupoid.comp_iff_isSome]; cases g <;> rfl

private lemma ex1PG_inv (g : Ex1Groupoid) : ex1PG.inv g = ex1InvFun g := by
  symm; refine ex1PG.inv_eq_of_mul?_eq_some_dom ?_
  rw [ex1PG_dom]; cases g <;> rfl

/-- `ex1PG` is an inductive (hence ordered and pseudoassociative) groupoid. -/
theorem ex1PG_isInductive : ex1PG.IsInductiveGroupoid := by
  refine ⟨⟨fun x y hxy ↦ ?_, fun x y u v hxy huv hxu hyv ↦ ?_, fun x u hu hle ↦ ?_⟩,
    fun x y hx hy ↦ ?_⟩
  · rw [ex1PG_inv, ex1PG_inv]
    cases x <;> cases y <;> simp_all [ex1InvFun, ex1_le_iff, ex1LE]
  · have hmul_val : ∀ (a b : Ex1Groupoid) (hab : ex1PG.Comp a b),
        ex1PG.mul a b hab = (ex1Mul? a b).get hab := fun _ _ _ ↦ rfl
    have hle_c : ∀ {a b : Ex1Groupoid}, a ≤ b → a = .e ∨ a = b := by
      intro a b hab
      cases a <;> cases b <;>
        first | exact False.elim hab | exact Or.inl rfl | exact Or.inr rfl
    rcases hle_c hxu with rfl | rfl
    · have hy : y = .e := by
        cases y <;> first | rfl | simp [PartialGroupoid.comp_iff_isSome, ex1PG, ex1Mul?] at hxy
      subst hy; rw [hmul_val]; trivial
    · rcases hle_c hyv with rfl | rfl
      · have hx : x = .e := by
          cases x <;> first | rfl | simp [PartialGroupoid.comp_iff_isSome, ex1PG, ex1Mul?] at hxy
        subst hx; rw [hmul_val]; trivial
      · exact le_rfl
  · rw [ex1PG_dom] at hle
    rcases (ex1PG_isIdentity_iff u).mp hu with rfl | rfl | rfl
    · cases x with
      | sinv =>
        refine ⟨.sinv, ⟨le_rfl, ex1PG_dom .sinv⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex1PG_dom] at hdy; cases y <;> simp_all [ex1DomFun, ex1_le_iff, ex1LE]
      | rs =>
        refine ⟨.rs, ⟨le_rfl, ex1PG_dom .rs⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex1PG_dom] at hdy; cases y <;> simp_all [ex1DomFun, ex1_le_iff, ex1LE]
      | s | ds | e => exact False.elim hle
    · cases x with
      | s =>
        refine ⟨.s, ⟨le_rfl, ex1PG_dom .s⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex1PG_dom] at hdy; cases y <;> simp_all [ex1DomFun, ex1_le_iff, ex1LE]
      | ds =>
        refine ⟨.ds, ⟨le_rfl, ex1PG_dom .ds⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex1PG_dom] at hdy; cases y <;> simp_all [ex1DomFun, ex1_le_iff, ex1LE]
      | sinv | rs | e => exact False.elim hle
    · refine ⟨.e, ⟨trivial, ex1PG_dom .e⟩, fun y ⟨_, hdy⟩ ↦ ?_⟩
      rw [ex1PG_dom] at hdy; cases y <;> simp_all [ex1DomFun]
  · by_cases hxy : x = y
    · subst hxy
      exact ⟨x, hx, le_rfl, le_rfl, fun _ _ h1 _ ↦ h1⟩
    · rcases (ex1PG_isIdentity_iff x).mp hx with rfl | rfl | rfl <;>
      rcases (ex1PG_isIdentity_iff y).mp hy with rfl | rfl | rfl
      all_goals
        first
        | exact False.elim (hxy rfl)
        | (refine ⟨.e, (ex1PG_isIdentity_iff .e).mpr (Or.inr (Or.inr rfl)),
              trivial, trivial, fun z _ h1 h2 ↦ ?_⟩
           cases z <;> simp_all [ex1_le_iff, ex1LE])

section Ex1AndEx2

variable (R : Type u) [CommRing R]

private def ex1GlobalMem : Ex1Groupoid → R × R × R → Prop
  | .ds | .sinv => fun x ↦ x.2.2 = 0
  | .rs | .s => fun x ↦ x.1 = 0
  | .e => fun x ↦ x.1 = 0 ∧ x.2.2 = 0

private def ex1GlobalCarrier (g : Ex1Groupoid) : NonUnitalSubring (R × R × R) where
  carrier := {x | ex1GlobalMem R g x}
  zero_mem' := by cases g <;> simp [ex1GlobalMem]
  add_mem' {x y} hx hy := by
    rcases x with ⟨x₁, x₂, x₃⟩; rcases y with ⟨y₁, y₂, y₃⟩
    cases g <;> simp_all [ex1GlobalMem]
  neg_mem' {x} hx := by
    rcases x with ⟨x₁, x₂, x₃⟩; cases g <;> simp_all [ex1GlobalMem]
  mul_mem' {x y} hx _ := by
    rcases x with ⟨x₁, x₂, x₃⟩; rcases y with ⟨y₁, y₂, y₃⟩
    cases g <;> simp_all [ex1GlobalMem]

@[simp] private lemma mem_ex1GlobalCarrier (g : Ex1Groupoid) (x : R × R × R) :
    x ∈ ex1GlobalCarrier R g ↔ ex1GlobalMem R g x := Iff.rfl

private def ex1GlobalActMap : Ex1Groupoid → (R × R × R) → (R × R × R)
  | .s => fun ⟨a, b, _⟩ ↦ (0, b, a)
  | .sinv => fun ⟨_, b, c⟩ ↦ (c, b, 0)
  | _ => id

/-- Ordered global action $\beta$ of `ex1PG` on $B = R \times R \times R$ ($R e_1 \oplus R e_2
\oplus R e_3$). -/
noncomputable def ex1GlobalAction : PartialOrderedAction ex1PG (R × R × R) where
  carrier := ex1GlobalCarrier R
  act g :=
    { toFun := fun ⟨⟨a, b, c⟩, hx⟩ ↦ ⟨ex1GlobalActMap R g (a, b, c), by
        rw [ex1PG_inv] at hx
        cases g <;> simp_all [ex1InvFun, ex1GlobalMem, ex1GlobalActMap]⟩
      invFun := fun ⟨⟨a, b, c⟩, hx⟩ ↦ ⟨ex1GlobalActMap R (ex1InvFun g) (a, b, c), by
        rw [ex1PG_inv]
        cases g <;> simp_all [ex1InvFun, ex1GlobalMem, ex1GlobalActMap]⟩
      left_inv := fun ⟨⟨a, b, c⟩, hx⟩ ↦ by
        apply Subtype.ext; rw [ex1PG_inv, mem_ex1GlobalCarrier] at hx
        cases g <;> simp_all [ex1InvFun, ex1GlobalMem, ex1GlobalActMap]
      right_inv := fun ⟨⟨a, b, c⟩, hx⟩ ↦ by
        apply Subtype.ext; rw [mem_ex1GlobalCarrier] at hx
        cases g <;> simp_all [ex1InvFun, ex1GlobalMem, ex1GlobalActMap]
      map_mul' := fun ⟨⟨a₁, b₁, c₁⟩, _⟩ ⟨⟨a₂, b₂, c₂⟩, _⟩ ↦ by
        apply Subtype.ext; cases g <;> simp [ex1GlobalActMap]
      map_add' := fun ⟨⟨a₁, b₁, c₁⟩, _⟩ ⟨⟨a₂, b₂, c₂⟩, _⟩ ↦ by
        apply Subtype.ext; cases g <;> simp [ex1GlobalActMap] }
  ran_ideal g := fun ⦃x a⦄ ha ↦ by
    rw [ex1PG_ran] at ha ⊢
    rcases x with ⟨x₁, x₂, x₃⟩; rcases a with ⟨a₁, a₂, a₃⟩
    cases g <;> simp_all [ex1RanFun, ex1GlobalMem]
  le_ran g := fun ⦃a⦄ ha ↦ by
    rw [ex1PG_ran]; rcases a with ⟨a₁, a₂, a₃⟩
    cases g <;> simp_all [ex1RanFun, ex1GlobalMem]
  ideal_ran g := fun ⦃x a⦄ hx ha ↦ by
    clear hx; rcases x with ⟨x₁, x₂, x₃⟩; rcases a with ⟨a₁, a₂, a₃⟩
    cases g <;> simp_all [ex1GlobalMem]
  act_id := fun ⦃u⦄ hu _ ↦ by
    rcases (ex1PG_isIdentity_iff u).mp hu with rfl | rfl | rfl <;> rfl
  iSup_identities := eq_top_iff.mpr fun ⟨a, b, c⟩ _ ↦ by
    have hdecomp : (a, b, c) = (a, b, 0) + (0, 0, c) := by ext <;> simp
    have hle1 : (ex1GlobalCarrier R .ds).toAddSubgroup ≤
        ⨆ (u : Ex1Groupoid) (_ : ex1PG.IsIdentity u), (ex1GlobalCarrier R u).toAddSubgroup :=
      le_iSup₂_of_le Ex1Groupoid.ds ((ex1PG_isIdentity_iff .ds).mpr (Or.inr (Or.inl rfl))) le_rfl
    have hle2 : (ex1GlobalCarrier R .rs).toAddSubgroup ≤
        ⨆ (u : Ex1Groupoid) (_ : ex1PG.IsIdentity u), (ex1GlobalCarrier R u).toAddSubgroup :=
      le_iSup₂_of_le Ex1Groupoid.rs ((ex1PG_isIdentity_iff .rs).mpr (Or.inl rfl)) le_rfl
    rw [hdecomp]
    exact AddSubgroup.add_mem _ (hle1 (rfl : (a, b, (0 : R)).2.2 = 0))
      (hle2 (rfl : ((0 : R), (0 : R), c).1 = 0))
  preimage_subset := fun ⦃g h⦄ hgh ⦃a⦄ ha hact ↦ by
    have hmul_val : ex1PG.mul g h hgh = (ex1Mul? g h).get hgh := rfl
    change ex1GlobalActMap R h a ∈ ex1GlobalCarrier R (ex1PG.inv g) at hact
    rw [hmul_val]; rw [ex1PG_inv] at ha hact ⊢
    rcases a with ⟨a₁, a₂, a₃⟩
    cases g <;> cases h <;>
      first | (simp [PartialGroupoid.comp_iff_isSome, ex1PG, ex1Mul?] at hgh; done) |
        simp_all only [mem_ex1GlobalCarrier, ex1Mul?, Option.get_some, ex1InvFun,
          ex1GlobalMem, ex1GlobalActMap, and_self]
  act_comp := fun ⦃g h⦄ hgh ⦃a⦄ ha hact hgha ↦ by
    have hmul_val : ex1PG.mul g h hgh = (ex1Mul? g h).get hgh := rfl
    change ex1GlobalActMap R g (ex1GlobalActMap R h a) = ex1GlobalActMap R (ex1PG.mul g h hgh) a
    clear hact hgha
    rw [hmul_val]; rw [ex1PG_inv] at ha
    rcases a with ⟨a₁, a₂, a₃⟩
    cases g <;> cases h <;>
      first | (simp [PartialGroupoid.comp_iff_isSome, ex1PG, ex1Mul?] at hgh; done) |
        (simp only [mem_ex1GlobalCarrier, ex1InvFun, ex1GlobalMem] at ha
         simp_all [ex1Mul?, ex1GlobalActMap])
  carrier_mono := fun ⦃g h⦄ hgh ⦃a⦄ ha ↦ by
    rcases a with ⟨a₁, a₂, a₃⟩
    cases g <;> cases h <;>
      first | exact False.elim hgh | simp_all [ex1GlobalMem]
  act_mono := fun ⦃g h⦄ hgh ⦃a⦄ hag hah ↦ by
    change ex1GlobalActMap R g a = ex1GlobalActMap R h a
    clear hah
    rw [ex1PG_inv] at hag
    rcases a with ⟨a₁, a₂, a₃⟩
    cases g <;> cases h <;>
      first | exact False.elim hgh |
        (simp only [mem_ex1GlobalCarrier, ex1InvFun, ex1GlobalMem] at hag
         simp_all [ex1GlobalActMap])

lemma ex1GlobalAction_isGlobal : (ex1GlobalAction R).IsGlobal := fun g ↦ by
  change ex1GlobalCarrier R g = ex1GlobalCarrier R (ex1PG.ran g)
  rw [ex1PG_ran]; cases g <;> rfl

lemma ex1GlobalAction_isUnital : (ex1GlobalAction R).IsUnital := fun g ↦ by
  cases g with
  | ds | sinv =>
    refine ⟨(1, 1, 0), rfl, fun ⟨a, b, c⟩ hc ↦ ?_⟩
    change c = 0 at hc; subst hc
    exact ⟨by ext <;> simp, by ext <;> simp⟩
  | rs | s =>
    refine ⟨(0, 1, 1), rfl, fun ⟨a, b, c⟩ ha ↦ ?_⟩
    change a = 0 at ha; subst ha
    exact ⟨by ext <;> simp, by ext <;> simp⟩
  | e =>
    refine ⟨(0, 1, 0), ⟨rfl, rfl⟩, fun ⟨a, b, c⟩ ⟨ha, hc⟩ ↦ ?_⟩
    change a = 0 at ha; change c = 0 at hc; subst ha; subst hc
    exact ⟨by ext <;> simp, by ext <;> simp⟩

private def ex1RestrMem : Ex1Groupoid → R × R → Prop
  | .rs => fun _ ↦ True
  | _ => fun x ↦ x.2 = 0

private def ex1RestrCarrier (g : Ex1Groupoid) : NonUnitalSubring (R × R) where
  carrier := {x | ex1RestrMem R g x}
  zero_mem' := by cases g <;> simp [ex1RestrMem]
  add_mem' {x y} hx hy := by
    rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
    cases g <;> simp_all [ex1RestrMem]
  neg_mem' {x} hx := by
    rcases x with ⟨x₁, x₂⟩; cases g <;> simp_all [ex1RestrMem]
  mul_mem' {x y} hx _ := by
    rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
    cases g <;> simp_all [ex1RestrMem]

@[simp] private lemma mem_ex1RestrCarrier (g : Ex1Groupoid) (x : R × R) :
    x ∈ ex1RestrCarrier R g ↔ ex1RestrMem R g x := Iff.rfl

/-- Explicit partial ordered action $\alpha$ on $A = R \times R$ ($R e_2 \oplus R e_3$) obtained
by standard restriction of `ex1GlobalAction R`. -/
noncomputable def ex1RestrictedAction : PartialOrderedAction ex1PG (R × R) where
  carrier := ex1RestrCarrier R
  act g :=
    { toFun := fun ⟨⟨a, b⟩, hx⟩ ↦ ⟨(a, b), by
        rw [ex1PG_inv] at hx; cases g <;> simp_all [ex1InvFun, ex1RestrMem]⟩
      invFun := fun ⟨⟨a, b⟩, hx⟩ ↦ ⟨(a, b), by
        rw [ex1PG_inv]; cases g <;> simp_all [ex1InvFun, ex1RestrMem]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  ran_ideal g := fun ⦃x a⦄ ha ↦ by
    rw [ex1PG_ran] at ha ⊢; rcases x with ⟨x₁, x₂⟩; rcases a with ⟨a₁, a₂⟩
    cases g <;> simp_all [ex1RanFun, ex1RestrMem]
  le_ran g := fun ⦃a⦄ ha ↦ by
    rw [ex1PG_ran]; rcases a with ⟨a₁, a₂⟩
    cases g <;> simp_all [ex1RanFun, ex1RestrMem]
  ideal_ran g := fun ⦃x a⦄ hx ha ↦ by
    clear hx; rcases x with ⟨x₁, x₂⟩; rcases a with ⟨a₁, a₂⟩
    cases g <;> simp_all [ex1RestrMem]
  act_id := fun ⦃_⦄ _ _ ↦ rfl
  iSup_identities := eq_top_iff.mpr
    (le_iSup₂_of_le Ex1Groupoid.rs ((ex1PG_isIdentity_iff .rs).mpr (Or.inl rfl)) le_rfl)
  preimage_subset := fun ⦃g h⦄ hgh ⦃a⦄ ha hact ↦ by
    have hmul_val : ex1PG.mul g h hgh = (ex1Mul? g h).get hgh := rfl
    change a ∈ ex1RestrCarrier R (ex1PG.inv g) at hact
    rw [hmul_val]; rw [ex1PG_inv] at ha hact ⊢
    rcases a with ⟨a₁, a₂⟩
    cases g <;> cases h <;>
      first | (simp [PartialGroupoid.comp_iff_isSome, ex1PG, ex1Mul?] at hgh; done) |
        simp_all only [mem_ex1RestrCarrier, ex1Mul?, Option.get_some, ex1InvFun, ex1RestrMem]
  act_comp := fun ⦃_ _⦄ _ ⦃_⦄ _ _ _ ↦ rfl
  carrier_mono := fun ⦃g h⦄ hgh ⦃a⦄ ha ↦ by
    rcases a with ⟨a₁, a₂⟩
    cases g <;> cases h <;>
      first | exact False.elim hgh | simp_all [ex1RestrMem]
  act_mono := fun ⦃_ _⦄ _ ⦃_⦄ _ _ ↦ rfl

lemma ex1RestrictedAction_isUnital : (ex1RestrictedAction R).IsUnital := fun g ↦ by
  cases g with
  | rs => exact ⟨(1, 1), trivial, fun a _ ↦ ⟨one_mul a, mul_one a⟩⟩
  | s | sinv | ds | e =>
    refine ⟨(1, 0), rfl, fun ⟨a, b⟩ hb ↦ ?_⟩
    change b = 0 at hb; subst hb
    exact ⟨by ext <;> simp, by ext <;> simp⟩

/-- Two-sided ideal $A = R e_2 \oplus R e_3 = \{(0, x_2, x_3)\} \trianglelefteq R \times R \times R$
used for the standard restriction of `ex1GlobalAction R`. -/
def ex1Ideal : TwoSidedIdeal (R × R × R) :=
  TwoSidedIdeal.mk' {x : R × R × R | x.1 = 0} rfl
    (fun {x y} hx hy ↦ by change x.1 + y.1 = 0; rw [hx, hy, add_zero])
    (fun {x} hx ↦ by change -x.1 = 0; rw [hx, neg_zero])
    (fun a {x} hx ↦ by change a.1 * x.1 = 0; rw [hx, mul_zero])
    (fun {x} a hx ↦ by change x.1 * a.1 = 0; rw [hx, zero_mul])

lemma ex1Ideal_hasLocalUnits :
    PartialGroupoidAction.HasLocalUnits (idealToSubring (ex1Ideal R)) := by
  have hmem : ∀ x : R × R × R, x ∈ idealToSubring (ex1Ideal R) ↔ x.1 = 0 :=
    fun x ↦ (mem_idealToSubring (ex1Ideal R) x).trans (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x)
  refine ⟨{⟨(0, 1, 1), (hmem _).mpr rfl⟩}, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_singleton_iff] at hu; subst hu
    exact ⟨by apply Subtype.ext; ext <;> simp,
      fun ⟨⟨a₁, a₂, a₃⟩, _⟩ ↦ by apply Subtype.ext; ext <;> simp [mul_comm]⟩
  · rintro ⟨⟨a₁, a₂, a₃⟩, ha⟩
    have ha₁ : a₁ = 0 := (hmem _).mp ha
    subst ha₁
    refine ⟨⟨(0, 1, 1), (hmem _).mpr rfl⟩, rfl, ?_⟩
    apply Subtype.ext; ext <;> simp

/-- `ex1RestrictedAction R` is equivalent to `standardRestriction` of `ex1GlobalAction R` to
`ex1Ideal R`. -/
theorem ex1Restricted_equiv_standardRestriction :
    POActionEquiv (ex1RestrictedAction R)
      (standardRestriction ex1PG_isInductive.toIsOrderedGroupoid (ex1GlobalAction R)
        (ex1GlobalAction_isGlobal R) (ex1Ideal R)) := by
  let hOG := ex1PG_isInductive.toIsOrderedGroupoid
  let std := standardRestriction hOG (ex1GlobalAction R) (ex1GlobalAction_isGlobal R) (ex1Ideal R)
  have hmem : ∀ x : R × R × R, x ∈ ex1Ideal R ↔ x.1 = 0 :=
    fun x ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
  have hrs : ex1PG.IsIdentity .rs := (ex1PG_isIdentity_iff .rs).mpr (Or.inl rfl)
  have hmem_sup : ∀ (a b : R),
      ((0 : R), a, b) ∈ ⨆ e : ex1PG.identities,
        idealToSubring (idealInfCarrier (ex1GlobalAction R) (ex1Ideal R) e) := fun a b ↦
    le_iSup (fun e : ex1PG.identities ↦
      idealToSubring (idealInfCarrier (ex1GlobalAction R) (ex1Ideal R) e)) ⟨.rs, hrs⟩
      ((mem_idealToSubring _ _).mpr
        ((mem_idealInfCarrier _ _ _ _).mpr ⟨(hmem _).mpr rfl, rfl⟩))
  have hx_fst : ∀ x : ↥(⨆ e : ex1PG.identities,
      idealToSubring (idealInfCarrier (ex1GlobalAction R) (ex1Ideal R) e)), x.1.1 = 0 := by
    rintro ⟨x, hx⟩
    have hle : (⨆ e : ex1PG.identities,
        idealToSubring (idealInfCarrier (ex1GlobalAction R) (ex1Ideal R) e)) ≤
        idealToSubring (ex1Ideal R) :=
      iSup_le fun e y hy ↦ (mem_idealToSubring (ex1Ideal R) y).mpr
        (((mem_idealInfCarrier _ _ e y).mp ((mem_idealToSubring _ y).mp hy)).1)
    exact (hmem x).mp ((mem_idealToSubring (ex1Ideal R) x).mp (hle hx))
  let Φ : ∀ (u : Ex1Groupoid), ex1PG.IsIdentity u →
      (ex1RestrictedAction R).carrier u ≃+* std.carrier u :=
    fun u hu ↦
      { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
          ⟨⟨(0, a, b), hmem_sup a b⟩, by
            rw [mem_standardRestriction_carrier]
            change ((0, a, b) ∈ ex1Ideal R ∧ (0, a, b) ∈ ex1GlobalCarrier R (ex1PG.ran u)) ∧
              ∃ (y : R × R × R) (hy : y ∈ ex1Ideal R ∧ y ∈ ex1GlobalCarrier R (ex1PG.dom u)),
                ex1GlobalActMap R u y = (0, a, b)
            rw [ex1PG_ran, ex1PG_dom]
            rcases (ex1PG_isIdentity_iff u).mp hu with rfl | rfl | rfl
            · exact ⟨⟨(hmem _).mpr rfl, rfl⟩, (0, a, b), ⟨(hmem _).mpr rfl, rfl⟩, rfl⟩
            · change b = 0 at hab; subst hab
              exact ⟨⟨(hmem _).mpr rfl, rfl⟩, (0, a, 0), ⟨(hmem _).mpr rfl, rfl⟩, rfl⟩
            · change b = 0 at hab; subst hab
              exact ⟨⟨(hmem _).mpr rfl, ⟨rfl, rfl⟩⟩, (0, a, 0),
                ⟨(hmem _).mpr rfl, ⟨rfl, rfl⟩⟩, rfl⟩⟩
        invFun := fun ⟨⟨⟨x₁, x₂, x₃⟩, _⟩, hxC⟩ ↦
          ⟨(x₂, x₃), by
            have hx_ran : (x₁, x₂, x₃) ∈ ex1GlobalCarrier R (ex1PG.ran u) :=
              ((mem_standardRestriction_carrier hOG (ex1GlobalAction R)
                (ex1GlobalAction_isGlobal R) (ex1Ideal R) u _).mp hxC).1.2
            rw [ex1PG_ran] at hx_ran
            rcases (ex1PG_isIdentity_iff u).mp hu with rfl | rfl | rfl
            · trivial
            · exact hx_ran
            · exact hx_ran.2⟩
        left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ rfl
        right_inv := fun ⟨x, _⟩ ↦ by
          rcases x with ⟨⟨x₁, x₂, x₃⟩, hxS⟩
          have hx₁ : x₁ = 0 := hx_fst ⟨(x₁, x₂, x₃), hxS⟩
          subst hx₁; rfl
        map_mul' := fun _ _ ↦ by apply Subtype.ext; apply Subtype.ext; ext <;> simp
        map_add' := fun _ _ ↦ by apply Subtype.ext; apply Subtype.ext; ext <;> simp }
  refine ⟨Φ, fun g x ↦ ?_, fun g ⟨a₁, a₂⟩ ha hφa ↦ ?_⟩
  · rcases x with ⟨⟨x₁, x₂, x₃⟩, hxS⟩
    have hx₁ : x₁ = 0 := hx_fst ⟨(x₁, x₂, x₃), hxS⟩
    subst hx₁
    constructor
    · intro hx_std
      have hx_std' := (mem_standardRestriction_carrier hOG (ex1GlobalAction R)
        (ex1GlobalAction_isGlobal R) (ex1Ideal R) g _).mp hx_std
      refine ⟨(x₂, x₃), ?_, by apply Subtype.ext; rfl⟩
      have hx_ran : ((0 : R), x₂, x₃) ∈ ex1GlobalCarrier R (ex1PG.ran g) := hx_std'.1.2
      rw [ex1PG_ran] at hx_ran
      cases g with
      | rs => trivial
      | s =>
        obtain ⟨_, ⟨y₁, y₂, y₃⟩, ⟨hyI, hy_dom⟩, hy_eq⟩ := hx_std'
        have hy₁ : y₁ = 0 := (hmem _).mp hyI
        have hy₃ : y₃ = 0 := by
          have hd : (y₁, y₂, y₃) ∈ ex1GlobalCarrier R (ex1PG.dom .s) := hy_dom
          rwa [ex1PG_dom] at hd
        subst hy₁; subst hy₃
        change ((0 : R), y₂, (0 : R)) = (0, x₂, x₃) at hy_eq
        injection hy_eq with _ h23; injection h23 with _ hx₃
        exact hx₃.symm
      | sinv | ds => exact hx_ran
      | e => exact hx_ran.2
    · rintro ⟨⟨b₁, b₂⟩, hb_car, h_eq⟩
      have hval := congrArg (fun z ↦ z.1) h_eq
      dsimp only [Φ] at hval
      injection hval with _ h23
      injection h23 with hb₁_eq hb₂_eq
      subst hb₁_eq; subst hb₂_eq
      rw [mem_standardRestriction_carrier]
      change (((0 : R), b₁, b₂) ∈ ex1Ideal R ∧
        ((0 : R), b₁, b₂) ∈ ex1GlobalCarrier R (ex1PG.ran g)) ∧
        ∃ (y : R × R × R) (hy : y ∈ ex1Ideal R ∧ y ∈ ex1GlobalCarrier R (ex1PG.dom g)),
          ex1GlobalActMap R g y = (0, b₁, b₂)
      rw [ex1PG_ran, ex1PG_dom]
      cases g with
      | rs =>
        exact ⟨⟨(hmem _).mpr rfl, rfl⟩, (0, b₁, b₂), ⟨(hmem _).mpr rfl, rfl⟩, rfl⟩
      | s | sinv | ds =>
        change b₂ = 0 at hb_car; subst hb_car
        exact ⟨⟨(hmem _).mpr rfl, rfl⟩, (0, b₁, 0), ⟨(hmem _).mpr rfl, rfl⟩, rfl⟩
      | e =>
        change b₂ = 0 at hb_car; subst hb_car
        exact ⟨⟨(hmem _).mpr rfl, ⟨rfl, rfl⟩⟩, (0, b₁, 0),
          ⟨(hmem _).mpr rfl, ⟨rfl, rfl⟩⟩, rfl⟩
  · apply Subtype.ext
    rw [standardRestriction_actVal_val hOG (ex1GlobalAction R) (ex1GlobalAction_isGlobal R)
      (ex1Ideal R) g _ hφa]
    have ha' : (a₁, a₂) ∈ ex1RestrCarrier R (ex1PG.inv g) := ha
    rw [ex1PG_inv] at ha'
    change ((0 : R), a₁, a₂) = ex1GlobalActMap R g (0, a₁, a₂)
    cases g with
    | rs | ds | e => rfl
    | s | sinv =>
      change a₂ = 0 at ha'; subst ha'; rfl

/-! ### 2. Non-Standard Restriction on the 4-Element Groupoid -/

/-- Carrier of the 4-element ordered groupoid $\mathcal{G} = \{m_0, m_1, n_0, n_1\}$. -/
inductive Ex2Groupoid : Type
  | m0 | m1 | n0 | n1
  deriving DecidableEq

/-- `Fintype` instance on `Ex2Groupoid`. -/
instance instFintypeEx2Groupoid : Fintype Ex2Groupoid :=
  ⟨{.m0, .m1, .n0, .n1}, fun x ↦ by cases x <;> simp⟩

/-- Partial-order relation on `Ex2Groupoid` with $m_0 \le n_0$ and $m_1 \le n_1$. -/
@[expose] def ex2LE : Ex2Groupoid → Ex2Groupoid → Prop
  | .m0, .m0 => True
  | .m0, .n0 => True
  | .n0, .n0 => True
  | .m1, .m1 => True
  | .m1, .n1 => True
  | .n1, .n1 => True
  | _, _ => False

/-- Partial order on `Ex2Groupoid` with $m_0 \le n_0$ and $m_1 \le n_1$. -/
instance instPartialOrderEx2Groupoid : PartialOrder Ex2Groupoid where
  le := ex2LE
  le_refl x := by cases x <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba

private lemma ex2_le_iff (a b : Ex2Groupoid) : a ≤ b ↔ ex2LE a b := Iff.rfl

private def ex2Mul? : Ex2Groupoid → Ex2Groupoid → Option Ex2Groupoid
  | .m0, .m0 => some .m0
  | .m0, .m1 => some .m1
  | .m1, .m0 => some .m1
  | .m1, .m1 => some .m0
  | .n0, .n0 => some .n0
  | .n0, .n1 => some .n1
  | .n1, .n0 => some .n1
  | .n1, .n1 => some .n0
  | _, _ => none

private def ex2DomRan : Ex2Groupoid → Ex2Groupoid
  | .m0 | .m1 => .m0
  | .n0 | .n1 => .n0

private lemma isPartialIdentity_ex2 :
    ∀ x ∈ ({.m0, .n0} : Set Ex2Groupoid), IsPartialIdentity ex2Mul? x := by
  intro x hx
  rcases hx with rfl | rfl <;>
    exact ⟨fun g hg ↦ by cases g <;> first | rfl | simp [ex2Mul?] at hg,
           fun g hg ↦ by cases g <;> first | rfl | simp [ex2Mul?] at hg⟩

/-- Partial groupoid structure on `Ex2Groupoid`. -/
def ex2PG : PartialGroupoid Ex2Groupoid where
  mul? := ex2Mul?
  mul?_assoc g h l := by cases g <;> cases h <;> cases l <;> rfl
  comp_assoc_iff g h l := by cases g <;> cases h <;> cases l <;> decide
  exists_left_right_id g := by
    refine ⟨⟨ex2DomRan g, ?_, ?_⟩, ⟨ex2DomRan g, ?_, ?_⟩⟩
    · cases g <;> exact isPartialIdentity_ex2 _ (by simp [ex2DomRan])
    · cases g <;> rfl
    · cases g <;> exact isPartialIdentity_ex2 _ (by simp [ex2DomRan])
    · cases g <;> rfl
  exists_inv g := by
    refine ⟨g, ⟨ex2DomRan g, ?_, ?_⟩, ⟨ex2DomRan g, ?_, ?_⟩⟩
    · cases g <;> exact isPartialIdentity_ex2 _ (by simp [ex2DomRan])
    · cases g <;> rfl
    · cases g <;> exact isPartialIdentity_ex2 _ (by simp [ex2DomRan])
    · cases g <;> rfl

lemma ex2PG_isIdentity_iff (g : Ex2Groupoid) :
    ex2PG.IsIdentity g ↔ g = .m0 ∨ g = .n0 := by
  constructor
  · intro hg
    cases g with
    | m0 => exact Or.inl rfl
    | n0 => exact Or.inr rfl
    | m1 =>
      have h := hg.1 .m1 (by simp [ex2PG, ex2Mul?])
      simp [ex2PG, ex2Mul?] at h
    | n1 =>
      have h := hg.1 .n1 (by simp [ex2PG, ex2Mul?])
      simp [ex2PG, ex2Mul?] at h
  · exact isPartialIdentity_ex2 g

private lemma ex2PG_dom (g : Ex2Groupoid) : ex2PG.dom g = ex2DomRan g := by
  symm; refine ex2PG.dom_unique
    (by cases g <;> exact isPartialIdentity_ex2 _ (by simp [ex2DomRan])) ?_
  rw [PartialGroupoid.comp_iff_isSome]; cases g <;> rfl

private lemma ex2PG_ran (g : Ex2Groupoid) : ex2PG.ran g = ex2DomRan g := by
  symm; refine ex2PG.ran_unique
    (by cases g <;> exact isPartialIdentity_ex2 _ (by simp [ex2DomRan])) ?_
  rw [PartialGroupoid.comp_iff_isSome]; cases g <;> rfl

private lemma ex2PG_inv (g : Ex2Groupoid) : ex2PG.inv g = g := by
  symm; refine ex2PG.inv_eq_of_mul?_eq_some_dom ?_
  rw [ex2PG_dom]; cases g <;> rfl

/-- `ex2PG` is an inductive groupoid. -/
theorem ex2PG_isInductive : ex2PG.IsInductiveGroupoid := by
  refine ⟨⟨fun x y hxy ↦ ?_, fun x y u v hxy huv hxu hyv ↦ ?_, fun x u hu hle ↦ ?_⟩,
    fun x y hx hy ↦ ?_⟩
  · rw [ex2PG_inv, ex2PG_inv]; exact hxy
  · have hmul_val : ∀ (a b : Ex2Groupoid) (hab : ex2PG.Comp a b),
        ex2PG.mul a b hab = (ex2Mul? a b).get hab := fun _ _ _ ↦ rfl
    rw [hmul_val, hmul_val]
    cases x <;> cases y <;> cases u <;> cases v <;>
      first | exact False.elim hxu | exact False.elim hyv |
        (simp [PartialGroupoid.comp_iff_isSome, ex2PG, ex2Mul?] at hxy; done) |
        (simp [PartialGroupoid.comp_iff_isSome, ex2PG, ex2Mul?] at huv; done) | trivial
  · rw [ex2PG_dom] at hle
    rcases (ex2PG_isIdentity_iff u).mp hu with rfl | rfl
    · cases x with
      | m0 =>
        refine ⟨.m0, ⟨trivial, ex2PG_dom .m0⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex2PG_dom] at hdy; cases y <;> simp_all [ex2DomRan, ex2_le_iff, ex2LE]
      | n0 =>
        refine ⟨.m0, ⟨trivial, ex2PG_dom .m0⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex2PG_dom] at hdy; cases y <;> simp_all [ex2DomRan, ex2_le_iff, ex2LE]
      | m1 =>
        refine ⟨.m1, ⟨trivial, ex2PG_dom .m1⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex2PG_dom] at hdy; cases y <;> simp_all [ex2DomRan, ex2_le_iff, ex2LE]
      | n1 =>
        refine ⟨.m1, ⟨trivial, ex2PG_dom .m1⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex2PG_dom] at hdy; cases y <;> simp_all [ex2DomRan, ex2_le_iff, ex2LE]
    · cases x with
      | n0 =>
        refine ⟨.n0, ⟨le_rfl, ex2PG_dom .n0⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex2PG_dom] at hdy; cases y <;> simp_all [ex2DomRan, ex2_le_iff, ex2LE]
      | n1 =>
        refine ⟨.n1, ⟨le_rfl, ex2PG_dom .n1⟩, fun y ⟨hyx, hdy⟩ ↦ ?_⟩
        rw [ex2PG_dom] at hdy; cases y <;> simp_all [ex2DomRan, ex2_le_iff, ex2LE]
      | m0 | m1 => exact False.elim hle
  · rcases (ex2PG_isIdentity_iff x).mp hx with rfl | rfl <;>
    rcases (ex2PG_isIdentity_iff y).mp hy with rfl | rfl
    all_goals
      first
      | exact ⟨.n0, (ex2PG_isIdentity_iff .n0).mpr (Or.inr rfl),
          le_rfl, le_rfl, fun _ _ h1 _ ↦ h1⟩
      | (refine ⟨.m0, (ex2PG_isIdentity_iff .m0).mpr (Or.inl rfl),
            trivial, trivial, fun z hz h1 h2 ↦ ?_⟩
         rcases (ex2PG_isIdentity_iff z).mp hz with rfl | rfl <;>
           simp_all [ex2_le_iff, ex2LE])

private def ex2Mem : Ex2Groupoid → R × R × R × R → Prop
  | .m1 => fun x ↦ x.2.1 = 0 ∧ x.2.2.2 = 0
  | _ => fun _ ↦ True

private def ex2Carrier (g : Ex2Groupoid) : NonUnitalSubring (R × R × R × R) where
  carrier := {x | ex2Mem R g x}
  zero_mem' := by cases g <;> simp [ex2Mem]
  add_mem' {x y} hx hy := by
    rcases x with ⟨x₁, x₂, x₃, x₄⟩; rcases y with ⟨y₁, y₂, y₃, y₄⟩
    cases g <;> simp_all [ex2Mem]
  neg_mem' {x} hx := by
    rcases x with ⟨x₁, x₂, x₃, x₄⟩; cases g <;> simp_all [ex2Mem]
  mul_mem' {x y} hx _ := by
    rcases x with ⟨x₁, x₂, x₃, x₄⟩; rcases y with ⟨y₁, y₂, y₃, y₄⟩
    cases g <;> simp_all [ex2Mem]

@[simp] private lemma mem_ex2Carrier (g : Ex2Groupoid) (x : R × R × R × R) :
    x ∈ ex2Carrier R g ↔ ex2Mem R g x := Iff.rfl

private def ex2ActMap : Ex2Groupoid → (R × R × R × R) → (R × R × R × R)
  | .n1 | .m1 => fun ⟨a, b, c, d⟩ ↦ (c, d, a, b)
  | _ => id

/-- Unital partial ordered action $\alpha$ of `ex2PG` on $A = R^4$ ($R e_1 \oplus R e_2 \oplus
R e_3 \oplus R e_4$). -/
noncomputable def ex2Action : PartialOrderedAction ex2PG (R × R × R × R) where
  carrier := ex2Carrier R
  act g :=
    { toFun := fun ⟨⟨a, b, c, d⟩, hx⟩ ↦ ⟨ex2ActMap R g (a, b, c, d), by
        rw [ex2PG_inv] at hx; cases g <;> simp_all [ex2Mem, ex2ActMap]⟩
      invFun := fun ⟨⟨a, b, c, d⟩, hx⟩ ↦ ⟨ex2ActMap R g (a, b, c, d), by
        rw [ex2PG_inv]; cases g <;> simp_all [ex2Mem, ex2ActMap]⟩
      left_inv := fun ⟨⟨a, b, c, d⟩, _⟩ ↦ by apply Subtype.ext; cases g <;> rfl
      right_inv := fun ⟨⟨a, b, c, d⟩, _⟩ ↦ by apply Subtype.ext; cases g <;> rfl
      map_mul' := fun ⟨⟨a₁, b₁, c₁, d₁⟩, _⟩ ⟨⟨a₂, b₂, c₂, d₂⟩, _⟩ ↦ by
        apply Subtype.ext; cases g <;> rfl
      map_add' := fun ⟨⟨a₁, b₁, c₁, d₁⟩, _⟩ ⟨⟨a₂, b₂, c₂, d₂⟩, _⟩ ↦ by
        apply Subtype.ext; cases g <;> rfl }
  ran_ideal g := fun ⦃_ _⦄ _ ↦ by rw [ex2PG_ran]; cases g <;> exact ⟨trivial, trivial⟩
  le_ran g := fun ⦃_⦄ _ ↦ by rw [ex2PG_ran]; cases g <;> trivial
  ideal_ran g := fun ⦃x a⦄ hx ha ↦ by
    clear hx; rcases x with ⟨x₁, x₂, x₃, x₄⟩; rcases a with ⟨a₁, a₂, a₃, a₄⟩
    cases g <;> simp_all [ex2Mem]
  act_id := fun ⦃u⦄ hu _ ↦ by
    rcases (ex2PG_isIdentity_iff u).mp hu with rfl | rfl <;> rfl
  iSup_identities := eq_top_iff.mpr
    (le_iSup₂_of_le Ex2Groupoid.m0 ((ex2PG_isIdentity_iff .m0).mpr (Or.inl rfl)) le_rfl)
  preimage_subset := fun ⦃g h⦄ hgh ⦃a⦄ ha hact ↦ by
    have hmul_val : ex2PG.mul g h hgh = (ex2Mul? g h).get hgh := rfl
    change ex2ActMap R h a ∈ ex2Carrier R (ex2PG.inv g) at hact
    rw [hmul_val]; rw [ex2PG_inv] at ha hact ⊢
    rcases a with ⟨a₁, a₂, a₃, a₄⟩
    cases g <;> cases h <;>
      first | (simp [PartialGroupoid.comp_iff_isSome, ex2PG, ex2Mul?] at hgh; done) |
        simp_all only [mem_ex2Carrier, ex2Mul?, Option.get_some, ex2Mem, ex2ActMap, id_eq,
          and_self]
  act_comp := fun ⦃g h⦄ hgh ⦃a⦄ _ _ _ ↦ by
    have hmul_val : ex2PG.mul g h hgh = (ex2Mul? g h).get hgh := rfl
    change ex2ActMap R g (ex2ActMap R h a) = ex2ActMap R (ex2PG.mul g h hgh) a
    rw [hmul_val]; rcases a with ⟨a₁, a₂, a₃, a₄⟩
    cases g <;> cases h <;>
      first | (simp [PartialGroupoid.comp_iff_isSome, ex2PG, ex2Mul?] at hgh; done) | rfl
  carrier_mono := fun ⦃g h⦄ hgh ⦃a⦄ ha ↦ by
    rcases a with ⟨a₁, a₂, a₃, a₄⟩
    cases g <;> cases h <;>
      first | exact False.elim hgh | exact ha | exact trivial
  act_mono := fun ⦃g h⦄ hgh ⦃a⦄ _ _ ↦ by
    change ex2ActMap R g a = ex2ActMap R h a
    rcases a with ⟨a₁, a₂, a₃, a₄⟩
    cases g <;> cases h <;> first | exact False.elim hgh | rfl

/-- `ex2Action R` is unital. -/
theorem ex2Action_isUnital : (ex2Action R).IsUnital := fun g ↦ by
  cases g with
  | m0 | n0 | n1 => exact ⟨1, trivial, fun a _ ↦ ⟨one_mul a, mul_one a⟩⟩
  | m1 =>
    refine ⟨(1, 0, 1, 0), ⟨rfl, rfl⟩, fun ⟨a, b, c, d⟩ ⟨hb, hd⟩ ↦ ?_⟩
    change b = 0 at hb; change d = 0 at hd; subst hb; subst hd
    exact ⟨by ext <;> simp, by ext <;> simp⟩

/-- `ex2Action R` admits an ordered globalization (hence arises as a general restriction). -/
theorem ex2Action_admits_globalization :
    ∃ (B : Type u) (_ : NonUnitalRing B) (β : PartialOrderedAction ex2PG B),
      Nonempty (IsGlobalization ex2PG_isInductive.toIsOrderedGroupoid (ex2Action R) B β) :=
  (exists_globalization_iff_isUnital ex2PG_isInductive.toIsOrderedGroupoid
    (ex2Action R) (ex2Action_isUnital R).toIsPreunital).mpr (ex2Action_isUnital R)

/-- When $R$ is nontrivial, `ex2Action R` is not strong because
$A_{(m_0 \mid n_1)} = A_{m_1} \neq A_{m_0} \cap A_{n_1}$ (and hence cannot be a
`standardRestriction`, since every `standardRestriction` is strong by
`isStrong_standardRestriction`). -/
theorem ex2Action_not_isStrong [Nontrivial R] :
    ¬ (ex2Action R).IsStrong ex2PG_isInductive.toIsOrderedGroupoid := by
  intro hS
  let hOG := ex2PG_isInductive.toIsOrderedGroupoid
  have hm0 : ex2PG.IsIdentity .m0 := (ex2PG_isIdentity_iff .m0).mpr (Or.inl rfl)
  have hle : (.m0 : Ex2Groupoid) ≤ ex2PG.ran .n1 := by rw [ex2PG_ran]; trivial
  have hcor : hOG.corestrict .n1 .m0 hm0 hle = .m1 :=
    (hOG.corestrict_unique hm0 hle (show (.m1 : Ex2Groupoid) ≤ .n1 from trivial)
      (ex2PG_ran .m1)).symm
  have heq := hS .n1 .m0 hm0 hle
  rw [hcor] at heq
  have hmem : ((0 : R), (1 : R), (0 : R), (0 : R)) ∈
      (ex2Action R).carrier .m0 ⊓ (ex2Action R).carrier .n1 := ⟨trivial, trivial⟩
  rw [← heq] at hmem
  exact one_ne_zero hmem.1

/-! ### 3. Non-Uniqueness of Non-Minimal Globalizations and Minimal Globalization -/

private def ex1OrigEmb (u : ex1PG.identities) :
    (ex1RestrictedAction R).carrier u.1 →ₙ+* (ex1GlobalAction R).carrier u.1 where
  toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
    ⟨(0, a, b), by
      rcases (ex1PG_isIdentity_iff u.1).mp u.2 with h | h | h <;> rw [h] at hab ⊢
      · rfl
      · exact hab
      · exact ⟨rfl, hab⟩⟩
  map_zero' := Subtype.ext (by ext <;> simp)
  map_add' _ _ := Subtype.ext (by ext <;> simp)
  map_mul' _ _ := Subtype.ext (by ext <;> simp)

private lemma ex1Orig_min_span_eq (g : Ex1Groupoid) :
    ((ex1GlobalAction R).carrier g).toAddSubgroup =
      AddSubgroup.closure {b : R × R × R | ∃ (h : Ex1Groupoid) (_ : ex1PG.ran h = ex1PG.ran g)
        (d : (ex1RestrictedAction R).carrier (ex1PG.dom h)),
        b = (ex1GlobalAction R).actVal h
          (ex1OrigEmb R ⟨ex1PG.dom h, ex1PG.isIdentity_dom h⟩ d).1
          (mem_inv_of_mem_dom_id (ex1GlobalAction R).toPartialGroupoidAction
            (ex1GlobalAction_isGlobal R) h
            (ex1OrigEmb R ⟨ex1PG.dom h, ex1PG.isIdentity_dom h⟩ d).2)} := by
  apply le_antisymm
  · rintro ⟨x₁, x₂, x₃⟩ hx
    cases g with
    | rs =>
      change x₁ = 0 at hx; subst hx
      exact AddSubgroup.subset_closure
        ⟨.rs, rfl, ⟨(x₂, x₃), by rw [ex1PG_dom]; trivial⟩, rfl⟩
    | s =>
      change x₁ = 0 at hx; subst hx
      exact AddSubgroup.subset_closure
        ⟨.rs, by rw [ex1PG_ran, ex1PG_ran]; rfl, ⟨(x₂, x₃), by rw [ex1PG_dom]; trivial⟩, rfl⟩
    | ds =>
      change x₃ = 0 at hx; subst hx
      have hdecomp : (x₁, x₂, (0 : R)) = (0, x₂, 0) + (x₁, 0, 0) := by ext <;> simp
      rw [hdecomp]
      exact AddSubgroup.add_mem _
        (AddSubgroup.subset_closure ⟨.ds, rfl, ⟨(x₂, 0), by rw [ex1PG_dom]; rfl⟩, rfl⟩)
        (AddSubgroup.subset_closure
          ⟨.sinv, by rw [ex1PG_ran, ex1PG_ran]; rfl,
            ⟨(0, x₁), by rw [ex1PG_dom]; trivial⟩, rfl⟩)
    | sinv =>
      change x₃ = 0 at hx; subst hx
      have hdecomp : (x₁, x₂, (0 : R)) = (0, x₂, 0) + (x₁, 0, 0) := by ext <;> simp
      rw [hdecomp]
      exact AddSubgroup.add_mem _
        (AddSubgroup.subset_closure
          ⟨.ds, by rw [ex1PG_ran, ex1PG_ran]; rfl,
            ⟨(x₂, 0), by rw [ex1PG_dom]; rfl⟩, rfl⟩)
        (AddSubgroup.subset_closure ⟨.sinv, rfl, ⟨(0, x₁), by rw [ex1PG_dom]; trivial⟩, rfl⟩)
    | e =>
      rcases hx with ⟨hx₁, hx₃⟩
      change x₁ = 0 at hx₁; change x₃ = 0 at hx₃; subst hx₁; subst hx₃
      exact AddSubgroup.subset_closure ⟨.e, rfl, ⟨(x₂, 0), by rw [ex1PG_dom]; rfl⟩, rfl⟩
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro b ⟨h, hrh, d, rfl⟩
    change _ ∈ (ex1GlobalAction R).carrier g
    rw [ex1GlobalAction_isGlobal R g, ← hrh, ← ex1GlobalAction_isGlobal R h]
    exact (ex1GlobalAction R).actVal_mem h _ _

/-- `ex1GlobalAction R` is a minimal ordered globalization of `ex1RestrictedAction R`. -/
noncomputable def ex1IsMinimalGlobalization_original :
    IsMinimalGlobalization ex1PG_isInductive.toIsOrderedGroupoid (ex1RestrictedAction R)
      (R × R × R) (ex1GlobalAction R) where
  isGlobal := ex1GlobalAction_isGlobal R
  emb := ex1OrigEmb R
  emb_injective u := fun ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ heq ↦ by
    have hv := congrArg Subtype.val heq
    dsimp only [ex1OrigEmb] at hv
    injection hv with _ h23; injection h23 with ha hb
    subst ha; subst hb; rfl
  emb_ideal u := fun ⟨⟨z₁, z₂, z₃⟩, hz⟩ ⟨⟨a, b⟩, hab⟩ ↦ by
    refine ⟨⟨⟨(z₂ * a, z₃ * b), ?_⟩, Subtype.ext ?_⟩,
            ⟨⟨(a * z₂, b * z₃), ?_⟩, Subtype.ext ?_⟩⟩
    · rcases (ex1PG_isIdentity_iff u.1).mp u.2 with h | h | h <;> rw [h] at hab ⊢
      · trivial
      · change b = 0 at hab; subst hab; exact mul_zero z₃
      · change b = 0 at hab; subst hab; exact mul_zero z₃
    · change ((0 : R), z₂ * a, z₃ * b) = (z₁ * 0, z₂ * a, z₃ * b); simp
    · rcases (ex1PG_isIdentity_iff u.1).mp u.2 with h | h | h <;> rw [h] at hab ⊢
      · trivial
      · change b = 0 at hab; subst hab; exact zero_mul z₃
      · change b = 0 at hab; subst hab; exact zero_mul z₃
    · change ((0 : R), a * z₂, b * z₃) = (0 * z₁, a * z₂, b * z₃); simp
  emb_carrier g := by
    ext ⟨⟨z₁, z₂, z₃⟩, hz⟩
    have hz' : (z₁, z₂, z₃) ∈ ex1GlobalCarrier R (ex1PG.ran g) := hz
    rw [ex1PG_ran] at hz'
    constructor
    · rintro ⟨⟨⟨a₁, a₂⟩, ha_ran⟩, ha_car, h_eq⟩
      have hv := congrArg Subtype.val h_eq
      dsimp only [ex1OrigEmb] at hv
      injection hv with hz₁ hz23; injection hz23 with hz₂ hz₃
      subst hz₁; subst hz₂; subst hz₃
      refine ⟨⟨⟨(a₁, a₂), ha_ran⟩, h_eq⟩, ?_⟩
      cases g with
      | rs => exact ⟨⟨(a₁, a₂), by rw [ex1PG_dom]; trivial⟩, rfl⟩
      | s =>
        change a₂ = 0 at ha_car; subst ha_car
        exact ⟨⟨(a₁, 0), by rw [ex1PG_dom]; rfl⟩, rfl⟩
      | sinv =>
        change a₂ = 0 at ha_car; subst ha_car
        exact ⟨⟨(a₁, 0), by rw [ex1PG_dom]; trivial⟩, rfl⟩
      | ds =>
        change a₂ = 0 at ha_car; subst ha_car
        exact ⟨⟨(a₁, 0), by rw [ex1PG_dom]; rfl⟩, rfl⟩
      | e =>
        change a₂ = 0 at ha_car; subst ha_car
        exact ⟨⟨(a₁, 0), by rw [ex1PG_dom]; rfl⟩, rfl⟩
    · rintro ⟨⟨⟨⟨a₁, a₂⟩, ha_ran⟩, ha_eq⟩, ⟨⟨⟨d₁, d₂⟩, hd_mem⟩, hd_eq⟩⟩
      have hv := congrArg Subtype.val ha_eq
      dsimp only [ex1OrigEmb] at hv
      injection hv with hz₁ hz23; injection hz23 with hz₂ hz₃
      subst hz₁; subst hz₂; subst hz₃
      change ex1GlobalActMap R g (0, d₁, d₂) = (0, a₁, a₂) at hd_eq
      have hd_mem' : (d₁, d₂) ∈ ex1RestrCarrier R (ex1PG.dom g) := hd_mem
      rw [ex1PG_dom] at hd_mem'
      refine ⟨⟨(a₁, a₂), ha_ran⟩, ?_, ha_eq⟩
      cases g with
      | rs => trivial
      | s =>
        change d₂ = 0 at hd_mem'; subst hd_mem'
        change ((0 : R), d₁, (0 : R)) = (0, a₁, a₂) at hd_eq
        injection hd_eq with _ h23; injection h23 with _ ha₂
        exact ha₂.symm
      | sinv | ds => exact hz'
      | e => exact hz'.2
  emb_equivariant g := fun ⟨a₁, a₂⟩ ha ↦ by
    have ha' : (a₁, a₂) ∈ ex1RestrCarrier R (ex1PG.inv g) := ha
    rw [ex1PG_inv] at ha'
    change ex1GlobalActMap R g (0, a₁, a₂) = (0, a₁, a₂)
    cases g with
    | rs | ds | e => rfl
    | s | sinv => change a₂ = 0 at ha'; subst ha'; rfl
  span_eq g := by
    apply le_antisymm
    · rw [ex1Orig_min_span_eq R g]
      exact AddSubgroup.closure_mono fun _ ⟨h, hrh, d, hb⟩ ↦ ⟨h, hrh.le, d, hb⟩
    · refine (AddSubgroup.closure_le _).mpr ?_
      rintro b ⟨h, hrh, d, rfl⟩
      change _ ∈ (ex1GlobalAction R).carrier g
      rw [ex1GlobalAction_isGlobal R g]
      exact (ex1GlobalAction R).carrier_mono hrh
        ((ex1GlobalAction_isGlobal R h) ▸ (ex1GlobalAction R).actVal_mem h _ _)
  min_span_eq := ex1Orig_min_span_eq R

/-- `ex1GlobalAction R` is an ordered globalization of `ex1RestrictedAction R`. -/
noncomputable def ex1IsGlobalization_original :
    IsGlobalization ex1PG_isInductive.toIsOrderedGroupoid (ex1RestrictedAction R)
      (R × R × R) (ex1GlobalAction R) :=
  (ex1IsMinimalGlobalization_original R).toIsGlobalization

private lemma no_three_ortho_idem_prod [IsDomain R] (q₁ q₂ q₃ : R × R)
    (h1 : q₁ ≠ 0) (h2 : q₂ ≠ 0) (h3 : q₃ ≠ 0)
    (hi1 : q₁ * q₁ = q₁) (hi2 : q₂ * q₂ = q₂) (hi3 : q₃ * q₃ = q₃)
    (ho12 : q₁ * q₂ = 0) (ho13 : q₁ * q₃ = 0) (ho23 : q₂ * q₃ = 0) : False := by
  have hidem_R : ∀ r : R, r * r = r → r = 0 ∨ r = 1 := fun r hr ↦ by
    have hmul : r * (r - 1) = 0 := by rw [mul_sub, mul_one, hr, sub_self]
    rcases mul_eq_zero.mp hmul with rfl | hr1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp hr1)
  have hclassify : ∀ q : R × R, q ≠ 0 → q * q = q →
      (∀ p : R × R, p ≠ 0 → q * p = 0 → False) ∨ q = (1, 0) ∨ q = (0, 1) := by
    rintro ⟨a, b⟩ hne hqq
    have ha := hidem_R a (congrArg Prod.fst hqq)
    have hb := hidem_R b (congrArg Prod.snd hqq)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hne rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · refine Or.inl (fun p hp hqp ↦ hp ?_)
      exact (one_mul p).symm.trans hqp
  rcases hclassify q₁ h1 hi1 with h11 | hq₁
  · exact h11 q₂ h2 ho12
  · rcases hclassify q₂ h2 hi2 with h22 | hq₂
    · exact h22 q₃ h3 ho23
    · rcases hclassify q₃ h3 hi3 with h33 | hq₃
      · exact h33 q₁ h1 (by rw [mul_comm]; exact ho13)
      · rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl <;> rcases hq₃ with rfl | rfl
        · exact h1 (hi1.symm.trans ho12)
        · exact h1 (hi1.symm.trans ho12)
        · exact h1 (hi1.symm.trans ho13)
        · exact h2 (hi2.symm.trans ho23)
        · exact h2 (hi2.symm.trans ho23)
        · exact h1 (hi1.symm.trans ho13)
        · exact h1 (hi1.symm.trans ho12)
        · exact h1 (hi1.symm.trans ho12)

/-- Over any integral domain $R$, the canonical globalization of `ex1RestrictedAction R` is not
equivalent (`POActionEquiv`) to `ex1GlobalAction R`, demonstrating non-uniqueness of non-minimal
ordered globalizations. -/
theorem ex1_not_poActionEquiv_canonical_of_isDomain [IsDomain R] :
    ¬ POActionEquiv
      (canonicalGlobalization ex1PG_isInductive.toIsOrderedGroupoid
        (ex1RestrictedAction R) (ex1RestrictedAction_isUnital R))
      (ex1GlobalAction R) := by
  rintro ⟨φ, _, _⟩
  let hOG := ex1PG_isInductive.toIsOrderedGroupoid
  let α := ex1RestrictedAction R
  let hα := ex1RestrictedAction_isUnital R
  have hrs_id : ex1PG.IsIdentity .rs := (ex1PG_isIdentity_iff .rs).mpr (Or.inl rfl)
  have he_id : ex1PG.IsIdentity .e := (ex1PG_isIdentity_iff .e).mpr (Or.inr (Or.inr rfl))
  let ers : ex1PG.identities := ⟨.rs, hrs_id⟩
  let ee : ex1PG.identities := ⟨.e, he_id⟩
  let Ψ := φ .rs hrs_id
  let f₁ := canonEmbFun α hα ers ⟨(1, 0), trivial⟩
  let f₂ := canonEmbFun α hα ers ⟨(0, 1), trivial⟩
  let f₃ := canonEmbFun α hα ee ⟨(1, 0), rfl⟩
  have hf₁_car : f₁ ∈ canonCarrier hOG α hα .rs :=
    canonEmbFun_mem_canonCarrier hOG α hα ers _
  have hf₂_car : f₂ ∈ canonCarrier hOG α hα .rs :=
    canonEmbFun_mem_canonCarrier hOG α hα ers _
  have hf₃_car : f₃ ∈ canonCarrier hOG α hα .rs :=
    canonCarrier_mono hOG α hα (show (.e : Ex1Groupoid) ≤ .rs from trivial)
      (canonEmbFun_mem_canonCarrier hOG α hα ee _)
  let p₁ : (canonicalGlobalization hOG α hα).carrier .rs :=
    ⟨⟨f₁, canonCarrier_le_canonTotal hOG α hα .rs hf₁_car⟩,
     by rw [canonicalGlobalization_carrier, mem_canonTotalCarrier]; exact hf₁_car⟩
  let p₂ : (canonicalGlobalization hOG α hα).carrier .rs :=
    ⟨⟨f₂, canonCarrier_le_canonTotal hOG α hα .rs hf₂_car⟩,
     by rw [canonicalGlobalization_carrier, mem_canonTotalCarrier]; exact hf₂_car⟩
  let p₃ : (canonicalGlobalization hOG α hα).carrier .rs :=
    ⟨⟨f₃, canonCarrier_le_canonTotal hOG α hα .rs hf₃_car⟩,
     by rw [canonicalGlobalization_carrier, mem_canonTotalCarrier]; exact hf₃_car⟩
  have hp₁_ne : p₁ ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrArg (fun z ↦ z.1.1) h0) .rs
    change canonEmbFun α hα ers ⟨(1, 0), trivial⟩ .rs = 0 at hv
    rw [canonEmbFun_apply_self] at hv
    exact one_ne_zero (congrArg Prod.fst hv)
  have hp₂_ne : p₂ ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrArg (fun z ↦ z.1.1) h0) .rs
    change canonEmbFun α hα ers ⟨(0, 1), trivial⟩ .rs = 0 at hv
    rw [canonEmbFun_apply_self] at hv
    exact one_ne_zero (congrArg Prod.snd hv)
  have hp₃_ne : p₃ ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrArg (fun z ↦ z.1.1) h0) .e
    change canonEmbFun α hα ee ⟨(1, 0), rfl⟩ .e = 0 at hv
    rw [canonEmbFun_apply_self] at hv
    exact one_ne_zero (congrArg Prod.fst hv)
  have hp₁_idem : p₁ * p₁ = p₁ := Subtype.ext (Subtype.ext (by
    change f₁ * f₁ = f₁; rw [← canonEmbFun_mul]
    congr 1; apply Subtype.ext; ext <;> simp))
  have hp₂_idem : p₂ * p₂ = p₂ := Subtype.ext (Subtype.ext (by
    change f₂ * f₂ = f₂; rw [← canonEmbFun_mul]
    congr 1; apply Subtype.ext; ext <;> simp))
  have hp₃_idem : p₃ * p₃ = p₃ := Subtype.ext (Subtype.ext (by
    change f₃ * f₃ = f₃; rw [← canonEmbFun_mul]
    congr 1; apply Subtype.ext; ext <;> simp))
  have hp₁₂ : p₁ * p₂ = 0 := Subtype.ext (Subtype.ext (by
    change f₁ * f₂ = 0; rw [← canonEmbFun_mul, ← canonEmbFun_zero α hα ers]
    congr 1; apply Subtype.ext; ext <;> simp))
  have hp₁₃ : p₁ * p₃ = 0 := Subtype.ext (Subtype.ext (by
    funext k; change f₁ k * f₃ k = 0
    by_cases hk : k = .e
    · subst hk
      have h0 : f₁ .e = 0 := canonEmbFun_of_ran_ne α hα ers _
        (by rw [ex1PG_ran]; change ex1RanFun .e ≠ .rs; decide)
      rw [h0, zero_mul]
    · have h0 : f₃ k = 0 := canonEmbFun_of_ran_ne α hα ee _
        (by rw [ex1PG_ran]; change ex1RanFun k ≠ .e
            cases k <;> first | exact False.elim (hk rfl) | decide)
      rw [h0, mul_zero]))
  have hp₂₃ : p₂ * p₃ = 0 := Subtype.ext (Subtype.ext (by
    funext k; change f₂ k * f₃ k = 0
    by_cases hk : k = .e
    · subst hk
      have h0 : f₂ .e = 0 := canonEmbFun_of_ran_ne α hα ers _
        (by rw [ex1PG_ran]; change ex1RanFun .e ≠ .rs; decide)
      rw [h0, zero_mul]
    · have h0 : f₃ k = 0 := canonEmbFun_of_ran_ne α hα ee _
        (by rw [ex1PG_ran]; change ex1RanFun k ≠ .e
            cases k <;> first | exact False.elim (hk rfl) | decide)
      rw [h0, mul_zero]))
  let proj : (ex1GlobalAction R).carrier .rs →ₙ+* R × R :=
    { toFun := fun ⟨⟨_, y, z⟩, _⟩ ↦ (y, z)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hproj_inj : Function.Injective proj := by
    rintro ⟨⟨x₁, y₁, z₁⟩, hx₁⟩ ⟨⟨x₂, y₂, z₂⟩, hx₂⟩ heq
    change x₁ = 0 at hx₁; change x₂ = 0 at hx₂
    subst hx₁; subst hx₂
    injection heq with hy hz
    subst hy; subst hz; rfl
  let θ : (canonicalGlobalization hOG α hα).carrier .rs →ₙ+* R × R :=
    proj.comp Ψ.toNonUnitalRingHom
  have hθ_inj : Function.Injective θ := hproj_inj.comp Ψ.injective
  have hθ_ne : ∀ p : (canonicalGlobalization hOG α hα).carrier .rs, p ≠ 0 → θ p ≠ 0 :=
    fun p hp h0 ↦ hp (hθ_inj (h0.trans (map_zero θ).symm))
  exact no_three_ortho_idem_prod R (θ p₁) (θ p₂) (θ p₃)
    (hθ_ne p₁ hp₁_ne) (hθ_ne p₂ hp₂_ne) (hθ_ne p₃ hp₃_ne)
    (by rw [← map_mul, hp₁_idem]) (by rw [← map_mul, hp₂_idem])
    (by rw [← map_mul, hp₃_idem])
    (by rw [← map_mul, hp₁₂, map_zero])
    (by rw [← map_mul, hp₁₃, map_zero])
    (by rw [← map_mul, hp₂₃, map_zero])

/-- In `Ex1Groupoid`, every pseudoproduct is defined, so $\mathcal{E}_g = \mathcal{G}$ for all
$g \in \mathcal{G}$. -/
theorem ex1_minDomSet_eq_univ (g : Ex1Groupoid) :
    minDomSet ex1PG_isInductive.toIsOrderedGroupoid g = Set.univ := by
  ext h
  simp only [Set.mem_univ, iff_true, mem_minDomSet_iff, hasPseudoproduct_iff]
  exact ⟨ex1PG_isInductive.idemInf (ex1PG.dom (ex1PG.inv g)) (ex1PG.ran h)
      (ex1PG.isIdentity_dom _) (ex1PG.isIdentity_ran _),
    ex1PG_isInductive.idemInf_isIdentity _ _ _ _,
    ex1PG_isInductive.idemInf_le_left _ _ _ _,
    ex1PG_isInductive.idemInf_le_right _ _ _ _,
    fun _ _ hud hur ↦ ex1PG_isInductive.le_idemInf
      (ex1PG.isIdentity_dom _) (ex1PG.isIdentity_ran _) hud hur⟩

/-- Consequently $F_g = \mathcal{F}(\mathcal{G}, A)$ (`minAmbientCarrier = ⊤`) for all
$g \in \mathcal{G}$ in `Ex1Groupoid`. -/
theorem ex1_minAmbientCarrier_eq_top (g : Ex1Groupoid) :
    minAmbientCarrier ex1PG_isInductive.toIsOrderedGroupoid (R × R) g = ⊤ := by
  ext f
  simp only [NonUnitalSubring.mem_top, iff_true, mem_minAmbientCarrier_iff]
  intro h nh
  rw [ex1_minDomSet_eq_univ] at nh
  exact False.elim (nh trivial)

/-- Ambient ring $B' = \{(a e_2, a e_2 + b e_3, a e_2 + c e_3, a e_2, a e_2) : a, b, c \in R\}
\subseteq \mathcal{F}(\mathcal{G}, A)$ of the function-space minimal globalization. -/
def ex1FuncTotal : NonUnitalSubring (Ex1Groupoid → R × R) where
  carrier := {f | ∃ a b c : R,
    f .s = (a, 0) ∧ f .sinv = (a, b) ∧ f .rs = (a, c) ∧ f .ds = (a, 0) ∧ f .e = (a, 0)}
  zero_mem' := ⟨0, 0, 0, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, hs₁, hsi₁, hrs₁, hds₁, he₁⟩
      ⟨a₂, b₂, c₂, hs₂, hsi₂, hrs₂, hds₂, he₂⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Pi.add_apply, hs₁, hs₂, hsi₁, hsi₂, hrs₁, hrs₂, hds₁, hds₂,
      he₁, he₂]
    all_goals ext <;> simp
  neg_mem' := by
    rintro _ ⟨a, b, c, hs, hsi, hrs, hds, he⟩
    refine ⟨-a, -b, -c, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Pi.neg_apply, hs, hsi, hrs, hds, he]
    all_goals ext <;> simp
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, hs₁, hsi₁, hrs₁, hds₁, he₁⟩
      ⟨a₂, b₂, c₂, hs₂, hsi₂, hrs₂, hds₂, he₂⟩
    refine ⟨a₁ * a₂, b₁ * b₂, c₁ * c₂, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Pi.mul_apply, hs₁, hs₂, hsi₁, hsi₂, hrs₁, hrs₂, hds₁, hds₂,
      he₁, he₂]
    all_goals ext <;> simp

private def ex1FuncIso : R × R × R ≃+* ex1FuncTotal R where
  toFun := fun ⟨b, a, c⟩ ↦
    ⟨fun | .s => (a, 0) | .sinv => (a, b) | .rs => (a, c) | .ds => (a, 0) | .e => (a, 0),
     ⟨a, b, c, rfl, rfl, rfl, rfl, rfl⟩⟩
  invFun := fun f ↦ ((f.1 .sinv).2, (f.1 .s).1, (f.1 .rs).2)
  left_inv := fun ⟨b, a, c⟩ ↦ rfl
  right_inv := fun ⟨f, a, b, c, hs, hsi, hrs, hds, he⟩ ↦ by
    apply Subtype.ext; funext k
    cases k <;> simp_all
  map_mul' := fun ⟨b₁, a₁, c₁⟩ ⟨b₂, a₂, c₂⟩ ↦ by
    apply Subtype.ext; funext k; cases k <;> ext <;> simp
  map_add' := fun ⟨b₁, a₁, c₁⟩ ⟨b₂, a₂, c₂⟩ ↦ by
    apply Subtype.ext; funext k; cases k <;> ext <;> simp

private lemma ex1FuncIso_hom_inj : Function.Injective (ex1FuncIso R).toNonUnitalRingHom :=
  (ex1FuncIso R).injective

/-- Function-space minimal globalization $\beta' = (B'_g, \beta'_g)_{g \in \mathcal{G}}$ on
`ex1FuncTotal R` obtained via `(a, b, c, d, f) ↦ (d, c, b, a, f)` at $s$ and $s^{-1}$. -/
noncomputable def ex1FuncMinimalGlobalization :
    PartialOrderedAction ex1PG ↥(ex1FuncTotal R) where
  carrier g := ((ex1GlobalAction R).carrier g).map (ex1FuncIso R).toNonUnitalRingHom
  act g :=
    (((ex1GlobalAction R).carrier (ex1PG.inv g)).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)).symm.trans
      (((ex1GlobalAction R).act g).trans
        (((ex1GlobalAction R).carrier g).equivMapOfInjective
          (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)))
  ran_ideal g := fun ⦃x a⦄ ha ↦ by
    obtain ⟨y, hy, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := (ex1FuncIso R).surjective x
    exact ⟨⟨z * y, ((ex1GlobalAction R).ran_ideal g hy).1, map_mul (ex1FuncIso R) z y⟩,
           ⟨y * z, ((ex1GlobalAction R).ran_ideal g hy).2, map_mul (ex1FuncIso R) y z⟩⟩
  le_ran g := fun ⦃_⦄ ⟨y, hy, hyeq⟩ ↦ ⟨y, (ex1GlobalAction R).le_ran g hy, hyeq⟩
  ideal_ran g := fun ⦃_ _⦄ ⟨z, hz, hzeq⟩ ⟨y, hy, hyeq⟩ ↦ by
    subst hzeq; subst hyeq
    exact ⟨⟨z * y, ((ex1GlobalAction R).ideal_ran g hz hy).1, map_mul (ex1FuncIso R) z y⟩,
           ⟨y * z, ((ex1GlobalAction R).ideal_ran g hz hy).2, map_mul (ex1FuncIso R) y z⟩⟩
  act_id := fun ⦃u⦄ hu a ↦ by
    obtain ⟨y, hy, hyeq⟩ := a.2
    let eqv_inv := ((ex1GlobalAction R).carrier (ex1PG.inv u)).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    have hsub : eqv_inv ⟨y, hy⟩ = a := Subtype.ext hyeq
    dsimp only [eqv_inv] at hsub
    rw [← hsub]
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
    exact congrArg (ex1FuncIso R) ((ex1GlobalAction R).act_id hu ⟨y, hy⟩)
  iSup_identities := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨⟨b, a, c⟩, rfl⟩ := (ex1FuncIso R).surjective x
    have hdecomp : ex1FuncIso R (b, a, c) =
        ex1FuncIso R (b, a, 0) + ex1FuncIso R (0, 0, c) := by
      rw [← map_add]; congr 1; ext <;> simp
    rw [hdecomp]
    exact AddSubgroup.add_mem _
      (AddSubgroup.mem_iSup_of_mem Ex1Groupoid.ds
        (AddSubgroup.mem_iSup_of_mem ((ex1PG_isIdentity_iff .ds).mpr (Or.inr (Or.inl rfl)))
          ⟨(b, a, 0), (rfl : (b, a, (0 : R)).2.2 = 0), rfl⟩))
      (AddSubgroup.mem_iSup_of_mem Ex1Groupoid.rs
        (AddSubgroup.mem_iSup_of_mem ((ex1PG_isIdentity_iff .rs).mpr (Or.inl rfl))
          ⟨(0, 0, c), (rfl : ((0 : R), (0 : R), c).1 = 0), rfl⟩))
  preimage_subset := fun ⦃g h⦄ hgh ⦃a⦄ ha hact ↦ by
    rcases ha with ⟨y, hy, rfl⟩
    let eqv_h_inv := ((ex1GlobalAction R).carrier (ex1PG.inv h)).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    let eqv_h := ((ex1GlobalAction R).carrier h).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    have hsub : eqv_h_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom y, ⟨y, hy, rfl⟩⟩ = ⟨y, hy⟩ :=
      (RingEquiv.symm_apply_eq _).mpr rfl
    have hact' : (eqv_h (((ex1GlobalAction R).act h)
        (eqv_h_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom y, ⟨y, hy, rfl⟩⟩))).1 ∈
        ((ex1GlobalAction R).carrier (ex1PG.inv g)).map (ex1FuncIso R).toNonUnitalRingHom := hact
    rw [hsub] at hact'
    obtain ⟨z, hz, hzeq⟩ := hact'
    have hyz : ((ex1GlobalAction R).act h ⟨y, hy⟩).1 = z := (ex1FuncIso R).injective hzeq.symm
    exact ⟨y, (ex1GlobalAction R).preimage_subset hgh hy (hyz ▸ hz), rfl⟩
  act_comp := fun ⦃g h⦄ hgh ⦃a⦄ ha hha hgha ↦ by
    rcases ha with ⟨y, hy, rfl⟩
    let eqv_h_inv := ((ex1GlobalAction R).carrier (ex1PG.inv h)).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    let eqv_h := ((ex1GlobalAction R).carrier h).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    let eqv_g_inv := ((ex1GlobalAction R).carrier (ex1PG.inv g)).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    let eqv_g := ((ex1GlobalAction R).carrier g).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    let eqv_gh_inv := ((ex1GlobalAction R).carrier
      (ex1PG.inv (ex1PG.mul g h hgh))).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    let eqv_gh := ((ex1GlobalAction R).carrier (ex1PG.mul g h hgh)).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    have hsub_h : eqv_h_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom y, ⟨y, hy, rfl⟩⟩ = ⟨y, hy⟩ :=
      (RingEquiv.symm_apply_eq _).mpr rfl
    have hy_gh : y ∈ (ex1GlobalAction R).carrier (ex1PG.inv (ex1PG.mul g h hgh)) := by
      obtain ⟨z, hz, hzeq⟩ := hgha
      exact (ex1FuncIso R).injective hzeq ▸ hz
    have hsub_gh : eqv_gh_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom y, hgha⟩ = ⟨y, hy_gh⟩ :=
      (RingEquiv.symm_apply_eq _).mpr rfl
    let b_h := (eqv_h (((ex1GlobalAction R).act h)
      (eqv_h_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom y, ⟨y, hy, rfl⟩⟩))).1
    have hb_h_eq : b_h = (ex1FuncIso R).toNonUnitalRingHom
        (((ex1GlobalAction R).act h ⟨y, hy⟩).1) := by
      dsimp only [b_h]; rw [hsub_h]; rfl
    have hhy_g : (((ex1GlobalAction R).act h ⟨y, hy⟩).1) ∈
        (ex1GlobalAction R).carrier (ex1PG.inv g) := by
      obtain ⟨w, hw, hweq⟩ := hha
      have hw_eq : w = ((ex1GlobalAction R).act h ⟨y, hy⟩).1 :=
        (ex1FuncIso R).injective (hweq.trans hb_h_eq)
      exact hw_eq ▸ hw
    have hsub_g : eqv_g_inv.symm ⟨b_h, hha⟩ = ⟨((ex1GlobalAction R).act h ⟨y, hy⟩).1, hhy_g⟩ := by
      apply (RingEquiv.symm_apply_eq _).mpr
      exact Subtype.ext hb_h_eq
    change (eqv_g (((ex1GlobalAction R).act g) (eqv_g_inv.symm ⟨b_h, hha⟩))).1 =
      (eqv_gh (((ex1GlobalAction R).act (ex1PG.mul g h hgh))
        (eqv_gh_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom y, hgha⟩))).1
    rw [hsub_g, hsub_gh]
    exact congrArg (ex1FuncIso R) ((ex1GlobalAction R).act_comp hgh hy hhy_g hy_gh)
  carrier_mono := fun ⦃g h⦄ hgh ⦃_⦄ ⟨y, hy, hyeq⟩ ↦
    ⟨y, (ex1GlobalAction R).carrier_mono hgh hy, hyeq⟩
  act_mono := fun ⦃g h⦄ hgh ⦃a⦄ hag hah ↦ by
    have ⟨yg, hyg, hygeq⟩ := hag
    have ⟨yh, hyh, hyheq⟩ := hah
    have hy_eq : yg = yh := (ex1FuncIso R).injective (hygeq.trans hyheq.symm)
    subst hy_eq; rcases hygeq with rfl
    let eqv_g_inv := ((ex1GlobalAction R).carrier (ex1PG.inv g)).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    let eqv_g := ((ex1GlobalAction R).carrier g).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    let eqv_h_inv := ((ex1GlobalAction R).carrier (ex1PG.inv h)).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    let eqv_h := ((ex1GlobalAction R).carrier h).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    have hsub_g : eqv_g_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom yg, hag⟩ = ⟨yg, hyg⟩ :=
      (RingEquiv.symm_apply_eq _).mpr rfl
    have hsub_h : eqv_h_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom yg, hah⟩ = ⟨yg, hyh⟩ :=
      (RingEquiv.symm_apply_eq _).mpr rfl
    change (eqv_g (((ex1GlobalAction R).act g)
        (eqv_g_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom yg, hag⟩))).1 =
      (eqv_h (((ex1GlobalAction R).act h)
        (eqv_h_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom yg, hah⟩))).1
    rw [hsub_g, hsub_h]
    exact congrArg (ex1FuncIso R) ((ex1GlobalAction R).act_mono hgh hyg hyh)

private lemma ex1FuncMinimalGlobalization_actVal (g : Ex1Groupoid) (y : R × R × R)
    (hy : y ∈ (ex1GlobalAction R).carrier (ex1PG.inv g)) :
    (ex1FuncMinimalGlobalization R).actVal g (ex1FuncIso R y) ⟨y, hy, rfl⟩ =
      ex1FuncIso R ((ex1GlobalAction R).actVal g y hy) := by
  let eqv_g_inv := ((ex1GlobalAction R).carrier (ex1PG.inv g)).equivMapOfInjective
    (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
  let eqv_g := ((ex1GlobalAction R).carrier g).equivMapOfInjective
    (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
  have hsub : eqv_g_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom y, ⟨y, hy, rfl⟩⟩ = ⟨y, hy⟩ :=
    (RingEquiv.symm_apply_eq _).mpr rfl
  rw [PartialGroupoidAction.actVal_def]
  change (eqv_g (((ex1GlobalAction R).act g)
    (eqv_g_inv.symm ⟨(ex1FuncIso R).toNonUnitalRingHom y, ⟨y, hy, rfl⟩⟩))).1 = _
  rw [hsub]; rfl

private noncomputable def ex1FuncEmb (u : ex1PG.identities) :
    (ex1RestrictedAction R).carrier u.1 →ₙ+* (ex1FuncMinimalGlobalization R).carrier u.1 :=
  ((((ex1GlobalAction R).carrier u.1).equivMapOfInjective
    (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)).toNonUnitalRingHom).comp
    ((ex1IsMinimalGlobalization_original R).emb u)

private lemma ex1Func_min_span_eq (g : Ex1Groupoid) :
    ((ex1FuncMinimalGlobalization R).carrier g).toAddSubgroup =
      AddSubgroup.closure {b : ↥(ex1FuncTotal R) | ∃ (h : Ex1Groupoid)
        (_ : ex1PG.ran h = ex1PG.ran g) (d : (ex1RestrictedAction R).carrier (ex1PG.dom h)),
        b = (ex1FuncMinimalGlobalization R).actVal h
          (ex1FuncEmb R ⟨ex1PG.dom h, ex1PG.isIdentity_dom h⟩ d).1
          (mem_inv_of_mem_dom_id (ex1FuncMinimalGlobalization R).toPartialGroupoidAction
            (fun x ↦ by
              change ((ex1GlobalAction R).carrier x).map _ =
                ((ex1GlobalAction R).carrier (ex1PG.ran x)).map _
              rw [ex1GlobalAction_isGlobal R x]) h
            (ex1FuncEmb R ⟨ex1PG.dom h, ex1PG.isIdentity_dom h⟩ d).2)} := by
  have hglob : ∀ x : Ex1Groupoid,
      (ex1FuncMinimalGlobalization R).carrier x =
        (ex1FuncMinimalGlobalization R).carrier (ex1PG.ran x) := fun x ↦ by
    change ((ex1GlobalAction R).carrier x).map _ =
      ((ex1GlobalAction R).carrier (ex1PG.ran x)).map _
    rw [ex1GlobalAction_isGlobal R x]
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    have hy_add : y ∈ ((ex1GlobalAction R).carrier g).toAddSubgroup := hy
    clear hy
    rw [(ex1IsMinimalGlobalization_original R).min_span_eq g] at hy_add
    induction hy_add using AddSubgroup.closure_induction with
    | mem b hb =>
      obtain ⟨h, hrh, d, rfl⟩ := hb
      refine AddSubgroup.subset_closure ⟨h, hrh, d, ?_⟩
      exact (ex1FuncMinimalGlobalization_actVal R h _
        (mem_inv_of_mem_dom_id (ex1GlobalAction R).toPartialGroupoidAction
          (ex1GlobalAction_isGlobal R) h
          ((ex1IsMinimalGlobalization_original R).emb
            ⟨ex1PG.dom h, ex1PG.isIdentity_dom h⟩ d).2)).symm
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact AddSubgroup.add_mem _ ih₁ ih₂
    | neg _ _ ih => rw [map_neg]; exact AddSubgroup.neg_mem _ ih
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro b ⟨h, hrh, d, rfl⟩
    change _ ∈ (ex1FuncMinimalGlobalization R).carrier g
    rw [hglob g, ← hrh, ← hglob h]
    exact (ex1FuncMinimalGlobalization R).actVal_mem h _ _

/-- `ex1FuncMinimalGlobalization R` is a minimal ordered globalization of
`ex1RestrictedAction R` with embeddings $\psi_{r(s)}(a e_2 + b e_3) = (a e_2, a e_2, a e_2 + b e_3,
a e_2, a e_2)$ and $\psi_{d(s)}(a e_2) = \psi_e(a e_2) = (a e_2, a e_2, a e_2, a e_2, a e_2)$. -/
noncomputable def ex1IsMinimalGlobalization_func :
    IsMinimalGlobalization ex1PG_isInductive.toIsOrderedGroupoid (ex1RestrictedAction R)
      ↥(ex1FuncTotal R) (ex1FuncMinimalGlobalization R) where
  isGlobal g := by
    change ((ex1GlobalAction R).carrier g).map _ =
      ((ex1GlobalAction R).carrier (ex1PG.ran g)).map _
    rw [ex1GlobalAction_isGlobal R g]
  emb := ex1FuncEmb R
  emb_injective u :=
    (((ex1GlobalAction R).carrier u.1).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)).injective.comp
      ((ex1IsMinimalGlobalization_original R).emb_injective u)
  emb_ideal u b a := by
    let eqv := ((ex1GlobalAction R).carrier u.1).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    obtain ⟨b₀, rfl⟩ := eqv.surjective b
    obtain ⟨⟨aL, haL⟩, ⟨aR, haR⟩⟩ :=
      (ex1IsMinimalGlobalization_original R).emb_ideal u b₀ a
    exact ⟨⟨aL, by
              change eqv ((ex1IsMinimalGlobalization_original R).emb u aL) =
                eqv b₀ * eqv ((ex1IsMinimalGlobalization_original R).emb u a)
              rw [haL, map_mul]⟩,
           ⟨aR, by
              change eqv ((ex1IsMinimalGlobalization_original R).emb u aR) =
                eqv ((ex1IsMinimalGlobalization_original R).emb u a) * eqv b₀
              rw [haR, map_mul]⟩⟩
  emb_carrier g := by
    let eRan : ex1PG.identities := ⟨ex1PG.ran g, ex1PG.isIdentity_ran g⟩
    let eDom : ex1PG.identities := ⟨ex1PG.dom g, ex1PG.isIdentity_dom g⟩
    let eqv_ran := ((ex1GlobalAction R).carrier eRan.1).equivMapOfInjective
      (ex1FuncIso R).toNonUnitalRingHom (ex1FuncIso_hom_inj R)
    ext b
    obtain ⟨b₀, rfl⟩ := eqv_ran.surjective b
    have h0 := Set.ext_iff.mp ((ex1IsMinimalGlobalization_original R).emb_carrier g) b₀
    constructor
    · rintro ⟨a, ha, heq⟩
      have hb₀ : (ex1IsMinimalGlobalization_original R).emb eRan a = b₀ :=
        eqv_ran.injective heq
      obtain ⟨⟨a', ha'⟩, ⟨d, hd⟩⟩ := h0.mp ⟨a, ha, hb₀⟩
      refine ⟨⟨a', congrArg eqv_ran ha'⟩, ⟨d, ?_⟩⟩
      change (ex1FuncMinimalGlobalization R).actVal g
        (ex1FuncIso R ((ex1IsMinimalGlobalization_original R).emb eDom d).1) _ =
        ex1FuncIso R b₀.1
      exact (ex1FuncMinimalGlobalization_actVal R g _
        (mem_inv_of_mem_dom_id (ex1GlobalAction R).toPartialGroupoidAction
          (ex1GlobalAction_isGlobal R) g
          ((ex1IsMinimalGlobalization_original R).emb eDom d).2)).trans
        (congrArg (ex1FuncIso R) hd)
    · rintro ⟨⟨a', ha'⟩, ⟨d, hd⟩⟩
      have ha₀ : (ex1IsMinimalGlobalization_original R).emb eRan a' = b₀ := eqv_ran.injective ha'
      have hd₀ : (ex1GlobalAction R).actVal g
          ((ex1IsMinimalGlobalization_original R).emb eDom d).1
          (mem_inv_of_mem_dom_id (ex1GlobalAction R).toPartialGroupoidAction
            (ex1GlobalAction_isGlobal R) g
            ((ex1IsMinimalGlobalization_original R).emb eDom d).2) = b₀.1 := by
        apply (ex1FuncIso R).injective
        exact (ex1FuncMinimalGlobalization_actVal R g _ _).symm.trans hd
      obtain ⟨a, ha, hab₀⟩ := h0.mpr ⟨⟨a', ha₀⟩, ⟨d, hd₀⟩⟩
      exact ⟨a, ha, congrArg eqv_ran hab₀⟩
  emb_equivariant g a ha := by
    let eDom : ex1PG.identities := ⟨ex1PG.dom g, ex1PG.isIdentity_dom g⟩
    exact (ex1FuncMinimalGlobalization_actVal R g _
      (mem_inv_of_mem_dom_id (ex1GlobalAction R).toPartialGroupoidAction
        (ex1GlobalAction_isGlobal R) g
        ((ex1IsMinimalGlobalization_original R).emb eDom
          ⟨a, (ex1RestrictedAction R).le_dom g ha⟩).2)).trans
      (congrArg (ex1FuncIso R) ((ex1IsMinimalGlobalization_original R).emb_equivariant g a ha))
  span_eq g := by
    have hglob : ∀ x : Ex1Groupoid,
        (ex1FuncMinimalGlobalization R).carrier x =
          (ex1FuncMinimalGlobalization R).carrier (ex1PG.ran x) := fun x ↦ by
      change ((ex1GlobalAction R).carrier x).map _ =
        ((ex1GlobalAction R).carrier (ex1PG.ran x)).map _
      rw [ex1GlobalAction_isGlobal R x]
    apply le_antisymm
    · rw [ex1Func_min_span_eq R g]
      exact AddSubgroup.closure_mono fun _ ⟨h, hrh, d, hb⟩ ↦ ⟨h, hrh.le, d, hb⟩
    · refine (AddSubgroup.closure_le _).mpr ?_
      rintro b ⟨h, hrh, d, rfl⟩
      change _ ∈ (ex1FuncMinimalGlobalization R).carrier g
      rw [hglob g]
      exact (ex1FuncMinimalGlobalization R).carrier_mono hrh
        ((hglob h) ▸ (ex1FuncMinimalGlobalization R).actVal_mem h _ _)
  min_span_eq := ex1Func_min_span_eq R

/-- Equivalence $\beta' \simeq \beta$ between the function-space minimal globalization and the
original global action on $B = R^3$, deduced from uniqueness of minimal globalizations. -/
theorem ex1FuncMinimalGlobalization_equiv :
    POActionEquiv (ex1FuncMinimalGlobalization R) (ex1GlobalAction R) :=
  poActionEquiv_of_isMinimalGlobalization ex1PG_isInductive.toIsOrderedGroupoid
    (ex1RestrictedAction_isUnital R).toIsPreunital
    (ex1IsMinimalGlobalization_func R) (ex1IsMinimalGlobalization_original R)

end Ex1AndEx2

end Papers.arxiv_2402_16758
