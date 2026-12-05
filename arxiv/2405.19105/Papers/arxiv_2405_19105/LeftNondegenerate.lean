module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19105.BasicExamples

/-!
# Reflections for Left Non-Degenerate Yang--Baxter Solutions

This module formalizes the first part of Section 2 ("Reflections for left non-degenerate
solutions") of Andrea Albano, Marzia Mazzotta, and Paola Stefanelli, *Reflections to set-theoretic
solutions of the Yang-Baxter equation* (`arXiv:2405.19105`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

It covers the characterization of $\lambda$-centralizing reflections via the derived left shelf and
left derived solution (`prop:refl-lnd`, `cor:der-left`), the finite idempotent-shelf counterexample
failing to be an endomorphism, left multiplications as reflections (`moltipl_rifl_shelf`), the
bijective specialization (`cor:refl_bilnd`), left averaging operators on racks, and commuting
compositions of $\lambda$-centralizing reflections.

## Main declarations

- `Papers.«arxiv-2405.19105».isReflection_iff_leftDerivedOp_of_isLambdaCentralizing`,
  `Papers.«arxiv-2405.19105».isReflection_iff_leftDerivedSol_of_isLambdaCentralizing`:
  derived shelf and left derived solution characterizations (`prop:refl-lnd`, `cor:der-left`).
- `Papers.«arxiv-2405.19105».isReflection_exIdempShelfKappa`,
  `Papers.«arxiv-2405.19105».exists_not_map_act_exIdempShelfKappa`:
  3-element idempotent shelf reflection failing to be a shelf endomorphism.
- `Papers.«arxiv-2405.19105».isReflection_leftShelfSol_leftMul_threefold`: three-way equivalence
  for $L_a \in \mathcal{K}(S, r_\triangleright)$ (`moltipl_rifl_shelf`).
- `Papers.«arxiv-2405.19105».isReflection_iff_leftDerivedOp_hom_of_bijective`,
  `Papers.«arxiv-2405.19105».involutiveAutOfReflection`,
  `Papers.«arxiv-2405.19105».IsLeftAveragingOp`,
  `Papers.«arxiv-2405.19105».isLambdaCentralizing_comp_and_isReflection_of_comm`:
  bijective specialization (`cor:refl_bilnd`), averaging operators, and commuting compositions.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles
open scoped Papers.arxiv_2405_19105

/-! ### Left Shelf Solution Helpers and Theorem `prop:refl-lnd` -/

section LeftNondegenerateCharacterization

/-- Every map `κ : S → S` is `λ`-centralizing for `leftShelfSol S`. -/
theorem isLambdaCentralizing_leftShelfSol (S : Type*) [Shelf S] (κ : S → S) :
    IsLambdaCentralizing (leftShelfSol S) κ :=
  fun _ _ ↦ rfl

/-- Every map `κ : X → X` is `λ`-centralizing for `leftDerivedSol hl`. -/
theorem isLambdaCentralizing_leftDerivedSol {X : Type*} {r : X × X → X × X}
    (hl : IsLeftNondegenerate r) (κ : X → X) :
    IsLambdaCentralizing (leftDerivedSol hl) κ :=
  fun _ _ ↦ rfl

/-- The left derived operation of `leftShelfSol S` coincides with `x ◃ y`. -/
theorem leftDerivedOp_leftShelfSol (S : Type*) [Shelf S] (x y : S) :
    leftDerivedOp (isLeftNondegenerateYBESolution_leftShelfSol S).2 x y = x ◃ y := by
  rw [leftDerivedOp_def]
  have hsymm :
      (ybeLeftEquiv (isLeftNondegenerateYBESolution_leftShelfSol S).2 y).symm x = x :=
    (ybeLeftEquiv (isLeftNondegenerateYBESolution_leftShelfSol S).2 y).symm_apply_eq.mpr rfl
  rw [hsymm]
  rfl

/-- The left derived operation of `leftDerivedSol hsol.2` coincides with `leftDerivedOp hsol.2`. -/
theorem leftDerivedOp_leftDerivedSol {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (x y : X) :
    leftDerivedOp (isLeftNondegenerateYBESolution_leftDerivedSol hsol).2 x y =
      leftDerivedOp hsol.2 x y := by
  rw [leftDerivedOp_def]
  have hsymm :
      (ybeLeftEquiv (isLeftNondegenerateYBESolution_leftDerivedSol hsol).2 y).symm x = x :=
    (ybeLeftEquiv (isLeftNondegenerateYBESolution_leftDerivedSol hsol).2 y).symm_apply_eq.mpr rfl
  rw [hsymm]
  rfl

private theorem ybeLeftEquiv_symm_comm_of_isLambdaCentralizing {X : Type*} {r : X × X → X × X}
    (hl : IsLeftNondegenerate r) {κ : X → X} (hcent : IsLambdaCentralizing r κ) (x y : X) :
    (ybeLeftEquiv hl x).symm (κ y) = κ ((ybeLeftEquiv hl x).symm y) := by
  apply (ybeLeftEquiv hl x).injective
  simp only [ybeLeftEquiv_apply]
  rw [ybeLeft_ybeLeftEquiv_symm, hcent x ((ybeLeftEquiv hl x).symm y), ybeLeft_ybeLeftEquiv_symm]

private theorem reflT_eq_of_isLambdaCentralizing {X : Type*} {r : X × X → X × X}
    (hl : IsLeftNondegenerate r) {κ : X → X} (hcent : IsLambdaCentralizing r κ) (x y : X) :
    reflT r κ x y = κ (leftDerivedOp hl (ybeLeft r x y) x) := by
  rw [reflT_apply, hcent, ybeRight_eq_leftDerivedOp hl x y, ybeLeft_ybeLeftEquiv_symm]

private theorem kappa_reflQ_eq_of_isLambdaCentralizing {X : Type*} {r : X × X → X × X}
    (hl : IsLeftNondegenerate r) {κ : X → X} (hcent : IsLambdaCentralizing r κ) (x y : X) :
    κ (reflQ r κ x y) =
      (ybeLeftEquiv hl (reflT r κ x y)).symm
        (κ (leftDerivedOp hl (reflT r κ x y) (ybeLeft r x y))) := by
  rw [reflQ_apply, ybeRight_eq_leftDerivedOp hl (ybeLeft r x y) (κ (ybeRight r y x)), reflT_apply,
    ← ybeLeftEquiv_symm_comm_of_isLambdaCentralizing hl hcent]

private theorem reflQ_apply_eq {X : Type*} {r : X × X → X × X} (hl : IsLeftNondegenerate r)
    (κ : X → X) (x y : X) :
    reflQ r κ x y =
      (ybeLeftEquiv hl (reflT r κ x y)).symm
        (leftDerivedOp hl (reflT r κ x y) (ybeLeft r x y)) := by
  rw [reflQ_apply, ybeRight_eq_leftDerivedOp hl (ybeLeft r x y) (κ (ybeRight r y x)), reflT_apply]

/-- Characterization of $\lambda$-centralizing reflections for a left non-degenerate solution
(`\label{prop:refl-lnd}`). -/
theorem isReflection_iff_leftDerivedOp_of_isLambdaCentralizing {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) {κ : X → X} (hcent : IsLambdaCentralizing r κ) :
    IsReflection r κ ↔
      (∀ x y : X, κ (leftDerivedOp hsol.2 x y) = κ (leftDerivedOp hsol.2 (κ x) y)) ∧
      (∀ x y : X,
        κ (leftDerivedOp hsol.2 (leftDerivedOp hsol.2 x y) x) =
          leftDerivedOp hsol.2 (κ (leftDerivedOp hsol.2 x y)) (κ x)) := by
  obtain ⟨_, hl⟩ := hsol
  rw [isReflection_iff_reflT_reflQ]
  have ht_iff :
      (∀ x y : X, reflT r κ x (κ y) = reflT r κ x y) ↔
        ∀ x y : X, κ (leftDerivedOp hl x y) = κ (leftDerivedOp hl (κ x) y) := by
    constructor
    · intro ht x y
      obtain ⟨z, hz⟩ := (hl y).2 x
      have htz := ht y z
      rw [reflT_eq_of_isLambdaCentralizing hl hcent, reflT_eq_of_isLambdaCentralizing hl hcent,
        hcent y z, hz] at htz
      exact htz.symm
    · intro h1 x y
      rw [reflT_eq_of_isLambdaCentralizing hl hcent, reflT_eq_of_isLambdaCentralizing hl hcent,
        hcent x y]
      exact (h1 (ybeLeft r x y) x).symm
  rw [ht_iff]
  constructor
  · rintro ⟨h1, hq⟩
    refine ⟨h1, fun x y ↦ ?_⟩
    obtain ⟨z, hz⟩ := (hl y).2 x
    have hqz := hq y z
    have htz : reflT r κ y (κ z) = reflT r κ y z := ht_iff.mpr h1 y z
    rw [reflQ_apply_eq hl κ y (κ z), kappa_reflQ_eq_of_isLambdaCentralizing hl hcent y z,
      htz] at hqz
    have hinner := (ybeLeftEquiv hl (reflT r κ y z)).symm.injective hqz
    rw [hcent y z, hz, reflT_eq_of_isLambdaCentralizing hl hcent, hz] at hinner
    rw [h1 (leftDerivedOp hl x y) x]
    exact hinner.symm
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y ↦ ?_⟩
    have htxy : reflT r κ x (κ y) = reflT r κ x y := ht_iff.mpr h1 x y
    rw [reflQ_apply_eq hl κ x (κ y), kappa_reflQ_eq_of_isLambdaCentralizing hl hcent x y, htxy]
    congr 1
    rw [hcent x y, reflT_eq_of_isLambdaCentralizing hl hcent,
      ← h1 (leftDerivedOp hl (ybeLeft r x y) x) (ybeLeft r x y)]
    exact (h2 (ybeLeft r x y) x).symm

/-- Bundled `LeftDerived hsol` and `leftMul` phrasing of `\label{prop:refl-lnd}`. -/
theorem isReflection_iff_leftDerived_leftMul_of_isLambdaCentralizing
    {X : Type*} {r : X × X → X × X} (hsol : IsLeftNondegenerateYBESolution r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) :
    IsReflection r κ ↔
      (∀ x : LeftDerived hsol,
        ((LeftDerived.equiv hsol).symm ∘ κ ∘ LeftDerived.equiv hsol) ∘ leftMul x =
          ((LeftDerived.equiv hsol).symm ∘ κ ∘ LeftDerived.equiv hsol) ∘
            leftMul (.ofVal (κ x.val))) ∧
      (∀ x y : LeftDerived hsol,
        LeftDerived.ofVal (hsol := hsol) (κ (leftMul (leftMul x y) x).val) =
          leftMul (LeftDerived.ofVal (hsol := hsol) (κ (leftMul x y).val))
            (LeftDerived.ofVal (hsol := hsol) (κ x.val))) := by
  rw [isReflection_iff_leftDerivedOp_of_isLambdaCentralizing hsol hcent]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x ↦ funext fun y ↦ LeftDerived.ext (h1 x.val y.val),
      fun x y ↦ LeftDerived.ext (h2 x.val y.val)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x y ↦ congrArg LeftDerived.val (congr_fun (h1 (.ofVal x)) (.ofVal y)),
      fun x y ↦ congrArg LeftDerived.val (h2 (.ofVal x) (.ofVal y))⟩

/-- For an involutive left non-degenerate solution, the derived shelf is trivial, so
`\label{prop:refl-lnd}` specializes to sufficiency of $\lambda$-centralizing maps. -/
theorem isReflection_of_isLambdaCentralizing_of_involutive_via_leftDerived
    {X : Type*} {r : X × X → X × X} (hinv : IsInvolutiveYBESolution r)
    (hl : IsLeftNondegenerate r) {κ : X → X} (hcent : IsLambdaCentralizing r κ) :
    IsReflection r κ := by
  rw [isReflection_iff_leftDerivedOp_of_isLambdaCentralizing ⟨hinv.1, hl⟩ hcent]
  simp [leftDerivedOp_eq_of_involutive hinv hl]

/-- A $\lambda$-centralizing map for a left non-degenerate solution $r$ is a reflection for $r$
iff it is a reflection for `leftDerivedSol hsol.2` (`\label{cor:der-left}`). -/
theorem isReflection_iff_leftDerivedSol_of_isLambdaCentralizing
    {X : Type*} {r : X × X → X × X} (hsol : IsLeftNondegenerateYBESolution r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) :
    IsReflection r κ ↔ IsReflection (leftDerivedSol hsol.2) κ := by
  rw [isReflection_iff_leftDerivedOp_of_isLambdaCentralizing hsol hcent,
    isReflection_iff_leftDerivedOp_of_isLambdaCentralizing
      (isLeftNondegenerateYBESolution_leftDerivedSol hsol)
      (isLambdaCentralizing_leftDerivedSol hsol.2 κ)]
  simp only [leftDerivedOp_leftDerivedSol hsol]

/-! ### Example of a Reflection Failing to Be a Shelf Endomorphism -/

/-- The idempotent map $f = 122$ (`![0, 1, 1]`) on `Fin 3` from Section 2 (`\label{ex_shelf}`-2). -/
def exIdempShelfMap : Fin 3 → Fin 3 := ![0, 1, 1]

lemma exIdempShelfMap_def : exIdempShelfMap = ![0, 1, 1] := rfl

lemma exIdempShelfMap_idem (x : Fin 3) :
    exIdempShelfMap (exIdempShelfMap x) = exIdempShelfMap x := by
  fin_cases x <;> decide

/-- The map $\kappa = 112$ (`![0, 0, 1]`) on `IdempLeftShelf exIdempShelfMap_idem`. -/
def exIdempShelfKappa :
    IdempLeftShelf exIdempShelfMap_idem → IdempLeftShelf exIdempShelfMap_idem :=
  fun x ↦ .ofVal (![0, 0, 1] x.val)

lemma exIdempShelfKappa_def :
    exIdempShelfKappa = fun x ↦ .ofVal (![0, 0, 1] x.val) := rfl

@[simp, grind =] lemma exIdempShelfKappa_val (x : IdempLeftShelf exIdempShelfMap_idem) :
    (exIdempShelfKappa x).val = ![0, 0, 1] x.val := rfl

/-- `exIdempShelfKappa` (`![0, 0, 1]`) is a reflection for `leftShelfSol` on
`IdempLeftShelf exIdempShelfMap_idem` (Section 2 example). -/
theorem isReflection_exIdempShelfKappa :
    IsReflection (leftShelfSol (IdempLeftShelf exIdempShelfMap_idem)) exIdempShelfKappa := by
  rw [isReflection_iff_leftDerivedOp_of_isLambdaCentralizing
    (isLeftNondegenerateYBESolution_leftShelfSol _)
    (isLambdaCentralizing_leftShelfSol _ _)]
  simp only [leftDerivedOp_leftShelfSol]
  have h1 : ∀ a : Fin 3,
      (![0, 0, 1] : Fin 3 → Fin 3) (exIdempShelfMap a) =
        (![0, 0, 1] : Fin 3 → Fin 3) (exIdempShelfMap ((![0, 0, 1] : Fin 3 → Fin 3) a)) := by
    decide
  have h2 : ∀ a : Fin 3,
      (![0, 0, 1] : Fin 3 → Fin 3) (exIdempShelfMap (exIdempShelfMap a)) =
        exIdempShelfMap ((![0, 0, 1] : Fin 3 → Fin 3) (exIdempShelfMap a)) := by
    decide
  exact ⟨fun x _ ↦ IdempLeftShelf.ext (by simpa using h1 x.val),
    fun x _ ↦ IdempLeftShelf.ext (by simpa using h2 x.val)⟩

/-- `exIdempShelfKappa` is not a shelf endomorphism of `IdempLeftShelf exIdempShelfMap_idem`. -/
theorem exists_not_map_act_exIdempShelfKappa :
    ∃ x y : IdempLeftShelf exIdempShelfMap_idem,
      exIdempShelfKappa (x ◃ y) ≠ exIdempShelfKappa x ◃ exIdempShelfKappa y :=
  ⟨.ofVal 2, .ofVal 0, fun h ↦ absurd (congrArg IdempLeftShelf.val h) (by decide)⟩

end LeftNondegenerateCharacterization

/-! ### Left Multiplications as Reflections (`moltipl_rifl_shelf`) -/

section LeftMulReflections

/-- Equivalence between (1) and (2) of `\label{moltipl_rifl_shelf}` in `S →◃ S`. -/
theorem isReflection_leftShelfSol_leftMul_iff_mul_leftMul {S : Type*} [Shelf S] (a : S) :
    IsReflection (leftShelfSol S) (leftMul a) ↔
      ∀ x : S, leftMul a * leftMul x = leftMul a * leftMul (a ◃ x) := by
  rw [isReflection_iff_leftDerivedOp_of_isLambdaCentralizing
    (isLeftNondegenerateYBESolution_leftShelfSol S)
    (isLambdaCentralizing_leftShelfSol S _)]
  simp only [leftDerivedOp_leftShelfSol, leftMul_apply]
  refine ⟨fun ⟨h1, _⟩ x ↦ by ext y; exact h1 x y,
    fun h ↦ ⟨fun x y ↦ DFunLike.congr_fun (h x) y, fun x y ↦ ?_⟩⟩
  rw [Shelf.self_distrib, Shelf.self_distrib, Shelf.self_distrib]

/-- Pointwise form of condition (2) in `\label{moltipl_rifl_shelf}`. -/
theorem isReflection_leftShelfSol_leftMul_iff_forall {S : Type*} [Shelf S] (a : S) :
    IsReflection (leftShelfSol S) (leftMul a) ↔
      ∀ x y : S, a ◃ (x ◃ y) = a ◃ ((a ◃ x) ◃ y) := by
  rw [isReflection_leftShelfSol_leftMul_iff_mul_leftMul]
  exact ⟨fun h x y ↦ DFunLike.congr_fun (h x) y, fun h x ↦ by ext y; exact h x y⟩

/-- Equivalence between (2) and (3) of `\label{moltipl_rifl_shelf}` via self-distributivity. -/
theorem leftMul_mul_leftMul_iff_comm {S : Type*} [Shelf S] (a : S) :
    (∀ x : S, leftMul a * leftMul x = leftMul a * leftMul (a ◃ x)) ↔
      ∀ x : S, leftMul (a ◃ x) * leftMul a = leftMul a * leftMul (a ◃ x) := by
  have hsd : ∀ x : S, leftMul a * leftMul x = leftMul (a ◃ x) * leftMul a := fun x ↦ by
    ext y; exact Shelf.self_distrib
  refine forall_congr' fun x ↦ ?_
  rw [hsd x]

/-- Equivalence between (1) and (3) of `\label{moltipl_rifl_shelf}`. -/
theorem isReflection_leftShelfSol_leftMul_iff_comm {S : Type*} [Shelf S] (a : S) :
    IsReflection (leftShelfSol S) (leftMul a) ↔
      ∀ x : S, leftMul (a ◃ x) * leftMul a = leftMul a * leftMul (a ◃ x) :=
  (isReflection_leftShelfSol_leftMul_iff_mul_leftMul a).trans (leftMul_mul_leftMul_iff_comm a)

/-- Three-way equivalence `\label{moltipl_rifl_shelf}` characterizing when $L_a$ is a reflection
for $r_\triangleright$. -/
theorem isReflection_leftShelfSol_leftMul_threefold {S : Type*} [Shelf S] (a : S) :
    (IsReflection (leftShelfSol S) (leftMul a) ↔
      ∀ x : S, leftMul a * leftMul x = leftMul a * leftMul (a ◃ x)) ∧
    ((∀ x : S, leftMul a * leftMul x = leftMul a * leftMul (a ◃ x)) ↔
      ∀ x : S, leftMul (a ◃ x) * leftMul a = leftMul a * leftMul (a ◃ x)) ∧
    (IsReflection (leftShelfSol S) (leftMul a) ↔
      ∀ x : S, leftMul (a ◃ x) * leftMul a = leftMul a * leftMul (a ◃ x)) :=
  ⟨isReflection_leftShelfSol_leftMul_iff_mul_leftMul a,
    leftMul_mul_leftMul_iff_comm a,
    isReflection_leftShelfSol_leftMul_iff_comm a⟩

end LeftMulReflections

/-! ### Bijective Left Non-Degenerate Solutions (`cor:refl_bilnd`), Averaging, Composition -/

section BijectiveLeftNondegenerate

/-- Characterization of $\lambda$-centralizing reflections for a bijective left non-degenerate
solution (`\label{cor:refl_bilnd}`): $\kappa \in \End(X, \triangleright_r)$ with
$\kappa L_x = \kappa L_{\kappa(x)}$. -/
theorem isReflection_iff_leftDerivedOp_hom_of_bijective {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) :
    IsReflection r κ ↔
      (∀ x y : X, κ (leftDerivedOp hsol.2 x y) = leftDerivedOp hsol.2 (κ x) (κ y)) ∧
      (∀ x y : X, κ (leftDerivedOp hsol.2 x y) = κ (leftDerivedOp hsol.2 (κ x) y)) := by
  rw [isReflection_iff_leftDerivedOp_of_isLambdaCentralizing hsol hcent]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x y ↦ ?_, h1⟩
    obtain ⟨z, hz⟩ := (bijective_leftDerivedOp hsol.2 hbij y).2 x
    have h2' := h2 y z
    rwa [hz] at h2'
  · rintro ⟨hmap, h1⟩
    exact ⟨h1, fun x y ↦ hmap (leftDerivedOp hsol.2 x y) x⟩

/-- Bundled `LeftDerivedRack hsol hbij` `ShelfHom` phrasing of `\label{cor:refl_bilnd}`. -/
theorem isReflection_iff_exists_shelfHom_leftDerivedRack {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) :
    IsReflection r κ ↔
      ∃ f : LeftDerivedRack hsol hbij →◃ LeftDerivedRack hsol hbij,
        (∀ x : LeftDerivedRack hsol hbij, (f x).val = κ x.val) ∧
        ∀ x : LeftDerivedRack hsol hbij, f * leftMul x = f * leftMul (f x) := by
  rw [isReflection_iff_leftDerivedOp_hom_of_bijective hsol hbij hcent]
  constructor
  · rintro ⟨hmap, h1⟩
    exact ⟨⟨fun x ↦ .ofVal (κ x.val), fun {x y} ↦ LeftDerivedRack.ext (hmap x.val y.val)⟩,
      fun _ ↦ rfl, fun x ↦ by ext y; exact h1 x.val y.val⟩
  · rintro ⟨f, hfval, hmul⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h := congrArg LeftDerivedRack.val
        (f.map_act (x := LeftDerivedRack.ofVal x) (y := LeftDerivedRack.ofVal y))
      simpa only [LeftDerivedRack.act_val, hfval] using h
    · have h := congrArg LeftDerivedRack.val (DFunLike.congr_fun (hmul (.ofVal x)) (.ofVal y))
      simpa only [shelfHom_mul_apply, leftMul_apply, LeftDerivedRack.act_val, hfval] using h

/-- An involutive $\lambda$-centralizing reflection of a bijective left non-degenerate solution
induces an involutive automorphism of `LeftDerivedRack hsol hbij` (`\label{cor:refl_bilnd}`, 1). -/
def involutiveAutOfReflection {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) (hrefl : IsReflection r κ)
    (hinv : Function.Involutive κ) :
    LeftDerivedRack hsol hbij ≃◃ LeftDerivedRack hsol hbij where
  toFun x := .ofVal (κ x.val)
  invFun x := .ofVal (κ x.val)
  left_inv x := LeftDerivedRack.ext (hinv x.val)
  right_inv x := LeftDerivedRack.ext (hinv x.val)
  map_act' {x y} := LeftDerivedRack.ext <|
    ((isReflection_iff_leftDerivedOp_hom_of_bijective hsol hbij hcent).mp hrefl).1 x.val y.val

@[simp, grind =] lemma involutiveAutOfReflection_val {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) (hrefl : IsReflection r κ)
    (hinv : Function.Involutive κ) (x : LeftDerivedRack hsol hbij) :
    (involutiveAutOfReflection hsol hbij hcent hrefl hinv x).val = κ x.val := rfl

theorem involutiveAutOfReflection_involutive {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) (hrefl : IsReflection r κ)
    (hinv : Function.Involutive κ) :
    Function.Involutive (involutiveAutOfReflection hsol hbij hcent hrefl hinv) :=
  fun x ↦ LeftDerivedRack.ext (hinv x.val)

/-- A $\lambda$-centralizing map $\kappa$ of a bijective left non-degenerate solution is an
idempotent reflection iff it is an idempotent endomorphism of $(X, \triangleright_r)$
(`\label{cor:refl_bilnd}`, 2). -/
theorem isReflection_and_comp_self_iff_of_bijective {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ : X → X} (hcent : IsLambdaCentralizing r κ) :
    (IsReflection r κ ∧ κ ∘ κ = κ) ↔
      (∀ x y : X, κ (leftDerivedOp hsol.2 x y) = leftDerivedOp hsol.2 (κ x) (κ y)) ∧
        κ ∘ κ = κ := by
  rw [isReflection_iff_leftDerivedOp_hom_of_bijective hsol hbij hcent]
  refine ⟨fun ⟨⟨hmap, _⟩, hid⟩ ↦ ⟨hmap, hid⟩, fun ⟨hmap, hid⟩ ↦ ⟨⟨hmap, fun x y ↦ ?_⟩, hid⟩⟩
  have hxx : κ (κ x) = κ x := congrFun hid x
  calc κ (leftDerivedOp hsol.2 x y)
      = leftDerivedOp hsol.2 (κ x) (κ y) := hmap x y
    _ = leftDerivedOp hsol.2 (κ (κ x)) (κ y) := by rw [hxx]
    _ = κ (leftDerivedOp hsol.2 (κ x) y) := (hmap (κ x) y).symm

/-- A map $A : R \to R$ on a rack $R$ is a left averaging operator if
$A(x) \triangleright A(y) = A(A(x) \triangleright y)$ for all $x, y \in R$. -/
def IsLeftAveragingOp {R : Type*} [Rack R] (A : R → R) : Prop :=
  ∀ x y : R, A x ◃ A y = A (A x ◃ y)

lemma isLeftAveragingOp_def {R : Type*} [Rack R] (A : R → R) :
    IsLeftAveragingOp A = ∀ x y : R, A x ◃ A y = A (A x ◃ y) := rfl

@[simp, grind =] lemma isLeftAveragingOp_iff {R : Type*} [Rack R] (A : R → R) :
    IsLeftAveragingOp A ↔ ∀ x y : R, A x ◃ A y = A (A x ◃ y) := Iff.rfl

/-- A rack endomorphism $A \in \End(R, \triangleright)$ is a left averaging operator iff
$A(x \triangleright y) = A(A(x) \triangleright y)$ for all $x, y \in R$ (Section 2 Remark). -/
theorem isLeftAveragingOp_shelfHom_iff {R : Type*} [Rack R] (A : R →◃ R) :
    IsLeftAveragingOp (A : R → R) ↔ ∀ x y : R, A (x ◃ y) = A (A x ◃ y) := by
  simp only [isLeftAveragingOp_iff, ← A.map_act]

/-- Composition of commuting $\lambda$-centralizing reflections for a bijective left non-degenerate
solution is again a $\lambda$-centralizing reflection (Section 2 Composition Remark). -/
theorem isLambdaCentralizing_comp_and_isReflection_of_comm {X : Type*} {r : X × X → X × X}
    (hsol : IsLeftNondegenerateYBESolution r) (hbij : Function.Bijective r)
    {κ₁ κ₂ : X → X} (hcent1 : IsLambdaCentralizing r κ₁) (hcent2 : IsLambdaCentralizing r κ₂)
    (hrefl1 : IsReflection r κ₁) (hrefl2 : IsReflection r κ₂) (hcomm : κ₁ ∘ κ₂ = κ₂ ∘ κ₁) :
    IsLambdaCentralizing r (κ₁ ∘ κ₂) ∧ IsReflection r (κ₁ ∘ κ₂) := by
  have hcent : IsLambdaCentralizing r (κ₁ ∘ κ₂) := fun x y ↦ by
    rw [Function.comp_apply, hcent1, hcent2]; rfl
  refine ⟨hcent, ?_⟩
  rw [isReflection_iff_leftDerivedOp_hom_of_bijective hsol hbij hcent]
  have ⟨hmap1, h1⟩ := (isReflection_iff_leftDerivedOp_hom_of_bijective hsol hbij hcent1).mp hrefl1
  have ⟨hmap2, h2⟩ := (isReflection_iff_leftDerivedOp_hom_of_bijective hsol hbij hcent2).mp hrefl2
  refine ⟨fun x y ↦ by simp only [Function.comp_apply, hmap2, hmap1], fun x y ↦ ?_⟩
  calc (κ₁ ∘ κ₂) (leftDerivedOp hsol.2 x y)
      = κ₁ (κ₂ (leftDerivedOp hsol.2 (κ₂ x) y)) := by simp only [Function.comp_apply, h2 x y]
    _ = κ₂ (κ₁ (leftDerivedOp hsol.2 (κ₂ x) y)) := congrFun hcomm _
    _ = κ₂ (κ₁ (leftDerivedOp hsol.2 (κ₁ (κ₂ x)) y)) := by rw [h1 (κ₂ x) y]
    _ = (κ₁ ∘ κ₂) (leftDerivedOp hsol.2 ((κ₁ ∘ κ₂) x) y) := (congrFun hcomm _).symm

/-- Non-commuting reflections $\kappa_2 = ![0, 0, 2]$ and $\kappa_3 = ![1, 0, 2]$ in `ex123Sol`
whose compositions in both orders are still reflections (Section 2 Composition Remark). -/
theorem ex123Sol_noncomm_comp_reflections :
    IsReflection ex123Sol ![0, 0, 2] ∧
    IsReflection ex123Sol ![1, 0, 2] ∧
    ![0, 0, 2] ∘ ![1, 0, 2] = (![0, 0, 2] : Fin 3 → Fin 3) ∧
    ![1, 0, 2] ∘ ![0, 0, 2] = (![1, 1, 2] : Fin 3 → Fin 3) ∧
    (![0, 0, 2] : Fin 3 → Fin 3) ∘ ![1, 0, 2] ≠ ![1, 0, 2] ∘ ![0, 0, 2] ∧
    IsReflection ex123Sol (![0, 0, 2] ∘ ![1, 0, 2]) ∧
    IsReflection ex123Sol (![1, 0, 2] ∘ ![0, 0, 2]) := by
  have hc23 : (![0, 0, 2] : Fin 3 → Fin 3) ∘ ![1, 0, 2] = ![0, 0, 2] := by decide
  have hc32 : (![1, 0, 2] : Fin 3 → Fin 3) ∘ ![0, 0, 2] = ![1, 1, 2] := by decide
  refine ⟨(isReflection_ex123Sol_iff _).mpr (Or.inr (Or.inl rfl)),
    (isReflection_ex123Sol_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))),
    hc23, hc32, by decide, ?_, ?_⟩
  · rw [hc23]; exact (isReflection_ex123Sol_iff _).mpr (Or.inr (Or.inl rfl))
  · rw [hc32]; exact (isReflection_ex123Sol_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- Pair of $\lambda$-centralizing reflections on `Fin 3` for `leftProjSol` (`exs_riflessioni`-3)
whose composition is not idempotent, hence not a reflection (Section 2 Composition Remark). -/
theorem leftProjSol_comp_not_isReflection :
    IsLambdaCentralizing (leftProjSol : Fin 3 × Fin 3 → Fin 3 × Fin 3) ![0, 1, 0] ∧
    IsLambdaCentralizing (leftProjSol : Fin 3 × Fin 3 → Fin 3 × Fin 3) ![1, 1, 2] ∧
    IsReflection (leftProjSol : Fin 3 × Fin 3 → Fin 3 × Fin 3) ![0, 1, 0] ∧
    IsReflection (leftProjSol : Fin 3 × Fin 3 → Fin 3 × Fin 3) ![1, 1, 2] ∧
    ¬ IsReflection (leftProjSol : Fin 3 × Fin 3 → Fin 3 × Fin 3) (![0, 1, 0] ∘ ![1, 1, 2]) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, (isReflection_leftProjSol_iff _).mpr (by decide),
    (isReflection_leftProjSol_iff _).mpr (by decide), fun h ↦ ?_⟩
  exact absurd ((isReflection_leftProjSol_iff _).mp h 2) (by decide)

end BijectiveLeftNondegenerate

end Papers.arxiv_2405_19105
