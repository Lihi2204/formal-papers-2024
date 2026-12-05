module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Yoshizawa, "Mutations of ordinary
   torsion theories and generalized torsion theories connected by a Serre subcategory",
   arXiv:2405.14152, https://arxiv.org/abs/2405.14152, DOI:
   https://doi.org/10.1080/00927872.2025.2580536. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14152.Defs

/-!
# Canonical Pairs, Serre Connections, and Torsion Theory Mutations

This module formalizes the remaining definitions and structural results from Section 2 of Takeshi
Yoshizawa, *Mutations of ordinary torsion theories and generalized torsion theories connected by a
Serre subcategory* (`arXiv:2405.14152`): canonical pairs and left/right canonical hearts, the
$\mathcal{S}$-connection $\Phi_{\mathcal{S}}$, left/right/middle separations and connected
separations, the corresponding mutation predicates, the fact that $\Phi_{\mathcal{S}}(\mathcal{X},
\mathcal{Y})$ is a canonical $\mathcal{S}$-torsion theory, and the degenerate $\mathcal{S} = 0$
case.

## Main declarations

* `Papers.arxiv_2405_14152.IsCanonicalPair`,
  `Papers.arxiv_2405_14152.IsLeftCanonicalHeart`,
  `Papers.arxiv_2405_14152.IsRightCanonicalHeart`: canonicality predicates and opposite duality.
* `Papers.arxiv_2405_14152.serreConnection`,
  `Papers.arxiv_2405_14152.leftSeparation`, `Papers.arxiv_2405_14152.rightSeparation`,
  `Papers.arxiv_2405_14152.middleSeparation`,
  `Papers.arxiv_2405_14152.leftConnectedSeparation`,
  `Papers.arxiv_2405_14152.rightConnectedSeparation`,
  `Papers.arxiv_2405_14152.middleConnectedSeparation`: connection and separation operators
  $\Phi_{\mathcal{S}}$, $\Psi^{L}_{\mathcal{S}}$, $\Psi^{R}_{\mathcal{S}}$,
  $\Psi^{M}_{(\mathcal{S}, \mathcal{U}, \mathcal{V})}$, $\Psi^{CL}_{\mathcal{S}}$,
  $\Psi^{CR}_{\mathcal{S}}$, and $\Psi^{CM}_{(\mathcal{S}, \mathcal{U}, \mathcal{V})}$.
* `Papers.arxiv_2405_14152.IsLeftHeartMutation`,
  `Papers.arxiv_2405_14152.IsRightHeartMutation`,
  `Papers.arxiv_2405_14152.IsMiddleHeartMutation`,
  `Papers.arxiv_2405_14152.IsLeftSerreMutation`,
  `Papers.arxiv_2405_14152.IsRightSerreMutation`,
  `Papers.arxiv_2405_14152.IsMiddleSerreMutation`: predicates asserting that the separated pairs
  are torsion theories.
* `Papers.arxiv_2405_14152.isSerreTorsionTheory_serreConnection_of_isDicksonTorsionPair`,
  `Papers.arxiv_2405_14152.isSerreTorsionTheory_serreConnection`,
  `Papers.arxiv_2405_14152.isCanonicalPair_serreConnection`: $\Phi_{\mathcal{S}}(\mathcal{X},
  \mathcal{Y})$ is a canonical $\mathcal{S}$-torsion theory.
* `Papers.arxiv_2405_14152.leftOrthogonal_isZero_eq_top`,
  `Papers.arxiv_2405_14152.rightOrthogonal_isZero_eq_top`,
  `Papers.arxiv_2405_14152.isSerreTorsionTheory_isZero_iff_torsionTheory`,
  `Papers.arxiv_2405_14152.serreConnection_isZero`,
  `Papers.arxiv_2405_14152.middleSeparation_isZero`: degenerate $\mathcal{S} = 0$ case.

## Source correspondence

* Section `\label{Preliminaries}` (`main.tex`, lines 634–715):
  - Unlabelled canonicality definition (lines 634–643): `IsCanonicalPair`,
    `IsLeftCanonicalHeart`, `IsRightCanonicalHeart`.
  - `\label{definition-mutations}` (lines 682–698): `serreConnection`, `leftSeparation`,
    `rightSeparation`, `middleSeparation`, `leftConnectedSeparation`, `rightConnectedSeparation`,
    `middleConnectedSeparation`, `IsLeftHeartMutation`, `IsRightHeartMutation`,
    `IsMiddleHeartMutation`, `IsLeftSerreMutation`, `IsRightSerreMutation`,
    `IsMiddleSerreMutation`, `isSerreTorsionTheory_serreConnection`.
  - `\label{remark-mutations}` (lines 710–715): `eq_isZero_of_le_isZero`,
    `leftOrthogonal_isZero_eq_top`, `rightOrthogonal_isZero_eq_top`, `leftSeparation_isZero`,
    `rightSeparation_isZero`, `isSerreTorsionTheory_isZero_iff_torsionTheory`,
    `serreConnection_isZero`, `middleSeparation_isZero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14152

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

/-! ### Canonical Pairs and Left/Right Canonical Hearts -/

section CanonicalZeroMorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- A pair `(T, F)` of object properties is canonical if `extensionSubcategory T F = ⊤`. -/
def IsCanonicalPair (T F : ObjectProperty C) : Prop := extensionSubcategory T F = ⊤

/-- Definitional formula for `IsCanonicalPair T F`. -/
lemma isCanonicalPair_def (T F : ObjectProperty C) :
    IsCanonicalPair T F = (extensionSubcategory T F = ⊤) := by
  unfold IsCanonicalPair
  rfl

/-- `(T, F)` is canonical if and only if `extensionSubcategory T F = ⊤`. -/
@[simp, grind =]
theorem isCanonicalPair_iff {T F : ObjectProperty C} :
    IsCanonicalPair T F ↔ extensionSubcategory T F = ⊤ := Iff.rfl

/-- Opposite-category duality for canonical pairs:
`IsCanonicalPair F.op T.op ↔ IsCanonicalPair T F`. -/
theorem isCanonicalPair_op {T F : ObjectProperty C} :
    IsCanonicalPair F.op T.op ↔ IsCanonicalPair T F := by
  simp only [isCanonicalPair_iff, ← extensionSubcategory_op]
  constructor
  · intro h
    ext M
    have hM : (extensionSubcategory T F).op (Opposite.op M) := h ▸ trivial
    exact ⟨fun _ ↦ trivial, fun _ ↦ hM⟩
  · intro h
    ext ⟨M⟩
    have hM : extensionSubcategory T F M := h ▸ trivial
    exact ⟨fun _ ↦ trivial, fun _ ↦ hM⟩

/-- A heart `S` is left canonical for `T` if
`extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S) = T`. -/
def IsLeftCanonicalHeart (S T : ObjectProperty C) : Prop :=
  extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S) = T

/-- Definitional formula for `IsLeftCanonicalHeart S T`. -/
lemma isLeftCanonicalHeart_def (S T : ObjectProperty C) :
    IsLeftCanonicalHeart S T = (extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S) = T) := by
  unfold IsLeftCanonicalHeart
  rfl

/-- `S` is left canonical for `T` iff
`extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S) = T`. -/
@[simp, grind =]
theorem isLeftCanonicalHeart_iff {S T : ObjectProperty C} :
    IsLeftCanonicalHeart S T ↔ extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S) = T :=
  Iff.rfl

/-- A heart `S` is right canonical for `F` if
`extensionSubcategory (S ⊓ F) (S.rightOrthogonal ⊓ F) = F`. -/
def IsRightCanonicalHeart (S F : ObjectProperty C) : Prop :=
  extensionSubcategory (S ⊓ F) (S.rightOrthogonal ⊓ F) = F

/-- Definitional formula for `IsRightCanonicalHeart S F`. -/
lemma isRightCanonicalHeart_def (S F : ObjectProperty C) :
    IsRightCanonicalHeart S F =
      (extensionSubcategory (S ⊓ F) (S.rightOrthogonal ⊓ F) = F) := by
  unfold IsRightCanonicalHeart
  rfl

/-- `S` is right canonical for `F` iff
`extensionSubcategory (S ⊓ F) (S.rightOrthogonal ⊓ F) = F`. -/
@[simp, grind =]
theorem isRightCanonicalHeart_iff {S F : ObjectProperty C} :
    IsRightCanonicalHeart S F ↔ extensionSubcategory (S ⊓ F) (S.rightOrthogonal ⊓ F) = F :=
  Iff.rfl

/-- Opposite-category duality swaps left and right canonical hearts:
`IsLeftCanonicalHeart S.op F.op ↔ IsRightCanonicalHeart S F`. -/
theorem isLeftCanonicalHeart_op {S F : ObjectProperty C} :
    IsLeftCanonicalHeart S.op F.op ↔ IsRightCanonicalHeart S F := by
  rw [isLeftCanonicalHeart_iff, isRightCanonicalHeart_iff]
  have hop : extensionSubcategory (F.op ⊓ S.op.leftOrthogonal) (F.op ⊓ S.op) =
      (extensionSubcategory (S ⊓ F) (S.rightOrthogonal ⊓ F)).op := by
    rw [extensionSubcategory_op, ObjectProperty.leftOrthogonal_op]
    congr 1 <;> ext ⟨M⟩ <;> exact and_comm
  rw [hop]
  constructor
  · intro h
    ext M
    exact (congrArg (fun P : ObjectProperty Cᵒᵖ ↦ P (Opposite.op M)) h).to_iff
  · intro h
    exact congrArg ObjectProperty.op h

/-- Opposite-category duality swaps right and left canonical hearts:
`IsRightCanonicalHeart S.op T.op ↔ IsLeftCanonicalHeart S T`. -/
theorem isRightCanonicalHeart_op {S T : ObjectProperty C} :
    IsRightCanonicalHeart S.op T.op ↔ IsLeftCanonicalHeart S T := by
  rw [isRightCanonicalHeart_iff, isLeftCanonicalHeart_iff]
  have hop : extensionSubcategory (S.op ⊓ T.op) (S.op.rightOrthogonal ⊓ T.op) =
      (extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S)).op := by
    rw [extensionSubcategory_op, ObjectProperty.rightOrthogonal_op]
    congr 1 <;> ext ⟨M⟩ <;> exact and_comm
  rw [hop]
  constructor
  · intro h
    ext M
    exact (congrArg (fun P : ObjectProperty Cᵒᵖ ↦ P (Opposite.op M)) h).to_iff
  · intro h
    exact congrArg ObjectProperty.op h

/-! ### Connections, Separations, and Mutations -/

/-- The `S`-connection `Φ_S(X, Y) = (X * S, S * Y)` of a pair `P = (X, Y)`. -/
def serreConnection (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C :=
  (extensionSubcategory P.1 S, extensionSubcategory S P.2)

/-- Definitional formula for `serreConnection S P`. -/
lemma serreConnection_def (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    serreConnection S P = (extensionSubcategory P.1 S, extensionSubcategory S P.2) := by
  unfold serreConnection
  rfl

/-- First component of `serreConnection S P`. -/
@[simp, grind =]
theorem serreConnection_fst (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    (serreConnection S P).1 = extensionSubcategory P.1 S := by
  unfold serreConnection
  rfl

/-- Second component of `serreConnection S P`. -/
@[simp, grind =]
theorem serreConnection_snd (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    (serreConnection S P).2 = extensionSubcategory S P.2 := by
  unfold serreConnection
  rfl

/-- The left `S`-separation `Ψ^L_S(T, F) = (T ⊓ ^⊥ S, F)` of a pair `P = (T, F)`. -/
def leftSeparation (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C :=
  (P.1 ⊓ S.leftOrthogonal, P.2)

/-- Definitional formula for `leftSeparation S P`. -/
lemma leftSeparation_def (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    leftSeparation S P = (P.1 ⊓ S.leftOrthogonal, P.2) := by
  unfold leftSeparation
  rfl

/-- First component of `leftSeparation S P`. -/
@[simp, grind =]
theorem leftSeparation_fst (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    (leftSeparation S P).1 = P.1 ⊓ S.leftOrthogonal := by
  unfold leftSeparation
  rfl

/-- Second component of `leftSeparation S P`. -/
@[simp, grind =]
theorem leftSeparation_snd (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    (leftSeparation S P).2 = P.2 := by
  unfold leftSeparation
  rfl

/-- The right `S`-separation `Ψ^R_S(T, F) = (T, S^⊥ ⊓ F)` of a pair `P = (T, F)`. -/
def rightSeparation (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C :=
  (P.1, S.rightOrthogonal ⊓ P.2)

/-- Definitional formula for `rightSeparation S P`. -/
lemma rightSeparation_def (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    rightSeparation S P = (P.1, S.rightOrthogonal ⊓ P.2) := by
  unfold rightSeparation
  rfl

/-- First component of `rightSeparation S P`. -/
@[simp, grind =]
theorem rightSeparation_fst (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    (rightSeparation S P).1 = P.1 := by
  unfold rightSeparation
  rfl

/-- Second component of `rightSeparation S P`. -/
@[simp, grind =]
theorem rightSeparation_snd (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    (rightSeparation S P).2 = S.rightOrthogonal ⊓ P.2 := by
  unfold rightSeparation
  rfl

/-- The middle `(S, U, V)`-separation
`Ψ^M_{(S, U, V)}(T, F) = ((T ⊓ ^⊥ S) * U, V * (S^⊥ ⊓ F))`. -/
def middleSeparation (S U V : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C :=
  (extensionSubcategory (P.1 ⊓ S.leftOrthogonal) U,
    extensionSubcategory V (S.rightOrthogonal ⊓ P.2))

/-- Definitional formula for `middleSeparation S U V P`. -/
lemma middleSeparation_def (S U V : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    middleSeparation S U V P =
      (extensionSubcategory (P.1 ⊓ S.leftOrthogonal) U,
        extensionSubcategory V (S.rightOrthogonal ⊓ P.2)) := by
  unfold middleSeparation
  rfl

/-- First component of `middleSeparation S U V P`. -/
@[simp, grind =]
theorem middleSeparation_fst (S U V : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    (middleSeparation S U V P).1 = extensionSubcategory (P.1 ⊓ S.leftOrthogonal) U := by
  unfold middleSeparation
  rfl

/-- Second component of `middleSeparation S U V P`. -/
@[simp, grind =]
theorem middleSeparation_snd (S U V : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    (middleSeparation S U V P).2 = extensionSubcategory V (S.rightOrthogonal ⊓ P.2) := by
  unfold middleSeparation
  rfl

/-- The connected left `S`-separation `Ψ^{CL}_S = Ψ^L_S ∘ Φ_S`. -/
def leftConnectedSeparation (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C :=
  leftSeparation S (serreConnection S P)

/-- Definitional formula for `leftConnectedSeparation S P`. -/
lemma leftConnectedSeparation_def (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    leftConnectedSeparation S P = leftSeparation S (serreConnection S P) := by
  unfold leftConnectedSeparation
  rfl

/-- First component of `leftConnectedSeparation S P`. -/
@[simp, grind =]
theorem leftConnectedSeparation_fst (S : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    (leftConnectedSeparation S P).1 = extensionSubcategory P.1 S ⊓ S.leftOrthogonal := by
  rw [leftConnectedSeparation_def, leftSeparation_fst, serreConnection_fst]

/-- Second component of `leftConnectedSeparation S P`. -/
@[simp, grind =]
theorem leftConnectedSeparation_snd (S : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    (leftConnectedSeparation S P).2 = extensionSubcategory S P.2 := by
  rw [leftConnectedSeparation_def, leftSeparation_snd, serreConnection_snd]

/-- The connected right `S`-separation `Ψ^{CR}_S = Ψ^R_S ∘ Φ_S`. -/
def rightConnectedSeparation (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C :=
  rightSeparation S (serreConnection S P)

/-- Definitional formula for `rightConnectedSeparation S P`. -/
lemma rightConnectedSeparation_def (S : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    rightConnectedSeparation S P = rightSeparation S (serreConnection S P) := by
  unfold rightConnectedSeparation
  rfl

/-- First component of `rightConnectedSeparation S P`. -/
@[simp, grind =]
theorem rightConnectedSeparation_fst (S : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    (rightConnectedSeparation S P).1 = extensionSubcategory P.1 S := by
  rw [rightConnectedSeparation_def, rightSeparation_fst, serreConnection_fst]

/-- Second component of `rightConnectedSeparation S P`. -/
@[simp, grind =]
theorem rightConnectedSeparation_snd (S : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    (rightConnectedSeparation S P).2 = S.rightOrthogonal ⊓ extensionSubcategory S P.2 := by
  rw [rightConnectedSeparation_def, rightSeparation_snd, serreConnection_snd]

/-- The connected middle `(S, U, V)`-separation `Ψ^{CM}_{(S, U, V)} = Ψ^M_{(S, U, V)} ∘ Φ_S`. -/
def middleConnectedSeparation (S U V : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    ObjectProperty C × ObjectProperty C :=
  middleSeparation S U V (serreConnection S P)

/-- Definitional formula for `middleConnectedSeparation S U V P`. -/
lemma middleConnectedSeparation_def (S U V : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    middleConnectedSeparation S U V P = middleSeparation S U V (serreConnection S P) := by
  unfold middleConnectedSeparation
  rfl

/-- First component of `middleConnectedSeparation S U V P`. -/
@[simp, grind =]
theorem middleConnectedSeparation_fst (S U V : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    (middleConnectedSeparation S U V P).1 =
      extensionSubcategory (extensionSubcategory P.1 S ⊓ S.leftOrthogonal) U := by
  rw [middleConnectedSeparation_def, middleSeparation_fst, serreConnection_fst]

/-- Second component of `middleConnectedSeparation S U V P`. -/
@[simp, grind =]
theorem middleConnectedSeparation_snd (S U V : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    (middleConnectedSeparation S U V P).2 =
      extensionSubcategory V (S.rightOrthogonal ⊓ extensionSubcategory S P.2) := by
  rw [middleConnectedSeparation_def, middleSeparation_snd, serreConnection_snd]

end CanonicalZeroMorphisms

section MutationsAbelian

variable {C : Type*} [Category* C] [Abelian C]

/-- `P = (T, F)` has the left mutation at the heart `S` if `Ψ^L_S(P)` is a torsion theory. -/
def IsLeftHeartMutation (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    Prop :=
  Abelian.TorsionTheory (leftSeparation S P).1 (leftSeparation S P).2

/-- Definitional formula for `IsLeftHeartMutation S P`. -/
lemma isLeftHeartMutation_def (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    IsLeftHeartMutation S P =
      Abelian.TorsionTheory (leftSeparation S P).1 (leftSeparation S P).2 := by
  unfold IsLeftHeartMutation
  rfl

/-- `IsLeftHeartMutation S P` holds iff `(P.1 ⊓ S.leftOrthogonal, P.2)` is a torsion theory. -/
@[simp, grind =]
theorem isLeftHeartMutation_iff {S : ObjectProperty C} {P : ObjectProperty C × ObjectProperty C} :
    IsLeftHeartMutation S P ↔ Abelian.TorsionTheory (P.1 ⊓ S.leftOrthogonal) P.2 := Iff.rfl

/-- `P = (T, F)` has the right mutation at the heart `S` if `Ψ^R_S(P)` is a torsion theory. -/
def IsRightHeartMutation (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    Prop :=
  Abelian.TorsionTheory (rightSeparation S P).1 (rightSeparation S P).2

/-- Definitional formula for `IsRightHeartMutation S P`. -/
lemma isRightHeartMutation_def (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    IsRightHeartMutation S P =
      Abelian.TorsionTheory (rightSeparation S P).1 (rightSeparation S P).2 := by
  unfold IsRightHeartMutation
  rfl

/-- `IsRightHeartMutation S P` holds iff `(P.1, S.rightOrthogonal ⊓ P.2)` is a torsion theory. -/
@[simp, grind =]
theorem isRightHeartMutation_iff {S : ObjectProperty C}
    {P : ObjectProperty C × ObjectProperty C} :
    IsRightHeartMutation S P ↔ Abelian.TorsionTheory P.1 (S.rightOrthogonal ⊓ P.2) := Iff.rfl

/-- Opposite-category duality swaps left and right heart mutations:
`IsLeftHeartMutation S.op (F.op, T.op) ↔ IsRightHeartMutation S (T, F)`. -/
theorem isLeftHeartMutation_op {S T F : ObjectProperty C} :
    IsLeftHeartMutation S.op (F.op, T.op) ↔ IsRightHeartMutation S (T, F) := by
  rw [isLeftHeartMutation_iff, isRightHeartMutation_iff]
  have h1 : F.op ⊓ S.op.leftOrthogonal = (S.rightOrthogonal ⊓ F).op := by
    rw [ObjectProperty.leftOrthogonal_op]
    ext ⟨M⟩
    exact and_comm
  rw [h1]
  refine ⟨fun h ↦ ?_, fun h ↦ h.op⟩
  have hUnop := h.unop
  simpa only [ObjectProperty.unop_op] using hUnop

/-- Opposite-category duality swaps right and left heart mutations:
`IsRightHeartMutation S.op (F.op, T.op) ↔ IsLeftHeartMutation S (T, F)`. -/
theorem isRightHeartMutation_op {S T F : ObjectProperty C} :
    IsRightHeartMutation S.op (F.op, T.op) ↔ IsLeftHeartMutation S (T, F) := by
  rw [isRightHeartMutation_iff, isLeftHeartMutation_iff]
  have h1 : S.op.rightOrthogonal ⊓ T.op = (T ⊓ S.leftOrthogonal).op := by
    rw [ObjectProperty.rightOrthogonal_op]
    ext ⟨M⟩
    exact and_comm
  rw [h1]
  refine ⟨fun h ↦ ?_, fun h ↦ h.op⟩
  have hUnop := h.unop
  simpa only [ObjectProperty.unop_op] using hUnop

/-- `P = (T, F)` has the middle mutation at `(S, U, V)` if `Ψ^M_{(S, U, V)}(P)` is a torsion
theory. -/
def IsMiddleHeartMutation (S U V : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) : Prop :=
  Abelian.TorsionTheory (middleSeparation S U V P).1 (middleSeparation S U V P).2

/-- Definitional formula for `IsMiddleHeartMutation S U V P`. -/
lemma isMiddleHeartMutation_def (S U V : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    IsMiddleHeartMutation S U V P =
      Abelian.TorsionTheory (middleSeparation S U V P).1 (middleSeparation S U V P).2 := by
  unfold IsMiddleHeartMutation
  rfl

/-- `IsMiddleHeartMutation S U V P` holds iff `((P.1 ⊓ ^⊥ S) * U, V * (S^⊥ ⊓ P.2))` is a torsion
theory. -/
@[simp, grind =]
theorem isMiddleHeartMutation_iff {S U V : ObjectProperty C}
    {P : ObjectProperty C × ObjectProperty C} :
    IsMiddleHeartMutation S U V P ↔
      Abelian.TorsionTheory (extensionSubcategory (P.1 ⊓ S.leftOrthogonal) U)
        (extensionSubcategory V (S.rightOrthogonal ⊓ P.2)) := Iff.rfl

/-- `P = (X, Y)` has the left `S`-mutation if `Ψ^{CL}_S(P)` is a torsion theory. -/
def IsLeftSerreMutation (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    Prop :=
  Abelian.TorsionTheory (leftConnectedSeparation S P).1 (leftConnectedSeparation S P).2

/-- Definitional formula for `IsLeftSerreMutation S P`. -/
lemma isLeftSerreMutation_def (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    IsLeftSerreMutation S P =
      Abelian.TorsionTheory (leftConnectedSeparation S P).1 (leftConnectedSeparation S P).2 := by
  unfold IsLeftSerreMutation
  rfl

/-- `IsLeftSerreMutation S P` holds iff `((P.1 * S) ⊓ ^⊥ S, S * P.2)` is a torsion theory. -/
@[simp, grind =]
theorem isLeftSerreMutation_iff {S : ObjectProperty C}
    {P : ObjectProperty C × ObjectProperty C} :
    IsLeftSerreMutation S P ↔
      Abelian.TorsionTheory (extensionSubcategory P.1 S ⊓ S.leftOrthogonal)
        (extensionSubcategory S P.2) := Iff.rfl

/-- `P = (X, Y)` has the right `S`-mutation if `Ψ^{CR}_S(P)` is a torsion theory. -/
def IsRightSerreMutation (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    Prop :=
  Abelian.TorsionTheory (rightConnectedSeparation S P).1 (rightConnectedSeparation S P).2

/-- Definitional formula for `IsRightSerreMutation S P`. -/
lemma isRightSerreMutation_def (S : ObjectProperty C) (P : ObjectProperty C × ObjectProperty C) :
    IsRightSerreMutation S P =
      Abelian.TorsionTheory (rightConnectedSeparation S P).1 (rightConnectedSeparation S P).2 := by
  unfold IsRightSerreMutation
  rfl

/-- `IsRightSerreMutation S P` holds iff `(P.1 * S, S^⊥ ⊓ (S * P.2))` is a torsion theory. -/
@[simp, grind =]
theorem isRightSerreMutation_iff {S : ObjectProperty C}
    {P : ObjectProperty C × ObjectProperty C} :
    IsRightSerreMutation S P ↔
      Abelian.TorsionTheory (extensionSubcategory P.1 S)
        (S.rightOrthogonal ⊓ extensionSubcategory S P.2) := Iff.rfl

/-- `P = (X, Y)` has the middle `(S, U, V)`-mutation if `Ψ^{CM}_{(S, U, V)}(P)` is a torsion
theory. -/
def IsMiddleSerreMutation (S U V : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) : Prop :=
  Abelian.TorsionTheory (middleConnectedSeparation S U V P).1
    (middleConnectedSeparation S U V P).2

/-- Definitional formula for `IsMiddleSerreMutation S U V P`. -/
lemma isMiddleSerreMutation_def (S U V : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    IsMiddleSerreMutation S U V P =
      Abelian.TorsionTheory (middleConnectedSeparation S U V P).1
        (middleConnectedSeparation S U V P).2 := by
  unfold IsMiddleSerreMutation
  rfl

/-- `IsMiddleSerreMutation S U V P` holds iff `Ψ^{CM}_{(S, U, V)}(P)` is a torsion theory. -/
@[simp, grind =]
theorem isMiddleSerreMutation_iff {S U V : ObjectProperty C}
    {P : ObjectProperty C × ObjectProperty C} :
    IsMiddleSerreMutation S U V P ↔
      Abelian.TorsionTheory
        (extensionSubcategory (extensionSubcategory P.1 S ⊓ S.leftOrthogonal) U)
        (extensionSubcategory V (S.rightOrthogonal ⊓ extensionSubcategory S P.2)) := Iff.rfl

/-! ### The `S`-Connection of a Dickson Torsion Pair -/

/-- For a Serre class `S` and a Dickson torsion pair `(X, Y)` in an abelian category `C`, the
`S`-connection `Φ_S(X, Y) = (X * S, S * Y)` is an `S`-torsion theory. -/
theorem isSerreTorsionTheory_serreConnection_of_isDicksonTorsionPair {S : ObjectProperty C}
    [S.IsSerreClass] {X Y : ObjectProperty C} (hXY : Abelian.IsDicksonTorsionPair X Y) :
    IsSerreTorsionTheory S (serreConnection S (X, Y)).1 (serreConnection S (X, Y)).2 := by
  have hT := hXY.isTorsionClass
  have hF := hXY.isTorsionFreeClass
  rw [isSerreTorsionTheory_iff, serreConnection_fst, serreConnection_snd]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rintro A B φ hA hB
    rw [extensionSubcategory_iff] at hA hB
    rcases hA with ⟨EA, rfl, hEA, hXA, hSA⟩
    rcases hB with ⟨EB, rfl, hEB, hSB, hYB⟩
    have := hEB.mono_f
    have hcomp_zero : EA.f ≫ φ ≫ EB.g = 0 := hXY.hom_eq_zero _ hXA hYB
    obtain ⟨u, hu : u ≫ EB.f = EA.f ≫ φ⟩ := KernelFork.IsLimit.lift' hEB.fIsKernel (EA.f ≫ φ)
      (by rw [Category.assoc]; exact hcomp_zero)
    have h_im_EA : S (Limits.image (EA.f ≫ φ)) := by
      have hfac : Limits.factorThruImage u ≫ (Limits.image.ι u ≫ EB.f) = EA.f ≫ φ := by
        rw [← Category.assoc, Limits.image.fac, hu]
      let e : Limits.image u ≅ Limits.image (EA.f ≫ φ) :=
        Limits.image.isoStrongEpiMono (Limits.factorThruImage u) (Limits.image.ι u ≫ EB.f) hfac
      exact S.prop_of_iso e (S.prop_of_mono (Limits.image.ι u) hSB)
    exact serre_image_of_shortExact hEA φ h_im_EA hSA
  · intro M hM
    have hYsub : Y ≤ extensionSubcategory S Y := le_extensionSubcategory_right S Y
    have him : S (Limits.image (hXY.τ M)) :=
      hM (hXY.τ M) (hYsub _ (hXY.prop_torsionFreeObj M))
    have := hXY.epi_τ M
    have : Epi (Limits.image.ι (hXY.τ M)) := Limits.epi_image_of_epi (hXY.τ M)
    have : IsIso (Limits.image.ι (hXY.τ M)) := isIso_of_mono_of_epi _
    have hSf : S (hXY.torsionFreeObj M) :=
      S.prop_of_iso (asIso (Limits.image.ι (hXY.τ M))) him
    exact extensionSubcategory_iff.mpr ⟨hXY.decompShortComplex M, rfl,
      hXY.shortExact_decompShortComplex M, hXY.prop_torsionObj M, hSf⟩
  · intro M hM
    have hXsub : X ≤ extensionSubcategory X S := le_extensionSubcategory_left X S
    have him : S (Limits.image (hXY.σ M)) :=
      hM (hXY.σ M) (hXsub _ (hXY.prop_torsionObj M))
    have := hXY.mono_σ M
    have hSt : S (hXY.torsionObj M) :=
      S.prop_of_iso (Limits.imageMonoIsoSource (hXY.σ M)) him
    exact extensionSubcategory_iff.mpr ⟨hXY.decompShortComplex M, rfl,
      hXY.shortExact_decompShortComplex M, hSt, hXY.prop_torsionFreeObj M⟩

/-- For a Serre class `S` and a Dickson torsion pair `(X, Y)`, the `S`-connection `Φ_S(X, Y)` is
a canonical pair. -/
theorem isCanonicalPair_serreConnection_of_isDicksonTorsionPair {S : ObjectProperty C}
    [S.IsSerreClass] {X Y : ObjectProperty C} (hXY : Abelian.IsDicksonTorsionPair X Y) :
    IsCanonicalPair (serreConnection S (X, Y)).1 (serreConnection S (X, Y)).2 := by
  have hT := hXY.isTorsionClass
  have hF := hXY.isTorsionFreeClass
  rw [isCanonicalPair_iff, serreConnection_fst, serreConnection_snd]
  exact eq_top_iff.mpr fun M _ ↦ extensionSubcategory_iff.mpr
    ⟨hXY.decompShortComplex M, rfl, hXY.shortExact_decompShortComplex M,
      le_extensionSubcategory_left X S _ (hXY.prop_torsionObj M),
      le_extensionSubcategory_right S Y _ (hXY.prop_torsionFreeObj M)⟩

end MutationsAbelian

/-! ### Degenerate Heart `S = IsZero` -/

section DegenerateHeartCategory

variable {C : Type*} [Category* C]

/-- Any isomorphism-closed object property containing a zero object and bounded above by `IsZero`
equals `IsZero`. -/
theorem eq_isZero_of_le_isZero {U : ObjectProperty C} [U.ContainsZero]
    [U.IsClosedUnderIsomorphisms] (hU : U ≤ IsZero) : U = IsZero :=
  le_antisymm hU fun _ hZ ↦ U.prop_of_isZero hZ

end DegenerateHeartCategory

section DegenerateHeartZeroMorphisms

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- The left Hom-orthogonal of `IsZero` is `⊤`. -/
theorem leftOrthogonal_isZero_eq_top :
    ObjectProperty.leftOrthogonal (IsZero (C := C)) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ φ hY ↦ IsZero.eq_of_tgt hY φ 0

/-- The right Hom-orthogonal of `IsZero` is `⊤`. -/
theorem rightOrthogonal_isZero_eq_top :
    ObjectProperty.rightOrthogonal (IsZero (C := C)) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ φ hX ↦ IsZero.eq_of_src hX φ 0

/-- When the heart is `IsZero`, the left separation of `(T, F)` equals `(T, F)`. -/
@[simp]
theorem leftSeparation_isZero {T F : ObjectProperty C} :
    leftSeparation (IsZero (C := C)) (T, F) = (T, F) :=
  Prod.ext (by rw [leftSeparation_fst, leftOrthogonal_isZero_eq_top, inf_top_eq]) rfl

/-- When the heart is `IsZero`, the right separation of `(T, F)` equals `(T, F)`. -/
@[simp]
theorem rightSeparation_isZero {T F : ObjectProperty C} :
    rightSeparation (IsZero (C := C)) (T, F) = (T, F) :=
  Prod.ext rfl (by rw [rightSeparation_snd, rightOrthogonal_isZero_eq_top, top_inf_eq])

end DegenerateHeartZeroMorphisms

section DegenerateHeartAbelian

variable {C : Type*} [Category* C] [Abelian C]

private lemma isZero_image_iff {X Y : C} (φ : X ⟶ Y) :
    IsZero (Limits.image φ) ↔ φ = 0 := by
  constructor
  · intro hZ
    rw [← Limits.image.fac φ, hZ.eq_of_src (Limits.image.ι φ) 0, comp_zero]
  · rintro rfl
    exact IsZero.of_iso (isZero_zero C) Limits.imageZero

/-- An `IsZero`-torsion theory `(T, F)` is equivalent to an ordinary torsion theory `(T, F)`. -/
theorem isSerreTorsionTheory_isZero_iff_torsionTheory {T F : ObjectProperty C} :
    IsSerreTorsionTheory (IsZero (C := C)) T F ↔ Abelian.TorsionTheory T F := by
  rw [isSerreTorsionTheory_iff]
  constructor
  · intro hTF
    refine ⟨?_, ?_⟩
    · ext M
      rw [ObjectProperty.leftOrthogonal_iff]
      exact ⟨fun hM ↦ hTF.2.2.1 M fun Y φ hFY ↦ (isZero_image_iff φ).mpr (hM φ hFY),
        fun hTM Y φ hFY ↦ (isZero_image_iff φ).mp (hTF.2.1 φ hTM hFY)⟩
    · ext M
      rw [ObjectProperty.rightOrthogonal_iff]
      exact ⟨fun hM ↦ hTF.2.2.2 M fun X φ hTX ↦ (isZero_image_iff φ).mpr (hM φ hTX),
        fun hFM X φ hTX ↦ (isZero_image_iff φ).mp (hTF.2.1 φ hTX hFM)⟩
  · intro hTF
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · intro X Y φ hTX hFY
      exact (isZero_image_iff φ).mpr ((hTF.torsion_iff X).mp hTX φ hFY)
    · intro M hM
      exact (hTF.torsion_iff M).mpr fun Y φ hFY ↦ (isZero_image_iff φ).mp (hM φ hFY)
    · intro M hM
      exact (hTF.torsionFree_iff M).mpr fun X φ hTX ↦ (isZero_image_iff φ).mp (hM φ hTX)

/-- When the heart is `IsZero`, the `IsZero`-connection of `(X, Y)` equals `(X, Y)`. -/
@[simp]
theorem serreConnection_isZero {X Y : ObjectProperty C}
    [X.IsClosedUnderIsomorphisms] [Y.IsClosedUnderIsomorphisms] :
    serreConnection (IsZero (C := C)) (X, Y) = (X, Y) :=
  Prod.ext (extensionSubcategory_isZero X) (isZero_extensionSubcategory Y)

/-- When the heart is `IsZero` and `U, V ≤ IsZero` contain zero objects, the middle separation of an
`IsZero`-torsion theory `(T, F)` equals `(T, F)`. -/
theorem middleSeparation_isZero {T F U V : ObjectProperty C}
    (hTF : IsSerreTorsionTheory (IsZero (C := C)) T F)
    [U.ContainsZero] [V.ContainsZero] (hU : U ≤ IsZero) (hV : V ≤ IsZero) :
    middleSeparation (IsZero (C := C)) U V (T, F) = (T, F) := by
  have := hTF.isClosedUnderIsomorphisms_left
  have := hTF.isClosedUnderIsomorphisms_right
  have hTL : extensionSubcategory T U = T :=
    le_antisymm ((extensionSubcategory_mono_right T hU).trans (extensionSubcategory_isZero T).le)
      (le_extensionSubcategory_left T U)
  have hFR : extensionSubcategory V F = F :=
    le_antisymm ((extensionSubcategory_mono_left hV F).trans (isZero_extensionSubcategory F).le)
      (le_extensionSubcategory_right V F)
  refine Prod.ext ?_ ?_
  · simp only [middleSeparation_fst, leftOrthogonal_isZero_eq_top, inf_top_eq, hTL]
  · simp only [middleSeparation_snd, rightOrthogonal_isZero_eq_top, top_inf_eq, hFR]

end DegenerateHeartAbelian

section ModuleCatSerreConnection

variable {R : Type u} [Ring R]

/-- For a Serre class `S` and an ordinary torsion theory `(X, Y)` in `ModuleCat R`, the
`S`-connection `Φ_S(X, Y)` is an `S`-torsion theory. -/
theorem isSerreTorsionTheory_serreConnection {S : ObjectProperty (ModuleCat.{v} R)}
    [S.IsSerreClass] {X Y : ObjectProperty (ModuleCat.{v} R)} (hXY : Abelian.TorsionTheory X Y) :
    IsSerreTorsionTheory S (serreConnection S (X, Y)).1 (serreConnection S (X, Y)).2 :=
  isSerreTorsionTheory_serreConnection_of_isDicksonTorsionPair
    (isDicksonTorsionPair_iff_torsionTheory_moduleCat.mpr hXY)

/-- For a Serre class `S` and an ordinary torsion theory `(X, Y)` in `ModuleCat R`, the
`S`-connection `Φ_S(X, Y)` is a canonical pair. -/
theorem isCanonicalPair_serreConnection {S : ObjectProperty (ModuleCat.{v} R)}
    [S.IsSerreClass] {X Y : ObjectProperty (ModuleCat.{v} R)} (hXY : Abelian.TorsionTheory X Y) :
    IsCanonicalPair (serreConnection S (X, Y)).1 (serreConnection S (X, Y)).2 :=
  isCanonicalPair_serreConnection_of_isDicksonTorsionPair
    (isDicksonTorsionPair_iff_torsionTheory_moduleCat.mpr hXY)

end ModuleCatSerreConnection

end Papers.arxiv_2405_14152
