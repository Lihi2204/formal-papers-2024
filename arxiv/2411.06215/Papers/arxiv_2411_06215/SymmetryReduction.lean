module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Peter Grindrod and Ka Man Yim, "Dynamical Systems On Generalised Klein Bottles",
   arXiv:2411.06215 (v1), https://arxiv.org/abs/2411.06215. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2411_06215.Manifold
public import Papers.arxiv_2411_06215.Switching
public import Papers.arxiv_2411_06215.TorusCover

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Coordinate-Swap Klein Bottles, Hidden Tori, and Reduction of Symmetries

This module formalizes three structural phenomena on generalised Klein bottles
$\mathbb{K}(k_1, k_2; \varphi)$ and their binary diagonal special cases $\mathbb{K}(k_1, k_2, B)$:
1. **Non-diagonal coordinate-swap Klein bottle**: For $k_1 = 2$ and $k_2 = 1$, `swapKleinTwist`
   swaps the two toroidal coordinates on odd Klein shifts and fixes them on even shifts, giving an
   order-$2$ image subgroup containing a non-diagonal matrix.
2. **Hidden tori and column rank deficiency**: Equal columns $i$ and $j$ of $B$ give untwisted
   shifts $\pm e_i + e_j$ (for all pairs on irreducible $\mathbb{K}(1, n, B)$). For $i \neq j$,
   the orthonormal directions `(± e_i + e_j) / √2` induce a smooth map `hiddenTorusMap` that is a
   closed embedding on slices avoiding half-integers on an active row; more generally,
   $\dim_{\mathbb{Z}/2\mathbb{Z}}(\mathrm{im}\,B) < k_2 \iff \ker(B) \neq 0$.
3. **Generator reduction of symmetries**: Unit shifts generate `KleinDeckGroup φ` (`kleinGenStep`),
   and factorization of `diagonalKleinTwist B` reduces orbit equivalence on `DiagonalKleinBottle B`
   and `UnitAddTorus (Fin k₁ ⊕ Fin k₂)` to `ker(B)` plus a column basis of `im(B)`, instantiated on
   `fullCouplingMatrix`.

## Main declarations

* `GeneralizedKleinBottle.swapKleinTwist`: non-diagonal coordinate-swap twist on $\mathbb{R}^2$
  with order-$2$ image (`natCard_range_swapKleinTwist`) and parity action formulas.
* `GeneralizedKleinBottle.hiddenTorusDirPos`, `GeneralizedKleinBottle.hiddenTorusDirNeg`,
  `GeneralizedKleinBottle.hiddenTorusMap`,
  `GeneralizedKleinBottle.isClosedEmbedding_hiddenTorusMap`:
  orthonormal rotated Klein directions $(\pm e_i + e_j)/\sqrt{2}$ and smooth closed $2$-torus
  embeddings for equal columns of $B$.
* `GeneralizedKleinBottle.finrank_range_mulVecLin_lt_iff_ker_ne_bot`,
  `GeneralizedKleinBottle.exists_untwisted_klein_shift_of_finrank_range_lt`: column-rank deficiency
  and untwisted binary Klein translations.
* `GeneralizedKleinBottle.kleinGenStep`,
  `GeneralizedKleinBottle.quotientMk_eq_iff_eqvGen_kleinGenStep`: unit-coordinate generator
  presentation of `GeneralizedKleinBottle φ`.
* `GeneralizedKleinBottle.signDiagSubgroup`, `GeneralizedKleinBottle.signDiagMulEquiv`,
  `GeneralizedKleinBottle.diagonalKleinTwist_ofAdd_eq_signDiagMulEquiv`,
  `GeneralizedKleinBottle.rangeDiagonalKleinTwistMulEquiv`: $\mathrm{ZMod}\,2$ factorization,
  kernel, and image of `diagonalKleinTwist B`.
* `GeneralizedKleinBottle.exists_columnBasisIndices`, `GeneralizedKleinBottle.columnRangeBasis`,
  `GeneralizedKleinBottle.diagReducedStep`,
  `GeneralizedKleinBottle.diagQuotientMk_eq_iff_eqvGen_diagReducedStep`: kernel and column-basis
  symmetry reduction on `DiagonalKleinBottle B` and `UnitAddTorus`.
* `GeneralizedKleinBottle.fullCouplingMatrix`, `GeneralizedKleinBottle.fullCouplingKerBasis`,
  `GeneralizedKleinBottle.fullCouplingStep`,
  `GeneralizedKleinBottle.diagQuotientMk_fullCouplingMatrix_eq_iff_eqvGen`: all-ones full-coupling
  kernel basis and four-family reduced equivalence presentation.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.06215v1`):
* Section 2 hidden tori and column rank deficiency (`lines 183–195`):
  `diagQuotientMk_add_single_add_single`, `diagQuotientMk_add_neg_single_add_single`,
  `diagQuotientMk_fin_one_add_single_add_single`, `hiddenTorusDirPos`, `hiddenTorusDirNeg`,
  `hiddenTorusMap`, `contMDiff_hiddenTorusMap`, `isClosedEmbedding_hiddenTorusMap`,
  `isClosedEmbedding_hiddenTorusMap_fin_one_quarter`, `finrank_range_mulVecLin_lt_iff_ker_ne_bot`,
  `exists_untwisted_klein_shift_of_finrank_range_lt`.
* Section 3 non-diagonal swap example (`\label{ex:flip}`, `lines 233–262`):
  `swapKleinTwist`, `exists_not_isDiag_swapKleinTwist`, `natCard_range_swapKleinTwist`,
  `glIntAction_swapKleinTwist_ite`, `deckMk_swapKleinTwist_smul_of_even`,
  `deckMk_swapKleinTwist_smul_of_odd`.
* Section 3.1 reduction of symmetries and full-coupling example (`lines 265–307`):
  `closure_deckMk_single_union`, `quotientMk_eq_iff_eqvGen_kleinGenStep`, `signDiagMulEquiv`,
  `diagonalKleinTwist_ofAdd_eq_signDiagMulEquiv`, `ofAdd_mem_ker_diagonalKleinTwist_iff`,
  `rangeDiagonalKleinTwistMulEquiv`, `exists_columnBasisIndices`,
  `diagTorusToKlein_eq_iff_eqvGen_diagTorusReducedStep`,
  `diagQuotientMk_eq_iff_eqvGen_diagReducedStep`, `fullCouplingMatrix`, `fullCouplingKerBasis`,
  `finrank_range_fullCouplingMatrix_mulVecLin`, `diagQuotientMk_fullCouplingMatrix_eq_iff_eqvGen`.
-/

public section
noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Matrix

namespace Papers.arxiv_2411_06215.GeneralizedKleinBottle

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma zmod_two_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by revert u; decide
private lemma zpow_eq_ite_even_of_sq_eq_one {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1)
    (n : ℤ) : g ^ n = if Even n then 1 else g := by
  have hmul : g * g = 1 := by simpa [sq] using hg
  split_ifs with hn
  · rcases hn with ⟨m, rfl⟩; rw [← two_mul, zpow_mul, zpow_two, hmul, one_zpow]
  · rcases Int.not_even_iff_odd.mp hn with ⟨m, rfl⟩
    rw [zpow_add, zpow_mul, zpow_two, hmul, one_zpow, one_mul, zpow_one]
private lemma eqvGen_map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ {x y}, R x y → S (f x) (f y)) {a b : α} (h : Relation.EqvGen R a b) :
    Relation.EqvGen S (f a) (f b) := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ (hf hxy)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
private lemma eqvGen_symm_equiv {α β : Type} (e : α ≃ β) (R : α → α → Prop) (a b : α) :
    Relation.EqvGen R a b ↔ Relation.EqvGen (fun w₁ w₂ ↦ R (e.symm w₁) (e.symm w₂)) (e a) (e b) :=
  ⟨eqvGen_map e fun h ↦ by simpa only [e.symm_apply_apply] using h, fun h ↦ by
    simpa only [e.symm_apply_apply] using eqvGen_map e.symm id h⟩
private lemma eqvGen_of_closure_eq_top {G X : Type} [Group G] [MulAction G X] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {R : X → X → Prop} (hR_fwd : ∀ {x y}, R x y → ∃ g : G, g • x = y)
    (hR_bwd : ∀ g ∈ S, ∀ x, Relation.EqvGen R x (g • x)) (x y : X) :
    Relation.EqvGen R x y ↔ ∃ g : G, g • x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | rel _ _ hab => exact hR_fwd hab
    | refl a => exact ⟨1, one_smul G a⟩
    | symm a _ _ ih => obtain ⟨g, rfl⟩ := ih; exact ⟨g⁻¹, inv_smul_smul g a⟩
    | trans a _ _ _ _ ih₁ ih₂ =>
      obtain ⟨g₁, rfl⟩ := ih₁; obtain ⟨g₂, rfl⟩ := ih₂; exact ⟨g₂ * g₁, mul_smul g₂ g₁ a⟩
  · rintro ⟨g, rfl⟩; have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction generalizing x with
    | mem s hs => exact hR_bwd s hs x
    | one => simpa only [one_smul] using Relation.EqvGen.refl x
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      rw [mul_smul]; exact Relation.EqvGen.trans _ _ _ (ih₂ x) (ih₁ (g₂ • x))
    | inv g₁ _ ih₁ =>
      exact Relation.EqvGen.symm _ _ (by simpa only [smul_inv_smul] using ih₁ (g₁⁻¹ • x))
private lemma quotientMk_eq_iff_eqvGen_of_closure {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    {S : Set (KleinDeckGroup φ)} (hS : Subgroup.closure S = ⊤)
    {R : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) → Prop}
    (hR : ∀ x₁ y₁ q, R (x₁, y₁) q ↔ ∃ g ∈ S, g • ofProd φ (x₁, y₁) = ofProd φ q)
    (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    quotientMk φ p = quotientMk φ q ↔ Relation.EqvGen R p q := by
  rw [eqvGen_symm_equiv (ofProd φ) R p q, eqvGen_of_closure_eq_top hS]
  · change Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) (ofProd φ p) =
        Quotient.mk (MulAction.orbitRel (KleinDeckGroup φ) (KleinCover φ)) (ofProd φ q) ↔ _
    rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  · intro w₁ w₂ hr; obtain ⟨⟨x₁, y₁⟩, rfl⟩ := (ofProd φ).surjective w₁
    obtain ⟨g, _, hg⟩ := (hR x₁ y₁ ((ofProd φ).symm w₂)).mp
      (by simpa only [Equiv.symm_apply_apply] using hr)
    exact ⟨g, by simpa only [Equiv.apply_symm_apply] using hg⟩
  · intro g hg w; obtain ⟨⟨x₁, y₁⟩, rfl⟩ := (ofProd φ).surjective w
    exact Relation.EqvGen.rel _ _
      (by rw [Equiv.symm_apply_apply, hR]; exact ⟨g, hg, by rw [Equiv.apply_symm_apply]⟩)
private lemma deckMk_zero_left_smul_ofProd {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (b : Fin k₂ → ℤ) (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    deckMk φ 0 b • ofProd φ (x, y) =
      ofProd φ (glIntAction (φ (Multiplicative.ofAdd b)) x, y + intVec b) := by
  rw [deckMk_smul_ofProd, intVec_zero, add_zero]
private lemma deckMk_zero_right_smul_ofProd {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (a : Fin k₁ → ℤ) (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    deckMk φ a 0 • ofProd φ (x, y) = ofProd φ (x + intVec a, y) := by
  rw [deckMk_smul_ofProd, ofAdd_zero, map_one, glIntAction_one, ContinuousLinearEquiv.refl_apply,
    intVec_zero, add_zero]
private lemma smul_ofProd_eq_iff {k₁ k₂ : ℕ}
    {φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ}
    {g : KleinDeckGroup φ} {p q r : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)}
    (h : g • ofProd φ p = ofProd φ r) : g • ofProd φ p = ofProd φ q ↔ q = r := by
  rw [h, (ofProd φ).injective.eq_iff, eq_comm]

/-! ### Non-diagonal coordinate-swap Klein bottle -/

section SwapExample
private lemma swapGL2_pairwise_commute : Pairwise fun _ _ : Fin 1 ↦ Commute swapGL2 swapGL2 :=
  fun _ _ _ ↦ Commute.refl swapGL2
/-- Twist homomorphism `ℤ¹ → GL(2, ℤ)` sending `b` to `swapGL2 ^ b 0`. -/
def swapKleinTwist : Multiplicative (Fin 1 → ℤ) →* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  kleinTwistOfCommuting (fun _ : Fin 1 ↦ swapGL2) swapGL2_pairwise_commute
/-- Unfolding identity for `swapKleinTwist`. -/
theorem swapKleinTwist_def : swapKleinTwist =
    kleinTwistOfCommuting (fun _ : Fin 1 ↦ swapGL2) (fun ⦃_ _⦄ _ ↦ Commute.refl swapGL2) := by rfl
/-- Evaluates `swapKleinTwist` on `Multiplicative.ofAdd b` as `swapGL2 ^ (b 0)`. -/
@[simp, grind =] theorem swapKleinTwist_ofAdd (b : Fin 1 → ℤ) :
    swapKleinTwist (Multiplicative.ofAdd b) = swapGL2 ^ (b 0) := by
  rw [swapKleinTwist, kleinTwistOfCommuting_ofAdd]; simp [List.ofFn_succ]
/-- The image of `swapKleinTwist` contains a non-diagonal matrix in $\mathrm{GL}(2, \mathbb{Z})$. -/
theorem exists_not_isDiag_swapKleinTwist :
    ∃ g : Multiplicative (Fin 1 → ℤ), ¬ Matrix.IsDiag (swapKleinTwist g).1 :=
  ⟨Multiplicative.ofAdd (fun _ ↦ 1), by simpa using not_isDiag_swapGL2⟩
/-- Every element in the image of `swapKleinTwist` is an involution. -/
@[simp, grind =] theorem swapKleinTwist_sq (g : Multiplicative (Fin 1 → ℤ)) :
    swapKleinTwist g ^ 2 = 1 := by
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective g
  rw [swapKleinTwist_ofAdd, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    swapGL2_sq, one_zpow]
private lemma range_swapKleinTwist_eq :
    (swapKleinTwist.range : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ)) = {1, swapGL2} := by
  ext M; change M ∈ swapKleinTwist.range ↔ M = 1 ∨ M = swapGL2
  rw [MonoidHom.mem_range]; refine ⟨fun ⟨g, hg⟩ ↦ ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective g; subst hg
    rw [swapKleinTwist_ofAdd, zpow_eq_ite_even_of_sq_eq_one swapGL2_sq]; split_ifs <;> simp
  · rintro (rfl | rfl); · exact ⟨1, map_one swapKleinTwist⟩
    exact ⟨Multiplicative.ofAdd (fun _ ↦ 1), by simp⟩
/-- The image subgroup of `swapKleinTwist` in $\mathrm{GL}(2, \mathbb{Z})$ has order $2$. -/
theorem natCard_range_swapKleinTwist : Nat.card swapKleinTwist.range = 2 := by
  change Nat.card (swapKleinTwist.range : Set (Matrix.GeneralLinearGroup (Fin 2) ℤ)) = 2
  rw [range_swapKleinTwist_eq, Nat.card_coe_set_eq, Set.ncard_pair swapGL2_ne_one.symm]
/-- `glIntAction swapGL2` swaps the two coordinates of `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem glIntAction_swapGL2 (x : EuclideanSpace ℝ (Fin 2)) :
    glIntAction swapGL2 x = WithLp.toLp 2 fun i : Fin 2 ↦ x (1 - i) := by
  ext i; fin_cases i <;> simp [glIntAction_apply, swapGL2_def, Fin.sum_univ_two]
/-- Parity-conditional action formula for `swapKleinTwist` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem glIntAction_swapKleinTwist_ite (b : Fin 1 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    glIntAction (swapKleinTwist (Multiplicative.ofAdd b)) x =
      if Even (b 0) then x else WithLp.toLp 2 fun i : Fin 2 ↦ x (1 - i) := by
  rw [swapKleinTwist_ofAdd, zpow_eq_ite_even_of_sq_eq_one swapGL2_sq]; split_ifs <;> simp
/-- For even `b 0`, `swapKleinTwist` acts as the identity on `EuclideanSpace ℝ (Fin 2)`. -/
theorem glIntAction_swapKleinTwist_of_even {b : Fin 1 → ℤ} (hb : Even (b 0))
    (x : EuclideanSpace ℝ (Fin 2)) :
    glIntAction (swapKleinTwist (Multiplicative.ofAdd b)) x = x := by
  rw [glIntAction_swapKleinTwist_ite]; simp [hb]
/-- For odd `b 0`, `swapKleinTwist` swaps the two coordinates of `EuclideanSpace ℝ (Fin 2)`. -/
theorem glIntAction_swapKleinTwist_of_odd {b : Fin 1 → ℤ} (hb : Odd (b 0))
    (x : EuclideanSpace ℝ (Fin 2)) : glIntAction (swapKleinTwist (Multiplicative.ofAdd b)) x =
      WithLp.toLp 2 fun i : Fin 2 ↦ x (1 - i) := by
  rw [glIntAction_swapKleinTwist_ite]; simp [Int.not_even_iff_odd.mpr hb]
/-- Explicit deck action formula for `swapKleinTwist` when `b 0` is even. -/
theorem deckMk_swapKleinTwist_smul_of_even {b : Fin 1 → ℤ} (hb : Even (b 0)) (a : Fin 2 → ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) :
    deckMk swapKleinTwist a b • ofProd swapKleinTwist (x, y) =
      ofProd swapKleinTwist (x + intVec a, y + intVec b) := by
  rw [deckMk_smul_ofProd, glIntAction_swapKleinTwist_of_even hb]
/-- Explicit deck action formula for `swapKleinTwist` when `b 0` is odd. -/
theorem deckMk_swapKleinTwist_smul_of_odd {b : Fin 1 → ℤ} (hb : Odd (b 0)) (a : Fin 2 → ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) :
    deckMk swapKleinTwist a b • ofProd swapKleinTwist (x, y) =
      ofProd swapKleinTwist
        ((WithLp.toLp 2 fun i : Fin 2 ↦ x (1 - i)) + intVec a, y + intVec b) := by
  rw [deckMk_smul_ofProd, glIntAction_swapKleinTwist_of_odd hb]
end SwapExample

/-! ### Hidden tori from identical columns and rank deficiency -/

section HiddenTori
variable {k₁ k₂ : ℕ}
private lemma intVec_zsmul {d : ℕ} (n : ℤ) (v : Fin d → ℤ) :
    intVec (n • v) = (n : ℝ) • intVec v := by ext l; simp [zsmul_eq_mul]
private lemma intCast_single_zmod2 {d : ℕ} (j l : Fin d) :
    ((Pi.single (M := fun _ : Fin d ↦ ℤ) j 1 l : ℤ) : ZMod 2) =
      Pi.single (M := fun _ : Fin d ↦ ZMod 2) j 1 l := by by_cases hl : l = j <;> simp [hl]
private lemma mulVec_single_zmod2 (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (j : Fin k₂)
    (r : Fin k₁) : B.mulVec (Pi.single j 1) r = B r j := by
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single j (fun l hl ↦ by simp [Pi.single_eq_of_ne hl]), Pi.single_eq_same,
    mul_one]
private lemma diagonalKleinTwist_ofAdd_eq_one_of_mulVec_eq_zero
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {b : Fin k₂ → ℤ}
    (hb : B.mulVec (fun j ↦ (b j : ZMod 2)) = 0) :
    diagonalKleinTwist B (Multiplicative.ofAdd b) = 1 := by
  rw [← diagModTwoKleinTwist_ofAdd_intCast]; apply Units.ext; rw [val_diagModTwoKleinTwist]
  have hz : Multiplicative.toAdd (Multiplicative.ofAdd fun j ↦ (b j : ZMod 2)) =
      fun j ↦ (b j : ZMod 2) := rfl
  rw [hz, hb]; simp [Matrix.diagonal_one]
private lemma diagQuotientMk_add_intVec_of_twist_eq_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {b : Fin k₂ → ℤ} (hb : diagonalKleinTwist B (Multiplicative.ofAdd b) = 1)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    diagQuotientMk B (x, y + intVec b) = diagQuotientMk B (x, y) :=
  ((diagQuotientMk_eq_iff B).mpr ⟨0, b, by
    rw [hb, glIntAction_one, ContinuousLinearEquiv.refl_apply, intVec_zero, add_zero], rfl⟩).symm
private lemma mulVec_single_add_single_eq_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {i j : Fin k₂} (hcol : ∀ r, B r i = B r j) : B.mulVec (Pi.single i 1 + Pi.single j 1) = 0 :=
  funext fun r ↦ by rw [Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply, mulVec_single_zmod2,
    mulVec_single_zmod2, hcol r, CharTwo.add_self_eq_zero]
/-- When columns `i` and `j` of `B` are equal, `e_i + e_j` lies in `(diagonalKleinTwist B).ker`. -/
theorem diagonalKleinTwist_single_add_single_eq_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {i j : Fin k₂} (hcol : ∀ r, B r i = B r j) :
    diagonalKleinTwist B (Multiplicative.ofAdd (Pi.single i 1 + Pi.single j 1)) = 1 :=
  diagonalKleinTwist_ofAdd_eq_one_of_mulVec_eq_zero B (by
    rw [show (fun l : Fin k₂ ↦ (((Pi.single i 1 + Pi.single j 1 : Fin k₂ → ℤ) l : ℤ) : ZMod 2)) =
      Pi.single i 1 + Pi.single j 1 by ext l; simp [intCast_single_zmod2]]
    exact mulVec_single_add_single_eq_zero B hcol)
/-- When columns `i` and `j` of `B` are equal, `-e_i + e_j` lies in `(diagonalKleinTwist B).ker`. -/
theorem diagonalKleinTwist_neg_single_add_single_eq_one (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {i j : Fin k₂} (hcol : ∀ r, B r i = B r j) :
    diagonalKleinTwist B (Multiplicative.ofAdd (-Pi.single i 1 + Pi.single j 1)) = 1 :=
  diagonalKleinTwist_ofAdd_eq_one_of_mulVec_eq_zero B (by
    rw [show (fun l : Fin k₂ ↦ (((-Pi.single i 1 + Pi.single j 1 : Fin k₂ → ℤ) l : ℤ) : ZMod 2)) =
      Pi.single i 1 + Pi.single j 1 by ext l; simp [intCast_single_zmod2, CharTwo.neg_eq]]
    exact mulVec_single_add_single_eq_zero B hcol)
/-- Equal-column untwisted Klein shift `(x, y + e_i + e_j) ~ (x, y)` on `DiagonalKleinBottle B`. -/
theorem diagQuotientMk_add_single_add_single (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {i j : Fin k₂}
    (hcol : ∀ r, B r i = B r j) (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    diagQuotientMk B (x, y + intVec (Pi.single i 1 + Pi.single j 1)) = diagQuotientMk B (x, y) :=
  diagQuotientMk_add_intVec_of_twist_eq_one B
    (diagonalKleinTwist_single_add_single_eq_one B hcol) x y
/-- Equal-column untwisted Klein shift `(x, y - e_i + e_j) ~ (x, y)` on `DiagonalKleinBottle B`. -/
theorem diagQuotientMk_add_neg_single_add_single (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {i j : Fin k₂} (hcol : ∀ r, B r i = B r j) (x : EuclideanSpace ℝ (Fin k₁))
    (y : EuclideanSpace ℝ (Fin k₂)) :
    diagQuotientMk B (x, y + intVec (-Pi.single i 1 + Pi.single j 1)) = diagQuotientMk B (x, y) :=
  diagQuotientMk_add_intVec_of_twist_eq_one B
    (diagonalKleinTwist_neg_single_add_single_eq_one B hcol) x y
/-- On irreducible $\mathbb{K}(1, n, B)$, shifting Klein coordinates by `e_i + e_j` is untwisted. -/
theorem diagQuotientMk_fin_one_add_single_add_single {n : ℕ} {B : Matrix (Fin 1) (Fin n) (ZMod 2)}
    (hB : IsIrreducibleCoupling B) (i j : Fin n) (x : EuclideanSpace ℝ (Fin 1))
    (y : EuclideanSpace ℝ (Fin n)) :
    diagQuotientMk B (x, y + intVec (Pi.single i 1 + Pi.single j 1)) = diagQuotientMk B (x, y) :=
  diagQuotientMk_add_single_add_single B
    (fun _ ↦ by rw [(isIrreducibleCoupling_fin_one_left_iff B).mp hB]; rfl) x y
/-- On irreducible $\mathbb{K}(1, n, B)$, a Klein shift by `-e_i + e_j` is untwisted. -/
theorem diagQuotientMk_fin_one_add_neg_single_add_single {n : ℕ}
    {B : Matrix (Fin 1) (Fin n) (ZMod 2)} (hB : IsIrreducibleCoupling B) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin 1)) (y : EuclideanSpace ℝ (Fin n)) :
    diagQuotientMk B (x, y + intVec (-Pi.single i 1 + Pi.single j 1)) = diagQuotientMk B (x, y) :=
  diagQuotientMk_add_neg_single_add_single B
    (fun _ ↦ by rw [(isIrreducibleCoupling_fin_one_left_iff B).mp hB]; rfl) x y
/-- First rotated hidden-torus direction `(e_i + e_j) / √2` in `EuclideanSpace ℝ (Fin k₂)`. -/
def hiddenTorusDirPos (i j : Fin k₂) : EuclideanSpace ℝ (Fin k₂) :=
  (Real.sqrt 2)⁻¹ • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1)
/-- Unfolding identity for `hiddenTorusDirPos`. -/
theorem hiddenTorusDirPos_def (i j : Fin k₂) : hiddenTorusDirPos i j =
    (Real.sqrt 2)⁻¹ • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1) := by rfl
/-- Second rotated hidden-torus direction `(-e_i + e_j) / √2` in `EuclideanSpace ℝ (Fin k₂)`. -/
def hiddenTorusDirNeg (i j : Fin k₂) : EuclideanSpace ℝ (Fin k₂) :=
  (Real.sqrt 2)⁻¹ • (-EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1)
/-- Unfolding identity for `hiddenTorusDirNeg`. -/
theorem hiddenTorusDirNeg_def (i j : Fin k₂) : hiddenTorusDirNeg i j =
    (Real.sqrt 2)⁻¹ • (-EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1) := by rfl
/-- Scaling `hiddenTorusDirPos i j` by `√2` recovers the integer shift `e_i + e_j`. -/
@[simp, grind =] theorem sqrt_two_smul_hiddenTorusDirPos (i j : Fin k₂) :
    Real.sqrt 2 • hiddenTorusDirPos i j = intVec (Pi.single i 1 + Pi.single j 1) := by
  rw [hiddenTorusDirPos_def, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),
    one_smul, intVec_add, intVec_single, intVec_single, Int.cast_one]
/-- Scaling `hiddenTorusDirNeg i j` by `√2` recovers the integer shift `-e_i + e_j`. -/
@[simp, grind =] theorem sqrt_two_smul_hiddenTorusDirNeg (i j : Fin k₂) :
    Real.sqrt 2 • hiddenTorusDirNeg i j = intVec (-Pi.single i 1 + Pi.single j 1) := by
  rw [hiddenTorusDirNeg_def, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),
    one_smul, intVec_add, intVec_neg, intVec_single, intVec_single, Int.cast_one]
private lemma inner_single_single_real (i j : Fin k₂) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
/-- For `i ≠ j`, `hiddenTorusDirPos i j` has unit Euclidean norm. -/
@[simp] theorem norm_hiddenTorusDirPos {i j : Fin k₂} (hij : i ≠ j) :
    ‖hiddenTorusDirPos i j‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, PiLp.norm_single, PiLp.norm_single, inner_single_single_real]
    simp [hij]; norm_num
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hiddenTorusDirPos_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    ← Real.sqrt_sq (norm_nonneg _), hsq, inv_mul_cancel₀ hpos.ne']
/-- For `i ≠ j`, `hiddenTorusDirNeg i j` has unit Euclidean norm. -/
@[simp] theorem norm_hiddenTorusDirNeg {i j : Fin k₂} (hij : i ≠ j) :
    ‖hiddenTorusDirNeg i j‖ = 1 := by
  have hsq : ‖-EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_neg, PiLp.norm_single, PiLp.norm_single, inner_neg_left,
      inner_single_single_real]; simp [hij]; norm_num
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hiddenTorusDirNeg_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    ← Real.sqrt_sq (norm_nonneg _), hsq, inv_mul_cancel₀ hpos.ne']
/-- For `i ≠ j`, `hiddenTorusDirPos i j` and `hiddenTorusDirNeg i j` are orthogonal. -/
@[simp] theorem inner_hiddenTorusDirPos_hiddenTorusDirNeg {i j : Fin k₂} (hij : i ≠ j) :
    inner ℝ (hiddenTorusDirPos i j) (hiddenTorusDirNeg i j) = 0 := by
  rw [hiddenTorusDirPos_def, hiddenTorusDirNeg_def, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right, inner_neg_right, inner_neg_right,
    inner_single_single_real, inner_single_single_real, inner_single_single_real,
    inner_single_single_real]; simp [hij, hij.symm]
private lemma hiddenTorusRaw_shift (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {i j : Fin k₂}
    (hcol : ∀ r, B r i = B r j) (x₀ : EuclideanSpace ℝ (Fin k₁)) (y₀ : EuclideanSpace ℝ (Fin k₂))
    (u₀ u₁ : ℝ) (m₀ m₁ : ℤ) :
    diagQuotientMk B (x₀, y₀ + ((u₀ + m₀) * Real.sqrt 2) • hiddenTorusDirPos i j +
      ((u₁ + m₁) * Real.sqrt 2) • hiddenTorusDirNeg i j) =
      diagQuotientMk B (x₀, y₀ + (u₀ * Real.sqrt 2) • hiddenTorusDirPos i j +
        (u₁ * Real.sqrt 2) • hiddenTorusDirNeg i j) := by
  let b : Fin k₂ → ℤ :=
    m₀ • (Pi.single i 1 + Pi.single j 1) + m₁ • (-Pi.single i 1 + Pi.single j 1)
  have hb_twist : diagonalKleinTwist B (Multiplicative.ofAdd b) = 1 := by
    dsimp only [b]; rw [ofAdd_add, map_mul, ofAdd_zsmul, ofAdd_zsmul, map_zpow, map_zpow,
      diagonalKleinTwist_single_add_single_eq_one B hcol,
      diagonalKleinTwist_neg_single_add_single_eq_one B hcol, one_zpow, one_zpow, mul_one]
  have hy : y₀ + ((u₀ + m₀) * Real.sqrt 2) • hiddenTorusDirPos i j +
      ((u₁ + m₁) * Real.sqrt 2) • hiddenTorusDirNeg i j =
      (y₀ + (u₀ * Real.sqrt 2) • hiddenTorusDirPos i j +
        (u₁ * Real.sqrt 2) • hiddenTorusDirNeg i j) + intVec b := by
    have hb_vec : intVec b = (m₀ : ℝ) • intVec (Pi.single i 1 + Pi.single j 1) +
        (m₁ : ℝ) • intVec (-Pi.single i 1 + Pi.single j 1) := by
      dsimp only [b]; rw [intVec_add, intVec_zsmul, intVec_zsmul]
    rw [add_mul, add_smul, mul_smul (m₀ : ℝ), sqrt_two_smul_hiddenTorusDirPos,
      add_mul, add_smul, mul_smul (m₁ : ℝ), sqrt_two_smul_hiddenTorusDirNeg, hb_vec]; abel
  rw [hy]; exact diagQuotientMk_add_intVec_of_twist_eq_one B hb_twist x₀ _
/-- Descended hidden-$2$-torus slice map `UnitAddTorus (Fin 2) → DiagonalKleinBottle B` when
columns `i` and `j` of `B` coincide. -/
def hiddenTorusMap (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i j : Fin k₂)
    (hcol : ∀ r, B r i = B r j) (x₀ : EuclideanSpace ℝ (Fin k₁)) (y₀ : EuclideanSpace ℝ (Fin k₂))
    (z : UnitAddTorus (Fin 2)) : DiagonalKleinBottle B :=
  Quotient.liftOn₂ (z 0) (z 1)
    (fun u₀ u₁ : ℝ ↦ diagQuotientMk B (x₀, y₀ + (u₀ * Real.sqrt 2) • hiddenTorusDirPos i j +
      (u₁ * Real.sqrt 2) • hiddenTorusDirNeg i j)) fun u₀ u₁ u₀' u₁' hu₀ hu₁ ↦ by
      obtain ⟨m₀, hm₀⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hu₀)
      obtain ⟨m₁, hm₁⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hu₁)
      have hu₀' : u₀' = u₀ + (m₀ : ℝ) := by rw [zsmul_one] at hm₀; linarith
      have hu₁' : u₁' = u₁ + (m₁ : ℝ) := by rw [zsmul_one] at hm₁; linarith
      rw [hu₀', hu₁']; exact (hiddenTorusRaw_shift B hcol x₀ y₀ u₀ u₁ m₀ m₁).symm
/-- Evaluates `hiddenTorusMap` on real representatives in `UnitAddTorus (Fin 2)`. -/
@[simp] theorem hiddenTorusMap_coe (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i j : Fin k₂)
    (hcol : ∀ r, B r i = B r j) (x₀ : EuclideanSpace ℝ (Fin k₁)) (y₀ : EuclideanSpace ℝ (Fin k₂))
    (u : Fin 2 → ℝ) : hiddenTorusMap B i j hcol x₀ y₀ (fun s ↦ (u s : UnitAddCircle)) =
      diagQuotientMk B (x₀, y₀ + (u 0 * Real.sqrt 2) • hiddenTorusDirPos i j +
        (u 1 * Real.sqrt 2) • hiddenTorusDirNeg i j) := by rfl
private lemma isLocalDiffeomorph_pi_coe_fin2 (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) n
      (fun w : Fin 2 → ℝ ↦ fun s ↦ (w s : UnitAddCircle)) := fun w ↦ by
  let Iπ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let π : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun u s ↦ (u s : UnitAddCircle)
  let z : UnitAddTorus (Fin 2) := π w; let c := TauCeti.extChartPartialDiffeomorph Iπ n z
  have hz_src : z ∈ c.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source Iπ n z).mpr BoundarylessManifold.isInteriorPoint
  have hsymm_coe : ∀ u ∈ c.target, c.symm u = π u := fun u hu ↦ by
    have hu' : u ∈ (extChartAt Iπ z).target :=
      interior_subset (by rwa [TauCeti.extChartPartialDiffeomorph_target] at hu)
    rw [TauCeti.extChartAt_pi] at hu'; change c.toPartialEquiv.symm u = _
    rw [TauCeti.extChartPartialDiffeomorph_symm_apply, TauCeti.extChartAt_pi]
    ext s; exact AddCircle.extChartAt_symm_apply (z s) (hu' s (Set.mem_univ s))
  have hcz_tgt : c z ∈ c.target := c.toPartialEquiv.map_source hz_src
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp
    ((hsymm_coe (c z) hcz_tgt).symm.trans (c.toPartialEquiv.left_inv hz_src)).symm
  let shift : (Fin 2 → ℝ) ≃ₘ^n⟮𝓘(ℝ, Fin 2 → ℝ), 𝓘(ℝ, Fin 2 → ℝ)⟯ (Fin 2 → ℝ) :=
    { toFun := fun v ↦ v + fun s ↦ (m s : ℝ), invFun := fun v ↦ v - fun s ↦ (m s : ℝ)
      left_inv := fun v ↦ by simp, right_inv := fun v ↦ by simp
      contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
      contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const) }
  have hshift_mem : shift w ∈ c.symm.source := by
    change w + (fun s ↦ (m s : ℝ)) ∈ c.target; rwa [← hm]
  have hc_at : IsLocalDiffeomorphAt 𝓘(ℝ, Fin 2 → ℝ) Iπ n π (shift w) :=
    TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := c.symm) hshift_mem fun u hu ↦ (hsymm_coe u hu).symm
  have hcomp_eq : π ∘ shift = π := funext fun v ↦ funext fun s ↦ by
    have hm0 : ((m s : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨m s, zsmul_one (m s)⟩
    change ((v s + (m s : ℝ) : ℝ) : UnitAddCircle) = (v s : UnitAddCircle)
    rw [AddCircle.coe_add, hm0, add_zero]
  change IsLocalDiffeomorphAt 𝓘(ℝ, Fin 2 → ℝ) Iπ n π w
  rw [← hcomp_eq]; exact (shift.isLocalDiffeomorph w).comp _ _ hc_at
/-- Smoothness (`ContMDiff` of any order `n`, in particular `∞`) of `hiddenTorusMap`. -/
theorem contMDiff_hiddenTorusMap (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i j : Fin k₂)
    (hcol : ∀ r, B r i = B r j) (x₀ : EuclideanSpace ℝ (Fin k₁)) (y₀ : EuclideanSpace ℝ (Fin k₂))
    (n : ℕ∞ω) : ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) n
      (hiddenTorusMap B i j hcol x₀ y₀) := by
  rw [← (isLocalDiffeomorph_pi_coe_fin2 n).contMDiff_comp_iff
    TauCeti.UnitAddTorus.surjective_coe le_rfl]
  have haff : ContDiff ℝ n (fun u : Fin 2 → ℝ ↦
      (x₀, y₀ + (u 0 * Real.sqrt 2) • hiddenTorusDirPos i j +
        (u 1 * Real.sqrt 2) • hiddenTorusDirNeg i j)) := by fun_prop
  exact (contMDiff_quotientMk (diagonalKleinTwist B) n).comp haff.contMDiff
/-- Continuity of `hiddenTorusMap`. -/
theorem continuous_hiddenTorusMap (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (i j : Fin k₂)
    (hcol : ∀ r, B r i = B r j) (x₀ : EuclideanSpace ℝ (Fin k₁)) (y₀ : EuclideanSpace ℝ (Fin k₂)) :
    Continuous (hiddenTorusMap B i j hcol x₀ y₀) :=
  (contMDiff_hiddenTorusMap B i j hcol x₀ y₀ 0).continuous
/-- When `i ≠ j` have equal columns in `B` and `x₀` avoids half-integers on an active row,
`hiddenTorusMap` is injective. -/
theorem hiddenTorusMap_injective (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {i j : Fin k₂}
    (hij : i ≠ j) (hcol : ∀ r, B r i = B r j) {x₀ : EuclideanSpace ℝ (Fin k₁)}
    (hx₀ : ∃ r, B r i = 1 ∧ ∀ m : ℤ, 2 * x₀ r ≠ (m : ℝ)) (y₀ : EuclideanSpace ℝ (Fin k₂)) :
    Function.Injective (hiddenTorusMap B i j hcol x₀ y₀) := by
  intro z₁ z₂ hz; obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z₁
  obtain ⟨u', rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z₂
  rw [hiddenTorusMap_coe, hiddenTorusMap_coe, diagQuotientMk_eq_iff] at hz
  obtain ⟨a, b, hx, hy⟩ := hz
  rw [mul_smul, mul_smul, mul_smul, mul_smul, sqrt_two_smul_hiddenTorusDirPos,
    sqrt_two_smul_hiddenTorusDirNeg] at hy
  have hcoord (l : Fin k₂) := congrArg (fun w : EuclideanSpace ℝ (Fin k₂) ↦ w l) hy
  have hbi : (b i : ℝ) = (u' 0 - u 0) - (u' 1 - u 1) := by
    have hi := hcoord i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, Pi.add_apply,
      Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi; push_cast at hi; linarith
  have hbj : (b j : ℝ) = (u' 0 - u 0) + (u' 1 - u 1) := by
    have hj := hcoord j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, Pi.add_apply,
      Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hj; push_cast at hj; linarith
  have hbl : ∀ l : Fin k₂, l ≠ i → l ≠ j → b l = 0 := fun l hli hlj ↦ by
    have hl := hcoord l
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, Pi.add_apply,
      Pi.neg_apply, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj] at hl
    push_cast at hl; simp only [add_zero, mul_zero] at hl
    exact Int.cast_eq_zero.mp (add_left_cancel (hl.symm.trans (add_zero _).symm))
  obtain ⟨r, hBri, hxr⟩ := hx₀
  have hmulVec : B.mulVec (fun l ↦ (b l : ZMod 2)) r = ((b i + b j : ℤ) : ZMod 2) := by
    rw [Matrix.mulVec, dotProduct,
      Fintype.sum_eq_add i j hij fun l ⟨hli, hlj⟩ ↦ by simp [hbl l hli hlj], ← hcol r, hBri]
    simp [Int.cast_add]
  have hmod_zero : ((b i + b j : ℤ) : ZMod 2) = 0 := by
    by_contra hne; have hrx := congrArg (fun w : EuclideanSpace ℝ (Fin k₁) ↦ w r) hx
    rw [PiLp.add_apply, glIntAction_diagonalKleinTwist_apply_ite, hmulVec, intVec_apply] at hrx
    simp only [hne, ↓reduceIte] at hrx; exact hxr (a r) (by linarith)
  obtain ⟨m₀, hm₀⟩ : (2 : ℤ) ∣ b i + b j := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b i + b j) 2).mp hmod_zero
  have hm₀R : (b i : ℝ) + (b j : ℝ) = 2 * (m₀ : ℝ) := by exact_mod_cast hm₀
  refine TauCeti.UnitAddTorus.coe_eq_coe_iff.mpr ⟨fun s ↦ if s = 0 then m₀ else b j - m₀, ?_⟩
  ext s; fin_cases s
  · change u' 0 = u 0 + ((if (0 : Fin 2) = 0 then m₀ else b j - m₀ : ℤ) : ℝ)
    simp only [↓reduceIte]; linarith
  · change u' 1 = u 1 + ((if (1 : Fin 2) = 0 then m₀ else b j - m₀ : ℤ) : ℝ)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, Int.cast_sub]; linarith
/-- When `i ≠ j` have equal columns in `B` and `x₀` avoids half-integers on an active row,
`hiddenTorusMap` is a closed topological embedding. -/
theorem isClosedEmbedding_hiddenTorusMap (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {i j : Fin k₂}
    (hij : i ≠ j) (hcol : ∀ r, B r i = B r j) {x₀ : EuclideanSpace ℝ (Fin k₁)}
    (hx₀ : ∃ r, B r i = 1 ∧ ∀ m : ℤ, 2 * x₀ r ≠ (m : ℝ)) (y₀ : EuclideanSpace ℝ (Fin k₂)) :
    Topology.IsClosedEmbedding (hiddenTorusMap B i j hcol x₀ y₀) :=
  (continuous_hiddenTorusMap B i j hcol x₀ y₀).isClosedEmbedding
    (hiddenTorusMap_injective B hij hcol hx₀ y₀)
private lemma quarter_two_mul_ne_int (m : ℤ) : 2 * (1 / 4 : ℝ) ≠ (m : ℝ) := fun hm ↦ by
  have h2m : 2 * m = 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith); omega
/-- For any irreducible `B` with `1 ≤ k₁` and distinct equal columns `i ≠ j`, the slice
`fun _ ↦ 1 / 4` embeds `UnitAddTorus (Fin 2)` as a closed hidden $2$-torus. -/
theorem isClosedEmbedding_hiddenTorusMap_quarter {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    (hk₁ : 1 ≤ k₁) (hB : IsIrreducibleCoupling B) {i j : Fin k₂} (hij : i ≠ j)
    (hcol : ∀ r, B r i = B r j) (y₀ : EuclideanSpace ℝ (Fin k₂)) : Topology.IsClosedEmbedding
      (hiddenTorusMap B i j hcol (WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)) y₀) := by
  obtain ⟨r, hr⟩ := hB.exists_toroidal_eq_one hk₁ i
  exact isClosedEmbedding_hiddenTorusMap B hij hcol ⟨r, hr, quarter_two_mul_ne_int⟩ y₀
/-- On irreducible $\mathbb{K}(1, n, B)$, every `i ≠ j` yields a closed hidden $2$-torus on
`x₀ = 1 / 4`. -/
theorem isClosedEmbedding_hiddenTorusMap_fin_one_quarter {n : ℕ}
    {B : Matrix (Fin 1) (Fin n) (ZMod 2)} (hB : IsIrreducibleCoupling B) {i j : Fin n}
    (hij : i ≠ j) (y₀ : EuclideanSpace ℝ (Fin n)) : Topology.IsClosedEmbedding
      (hiddenTorusMap B i j (fun _ ↦ by rw [(isIrreducibleCoupling_fin_one_left_iff B).mp hB]; rfl)
        (WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)) y₀) :=
  isClosedEmbedding_hiddenTorusMap_quarter le_rfl hB hij _ y₀
/-- Canonical $\{0, 1\}$-valued integer lift of a binary vector in `Fin d → ZMod 2`. -/
def zmodLiftVec {d : ℕ} (c : Fin d → ZMod 2) : Fin d → ℤ := fun j ↦ ((c j).val : ℤ)
/-- Unfolding identity for `zmodLiftVec`. -/
theorem zmodLiftVec_def {d : ℕ} (c : Fin d → ZMod 2) :
    zmodLiftVec c = fun j ↦ ((c j).val : ℤ) := by rfl
/-- Coordinate evaluation of `zmodLiftVec`. -/
@[simp, grind =] theorem zmodLiftVec_apply {d : ℕ} (c : Fin d → ZMod 2) (j : Fin d) :
    zmodLiftVec c j = ((c j).val : ℤ) := by rfl
/-- `zmodLiftVec` sends `0` to `0`. -/
@[simp, grind =] theorem zmodLiftVec_zero {d : ℕ} : zmodLiftVec (0 : Fin d → ZMod 2) = 0 := by
  ext j; rfl
/-- Reducing coordinate `j` of `zmodLiftVec c` modulo `2` recovers `c j`. -/
theorem intCast_zmodLiftVec_apply {d : ℕ} (c : Fin d → ZMod 2) (j : Fin d) :
    (zmodLiftVec c j : ZMod 2) = c j := by simp
private lemma intCast_zmodLiftVec {d : ℕ} (c : Fin d → ZMod 2) :
    (fun j ↦ (zmodLiftVec c j : ZMod 2)) = c := by ext j; simp
/-- `zmodLiftVec c = 0` if and only if `c = 0`. -/
@[simp, grind =] theorem zmodLiftVec_eq_zero {d : ℕ} {c : Fin d → ZMod 2} :
    zmodLiftVec c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by rw [← intCast_zmodLiftVec c, h]; rfl, fun h ↦ h ▸ zmodLiftVec_zero⟩
/-- Every non-zero binary vector lifts to a non-zero $\{0, 1\}$-valued integer vector. -/
theorem zmodLiftVec_ne_zero {d : ℕ} {c : Fin d → ZMod 2} (hc : c ≠ 0) : zmodLiftVec c ≠ 0 :=
  mt zmodLiftVec_eq_zero.mp hc
/-- Rank bound $\dim_{\mathbb{Z}/2\mathbb{Z}}(\mathrm{im}\,B) \leq k_2$. -/
theorem finrank_range_mulVecLin_le (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) ≤ k₂ := by
  have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fin_fun] at h; omega
/-- Rank-deficiency criterion: `finrank (range B.mulVecLin) < k₂` iff `ker B.mulVecLin ≠ ⊥`. -/
theorem finrank_range_mulVecLin_lt_iff_ker_ne_bot (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) < k₂ ↔ LinearMap.ker B.mulVecLin ≠ ⊥ := by
  have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fin_fun] at h; rw [Ne, ← Submodule.finrank_eq_zero]; omega
/-- Every `c ∈ ker(B)` lifts via `zmodLiftVec` into `(diagonalKleinTwist B).ker`. -/
theorem diagonalKleinTwist_zmodLiftVec_of_mem_ker (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {c : Fin k₂ → ZMod 2} (hc : c ∈ LinearMap.ker B.mulVecLin) :
    diagonalKleinTwist B (Multiplicative.ofAdd (zmodLiftVec c)) = 1 :=
  diagonalKleinTwist_ofAdd_eq_one_of_mulVec_eq_zero B
    (by rw [intCast_zmodLiftVec]; exact LinearMap.mem_ker.mp hc)
/-- Every `c ∈ ker(B)` induces an untwisted Klein shift `(x, y + zmodLiftVec c) ~ (x, y)`. -/
theorem diagQuotientMk_add_zmodLiftVec_of_mem_ker (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {c : Fin k₂ → ZMod 2} (hc : c ∈ LinearMap.ker B.mulVecLin)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    diagQuotientMk B (x, y + intVec (zmodLiftVec c)) = diagQuotientMk B (x, y) :=
  diagQuotientMk_add_intVec_of_twist_eq_one B (diagonalKleinTwist_zmodLiftVec_of_mem_ker B hc) x y
/-- Whenever `finrank (range B.mulVecLin) < k₂`, there exists a non-zero kernel vector whose
`{0, 1}`-lift acts as a non-zero untwisted Klein translation on `DiagonalKleinBottle B`. -/
theorem exists_untwisted_klein_shift_of_finrank_range_lt (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (hrank : Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) < k₂) :
    ∃ c ∈ LinearMap.ker B.mulVecLin, intVec (zmodLiftVec c) ≠ 0 ∧
      ∀ (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
        diagQuotientMk B (x, y + intVec (zmodLiftVec c)) = diagQuotientMk B (x, y) := by
  obtain ⟨c, hc, hc_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((finrank_range_mulVecLin_lt_iff_ker_ne_bot B).mp hrank)
  exact ⟨c, hc, by simpa using hc_ne, diagQuotientMk_add_zmodLiftVec_of_mem_ker B hc⟩
end HiddenTori

/-! ### Generator presentation and symmetry reduction -/

section GeneralGeneratorPresentation
variable {k₁ k₂ : ℕ} (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
private def deckLeftHom : Multiplicative (Fin k₁ → ℤ) →* KleinDeckGroup φ where
  toFun a := deckMk φ (Multiplicative.toAdd a) 0
  map_one' := rfl
  map_mul' a₁ a₂ := by
    change deckMk φ (Multiplicative.toAdd a₁ + Multiplicative.toAdd a₂) 0 = _
    rw [deckMk_mul, ofAdd_zero, map_one]; simp [add_comm]
private def deckRightHom : Multiplicative (Fin k₂ → ℤ) →* KleinDeckGroup φ where
  toFun b := deckMk φ 0 (Multiplicative.toAdd b)
  map_one' := rfl
  map_mul' b₁ b₂ := by
    change deckMk φ 0 (Multiplicative.toAdd b₁ + Multiplicative.toAdd b₂) = _
    rw [deckMk_mul]; simp [add_comm]
private lemma deckMk_zero_mem_iff {H : Subgroup (KleinDeckGroup φ)} {b : Fin k₂ → ℤ} :
    deckMk φ 0 b ∈ H ↔ Multiplicative.ofAdd b ∈ H.comap (deckRightHom φ) :=
  (Subgroup.mem_comap (f := deckRightHom φ)).symm
private lemma deckMk_eq_mul_left_right (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) :
    deckMk φ a b = deckMk φ a 0 * deckMk φ 0 b := by rw [deckMk_mul, ofAdd_zero, map_one]; simp
private lemma ofAdd_mem_comap_of_single {d : ℕ} {G : Type} [Group G]
    (f : Multiplicative (Fin d → ℤ) →* G) {H : Subgroup G}
    (hf : ∀ m : Fin d, f (Multiplicative.ofAdd (Pi.single m 1)) ∈ H) (v : Fin d → ℤ) :
    f (Multiplicative.ofAdd v) ∈ H := by
  refine Subgroup.mem_comap.mp ?_
  have hv : Multiplicative.ofAdd v =
      ∏ m : Fin d, Multiplicative.ofAdd (Pi.single m (1 : ℤ)) ^ v m := by
    conv_lhs => rw [← Finset.univ_sum_single v, ofAdd_sum]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [show Pi.single m (v m) = v m • Pi.single (M := fun _ : Fin d ↦ ℤ) m 1 by
      ext l; simp [Pi.single_apply], ofAdd_zsmul]
  rw [hv]; exact prod_mem fun m _ ↦ zpow_mem (Subgroup.mem_comap.mpr (hf m)) (v m)
/-- `KleinDeckGroup φ` is generated by unit shifts `(e_i, 0)` and `(0, e_j)`. -/
theorem closure_deckMk_single_union :
    Subgroup.closure ({g : KleinDeckGroup φ | ∃ i : Fin k₁, g = deckMk φ (Pi.single i 1) 0} ∪
      {g : KleinDeckGroup φ | ∃ j : Fin k₂, g = deckMk φ 0 (Pi.single j 1)}) = ⊤ := by
  rw [eq_top_iff]; rintro g -; obtain ⟨a, b, rfl⟩ := deckMk_surjective φ g
  rw [deckMk_eq_mul_left_right]; refine mul_mem ?_ ?_
  · exact ofAdd_mem_comap_of_single (deckLeftHom φ)
      (fun i ↦ Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) a
  · exact ofAdd_mem_comap_of_single (deckRightHom φ)
      (fun j ↦ Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)) b
/-- Elementary generator step relation on $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$ given by unit
toroidal shifts `(x + e_i, y)` and unit twisted Klein shifts `(φ(e_j) x, y + e_j)`. -/
def kleinGenStep (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) : Prop :=
  (∃ i : Fin k₁, q = (p.1 + intVec (Pi.single i 1), p.2)) ∨
    (∃ j : Fin k₂, q = (glIntAction (φ (Multiplicative.ofAdd (Pi.single j 1))) p.1,
      p.2 + intVec (Pi.single j 1)))
/-- Unfolding identity for `kleinGenStep`. -/
theorem kleinGenStep_def (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    kleinGenStep φ p q ↔ (∃ i : Fin k₁, q = (p.1 + intVec (Pi.single i 1), p.2)) ∨
      (∃ j : Fin k₂, q = (glIntAction (φ (Multiplicative.ofAdd (Pi.single j 1))) p.1,
        p.2 + intVec (Pi.single j 1))) := by rfl
/-- Two points in $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$ map to the same point in
`GeneralizedKleinBottle φ` iff they are related by `Relation.EqvGen (kleinGenStep φ)`. -/
theorem quotientMk_eq_iff_eqvGen_kleinGenStep
    (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    quotientMk φ p = quotientMk φ q ↔ Relation.EqvGen (kleinGenStep φ) p q := by
  refine quotientMk_eq_iff_eqvGen_of_closure φ (closure_deckMk_single_union φ)
    (fun x₁ y₁ q' ↦ ⟨?_, ?_⟩) p q
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, rfl⟩, deckMk_zero_right_smul_ofProd φ (Pi.single i 1) x₁ y₁⟩
    · exact ⟨_, Or.inr ⟨j, rfl⟩, deckMk_zero_left_smul_ofProd φ (Pi.single j 1) x₁ y₁⟩
  · rintro ⟨_, (⟨i, rfl⟩ | ⟨j, rfl⟩), hg⟩
    · exact Or.inl ⟨i, (smul_ofProd_eq_iff
        (deckMk_zero_right_smul_ofProd φ (Pi.single i 1) x₁ y₁)).mp hg⟩
    · exact Or.inr ⟨j, (smul_ofProd_eq_iff
        (deckMk_zero_left_smul_ofProd φ (Pi.single j 1) x₁ y₁)).mp hg⟩
end GeneralGeneratorPresentation

/-! ### Sign-diagonal subgroup and factorization of `diagonalKleinTwist` -/

section SignDiagFactorization
variable {k₁ k₂ : ℕ}
private lemma isDiag_mul_sign {M N : Matrix (Fin k₁) (Fin k₁) ℤ} (hM : Matrix.IsDiag M)
    (hN : Matrix.IsDiag N) : Matrix.IsDiag (M * N) := fun i j hij ↦ by
  change (M * N) i j = 0; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hil : i = l; · subst hil; rw [hN hij, mul_zero]
  · rw [hM hil, zero_mul]
/-- Subgroup of $\mathrm{GL}(k_1, \mathbb{Z})$ of diagonal matrices with entries in $\{1, -1\}$. -/
def signDiagSubgroup (k₁ : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin k₁) ℤ) where
  carrier := {M | Matrix.IsDiag M.val ∧ ∀ i, M.val i i = 1 ∨ M.val i i = -1}
  one_mem' := ⟨Matrix.isDiag_one, fun i ↦ Or.inl (Matrix.one_apply_eq i)⟩
  mul_mem' {M N} hM hN := ⟨isDiag_mul_sign hM.1 hN.1, fun i ↦ by
    change (M.val * N.val) i i = 1 ∨ (M.val * N.val) i i = -1
    rw [Matrix.mul_apply, Fintype.sum_eq_single i (fun l hl ↦ by rw [hM.1 hl.symm, zero_mul])]
    rcases hM.2 i with h₁ | h₁ <;> rcases hN.2 i with h₂ | h₂ <;> rw [h₁, h₂] <;> simp⟩
  inv_mem' {M} hM := by
    suffices hsq : M * M = 1 by rwa [inv_eq_of_mul_eq_one_right hsq]
    apply Units.ext; ext i j; change (M.val * M.val) i j = (1 : Matrix (Fin k₁) (Fin k₁) ℤ) i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.mul_apply,
        Fintype.sum_eq_single i (fun l hl ↦ by rw [hM.1 hl.symm, zero_mul]), Matrix.one_apply_eq]
      rcases hM.2 i with h | h <;> rw [h] <;> ring
    · rw [isDiag_mul_sign hM.1 hM.1 hij, Matrix.one_apply_ne hij]
/-- Membership characterization of `signDiagSubgroup k₁`. -/
@[simp, grind =] theorem mem_signDiagSubgroup_iff {M : Matrix.GeneralLinearGroup (Fin k₁) ℤ} :
    M ∈ signDiagSubgroup k₁ ↔ Matrix.IsDiag M.val ∧ ∀ i, M.val i i = 1 ∨ M.val i i = -1 := by rfl
private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> decide
private lemma neg_one_pow_zmod2_sq (a : ZMod 2) : (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ a.val = 1 := by
  rcases zmod_two_cases a with rfl | rfl <;> decide
private def signDiagUnit (u : Fin k₁ → ZMod 2) : Matrix.GeneralLinearGroup (Fin k₁) ℤ where
  val := Matrix.diagonal fun i ↦ (-1 : ℤ) ^ (u i).val
  inv := Matrix.diagonal fun i ↦ (-1 : ℤ) ^ (u i).val
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp [neg_one_pow_zmod2_sq, Matrix.diagonal_one]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp [neg_one_pow_zmod2_sq, Matrix.diagonal_one]
@[simp] private lemma signDiagUnit_val (u : Fin k₁ → ZMod 2) :
    (signDiagUnit u).val = Matrix.diagonal fun i ↦ (-1 : ℤ) ^ (u i).val := rfl
private lemma signDiagUnit_mem (u : Fin k₁ → ZMod 2) : signDiagUnit u ∈ signDiagSubgroup k₁ := by
  rw [mem_signDiagSubgroup_iff, signDiagUnit_val]; refine ⟨Matrix.isDiag_diagonal _, fun i ↦ ?_⟩
  rw [Matrix.diagonal_apply_eq]
  rcases zmod_two_cases (u i) with h | h <;> rw [h] <;> [left; right] <;> decide
/-- Group isomorphism $(\mathbb{Z}/2\mathbb{Z})^{k_1} \simeq^* \mathrm{signDiagSubgroup}\,k_1$. -/
def signDiagMulEquiv (k₁ : ℕ) : Multiplicative (Fin k₁ → ZMod 2) ≃* signDiagSubgroup k₁ where
  toFun c := ⟨signDiagUnit (Multiplicative.toAdd c), signDiagUnit_mem (Multiplicative.toAdd c)⟩
  invFun M := Multiplicative.ofAdd fun i ↦ if M.1.val i i = 1 then 0 else 1
  left_inv c := by
    ext i; simp only [toAdd_ofAdd, signDiagUnit_val, Matrix.diagonal_apply_eq]
    rcases zmod_two_cases (Multiplicative.toAdd c i) with h | h <;> rw [h] <;> decide
  right_inv := fun ⟨M, hM⟩ ↦ by
    obtain ⟨hdiag, hpm⟩ := mem_signDiagSubgroup_iff.mp hM
    apply Subtype.ext; apply Units.ext; ext i j; simp only [signDiagUnit_val, toAdd_ofAdd]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]; rcases hpm i with h | h <;> rw [h] <;> decide
    · rw [Matrix.diagonal_apply_ne _ hij, hdiag hij]
  map_mul' c₁ c₂ := by
    apply Subtype.ext; apply Units.ext; ext i j
    change (signDiagUnit (Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂)).val i j =
      ((signDiagUnit (Multiplicative.toAdd c₁)).val *
        (signDiagUnit (Multiplicative.toAdd c₂)).val) i j
    simp only [signDiagUnit_val, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j; · subst hij; simp [neg_one_pow_zmod2_add]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
/-- Underlying matrix formula for `signDiagMulEquiv k₁ (Multiplicative.ofAdd u)`. -/
@[simp, grind =] theorem val_signDiagMulEquiv_ofAdd (u : Fin k₁ → ZMod 2) :
    ((signDiagMulEquiv k₁ (Multiplicative.ofAdd u)).1).1 =
      Matrix.diagonal fun i ↦ (-1 : ℤ) ^ (u i).val := by rfl
/-- Factorization of `diagonalKleinTwist B` through `B.mulVec` and `signDiagMulEquiv`. -/
theorem diagonalKleinTwist_ofAdd_eq_signDiagMulEquiv (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (b : Fin k₂ → ℤ) : diagonalKleinTwist B (Multiplicative.ofAdd b) =
      (signDiagMulEquiv k₁ (Multiplicative.ofAdd (B.mulVec (fun j ↦ (b j : ZMod 2))))).1 := by
  rw [← diagModTwoKleinTwist_ofAdd_intCast]; apply Units.ext
  rw [val_diagModTwoKleinTwist, val_signDiagMulEquiv_ofAdd]; rfl
/-- Kernel characterization of `diagonalKleinTwist B` via modulo-$2$ reduction into `ker B`. -/
theorem ofAdd_mem_ker_diagonalKleinTwist_iff (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {b : Fin k₂ → ℤ} : Multiplicative.ofAdd b ∈ (diagonalKleinTwist B).ker ↔
      (fun j ↦ (b j : ZMod 2)) ∈ LinearMap.ker B.mulVecLin := by
  rw [MonoidHom.mem_ker, diagonalKleinTwist_ofAdd_eq_signDiagMulEquiv]
  change (signDiagMulEquiv k₁ (Multiplicative.ofAdd (B.mulVec (fun j ↦ (b j : ZMod 2))))).1 =
      ((1 : signDiagSubgroup k₁).1) ↔ _
  rw [Subtype.val_injective.eq_iff, map_eq_one_iff (signDiagMulEquiv k₁)
    (signDiagMulEquiv k₁).injective, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact Multiplicative.ofAdd.injective.eq_iff
/-- Additive decomposition of `(diagonalKleinTwist B).ker` into even plus lifted kernel vectors. -/
theorem ofAdd_mem_ker_diagonalKleinTwist_iff_exists_two_smul_add
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {b : Fin k₂ → ℤ} :
    Multiplicative.ofAdd b ∈ (diagonalKleinTwist B).ker ↔
      ∃ q : Fin k₂ → ℤ, ∃ c ∈ LinearMap.ker B.mulVecLin, b = 2 • q + zmodLiftVec c := by
  rw [ofAdd_mem_ker_diagonalKleinTwist_iff]; refine ⟨fun hb ↦ ?_, fun ⟨q, c, hc, hEq⟩ ↦ ?_⟩
  · let c : Fin k₂ → ZMod 2 := fun j ↦ (b j : ZMod 2)
    have hdvd : ∀ j : Fin k₂, (2 : ℤ) ∣ b j - zmodLiftVec c j := fun j ↦ by
      have hz : ((b j - zmodLiftVec c j : ℤ) : ZMod 2) = 0 := by simp [c]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b j - zmodLiftVec c j) 2).mp hz
    choose q hq using hdvd
    exact ⟨q, c, hb, funext fun j ↦ by simp only [Pi.add_apply, two_smul]; linarith [hq j]⟩
  · subst hEq; rwa [show (fun j ↦ (((2 • q + zmodLiftVec c) j : ℤ) : ZMod 2)) = c by
      ext j; simp [two_smul, Int.cast_add, CharTwo.add_self_eq_zero]]
private def rangeMulVecToRangeTwistHom (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Multiplicative (LinearMap.range B.mulVecLin) →* (diagonalKleinTwist B).range where
  toFun y := ⟨(signDiagMulEquiv k₁ (Multiplicative.ofAdd (Multiplicative.toAdd y).1)).1, by
    obtain ⟨u, hu⟩ := (Multiplicative.toAdd y).2; refine ⟨Multiplicative.ofAdd (zmodLiftVec u), ?_⟩
    rw [diagonalKleinTwist_ofAdd_eq_signDiagMulEquiv, intCast_zmodLiftVec]
    change (signDiagMulEquiv k₁ (Multiplicative.ofAdd (B.mulVecLin u))).1 = _; rw [hu]⟩
  map_one' := Subtype.ext (by
    change (signDiagMulEquiv k₁ (Multiplicative.ofAdd (0 : Fin k₁ → ZMod 2))).1 = 1
    rw [ofAdd_zero, map_one]; rfl)
  map_mul' y₁ y₂ := Subtype.ext (by
    change (signDiagMulEquiv k₁ (Multiplicative.ofAdd
      ((Multiplicative.toAdd y₁).1 + (Multiplicative.toAdd y₂).1))).1 = _
    rw [ofAdd_add, map_mul]; rfl)
/-- Group isomorphism `(diagonalKleinTwist B).range ≃* Multiplicative (range B.mulVecLin)`. -/
def rangeDiagonalKleinTwistMulEquiv (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    (diagonalKleinTwist B).range ≃* Multiplicative (LinearMap.range B.mulVecLin) :=
  (MulEquiv.ofBijective (rangeMulVecToRangeTwistHom B) ⟨fun _ _ h ↦ by
    have hval := congrArg Subtype.val h
    dsimp only [rangeMulVecToRangeTwistHom, MonoidHom.coe_mk, OneHom.coe_mk] at hval
    exact Multiplicative.toAdd.injective (Subtype.ext
      (Multiplicative.ofAdd.injective ((signDiagMulEquiv k₁).injective (Subtype.ext hval)))),
    fun ⟨_, ⟨g, rfl⟩⟩ ↦ by
      obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective g
      exact ⟨Multiplicative.ofAdd ⟨B.mulVecLin fun j ↦ (b j : ZMod 2), ⟨_, rfl⟩⟩,
        Subtype.ext (diagonalKleinTwist_ofAdd_eq_signDiagMulEquiv B b).symm⟩⟩).symm
/-- Evaluates `(rangeDiagonalKleinTwistMulEquiv B).symm` on an element of `im(B)`. -/
@[simp, grind =] theorem coe_rangeDiagonalKleinTwistMulEquiv_symm
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (y : LinearMap.range B.mulVecLin) :
    ((rangeDiagonalKleinTwistMulEquiv B).symm (Multiplicative.ofAdd y)).1 =
      (signDiagMulEquiv k₁ (Multiplicative.ofAdd y.1)).1 := by rfl
/-- Order formula `Nat.card (diagonalKleinTwist B).range = 2 ^ finrank (range B.mulVecLin)`. -/
theorem natCard_range_diagonalKleinTwist (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Nat.card (diagonalKleinTwist B).range =
      2 ^ Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) := by
  rw [Nat.card_congr (rangeDiagonalKleinTwistMulEquiv B).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
end SignDiagFactorization

/-! ### Kernel + column-basis symmetry reduction -/

section ColumnBasisReduction
variable {k₁ k₂ : ℕ}
private lemma span_columns_eq_range_mulVecLin (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Submodule.span (ZMod 2) (Set.range fun j : Fin k₂ ↦ fun i ↦ B i j) =
      LinearMap.range B.mulVecLin := by
  have himg : (Set.range fun j : Fin k₂ ↦ fun i ↦ B i j) =
      B.mulVecLin '' Set.range (fun j : Fin k₂ ↦ Pi.single j (1 : ZMod 2)) := by
    ext v; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact exists_congr fun j ↦ by rw [show B.mulVecLin (Pi.single j 1) = fun i ↦ B i j from
      funext fun i ↦ mulVec_single_zmod2 B j i]
  rw [himg, ← Submodule.map_span]
  have htop : Submodule.span (ZMod 2) (Set.range fun j : Fin k₂ ↦ Pi.single j (1 : ZMod 2)) =
      ⊤ := by
    rw [eq_top_iff]; intro u _; rw [← Finset.univ_sum_single u]; refine sum_mem fun j _ ↦ ?_
    rw [show Pi.single j (u j) = u j • Pi.single (M := fun _ : Fin k₂ ↦ ZMod 2) j 1 by
      ext l; simp [Pi.single_apply]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [htop, LinearMap.range_eq_map]
/-- Existence of `finrank`-many distinct column indices whose columns span `range B.mulVecLin`. -/
theorem exists_columnBasisIndices (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    ∃ cols : Fin (Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin)) ↪ Fin k₂,
      Submodule.span (ZMod 2) (Set.range fun m ↦ fun i ↦ B i (cols m)) =
        LinearMap.range B.mulVecLin := by
  let colSub : Fin k₂ → LinearMap.range B.mulVecLin := fun j ↦
    ⟨fun i ↦ B i j, ⟨Pi.single j 1, funext fun i ↦ mulVec_single_zmod2 B j i⟩⟩
  have hspan_top : Submodule.span (ZMod 2) (Set.range colSub) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, hy⟩ -
    have hy' : y ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin k₂ ↦ fun i ↦ B i j) := by
      rwa [span_columns_eq_range_mulVecLin]
    rw [Submodule.mem_span_range_iff_exists_fun] at hy' ⊢
    obtain ⟨c, rfl⟩ := hy'; exact ⟨c, Subtype.ext (by simp [colSub])⟩
  obtain ⟨κ, a, ha_inj, hspan_a, hlin_a⟩ := exists_linearIndependent' (K := ZMod 2) colSub
  have _ : Finite κ := Finite.of_injective a ha_inj; let _ : Fintype κ := Fintype.ofFinite κ
  rw [hspan_top] at hspan_a
  let bκ : Module.Basis κ (ZMod 2) _ := Module.Basis.mk hlin_a hspan_a.ge
  let e : Fin (Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin)) ≃ κ :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bκ).symm).symm
  refine ⟨⟨a ∘ e, ha_inj.comp e.injective⟩, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨m, rfl⟩; exact ⟨Pi.single (a (e m)) 1, funext fun i ↦ mulVec_single_zmod2 B _ i⟩
  · intro y hy
    have hmem : (⟨y, hy⟩ : LinearMap.range B.mulVecLin) ∈
        Submodule.span (ZMod 2) (Set.range (colSub ∘ a)) := by rw [hspan_a]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢; obtain ⟨c, hc⟩ := hmem
    have hc' := congrArg Subtype.val hc; rw [Submodule.coe_sum] at hc'
    exact ⟨c ∘ e, by simpa only [SetLike.val_smul, Function.comp_apply, Function.Embedding.coeFn_mk]
      using (e.sum_comp (fun x ↦ c x • (colSub (a x)).1)).trans hc'⟩
/-- Explicit `ZMod 2`-basis of `range B.mulVecLin` formed by spanning columns `cols`. -/
def columnRangeBasis (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (cols : Fin (Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin)) → Fin k₂)
    (hcols : Submodule.span (ZMod 2) (Set.range fun m ↦ fun i ↦ B i (cols m)) =
      LinearMap.range B.mulVecLin) :
    Module.Basis (Fin (Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin))) (ZMod 2)
      (LinearMap.range B.mulVecLin) := by
  let v : Fin (Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin)) →
      LinearMap.range B.mulVecLin := fun m ↦
    ⟨fun i ↦ B i (cols m), ⟨Pi.single (cols m) 1, funext fun i ↦ mulVec_single_zmod2 B _ i⟩⟩
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    rintro ⟨y, hy⟩ -; rw [← hcols, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, rfl⟩ := hy; rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, Subtype.ext (by simp [v])⟩
  exact Module.Basis.mk
    (linearIndependent_of_top_le_span_of_card_eq_finrank htop (Fintype.card_fin _)) htop
/-- Coordinate evaluation of `columnRangeBasis B cols hcols`. -/
@[simp, grind =] theorem coe_columnRangeBasis_apply (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (cols : Fin (Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin)) → Fin k₂)
    (hcols : Submodule.span (ZMod 2) (Set.range fun m ↦ fun i ↦ B i (cols m)) =
      LinearMap.range B.mulVecLin)
    (m : Fin (Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin))) :
    (columnRangeBasis B cols hcols m).1 = fun i ↦ B i (cols m) := by
  rw [columnRangeBasis, Module.Basis.mk_apply]
private lemma zmod2_decomp_ker_add_cols {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {cols : Fin r → Fin k₂}
    (hcols : Submodule.span (ZMod 2) (Set.range fun m ↦ fun i ↦ B i (cols m)) =
      LinearMap.range B.mulVecLin) (u : Fin k₂ → ZMod 2) :
    ∃ c ∈ LinearMap.ker B.mulVecLin, ∃ α : Fin r → ZMod 2,
      u = c + ∑ m : Fin r, α m • Pi.single (cols m) 1 := by
  have hmem : B.mulVecLin u ∈
      Submodule.span (ZMod 2) (Set.range fun m : Fin r ↦ fun i ↦ B i (cols m)) :=
    hcols.symm ▸ ⟨u, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨α, hα⟩ := hmem
  let w : Fin k₂ → ZMod 2 := ∑ m : Fin r, α m • Pi.single (cols m) 1
  have hw : B.mulVecLin w = B.mulVecLin u := by
    dsimp only [w]; rw [map_sum]; refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hα
    rw [map_smul]; congr 1; ext i; exact mulVec_single_zmod2 B (cols m) i
  refine ⟨u - w, ?_, α, by abel⟩; rw [LinearMap.mem_ker, map_sub, hw, sub_self]
/-- Reduced generator set of `Multiplicative (Fin k₂ → ZMod 2)` from `ker(B)` and `cols`. -/
def diagTorusReducedGenerators {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (cols : Fin r → Fin k₂) : Set (Multiplicative (Fin k₂ → ZMod 2)) :=
  {β | ∃ c ∈ LinearMap.ker B.mulVecLin, β = Multiplicative.ofAdd c} ∪
    {β | ∃ m : Fin r, β = Multiplicative.ofAdd (Pi.single (cols m) 1)}
/-- `ker(B)` and unit shifts along spanning columns `cols` generate `(ℤ/2ℤ)^{k₂}`. -/
theorem closure_diagTorusReducedGenerators {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {cols : Fin r → Fin k₂}
    (hcols : Submodule.span (ZMod 2) (Set.range fun m ↦ fun i ↦ B i (cols m)) =
      LinearMap.range B.mulVecLin) : Subgroup.closure (diagTorusReducedGenerators B cols) = ⊤ := by
  rw [eq_top_iff]; rintro β -; obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective β
  obtain ⟨c, hc, α, rfl⟩ := zmod2_decomp_ker_add_cols B hcols u; rw [ofAdd_add, ofAdd_sum]
  refine mul_mem (Subgroup.subset_closure (Or.inl ⟨c, hc, rfl⟩)) (prod_mem fun m _ ↦ ?_)
  rcases zmod_two_cases (α m) with h0 | h1
  · rw [h0, zero_smul, ofAdd_zero]; exact one_mem _
  · rw [h1, one_smul]; exact Subgroup.subset_closure (Or.inr ⟨m, rfl⟩)
/-- Reduced step relation on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)` from `ker(B)` and `cols`. -/
def diagTorusReducedStep {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (cols : Fin r → Fin k₂)
    (z₁ z₂ : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) : Prop :=
  (∃ c ∈ LinearMap.ker B.mulVecLin, z₂ = diagKleinTorusAction B (Multiplicative.ofAdd c) z₁) ∨
    (∃ m : Fin r, z₂ = diagKleinTorusAction B (Multiplicative.ofAdd (Pi.single (cols m) 1)) z₁)
/-- Unfolding identity for `diagTorusReducedStep`. -/
theorem diagTorusReducedStep_def {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (cols : Fin r → Fin k₂) (z₁ z₂ : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    diagTorusReducedStep B cols z₁ z₂ ↔
      (∃ c ∈ LinearMap.ker B.mulVecLin, z₂ = diagKleinTorusAction B (Multiplicative.ofAdd c) z₁) ∨
        (∃ m : Fin r,
          z₂ = diagKleinTorusAction B (Multiplicative.ofAdd (Pi.single (cols m) 1)) z₁) := by rfl
/-- Fibers of `diagTorusToKlein B` are characterized by `EqvGen (diagTorusReducedStep B cols)`. -/
theorem diagTorusToKlein_eq_iff_eqvGen_diagTorusReducedStep {r : ℕ}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) {cols : Fin r → Fin k₂}
    (hcols : Submodule.span (ZMod 2) (Set.range fun m ↦ fun i ↦ B i (cols m)) =
      LinearMap.range B.mulVecLin) (z₁ z₂ : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    diagTorusToKlein B z₁ = diagTorusToKlein B z₂ ↔
      Relation.EqvGen (diagTorusReducedStep B cols) z₁ z₂ := by
  let φ := diagonalKleinTwist B; let hφ := diagonalKleinTwist_sq B
  have hlhs : (diagTorusToKlein B z₁ = diagTorusToKlein B z₂) ↔
      (torusToKlein φ hφ z₁ = torusToKlein φ hφ z₂) := by
    rw [diagTorusToKlein_def, diagTorusToKlein_def]; rfl
  rw [hlhs, torusToKlein_eq_iff, eqvGen_symm_equiv (ofTorus φ hφ) (diagTorusReducedStep B cols),
    eqvGen_of_closure_eq_top (closure_diagTorusReducedGenerators B hcols)]
  · exact exists_congr fun β ↦ by rw [smul_ofTorus, (ofTorus φ hφ).injective.eq_iff]
  · intro w₁ w₂ hr; obtain ⟨u₁, rfl⟩ := (ofTorus φ hφ).surjective w₁
    obtain ⟨u₂, rfl⟩ := (ofTorus φ hφ).surjective w₂
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hr; rcases hr with ⟨c, _, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨Multiplicative.ofAdd c, by rw [smul_ofTorus, ← diagKleinTorusAction_def]⟩
    · exact ⟨Multiplicative.ofAdd (Pi.single (cols m) 1),
        by rw [smul_ofTorus, ← diagKleinTorusAction_def]⟩
  · intro β hβ w; rw [diagTorusReducedGenerators] at hβ
    rcases hβ with ⟨c, hc, hβ⟩ | ⟨m, hβ⟩
    · rw [hβ]; exact Relation.EqvGen.rel _ _
        (Or.inl ⟨c, hc, by rw [ofTorus_symm_smul, ← diagKleinTorusAction_def]⟩)
    · rw [hβ]; exact Relation.EqvGen.rel _ _
        (Or.inr ⟨m, by rw [ofTorus_symm_smul, ← diagKleinTorusAction_def]⟩)
/-- Four-family reduced step relation on $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$ for `B`. -/
def diagReducedStep {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (cols : Fin r → Fin k₂)
    (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) : Prop :=
  (∃ i : Fin k₁, q = (p.1 + intVec (Pi.single i 1), p.2)) ∨
    (∃ j : Fin k₂, q = (p.1, p.2 + intVec (2 • Pi.single j 1))) ∨
      (∃ c ∈ LinearMap.ker B.mulVecLin, q = (p.1, p.2 + intVec (zmodLiftVec c))) ∨
        (∃ m : Fin r, q = (glIntAction (diagonalColumnGL B (cols m)) p.1,
          p.2 + intVec (Pi.single (cols m) 1)))
/-- Unfolding identity for `diagReducedStep`. -/
theorem diagReducedStep_def {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (cols : Fin r → Fin k₂)
    (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) : diagReducedStep B cols p q ↔
      (∃ i : Fin k₁, q = (p.1 + intVec (Pi.single i 1), p.2)) ∨
        (∃ j : Fin k₂, q = (p.1, p.2 + intVec (2 • Pi.single j 1))) ∨
          (∃ c ∈ LinearMap.ker B.mulVecLin, q = (p.1, p.2 + intVec (zmodLiftVec c))) ∨
            (∃ m : Fin r, q = (glIntAction (diagonalColumnGL B (cols m)) p.1,
              p.2 + intVec (Pi.single (cols m) 1))) := by rfl
private def diagReducedDeckSet {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (cols : Fin r → Fin k₂) : Set (KleinDeckGroup (diagonalKleinTwist B)) :=
  {g | ∃ i : Fin k₁, g = deckMk (diagonalKleinTwist B) (Pi.single i 1) 0} ∪
    {g | ∃ j : Fin k₂, g = deckMk (diagonalKleinTwist B) 0 (2 • Pi.single j 1)} ∪
      {g | ∃ c ∈ LinearMap.ker B.mulVecLin, g = deckMk (diagonalKleinTwist B) 0 (zmodLiftVec c)} ∪
        {g | ∃ m : Fin r, g = deckMk (diagonalKleinTwist B) 0 (Pi.single (cols m) 1)}
private lemma closure_diagReducedDeckSet {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {cols : Fin r → Fin k₂}
    (hcols : Submodule.span (ZMod 2) (Set.range fun m ↦ fun i ↦ B i (cols m)) =
      LinearMap.range B.mulVecLin) : Subgroup.closure (diagReducedDeckSet B cols) = ⊤ := by
  let φ := diagonalKleinTwist B; let H := Subgroup.closure (diagReducedDeckSet B cols)
  have h1 : ∀ i : Fin k₁, deckMk φ (Pi.single i 1) 0 ∈ H := fun i ↦
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have h2_gen : ∀ j : Fin k₂, deckMk φ 0 (2 • Pi.single j 1) ∈ H := fun j ↦
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have h3 : ∀ c ∈ LinearMap.ker B.mulVecLin, deckMk φ 0 (zmodLiftVec c) ∈ H := fun c hc ↦
    Subgroup.subset_closure (Or.inl (Or.inr ⟨c, hc, rfl⟩))
  have h4 : ∀ m : Fin r, deckMk φ 0 (Pi.single (cols m) 1) ∈ H := fun m ↦
    Subgroup.subset_closure (Or.inr ⟨m, rfl⟩)
  let doubleHom : Multiplicative (Fin k₂ → ℤ) →* KleinDeckGroup φ :=
    (deckRightHom φ).comp
      { toFun := fun g ↦ Multiplicative.ofAdd (2 • Multiplicative.toAdd g)
        map_one' := by change Multiplicative.ofAdd (2 • (0 : Fin k₂ → ℤ)) = 1; simp
        map_mul' := fun g₁ g₂ ↦ by
          change Multiplicative.ofAdd (2 • (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂)) = _
          rw [smul_add, ofAdd_add] }
  have h2_all : ∀ q : Fin k₂ → ℤ, deckMk φ 0 (2 • q) ∈ H :=
    ofAdd_mem_comap_of_single doubleHom h2_gen
  rw [eq_top_iff]; rintro g -; obtain ⟨a, b, rfl⟩ := deckMk_surjective φ g
  rw [deckMk_eq_mul_left_right]; refine mul_mem (ofAdd_mem_comap_of_single (deckLeftHom φ) h1 a) ?_
  obtain ⟨c, hc, α, hdecomp⟩ := zmod2_decomp_ker_add_cols B hcols (fun j ↦ (b j : ZMod 2))
  let b' : Fin k₂ → ℤ := zmodLiftVec c + ∑ m : Fin r, ((α m).val : ℤ) • Pi.single (cols m) 1
  have hb'_mem : deckMk φ 0 b' ∈ H := by
    rw [deckMk_zero_mem_iff]; dsimp only [b']; rw [ofAdd_add, ofAdd_sum]
    refine mul_mem ((deckMk_zero_mem_iff φ).mp (h3 c hc)) (prod_mem fun m _ ↦ ?_)
    rw [ofAdd_zsmul]; exact zpow_mem ((deckMk_zero_mem_iff φ).mp (h4 m)) ((α m).val : ℤ)
  have hdvd : ∀ j : Fin k₂, (2 : ℤ) ∣ b j - b' j := fun j ↦ by
    have hmod : ((b j - b' j : ℤ) : ZMod 2) = 0 := by
      have hj := congrFun hdecomp j
      simp only [b', Int.cast_sub, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_sum, Int.cast_mul, intCast_zmodLiftVec_apply, Int.cast_natCast,
        ZMod.natCast_zmod_val, intCast_single_zmod2] at hj ⊢; rw [hj, sub_self]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b j - b' j) 2).mp hmod
  choose q hq using hdvd
  have hb_eq : b = b' + 2 • q :=
    funext fun j ↦ by simp only [Pi.add_apply, two_smul]; linarith [hq j]
  rw [hb_eq, deckMk_zero_mem_iff, ofAdd_add]
  exact mul_mem ((deckMk_zero_mem_iff φ).mp hb'_mem) ((deckMk_zero_mem_iff φ).mp (h2_all q))
/-- Kernel + column-basis reduction for `diagQuotientMk B` along spanning columns `cols`. -/
theorem diagQuotientMk_eq_iff_eqvGen_diagReducedStep {r : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {cols : Fin r → Fin k₂}
    (hcols : Submodule.span (ZMod 2) (Set.range fun m ↦ fun i ↦ B i (cols m)) =
      LinearMap.range B.mulVecLin) (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    diagQuotientMk B p = diagQuotientMk B q ↔ Relation.EqvGen (diagReducedStep B cols) p q := by
  let φ := diagonalKleinTwist B
  have hs₂ (j : Fin k₂) (x₁ : EuclideanSpace ℝ (Fin k₁)) (y₁ : EuclideanSpace ℝ (Fin k₂)) :
      deckMk φ 0 (2 • Pi.single j 1) • ofProd φ (x₁, y₁) =
        ofProd φ (x₁, y₁ + intVec (2 • Pi.single j 1)) := by
    rw [deckMk_two_smul_smul_ofProd φ (diagonalKleinTwist_sq B), intVec_zero, add_zero]
  have hs₃ {c : Fin k₂ → ZMod 2} (hc : c ∈ LinearMap.ker B.mulVecLin)
      (x₁ : EuclideanSpace ℝ (Fin k₁)) (y₁ : EuclideanSpace ℝ (Fin k₂)) :
      deckMk φ 0 (zmodLiftVec c) • ofProd φ (x₁, y₁) =
        ofProd φ (x₁, y₁ + intVec (zmodLiftVec c)) := by
    dsimp only [φ]; rw [deckMk_zero_left_smul_ofProd,
      diagonalKleinTwist_zmodLiftVec_of_mem_ker B hc, glIntAction_one,
      ContinuousLinearEquiv.refl_apply]
  have hs₄ (m : Fin r) (x₁ : EuclideanSpace ℝ (Fin k₁)) (y₁ : EuclideanSpace ℝ (Fin k₂)) :
      deckMk φ 0 (Pi.single (cols m) 1) • ofProd φ (x₁, y₁) =
        ofProd φ (glIntAction (diagonalColumnGL B (cols m)) x₁,
          y₁ + intVec (Pi.single (cols m) 1)) := by
    dsimp only [φ]; rw [deckMk_zero_left_smul_ofProd, ← diagonalColumnGL_def]
  rw [diagQuotientMk_def]
  refine quotientMk_eq_iff_eqvGen_of_closure φ (closure_diagReducedDeckSet B hcols)
    (fun x₁ y₁ q' ↦ ⟨?_, ?_⟩) p q
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)),
        deckMk_zero_right_smul_ofProd φ (Pi.single i 1) x₁ y₁⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)), hs₂ j x₁ y₁⟩
    · exact ⟨_, Or.inl (Or.inr ⟨c, hc, rfl⟩), hs₃ hc x₁ y₁⟩
    · exact ⟨_, Or.inr ⟨m, rfl⟩, hs₄ m x₁ y₁⟩
  · rintro ⟨_, (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨m, rfl⟩), hg⟩
    · exact Or.inl ⟨i, (smul_ofProd_eq_iff
        (deckMk_zero_right_smul_ofProd φ (Pi.single i 1) x₁ y₁)).mp hg⟩
    · exact Or.inr (Or.inl ⟨j, (smul_ofProd_eq_iff (hs₂ j x₁ y₁)).mp hg⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, hc, (smul_ofProd_eq_iff (hs₃ hc x₁ y₁)).mp hg⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m, (smul_ofProd_eq_iff (hs₄ m x₁ y₁)).mp hg⟩))
end ColumnBasisReduction

/-! ### Full coupling matrix example -/

section FullCouplingExample
variable {k₁ k₂ : ℕ}
/-- The $k_1 \times k_2$ all-ones binary coupling matrix over `ZMod 2`. -/
def fullCouplingMatrix (k₁ k₂ : ℕ) : Matrix (Fin k₁) (Fin k₂) (ZMod 2) := Matrix.of fun _ _ ↦ 1
/-- Unfolding identity for `fullCouplingMatrix`. -/
theorem fullCouplingMatrix_def (k₁ k₂ : ℕ) :
    fullCouplingMatrix k₁ k₂ = Matrix.of fun _ _ ↦ 1 := by rfl
/-- Every entry of `fullCouplingMatrix k₁ k₂` equals `1`. -/
@[simp, grind =] theorem fullCouplingMatrix_apply (i : Fin k₁) (j : Fin k₂) :
    fullCouplingMatrix k₁ k₂ i j = 1 := by rfl
/-- Whenever `1 ≤ k₁` and `1 ≤ k₂`, `fullCouplingMatrix k₁ k₂` is irreducible. -/
theorem isIrreducibleCoupling_fullCouplingMatrix (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    IsIrreducibleCoupling (fullCouplingMatrix k₁ k₂) := isIrreducibleCoupling_ones hk₁ hk₂
/-- Evaluation of `(fullCouplingMatrix k₁ k₂).mulVecLin u` as the constant vector `∑ j, u j`. -/
@[simp, grind =] theorem fullCouplingMatrix_mulVecLin_apply (u : Fin k₂ → ZMod 2) (i : Fin k₁) :
    (fullCouplingMatrix k₁ k₂).mulVecLin u i = ∑ j : Fin k₂, u j := by
  simp [Matrix.mulVec, dotProduct]
/-- For `0 < k₁`, `u ∈ ker (fullCouplingMatrix k₁ k₂).mulVecLin` iff `∑ j, u j = 0`. -/
theorem mem_ker_fullCouplingMatrix_iff (hk₁ : 0 < k₁) {u : Fin k₂ → ZMod 2} :
    u ∈ LinearMap.ker (fullCouplingMatrix k₁ k₂).mulVecLin ↔ ∑ j : Fin k₂, u j = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h ↦ by simpa using congrFun h ⟨0, hk₁⟩, fun h ↦ by ext i; simp [h]⟩
/-- For `0 < k₂`, the range of `(fullCouplingMatrix k₁ k₂).mulVecLin` is spanned by `fun _ ↦ 1`. -/
theorem range_fullCouplingMatrix_mulVecLin (hk₂ : 0 < k₂) :
    LinearMap.range (fullCouplingMatrix k₁ k₂).mulVecLin =
      Submodule.span (ZMod 2) {fun _ : Fin k₁ ↦ (1 : ZMod 2)} := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩; rw [Submodule.mem_span_singleton]
    exact ⟨∑ j : Fin k₂, u j, funext fun i ↦ by
      rw [Pi.smul_apply, fullCouplingMatrix_mulVecLin_apply, smul_eq_mul, mul_one]⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨Pi.single ⟨0, hk₂⟩ 1, funext fun i ↦ by rw [fullCouplingMatrix_mulVecLin_apply]; simp⟩
/-- For `0 < k₁` and `0 < k₂`, `range (fullCouplingMatrix k₁ k₂).mulVecLin` has rank `1`. -/
theorem finrank_range_fullCouplingMatrix_mulVecLin (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    Module.finrank (ZMod 2) (LinearMap.range (fullCouplingMatrix k₁ k₂).mulVecLin) = 1 := by
  rw [range_fullCouplingMatrix_mulVecLin hk₂]
  exact finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hk₁⟩)
/-- Adjacent-pair binary vector `e_s + e_{s+1}` in `Fin k₂ → ZMod 2` for `s : Fin (k₂ - 1)`. -/
def fullCouplingKerGen (s : Fin (k₂ - 1)) : Fin k₂ → ZMod 2 :=
  Pi.single ⟨s.1, by omega⟩ 1 + Pi.single ⟨s.1 + 1, by omega⟩ 1
/-- Unfolding identity for `fullCouplingKerGen`. -/
theorem fullCouplingKerGen_def (s : Fin (k₂ - 1)) : fullCouplingKerGen s =
    Pi.single ⟨s.1, by omega⟩ 1 + Pi.single ⟨s.1 + 1, by omega⟩ 1 := by rfl
/-- Every adjacent-pair vector `fullCouplingKerGen s` lies in the kernel of `fullCouplingMatrix`. -/
theorem fullCouplingKerGen_mem_ker (s : Fin (k₂ - 1)) :
    fullCouplingKerGen s ∈ LinearMap.ker (fullCouplingMatrix k₁ k₂).mulVecLin := by
  rw [LinearMap.mem_ker]; ext i; rw [fullCouplingMatrix_mulVecLin_apply, fullCouplingKerGen_def]
  simp [Finset.sum_add_distrib, CharTwo.add_self_eq_zero]
private lemma linearIndependent_fullCouplingKerGen :
    LinearIndependent (ZMod 2) (fun s : Fin (k₂ - 1) ↦
      (⟨fullCouplingKerGen s, fullCouplingKerGen_mem_ker (k₁ := k₁) s⟩ :
        LinearMap.ker (fullCouplingMatrix k₁ k₂).mulVecLin)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hval : ∑ s : Fin (k₂ - 1), c s • fullCouplingKerGen s = 0 := by
    have hc' := congrArg Subtype.val hc; rwa [Submodule.coe_sum] at hc'
  suffices ∀ m : ℕ, ∀ hm : m < k₂ - 1, c ⟨m, hm⟩ = 0 from fun s ↦ this s.1 s.2
  intro m; induction m with
  | zero =>
    intro hm0; have heval := congrFun hval ⟨0, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    rw [Fintype.sum_eq_single ⟨0, hm0⟩] at heval
    · have h01 : (⟨0, by omega⟩ : Fin k₂) ≠ ⟨1, by omega⟩ := by simp
      simpa [fullCouplingKerGen_def, Pi.single_eq_same, Pi.single_eq_of_ne h01] using heval
    · intro s hs; have h1 : (⟨0, by omega⟩ : Fin k₂) ≠ ⟨s.1, by omega⟩ :=
        fun h ↦ hs (Fin.ext (congrArg Fin.val h).symm)
      have h2 : (⟨0, by omega⟩ : Fin k₂) ≠ ⟨s.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [fullCouplingKerGen_def, Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
        add_zero, mul_zero]
  | succ m ih =>
    intro hm1; have hm0 : m < k₂ - 1 := (by omega); have heval := congrFun hval ⟨m + 1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hne_pair : (⟨m, hm0⟩ : Fin (k₂ - 1)) ≠ ⟨m + 1, hm1⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    rw [Fintype.sum_eq_add ⟨m, hm0⟩ ⟨m + 1, hm1⟩ hne_pair] at heval
    · rw [ih hm0, zero_mul, zero_add] at heval
      have hne_idx : (⟨m + 1, by omega⟩ : Fin k₂) ≠ ⟨m + 1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simpa [fullCouplingKerGen_def, Pi.single_eq_same, Pi.single_eq_of_ne hne_idx] using heval
    · intro s ⟨hsm, hsm1⟩; have h1 : (⟨m + 1, by omega⟩ : Fin k₂) ≠ ⟨s.1, by omega⟩ :=
        fun h ↦ hsm1 (Fin.ext (congrArg Fin.val h).symm)
      have h2 : (⟨m + 1, by omega⟩ : Fin k₂) ≠ ⟨s.1 + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv
        exact hsm (Fin.ext (by dsimp only; omega))
      rw [fullCouplingKerGen_def, Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
        add_zero, mul_zero]
private lemma finrank_ker_fullCouplingMatrix (hk₁ : 0 < k₁) :
    Module.finrank (ZMod 2) (LinearMap.ker (fullCouplingMatrix k₁ k₂).mulVecLin) = k₂ - 1 := by
  rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
  · have hdim := LinearMap.finrank_range_add_finrank_ker (fullCouplingMatrix k₁ 0).mulVecLin
    rw [Module.finrank_fin_fun] at hdim; omega
  · have hdim := LinearMap.finrank_range_add_finrank_ker (fullCouplingMatrix k₁ k₂).mulVecLin
    rw [Module.finrank_fin_fun, finrank_range_fullCouplingMatrix_mulVecLin hk₁ hk₂] at hdim; omega
/-- Explicit `ZMod 2`-basis `(1, 1, 0, …), …, (0, …, 1, 1)` of `ker fullCouplingMatrix`. -/
def fullCouplingKerBasis (hk₁ : 0 < k₁) :
    Module.Basis (Fin (k₂ - 1)) (ZMod 2) (LinearMap.ker (fullCouplingMatrix k₁ k₂).mulVecLin) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun s : Fin (k₂ - 1) ↦ (⟨fullCouplingKerGen s, fullCouplingKerGen_mem_ker (k₁ := k₁) s⟩ :
      LinearMap.ker (fullCouplingMatrix k₁ k₂).mulVecLin)) linearIndependent_fullCouplingKerGen
    ((Fintype.card_fin _).trans (finrank_ker_fullCouplingMatrix hk₁).symm)
/-- Evaluates `fullCouplingKerBasis hk₁` at index `s : Fin (k₂ - 1)`. -/
@[simp, grind =] theorem coe_fullCouplingKerBasis_apply (hk₁ : 0 < k₁) (s : Fin (k₂ - 1)) :
    (fullCouplingKerBasis hk₁ s).1 = fullCouplingKerGen s := by
  rw [fullCouplingKerBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
/-- Every column generator matrix of `fullCouplingMatrix k₁ k₂` acts by negation `x ↦ -x`. -/
@[simp, grind =] theorem glIntAction_diagonalColumnGL_fullCouplingMatrix (j : Fin k₂)
    (x : EuclideanSpace ℝ (Fin k₁)) :
    glIntAction (diagonalColumnGL (fullCouplingMatrix k₁ k₂) j) x = -x := by
  ext i; rw [diagonalColumnGL_def, glIntAction_diagonalKleinTwist_apply_ite]
  have h1 : (fullCouplingMatrix k₁ k₂).mulVec
      (fun l ↦ ((Pi.single (M := fun _ : Fin k₂ ↦ ℤ) j 1 l : ℤ) : ZMod 2)) i = 1 := by
    rw [funext (intCast_single_zmod2 j), mulVec_single_zmod2, fullCouplingMatrix_apply]
  rw [h1]; simp [one_ne_zero]
private def adjIntVec (s : Fin (k₂ - 1)) : Fin k₂ → ℤ :=
  Pi.single ⟨s.1, by omega⟩ 1 + Pi.single ⟨s.1 + 1, by omega⟩ 1
/-- Four-family generator step relation for `fullCouplingMatrix k₁ k₂` when `0 < k₂`. -/
def fullCouplingStep (hk₂ : 0 < k₂)
    (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) : Prop :=
  (∃ i : Fin k₁, q = (p.1 + intVec (Pi.single i 1), p.2)) ∨
    (∃ j : Fin k₂, q = (p.1, p.2 + intVec (2 • Pi.single j 1))) ∨
      (∃ s : Fin (k₂ - 1), q = (p.1, p.2 + intVec (Pi.single ⟨s.1, by omega⟩ 1 +
        Pi.single ⟨s.1 + 1, by omega⟩ 1))) ∨ q = (-p.1, p.2 + intVec (Pi.single ⟨0, hk₂⟩ 1))
/-- Unfolding identity for `fullCouplingStep`. -/
theorem fullCouplingStep_def (hk₂ : 0 < k₂)
    (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    fullCouplingStep (k₁ := k₁) hk₂ p q ↔ (∃ i : Fin k₁, q = (p.1 + intVec (Pi.single i 1), p.2)) ∨
      (∃ j : Fin k₂, q = (p.1, p.2 + intVec (2 • Pi.single j 1))) ∨
        (∃ s : Fin (k₂ - 1), q = (p.1, p.2 + intVec (Pi.single ⟨s.1, by omega⟩ 1 +
          Pi.single ⟨s.1 + 1, by omega⟩ 1))) ∨
          q = (-p.1, p.2 + intVec (Pi.single ⟨0, hk₂⟩ 1)) := by rfl
private def fullCouplingDeckSet (hk₂ : 0 < k₂) :
    Set (KleinDeckGroup (diagonalKleinTwist (fullCouplingMatrix k₁ k₂))) :=
  let φ := diagonalKleinTwist (fullCouplingMatrix k₁ k₂)
  {g | ∃ i : Fin k₁, g = deckMk φ (Pi.single i 1) 0} ∪
    {g | ∃ j : Fin k₂, g = deckMk φ 0 (2 • Pi.single j 1)} ∪
      {g | ∃ s : Fin (k₂ - 1), g = deckMk φ 0 (adjIntVec s)} ∪ {deckMk φ 0 (Pi.single ⟨0, hk₂⟩ 1)}
private lemma closure_fullCouplingDeckSet (hk₂ : 0 < k₂) :
    Subgroup.closure (fullCouplingDeckSet (k₁ := k₁) hk₂) = ⊤ := by
  let φ := diagonalKleinTwist (fullCouplingMatrix k₁ k₂)
  let H := Subgroup.closure (fullCouplingDeckSet (k₁ := k₁) hk₂)
  have hunit : ∀ (m : ℕ) (hm : m < k₂), deckMk φ 0 (Pi.single ⟨m, hm⟩ 1) ∈ H := by
    intro m; induction m with
    | zero => intro _; exact Subgroup.subset_closure (Or.inr rfl)
    | succ m ih =>
      intro hm1; let s : Fin (k₂ - 1) := ⟨m, by omega⟩
      have hs : deckMk φ 0 (adjIntVec s) ∈ H := Subgroup.subset_closure (Or.inl (Or.inr ⟨s, rfl⟩))
      have hdiff : Pi.single (M := fun _ : Fin k₂ ↦ ℤ) ⟨m + 1, hm1⟩ 1 =
          -Pi.single ⟨m, by omega⟩ 1 + adjIntVec s := by dsimp only [adjIntVec, s]; abel
      rw [deckMk_zero_mem_iff, hdiff, ofAdd_add, ofAdd_neg]
      exact mul_mem (inv_mem ((deckMk_zero_mem_iff φ).mp (ih (by omega))))
        ((deckMk_zero_mem_iff φ).mp hs)
  rw [eq_top_iff, ← closure_deckMk_single_union φ, Subgroup.closure_le]
  rintro g (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  · exact hunit j.1 j.2
/-- Orbit equivalence on `DiagonalKleinBottle (fullCouplingMatrix k₁ k₂)` via `fullCouplingStep`. -/
theorem diagQuotientMk_fullCouplingMatrix_eq_iff_eqvGen (hk₂ : 0 < k₂)
    (p q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    diagQuotientMk (fullCouplingMatrix k₁ k₂) p = diagQuotientMk (fullCouplingMatrix k₁ k₂) q ↔
      Relation.EqvGen (fullCouplingStep hk₂) p q := by
  let B := fullCouplingMatrix k₁ k₂; let φ := diagonalKleinTwist B
  have hs₂ (j : Fin k₂) (x₁ : EuclideanSpace ℝ (Fin k₁)) (y₁ : EuclideanSpace ℝ (Fin k₂)) :
      deckMk φ 0 (2 • Pi.single j 1) • ofProd φ (x₁, y₁) =
        ofProd φ (x₁, y₁ + intVec (2 • Pi.single j 1)) := by
    rw [deckMk_two_smul_smul_ofProd φ (diagonalKleinTwist_sq B), intVec_zero, add_zero]
  have hs₃ (s : Fin (k₂ - 1)) (x₁ : EuclideanSpace ℝ (Fin k₁)) (y₁ : EuclideanSpace ℝ (Fin k₂)) :
      deckMk φ 0 (adjIntVec s) • ofProd φ (x₁, y₁) = ofProd φ (x₁, y₁ + intVec (adjIntVec s)) := by
    have hadj : diagonalKleinTwist B (Multiplicative.ofAdd (adjIntVec s)) = 1 :=
      diagonalKleinTwist_single_add_single_eq_one B (fun _ ↦ rfl)
    dsimp only [φ]
    rw [deckMk_zero_left_smul_ofProd, hadj, glIntAction_one, ContinuousLinearEquiv.refl_apply]
  have hs₄ (x₁ : EuclideanSpace ℝ (Fin k₁)) (y₁ : EuclideanSpace ℝ (Fin k₂)) :
      deckMk φ 0 (Pi.single ⟨0, hk₂⟩ 1) • ofProd φ (x₁, y₁) =
        ofProd φ (-x₁, y₁ + intVec (Pi.single ⟨0, hk₂⟩ 1)) := by
    dsimp only [φ]; rw [deckMk_zero_left_smul_ofProd, ← diagonalColumnGL_def,
      glIntAction_diagonalColumnGL_fullCouplingMatrix]
  rw [diagQuotientMk_def]
  refine quotientMk_eq_iff_eqvGen_of_closure φ (closure_fullCouplingDeckSet hk₂)
    (fun x₁ y₁ q' ↦ ⟨?_, ?_⟩) p q
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨s, rfl⟩ | rfl)
    · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)),
        deckMk_zero_right_smul_ofProd φ (Pi.single i 1) x₁ y₁⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)), hs₂ j x₁ y₁⟩
    · exact ⟨_, Or.inl (Or.inr ⟨s, rfl⟩), hs₃ s x₁ y₁⟩
    · exact ⟨_, Or.inr rfl, hs₄ x₁ y₁⟩
  · rintro ⟨_, (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨s, rfl⟩) | hrfl), hg⟩
    · exact Or.inl ⟨i, (smul_ofProd_eq_iff
        (deckMk_zero_right_smul_ofProd φ (Pi.single i 1) x₁ y₁)).mp hg⟩
    · exact Or.inr (Or.inl ⟨j, (smul_ofProd_eq_iff (hs₂ j x₁ y₁)).mp hg⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, (smul_ofProd_eq_iff (hs₃ s x₁ y₁)).mp hg⟩))
    · cases hrfl; exact Or.inr (Or.inr (Or.inr ((smul_ofProd_eq_iff (hs₄ x₁ y₁)).mp hg)))
end FullCouplingExample

end Papers.arxiv_2411_06215.GeneralizedKleinBottle
