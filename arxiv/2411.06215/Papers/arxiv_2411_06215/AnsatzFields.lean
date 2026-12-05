module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Peter Grindrod and Ka Man Yim, "Dynamical Systems On Generalised Klein Bottles",
   arXiv:2411.06215 (v1), https://arxiv.org/abs/2411.06215. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Papers.arxiv_2411_06215.Manifold
public import Papers.arxiv_2411_06215.Switching

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Quotient.Section

/-!
# Separable Scalar and Vector Field Ansatzes on Generalised Klein Bottles

This module constructs smooth scalar functions and smooth tangent-bundle vector fields on binary
diagonal generalised Klein bottles $\mathbb{K}(k_1, k_2, B)$ via deck-invariant and
deck-equivariant lifts on $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$.

## Main declarations

* `GeneralizedKleinBottle.diagDescendScalar`: smooth descent of deck-invariant scalar functions to
  `DiagonalKleinBottle B`, with $C^\infty$ regularity characterized by
  `GeneralizedKleinBottle.contMDiff_diagDescendScalar_iff`.
* `GeneralizedKleinBottle.scalarAnsatzLift`, `GeneralizedKleinBottle.canonicalScalarAnsatzLift`,
  `GeneralizedKleinBottle.scalarAnsatz`, `GeneralizedKleinBottle.canonicalScalarAnsatz`: separable
  scalar field ansatz, $y = 0$ slice formula, non-negativity, and smooth quotient descent.
* `GeneralizedKleinBottle.stdKleinMatrix`, `GeneralizedKleinBottle.stdKleinScalarModeEven`,
  `GeneralizedKleinBottle.stdKleinScalarModeOdd`, `GeneralizedKleinBottle.stdKleinScalarEven`,
  `GeneralizedKleinBottle.stdKleinScalarOdd`: real Fourier scalar modes on $\mathbb{K}(1, 1, (1))$.
* `GeneralizedKleinBottle.diagDescendVectorField`: orbit-independent smooth tangent-bundle descent
  of deck-equivariant Euclidean vector fields via `TauCeti.MulAction.orbitRelQuotientRec` and
  `TauCeti.mfderiv_quotientMk_smul_apply`.
* `GeneralizedKleinBottle.vectorAnsatzX`, `GeneralizedKleinBottle.vectorAnsatzY`,
  `GeneralizedKleinBottle.vectorAnsatzLift`, `GeneralizedKleinBottle.canonicalVectorAnsatzLift`,
  `GeneralizedKleinBottle.vectorAnsatz`, `GeneralizedKleinBottle.canonicalVectorAnsatz`,
  `GeneralizedKleinBottle.canonicalUnitVectorAnsatz`: separable vector field ansatz, smooth tangent
  section descent, linear-combination closure, and nowhere-vanishing smooth winding vector field.
* `GeneralizedKleinBottle.fig5PrintedU`, `GeneralizedKleinBottle.fig5PrintedV`,
  `GeneralizedKleinBottle.fig5VectorFieldLift`, `GeneralizedKleinBottle.fig5VectorField`: concrete
  two-mode Fourier vector field and its smooth descent on $\mathbb{K}(1, 1, (1))$.

## Source correspondence

* Scalar symmetry condition, separable scalar ansatz, slice at $y = 0$, non-negativity, and smooth
  descent (`\label{eq:general_symmetry_f}`, `\label{ANZ}`, `\label{anz}`, lines 311–364):
  `diagDescendScalar`, `contMDiff_diagDescendScalar_iff`, `scalarAnsatzLift`,
  `scalarAnsatzLift_deck_invariant`, `scalarAnsatzLift_zero_snd`, `scalarAnsatzLift_nonneg`,
  `scalarAnsatz`, `contMDiff_scalarAnsatz`, `canonicalScalarAnsatz`,
  `contMDiff_canonicalScalarAnsatz`.
* Real scalar Fourier modes on the standard Klein bottle (`\label{fig:fourier_modes_scalar}`,
  lines 369–385): `stdKleinScalarModeEven`, `stdKleinScalarModeEven_coord_eq`,
  `stdKleinScalarModeEven_deck_invariant`, `stdKleinScalarEven`, `contMDiff_stdKleinScalarEven`,
  `stdKleinScalarModeOdd`, `stdKleinScalarModeOdd_coord_step`, `stdKleinScalarModeOdd_coord_eq`,
  `stdKleinScalarModeOdd_deck_invariant`, `stdKleinScalarOdd`, `contMDiff_stdKleinScalarOdd`.
* Lifted vector field equivariance, separable vector ansatz, tangent-bundle pushforward/pullback,
  linear combinations, and smooth winding flows (`\label{oma1}`, `\label{oma2}`,
  `\label{eq:vector_symmetry}`, lines 394–435, 531, 698–704): `diagDescendVectorField`,
  `mpullback_diagDescendVectorField`, `contMDiff_diagDescendVectorField_iff`, `vectorAnsatzX`,
  `vectorAnsatzY`, `vectorAnsatzLift`, `vectorAnsatzX_deck_equivariant`,
  `vectorAnsatzY_deck_invariant`, `vectorAnsatz`, `mpullback_vectorAnsatz`,
  `contMDiff_vectorAnsatz`, `canonicalVectorAnsatz`, `contMDiff_sum_smul_canonicalVectorAnsatz`,
  `canonicalUnitVectorAnsatz`, `canonicalUnitVectorAnsatz_ne_zero`.
* Concrete Fourier vector field on $\mathbb{K}(1, 1, (1))$ (`\label{fig:vector_fourier}`,
  lines 465–470): `fig5PrintedU`, `fig5PrintedV`, `fig5PrintedU_equivariant`,
  `fig5PrintedV_invariant`, `fig5PrintedV_eq_add_scalarModes`, `fig5VectorFieldLift`,
  `fig5VectorField`, `mpullback_fig5VectorField`, `contMDiff_fig5VectorField`,
  `fig5VectorField_zero_ne_zero`, `fig5VectorField_quarter_zero_eq_zero`,
  `exists_ne_fig5VectorFieldLift`.
-/

public section
noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff
namespace Papers.arxiv_2411_06215.GeneralizedKleinBottle
private abbrev EucProd (k₁ k₂ : ℕ) : Type :=
  EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)
private abbrev kleinModel (k₁ k₂ : ℕ) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))

/-! ### Smooth quotient descent of deck-invariant scalar functions -/
section ScalarDescent
variable {k₁ k₂ : ℕ}

private lemma diagQuotientMk_eq_orbitMk (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (p : EucProd k₁ k₂) :
    diagQuotientMk B p =
      (Quotient.mk (MulAction.orbitRel (KleinDeckGroup (diagonalKleinTwist B))
        (KleinCover (diagonalKleinTwist B)))
        (ofProd (diagonalKleinTwist B) p) : DiagonalKleinBottle B) := by
  rw [diagQuotientMk_def, quotientMk_def]
private lemma isLocalDiffeomorph_diagQuotientMk (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (n : ℕ∞ω) :
    IsLocalDiffeomorph (kleinModel k₁ k₂) (kleinModel k₁ k₂) n (diagQuotientMk B) :=
  isLocalDiffeomorph_quotientMk (diagonalKleinTwist B) n
private lemma contMDiff_diagQuotientMk (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (n : ℕ∞ω) :
    ContMDiff (kleinModel k₁ k₂) (kleinModel k₁ k₂) n (diagQuotientMk B) :=
  contMDiff_quotientMk (diagonalKleinTwist B) n
private lemma diagQuotientMk_surjective (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Function.Surjective (diagQuotientMk B) :=
  quotientMk_surjective (diagonalKleinTwist B)

private lemma smul_invariant_of_deck_invariant (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {F : EucProd k₁ k₂ → ℝ}
    (hF : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      F (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) = F (x, y))
    (g : KleinDeckGroup (diagonalKleinTwist B)) (z : KleinCover (diagonalKleinTwist B)) :
    F ((ofProd (diagonalKleinTwist B)).symm (g • z)) =
      F ((ofProd (diagonalKleinTwist B)).symm z) := by
  obtain ⟨a, b, rfl⟩ := deckMk_surjective (diagonalKleinTwist B) g
  obtain ⟨⟨x, y⟩, rfl⟩ := (ofProd (diagonalKleinTwist B)).surjective z
  rw [deckMk_smul_ofProd, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hF a b x y

/-- Smooth descent of a deck-invariant scalar function on $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$
to the binary diagonal Klein bottle `DiagonalKleinBottle B`. -/
def diagDescendScalar (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (F : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) → ℝ)
    (hF : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      F (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) = F (x, y)) : DiagonalKleinBottle B → ℝ :=
  TauCeti.MulAction.orbitRelQuotientLift
    (G := KleinDeckGroup (diagonalKleinTwist B)) (X := KleinCover (diagonalKleinTwist B))
    (fun z ↦ F ((ofProd (diagonalKleinTwist B)).symm z)) (smul_invariant_of_deck_invariant B hF)

@[simp, grind =] theorem diagDescendScalar_diagQuotientMk (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (F : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) → ℝ)
    (hF : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      F (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) = F (x, y))
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    diagDescendScalar B F hF (diagQuotientMk B p) = F p := by
  unfold diagDescendScalar; rw [diagQuotientMk_eq_orbitMk]
  exact (TauCeti.MulAction.orbitRelQuotientLift_mk
    (f := fun z ↦ F ((ofProd (diagonalKleinTwist B)).symm z))
    (hf := smul_invariant_of_deck_invariant B hF) (ofProd (diagonalKleinTwist B) p)).trans
    (congrArg F ((ofProd (diagonalKleinTwist B)).symm_apply_apply p))

/-- The descended scalar function `diagDescendScalar B F hF` on `DiagonalKleinBottle B` is
$C^\infty$ if and only if $F$ is $C^\infty$ on $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$. -/
theorem contMDiff_diagDescendScalar_iff (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {F : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) → ℝ}
    (hF : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      F (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) = F (x, y)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) 𝓘(ℝ, ℝ) ∞
        (diagDescendScalar B F hF) ↔ ContDiff ℝ ∞ F := by
  change ContMDiff (kleinModel k₁ k₂) 𝓘(ℝ, ℝ) ∞
      (TauCeti.MulAction.orbitRelQuotientLift
        (G := KleinDeckGroup (diagonalKleinTwist B)) (X := KleinCover (diagonalKleinTwist B))
        (fun z ↦ F ((ofProd (diagonalKleinTwist B)).symm z))
        (smul_invariant_of_deck_invariant B hF)) ↔ ContDiff ℝ ∞ F
  rw [TauCeti.contMDiff_orbitRelQuotientLift_iff (m := ∞) (n := ∞) le_rfl]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp := h.comp (contMDiff_ofProd (diagonalKleinTwist B) ∞)
    have heq : ((fun z ↦ F ((ofProd (diagonalKleinTwist B)).symm z)) ∘
        ofProd (diagonalKleinTwist B)) = F := funext fun p ↦ by simp
    rw [heq] at hcomp; exact contMDiff_iff_contDiff.mp hcomp
  · exact (contMDiff_iff_contDiff.mpr h).comp (contMDiff_ofProd_symm (diagonalKleinTwist B) ∞)

end ScalarDescent

/-! ### Separable scalar field ansatz and smooth descent -/

section ScalarAnsatz
variable {k₁ k₂ : ℕ}

private lemma zmod_two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

private lemma periodic_one_add_int {u : ℝ → ℝ} (hu : Function.Periodic u 1) (r : ℝ) (m : ℤ) :
    u (r + (m : ℝ)) = u r := by simpa using hu.int_mul m r

private lemma periodic_one_neg_add_int {u : ℝ → ℝ} (hu : Function.Periodic u 1) (r : ℝ) (m : ℤ) :
    u (-r + (m : ℝ)) = u (1 - r) := by
  rw [show -r + (m : ℝ) = (1 - r) + ((m - 1 : ℤ) : ℝ) by push_cast; ring]
  exact periodic_one_add_int hu (1 - r) (m - 1)

private lemma periodic_one_one_sub_neg_add_int {u : ℝ → ℝ} (hu : Function.Periodic u 1) (r : ℝ)
    (m : ℤ) : u (1 - (-r + (m : ℝ))) = u r := by
  rw [show 1 - (-r + (m : ℝ)) = r + ((1 - m : ℤ) : ℝ) by push_cast; ring]
  exact periodic_one_add_int hu r (1 - m)

private lemma switching_combo_add_deck {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {u : ℝ → ℝ} (hu : Function.Periodic u 1) (i : Fin k₁) (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    T₁ i (y + intVec b) *
        u ((glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a) i) +
      T₂ i (y + intVec b) *
        u (1 - (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a) i) =
      T₁ i y * u (x i) + T₂ i y * u (1 - x i) := by
  rw [PiLp.add_apply, glIntAction_diagonalKleinTwist_apply_ite, intVec_apply, intVec_def b]
  rcases zmod_two_cases (B.mulVec (fun k ↦ (b k : ZMod 2)) i) with hb0 | hb1
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hT.add_int_of_mulVec_eq_zero y hb0)
    have hsub : 1 - (x i + (a i : ℝ)) = (1 - x i) + ((-a i : ℤ) : ℝ) := by push_cast; ring
    simp only [hb0, ↓reduceIte, h₁, h₂, periodic_one_add_int hu (x i) (a i), hsub,
      periodic_one_add_int hu (1 - x i) (-a i)]
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hT.add_int_of_mulVec_eq_one y hb1)
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hb1, hne, ↓reduceIte, h₁, h₂, periodic_one_neg_add_int hu (x i) (a i),
      periodic_one_one_sub_neg_add_int hu (x i) (a i)]; ring

private lemma switching_combo_sub_deck {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {u : ℝ → ℝ} (hu : Function.Periodic u 1) (i : Fin k₁) (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    T₁ i (y + intVec b) *
        u ((glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a) i) -
      T₂ i (y + intVec b) *
        u (1 - (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a) i) =
      (if B.mulVec (fun k ↦ (b k : ZMod 2)) i = 0 then (1 : ℝ) else -1) *
        (T₁ i y * u (x i) - T₂ i y * u (1 - x i)) := by
  rw [PiLp.add_apply, glIntAction_diagonalKleinTwist_apply_ite, intVec_apply, intVec_def b]
  rcases zmod_two_cases (B.mulVec (fun k ↦ (b k : ZMod 2)) i) with hb0 | hb1
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hT.add_int_of_mulVec_eq_zero y hb0)
    have hsub : 1 - (x i + (a i : ℝ)) = (1 - x i) + ((-a i : ℤ) : ℝ) := by push_cast; ring
    simp only [hb0, ↓reduceIte, h₁, h₂, periodic_one_add_int hu (x i) (a i), hsub,
      periodic_one_add_int hu (1 - x i) (-a i), one_mul]
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hT.add_int_of_mulVec_eq_one y hb1)
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hb1, hne, ↓reduceIte, h₁, h₂, periodic_one_neg_add_int hu (x i) (a i),
      periodic_one_one_sub_neg_add_int hu (x i) (a i)]; ring

/-- Lifted separable scalar field ansatz on $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$:
$F(x, y) = \prod_{i=1}^{k_1} (T_{i,1}(y) f_i(x_i) + T_{i,2}(y) f_i(1 - x_i))$. -/
def scalarAnsatzLift (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (f : Fin k₁ → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) : ℝ :=
  ∏ i : Fin k₁, (T₁ i p.2 * f i (p.1 i) + T₂ i p.2 * f i (1 - p.1 i))
theorem scalarAnsatzLift_def (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (f : Fin k₁ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    scalarAnsatzLift T₁ T₂ f p =
      ∏ i : Fin k₁, (T₁ i p.2 * f i (p.1 i) + T₂ i p.2 * f i (1 - p.1 i)) := by rfl

/-- Canonical lifted separable scalar field ansatz using `(switchingEven B, switchingOdd B)`. -/
def canonicalScalarAnsatzLift (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (f : Fin k₁ → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) : ℝ :=
  scalarAnsatzLift (switchingEven B) (switchingOdd B) f p
theorem canonicalScalarAnsatzLift_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (f : Fin k₁ → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    canonicalScalarAnsatzLift B f p =
      scalarAnsatzLift (switchingEven B) (switchingOdd B) f p := by rfl

/-- Deck-group invariance of `scalarAnsatzLift T₁ T₂ f` under
$\mathbb{Z}^{k_1} \rtimes_{\varphi_B} \mathbb{Z}^{k_2}$ when `IsSwitchingPair B T₁ T₂` and every
`f i` is $1$-periodic. -/
theorem scalarAnsatzLift_deck_invariant {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i, Function.Periodic (f i) 1) (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    scalarAnsatzLift T₁ T₂ f
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
          y + intVec b) = scalarAnsatzLift T₁ T₂ f (x, y) := by
  rw [scalarAnsatzLift_def, scalarAnsatzLift_def]
  exact Finset.prod_congr rfl fun i _ ↦ switching_combo_add_deck hT (hf i) i a b x y

/-- Slice evaluation of `scalarAnsatzLift T₁ T₂ f` at $y = 0$. -/
theorem scalarAnsatzLift_zero_snd {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    (f : Fin k₁ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k₁)) :
    scalarAnsatzLift T₁ T₂ f (x, 0) = ∏ i : Fin k₁, f i (x i) := by
  rw [scalarAnsatzLift_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hT.zero_fst i, hT.zero_snd i]; ring

/-- Non-negativity of `scalarAnsatzLift T₁ T₂ f` when `IsSwitchingPair B T₁ T₂` and every
factor `f i` is non-negative. -/
theorem scalarAnsatzLift_nonneg {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i u, 0 ≤ f i u)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    0 ≤ scalarAnsatzLift T₁ T₂ f p := by
  rw [scalarAnsatzLift_def]
  exact Finset.prod_nonneg fun i _ ↦ add_nonneg
    (mul_nonneg (hT.nonneg_fst i p.2) (hf i (p.1 i)))
    (mul_nonneg (hT.nonneg_snd i p.2) (hf i (1 - p.1 i)))

/-- Smoothness (`ContDiff ℝ ∞`) of `scalarAnsatzLift T₁ T₂ f` when `IsSwitchingPair B T₁ T₂` and
every `f i` is smooth. -/
theorem contDiff_scalarAnsatzLift {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (scalarAnsatzLift T₁ T₂ f) := by
  rw [funext (scalarAnsatzLift_def T₁ T₂ f)]
  refine contDiff_prod fun i _ ↦ ?_
  have hT₁ : ContDiff ℝ ∞ (fun p : EucProd k₁ k₂ ↦ T₁ i p.2) :=
    (hT.contDiff_fst i).comp contDiff_snd
  have hT₂ : ContDiff ℝ ∞ (fun p : EucProd k₁ k₂ ↦ T₂ i p.2) :=
    (hT.contDiff_snd i).comp contDiff_snd
  have hx : ContDiff ℝ ∞ (fun p : EucProd k₁ k₂ ↦ p.1 i) := by fun_prop
  exact (hT₁.mul ((hf i).comp hx)).add (hT₂.mul ((hf i).comp (contDiff_const.sub hx)))

/-- Deck-group invariance of `canonicalScalarAnsatzLift B f` when every `f i` is $1$-periodic. -/
theorem canonicalScalarAnsatzLift_deck_invariant (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i, Function.Periodic (f i) 1) (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    canonicalScalarAnsatzLift B f
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
          y + intVec b) = canonicalScalarAnsatzLift B f (x, y) :=
  scalarAnsatzLift_deck_invariant (isSwitchingPair_switchingEven_switchingOdd B) hf a b x y

@[simp, grind =] theorem canonicalScalarAnsatzLift_zero_snd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (f : Fin k₁ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin k₁)) :
    canonicalScalarAnsatzLift B f (x, 0) = ∏ i : Fin k₁, f i (x i) :=
  scalarAnsatzLift_zero_snd (isSwitchingPair_switchingEven_switchingOdd B) f x

/-- Non-negativity of `canonicalScalarAnsatzLift B f` when every `f i` is non-negative. -/
theorem canonicalScalarAnsatzLift_nonneg (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i u, 0 ≤ f i u)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    0 ≤ canonicalScalarAnsatzLift B f p :=
  scalarAnsatzLift_nonneg (isSwitchingPair_switchingEven_switchingOdd B) hf p

/-- Smoothness (`ContDiff ℝ ∞`) of `canonicalScalarAnsatzLift B f` when every `f i` is smooth. -/
theorem contDiff_canonicalScalarAnsatzLift (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (canonicalScalarAnsatzLift B f) :=
  contDiff_scalarAnsatzLift (isSwitchingPair_switchingEven_switchingOdd B) hf

/-- Separable scalar field on `DiagonalKleinBottle B` descended from `scalarAnsatzLift T₁ T₂ f` for
any switching pair `hT : IsSwitchingPair B T₁ T₂` and $1$-periodic family `f`. -/
def scalarAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    (f : Fin k₁ → ℝ → ℝ) (hf : ∀ i, Function.Periodic (f i) 1) : DiagonalKleinBottle B → ℝ :=
  diagDescendScalar B (scalarAnsatzLift T₁ T₂ f) (scalarAnsatzLift_deck_invariant hT hf)
theorem scalarAnsatz_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    (f : Fin k₁ → ℝ → ℝ) (hf : ∀ i, Function.Periodic (f i) 1) :
    scalarAnsatz B T₁ T₂ hT f hf =
      diagDescendScalar B (scalarAnsatzLift T₁ T₂ f) (scalarAnsatzLift_deck_invariant hT hf) := by
  rfl
@[simp, grind =] theorem scalarAnsatz_diagQuotientMk (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    (f : Fin k₁ → ℝ → ℝ) (hf : ∀ i, Function.Periodic (f i) 1)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    scalarAnsatz B T₁ T₂ hT f hf (diagQuotientMk B p) = scalarAnsatzLift T₁ T₂ f p := by
  rw [scalarAnsatz_def, diagDescendScalar_diagQuotientMk]

/-- Slice evaluation of the descended scalar ansatz at `[x, 0]`. -/
theorem scalarAnsatz_zero_snd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    (f : Fin k₁ → ℝ → ℝ) (hf : ∀ i, Function.Periodic (f i) 1) (x : EuclideanSpace ℝ (Fin k₁)) :
    scalarAnsatz B T₁ T₂ hT f hf (diagQuotientMk B (x, 0)) = ∏ i : Fin k₁, f i (x i) := by
  rw [scalarAnsatz_diagQuotientMk, scalarAnsatzLift_zero_snd hT]

/-- Pointwise non-negativity of `scalarAnsatz B T₁ T₂ hT f hf` on `DiagonalKleinBottle B` when
every factor `f i` is non-negative. -/
theorem scalarAnsatz_nonneg (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i, Function.Periodic (f i) 1)
    (hf_nonneg : ∀ i u, 0 ≤ f i u) (q : DiagonalKleinBottle B) :
    0 ≤ scalarAnsatz B T₁ T₂ hT f hf q := by
  obtain ⟨p, rfl⟩ := diagQuotientMk_surjective B q
  rw [scalarAnsatz_diagQuotientMk]; exact scalarAnsatzLift_nonneg hT hf_nonneg p

/-- Smoothness (`ContMDiff ... ∞`) of `scalarAnsatz B T₁ T₂ hT f hf` on `DiagonalKleinBottle B`
whenever every $1$-periodic factor `f i` is smooth. -/
theorem contMDiff_scalarAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i, Function.Periodic (f i) 1)
    (hfd : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) 𝓘(ℝ, ℝ) ∞
      (scalarAnsatz B T₁ T₂ hT f hf) := by
  rw [scalarAnsatz_def, contMDiff_diagDescendScalar_iff]; exact contDiff_scalarAnsatzLift hT hfd

/-- Canonical separable scalar field on `DiagonalKleinBottle B` constructed unconditionally from
`(switchingEven B, switchingOdd B)` and $1$-periodic functions `f i : ℝ → ℝ`. -/
def canonicalScalarAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (f : Fin k₁ → ℝ → ℝ) (hf : ∀ i, Function.Periodic (f i) 1) : DiagonalKleinBottle B → ℝ :=
  scalarAnsatz B (switchingEven B) (switchingOdd B)
    (isSwitchingPair_switchingEven_switchingOdd B) f hf
theorem canonicalScalarAnsatz_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (f : Fin k₁ → ℝ → ℝ) (hf : ∀ i, Function.Periodic (f i) 1) :
    canonicalScalarAnsatz B f hf =
      scalarAnsatz B (switchingEven B) (switchingOdd B)
        (isSwitchingPair_switchingEven_switchingOdd B) f hf := by rfl
@[simp, grind =] theorem canonicalScalarAnsatz_diagQuotientMk
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (f : Fin k₁ → ℝ → ℝ)
    (hf : ∀ i, Function.Periodic (f i) 1)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    canonicalScalarAnsatz B f hf (diagQuotientMk B p) = canonicalScalarAnsatzLift B f p := by
  rw [canonicalScalarAnsatz_def, scalarAnsatz_diagQuotientMk, canonicalScalarAnsatzLift_def]

/-- Slice evaluation of `canonicalScalarAnsatz B f hf` at `[x, 0]`. -/
theorem canonicalScalarAnsatz_zero_snd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (f : Fin k₁ → ℝ → ℝ) (hf : ∀ i, Function.Periodic (f i) 1) (x : EuclideanSpace ℝ (Fin k₁)) :
    canonicalScalarAnsatz B f hf (diagQuotientMk B (x, 0)) = ∏ i : Fin k₁, f i (x i) :=
  scalarAnsatz_zero_snd B (switchingEven B) (switchingOdd B)
    (isSwitchingPair_switchingEven_switchingOdd B) f hf x

/-- Pointwise non-negativity of `canonicalScalarAnsatz B f hf` when every `f i` is non-negative. -/
theorem canonicalScalarAnsatz_nonneg (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i, Function.Periodic (f i) 1)
    (hf_nonneg : ∀ i u, 0 ≤ f i u) (q : DiagonalKleinBottle B) :
    0 ≤ canonicalScalarAnsatz B f hf q :=
  scalarAnsatz_nonneg B (switchingEven B) (switchingOdd B)
    (isSwitchingPair_switchingEven_switchingOdd B) hf hf_nonneg q

/-- Smoothness (`ContMDiff ... ∞`) of `canonicalScalarAnsatz B f hf` on `DiagonalKleinBottle B`
whenever every $1$-periodic factor `f i` is smooth. -/
theorem contMDiff_canonicalScalarAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {f : Fin k₁ → ℝ → ℝ} (hf : ∀ i, Function.Periodic (f i) 1)
    (hfd : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) 𝓘(ℝ, ℝ) ∞
      (canonicalScalarAnsatz B f hf) :=
  contMDiff_scalarAnsatz B (switchingEven B) (switchingOdd B)
    (isSwitchingPair_switchingEven_switchingOdd B) hf hfd

end ScalarAnsatz

/-! ### Real scalar Fourier modes on the standard Klein bottle -/

section StandardKleinScalarModes

/-- The canonical $1 \times 1$ binary coupling matrix `(1)` defining the standard $2$-dimensional
Klein bottle $\mathbb{K}(1, 1, (1))$. -/
abbrev stdKleinMatrix : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1

private lemma stdKlein_mulVec_zero (b : Fin 1 → ℤ) :
    (((stdKleinMatrix.map ZMod.val).map Nat.cast).mulVec b 0) = b 0 := by
  have hval : ZMod.val (1 : ZMod 2) = 1 := rfl; simp [Matrix.mulVec, dotProduct, hval]
private lemma stdKlein_glIntAction_apply (b : Fin 1 → ℤ) (x : EuclideanSpace ℝ (Fin 1)) :
    glIntAction (diagonalKleinTwist stdKleinMatrix (Multiplicative.ofAdd b)) x 0 =
      (-1 : ℝ) ^ (b 0) * x 0 := by
  rw [glIntAction_diagonalKleinTwist_apply, stdKlein_mulVec_zero]
private lemma cos_neg_one_zpow_mul (b : ℤ) (θ : ℝ) :
    Real.cos ((-1 : ℝ) ^ b * θ) = Real.cos θ := by
  rcases Int.even_or_odd b with hb | hb
  · rw [hb.neg_one_zpow, one_mul]
  · rw [hb.neg_one_zpow, neg_one_mul, Real.cos_neg]
private lemma sin_neg_one_zpow_mul (b : ℤ) (θ : ℝ) :
    Real.sin ((-1 : ℝ) ^ b * θ) = (-1 : ℝ) ^ b * Real.sin θ := by
  rcases Int.even_or_odd b with hb | hb
  · rw [hb.neg_one_zpow, one_mul, one_mul]
  · rw [hb.neg_one_zpow, neg_one_mul, Real.sin_neg, neg_one_mul]

/-- Real lifted even-$\zeta$ scalar Fourier mode
$\cos(2\pi \lambda x)\cos(\pi \zeta y + \phi)$ on $\mathbb{R}^1 \times \mathbb{R}^1$. -/
def stdKleinScalarModeEven (lam : ℕ) (zeta : ℤ) (phi : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.cos (2 * Real.pi * (lam : ℝ) * p.1 0) * Real.cos (Real.pi * (zeta : ℝ) * p.2 0 + phi)
theorem stdKleinScalarModeEven_def (lam : ℕ) (zeta : ℤ) (phi : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    stdKleinScalarModeEven lam zeta phi p =
      Real.cos (2 * Real.pi * (lam : ℝ) * p.1 0) *
        Real.cos (Real.pi * (zeta : ℝ) * p.2 0 + phi) := by rfl

/-- Real lifted odd-$\zeta$ scalar Fourier mode
$\sin(2\pi \lambda x)\cos(\pi \zeta y + \phi)$ on $\mathbb{R}^1 \times \mathbb{R}^1$. -/
def stdKleinScalarModeOdd (lam : ℕ) (zeta : ℤ) (phi : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sin (2 * Real.pi * (lam : ℝ) * p.1 0) * Real.cos (Real.pi * (zeta : ℝ) * p.2 0 + phi)
theorem stdKleinScalarModeOdd_def (lam : ℕ) (zeta : ℤ) (phi : ℝ)
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    stdKleinScalarModeOdd lam zeta phi p =
      Real.sin (2 * Real.pi * (lam : ℝ) * p.1 0) *
        Real.cos (Real.pi * (zeta : ℝ) * p.2 0 + phi) := by rfl

/-- Coordinate symmetry of the even-$\zeta$ Fourier mode on the standard Klein bottle: for
`Even zeta` and all integers `a, b`,
$\cos(2\pi \lambda ((-1)^b x + a))\cos(\pi \zeta (y + b) + \phi)
  = \cos(2\pi \lambda x)\cos(\pi \zeta y + \phi)$. -/
theorem stdKleinScalarModeEven_coord_eq (lam : ℕ) {zeta : ℤ} (hzeta : Even zeta) (phi : ℝ)
    (a b : ℤ) (x y : ℝ) :
    Real.cos (2 * Real.pi * (lam : ℝ) * ((-1 : ℝ) ^ b * x + (a : ℝ))) *
        Real.cos (Real.pi * (zeta : ℝ) * (y + (b : ℝ)) + phi) =
      Real.cos (2 * Real.pi * (lam : ℝ) * x) * Real.cos (Real.pi * (zeta : ℝ) * y + phi) := by
  have hx : 2 * Real.pi * (lam : ℝ) * ((-1 : ℝ) ^ b * x + (a : ℝ)) =
      (-1 : ℝ) ^ b * (2 * Real.pi * (lam : ℝ) * x) +
        ((a * (lam : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  obtain ⟨m, rfl⟩ := hzeta
  have hy : Real.pi * (((m + m : ℤ) : ℝ)) * (y + (b : ℝ)) + phi =
      (Real.pi * (((m + m : ℤ) : ℝ)) * y + phi) + ((m * b : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hx, Real.cos_add_int_mul_two_pi, cos_neg_one_zpow_mul, hy, Real.cos_add_int_mul_two_pi]

/-- Deck-group invariance of `stdKleinScalarModeEven lam zeta phi` on
$\mathbb{R}^1 \times \mathbb{R}^1$ when `Even zeta`. -/
theorem stdKleinScalarModeEven_deck_invariant (lam : ℕ) {zeta : ℤ} (hzeta : Even zeta) (phi : ℝ)
    (a b : Fin 1 → ℤ) (x y : EuclideanSpace ℝ (Fin 1)) :
    stdKleinScalarModeEven lam zeta phi
        (glIntAction (diagonalKleinTwist stdKleinMatrix (Multiplicative.ofAdd b)) x + intVec a,
          y + intVec b) = stdKleinScalarModeEven lam zeta phi (x, y) := by
  rw [stdKleinScalarModeEven_def, stdKleinScalarModeEven_def, PiLp.add_apply, PiLp.add_apply,
    stdKlein_glIntAction_apply, intVec_apply, intVec_apply]
  exact stdKleinScalarModeEven_coord_eq lam hzeta phi (a 0) (b 0) (x 0) (y 0)

/-- Invariance of `stdKleinScalarModeEven lam zeta phi` under the action of
`KleinDeckGroup (diagonalKleinTwist stdKleinMatrix)` on `KleinCover` when `Even zeta`. -/
theorem stdKleinScalarModeEven_smul_invariant (lam : ℕ) {zeta : ℤ} (hzeta : Even zeta) (phi : ℝ)
    (g : KleinDeckGroup (diagonalKleinTwist stdKleinMatrix))
    (z : KleinCover (diagonalKleinTwist stdKleinMatrix)) :
    stdKleinScalarModeEven lam zeta phi
        ((ofProd (diagonalKleinTwist stdKleinMatrix)).symm (g • z)) =
      stdKleinScalarModeEven lam zeta phi
        ((ofProd (diagonalKleinTwist stdKleinMatrix)).symm z) :=
  smul_invariant_of_deck_invariant stdKleinMatrix
    (stdKleinScalarModeEven_deck_invariant lam hzeta phi) g z

/-- Smoothness (`ContDiff ℝ ∞`) of `stdKleinScalarModeEven lam zeta phi`. -/
theorem contDiff_stdKleinScalarModeEven (lam : ℕ) (zeta : ℤ) (phi : ℝ) :
    ContDiff ℝ ∞ (stdKleinScalarModeEven lam zeta phi) := by
  rw [funext (stdKleinScalarModeEven_def lam zeta phi)]; fun_prop

/-- Smooth scalar Fourier mode on `DiagonalKleinBottle stdKleinMatrix` descended from
`stdKleinScalarModeEven lam zeta phi` when `Even zeta`. -/
def stdKleinScalarEven (lam : ℕ) (zeta : ℤ) (hzeta : Even zeta) (phi : ℝ) :
    DiagonalKleinBottle stdKleinMatrix → ℝ :=
  diagDescendScalar stdKleinMatrix (stdKleinScalarModeEven lam zeta phi)
    (stdKleinScalarModeEven_deck_invariant lam hzeta phi)
theorem stdKleinScalarEven_def (lam : ℕ) (zeta : ℤ) (hzeta : Even zeta) (phi : ℝ) :
    stdKleinScalarEven lam zeta hzeta phi =
      diagDescendScalar stdKleinMatrix (stdKleinScalarModeEven lam zeta phi)
        (stdKleinScalarModeEven_deck_invariant lam hzeta phi) := by rfl
@[simp, grind =] theorem stdKleinScalarEven_diagQuotientMk (lam : ℕ) (zeta : ℤ)
    (hzeta : Even zeta) (phi : ℝ) (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    stdKleinScalarEven lam zeta hzeta phi (diagQuotientMk stdKleinMatrix p) =
      stdKleinScalarModeEven lam zeta phi p := by
  rw [stdKleinScalarEven_def, diagDescendScalar_diagQuotientMk]

/-- Smoothness (`ContMDiff ... ∞`) of `stdKleinScalarEven lam zeta hzeta phi` on
`DiagonalKleinBottle stdKleinMatrix`. -/
theorem contMDiff_stdKleinScalarEven (lam : ℕ) (zeta : ℤ) (hzeta : Even zeta) (phi : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞
      (stdKleinScalarEven lam zeta hzeta phi) := by
  rw [stdKleinScalarEven_def, contMDiff_diagDescendScalar_iff]
  exact contDiff_stdKleinScalarModeEven lam zeta phi

/-- Intermediate parity-factor identity for the sine-cosine mode under the Klein deck action:
for all `zeta, a, b : ℤ` and `x, y : ℝ`,
$\sin(2\pi \lambda ((-1)^b x + a))\cos(\pi \zeta (y + b) + \phi)
  = (-1)^{b(\zeta + 1)} \sin(2\pi \lambda x)\cos(\pi \zeta y + \phi)$. -/
theorem stdKleinScalarModeOdd_coord_step (lam : ℕ) (zeta : ℤ) (phi : ℝ) (a b : ℤ) (x y : ℝ) :
    Real.sin (2 * Real.pi * (lam : ℝ) * ((-1 : ℝ) ^ b * x + (a : ℝ))) *
        Real.cos (Real.pi * (zeta : ℝ) * (y + (b : ℝ)) + phi) =
      (-1 : ℝ) ^ (b * (zeta + 1)) *
        (Real.sin (2 * Real.pi * (lam : ℝ) * x) *
          Real.cos (Real.pi * (zeta : ℝ) * y + phi)) := by
  have hx : 2 * Real.pi * (lam : ℝ) * ((-1 : ℝ) ^ b * x + (a : ℝ)) =
      (-1 : ℝ) ^ b * (2 * Real.pi * (lam : ℝ) * x) +
        ((a * (lam : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  have hy : Real.pi * (zeta : ℝ) * (y + (b : ℝ)) + phi =
      (Real.pi * (zeta : ℝ) * y + phi) + ((b * zeta : ℤ) : ℝ) * Real.pi := by push_cast; ring
  have hpow : (-1 : ℝ) ^ b * (-1 : ℝ) ^ (b * zeta) = (-1 : ℝ) ^ (b * (zeta + 1)) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; congr 1; ring
  rw [hx, Real.sin_add_int_mul_two_pi, sin_neg_one_zpow_mul, hy, Real.cos_add_int_mul_pi]
  calc
    ((-1 : ℝ) ^ b * Real.sin (2 * Real.pi * (lam : ℝ) * x)) *
        ((-1 : ℝ) ^ (b * zeta) * Real.cos (Real.pi * (zeta : ℝ) * y + phi))
      = ((-1 : ℝ) ^ b * (-1 : ℝ) ^ (b * zeta)) *
          (Real.sin (2 * Real.pi * (lam : ℝ) * x) *
            Real.cos (Real.pi * (zeta : ℝ) * y + phi)) := by ring
    _ = (-1 : ℝ) ^ (b * (zeta + 1)) *
          (Real.sin (2 * Real.pi * (lam : ℝ) * x) *
            Real.cos (Real.pi * (zeta : ℝ) * y + phi)) := by rw [hpow]

/-- Coordinate symmetry of the odd-$\zeta$ Fourier mode on the standard Klein bottle: when
`Odd zeta`, $(-1)^{b(\zeta + 1)} = 1$, so
$\sin(2\pi \lambda ((-1)^b x + a))\cos(\pi \zeta (y + b) + \phi)
  = \sin(2\pi \lambda x)\cos(\pi \zeta y + \phi)$. -/
theorem stdKleinScalarModeOdd_coord_eq (lam : ℕ) {zeta : ℤ} (hzeta : Odd zeta) (phi : ℝ)
    (a b : ℤ) (x y : ℝ) :
    Real.sin (2 * Real.pi * (lam : ℝ) * ((-1 : ℝ) ^ b * x + (a : ℝ))) *
        Real.cos (Real.pi * (zeta : ℝ) * (y + (b : ℝ)) + phi) =
      Real.sin (2 * Real.pi * (lam : ℝ) * x) * Real.cos (Real.pi * (zeta : ℝ) * y + phi) := by
  rw [stdKleinScalarModeOdd_coord_step, ((hzeta.add_odd odd_one).mul_left b).neg_one_zpow, one_mul]

/-- Deck-group invariance of `stdKleinScalarModeOdd lam zeta phi` on
$\mathbb{R}^1 \times \mathbb{R}^1$ when `Odd zeta`. -/
theorem stdKleinScalarModeOdd_deck_invariant (lam : ℕ) {zeta : ℤ} (hzeta : Odd zeta) (phi : ℝ)
    (a b : Fin 1 → ℤ) (x y : EuclideanSpace ℝ (Fin 1)) :
    stdKleinScalarModeOdd lam zeta phi
        (glIntAction (diagonalKleinTwist stdKleinMatrix (Multiplicative.ofAdd b)) x + intVec a,
          y + intVec b) = stdKleinScalarModeOdd lam zeta phi (x, y) := by
  rw [stdKleinScalarModeOdd_def, stdKleinScalarModeOdd_def, PiLp.add_apply, PiLp.add_apply,
    stdKlein_glIntAction_apply, intVec_apply, intVec_apply]
  exact stdKleinScalarModeOdd_coord_eq lam hzeta phi (a 0) (b 0) (x 0) (y 0)

/-- Invariance of `stdKleinScalarModeOdd lam zeta phi` under the action of
`KleinDeckGroup (diagonalKleinTwist stdKleinMatrix)` on `KleinCover` when `Odd zeta`. -/
theorem stdKleinScalarModeOdd_smul_invariant (lam : ℕ) {zeta : ℤ} (hzeta : Odd zeta) (phi : ℝ)
    (g : KleinDeckGroup (diagonalKleinTwist stdKleinMatrix))
    (z : KleinCover (diagonalKleinTwist stdKleinMatrix)) :
    stdKleinScalarModeOdd lam zeta phi
        ((ofProd (diagonalKleinTwist stdKleinMatrix)).symm (g • z)) =
      stdKleinScalarModeOdd lam zeta phi
        ((ofProd (diagonalKleinTwist stdKleinMatrix)).symm z) :=
  smul_invariant_of_deck_invariant stdKleinMatrix
    (stdKleinScalarModeOdd_deck_invariant lam hzeta phi) g z

/-- Smoothness (`ContDiff ℝ ∞`) of `stdKleinScalarModeOdd lam zeta phi`. -/
theorem contDiff_stdKleinScalarModeOdd (lam : ℕ) (zeta : ℤ) (phi : ℝ) :
    ContDiff ℝ ∞ (stdKleinScalarModeOdd lam zeta phi) := by
  rw [funext (stdKleinScalarModeOdd_def lam zeta phi)]; fun_prop

/-- Smooth scalar Fourier mode on `DiagonalKleinBottle stdKleinMatrix` descended from
`stdKleinScalarModeOdd lam zeta phi` when `Odd zeta`. -/
def stdKleinScalarOdd (lam : ℕ) (zeta : ℤ) (hzeta : Odd zeta) (phi : ℝ) :
    DiagonalKleinBottle stdKleinMatrix → ℝ :=
  diagDescendScalar stdKleinMatrix (stdKleinScalarModeOdd lam zeta phi)
    (stdKleinScalarModeOdd_deck_invariant lam hzeta phi)
theorem stdKleinScalarOdd_def (lam : ℕ) (zeta : ℤ) (hzeta : Odd zeta) (phi : ℝ) :
    stdKleinScalarOdd lam zeta hzeta phi =
      diagDescendScalar stdKleinMatrix (stdKleinScalarModeOdd lam zeta phi)
        (stdKleinScalarModeOdd_deck_invariant lam hzeta phi) := by rfl
@[simp, grind =] theorem stdKleinScalarOdd_diagQuotientMk (lam : ℕ) (zeta : ℤ)
    (hzeta : Odd zeta) (phi : ℝ) (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    stdKleinScalarOdd lam zeta hzeta phi (diagQuotientMk stdKleinMatrix p) =
      stdKleinScalarModeOdd lam zeta phi p := by
  rw [stdKleinScalarOdd_def, diagDescendScalar_diagQuotientMk]

/-- Smoothness (`ContMDiff ... ∞`) of `stdKleinScalarOdd lam zeta hzeta phi` on
`DiagonalKleinBottle stdKleinMatrix`. -/
theorem contMDiff_stdKleinScalarOdd (lam : ℕ) (zeta : ℤ) (hzeta : Odd zeta) (phi : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞
      (stdKleinScalarOdd lam zeta hzeta phi) := by
  rw [stdKleinScalarOdd_def, contMDiff_diagDescendScalar_iff]
  exact contDiff_stdKleinScalarModeOdd lam zeta phi

end StandardKleinScalarModes

/-! ### Smooth tangent-bundle descent of deck-equivariant vector fields -/

section VectorFieldDescent
variable {k₁ k₂ : ℕ}

private def diagCoverTangentPush (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (V : EucProd k₁ k₂ → EucProd k₁ k₂) (z : KleinCover (diagonalKleinTwist B)) :
    TangentSpace (kleinModel k₁ k₂)
      (Quotient.mk (MulAction.orbitRel (KleinDeckGroup (diagonalKleinTwist B))
        (KleinCover (diagonalKleinTwist B))) z) :=
  let p := (ofProd (diagonalKleinTwist B)).symm z
  let v : TangentSpace (kleinModel k₁ k₂) p := V p
  mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂)
    (Quotient.mk (MulAction.orbitRel (KleinDeckGroup (diagonalKleinTwist B))
      (KleinCover (diagonalKleinTwist B)))) z
    (mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂) (ofProd (diagonalKleinTwist B)) p v)
private lemma mfderiv_ofProd_congr (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (V : EucProd k₁ k₂ → EucProd k₁ k₂) {p₁ p₂ : EucProd k₁ k₂} (hp : p₁ = p₂) :
    mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂) (ofProd (diagonalKleinTwist B)) p₁
        (V p₁ : TangentSpace (kleinModel k₁ k₂) p₁) =
      mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂) (ofProd (diagonalKleinTwist B)) p₂
        (V p₂ : TangentSpace (kleinModel k₁ k₂) p₂) := by subst hp; rfl
private lemma diagCoverTangentPush_ofProd (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (V : EucProd k₁ k₂ → EucProd k₁ k₂) (p : EucProd k₁ k₂) :
    diagCoverTangentPush B V (ofProd (diagonalKleinTwist B) p) =
      mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂) (diagQuotientMk B) p
        (V p : TangentSpace (kleinModel k₁ k₂) p) := by
  let orbMk : KleinCover (diagonalKleinTwist B) → DiagonalKleinBottle B :=
    Quotient.mk (MulAction.orbitRel (KleinDeckGroup (diagonalKleinTwist B))
      (KleinCover (diagonalKleinTwist B)))
  have hπ : MDifferentiableAt (kleinModel k₁ k₂) (kleinModel k₁ k₂)
      orbMk (ofProd (diagonalKleinTwist B) p) :=
    ((TauCeti.isLocalDiffeomorph_quotientMk (I := kleinModel k₁ k₂) (n := ∞)
      (G := KleinDeckGroup (diagonalKleinTwist B))
      (M := KleinCover (diagonalKleinTwist B))).contMDiff _).mdifferentiableAt (by simp)
  have hof : MDifferentiableAt (kleinModel k₁ k₂) (kleinModel k₁ k₂)
      (ofProd (diagonalKleinTwist B)) p :=
    (contMDiff_ofProd (diagonalKleinTwist B) ∞ p).mdifferentiableAt (by simp)
  have hq : diagQuotientMk B = orbMk ∘ ofProd (diagonalKleinTwist B) :=
    funext (diagQuotientMk_eq_orbitMk B)
  have hcomp := (DFunLike.congr_fun (mfderiv_comp p hπ hof)
    (V p : TangentSpace (kleinModel k₁ k₂) p)).symm
  rw [← hq] at hcomp
  exact (congrArg _ (mfderiv_ofProd_congr B V
    ((ofProd (diagonalKleinTwist B)).symm_apply_apply p))).trans hcomp
private lemma mfderiv_deckAffine_apply (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ) (p : EucProd k₁ k₂)
    (v : TangentSpace (kleinModel k₁ k₂) p) :
    mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂)
      (fun q : EucProd k₁ k₂ ↦
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) q.1 + intVec a,
          q.2 + intVec b)) p v =
      (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) (v : EucProd k₁ k₂).1,
        (v : EucProd k₁ k₂).2) := by
  let L : EucProd k₁ k₂ →L[ℝ] EucProd k₁ k₂ :=
    ((glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b))).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  have hfd : HasFDerivAt (fun q : EucProd k₁ k₂ ↦ L q + (intVec a, intVec b)) L p :=
    L.hasFDerivAt.add_const (intVec a, intVec b)
  have heq : (fun q : EucProd k₁ k₂ ↦
      (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) q.1 + intVec a,
        q.2 + intVec b)) = fun q ↦ L q + (intVec a, intVec b) := funext fun _ ↦ rfl
  rw [mfderiv_eq_fderiv, heq, hfd.fderiv]; rfl
private lemma diagCoverTangentPush_smul_heq (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {V : EucProd k₁ k₂ → EucProd k₁ k₂}
    (hV : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      V (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) =
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) (V (x, y)).1, (V (x, y)).2))
    (g : KleinDeckGroup (diagonalKleinTwist B)) (z : KleinCover (diagonalKleinTwist B)) :
    diagCoverTangentPush B V (g • z) ≍ diagCoverTangentPush B V z := by
  apply heq_of_eq
  obtain ⟨a, b, rfl⟩ := deckMk_surjective (diagonalKleinTwist B) g
  obtain ⟨⟨x, y⟩, rfl⟩ := (ofProd (diagonalKleinTwist B)).surjective z
  let α : EucProd k₁ k₂ → EucProd k₁ k₂ := fun q ↦
    (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) q.1 + intVec a, q.2 + intVec b)
  let v : TangentSpace (kleinModel k₁ k₂) (x, y) := V (x, y)
  have hsmul_comp :
      ((deckMk (diagonalKleinTwist B) a b • ·) :
        KleinCover (diagonalKleinTwist B) → KleinCover (diagonalKleinTwist B)) ∘
        ofProd (diagonalKleinTwist B) = ofProd (diagonalKleinTwist B) ∘ α :=
    funext fun ⟨x', y'⟩ ↦ deckMk_smul_ofProd (diagonalKleinTwist B) a b x' y'
  have hα_diff : MDifferentiableAt (kleinModel k₁ k₂) (kleinModel k₁ k₂) α (x, y) := by
    have hc : ContDiff ℝ ∞ α :=
      (((glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b))).contDiff.comp
        contDiff_fst).add contDiff_const).prodMk (contDiff_snd.add contDiff_const)
    exact (hc.contMDiff (x, y)).mdifferentiableAt (by simp)
  have hof_α : MDifferentiableAt (kleinModel k₁ k₂) (kleinModel k₁ k₂)
      (ofProd (diagonalKleinTwist B)) (α (x, y)) :=
    (contMDiff_ofProd (diagonalKleinTwist B) ∞ (α (x, y))).mdifferentiableAt (by simp)
  have hof_p : MDifferentiableAt (kleinModel k₁ k₂) (kleinModel k₁ k₂)
      (ofProd (diagonalKleinTwist B)) (x, y) :=
    (contMDiff_ofProd (diagonalKleinTwist B) ∞ (x, y)).mdifferentiableAt (by simp)
  have hg_diff : MDifferentiableAt (kleinModel k₁ k₂) (kleinModel k₁ k₂)
      ((deckMk (diagonalKleinTwist B) a b • ·) :
        KleinCover (diagonalKleinTwist B) → KleinCover (diagonalKleinTwist B))
      (ofProd (diagonalKleinTwist B) (x, y)) :=
    ((contMDiff_const_smul (I := kleinModel k₁ k₂) (n := ∞)
      (deckMk (diagonalKleinTwist B) a b)) _).mdifferentiableAt (by simp)
  have hπ_gz : MDifferentiableAt (kleinModel k₁ k₂) (kleinModel k₁ k₂)
      (Quotient.mk (MulAction.orbitRel (KleinDeckGroup (diagonalKleinTwist B))
        (KleinCover (diagonalKleinTwist B))))
      (deckMk (diagonalKleinTwist B) a b • ofProd (diagonalKleinTwist B) (x, y)) :=
    ((TauCeti.isLocalDiffeomorph_quotientMk (I := kleinModel k₁ k₂) (n := ∞)
      (G := KleinDeckGroup (diagonalKleinTwist B))
      (M := KleinCover (diagonalKleinTwist B))).contMDiff _).mdifferentiableAt (by simp)
  have hV_eq : (V (α (x, y)) : TangentSpace (kleinModel k₁ k₂) (α (x, y))) =
      mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂) α (x, y) v := by
    rw [mfderiv_deckAffine_apply B a b (x, y) v]; exact hV a b x y
  have hpush_vec :
      mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂) (ofProd (diagonalKleinTwist B)) (α (x, y))
        (V (α (x, y)) : TangentSpace (kleinModel k₁ k₂) (α (x, y))) =
      mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂)
        ((deckMk (diagonalKleinTwist B) a b • ·) :
          KleinCover (diagonalKleinTwist B) → KleinCover (diagonalKleinTwist B))
        (ofProd (diagonalKleinTwist B) (x, y))
        (mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂)
          (ofProd (diagonalKleinTwist B)) (x, y) v) := by
    refine (congrArg (mfderiv _ _ (ofProd (diagonalKleinTwist B)) (α (x, y))) hV_eq).trans ?_
    refine ((DFunLike.congr_fun (mfderiv_comp (x, y) hof_α hα_diff) v).symm).trans ?_
    refine (eq_of_heq (congr_arg_heq
      (fun (h : EucProd k₁ k₂ → KleinCover (diagonalKleinTwist B)) ↦
        mfderiv (kleinModel k₁ k₂) (kleinModel k₁ k₂) h (x, y) v)
      hsmul_comp.symm)).trans ?_
    exact DFunLike.congr_fun (mfderiv_comp (x, y) hg_diff hof_p) v
  have hgz : (ofProd (diagonalKleinTwist B)).symm
      (deckMk (diagonalKleinTwist B) a b • ofProd (diagonalKleinTwist B) (x, y)) = α (x, y) := by
    rw [deckMk_smul_ofProd, Equiv.symm_apply_apply]
  refine (congrArg _ (mfderiv_ofProd_congr B V hgz)).trans ?_
  refine ((congrArg _ hpush_vec).trans
    (TauCeti.mfderiv_quotientMk_smul_apply (n := ∞) (by simp) hπ_gz _)).trans ?_
  exact (congrArg _ (mfderiv_ofProd_congr B V
    ((ofProd (diagonalKleinTwist B)).symm_apply_apply (x, y)))).symm

/-- Orbit-independent descent of a deck-equivariant Euclidean vector field to a tangent-bundle
section on `DiagonalKleinBottle B`, constructed via `TauCeti.MulAction.orbitRelQuotientRec`. -/
def diagDescendVectorField (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (V : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
    (hV : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      V (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) =
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) (V (x, y)).1, (V (x, y)).2)) :
    Π q : DiagonalKleinBottle B,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) q :=
  TauCeti.MulAction.orbitRelQuotientRec
    (G := KleinDeckGroup (diagonalKleinTwist B)) (X := KleinCover (diagonalKleinTwist B))
    (V := TangentSpace (kleinModel k₁ k₂))
    (diagCoverTangentPush B V) (diagCoverTangentPush_smul_heq B hV)
@[simp, grind =] theorem diagDescendVectorField_diagQuotientMk
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (V : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
    (hV : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      V (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) =
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) (V (x, y)).1, (V (x, y)).2))
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    diagDescendVectorField B V hV (diagQuotientMk B p) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
        𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) (diagQuotientMk B) p (V p) := by
  unfold diagDescendVectorField; rw [diagQuotientMk_eq_orbitMk]
  exact (TauCeti.MulAction.orbitRelQuotientRec_mk
    (t := diagCoverTangentPush B V) (ht := diagCoverTangentPush_smul_heq B hV)
    (ofProd (diagonalKleinTwist B) p)).trans (diagCoverTangentPush_ofProd B V p)

/-- Pulling back `diagDescendVectorField B V hV` along `diagQuotientMk B` recovers `V`. -/
@[simp, grind =] theorem mpullback_diagDescendVectorField (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (V : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
    (hV : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      V (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) =
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) (V (x, y)).1, (V (x, y)).2)) :
    VectorField.mpullback
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (diagQuotientMk B) (diagDescendVectorField B V hV) = V := by
  ext p : 1; rw [VectorField.mpullback_apply, diagDescendVectorField_diagQuotientMk]
  exact ((isLocalDiffeomorph_diagQuotientMk B ∞ p).isInvertible_mfderiv
    (by simp)).inverse_apply_self (V p)
/-- The descended vector field vanishes at `diagQuotientMk B p` iff `V p = 0`. -/
@[grind =] theorem diagDescendVectorField_diagQuotientMk_eq_zero_iff
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (V : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
    (hV : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      V (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) =
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) (V (x, y)).1, (V (x, y)).2))
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    diagDescendVectorField B V hV (diagQuotientMk B p) = 0 ↔ V p = 0 := by
  rw [diagDescendVectorField_diagQuotientMk]
  exact map_eq_zero_iff _
    ((isLocalDiffeomorph_diagQuotientMk B ∞ p).isInvertible_mfderiv (by simp)).injective

/-- `diagDescendVectorField B V hV` is $C^\infty$ on `DiagonalKleinBottle B` if and only if
`ContDiff ℝ ∞ V`. -/
theorem contMDiff_diagDescendVectorField_iff (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {V : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)}
    (hV : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      V (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
        y + intVec b) =
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) (V (x, y)).1, (V (x, y)).2)) :
    ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))).tangent ∞
      (fun q ↦ (diagDescendVectorField B V hV q :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
          (DiagonalKleinBottle B))) ↔ ContDiff ℝ ∞ V := by
  refine ⟨fun hW ↦ ?_, fun hVd ↦ ?_⟩
  · have hp := hW.mpullback_vectorField (contMDiff_diagQuotientMk B ∞)
      (fun p ↦ (isLocalDiffeomorph_diagQuotientMk B ∞ p).isInvertible_mfderiv (by simp)) (by simp)
    rw [mpullback_diagDescendVectorField] at hp
    exact (contMDiff_vectorSpace_iff_contDiff (V := V)).mp hp
  · let _ : IsManifold (kleinModel k₁ k₂) ∞
        (MulAction.orbitRel.Quotient (KleinDeckGroup (diagonalKleinTwist B))
          (KleinCover (diagonalKleinTwist B))) := inferInstance
    change ContMDiff (kleinModel k₁ k₂) (kleinModel k₁ k₂).tangent ∞
      (fun q : MulAction.orbitRel.Quotient (KleinDeckGroup (diagonalKleinTwist B))
          (KleinCover (diagonalKleinTwist B)) ↦
        TotalSpace.mk' (EucProd k₁ k₂) q
          (TauCeti.MulAction.orbitRelQuotientRec
            (G := KleinDeckGroup (diagonalKleinTwist B))
            (X := KleinCover (diagonalKleinTwist B)) (V := TangentSpace (kleinModel k₁ k₂))
            (diagCoverTangentPush B V) (diagCoverTangentPush_smul_heq B hV) q))
    refine (TauCeti.contMDiff_section_orbitRelQuotientRec_iff (n := ∞) (m := ∞) le_rfl).mpr ?_
    have hsE : ContMDiff (kleinModel k₁ k₂) (kleinModel k₁ k₂).tangent ∞
        (fun p : EucProd k₁ k₂ ↦
          (TotalSpace.mk' (EucProd k₁ k₂) p (V p : TangentSpace (kleinModel k₁ k₂) p) :
            TangentBundle (kleinModel k₁ k₂) (EucProd k₁ k₂))) :=
      (contMDiff_vectorSpace_iff_contDiff (V := V)).mpr hVd
    have htm := (ContMDiff.contMDiff_tangentMap
      (contMDiff_quotientMk (diagonalKleinTwist B) ∞) le_rfl).comp
      (hsE.comp (contMDiff_ofProd_symm (diagonalKleinTwist B) ∞))
    refine htm.congr fun z ↦ ?_
    obtain ⟨p, rfl⟩ := (ofProd (diagonalKleinTwist B)).surjective z
    simp only [Function.comp_apply, Equiv.symm_apply_apply, tangentMap, diagCoverTangentPush_ofProd]
    exact TotalSpace.ext (quotientMk_def (diagonalKleinTwist B) p).symm HEq.rfl

end VectorFieldDescent

/-! ### Separable vector field ansatz, linear combinations, and winding flows -/

section VectorAnsatz
variable {k₁ k₂ : ℕ}

/-- Toroidal $X$-component of the lifted separable vector field ansatz on
$\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$, whose $i$-th coordinate is
$(T_{i,1}(y) f_{i,i}(x_i) - T_{i,2}(y) f_{i,i}(1 - x_i))
  \prod_{j \ne i} (T_{j,1}(y) f_{i,j}(x_j) + T_{j,2}(y) f_{i,j}(1 - x_j))$. -/
def vectorAnsatzX (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    EuclideanSpace ℝ (Fin k₁) :=
  WithLp.toLp 2 fun i ↦
    (T₁ i p.2 * f i i (p.1 i) - T₂ i p.2 * f i i (1 - p.1 i)) *
      ∏ j ∈ Finset.univ.erase i, (T₁ j p.2 * f i j (p.1 j) + T₂ j p.2 * f i j (1 - p.1 j))
theorem vectorAnsatzX_def (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    vectorAnsatzX T₁ T₂ f p =
      WithLp.toLp 2 fun i ↦
        (T₁ i p.2 * f i i (p.1 i) - T₂ i p.2 * f i i (1 - p.1 i)) *
          ∏ j ∈ Finset.univ.erase i,
            (T₁ j p.2 * f i j (p.1 j) + T₂ j p.2 * f i j (1 - p.1 j)) := by rfl
@[simp, grind =] theorem vectorAnsatzX_apply (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
    (i : Fin k₁) :
    vectorAnsatzX T₁ T₂ f p i =
      (T₁ i p.2 * f i i (p.1 i) - T₂ i p.2 * f i i (1 - p.1 i)) *
        ∏ j ∈ Finset.univ.erase i,
          (T₁ j p.2 * f i j (p.1 j) + T₂ j p.2 * f i j (1 - p.1 j)) := by rfl

/-- Klein $Y$-component of the lifted separable vector field ansatz on
$\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$, whose $i$-th coordinate is
$\prod_{j=1}^{k_1} (T_{j,1}(y) g_{i,j}(x_j) + T_{j,2}(y) g_{i,j}(1 - x_j))$. -/
def vectorAnsatzY (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    EuclideanSpace ℝ (Fin k₂) :=
  WithLp.toLp 2 fun i ↦
    ∏ j : Fin k₁, (T₁ j p.2 * g i j (p.1 j) + T₂ j p.2 * g i j (1 - p.1 j))
theorem vectorAnsatzY_def (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    vectorAnsatzY T₁ T₂ g p =
      WithLp.toLp 2 fun i ↦
        ∏ j : Fin k₁, (T₁ j p.2 * g i j (p.1 j) + T₂ j p.2 * g i j (1 - p.1 j)) := by rfl
@[simp, grind =] theorem vectorAnsatzY_apply (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
    (i : Fin k₂) :
    vectorAnsatzY T₁ T₂ g p i =
      ∏ j : Fin k₁, (T₁ j p.2 * g i j (p.1 j) + T₂ j p.2 * g i j (1 - p.1 j)) := by rfl

/-- Each Klein coordinate `vectorAnsatzY T₁ T₂ g p i` equals `scalarAnsatzLift T₁ T₂ (g i) p`. -/
theorem vectorAnsatzY_apply_eq_scalarAnsatzLift (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
    (i : Fin k₂) : vectorAnsatzY T₁ T₂ g p i = scalarAnsatzLift T₁ T₂ (g i) p := by rfl

/-- Full lifted separable vector field ansatz `(vectorAnsatzX T₁ T₂ f p, vectorAnsatzY T₁ T₂ g p)`
on $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2}$. -/
def vectorAnsatzLift (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (g : Fin k₂ → Fin k₁ → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) :=
  (vectorAnsatzX T₁ T₂ f p, vectorAnsatzY T₁ T₂ g p)
theorem vectorAnsatzLift_def (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (g : Fin k₂ → Fin k₁ → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    vectorAnsatzLift T₁ T₂ f g p = (vectorAnsatzX T₁ T₂ f p, vectorAnsatzY T₁ T₂ g p) := by rfl
@[simp, grind =] theorem vectorAnsatzLift_fst (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (g : Fin k₂ → Fin k₁ → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    (vectorAnsatzLift T₁ T₂ f g p).1 = vectorAnsatzX T₁ T₂ f p := by rfl
@[simp, grind =] theorem vectorAnsatzLift_snd (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (g : Fin k₂ → Fin k₁ → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    (vectorAnsatzLift T₁ T₂ f g p).2 = vectorAnsatzY T₁ T₂ g p := by rfl

/-- Canonical lifted separable vector field ansatz using `(switchingEven B, switchingOdd B)`. -/
def canonicalVectorAnsatzLift (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (g : Fin k₂ → Fin k₁ → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) :=
  vectorAnsatzLift (switchingEven B) (switchingOdd B) f g p
theorem canonicalVectorAnsatzLift_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (g : Fin k₂ → Fin k₁ → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    canonicalVectorAnsatzLift B f g p =
      vectorAnsatzLift (switchingEven B) (switchingOdd B) f g p := by rfl

/-- Twisted toroidal equivariance of `vectorAnsatzX`:
$X((-1)^{B \cdot b} \odot x + a, y + b) = (-1)^{B \cdot b} \odot X(x, y)$ whenever
`IsSwitchingPair B T₁ T₂` and every `f i j` is $1$-periodic. -/
theorem vectorAnsatzX_deck_equivariant {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → Fin k₁ → ℝ → ℝ} (hf : ∀ i j, Function.Periodic (f i j) 1)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    vectorAnsatzX T₁ T₂ f
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
      glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b))
        (vectorAnsatzX T₁ T₂ f (x, y)) := by
  ext i; rw [vectorAnsatzX_apply, glIntAction_diagonalKleinTwist_apply_ite, vectorAnsatzX_apply,
    switching_combo_sub_deck hT (hf i i) i a b x y]
  have hprod :
      (∏ j ∈ Finset.univ.erase i,
        (T₁ j (y + intVec b) *
            f i j ((glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a) j) +
          T₂ j (y + intVec b) *
            f i j (1 -
              (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a) j))) =
      ∏ j ∈ Finset.univ.erase i, (T₁ j y * f i j (x j) + T₂ j y * f i j (1 - x j)) :=
    Finset.prod_congr rfl fun j _ ↦ switching_combo_add_deck hT (hf i j) j a b x y
  rw [hprod]; split_ifs <;> ring

/-- Klein-coordinate deck invariance of `vectorAnsatzY`:
$Y((-1)^{B \cdot b} \odot x + a, y + b) = Y(x, y)$ whenever `IsSwitchingPair B T₁ T₂` and every
`g i j` is $1$-periodic. -/
theorem vectorAnsatzY_deck_invariant {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {g : Fin k₂ → Fin k₁ → ℝ → ℝ} (hg : ∀ i j, Function.Periodic (g i j) 1)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    vectorAnsatzY T₁ T₂ g
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
      vectorAnsatzY T₁ T₂ g (x, y) := by
  ext i; rw [vectorAnsatzY_apply_eq_scalarAnsatzLift, vectorAnsatzY_apply_eq_scalarAnsatzLift]
  exact scalarAnsatzLift_deck_invariant hT (hg i) a b x y

/-- Full deck-equivariance of `vectorAnsatzLift T₁ T₂ f g` under
$\mathbb{Z}^{k_1} \rtimes_{\varphi_B} \mathbb{Z}^{k_2}$. -/
theorem vectorAnsatzLift_deck_equivariant {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → Fin k₁ → ℝ → ℝ} (hf : ∀ i j, Function.Periodic (f i j) 1)
    {g : Fin k₂ → Fin k₁ → ℝ → ℝ} (hg : ∀ i j, Function.Periodic (g i j) 1)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    vectorAnsatzLift T₁ T₂ f g
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
      (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b))
        (vectorAnsatzLift T₁ T₂ f g (x, y)).1, (vectorAnsatzLift T₁ T₂ f g (x, y)).2) :=
  Prod.ext (vectorAnsatzX_deck_equivariant hT hf a b x y)
    (vectorAnsatzY_deck_invariant hT hg a b x y)

/-- Smoothness (`ContDiff ℝ ∞`) of `vectorAnsatzX T₁ T₂ f` when `IsSwitchingPair B T₁ T₂` and
every `f i j` is smooth. -/
theorem contDiff_vectorAnsatzX {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → Fin k₁ → ℝ → ℝ} (hf : ∀ i j, ContDiff ℝ ∞ (f i j)) :
    ContDiff ℝ ∞ (vectorAnsatzX T₁ T₂ f) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  rw [funext fun p ↦ vectorAnsatzX_apply T₁ T₂ f p i]
  have hlead : ContDiff ℝ ∞
      (fun p : EucProd k₁ k₂ ↦ T₁ i p.2 * f i i (p.1 i) - T₂ i p.2 * f i i (1 - p.1 i)) := by
    have hT₁ : ContDiff ℝ ∞ (fun p : EucProd k₁ k₂ ↦ T₁ i p.2) :=
      (hT.contDiff_fst i).comp contDiff_snd
    have hT₂ : ContDiff ℝ ∞ (fun p : EucProd k₁ k₂ ↦ T₂ i p.2) :=
      (hT.contDiff_snd i).comp contDiff_snd
    have hx : ContDiff ℝ ∞ (fun p : EucProd k₁ k₂ ↦ p.1 i) := by fun_prop
    exact (hT₁.mul ((hf i i).comp hx)).sub (hT₂.mul ((hf i i).comp (contDiff_const.sub hx)))
  refine hlead.mul (contDiff_prod fun j _ ↦ ?_)
  have hT₁ : ContDiff ℝ ∞ (T₁ j ∘ Prod.snd : EucProd k₁ k₂ → ℝ) :=
    (hT.contDiff_fst j).comp contDiff_snd
  have hT₂ : ContDiff ℝ ∞ (T₂ j ∘ Prod.snd : EucProd k₁ k₂ → ℝ) :=
    (hT.contDiff_snd j).comp contDiff_snd
  have hx : ContDiff ℝ ∞ (fun p : EucProd k₁ k₂ ↦ p.1 j) := by fun_prop
  exact (hT₁.mul ((hf i j).comp hx)).add (hT₂.mul ((hf i j).comp (contDiff_const.sub hx)))

/-- Smoothness (`ContDiff ℝ ∞`) of `vectorAnsatzY T₁ T₂ g` when `IsSwitchingPair B T₁ T₂` and
every `g i j` is smooth. -/
theorem contDiff_vectorAnsatzY {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {g : Fin k₂ → Fin k₁ → ℝ → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) :
    ContDiff ℝ ∞ (vectorAnsatzY T₁ T₂ g) :=
  contDiff_piLp' 2 fun i ↦ contDiff_scalarAnsatzLift hT (hg i)

/-- Smoothness (`ContDiff ℝ ∞`) of `vectorAnsatzLift T₁ T₂ f g` when `IsSwitchingPair B T₁ T₂` and
every `f i j` and `g i j` is smooth. -/
theorem contDiff_vectorAnsatzLift {B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)}
    {T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ} (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → Fin k₁ → ℝ → ℝ} (hf : ∀ i j, ContDiff ℝ ∞ (f i j))
    {g : Fin k₂ → Fin k₁ → ℝ → ℝ} (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) :
    ContDiff ℝ ∞ (vectorAnsatzLift T₁ T₂ f g) :=
  (contDiff_vectorAnsatzX hT hf).prodMk (contDiff_vectorAnsatzY hT hg)

/-- Separable tangent-bundle vector field on `DiagonalKleinBottle B` descended from
`vectorAnsatzLift T₁ T₂ f g` for any switching pair `hT : IsSwitchingPair B T₁ T₂` and
$1$-periodic families `f` and `g`. -/
def vectorAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (hf : ∀ i j, Function.Periodic (f i j) 1)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (hg : ∀ i j, Function.Periodic (g i j) 1) :
    Π q : DiagonalKleinBottle B,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) q :=
  diagDescendVectorField B (vectorAnsatzLift T₁ T₂ f g) (vectorAnsatzLift_deck_equivariant hT hf hg)
theorem vectorAnsatz_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (hf : ∀ i j, Function.Periodic (f i j) 1)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (hg : ∀ i j, Function.Periodic (g i j) 1) :
    vectorAnsatz B T₁ T₂ hT f hf g hg =
      diagDescendVectorField B (vectorAnsatzLift T₁ T₂ f g)
        (vectorAnsatzLift_deck_equivariant hT hf hg) := by rfl
@[simp, grind =] theorem vectorAnsatz_diagQuotientMk (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (hf : ∀ i j, Function.Periodic (f i j) 1)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (hg : ∀ i j, Function.Periodic (g i j) 1)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    vectorAnsatz B T₁ T₂ hT f hf g hg (diagQuotientMk B p) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
        𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
        (diagQuotientMk B) p (vectorAnsatzLift T₁ T₂ f g p) := by
  rw [vectorAnsatz_def, diagDescendVectorField_diagQuotientMk]
/-- Pulling back `vectorAnsatz B T₁ T₂ hT f hf g hg` along `diagQuotientMk B` recovers
`vectorAnsatzLift T₁ T₂ f g`. -/
@[simp, grind =] theorem mpullback_vectorAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (hf : ∀ i j, Function.Periodic (f i j) 1)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (hg : ∀ i j, Function.Periodic (g i j) 1) :
    VectorField.mpullback
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (diagQuotientMk B) (vectorAnsatz B T₁ T₂ hT f hf g hg) = vectorAnsatzLift T₁ T₂ f g := by
  rw [vectorAnsatz_def, mpullback_diagDescendVectorField]

/-- Smoothness (`ContMDiff ... ∞`) of `vectorAnsatz B T₁ T₂ hT f hf g hg` as a section of
`TangentBundle` over `DiagonalKleinBottle B` whenever all `f i j` and `g i j` are smooth. -/
theorem contMDiff_vectorAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (T₁ T₂ : Fin k₁ → EuclideanSpace ℝ (Fin k₂) → ℝ) (hT : IsSwitchingPair B T₁ T₂)
    {f : Fin k₁ → Fin k₁ → ℝ → ℝ} (hf : ∀ i j, Function.Periodic (f i j) 1)
    (hfd : ∀ i j, ContDiff ℝ ∞ (f i j))
    {g : Fin k₂ → Fin k₁ → ℝ → ℝ} (hg : ∀ i j, Function.Periodic (g i j) 1)
    (hgd : ∀ i j, ContDiff ℝ ∞ (g i j)) :
    ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))).tangent ∞
      (fun q ↦ (vectorAnsatz B T₁ T₂ hT f hf g hg q :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
          (DiagonalKleinBottle B))) := by
  rw [vectorAnsatz_def, contMDiff_diagDescendVectorField_iff]
  exact contDiff_vectorAnsatzLift hT hfd hgd

/-- Canonical separable tangent-bundle vector field on `DiagonalKleinBottle B` constructed
unconditionally from `(switchingEven B, switchingOdd B)`. -/
def canonicalVectorAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (hf : ∀ i j, Function.Periodic (f i j) 1)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (hg : ∀ i j, Function.Periodic (g i j) 1) :
    Π q : DiagonalKleinBottle B,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) q :=
  vectorAnsatz B (switchingEven B) (switchingOdd B)
    (isSwitchingPair_switchingEven_switchingOdd B) f hf g hg
theorem canonicalVectorAnsatz_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (hf : ∀ i j, Function.Periodic (f i j) 1)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (hg : ∀ i j, Function.Periodic (g i j) 1) :
    canonicalVectorAnsatz B f hf g hg =
      vectorAnsatz B (switchingEven B) (switchingOdd B)
        (isSwitchingPair_switchingEven_switchingOdd B) f hf g hg := by rfl
@[simp, grind =] theorem canonicalVectorAnsatz_diagQuotientMk
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (f : Fin k₁ → Fin k₁ → ℝ → ℝ)
    (hf : ∀ i j, Function.Periodic (f i j) 1) (g : Fin k₂ → Fin k₁ → ℝ → ℝ)
    (hg : ∀ i j, Function.Periodic (g i j) 1)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    canonicalVectorAnsatz B f hf g hg (diagQuotientMk B p) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
        𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
        (diagQuotientMk B) p (canonicalVectorAnsatzLift B f g p) := by
  rw [canonicalVectorAnsatz_def, vectorAnsatz_diagQuotientMk, canonicalVectorAnsatzLift_def]
@[simp, grind =] theorem mpullback_canonicalVectorAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (f : Fin k₁ → Fin k₁ → ℝ → ℝ) (hf : ∀ i j, Function.Periodic (f i j) 1)
    (g : Fin k₂ → Fin k₁ → ℝ → ℝ) (hg : ∀ i j, Function.Periodic (g i j) 1) :
    VectorField.mpullback
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (diagQuotientMk B) (canonicalVectorAnsatz B f hf g hg) = canonicalVectorAnsatzLift B f g := by
  ext p : 1
  have h := congrFun (mpullback_vectorAnsatz B (switchingEven B) (switchingOdd B)
    (isSwitchingPair_switchingEven_switchingOdd B) f hf g hg) p
  rw [canonicalVectorAnsatz_def]; exact h.trans (canonicalVectorAnsatzLift_def B f g p).symm

/-- Smoothness (`ContMDiff ... ∞`) of `canonicalVectorAnsatz B f hf g hg` on
`DiagonalKleinBottle B` whenever all `f i j` and `g i j` are smooth. -/
theorem contMDiff_canonicalVectorAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {f : Fin k₁ → Fin k₁ → ℝ → ℝ} (hf : ∀ i j, Function.Periodic (f i j) 1)
    (hfd : ∀ i j, ContDiff ℝ ∞ (f i j))
    {g : Fin k₂ → Fin k₁ → ℝ → ℝ} (hg : ∀ i j, Function.Periodic (g i j) 1)
    (hgd : ∀ i j, ContDiff ℝ ∞ (g i j)) :
    ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))).tangent ∞
      (fun q ↦ (canonicalVectorAnsatz B f hf g hg q :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
          (DiagonalKleinBottle B))) :=
  contMDiff_vectorAnsatz B (switchingEven B) (switchingOdd B)
    (isSwitchingPair_switchingEven_switchingOdd B) hf hfd hg hgd

/-- Closure of smooth tangent-bundle vector fields on `DiagonalKleinBottle B` under finite real
linear combinations. -/
theorem contMDiff_linearCombination_vectorField {ι : Type*}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (s : Finset ι) (c : ι → ℝ)
    {W : ι → Π q : DiagonalKleinBottle B,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) q}
    (hW : ∀ l ∈ s, ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))).tangent ∞
      (fun q ↦ (W l q :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
          (DiagonalKleinBottle B)))) :
    ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))).tangent ∞
      (T% (fun q : DiagonalKleinBottle B ↦ ∑ l ∈ s, c l • W l q)) :=
  ContMDiff.sum_section fun l hl ↦ (hW l hl).const_smul_section

/-- Any finite real linear combination of smooth separable `canonicalVectorAnsatz` fields is a
smooth vector field on `DiagonalKleinBottle B`. -/
theorem contMDiff_sum_smul_canonicalVectorAnsatz {ι : Type*}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (s : Finset ι) (c : ι → ℝ)
    {f : ι → Fin k₁ → Fin k₁ → ℝ → ℝ} (hf : ∀ l i j, Function.Periodic (f l i j) 1)
    (hfd : ∀ l i j, ContDiff ℝ ∞ (f l i j))
    {g : ι → Fin k₂ → Fin k₁ → ℝ → ℝ} (hg : ∀ l i j, Function.Periodic (g l i j) 1)
    (hgd : ∀ l i j, ContDiff ℝ ∞ (g l i j)) :
    ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))).tangent ∞
      (T% (fun q : DiagonalKleinBottle B ↦
        ∑ l ∈ s, c l • canonicalVectorAnsatz B (f l) (hf l) (g l) (hg l) q)) :=
  contMDiff_linearCombination_vectorField B s c fun l _ ↦
    contMDiff_canonicalVectorAnsatz B (hf l) (hfd l) (hg l) (hgd l)

/-- Explicit unit-factor canonical separable vector field on `DiagonalKleinBottle B`, instantiating
`canonicalVectorAnsatz` with constant $1$-periodic functions $f_{i,j} \equiv 1$ and
$g_{i,j} \equiv 1$. -/
def canonicalUnitVectorAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Π q : DiagonalKleinBottle B,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) q :=
  canonicalVectorAnsatz B
    (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl : ∀ _ _, Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) 1)
    (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl : ∀ _ _, Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) 1)
theorem canonicalUnitVectorAnsatz_def (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    canonicalUnitVectorAnsatz B =
      canonicalVectorAnsatz B
        (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl : ∀ _ _, Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) 1)
        (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl : ∀ _ _, Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) 1) := by
  rfl
/-- `canonicalUnitVectorAnsatz B` is $C^\infty$ on `DiagonalKleinBottle B` for every
`B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)`. -/
theorem contMDiff_canonicalUnitVectorAnsatz (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))).tangent ∞
      (fun q ↦ (canonicalUnitVectorAnsatz B q :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
          (DiagonalKleinBottle B))) := by
  rw [canonicalUnitVectorAnsatz_def]
  exact contMDiff_canonicalVectorAnsatz B _ (fun _ _ ↦ contDiff_const) _ (fun _ _ ↦ contDiff_const)

/-- Whenever `1 ≤ k₁ + k₂` (positive manifold dimension), `canonicalUnitVectorAnsatz B` is a
nowhere-vanishing smooth vector field on `DiagonalKleinBottle B`. -/
theorem canonicalUnitVectorAnsatz_ne_zero (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (hdim : 1 ≤ k₁ + k₂) (q : DiagonalKleinBottle B) : canonicalUnitVectorAnsatz B q ≠ 0 := by
  obtain ⟨p, rfl⟩ := diagQuotientMk_surjective B q
  have hdef : canonicalUnitVectorAnsatz B (diagQuotientMk B p) =
      diagDescendVectorField B
        (vectorAnsatzLift (switchingEven B) (switchingOdd B) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1))
        (vectorAnsatzLift_deck_equivariant (isSwitchingPair_switchingEven_switchingOdd B)
          (fun _ _ _ ↦ rfl : ∀ _ _, Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) 1)
          (fun _ _ _ ↦ rfl : ∀ _ _, Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) 1))
        (diagQuotientMk B p) := rfl
  rw [hdef, Ne, diagDescendVectorField_diagQuotientMk_eq_zero_iff]; intro h0
  rcases Nat.eq_zero_or_pos k₂ with hk₂ | hk₂
  · subst hk₂; have hk₁ : 0 < k₁ := by omega
    have hy0 : p.2 = 0 := Subsingleton.elim p.2 0
    have hX : (vectorAnsatzLift (switchingEven B) (switchingOdd B)
        (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) p).1 ⟨0, hk₁⟩ = 1 := by simp [hy0]
    have hX0 : (vectorAnsatzLift (switchingEven B) (switchingOdd B)
        (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) p).1 ⟨0, hk₁⟩ = 0 := by rw [h0]; rfl
    linarith
  · have hY : (vectorAnsatzLift (switchingEven B) (switchingOdd B)
        (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) p).2 ⟨0, hk₂⟩ = 1 := by simp
    have hY0 : (vectorAnsatzLift (switchingEven B) (switchingOdd B)
        (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) p).2 ⟨0, hk₂⟩ = 0 := by rw [h0]; rfl
    linarith
end VectorAnsatz

/-! ### Concrete two-mode Fourier vector field on the standard Klein bottle -/

section Fig5VectorField

/-- Printed toroidal $x$-component of the concrete Fourier vector field on $\mathbb{K}(1, 1, (1))$:
$u(x, y) = \cos(2\pi x)\cos(\pi y) + \sin(2\pi x)\sin(2\pi y)$. -/
def fig5PrintedU (x y : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * x) * Real.cos (Real.pi * y) +
    Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)
theorem fig5PrintedU_def (x y : ℝ) :
    fig5PrintedU x y =
      Real.cos (2 * Real.pi * x) * Real.cos (Real.pi * y) +
        Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) := by rfl

/-- Printed Klein $y$-component of the concrete Fourier vector field on $\mathbb{K}(1, 1, (1))$:
$v(x, y) = \sin(2\pi x)\sin(\pi y) + \cos(2\pi x)\cos(2\pi y)$. -/
def fig5PrintedV (x y : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) * Real.sin (Real.pi * y) +
    Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)
theorem fig5PrintedV_def (x y : ℝ) :
    fig5PrintedV x y =
      Real.sin (2 * Real.pi * x) * Real.sin (Real.pi * y) +
        Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) := by rfl

/-- `fig5PrintedU` satisfies the twisted toroidal $X$-component equivariance law
$u((-1)^b x + a, y + b) = (-1)^b u(x, y)$ for all $a, b \in \mathbb{Z}$ and
$x, y \in \mathbb{R}$. -/
theorem fig5PrintedU_equivariant (a b : ℤ) (x y : ℝ) :
    fig5PrintedU ((-1 : ℝ) ^ b * x + (a : ℝ)) (y + (b : ℝ)) =
      (-1 : ℝ) ^ b * fig5PrintedU x y := by
  rw [fig5PrintedU_def, fig5PrintedU_def,
    show 2 * Real.pi * ((-1 : ℝ) ^ b * x + (a : ℝ)) =
      (-1 : ℝ) ^ b * (2 * Real.pi * x) + (a : ℝ) * (2 * Real.pi) by ring,
    show Real.pi * (y + (b : ℝ)) = Real.pi * y + (b : ℝ) * Real.pi by ring,
    show 2 * Real.pi * (y + (b : ℝ)) = 2 * Real.pi * y + (b : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, cos_neg_one_zpow_mul, Real.sin_add_int_mul_two_pi,
    sin_neg_one_zpow_mul, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_two_pi]; ring

/-- `fig5PrintedV` satisfies the scalar $Y$-component deck-invariance law
$v((-1)^b x + a, y + b) = v(x, y)$ for all $a, b \in \mathbb{Z}$ and $x, y \in \mathbb{R}$. -/
theorem fig5PrintedV_invariant (a b : ℤ) (x y : ℝ) :
    fig5PrintedV ((-1 : ℝ) ^ b * x + (a : ℝ)) (y + (b : ℝ)) = fig5PrintedV x y := by
  have hsq : (-1 : ℝ) ^ b * (-1 : ℝ) ^ b = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]; exact (even_two_mul b).neg_one_zpow
  rw [fig5PrintedV_def, fig5PrintedV_def,
    show 2 * Real.pi * ((-1 : ℝ) ^ b * x + (a : ℝ)) =
      (-1 : ℝ) ^ b * (2 * Real.pi * x) + (a : ℝ) * (2 * Real.pi) by ring,
    show Real.pi * (y + (b : ℝ)) = Real.pi * y + (b : ℝ) * Real.pi by ring,
    show 2 * Real.pi * (y + (b : ℝ)) = 2 * Real.pi * y + (b : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, sin_neg_one_zpow_mul, Real.cos_add_int_mul_two_pi,
    cos_neg_one_zpow_mul, Real.sin_add_int_mul_pi, Real.cos_add_int_mul_two_pi]
  calc
    ((-1 : ℝ) ^ b * Real.sin (2 * Real.pi * x)) * ((-1 : ℝ) ^ b * Real.sin (Real.pi * y)) +
        Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)
      = ((-1 : ℝ) ^ b * (-1 : ℝ) ^ b) *
          (Real.sin (2 * Real.pi * x) * Real.sin (Real.pi * y)) +
        Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) := by ring
    _ = Real.sin (2 * Real.pi * x) * Real.sin (Real.pi * y) +
        Real.cos (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) := by rw [hsq, one_mul]

/-- Decomposition of `fig5PrintedV` as a sum of an odd-$\zeta$ scalar Fourier mode
(`zeta = 1`, `phi = -π / 2`) and an even-$\zeta$ scalar Fourier mode (`zeta = 2`, `phi = 0`). -/
theorem fig5PrintedV_eq_add_scalarModes
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fig5PrintedV (p.1 0) (p.2 0) =
      stdKleinScalarModeOdd 1 1 (-Real.pi / 2) p + stdKleinScalarModeEven 1 2 0 p := by
  rw [fig5PrintedV_def, stdKleinScalarModeOdd_def, stdKleinScalarModeEven_def,
    show Real.pi * ((1 : ℤ) : ℝ) * p.2 0 + -Real.pi / 2 = Real.pi * p.2 0 - Real.pi / 2 by
      push_cast; ring,
    show Real.pi * ((2 : ℤ) : ℝ) * p.2 0 + 0 = 2 * Real.pi * p.2 0 by push_cast; ring,
    Real.cos_sub_pi_div_two]; simp only [Nat.cast_one, mul_one]

@[simp, grind =] theorem fig5PrintedU_zero_zero : fig5PrintedU 0 0 = 1 := by simp [fig5PrintedU_def]
@[simp, grind =] theorem fig5PrintedV_zero_zero : fig5PrintedV 0 0 = 1 := by simp [fig5PrintedV_def]
/-- Value `fig5PrintedU (1 / 4) 0 = 0` at the quarter-period toroidal point. -/
@[grind =] theorem fig5PrintedU_quarter_zero : fig5PrintedU (1 / 4) 0 = 0 := by
  rw [fig5PrintedU_def, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]; simp
/-- Value `fig5PrintedV (1 / 4) 0 = 0` at the quarter-period toroidal point. -/
@[grind =] theorem fig5PrintedV_quarter_zero : fig5PrintedV (1 / 4) 0 = 0 := by
  rw [fig5PrintedV_def, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]; simp

/-- Euclidean lift of `(fig5PrintedU, fig5PrintedV)` on $\mathbb{R}^1 \times \mathbb{R}^1$. -/
def fig5VectorFieldLift (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 (fun _ ↦ fig5PrintedU (p.1 0) (p.2 0)),
    WithLp.toLp 2 (fun _ ↦ fig5PrintedV (p.1 0) (p.2 0)))
theorem fig5VectorFieldLift_def (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fig5VectorFieldLift p =
      (WithLp.toLp 2 (fun _ ↦ fig5PrintedU (p.1 0) (p.2 0)),
        WithLp.toLp 2 (fun _ ↦ fig5PrintedV (p.1 0) (p.2 0))) := by rfl
@[simp, grind =] theorem fig5VectorFieldLift_fst_apply
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (fig5VectorFieldLift p).1 i = fig5PrintedU (p.1 0) (p.2 0) := by rfl
@[simp, grind =] theorem fig5VectorFieldLift_snd_apply
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (fig5VectorFieldLift p).2 i = fig5PrintedV (p.1 0) (p.2 0) := by rfl

/-- Full Klein deck-equivariance of `fig5VectorFieldLift` on $\mathbb{K}(1, 1, (1))$ for all
`a, b : Fin 1 → ℤ` and `x, y : EuclideanSpace ℝ (Fin 1)`. -/
theorem fig5VectorFieldLift_deck_equivariant (a b : Fin 1 → ℤ) (x y : EuclideanSpace ℝ (Fin 1)) :
    fig5VectorFieldLift
        (glIntAction (diagonalKleinTwist (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
          (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
      (glIntAction (diagonalKleinTwist (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
        (Multiplicative.ofAdd b)) (fig5VectorFieldLift (x, y)).1,
        (fig5VectorFieldLift (x, y)).2) := by
  refine Prod.ext ?_ ?_
  · ext i; obtain rfl := Subsingleton.elim i 0
    change fig5PrintedU
        ((glIntAction (diagonalKleinTwist stdKleinMatrix (Multiplicative.ofAdd b)) x + intVec a) 0)
        ((y + intVec b) 0) =
      glIntAction (diagonalKleinTwist stdKleinMatrix (Multiplicative.ofAdd b))
        (fig5VectorFieldLift (x, y)).1 0
    rw [stdKlein_glIntAction_apply, fig5VectorFieldLift_fst_apply, PiLp.add_apply,
      PiLp.add_apply, stdKlein_glIntAction_apply, intVec_apply, intVec_apply]
    exact fig5PrintedU_equivariant (a 0) (b 0) (x 0) (y 0)
  · ext i; obtain rfl := Subsingleton.elim i 0
    change fig5PrintedV
        ((glIntAction (diagonalKleinTwist stdKleinMatrix (Multiplicative.ofAdd b)) x + intVec a) 0)
        ((y + intVec b) 0) = (fig5VectorFieldLift (x, y)).2 0
    rw [fig5VectorFieldLift_snd_apply, PiLp.add_apply, PiLp.add_apply,
      stdKlein_glIntAction_apply, intVec_apply, intVec_apply]
    exact fig5PrintedV_invariant (a 0) (b 0) (x 0) (y 0)

/-- Smoothness (`ContDiff ℝ ∞`) of `fig5VectorFieldLift`. -/
theorem contDiff_fig5VectorFieldLift : ContDiff ℝ ∞ fig5VectorFieldLift := by
  have hu : ContDiff ℝ ∞ (fun p : EucProd 1 1 ↦ fig5PrintedU (p.1 0) (p.2 0)) := by
    rw [show (fun p : EucProd 1 1 ↦ fig5PrintedU (p.1 0) (p.2 0)) = fun p ↦
        Real.cos (2 * Real.pi * p.1 0) * Real.cos (Real.pi * p.2 0) +
          Real.sin (2 * Real.pi * p.1 0) * Real.sin (2 * Real.pi * p.2 0) from
      funext fun p ↦ fig5PrintedU_def (p.1 0) (p.2 0)]; fun_prop
  have hv : ContDiff ℝ ∞ (fun p : EucProd 1 1 ↦ fig5PrintedV (p.1 0) (p.2 0)) := by
    rw [show (fun p : EucProd 1 1 ↦ fig5PrintedV (p.1 0) (p.2 0)) = fun p ↦
        Real.sin (2 * Real.pi * p.1 0) * Real.sin (Real.pi * p.2 0) +
          Real.cos (2 * Real.pi * p.1 0) * Real.cos (2 * Real.pi * p.2 0) from
      funext fun p ↦ fig5PrintedV_def (p.1 0) (p.2 0)]; fun_prop
  exact (contDiff_piLp' 2 fun _ ↦ hu).prodMk (contDiff_piLp' 2 fun _ ↦ hv)

/-- Smooth tangent-bundle vector field on the standard Klein bottle
`DiagonalKleinBottle (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ 1)` descended from
`fig5VectorFieldLift`. -/
def fig5VectorField :
    Π q : DiagonalKleinBottle (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) q :=
  diagDescendVectorField (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
    fig5VectorFieldLift fig5VectorFieldLift_deck_equivariant
theorem fig5VectorField_def :
    fig5VectorField =
      diagDescendVectorField (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
        fig5VectorFieldLift fig5VectorFieldLift_deck_equivariant := by rfl
@[simp, grind =] theorem fig5VectorField_diagQuotientMk
    (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    fig5VectorField
        (diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)) p) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        (diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))) p
        (fig5VectorFieldLift p) := by
  rw [fig5VectorField_def, diagDescendVectorField_diagQuotientMk]

/-- Pulling back `fig5VectorField` along `diagQuotientMk` recovers `fig5VectorFieldLift`. -/
@[simp, grind =] theorem mpullback_fig5VectorField :
    VectorField.mpullback
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)))
      fig5VectorField = fig5VectorFieldLift := by
  rw [fig5VectorField_def, mpullback_diagDescendVectorField]

/-- `fig5VectorField` is a $C^\infty$ section of `TangentBundle` over the standard Klein bottle
`DiagonalKleinBottle (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ 1)`. -/
theorem contMDiff_fig5VectorField :
    ContMDiff
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))).tangent ∞
      (fun q ↦ (fig5VectorField q :
        TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
          (DiagonalKleinBottle (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))))) := by
  rw [fig5VectorField_def, contMDiff_diagDescendVectorField_iff]; exact contDiff_fig5VectorFieldLift

/-- At the origin `(0, 0)`, `fig5VectorFieldLift` evaluates to `(1, 1)`. -/
theorem fig5VectorFieldLift_zero_zero :
    fig5VectorFieldLift (0, 0) = (WithLp.toLp 2 (fun _ ↦ 1), WithLp.toLp 2 (fun _ ↦ 1)) := by
  refine Prod.ext ?_ ?_ <;> ext i <;> simp

/-- `fig5VectorField` is non-zero at the basepoint `[0, 0]` of $\mathbb{K}(1, 1, (1))$. -/
theorem fig5VectorField_zero_ne_zero :
    fig5VectorField
      (diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2)) (0, 0)) ≠ 0 := by
  rw [fig5VectorField_def, Ne, diagDescendVectorField_diagQuotientMk_eq_zero_iff]; intro h0
  have h1 : (fig5VectorFieldLift (0, 0)).1 0 = 1 := by simp
  have h2 : (fig5VectorFieldLift (0, 0)).1 0 = 0 := by rw [h0]; rfl
  linarith

/-- `fig5VectorField` vanishes at `[1/4, 0]` on $\mathbb{K}(1, 1, (1))$, witnessing that it is a
non-constant, non-trivial smooth vector field with a genuine singular point. -/
theorem fig5VectorField_quarter_zero_eq_zero :
    fig5VectorField
      (diagQuotientMk (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ZMod 2))
        (WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ)), 0)) = 0 := by
  rw [fig5VectorField_def, diagDescendVectorField_diagQuotientMk_eq_zero_iff]; refine Prod.ext ?_ ?_
  · ext i; change fig5PrintedU (1 / 4) 0 = 0; exact fig5PrintedU_quarter_zero
  · ext i; change fig5PrintedV (1 / 4) 0 = 0; exact fig5PrintedV_quarter_zero

/-- `fig5VectorFieldLift` is non-constant on $\mathbb{R}^1 \times \mathbb{R}^1$. -/
theorem exists_ne_fig5VectorFieldLift :
    ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      fig5VectorFieldLift p₁ ≠ fig5VectorFieldLift p₂ := by
  refine ⟨(0, 0), (WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ)), 0), fun h ↦ ?_⟩
  have h1 := congrArg (fun v ↦ v.1 0) h
  change fig5PrintedU 0 0 = fig5PrintedU (1 / 4) 0 at h1
  rw [fig5PrintedU_zero_zero, fig5PrintedU_quarter_zero] at h1; norm_num at h1
end Fig5VectorField
end Papers.arxiv_2411_06215.GeneralizedKleinBottle
