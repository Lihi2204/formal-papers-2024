module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Peter Grindrod and Ka Man Yim, "Dynamical Systems On Generalised Klein Bottles",
   arXiv:2411.06215 (v2), https://arxiv.org/abs/2411.06215. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Papers.arxiv_2411_06215.ScalarFields

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Geometry.Manifold.Quotient.Section
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Pullback Equivariance and Fourier Modes of Vector Fields on Generalised Klein Bottles

This module establishes universal-cover vector-field pullback equivariance (`main.tex`, Section 3.3,
Eqs. (19)–(20)) and Appendix B torus-cover vector-field pullback, pushforward, and Fourier mode
theory on generalised Klein bottles:
* On the universal cover $\mathbb{R}^{k_1} \times \mathbb{R}^{k_2} \twoheadrightarrow
  \mathbb{K}(k_1, k_2; \varphi)$, every tangent vector field $W$ pulls back via
  `euclidPullbackVectorField` / `diagPullbackVectorField` to a semidirect deck-equivariant field
  $V = (X, Y)$ satisfying $(-1)^{B b} \odot X(x, y) = X((-1)^{B b} \odot x + a, y + b)$ and
  $Y(x, y) = Y((-1)^{B b} \odot x + a, y + b)$, giving a smooth mutual-inverse bijection with
  `diagDescendVectorField`.
* For an involutive twist $\varphi : \mathrm{Multiplicative}(\mathrm{Fin}\,k_2 \to \mathbb{Z}) \to^*
  \mathrm{GL}(k_1, \mathbb{Z})$, $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ acts on flat-torus tangent vectors
  by $A(\beta) = \varphi(\beta) \oplus I_{k_2}$, giving pullback $q^* W$, pushforward $q_* V$,
  mutual inverses, $C^\infty$ section equivalence, the Reynolds operator $\mathcal{L}$, $(X, Y)$
  block splitting, dual Fourier operator $\mathcal{L}_X^\star$, and $\mathbb{K}(1, 1, (1))$ mode
  bases and smooth pushed-forward Fourier vector fields.

## Main declarations

* `GeneralizedKleinBottle.euclidPullbackVectorField`,
  `GeneralizedKleinBottle.diagPullbackVectorField`,
  `GeneralizedKleinBottle.diagPullbackVectorField_deck_equivariant`,
  `GeneralizedKleinBottle.existsUnique_diagPullbackVectorField_eq_iff`: universal-cover pullback
  equivariance (Eqs. (19)–(20)), mutual inverse with `diagDescendVectorField`, and $C^\infty$
  regularity equivalence.
* `GeneralizedKleinBottle.IsTorusKleinEquivariantVectorField`,
  `GeneralizedKleinBottle.torusPullbackVectorField`,
  `GeneralizedKleinBottle.torusPushforwardVectorField`: $(\mathbb{Z}/2\mathbb{Z})^{k_2}$ tangent
  equivariance on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)`, pullback $q^* W$, pushforward $q_* V$, mutual
  inverses, and $C^\infty$ section equivalence.
* `GeneralizedKleinBottle.kleinVectorSymmetryOpReal`,
  `GeneralizedKleinBottle.isTorusKleinEquivariantVectorField_sumElim_iff_avg`,
  `GeneralizedKleinBottle.kleinDualVectorOpX`,
  `GeneralizedKleinBottle.kleinTorusAction_equivariantX_iff_mFourierCoeff_mem_ker`: vector symmetry
  operator $\mathcal{L}$, $(X, Y)$ block splitting, and dual Fourier operator $\mathcal{L}_X^\star$.
* `GeneralizedKleinBottle.stdKleinDualVectorOpX`, `GeneralizedKleinBottle.stdKleinDualVectorOpY`,
  `GeneralizedKleinBottle.printedStdKleinDualVectorOpX`,
  `GeneralizedKleinBottle.stdKleinXModeBasis`, `GeneralizedKleinBottle.stdKleinYModeBasis`,
  `GeneralizedKleinBottle.stdKleinFourierVectorField`: standard Klein bottle $\mathbb{K}(1, 1, (1))$
  Fourier mode spans, bases, sign-factor counterexample witnesses, and smooth pushed-forward
  two-component Fourier vector fields.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.06215v2`, Section 3.3 and Appendix B):
* Universal-cover scalar and vector-field pullback equivariance and descent bijection (`lines
  311–317, 397–401`, Eqs. (17), (19)–(20)): `diagDescendScalar_comp_diagQuotientMk`,
  `contMDiff_diagScalar_iff`, `euclidPullbackVectorField`, `diagPullbackVectorField`,
  `euclidPullbackVectorField_deck_equivariant`, `diagPullbackVectorField_deck_equivariant`,
  `diagPullbackVectorField_fst_coord`, `diagPullbackVectorField_snd_coord`,
  `diagDescendVectorField_diagPullbackVectorField`, `existsUnique_diagPullbackVectorField_eq_iff`,
  `contMDiff_diagPullbackVectorField_iff`.
* Tangent-bundle equivariance, pullback $q^*$, and pushforward $q_*$ (Eq. (43),
  `lines 688–704`): `IsTorusKleinEquivariantVectorField`, `torusPullbackVectorField`,
  `isTorusKleinEquivariantVectorField_torusPullbackVectorField`, `torusPushforwardVectorField`,
  `torusPullback_torusPushforwardVectorField`, `torusPushforward_torusPullbackVectorField`,
  `contMDiff_torusPushforwardVectorField_iff`, `contMDiff_torusPullbackVectorField_iff`.
* Vector symmetry operator $\mathcal{L}$, $(X, Y)$ block splitting, and dual Fourier operator
  $\mathcal{L}_X^\star$ (Eqs. (44), (47), `lines 706–718`): `kleinVectorSymmetryOpReal`,
  `mem_ker_kleinVectorSymmetryOpReal_iff`, `isTorusKleinEquivariantVectorField_sumElim_iff_avg`,
  `kleinDualVectorOpX`, `kleinTorusAction_equivariantX_iff_mFourierCoeff_mem_ker`,
  `kleinVectorSymmetryOpX_invKleinVectorFourierX`.
* Standard Klein bottle vector Fourier modes (Example B.1, `lines 719–745`):
  `stdKleinDualVectorOpX_apply`, `kleinDualVectorOpX_stdKlein_eq`,
  `mem_ker_stdKleinDualVectorOpX_iff`, `span_stdKleinVectorXModes_eq`,
  `span_stdKleinVectorYModes_eq`, `stdKleinXModeBasis`, `stdKleinYModeBasis`,
  `stdKleinFourierVectorField`, `pullback_stdKleinFourierVectorField`,
  `contMDiff_stdKleinFourierVectorField`, `exists_stdKleinFourierVectorFieldTorus_eq_of_mem`.

## Formalization notes

* **Sign factor $(-1)^\zeta$ in $\mathcal{L}_X^\star$ on $\mathbb{K}(1, 1)$
  (Example B.1, `main.tex`, `line 721`)**: Specializing Eq. (47)
  (`line 717`) to $k_1 = k_2 = 1$ with
  $\varphi(\beta) = (-1)^\beta$ yields
  $(\mathcal{L}_X^\star c)(\lambda, \zeta) = \frac{1}{2}\bigl(c(\lambda, \zeta) +
  (-1)^\zeta c(-\lambda, \zeta)\bigr)$ (`kleinDualVectorOpX_stdKlein_eq`), whereas `line 721` omits
  $(-1)^\zeta$ and prints $\frac{1}{2}\bigl(c(\lambda, \zeta) + c(-\lambda, \zeta)\bigr)$
  (`printedStdKleinDualVectorOpX`). The trigonometric basis on `lines 725–726` uses the true
  $(-1)^\zeta$-equipped operator (`stdKleinOddCosCoeff_mem_ker_and_printed_ne_zero`,
  `stdKleinOddSinCoeff_mem_printed_ker_and_not_equivariant`).
* **Zero-frequency sine mode and series notation (`main.tex`, `lines 719, 725–744`)**: `line 719`
  writes $c : \mathbb{Z} \to \mathbb{C}$ for $c : \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$; as
  in Appendix A, `Submodule.span` equalities hold over all $\lambda \in \mathbb{N}$ while
  `stdKleinXModeBasis` and `stdKleinYModeBasis` restrict $\sin(2\pi \lambda x)$ to $\lambda > 0$,
  and `stdKleinFourierVectorField` takes real parts of finite two-component mode sums (`lines
  735–744`, where $\sum_{\lambda \ge 0}$ extends across both parity sums) to produce smooth
  real-valued vector fields on $\mathbb{K}(1, 1, (1))$.
-/

public section
noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff Matrix
namespace Papers.arxiv_2411_06215.GeneralizedKleinBottle
/-- Model with corners on `EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)`. -/
abbrev KleinBottleModel (k₁ k₂ : ℕ) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
/-- Flat product model with corners on `UnitAddTorus (Fin k₁ ⊕ Fin k₂)`. -/
abbrev KleinTorusModel (k₁ k₂ : ℕ) := ModelWithCorners.pi fun _ : Fin k₁ ⊕ Fin k₂ ↦ 𝓘(ℝ)
private lemma mod_two_mul_self {k₂ : ℕ} (β : Multiplicative (Fin k₂ → ZMod 2)) : β * β = 1 := by
  ext j; exact CharTwo.add_self_eq_zero (Multiplicative.toAdd β j)
private lemma mod_two_inv_eq_self {k₂ : ℕ} (β : Multiplicative (Fin k₂ → ZMod 2)) : β⁻¹ = β :=
  inv_eq_of_mul_eq_one_right (mod_two_mul_self β)
private lemma card_mod_two_group (k₂ : ℕ) :
    Fintype.card (Multiplicative (Fin k₂ → ZMod 2)) = 2 ^ k₂ := by simp [Fintype.card_pi]
private lemma matrix_map_intCast_mul {ι R : Type*} [Fintype ι] [Ring R] (A B : Matrix ι ι ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by
  ext i j; simp [Matrix.mul_apply]
private lemma matrix_map_intCast_one {ι R : Type*} [DecidableEq ι] [Ring R] :
    (1 : Matrix ι ι ℤ).map (Int.cast : ℤ → R) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-! ### Universal-Cover Pullback Equivariance and Descent Bijection -/
section UniversalCoverPullback
/-- Descending the Euclidean pullback $f \circ \mathrm{diagQuotientMk}\,B$ via
`diagDescendScalar` recovers $f$. -/
@[simp, grind =] theorem diagDescendScalar_comp_diagQuotientMk
    {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (f : DiagonalKleinBottle B → ℝ)
    (hf : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)), (f ∘ diagQuotientMk B)
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
          y + intVec b) = (f ∘ diagQuotientMk B) (x, y)) :
    diagDescendScalar B (f ∘ diagQuotientMk B) hf = f := by
  funext q; obtain ⟨p, rfl⟩ := quotientMk_surjective (diagonalKleinTwist B) q
  exact diagDescendScalar_diagQuotientMk B (f ∘ diagQuotientMk B) hf p
/-- A scalar function $f : \mathbb{K}(k_1, k_2, B) \to \mathbb{R}$ is $C^\infty$ if and only if
its universal-cover pullback $f \circ \mathrm{diagQuotientMk}\,B$ is $C^\infty$. -/
theorem contMDiff_diagScalar_iff
    {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) (f : DiagonalKleinBottle B → ℝ) :
    ContMDiff (KleinBottleModel k₁ k₂) 𝓘(ℝ, ℝ) ∞ f ↔ ContDiff ℝ ∞ (f ∘ diagQuotientMk B) := by
  conv_lhs => rw [← diagDescendScalar_comp_diagQuotientMk B f
    (comp_diagQuotientMk_deck_invariant B f)]
  exact contMDiff_diagDescendScalar_iff B (comp_diagQuotientMk_deck_invariant B f)
/-- Universal-cover pullback of a tangent vector field `W` on `GeneralizedKleinBottle φ` along
`quotientMk φ`. -/
def euclidPullbackVectorField {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (W : (q : GeneralizedKleinBottle φ) → TangentSpace (KleinBottleModel k₁ k₂) q) :
    EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) :=
  VectorField.mpullback (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) (quotientMk φ) W
theorem euclidPullbackVectorField_def {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (W : (q : GeneralizedKleinBottle φ) → TangentSpace (KleinBottleModel k₁ k₂) q) :
    euclidPullbackVectorField φ W = VectorField.mpullback
      (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) (quotientMk φ) W := by rfl
/-- Universal-cover pullback of a tangent vector field `W` on `DiagonalKleinBottle B` along
`diagQuotientMk B`. -/
def diagPullbackVectorField {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q) :
    EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) :=
  VectorField.mpullback (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) (diagQuotientMk B) W
theorem diagPullbackVectorField_def {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q) :
    diagPullbackVectorField B W = VectorField.mpullback
      (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) (diagQuotientMk B) W := by rfl
private lemma diagPullbackVectorField_eq_euclidPullback {k₁ k₂ : ℕ}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q) :
    diagPullbackVectorField B W = euclidPullbackVectorField (diagonalKleinTwist B) W := by
  unfold diagPullbackVectorField euclidPullbackVectorField; rfl
/-- Applying `mfderiv` of `quotientMk φ` to `euclidPullbackVectorField φ W` recovers `W`. -/
@[simp, grind =] theorem mfderiv_quotientMk_euclidPullbackVectorField {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (W : (q : GeneralizedKleinBottle φ) → TangentSpace (KleinBottleModel k₁ k₂) q)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    mfderiv (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) (quotientMk φ) p
        (euclidPullbackVectorField φ W p) = W (quotientMk φ p) := by
  rw [euclidPullbackVectorField_def, VectorField.mpullback_apply]
  exact ((isLocalDiffeomorph_quotientMk φ ∞ p).isInvertible_mfderiv
    (by simp)).self_apply_inverse (W (quotientMk φ p))
/-- Applying `mfderiv` of `diagQuotientMk B` to `diagPullbackVectorField B W` recovers `W`. -/
@[simp, grind =] theorem mfderiv_diagQuotientMk_diagPullbackVectorField {k₁ k₂ : ℕ}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :
    mfderiv (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) (diagQuotientMk B) p
        (diagPullbackVectorField B W p) = W (diagQuotientMk B p) := by
  rw [diagPullbackVectorField_eq_euclidPullback]
  exact mfderiv_quotientMk_euclidPullbackVectorField (diagonalKleinTwist B) W p
/-- Universal-cover vector-field pullback along `quotientMk φ` is injective. -/
theorem euclidPullbackVectorField_injective {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) :
    Function.Injective (euclidPullbackVectorField φ) := fun W₁ W₂ h ↦ by
  funext q; obtain ⟨p, rfl⟩ := quotientMk_surjective φ q
  rw [← mfderiv_quotientMk_euclidPullbackVectorField φ W₁ p,
    ← mfderiv_quotientMk_euclidPullbackVectorField φ W₂ p, h]
/-- Universal-cover vector-field pullback along `diagQuotientMk B` is injective. -/
theorem diagPullbackVectorField_injective {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2)) :
    Function.Injective (diagPullbackVectorField B) := fun W₁ W₂ h ↦
  euclidPullbackVectorField_injective (diagonalKleinTwist B) (by
    simpa only [diagPullbackVectorField_eq_euclidPullback] using h)
private lemma mfderiv_deckShift_apply {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (p : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
    (v : TangentSpace (KleinBottleModel k₁ k₂) p) :
    mfderiv (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂)
      (fun q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) ↦
        (glIntAction (φ (Multiplicative.ofAdd b)) q.1 + intVec a, q.2 + intVec b)) p v =
      (glIntAction (φ (Multiplicative.ofAdd b))
        (v : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)).1,
        (v : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)).2) := by
  let L : (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) →L[ℝ]
      (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :=
    ((glIntAction (φ (Multiplicative.ofAdd b))).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  have hfd : HasFDerivAt (fun q ↦ L q + (intVec a, intVec b)) L p :=
    L.hasFDerivAt.add_const (intVec a, intVec b)
  have heq : (fun q : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) ↦
      (glIntAction (φ (Multiplicative.ofAdd b)) q.1 + intVec a, q.2 + intVec b)) =
      fun q ↦ L q + (intVec a, intVec b) := funext fun _ ↦ rfl
  rw [mfderiv_eq_fderiv, heq, hfd.fderiv]; rfl
/-- Every universal-cover pullback vector field on `GeneralizedKleinBottle φ` satisfies semidirect
deck equivariance $V(\varphi(b) x + a, y + b) = (\varphi(b) X(x, y), Y(x, y))$. -/
theorem euclidPullbackVectorField_deck_equivariant {k₁ k₂ : ℕ}
    (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ)
    (W : (q : GeneralizedKleinBottle φ) → TangentSpace (KleinBottleModel k₁ k₂) q)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    euclidPullbackVectorField φ W
        (glIntAction (φ (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
      (glIntAction (φ (Multiplicative.ofAdd b)) (euclidPullbackVectorField φ W (x, y)).1,
        (euclidPullbackVectorField φ W (x, y)).2) := by
  let α : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) :=
    fun q ↦ (glIntAction (φ (Multiplicative.ofAdd b)) q.1 + intVec a, q.2 + intVec b)
  let v : TangentSpace (KleinBottleModel k₁ k₂) (x, y) := euclidPullbackVectorField φ W (x, y)
  have hα : MDifferentiableAt (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) α (x, y) := by
    have hc : ContDiff ℝ ∞ α :=
      (((glIntAction (φ (Multiplicative.ofAdd b))).contDiff.comp contDiff_fst).add
        contDiff_const).prodMk (contDiff_snd.add contDiff_const)
    exact (hc.contMDiff (x, y)).mdifferentiableAt (by simp)
  have hq : quotientMk φ (α (x, y)) = quotientMk φ (x, y) :=
    ((quotientMk_eq_iff φ).mpr ⟨a, b, rfl, rfl⟩).symm
  have hcomp : quotientMk φ ∘ α = quotientMk φ :=
    funext fun ⟨x', y'⟩ ↦ ((quotientMk_eq_iff φ).mpr ⟨a, b, rfl, rfl⟩).symm
  have h1 : mfderiv (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) (quotientMk φ) (x, y) v =
      mfderiv (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) (quotientMk φ ∘ α) (x, y) v :=
    eq_of_heq (congr_arg_heq
      (fun f ↦ mfderiv (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) f (x, y) v) hcomp.symm)
  refine ((isLocalDiffeomorph_quotientMk φ ∞ (α (x, y))).isInvertible_mfderiv
    (by simp)).injective ?_
  refine (mfderiv_quotientMk_euclidPullbackVectorField φ W (α (x, y))).trans
    (((congrArg W hq).trans (mfderiv_quotientMk_euclidPullbackVectorField φ W (x, y)).symm).trans
      (h1.trans ?_))
  exact (DFunLike.congr_fun (mfderiv_comp (x, y)
    ((contMDiff_quotientMk φ ∞ (α (x, y))).mdifferentiableAt (by simp)) hα) v).trans
    (congrArg (mfderiv (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂) (quotientMk φ) (α (x, y)))
      (mfderiv_deckShift_apply φ a b (x, y) v))
/-- Every universal-cover pullback vector field on `DiagonalKleinBottle B` satisfies binary
diagonal deck equivariance (`main.tex` Eqs. (19)–(20)). -/
theorem diagPullbackVectorField_deck_equivariant {k₁ k₂ : ℕ}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    diagPullbackVectorField B W
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
      (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b))
        (diagPullbackVectorField B W (x, y)).1, (diagPullbackVectorField B W (x, y)).2) := by
  simp only [diagPullbackVectorField_eq_euclidPullback]
  exact euclidPullbackVectorField_deck_equivariant (diagonalKleinTwist B) W a b x y
/-- Toroidal component Hadamard sign identity
$(-1)^{(B b)_i} X_i(x, y) = X_i((-1)^{B b} \odot x + a, y + b)$ (`main.tex` Eq. (19)). -/
theorem diagPullbackVectorField_fst_coord {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) (i : Fin k₁) :
    (-1 : ℝ) ^ (((B.map ZMod.val).map Nat.cast).mulVec b i) *
        (diagPullbackVectorField B W (x, y)).1 i =
      (diagPullbackVectorField B W
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
          y + intVec b)).1 i := by
  rw [diagPullbackVectorField_deck_equivariant, glIntAction_diagonalKleinTwist_apply]
/-- Klein component invariance $Y_j(x, y) = Y_j((-1)^{B b} \odot x + a, y + b)$
(`main.tex` Eq. (20)). -/
theorem diagPullbackVectorField_snd_coord {k₁ k₂ : ℕ} (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q)
    (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) (j : Fin k₂) :
    (diagPullbackVectorField B W (x, y)).2 j =
      (diagPullbackVectorField B W
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
          y + intVec b)).2 j := by rw [diagPullbackVectorField_deck_equivariant]
/-- Pulling back `diagDescendVectorField B V hV` via `diagPullbackVectorField B` recovers `V`. -/
@[simp, grind =] theorem diagPullbackVectorField_diagDescendVectorField {k₁ k₂ : ℕ}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (V : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂))
    (hV : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
      V (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) (V (x, y)).1, (V (x, y)).2)) :
    diagPullbackVectorField B (diagDescendVectorField B V hV) = V := by
  rw [diagPullbackVectorField_def, mpullback_diagDescendVectorField]
/-- Descending the universal-cover pullback `diagPullbackVectorField B W` recovers `W`. -/
@[simp, grind =] theorem diagDescendVectorField_diagPullbackVectorField {k₁ k₂ : ℕ}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q)
    (hW : ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
      (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)), diagPullbackVectorField B W
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a, y + intVec b) =
        (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b))
          (diagPullbackVectorField B W (x, y)).1, (diagPullbackVectorField B W (x, y)).2)) :
    diagDescendVectorField B (diagPullbackVectorField B W) hW = W :=
  diagPullbackVectorField_injective B
    (diagPullbackVectorField_diagDescendVectorField B (diagPullbackVectorField B W) hW)
/-- Bijection between tangent vector fields on `DiagonalKleinBottle B` and Euclidean vector fields
satisfying Eqs. (19)–(20) (`main.tex` lines 397–401). -/
theorem existsUnique_diagPullbackVectorField_eq_iff {k₁ k₂ : ℕ}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    {V : EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂) →
      EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)} :
    (∃! W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q,
      diagPullbackVectorField B W = V) ↔
      ∀ (a : Fin k₁ → ℤ) (b : Fin k₂ → ℤ)
        (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)),
        V (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) x + intVec a,
          y + intVec b) =
          (glIntAction (diagonalKleinTwist B (Multiplicative.ofAdd b)) (V (x, y)).1,
            (V (x, y)).2) := by
  refine ⟨fun ⟨W, hW, _⟩ a b x y ↦ ?_, fun hV ↦
    ⟨diagDescendVectorField B V hV, diagPullbackVectorField_diagDescendVectorField B V hV,
      fun W hW ↦ diagPullbackVectorField_injective B
        (hW.trans (diagPullbackVectorField_diagDescendVectorField B V hV).symm)⟩⟩
  rw [← hW]; exact diagPullbackVectorField_deck_equivariant B W a b x y
/-- A tangent vector field `W` on `DiagonalKleinBottle B` is $C^\infty$ if and only if its
universal-cover pullback `diagPullbackVectorField B W` is $C^\infty$. -/
theorem contMDiff_diagPullbackVectorField_iff {k₁ k₂ : ℕ}
    (B : Matrix (Fin k₁) (Fin k₂) (ZMod 2))
    (W : (q : DiagonalKleinBottle B) → TangentSpace (KleinBottleModel k₁ k₂) q) :
    ContMDiff (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂).tangent ∞
        (fun q ↦ (W q : TangentBundle (KleinBottleModel k₁ k₂) (DiagonalKleinBottle B))) ↔
      ContDiff ℝ ∞ (diagPullbackVectorField B W) := by
  conv_lhs => rw [← diagDescendVectorField_diagPullbackVectorField B W
    (diagPullbackVectorField_deck_equivariant B W)]
  exact contMDiff_diagDescendVectorField_iff B (diagPullbackVectorField_deck_equivariant B W)
end UniversalCoverPullback

/-! ### Torus Vector-Field Equivariance, Pullback $q^*$, and Pushforward $q_*$ -/
section TorusVectorFields
variable {k₁ k₂ : ℕ}
  (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) (hφ : ∀ g, φ g ^ 2 = 1)
/-- Equivariance $V(\beta \cdot z) = (\varphi(\beta) \oplus I_{k_2}) V(z)$ on the flat torus. -/
def IsTorusKleinEquivariantVectorField
    (V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ)) : Prop :=
  ∀ (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)),
    V (kleinTorusAction φ hφ β z) =
      ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec (V z)
/-- Pullback $q^* W$ of a tangent vector field `W` on `GeneralizedKleinBottle φ`. -/
def torusPullbackVectorField
    (W : (w : GeneralizedKleinBottle φ) → TangentSpace (KleinBottleModel k₁ k₂) w) :
    UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ) :=
  VectorField.mpullback (KleinTorusModel k₁ k₂) (KleinBottleModel k₁ k₂) (torusToKlein φ hφ) W
/-- Applying `mfderiv` of `torusToKlein φ hφ` to `torusPullbackVectorField φ hφ W` recovers `W`. -/
@[simp, grind =] theorem mfderiv_torusToKlein_torusPullbackVectorField
    (W : (w : GeneralizedKleinBottle φ) → TangentSpace (KleinBottleModel k₁ k₂) w)
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    mfderiv (KleinTorusModel k₁ k₂) (KleinBottleModel k₁ k₂) (torusToKlein φ hφ) z
        (torusPullbackVectorField φ hφ W z) = W (torusToKlein φ hφ z) := by
  rw [torusPullbackVectorField, VectorField.mpullback_apply]
  exact ((isLocalDiffeomorph_torusToKlein φ hφ ∞ z).isInvertible_mfderiv
    (by simp)).self_apply_inverse (W (torusToKlein φ hφ z))
private lemma torusPullbackVectorField_injective :
    Function.Injective (torusPullbackVectorField φ hφ) := fun W₁ W₂ h ↦ by
  funext w; obtain ⟨z, rfl⟩ := torusToKlein_surjective φ hφ w
  rw [← mfderiv_torusToKlein_torusPullbackVectorField φ hφ W₁ z,
    ← mfderiv_torusToKlein_torusPullbackVectorField φ hφ W₂ z, h]
/-- Every pulled-back vector field $q^* W$ satisfies `IsTorusKleinEquivariantVectorField φ hφ`. -/
theorem isTorusKleinEquivariantVectorField_torusPullbackVectorField
    (W : (w : GeneralizedKleinBottle φ) → TangentSpace (KleinBottleModel k₁ k₂) w) :
    IsTorusKleinEquivariantVectorField φ hφ (torusPullbackVectorField φ hφ W) := by
  intro β z; let α : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → _ := kleinTorusAction φ hφ β
  refine ((isLocalDiffeomorph_torusToKlein φ hφ ∞ (α z)).isInvertible_mfderiv
    (by simp)).injective ?_
  rw [mfderiv_torusToKlein_torusPullbackVectorField, ← mfderiv_kleinTorusAction_apply φ hφ β z]
  have hchain :
      mfderiv (KleinTorusModel k₁ k₂) (KleinBottleModel k₁ k₂) (torusToKlein φ hφ) (α z)
        (mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) α z
          (torusPullbackVectorField φ hφ W z)) =
      mfderiv (KleinTorusModel k₁ k₂) (KleinBottleModel k₁ k₂) (torusToKlein φ hφ ∘ α) z
        (torusPullbackVectorField φ hφ W z) :=
    (DFunLike.congr_fun (mfderiv_comp z ((contMDiff_torusToKlein φ hφ ∞ (α z)).mdifferentiableAt
      (by simp)) ((contMDiff_kleinTorusAction φ hφ ∞ β z).mdifferentiableAt (by simp)))
      (torusPullbackVectorField φ hφ W z)).symm
  rw [hchain, show torusToKlein φ hφ ∘ α = torusToKlein φ hφ from
    funext (torusToKlein_kleinTorusAction φ hφ β), mfderiv_torusToKlein_torusPullbackVectorField,
    torusToKlein_kleinTorusAction]
private lemma contMDiff_ofTorus :
    ContMDiff (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) ∞ (ofTorus φ hφ) := by
  simpa [coe_ofTorusDiffeomorph] using (ofTorusDiffeomorph φ hφ ∞).contMDiff
private def torusCoverTangentPush
    (V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ)) (x : KleinTorusCover φ hφ) :
    TangentSpace (KleinTorusModel k₁ k₂) (Quotient.mk
      (MulAction.orbitRel (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ)) x) :=
  let z := (ofTorus φ hφ).symm x
  mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂)
    (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ))) x
    (mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) (ofTorus φ hφ) z (V z))
private lemma mfderiv_ofTorus_eq (V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ))
    (z₁ z₂ : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) (hz : z₁ = z₂) :
    mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) (ofTorus φ hφ) z₁
        (V z₁ : TangentSpace (KleinTorusModel k₁ k₂) z₁) =
      mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) (ofTorus φ hφ) z₂
        (V z₂ : TangentSpace (KleinTorusModel k₁ k₂) z₂) := by subst hz; rfl
private lemma torusCoverTangentPush_smul_heq
    {V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ)}
    (hV : IsTorusKleinEquivariantVectorField φ hφ V)
    (β : Multiplicative (Fin k₂ → ZMod 2)) (x : KleinTorusCover φ hφ) :
    torusCoverTangentPush φ hφ V (β • x) ≍ torusCoverTangentPush φ hφ V x := by
  apply heq_of_eq; obtain ⟨z, rfl⟩ := (ofTorus φ hφ).surjective x
  let α : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → _ := kleinTorusAction φ hφ β
  let act : KleinTorusCover φ hφ → KleinTorusCover φ hφ := (β • ·)
  let πQ := Quotient.mk
    (MulAction.orbitRel (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ))
  have hπ_βz := ((TauCeti.isLocalDiffeomorph_quotientMk (I := KleinTorusModel k₁ k₂) (n := ∞)
    (G := Multiplicative (Fin k₂ → ZMod 2))
    (M := KleinTorusCover φ hφ)).contMDiff (β • ofTorus φ hφ z)).mdifferentiableAt (by simp)
  have hpush_vec : mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) (ofTorus φ hφ) (α z)
      (V (α z) : TangentSpace (KleinTorusModel k₁ k₂) (α z)) =
      mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) act (ofTorus φ hφ z)
        (mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) (ofTorus φ hφ) z (V z)) := by
    have hV_eq : (V (α z) : TangentSpace (KleinTorusModel k₁ k₂) (α z)) =
        mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) α z (V z) := by
      rw [mfderiv_kleinTorusAction_apply φ hφ β z (V z)]; exact hV β z
    have hc1 := (DFunLike.congr_fun (mfderiv_comp z
      ((contMDiff_ofTorus φ hφ (α z)).mdifferentiableAt (by simp))
      ((contMDiff_kleinTorusAction φ hφ ∞ β z).mdifferentiableAt (by simp))) (V z)).symm
    have hsm : ofTorus φ hφ ∘ α = act ∘ ofTorus φ hφ := (funext (smul_ofTorus φ hφ β)).symm
    have hc2 := DFunLike.congr_fun (mfderiv_comp z (((contMDiff_const_smul (I := KleinTorusModel
      k₁ k₂) (n := ∞) β) _).mdifferentiableAt (by simp))
      ((contMDiff_ofTorus φ hφ z).mdifferentiableAt (by simp))) (V z)
    exact (congrArg _ hV_eq).trans (hc1.trans ((by rw [hsm] : _ = _).trans hc2))
  have hβz : (ofTorus φ hφ).symm (β • ofTorus φ hφ z) = α z := by
    rw [smul_ofTorus, Equiv.symm_apply_apply]
  have hz_id : (ofTorus φ hφ).symm (ofTorus φ hφ z) = z := (ofTorus φ hφ).symm_apply_apply z
  refine (congrArg (mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) πQ (β • ofTorus φ hφ z))
    ((mfderiv_ofTorus_eq φ hφ V _ _ hβz).trans hpush_vec)).trans ?_
  exact (TauCeti.mfderiv_quotientMk_smul_apply (n := ∞) (by simp) hπ_βz _).trans
    (congrArg (mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) πQ (ofTorus φ hφ z))
      (mfderiv_ofTorus_eq φ hφ V ((ofTorus φ hφ).symm (ofTorus φ hφ z)) z hz_id)).symm
/-- Pushforward $q_* V$ of an equivariant torus vector field `V` to `GeneralizedKleinBottle φ`. -/
def torusPushforwardVectorField
    (V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ))
    (hV : IsTorusKleinEquivariantVectorField φ hφ V) (w : GeneralizedKleinBottle φ) :
    TangentSpace (KleinBottleModel k₁ k₂) w :=
  let q := (torusOrbitQuotientDiffeomorph φ hφ).symm w
  mfderiv (KleinTorusModel k₁ k₂) (KleinBottleModel k₁ k₂) (torusOrbitQuotientDiffeomorph φ hφ) q
    (TauCeti.MulAction.orbitRelQuotientRec (G := Multiplicative (Fin k₂ → ZMod 2))
      (X := KleinTorusCover φ hφ) (V := TangentSpace (KleinTorusModel k₁ k₂))
      (torusCoverTangentPush φ hφ V) (torusCoverTangentPush_smul_heq φ hφ hV) q)
/-- Evaluation of `torusPushforwardVectorField` on `torusToKlein φ hφ z` via `mfderiv`. -/
@[simp, grind =] theorem torusPushforwardVectorField_torusToKlein
    (V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ))
    (hV : IsTorusKleinEquivariantVectorField φ hφ V) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    torusPushforwardVectorField φ hφ V hV (torusToKlein φ hφ z) =
      mfderiv (KleinTorusModel k₁ k₂) (KleinBottleModel k₁ k₂) (torusToKlein φ hφ) z (V z) := by
  unfold torusPushforwardVectorField; dsimp only
  rw [torusOrbitQuotientDiffeomorph_symm_torusToKlein, TauCeti.MulAction.orbitRelQuotientRec_mk]
  let orbMk : KleinTorusCover φ hφ →
      MulAction.orbitRel.Quotient (Multiplicative (Fin k₂ → ZMod 2)) (KleinTorusCover φ hφ) :=
    Quotient.mk _
  have hof := (contMDiff_ofTorus φ hφ z).mdifferentiableAt (by simp)
  have hπ := ((TauCeti.isLocalDiffeomorph_quotientMk (I := KleinTorusModel k₁ k₂) (n := ∞)
    (G := Multiplicative (Fin k₂ → ZMod 2))
    (M := KleinTorusCover φ hφ)).contMDiff (ofTorus φ hφ z)).mdifferentiableAt (by simp)
  let vz : TangentSpace (KleinTorusModel k₁ k₂) z := V z
  have hz_id : (ofTorus φ hφ).symm (ofTorus φ hφ z) = z := (ofTorus φ hφ).symm_apply_apply z
  have hpush : torusCoverTangentPush φ hφ V (ofTorus φ hφ z) =
      mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) (orbMk ∘ ofTorus φ hφ) z vz :=
    (congrArg (mfderiv (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) orbMk (ofTorus φ hφ z))
      (mfderiv_ofTorus_eq φ hφ V ((ofTorus φ hφ).symm (ofTorus φ hφ z)) z hz_id)).trans
      (DFunLike.congr_fun (mfderiv_comp z hπ hof) vz).symm
  rw [hpush]
  have hcomp := (DFunLike.congr_fun (mfderiv_comp z
    (((torusOrbitQuotientDiffeomorph φ hφ).contMDiff _).mdifferentiableAt (by simp))
    (hπ.comp z hof)) vz).symm
  rwa [show (torusOrbitQuotientDiffeomorph φ hφ : _ → _) ∘ (orbMk ∘ ofTorus φ hφ) =
    torusToKlein φ hφ from funext (torusOrbitQuotientDiffeomorph_mk_ofTorus φ hφ)] at hcomp
/-- Pulling back $q_* V$ along `torusToKlein φ hφ` recovers `V`. -/
@[simp, grind =] theorem torusPullback_torusPushforwardVectorField
    {V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ)}
    (hV : IsTorusKleinEquivariantVectorField φ hφ V) :
    torusPullbackVectorField φ hφ (torusPushforwardVectorField φ hφ V hV) = V := by
  ext z : 1; rw [torusPullbackVectorField, VectorField.mpullback_apply,
    torusPushforwardVectorField_torusToKlein]
  exact ((isLocalDiffeomorph_torusToKlein φ hφ ∞ z).isInvertible_mfderiv
    (by simp)).inverse_apply_self (V z)
/-- Pushing forward $q^* W$ along `torusToKlein φ hφ` recovers `W`. -/
@[simp, grind =] theorem torusPushforward_torusPullbackVectorField
    (W : (w : GeneralizedKleinBottle φ) → TangentSpace (KleinBottleModel k₁ k₂) w) :
    torusPushforwardVectorField φ hφ (torusPullbackVectorField φ hφ W)
        (isTorusKleinEquivariantVectorField_torusPullbackVectorField φ hφ W) = W := by
  exact torusPullbackVectorField_injective φ hφ (torusPullback_torusPushforwardVectorField φ hφ _)
private lemma isLocalDiffeomorph_torusPiCoe (n : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ) (KleinTorusModel k₁ k₂) n
      (fun (t : Fin k₁ ⊕ Fin k₂ → ℝ) (s : Fin k₁ ⊕ Fin k₂) ↦ (t s : UnitAddCircle)) := fun t ↦ by
  let eL : (Fin k₁ ⊕ Fin k₂ → ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun w ↦ (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 fun j ↦ 2 * w (Sum.inr j))
        map_add' := fun _ _ ↦ Prod.ext (by ext i; simp) (by ext j; simp [mul_add])
        map_smul' := fun _ _ ↦ Prod.ext (by ext i; simp) (by ext j; simp [mul_left_comm])
        invFun := fun p ↦ Sum.elim (fun i ↦ p.1 i) (fun j ↦ p.2 j / 2)
        left_inv := fun w ↦ by ext s; rcases s with i | j <;> simp
        right_inv := fun p ↦ Prod.ext (by ext i; simp) (by ext j; simp [mul_div_cancel₀]) }
  let eD : (Fin k₁ ⊕ Fin k₂ → ℝ) ≃ₘ^n⟮𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ), KleinBottleModel k₁ k₂⟯ _ :=
    ⟨eL.toEquiv, eL.contDiff.contMDiff, eL.symm.contDiff.contMDiff⟩
  rw [show (fun (u : Fin k₁ ⊕ Fin k₂ → ℝ) (s : Fin k₁ ⊕ Fin k₂) ↦ (u s : UnitAddCircle)) =
      (@euclidToTorus k₁ k₂) ∘ eD by
    ext u s; rcases s with i | j
    · simp [Function.comp_apply, euclidToTorus_inl]; rfl
    · simp only [Function.comp_apply, euclidToTorus_inr]
      change (u (Sum.inr j) : UnitAddCircle) = ((2 * u (Sum.inr j) / 2 : ℝ) : UnitAddCircle)
      rw [mul_div_cancel_left₀ _ two_ne_zero]]
  exact (eD.isLocalDiffeomorph t).comp _ _ (isLocalDiffeomorph_euclidToTorus n _)
private lemma contMDiff_torusTangentSection_iff
    {V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ)} :
    ContMDiff (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂).tangent ∞
      (fun z ↦ (TotalSpace.mk' (Fin k₁ ⊕ Fin k₂ → ℝ) z (V z) :
        TangentBundle (KleinTorusModel k₁ k₂) (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))) ↔
      ContMDiff (KleinTorusModel k₁ k₂) 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ) ∞ V := by
  let projT : (Fin k₁ ⊕ Fin k₂ → ℝ) → UnitAddTorus (Fin k₁ ⊕ Fin k₂) :=
    fun t s ↦ (t s : UnitAddCircle)
  have hπ_ld := isLocalDiffeomorph_torusPiCoe (k₁ := k₁) (k₂ := k₂) ∞
  have hπ_mfd : ∀ t, mfderiv 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ) (KleinTorusModel k₁ k₂) projT t =
      ContinuousLinearMap.id ℝ (Fin k₁ ⊕ Fin k₂ → ℝ) :=
    fun t ↦ (AddCircle.hasMFDerivAt_coe_pi 1 t).mfderiv
  have hid_inv : (ContinuousLinearMap.id ℝ (Fin k₁ ⊕ Fin k₂ → ℝ)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ (Fin k₁ ⊕ Fin k₂ → ℝ), rfl⟩
  refine ⟨fun hV ↦ ?_, fun hV ↦ ?_⟩
  · have hpull := hV.mpullback_vectorField hπ_ld.contMDiff
      (fun t ↦ by rw [hπ_mfd t]; exact hid_inv) (by simp)
    rw [show VectorField.mpullback 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ) (KleinTorusModel k₁ k₂) projT V =
      V ∘ projT by
        ext t : 1; change (mfderiv 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ) (KleinTorusModel k₁ k₂) projT
          t).inverse (V (projT t)) = V (projT t)
        rw [hπ_mfd t]; exact hid_inv.inverse_apply_self (V (projT t))] at hpull
    exact (hπ_ld.contMDiff_comp_iff TauCeti.UnitAddTorus.surjective_coe le_rfl).mp
      ((contMDiff_vectorSpace_iff_contDiff (V := V ∘ projT)).mp hpull).contMDiff
  · have htm := (hπ_ld.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
      ((contMDiff_vectorSpace_iff_contDiff (V := V ∘ projT)).mpr
        (contMDiff_iff_contDiff.mp (hV.comp hπ_ld.contMDiff)))
    refine (hπ_ld.contMDiff_comp_iff TauCeti.UnitAddTorus.surjective_coe le_rfl).mp
      (htm.congr fun t ↦ TotalSpace.ext rfl (heq_of_eq ?_))
    change V (projT t) = (mfderiv 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ) (KleinTorusModel k₁ k₂) projT t)
      (V (projT t)); rw [hπ_mfd t]; rfl
/-- Smoothness equivalence for `torusPushforwardVectorField φ hφ V hV`. -/
theorem contMDiff_torusPushforwardVectorField_iff
    {V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ)}
    (hV : IsTorusKleinEquivariantVectorField φ hφ V) :
    ContMDiff (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂).tangent ∞
      (fun w ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) w
        (torusPushforwardVectorField φ hφ V hV w) :
        TangentBundle (KleinBottleModel k₁ k₂) (GeneralizedKleinBottle φ))) ↔
      ContMDiff (KleinTorusModel k₁ k₂) 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ) ∞ V := by
  refine ⟨fun hW ↦ ?_, fun hVd ↦ ?_⟩
  · have hp := hW.mpullback_vectorField (contMDiff_torusToKlein φ hφ ∞)
      (fun z ↦ (isLocalDiffeomorph_torusToKlein φ hφ ∞ z).isInvertible_mfderiv (by simp)) (by simp)
    change ContMDiff (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂).tangent ∞
      (fun z ↦ (TotalSpace.mk' (Fin k₁ ⊕ Fin k₂ → ℝ) z
        (torusPullbackVectorField φ hφ (torusPushforwardVectorField φ hφ V hV) z) :
        TangentBundle (KleinTorusModel k₁ k₂) (UnitAddTorus (Fin k₁ ⊕ Fin k₂)))) at hp
    rw [torusPullback_torusPushforwardVectorField φ hφ hV] at hp
    exact contMDiff_torusTangentSection_iff.mp hp
  · let sQ := TauCeti.MulAction.orbitRelQuotientRec (G := Multiplicative (Fin k₂ → ZMod 2))
      (X := KleinTorusCover φ hφ) (V := TangentSpace (KleinTorusModel k₁ k₂))
      (torusCoverTangentPush φ hφ V) (torusCoverTangentPush_smul_heq φ hφ hV)
    have hof_s : ContMDiff (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂) ∞ (ofTorus φ hφ).symm :=
      by simpa [coe_ofTorusDiffeomorph_symm] using (ofTorusDiffeomorph φ hφ ∞).symm.contMDiff
    have hsQ : ContMDiff (KleinTorusModel k₁ k₂) (KleinTorusModel k₁ k₂).tangent ∞
        (fun q ↦ TotalSpace.mk' (Fin k₁ ⊕ Fin k₂ → ℝ) q (sQ q)) := by
      refine (TauCeti.contMDiff_section_orbitRelQuotientRec_iff (n := ∞) (m := ∞) le_rfl).mpr ?_
      have hπ_s := (TauCeti.isLocalDiffeomorph_quotientMk (I := KleinTorusModel k₁ k₂) (n := ∞)
        (G := Multiplicative (Fin k₂ → ZMod 2)) (M := KleinTorusCover φ hφ)).contMDiff
      refine ((hπ_s.contMDiff_tangentMap (m := ∞) (by simp)).comp
        (((contMDiff_ofTorus φ hφ).contMDiff_tangentMap (m := ∞) (by simp)).comp
          ((contMDiff_torusTangentSection_iff.mpr hVd).comp hof_s))).congr fun x ↦ ?_
      obtain ⟨z, rfl⟩ := (ofTorus φ hφ).surjective x
      dsimp only [Function.comp_apply, tangentMap, torusCoverTangentPush]
      rw [Equiv.symm_apply_apply]
    let Φ := torusOrbitQuotientDiffeomorph φ hφ
    refine ((Φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (hsQ.comp Φ.symm.contMDiff)).congr fun w ↦ TotalSpace.ext (Φ.apply_symm_apply w).symm HEq.rfl
/-- Pulling back `W` yields a $C^\infty$ map into `Fin k₁ ⊕ Fin k₂ → ℝ` iff `W` is $C^\infty$. -/
@[simp] theorem contMDiff_torusPullbackVectorField_iff
    {W : (w : GeneralizedKleinBottle φ) → TangentSpace (KleinBottleModel k₁ k₂) w} :
    ContMDiff (KleinTorusModel k₁ k₂) 𝓘(ℝ, Fin k₁ ⊕ Fin k₂ → ℝ) ∞
        (torusPullbackVectorField φ hφ W) ↔
      ContMDiff (KleinBottleModel k₁ k₂) (KleinBottleModel k₁ k₂).tangent ∞
        (fun w ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) w (W w) :
          TangentBundle (KleinBottleModel k₁ k₂) (GeneralizedKleinBottle φ))) := by
  have h := contMDiff_torusPushforwardVectorField_iff φ hφ
    (isTorusKleinEquivariantVectorField_torusPullbackVectorField φ hφ W)
  rw [torusPushforward_torusPullbackVectorField] at h; exact h.symm
end TorusVectorFields
/-! ### Vector Symmetry Operator $\mathcal{L}$ and Dual $\mathcal{L}_X^\star$ -/
section VectorSymmetryOperator
variable {k₁ k₂ : ℕ}
  (φ : Multiplicative (Fin k₂ → ℤ) →* Matrix.GeneralLinearGroup (Fin k₁) ℤ) (hφ : ∀ g, φ g ^ 2 = 1)
/-- Real Reynolds vector symmetry defect operator
$(\mathcal{L} V)(z) = V(z) - 2^{-k_2} \sum_\beta A(\beta) V(\beta \cdot z)$. -/
def kleinVectorSymmetryOpReal :
    (UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ)) →ₗ[ℝ]
      (UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ)) where
  toFun V z := V z - ((2 : ℝ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
    ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec (V (kleinTorusAction φ hφ β z))
  map_add' _ _ := by ext; simp [Matrix.mulVec_add, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec_smul,
      RingHom.id_apply]; rw [mul_sub, ← Finset.mul_sum]; ring
/-- Pointwise evaluation formula for `kleinVectorSymmetryOpReal φ hφ`. -/
@[simp, grind =] theorem kleinVectorSymmetryOpReal_apply
    (V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ))
    (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    kleinVectorSymmetryOpReal φ hφ V z =
      V z - ((2 : ℝ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
        ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec
          (V (kleinTorusAction φ hφ β z)) := by rfl
private lemma kleinVectorSymmetryOpReal_avg_equivariant
    (V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ))
    (γ : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    ((2 : ℝ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
        ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec
          (V (kleinTorusAction φ hφ β (kleinTorusAction φ hφ γ z))) =
      ((kleinTorusMatrixHom φ hφ γ).1.map (Int.cast : ℤ → ℝ)).mulVec
        (((2 : ℝ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
          ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec
            (V (kleinTorusAction φ hφ β z))) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]; congr 1
  refine Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun β ↦ ?_
  have hβγ : β = γ * (β * γ) := by
    rw [← mul_assoc, show γ * β = β * γ by ext j; exact add_comm _ _, mul_assoc,
      mod_two_mul_self, mul_one]
  have hmat : ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)) =
      ((kleinTorusMatrixHom φ hφ γ).1.map (Int.cast : ℤ → ℝ)) *
        ((kleinTorusMatrixHom φ hφ (β * γ)).1.map (Int.cast : ℤ → ℝ)) := by
    conv_lhs => rw [hβγ]
    rw [map_mul, Units.val_mul, matrix_map_intCast_mul]
  rw [← kleinTorusAction_mul_apply, hmat, Matrix.mulVec_mulVec]; rfl
/-- Kernel characterization: `V ∈ ker (kleinVectorSymmetryOpReal φ hφ)` iff `V` is equivariant. -/
theorem mem_ker_kleinVectorSymmetryOpReal_iff
    (V : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ ⊕ Fin k₂ → ℝ)) :
    V ∈ LinearMap.ker (kleinVectorSymmetryOpReal φ hφ) ↔
      IsTorusKleinEquivariantVectorField φ hφ V := by
  refine ⟨fun hV γ z ↦ ?_, fun heq ↦ LinearMap.mem_ker.mpr (funext fun z ↦ ?_)⟩
  · have havg : ∀ u, V u = ((2 : ℝ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
        ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec
          (V (kleinTorusAction φ hφ β u)) := fun u ↦
      sub_eq_zero.mp (congr_fun (LinearMap.mem_ker.mp hV) u)
    rw [havg (kleinTorusAction φ hφ γ z), kleinVectorSymmetryOpReal_avg_equivariant, ← havg z]
  · rw [Pi.zero_apply, kleinVectorSymmetryOpReal_apply]
    have hterm : ∀ β : Multiplicative (Fin k₂ → ZMod 2),
        ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec
          (V (kleinTorusAction φ hφ β z)) = V z := fun β ↦ by
      rw [heq β z, Matrix.mulVec_mulVec, ← matrix_map_intCast_mul,
        show (kleinTorusMatrixHom φ hφ β).1 * (kleinTorusMatrixHom φ hφ β).1 = 1 by
          simpa [sq] using Units.ext_iff.mp (kleinTorusMatrixHom_sq φ hφ β),
        matrix_map_intCast_one, Matrix.one_mulVec]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_mod_two_group,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat,
      inv_smul_smul₀ (pow_ne_zero k₂ (two_ne_zero : (2 : ℝ) ≠ 0)), sub_self]
private lemma mulVec_kleinTorusMatrixHom_sumElim
    (β : Multiplicative (Fin k₂ → ZMod 2)) (u : Fin k₁ → ℝ) (v : Fin k₂ → ℝ) :
    ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec (Sum.elim u v) =
      Sum.elim (((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec u) v := by
  rw [show ((kleinTorusMatrixHom φ hφ β).1.map (Int.cast : ℤ → ℝ)) =
      Matrix.fromBlocks ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℝ)) 0 0 1 by
    rw [kleinTorusMatrixHom_def]
    ext r s; rcases r with i | j <;> rcases s with i' | j' <;> simp [Matrix.one_apply],
    Matrix.fromBlocks_mulVec]
  ext s; rcases s with i | j <;> simp
/-- Block-diagonal `(X, Y)` equivariance splitting for `V z = Sum.elim (X z) (Y z)`. -/
theorem isTorusKleinEquivariantVectorField_sumElim_iff
    (X : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ → ℝ))
    (Y : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₂ → ℝ)) :
    IsTorusKleinEquivariantVectorField φ hφ (fun z ↦ Sum.elim (X z) (Y z)) ↔
      (∀ (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)),
        X (kleinTorusAction φ hφ β z) =
          ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec (X z)) ∧
      (∀ (β : Multiplicative (Fin k₂ → ZMod 2)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)),
        Y (kleinTorusAction φ hφ β z) = Y z) := by
  simp only [IsTorusKleinEquivariantVectorField, mulVec_kleinTorusMatrixHom_sumElim]
  refine ⟨fun h ↦ ⟨fun β z ↦ funext fun i ↦ by simpa using congr_fun (h β z) (.inl i),
      fun β z ↦ funext fun j ↦ by simpa using congr_fun (h β z) (.inr j)⟩,
    fun ⟨hX, hY⟩ β z ↦ funext fun s ↦ by rcases s with i | j <;> simp [hX, hY]⟩
/-- Reynolds averaging characterization for `(X, Y)` block splitting of a torus vector field. -/
theorem isTorusKleinEquivariantVectorField_sumElim_iff_avg
    (X : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ → ℝ))
    (Y : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₂ → ℝ)) :
    IsTorusKleinEquivariantVectorField φ hφ (fun z ↦ Sum.elim (X z) (Y z)) ↔
      (∀ z : UnitAddTorus (Fin k₁ ⊕ Fin k₂),
        X z = ((2 : ℝ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
          ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec
            (X (kleinTorusAction φ hφ β z))) ∧
      (∀ z : UnitAddTorus (Fin k₁ ⊕ Fin k₂),
        Y z = ((2 : ℝ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
          Y (kleinTorusAction φ hφ β z)) := by
  rw [← mem_ker_kleinVectorSymmetryOpReal_iff, LinearMap.mem_ker, funext_iff]
  have hcomp : ∀ z, kleinVectorSymmetryOpReal φ hφ (fun w ↦ Sum.elim (X w) (Y w)) z =
      Sum.elim (X z - ((2 : ℝ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
        ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℝ)).mulVec
          (X (kleinTorusAction φ hφ β z)))
        (Y z - ((2 : ℝ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
          Y (kleinTorusAction φ hφ β z)) := fun z ↦ by
    ext s; rw [kleinVectorSymmetryOpReal_apply]; simp_rw [mulVec_kleinTorusMatrixHom_sumElim]
    rcases s with i | j <;> simp
  simp_rw [hcomp]
  refine ⟨fun h ↦ ⟨fun z ↦ sub_eq_zero.mp (funext fun i ↦ by simpa using congr_fun (h z) (.inl i)),
      fun z ↦ sub_eq_zero.mp (funext fun j ↦ by simpa using congr_fun (h z) (.inr j))⟩,
    fun ⟨hX, hY⟩ z ↦ funext fun s ↦ by rcases s with i | j <;> simp [← hX z, ← hY z]⟩
/-- Complex linear representation $\beta \mapsto \varphi(\beta)$ on `Fin k₁ → ℂ`. -/
def kleinTwistComplexRep :
    Multiplicative (Fin k₂ → ZMod 2) →* ((Fin k₁ → ℂ) ≃ₗ[ℂ] (Fin k₁ → ℂ)) :=
  EquivariantProjection.matrixLinearRep
    ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℂ)).comp (modTwoKleinTwist φ hφ))
private lemma kleinTwistComplexRep_apply (β : Multiplicative (Fin k₂ → ZMod 2)) (v : Fin k₁ → ℂ) :
    kleinTwistComplexRep φ hφ β v =
      ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℂ)).mulVec v :=
  EquivariantProjection.matrixLinearRep_apply _ β v
/-- Complexified $X$-component symmetry operator
$(\mathcal{L}_X X)(z) = X(z) - 2^{-k_2} \sum_\beta \varphi(\beta) X(\beta \cdot z)$. -/
def kleinVectorSymmetryOpX :
    (UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ → ℂ)) →ₗ[ℂ]
      (UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ → ℂ)) where
  toFun X z := X z - ((2 : ℂ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
    ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℂ)).mulVec (X (kleinTorusAction φ hφ β z))
  map_add' _ _ := by ext; simp [Matrix.mulVec_add, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec_smul,
      RingHom.id_apply]; rw [mul_sub, ← Finset.mul_sum]; ring
/-- Pointwise evaluation formula for `kleinVectorSymmetryOpX φ hφ`. -/
@[simp] theorem kleinVectorSymmetryOpX_apply
    (X : UnitAddTorus (Fin k₁ ⊕ Fin k₂) → (Fin k₁ → ℂ)) (z : UnitAddTorus (Fin k₁ ⊕ Fin k₂)) :
    kleinVectorSymmetryOpX φ hφ X z =
      X z - ((2 : ℂ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
        ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℂ)).mulVec
          (X (kleinTorusAction φ hφ β z)) := by rfl
private lemma kleinVectorSymmetryOpX_eq_torusSymmetryOp :
    kleinVectorSymmetryOpX φ hφ =
      EquivariantProjection.torusSymmetryOp (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift
        (kleinTwistComplexRep φ hφ) := by
  ext X z i; simp only [kleinVectorSymmetryOpX_apply, EquivariantProjection.torusSymmetryOp_apply,
    card_mod_two_group, Nat.cast_pow, Nat.cast_ofNat, mod_two_inv_eq_self,
    kleinTwistComplexRep_apply, kleinTorusAction_def]
/-- Dual Fourier symmetry operator $\mathcal{L}_X^\star$ on split-frequency sequences. -/
def kleinDualVectorOpX :
    (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) → (Fin k₁ → ℂ)) →ₗ[ℂ]
      (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) → (Fin k₁ → ℂ)) where
  toFun c p := c p - ((2 : ℂ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
    ((-1 : ℂ) ^ (∑ j : Fin k₂, p.2 j * ((Multiplicative.toAdd β j).val : ℤ))) •
      ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℂ)).mulVec
        (c ((modTwoKleinTwist φ hφ β).1ᵀ.mulVec p.1, p.2))
  map_add' _ _ := by ext; simp [Matrix.mulVec_add, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec_smul,
      RingHom.id_apply]; rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Pointwise evaluation formula for `kleinDualVectorOpX φ hφ`. -/
@[simp] theorem kleinDualVectorOpX_apply
    (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) → (Fin k₁ → ℂ)) (p : (Fin k₁ → ℤ) × (Fin k₂ → ℤ)) :
    kleinDualVectorOpX φ hφ c p =
      c p - ((2 : ℂ) ^ k₂)⁻¹ • ∑ β : Multiplicative (Fin k₂ → ZMod 2),
        ((-1 : ℂ) ^ (∑ j : Fin k₂, p.2 j * ((Multiplicative.toAdd β j).val : ℤ))) •
          ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℂ)).mulVec
            (c ((modTwoKleinTwist φ hφ β).1ᵀ.mulVec p.1, p.2)) := by rfl
private lemma kleinDualVectorOpX_eq_dualSymmetryOp
    (c : (Fin k₁ ⊕ Fin k₂ → ℤ) → (Fin k₁ → ℂ)) (lam : Fin k₁ → ℤ) (zeta : Fin k₂ → ℤ) :
    kleinDualVectorOpX φ hφ (fun p ↦ c (Sum.elim p.1 p.2)) (lam, zeta) =
      EquivariantProjection.dualSymmetryOp (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift
        (kleinTwistComplexRep φ hφ) c (Sum.elim lam zeta) := by
  simp only [kleinDualVectorOpX_apply, EquivariantProjection.dualSymmetryOp_apply,
    card_mod_two_group, Nat.cast_pow, Nat.cast_ofNat]
  congr 2; refine Finset.sum_congr rfl fun β _ ↦ ?_
  let m : ℤ := ∑ j : Fin k₂, zeta j * ((Multiplicative.toAdd β j).val : ℤ)
  have hph : Complex.exp (2 * Real.pi * Complex.I *
      ((∑ s : Fin k₁ ⊕ Fin k₂, ((Sum.elim lam zeta s : ℤ) : ℝ) *
        (((kleinTorusMatrixHom φ hφ β⁻¹).1.map (Int.cast : ℤ → ℝ)).mulVec
          (kleinTorusHalfShift β) s) : ℝ) : ℂ)) = (-1 : ℂ) ^ m := by
    rw [mod_two_inv_eq_self, mulVec_kleinTorusMatrixHom_kleinTorusHalfShift, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, kleinTorusHalfShift_inl, mul_zero, Finset.sum_const_zero, zero_add,
      Sum.elim_inr, kleinTorusHalfShift_inr]
    have hsum : (∑ j : Fin k₂, (zeta j : ℝ) * (((Multiplicative.toAdd β j).val : ℝ) / 2)) =
        (m : ℝ) / 2 := by
      push_cast [m]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : 2 * Real.pi * Complex.I * ((m : ℂ) / 2) = (m : ℂ) * (Real.pi * Complex.I) := by ring
    rw [hsum, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat, h2,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hph, mod_two_inv_eq_self, kleinTwistComplexRep_apply,
    transpose_kleinTorusMatrixHom_mulVec_sumElim]
/-- Continuous complex $X$-component Fourier equivariance characterization. -/
theorem kleinTorusAction_equivariantX_iff_mFourierCoeff_mem_ker
    (X : C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), Fin k₁ → ℂ)) :
    (∀ β z, X (kleinTorusAction φ hφ β z) =
        ((modTwoKleinTwist φ hφ β).1.map (Int.cast : ℤ → ℂ)).mulVec (X z)) ↔
      (fun p : (Fin k₁ → ℤ) × (Fin k₂ → ℤ) ↦ UnitAddTorus.mFourierCoeff X (Sum.elim p.1 p.2)) ∈
        LinearMap.ker (kleinDualVectorOpX φ hφ) := by
  have heq := EquivariantProjection.torusAffine_equivariant_iff_mFourierCoeff_mem_ker_pi
    (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift (kleinTorusHalfShift_cocycle φ hφ)
    (kleinTwistComplexRep φ hφ) X
  simp only [← kleinTorusAction_def, kleinTwistComplexRep_apply] at heq
  rw [heq, LinearMap.mem_ker, LinearMap.mem_ker]
  refine ⟨fun hker ↦ funext fun ⟨lam, zeta⟩ ↦ funext fun i ↦ ?_,
    fun hker ↦ funext fun k ↦ funext fun i ↦ ?_⟩
  · rw [Pi.zero_apply, kleinDualVectorOpX_eq_dualSymmetryOp]
    exact congr_fun (congr_fun hker (Sum.elim lam zeta)) i
  · rw [← show Sum.elim (fun a ↦ k (Sum.inl a)) (fun b ↦ k (Sum.inr b)) = k by
      ext s; rcases s with a | b <;> rfl, Pi.zero_apply, ← kleinDualVectorOpX_eq_dualSymmetryOp]
    exact congr_fun (congr_fun hker (fun a ↦ k (Sum.inl a), fun b ↦ k (Sum.inr b))) i
/-- Finitely supported restriction of `kleinDualVectorOpX φ hφ`. -/
def kleinDualVectorOpXFinsupp :
    (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ (Fin k₁ → ℂ)) →ₗ[ℂ]
      (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ (Fin k₁ → ℂ)) :=
  (Finsupp.domLCongr (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ)).toLinearMap.comp
    ((EquivariantProjection.dualSymmetryOpFinsupp (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift
      (kleinTwistComplexRep φ hφ)).comp
      (Finsupp.domLCongr (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ)).symm.toLinearMap)
/-- Inverse Fourier transform on finitely supported split-frequency $X$-coefficients. -/
def invKleinVectorFourierX {k₁ k₂ : ℕ} :
    (((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ (Fin k₁ → ℂ)) →ₗ[ℂ]
      C(UnitAddTorus (Fin k₁ ⊕ Fin k₂), Fin k₁ → ℂ) :=
  EquivariantProjection.invFourierFinsupp.comp
    (Finsupp.domLCongr (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ)).symm.toLinearMap
/-- Trigonometric polynomial intertwining $\mathcal{L}_X(\mathcal{F}^{-1} c) =
\mathcal{F}^{-1}(\mathcal{L}_X^\star c)$. -/
theorem kleinVectorSymmetryOpX_invKleinVectorFourierX
    (c : ((Fin k₁ → ℤ) × (Fin k₂ → ℤ)) →₀ (Fin k₁ → ℂ)) :
    kleinVectorSymmetryOpX φ hφ (invKleinVectorFourierX c) =
      ⇑(invKleinVectorFourierX (kleinDualVectorOpXFinsupp φ hφ c)) := by
  rw [kleinVectorSymmetryOpX_eq_torusSymmetryOp]
  let le := Finsupp.domLCongr (R := ℂ) (M := Fin k₁ → ℂ)
    (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) ℤ)
  change EquivariantProjection.torusSymmetryOp (kleinTorusMatrixHom φ hφ) kleinTorusHalfShift
      (kleinTwistComplexRep φ hφ) (EquivariantProjection.invFourierFinsupp (le.symm c)) =
    ⇑(EquivariantProjection.invFourierFinsupp (le.symm (le
      (EquivariantProjection.dualSymmetryOpFinsupp (kleinTorusMatrixHom φ hφ)
        kleinTorusHalfShift (kleinTwistComplexRep φ hφ) (le.symm c)))))
  rw [LinearEquiv.symm_apply_apply]
  exact EquivariantProjection.torusSymmetryOp_invFourierFinsupp (kleinTorusMatrixHom φ hφ)
    kleinTorusHalfShift (kleinTwistComplexRep φ hφ) (le.symm c)
end VectorSymmetryOperator

/-! ### Standard Klein Bottle $\mathbb{K}(1, 1, (1))$ Vector Modes -/

section StandardKleinBottleVectorModes
private def stdKleinBeta1 : Multiplicative (Fin 1 → ZMod 2) := Multiplicative.ofAdd fun _ ↦ 1
private lemma stdKleinBeta_univ :
    (Finset.univ : Finset (Multiplicative (Fin 1 → ZMod 2))) = {1, stdKleinBeta1} := by
  ext β; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h : Multiplicative.toAdd β 0 = 0 ∨ Multiplicative.toAdd β 0 = 1 := by
    generalize Multiplicative.toAdd β 0 = u; revert u; decide
  rcases h with h0 | h1
  · left; ext j; fin_cases j; exact h0
  · right; ext j; fin_cases j; exact h1
private lemma modTwo_stdKlein_beta1 :
    (modTwoKleinTwist (diagonalKleinTwist stdKleinMatrix)
      (diagonalKleinTwist_sq stdKleinMatrix) stdKleinBeta1).1 = -1 := by
  rw [← diagModTwoKleinTwist_def, val_diagModTwoKleinTwist]
  ext i j; fin_cases i; fin_cases j
  have hval : (stdKleinMatrix.mulVec (Multiplicative.toAdd stdKleinBeta1) 0).val = 1 := rfl
  simp [hval]
private def stdKleinParityDualOp (ε : ℂ) : ((ℤ × ℤ) → ℂ) →ₗ[ℂ] ((ℤ × ℤ) → ℂ) where
  toFun c p := (2 : ℂ)⁻¹ * (c (p.1, p.2) - ε * (-1 : ℂ) ^ p.2 * c (-p.1, p.2))
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring
private def stdKleinParityDualOpFinsupp (ε : ℂ) : ((ℤ × ℤ) →₀ ℂ) →ₗ[ℂ] ((ℤ × ℤ) →₀ ℂ) :=
  Finsupp.lsum ℂ fun p : ℤ × ℤ ↦
    { toFun := fun v ↦ ((2 : ℂ)⁻¹ * v) •
        (Finsupp.single p 1 - (ε * (-1 : ℂ) ^ p.2) • Finsupp.single (-p.1, p.2) 1)
      map_add' := fun _ _ ↦ by simp [mul_add, add_smul]
      map_smul' := fun _ _ ↦ by simp [mul_left_comm, mul_smul] }
private lemma stdKleinParityDualOpFinsupp_apply (ε : ℂ) (c : (ℤ × ℤ) →₀ ℂ) (p : ℤ × ℤ) :
    stdKleinParityDualOpFinsupp ε c p = stdKleinParityDualOp ε c p := by
  rcases p with ⟨lam, zeta⟩; induction c using Finsupp.induction_linear with
  | zero => simp [stdKleinParityDualOp]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [map_add, Finsupp.add_apply, ih₁, ih₂, show ⇑(c₁ + c₂) = ⇑c₁ + ⇑c₂ from rfl,
      map_add, Pi.add_apply]
  | single q v =>
    rcases q with ⟨m, z⟩
    simp only [stdKleinParityDualOpFinsupp, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, Finsupp.single_apply,
      Prod.mk.injEq, smul_eq_mul, stdKleinParityDualOp]
    rcases eq_or_ne z zeta with rfl | hz
    · simp only [and_true, show (-m = lam) ↔ (m = -lam) by omega]; split_ifs <;> ring
    · simp [hz]
/-- True specialization of $\mathcal{L}_X^\star$ on $\mathbb{K}(1, 1, (1))$. -/
def stdKleinDualVectorOpX : ((ℤ × ℤ) → ℂ) →ₗ[ℂ] ((ℤ × ℤ) → ℂ) := stdKleinParityDualOp (-1)
/-- Pointwise evaluation formula for `stdKleinDualVectorOpX`. -/
@[simp] theorem stdKleinDualVectorOpX_apply (c : (ℤ × ℤ) → ℂ) (p : ℤ × ℤ) :
    stdKleinDualVectorOpX c p = (2 : ℂ)⁻¹ * (c p + (-1 : ℂ) ^ p.2 * c (-p.1, p.2)) := by
  change (2 : ℂ)⁻¹ * (c (p.1, p.2) - (-1 : ℂ) * (-1 : ℂ) ^ p.2 * c (-p.1, p.2)) = _; ring
/-- Dual Fourier symmetry operator $\mathcal{L}_Y^\star$ on $\mathbb{K}(1, 1, (1))$. -/
def stdKleinDualVectorOpY : ((ℤ × ℤ) → ℂ) →ₗ[ℂ] ((ℤ × ℤ) → ℂ) := stdKleinParityDualOp 1
/-- Pointwise evaluation formula for `stdKleinDualVectorOpY`. -/
@[simp] theorem stdKleinDualVectorOpY_apply (c : (ℤ × ℤ) → ℂ) (p : ℤ × ℤ) :
    stdKleinDualVectorOpY c p = (2 : ℂ)⁻¹ * (c p - (-1 : ℂ) ^ p.2 * c (-p.1, p.2)) := by
  change (2 : ℂ)⁻¹ * (c (p.1, p.2) - (1 : ℂ) * (-1 : ℂ) ^ p.2 * c (-p.1, p.2)) = _; ring
/-- Finitely supported restriction of `stdKleinDualVectorOpX` to `(ℤ × ℤ) →₀ ℂ`. -/
def stdKleinDualVectorOpXFinsupp : ((ℤ × ℤ) →₀ ℂ) →ₗ[ℂ] ((ℤ × ℤ) →₀ ℂ) :=
  stdKleinParityDualOpFinsupp (-1)
/-- Finitely supported restriction of `stdKleinDualVectorOpY` to `(ℤ × ℤ) →₀ ℂ`. -/
def stdKleinDualVectorOpYFinsupp : ((ℤ × ℤ) →₀ ℂ) →ₗ[ℂ] ((ℤ × ℤ) →₀ ℂ) :=
  stdKleinParityDualOpFinsupp 1
/-- Agreement of `kleinDualVectorOpX` at `(1, 1, stdKleinMatrix)` with `stdKleinDualVectorOpX`. -/
theorem kleinDualVectorOpX_stdKlein_eq (c : (ℤ × ℤ) → ℂ) (lam zeta : ℤ) :
    kleinDualVectorOpX (diagonalKleinTwist stdKleinMatrix) (diagonalKleinTwist_sq stdKleinMatrix)
        (fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ fun _ : Fin 1 ↦ c (p.1 0, p.2 0))
        (fun _ ↦ lam, fun _ ↦ zeta) 0 = stdKleinDualVectorOpX c (lam, zeta) := by
  have hne : (1 : Multiplicative (Fin 1 → ZMod 2)) ≠ stdKleinBeta1 := fun h ↦
    absurd (congr_fun (congrArg Multiplicative.toAdd h) 0 : (0 : ZMod 2) = 1) (by decide)
  rw [kleinDualVectorOpX_apply, stdKleinBeta_univ, Finset.sum_pair hne]
  have hv0 : ((Multiplicative.toAdd (1 : Multiplicative (Fin 1 → ZMod 2)) 0).val : ℤ) = 0 := rfl
  have hv1 : ((Multiplicative.toAdd stdKleinBeta1 0).val : ℤ) = 1 := rfl
  have hmapn1 : (-1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j; fin_cases i; fin_cases j; simp
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, pow_one, smul_eq_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, map_one, Units.val_one, modTwo_stdKlein_beta1, hv0,
    hv1, mul_zero, zpow_zero, mul_one, matrix_map_intCast_one, hmapn1, Matrix.transpose_one,
    Matrix.one_mulVec, Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply,
    stdKleinDualVectorOpX_apply]; ring
private lemma mem_ker_stdKleinParityDualOp_iff (ε : ℂ) (c : (ℤ × ℤ) → ℂ) :
    c ∈ LinearMap.ker (stdKleinParityDualOp ε) ↔
      ∀ (lam zeta : ℤ), (Even zeta → c (lam, zeta) = ε * c (-lam, zeta)) ∧
        (Odd zeta → c (lam, zeta) = -ε * c (-lam, zeta)) := by
  rw [LinearMap.mem_ker, funext_iff]; refine ⟨fun hker lam zeta ↦ ?_, fun hpar ⟨lam, zeta⟩ ↦ ?_⟩
  · have h0 : c (lam, zeta) - ε * (-1 : ℂ) ^ zeta * c (-lam, zeta) = 0 :=
      (mul_eq_zero.mp (by simpa [stdKleinParityDualOp] using hker (lam, zeta))).resolve_left
        (inv_ne_zero two_ne_zero)
    exact ⟨fun h ↦ by rw [h.neg_one_zpow] at h0; linear_combination h0,
      fun h ↦ by rw [h.neg_one_zpow] at h0; linear_combination h0⟩
  · change (2 : ℂ)⁻¹ * (c (lam, zeta) - ε * (-1 : ℂ) ^ zeta * c (-lam, zeta)) = 0
    rcases Int.even_or_odd zeta with h | h <;>
      [rw [(hpar lam zeta).1 h, h.neg_one_zpow]; rw [(hpar lam zeta).2 h, h.neg_one_zpow]] <;> ring
/-- Parity characterization of `LinearMap.ker stdKleinDualVectorOpX`. -/
theorem mem_ker_stdKleinDualVectorOpX_iff (c : (ℤ × ℤ) → ℂ) :
    c ∈ LinearMap.ker stdKleinDualVectorOpX ↔
      ∀ (lam zeta : ℤ), (Even zeta → c (lam, zeta) = -c (-lam, zeta)) ∧
        (Odd zeta → c (lam, zeta) = c (-lam, zeta)) := by
  simpa [stdKleinDualVectorOpX] using mem_ker_stdKleinParityDualOp_iff (-1) c
/-- Parity characterization of `LinearMap.ker stdKleinDualVectorOpY`. -/
theorem mem_ker_stdKleinDualVectorOpY_iff (c : (ℤ × ℤ) → ℂ) :
    c ∈ LinearMap.ker stdKleinDualVectorOpY ↔
      ∀ (lam zeta : ℤ), (Even zeta → c (lam, zeta) = c (-lam, zeta)) ∧
        (Odd zeta → c (lam, zeta) = -c (-lam, zeta)) := by
  simpa [stdKleinDualVectorOpY] using mem_ker_stdKleinParityDualOp_iff 1 c
/-- Printed $(-1)^\zeta$-free formula for $\mathcal{L}_X^\star$ on $\mathbb{K}(1, 1, (1))$. -/
def printedStdKleinDualVectorOpX : ((ℤ × ℤ) → ℂ) →ₗ[ℂ] ((ℤ × ℤ) → ℂ) where
  toFun c p := (2 : ℂ)⁻¹ * (c (p.1, p.2) + c (-p.1, p.2))
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring
/-- Pointwise evaluation formula for `printedStdKleinDualVectorOpX`. -/
@[simp] theorem printedStdKleinDualVectorOpX_apply (c : (ℤ × ℤ) → ℂ) (p : ℤ × ℤ) :
    printedStdKleinDualVectorOpX c p = (2 : ℂ)⁻¹ * (c (p.1, p.2) + c (-p.1, p.2)) := by rfl
/-- Fourier coefficient sequence of $\cos(2\pi x) e^{\pi i y}$ at $(\lambda, \zeta) = (1, 1)$. -/
def stdKleinOddCosCoeff : (ℤ × ℤ) →₀ ℂ :=
  Finsupp.single (1, 1) ((2 : ℂ)⁻¹) + Finsupp.single (-1, 1) ((2 : ℂ)⁻¹)
/-- Erratum witness: `stdKleinOddCosCoeff` lies in `ker stdKleinDualVectorOpX` yet fails
`ker printedStdKleinDualVectorOpX`. -/
theorem stdKleinOddCosCoeff_mem_ker_and_printed_ne_zero :
    (⇑stdKleinOddCosCoeff : (ℤ × ℤ) → ℂ) ∈ LinearMap.ker stdKleinDualVectorOpX ∧
      printedStdKleinDualVectorOpX stdKleinOddCosCoeff (1, 1) ≠ 0 := by
  refine ⟨(mem_ker_stdKleinDualVectorOpX_iff _).mpr fun lam zeta ↦ ⟨fun hev ↦ ?_, fun _ ↦ ?_⟩, ?_⟩
  · simp [stdKleinOddCosCoeff, show (1 : ℤ) ≠ zeta from fun h ↦ absurd (h ▸ hev) (by decide)]
  · simp only [stdKleinOddCosCoeff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, show (1 : ℤ) = -lam ↔ (-1 : ℤ) = lam by omega,
      show (-1 : ℤ) = -lam ↔ (1 : ℤ) = lam by omega]; ring
  · simp only [printedStdKleinDualVectorOpX_apply, stdKleinOddCosCoeff, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply, Prod.mk.injEq, and_true]; norm_num
/-- Fourier coefficient sequence of $\sin(2\pi x) e^{\pi i y}$ at $(\lambda, \zeta) = (1, 1)$. -/
def stdKleinOddSinCoeff : (ℤ × ℤ) →₀ ℂ :=
  Finsupp.single (1, 1) ((2 * Complex.I)⁻¹) - Finsupp.single (-1, 1) ((2 * Complex.I)⁻¹)
/-- Converse erratum witness: `stdKleinOddSinCoeff` lies in `ker printedStdKleinDualVectorOpX`, yet
fails `ker stdKleinDualVectorOpX` and violates $X$-equivariance at $(x, y) = (1/4, 0)$. -/
theorem stdKleinOddSinCoeff_mem_printed_ker_and_not_equivariant :
    (⇑stdKleinOddSinCoeff : (ℤ × ℤ) → ℂ) ∈ LinearMap.ker printedStdKleinDualVectorOpX ∧
      stdKleinDualVectorOpX stdKleinOddSinCoeff (1, 1) ≠ 0 ∧
      Real.sin (2 * Real.pi * (-(1 / 4 : ℝ))) * Real.cos (Real.pi * (0 + 1)) ≠
        -(Real.sin (2 * Real.pi * (1 / 4 : ℝ)) * Real.cos (Real.pi * 0)) := by
  refine ⟨LinearMap.mem_ker.mpr ?_, ?_, ?_⟩
  · ext ⟨lam, zeta⟩; rw [Pi.zero_apply, printedStdKleinDualVectorOpX_apply]
    simp only [stdKleinOddSinCoeff, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
      Prod.mk.injEq, show (1 : ℤ) = -lam ↔ (-1 : ℤ) = lam by omega,
      show (-1 : ℤ) = -lam ↔ (1 : ℤ) = lam by omega]; ring
  · rw [show stdKleinDualVectorOpX stdKleinOddSinCoeff (1, 1) = (2 * Complex.I)⁻¹ by
      rw [stdKleinDualVectorOpX_apply, zpow_one]; simp [stdKleinOddSinCoeff]; ring]
    exact inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      show 2 * Real.pi * (-(1 / 4 : ℝ)) = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two, zero_add, mul_one, mul_zero, Real.cos_pi, Real.cos_zero]; norm_num
/-- Trigonometric mode $\sin(2\pi \lambda x) e^{\pi i \zeta y}$. -/
def stdKleinVectorSinMode (lam : ℕ) (zeta : ℤ) : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ) :=
  stdKleinInvFourier (Finsupp.single ((lam : ℤ), zeta) ((2 * Complex.I)⁻¹) -
    Finsupp.single (-(lam : ℤ), zeta) ((2 * Complex.I)⁻¹))
/-- Trigonometric mode $\cos(2\pi \lambda x) e^{\pi i \zeta y}$. -/
def stdKleinVectorCosMode (lam : ℕ) (zeta : ℤ) : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ) :=
  stdKleinInvFourier (Finsupp.single ((lam : ℤ), zeta) ((2 : ℂ)⁻¹) +
    Finsupp.single (-(lam : ℤ), zeta) ((2 : ℂ)⁻¹))
private lemma mFourier_stdKlein_euclid (m zeta : ℤ) (x y : EuclideanSpace ℝ (Fin 1)) :
    UnitAddTorus.mFourier (Sum.elim (fun _ ↦ m) (fun _ ↦ zeta)) (euclidToTorus (x, y)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * x 0) *
        Complex.exp (Real.pi * Complex.I * (zeta : ℂ) * y 0) := by
  simp only [mFourier_euclidToTorus, Complex.exp_add, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]; congr 1 <;> (congr 1; ring)
/-- Euclidean evaluation of `stdKleinVectorSinMode lam zeta` at `euclidToTorus (x, y)`. -/
@[simp, grind =] theorem stdKleinVectorSinMode_euclidToTorus (lam : ℕ) (zeta : ℤ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    stdKleinVectorSinMode lam zeta (euclidToTorus (x, y)) =
      Complex.sin (2 * Real.pi * (lam : ℂ) * x 0) *
        Complex.exp (Real.pi * Complex.I * (zeta : ℂ) * y 0) := by
  simp only [stdKleinVectorSinMode, map_sub, ContinuousMap.sub_apply, stdKleinInvFourier_single,
    mFourier_stdKlein_euclid, Int.cast_natCast, Int.cast_neg]
  rw [Complex.sin, show (2 * Real.pi * (lam : ℂ) * x 0) * Complex.I =
      2 * Real.pi * Complex.I * (lam : ℂ) * x 0 by ring,
    show -(2 * Real.pi * (lam : ℂ) * x 0) * Complex.I =
      2 * Real.pi * Complex.I * -(lam : ℂ) * x 0 by ring,
    show (2 * Complex.I : ℂ)⁻¹ = -Complex.I / 2 by
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num]; ring
/-- Euclidean evaluation of `stdKleinVectorCosMode lam zeta` at `euclidToTorus (x, y)`. -/
@[simp, grind =] theorem stdKleinVectorCosMode_euclidToTorus (lam : ℕ) (zeta : ℤ)
    (x y : EuclideanSpace ℝ (Fin 1)) :
    stdKleinVectorCosMode lam zeta (euclidToTorus (x, y)) =
      Complex.cos (2 * Real.pi * (lam : ℂ) * x 0) *
        Complex.exp (Real.pi * Complex.I * (zeta : ℂ) * y 0) := by
  simp only [stdKleinVectorCosMode, map_add, ContinuousMap.add_apply, stdKleinInvFourier_single,
    mFourier_stdKlein_euclid, Int.cast_natCast, Int.cast_neg]
  rw [Complex.cos, show (2 * Real.pi * (lam : ℂ) * x 0) * Complex.I =
      2 * Real.pi * Complex.I * (lam : ℂ) * x 0 by ring,
    show -(2 * Real.pi * (lam : ℂ) * x 0) * Complex.I =
      2 * Real.pi * Complex.I * -(lam : ℂ) * x 0 by ring]; ring
/-- Canonical $X$-mode generator for $(\lambda, \zeta) \in \mathbb{N} \times \mathbb{Z}$. -/
def stdKleinVectorXMode (lam : ℕ) (zeta : ℤ) : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ) :=
  if Even zeta then stdKleinVectorSinMode lam zeta else stdKleinVectorCosMode lam zeta
/-- Canonical $Y$-mode generator for $(\lambda, \zeta) \in \mathbb{N} \times \mathbb{Z}$. -/
def stdKleinVectorYMode (lam : ℕ) (zeta : ℤ) : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ) :=
  if Even zeta then stdKleinVectorCosMode lam zeta else stdKleinVectorSinMode lam zeta
private def stdKleinParityMode (evenSin : Bool) (lam : ℕ) (zeta : ℤ) :=
  if evenSin then stdKleinVectorXMode lam zeta else stdKleinVectorYMode lam zeta
private def stdKleinParitySign (evenSin : Bool) (zeta : ℤ) : ℂ :=
  if (if evenSin then Even zeta else Odd zeta) then -1 else 1
private def stdKleinParityScale (evenSin : Bool) (zeta : ℤ) : ℂ :=
  if (if evenSin then Even zeta else Odd zeta) then (2 * Complex.I)⁻¹ else (2 : ℂ)⁻¹
private def stdKleinParityCoeffGen (evenSin : Bool) (lam : ℕ) (zeta : ℤ) : (ℤ × ℤ) →₀ ℂ :=
  stdKleinParityScale evenSin zeta • (Finsupp.single ((lam : ℤ), zeta) 1 +
    stdKleinParitySign evenSin zeta • Finsupp.single (-(lam : ℤ), zeta) 1)
private lemma stdKleinParitySign_sq (evenSin : Bool) (zeta : ℤ) :
    stdKleinParitySign evenSin zeta * stdKleinParitySign evenSin zeta = 1 := by
  unfold stdKleinParitySign; split_ifs <;> norm_num
private lemma stdKleinParitySign_eq_eps_zpow (evenSin : Bool) (zeta : ℤ) :
    (if evenSin then (-1 : ℂ) else 1) * (-1 : ℂ) ^ zeta = stdKleinParitySign evenSin zeta := by
  unfold stdKleinParitySign; cases evenSin <;> rcases Int.even_or_odd zeta with h | h <;>
    simp [h, h.neg_one_zpow, Int.not_even_iff_odd, Int.not_odd_iff_even]
private lemma stdKleinParityScale_ne_zero (evenSin : Bool) (zeta : ℤ) :
    stdKleinParityScale evenSin zeta ≠ 0 := by
  unfold stdKleinParityScale; split_ifs <;> simp [Complex.I_ne_zero]
private lemma stdKleinInvFourier_parityCoeffGen (evenSin : Bool) (lam : ℕ) (zeta : ℤ) :
    stdKleinInvFourier (stdKleinParityCoeffGen evenSin lam zeta) =
      stdKleinParityMode evenSin lam zeta := by
  have hcoeff : stdKleinParityCoeffGen evenSin lam zeta =
      if (if evenSin then Even zeta else Odd zeta) then
        Finsupp.single ((lam : ℤ), zeta) ((2 * Complex.I)⁻¹) -
          Finsupp.single (-(lam : ℤ), zeta) ((2 * Complex.I)⁻¹)
      else Finsupp.single ((lam : ℤ), zeta) ((2 : ℂ)⁻¹) +
        Finsupp.single (-(lam : ℤ), zeta) ((2 : ℂ)⁻¹) := by
    unfold stdKleinParityCoeffGen stdKleinParityScale stdKleinParitySign
    by_cases hp : (if evenSin then Even zeta else Odd zeta)
    · simp only [hp, ↓reduceIte, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, mul_neg_one]
      rw [Finsupp.single_neg, sub_eq_add_neg]
    · simp only [hp, ↓reduceIte, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hcoeff]; unfold stdKleinParityMode stdKleinVectorXMode stdKleinVectorYMode
    stdKleinVectorSinMode stdKleinVectorCosMode
  cases evenSin <;> rcases Int.even_or_odd zeta with h | h
  · simp [Int.not_odd_iff_even.mpr h, h]
  · simp [h, Int.not_even_iff_odd.mpr h]
  · simp [h]
  · simp [Int.not_even_iff_odd.mpr h]
private lemma stdKleinParityCoeffGen_mem_ker (evenSin : Bool) (lam : ℕ) (zeta : ℤ) :
    stdKleinParityCoeffGen evenSin lam zeta ∈
      LinearMap.ker (stdKleinParityDualOpFinsupp (if evenSin then -1 else 1)) := by
  rw [LinearMap.mem_ker]; ext ⟨m, z⟩; rw [Finsupp.zero_apply, stdKleinParityDualOpFinsupp_apply]
  change (2 : ℂ)⁻¹ * (stdKleinParityCoeffGen evenSin lam zeta (m, z) -
    (if evenSin then (-1 : ℂ) else 1) * (-1 : ℂ) ^ z *
      stdKleinParityCoeffGen evenSin lam zeta (-m, z)) = 0
  rw [stdKleinParitySign_eq_eps_zpow]; rcases eq_or_ne zeta z with rfl | hzz
  · have hneg : stdKleinParityCoeffGen evenSin lam zeta (-m, zeta) =
        stdKleinParitySign evenSin zeta * stdKleinParityCoeffGen evenSin lam zeta (m, zeta) := by
      simp only [stdKleinParityCoeffGen, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply,
        Pi.add_apply, Finsupp.single_apply, Prod.mk.injEq, and_true, smul_eq_mul,
        show (lam : ℤ) = -m ↔ -(lam : ℤ) = m by omega,
        show -(lam : ℤ) = -m ↔ (lam : ℤ) = m by omega]
      have hs2 := stdKleinParitySign_sq evenSin zeta
      set α := stdKleinParityScale evenSin zeta; set s := stdKleinParitySign evenSin zeta
      split_ifs <;> first | linear_combination -α * hs2 | ring
    rw [hneg, ← mul_assoc, stdKleinParitySign_sq, one_mul, sub_self, mul_zero]
  · simp [stdKleinParityCoeffGen, hzz]
private lemma linearIndependent_stdKleinParityCoeffGen (evenSin : Bool) :
    LinearIndependent ℂ
      (fun idx : {p : ℕ × ℤ // (if evenSin then Odd p.2 else Even p.2) ∨ 0 < p.1} ↦
        stdKleinParityCoeffGen evenSin idx.1.1 idx.1.2) := by
  rw [linearIndependent_iff']; intro s g hg idx hidx
  have heval := congr_arg (Finsupp.lapply (R := ℂ) ((idx.1.1 : ℤ), idx.1.2)) hg
  rw [map_zero, map_sum] at heval; simp only [Finsupp.lapply_apply] at heval
  rw [Finset.sum_eq_single idx] at heval
  · simp only [Finsupp.smul_apply, smul_eq_mul] at heval
    refine (mul_eq_zero.mp heval).resolve_right ?_
    by_cases hlam : idx.1.1 = 0
    · have hp := idx.2.resolve_right (by omega)
      have hnot : ¬(if evenSin then Even idx.1.2 else Odd idx.1.2) := by
        cases evenSin; (· exact Int.not_odd_iff_even.mpr hp); (· exact Int.not_even_iff_odd.mpr hp)
      rw [show stdKleinParityCoeffGen evenSin idx.1.1 idx.1.2 ((idx.1.1 : ℤ), idx.1.2) =
        stdKleinParityScale evenSin idx.1.2 * 2 by
          simp [stdKleinParityCoeffGen, stdKleinParitySign, hlam, hnot]; ring]
      exact mul_ne_zero (stdKleinParityScale_ne_zero evenSin idx.1.2) two_ne_zero
    · rw [show stdKleinParityCoeffGen evenSin idx.1.1 idx.1.2 ((idx.1.1 : ℤ), idx.1.2) =
        stdKleinParityScale evenSin idx.1.2 by simp [stdKleinParityCoeffGen, hlam]]
      exact stdKleinParityScale_ne_zero evenSin idx.1.2
  · intro idx' _ hne'; simp only [Finsupp.smul_apply, smul_eq_mul]
    have hne_pair : (idx.1.1 : ℤ).natAbs ≠ idx'.1.1 ∨ idx.1.2 ≠ idx'.1.2 := by
      by_contra hcon; push Not at hcon
      exact hne' (Subtype.ext (Prod.ext (hcon.1.symm.trans (Int.natAbs_natCast _)) hcon.2.symm))
    rcases hne_pair with hm | hz
    · simp [stdKleinParityCoeffGen, show (idx'.1.1 : ℤ) ≠ idx.1.1 by omega,
        show -(idx'.1.1 : ℤ) ≠ idx.1.1 by omega]
    · simp [stdKleinParityCoeffGen, hz.symm]
  · intro hnot; exact (hnot hidx).elim
private lemma ker_stdKleinParityDualOpFinsupp_le_span (evenSin : Bool) :
    LinearMap.ker (stdKleinParityDualOpFinsupp (if evenSin then -1 else 1)) ≤
      Submodule.span ℂ
        (Set.range fun idx : {p : ℕ × ℤ // (if evenSin then Odd p.2 else Even p.2) ∨ 0 < p.1} ↦
          stdKleinParityCoeffGen evenSin idx.1.1 idx.1.2) := by
  let S := Submodule.span ℂ
    (Set.range fun idx : {p : ℕ × ℤ // (if evenSin then Odd p.2 else Even p.2) ∨ 0 < p.1} ↦
      stdKleinParityCoeffGen evenSin idx.1.1 idx.1.2)
  let P := LinearMap.id - stdKleinParityDualOpFinsupp (if evenSin then -1 else 1)
  have hP : ∀ d : (ℤ × ℤ) →₀ ℂ, P d ∈ S := fun d ↦ by
    induction d using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact S.zero_mem
    | add d₁ d₂ h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
    | single q v =>
      rcases q with ⟨m, z⟩
      have hsingle : P (Finsupp.single (m, z) v) = ((2 : ℂ)⁻¹ * v) •
          (Finsupp.single (m, z) 1 + stdKleinParitySign evenSin z • Finsupp.single (-m, z) 1) := by
        ext ⟨a, b⟩
        simp only [P, LinearMap.sub_apply, LinearMap.id_coe, id_eq, Finsupp.coe_sub, Pi.sub_apply,
          stdKleinParityDualOpFinsupp_apply, stdKleinParityDualOp, LinearMap.coe_mk, AddHom.coe_mk,
          stdKleinParitySign_eq_eps_zpow, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply,
          Pi.add_apply, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul,
          show (-m = a) ↔ (m = -a) by omega]
        rcases eq_or_ne z b with rfl | hb
        · simp only [and_true]; split_ifs <;> ring
        · simp [hb]
      rw [hsingle]; refine S.smul_mem _ ?_
      by_cases hvalid : (if evenSin then Odd z else Even z) ∨ 0 < m.natAbs
      · set n := m.natAbs
        have hgen : stdKleinParityScale evenSin z • (Finsupp.single ((n : ℤ), z) 1 +
            stdKleinParitySign evenSin z • Finsupp.single (-(n : ℤ), z) 1) ∈ S :=
          Submodule.subset_span ⟨⟨(n, z), hvalid⟩, rfl⟩
        have hbase : Finsupp.single ((n : ℤ), z) 1 +
            stdKleinParitySign evenSin z • Finsupp.single (-(n : ℤ), z) 1 ∈ S := by
          have hsm := S.smul_mem (stdKleinParityScale evenSin z)⁻¹ hgen
          rwa [smul_smul, inv_mul_cancel₀ (stdKleinParityScale_ne_zero evenSin z), one_smul] at hsm
        rcases Int.natAbs_eq m with hm | hm; (· rwa [hm])
        rw [hm, neg_neg, show Finsupp.single (-(n : ℤ), z) (1 : ℂ) +
            stdKleinParitySign evenSin z • Finsupp.single ((n : ℤ), z) 1 =
            stdKleinParitySign evenSin z • (Finsupp.single ((n : ℤ), z) 1 +
              stdKleinParitySign evenSin z • Finsupp.single (-(n : ℤ), z) 1) by
          rw [smul_add, smul_smul, stdKleinParitySign_sq, one_smul, add_comm]]
        exact S.smul_mem _ hbase
      · push Not at hvalid; have hm0 : m = 0 := by omega
        have hs : stdKleinParitySign evenSin z = -1 := by
          unfold stdKleinParitySign; cases evenSin
          · simp [Int.not_even_iff_odd.mp hvalid.1]
          · simp [Int.not_odd_iff_even.mp hvalid.1]
        rw [hm0, neg_zero, hs, neg_one_smul, add_neg_cancel]; exact S.zero_mem
  intro c hc; exact (by simp [P, LinearMap.mem_ker.mp hc] : P c = c) ▸ hP c
/-- Index subtype of non-vanishing $X$-modes on $\mathbb{K}(1, 1, (1))$. -/
abbrev StdKleinXModeIdx : Type := {p : ℕ × ℤ // Odd p.2 ∨ 0 < p.1}
/-- Index subtype of non-vanishing $Y$-modes on $\mathbb{K}(1, 1, (1))$. -/
abbrev StdKleinYModeIdx : Type := {p : ℕ × ℤ // Even p.2 ∨ 0 < p.1}
/-- Submodule of finitely supported equivariant $X$-component trigonometric polynomials. -/
def stdKleinTrigXSubmodule : Submodule ℂ C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ) :=
  (LinearMap.ker stdKleinDualVectorOpXFinsupp).map stdKleinInvFourier
/-- Submodule of finitely supported invariant $Y$-component trigonometric polynomials. -/
def stdKleinTrigYSubmodule : Submodule ℂ C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ) :=
  (LinearMap.ker stdKleinDualVectorOpYFinsupp).map stdKleinInvFourier
private lemma span_stdKleinVectorModes_of_parity (evenSin : Bool) :
    Submodule.span ℂ
        (({f | ∃ (lam : ℕ) (zeta : ℤ), (if evenSin then Even zeta else Odd zeta) ∧
            f = stdKleinVectorSinMode lam zeta} ∪
          {f | ∃ (lam : ℕ) (zeta : ℤ), (if evenSin then Odd zeta else Even zeta) ∧
            f = stdKleinVectorCosMode lam zeta}) :
          Set C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) =
      (LinearMap.ker (stdKleinParityDualOpFinsupp (if evenSin then -1 else 1))).map
        stdKleinInvFourier := by
  rw [show (({f | ∃ (lam : ℕ) (zeta : ℤ), (if evenSin then Even zeta else Odd zeta) ∧
        f = stdKleinVectorSinMode lam zeta} ∪
      {f | ∃ (lam : ℕ) (zeta : ℤ), (if evenSin then Odd zeta else Even zeta) ∧
        f = stdKleinVectorCosMode lam zeta}) : Set C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) =
      Set.range (fun p : ℕ × ℤ ↦ stdKleinParityMode evenSin p.1 p.2) by
    ext f; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, Prod.exists,
      stdKleinParityMode, stdKleinVectorXMode, stdKleinVectorYMode]
    refine ⟨fun h ↦ by rcases h with ⟨l, z, _, rfl⟩ | ⟨l, z, _, rfl⟩ <;>
        exact ⟨l, z, by cases evenSin <;> simp_all [Int.not_even_iff_odd]⟩, fun ⟨l, z, h⟩ ↦ ?_⟩
    subst h; cases evenSin <;> rcases Int.even_or_odd z with h | h
    · exact Or.inr ⟨l, z, h, by simp [h]⟩
    · exact Or.inl ⟨l, z, h, by simp [Int.not_even_iff_odd.mpr h]⟩
    · exact Or.inl ⟨l, z, h, by simp [h]⟩
    · exact Or.inr ⟨l, z, h, by simp [Int.not_even_iff_odd.mpr h]⟩]
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]; intro p
    exact ⟨stdKleinParityCoeffGen evenSin p.1 p.2, stdKleinParityCoeffGen_mem_ker evenSin p.1 p.2,
      stdKleinInvFourier_parityCoeffGen evenSin p.1 p.2⟩
  · rintro _ ⟨c, hc, rfl⟩
    have hc' : c ∈ Submodule.span ℂ
        (Set.range fun p : ℕ × ℤ ↦ stdKleinParityCoeffGen evenSin p.1 p.2) :=
      Submodule.span_mono (by rintro _ ⟨idx, rfl⟩; exact ⟨idx.1, rfl⟩)
        (ker_stdKleinParityDualOpFinsupp_le_span evenSin hc)
    rw [show Submodule.span ℂ (Set.range fun p : ℕ × ℤ ↦ stdKleinParityMode evenSin p.1 p.2) =
        Submodule.map stdKleinInvFourier (Submodule.span ℂ
          (Set.range fun p : ℕ × ℤ ↦ stdKleinParityCoeffGen evenSin p.1 p.2)) by
      rw [Submodule.map_span, ← Set.range_comp]; exact congrArg (Submodule.span ℂ)
        (congrArg Set.range
          (funext fun p ↦ (stdKleinInvFourier_parityCoeffGen evenSin p.1 p.2).symm))]
    exact ⟨c, hc', rfl⟩
/-- Exact span equality for $X$-component Fourier modes on $\mathbb{K}(1, 1, (1))$. -/
theorem span_stdKleinVectorXModes_eq :
    Submodule.span ℂ
        (({f | ∃ (lam : ℕ) (zeta : ℤ), Even zeta ∧ f = stdKleinVectorSinMode lam zeta} ∪
          {f | ∃ (lam : ℕ) (zeta : ℤ), Odd zeta ∧ f = stdKleinVectorCosMode lam zeta}) :
          Set C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) = stdKleinTrigXSubmodule := by
  simpa [stdKleinTrigXSubmodule, stdKleinDualVectorOpXFinsupp] using
    span_stdKleinVectorModes_of_parity true
/-- Exact span equality for $Y$-component Fourier modes on $\mathbb{K}(1, 1, (1))$. -/
theorem span_stdKleinVectorYModes_eq :
    Submodule.span ℂ
        (({f | ∃ (lam : ℕ) (zeta : ℤ), Even zeta ∧ f = stdKleinVectorCosMode lam zeta} ∪
          {f | ∃ (lam : ℕ) (zeta : ℤ), Odd zeta ∧ f = stdKleinVectorSinMode lam zeta}) :
          Set C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) = stdKleinTrigYSubmodule := by
  simpa [Set.union_comm, stdKleinTrigYSubmodule, stdKleinDualVectorOpYFinsupp] using
    span_stdKleinVectorModes_of_parity false
private def stdKleinParityModeBasis (evenSin : Bool) :
    Module.Basis {p : ℕ × ℤ // (if evenSin then Odd p.2 else Even p.2) ∨ 0 < p.1} ℂ
      ((LinearMap.ker (stdKleinParityDualOpFinsupp (if evenSin then -1 else 1))).map
        stdKleinInvFourier) :=
  let M := (LinearMap.ker (stdKleinParityDualOpFinsupp (if evenSin then -1 else 1))).map
    stdKleinInvFourier
  let v : {p : ℕ × ℤ // (if evenSin then Odd p.2 else Even p.2) ∨ 0 < p.1} → M := fun idx ↦
    ⟨stdKleinParityMode evenSin idx.1.1 idx.1.2, ⟨stdKleinParityCoeffGen evenSin idx.1.1 idx.1.2,
      stdKleinParityCoeffGen_mem_ker evenSin idx.1.1 idx.1.2,
      stdKleinInvFourier_parityCoeffGen evenSin idx.1.1 idx.1.2⟩⟩
  have hcomp : Subtype.val ∘ v =
      stdKleinInvFourier ∘ fun idx ↦ stdKleinParityCoeffGen evenSin idx.1.1 idx.1.2 :=
    funext fun idx ↦ (stdKleinInvFourier_parityCoeffGen evenSin idx.1.1 idx.1.2).symm
  Module.Basis.mk
    ((LinearMap.linearIndependent_iff M.subtype (Submodule.ker_subtype _)).mp
      (hcomp ▸ (LinearMap.linearIndependent_iff stdKleinInvFourier
        (LinearMap.ker_eq_bot.mpr stdKleinInvFourier_injective)).mpr
        (linearIndependent_stdKleinParityCoeffGen evenSin)))
    (by
      rintro ⟨f, c, hc, rfl⟩ _
      have hmem : stdKleinInvFourier c ∈ Submodule.map M.subtype (Submodule.span ℂ (Set.range v)) :=
        by rw [Submodule.map_span, ← Set.range_comp,
             show (M.subtype : M → _) ∘ v = Subtype.val ∘ v from rfl, hcomp, Set.range_comp,
             ← Submodule.map_span]
           exact ⟨c, ker_stdKleinParityDualOpFinsupp_le_span evenSin hc, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ := hmem
      exact (Subtype.ext hy_eq : y = ⟨stdKleinInvFourier c, c, hc, rfl⟩) ▸ hy)
/-- Linearly independent `Module.Basis` for `stdKleinTrigXSubmodule`. -/
def stdKleinXModeBasis : Module.Basis StdKleinXModeIdx ℂ stdKleinTrigXSubmodule :=
  stdKleinParityModeBasis true
/-- Coercion of `stdKleinXModeBasis` vectors to `stdKleinVectorXMode`. -/
@[simp] theorem stdKleinXModeBasis_apply (idx : StdKleinXModeIdx) :
    (stdKleinXModeBasis idx : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) =
      stdKleinVectorXMode idx.1.1 idx.1.2 := by
  change (stdKleinParityModeBasis true idx : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) = _
  rw [stdKleinParityModeBasis, Module.Basis.mk_apply]; rfl
/-- Linearly independent `Module.Basis` for `stdKleinTrigYSubmodule`. -/
def stdKleinYModeBasis : Module.Basis StdKleinYModeIdx ℂ stdKleinTrigYSubmodule :=
  stdKleinParityModeBasis false
/-- Coercion of `stdKleinYModeBasis` vectors to `stdKleinVectorYMode`. -/
@[simp] theorem stdKleinYModeBasis_apply (idx : StdKleinYModeIdx) :
    (stdKleinYModeBasis idx : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) =
      stdKleinVectorYMode idx.1.1 idx.1.2 := by
  change (stdKleinParityModeBasis false idx : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) = _
  rw [stdKleinParityModeBasis, Module.Basis.mk_apply]; rfl
/-- Two-component complex Fourier vector mode on `UnitAddTorus (Fin 1 ⊕ Fin 1)`. -/
def stdKleinTwoComponentMode (lam : ℕ) (zeta : ℤ) (r s : ℂ)
    (z : UnitAddTorus (Fin 1 ⊕ Fin 1)) : Fin 1 ⊕ Fin 1 → ℂ :=
  Sum.elim (fun _ ↦ r * stdKleinVectorXMode lam zeta z)
    (fun _ ↦ s * stdKleinVectorYMode lam zeta z)
/-- Euclidean evaluation of `stdKleinTwoComponentMode` for even $\zeta$. -/
theorem stdKleinTwoComponentMode_euclidToTorus_of_even (lam : ℕ) {zeta : ℤ} (hzeta : Even zeta)
    (r s : ℂ) (x y : EuclideanSpace ℝ (Fin 1)) :
    stdKleinTwoComponentMode lam zeta r s (euclidToTorus (x, y)) = Sum.elim
      (fun _ ↦ r * Complex.sin (2 * Real.pi * (lam : ℂ) * x 0) *
        Complex.exp (Real.pi * Complex.I * (zeta : ℂ) * y 0))
      (fun _ ↦ s * Complex.cos (2 * Real.pi * (lam : ℂ) * x 0) *
        Complex.exp (Real.pi * Complex.I * (zeta : ℂ) * y 0)) := by
  ext t; rcases t with i | j <;>
    simp [stdKleinTwoComponentMode, stdKleinVectorXMode, stdKleinVectorYMode, hzeta, mul_assoc]
/-- Euclidean evaluation of `stdKleinTwoComponentMode` for odd $\zeta$. -/
theorem stdKleinTwoComponentMode_euclidToTorus_of_odd (lam : ℕ) {zeta : ℤ} (hzeta : Odd zeta)
    (r s : ℂ) (x y : EuclideanSpace ℝ (Fin 1)) :
    stdKleinTwoComponentMode lam zeta r s (euclidToTorus (x, y)) = Sum.elim
      (fun _ ↦ r * Complex.cos (2 * Real.pi * (lam : ℂ) * x 0) *
        Complex.exp (Real.pi * Complex.I * (zeta : ℂ) * y 0))
      (fun _ ↦ s * Complex.sin (2 * Real.pi * (lam : ℂ) * x 0) *
        Complex.exp (Real.pi * Complex.I * (zeta : ℂ) * y 0)) := by
  have hnot : ¬ Even zeta := Int.not_even_iff_odd.mpr hzeta
  ext t; rcases t with i | j <;>
    simp [stdKleinTwoComponentMode, stdKleinVectorXMode, stdKleinVectorYMode, hnot, mul_assoc]
private lemma stdKleinTwoComponentMode_equivariant (lam : ℕ) (zeta : ℤ) (r s : ℂ)
    (β : Multiplicative (Fin 1 → ZMod 2)) (z : UnitAddTorus (Fin 1 ⊕ Fin 1)) :
    stdKleinTwoComponentMode lam zeta r s (kleinTorusAction (diagonalKleinTwist stdKleinMatrix)
        (diagonalKleinTwist_sq stdKleinMatrix) β z) =
      ((kleinTorusMatrixHom (diagonalKleinTwist stdKleinMatrix)
          (diagonalKleinTwist_sq stdKleinMatrix) β).1.map (Int.cast : ℤ → ℂ)).mulVec
        (stdKleinTwoComponentMode lam zeta r s z) := by
  have hβ : β = 1 ∨ β = stdKleinBeta1 := by
    have hmem := Finset.mem_univ β; rw [stdKleinBeta_univ] at hmem; simpa using hmem
  rcases hβ with rfl | rfl; (· simp)
  obtain ⟨⟨x, y⟩, rfl⟩ := euclidToTorus_surjective z
  let ones : Fin 1 → ℤ := fun _ ↦ 1
  have hact : kleinTorusAction (diagonalKleinTwist stdKleinMatrix)
      (diagonalKleinTwist_sq stdKleinMatrix) stdKleinBeta1 (euclidToTorus (x, y)) =
      euclidToTorus (glIntAction (diagonalKleinTwist stdKleinMatrix
        (Multiplicative.ofAdd ones)) x, y + intVec ones) :=
    kleinTorusAction_ofAdd_euclidToTorus _ _ ones x y
  have hmat : ∀ v : Fin 1 ⊕ Fin 1 → ℂ, ((kleinTorusMatrixHom (diagonalKleinTwist stdKleinMatrix)
      (diagonalKleinTwist_sq stdKleinMatrix) stdKleinBeta1).1.map (Int.cast : ℤ → ℂ)).mulVec v =
      Sum.elim (fun _ ↦ -v (Sum.inl 0)) (fun _ ↦ v (Sum.inr 0)) := fun v ↦ by
    ext t; rcases t with i | j
    · fin_cases i; rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [modTwo_stdKlein_beta1]
    · fin_cases j; rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp
  have hx0 : glIntAction (diagonalKleinTwist stdKleinMatrix (Multiplicative.ofAdd ones)) x 0 =
      -x 0 := by
    rw [glIntAction_diagonalKleinTwist_apply]
    have hval : ZMod.val (1 : ZMod 2) = 1 := rfl
    simp [ones, Matrix.mulVec, dotProduct, hval]
  have hexp_y : Complex.exp (Real.pi * Complex.I * (zeta : ℂ) *
      (((y + intVec ones : EuclideanSpace ℝ (Fin 1)) 0 : ℝ) : ℂ)) =
      (-1 : ℂ) ^ zeta * Complex.exp (Real.pi * Complex.I * (zeta : ℂ) * y 0) := by
    rw [PiLp.add_apply, intVec_apply, show (ones 0 : ℝ) = 1 by simp [ones],
      Complex.ofReal_add, Complex.ofReal_one, mul_add, Complex.exp_add, mul_one, mul_comm,
      show Real.pi * Complex.I * (zeta : ℂ) = (zeta : ℂ) * (Real.pi * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hact, hmat]; rcases Int.even_or_odd zeta with hev | hodd
  · rw [stdKleinTwoComponentMode_euclidToTorus_of_even lam hev,
      stdKleinTwoComponentMode_euclidToTorus_of_even lam hev, hx0, hexp_y, hev.neg_one_zpow]
    ext t; rcases t with i | j <;> simp [Complex.sin_neg, Complex.cos_neg]
  · rw [stdKleinTwoComponentMode_euclidToTorus_of_odd lam hodd,
      stdKleinTwoComponentMode_euclidToTorus_of_odd lam hodd, hx0, hexp_y, hodd.neg_one_zpow]
    ext t; rcases t with i | j <;> simp [Complex.sin_neg, Complex.cos_neg]
/-- Real-valued finite Fourier vector field on `UnitAddTorus (Fin 1 ⊕ Fin 1)`. -/
def stdKleinFourierVectorFieldTorus (S : Finset (ℕ × ℤ)) (r s : ℕ → ℤ → ℂ)
    (z : UnitAddTorus (Fin 1 ⊕ Fin 1)) (t : Fin 1 ⊕ Fin 1) : ℝ :=
  (∑ p ∈ S, stdKleinTwoComponentMode p.1 p.2 (r p.1 p.2) (s p.1 p.2) z t).re
/-- Any finite Fourier combination `stdKleinFourierVectorFieldTorus S r s` is equivariant. -/
theorem isTorusKleinEquivariantVectorField_stdKleinFourierVectorFieldTorus
    (S : Finset (ℕ × ℤ)) (r s : ℕ → ℤ → ℂ) :
    IsTorusKleinEquivariantVectorField (diagonalKleinTwist stdKleinMatrix)
      (diagonalKleinTwist_sq stdKleinMatrix) (stdKleinFourierVectorFieldTorus S r s) := by
  intro β z; ext t
  simp only [stdKleinFourierVectorFieldTorus, stdKleinTwoComponentMode_equivariant,
    Complex.re_sum, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
private lemma contMDiff_stdKleinInvFourier (c : (ℤ × ℤ) →₀ ℂ) :
    ContMDiff (KleinTorusModel 1 1) 𝓘(ℝ, ℂ) ∞ (stdKleinInvFourier c) := by
  induction c using Finsupp.induction_linear with
  | zero => exact (contMDiff_const (c := (0 : ℂ))).congr fun _ ↦ by simp
  | add c₁ c₂ ih₁ ih₂ => exact (ih₁.add ih₂).congr fun _ ↦ by simp [map_add]
  | single p v =>
    rw [show (⇑(stdKleinInvFourier (Finsupp.single p v)) : UnitAddTorus (Fin 1 ⊕ Fin 1) → ℂ) =
      fun z ↦ (ContinuousLinearMap.mul ℝ ℂ v)
        (UnitAddTorus.mFourier (Sum.elim (fun _ ↦ p.1) (fun _ ↦ p.2)) z) by
        ext z; rw [stdKleinInvFourier_single, ContinuousLinearMap.mul_apply', mul_comm]]
    refine (ContinuousLinearMap.mul ℝ ℂ v).contDiff.contMDiff.comp
      (((isLocalDiffeomorph_torusPiCoe (k₁ := 1) (k₂ := 1) ∞).contMDiff_comp_iff
        TauCeti.UnitAddTorus.surjective_coe le_rfl).mp ?_)
    rw [show (UnitAddTorus.mFourier (Sum.elim (fun _ ↦ p.1) (fun _ ↦ p.2))) ∘
        (fun (t : Fin 1 ⊕ Fin 1 → ℝ) s ↦ (t s : UnitAddCircle)) =
        fun t : Fin 1 ⊕ Fin 1 → ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin 1 ⊕ Fin 1, ((Sum.elim (fun _ ↦ p.1) (fun _ ↦ p.2) i : ℤ) : ℂ) * (t i : ℂ)) from
      funext fun t ↦ TauCeti.UnitAddTorus.mFourier_coe_apply _ t, contMDiff_iff_contDiff]
    exact Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun i _ ↦
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ⊕ Fin 1 ↦ ℝ) i).contDiff)))
/-- Smoothness (`ContMDiff ... ∞`) of `stdKleinFourierVectorFieldTorus S r s`. -/
theorem contMDiff_stdKleinFourierVectorFieldTorus (S : Finset (ℕ × ℤ)) (r s : ℕ → ℤ → ℂ) :
    ContMDiff (KleinTorusModel 1 1) 𝓘(ℝ, Fin 1 ⊕ Fin 1 → ℝ) ∞
      (stdKleinFourierVectorFieldTorus S r s) := by
  rw [contMDiff_pi_module_iff]; rintro (i | j)
  · rw [Subsingleton.elim i 0, show (fun z ↦ stdKleinFourierVectorFieldTorus S r s z (Sum.inl 0)) =
      Complex.reCLM ∘ ⇑(stdKleinInvFourier (∑ p ∈ S, r p.1 p.2 •
        stdKleinParityCoeffGen true p.1 p.2)) by
        ext z; simp [stdKleinFourierVectorFieldTorus, stdKleinTwoComponentMode, map_sum,
          stdKleinInvFourier_parityCoeffGen, stdKleinParityMode]]
    exact Complex.reCLM.contDiff.contMDiff.comp (contMDiff_stdKleinInvFourier _)
  · rw [Subsingleton.elim j 0, show (fun z ↦ stdKleinFourierVectorFieldTorus S r s z (Sum.inr 0)) =
      Complex.reCLM ∘ ⇑(stdKleinInvFourier (∑ p ∈ S, s p.1 p.2 •
        stdKleinParityCoeffGen false p.1 p.2)) by
        ext z; simp [stdKleinFourierVectorFieldTorus, stdKleinTwoComponentMode, map_sum,
          stdKleinInvFourier_parityCoeffGen, stdKleinParityMode]]
    exact Complex.reCLM.contDiff.contMDiff.comp (contMDiff_stdKleinInvFourier _)
/-- Pushforward of `stdKleinFourierVectorFieldTorus` to `DiagonalKleinBottle stdKleinMatrix`. -/
def stdKleinFourierVectorField (S : Finset (ℕ × ℤ)) (r s : ℕ → ℤ → ℂ)
    (w : GeneralizedKleinBottle (diagonalKleinTwist stdKleinMatrix)) :
    TangentSpace (KleinBottleModel 1 1) w :=
  torusPushforwardVectorField (diagonalKleinTwist stdKleinMatrix)
    (diagonalKleinTwist_sq stdKleinMatrix) (stdKleinFourierVectorFieldTorus S r s)
    (isTorusKleinEquivariantVectorField_stdKleinFourierVectorFieldTorus S r s) w
/-- Pulling back `stdKleinFourierVectorField S r s` recovers `stdKleinFourierVectorFieldTorus`. -/
@[simp, grind =] theorem pullback_stdKleinFourierVectorField (S : Finset (ℕ × ℤ))
    (r s : ℕ → ℤ → ℂ) :
    torusPullbackVectorField (diagonalKleinTwist stdKleinMatrix)
      (diagonalKleinTwist_sq stdKleinMatrix) (stdKleinFourierVectorField S r s) =
      stdKleinFourierVectorFieldTorus S r s :=
  torusPullback_torusPushforwardVectorField _ _
    (isTorusKleinEquivariantVectorField_stdKleinFourierVectorFieldTorus S r s)
/-- `stdKleinFourierVectorField S r s` is $C^\infty$ on `DiagonalKleinBottle stdKleinMatrix`. -/
theorem contMDiff_stdKleinFourierVectorField (S : Finset (ℕ × ℤ)) (r s : ℕ → ℤ → ℂ) :
    ContMDiff (KleinBottleModel 1 1) (KleinBottleModel 1 1).tangent ∞
      (fun w ↦ (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) w
        (stdKleinFourierVectorField S r s w) :
        TangentBundle (KleinBottleModel 1 1) (DiagonalKleinBottle stdKleinMatrix))) :=
  (contMDiff_torusPushforwardVectorField_iff _ _
    (isTorusKleinEquivariantVectorField_stdKleinFourierVectorFieldTorus S r s)).mpr
    (contMDiff_stdKleinFourierVectorFieldTorus S r s)
private lemma stdKlein_coord_re {P : ℕ × ℤ → Prop} [DecidablePred P]
    {M : Submodule ℂ C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)}
    (b : Module.Basis {p : ℕ × ℤ // P p} ℂ M)
    (mode : ℕ → ℤ → C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ))
    (hb : ∀ idx, (b idx : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) = mode idx.1.1 idx.1.2)
    {F : UnitAddTorus (Fin 1 ⊕ Fin 1) → ℝ} (hFc : Continuous fun z ↦ (F z : ℂ))
    (hF : (⟨_, hFc⟩ : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) ∈ M)
    (U : Finset (ℕ × ℤ)) (hU : (b.repr ⟨⟨_, hFc⟩, hF⟩).support.image Subtype.val ⊆ U)
    (z : UnitAddTorus (Fin 1 ⊕ Fin 1)) :
    F z =
      (∑ p ∈ U, (if h : P p then b.repr ⟨⟨_, hFc⟩, hF⟩ ⟨p, h⟩ else 0) * mode p.1 p.2 z).re := by
  have hf := congrArg (fun f : M ↦ (f.1 z).re) (b.linearCombination_repr ⟨⟨_, hFc⟩, hF⟩)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul,
    ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hb, ContinuousMap.coe_mk, Complex.ofReal_re] at hf
  rw [← hf, Complex.re_sum, Complex.re_sum, ← Finset.sum_subset hU (fun p _ hp ↦ by
    split_ifs with h
    · rw [Finsupp.notMem_support_iff.mp fun m ↦ hp (Finset.mem_image_of_mem _ m)]; simp
    · simp), Finset.sum_image Subtype.val_injective.injOn]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg Complex.re (by simp [x.2])
/-- Every real-valued `(X, Y)` with complexifications in `stdKleinTrigXSubmodule` and
`stdKleinTrigYSubmodule` is represented by `stdKleinFourierVectorFieldTorus S r s`. -/
theorem exists_stdKleinFourierVectorFieldTorus_eq_of_mem {X Y : UnitAddTorus (Fin 1 ⊕ Fin 1) → ℝ}
    (hXc : Continuous fun z ↦ (X z : ℂ)) (hYc : Continuous fun z ↦ (Y z : ℂ))
    (hX : (⟨_, hXc⟩ : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) ∈ stdKleinTrigXSubmodule)
    (hY : (⟨_, hYc⟩ : C(UnitAddTorus (Fin 1 ⊕ Fin 1), ℂ)) ∈ stdKleinTrigYSubmodule) :
    ∃ (S : Finset (ℕ × ℤ)) (r s : ℕ → ℤ → ℂ), ∀ z,
      Sum.elim (fun _ : Fin 1 ↦ X z) (fun _ : Fin 1 ↦ Y z) =
        stdKleinFourierVectorFieldTorus S r s z := by
  let rx := stdKleinXModeBasis.repr ⟨⟨_, hXc⟩, hX⟩
  let ry := stdKleinYModeBasis.repr ⟨⟨_, hYc⟩, hY⟩
  refine ⟨rx.support.image Subtype.val ∪ ry.support.image Subtype.val,
    fun l z ↦ if h : Odd z ∨ 0 < l then rx ⟨(l, z), h⟩ else 0,
    fun l z ↦ if h : Even z ∨ 0 < l then ry ⟨(l, z), h⟩ else 0, fun z ↦ funext fun t ↦ ?_⟩
  rcases t with i | j
  · rw [Sum.elim_inl, stdKleinFourierVectorFieldTorus]; dsimp [stdKleinTwoComponentMode]
    exact stdKlein_coord_re stdKleinXModeBasis stdKleinVectorXMode stdKleinXModeBasis_apply
      hXc hX _ Finset.subset_union_left z
  · rw [Sum.elim_inr, stdKleinFourierVectorFieldTorus]; dsimp [stdKleinTwoComponentMode]
    exact stdKlein_coord_re stdKleinYModeBasis stdKleinVectorYMode stdKleinYModeBasis_apply
      hYc hY _ Finset.subset_union_right z
end StandardKleinBottleVectorModes
end Papers.arxiv_2411_06215.GeneralizedKleinBottle
