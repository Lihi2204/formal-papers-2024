module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azeddine Zaidni, Philip J Morrison, Saad
   Benjelloun, "Thermodynamically consistent Cahn-Hilliard-Navier-Stokes equations using the
   metriplectic dynamics formalism", arXiv:2402.11116 (v1), https://arxiv.org/abs/2402.11116.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import Papers.arxiv_2402_11116.Defs
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu
public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Semidefinite Kulkarni–Nomizu Curvature and General Metriplectic 4- and 2-Brackets

This module formalizes Appendix A and the general infinite-dimensional
metriplectic 4-bracket, Kulkarni–Nomizu construction, and Helmholtz free-energy 2-bracket laws of
Sections 2.3.1, 2.3.2, and 2.4.1 of `arXiv:2402.11116v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_11116.bilinForm_sq_le_mul`,
  `Papers.arxiv_2402_11116.abs_bilinForm_le_sqrt_mul`,
  `Papers.arxiv_2402_11116.abs_bilinForm_lt_sqrt_mul_of_linearIndependent`,
  `Papers.arxiv_2402_11116.bilinForm_sq_eq_mul_iff_not_linearIndependent`
- `Papers.arxiv_2402_11116.knDualProduct`, `Papers.arxiv_2402_11116.knSectionalCurvature`,
  `Papers.arxiv_2402_11116.knSectionalCurvature_nonneg`,
  `Papers.arxiv_2402_11116.functionalKNCurvature_nonneg`
- `Papers.arxiv_2402_11116.not_forall_knSectionalCurvature_pos_of_posDef_posSemidef`,
  `Papers.arxiv_2402_11116.exists_phaseSpace_lemma2_counterexample`,
  `Papers.arxiv_2402_11116.knSectionalCurvature_pos_iff`,
  `Papers.arxiv_2402_11116.knSectionalCurvature_eq_zero_iff_not_linearIndependent_of_posDef`
- `Papers.arxiv_2402_11116.weightedPointwiseKNBracket`,
  `Papers.arxiv_2402_11116.pointwiseGMetric`,
  `Papers.arxiv_2402_11116.weightedPointwiseKNBracket_eq_integral_pointwiseGMetric`,
  `Papers.arxiv_2402_11116.weightedPointwiseKNBracket_leibniz_first`,
  `Papers.arxiv_2402_11116.helmholtzFunctional`, `Papers.arxiv_2402_11116.inducedTwoBracket`,
  `Papers.arxiv_2402_11116.metriplecticTwoBracket_first_law`,
  `Papers.arxiv_2402_11116.metriplecticTwoBracket_second_law_nonneg`

## Source correspondence

- `main.tex` (`arXiv:2402.11116v1`):
  - `\label{sssec:gen4bkt}`, `\label{2B1}`–`\label{SHSH}`, `\label{chidyn}` (lines 605–709):
    `weightedPointwiseKNBracket_antisymm_first`, `weightedPointwiseKNBracket_antisymm_second`,
    `weightedPointwiseKNBracket_swap_pairs`, `weightedPointwiseKNBracket_leibniz_first`,
    `weightedPointwiseKNBracket_first_law`, `weightedPointwiseKNBracket_second_law`,
    `pointwiseGMetric`, `weightedPointwiseKNBracket_eq_integral_pointwiseGMetric`,
    `pointwiseGMetric_symm`, `pointwiseGMetric_self_nonneg`.
  - `\label{sssec:KNcon}` (lines 713–777): `knDualProduct`, `knDualProduct_eq_neg_kulkarniNomizu`,
    `weightedPointwiseKNBracket`, `pullbackSymmBiderivation`, `weightedKNFourBracket`.
  - `\label{sssec:genTh}`, `\label{entprod}` (lines 930–972):
    `helmholtzFunctional`, `inducedTwoBracket`, `metriplecticTwoBracket_first_law`,
    `metriplecticTwoBracket_second_law_eq`, `metriplecticTwoBracket_second_law_nonneg`.
  - `\label{A:seccurve}` (lines 1641–1718): `abs_bilinForm_le_sqrt_mul`,
    `knSectionalCurvature_nonneg` (Lemma 1), `knSectionalCurvature_pos_iff` (repaired Lemma 2).

## Formalization Notes

Appendix A, Lemma 2 (`main.tex`, lines 1690–1715) claims `K(F, G) > 0` for positive-definite `Σ`,
positive-semidefinite `M`, and linearly independent variations; when `M` vanishes on both inputs,
`K(F, G) = 0`. See `README.md#formalization-notes`,
`not_forall_knSectionalCurvature_pos_of_posDef_posSemidef`,
`exists_phaseSpace_lemma2_counterexample`, and `knSectionalCurvature_pos_iff`.
-/

public section

namespace LinearMap

section MetriplecticBasic

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- A symmetric `R`-biderivation on a commutative `R`-algebra `P`. -/
def IsSymmBiderivation (D : P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∀ f g : P, D f g = D g f) ∧ ∀ f g h : P, D f (g * h) = D f g * h + g * D f h

/-- Characterization of `LinearMap.IsSymmBiderivation`. -/
@[simp, grind =]
theorem isSymmBiderivation_iff (D : P →ₗ[R] P →ₗ[R] P) :
    D.IsSymmBiderivation ↔
      (∀ f g : P, D f g = D g f) ∧ ∀ f g h : P, D f (g * h) = D f g * h + g * D f h :=
  Iff.rfl

/-- Contravariant Kulkarni–Nomizu 4-bracket of two `R`-bilinear maps on a commutative
`R`-algebra `P`. -/
def kulkarniNomizuBiderivation (D₁ D₂ : P →ₗ[R] P →ₗ[R] P) :
    P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P :=
  LinearMap.mk₂ R
    (fun f k ↦ LinearMap.mk₂ R
      (fun g n ↦ D₁ f g * D₂ k n - D₁ f n * D₂ k g + D₂ f g * D₁ k n - D₂ f n * D₁ k g)
      (by intros; simp only [map_add]; ring)
      (by intros; simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add])
      (by intros; simp only [map_add]; ring)
      (by intros; simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]))
    (by intros; ext g n; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply]; ring)
    (by intros; ext g n
        simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_mul_assoc,
          smul_sub, smul_add])
    (by intros; ext g n; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply]; ring)
    (by intros; ext g n
        simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, mul_smul_comm,
          smul_sub, smul_add])

/-- Simp evaluation of `LinearMap.kulkarniNomizuBiderivation`. -/
@[simp, grind =]
theorem kulkarniNomizuBiderivation_apply (D₁ D₂ : P →ₗ[R] P →ₗ[R] P) (f k g n : P) :
    kulkarniNomizuBiderivation D₁ D₂ f k g n =
      D₁ f g * D₂ k n - D₁ f n * D₂ k g + D₂ f g * D₁ k n - D₂ f n * D₁ k g := by
  rfl

/-- Algebraic axioms for a metriplectic 4-bracket on a commutative `R`-algebra `P`: alternating
in each pair, pair-interchange symmetric, first Bianchi identity, and first-slot Leibniz rule. -/
def IsMetriplecticFourBracket (B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) : Prop :=
  (∀ f g n : P, B₄ f f g n = 0) ∧
  (∀ f k g : P, B₄ f k g g = 0) ∧
  (∀ f k g n : P, B₄ f k g n = B₄ g n f k) ∧
  (∀ f k g n : P, B₄ f k g n + B₄ f g n k + B₄ f n k g = 0) ∧
  (∀ f g k h n : P, B₄ (f * g) k h n = f * B₄ g k h n + B₄ f k h n * g)

/-- First-pair alternating property of `LinearMap.IsMetriplecticFourBracket`. -/
theorem IsMetriplecticFourBracket.apply_self_first {B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : B₄.IsMetriplecticFourBracket) (f g n : P) : B₄ f f g n = 0 := hM.1 f g n

/-- Second-pair alternating property of `LinearMap.IsMetriplecticFourBracket`. -/
theorem IsMetriplecticFourBracket.apply_self_second {B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : B₄.IsMetriplecticFourBracket) (f k g : P) : B₄ f k g g = 0 := hM.2.1 f k g

/-- Pair-interchange symmetry of `LinearMap.IsMetriplecticFourBracket`. -/
theorem IsMetriplecticFourBracket.swap_pairs {B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : B₄.IsMetriplecticFourBracket) (f k g n : P) : B₄ f k g n = B₄ g n f k :=
  hM.2.2.1 f k g n

/-- First-slot Leibniz rule of `LinearMap.IsMetriplecticFourBracket`. -/
theorem IsMetriplecticFourBracket.leibniz_first {B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : B₄.IsMetriplecticFourBracket) (f g k h n : P) :
    B₄ (f * g) k h n = f * B₄ g k h n + B₄ f k h n * g := hM.2.2.2.2 f g k h n

/-- Third-slot Leibniz rule of `LinearMap.IsMetriplecticFourBracket`. -/
theorem IsMetriplecticFourBracket.leibniz_third {B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : B₄.IsMetriplecticFourBracket) (f k g h n : P) :
    B₄ f k (g * h) n = g * B₄ f k h n + B₄ f k g n * h := by
  rw [hM.swap_pairs f k (g * h) n, hM.leibniz_first, hM.swap_pairs h n f k, hM.swap_pairs g n f k]

/-- Scaling a metriplectic 4-bracket by an algebra element preserves
`LinearMap.IsMetriplecticFourBracket`. -/
theorem smul_algebra_isMetriplecticFourBracket (W : P)
    {B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P} (hM : B₄.IsMetriplecticFourBracket) :
    (W • B₄).IsMetriplecticFourBracket := by
  refine ⟨fun f g n ↦ ?_, fun f k g ↦ ?_, fun f k g n ↦ ?_, fun f k g n ↦ ?_,
    fun f g k h n ↦ ?_⟩
  · simp [hM.apply_self_first]
  · simp [hM.apply_self_second]
  · simp only [LinearMap.smul_apply, smul_eq_mul, hM.swap_pairs f k g n]
  · simp only [LinearMap.smul_apply, smul_eq_mul, ← mul_add, hM.2.2.2.1 f k g n, mul_zero]
  · simp only [LinearMap.smul_apply, smul_eq_mul, hM.leibniz_first]; ring

/-- Kulkarni–Nomizu product of two symmetric biderivations is a metriplectic 4-bracket. -/
theorem IsSymmBiderivation.isMetriplecticFourBracket_kulkarniNomizuBiderivation
    {D₁ D₂ : P →ₗ[R] P →ₗ[R] P} (h₁ : D₁.IsSymmBiderivation) (h₂ : D₂.IsSymmBiderivation) :
    (kulkarniNomizuBiderivation D₁ D₂).IsMetriplecticFourBracket := by
  have hL1 : ∀ a b c : P, D₁ (a * b) c = a * D₁ b c + D₁ a c * b := fun a b c ↦ by
    rw [h₁.1 (a * b) c, h₁.2 c a b, h₁.1 c a, h₁.1 c b]; ring
  have hL2 : ∀ a b c : P, D₂ (a * b) c = a * D₂ b c + D₂ a c * b := fun a b c ↦ by
    rw [h₂.1 (a * b) c, h₂.2 c a b, h₂.1 c a, h₂.1 c b]; ring
  refine ⟨fun f g n ↦ by simp only [kulkarniNomizuBiderivation_apply]; ring,
    fun f k g ↦ by simp only [kulkarniNomizuBiderivation_apply]; ring,
    fun f k g n ↦ by
      simp only [kulkarniNomizuBiderivation_apply, h₁.1 g f, h₁.1 g k, h₁.1 n f, h₁.1 n k,
        h₂.1 g f, h₂.1 g k, h₂.1 n f, h₂.1 n k]; ring,
    fun f k g n ↦ by
      simp only [kulkarniNomizuBiderivation_apply, h₁.1 g k, h₁.1 n g, h₁.1 n k,
        h₂.1 g k, h₂.1 n g, h₂.1 n k]; ring,
    fun f g k h n ↦ by simp only [kulkarniNomizuBiderivation_apply, hL1, hL2]; ring⟩

/-- Diagonal nonnegativity `0 ≤ B₄ f g f g` for a 4-bracket on an ordered algebra `P`. -/
def IsNonnegMetriplecticFourBracket [LE P]
    (B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) : Prop :=
  ∀ f g : P, 0 ≤ B₄ f g f g

/-- Characterization of `LinearMap.IsNonnegMetriplecticFourBracket`. -/
@[simp, grind =]
theorem isNonnegMetriplecticFourBracket_iff [LE P]
    (B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P) :
    B₄.IsNonnegMetriplecticFourBracket ↔ ∀ f g : P, 0 ≤ B₄ f g f g := Iff.rfl

/-- Pointwise diagonal nonnegativity projection of `IsNonnegMetriplecticFourBracket`. -/
theorem IsNonnegMetriplecticFourBracket.nonneg [LE P]
    {B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hM : B₄.IsNonnegMetriplecticFourBracket) (f g : P) : 0 ≤ B₄ f g f g := hM f g

/-- Kulkarni–Nomizu product of two PSD Cauchy–Schwarz symmetric biderivations is nonnegative. -/
theorem IsSymmBiderivation.isNonnegMetriplecticFourBracket_kulkarniNomizuBiderivation
    [LinearOrder P] [IsStrictOrderedRing P]
    {D₁ D₂ : P →ₗ[R] P →ₗ[R] P} (h₁ : D₁.IsSymmBiderivation) (h₂ : D₂.IsSymmBiderivation)
    (h₁_nn : ∀ f, 0 ≤ D₁ f f) (h₂_nn : ∀ f, 0 ≤ D₂ f f)
    (h₁_cs : ∀ f g, (D₁ f g) ^ 2 ≤ D₁ f f * D₁ g g)
    (h₂_cs : ∀ f g, (D₂ f g) ^ 2 ≤ D₂ f f * D₂ g g) :
    (kulkarniNomizuBiderivation D₁ D₂).IsNonnegMetriplecticFourBracket := by
  intro f g
  have heq : kulkarniNomizuBiderivation D₁ D₂ f g f g =
      D₁ f f * D₂ g g + D₂ f f * D₁ g g - 2 * (D₁ f g * D₂ f g) := by
    simp only [kulkarniNomizuBiderivation_apply, h₁.1 g f, h₂.1 g f]; ring
  rw [heq, sub_nonneg]
  set a := D₁ f f * D₂ g g
  set b := D₂ f f * D₁ g g
  set c := D₁ f g * D₂ f g
  have ha : 0 ≤ a := mul_nonneg (h₁_nn f) (h₂_nn g)
  have hb : 0 ≤ b := mul_nonneg (h₂_nn f) (h₁_nn g)
  have hcs : c ^ 2 ≤ a * b := by
    calc c ^ 2 = (D₁ f g) ^ 2 * (D₂ f g) ^ 2 := by dsimp [c]; ring
      _ ≤ (D₁ f f * D₁ g g) * (D₂ f f * D₂ g g) :=
        mul_le_mul (h₁_cs f g) (h₂_cs f g) (sq_nonneg _) (mul_nonneg (h₁_nn f) (h₁_nn g))
      _ = a * b := by dsimp [a, b]; ring
  have hsq : (2 * c) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  by_cases hc : 2 * c ≤ a + b
  · exact hc
  · exfalso; nlinarith

/-- Combined metriplectic evolution derivation `o ↦ B₂ o H + B₄ o H S H`. -/
def metriplecticDerivation {B₂ : P →ₗ[R] P →ₗ[R] P}
    {B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hB : B₂.IsPoissonBracket) (hM : B₄.IsMetriplecticFourBracket) (H S : P) :
    Derivation R P P where
  toLinearMap :=
    { toFun o := B₂ o H + B₄ o H S H
      map_add' o₁ o₂ := by simp only [map_add, LinearMap.add_apply]; ring
      map_smul' r o := by simp only [map_smul, LinearMap.smul_apply, smul_add, RingHom.id_apply] }
  map_one_eq_zero' := by
    have h4 : B₄ 1 H S H = 0 := by
      have h := hM.leibniz_first 1 1 H S H
      rw [mul_one, one_mul, mul_one] at h
      calc B₄ 1 H S H = (B₄ 1 H S H + B₄ 1 H S H) - B₄ 1 H S H := by abel
        _ = B₄ 1 H S H - B₄ 1 H S H := by rw [← h]
        _ = 0 := sub_self _
    change B₂ 1 H + B₄ 1 H S H = 0
    rw [hB.apply_one_left H, h4, add_zero]
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, hB.leibniz_left, hM.leibniz_first]
    ring

/-- Pointwise evaluation of `LinearMap.metriplecticDerivation`. -/
@[simp, grind =]
theorem metriplecticDerivation_apply {B₂ : P →ₗ[R] P →ₗ[R] P}
    {B₄ : P →ₗ[R] P →ₗ[R] P →ₗ[R] P →ₗ[R] P}
    (hB : B₂.IsPoissonBracket) (hM : B₄.IsMetriplecticFourBracket) (H S o : P) :
    metriplecticDerivation hB hM H S o = B₂ o H + B₄ o H S H := by
  rfl

end MetriplecticBasic

end LinearMap

namespace Papers.arxiv_2402_11116

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Semidefinite and Positive-Definite Bilinear Forms -/

/-- Diagonal nonnegativity of a symmetric positive-semidefinite real bilinear form. -/
theorem bilinForm_self_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : LinearMap.BilinForm ℝ V} (hSymm : A.IsSymm) (hPSD : A.IsPosSemidef) (x : V) :
    0 ≤ A x x :=
  (LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg A hSymm).mp hPSD x

/-- Squared Cauchy–Schwarz inequality `(A x y) ^ 2 ≤ A x x * A y y` for a symmetric
positive-semidefinite real bilinear form. -/
theorem bilinForm_sq_le_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : LinearMap.BilinForm ℝ V} (hSymm : A.IsSymm) (hPSD : A.IsPosSemidef) (x y : V) :
    (A x y) ^ 2 ≤ A x x * A y y :=
  A.apply_sq_le_of_symm (bilinForm_self_nonneg hSymm hPSD)
    (LinearMap.BilinForm.isSymm_iff.mp hSymm) x y

/-- Norm-root Cauchy–Schwarz inequality `|A x y| ≤ √(A x x) * √(A y y)` for a symmetric
positive-semidefinite real bilinear form. -/
theorem abs_bilinForm_le_sqrt_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : LinearMap.BilinForm ℝ V} (hSymm : A.IsSymm) (hPSD : A.IsPosSemidef) (x y : V) :
    |A x y| ≤ Real.sqrt (A x x) * Real.sqrt (A y y) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (bilinForm_self_nonneg hSymm hPSD x)]
  exact Real.sqrt_le_sqrt (bilinForm_sq_le_mul hSymm hPSD x y)

/-- Null-cone vanishing for a symmetric PSD bilinear form: `A x x = 0` implies `A x y = 0`. -/
theorem bilinForm_eq_zero_of_diag_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : LinearMap.BilinForm ℝ V} (hSymm : A.IsSymm) (hPSD : A.IsPosSemidef) {x : V}
    (hx : A x x = 0) (y : V) : A x y = 0 :=
  sq_eq_zero_iff.mp (le_antisymm (by simpa [hx] using bilinForm_sq_le_mul hSymm hPSD x y)
    (sq_nonneg _))

private theorem not_linearIndependent_pair_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x y : V} (hdep : ¬ LinearIndependent ℝ ![x, y]) : y = 0 ∨ ∃ r : ℝ, x = r • y := by
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨g, hsum, i, hgi⟩
  rw [Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
  by_cases hg0 : g 0 = 0
  · have hg1 : g 1 ≠ 0 := by fin_cases i <;> [exact absurd hg0 hgi; exact hgi]
    rw [hg0, zero_smul, zero_add, smul_eq_zero] at hsum
    exact Or.inl (hsum.resolve_left hg1)
  · refine Or.inr ⟨-g 1 / g 0, ?_⟩
    have h1 : g 0 • x = (-g 1) • y := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hsum
    simpa [smul_smul, inv_mul_cancel₀ hg0, div_eq_inv_mul] using congr_arg ((g 0)⁻¹ • ·) h1

/-- Strict squared Cauchy–Schwarz inequality `(A x y) ^ 2 < A x x * A y y` for linearly
independent vectors `x, y` under a symmetric positive-definite bilinear form. -/
theorem bilinForm_sq_lt_mul_of_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : LinearMap.BilinForm ℝ V} (hSymm : A.IsSymm) (hpos : ∀ z : V, z ≠ 0 → 0 < A z z)
    {x y : V} (hli : LinearIndependent ℝ ![x, y]) :
    (A x y) ^ 2 < A x x * A y y := by
  have hyy : 0 < A y y := hpos y (by simpa using hli.ne_zero (1 : Fin 2))
  let z : V := A y y • x - A x y • y
  have hz0 : z ≠ 0 := fun hz ↦ by
    have hc : ∑ i : Fin 2, (![A y y, -A x y] i) • (![x, y] i) = 0 := by
      simpa [Fin.sum_univ_two, z, sub_eq_add_neg, neg_smul] using hz
    exact hyy.ne' (by simpa using Fintype.linearIndependent_iff.mp hli ![A y y, -A x y] hc 0)
  have hzz : 0 < A y y * (A x x * A y y - (A x y) ^ 2) := by
    have hexp : A z z = A y y * (A x x * A y y - (A x y) ^ 2) := by
      simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hSymm.eq y x]
      ring
    exact hexp ▸ hpos z hz0
  linarith [(mul_pos_iff_of_pos_left hyy).mp hzz]

/-- Strict norm-root Cauchy–Schwarz inequality `|A x y| < √(A x x) * √(A y y)` for linearly
independent vectors `x, y` under a symmetric positive-definite bilinear form. -/
theorem abs_bilinForm_lt_sqrt_mul_of_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : LinearMap.BilinForm ℝ V} (hSymm : A.IsSymm) (hpos : ∀ z : V, z ≠ 0 → 0 < A z z)
    {x y : V} (hli : LinearIndependent ℝ ![x, y]) :
    |A x y| < Real.sqrt (A x x) * Real.sqrt (A y y) := by
  have hxx : 0 ≤ A x x := (hpos x (by simpa using hli.ne_zero (0 : Fin 2))).le
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hxx]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (bilinForm_sq_lt_mul_of_linearIndependent hSymm hpos hli)

/-- Equality holds in `(A x y)² ≤ A x x * A y y` under symmetric positive-definite `A` iff `x, y`
are linearly dependent over `ℝ`. -/
theorem bilinForm_sq_eq_mul_iff_not_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : LinearMap.BilinForm ℝ V} (hSymm : A.IsSymm) (hpos : ∀ z : V, z ≠ 0 → 0 < A z z)
    (x y : V) :
    (A x y) ^ 2 = A x x * A y y ↔ ¬ LinearIndependent ℝ ![x, y] := by
  refine ⟨fun heq hli ↦ (bilinForm_sq_lt_mul_of_linearIndependent hSymm hpos hli).ne heq,
    fun hdep ↦ ?_⟩
  rcases not_linearIndependent_pair_iff hdep with rfl | ⟨r, rfl⟩
  · simp
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-! ### 2. Contravariant Kulkarni–Nomizu Product and Semidefinite Sectional Curvature -/

/-- The contravariant (dual) Kulkarni–Nomizu product `A ∧ M` of two real bilinear forms on `V`:
`(A ∧ M)(x, y, z, w) = A(x, z) M(y, w) - A(x, w) M(y, z) + M(x, z) A(y, w) - M(x, w) A(y, z)`. -/
def knDualProduct {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ LinearMap.mk₂ ℝ
      (fun z w ↦ A x z * M y w - A x w * M y z + M x z * A y w - M x w * A y z)
      (by intros; simp only [map_add]; ring)
      (by intros; simp only [map_smul, smul_eq_mul]; ring)
      (by intros; simp only [map_add]; ring)
      (by intros; simp only [map_smul, smul_eq_mul]; ring))
    (by intros; ext z w; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply]; ring)
    (by intros; ext z w
        simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; ext z w; simp only [LinearMap.mk₂_apply, map_add, LinearMap.add_apply]; ring)
    (by intros; ext z w
        simp only [LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

/-- Definitional evaluation formula for `knDualProduct`. -/
theorem knDualProduct_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y z w : V) :
    knDualProduct A M x y z w =
      A x z * M y w - A x w * M y z + M x z * A y w - M x w * A y z := by
  rfl

/-- Simp evaluation formula for `knDualProduct`. -/
@[simp, grind =]
theorem knDualProduct_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y z w : V) :
    knDualProduct A M x y z w =
      A x z * M y w - A x w * M y z + M x z * A y w - M x w * A y z := by
  rfl

/-- Sign bridge relating `knDualProduct` to the covariant `LinearMap.BilinForm.kulkarniNomizu`. -/
theorem knDualProduct_eq_neg_kulkarniNomizu {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y z w : V) :
    knDualProduct A M x y z w = -LinearMap.BilinForm.kulkarniNomizu A M x y z w := by
  rw [knDualProduct_apply, LinearMap.BilinForm.kulkarniNomizu_apply]; ring

/-- Symmetry of `knDualProduct` under exchanging `A` and `M`. -/
theorem knDualProduct_comm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) : knDualProduct A M = knDualProduct M A := by
  ext x y z w; simp only [knDualProduct_apply]; ring

/-- First-pair antisymmetry of `knDualProduct`. -/
theorem knDualProduct_antisymm_first {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y z w : V) :
    knDualProduct A M x y z w = -knDualProduct A M y x z w := by
  simp only [knDualProduct_apply]; ring

/-- Second-pair antisymmetry of `knDualProduct`. -/
theorem knDualProduct_antisymm_second {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y z w : V) :
    knDualProduct A M x y z w = -knDualProduct A M x y w z := by
  simp only [knDualProduct_apply]; ring

/-- Pair-interchange symmetry of `knDualProduct` for symmetric bilinear forms `A` and `M`. -/
theorem knDualProduct_swap_pairs {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A M : LinearMap.BilinForm ℝ V} (hA : A.IsSymm) (hM : M.IsSymm) (x y z w : V) :
    knDualProduct A M x y z w = knDualProduct A M z w x y := by
  simp only [knDualProduct_apply, hA.eq z x, hA.eq z y, hA.eq w x, hA.eq w y, hM.eq z x,
    hM.eq z y, hM.eq w x, hM.eq w y]
  ring

/-- Algebraic first Bianchi identity for `knDualProduct` of symmetric bilinear forms. -/
theorem knDualProduct_bianchi {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A M : LinearMap.BilinForm ℝ V} (hA : A.IsSymm) (hM : M.IsSymm) (x y z w : V) :
    knDualProduct A M x y z w + knDualProduct A M x z w y + knDualProduct A M x w y z = 0 := by
  simp only [knDualProduct_apply, hA.eq z y, hA.eq w z, hA.eq w y, hM.eq z y, hM.eq w z,
    hM.eq w y]
  ring

/-- Diagonal vanishing of `knDualProduct` in its first pair. -/
theorem knDualProduct_self_first {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x z w : V) : knDualProduct A M x x z w = 0 := by
  simp only [knDualProduct_apply]; ring

/-- Diagonal vanishing of `knDualProduct` in its second pair. -/
theorem knDualProduct_self_second {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y z : V) : knDualProduct A M x y z z = 0 := by
  simp only [knDualProduct_apply]; ring

/-- Unnormalized Kulkarni–Nomizu sectional curvature `K(x, y) = (A ∧ M)(x, y, x, y)`. -/
def knSectionalCurvature {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y : V) : ℝ :=
  knDualProduct A M x y x y

/-- Definitional unfolding of `knSectionalCurvature`. -/
theorem knSectionalCurvature_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y : V) :
    knSectionalCurvature A M x y = knDualProduct A M x y x y := by
  rfl

/-- Symmetry of `knSectionalCurvature` under exchanging `A` and `M`. -/
theorem knSectionalCurvature_comm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y : V) :
    knSectionalCurvature A M x y = knSectionalCurvature M A x y := by
  rw [knSectionalCurvature_def, knSectionalCurvature_def, knDualProduct_comm]

/-- Symmetry `K(x, y) = K(y, x)` of `knSectionalCurvature`. -/
theorem knSectionalCurvature_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x y : V) :
    knSectionalCurvature A M x y = knSectionalCurvature A M y x := by
  simp only [knSectionalCurvature_def, knDualProduct_apply]; ring

/-- Self-vanishing `K(x, x) = 0` of `knSectionalCurvature`. -/
@[simp, grind =]
theorem knSectionalCurvature_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A M : LinearMap.BilinForm ℝ V) (x : V) : knSectionalCurvature A M x x = 0 := by
  rw [knSectionalCurvature_def, knDualProduct_self_first]

/-- Vanishing of `knSectionalCurvature` on linearly dependent vectors. -/
theorem knSectionalCurvature_eq_zero_of_not_linearIndependent {V : Type*} [AddCommGroup V]
    [Module ℝ V] (A M : LinearMap.BilinForm ℝ V) {x y : V}
    (hdep : ¬ LinearIndependent ℝ ![x, y]) : knSectionalCurvature A M x y = 0 := by
  rcases not_linearIndependent_pair_iff hdep with rfl | ⟨r, rfl⟩
  · simp [knSectionalCurvature_def]
  · simp only [knSectionalCurvature_def, knDualProduct_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    ring

/-- Explicit quadratic expansion of `knSectionalCurvature` for symmetric `A` and `M`:
`K(x, y) = A(x, x) M(y, y) - 2 A(x, y) M(x, y) + A(y, y) M(x, x)`. -/
theorem knSectionalCurvature_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A M : LinearMap.BilinForm ℝ V} (hA : A.IsSymm) (hM : M.IsSymm) (x y : V) :
    knSectionalCurvature A M x y = A x x * M y y - 2 * A x y * M x y + A y y * M x x := by
  rw [knSectionalCurvature_def, knDualProduct_apply, hA.eq y x, hM.eq y x]; ring

private theorem two_mul_sqrt_le_diag_cross {ax ay mx my : ℝ} (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hmx : 0 ≤ mx) (hmy : 0 ≤ my) :
    2 * (Real.sqrt ax * Real.sqrt ay) * (Real.sqrt mx * Real.sqrt my) ≤ ax * my + ay * mx := by
  have hsq : 0 ≤ (Real.sqrt ax * Real.sqrt my - Real.sqrt ay * Real.sqrt mx) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt ax * Real.sqrt my - Real.sqrt ay * Real.sqrt mx) ^ 2 =
      ax * my + ay * mx - 2 * (Real.sqrt ax * Real.sqrt ay) * (Real.sqrt mx * Real.sqrt my) := by
    calc (Real.sqrt ax * Real.sqrt my - Real.sqrt ay * Real.sqrt mx) ^ 2
        = Real.sqrt ax ^ 2 * Real.sqrt my ^ 2 + Real.sqrt ay ^ 2 * Real.sqrt mx ^ 2 -
            2 * (Real.sqrt ax * Real.sqrt ay) * (Real.sqrt mx * Real.sqrt my) := by ring
      _ = _ := by rw [Real.sq_sqrt hax, Real.sq_sqrt hmy, Real.sq_sqrt hay, Real.sq_sqrt hmx]
  linarith

/-- Symmetric positive-semidefinite bilinear forms `A` and `M` have nonnegative Kulkarni–Nomizu
sectional curvature `0 ≤ knSectionalCurvature A M x y`. -/
theorem knSectionalCurvature_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A M : LinearMap.BilinForm ℝ V} (hA_symm : A.IsSymm) (hA_psd : A.IsPosSemidef)
    (hM_symm : M.IsSymm) (hM_psd : M.IsPosSemidef) (x y : V) :
    0 ≤ knSectionalCurvature A M x y := by
  rw [knSectionalCurvature_eq hA_symm hM_symm]
  have hdiag := two_mul_sqrt_le_diag_cross (bilinForm_self_nonneg hA_symm hA_psd x)
    (bilinForm_self_nonneg hA_symm hA_psd y) (bilinForm_self_nonneg hM_symm hM_psd x)
    (bilinForm_self_nonneg hM_symm hM_psd y)
  have hprod : |A x y| * |M x y| ≤
      (Real.sqrt (A x x) * Real.sqrt (A y y)) * (Real.sqrt (M x x) * Real.sqrt (M y y)) :=
    mul_le_mul (abs_bilinForm_le_sqrt_mul hA_symm hA_psd x y)
      (abs_bilinForm_le_sqrt_mul hM_symm hM_psd x y) (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have habs : A x y * M x y ≤ |A x y| * |M x y| := by rw [← abs_mul]; exact le_abs_self _
  linarith

/-- Functional Kulkarni–Nomizu sectional curvature `K(F, G)(ψ)` evaluated on variational
derivatives in `PhaseSpace`. -/
def functionalKNCurvature (Ω : Set Space3) (A M : LinearMap.BilinForm ℝ PhaseSpace)
    (F G : PhaseSpace → ℝ) (ψ : PhaseSpace) : ℝ :=
  knSectionalCurvature A M (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ)

/-- Definitional unfolding of `functionalKNCurvature`. -/
theorem functionalKNCurvature_def (Ω : Set Space3) (A M : LinearMap.BilinForm ℝ PhaseSpace)
    (F G : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    functionalKNCurvature Ω A M F G ψ =
      knSectionalCurvature A M (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ) := by
  rfl

/-- Nonnegativity of `functionalKNCurvature` for symmetric positive-semidefinite bilinear forms
`A` and `M` on `PhaseSpace`. -/
theorem functionalKNCurvature_nonneg (Ω : Set Space3) {A M : LinearMap.BilinForm ℝ PhaseSpace}
    (hA_symm : A.IsSymm) (hA_psd : A.IsPosSemidef) (hM_symm : M.IsSymm)
    (hM_psd : M.IsPosSemidef) (F G : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    0 ≤ functionalKNCurvature Ω A M F G ψ :=
  knSectionalCurvature_nonneg hA_symm hA_psd hM_symm hM_psd _ _

/-! ### 3. Strict Curvature Positivity: Counterexamples and Sharp `iff` Characterization -/

/-- Standard Euclidean inner product on `EuclideanSpace ℝ (Fin 4)` as a `LinearMap.BilinForm`. -/
def euclid4InnerBilinForm : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪u, v⟫) (fun _ _ _ ↦ inner_add_left _ _ _)
    (fun _ _ _ ↦ real_inner_smul_left _ _ _) (fun _ _ _ ↦ inner_add_right _ _ _)
    (fun _ _ _ ↦ real_inner_smul_right _ _ _)

/-- Simp evaluation of `euclid4InnerBilinForm`. -/
@[simp, grind =]
theorem euclid4InnerBilinForm_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    euclid4InnerBilinForm u v = ⟪u, v⟫ := by
  rfl

/-- Rank-1 entropy bilinear form `M(u, v) = u₃ v₃` on `EuclideanSpace ℝ (Fin 4)`. -/
def euclid4RankOneEntropyForm : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 3 * v 3)
    (by intros; simp only [PiLp.add_apply]; ring)
    (by intros; simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [PiLp.add_apply]; ring)
    (by intros; simp only [PiLp.smul_apply, smul_eq_mul]; ring)

/-- Simp evaluation of `euclid4RankOneEntropyForm`. -/
@[simp, grind =]
theorem euclid4RankOneEntropyForm_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    euclid4RankOneEntropyForm u v = u 3 * v 3 := by
  rfl

/-- On `EuclideanSpace ℝ (Fin 4)`, the positive-definite form `A = euclid4InnerBilinForm` and
positive-semidefinite form `M = euclid4RankOneEntropyForm` satisfy
`knSectionalCurvature A M u v = 0` on the linearly independent pair `u = e₀`, `v = e₁`, refuting
universal strict positivity without a non-nullity condition on `M`. -/
theorem not_forall_knSectionalCurvature_pos_of_posDef_posSemidef :
    (let A := euclid4InnerBilinForm
     let M := euclid4RankOneEntropyForm
     let u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
     let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
     A.IsSymm ∧ (∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → 0 < A x x) ∧
       M.IsSymm ∧ M.IsPosSemidef ∧ LinearIndependent ℝ ![u, v] ∧
       knSectionalCurvature A M u v = 0) ∧
    ¬ (∀ (A M : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)))
        (u v : EuclideanSpace ℝ (Fin 4)),
        A.IsSymm → (∀ x, x ≠ 0 → 0 < A x x) → M.IsSymm → M.IsPosSemidef →
          LinearIndependent ℝ ![u, v] → 0 < knSectionalCurvature A M u v) := by
  have hmain :
      let A := euclid4InnerBilinForm
      let M := euclid4RankOneEntropyForm
      let u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
      let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
      A.IsSymm ∧ (∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → 0 < A x x) ∧
        M.IsSymm ∧ M.IsPosSemidef ∧ LinearIndependent ℝ ![u, v] ∧
        knSectionalCurvature A M u v = 0 := by
    dsimp only
    have hM_symm : euclid4RankOneEntropyForm.IsSymm := ⟨fun x y ↦ mul_comm (x 3) (y 3)⟩
    refine ⟨⟨fun x y ↦ real_inner_comm y x⟩, fun _ hx ↦ real_inner_self_pos.mpr hx, hM_symm,
      (LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg _ hM_symm).mpr fun x ↦
        mul_self_nonneg (x 3), ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_two] at hg
      fin_cases i
      · simpa [PiLp.single_apply] using congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) hg
      · simpa [PiLp.single_apply] using congr_arg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 1) hg
    · simp [knSectionalCurvature_def, knDualProduct_apply]
  refine ⟨hmain, fun hall ↦ ?_⟩
  rcases hmain with ⟨h1, h2, h3, h4, h5, h6⟩
  exact (hall _ _ _ _ h1 h2 h3 h4 h5).ne' h6

private def evalPhase (ξ : PhaseSpace) (x : Space3) : Space3 × ℝ × ℝ × ℝ :=
  (ξ.1 x, ξ.2.1 x, ξ.2.2.1 x, ξ.2.2.2 x)

/-- Submodule of `PhaseSpace` consisting of bounded continuous field variations supported on
`Ω`. -/
def PhaseVariationOn (Ω : Set Space3) : Submodule ℝ PhaseSpace where
  carrier := {ξ : PhaseSpace |
    ContinuousPhaseFieldOn Ω ξ ∧ (∃ C : ℝ, ∀ x ∈ Ω, ‖evalPhase ξ x‖ ≤ C) ∧
      ∀ x ∉ Ω, evalPhase ξ x = 0}
  zero_mem' := ⟨(continuousPhaseFieldOn_iff _ _).mpr ⟨continuousOn_const, continuousOn_const,
    continuousOn_const, continuousOn_const⟩, ⟨0, fun _ _ ↦ by simp [evalPhase]⟩, fun _ _ ↦ rfl⟩
  add_mem' {ξ η} hξ hη := by
    rcases hξ with ⟨hξc, ⟨C₁, hC₁⟩, hξ0⟩
    rcases hη with ⟨hηc, ⟨C₂, hC₂⟩, hη0⟩
    rcases (continuousPhaseFieldOn_iff _ _).mp hξc with ⟨c1, c2, c3, c4⟩
    rcases (continuousPhaseFieldOn_iff _ _).mp hηc with ⟨d1, d2, d3, d4⟩
    refine ⟨(continuousPhaseFieldOn_iff _ _).mpr ⟨c1.add d1, c2.add d2, c3.add d3, c4.add d4⟩,
      ⟨C₁ + C₂, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · have hev : evalPhase (ξ + η) x = evalPhase ξ x + evalPhase η x := rfl
      rw [hev]
      exact (norm_add_le _ _).trans (add_le_add (hC₁ x hx) (hC₂ x hx))
    · have hev : evalPhase (ξ + η) x = evalPhase ξ x + evalPhase η x := rfl
      rw [hev, hξ0 x hx, hη0 x hx, add_zero]
  smul_mem' c {ξ} hξ := by
    rcases hξ with ⟨hξc, ⟨C, hC⟩, hξ0⟩
    rcases (continuousPhaseFieldOn_iff _ _).mp hξc with ⟨c1, c2, c3, c4⟩
    refine ⟨(continuousPhaseFieldOn_iff _ _).mpr ⟨c1.const_smul c, c2.const_smul c,
      c3.const_smul c, c4.const_smul c⟩, ⟨|c| * C, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · have hev : evalPhase (c • ξ) x = c • evalPhase ξ x := rfl
      rw [hev, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg c)
    · have hev : evalPhase (c • ξ) x = c • evalPhase ξ x := rfl
      rw [hev, hξ0 x hx, smul_zero]

private theorem integrableOn_of_continuousOn_bounded {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hfin : volume Ω < ⊤) {f : Space3 → ℝ} (hf : ContinuousOn f Ω) {C : ℝ}
    (hC : ∀ x ∈ Ω, |f x| ≤ C) : IntegrableOn f Ω volume := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  refine Integrable.of_bound (hf.aestronglyMeasurable hΩ.measurableSet) C ?_
  rw [ae_restrict_iff' hΩ.measurableSet]
  exact Eventually.of_forall fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx

private theorem phaseVariation_comp_bounds {Ω : Set Space3} (ξ : PhaseVariationOn Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Ω,
      ‖ξ.1.1 x‖ ≤ B ∧ |ξ.1.2.1 x| ≤ B ∧ |ξ.1.2.2.1 x| ≤ B ∧ |ξ.1.2.2.2 x| ≤ B := by
  rcases ξ.2.2.1 with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, fun x hx ↦ ?_⟩
  have h0 : ‖evalPhase ξ.1 x‖ ≤ max C 0 := (hC x hx).trans (le_max_left C 0)
  have hs1 := (norm_snd_le (evalPhase ξ.1 x)).trans h0
  have hs2 := (norm_snd_le (evalPhase ξ.1 x).2).trans hs1
  exact ⟨(norm_fst_le (evalPhase ξ.1 x)).trans h0,
    by simpa [evalPhase, Real.norm_eq_abs] using (norm_fst_le (evalPhase ξ.1 x).2).trans hs1,
    by simpa [evalPhase, Real.norm_eq_abs] using (norm_fst_le (evalPhase ξ.1 x).2.2).trans hs2,
    by simpa [evalPhase, Real.norm_eq_abs] using (norm_snd_le (evalPhase ξ.1 x).2.2).trans hs2⟩

private theorem integrableOn_phaseVariation_l2 {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hfin : volume Ω < ⊤) (ξ η : PhaseVariationOn Ω) :
    IntegrableOn (fun x ↦ ⟪ξ.1.1 x, η.1.1 x⟫ + ξ.1.2.1 x * η.1.2.1 x +
      ξ.1.2.2.1 x * η.1.2.2.1 x + ξ.1.2.2.2 x * η.1.2.2.2 x) Ω volume := by
  rcases (continuousPhaseFieldOn_iff _ _).mp ξ.2.1 with ⟨c1, c2, c3, c4⟩
  rcases (continuousPhaseFieldOn_iff _ _).mp η.2.1 with ⟨d1, d2, d3, d4⟩
  rcases phaseVariation_comp_bounds ξ with ⟨B₁, hB₁, hb₁⟩
  rcases phaseVariation_comp_bounds η with ⟨B₂, _, hb₂⟩
  refine integrableOn_of_continuousOn_bounded hΩ hfin
    ((((c1.inner d1).add (c2.mul d2)).add (c3.mul d3)).add (c4.mul d4))
    (C := 4 * (B₁ * B₂)) fun x hx ↦ ?_
  rcases hb₁ x hx with ⟨a1, a2, a3, a4⟩
  rcases hb₂ x hx with ⟨b1, b2, b3, b4⟩
  have h1 : |⟪ξ.1.1 x, η.1.1 x⟫| ≤ B₁ * B₂ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul a1 b1 (norm_nonneg _) hB₁)
  have h2 : |ξ.1.2.1 x * η.1.2.1 x| ≤ B₁ * B₂ := by
    rw [abs_mul]; exact mul_le_mul a2 b2 (abs_nonneg _) hB₁
  have h3 : |ξ.1.2.2.1 x * η.1.2.2.1 x| ≤ B₁ * B₂ := by
    rw [abs_mul]; exact mul_le_mul a3 b3 (abs_nonneg _) hB₁
  have h4 : |ξ.1.2.2.2 x * η.1.2.2.2 x| ≤ B₁ * B₂ := by
    rw [abs_mul]; exact mul_le_mul a4 b4 (abs_nonneg _) hB₁
  linarith [abs_add_le (⟪ξ.1.1 x, η.1.1 x⟫ + ξ.1.2.1 x * η.1.2.1 x +
    ξ.1.2.2.1 x * η.1.2.2.1 x) (ξ.1.2.2.2 x * η.1.2.2.2 x),
    abs_add_le (⟪ξ.1.1 x, η.1.1 x⟫ + ξ.1.2.1 x * η.1.2.1 x) (ξ.1.2.2.1 x * η.1.2.2.1 x),
    abs_add_le ⟪ξ.1.1 x, η.1.1 x⟫ (ξ.1.2.1 x * η.1.2.1 x)]

private theorem integrableOn_phaseVariation_entropy {Ω : Set Space3} (hΩ : IsOpen Ω)
    (hfin : volume Ω < ⊤) (ξ η : PhaseVariationOn Ω) :
    IntegrableOn (fun x ↦ ξ.1.2.2.2 x * η.1.2.2.2 x) Ω volume := by
  rcases (continuousPhaseFieldOn_iff _ _).mp ξ.2.1 with ⟨_, _, _, c4⟩
  rcases (continuousPhaseFieldOn_iff _ _).mp η.2.1 with ⟨_, _, _, d4⟩
  rcases phaseVariation_comp_bounds ξ with ⟨B₁, hB₁, hb₁⟩
  rcases phaseVariation_comp_bounds η with ⟨B₂, _, hb₂⟩
  refine integrableOn_of_continuousOn_bounded hΩ hfin (c4.mul d4) (C := B₁ * B₂) fun x hx ↦ ?_
  rw [abs_mul]; exact mul_le_mul (hb₁ x hx).2.2.2 (hb₂ x hx).2.2.2 (abs_nonneg _) hB₁

/-- Spatial `L²(Ω)` bilinear form on `PhaseVariationOn Ω` for an open finite-measure domain
`Ω`. -/
def l2VariationBilinForm (Ω : Set Space3) (hΩ : IsOpen Ω) (hfin : volume Ω < ⊤) :
    LinearMap.BilinForm ℝ (PhaseVariationOn Ω) :=
  LinearMap.mk₂ ℝ (fun ξ η ↦ l2Pairing Ω ξ.1 η.1)
    (fun ξ₁ ξ₂ η ↦ by
      simp only [l2Pairing_def]
      rw [← integral_add (integrableOn_phaseVariation_l2 hΩ hfin ξ₁ η)
        (integrableOn_phaseVariation_l2 hΩ hfin ξ₂ η)]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left]
      ring)
    (fun c ξ η ↦ by simpa [smul_eq_mul] using l2Pairing_smul_left Ω c ξ.1 η.1)
    (fun ξ η₁ η₂ ↦ by
      simp only [l2Pairing_def]
      rw [← integral_add (integrableOn_phaseVariation_l2 hΩ hfin ξ η₁)
        (integrableOn_phaseVariation_l2 hΩ hfin ξ η₂)]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right]
      ring)
    (fun c ξ η ↦ by
      rw [l2Pairing_def, l2Pairing_def, smul_eq_mul, ← integral_const_mul]
      refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
      simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        real_inner_smul_right, smul_eq_mul]
      ring)

/-- Simp evaluation of `l2VariationBilinForm`. -/
@[simp, grind =]
theorem l2VariationBilinForm_apply (Ω : Set Space3) (hΩ : IsOpen Ω) (hfin : volume Ω < ⊤)
    (ξ η : PhaseVariationOn Ω) :
    l2VariationBilinForm Ω hΩ hfin ξ η = l2Pairing Ω ξ.1 η.1 := by
  rfl

/-- Rank-1 entropy `L²(Ω)` bilinear form `∫_Ω ξ_σ η_σ` on `PhaseVariationOn Ω`. -/
def entropyRankOneBilinForm (Ω : Set Space3) (hΩ : IsOpen Ω) (hfin : volume Ω < ⊤) :
    LinearMap.BilinForm ℝ (PhaseVariationOn Ω) :=
  LinearMap.mk₂ ℝ (fun ξ η ↦ ∫ x in Ω, ξ.1.2.2.2 x * η.1.2.2.2 x)
    (fun ξ₁ ξ₂ η ↦ by
      rw [← integral_add (integrableOn_phaseVariation_entropy hΩ hfin ξ₁ η)
        (integrableOn_phaseVariation_entropy hΩ hfin ξ₂ η)]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      simp only [Submodule.coe_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun c ξ η ↦ by
      rw [smul_eq_mul, ← integral_const_mul]
      refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
      simp only [Submodule.coe_smul_of_tower, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)
    (fun ξ η₁ η₂ ↦ by
      rw [← integral_add (integrableOn_phaseVariation_entropy hΩ hfin ξ η₁)
        (integrableOn_phaseVariation_entropy hΩ hfin ξ η₂)]
      refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
      simp only [Submodule.coe_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun c ξ η ↦ by
      rw [smul_eq_mul, ← integral_const_mul]
      refine congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun x ↦ ?_)
      simp only [Submodule.coe_smul_of_tower, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)

/-- Simp evaluation of `entropyRankOneBilinForm`. -/
@[simp, grind =]
theorem entropyRankOneBilinForm_apply (Ω : Set Space3) (hΩ : IsOpen Ω) (hfin : volume Ω < ⊤)
    (ξ η : PhaseVariationOn Ω) :
    entropyRankOneBilinForm Ω hΩ hfin ξ η = ∫ x in Ω, ξ.1.2.2.2 x * η.1.2.2.2 x := by
  rfl

/-- Over the unit ball `Ω = Metric.ball 0 1 ⊆ Space3`, the momentum functionals `F(ψ) = ∫_Ω m₀`
and `G(ψ) = ∫_Ω m₁` have linearly independent variational derivatives at `ψ = 0` whose bounded
variations `δF, δG ∈ PhaseVariationOn Ω` satisfy `knSectionalCurvature A M δF δG = 0` for
positive-definite `A = l2VariationBilinForm` and positive-semidefinite
`M = entropyRankOneBilinForm`. -/
theorem exists_phaseSpace_lemma2_counterexample :
    let Ω : Set Space3 := Metric.ball (0 : Space3) 1
    let hΩ : IsOpen Ω := Metric.isOpen_ball
    let hfin : volume Ω < ⊤ := measure_ball_lt_top
    let A := l2VariationBilinForm Ω hΩ hfin
    let M := entropyRankOneBilinForm Ω hΩ hfin
    ∃ (F G : PhaseSpace → ℝ) (δF δG : PhaseVariationOn Ω),
      HasVariationalDerivOn Ω F 0 (fun _ ↦ stdBasis3 0, 0, 0, 0) ∧
      HasVariationalDerivOn Ω G 0 (fun _ ↦ stdBasis3 1, 0, 0, 0) ∧
      (∀ x ∈ Ω, δF.1.1 x = (variationalDeriv Ω F 0).1 x ∧
        δF.1.2.1 x = (variationalDeriv Ω F 0).2.1 x ∧
        δF.1.2.2.1 x = (variationalDeriv Ω F 0).2.2.1 x ∧
        δF.1.2.2.2 x = (variationalDeriv Ω F 0).2.2.2 x) ∧
      (∀ x ∈ Ω, δG.1.1 x = (variationalDeriv Ω G 0).1 x ∧
        δG.1.2.1 x = (variationalDeriv Ω G 0).2.1 x ∧
        δG.1.2.2.1 x = (variationalDeriv Ω G 0).2.2.1 x ∧
        δG.1.2.2.2 x = (variationalDeriv Ω G 0).2.2.2 x) ∧
      LinearIndependent ℝ ![variationalDeriv Ω F 0, variationalDeriv Ω G 0] ∧
      LinearIndependent ℝ ![δF, δG] ∧
      A.IsSymm ∧ (∀ ξ : PhaseVariationOn Ω, ξ ≠ 0 → 0 < A ξ ξ) ∧
      M.IsSymm ∧ M.IsPosSemidef ∧ knSectionalCurvature A M δF δG = 0 := by
  dsimp only
  let Ω : Set Space3 := Metric.ball (0 : Space3) 1
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hfin : volume Ω < ⊤ := measure_ball_lt_top
  have h0Ω : (0 : Space3) ∈ Ω := Metric.mem_ball_self zero_lt_one
  let F : PhaseSpace → ℝ := fun ψ ↦ ∫ x in Ω, ψ.1 x 0
  let G : PhaseSpace → ℝ := fun ψ ↦ ∫ x in Ω, ψ.1 x 1
  have hvar : ∀ i : Fin 3, HasVariationalDerivOn Ω (fun ψ : PhaseSpace ↦ ∫ x in Ω, ψ.1 x i) 0
      (fun _ ↦ stdBasis3 i, 0, 0, 0) := fun i ↦ by
    rw [hasVariationalDerivOn_iff, continuousPhaseFieldOn_iff]
    refine ⟨⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩,
      fun δψ _ ↦ ?_⟩
    have hl2 : l2Pairing Ω (fun _ ↦ stdBasis3 i, 0, 0, 0) δψ = ∫ x in Ω, δψ.1 x i := by
      simp [l2Pairing_def, inner_stdBasis3_left]
    have hfun : (fun ε : ℝ ↦ ∫ x in Ω, ((0 : PhaseSpace) + ε • δψ).1 x i) =
        fun ε : ℝ ↦ ε * ∫ x in Ω, δψ.1 x i := funext fun ε ↦ by simp [integral_const_mul]
    rw [hl2, hfun]
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∫ x in Ω, δψ.1 x i)
  have hF := hvar 0; have hG := hvar 1
  let mkVar : Fin 3 → PhaseVariationOn Ω := fun i ↦
    ⟨(Ω.indicator fun _ ↦ stdBasis3 i, 0, 0, 0), by
      refine ⟨(continuousPhaseFieldOn_iff _ _).mpr
        ⟨(continuousOn_const (c := stdBasis3 i)).congr fun x hx ↦
          Set.indicator_of_mem hx (fun _ ↦ stdBasis3 i),
          continuousOn_const, continuousOn_const, continuousOn_const⟩,
        ⟨1, fun x hx ↦ ?_⟩, fun x hx ↦ by simp [evalPhase, Set.indicator_of_notMem hx]⟩
      have hnorm : ‖stdBasis3 i‖ = 1 := by rw [stdBasis3_def, EuclideanSpace.basisFun_apply]; simp
      simp [evalPhase, Set.indicator_of_mem hx, hnorm]⟩
  let δF := mkVar 0; let δG := mkVar 1
  have heqF := hF.variationalDeriv_eq_on hΩ; have heqG := hG.variationalDeriv_eq_on hΩ
  have hli_phase : LinearIndependent ℝ ![variationalDeriv Ω F 0, variationalDeriv Ω G 0] := by
    rw [Fintype.linearIndependent_iff]; intro g hg j; rw [Fin.sum_univ_two] at hg
    have hF0 : (variationalDeriv Ω F 0).1 0 = stdBasis3 0 := (heqF 0 h0Ω).1
    have hG0 : (variationalDeriv Ω G 0).1 0 = stdBasis3 1 := (heqG 0 h0Ω).1
    have hpt := congr_arg (fun w : PhaseSpace ↦ w.1 0) hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply, hF0, hG0, Prod.fst_zero, Pi.zero_apply] at hpt
    fin_cases j
    · simpa [stdBasis3_apply] using congr_arg (fun v : Space3 ↦ v 0) hpt
    · simpa [stdBasis3_apply] using congr_arg (fun v : Space3 ↦ v 1) hpt
  have hli_var : LinearIndependent ℝ ![δF, δG] := by
    rw [Fintype.linearIndependent_iff]; intro g hg j; rw [Fin.sum_univ_two] at hg
    have hpt := congr_arg (fun w : PhaseVariationOn Ω ↦ w.1.1 0) hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, δF, δG, mkVar, Set.indicator_of_mem h0Ω, Submodule.coe_zero,
      Prod.fst_zero, Pi.zero_apply] at hpt
    fin_cases j
    · simpa [stdBasis3_apply] using congr_arg (fun v : Space3 ↦ v 0) hpt
    · simpa [stdBasis3_apply] using congr_arg (fun v : Space3 ↦ v 1) hpt
  have hA_symm : (l2VariationBilinForm Ω hΩ hfin).IsSymm := ⟨fun ξ η ↦ by
    simp only [l2VariationBilinForm_apply, l2Pairing_def]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by rw [real_inner_comm]; ring⟩
  have hA_pos : ∀ ξ : PhaseVariationOn Ω, ξ ≠ 0 → 0 < l2VariationBilinForm Ω hΩ hfin ξ ξ := by
    intro ξ hξ0
    let f : Space3 → ℝ := fun x ↦ ⟪ξ.1.1 x, ξ.1.1 x⟫ + ξ.1.2.1 x * ξ.1.2.1 x +
      ξ.1.2.2.1 x * ξ.1.2.2.1 x + ξ.1.2.2.2 x * ξ.1.2.2.2 x
    have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
      dsimp only [f]
      linarith [real_inner_self_nonneg (x := ξ.1.1 x), mul_self_nonneg (ξ.1.2.1 x),
        mul_self_nonneg (ξ.1.2.2.1 x), mul_self_nonneg (ξ.1.2.2.2 x)]
    simp only [l2VariationBilinForm_apply, l2Pairing_def]
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hf_nn)
      (integrableOn_phaseVariation_l2 hΩ hfin ξ ξ)]
    have hex : ∃ x₀ ∈ Ω, f x₀ ≠ 0 := by
      by_contra hall; push Not at hall; apply hξ0
      have hev0 : ∀ x, evalPhase ξ.1 x = 0 := fun x ↦ by
        by_cases hx : x ∈ Ω
        · have hz := hall x hx
          have h1 : ⟪ξ.1.1 x, ξ.1.1 x⟫ = 0 := by
            linarith [real_inner_self_nonneg (x := ξ.1.1 x), mul_self_nonneg (ξ.1.2.1 x),
              mul_self_nonneg (ξ.1.2.2.1 x), mul_self_nonneg (ξ.1.2.2.2 x)]
          have h2 : ξ.1.2.1 x * ξ.1.2.1 x = 0 := by
            linarith [real_inner_self_nonneg (x := ξ.1.1 x), mul_self_nonneg (ξ.1.2.1 x),
              mul_self_nonneg (ξ.1.2.2.1 x), mul_self_nonneg (ξ.1.2.2.2 x)]
          have h3 : ξ.1.2.2.1 x * ξ.1.2.2.1 x = 0 := by
            linarith [real_inner_self_nonneg (x := ξ.1.1 x), mul_self_nonneg (ξ.1.2.1 x),
              mul_self_nonneg (ξ.1.2.2.1 x), mul_self_nonneg (ξ.1.2.2.2 x)]
          have h4 : ξ.1.2.2.2 x * ξ.1.2.2.2 x = 0 := by
            linarith [real_inner_self_nonneg (x := ξ.1.1 x), mul_self_nonneg (ξ.1.2.1 x),
              mul_self_nonneg (ξ.1.2.2.1 x), mul_self_nonneg (ξ.1.2.2.2 x)]
          simp [evalPhase, inner_self_eq_zero.mp h1, mul_self_eq_zero.mp h2,
            mul_self_eq_zero.mp h3, mul_self_eq_zero.mp h4]
        · exact ξ.2.2.2 x hx
      apply Subtype.ext
      exact Prod.ext (funext fun x ↦ congr_arg Prod.fst (hev0 x))
        (Prod.ext (funext fun x ↦ congr_arg (fun p ↦ p.2.1) (hev0 x))
          (Prod.ext (funext fun x ↦ congr_arg (fun p ↦ p.2.2.1) (hev0 x))
            (funext fun x ↦ congr_arg (fun p ↦ p.2.2.2) (hev0 x))))
    rcases hex with ⟨x₀, hx₀, hfx₀⟩
    rcases (continuousPhaseFieldOn_iff _ _).mp ξ.2.1 with ⟨c1, c2, c3, c4⟩
    have hf_cont : ContinuousOn f Ω :=
      (((c1.inner c1).add (c2.mul c2)).add (c3.mul c3)).add (c4.mul c4)
    have hnhds : {y : Space3 | f y ≠ 0} ∈ 𝓝 x₀ :=
      ((hf_cont x₀ hx₀).continuousAt (hΩ.mem_nhds hx₀)).eventually_ne hfx₀
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds (hΩ.mem_nhds hx₀))
    exact (Metric.measure_ball_pos volume x₀ hr).trans_le (measure_mono fun y hy ↦ hball hy)
  have hM_symm : (entropyRankOneBilinForm Ω hΩ hfin).IsSymm := ⟨fun ξ η ↦ by
    simp only [entropyRankOneBilinForm_apply]
    exact setIntegral_congr_fun hΩ.measurableSet fun _ _ ↦ mul_comm _ _⟩
  have hM_psd : (entropyRankOneBilinForm Ω hΩ hfin).IsPosSemidef :=
    (LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg _ hM_symm).mpr fun _ ↦
      setIntegral_nonneg hΩ.measurableSet fun _ _ ↦ mul_self_nonneg _
  refine ⟨F, G, δF, δG, hF, hG, ?_, ?_, hli_phase, hli_var, hA_symm, hA_pos, hM_symm, hM_psd,
    by simp [knSectionalCurvature_def, knDualProduct_apply, δF, δG, mkVar]⟩
  · intro x hx; rcases heqF x hx with ⟨e1, e2, e3, e4⟩
    exact ⟨(Set.indicator_of_mem hx _).trans e1.symm, e2.symm, e3.symm, e4.symm⟩
  · intro x hx; rcases heqG x hx with ⟨e1, e2, e3, e4⟩
    exact ⟨(Set.indicator_of_mem hx _).trans e1.symm, e2.symm, e3.symm, e4.symm⟩

/-- Sharp positivity characterization for Kulkarni–Nomizu sectional curvature: for symmetric
positive-definite `A`, symmetric positive-semidefinite `M`, and linearly independent `u, v`,
`0 < knSectionalCurvature A M u v ↔ M u u ≠ 0 ∨ M v v ≠ 0`. -/
theorem knSectionalCurvature_pos_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A M : LinearMap.BilinForm ℝ V} (hA_symm : A.IsSymm) (hA_pos : ∀ z : V, z ≠ 0 → 0 < A z z)
    (hM_symm : M.IsSymm) (hM_psd : M.IsPosSemidef) {u v : V}
    (hli : LinearIndependent ℝ ![u, v]) :
    0 < knSectionalCurvature A M u v ↔ M u u ≠ 0 ∨ M v v ≠ 0 := by
  have hAu : 0 < A u u := hA_pos u (by simpa using hli.ne_zero (0 : Fin 2))
  have hAv : 0 < A v v := hA_pos v (by simpa using hli.ne_zero (1 : Fin 2))
  have hMu : 0 ≤ M u u := bilinForm_self_nonneg hM_symm hM_psd u
  have hMv : 0 ≤ M v v := bilinForm_self_nonneg hM_symm hM_psd v
  constructor
  · intro hpos
    by_contra hboth; push Not at hboth; rcases hboth with ⟨hMu0, hMv0⟩
    rw [knSectionalCurvature_eq hA_symm hM_symm, hMu0, hMv0,
      bilinForm_eq_zero_of_diag_eq_zero hM_symm hM_psd hMu0 v] at hpos
    norm_num at hpos
  · intro hor
    rw [knSectionalCurvature_eq hA_symm hM_symm]
    by_cases hMu0 : M u u = 0
    · have hMv_pos : 0 < M v v := lt_of_le_of_ne' hMv (hor.resolve_left (not_not.mpr hMu0))
      rw [hMu0, bilinForm_eq_zero_of_diag_eq_zero hM_symm hM_psd hMu0 v]
      nlinarith [mul_pos hAu hMv_pos]
    · by_cases hMv0 : M v v = 0
      · have hMu_pos : 0 < M u u := lt_of_le_of_ne' hMu hMu0
        have hMuv0 : M u v = 0 := by
          rw [hM_symm.eq u v, bilinForm_eq_zero_of_diag_eq_zero hM_symm hM_psd hMv0 u]
        rw [hMv0, hMuv0]; nlinarith [mul_pos hAv hMu_pos]
      · have hmprod : 0 < Real.sqrt (M u u) * Real.sqrt (M v v) :=
          mul_pos (Real.sqrt_pos.mpr (lt_of_le_of_ne' hMu hMu0))
            (Real.sqrt_pos.mpr (lt_of_le_of_ne' hMv hMv0))
        have hlt1 : |A u v| * |M u v| <
            (Real.sqrt (A u u) * Real.sqrt (A v v)) * (Real.sqrt (M u u) * Real.sqrt (M v v)) :=
          (mul_le_mul_of_nonneg_left (abs_bilinForm_le_sqrt_mul hM_symm hM_psd u v)
            (abs_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_right
              (abs_bilinForm_lt_sqrt_mul_of_linearIndependent hA_symm hA_pos hli) hmprod)
        have hdiag := two_mul_sqrt_le_diag_cross hAu.le hAv.le hMu hMv
        have habs : A u v * M u v ≤ |A u v| * |M u v| := by rw [← abs_mul]; exact le_abs_self _
        linarith

/-- Additive trace-positivity characterization
`0 < knSectionalCurvature A M u v ↔ 0 < M u u + M v v` for symmetric positive-definite `A`,
symmetric positive-semidefinite `M`, and linearly independent `u, v`. -/
theorem knSectionalCurvature_pos_iff_add_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A M : LinearMap.BilinForm ℝ V} (hA_symm : A.IsSymm) (hA_pos : ∀ z : V, z ≠ 0 → 0 < A z z)
    (hM_symm : M.IsSymm) (hM_psd : M.IsPosSemidef) {u v : V}
    (hli : LinearIndependent ℝ ![u, v]) :
    0 < knSectionalCurvature A M u v ↔ 0 < M u u + M v v := by
  rw [knSectionalCurvature_pos_iff hA_symm hA_pos hM_symm hM_psd hli]
  have hMu := bilinForm_self_nonneg hM_symm hM_psd u
  have hMv := bilinForm_self_nonneg hM_symm hM_psd v
  refine ⟨fun h ↦ h.elim (fun hu ↦ by linarith [lt_of_le_of_ne' hMu hu])
    (fun hv ↦ by linarith [lt_of_le_of_ne' hMv hv]), fun hsum ↦ ?_⟩
  by_contra hboth; push Not at hboth; linarith [hboth.1, hboth.2]

/-- Entropy-generator corollary: if `0 < M s s` and `s, h` are linearly independent, then
`0 < knSectionalCurvature A M s h`. -/
theorem knSectionalCurvature_pos_of_pos_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A M : LinearMap.BilinForm ℝ V} (hA_symm : A.IsSymm) (hA_pos : ∀ z : V, z ≠ 0 → 0 < A z z)
    (hM_symm : M.IsSymm) (hM_psd : M.IsPosSemidef) {s h : V} (hs : 0 < M s s)
    (hli : LinearIndependent ℝ ![s, h]) :
    0 < knSectionalCurvature A M s h :=
  (knSectionalCurvature_pos_iff hA_symm hA_pos hM_symm hM_psd hli).mpr (Or.inl hs.ne')

private theorem isPosSemidef_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : LinearMap.BilinForm ℝ V} (hSymm : A.IsSymm) (hpos : ∀ z : V, z ≠ 0 → 0 < A z z) :
    A.IsPosSemidef :=
  (LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg A hSymm).mpr fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hpos z hz).le

/-- When both `A` and `M` are symmetric positive definite, `0 < knSectionalCurvature A M u v`
holds iff `u` and `v` are linearly independent over `ℝ`. -/
theorem knSectionalCurvature_pos_iff_linearIndependent_of_posDef {V : Type*} [AddCommGroup V]
    [Module ℝ V] {A M : LinearMap.BilinForm ℝ V} (hA_symm : A.IsSymm)
    (hA_pos : ∀ z : V, z ≠ 0 → 0 < A z z) (hM_symm : M.IsSymm)
    (hM_pos : ∀ z : V, z ≠ 0 → 0 < M z z) (u v : V) :
    0 < knSectionalCurvature A M u v ↔ LinearIndependent ℝ ![u, v] := by
  refine ⟨fun hpos ↦ by_contra fun hdep ↦
    hpos.ne' (knSectionalCurvature_eq_zero_of_not_linearIndependent A M hdep), fun hli ↦ ?_⟩
  exact knSectionalCurvature_pos_of_pos_left hA_symm hA_pos hM_symm
    (isPosSemidef_of_pos hM_symm hM_pos)
    (hM_pos u (by simpa using hli.ne_zero (0 : Fin 2))) hli

/-- Proportionality characterization: when both `A` and `M` are symmetric positive definite,
`knSectionalCurvature A M u v = 0 ↔ ¬ LinearIndependent ℝ ![u, v]`. -/
theorem knSectionalCurvature_eq_zero_iff_not_linearIndependent_of_posDef {V : Type*}
    [AddCommGroup V] [Module ℝ V] {A M : LinearMap.BilinForm ℝ V} (hA_symm : A.IsSymm)
    (hA_pos : ∀ z : V, z ≠ 0 → 0 < A z z) (hM_symm : M.IsSymm)
    (hM_pos : ∀ z : V, z ≠ 0 → 0 < M z z) (u v : V) :
    knSectionalCurvature A M u v = 0 ↔ ¬ LinearIndependent ℝ ![u, v] := by
  have hnn := knSectionalCurvature_nonneg hA_symm (isPosSemidef_of_pos hA_symm hA_pos) hM_symm
    (isPosSemidef_of_pos hM_symm hM_pos) u v
  rw [← not_iff_not, not_not,
    ← knSectionalCurvature_pos_iff_linearIndependent_of_posDef hA_symm hA_pos hM_symm hM_pos]
  exact ⟨fun hne ↦ lt_of_le_of_ne' hnn hne, ne_of_gt⟩

/-! ### 4. General Infinite-Dimensional Metriplectic 4-Bracket and `G`-Metric Representation -/

/-- Pointwise Kulkarni–Nomizu integrand `(Σ_x ∧ M_x)(ξ_F, ξ_K, ξ_G, ξ_N)` evaluated at
`x ∈ Space3`. -/
def pointwiseKNIntegrand (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (x : Space3) (ξF ξK ξG ξN : PhaseSpace) : ℝ :=
  σLoc x ξF ξG * mLoc x ξK ξN - σLoc x ξF ξN * mLoc x ξK ξG +
    mLoc x ξF ξG * σLoc x ξK ξN - mLoc x ξF ξN * σLoc x ξK ξG

/-- Definitional unfolding of `pointwiseKNIntegrand`. -/
theorem pointwiseKNIntegrand_def (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (x : Space3) (ξF ξK ξG ξN : PhaseSpace) :
    pointwiseKNIntegrand σLoc mLoc x ξF ξK ξG ξN =
      σLoc x ξF ξG * mLoc x ξK ξN - σLoc x ξF ξN * mLoc x ξK ξG +
        mLoc x ξF ξG * σLoc x ξK ξN - mLoc x ξF ξN * σLoc x ξK ξG := by
  rfl

/-- Weighted pointwise Kulkarni–Nomizu functional 4-bracket
`(F, K; G, N)(ψ) = ∫_{x ∈ Ω} W(x) (Σ_x ∧ M_x)(δF/δψ, δK/δψ, δG/δψ, δN/δψ)`. -/
def weightedPointwiseKNBracket (Ω : Set Space3) (W : Space3 → ℝ)
    (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) : ℝ :=
  ∫ x in Ω, W x * pointwiseKNIntegrand σLoc mLoc x
    (variationalDeriv Ω F ψ) (variationalDeriv Ω K ψ)
    (variationalDeriv Ω G ψ) (variationalDeriv Ω N ψ)

/-- Definitional unfolding of `weightedPointwiseKNBracket`. -/
theorem weightedPointwiseKNBracket_def (Ω : Set Space3) (W : Space3 → ℝ)
    (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    weightedPointwiseKNBracket Ω W σLoc mLoc F K G N ψ =
      ∫ x in Ω, W x *
        (σLoc x (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ) *
            mLoc x (variationalDeriv Ω K ψ) (variationalDeriv Ω N ψ) -
          σLoc x (variationalDeriv Ω F ψ) (variationalDeriv Ω N ψ) *
            mLoc x (variationalDeriv Ω K ψ) (variationalDeriv Ω G ψ) +
          mLoc x (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ) *
            σLoc x (variationalDeriv Ω K ψ) (variationalDeriv Ω N ψ) -
          mLoc x (variationalDeriv Ω F ψ) (variationalDeriv Ω N ψ) *
            σLoc x (variationalDeriv Ω K ψ) (variationalDeriv Ω G ψ)) := by
  rfl

/-- Symmetry of `weightedPointwiseKNBracket` under swapping `σLoc` and `mLoc`. -/
theorem weightedPointwiseKNBracket_comm (Ω : Set Space3) (W : Space3 → ℝ)
    (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    weightedPointwiseKNBracket Ω W σLoc mLoc F K G N ψ =
      weightedPointwiseKNBracket Ω W mLoc σLoc F K G N ψ := by
  rw [weightedPointwiseKNBracket_def, weightedPointwiseKNBracket_def]
  exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun _ ↦ by ring)

/-- First-pair antisymmetry `(F, K; G, N) = -(K, F; G, N)` of `weightedPointwiseKNBracket`. -/
theorem weightedPointwiseKNBracket_antisymm_first (Ω : Set Space3) (W : Space3 → ℝ)
    (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    weightedPointwiseKNBracket Ω W σLoc mLoc F K G N ψ =
      -weightedPointwiseKNBracket Ω W σLoc mLoc K F G N ψ := by
  rw [weightedPointwiseKNBracket_def, weightedPointwiseKNBracket_def, ← integral_neg]
  exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun _ ↦ by ring)

/-- Second-pair antisymmetry `(F, K; G, N) = -(F, K; N, G)` of `weightedPointwiseKNBracket`. -/
theorem weightedPointwiseKNBracket_antisymm_second (Ω : Set Space3) (W : Space3 → ℝ)
    (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    weightedPointwiseKNBracket Ω W σLoc mLoc F K G N ψ =
      -weightedPointwiseKNBracket Ω W σLoc mLoc F K N G ψ := by
  rw [weightedPointwiseKNBracket_def, weightedPointwiseKNBracket_def, ← integral_neg]
  exact congr_arg (fun f : Space3 → ℝ ↦ ∫ x in Ω, f x) (funext fun _ ↦ by ring)

/-- Pair-interchange symmetry `(F, K; G, N) = (G, N; F, K)` of `weightedPointwiseKNBracket` for
pointwise symmetric operator fields `σLoc` and `mLoc`. -/
theorem weightedPointwiseKNBracket_swap_pairs {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    (W : Space3 → ℝ) {σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ}
    (hσ : ∀ x ∈ Ω, ∀ ξ₁ ξ₂, σLoc x ξ₁ ξ₂ = σLoc x ξ₂ ξ₁)
    (hm : ∀ x ∈ Ω, ∀ ξ₁ ξ₂, mLoc x ξ₁ ξ₂ = mLoc x ξ₂ ξ₁)
    (F K G N : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    weightedPointwiseKNBracket Ω W σLoc mLoc F K G N ψ =
      weightedPointwiseKNBracket Ω W σLoc mLoc G N F K ψ := by
  rw [weightedPointwiseKNBracket_def, weightedPointwiseKNBracket_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  rw [hσ x hx (variationalDeriv Ω G ψ), hσ x hx (variationalDeriv Ω G ψ),
    hσ x hx (variationalDeriv Ω N ψ), hσ x hx (variationalDeriv Ω N ψ),
    hm x hx (variationalDeriv Ω G ψ), hm x hx (variationalDeriv Ω G ψ),
    hm x hx (variationalDeriv Ω N ψ), hm x hx (variationalDeriv Ω N ψ)]
  ring

/-- Algebraic first Bianchi identity for `weightedPointwiseKNBracket` on measurable `Ω`. -/
theorem weightedPointwiseKNBracket_bianchi {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    (W : Space3 → ℝ) {σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ}
    (hσ : ∀ x ∈ Ω, ∀ ξ₁ ξ₂, σLoc x ξ₁ ξ₂ = σLoc x ξ₂ ξ₁)
    (hm : ∀ x ∈ Ω, ∀ ξ₁ ξ₂, mLoc x ξ₁ ξ₂ = mLoc x ξ₂ ξ₁)
    {F K G N : PhaseSpace → ℝ} {ψ : PhaseSpace}
    (hi₁ : IntegrableOn (fun x ↦ W x * pointwiseKNIntegrand σLoc mLoc x
      (variationalDeriv Ω F ψ) (variationalDeriv Ω K ψ)
      (variationalDeriv Ω G ψ) (variationalDeriv Ω N ψ)) Ω volume)
    (hi₂ : IntegrableOn (fun x ↦ W x * pointwiseKNIntegrand σLoc mLoc x
      (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ)
      (variationalDeriv Ω N ψ) (variationalDeriv Ω K ψ)) Ω volume)
    (hi₃ : IntegrableOn (fun x ↦ W x * pointwiseKNIntegrand σLoc mLoc x
      (variationalDeriv Ω F ψ) (variationalDeriv Ω N ψ)
      (variationalDeriv Ω K ψ) (variationalDeriv Ω G ψ)) Ω volume) :
    weightedPointwiseKNBracket Ω W σLoc mLoc F K G N ψ +
      weightedPointwiseKNBracket Ω W σLoc mLoc F G N K ψ +
      weightedPointwiseKNBracket Ω W σLoc mLoc F N K G ψ = 0 := by
  simp only [weightedPointwiseKNBracket]
  have hi₁₂ : IntegrableOn (fun x ↦ W x * pointwiseKNIntegrand σLoc mLoc x
      (variationalDeriv Ω F ψ) (variationalDeriv Ω K ψ)
      (variationalDeriv Ω G ψ) (variationalDeriv Ω N ψ) +
    W x * pointwiseKNIntegrand σLoc mLoc x
      (variationalDeriv Ω F ψ) (variationalDeriv Ω G ψ)
      (variationalDeriv Ω N ψ) (variationalDeriv Ω K ψ)) Ω volume := Integrable.add hi₁ hi₂
  rw [← integral_add hi₁ hi₂, ← integral_add hi₁₂ hi₃]
  refine (setIntegral_congr_fun hΩ (g := 0) fun x hx ↦ ?_).trans (by simp)
  simp only [pointwiseKNIntegrand_def, hσ x hx (variationalDeriv Ω G ψ) (variationalDeriv Ω K ψ),
    hσ x hx (variationalDeriv Ω N ψ) (variationalDeriv Ω G ψ),
    hσ x hx (variationalDeriv Ω N ψ) (variationalDeriv Ω K ψ),
    hm x hx (variationalDeriv Ω G ψ) (variationalDeriv Ω K ψ),
    hm x hx (variationalDeriv Ω N ψ) (variationalDeriv Ω G ψ),
    hm x hx (variationalDeriv Ω N ψ) (variationalDeriv Ω K ψ), Pi.zero_apply]
  ring

/-- Energy conservation `(H, H; S, H) = 0` for `weightedPointwiseKNBracket`. -/
@[simp, grind =]
theorem weightedPointwiseKNBracket_first_law (Ω : Set Space3) (W : Space3 → ℝ)
    (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (H S : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    weightedPointwiseKNBracket Ω W σLoc mLoc H H S H ψ = 0 := by
  rw [weightedPointwiseKNBracket_def]
  have hz : ∀ x, W x *
      (σLoc x (variationalDeriv Ω H ψ) (variationalDeriv Ω S ψ) *
          mLoc x (variationalDeriv Ω H ψ) (variationalDeriv Ω H ψ) -
        σLoc x (variationalDeriv Ω H ψ) (variationalDeriv Ω H ψ) *
          mLoc x (variationalDeriv Ω H ψ) (variationalDeriv Ω S ψ) +
        mLoc x (variationalDeriv Ω H ψ) (variationalDeriv Ω S ψ) *
          σLoc x (variationalDeriv Ω H ψ) (variationalDeriv Ω H ψ) -
        mLoc x (variationalDeriv Ω H ψ) (variationalDeriv Ω H ψ) *
          σLoc x (variationalDeriv Ω H ψ) (variationalDeriv Ω S ψ)) = 0 := fun _ ↦ by ring
  simp [hz]

/-- Nonnegative entropy production `0 ≤ (S, H; S, H)` for `weightedPointwiseKNBracket` under
nonnegative weight `W` and pointwise symmetric positive-semidefinite bilinear forms `ALoc x`,
`MLoc x`. -/
theorem weightedPointwiseKNBracket_second_law {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {W : Space3 → ℝ} (hW : ∀ x ∈ Ω, 0 ≤ W x)
    (ALoc MLoc : Space3 → LinearMap.BilinForm ℝ PhaseSpace)
    (hA_symm : ∀ x ∈ Ω, (ALoc x).IsSymm) (hA_psd : ∀ x ∈ Ω, (ALoc x).IsPosSemidef)
    (hM_symm : ∀ x ∈ Ω, (MLoc x).IsSymm) (hM_psd : ∀ x ∈ Ω, (MLoc x).IsPosSemidef)
    (S H : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    0 ≤ weightedPointwiseKNBracket Ω W
      (fun x ξ₁ ξ₂ ↦ ALoc x ξ₁ ξ₂) (fun x ξ₁ ξ₂ ↦ MLoc x ξ₁ ξ₂) S H S H ψ := by
  rw [weightedPointwiseKNBracket_def]
  refine setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hW x hx) ?_
  simpa only [knSectionalCurvature_def, knDualProduct_apply] using
    knSectionalCurvature_nonneg (hA_symm x hx) (hA_psd x hx) (hM_symm x hx) (hM_psd x hx)
      (variationalDeriv Ω S ψ) (variationalDeriv Ω H ψ)

/-- Pointwise dissipative `G`-metric density obtained by contracting `pointwiseKNIntegrand` with
weight `W x` and Hamiltonian variation `ξH` in the second and fourth slots. -/
def pointwiseGMetric (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ) (W : Space3 → ℝ)
    (ξH : PhaseSpace) (x : Space3) (ξ η : PhaseSpace) : ℝ :=
  W x * pointwiseKNIntegrand σLoc mLoc x ξ ξH η ξH

/-- Definitional unfolding of `pointwiseGMetric`. -/
theorem pointwiseGMetric_def (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (W : Space3 → ℝ) (ξH : PhaseSpace) (x : Space3) (ξ η : PhaseSpace) :
    pointwiseGMetric σLoc mLoc W ξH x ξ η =
      W x * pointwiseKNIntegrand σLoc mLoc x ξ ξH η ξH := by
  rfl

/-- Simp evaluation of `pointwiseGMetric`. -/
@[simp, grind =]
theorem pointwiseGMetric_apply (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (W : Space3 → ℝ) (ξH : PhaseSpace) (x : Space3) (ξ η : PhaseSpace) :
    pointwiseGMetric σLoc mLoc W ξH x ξ η =
      W x * pointwiseKNIntegrand σLoc mLoc x ξ ξH η ξH := by
  rfl

/-- Gradient-system representation of dissipative 4-bracket dynamics `(o, H; S, H)(ψ)` as the
spatial integral of `pointwiseGMetric` applied to the observable and entropy variations. -/
theorem weightedPointwiseKNBracket_eq_integral_pointwiseGMetric (Ω : Set Space3) (W : Space3 → ℝ)
    (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (o H S : PhaseSpace → ℝ) (ψ : PhaseSpace) :
    weightedPointwiseKNBracket Ω W σLoc mLoc o H S H ψ =
      ∫ x in Ω, pointwiseGMetric σLoc mLoc W (variationalDeriv Ω H ψ) x
        (variationalDeriv Ω o ψ) (variationalDeriv Ω S ψ) := by
  rw [weightedPointwiseKNBracket]
  rfl

/-- Symmetry of `pointwiseGMetric` in `(ξ, η)` when `σLoc x` and `mLoc x` are symmetric at `x`. -/
theorem pointwiseGMetric_symm {σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ}
    (W : Space3 → ℝ) (ξH : PhaseSpace) {x : Space3}
    (hσ : ∀ ξ₁ ξ₂, σLoc x ξ₁ ξ₂ = σLoc x ξ₂ ξ₁)
    (hm : ∀ ξ₁ ξ₂, mLoc x ξ₁ ξ₂ = mLoc x ξ₂ ξ₁) (ξ η : PhaseSpace) :
    pointwiseGMetric σLoc mLoc W ξH x ξ η = pointwiseGMetric σLoc mLoc W ξH x η ξ := by
  rw [pointwiseGMetric_apply, pointwiseGMetric_apply, pointwiseKNIntegrand_def,
    pointwiseKNIntegrand_def, hσ η ξ, hσ η ξH, hσ ξH ξ, hm η ξ, hm η ξH, hm ξH ξ]
  ring

/-- Diagonal nonnegativity `0 ≤ pointwiseGMetric ... ξ ξ` for nonnegative weight `W x` and
symmetric positive-semidefinite bilinear forms `ALoc x` and `MLoc x`. -/
theorem pointwiseGMetric_self_nonneg {W : Space3 → ℝ} {x : Space3} (hW : 0 ≤ W x)
    (ALoc MLoc : Space3 → LinearMap.BilinForm ℝ PhaseSpace)
    (hA_symm : (ALoc x).IsSymm) (hA_psd : (ALoc x).IsPosSemidef)
    (hM_symm : (MLoc x).IsSymm) (hM_psd : (MLoc x).IsPosSemidef)
    (ξH ξ : PhaseSpace) :
    0 ≤ pointwiseGMetric (fun y ξ₁ ξ₂ ↦ ALoc y ξ₁ ξ₂) (fun y ξ₁ ξ₂ ↦ MLoc y ξ₁ ξ₂)
      W ξH x ξ ξ := by
  rw [pointwiseGMetric_apply, pointwiseKNIntegrand_def]
  refine mul_nonneg hW ?_
  simpa only [knSectionalCurvature_def, knDualProduct_apply] using
    knSectionalCurvature_nonneg hA_symm hA_psd hM_symm hM_psd ξ ξH

/-- Left Hamiltonian degeneracy `pointwiseGMetric σLoc mLoc W ξH x ξH η = 0`. -/
theorem pointwiseGMetric_hamiltonian_left (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (W : Space3 → ℝ) (ξH : PhaseSpace) (x : Space3) (η : PhaseSpace) :
    pointwiseGMetric σLoc mLoc W ξH x ξH η = 0 := by
  rw [pointwiseGMetric_apply, pointwiseKNIntegrand_def]
  ring

/-- Right Hamiltonian degeneracy `pointwiseGMetric σLoc mLoc W ξH x ξ ξH = 0`. -/
theorem pointwiseGMetric_hamiltonian_right (σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ)
    (W : Space3 → ℝ) (ξH : PhaseSpace) (x : Space3) (ξ : PhaseSpace) :
    pointwiseGMetric σLoc mLoc W ξH x ξ ξH = 0 := by
  rw [pointwiseGMetric_apply, pointwiseKNIntegrand_def]
  ring

/-- Germ-local left linearity on `Ω`: `L x · η` is `ℝ`-linear and depends on its first argument
only through its `=ᶠ[𝓝 x]` germ (covering algebraic contractions and differential operators). -/
def IsGermLocalLinearFirst (Ω : Set Space3) (L : Space3 → PhaseSpace → PhaseSpace → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ (a b : ℝ) (ξ₁ ξ₂ η : PhaseSpace),
    L x (a • ξ₁ + b • ξ₂) η = a * L x ξ₁ η + b * L x ξ₂ η) ∧
  ∀ x ∈ Ω, ∀ (ξ₁ ξ₂ η : PhaseSpace),
    (ξ₁.1 =ᶠ[𝓝 x] ξ₂.1 ∧ ξ₁.2.1 =ᶠ[𝓝 x] ξ₂.2.1 ∧
      ξ₁.2.2.1 =ᶠ[𝓝 x] ξ₂.2.2.1 ∧ ξ₁.2.2.2 =ᶠ[𝓝 x] ξ₂.2.2.2) →
      L x ξ₁ η = L x ξ₂ η

/-- Definitional unfolding of `IsGermLocalLinearFirst`. -/
theorem isGermLocalLinearFirst_def (Ω : Set Space3)
    (L : Space3 → PhaseSpace → PhaseSpace → ℝ) :
    IsGermLocalLinearFirst Ω L =
      ((∀ x ∈ Ω, ∀ (a b : ℝ) (ξ₁ ξ₂ η : PhaseSpace),
        L x (a • ξ₁ + b • ξ₂) η = a * L x ξ₁ η + b * L x ξ₂ η) ∧
      ∀ x ∈ Ω, ∀ (ξ₁ ξ₂ η : PhaseSpace),
        (ξ₁.1 =ᶠ[𝓝 x] ξ₂.1 ∧ ξ₁.2.1 =ᶠ[𝓝 x] ξ₂.2.1 ∧
          ξ₁.2.2.1 =ᶠ[𝓝 x] ξ₂.2.2.1 ∧ ξ₁.2.2.2 =ᶠ[𝓝 x] ξ₂.2.2.2) →
          L x ξ₁ η = L x ξ₂ η) := by
  rfl

/-- Leibniz derivation rule in the first slot `(F * H, K; G, N) = F (H, K; G, N) + (F, K; G, N) H`
for `weightedPointwiseKNBracket` on an open domain `Ω`. -/
theorem weightedPointwiseKNBracket_leibniz_first {Ω : Set Space3} (hΩ : IsOpen Ω)
    (W : Space3 → ℝ) {σLoc mLoc : Space3 → PhaseSpace → PhaseSpace → ℝ}
    (hσ : IsGermLocalLinearFirst Ω σLoc) (hm : IsGermLocalLinearFirst Ω mLoc)
    {F H K G N : PhaseSpace → ℝ} {ψ ξF ξH : PhaseSpace}
    (hF : HasVariationalDerivOn Ω F ψ ξF) (hH : HasVariationalDerivOn Ω H ψ ξH)
    (hiH : IntegrableOn (fun x ↦ W x * pointwiseKNIntegrand σLoc mLoc x
      (variationalDeriv Ω H ψ) (variationalDeriv Ω K ψ)
      (variationalDeriv Ω G ψ) (variationalDeriv Ω N ψ)) Ω volume)
    (hiF : IntegrableOn (fun x ↦ W x * pointwiseKNIntegrand σLoc mLoc x
      (variationalDeriv Ω F ψ) (variationalDeriv Ω K ψ)
      (variationalDeriv Ω G ψ) (variationalDeriv Ω N ψ)) Ω volume) :
    weightedPointwiseKNBracket Ω W σLoc mLoc (fun φ ↦ F φ * H φ) K G N ψ =
      F ψ * weightedPointwiseKNBracket Ω W σLoc mLoc H K G N ψ +
        weightedPointwiseKNBracket Ω W σLoc mLoc F K G N ψ * H ψ := by
  have hFH := hF.mul hΩ hH
  simp only [weightedPointwiseKNBracket]
  rw [← integral_const_mul, ← integral_mul_const,
    ← integral_add (hiH.const_mul (F ψ)) (hiF.mul_const (H ψ))]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
  have hevF := hF.eventuallyEq_of_mem hΩ hx
  have hevH := hH.eventuallyEq_of_mem hΩ hx
  have hevFH := hFH.eventuallyEq_of_mem hΩ hx
  have hcomb :=
    And.intro (hevFH.1.trans ((hevF.1.symm.const_smul (H ψ)).add (hevH.1.symm.const_smul (F ψ))))
      (And.intro
        (hevFH.2.1.trans ((hevF.2.1.symm.const_smul (H ψ)).add (hevH.2.1.symm.const_smul (F ψ))))
        (And.intro
          (hevFH.2.2.1.trans
            ((hevF.2.2.1.symm.const_smul (H ψ)).add (hevH.2.2.1.symm.const_smul (F ψ))))
          (hevFH.2.2.2.trans
            ((hevF.2.2.2.symm.const_smul (H ψ)).add (hevH.2.2.2.symm.const_smul (F ψ))))))
  have hσ_eq : ∀ η, σLoc x (variationalDeriv Ω (fun φ ↦ F φ * H φ) ψ) η =
      H ψ * σLoc x (variationalDeriv Ω F ψ) η + F ψ * σLoc x (variationalDeriv Ω H ψ) η :=
    fun η ↦ (hσ.2 x hx _ _ η hcomb).trans (hσ.1 x hx (H ψ) (F ψ) _ _ η)
  have hm_eq : ∀ η, mLoc x (variationalDeriv Ω (fun φ ↦ F φ * H φ) ψ) η =
      H ψ * mLoc x (variationalDeriv Ω F ψ) η + F ψ * mLoc x (variationalDeriv Ω H ψ) η :=
    fun η ↦ (hm.2 x hx _ _ η hcomb).trans (hm.1 x hx (H ψ) (F ψ) _ _ η)
  simp only [pointwiseKNIntegrand_def, hσ_eq, hm_eq]
  ring

/-- Pullback `(f, g) ↦ A(d f, d g)` of a `P`-bilinear operator form `A : V →ₗ[P] V →ₗ[P] P` along
a derivation `d : Derivation ℝ P V`. -/
def pullbackSymmBiderivation {P V : Type*} [CommRing P] [Algebra ℝ P] [AddCommGroup V]
    [Module ℝ V] [Module P V] [IsScalarTower ℝ P V] (d : Derivation ℝ P V)
    (A : V →ₗ[P] V →ₗ[P] P) : P →ₗ[ℝ] P →ₗ[ℝ] P :=
  LinearMap.mk₂ ℝ (fun f g ↦ A (d f) (d g))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun c f g ↦ by
      rw [Derivation.map_smul, ← algebraMap_smul P c (d f), map_smul, LinearMap.smul_apply,
        algebraMap_smul])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun c f g ↦ by
      rw [Derivation.map_smul, ← algebraMap_smul P c (d g), map_smul, algebraMap_smul])

/-- Simp evaluation of `pullbackSymmBiderivation`. -/
@[simp, grind =]
theorem pullbackSymmBiderivation_apply {P V : Type*} [CommRing P] [Algebra ℝ P] [AddCommGroup V]
    [Module ℝ V] [Module P V] [IsScalarTower ℝ P V] (d : Derivation ℝ P V)
    (A : V →ₗ[P] V →ₗ[P] P) (f g : P) :
    pullbackSymmBiderivation d A f g = A (d f) (d g) := by
  rfl

/-- Pulling back a symmetric `P`-bilinear form along `d : Derivation ℝ P V` yields a symmetric
`ℝ`-biderivation (`LinearMap.IsSymmBiderivation`). -/
theorem isSymmBiderivation_pullbackSymmBiderivation {P V : Type*} [CommRing P] [Algebra ℝ P]
    [AddCommGroup V] [Module ℝ V] [Module P V] [IsScalarTower ℝ P V] (d : Derivation ℝ P V)
    {A : V →ₗ[P] V →ₗ[P] P} (hA : ∀ u v : V, A u v = A v u) :
    (pullbackSymmBiderivation d A).IsSymmBiderivation := by
  rw [LinearMap.isSymmBiderivation_iff]
  refine ⟨fun f g ↦ hA (d f) (d g), fun f g h ↦ ?_⟩
  simp only [pullbackSymmBiderivation_apply, Derivation.leibniz, map_add, map_smul, smul_eq_mul]
  ring

/-- Weighted algebraic Kulkarni–Nomizu 4-bracket `W • (A(d·, d·) ∧ M(d·, d·))` on a commutative
`ℝ`-algebra of observables `P`. -/
def weightedKNFourBracket {P V : Type*} [CommRing P] [Algebra ℝ P] [AddCommGroup V]
    [Module ℝ V] [Module P V] [IsScalarTower ℝ P V] (W : P) (d : Derivation ℝ P V)
    (A M : V →ₗ[P] V →ₗ[P] P) : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P :=
  W • LinearMap.kulkarniNomizuBiderivation (pullbackSymmBiderivation d A)
    (pullbackSymmBiderivation d M)

/-- Simp evaluation of `weightedKNFourBracket`. -/
@[simp, grind =]
theorem weightedKNFourBracket_apply {P V : Type*} [CommRing P] [Algebra ℝ P] [AddCommGroup V]
    [Module ℝ V] [Module P V] [IsScalarTower ℝ P V] (W : P) (d : Derivation ℝ P V)
    (A M : V →ₗ[P] V →ₗ[P] P) (f k g n : P) :
    weightedKNFourBracket W d A M f k g n =
      W * (A (d f) (d g) * M (d k) (d n) - A (d f) (d n) * M (d k) (d g) +
        M (d f) (d g) * A (d k) (d n) - M (d f) (d n) * A (d k) (d g)) := by
  simp only [weightedKNFourBracket, LinearMap.smul_apply,
    LinearMap.kulkarniNomizuBiderivation_apply, pullbackSymmBiderivation_apply, smul_eq_mul]

/-- Every `weightedKNFourBracket` of symmetric `P`-bilinear forms satisfies
`LinearMap.IsMetriplecticFourBracket`. -/
theorem isMetriplecticFourBracket_weightedKNFourBracket {P V : Type*} [CommRing P] [Algebra ℝ P]
    [AddCommGroup V] [Module ℝ V] [Module P V] [IsScalarTower ℝ P V] (W : P)
    (d : Derivation ℝ P V) {A M : V →ₗ[P] V →ₗ[P] P} (hA : ∀ u v, A u v = A v u)
    (hM : ∀ u v, M u v = M v u) :
    (weightedKNFourBracket W d A M).IsMetriplecticFourBracket := by
  have hDA := isSymmBiderivation_pullbackSymmBiderivation d hA
  have hDM := isSymmBiderivation_pullbackSymmBiderivation d hM
  exact LinearMap.smul_algebra_isMetriplecticFourBracket W
    (hDA.isMetriplecticFourBracket_kulkarniNomizuBiderivation hDM)

/-- Over a linearly ordered strict ordered `ℝ`-algebra `P`, `0 ≤ W` and PSD Cauchy–Schwarz forms
`A, M` make `weightedKNFourBracket W d A M` satisfy
`LinearMap.IsNonnegMetriplecticFourBracket`. -/
theorem isNonnegMetriplecticFourBracket_weightedKNFourBracket {P V : Type*} [CommRing P]
    [LinearOrder P] [IsStrictOrderedRing P] [Algebra ℝ P] [AddCommGroup V] [Module ℝ V]
    [Module P V] [IsScalarTower ℝ P V] {W : P} (hW : 0 ≤ W) (d : Derivation ℝ P V)
    {A M : V →ₗ[P] V →ₗ[P] P} (hA : ∀ u v, A u v = A v u) (hM : ∀ u v, M u v = M v u)
    (hA_nn : ∀ u, 0 ≤ A u u) (hM_nn : ∀ u, 0 ≤ M u u)
    (hA_cs : ∀ u v, (A u v) ^ 2 ≤ A u u * A v v) (hM_cs : ∀ u v, (M u v) ^ 2 ≤ M u u * M v v) :
    (weightedKNFourBracket W d A M).IsNonnegMetriplecticFourBracket := by
  have hDA := isSymmBiderivation_pullbackSymmBiderivation d hA
  have hDM := isSymmBiderivation_pullbackSymmBiderivation d hM
  have hbase := hDA.isNonnegMetriplecticFourBracket_kulkarniNomizuBiderivation hDM
    (fun f ↦ hA_nn (d f)) (fun f ↦ hM_nn (d f)) (fun f g ↦ hA_cs (d f) (d g))
    (fun f g ↦ hM_cs (d f) (d g))
  rw [LinearMap.isNonnegMetriplecticFourBracket_iff]
  intro f g
  simpa only [weightedKNFourBracket, LinearMap.smul_apply, smul_eq_mul] using
    mul_nonneg hW (hbase.nonneg f g)

/-! ### 5. General Metriplectic 2-Bracket and Helmholtz Free-Energy Laws -/

/-- Global Helmholtz free-energy functional `ℱ(ψ) = H(ψ) - 𝒯 S(ψ)`. -/
def helmholtzFunctional (H S : PhaseSpace → ℝ) (𝒯 : ℝ) (ψ : PhaseSpace) : ℝ :=
  H ψ - 𝒯 * S ψ

/-- Definitional unfolding of `helmholtzFunctional`. -/
theorem helmholtzFunctional_def (H S : PhaseSpace → ℝ) (𝒯 : ℝ) (ψ : PhaseSpace) :
    helmholtzFunctional H S 𝒯 ψ = H ψ - 𝒯 * S ψ := by
  rfl

/-- Simp evaluation of `helmholtzFunctional`. -/
@[simp, grind =]
theorem helmholtzFunctional_apply (H S : PhaseSpace → ℝ) (𝒯 : ℝ) (ψ : PhaseSpace) :
    helmholtzFunctional H S 𝒯 ψ = H ψ - 𝒯 * S ψ := by
  rfl

/-- Equality `helmholtzFunctional H S 𝒯 = H - 𝒯 • S` in `PhaseSpace → ℝ`. -/
theorem helmholtzFunctional_eq_sub_smul (H S : PhaseSpace → ℝ) (𝒯 : ℝ) :
    helmholtzFunctional H S 𝒯 = H - 𝒯 • S := by
  rfl

/-- Metriplectic 2-bracket `(F, G)_H = (F, H; G, H)` induced by a 4-bracket `B₄` and Hamiltonian
`H`. -/
def inducedTwoBracket {P : Type*} [AddCommGroup P] [Module ℝ P]
    (B₄ : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P) (H : P) : P →ₗ[ℝ] P →ₗ[ℝ] P :=
  LinearMap.mk₂ ℝ (fun F G ↦ B₄ F H G H)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])

/-- Definitional unfolding of `inducedTwoBracket`. -/
theorem inducedTwoBracket_def {P : Type*} [AddCommGroup P] [Module ℝ P]
    (B₄ : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P) (H F G : P) :
    inducedTwoBracket B₄ H F G = B₄ F H G H := by
  rfl

/-- Simp evaluation of `inducedTwoBracket`. -/
@[simp, grind =]
theorem inducedTwoBracket_apply {P : Type*} [AddCommGroup P] [Module ℝ P]
    (B₄ : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P) (H F G : P) :
    inducedTwoBracket B₄ H F G = B₄ F H G H := by
  rfl

/-- Symmetry `(F, G)_H = (G, F)_H` of `inducedTwoBracket` for a metriplectic 4-bracket. -/
theorem inducedTwoBracket_symm {P : Type*} [CommRing P] [Algebra ℝ P]
    {B₄ : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P} (hM : B₄.IsMetriplecticFourBracket)
    (H F G : P) : inducedTwoBracket B₄ H F G = inducedTwoBracket B₄ H G F :=
  hM.swap_pairs F H G H

/-- Every metriplectic 4-bracket induces a symmetric biderivation `inducedTwoBracket B₄ H`. -/
theorem isSymmBiderivation_inducedTwoBracket {P : Type*} [CommRing P] [Algebra ℝ P]
    {B₄ : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P} (hM : B₄.IsMetriplecticFourBracket) (H : P) :
    (inducedTwoBracket B₄ H).IsSymmBiderivation := by
  rw [LinearMap.isSymmBiderivation_iff]
  refine ⟨inducedTwoBracket_symm hM H, fun F G K ↦ ?_⟩
  simp only [inducedTwoBracket_apply, hM.leibniz_third]; ring

/-- Right Hamiltonian degeneracy `(F, H)_H = 0` of `inducedTwoBracket`. -/
theorem inducedTwoBracket_hamiltonian_right {P : Type*} [CommRing P] [Algebra ℝ P]
    {B₄ : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P} (hM : B₄.IsMetriplecticFourBracket)
    (H F : P) : inducedTwoBracket B₄ H F H = 0 :=
  hM.apply_self_second F H H

/-- Left Hamiltonian degeneracy `(H, F)_H = 0` of `inducedTwoBracket`. -/
theorem inducedTwoBracket_hamiltonian_left {P : Type*} [CommRing P] [Algebra ℝ P]
    {B₄ : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P} (hM : B₄.IsMetriplecticFourBracket)
    (H F : P) : inducedTwoBracket B₄ H H F = 0 :=
  hM.apply_self_first H F H

/-- Diagonal nonnegativity `0 ≤ (F, F)_H` of `inducedTwoBracket` from 4-bracket nonnegativity. -/
theorem inducedTwoBracket_nonneg {P : Type*} [CommRing P] [Algebra ℝ P] [LE P]
    {B₄ : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P} (hM : B₄.IsNonnegMetriplecticFourBracket)
    (H F : P) : 0 ≤ inducedTwoBracket B₄ H F F :=
  hM.nonneg F H

/-- Binary-bracket energy conservation `{H, H - 𝒯 • S} - (H, H - 𝒯 • S)_H = 0` for the Helmholtz
free-energy generator `H - 𝒯 • S`. -/
theorem metriplecticTwoBracket_first_law {P : Type*} [AddCommGroup P] [Module ℝ P]
    (B₂ G₂ : P →ₗ[ℝ] P →ₗ[ℝ] P) {H S : P} (𝒯 : ℝ)
    (hB_self : B₂ H H = 0) (hCas : B₂ H S = 0)
    (hG_symm : ∀ F K : P, G₂ F K = G₂ K F) (hG_deg : ∀ F : P, G₂ F H = 0) :
    B₂ H (H - 𝒯 • S) - G₂ H (H - 𝒯 • S) = 0 := by
  have hGH0 : G₂ H S = 0 := (hG_symm H S).trans (hG_deg S)
  simp [map_sub, map_smul, hB_self, hCas, hG_deg H, hGH0]

/-- Binary-bracket entropy production identity `{S, H - 𝒯 • S} - (S, H - 𝒯 • S)_H = 𝒯 • (S, S)_H`
for the Helmholtz free-energy generator `H - 𝒯 • S`. -/
theorem metriplecticTwoBracket_second_law_eq {P : Type*} [AddCommGroup P] [Module ℝ P]
    (B₂ G₂ : P →ₗ[ℝ] P →ₗ[ℝ] P) {H S : P} (𝒯 : ℝ)
    (hSH : B₂ S H = 0) (hSS : B₂ S S = 0) (hG_deg : G₂ S H = 0) :
    B₂ S (H - 𝒯 • S) - G₂ S (H - 𝒯 • S) = 𝒯 • G₂ S S := by
  simp [map_sub, map_smul, hSH, hSS, hG_deg]

/-- Nonnegativity of binary-bracket entropy production `0 ≤ ({S, ℱ} - (S, ℱ)_H)(ψ)` when `0 ≤ 𝒯`
and `0 ≤ G₂ S S ψ`. -/
theorem metriplecticTwoBracket_second_law_nonneg (B₂ G₂ : (PhaseSpace → ℝ) →ₗ[ℝ]
    (PhaseSpace → ℝ) →ₗ[ℝ] (PhaseSpace → ℝ)) {H S : PhaseSpace → ℝ} {𝒯 : ℝ} (h𝒯 : 0 ≤ 𝒯)
    (hSH : B₂ S H = 0) (hSS : B₂ S S = 0) (hG_deg : G₂ S H = 0) {ψ : PhaseSpace}
    (hpos : 0 ≤ G₂ S S ψ) :
    0 ≤ (B₂ S (helmholtzFunctional H S 𝒯) - G₂ S (helmholtzFunctional H S 𝒯)) ψ := by
  rw [helmholtzFunctional_eq_sub_smul,
    metriplecticTwoBracket_second_law_eq B₂ G₂ 𝒯 hSH hSS hG_deg]
  exact mul_nonneg h𝒯 hpos

/-- Equivalence at unit temperature between `{o, H - S} - (o, H - S)_H` and
`LinearMap.metriplecticDerivation` `{o, H} + (o, H; S, H)` when `S ∈ hB.poissonCenter`. -/
theorem twoBracket_helmholtz_eq_metriplecticDerivation {P : Type*} [CommRing P] [Algebra ℝ P]
    {B₂ : P →ₗ[ℝ] P →ₗ[ℝ] P} {B₄ : P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P →ₗ[ℝ] P}
    (hB : B₂.IsPoissonBracket) (hM : B₄.IsMetriplecticFourBracket) (H : P) {S : P}
    (hS : S ∈ hB.poissonCenter) (o : P) :
    B₂ o (H - S) - inducedTwoBracket B₄ H o (H - S) =
      LinearMap.metriplecticDerivation hB hM H S o := by
  have hoS : B₂ o S = 0 := by rw [hB.skew o S, (hB.mem_poissonCenter_iff.mp hS) o, neg_zero]
  simp [map_sub, hoS, hM.apply_self_second o H H, LinearMap.metriplecticDerivation_apply]

end

end Papers.arxiv_2402_11116
