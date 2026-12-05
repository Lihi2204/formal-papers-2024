module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Papers.arxiv_2410_12094.Defs
public import Papers.arxiv_2410_12094.Normality

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Complex.Circle

/-!
# Single-Measure Reduction to Classical Orthogonal Polynomials on the Unit Circle

Complete `r = 1` specialization of Laurent multiple orthogonality on the complex unit circle
`Circle` (`arXiv:2410.12094`, under standard Lean axioms) to the classical monic orthogonal
polynomials `Φ_m = Polynomial.opucPhi μ m` and Szegő reversed polynomials
`Φ_m^* = Polynomial.opucPhiStar μ m` with squared `L²(Circle, μ)` norm
`‖Φ_m‖² = Polynomial.opucNormSq μ m`, together with an infinite-support probability-measure
counterexample at `n = 0` for the Type I normality characterization.

## Main declarations

* Single-measure system and degree index: `singleMeasure`, `singleIndex`,
  `multiIndexNorm_singleIndex`.
* Polynomial `Φ`-orthogonality and normality for `r = 1`: `integral_opucPhi_mul_zpow_neg`,
  `isTypeIICapPhi_singleMeasure_opucPhi`, `isTypeIICapPhi_singleMeasure_iff`,
  `isCapPhiNormal_singleMeasure`, `isPhiNormal_singleMeasure`,
  `det_momentMatrix_singleMeasure_ne_zero`.
* Explicit `r = 1` Type II functions `φ_m` and `φ_m^\sharp`: `oneMeasurePhi`,
  `oneMeasurePhi_apply_of_ne_zero`, `oneMeasurePhi_circle`,
  `isMonicPhi_singleMeasure_oneMeasurePhi`, `isMonicPhi_singleMeasure_iff`,
  `heinePhi_singleMeasure_eq_oneMeasurePhi`, `oneMeasurePhiSharp`,
  `oneMeasurePhiSharp_apply_of_ne_zero`, `oneMeasurePhiSharp_circle`,
  `isMonicPhiSharp_singleMeasure_oneMeasurePhiSharp`, `isMonicPhiSharp_singleMeasure_iff`,
  `heinePhiSharp_singleMeasure_eq_oneMeasurePhiSharp`.
* Explicit `r = 1` Type I vectors `ξ_m` and `ξ_m^\sharp`: `oneMeasureXi`,
  `oneMeasureXi_apply_of_ne_zero`, `oneMeasureXi_circle`, `oneMeasureXi_apply_eq_inv_integral`,
  `isTypeIVector_singleMeasure_oneMeasureXi`, `isTypeIVector_singleMeasure_iff`,
  `oneMeasureXiSharp`, `oneMeasureXiSharp_apply_of_ne_zero`, `oneMeasureXiSharp_circle`,
  `oneMeasureXiSharp_apply_eq_inv_integral`,
  `isTypeISharpVector_singleMeasure_oneMeasureXiSharp`, `isTypeISharpVector_singleMeasure_iff`.
* Haar evaluation and `n = 0` Type I counterexample: `oneMeasure_circleDensityMeasure_one`,
  `prop_typeI_zero_counterexample`.

## Source correspondence

`main.tex` (Sections 1–2):
* `\label{def:normal A}`, `\label{def:normal B}` (`r = 1` note after `\label{def:normal B}`):
  `isTypeIICapPhi_singleMeasure_iff`, `isCapPhiNormal_singleMeasure`, `isPhiNormal_singleMeasure`,
  `oneMeasurePhi`, `oneMeasurePhi_apply_of_ne_zero`, `isMonicPhi_singleMeasure_iff`.
* Remark following `\label{prop:typeI}` (`r = 1` formulas for `φ_n`, `φ_n^\sharp`, `κ_{n-1}`,
  `ξ_n`, `ξ_n^\sharp`): `integral_opucPhi_mul_zpow_neg`, `oneMeasurePhi_apply_of_ne_zero`,
  `oneMeasurePhiSharp_apply_of_ne_zero`, `oneMeasureXi_apply_of_ne_zero`,
  `oneMeasureXi_apply_eq_inv_integral`, `oneMeasureXiSharp_apply_of_ne_zero`,
  `oneMeasureXiSharp_apply_eq_inv_integral`, `isMonicPhiSharp_singleMeasure_iff`,
  `isTypeIVector_singleMeasure_iff`, `isTypeISharpVector_singleMeasure_iff`.
* `\label{prop:typeI}` (`n = 0` boundary): `prop_typeI_zero_counterexample`.

## Formalization Notes

In `\label{prop:typeI}` (`arXiv:2410.12094`), the Type I characterization is stated for all
`n ∈ ℕ^r` without excluding `n = 0`. For any measure system `μ`, `0` is `φ`-normal (`φ_0 = 1`),
whereas each Type I component span at `n = 0` is empty (`ξ_{0, j} = 0`), contradicting the unit
normalization `∑_j ∫ ξ_{0, j}(z) z^{±0} dμ_j(z) = 1`; `prop_typeI_zero_counterexample` exhibits
this discrepancy on the infinite-support normalized arc-length probability measure on `Circle`.
-/

@[expose] public section
noncomputable section

open Complex Finset MeasureTheory Polynomial
open scoped ComplexConjugate Matrix Real

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Single-Measure Families and Polynomial `Φ`-Orthogonality -/

/-- Single-measure system `Fin 1 → Measure Circle` assigning `μ` to index `0`. -/
def singleMeasure (μ : Measure Circle) : Fin 1 → Measure Circle := fun _ ↦ μ

theorem singleMeasure_def (μ : Measure Circle) : singleMeasure μ = fun _ ↦ μ := rfl

@[simp, grind =]
theorem singleMeasure_apply (μ : Measure Circle) (j : Fin 1) : singleMeasure μ j = μ := rfl

/-- Each component of `singleMeasure μ` inherits `[IsFiniteMeasure μ]`. -/
instance instIsFiniteMeasureSingleMeasure (μ : Measure Circle) [IsFiniteMeasure μ] (j : Fin 1) :
    IsFiniteMeasure (singleMeasure μ j) := by
  rw [singleMeasure_apply]
  infer_instance

/-- Each component of `singleMeasure μ` inherits `[IsProbabilityMeasure μ]`. -/
instance instIsProbabilityMeasureSingleMeasure (μ : Measure Circle) [IsProbabilityMeasure μ]
    (j : Fin 1) : IsProbabilityMeasure (singleMeasure μ j) := by
  rw [singleMeasure_apply]
  infer_instance

/-- Single-component multi-index `Fin 1 → ℕ` assigning degree `m` to index `0`. -/
def singleIndex (m : ℕ) : Fin 1 → ℕ := fun _ ↦ m

theorem singleIndex_def (m : ℕ) : singleIndex m = fun _ ↦ m := rfl

@[simp, grind =]
theorem singleIndex_apply (m : ℕ) (j : Fin 1) : singleIndex m j = m := rfl

@[simp, grind =]
theorem singleIndex_zero : singleIndex 0 = 0 := rfl

@[simp, grind =]
theorem singleIndex_eq_zero_iff {m : ℕ} : singleIndex m = 0 ↔ m = 0 := by
  simp [singleIndex_def, funext_iff]

/-- `singleIndex m` is nonzero if and only if `m ≠ 0`. -/
theorem singleIndex_ne_zero_iff {m : ℕ} : singleIndex m ≠ 0 ↔ m ≠ 0 :=
  singleIndex_eq_zero_iff.not

@[simp, grind =]
theorem multiIndexNorm_singleIndex (m : ℕ) : multiIndexNorm (singleIndex m) = m := by
  simp [multiIndexNorm_def]

private lemma conj_circle_coe (z : Circle) : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj', Circle.norm_coe]
  norm_num

private lemma integral_eval_mul_zpow_neg_eq_circlePolyInner (μ : Measure Circle) (P : ℂ[X])
    (k : ℕ) :
    (∫ z : Circle, P.eval (z : ℂ) * (z : ℂ) ^ (-(k : ℤ)) ∂μ) =
      MeasureTheory.circlePolyInner μ P (Polynomial.X ^ k) := by
  rw [MeasureTheory.circlePolyInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Polynomial.eval_pow, Polynomial.eval_X, map_pow, conj_circle_coe, inv_pow, ← zpow_natCast,
    ← zpow_neg]

private lemma natDegree_opucPhi (μ : Measure Circle) (m : ℕ) :
    (Polynomial.opucPhi μ m).natDegree = m :=
  Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_opucPhi μ m)

/-- For a finite measure `μ` on `Circle` with infinite support, the leading-moment integral
`κ_m = ∫ Φ_m(z) z^{-m} dμ(z)` equals the squared `L²(Circle, μ)` norm `‖Φ_m‖² = opucNormSq μ m`. -/
theorem integral_opucPhi_mul_zpow_neg {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) :
    (∫ z : Circle, (Polynomial.opucPhi μ m).eval (z : ℂ) * (z : ℂ) ^ (-(m : ℤ)) ∂μ) =
      (Polynomial.opucNormSq μ m : ℂ) := by
  rw [integral_eval_mul_zpow_neg_eq_circlePolyInner, ← MeasureTheory.circlePolyInner_conj_symm,
    ← Polynomial.opucPhi_inner_self_eq_X_pow hsupp m, ← Polynomial.coe_opucNormSq,
    Complex.conj_ofReal]

/-- For a finite measure `μ` on `Circle` with infinite support, the classical monic orthogonal
polynomial `Polynomial.opucPhi μ m` satisfies `IsTypeIICapPhi (singleMeasure μ) (singleIndex m)`. -/
theorem isTypeIICapPhi_singleMeasure_opucPhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) :
    IsTypeIICapPhi (singleMeasure μ) (singleIndex m) (Polynomial.opucPhi μ m) := by
  refine ⟨Polynomial.opucPhi_monic μ m, ?_, fun j k hk ↦ ?_⟩
  · rw [natDegree_opucPhi, multiIndexNorm_singleIndex]
  · rw [singleIndex_apply] at hk
    rw [singleMeasure_apply, integral_eval_mul_zpow_neg_eq_circlePolyInner]
    exact Polynomial.opucPhi_orthog_X_pow hsupp m hk

/-- For a finite measure `μ` on `Circle` with infinite support, a polynomial `P : ℂ[X]` satisfies
`IsTypeIICapPhi (singleMeasure μ) (singleIndex m) P` if and only if `P = Polynomial.opucPhi μ m`. -/
theorem isTypeIICapPhi_singleMeasure_iff {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) (P : ℂ[X]) :
    IsTypeIICapPhi (singleMeasure μ) (singleIndex m) P ↔ P = Polynomial.opucPhi μ m := by
  refine ⟨fun ⟨hmon, hdeg, horth⟩ ↦ ?_, fun hP ↦ hP ▸ isTypeIICapPhi_singleMeasure_opucPhi hsupp m⟩
  rw [multiIndexNorm_singleIndex] at hdeg
  refine Polynomial.opucPhi_unique hsupp hmon ?_ fun k hk ↦ ?_
  · rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
  · rw [← integral_eval_mul_zpow_neg_eq_circlePolyInner]
    exact horth 0 k hk

/-- Every single-component index `singleIndex m` is `Φ`-normal with respect to a finite measure `μ`
on `Circle` with infinite support. -/
theorem isCapPhiNormal_singleMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) :
    IsCapPhiNormal (singleMeasure μ) (singleIndex m) :=
  ⟨Polynomial.opucPhi μ m, isTypeIICapPhi_singleMeasure_opucPhi hsupp m,
    fun P hP ↦ (isTypeIICapPhi_singleMeasure_iff hsupp m P).mp hP⟩

/-- Every single-component index `singleIndex m` is `φ`-normal for every branch cut `t₀ : ℝ` with
respect to a finite measure `μ` on `Circle` with infinite support. -/
theorem isPhiNormal_singleMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) (m : ℕ) :
    IsPhiNormal t₀ (singleMeasure μ) (singleIndex m) :=
  (isCapPhiNormal_iff_isPhiNormal_of_r_eq_one t₀ rfl (singleMeasure μ) (singleIndex m)).mp
    (isCapPhiNormal_singleMeasure hsupp m)

/-- Nonvanishing of the single-measure moment-matrix determinant for every degree `m : ℕ` and
branch cut `t₀ : ℝ` when `μ` is finite with infinite support. -/
theorem det_momentMatrix_singleMeasure_ne_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) (m : ℕ) :
    (momentMatrix t₀ (singleMeasure μ) (singleIndex m)).det ≠ 0 :=
  det_momentMatrix_ne_zero_of_isPhiNormal t₀ (singleMeasure μ)
    (isPhiNormal_singleMeasure hsupp t₀ m)

/-! ### Section 2: Explicit Single-Measure Type II Functions `φ_m` and `φ_m^\sharp` -/

/-- Explicit single-measure monic Type II Laurent orthogonal function `φ_m`, defined globally on
`ℂ` via `monicPhiAnsatz` with the coefficients of `Polynomial.opucPhi μ m` and agreeing on
`ℂ \ {0}` with `z^{-m/2} Φ_m(z)`. -/
def oneMeasurePhi (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) : ℂ → ℂ :=
  monicPhiAnsatz t₀ m (fun s : Fin m ↦ (Polynomial.opucPhi μ m).coeff (s : ℕ))

theorem oneMeasurePhi_def (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) :
    oneMeasurePhi t₀ μ m =
      monicPhiAnsatz t₀ m (fun s : Fin m ↦ (Polynomial.opucPhi μ m).coeff (s : ℕ)) := rfl

@[simp, grind =]
theorem oneMeasurePhi_zero (t₀ : ℝ) (μ : Measure Circle) (z : ℂ) :
    oneMeasurePhi t₀ μ 0 z = 1 := by
  simp [oneMeasurePhi_def]

private lemma monicPolyOfCoeff_opucPhi (μ : Measure Circle) (m : ℕ) :
    monicPolyOfCoeff (fun s : Fin m ↦ (Polynomial.opucPhi μ m).coeff (s : ℕ)) =
      Polynomial.opucPhi μ m := by
  obtain ⟨c, hc⟩ := (exists_monicPolyOfCoeff_iff m (Polynomial.opucPhi μ m)).mp
    ⟨Polynomial.opucPhi_monic μ m, natDegree_opucPhi μ m⟩
  have hc_eq : (fun s : Fin m ↦ (Polynomial.opucPhi μ m).coeff (s : ℕ)) = c := by
    funext s
    rw [hc, monicPolyOfCoeff_coeff_lt]
  rw [hc_eq, hc]

/-- On `ℂ \ {0}`, `oneMeasurePhi t₀ μ m z` equals `z^{-m/2} Φ_m(z)`. -/
@[simp]
theorem oneMeasurePhi_apply_of_ne_zero (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    oneMeasurePhi t₀ μ m z = halfPow t₀ z (-(m : ℤ)) * (Polynomial.opucPhi μ m).eval z := by
  have heval := monicPolyOfCoeff_eval_eq_halfPow_mul_monicPhiAnsatz t₀
    (fun s : Fin m ↦ (Polynomial.opucPhi μ m).coeff (s : ℕ)) hz
  rw [monicPolyOfCoeff_opucPhi, ← oneMeasurePhi_def] at heval
  rw [heval, ← mul_assoc, ← halfPow_add hz, neg_add_cancel, halfPow_zero, one_mul]

/-- Pointwise evaluation `oneMeasurePhi t₀ μ m z = z^{-m/2} Φ_m(z)` on `Circle`. -/
theorem oneMeasurePhi_circle (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) (z : Circle) :
    oneMeasurePhi t₀ μ m (z : ℂ) =
      halfPow t₀ (z : ℂ) (-(m : ℤ)) * (Polynomial.opucPhi μ m).eval (z : ℂ) :=
  oneMeasurePhi_apply_of_ne_zero t₀ μ m (Circle.coe_ne_zero z)

private lemma monicPhiAnsatz_cast (t₀ : ℝ) {N₁ N₂ : ℕ} (hN : N₁ = N₂) (c : Fin N₂ → ℂ) :
    monicPhiAnsatz t₀ N₂ c = monicPhiAnsatz t₀ N₁ (fun s ↦ c (Fin.cast hN s)) := by
  subst hN
  rfl

/-- For a finite measure `μ` on `Circle` with infinite support, `oneMeasurePhi t₀ μ m` satisfies
`IsMonicPhi t₀ (singleMeasure μ) (singleIndex m)`. -/
theorem isMonicPhi_singleMeasure_oneMeasurePhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) (m : ℕ) :
    IsMonicPhi t₀ (singleMeasure μ) (singleIndex m) (oneMeasurePhi t₀ μ m) := by
  refine ⟨⟨fun s ↦ (Polynomial.opucPhi μ m).coeff (Fin.cast (multiIndexNorm_singleIndex m) s : ℕ),
    monicPhiAnsatz_cast t₀ (multiIndexNorm_singleIndex m) _⟩, fun j s ↦ ?_⟩
  rw [singleMeasure_apply]
  have hs : (s : ℕ) < m := s.isLt
  have hcongr :
      (∫ z : Circle,
        oneMeasurePhi t₀ μ m (z : ℂ) *
          halfPow t₀ (z : ℂ) ((singleIndex m j : ℤ) - 2 * (s : ℤ)) ∂μ) =
        ∫ z : Circle, (Polynomial.opucPhi μ m).eval (z : ℂ) * (z : ℂ) ^ (-((s : ℕ) : ℤ)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change oneMeasurePhi t₀ μ m (z : ℂ) * halfPow t₀ (z : ℂ) ((m : ℤ) - 2 * ((s : ℕ) : ℤ)) =
      (Polynomial.opucPhi μ m).eval (z : ℂ) * (z : ℂ) ^ (-((s : ℕ) : ℤ))
    rw [oneMeasurePhi_circle]
    calc
      halfPow t₀ (z : ℂ) (-(m : ℤ)) * (Polynomial.opucPhi μ m).eval (z : ℂ) *
          halfPow t₀ (z : ℂ) ((m : ℤ) - 2 * ((s : ℕ) : ℤ))
          = (Polynomial.opucPhi μ m).eval (z : ℂ) *
              (halfPow t₀ (z : ℂ) (-(m : ℤ)) *
                halfPow t₀ (z : ℂ) ((m : ℤ) - 2 * ((s : ℕ) : ℤ))) := by ring
      _ = (Polynomial.opucPhi μ m).eval (z : ℂ) *
              halfPow t₀ (z : ℂ) (2 * -((s : ℕ) : ℤ)) := by
            rw [← halfPow_add_circle]
            congr 2
            ring
      _ = (Polynomial.opucPhi μ m).eval (z : ℂ) * (z : ℂ) ^ (-((s : ℕ) : ℤ)) := by
            rw [halfPow_two_mul]
  rw [hcongr, integral_eval_mul_zpow_neg_eq_circlePolyInner]
  exact Polynomial.opucPhi_orthog_X_pow hsupp m hs

/-- Characterization of single-measure Type II Laurent orthogonal functions: for
`[IsFiniteMeasure μ]` with infinite support, `φ` satisfies
`IsMonicPhi t₀ (singleMeasure μ) (singleIndex m) φ` if and only if `φ = oneMeasurePhi t₀ μ m`. -/
theorem isMonicPhi_singleMeasure_iff {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) (m : ℕ) (φ : ℂ → ℂ) :
    IsMonicPhi t₀ (singleMeasure μ) (singleIndex m) φ ↔ φ = oneMeasurePhi t₀ μ m := by
  obtain ⟨_, _, huniq⟩ := isPhiNormal_singleMeasure hsupp t₀ m
  exact ⟨fun hφ ↦ (huniq φ hφ).trans
    (huniq (oneMeasurePhi t₀ μ m) (isMonicPhi_singleMeasure_oneMeasurePhi hsupp t₀ m)).symm,
    fun hφ ↦ hφ ▸ isMonicPhi_singleMeasure_oneMeasurePhi hsupp t₀ m⟩

/-- For a finite measure `μ` on `Circle` with infinite support, the Heine determinantal formula
`heinePhi` for `singleMeasure μ` and `singleIndex m` coincides with `oneMeasurePhi t₀ μ m`. -/
theorem heinePhi_singleMeasure_eq_oneMeasurePhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) (m : ℕ) :
    heinePhi t₀ (singleMeasure μ) (singleIndex m) = oneMeasurePhi t₀ μ m :=
  (eq_heinePhi_of_isMonicPhi t₀ (singleMeasure μ)
    (det_momentMatrix_singleMeasure_ne_zero hsupp t₀ m)
    (isMonicPhi_singleMeasure_oneMeasurePhi hsupp t₀ m)).symm

/-- Explicit single-measure reversed Type II Laurent orthogonal function `φ_m^\sharp`, defined as
`sharp (oneMeasurePhi t₀ μ m)` and agreeing on `ℂ \ {0}` with `z^{-m/2} Φ_m^*(z)`. -/
def oneMeasurePhiSharp (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) : ℂ → ℂ :=
  sharp (oneMeasurePhi t₀ μ m)

theorem oneMeasurePhiSharp_def (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) :
    oneMeasurePhiSharp t₀ μ m = sharp (oneMeasurePhi t₀ μ m) := rfl

@[simp, grind =]
theorem oneMeasurePhiSharp_zero (t₀ : ℝ) (μ : Measure Circle) (z : ℂ) :
    oneMeasurePhiSharp t₀ μ 0 z = 1 := by
  simp [oneMeasurePhiSharp_def]

/-- On `ℂ \ {0}`, `oneMeasurePhiSharp t₀ μ m z` equals `z^{-m/2} Φ_m^*(z)`. -/
@[simp]
theorem oneMeasurePhiSharp_apply_of_ne_zero (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    oneMeasurePhiSharp t₀ μ m z =
      halfPow t₀ z (-(m : ℤ)) * (Polynomial.opucPhiStar μ m).eval z := by
  have hw : (starRingEnd ℂ z)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hz)
  rw [oneMeasurePhiSharp_def, sharp_apply, oneMeasurePhi_apply_of_ne_zero t₀ μ m hw, map_mul]
  have hhp :
      starRingEnd ℂ (halfPow t₀ (starRingEnd ℂ z)⁻¹ (-(m : ℤ))) = halfPow t₀ z (m : ℤ) := by
    simpa [sharp_apply] using sharp_halfPow t₀ (-(m : ℤ)) z
  rw [hhp, Polynomial.opucPhiStar_def,
    Polynomial.eval_circleStar_eq_pow_mul_conj_eval m (Polynomial.degree_opucPhi μ m).le hz,
    ← mul_assoc, ← halfPow_two_mul_natCast t₀ z m, ← halfPow_add hz]
  congr 2
  ring

/-- Pointwise evaluation `oneMeasurePhiSharp t₀ μ m z = z^{-m/2} Φ_m^*(z)` on `Circle`. -/
theorem oneMeasurePhiSharp_circle (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) (z : Circle) :
    oneMeasurePhiSharp t₀ μ m (z : ℂ) =
      halfPow t₀ (z : ℂ) (-(m : ℤ)) * (Polynomial.opucPhiStar μ m).eval (z : ℂ) :=
  oneMeasurePhiSharp_apply_of_ne_zero t₀ μ m (Circle.coe_ne_zero z)

/-- For a finite measure `μ` on `Circle` with infinite support, `oneMeasurePhiSharp t₀ μ m`
satisfies `IsMonicPhiSharp t₀ (singleMeasure μ) (singleIndex m)`. -/
theorem isMonicPhiSharp_singleMeasure_oneMeasurePhiSharp {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) (m : ℕ) :
    IsMonicPhiSharp t₀ (singleMeasure μ) (singleIndex m) (oneMeasurePhiSharp t₀ μ m) := by
  rw [oneMeasurePhiSharp_def, isMonicPhiSharp_sharp_iff]
  exact isMonicPhi_singleMeasure_oneMeasurePhi hsupp t₀ m

/-- Characterization of single-measure reversed Type II Laurent orthogonal functions: for
`[IsFiniteMeasure μ]` with infinite support, `ψ` satisfies
`IsMonicPhiSharp t₀ (singleMeasure μ) (singleIndex m) ψ` if and only if
`ψ = oneMeasurePhiSharp t₀ μ m`. -/
theorem isMonicPhiSharp_singleMeasure_iff {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) (m : ℕ) (ψ : ℂ → ℂ) :
    IsMonicPhiSharp t₀ (singleMeasure μ) (singleIndex m) ψ ↔ ψ = oneMeasurePhiSharp t₀ μ m := by
  obtain ⟨_, _, huniq⟩ := (isPhiNormal_iff_existsUnique_isMonicPhiSharp t₀
    (singleMeasure μ) (singleIndex m)).mp (isPhiNormal_singleMeasure hsupp t₀ m)
  exact ⟨fun hψ ↦ (huniq ψ hψ).trans
    (huniq (oneMeasurePhiSharp t₀ μ m)
      (isMonicPhiSharp_singleMeasure_oneMeasurePhiSharp hsupp t₀ m)).symm,
    fun hψ ↦ hψ ▸ isMonicPhiSharp_singleMeasure_oneMeasurePhiSharp hsupp t₀ m⟩

/-- For a finite measure `μ` on `Circle` with infinite support, the reversed Heine determinantal
formula `heinePhiSharp` coincides with `oneMeasurePhiSharp t₀ μ m`. -/
theorem heinePhiSharp_singleMeasure_eq_oneMeasurePhiSharp {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) (m : ℕ) :
    heinePhiSharp t₀ (singleMeasure μ) (singleIndex m) = oneMeasurePhiSharp t₀ μ m :=
  (eq_heinePhiSharp_of_isMonicPhiSharp t₀ (singleMeasure μ)
    (det_momentMatrix_singleMeasure_ne_zero hsupp t₀ m)
    (isMonicPhiSharp_singleMeasure_oneMeasurePhiSharp hsupp t₀ m)).symm

/-! ### Section 3: Explicit Single-Measure Type I Vectors `ξ_m` and `ξ_m^\sharp` -/

/-- Explicit single-measure Type I Laurent orthogonal function vector `ξ_m`, defined globally via
`halfSpanEval` on `Fin m` and agreeing on `ℂ \ {0}` (for `1 ≤ m`) with
`‖Φ_{m-1}‖⁻² z^{-m/2} Φ_{m-1}^*(z)`. -/
def oneMeasureXi (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) : Fin 1 → ℂ → ℂ :=
  fun _ ↦ halfSpanEval t₀ (-(m : ℤ))
    (fun s : Fin m ↦
      (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
        (Polynomial.opucPhiStar μ (m - 1)).coeff (s : ℕ))

theorem oneMeasureXi_def (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) :
    oneMeasureXi t₀ μ m =
      fun _ ↦ halfSpanEval t₀ (-(m : ℤ))
        (fun s : Fin m ↦
          (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
            (Polynomial.opucPhiStar μ (m - 1)).coeff (s : ℕ)) := rfl

@[simp, grind =]
theorem oneMeasureXi_zero (t₀ : ℝ) (μ : Measure Circle) :
    oneMeasureXi t₀ μ 0 = 0 := by
  funext j z
  simp [oneMeasureXi_def]

private lemma sum_fin_opucPhiStar_eq {μ : Measure Circle} {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin m,
      Polynomial.C ((Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
        (Polynomial.opucPhiStar μ (m - 1)).coeff (s : ℕ)) * Polynomial.X ^ (s : ℕ)) =
      Polynomial.C (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
        Polynomial.opucPhiStar μ (m - 1) := by
  simp_rw [map_mul, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro s _ hs
      have hne : k ≠ (s : ℕ) := fun h ↦ hs (Fin.ext h.symm)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · symm
      refine Polynomial.coeff_eq_zero_of_degree_lt ?_
      refine lt_of_le_of_lt (Polynomial.degree_opucPhiStar_le μ (m - 1)) ?_
      exact_mod_cast (by omega : m - 1 < k)
    · intro s _
      have hne : k ≠ (s : ℕ) := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]

/-- For `1 ≤ m` and `z ≠ 0`, `oneMeasureXi t₀ μ m j z` equals
`‖Φ_{m-1}‖⁻² z^{-m/2} Φ_{m-1}^*(z)`. -/
theorem oneMeasureXi_apply_of_ne_zero (t₀ : ℝ) (μ : Measure Circle) {m : ℕ} (hm : 1 ≤ m)
    (j : Fin 1) {z : ℂ} (hz : z ≠ 0) :
    oneMeasureXi t₀ μ m j z =
      (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ * halfPow t₀ z (-(m : ℤ)) *
        (Polynomial.opucPhiStar μ (m - 1)).eval z := by
  rw [oneMeasureXi_def]
  dsimp only
  rw [halfSpanEval_eq_halfPow_mul_polyEval t₀ (-(m : ℤ)) _ hz, sum_fin_opucPhiStar_eq hm,
    Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- Pointwise evaluation of `oneMeasureXi` on `Circle` for `1 ≤ m`. -/
theorem oneMeasureXi_circle (t₀ : ℝ) (μ : Measure Circle) {m : ℕ} (hm : 1 ≤ m) (j : Fin 1)
    (z : Circle) :
    oneMeasureXi t₀ μ m j (z : ℂ) =
      (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ * halfPow t₀ (z : ℂ) (-(m : ℤ)) *
        (Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) :=
  oneMeasureXi_apply_of_ne_zero t₀ μ hm j (Circle.coe_ne_zero z)

/-- Leading-moment integral form `κ_{m-1}⁻¹ z^{-m/2} Φ_{m-1}^*(z)` of `oneMeasureXi` on `ℂ \ {0}`
for a finite measure `μ` with infinite support and `1 ≤ m`. -/
theorem oneMeasureXi_apply_eq_inv_integral {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) (j : Fin 1) {z : ℂ}
    (hz : z ≠ 0) :
    oneMeasureXi t₀ μ m j z =
      (∫ w : Circle,
        (Polynomial.opucPhi μ (m - 1)).eval (w : ℂ) *
          (w : ℂ) ^ (-((m - 1 : ℕ) : ℤ)) ∂μ)⁻¹ *
        halfPow t₀ z (-(m : ℤ)) * (Polynomial.opucPhiStar μ (m - 1)).eval z := by
  rw [integral_opucPhi_mul_zpow_neg hsupp (m - 1), oneMeasureXi_apply_of_ne_zero t₀ μ hm j hz]

/-- For a finite measure `μ` on `Circle` with infinite support and `1 ≤ m`, `oneMeasureXi t₀ μ m`
satisfies `IsTypeIVector t₀ (singleMeasure μ) (singleIndex m)`. -/
theorem isTypeIVector_singleMeasure_oneMeasureXi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    IsTypeIVector t₀ (singleMeasure μ) (singleIndex m) (oneMeasureXi t₀ μ m) := by
  refine ⟨fun _ ↦ ⟨_, rfl⟩, fun l hl1 hlm ↦ ?_, ?_⟩
  · rw [multiIndexNorm_singleIndex] at hlm
    rw [Fin.sum_univ_one, singleMeasure_apply]
    have hcongr :
        (∫ z : Circle,
          oneMeasureXi t₀ μ m 0 (z : ℂ) *
            halfPow t₀ (z : ℂ) ((multiIndexNorm (singleIndex m) : ℤ) - 2 * (l : ℤ)) ∂μ) =
          (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
            ∫ z : Circle,
              (Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) * (z : ℂ) ^ (-(l : ℤ)) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [multiIndexNorm_singleIndex, oneMeasureXi_circle t₀ μ hm 0 z]
      calc
        (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ * halfPow t₀ (z : ℂ) (-(m : ℤ)) *
            (Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) *
            halfPow t₀ (z : ℂ) ((m : ℤ) - 2 * (l : ℤ))
            = (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
                ((Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) *
                  (halfPow t₀ (z : ℂ) (-(m : ℤ)) *
                    halfPow t₀ (z : ℂ) ((m : ℤ) - 2 * (l : ℤ)))) := by ring
        _ = (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
                ((Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) *
                  halfPow t₀ (z : ℂ) (2 * -(l : ℤ))) := by
              rw [← halfPow_add_circle]
              congr 3
              ring
        _ = (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
                ((Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) * (z : ℂ) ^ (-(l : ℤ))) := by
              rw [halfPow_two_mul]
    rw [hcongr, integral_eval_mul_zpow_neg_eq_circlePolyInner,
      Polynomial.opucPhiStar_orthog_X_pow hsupp (m - 1) hl1 (by omega), mul_zero]
  · rw [Fin.sum_univ_one, singleMeasure_apply]
    have hcongr :
        (∫ z : Circle,
          oneMeasureXi t₀ μ m 0 (z : ℂ) *
            halfPow t₀ (z : ℂ) (multiIndexNorm (singleIndex m) : ℤ) ∂μ) =
          (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
            ∫ z : Circle,
              (Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) *
                (z : ℂ) ^ (-((0 : ℕ) : ℤ)) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [multiIndexNorm_singleIndex, oneMeasureXi_circle t₀ μ hm 0 z]
      calc
        (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ * halfPow t₀ (z : ℂ) (-(m : ℤ)) *
            (Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) * halfPow t₀ (z : ℂ) (m : ℤ)
            = (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
                ((Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) *
                  (halfPow t₀ (z : ℂ) (-(m : ℤ)) * halfPow t₀ (z : ℂ) (m : ℤ))) := by ring
        _ = (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
                ((Polynomial.opucPhiStar μ (m - 1)).eval (z : ℂ) *
                  (z : ℂ) ^ (-((0 : ℕ) : ℤ))) := by
              rw [← halfPow_add_circle, neg_add_cancel, halfPow_zero]
              simp
    have hinner :
        MeasureTheory.circlePolyInner μ (Polynomial.opucPhiStar μ (m - 1)) (Polynomial.X ^ 0) =
          (Polynomial.opucNormSq μ (m - 1) : ℂ) := by
      rw [Polynomial.opucPhiStar_def,
        Polynomial.circlePolyInner_circleStar_X_pow μ
          (Polynomial.degree_opucPhi μ (m - 1)).le (Nat.zero_le _),
        Nat.sub_zero, MeasureTheory.circlePolyInner_conj_symm,
        ← Polynomial.opucPhi_inner_self_eq_X_pow hsupp (m - 1), ← Polynomial.coe_opucNormSq]
    have hne : (Polynomial.opucNormSq μ (m - 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Polynomial.opucNormSq_pos hsupp (m - 1)).ne'
    rw [hcongr, integral_eval_mul_zpow_neg_eq_circlePolyInner, hinner, inv_mul_cancel₀ hne]

/-- Characterization of single-measure Type I vectors for `1 ≤ m`: under `[IsFiniteMeasure μ]` and
infinite support, `ξ` satisfies `IsTypeIVector t₀ (singleMeasure μ) (singleIndex m) ξ` if and only
if `ξ = oneMeasureXi t₀ μ m`. -/
theorem isTypeIVector_singleMeasure_iff {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) (ξ : Fin 1 → ℂ → ℂ) :
    IsTypeIVector t₀ (singleMeasure μ) (singleIndex m) ξ ↔ ξ = oneMeasureXi t₀ μ m := by
  have hne : singleIndex m ≠ 0 := singleIndex_ne_zero_iff.mpr (by omega)
  obtain ⟨_, _, huniq⟩ := (isPhiNormal_iff_existsUnique_isTypeIVector t₀
    (singleMeasure μ) hne).mp (isPhiNormal_singleMeasure hsupp t₀ m)
  exact ⟨fun hξ ↦ (huniq ξ hξ).trans
    (huniq (oneMeasureXi t₀ μ m) (isTypeIVector_singleMeasure_oneMeasureXi hsupp t₀ hm)).symm,
    fun hξ ↦ hξ ▸ isTypeIVector_singleMeasure_oneMeasureXi hsupp t₀ hm⟩

/-- Explicit single-measure reversed Type I Laurent orthogonal function vector `ξ_m^\sharp`,
defined componentwise as `j ↦ sharp (oneMeasureXi t₀ μ m j)` and agreeing on `ℂ \ {0}` (for
`1 ≤ m`) with `‖Φ_{m-1}‖⁻² z^{-m/2 + 1} Φ_{m-1}(z)`. -/
def oneMeasureXiSharp (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) : Fin 1 → ℂ → ℂ :=
  fun j ↦ sharp (oneMeasureXi t₀ μ m j)

theorem oneMeasureXiSharp_def (t₀ : ℝ) (μ : Measure Circle) (m : ℕ) :
    oneMeasureXiSharp t₀ μ m = fun j ↦ sharp (oneMeasureXi t₀ μ m j) := rfl

@[simp, grind =]
theorem oneMeasureXiSharp_zero (t₀ : ℝ) (μ : Measure Circle) :
    oneMeasureXiSharp t₀ μ 0 = 0 := by
  funext j z
  simp [oneMeasureXiSharp_def]

/-- For `1 ≤ m` and `z ≠ 0`, `oneMeasureXiSharp t₀ μ m j z` equals
`‖Φ_{m-1}‖⁻² z^{-m/2 + 1} Φ_{m-1}(z)`. -/
theorem oneMeasureXiSharp_apply_of_ne_zero (t₀ : ℝ) (μ : Measure Circle) {m : ℕ} (hm : 1 ≤ m)
    (j : Fin 1) {z : ℂ} (hz : z ≠ 0) :
    oneMeasureXiSharp t₀ μ m j z =
      (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ * halfPow t₀ z (-(m : ℤ) + 2) *
        (Polynomial.opucPhi μ (m - 1)).eval z := by
  have hw : (starRingEnd ℂ z)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hz)
  rw [oneMeasureXiSharp_def]
  dsimp only
  rw [sharp_apply, oneMeasureXi_apply_of_ne_zero t₀ μ hm j hw, map_mul,
    map_mul, map_inv₀, Complex.conj_ofReal]
  have hhp :
      starRingEnd ℂ (halfPow t₀ (starRingEnd ℂ z)⁻¹ (-(m : ℤ))) = halfPow t₀ z (m : ℤ) := by
    simpa [sharp_apply] using sharp_halfPow t₀ (-(m : ℤ)) z
  have hphi :
      Polynomial.opucPhi μ (m - 1) =
        Polynomial.circleStar (m - 1) (Polynomial.opucPhiStar μ (m - 1)) := by
    rw [Polynomial.opucPhiStar_def,
      Polynomial.circleStar_circleStar (Polynomial.degree_opucPhi μ (m - 1)).le]
  have heval :
      (Polynomial.opucPhi μ (m - 1)).eval z =
        z ^ (m - 1) *
          starRingEnd ℂ ((Polynomial.opucPhiStar μ (m - 1)).eval (starRingEnd ℂ z)⁻¹) := by
    conv_lhs => rw [hphi]
    exact Polynomial.eval_circleStar_eq_pow_mul_conj_eval (m - 1)
      (Polynomial.degree_opucPhiStar_le μ (m - 1)) hz
  have hexp : (-(m : ℤ) + 2) + 2 * ((m - 1 : ℕ) : ℤ) = (m : ℤ) := by
    rw [Nat.cast_sub hm]
    push_cast
    ring
  rw [hhp, heval, ← halfPow_two_mul_natCast t₀ z (m - 1)]
  calc
    (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ * halfPow t₀ z (m : ℤ) *
        starRingEnd ℂ ((Polynomial.opucPhiStar μ (m - 1)).eval (starRingEnd ℂ z)⁻¹)
        = (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ *
            (halfPow t₀ z (-(m : ℤ) + 2) * halfPow t₀ z (2 * ((m - 1 : ℕ) : ℤ))) *
            starRingEnd ℂ ((Polynomial.opucPhiStar μ (m - 1)).eval (starRingEnd ℂ z)⁻¹) := by
          rw [← halfPow_add hz, hexp]
    _ = (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ * halfPow t₀ z (-(m : ℤ) + 2) *
            (halfPow t₀ z (2 * ((m - 1 : ℕ) : ℤ)) *
              starRingEnd ℂ ((Polynomial.opucPhiStar μ (m - 1)).eval (starRingEnd ℂ z)⁻¹)) := by
          ring

/-- Pointwise evaluation of `oneMeasureXiSharp` on `Circle` for `1 ≤ m`. -/
theorem oneMeasureXiSharp_circle (t₀ : ℝ) (μ : Measure Circle) {m : ℕ} (hm : 1 ≤ m) (j : Fin 1)
    (z : Circle) :
    oneMeasureXiSharp t₀ μ m j (z : ℂ) =
      (Polynomial.opucNormSq μ (m - 1) : ℂ)⁻¹ * halfPow t₀ (z : ℂ) (-(m : ℤ) + 2) *
        (Polynomial.opucPhi μ (m - 1)).eval (z : ℂ) :=
  oneMeasureXiSharp_apply_of_ne_zero t₀ μ hm j (Circle.coe_ne_zero z)

/-- Leading-moment integral form `κ_{m-1}⁻¹ z^{-m/2 + 1} Φ_{m-1}(z)` of `oneMeasureXiSharp` on
`ℂ \ {0}` for a finite measure `μ` with infinite support and `1 ≤ m`. -/
theorem oneMeasureXiSharp_apply_eq_inv_integral {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) (j : Fin 1) {z : ℂ}
    (hz : z ≠ 0) :
    oneMeasureXiSharp t₀ μ m j z =
      (∫ w : Circle,
        (Polynomial.opucPhi μ (m - 1)).eval (w : ℂ) *
          (w : ℂ) ^ (-((m - 1 : ℕ) : ℤ)) ∂μ)⁻¹ *
        halfPow t₀ z (-(m : ℤ) + 2) * (Polynomial.opucPhi μ (m - 1)).eval z := by
  rw [integral_opucPhi_mul_zpow_neg hsupp (m - 1),
    oneMeasureXiSharp_apply_of_ne_zero t₀ μ hm j hz]

/-- For a finite measure `μ` on `Circle` with infinite support and `1 ≤ m`,
`oneMeasureXiSharp t₀ μ m` satisfies `IsTypeISharpVector t₀ (singleMeasure μ) (singleIndex m)`. -/
theorem isTypeISharpVector_singleMeasure_oneMeasureXiSharp {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    IsTypeISharpVector t₀ (singleMeasure μ) (singleIndex m) (oneMeasureXiSharp t₀ μ m) := by
  rw [oneMeasureXiSharp_def, isTypeISharpVector_sharp_iff]
  exact isTypeIVector_singleMeasure_oneMeasureXi hsupp t₀ hm

/-- Characterization of single-measure reversed Type I vectors for `1 ≤ m`: under
`[IsFiniteMeasure μ]` and infinite support, `ξs` satisfies
`IsTypeISharpVector t₀ (singleMeasure μ) (singleIndex m) ξs` if and only if
`ξs = oneMeasureXiSharp t₀ μ m`. -/
theorem isTypeISharpVector_singleMeasure_iff {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (t₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) (ξs : Fin 1 → ℂ → ℂ) :
    IsTypeISharpVector t₀ (singleMeasure μ) (singleIndex m) ξs ↔
      ξs = oneMeasureXiSharp t₀ μ m := by
  have hne : singleIndex m ≠ 0 := singleIndex_ne_zero_iff.mpr (by omega)
  obtain ⟨_, _, huniq⟩ := (isPhiNormal_iff_existsUnique_isTypeISharpVector t₀
    (singleMeasure μ) hne).mp (isPhiNormal_singleMeasure hsupp t₀ m)
  exact ⟨fun hξs ↦ (huniq ξs hξs).trans
    (huniq (oneMeasureXiSharp t₀ μ m)
      (isTypeISharpVector_singleMeasure_oneMeasureXiSharp hsupp t₀ hm)).symm,
    fun hξs ↦ hξs ▸ isTypeISharpVector_singleMeasure_oneMeasureXiSharp hsupp t₀ hm⟩

/-! ### Section 4: Haar Measure Evaluation and `n = 0` Type I Counterexample -/

private lemma isProbabilityMeasure_circleDensityMeasure_one :
    IsProbabilityMeasure (TauCeti.circleDensityMeasure (fun _ ↦ 1)) := by
  let μ₀ := TauCeti.circleDensityMeasure (fun _ ↦ 1)
  have hfin : IsFiniteMeasure μ₀ :=
    TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_const 1 0 1)
  have hreal : μ₀.real Set.univ = 1 := by
    rw [← Polynomial.opucNormSq_zero, (Polynomial.opucPhi_circleDensityMeasure_one 0).2.2.2]
  exact ⟨(ENNReal.toReal_eq_one_iff (μ₀ Set.univ)).mp hreal⟩

/-- On normalized arc-length measure `circleDensityMeasure (fun _ ↦ 1)`, where `Φ_m(z) = z^m`,
`Φ_m^*(z) = 1`, and `‖Φ_{m-1}‖² = 1`, the single-measure functions evaluate on `ℂ \ {0}` (for
`1 ≤ m`) to `φ_m(z) = z^{m/2}`, `φ_m^\sharp(z) = z^{-m/2}`, `ξ_m(z) = z^{-m/2}`, and
`ξ_m^\sharp(z) = z^{m/2}`. -/
theorem oneMeasure_circleDensityMeasure_one (t₀ : ℝ) {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ≠ 0) :
    let μ₀ := TauCeti.circleDensityMeasure (fun _ ↦ 1)
    oneMeasurePhi t₀ μ₀ m z = halfPow t₀ z (m : ℤ) ∧
      oneMeasurePhiSharp t₀ μ₀ m z = halfPow t₀ z (-(m : ℤ)) ∧
      oneMeasureXi t₀ μ₀ m 0 z = halfPow t₀ z (-(m : ℤ)) ∧
      oneMeasureXiSharp t₀ μ₀ m 0 z = halfPow t₀ z (m : ℤ) := by
  let μ₀ := TauCeti.circleDensityMeasure (fun _ ↦ 1)
  obtain ⟨hphi_m, hstar_m, _, _⟩ := Polynomial.opucPhi_circleDensityMeasure_one m
  obtain ⟨hphi_pred, hstar_pred, _, hnorm_pred⟩ :=
    Polynomial.opucPhi_circleDensityMeasure_one (m - 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [oneMeasurePhi_apply_of_ne_zero t₀ μ₀ m hz, hphi_m, Polynomial.eval_pow, Polynomial.eval_X,
      ← halfPow_two_mul_natCast t₀ z m, ← halfPow_add hz]
    congr 1
    ring
  · rw [oneMeasurePhiSharp_apply_of_ne_zero t₀ μ₀ m hz, hstar_m, Polynomial.eval_one, mul_one]
  · rw [oneMeasureXi_apply_of_ne_zero t₀ μ₀ hm 0 hz, hnorm_pred, hstar_pred]
    simp
  · rw [oneMeasureXiSharp_apply_of_ne_zero t₀ μ₀ hm 0 hz, hnorm_pred, hphi_pred,
      Polynomial.eval_pow, Polynomial.eval_X, ← halfPow_two_mul_natCast t₀ z (m - 1),
      Complex.ofReal_one, inv_one, one_mul, ← halfPow_add hz]
    congr 1
    rw [Nat.cast_sub hm]
    push_cast
    ring

/-- Concrete infinite-support probability-measure counterexample at `n = 0` to the unrestricted
Type I normality characterization: for normalized arc-length measure
`μ₀ = circleDensityMeasure (fun _ ↦ 1)` on `Circle` and `μ = singleMeasure μ₀`, every `μ j` is a
probability measure on `Circle` with full (hence infinite) support and `IsPhiNormal t₀ μ 0` holds,
yet neither `IsTypeIVector t₀ μ 0` nor `IsTypeISharpVector t₀ μ 0` admits a witness. -/
theorem prop_typeI_zero_counterexample (t₀ : ℝ) :
    let μ := singleMeasure (TauCeti.circleDensityMeasure (fun _ ↦ 1))
    (∀ j, IsProbabilityMeasure (μ j)) ∧
      (∀ j, (μ j).support = Set.univ) ∧
      (∀ j, (μ j).support.Infinite) ∧
      IsPhiNormal t₀ μ 0 ∧
      (¬ ∃ ξ, IsTypeIVector t₀ μ 0 ξ) ∧
      (¬ ∃ ξs, IsTypeISharpVector t₀ μ 0 ξs) := by
  let μ₀ := TauCeti.circleDensityMeasure (fun _ ↦ 1)
  have hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_circleDensityMeasure_one
  have huniv : μ₀.support = Set.univ :=
    MeasureTheory.support_circleDensityMeasure_eq_univ continuous_const (fun _ _ ↦ zero_lt_one)
  have hinf : μ₀.support.Infinite :=
    MeasureTheory.infinite_support_circleDensityMeasure continuous_const (fun _ _ ↦ zero_lt_one)
  exact ⟨fun _ ↦ hprob, fun _ ↦ huniv, fun _ ↦ hinf, isPhiNormal_zero t₀ (singleMeasure μ₀),
    fun ⟨ξ, hξ⟩ ↦ not_isTypeIVector_zero t₀ (singleMeasure μ₀) ξ hξ,
    fun ⟨ξs, hξs⟩ ↦ not_isTypeISharpVector_zero t₀ (singleMeasure μ₀) ξs hξs⟩

end Papers.arxiv_2410_12094
