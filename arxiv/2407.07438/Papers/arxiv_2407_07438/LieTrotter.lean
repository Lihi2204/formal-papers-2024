module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinmi Hwang, Sejong Kim, "Near-order
   relation of power means", arXiv:2407.07438, https://arxiv.org/abs/2407.07438. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07438.QuasiArithmetic
public import Papers.arxiv_2407_07438.MatrixRelations

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Log-Euclidean Bounds, Erratum 4, and the Multivariable Lie–Trotter Mean

Section 6 (`main.tex:738-812`, plus `\eqref{E:LE-arithmetic}` at `main.tex:523`) of
`arXiv:2407.07438v1`: direct `\eqref{E:LE-near}` via operator concavity of `log`; weak
log-majorization `\eqref{E:LE-arithmetic}`; sandwich norm & Fréchet derivative at `1`; **Erratum 4**
disproofs (`exists_curve_one_deriv_not_isStrictlyPositive`, `not_literal_eq_LieTrotter_rhs`,
`not_global_differentiable_of_nearOrder_sandwich`, `not_ringInverse_of_isWeaklyLogMajorizedBy`);
repaired `\ref{T:Lie-Trotter}` and weak log-majorization Corollary. Open question
(`main.tex:808-811`): `\mathrm{LE} \preceq \Omega`.

## Main declarations

* `logEuclidMean_nearOrder_arithMean`, `harmMean_nearOrder_logEuclidMean`,
  `harmMean_nearOrder_logEuclidMean_nearOrder_arithMean`, `idempotent_of_nearOrder_sandwich`,
  `isWeaklyLogMajorizedBy_logEuclidMean_arithMean`.
* `norm_sub_le_of_nearOrder_sandwich`.
* `exists_curve_one_deriv_not_isStrictlyPositive`, `not_literal_eq_LieTrotter_rhs`,
  `exists_continuous_nearOrder_sandwich_not_differentiableAt`,
  `not_global_differentiable_of_nearOrder_sandwich`,
  `exists_isWeaklyLogMajorizedBy_not_ringInverse`, `not_ringInverse_of_isWeaklyLogMajorizedBy`.
* `selfAdjointValCLM`, `weightedSelfAdjointCLM`, `hasFDerivAt_one_of_nearOrder_sandwich`,
  `lieTrotter_of_nearOrder_sandwich`, `lieTrotter_arithMean`, `lieTrotter_harmMean`.
* `posSemidef_of_tendsto`, `tendsto_eigenvalues₀Ext_of_tendsto`, `tendsto_eigenvalues₀_of_tendsto`,
  `lieTrotter_weakLog_of_tendsto_nhdsGT`, `lieTrotter_weakLog_of_tendsto`.

## Source correspondence (`main.tex`)

* `\eqref{E:LE-arithmetic}` (`main.tex:523`): `isWeaklyLogMajorizedBy_logEuclidMean_arithMean`.
* `\eqref{E:LE-near}` (`main.tex:740-750`): `logEuclidMean_nearOrder_arithMean`,
  `harmMean_nearOrder_logEuclidMean`, `harmMean_nearOrder_logEuclidMean_nearOrder_arithMean`.
* `Theorem \ref{T:Lie-Trotter}` (`main.tex:761-783`): `hasFDerivAt_one_of_nearOrder_sandwich`,
  `lieTrotter_of_nearOrder_sandwich`, `lieTrotter_arithMean`, `lieTrotter_harmMean`.
* Weak log-majorization Corollary (`main.tex:788-805`): `lieTrotter_weakLog_of_tendsto_nhdsGT`,
  `lieTrotter_weakLog_of_tendsto`.

## Formalization Notes

* **Erratum 4** (Section 6, `main.tex:752-755, 770, 804`):
  (a) `\eqref{E:Lie-Trotter}` writes `\mathrm{LE}(\omega; \gamma'(0))`, but `\gamma'(0)` can leave
  `\mathbb{P}` (`exists_curve_one_deriv_not_isStrictlyPositive`), and even when
  `\gamma'(0) \in \mathbb{P}` the literal log-Euclidean mean of derivatives disagrees with
  `\exp(\sum w_j \gamma_j'(0))` (`not_literal_eq_LieTrotter_rhs`);
  (b) `\mathcal{H} \preceq G \preceq \mathcal{A}` implies Fréchet differentiability of `G` at
  `(I, \dots, I)` (`hasFDerivAt_one_of_nearOrder_sandwich`), not globally on `\mathbb{P}^n`
  (`not_global_differentiable_of_nearOrder_sandwich`);
  (c) weak log-majorization does not reverse under inversion
  (`not_ringInverse_of_isWeaklyLogMajorizedBy`), so the `s < 0` branch of the final Corollary uses
  the `s > 0` branch (when the two-sided limit exists) rather than inverting.
-/

public section

namespace Papers.arxiv_2407_07438

open Filter Matrix Ring Set Topology
open scoped ComplexOrder CStarAlgebra Matrix.Norms.L2Operator MatrixOrder

section DirectLogEuclideanSandwich

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Direct proof of `\eqref{E:LE-near}` right (`main.tex:745-750`) via `CFC.concaveOn_log`. -/
theorem logEuclidMean_nearOrder_arithMean {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (logEuclidMean ω a) (arithMean ω a) := by
  have hsa : IsSelfAdjoint (∑ j : Fin n, ω j • CFC.log (a j)) := by
    rw [isSelfAdjoint_iff, star_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [star_smul, star_trivial, (IsSelfAdjoint.log (a := a j)).star_eq]
  refine nearOrder_of_log_le_log (isStrictlyPositive_logEuclidMean ω a)
    (isStrictlyPositive_arithMean hω ha) ?_
  rw [logEuclidMean_def, CFC.log_exp _ hsa, arithMean_def]
  exact (CFC.concaveOn_log (A := A)).le_map_sum
    (fun j _ ↦ hω.nonneg j) hω.sum_eq_one (fun j _ ↦ ha j)

/-- Direct proof of `\eqref{E:LE-near}` left (`main.tex:750`) by inverting at `(a j)⁻¹ʳ`. -/
theorem harmMean_nearOrder_logEuclidMean {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (harmMean ω a) (logEuclidMean ω a) := by
  have hinv := logEuclidMean_nearOrder_arithMean hω (fun j ↦ (ha j).ringInverse)
  have hsum := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).ringInverse
  have hle : (logEuclidMean ω a)⁻¹ʳ = logEuclidMean ω (fun j ↦ (a j)⁻¹ʳ) := by
    rw [logEuclidMean_def, logEuclidMean_def, ringInverse_exp, ← Finset.sum_neg_distrib]
    exact congrArg NormedSpace.exp (Finset.sum_congr rfl fun j _ ↦ by
      rw [CFC.inverse_eq_rpow_neg_one (ha j), log_rpow (ha j) (-1), neg_one_smul, smul_neg])
  rw [← hle, arithMean_def, ← Ring.inverse_inverse hsum.isUnit, ← harmMean_def] at hinv
  exact (nearOrder_ringInverse_iff (isStrictlyPositive_harmMean hω ha)
    (isStrictlyPositive_logEuclidMean ω a)).mp hinv

/-- Direct proof of `\eqref{E:LE-near}` (`main.tex:740-750`). -/
theorem harmMean_nearOrder_logEuclidMean_nearOrder_arithMean {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsPosProbVec ω) {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    nearOrder (harmMean ω a) (logEuclidMean ω a) ∧
      nearOrder (logEuclidMean ω a) (arithMean ω a) :=
  ⟨harmMean_nearOrder_logEuclidMean hω ha, logEuclidMean_nearOrder_arithMean hω ha⟩

/-- Any operation sandwiched between `harmMean ω` and `arithMean ω` in `nearOrder` is
idempotent on strictly positive elements. -/
theorem idempotent_of_nearOrder_sandwich {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {G : (Fin n → A) → A} (hG : ∀ a, (∀ j, IsStrictlyPositive (a j)) → IsStrictlyPositive (G a) ∧
      nearOrder (harmMean ω a) (G a) ∧ nearOrder (G a) (arithMean ω a))
    {x : A} (hx : IsStrictlyPositive x) : G (fun _ ↦ x) = x := by
  have ⟨hGx, hHG, hGA⟩ := hG (fun _ ↦ x) (fun _ ↦ hx)
  rw [harmMean_const hω hx] at hHG; rw [arithMean_const hω x] at hGA
  exact (nearOrder_antisymm hx hGx hHG hGA).symm

end DirectLogEuclideanSandwich

section LogEuclideanWeakLog

/-- Direct proof of `\eqref{E:LE-arithmetic}` (`main.tex:523`): for positive definite
`m × m` complex matrices `a j` and positive probability weights `ω`,
`logEuclidMean ω a ≺_{wlog} arithMean ω a`. -/
theorem isWeaklyLogMajorizedBy_logEuclidMean_arithMean {m n : ℕ} {ω : Fin n → ℝ}
    (hω : IsPosProbVec ω) {a : Fin n → Matrix (Fin m) (Fin m) ℂ}
    (ha : ∀ j, (a j).PosDef) :
    Matrix.IsWeaklyLogMajorizedBy (logEuclidMean ω a) (arithMean ω a) := by
  have hsp : ∀ j, IsStrictlyPositive (a j) := fun j ↦
    isStrictlyPositive_iff_posDef_complex.mpr (ha j)
  have hLE_pd : (logEuclidMean ω a).PosDef :=
    isStrictlyPositive_iff_posDef_complex.mp (isStrictlyPositive_logEuclidMean ω a)
  have hA_pd : (arithMean ω a).PosDef :=
    isStrictlyPositive_iff_posDef_complex.mp (isStrictlyPositive_arithMean hω hsp)
  exact isWeaklyLogMajorizedBy_of_entrywiseEigenvalueLE hLE_pd.posSemidef hA_pd.posSemidef
    (entrywiseEigenvalueLE_of_nearOrder hLE_pd hA_pd (logEuclidMean_nearOrder_arithMean hω hsp))

end LogEuclideanWeakLog

section SandwichNormLemma

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma norm_one_le_one : ‖(1 : A)‖ ≤ 1 := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · simp [Subsingleton.elim (1 : A) 0]
  · simp

private lemma norm_le_of_le_smul_one {c : ℝ} (hc : 0 ≤ c) {y : A} (hy0 : 0 ≤ y)
    (hyc : y ≤ c • (1 : A)) : ‖y‖ ≤ c :=
  (CStarAlgebra.norm_le_norm_of_le_of_nonneg hyc hy0).trans (by
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left norm_one_le_one hc).trans_eq (mul_one c))

private lemma selfAdjoint_le_norm_smul_one {u : A} (hu : IsSelfAdjoint u) : u ≤ ‖u‖ • (1 : A) := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · exact le_of_eq (Subsingleton.elim _ _)
  · conv_lhs => rw [← cfc_id' ℝ u hu]
    rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const (R := ℝ) ‖u‖ u,
      cfc_le_iff (fun x : ℝ ↦ x) (fun _ : ℝ ↦ ‖u‖) u continuousOn_id continuousOn_const hu]
    exact fun r hr ↦ (le_abs_self r).trans
      (by simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hr)

private lemma neg_norm_smul_one_le_selfAdjoint {u : A} (hu : IsSelfAdjoint u) :
    -(‖u‖ • (1 : A)) ≤ u := by
  have h := selfAdjoint_le_norm_smul_one hu.neg; rw [norm_neg] at h; exact neg_le.mp h

/-- Near-order sandwich norm lemma (`[HK17, Lemma 4.1]` analog): if `a ⪯ x ⪯ b` for strictly
positive `a, x, b`, then `‖x - a‖ ≤ ‖a‖ * (Real.sqrt (1 + ‖b - a‖ * ‖a⁻¹ʳ‖) + 1) *
(‖b - a‖ * ‖a⁻¹ʳ‖)`. -/
theorem norm_sub_le_of_nearOrder_sandwich {a x b : A}
    (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) (hb : IsStrictlyPositive b)
    (hax : nearOrder a x) (hxb : nearOrder x b) :
    ‖x - a‖ ≤ ‖a‖ * (Real.sqrt (1 + ‖b - a‖ * ‖a⁻¹ʳ‖) + 1) * (‖b - a‖ * ‖a⁻¹ʳ‖) := by
  let M : ℝ := 1 + ‖b - a‖ * ‖a⁻¹ʳ‖; have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hsqrt : 1 ≤ √M := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hM
  have hsqa : IsSelfAdjoint (CFC.sqrt a⁻¹ʳ) := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hsn : ‖CFC.sqrt a⁻¹ʳ‖ * ‖CFC.sqrt a⁻¹ʳ‖ = ‖a⁻¹ʳ‖ := by
    rw [← CStarRing.norm_star_mul_self, hsqa.star_eq,
      CFC.sqrt_mul_sqrt_self a⁻¹ʳ ha.ringInverse.nonneg]
  have hz_norm : ‖CFC.conjSqrt a⁻¹ʳ (b - a)‖ ≤ ‖b - a‖ * ‖a⁻¹ʳ‖ := by
    rw [CFC.conjSqrt_apply]; exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_mul_le _ _) (norm_nonneg _))).trans_eq (by rw [← hsn]; ring)
  have hz_sa : IsSelfAdjoint (CFC.conjSqrt a⁻¹ʳ (b - a)) := by
    rw [CFC.conjSqrt_apply, isSelfAdjoint_iff, star_mul, star_mul, hsqa.star_eq,
      (hb.isSelfAdjoint.sub ha.isSelfAdjoint).star_eq, mul_assoc]
  have hb_le : b ≤ M • a := by
    have h1 : CFC.sqrt a⁻¹ʳ * a * CFC.sqrt a⁻¹ʳ = 1 := by
      simpa only [CFC.conjSqrt_apply] using CFC.conjSqrt_ringInverse_self a ha
    have hs : CFC.conjSqrt a⁻¹ʳ b = 1 + CFC.conjSqrt a⁻¹ʳ (b - a) := by
      simp only [CFC.conjSqrt_apply, mul_sub, sub_mul, h1, add_sub_cancel]
    have hconj : CFC.conjSqrt a⁻¹ʳ b ≤ M • (1 : A) := hs.symm ▸ (add_le_add_right
      ((selfAdjoint_le_norm_smul_one hz_sa).trans (smul_le_smul_of_nonneg_right hz_norm
        zero_le_one)) 1).trans_eq (by dsimp only [M]; rw [add_smul, one_smul])
    have hstep := CFC.conjSqrt_le_conjSqrt (c := a) hconj
    rwa [CFC.conjSqrt_conjSqrt_ringInverse a b ha, CFC.conjSqrt_apply, mul_smul_comm,
      smul_mul_assoc, ← CFC.conjSqrt_apply, CFC.conjSqrt_one a ha.nonneg] at hstep
  let C : A := CStarAlgebra.geomMean a⁻¹ʳ x
  have hC_sp := CStarAlgebra.geomMean_isStrictlyPositive ha.ringInverse hx
  have hC_le : C ≤ √M • (1 : A) := by
    have hCinv : C⁻¹ʳ = CStarAlgebra.geomMean a x⁻¹ʳ := by
      dsimp only [C]; rw [← metricGeomMean_half, metricGeomMean_ringInverse (1 / 2)
        ha.ringInverse hx, Ring.inverse_inverse ha.isUnit, metricGeomMean_half]
    have hgm : CStarAlgebra.geomMean x⁻¹ʳ (M • a) = √M • C⁻¹ʳ := by
      nth_rw 1 [← one_smul ℝ x⁻¹ʳ]; rw [← metricGeomMean_half,
        metricGeomMean_smul (1 / 2) one_pos (by linarith) hx.ringInverse ha, Real.one_rpow,
        one_mul, ← Real.sqrt_eq_rpow, metricGeomMean_half,
        CStarAlgebra.geomMean_comm hx.ringInverse ha, hCinv]
    have hinv := (ringInverse_le_ringInverse_iff (hC_sp.ringInverse.smul (by linarith))
      isStrictlyPositive_one).mpr (hgm ▸ (nearOrder_iff x (M • a)).mp (near_trans_right hxb hb_le))
    rw [Ring.inverse_one, ringInverse_pos_smul (by linarith) hC_sp.ringInverse.isUnit,
      Ring.inverse_inverse hC_sp.isUnit] at hinv
    simpa only [smul_smul, mul_inv_cancel₀ (by linarith : √M ≠ 0), one_smul] using
      smul_le_smul_of_nonneg_left hinv (by linarith : 0 ≤ √M)
  have hCn := norm_le_of_le_smul_one (by linarith) hC_sp.nonneg hC_le
  have hCsub : ‖C - 1‖ ≤ √M - 1 := norm_le_of_le_smul_one (sub_nonneg.mpr hsqrt)
    (sub_nonneg.mpr ((nearOrder_iff a x).mp hax))
    (by rw [sub_smul, one_smul]; exact sub_le_sub_right hC_le 1)
  have hx_eq : x = C * a * C := by
    simpa only [CStarAlgebra.thompsonReflect_def, Ring.inverse_inverse ha.isUnit] using
      (CStarAlgebra.thompsonReflect_geomMean ha.ringInverse hx).symm
  calc ‖x - a‖ = ‖(C - 1) * a * C + a * (C - 1)‖ := by
        rw [show x - a = (C - 1) * a * C + a * (C - 1) by rw [hx_eq]; noncomm_ring]
    _ ≤ (‖C - 1‖ * ‖a‖) * ‖C‖ + ‖a‖ * ‖C - 1‖ := (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_mul_le _ _))
    _ = ‖a‖ * (‖C‖ + 1) * ‖C - 1‖ := by ring
    _ ≤ ‖a‖ * (√M + 1) * (√M - 1) := by gcongr
    _ = ‖a‖ * (‖b - a‖ * ‖a⁻¹ʳ‖) := by
        rw [mul_assoc, show (√M + 1) * (√M - 1) = √M ^ 2 - 1 by ring, Real.sq_sqrt (by linarith)]
        dsimp only [M]; ring
    _ ≤ ‖a‖ * (√M + 1) * (‖b - a‖ * ‖a⁻¹ʳ‖) := by
        rw [mul_assoc ‖a‖]; exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (by positivity) (by linarith)) (norm_nonneg _)

end SandwichNormLemma

section ErratumFour

private lemma isPosProbVec_half_finTwo : IsPosProbVec (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
  (isPosProbVec_iff _).mpr ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Erratum 4(a) (`main.tex:754`): a differentiable curve `γ : ℝ → ℙ₁` with `γ 0 = 1` can have
`γ'(0) = -1 ∉ ℙ₁`, so `\mathrm{LE}(\omega; \gamma'(0))` in `\eqref{E:Lie-Trotter}` can leave `ℙ`. -/
theorem exists_curve_one_deriv_not_isStrictlyPositive :
    ∃ (γ : ℝ → Matrix (Fin 1) (Fin 1) ℂ) (v : Matrix (Fin 1) (Fin 1) ℂ),
      (∀ s, IsStrictlyPositive (γ s)) ∧ γ 0 = 1 ∧ HasDerivAt γ v 0 ∧ ¬ IsStrictlyPositive v := by
  refine ⟨fun s ↦ Real.exp (-s) • 1, -1,
    fun s ↦ isStrictlyPositive_smul (Real.exp_pos (-s)) isStrictlyPositive_one, by simp, ?_, ?_⟩
  · simpa only [Function.comp_def, neg_zero, Real.exp_zero, mul_neg, mul_one, neg_one_smul] using
      ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).smul_const
        (1 : Matrix (Fin 1) (Fin 1) ℂ)
  · intro hsp; have hpd := isStrictlyPositive_iff_posDef_complex.mp hsp
    have h0 := (RCLike.pos_iff.mp (hpd.dotProduct_mulVec_pos (x := ![1]) (by simp))).1
    norm_num [dotProduct, Matrix.mulVec] at h0

/-- Erratum 4(a) (`main.tex:754`): even when `IsStrictlyPositive (v j)`, the literal RHS
`logEuclidMean ω v` in `\eqref{E:Lie-Trotter}` disagrees with `NormedSpace.exp (∑ j, ω j • v j)`. -/
theorem not_literal_eq_LieTrotter_rhs :
    ¬ ∀ (G : (Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) → Matrix (Fin 1) (Fin 1) ℂ),
      (∀ x, IsStrictlyPositive x → G (fun _ ↦ x) = x) →
      (∀ a, (∀ j, IsStrictlyPositive (a j)) → IsStrictlyPositive (G a) ∧
        nearOrder (harmMean (![1 / 2, 1 / 2] : Fin 2 → ℝ) a) (G a) ∧
        nearOrder (G a) (arithMean (![1 / 2, 1 / 2] : Fin 2 → ℝ) a)) →
      ∀ (γ : Fin 2 → ℝ → Matrix (Fin 1) (Fin 1) ℂ) (v : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ),
        (∀ j s, IsStrictlyPositive (γ j s)) → (∀ j, γ j 0 = 1) →
        (∀ j, HasDerivAt (γ j) (v j) 0) → (∀ j, IsStrictlyPositive (v j)) →
        Tendsto (fun s ↦ (G (fun j ↦ γ j s)) ^ (1 / s)) (𝓝[≠] (0 : ℝ))
          (𝓝 (logEuclidMean (![1 / 2, 1 / 2] : Fin 2 → ℝ) v)) := by
  intro hall; let ω : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hω : IsPosProbVec ω := isPosProbVec_half_finTwo
  have htend := hall (arithMean ω) (fun x _ ↦ arithMean_const hω x)
    (fun a ha ↦ ⟨isStrictlyPositive_arithMean hω ha, nearOrder_of_le
      (isStrictlyPositive_harmMean hω ha) (harmMean_le_arithMean hω ha),
      nearOrder_refl (isStrictlyPositive_arithMean hω ha)⟩)
    (fun _ s ↦ Real.exp s • 1) (fun _ ↦ 1)
    (fun _ s ↦ isStrictlyPositive_smul (Real.exp_pos s) isStrictlyPositive_one) (fun _ ↦ by simp)
    (fun _ ↦ by simpa only [Real.exp_zero, one_smul] using
      (Real.hasDerivAt_exp 0).smul_const (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (fun _ ↦ isStrictlyPositive_one)
  have hconst : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Real.exp 1 • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (arithMean ω (fun _ ↦ Real.exp s • 1)) ^ (1 / s) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [arithMean_const hω (Real.exp s • (1 : Matrix (Fin 1) (Fin 1) ℂ)),
      rpow_smul_one (Real.exp_pos s) (1 / s), ← Real.exp_mul, mul_one_div_cancel hs]
  have heq := tendsto_nhds_unique (tendsto_const_nhds.congr' hconst) htend
  rw [logEuclidMean_const hω isStrictlyPositive_one] at heq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0).re) heq
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, Complex.ofReal_re,
    Complex.one_re, mul_one] at h00; linarith [Real.add_one_lt_exp one_ne_zero]

private lemma continuousOn_harmMean_finTwo (ω : Fin 2 → ℝ) (hω : IsPosProbVec ω) :
    ContinuousOn (harmMean ω : (Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) → Matrix (Fin 1) (Fin 1) ℂ)
      {a | ∀ j, IsStrictlyPositive (a j)} := fun a ha ↦ by
  have hsum := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).ringInverse
  have hinv : ContinuousAt Ring.inverse (∑ j : Fin 2, ω j • (a j)⁻¹ʳ) := by
    simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt hsum.isUnit.unit
  have hterm (j : Fin 2) :
      ContinuousAt (fun x : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ ↦ ω j • (x j)⁻¹ʳ) a :=
    (continuousAt_const (y := ω j)).smul (Filter.Tendsto.comp (by
      simpa only [IsUnit.unit_spec] using
        NormedRing.inverse_continuousAt (ha j).isUnit.unit : ContinuousAt Ring.inverse (a j))
      (continuousAt_apply j a))
  have htot : ContinuousAt (fun x ↦ (∑ j : Fin 2, ω j • (x j)⁻¹ʳ)⁻¹ʳ) a :=
    Filter.Tendsto.comp hinv (by simp only [Fin.sum_univ_two]; exact (hterm 0).add (hterm 1))
  exact htot.continuousWithinAt

/-- Erratum 4(b) (`main.tex:752, 770`): explicit continuous idempotent `2`-mean on `ℙ₁²`
satisfying `\mathcal{H} \le G \le \mathcal{A}` that fails to be differentiable along the
self-adjoint subspace at `(4 • 1, 1)`. -/
theorem exists_continuous_nearOrder_sandwich_not_differentiableAt :
    ∃ (G : (Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) → Matrix (Fin 1) (Fin 1) ℂ),
      (∀ x, IsStrictlyPositive x → G (fun _ ↦ x) = x) ∧
      (∀ a, (∀ j, IsStrictlyPositive (a j)) → IsStrictlyPositive (G a) ∧
        nearOrder (harmMean (![1 / 2, 1 / 2] : Fin 2 → ℝ) a) (G a) ∧
        nearOrder (G a) (arithMean (![1 / 2, 1 / 2] : Fin 2 → ℝ) a)) ∧
      ContinuousOn G {a | ∀ j, IsStrictlyPositive (a j)} ∧
      ∃ h₀ : Fin 2 → selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ),
        (∀ j, IsStrictlyPositive (h₀ j : Matrix (Fin 1) (Fin 1) ℂ)) ∧
        ¬ DifferentiableAt ℝ
          (fun h : Fin 2 → selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ) ↦
            G (fun j ↦ (h j : Matrix (Fin 1) (Fin 1) ℂ))) h₀ := by
  let ω : Fin 2 → ℝ := ![1 / 2, 1 / 2]; have hω : IsPosProbVec ω := isPosProbVec_half_finTwo
  let w : (Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) → ℝ := fun a ↦ min (1 / 2 : ℝ) |‖a 0‖ - 4|
  let G : (Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) → Matrix (Fin 1) (Fin 1) ℂ :=
    fun a ↦ harmMean ω a + w a • (arithMean ω a - harmMean ω a)
  refine ⟨G, fun x hx ↦ by simp [G, harmMean_const hω hx, arithMean_const hω x], fun a ha ↦ ?_,
    ?_, ?_⟩
  · have hH := isStrictlyPositive_harmMean hω ha; have hHA := harmMean_le_arithMean hω ha
    have hHG : harmMean ω a ≤ G a := by
      simpa only [G, le_add_iff_nonneg_right] using
        smul_nonneg (le_min (by norm_num) (abs_nonneg _)) (sub_nonneg.mpr hHA)
    have hw1 : w a ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hGA : G a ≤ arithMean ω a := by
      have h1 := smul_le_smul_of_nonneg_right hw1 (sub_nonneg.mpr hHA); rw [one_smul] at h1
      exact (add_le_add_right h1 _).trans_eq (add_sub_cancel _ _)
    exact ⟨hH.of_le hHG, nearOrder_of_le hH hHG, nearOrder_of_le (hH.of_le hHG) hGA⟩
  · have hA : Continuous (arithMean ω :
        (Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) → Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [show (arithMean ω : (Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) → Matrix (Fin 1) (Fin 1) ℂ) =
        fun x ↦ ω 0 • x 0 + ω 1 • x 1 from funext fun x ↦ by simp [arithMean_def, Fin.sum_univ_two]]
      fun_prop
    exact (continuousOn_harmMean_finTwo ω hω).add ((continuous_const.min
      (((continuous_apply 0).norm.sub continuous_const).abs)).continuousOn.smul
        (hA.continuousOn.sub (continuousOn_harmMean_finTwo ω hω)))
  · let oneSA : selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ) :=
      ⟨1, isStrictlyPositive_one.isSelfAdjoint⟩
    let h₀ : Fin 2 → selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ) := ![(4 : ℝ) • oneSA, oneSA]
    refine ⟨h₀, fun j ↦ by fin_cases j <;>
        [exact isStrictlyPositive_smul (by norm_num) isStrictlyPositive_one;
          exact isStrictlyPositive_one], fun hdiff ↦ ?_⟩
    let φ : ℝ → Fin 2 → selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ) :=
      fun t j ↦ if j = 0 then (4 + t) • oneSA else oneSA
    have hφ0 : φ 0 = h₀ := by
      funext j; fin_cases j <;> simp [φ, h₀]
    have hφ_diff : DifferentiableAt ℝ φ 0 := differentiableAt_pi.mpr fun j ↦ by
      fin_cases j <;> [simpa [φ] using
        ((differentiableAt_const (4 : ℝ)).add differentiableAt_id).smul_const oneSA; simp [φ]]
    let ψ : ℝ → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
      fun t j ↦ (φ t j : Matrix (Fin 1) (Fin 1) ℂ)
    have hψ_eq (t : ℝ) : ψ t = fun j ↦ if j = 0 then (4 + t) • 1 else 1 := by
      funext j; dsimp only [ψ, φ]; split_ifs <;> rfl
    let eval00 : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ :=
      { toFun := fun M ↦ (M 0 0).re, map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp [Complex.real_smul], cont := by fun_prop }
    let Hfun : ℝ → ℝ := fun t ↦ 2 * (4 + t) / (5 + t)
    let Dfun : ℝ → ℝ := fun t ↦ (5 + t) / 2 - 2 * (4 + t) / (5 + t)
    let g : ℝ → ℝ := fun t ↦ eval00 (G (ψ t)) - Hfun t
    have hg_diff : HasDerivAt g (deriv g 0) 0 :=
      ((eval00.differentiableAt.comp 0 ((hφ0 ▸ hdiff).comp 0 hφ_diff)).sub
        (by dsimp only [Hfun]; fun_prop (disch := norm_num))).hasDerivAt
    have hg_eq : ∀ᶠ t in 𝓝 (0 : ℝ), g t = |t| * Dfun t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have htabs : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
      have ht4 : 0 < 4 + t := by linarith [(abs_lt.mp htabs).1]
      have ht5 : (5 + t : ℝ) ≠ 0 := by linarith [(abs_lt.mp htabs).1]
      have hw_t : w (ψ t) = |t| := by
        have h0 : ‖ψ t 0‖ = 4 + t := by
          simp only [hψ_eq, ↓reduceIte, norm_smul, Real.norm_of_nonneg ht4.le, norm_one, mul_one]
        dsimp only [w]; rw [h0, show (4 + t) - 4 = t by ring, min_eq_right htabs.le]
      have hA_t : arithMean ω (ψ t) = ((5 + t) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        rw [arithMean_def, Fin.sum_univ_two]; simp only [ω, hψ_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, smul_smul, ← add_smul]
        congr 1; ring
      have hH_t : harmMean ω (ψ t) = Hfun t • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        rw [harmMean_def, Fin.sum_univ_two]; simp only [ω, hψ_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
          ringInverse_smul_one ht4, Ring.inverse_one, smul_smul, ← add_smul]
        rw [ringInverse_smul_one (by positivity)]; congr 1; dsimp only [Hfun]
        field_simp [ht4.ne', ht5]; ring
      change (G (ψ t) 0 0).re - Hfun t = _
      rw [show G (ψ t) = (Hfun t + |t| * Dfun t) • (1 : Matrix (Fin 1) (Fin 1) ℂ) by
        dsimp only [G, Dfun]; rw [hw_t, hA_t, hH_t, ← sub_smul, smul_smul, ← add_smul]]
      simp [Complex.real_smul]
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv g 0)) := by
      simpa [show g 0 = 0 by simpa using hg_eq.self_of_nhds] using
        hasDerivAt_iff_tendsto_slope_zero.mp hg_diff
    have hD : Tendsto Dfun (𝓝 (0 : ℝ)) (𝓝 (9 / 10 : ℝ)) := by
      simpa [Dfun, show (5 + (0 : ℝ)) / 2 - 2 * (4 + 0) / (5 + 0) = 9 / 10 by norm_num] using
        (show ContinuousAt Dfun 0 by dsimp only [Dfun]; fun_prop (disch := norm_num)).tendsto
    have hright : deriv g 0 = 9 / 10 := tendsto_nhds_unique
      (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
      ((hD.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hg_eq] with t (ht0 : 0 < t) hgt
        rw [hgt, abs_of_pos ht0, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]))
    have hleft : deriv g 0 = -(9 / 10) := tendsto_nhds_unique
      (hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt (Set.mem_Iio.mp ht)))
      ((hD.neg.mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hg_eq] with t (ht0 : t < 0) hgt
        rw [hgt, abs_of_neg ht0, neg_mul, mul_neg, ← mul_assoc, inv_mul_cancel₀ ht0.ne, one_mul]))
    linarith

/-- Erratum 4(b) (`main.tex:752, 770`): not every continuous idempotent `2`-mean satisfying
`\mathcal{H} \preceq G \preceq \mathcal{A}` is globally differentiable on `\mathbb{P}^2`
along the self-adjoint subspace. -/
theorem not_global_differentiable_of_nearOrder_sandwich :
    ¬ ∀ (G : (Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) → Matrix (Fin 1) (Fin 1) ℂ),
      (∀ x, IsStrictlyPositive x → G (fun _ ↦ x) = x) →
      (∀ a, (∀ j, IsStrictlyPositive (a j)) → IsStrictlyPositive (G a) ∧
        nearOrder (harmMean (![1 / 2, 1 / 2] : Fin 2 → ℝ) a) (G a) ∧
        nearOrder (G a) (arithMean (![1 / 2, 1 / 2] : Fin 2 → ℝ) a)) →
      ContinuousOn G {a | ∀ j, IsStrictlyPositive (a j)} →
      ∀ h : Fin 2 → selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ),
        (∀ j, IsStrictlyPositive (h j : Matrix (Fin 1) (Fin 1) ℂ)) →
        DifferentiableAt ℝ
          (fun x : Fin 2 → selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ) ↦
            G (fun j ↦ (x j : Matrix (Fin 1) (Fin 1) ℂ))) h := fun hall ↦
  let ⟨G, h1, h2, h3, h₀, hh₀, hnot⟩ := exists_continuous_nearOrder_sandwich_not_differentiableAt
  hnot (hall G h1 h2 h3 h₀ hh₀)

private lemma eigenvalues₀_congr {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

private lemma posDef_diag_finTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).PosDef :=
  PosDef.diagonal fun i ↦ by fin_cases i <;> simp [RCLike.pos_iff, ha, hb]

private lemma eigenvalues₀_diag_finTwo {a b r₀ r₁ : ℝ} (hord : r₁ ≤ r₀)
    (hset : (a = r₀ ∧ b = r₁) ∨ (a = r₁ ∧ b = r₀))
    (hM : (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).IsHermitian) :
    ∀ i : Fin (Fintype.card (Fin 2)), hM.eigenvalues₀ i = if i.1 = 0 then r₀ else r₁ := by
  let μ : Fin (Fintype.card (Fin 2)) → ℝ := fun i ↦ if i.1 = 0 then r₀ else r₁
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
    (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv
  have hMchar : (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).charpoly =
      (Polynomial.X - Polynomial.C (r₀ : ℂ)) * (Polynomial.X - Polynomial.C (r₁ : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
    rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact mul_comm _ _]
  have hμchar : (∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (μ i : ℂ))) =
      (Polynomial.X - Polynomial.C (r₀ : ℂ)) * (Polynomial.X - Polynomial.C (r₁ : ℂ)) := by
    calc (∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (μ i : ℂ)))
        = ∏ j : Fin 2, (Polynomial.X - Polynomial.C (μ (e j) : ℂ)) :=
          (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
      _ = (Polynomial.X - Polynomial.C (r₀ : ℂ)) * (Polynomial.X - Polynomial.C (r₁ : ℂ)) := by
          rw [Fin.prod_univ_two]; simp [μ, e]
  have hroots : ((Matrix.diagonal ![(a : ℂ), (b : ℂ)]).charpoly.roots.map RCLike.re) =
      Multiset.map μ Finset.univ.val := by
    rw [hMchar.trans hμchar.symm, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : List.ofFn hM.eigenvalues₀ = List.ofFn μ := by
    rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots, Fin.univ_val_map, Multiset.coe_sort]
    refine List.mergeSort_of_pairwise ?_
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact Antitone.sortedGE_ofFn fun i j hij ↦ by
      dsimp only [μ]; have := i.isLt; have := j.isLt
      split_ifs <;> first | exact le_rfl | exact hord | omega
  exact fun i ↦ congrFun (List.ofFn_injective hsort) i

private lemma prod_filter_lt_finTwo (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian)
    {r₀ r₁ : ℝ}
    (heig : ∀ i : Fin (Fintype.card (Fin 2)), hM.eigenvalues₀ i = if i.1 = 0 then r₀ else r₁)
    (k : ℕ) : (∏ j : Fin (Fintype.card (Fin 2)) with j.val < k, hM.eigenvalues₀ j) =
      if k = 0 then 1 else if k = 1 then r₀ else r₀ * r₁ := by
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
    (Fin.castOrderIso (Fintype.card_fin 2).symm).toEquiv
  have hfilt : (∏ j : Fin (Fintype.card (Fin 2)) with j.val < k, hM.eigenvalues₀ j) =
      ∏ i : Fin 2, if (e i).val < k then hM.eigenvalues₀ (e i) else 1 := by
    rw [Finset.prod_filter]; exact (Fintype.prod_equiv e _ _ (fun _ ↦ rfl)).symm
  rw [hfilt, Fin.prod_univ_two, heig (e 0), heig (e 1)]; rcases k with _ | _ | k <;> simp [e]

/-- Erratum 4(c) (`main.tex:804`): `X = diag(2, 2)` and `Y = diag(5, 1)` satisfy `X ≺_{wlog} Y`,
whereas `Y⁻¹ ≺_{wlog} X⁻¹` fails, so weak log-majorization does not reverse under inversion. -/
theorem exists_isWeaklyLogMajorizedBy_not_ringInverse :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X.PosDef ∧ Y.PosDef ∧
      Matrix.IsWeaklyLogMajorizedBy X Y ∧ ¬ Matrix.IsWeaklyLogMajorizedBy Y⁻¹ X⁻¹ := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((2 : ℝ) : ℂ), ((2 : ℝ) : ℂ)]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((5 : ℝ) : ℂ), ((1 : ℝ) : ℂ)]
  have hX := posDef_diag_finTwo (a := 2) (b := 2) (by norm_num) (by norm_num)
  have hY := posDef_diag_finTwo (a := 5) (b := 1) (by norm_num) zero_lt_one
  have heigX := eigenvalues₀_diag_finTwo le_rfl (Or.inl ⟨rfl, rfl⟩) hX.isHermitian
  have heigY := eigenvalues₀_diag_finTwo (by norm_num) (Or.inl ⟨rfl, rfl⟩) hY.isHermitian
  have hwlog : Matrix.IsWeaklyLogMajorizedBy X Y := Matrix.isWeaklyLogMajorizedBy_iff.mpr
    ⟨hX.posSemidef, hY.posSemidef, TauCeti.isLogMajorizedBy_iff.mpr
      ⟨hX.isHermitian.eigenvalues₀_antitone, hY.isHermitian.eigenvalues₀_antitone,
        hX.posSemidef.eigenvalues₀_nonneg, hY.posSemidef.eigenvalues₀_nonneg, fun k ↦ by
        rw [prod_filter_lt_finTwo X hX.isHermitian heigX k,
          prod_filter_lt_finTwo Y hY.isHermitian heigY k]
        rcases k with _ | _ | k <;> norm_num⟩⟩
  have hXinv_eq : X⁻¹ = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [X])
  have hYinv_eq : Y⁻¹ = Matrix.diagonal ![((1 / 5 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [Y])
  refine ⟨X, Y, hX, hY, hwlog, fun hinv ↦ ?_⟩
  have hXi := posDef_diag_finTwo (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
  have hYi := posDef_diag_finTwo (a := 1 / 5) (b := 1) (by norm_num) zero_lt_one
  have heigXi := eigenvalues₀_diag_finTwo le_rfl (Or.inl ⟨rfl, rfl⟩) hXi.isHermitian
  have heigYi := eigenvalues₀_diag_finTwo (by norm_num) (Or.inr ⟨rfl, rfl⟩) hYi.isHermitian
  have hp := hinv.prod_eigenvalues₀_le 1
  simp_rw [eigenvalues₀_congr hYinv_eq hinv.posSemidef_left.isHermitian hYi.isHermitian,
    eigenvalues₀_congr hXinv_eq hinv.posSemidef_right.isHermitian hXi.isHermitian] at hp
  rw [prod_filter_lt_finTwo _ hYi.isHermitian heigYi 1,
    prod_filter_lt_finTwo _ hXi.isHermitian heigXi 1] at hp; norm_num at hp

/-- Erratum 4(c) (`main.tex:804`): weak log-majorization on positive definite `2 × 2` matrices does
not in general reverse under matrix inversion. -/
theorem not_ringInverse_of_isWeaklyLogMajorizedBy :
    ¬ ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
      X.PosDef → Y.PosDef → Matrix.IsWeaklyLogMajorizedBy X Y →
        Matrix.IsWeaklyLogMajorizedBy Y⁻¹ X⁻¹ := fun hall ↦
  let ⟨X, Y, hX, hY, hwlog, hnot⟩ := exists_isWeaklyLogMajorizedBy_not_ringInverse
  hnot (hall X Y hX hY hwlog)

end ErratumFour

section RepairedLieTrotter

/-- Continuous `ℝ`-linear inclusion `selfAdjoint A →L[ℝ] A`. -/
@[expose] def selfAdjointValCLM (A : Type*) [CStarAlgebra A] : selfAdjoint A →L[ℝ] A where
  toFun x := x; map_add' _ _ := rfl; map_smul' _ _ := rfl; cont := continuous_subtype_val

@[simp, grind =]
theorem selfAdjointValCLM_apply {A : Type*} [CStarAlgebra A] (x : selfAdjoint A) :
    selfAdjointValCLM A x = (x : A) := rfl

/-- Weighted `ℝ`-linear map `h ↦ ∑ j, ω j • (h j : A)` on `(Fin n → selfAdjoint A) →L[ℝ] A`. -/
@[expose] noncomputable def weightedSelfAdjointCLM {A : Type*} [CStarAlgebra A] {n : ℕ}
    (ω : Fin n → ℝ) : (Fin n → selfAdjoint A) →L[ℝ] A :=
  ∑ j : Fin n, ω j • ((selfAdjointValCLM A).comp (ContinuousLinearMap.proj (R := ℝ) j))

@[simp, grind =]
theorem weightedSelfAdjointCLM_apply {A : Type*} [CStarAlgebra A] {n : ℕ} (ω : Fin n → ℝ)
    (h : Fin n → selfAdjoint A) : weightedSelfAdjointCLM ω h = ∑ j : Fin n, ω j • (h j : A) := by
  simp [weightedSelfAdjointCLM]

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma norm_weighted_sum_le {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {x : Fin n → A} {c : ℝ} (hc : ∀ j, ‖x j‖ ≤ c) : ‖∑ j, ω j • x j‖ ≤ c := by
  calc ‖∑ j, ω j • x j‖ ≤ ∑ j, ‖ω j • x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ω j * c := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hω.nonneg j)]
        exact mul_le_mul_of_nonneg_left (hc j) (hω.nonneg j)
    _ = c := by rw [← Finset.sum_mul, hω.sum_eq_one, one_mul]

/-- Repaired differentiability at `(1, ..., 1)` (`[HK17, Lemma 4.1]` / `main.tex:770`):
any `G` sandwiched between `harmMean ω` and `arithMean ω` in `nearOrder` is Fréchet
differentiable at `0` along `h ↦ G (fun j ↦ 1 + (h j : A))` with derivative
`h ↦ ∑ j, ω j • (h j : A)`. -/
theorem hasFDerivAt_one_of_nearOrder_sandwich {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {G : (Fin n → A) → A}
    (hG : ∀ a, (∀ j, IsStrictlyPositive (a j)) → IsStrictlyPositive (G a) ∧
      nearOrder (harmMean ω a) (G a) ∧ nearOrder (G a) (arithMean ω a)) :
    HasFDerivAt (fun h : Fin n → selfAdjoint A ↦ G (fun j ↦ 1 + (h j : A)))
      (weightedSelfAdjointCLM ω) 0 := by
  let F : (Fin n → selfAdjoint A) → A := fun h ↦ G (fun j ↦ 1 + (h j : A))
  have hF0 : F 0 = 1 := by
    simpa [F] using idempotent_of_nearOrder_sandwich hω hG isStrictlyPositive_one
  rw [hasFDerivAt_iff_tendsto]
  have hbound : ∀ᶠ h in 𝓝 (0 : Fin n → selfAdjoint A),
      ‖h - 0‖⁻¹ * ‖(F h - F 0) - weightedSelfAdjointCLM ω (h - 0)‖ ≤ 78 * ‖h‖ := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin n → selfAdjoint A)
      (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
    have hh_norm : ‖h‖ < 1 / 2 := by simpa [dist_zero_right] using hh
    have hj_norm (j : Fin n) : ‖(h j : A)‖ ≤ ‖h‖ := by simpa using norm_le_pi_norm h j
    let a : Fin n → A := fun j ↦ 1 + (h j : A)
    have ha_lo (j : Fin n) : (1 / 2 : ℝ) • (1 : A) ≤ a j :=
      (add_le_add_right ((neg_le_neg (smul_le_smul_of_nonneg_right
        ((hj_norm j).trans hh_norm.le) zero_le_one)).trans
        (neg_norm_smul_one_le_selfAdjoint (h j).2)) 1).trans_eq' (by module)
    have ha_sp (j : Fin n) : IsStrictlyPositive (a j) :=
      (isStrictlyPositive_one.smul (by norm_num : (0 : ℝ) < 1 / 2)).of_le (ha_lo j)
    have hinv_le (j : Fin n) : (a j)⁻¹ʳ ≤ (2 : ℝ) • (1 : A) := by
      have hhi := (ringInverse_le_ringInverse_iff (ha_sp j)
        (isStrictlyPositive_one.smul (by norm_num))).mpr (ha_lo j)
      rwa [ringInverse_smul_one (by norm_num), show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num] at hhi
    let S : A := ∑ j : Fin n, ω j • (a j)⁻¹ʳ
    have hS_sp := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha_sp j).ringInverse
    have hS_norm : ‖S‖ ≤ 2 := norm_le_of_le_smul_one (by norm_num) hS_sp.nonneg
      ((Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left (hinv_le j)
        (hω.nonneg j)).trans_eq (by
        simp_rw [smul_smul, ← Finset.sum_smul, ← Finset.sum_mul, hω.sum_eq_one, one_mul]))
    let H : A := harmMean ω a; have hH_sp := isStrictlyPositive_harmMean hω ha_sp
    have hH_inv_eq : H⁻¹ʳ = S := Ring.inverse_inverse hS_sp.isUnit
    have hinv_diff (j : Fin n) : ‖(a j)⁻¹ʳ - (1 - (h j : A))‖ ≤ 2 * ‖h‖ ^ 2 := by
      have hid : (a j)⁻¹ʳ - (1 - (h j : A)) = (a j)⁻¹ʳ * ((h j : A) * (h j : A)) := by
        calc _ = (a j)⁻¹ʳ * (a j * ((a j)⁻¹ʳ - (1 - (h j : A)))) := by
                rw [← mul_assoc, Ring.inverse_mul_cancel _ (ha_sp j).isUnit, one_mul]
          _ = _ := by
                congr 1; rw [mul_sub, Ring.mul_inverse_cancel _ (ha_sp j).isUnit]
                dsimp only [a]; noncomm_ring
      have haj := norm_le_of_le_smul_one (by norm_num) (ha_sp j).ringInverse.nonneg (hinv_le j)
      calc ‖(a j)⁻¹ʳ - (1 - (h j : A))‖ ≤ ‖(a j)⁻¹ʳ‖ * (‖(h j : A)‖ * ‖(h j : A)‖) := by
            rw [hid]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
              (norm_nonneg _))
        _ ≤ 2 * (‖h‖ * ‖h‖) := by have := hj_norm j; gcongr
        _ = 2 * ‖h‖ ^ 2 := by ring
    let v : A := ∑ j : Fin n, ω j • (h j : A)
    have hv_norm : ‖v‖ ≤ ‖h‖ := norm_weighted_sum_le hω hj_norm
    let A' : A := arithMean ω a
    have hA'_eq : A' = 1 + v := by simp only [A', arithMean_def, a, smul_add,
      Finset.sum_add_distrib, ← Finset.sum_smul, hω.sum_eq_one, one_smul, v]
    have h1v_norm : ‖(1 : A) + v‖ ≤ 3 / 2 :=
      (norm_add_le _ _).trans (by linarith [norm_one_le_one (A := A), hv_norm, hh_norm])
    have hH_norm : ‖H‖ ≤ 3 / 2 := (CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (harmMean_le_arithMean hω ha_sp) hH_sp.nonneg).trans
      (by rw [show arithMean ω a = 1 + v from hA'_eq]; exact h1v_norm)
    have hE_norm : ‖S - (1 - v)‖ ≤ 2 * ‖h‖ ^ 2 := by
      rw [show (1 - v : A) = ∑ j : Fin n, ω j • (1 - (h j : A)) by simp only [smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul, hω.sum_eq_one, one_smul, v],
        show S - ∑ j, ω j • (1 - (h j : A)) = ∑ j, ω j • ((a j)⁻¹ʳ - (1 - (h j : A))) by
          simp only [S, smul_sub, Finset.sum_sub_distrib]]
      exact norm_weighted_sum_le hω hinv_diff
    have hAH_norm : ‖A' - H‖ ≤ 6 * ‖h‖ ^ 2 := by
      have hhid : H - A' = H * (v * v - (S - (1 - v)) * (1 + v)) := by
        calc H - A' = (H * S) * (H - A') := by
              rw [show H * S = 1 from Ring.inverse_mul_cancel S hS_sp.isUnit, one_mul]
          _ = H * (S * (H - A')) := by rw [mul_assoc]
          _ = _ := by
              congr 1; rw [mul_sub, show S * H = 1 from Ring.mul_inverse_cancel S hS_sp.isUnit,
                hA'_eq]; noncomm_ring
      calc ‖A' - H‖ = ‖H * (v * v - (S - (1 - v)) * (1 + v))‖ := by rw [norm_sub_rev, hhid]
        _ ≤ ‖H‖ * (‖v‖ * ‖v‖ + ‖S - (1 - v)‖ * ‖1 + v‖) := (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
              (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_nonneg _))
        _ ≤ (3 / 2) * (‖h‖ * ‖h‖ + (2 * ‖h‖ ^ 2) * (3 / 2)) := by gcongr
        _ = 6 * ‖h‖ ^ 2 := by ring
    obtain ⟨hGa_sp, hHG, hGA⟩ := hG a ha_sp
    have hAH_le2 : ‖A' - H‖ ≤ 3 / 2 := hAH_norm.trans (by nlinarith [norm_nonneg h, hh_norm])
    have hsqrt_le : √(1 + ‖A' - H‖ * ‖H⁻¹ʳ‖) + 1 ≤ 4 := by
      have hs := Real.sqrt_le_sqrt (show 1 + ‖A' - H‖ * ‖H⁻¹ʳ‖ ≤ 2 ^ 2 by
        rw [hH_inv_eq]; nlinarith [norm_nonneg (A' - H), norm_nonneg S, hAH_le2, hS_norm])
      rw [Real.sqrt_sq (by norm_num)] at hs; linarith
    have hGH_norm : ‖G a - H‖ ≤ 72 * ‖h‖ ^ 2 := by
      have hS' : ‖H⁻¹ʳ‖ ≤ 2 := hH_inv_eq.symm ▸ hS_norm
      calc ‖G a - H‖ ≤ ‖H‖ * (√(1 + ‖A' - H‖ * ‖H⁻¹ʳ‖) + 1) * (‖A' - H‖ * ‖H⁻¹ʳ‖) :=
            norm_sub_le_of_nearOrder_sandwich hH_sp hGa_sp (isStrictlyPositive_arithMean hω ha_sp)
              hHG hGA
        _ ≤ (3 / 2) * 4 * ((6 * ‖h‖ ^ 2) * 2) := by gcongr
        _ = 72 * ‖h‖ ^ 2 := by ring
    have hF_err : ‖F h - F 0 - weightedSelfAdjointCLM ω h‖ ≤ 78 * ‖h‖ ^ 2 := by
      rw [show F h - F 0 - weightedSelfAdjointCLM ω h = (G a - H) - (A' - H) by
        rw [hF0, weightedSelfAdjointCLM_apply, ← show 1 + v = A' from hA'_eq.symm]; abel]
      exact (norm_sub_le _ _).trans (by linarith [hGH_norm, hAH_norm])
    simp only [sub_zero]; by_cases hh0 : ‖h‖ = 0
    · simp [hh0]
    · exact (mul_le_mul_of_nonneg_left hF_err (inv_nonneg.mpr (norm_nonneg _))).trans_eq
        (by field_simp [hh0])
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbound ?_
  simpa only [mul_zero] using (continuous_norm.tendsto' 0 0 norm_zero).const_mul (78 : ℝ)

private lemma isSelfAdjoint_of_hasDerivAt_nhdsWithin {F : Filter ℝ} [F.NeBot] (hF : F ≤ 𝓝[≠] 0)
    {γ : ℝ → A} {v : A} (hpos : ∀ᶠ s in F, IsStrictlyPositive (γ s)) (h0 : γ 0 = 1)
    (hd : HasDerivAt γ v 0) : IsSelfAdjoint v := by
  have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (γ s - 1)) F (𝓝 v) := by
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left hF).congr' ?_
    filter_upwards [hF self_mem_nhdsWithin] with s _; simp [h0]
  have hev_sa : ∀ᶠ s in F, IsSelfAdjoint (s⁻¹ • (γ s - 1)) := hpos.mono fun _ hs ↦ by
    rw [isSelfAdjoint_iff, star_smul, star_trivial, star_sub, star_one, hs.isSelfAdjoint.star_eq]
  exact (isClosed_eq continuous_star continuous_id).mem_of_tendsto hslope hev_sa

/-- Repaired Theorem `\ref{T:Lie-Trotter}` (`main.tex:761-783`): for any `G` satisfying
`\mathcal{H} \preceq G \preceq \mathcal{A}` on `\mathbb{P}^n` and differentiable curves `γ j`
in `\mathbb{P}` near `0` with `γ j 0 = 1` and `HasDerivAt (γ j) (v j) 0`,
`(G (fun j ↦ γ j s)) ^ (1 / s) → NormedSpace.exp (∑ j, ω j • v j)` as `s → 0`. -/
theorem lieTrotter_of_nearOrder_sandwich {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {G : (Fin n → A) → A}
    (hG : ∀ a, (∀ j, IsStrictlyPositive (a j)) → IsStrictlyPositive (G a) ∧
      nearOrder (harmMean ω a) (G a) ∧ nearOrder (G a) (arithMean ω a))
    {γ : Fin n → ℝ → A} {v : Fin n → A}
    (hγ_pos : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ j, IsStrictlyPositive (γ j s))
    (hγ0 : ∀ j, γ j 0 = 1) (hγ_deriv : ∀ j, HasDerivAt (γ j) (v j) 0) :
    Tendsto (fun s ↦ (G (fun j ↦ γ j s)) ^ (1 / s)) (𝓝[≠] (0 : ℝ))
      (𝓝 (NormedSpace.exp (∑ j : Fin n, ω j • v j))) := by
  classical
  have hv_sa (j : Fin n) : IsSelfAdjoint (v j) := isSelfAdjoint_of_hasDerivAt_nhdsWithin
    (F := 𝓝[≠] (0 : ℝ)) le_rfl (hγ_pos.mono fun _ h ↦ h j) (hγ0 j) (hγ_deriv j)
  let u : ℝ → Fin n → selfAdjoint A := fun s j ↦
    if hs : IsStrictlyPositive (γ j s) then
      ⟨γ j s - 1, hs.isSelfAdjoint.sub (isSelfAdjoint_iff.mpr (star_one A))⟩
    else 0
  have hu0 : u 0 = 0 := by ext j; simp only [u, hγ0 j, sub_self]; split_ifs <;> rfl
  have huc : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, (u s j : A) = γ j s - 1 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hγ_pos] with s hs j
    rcases eq_or_ne s 0 with rfl | hs0 <;> [simp [u, hγ0 j]; simp [u, hs hs0 j]]
  have hu_deriv : HasDerivAt u (fun j ↦ ⟨v j, hv_sa j⟩) 0 := hasDerivAt_pi.mpr fun j ↦
    hasDerivAt_iff_tendsto.mpr ((hasDerivAt_iff_tendsto.mp ((hγ_deriv j).sub_const 1)).congr'
      (huc.mono fun s hs ↦ by simp [hs j, hu0, hγ0 j]))
  have hcomp := (hasFDerivAt_one_of_nearOrder_sandwich hω hG).comp_hasDerivAt_of_eq 0
    hu_deriv hu0.symm
  have hα_eq : (fun s ↦ G (fun j ↦ 1 + (u s j : A))) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ G (fun j ↦ γ j s) :=
    huc.mono fun s hs ↦ congrArg G (funext fun j ↦ by rw [hs j, add_sub_cancel])
  have hα_deriv : HasDerivAt (fun s ↦ G (fun j ↦ γ j s)) (∑ j, ω j • v j) 0 := by
    simpa only [weightedSelfAdjointCLM_apply] using hcomp.congr_of_eventuallyEq hα_eq.symm
  exact tendsto_rpow_inv_of_hasDerivAt_one (hγ_pos.mono fun _ hs ↦ (hG _ hs).1)
    (by simpa only [hγ0] using idempotent_of_nearOrder_sandwich hω hG isStrictlyPositive_one)
    hα_deriv

/-- Lie–Trotter formula for the weighted arithmetic mean `arithMean ω`. -/
theorem lieTrotter_arithMean {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {γ : Fin n → ℝ → A} {v : Fin n → A}
    (hγ_pos : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ j, IsStrictlyPositive (γ j s))
    (hγ0 : ∀ j, γ j 0 = 1) (hγ_deriv : ∀ j, HasDerivAt (γ j) (v j) 0) :
    Tendsto (fun s ↦ (arithMean ω (fun j ↦ γ j s)) ^ (1 / s)) (𝓝[≠] (0 : ℝ))
      (𝓝 (NormedSpace.exp (∑ j : Fin n, ω j • v j))) :=
  lieTrotter_of_nearOrder_sandwich hω (fun _ ha ↦ ⟨isStrictlyPositive_arithMean hω ha,
    nearOrder_of_le (isStrictlyPositive_harmMean hω ha) (harmMean_le_arithMean hω ha),
    nearOrder_refl (isStrictlyPositive_arithMean hω ha)⟩) hγ_pos hγ0 hγ_deriv

/-- Lie–Trotter formula for the weighted harmonic mean `harmMean ω`. -/
theorem lieTrotter_harmMean {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {γ : Fin n → ℝ → A} {v : Fin n → A}
    (hγ_pos : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ j, IsStrictlyPositive (γ j s))
    (hγ0 : ∀ j, γ j 0 = 1) (hγ_deriv : ∀ j, HasDerivAt (γ j) (v j) 0) :
    Tendsto (fun s ↦ (harmMean ω (fun j ↦ γ j s)) ^ (1 / s)) (𝓝[≠] (0 : ℝ))
      (𝓝 (NormedSpace.exp (∑ j : Fin n, ω j • v j))) :=
  lieTrotter_of_nearOrder_sandwich hω (fun _ ha ↦ ⟨isStrictlyPositive_harmMean hω ha,
    nearOrder_refl (isStrictlyPositive_harmMean hω ha),
    nearOrder_of_le (isStrictlyPositive_harmMean hω ha) (harmMean_le_arithMean hω ha)⟩)
    hγ_pos hγ0 hγ_deriv

end RepairedLieTrotter

section RepairedWeakLogCorollary

/-- Positive semidefiniteness of `m × m` complex matrices is closed under `NeBot` filter limits. -/
theorem posSemidef_of_tendsto {m : ℕ} {ι : Type*} {F : Filter ι} [F.NeBot]
    {f : ι → Matrix (Fin m) (Fin m) ℂ} {L : Matrix (Fin m) (Fin m) ℂ}
    (hf : Tendsto f F (𝓝 L)) (hpsd : ∀ᶠ x in F, (f x).PosSemidef) : L.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨tendsto_nhds_unique (((continuous_matrix fun i j ↦
      Complex.continuous_conj.comp (continuous_apply_apply j i)).tendsto L).comp hf |>.congr'
      (hpsd.mono fun _ hx ↦ hx.isHermitian.eq)) hf, fun v ↦ ?_⟩
  have hq : Tendsto (fun x ↦ star v ⬝ᵥ (f x *ᵥ v)) F (𝓝 (star v ⬝ᵥ (L *ᵥ v))) :=
    ((show Continuous (fun M : Matrix (Fin m) (Fin m) ℂ ↦ star v ⬝ᵥ (M *ᵥ v)) by
      simp only [dotProduct, Matrix.mulVec]; fun_prop).tendsto L).comp hf
  exact RCLike.nonneg_iff.mpr
    ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq)
        (hpsd.mono fun _ hx ↦ (RCLike.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg v)).1),
      tendsto_nhds_unique ((Complex.continuous_im.continuousAt.tendsto.comp hq).congr'
        (hpsd.mono fun _ hx ↦ (RCLike.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg v)).2))
        tendsto_const_nhds⟩

/-- Continuity of extended sorted eigenvalues `Matrix.eigenvalues₀Ext` along norm-convergent
filters of Hermitian matrices. -/
theorem tendsto_eigenvalues₀Ext_of_tendsto {m : ℕ} {ι : Type*} {F : Filter ι}
    {f : ι → Matrix (Fin m) (Fin m) ℂ} {L : Matrix (Fin m) (Fin m) ℂ}
    (hf : Tendsto f F (𝓝 L)) (hf_herm : ∀ᶠ x in F, (f x).IsHermitian)
    (hL : L.IsHermitian) (k : ℕ) :
    Tendsto (fun x ↦ Matrix.eigenvalues₀Ext (f x) k) F (𝓝 (Matrix.eigenvalues₀Ext L k)) := by
  by_cases hk : k < Fintype.card (Fin m)
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hf))
    filter_upwards [hf_herm] with x hx
    rw [Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hx hk, Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hL hk,
      Real.norm_eq_abs]
    exact hx.abs_eigenvalues₀_sub_le_norm hL ⟨k, hk⟩
  · simp only [Matrix.eigenvalues₀Ext_of_le _ (Nat.le_of_not_lt hk), tendsto_const_nhds]

/-- Continuity of sorted eigenvalues `Matrix.IsHermitian.eigenvalues₀` under matrix convergence. -/
theorem tendsto_eigenvalues₀_of_tendsto {m : ℕ} {ι : Type*} {F : Filter ι}
    {f : ι → Matrix (Fin m) (Fin m) ℂ} {L : Matrix (Fin m) (Fin m) ℂ}
    (hf : Tendsto f F (𝓝 L)) (hf_herm : ∀ x, (f x).IsHermitian) (hL : L.IsHermitian)
    (i : Fin (Fintype.card (Fin m))) :
    Tendsto (fun x ↦ (hf_herm x).eigenvalues₀ i) F (𝓝 (hL.eigenvalues₀ i)) := by
  have ht := tendsto_eigenvalues₀Ext_of_tendsto hf (Eventually.of_forall hf_herm) hL i.1
  rw [Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hL i.isLt] at ht
  exact ht.congr fun x ↦ Matrix.eigenvalues₀Ext_eq_eigenvalues₀ (hf_herm x) i.isLt

private lemma isWeaklyLogMajorizedBy_of_tendsto {m : ℕ} {ι : Type*} {F : Filter ι} [F.NeBot]
    {f g : ι → Matrix (Fin m) (Fin m) ℂ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hf : Tendsto f F (𝓝 A)) (hg : Tendsto g F (𝓝 B)) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hfg : ∀ᶠ x in F, Matrix.IsWeaklyLogMajorizedBy (f x) (g x)) :
    Matrix.IsWeaklyLogMajorizedBy A B := by
  refine Matrix.isWeaklyLogMajorizedBy_iff.mpr ⟨hA, hB, TauCeti.isLogMajorizedBy_iff.mpr
    ⟨hA.isHermitian.eigenvalues₀_antitone, hB.isHermitian.eigenvalues₀_antitone,
      hA.eigenvalues₀_nonneg, hB.eigenvalues₀_nonneg, fun k ↦ le_of_tendsto_of_tendsto
      (tendsto_finsetProd _ fun j _ ↦ by
        simpa only [Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hA.isHermitian j.isLt] using
          tendsto_eigenvalues₀Ext_of_tendsto hf (hfg.mono fun _ h ↦ h.posSemidef_left.isHermitian)
            hA.isHermitian j.1)
      (tendsto_finsetProd _ fun j _ ↦ by
        simpa only [Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hB.isHermitian j.isLt] using
          tendsto_eigenvalues₀Ext_of_tendsto hg (hfg.mono fun _ h ↦ h.posSemidef_right.isHermitian)
            hB.isHermitian j.1)
      (hfg.mono fun x hx ↦ le_of_eq_of_le (Finset.prod_congr rfl fun j _ ↦
          Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hx.posSemidef_left.isHermitian j.isLt)
        ((hx.prod_eigenvalues₀_le k).trans_eq (Finset.prod_congr rfl fun j _ ↦
          (Matrix.eigenvalues₀Ext_eq_eigenvalues₀ hx.posSemidef_right.isHermitian j.isLt).symm)))⟩⟩

private lemma lieTrotter_arith_harm_nhdsGT {m n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {γ : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {v : Fin n → Matrix (Fin m) (Fin m) ℂ}
    (hγ_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, (γ j s).PosDef)
    (hγ0 : ∀ j, γ j 0 = 1) (hγ_deriv : ∀ j, HasDerivAt (γ j) (v j) 0) :
    Tendsto (fun s ↦ (arithMean ω (fun j ↦ γ j s)) ^ (1 / s)) (𝓝[>] (0 : ℝ))
        (𝓝 (NormedSpace.exp (∑ j : Fin n, ω j • v j))) ∧
      Tendsto (fun s ↦ (harmMean ω (fun j ↦ γ j s)) ^ (1 / s)) (𝓝[>] (0 : ℝ))
        (𝓝 (NormedSpace.exp (∑ j : Fin n, ω j • v j))) := by
  have hgt_ne : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)
  have hv_sa (j : Fin n) : IsSelfAdjoint (v j) :=
    isSelfAdjoint_of_hasDerivAt_nhdsWithin (F := 𝓝[>] (0 : ℝ)) hgt_ne
      (hγ_pos.mono fun _ h ↦ isStrictlyPositive_iff_posDef_complex.mpr (h j))
      (hγ0 j) (hγ_deriv j)
  let γ' : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun j s ↦ if 0 < s then γ j s else NormedSpace.exp (s • v j)
  have hγ'_pos : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ j, IsStrictlyPositive (γ' j s) := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hγ_pos)
    refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
      ⟨δ, hδ, fun {s} hs_ball _ j ↦ ?_⟩)
    by_cases hs : 0 < s
    · simp only [γ', hs, ↓reduceIte]
      exact isStrictlyPositive_iff_posDef_complex.mpr (hball hs_ball hs j)
    · simp only [γ', hs, ↓reduceIte]
      exact isStrictlyPositive_exp ((IsSelfAdjoint.all s).smul (hv_sa j))
  have hγ'0 : ∀ j, γ' j 0 = 1 := fun j ↦ by simp [γ']
  have hγ'_deriv : ∀ j, HasDerivAt (γ' j) (v j) 0 := fun j ↦ by
    have h1 := hasDerivAt_iff_tendsto.mp (hγ_deriv j)
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • v j)) (v j) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (v j) (0 : ℝ)
    refine hasDerivAt_iff_tendsto.mpr (squeeze_zero (fun _ ↦ by positivity) (fun s ↦ ?_)
      (by simpa only [add_zero] using h1.add (hasDerivAt_iff_tendsto.mp hexp)))
    by_cases hs : 0 < s
    · simp only [γ', hs, ↓reduceIte, hγ'0 j, ← hγ0 j]; exact le_add_of_nonneg_right (by positivity)
    · have hexp0 : NormedSpace.exp ((0 : ℝ) • v j) = 1 := by simp
      simp only [γ', hs, ↓reduceIte, hγ'0 j, ← hexp0]; exact le_add_of_nonneg_left (by positivity)
  have heq : ∀ᶠ s in 𝓝[>] (0 : ℝ), (fun j ↦ γ' j s) = (fun j ↦ γ j s) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); ext j; simp [γ', hs]
  exact ⟨((lieTrotter_arithMean hω hγ'_pos hγ'0 hγ'_deriv).mono_left hgt_ne).congr'
      (heq.mono fun _ h ↦ by simp only [h]),
    ((lieTrotter_harmMean hω hγ'_pos hγ'0 hγ'_deriv).mono_left hgt_ne).congr'
      (heq.mono fun _ h ↦ by simp only [h])⟩

/-- Repaired Corollary (`main.tex:788-805`) on `𝓝[>] 0`: if
`\mathcal{H} \prec_{w\log} G \prec_{w\log} \mathcal{A}` on `\mathbb{P}_m^n` and
`G(γ(s))^{1/s} → L` as `s → 0⁺`, then `L.PosDef` and `L =_\lambda \exp(\sum_j w_j \gamma_j'(0))`. -/
theorem lieTrotter_weakLog_of_tendsto_nhdsGT {m n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {G : (Fin n → Matrix (Fin m) (Fin m) ℂ) → Matrix (Fin m) (Fin m) ℂ}
    (hG : ∀ a, (∀ j, (a j).PosDef) → Matrix.IsWeaklyLogMajorizedBy (harmMean ω a) (G a) ∧
      Matrix.IsWeaklyLogMajorizedBy (G a) (arithMean ω a))
    {γ : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {v : Fin n → Matrix (Fin m) (Fin m) ℂ}
    {L : Matrix (Fin m) (Fin m) ℂ}
    (hγ_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, (γ j s).PosDef)
    (hγ0 : ∀ j, γ j 0 = 1) (hγ_deriv : ∀ j, HasDerivAt (γ j) (v j) 0)
    (hL_tend : Tendsto (fun s ↦ (G (fun j ↦ γ j s)) ^ (1 / s)) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    L.PosDef ∧ entrywiseEigenvalueEq L (NormedSpace.exp (∑ j : Fin n, ω j • v j)) := by
  have hv_sa (j : Fin n) : IsSelfAdjoint (v j) :=
    isSelfAdjoint_of_hasDerivAt_nhdsWithin (F := 𝓝[>] (0 : ℝ))
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      (hγ_pos.mono fun _ h ↦ isStrictlyPositive_iff_posDef_complex.mpr (h j))
      (hγ0 j) (hγ_deriv j)
  let E : Matrix (Fin m) (Fin m) ℂ := NormedSpace.exp (∑ j : Fin n, ω j • v j)
  have hE_pd : E.PosDef := isStrictlyPositive_iff_posDef_complex.mp (isStrictlyPositive_exp (by
    rw [isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [star_smul, star_trivial, (hv_sa j).star_eq]))
  obtain ⟨hAr_tend, hHm_tend⟩ := lieTrotter_arith_harm_nhdsGT hω hγ_pos hγ0 hγ_deriv
  have hwlog_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Matrix.IsWeaklyLogMajorizedBy ((harmMean ω (fun j ↦ γ j s)) ^ (1 / s))
        ((G (fun j ↦ γ j s)) ^ (1 / s)) ∧
      Matrix.IsWeaklyLogMajorizedBy ((G (fun j ↦ γ j s)) ^ (1 / s))
        ((arithMean ω (fun j ↦ γ j s)) ^ (1 / s)) := by
    filter_upwards [self_mem_nhdsWithin, hγ_pos] with s (hs : 0 < s) hγs
    exact ⟨(hG _ hγs).1.rpow (one_div_pos.mpr hs), (hG _ hγs).2.rpow (one_div_pos.mpr hs)⟩
  have hL_psd : L.PosSemidef :=
    posSemidef_of_tendsto hL_tend (hwlog_ev.mono fun _ h ↦ h.1.posSemidef_right)
  have heq_eig : entrywiseEigenvalueEq L E :=
    entrywiseEigenvalueEq_of_isWeaklyLogMajorizedBy_antisymm
      (isWeaklyLogMajorizedBy_of_tendsto hL_tend hAr_tend hL_psd hE_pd.posSemidef
        (hwlog_ev.mono fun _ h ↦ h.2))
      (isWeaklyLogMajorizedBy_of_tendsto hHm_tend hL_tend hE_pd.posSemidef hL_psd
        (hwlog_ev.mono fun _ h ↦ h.1))
  have hL_pd : L.PosDef := by
    rcases (entrywiseEigenvalueEq_iff L E).mp heq_eig with ⟨hL_h, hE_h, heig⟩
    rw [hL_h.posDef_iff_eigenvalues_pos]; intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    rw [show i = e (e.symm i) from (e.apply_symm_apply i).symm,
      hL_h.eigenvalues_apply_equivOfCardEq, congrFun heig _, ← hE_h.eigenvalues_apply_equivOfCardEq]
    exact hE_pd.eigenvalues_pos _
  exact ⟨hL_pd, heq_eig⟩

/-- Repaired Corollary (`main.tex:788-805`) along `𝓝[≠] 0`: if the two-sided limit `L` of
`G(γ(s))^{1/s}` exists as `s → 0`, then `L.PosDef` and
`L =_\lambda \exp(\sum_j w_j \gamma_j'(0))`. -/
theorem lieTrotter_weakLog_of_tendsto {m n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {G : (Fin n → Matrix (Fin m) (Fin m) ℂ) → Matrix (Fin m) (Fin m) ℂ}
    (hG : ∀ a, (∀ j, (a j).PosDef) → Matrix.IsWeaklyLogMajorizedBy (harmMean ω a) (G a) ∧
      Matrix.IsWeaklyLogMajorizedBy (G a) (arithMean ω a))
    {γ : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {v : Fin n → Matrix (Fin m) (Fin m) ℂ}
    {L : Matrix (Fin m) (Fin m) ℂ}
    (hγ_pos : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ j, (γ j s).PosDef)
    (hγ0 : ∀ j, γ j 0 = 1) (hγ_deriv : ∀ j, HasDerivAt (γ j) (v j) 0)
    (hL_tend : Tendsto (fun s ↦ (G (fun j ↦ γ j s)) ^ (1 / s)) (𝓝[≠] (0 : ℝ)) (𝓝 L)) :
    L.PosDef ∧ entrywiseEigenvalueEq L (NormedSpace.exp (∑ j : Fin n, ω j • v j)) :=
  lieTrotter_weakLog_of_tendsto_nhdsGT hω hG
    (hγ_pos.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))) hγ0 hγ_deriv
    (hL_tend.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))

end RepairedWeakLogCorollary

end Papers.arxiv_2407_07438
