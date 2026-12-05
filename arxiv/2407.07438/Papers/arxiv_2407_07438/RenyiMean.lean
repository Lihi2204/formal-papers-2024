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
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.Rpow

/-!
# Rényi Power Mean, Determinantal Inequality, and Near-Order Bounds

Formalization of Section 5 of `arXiv:2407.07438v1`:
1. Contracting iteration `renyiStep` on `ThompsonPoint A`, existence and uniqueness of
   `renyiMean` (`\eqref{E:Renyi-power}`), monotonicity, and Banach iteration
   (`Remark \ref{R:Banach}`).
2. Properties (`Proposition \ref{P:Renyi}` (1)–(7)): commuting reduction to `quasiArithMean`,
   scaling, permutation, block replication, unitary congruence, inversion inequality, and operator
   norm bound `‖renyiMean t z ω a‖ ≤ ∑ j, ω j * ‖a j‖` for `0 ≤ t < z ≤ 1` (plus `1 / 2 ≤ t`).
3. Complex matrix determinant inequality `\eqref{E:log-det}` and equality characterization.
4. Near-order comparisons with `quasiArithMean (1 - t)` (`Theorem \ref{T:Renyi-Quasi}`) and
   `logEuclidMean` (`Remark` following `Theorem \ref{T:Renyi-Quasi}`).
5. Limit near-order relations as `p → 0⁻` and `p → 0⁺` (`Theorem \ref{T:Renyi-LE}`).

## Main declarations

* `renyiTerm`, `renyiTerm_def`, `renyiTerm_eq`, `renyiTerm_isStrictlyPositive`, `renyiTerm_mono`,
  `thompsonDist_renyiTerm_le`, `renyiStep`, `renyiStep_val`, `renyiStep_mono`,
  `renyiStep_contractingWith`, `renyiMean`, `renyiMean_isStrictlyPositive`,
  `renyiMean_eq_sum_renyiTerm`, `renyiMean_eq`, `renyiMean_eq_of_fixed`,
  `tendsto_iterate_renyiStep`, `renyiMean_const`.
* `renyiMean_of_commute`, `renyiMean_smul`, `renyiMean_perm`, `renyiMean_replicate`,
  `renyiMean_unitary_conj`, `ringInverse_renyiMean_le`, `norm_renyiMean_le`,
  `norm_renyiMean_le_of_half_le`.
* `prod_det_rpow_le_det_renyiMean`, `prod_det_rpow_eq_det_renyiMean_iff`.
* `renyiMean_le_sum_rpow`, `sum_rpow_le_renyiMean`,
  `nearOrder_renyiMean_rpow_quasiArithMean_of_le_one`,
  `quasiArithMean_nearOrder_renyiMean_rpow_of_one_le`,
  `logEuclidMean_nearOrder_renyiMean_rpow_of_one_le`.
* `nearOrder_renyiMean_limits`, `renyiMean_le_one_of_le_one`,
  `nearOrder_renyiMean_pos_limit_logEuclidMean`, `one_le_renyiMean_of_one_le`,
  `logEuclidMean_nearOrder_renyiMean_neg_limit`.

## Source correspondence (`main.tex`)

* `\eqref{E:Renyi-power}` & `Remark \ref{R:Banach}`: `renyiTerm`, `renyiStep`,
  `renyiStep_contractingWith`, `renyiMean`, `renyiMean_eq`, `renyiMean_eq_of_fixed`,
  `renyiStep_mono`, `tendsto_iterate_renyiStep`.
* `Proposition \ref{P:Renyi}` (1)–(7): `renyiMean_of_commute`, `renyiMean_smul`,
  `renyiMean_perm`, `renyiMean_replicate`, `renyiMean_unitary_conj`, `ringInverse_renyiMean_le`,
  `norm_renyiMean_le`, `norm_renyiMean_le_of_half_le`.
* `\eqref{E:log-det}`: `prod_det_rpow_le_det_renyiMean`, `prod_det_rpow_eq_det_renyiMean_iff`.
* `Theorem \ref{T:Renyi-Quasi}` & Remark: `renyiMean_le_sum_rpow`, `sum_rpow_le_renyiMean`,
  `nearOrder_renyiMean_rpow_quasiArithMean_of_le_one`,
  `quasiArithMean_nearOrder_renyiMean_rpow_of_one_le`,
  `logEuclidMean_nearOrder_renyiMean_rpow_of_one_le`.
* `Theorem \ref{T:Renyi-LE}`: `nearOrder_renyiMean_limits`, `renyiMean_le_one_of_le_one`,
  `nearOrder_renyiMean_pos_limit_logEuclidMean`, `one_le_renyiMean_of_one_le`,
  `logEuclidMean_nearOrder_renyiMean_neg_limit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_07438

open Filter Finset Ring Set Topology
open scoped CStarAlgebra NNReal

section RenyiFixedPoint

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Individual Rényi fixed-point summand
$Q_{t,z}(a, x) = \bigl(\mathrm{conjSqrt}(a^{(1 - t)/z})(x^{t/z})\bigr)^z$. -/
@[expose] noncomputable def renyiTerm (t z : ℝ) (a x : A) : A :=
  (CFC.conjSqrt (a ^ ((1 - t) / z)) (x ^ (t / z))) ^ z

/-- Definitional unfolding of `renyiTerm`. -/
theorem renyiTerm_def (t z : ℝ) (a x : A) :
    renyiTerm t z a x = (CFC.conjSqrt (a ^ ((1 - t) / z)) (x ^ (t / z))) ^ z := rfl

private lemma conj_rpow_isStrictlyPositive (t z : ℝ) {a x : A}
    (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) :
    IsStrictlyPositive (a ^ ((1 - t) / (2 * z)) * x ^ (t / z) * a ^ ((1 - t) / (2 * z))) := by
  have h := (CFC.isStrictlyPositive_conjSqrt_iff (a ^ ((1 - t) / z)) (x ^ (t / z))
    (ha.rpow a _)).mpr (hx.rpow x _)
  rwa [CFC.conjSqrt_apply, CFC.sqrt_eq_rpow, CFC.rpow_rpow a ((1 - t) / z) (1 / 2) ha,
    show (1 - t) / z * (1 / 2) = (1 - t) / (2 * z) by ring] at h

/-- Expanded conjugation identity for `renyiTerm` matching `\eqref{E:Renyi-power}`. -/
theorem renyiTerm_eq (t z : ℝ) {a : A} (ha : IsStrictlyPositive a) (x : A) :
    renyiTerm t z a x =
      (a ^ ((1 - t) / (2 * z)) * x ^ (t / z) * a ^ ((1 - t) / (2 * z))) ^ z := by
  rw [renyiTerm_def, CFC.conjSqrt_apply, CFC.sqrt_eq_rpow,
    CFC.rpow_rpow a ((1 - t) / z) (1 / 2) ha,
    show (1 - t) / z * (1 / 2) = (1 - t) / (2 * z) by ring]

/-- Strict positivity of `renyiTerm` for strictly positive arguments. -/
theorem renyiTerm_isStrictlyPositive (t z : ℝ) {a x : A}
    (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) :
    IsStrictlyPositive (renyiTerm t z a x) := by
  rw [renyiTerm_def]
  exact ((CFC.isStrictlyPositive_conjSqrt_iff (a ^ ((1 - t) / z)) (x ^ (t / z))
    (ha.rpow a _)).mpr (hx.rpow x _)).rpow _ z

/-- Monotonicity of `renyiTerm` in the second argument for `0 ≤ t < z ≤ 1`. -/
theorem renyiTerm_mono {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    (a : A) {x y : A} (hxy : x ≤ y) :
    renyiTerm t z a x ≤ renyiTerm t z a y := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  rw [renyiTerm_def, renyiTerm_def]
  exact CFC.rpow_le_rpow ⟨hz0.le, hz⟩ (CFC.conjSqrt_le_conjSqrt
    (CFC.rpow_le_rpow ⟨div_nonneg ht hz0.le, (div_le_one hz0).mpr htz.le⟩ hxy))

/-- Thompson-metric contraction bound for `renyiTerm` when `0 ≤ t < z ≤ 1`. -/
theorem thompsonDist_renyiTerm_le {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {a x y : A} (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x)
    (hy : IsStrictlyPositive y) :
    CStarAlgebra.thompsonDist (renyiTerm t z a x) (renyiTerm t z a y) ≤
      t * CStarAlgebra.thompsonDist x y := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  have htz_mem : t / z ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht hz0.le, (div_le_one hz0).mpr htz.le⟩
  let c : A := a ^ ((1 - t) / z)
  have hc : IsStrictlyPositive c := ha.rpow a _
  let u : A := CFC.conjSqrt c (x ^ (t / z))
  let v : A := CFC.conjSqrt c (y ^ (t / z))
  have hu : IsStrictlyPositive u :=
    (CFC.isStrictlyPositive_conjSqrt_iff c (x ^ (t / z)) hc).mpr (hx.rpow x _)
  have hv : IsStrictlyPositive v :=
    (CFC.isStrictlyPositive_conjSqrt_iff c (y ^ (t / z)) hc).mpr (hy.rpow y _)
  have h1 : CStarAlgebra.thompsonDist (u ^ z) (v ^ z) ≤ z * CStarAlgebra.thompsonDist u v :=
    thompsonDist_rpow_le hu hv ⟨hz0.le, hz⟩
  have hsqrt_sa : star (CFC.sqrt c) = CFC.sqrt c := (CFC.sqrt_nonneg (a := c)).isSelfAdjoint.star_eq
  have hconj : CStarAlgebra.thompsonDist u v =
      CStarAlgebra.thompsonDist (x ^ (t / z)) (y ^ (t / z)) := by
    dsimp only [u, v]
    rw [CFC.conjSqrt_apply, CFC.conjSqrt_apply]
    nth_rw 2 [← hsqrt_sa]
    nth_rw 4 [← hsqrt_sa]
    exact CStarAlgebra.thompsonDist_conj hc.isUnit_cfcSqrt (hx.rpow x _) (hy.rpow y _)
  calc CStarAlgebra.thompsonDist (renyiTerm t z a x) (renyiTerm t z a y)
      ≤ z * CStarAlgebra.thompsonDist u v := h1
    _ = z * CStarAlgebra.thompsonDist (x ^ (t / z)) (y ^ (t / z)) := by rw [hconj]
    _ ≤ z * ((t / z) * CStarAlgebra.thompsonDist x y) :=
        mul_le_mul_of_nonneg_left (thompsonDist_rpow_le hx hy htz_mem) hz0.le
    _ = t * CStarAlgebra.thompsonDist x y := by rw [← mul_assoc, mul_div_cancel₀ _ hz0.ne']

/-- Contracting Rényi iteration map $f(X) = \sum_{j=1}^n w_j Q_{t,z}(A_j, X)$ on
`ThompsonPoint A`. -/
@[expose] noncomputable def renyiStep (t z : ℝ) {n : ℕ} (ω : Fin n → ℝ) (hω : IsPosProbVec ω)
    (a : Fin n → A) (ha : ∀ j, IsStrictlyPositive (a j)) (x : ThompsonPoint A) :
    ThompsonPoint A :=
  ⟨∑ j, ω j • renyiTerm t z (a j) x.val,
    isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦
      renyiTerm_isStrictlyPositive t z (ha j) x.pos⟩

/-- Underlying algebra element of `renyiStep`. -/
@[simp, grind =]
theorem renyiStep_val (t z : ℝ) {n : ℕ} (ω : Fin n → ℝ) (hω : IsPosProbVec ω)
    (a : Fin n → A) (ha : ∀ j, IsStrictlyPositive (a j)) (x : ThompsonPoint A) :
    (renyiStep t z ω hω a ha x).val = ∑ j, ω j • renyiTerm t z (a j) x.val := rfl

/-- Loewner monotonicity of `renyiStep` for `0 ≤ t < z ≤ 1` (`Remark \ref{R:Banach}`). -/
theorem renyiStep_mono {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j))
    {x y : ThompsonPoint A} (hxy : x.val ≤ y.val) :
    (renyiStep t z ω hω a ha x).val ≤ (renyiStep t z ω hω a ha y).val := by
  rw [renyiStep_val, renyiStep_val]
  exact Finset.sum_le_sum fun j _ ↦
    smul_le_smul_of_nonneg_left (renyiTerm_mono ht htz hz (a j) hxy) (hω.nonneg j)

/-- Banach contraction of `renyiStep` on `ThompsonPoint A` with constant `t < 1`. -/
theorem renyiStep_contractingWith {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    ContractingWith (⟨t, ht⟩ : ℝ≥0) (renyiStep t z ω hω a ha) := by
  refine ⟨htz.trans_le hz, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  rw [ThompsonPoint.dist_eq, ThompsonPoint.dist_eq, renyiStep_val, renyiStep_val]
  exact thompsonDist_sum_le hω.pos hω.sum_eq_one
    (fun j ↦ renyiTerm_isStrictlyPositive t z (ha j) x.pos)
    (fun j ↦ renyiTerm_isStrictlyPositive t z (ha j) y.pos)
    (mul_nonneg ht (CStarAlgebra.thompsonDist_nonneg _ _))
    (fun j ↦ thompsonDist_renyiTerm_le ht htz hz (ha j) x.pos y.pos)

/-- The **Rényi power mean** $\mathcal{R}_{t,z}(\omega; \mathbb{A})$ for $0 \le t < z \le 1$,
defined as the unique strictly positive fixed point of `renyiStep` via the Banach fixed-point
theorem (`\eqref{E:Renyi-power}`, `0` off domain). -/
noncomputable def renyiMean (t z : ℝ) {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A) : A := by
  classical
  exact if h : 0 ≤ t ∧ t < z ∧ z ≤ 1 ∧ IsPosProbVec ω ∧ ∀ j, IsStrictlyPositive (a j) then
    ((renyiStep_contractingWith h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).fixedPoint
      (renyiStep t z ω h.2.2.2.1 a h.2.2.2.2)).val
  else 0

private lemma renyiMean_eq_fixedPoint_val {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    renyiMean t z ω a =
      ((renyiStep_contractingWith ht htz hz hω ha).fixedPoint
        (renyiStep t z ω hω a ha)).val := by
  classical
  dsimp only [renyiMean]
  rw [dite_eq_left]
  exact ⟨ht, htz, hz, hω, ha⟩

/-- Strict positivity of the Rényi power mean. -/
theorem renyiMean_isStrictlyPositive {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    IsStrictlyPositive (renyiMean t z ω a) := by
  rw [renyiMean_eq_fixedPoint_val ht htz hz hω ha]
  exact ((renyiStep_contractingWith ht htz hz hω ha).fixedPoint _).pos

/-- Fixed-point equation of `renyiMean` in terms of `renyiTerm`. -/
theorem renyiMean_eq_sum_renyiTerm {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    renyiMean t z ω a = ∑ j, ω j • renyiTerm t z (a j) (renyiMean t z ω a) := by
  have hfp := (renyiStep_contractingWith ht htz hz hω ha).fixedPoint_isFixedPt
  have hval := congrArg ThompsonPoint.val hfp.eq
  rw [renyiStep_val] at hval
  simpa only [← renyiMean_eq_fixedPoint_val ht htz hz hω ha] using hval.symm

/-- Defining fixed-point equation `\eqref{E:Renyi-power}` for the Rényi power mean. -/
theorem renyiMean_eq {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    renyiMean t z ω a =
      ∑ j, ω j • (a j ^ ((1 - t) / (2 * z)) * (renyiMean t z ω a) ^ (t / z) *
        a j ^ ((1 - t) / (2 * z))) ^ z := by
  nth_rw 1 [renyiMean_eq_sum_renyiTerm ht htz hz hω ha]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [renyiTerm_eq t z (ha j)]

private lemma renyiMean_eq_of_fixed_renyiTerm {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) {x : A} (hx : IsStrictlyPositive x)
    (hfix : x = ∑ j, ω j • renyiTerm t z (a j) x) :
    x = renyiMean t z ω a := by
  have hpt : Function.IsFixedPt (renyiStep t z ω hω a ha) ⟨x, hx⟩ :=
    ThompsonPoint.ext (by rw [renyiStep_val]; exact hfix.symm)
  rw [renyiMean_eq_fixedPoint_val ht htz hz hω ha]
  exact congrArg ThompsonPoint.val
    ((renyiStep_contractingWith ht htz hz hω ha).fixedPoint_unique hpt)

/-- Uniqueness of the strictly positive solution to `\eqref{E:Renyi-power}`. -/
theorem renyiMean_eq_of_fixed {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) {x : A} (hx : IsStrictlyPositive x)
    (hfix : x = ∑ j, ω j • (a j ^ ((1 - t) / (2 * z)) * x ^ (t / z) *
      a j ^ ((1 - t) / (2 * z))) ^ z) :
    x = renyiMean t z ω a := by
  refine renyiMean_eq_of_fixed_renyiTerm ht htz hz hω ha hx ?_
  nth_rw 1 [hfix]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [renyiTerm_eq t z (ha j)]

/-- Banach fixed-point convergence `Remark \ref{R:Banach}` in the norm topology: for any starting
point `z₀ : ThompsonPoint A`, `(renyiStep t z ω hω a ha)^[k] z₀ → renyiMean t z ω a` as
`k → ∞`. -/
theorem tendsto_iterate_renyiStep {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) (z₀ : ThompsonPoint A) :
    Tendsto (fun k : ℕ ↦ ((renyiStep t z ω hω a ha)^[k] z₀).val) atTop
      (𝓝 (renyiMean t z ω a)) := by
  have hc := renyiStep_contractingWith ht htz hz hω ha
  have hdist : Tendsto (fun k : ℕ ↦
      CStarAlgebra.thompsonDist ((renyiStep t z ω hω a ha)^[k] z₀).val
        (hc.fixedPoint (renyiStep t z ω hω a ha)).val) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hc.tendsto_iterate_fixedPoint z₀)
  have hnorm := (CStarAlgebra.tendsto_thompsonDist_zero_iff_tendsto_norm
    (fun k ↦ ((renyiStep t z ω hω a ha)^[k] z₀).pos)
    (hc.fixedPoint (renyiStep t z ω hω a ha)).pos).mp hdist
  simpa only [← renyiMean_eq_fixedPoint_val ht htz hz hω ha] using hnorm

/-- Idempotence of the Rényi power mean on constant tuples. -/
theorem renyiMean_const {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {x : A} (hx : IsStrictlyPositive x) :
    renyiMean t z ω (fun _ ↦ x) = x := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  symm
  refine renyiMean_eq_of_fixed_renyiTerm ht htz hz hω (fun _ ↦ hx) hx ?_
  have hterm : renyiTerm t z x x = x := by
    rw [renyiTerm_eq t z hx, ← CFC.rpow_add hx.isUnit, ← CFC.rpow_add hx.isUnit,
      show (1 - t) / (2 * z) + t / z + (1 - t) / (2 * z) = 1 / z by ring,
      CFC.rpow_rpow x (1 / z) z hx, one_div_mul_cancel hz0.ne', CFC.rpow_one x hx.nonneg]
  simp_rw [hterm, ← Finset.sum_smul, hω.sum_eq_one, one_smul]

end RenyiFixedPoint

section PropositionRenyi

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma commute_rpow_of_commute {u v : A} (hu : IsStrictlyPositive u)
    (hv : IsStrictlyPositive v) (huv : Commute u v) (p q : ℝ) :
    Commute (u ^ p) (v ^ q) := by
  have hcp : ContinuousOn (fun r : ℝ ↦ r ^ p) (spectrum ℝ u) :=
    ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hu.spectrum_pos hr).ne'
  have hcq : ContinuousOn (fun r : ℝ ↦ r ^ q) (spectrum ℝ v) :=
    ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hv.spectrum_pos hr).ne'
  rw [CFC.rpow_eq_cfc_real hu.nonneg, CFC.rpow_eq_cfc_real hv.nonneg]
  exact commute_cfc_of_commute hu.isSelfAdjoint hv.isSelfAdjoint huv _ _ hcp hcq

private lemma mul_rpow_of_commute {u v : A} (hu : IsStrictlyPositive u)
    (hv : IsStrictlyPositive v) (huv : Commute u v) (r : ℝ) :
    (u * v) ^ r = u ^ r * v ^ r := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hlog_comm : Commute (CFC.log u) (CFC.log v) := by
    have hcu : ContinuousOn Real.log (spectrum ℝ u) :=
      Real.continuousOn_log.mono fun x hx ↦ (hu.spectrum_pos hx).ne'
    have hcv : ContinuousOn Real.log (spectrum ℝ v) :=
      Real.continuousOn_log.mono fun x hx ↦ (hv.spectrum_pos hx).ne'
    exact commute_cfc_of_commute hu.isSelfAdjoint hv.isSelfAdjoint huv Real.log Real.log hcu hcv
  have huv_eq : u * v = NormedSpace.exp (CFC.log u + CFC.log v) := by
    rw [NormedSpace.exp_add_of_commute hlog_comm, CFC.exp_log u hu, CFC.exp_log v hv]
  have hsum_sa : IsSelfAdjoint (CFC.log u + CFC.log v) :=
    IsSelfAdjoint.log.add IsSelfAdjoint.log
  rw [huv_eq, rpow_exp hsum_sa r, smul_add,
    NormedSpace.exp_add_of_commute ((hlog_comm.smul_left r).smul_right r),
    ← rpow_exp IsSelfAdjoint.log r, ← rpow_exp IsSelfAdjoint.log r,
    CFC.exp_log u hu, CFC.exp_log v hv]

/-- `Proposition \ref{P:Renyi}` (1): when all `a j` pairwise commute, the Rényi power mean
reduces to the quasi-arithmetic mean `quasiArithMean (1 - t) ω a`. -/
theorem renyiMean_of_commute {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j))
    (hcomm : ∀ i j, Commute (a i) (a j)) :
    renyiMean t z ω a = quasiArithMean (1 - t) ω a := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  have h1t : 0 < 1 - t := by linarith
  let S : A := ∑ i, ω i • (a i) ^ (1 - t)
  have hS : IsStrictlyPositive S :=
    isStrictlyPositive_sum hω.pos hω.sum_eq_one fun i ↦ (ha i).rpow _ (1 - t)
  let X : A := quasiArithMean (1 - t) ω a
  have hX : IsStrictlyPositive X := isStrictlyPositive_quasiArithMean (1 - t) hω ha
  have hSa_comm (j : Fin n) : Commute S (a j) :=
    Commute.sum_left Finset.univ (fun i ↦ ω i • (a i) ^ (1 - t)) (a j) fun i _ ↦ by
      have hc := commute_rpow_of_commute (ha i) (ha j) (hcomm i j) (1 - t) 1
      rw [CFC.rpow_one (a j) (ha j).nonneg] at hc
      exact hc.smul_left (ω i)
  have hXa_comm (j : Fin n) : Commute X (a j) := by
    have hc := commute_rpow_of_commute hS (ha j) (hSa_comm j) (1 / (1 - t)) 1
    rwa [CFC.rpow_one (a j) (ha j).nonneg] at hc
  have hterm (j : Fin n) : renyiTerm t z (a j) X = (a j) ^ (1 - t) * X ^ t := by
    have hca : Commute ((a j) ^ ((1 - t) / (2 * z))) (X ^ (t / z)) :=
      commute_rpow_of_commute (ha j) hX (hXa_comm j).symm _ _
    have hcb : Commute ((a j) ^ ((1 - t) / z)) (X ^ (t / z)) :=
      commute_rpow_of_commute (ha j) hX (hXa_comm j).symm _ _
    rw [renyiTerm_eq t z (ha j), hca.eq, mul_assoc, ← CFC.rpow_add (ha j).isUnit,
      show (1 - t) / (2 * z) + (1 - t) / (2 * z) = (1 - t) / z by ring,
      hcb.symm.eq, mul_rpow_of_commute ((ha j).rpow _ _) (hX.rpow _ _) hcb z,
      CFC.rpow_rpow (a j) ((1 - t) / z) z (ha j),
      CFC.rpow_rpow X (t / z) z hX, div_mul_cancel₀ _ hz0.ne', div_mul_cancel₀ _ hz0.ne']
  symm
  refine renyiMean_eq_of_fixed_renyiTerm ht htz hz hω ha hX ?_
  calc X = S ^ (1 / (1 - t)) := rfl
    _ = S ^ ((1 : ℝ) + 1 / (1 - t) * t) := by
        congr 1; field_simp [h1t.ne']; ring
    _ = S * X ^ t := by
        rw [CFC.rpow_add hS.isUnit, CFC.rpow_one S hS.nonneg,
          ← CFC.rpow_rpow S (1 / (1 - t)) t hS]
        rfl
    _ = ∑ j, ω j • ((a j) ^ (1 - t) * X ^ t) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc]
    _ = ∑ j, ω j • renyiTerm t z (a j) X := Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]

/-- `Proposition \ref{P:Renyi}` (2): positive scaling homogeneity. -/
theorem renyiMean_smul {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {c : ℝ} (hc : 0 < c)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    renyiMean t z ω (fun j ↦ c • a j) = c • renyiMean t z ω a := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  let X : A := renyiMean t z ω a
  have hX : IsStrictlyPositive X := renyiMean_isStrictlyPositive ht htz hz hω ha
  have hca (j : Fin n) : IsStrictlyPositive (c • a j) := (ha j).smul hc
  symm
  refine renyiMean_eq_of_fixed ht htz hz hω hca (hX.smul hc) ?_
  have hterm (j : Fin n) :
      ((c • a j) ^ ((1 - t) / (2 * z)) * (c • X) ^ (t / z) *
          (c • a j) ^ ((1 - t) / (2 * z))) ^ z =
        c • renyiTerm t z (a j) X := by
    let B : A := a j ^ ((1 - t) / (2 * z)) * X ^ (t / z) * a j ^ ((1 - t) / (2 * z))
    have hc_prod :
        c ^ ((1 - t) / (2 * z)) * (c ^ (t / z) * c ^ ((1 - t) / (2 * z))) = c ^ (1 / z) := by
      rw [← Real.rpow_add hc, ← Real.rpow_add hc]; congr 1; ring
    rw [CStarAlgebra.smul_rpow_of_isStrictlyPositive hc (ha j) ((1 - t) / (2 * z)),
      CStarAlgebra.smul_rpow_of_isStrictlyPositive hc hX (t / z)]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hc_prod, CStarAlgebra.smul_rpow_of_isStrictlyPositive (Real.rpow_pos_of_pos hc (1 / z))
        (conj_rpow_isStrictlyPositive t z (ha j) hX) z,
      ← Real.rpow_mul hc.le, one_div_mul_cancel hz0.ne', Real.rpow_one, ← renyiTerm_eq t z (ha j) X]
  calc c • X = c • ∑ j, ω j • renyiTerm t z (a j) X :=
        congrArg (c • ·) (renyiMean_eq_sum_renyiTerm ht htz hz hω ha)
    _ = ∑ j, ω j • (c • renyiTerm t z (a j) X) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm]
    _ = _ := Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]

/-- `Proposition \ref{P:Renyi}` (3): permutation invariance. -/
theorem renyiMean_perm {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) (σ : Equiv.Perm (Fin n)) :
    renyiMean t z (fun j ↦ ω (σ j)) (fun j ↦ a (σ j)) = renyiMean t z ω a := by
  symm
  refine renyiMean_eq_of_fixed_renyiTerm ht htz hz (hω.perm σ) (fun j ↦ ha (σ j))
    (renyiMean_isStrictlyPositive ht htz hz hω ha) ?_
  rw [Equiv.sum_comp σ (fun j ↦ ω j • renyiTerm t z (a j) (renyiMean t z ω a))]
  exact renyiMean_eq_sum_renyiTerm ht htz hz hω ha

/-- `Proposition \ref{P:Renyi}` (4): block-replication invariance. -/
theorem renyiMean_replicate {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n k : ℕ} (hk : 0 < k) {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    renyiMean t z (replicateProbVec k ω) (replicateTuple k a) = renyiMean t z ω a := by
  let X : A := renyiMean t z ω a
  symm
  refine renyiMean_eq_of_fixed_renyiTerm ht htz hz (hω.replicate hk)
    (fun p ↦ ha (finProdFinEquiv.symm p).2) (renyiMean_isStrictlyPositive ht htz hz hω ha) ?_
  have hrep := arithMean_replicate hk ω (fun j ↦ renyiTerm t z (a j) X)
  rw [arithMean_def, arithMean_def] at hrep
  change X = ∑ p : Fin (k * n),
    replicateProbVec k ω p • replicateTuple k (fun j ↦ renyiTerm t z (a j) X) p
  rw [hrep]
  exact renyiMean_eq_sum_renyiTerm ht htz hz hω ha

/-- `Proposition \ref{P:Renyi}` (5): unitary congruence invariance. -/
theorem renyiMean_unitary_conj {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω) {u : A} (hu : u ∈ unitary A)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    renyiMean t z ω (fun j ↦ u * a j * star u) = u * renyiMean t z ω a * star u := by
  let X : A := renyiMean t z ω a
  have hX : IsStrictlyPositive X := renyiMean_isStrictlyPositive ht htz hz hω ha
  have hu_unit : IsUnit u := isUnit_of_mem_unitary hu
  have hsu : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  symm
  refine renyiMean_eq_of_fixed ht htz hz hω
    (fun j ↦ isStrictlyPositive_conj_of_isUnit hu_unit (ha j))
    (isStrictlyPositive_conj_of_isUnit hu_unit hX) ?_
  have hterm (j : Fin n) :
      ((u * a j * star u) ^ ((1 - t) / (2 * z)) * (u * X * star u) ^ (t / z) *
          (u * a j * star u) ^ ((1 - t) / (2 * z))) ^ z =
        u * renyiTerm t z (a j) X * star u := by
    let B : A := a j ^ ((1 - t) / (2 * z)) * X ^ (t / z) * a j ^ ((1 - t) / (2 * z))
    rw [rpow_unitary_conj hu (ha j) ((1 - t) / (2 * z)), rpow_unitary_conj hu hX (t / z)]
    have hinner :
        (u * a j ^ ((1 - t) / (2 * z)) * star u) * (u * X ^ (t / z) * star u) *
            (u * a j ^ ((1 - t) / (2 * z)) * star u) =
          u * B * star u := by
      simp only [B, mul_assoc]
      rw [← mul_assoc (star u) u, hsu, one_mul, ← mul_assoc (star u) u, hsu, one_mul]
    rw [hinner, rpow_unitary_conj hu (conj_rpow_isStrictlyPositive t z (ha j) hX) z,
      ← renyiTerm_eq t z (ha j) X]
  have hsum := arithMean_unitary_conj ω (u := u) (fun j ↦ renyiTerm t z (a j) X)
  rw [arithMean_def, arithMean_def, ← renyiMean_eq_sum_renyiTerm ht htz hz hω ha] at hsum
  calc u * X * star u = ∑ j, ω j • (u * renyiTerm t z (a j) X * star u) := hsum.symm
    _ = _ := Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]

private lemma ringInverse_renyiTerm_eq (t z : ℝ) {a x : A}
    (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) :
    renyiTerm t z a⁻¹ʳ x⁻¹ʳ = (renyiTerm t z a x)⁻¹ʳ := by
  have hinv_rpow {y : A} (hy : IsStrictlyPositive y) (r : ℝ) : (y⁻¹ʳ) ^ r = (y ^ r)⁻¹ʳ := by
    rw [CFC.inverse_eq_rpow_neg_one hy, CFC.rpow_rpow y (-1) r hy,
      CFC.inverse_rpow y r hy, neg_one_mul]
  let p : A := a ^ ((1 - t) / (2 * z))
  let q : A := x ^ (t / z)
  have hp : IsStrictlyPositive p := ha.rpow a _
  have hq : IsStrictlyPositive q := hx.rpow x _
  have hpq : IsStrictlyPositive (p * q * p) := by
    nth_rw 2 [← hp.isSelfAdjoint.star_eq]
    exact isStrictlyPositive_conj_of_isUnit hp.isUnit hq
  have hpqp_inv : p⁻¹ʳ * q⁻¹ʳ * p⁻¹ʳ = (p * q * p)⁻¹ʳ := by
    symm
    refine ringInverse_eq_of_mul_eq_one hpq.isUnit ?_
    calc (p * q * p) * (p⁻¹ʳ * q⁻¹ʳ * p⁻¹ʳ)
        = p * (q * ((p * p⁻¹ʳ) * q⁻¹ʳ)) * p⁻¹ʳ := by simp only [mul_assoc]
      _ = 1 := by
          rw [Ring.mul_inverse_cancel p hp.isUnit, one_mul,
            Ring.mul_inverse_cancel q hq.isUnit, mul_one, Ring.mul_inverse_cancel p hp.isUnit]
  rw [renyiTerm_eq t z ha.ringInverse x⁻¹ʳ, renyiTerm_eq t z ha x,
    hinv_rpow ha ((1 - t) / (2 * z)), hinv_rpow hx (t / z)]
  change (p⁻¹ʳ * q⁻¹ʳ * p⁻¹ʳ) ^ z = ((p * q * p) ^ z)⁻¹ʳ
  rw [hpqp_inv, hinv_rpow hpq z]

/-- `Proposition \ref{P:Renyi}` (6): inversion inequality
`(renyiMean t z ω a)⁻¹ʳ ≤ renyiMean t z ω (fun j ↦ (a j)⁻¹ʳ)`. -/
theorem ringInverse_renyiMean_le {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    (renyiMean t z ω a)⁻¹ʳ ≤ renyiMean t z ω (fun j ↦ (a j)⁻¹ʳ) := by
  have ha_inv : ∀ j, IsStrictlyPositive (a j)⁻¹ʳ := fun j ↦ (ha j).ringInverse
  let Y : A := renyiMean t z ω (fun j ↦ (a j)⁻¹ʳ)
  have hY : IsStrictlyPositive Y := renyiMean_isStrictlyPositive ht htz hz hω ha_inv
  let X : A := Y⁻¹ʳ
  have hX : IsStrictlyPositive X := hY.ringInverse
  have hY_eq : Y = ∑ j, ω j • (renyiTerm t z (a j) X)⁻¹ʳ := by
    have heq := renyiMean_eq_sum_renyiTerm ht htz hz hω ha_inv
    change Y = ∑ j, ω j • renyiTerm t z (a j)⁻¹ʳ Y at heq
    rw [heq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Y = X⁻¹ʳ from (Ring.inverse_inverse hY.isUnit).symm,
      ringInverse_renyiTerm_eq t z (ha j) hX]
  have hX_harm : X = harmMean ω (fun j ↦ renyiTerm t z (a j) X) := by
    rw [harmMean_def, ← hY_eq]
  have hX_le_step : X ≤ (renyiStep t z ω hω a ha ⟨X, hX⟩).val := by
    nth_rw 1 [hX_harm]
    rw [renyiStep_val, ← arithMean_def]
    exact harmMean_le_arithMean hω fun j ↦ renyiTerm_isStrictlyPositive t z (ha j) hX
  have hiter_le : ∀ k : ℕ, X ≤ ((renyiStep t z ω hω a ha)^[k] ⟨X, hX⟩).val := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hX_le_step.trans (renyiStep_mono ht htz hz hω ha ih)
  have hX_le_R : X ≤ renyiMean t z ω a :=
    ge_of_tendsto (tendsto_iterate_renyiStep ht htz hz hω ha ⟨X, hX⟩)
      (Eventually.of_forall hiter_le)
  have hR := renyiMean_isStrictlyPositive ht htz hz hω ha
  simpa only [X, Ring.inverse_inverse hY.isUnit] using
    (ringInverse_le_ringInverse_iff hR hX).mpr hX_le_R

/-- Generalized operator-norm convexity bound (`0 ≤ t < z ≤ 1`):
`‖renyiMean t z ω a‖ ≤ ∑ j, ω j * ‖a j‖`. -/
theorem norm_renyiMean_le {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    ‖renyiMean t z ω a‖ ≤ ∑ j, ω j * ‖a j‖ := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · simp [Subsingleton.elim (renyiMean t z ω a) 0, Subsingleton.elim (a _) 0]
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  have h1t : 0 < 1 - t := by linarith
  let X : A := renyiMean t z ω a
  have hX : IsStrictlyPositive X := renyiMean_isStrictlyPositive ht htz hz hω ha
  by_cases hX0 : ‖X‖ = 0
  · rw [hX0]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hω.nonneg j) (norm_nonneg _)
  have hX_pos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX0)
  have hterm_norm (j : Fin n) :
      ‖renyiTerm t z (a j) X‖ ≤ ‖a j‖ ^ (1 - t) * ‖X‖ ^ t := by
    let u : A := a j ^ ((1 - t) / (2 * z))
    let v : A := X ^ (t / (2 * z))
    have hconj_nn : 0 ≤ u * X ^ (t / z) * u := (conj_rpow_isStrictlyPositive t z (ha j) hX).nonneg
    have hmul_star : u * X ^ (t / z) * u = (u * v) * star (u * v) := by
      rw [star_mul, (hX.rpow _ _).isSelfAdjoint.star_eq, ((ha j).rpow _ _).isSelfAdjoint.star_eq]
      calc u * X ^ (t / z) * u
          = u * (v * v) * u := by
            rw [← CFC.rpow_add hX.isUnit, show t / (2 * z) + t / (2 * z) = t / z by ring]
        _ = (u * v) * (v * u) := by simp only [mul_assoc]
    have hnorm_u : ‖u‖ = ‖a j‖ ^ ((1 - t) / (2 * z)) :=
      CFC.norm_rpow (a j) (div_pos h1t (by positivity)) (ha j).nonneg
    have hnorm_v : ‖v‖ = ‖X‖ ^ (t / (2 * z)) := by
      rcases eq_or_lt_of_le ht with rfl | ht0
      · simp [v, CFC.rpow_zero X hX.nonneg]
      · exact CFC.norm_rpow X (div_pos ht0 (by positivity)) hX.nonneg
    have hM_norm : ‖u * X ^ (t / z) * u‖ ≤ ‖a j‖ ^ ((1 - t) / z) * ‖X‖ ^ (t / z) := by
      rw [hmul_star, CStarRing.norm_self_mul_star, ← sq]
      calc ‖u * v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le u v) 2
        _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
        _ = ‖a j‖ ^ ((1 - t) / z) * ‖X‖ ^ (t / z) := by
            rw [hnorm_u, hnorm_v, ← Real.rpow_natCast (‖a j‖ ^ _),
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast (‖X‖ ^ _),
              ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
              show (1 - t) / (2 * z) * 2 = (1 - t) / z by ring,
              show t / (2 * z) * 2 = t / z by ring]
    rw [renyiTerm_eq t z (ha j), CFC.norm_rpow _ hz0 hconj_nn]
    calc ‖u * X ^ (t / z) * u‖ ^ z
        ≤ (‖a j‖ ^ ((1 - t) / z) * ‖X‖ ^ (t / z)) ^ z :=
          Real.rpow_le_rpow (norm_nonneg _) hM_norm hz0.le
      _ = ‖a j‖ ^ (1 - t) * ‖X‖ ^ t := by
          rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
            div_mul_cancel₀ _ hz0.ne', div_mul_cancel₀ _ hz0.ne']
  have hsum_X : ‖X‖ ≤ (∑ j, ω j * ‖a j‖ ^ (1 - t)) * ‖X‖ ^ t := by
    have hX_eq : X = ∑ j, ω j • renyiTerm t z (a j) X :=
      renyiMean_eq_sum_renyiTerm ht htz hz hω ha
    calc ‖X‖ = ‖∑ j, ω j • renyiTerm t z (a j) X‖ := by rw [← hX_eq]
      _ ≤ ∑ j, ‖ω j • renyiTerm t z (a j) X‖ := norm_sum_le _ _
      _ = ∑ j, ω j * ‖renyiTerm t z (a j) X‖ := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hω.nonneg j)]
      _ ≤ ∑ j, ω j * (‖a j‖ ^ (1 - t) * ‖X‖ ^ t) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hterm_norm j) (hω.nonneg j)
      _ = (∑ j, ω j * ‖a j‖ ^ (1 - t)) * ‖X‖ ^ t := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  let S : ℝ := ∑ j, ω j * ‖a j‖
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hω.nonneg j) (norm_nonneg _)
  have hjensen : ∑ j, ω j * ‖a j‖ ^ (1 - t) ≤ S ^ (1 - t) := by
    simpa only [smul_eq_mul] using
      (Real.concaveOn_rpow h1t.le (by linarith)).le_map_sum
        (fun j _ ↦ hω.nonneg j) hω.sum_eq_one (fun j _ ↦ norm_nonneg (a j))
  have hpow : ‖X‖ ^ (1 - t) * ‖X‖ ^ t ≤ S ^ (1 - t) * ‖X‖ ^ t := by
    calc ‖X‖ ^ (1 - t) * ‖X‖ ^ t
        = ‖X‖ := by rw [← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ S ^ (1 - t) * ‖X‖ ^ t :=
          hsum_X.trans (mul_le_mul_of_nonneg_right hjensen (Real.rpow_nonneg (norm_nonneg X) t))
  exact (Real.rpow_le_rpow_iff (norm_nonneg X) hS_nn h1t).mp
    (le_of_mul_le_mul_right hpow (Real.rpow_pos_of_pos hX_pos t))

/-- `Proposition \ref{P:Renyi}` (7): operator-norm bound
`‖renyiMean t z ω a‖ ≤ ∑ j, ω j * ‖a j‖` for `1 / 2 ≤ t < z ≤ 1`. -/
theorem norm_renyiMean_le_of_half_le {t z : ℝ} (ht : 1 / 2 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) :
    ‖renyiMean t z ω a‖ ≤ ∑ j, ω j * ‖a j‖ :=
  norm_renyiMean_le (by linarith) htz hz hω ha

end PropositionRenyi

section DeterminantInequality

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

private lemma det_re_pos_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    0 < A.det.re := by
  have hdet : A.det = ∏ i, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) :=
    hA.isHermitian.det_eq_prod_eigenvalues
  have hre : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hdet, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hre]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

private lemma det_re_rpow_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (s : ℝ) :
    (A ^ s).det = algebraMap ℝ ℂ (A.det.re ^ s) := by
  simpa only [RCLike.re_to_complex] using hA.posSemidef.det_rpow s

private lemma log_det_re_renyiTerm {m : ℕ} {t z : ℝ} (ht : 0 ≤ t) (htz : t < z)
    {a X : Matrix (Fin m) (Fin m) ℂ} (ha : a.PosDef) (hX : X.PosDef) :
    Real.log (renyiTerm t z a X).det.re =
      (1 - t) * Real.log a.det.re + t * Real.log X.det.re := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  have ha_sp := isStrictlyPositive_iff_posDef_complex.mpr ha
  have hX_sp := isStrictlyPositive_iff_posDef_complex.mpr hX
  have ha_pos : 0 < a.det.re := det_re_pos_of_posDef ha
  have hX_pos : 0 < X.det.re := det_re_pos_of_posDef hX
  let B : Matrix (Fin m) (Fin m) ℂ :=
    a ^ ((1 - t) / (2 * z)) * X ^ (t / z) * a ^ ((1 - t) / (2 * z))
  have hB_pd : B.PosDef :=
    isStrictlyPositive_iff_posDef_complex.mp (conj_rpow_isStrictlyPositive t z ha_sp hX_sp)
  have hB_det : B.det =
      algebraMap ℝ ℂ (a.det.re ^ ((1 - t) / z) * X.det.re ^ (t / z)) := by
    have hdet : B.det = (a ^ ((1 - t) / (2 * z))).det * (X ^ (t / z)).det *
        (a ^ ((1 - t) / (2 * z))).det := by
      simp only [B, Matrix.det_mul]
    rw [hdet, det_re_rpow_of_posDef ha ((1 - t) / (2 * z)), det_re_rpow_of_posDef hX (t / z),
      ← map_mul, ← map_mul, mul_right_comm, ← Real.rpow_add ha_pos,
      show (1 - t) / (2 * z) + (1 - t) / (2 * z) = (1 - t) / z by ring]
  have hterm_det : (renyiTerm t z a X).det.re = a.det.re ^ (1 - t) * X.det.re ^ t := by
    rw [renyiTerm_eq t z ha_sp]
    change (B ^ z).det.re = _
    rw [det_re_rpow_of_posDef hB_pd z, hB_det]
    simp only [← RCLike.re_to_complex, RCLike.ofReal_re]
    simp only [RCLike.re_to_complex]
    rw [Real.mul_rpow (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hX_pos.le _),
      ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hX_pos.le,
      div_mul_cancel₀ _ hz0.ne', div_mul_cancel₀ _ hz0.ne']
  rw [hterm_det, Real.log_mul (Real.rpow_pos_of_pos ha_pos _).ne'
    (Real.rpow_pos_of_pos hX_pos _).ne', Real.log_rpow ha_pos, Real.log_rpow hX_pos]

private lemma sum_log_det_re_renyiTerm {m n : ℕ} {t z : ℝ} (ht : 0 ≤ t) (htz : t < z)
    {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).PosDef)
    {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.PosDef) :
    ∑ j, ω j * Real.log (renyiTerm t z (a j) X).det.re =
      (1 - t) * (∑ j, ω j * Real.log (a j).det.re) + t * Real.log X.det.re := by
  simp_rw [log_det_re_renyiTerm ht htz (ha _) hX, mul_add, Finset.sum_add_distrib,
    mul_left_comm (ω _) (1 - t), mul_left_comm (ω _) t, ← Finset.mul_sum,
    ← Finset.sum_mul, hω.sum_eq_one, one_mul]

/-- Determinant inequality `\eqref{E:log-det}` (`main.tex:650`) for complex positive definite
matrices: $\prod_{j=1}^n (\det A_j)^{w_j} \le \det \mathcal{R}_{t,z}(\omega; \mathbb{A})$. -/
theorem prod_det_rpow_le_det_renyiMean {m n : ℕ} {t z : ℝ}
    (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).PosDef) :
    ∏ j, (a j).det.re ^ ω j ≤ (renyiMean t z ω a).det.re := by
  have h1t : 0 < 1 - t := by linarith
  have ha_sp : ∀ j, IsStrictlyPositive (a j) := fun j ↦
    isStrictlyPositive_iff_posDef_complex.mpr (ha j)
  let X : Matrix (Fin m) (Fin m) ℂ := renyiMean t z ω a
  have hX_sp : IsStrictlyPositive X := renyiMean_isStrictlyPositive ht htz hz hω ha_sp
  have hX_pd : X.PosDef := isStrictlyPositive_iff_posDef_complex.mp hX_sp
  have hM_pd : ∀ j, (renyiTerm t z (a j) X).PosDef := fun j ↦
    isStrictlyPositive_iff_posDef_complex.mp (renyiTerm_isStrictlyPositive t z (ha_sp j) hX_sp)
  have hjen := sum_smul_log_det_re_le hω hM_pd
  rw [← renyiMean_eq_sum_renyiTerm ht htz hz hω ha_sp,
    sum_log_det_re_renyiTerm ht htz hω ha hX_pd] at hjen
  have hlog_le : ∑ j, ω j * Real.log (a j).det.re ≤ Real.log X.det.re := by nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_sum, Real.exp_log (det_re_pos_of_posDef hX_pd)] at hexp
  refine (le_of_eq ?_).trans hexp
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Real.rpow_def_of_pos (det_re_pos_of_posDef (ha j)), mul_comm]

/-- Equality characterization in `\eqref{E:log-det}` (`main.tex:659`):
$\prod_{j=1}^n (\det A_j)^{w_j} = \det \mathcal{R}_{t,z}(\omega; \mathbb{A})$ if and only if
$A_1 = \cdots = A_n$. -/
theorem prod_det_rpow_eq_det_renyiMean_iff {m n : ℕ} {t z : ℝ}
    (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → Matrix (Fin m) (Fin m) ℂ} (ha : ∀ j, (a j).PosDef) :
    ∏ j, (a j).det.re ^ ω j = (renyiMean t z ω a).det.re ↔ ∀ i j, a i = a j := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  have h1t : 0 < 1 - t := by linarith
  have ha_sp : ∀ j, IsStrictlyPositive (a j) := fun j ↦
    isStrictlyPositive_iff_posDef_complex.mpr (ha j)
  let X : Matrix (Fin m) (Fin m) ℂ := renyiMean t z ω a
  have hX_sp : IsStrictlyPositive X := renyiMean_isStrictlyPositive ht htz hz hω ha_sp
  have hX_pd : X.PosDef := isStrictlyPositive_iff_posDef_complex.mp hX_sp
  have hM_pd : ∀ j, (renyiTerm t z (a j) X).PosDef := fun j ↦
    isStrictlyPositive_iff_posDef_complex.mp (renyiTerm_isStrictlyPositive t z (ha_sp j) hX_sp)
  constructor
  · intro heq
    have hlog_eq : ∑ j, ω j * Real.log (a j).det.re = Real.log X.det.re := by
      have hl := congrArg Real.log heq
      rw [Real.log_prod fun j _ ↦ (Real.rpow_pos_of_pos (det_re_pos_of_posDef (ha j)) _).ne']
        at hl
      calc ∑ j, ω j * Real.log (a j).det.re
          = ∑ j, Real.log ((a j).det.re ^ ω j) := Finset.sum_congr rfl fun j _ ↦ by
              rw [Real.log_rpow (det_re_pos_of_posDef (ha j)), mul_comm]
        _ = Real.log X.det.re := hl
    have hjen_eq : ∑ j, ω j * Real.log (renyiTerm t z (a j) X).det.re =
        Real.log (∑ j, ω j • renyiTerm t z (a j) X).det.re := by
      rw [← renyiMean_eq_sum_renyiTerm ht htz hz hω ha_sp,
        sum_log_det_re_renyiTerm ht htz hω ha hX_pd, hlog_eq]
      ring
    have hall_M := all_eq_of_sum_smul_log_det_re_eq hω hM_pd hjen_eq
    intro i j
    let B (k : Fin n) : Matrix (Fin m) (Fin m) ℂ :=
      a k ^ ((1 - t) / (2 * z)) * X ^ (t / z) * a k ^ ((1 - t) / (2 * z))
    have hB_sp (k : Fin n) : IsStrictlyPositive (B k) :=
      conj_rpow_isStrictlyPositive t z (ha_sp k) hX_sp
    have hM_eq : renyiTerm t z (a i) X = renyiTerm t z (a j) X := hall_M i j
    rw [renyiTerm_eq t z (ha_sp i), renyiTerm_eq t z (ha_sp j)] at hM_eq
    have hB_eq : B i = B j := by
      have hpow := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M ^ z⁻¹) hM_eq
      change (B i ^ z) ^ z⁻¹ = (B j ^ z) ^ z⁻¹ at hpow
      rwa [CFC.rpow_rpow_inv (B i) z hz0.ne' (hB_sp i),
        CFC.rpow_rpow_inv (B j) z hz0.ne' (hB_sp j)] at hpow
    have hrefl (k : Fin n) :
        CStarAlgebra.thompsonReflect (a k ^ ((1 - t) / (2 * z))) (X ^ (-(t / z))) = B k := by
      rw [CStarAlgebra.thompsonReflect_def, CFC.inverse_rpow X (-(t / z)) hX_sp, neg_neg]
    have hci : a i ^ ((1 - t) / (2 * z)) =
        CStarAlgebra.geomMean (X ^ (-(t / z))) (B i) :=
      (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean (hX_sp.rpow _ _) (hB_sp i)
        ((ha_sp i).rpow _ _)).mp (hrefl i)
    have hcj : a j ^ ((1 - t) / (2 * z)) =
        CStarAlgebra.geomMean (X ^ (-(t / z))) (B i) :=
      (CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean (hX_sp.rpow _ _) (hB_sp i)
        ((ha_sp j).rpow _ _)).mp ((hrefl j).trans hB_eq.symm)
    have hne : (1 - t) / (2 * z) ≠ 0 := by positivity
    have hfinal := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M ^ ((1 - t) / (2 * z))⁻¹)
      (hci.trans hcj.symm)
    rwa [CFC.rpow_rpow_inv (a i) _ hne (ha_sp i),
      CFC.rpow_rpow_inv (a j) _ hne (ha_sp j)] at hfinal
  · intro hall
    obtain ⟨j₀⟩ := hω.nonempty
    have hX_val : X = a j₀ := by
      dsimp only [X]
      rw [show a = fun _ ↦ a j₀ from funext fun j ↦ hall j j₀]
      exact renyiMean_const ht htz hz hω (ha_sp j₀)
    have hdet_eq (j : Fin n) : (a j).det.re ^ ω j = X.det.re ^ ω j := by rw [hall j j₀, hX_val]
    calc ∏ j, (a j).det.re ^ ω j
        = ∏ j, X.det.re ^ ω j := Finset.prod_congr rfl fun j _ ↦ hdet_eq j
      _ = Real.exp (∑ j, ω j * Real.log X.det.re) := by
          rw [Real.exp_sum]
          exact Finset.prod_congr rfl fun j _ ↦ by
            rw [Real.rpow_def_of_pos (det_re_pos_of_posDef hX_pd), mul_comm]
      _ = X.det.re := by
          rw [← Finset.sum_mul, hω.sum_eq_one, one_mul, Real.exp_log (det_re_pos_of_posDef hX_pd)]

end DeterminantInequality

section TheoremRenyiQuasi

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `\eqref{E:Renyi-Quasi}` (`main.tex:673`): when `renyiMean t z ω a ≤ 1`,
`renyiMean t z ω a ≤ ∑ j, ω j • (a j) ^ (1 - t)`. -/
theorem renyiMean_le_sum_rpow {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j))
    (hX1 : renyiMean t z ω a ≤ 1) :
    renyiMean t z ω a ≤ ∑ j, ω j • (a j) ^ (1 - t) := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  rw [renyiMean_eq_sum_renyiTerm ht htz hz hω ha]
  refine Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left ?_ (hω.nonneg j)
  have hXt : (renyiMean t z ω a) ^ (t / z) ≤ 1 := by
    simpa only [CFC.one_rpow] using
      CFC.rpow_le_rpow ⟨div_nonneg ht hz0.le, (div_le_one hz0).mpr htz.le⟩ hX1
  have hconj := CFC.conjSqrt_le_conjSqrt (c := (a j) ^ ((1 - t) / z)) hXt
  rw [CFC.conjSqrt_one _ ((ha j).rpow _ _).nonneg] at hconj
  have hrpow := CFC.rpow_le_rpow ⟨hz0.le, hz⟩ hconj
  rwa [CFC.rpow_rpow (a j) ((1 - t) / z) z (ha j), div_mul_cancel₀ _ hz0.ne'] at hrpow

/-- Dual `\eqref{E:Renyi-Quasi}` bound: when `1 ≤ renyiMean t z ω a`,
`∑ j, ω j • (a j) ^ (1 - t) ≤ renyiMean t z ω a`. -/
theorem sum_rpow_le_renyiMean {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j))
    (h1X : 1 ≤ renyiMean t z ω a) :
    ∑ j, ω j • (a j) ^ (1 - t) ≤ renyiMean t z ω a := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  rw [renyiMean_eq_sum_renyiTerm ht htz hz hω ha]
  refine Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left ?_ (hω.nonneg j)
  have hXt : (1 : A) ≤ (renyiMean t z ω a) ^ (t / z) := by
    simpa only [CFC.one_rpow] using
      CFC.rpow_le_rpow ⟨div_nonneg ht hz0.le, (div_le_one hz0).mpr htz.le⟩ h1X
  have hconj := CFC.conjSqrt_le_conjSqrt (c := (a j) ^ ((1 - t) / z)) hXt
  rw [CFC.conjSqrt_one _ ((ha j).rpow _ _).nonneg] at hconj
  have hrpow := CFC.rpow_le_rpow ⟨hz0.le, hz⟩ hconj
  rwa [CFC.rpow_rpow (a j) ((1 - t) / z) z (ha j), div_mul_cancel₀ _ hz0.ne'] at hrpow

/-- `Theorem \ref{T:Renyi-Quasi}` (i): when `renyiMean t z ω a ≤ 1`,
`nearOrder ((renyiMean t z ω a) ^ (1 / (1 - t))) (quasiArithMean (1 - t) ω a)`. -/
theorem nearOrder_renyiMean_rpow_quasiArithMean_of_le_one {t z : ℝ}
    (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j))
    (hX1 : renyiMean t z ω a ≤ 1) :
    nearOrder ((renyiMean t z ω a) ^ (1 / (1 - t))) (quasiArithMean (1 - t) ω a) := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hX := renyiMean_isStrictlyPositive ht htz hz hω ha
  have hS := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow _ (1 - t)
  exact nearOrder_rpow_of_one_le ((one_le_div h1t_pos).mpr (by linarith)) hX hS
    (nearOrder_of_le hX (renyiMean_le_sum_rpow ht htz hz hω ha hX1))

/-- `Theorem \ref{T:Renyi-Quasi}` (ii): when `1 ≤ renyiMean t z ω a`,
`nearOrder (quasiArithMean (1 - t) ω a) ((renyiMean t z ω a) ^ (1 / (1 - t)))`. -/
theorem quasiArithMean_nearOrder_renyiMean_rpow_of_one_le {t z : ℝ}
    (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j))
    (h1X : 1 ≤ renyiMean t z ω a) :
    nearOrder (quasiArithMean (1 - t) ω a) ((renyiMean t z ω a) ^ (1 / (1 - t))) := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hX := renyiMean_isStrictlyPositive ht htz hz hω ha
  have hS := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow _ (1 - t)
  exact nearOrder_rpow_of_one_le ((one_le_div h1t_pos).mpr (by linarith)) hS hX
    (nearOrder_of_le hS (sum_rpow_le_renyiMean ht htz hz hω ha h1X))

/-- Remark following `Theorem \ref{T:Renyi-Quasi}` (`main.tex:680-685`): when
`1 ≤ renyiMean t z ω a`, `nearOrder (logEuclidMean ω a) ((renyiMean t z ω a) ^ (1 / (1 - t)))`
(proved via `∑ ω_j • a_j^(1-t) ≤ X` and operator concavity/monotonicity of `CFC.log`). -/
theorem logEuclidMean_nearOrder_renyiMean_rpow_of_one_le {t z : ℝ}
    (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j))
    (h1X : 1 ≤ renyiMean t z ω a) :
    nearOrder (logEuclidMean ω a) ((renyiMean t z ω a) ^ (1 / (1 - t))) := by
  have h1t_pos : 0 < 1 - t := by linarith
  let X : A := renyiMean t z ω a
  have hX : IsStrictlyPositive X := renyiMean_isStrictlyPositive ht htz hz hω ha
  let S : A := ∑ j, ω j • (a j) ^ (1 - t)
  have hS : IsStrictlyPositive S :=
    isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (ha j).rpow _ (1 - t)
  have hjensen : ∑ j, ω j • CFC.log ((a j) ^ (1 - t)) ≤ CFC.log S :=
    CFC.concaveOn_log.le_map_sum (fun j _ ↦ hω.nonneg j) hω.sum_eq_one
      (fun j _ ↦ (ha j).rpow _ (1 - t))
  have hlog_lhs : ∑ j, ω j • CFC.log ((a j) ^ (1 - t)) =
      (1 - t) • (∑ j, ω j • CFC.log (a j)) := by
    simp_rw [log_rpow (ha _), smul_comm (ω _), ← Finset.smul_sum]
  have hlog_le : (1 - t) • (∑ j, ω j • CFC.log (a j)) ≤ CFC.log X :=
    hlog_lhs ▸ hjensen.trans (CFC.log_le_log (sum_rpow_le_renyiMean ht htz hz hω ha h1X) hS)
  have hscaled : ∑ j, ω j • CFC.log (a j) ≤ (1 / (1 - t)) • CFC.log X := by
    have hs := smul_le_smul_of_nonneg_left hlog_le (inv_pos.mpr h1t_pos).le
    rwa [smul_smul, inv_mul_cancel₀ h1t_pos.ne', one_smul, ← one_div] at hs
  have hsa : IsSelfAdjoint (∑ j, ω j • CFC.log (a j)) := by
    rw [isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [star_smul, star_trivial, IsSelfAdjoint.log.star_eq]
  have hlog_LE : CFC.log (logEuclidMean ω a) ≤ CFC.log (X ^ (1 / (1 - t))) := by
    rw [logEuclidMean_def, CFC.log_exp _ hsa, log_rpow hX]
    exact hscaled
  exact nearOrder_of_log_le_log (isStrictlyPositive_logEuclidMean ω a) (hX.rpow X _) hlog_LE

end TheoremRenyiQuasi

section TheoremRenyiLE

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- `\eqref{E:Renyi-limit}` (`main.tex:691`): for `0 ≤ t < z ≤ 1`, the left and right limits of
`renyiMean t z ω (fun j ↦ (a j) ^ p) ^ (1 / p)` as `p → 0⁻` and `p → 0⁺` satisfy
`nearOrder L_neg L_pos`. -/
theorem nearOrder_renyiMean_limits {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j))
    {L_neg L_pos : A} (hL_neg_sp : IsStrictlyPositive L_neg)
    (hL_pos_sp : IsStrictlyPositive L_pos)
    (hL_neg : Tendsto (fun p : ℝ ↦ (renyiMean t z ω (fun j ↦ (a j) ^ p)) ^ (1 / p))
      (𝓝[<] (0 : ℝ)) (𝓝 L_neg))
    (hL_pos : Tendsto (fun p : ℝ ↦ (renyiMean t z ω (fun j ↦ (a j) ^ p)) ^ (1 / p))
      (𝓝[>] (0 : ℝ)) (𝓝 L_pos)) :
    nearOrder L_neg L_pos := by
  let f : ℝ → A := fun p ↦ (renyiMean t z ω (fun j ↦ (a j) ^ (-p))) ^ (1 / (-p))
  let g : ℝ → A := fun p ↦ (renyiMean t z ω (fun j ↦ (a j) ^ p)) ^ (1 / p)
  have hneg_tend : Tendsto (fun p : ℝ ↦ -p) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      exact neg_lt_zero.mpr hp
  have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      IsStrictlyPositive (f p) ∧ IsStrictlyPositive (g p) ∧ nearOrder (f p) (g p) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      p (hp0 : 0 < p) (hp1 : p < 1)
    have hap : ∀ j, IsStrictlyPositive ((a j) ^ p) := fun j ↦ (ha j).rpow _ p
    have hanp : ∀ j, IsStrictlyPositive ((a j) ^ (-p)) := fun j ↦ (ha j).rpow _ (-p)
    have hRp := renyiMean_isStrictlyPositive ht htz hz hω hap
    have hRnp := renyiMean_isStrictlyPositive ht htz hz hω hanp
    have hinv_le : (renyiMean t z ω (fun j ↦ (a j) ^ (-p)))⁻¹ʳ ≤
        renyiMean t z ω (fun j ↦ (a j) ^ p) := by
      have h1 := ringInverse_renyiMean_le ht htz hz hω hap
      have heq : (fun j ↦ ((a j) ^ p)⁻¹ʳ) = fun j ↦ (a j) ^ (-p) := funext fun j ↦
        CFC.inverse_rpow (a j) p (ha j)
      rw [heq] at h1
      have h1' : (renyiMean t z ω (fun j ↦ (a j) ^ p))⁻¹ʳ ≤
          (renyiMean t z ω (fun j ↦ (a j) ^ (-p)))⁻¹ʳ⁻¹ʳ := by
        simpa only [Ring.inverse_inverse hRnp.isUnit] using h1
      exact (ringInverse_le_ringInverse_iff hRp hRnp.ringInverse).mp h1'
    have hnear_pow := nearOrder_rpow_of_one_le ((one_le_div hp0).mpr hp1.le)
      hRnp.ringInverse hRp (nearOrder_of_le hRnp.ringInverse hinv_le)
    have hfp_eq : ((renyiMean t z ω (fun j ↦ (a j) ^ (-p)))⁻¹ʳ) ^ (1 / p) = f p := by
      dsimp only [f]
      rw [CFC.inverse_eq_rpow_neg_one hRnp, CFC.rpow_rpow _ (-1) (1 / p) hRnp]
      congr 1; ring
    rw [hfp_eq] at hnear_pow
    exact ⟨hRnp.rpow _ _, hRp.rpow _ _, hnear_pow⟩
  exact nearOrder_of_tendsto (hL_neg.comp hneg_tend) hL_pos hL_neg_sp hL_pos_sp hev

private lemma renyiTerm_one_eq {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) {a : A}
    (ha : IsStrictlyPositive a) : renyiTerm t z a 1 = a ^ (1 - t) := by
  have hz0 : 0 < z := lt_of_le_of_lt ht htz
  rw [renyiTerm_def, CFC.one_rpow, CFC.conjSqrt_one _ (ha.rpow _ _).nonneg,
    CFC.rpow_rpow a ((1 - t) / z) z ha, div_mul_cancel₀ _ hz0.ne']

/-- Upper unit bound (`[JK23, Lemma 5.2]`): if `a j ≤ 1` for all `j`, then
`renyiMean t z ω a ≤ 1`. -/
theorem renyiMean_le_one_of_le_one {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) (ha1 : ∀ j, a j ≤ 1) :
    renyiMean t z ω a ≤ 1 := by
  have h1t_mem : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hstep1 : (renyiStep t z ω hω a ha ThompsonPoint.one).val ≤ 1 := by
    rw [renyiStep_val]
    calc ∑ j, ω j • renyiTerm t z (a j) (ThompsonPoint.one : ThompsonPoint A).val
        ≤ ∑ j, ω j • (1 : A) := Finset.sum_le_sum fun j _ ↦
            smul_le_smul_of_nonneg_left (by
              change renyiTerm t z (a j) 1 ≤ 1
              rw [renyiTerm_one_eq ht htz (ha j)]
              simpa only [CFC.one_rpow] using CFC.rpow_le_rpow h1t_mem (ha1 j)) (hω.nonneg j)
      _ = 1 := by rw [← Finset.sum_smul, hω.sum_eq_one, one_smul]
  have hiter : ∀ k : ℕ, ((renyiStep t z ω hω a ha)^[k] ThompsonPoint.one).val ≤ 1 := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (renyiStep_mono ht htz hz hω ha ih).trans hstep1
  exact le_of_tendsto (tendsto_iterate_renyiStep ht htz hz hω ha ThompsonPoint.one)
    (Eventually.of_forall hiter)

/-- Lower unit bound (`[JK23, Lemma 5.2]`): if `1 ≤ a j` for all `j`, then
`1 ≤ renyiMean t z ω a`. -/
theorem one_le_renyiMean_of_one_le {t z : ℝ} (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) (h1a : ∀ j, 1 ≤ a j) :
    1 ≤ renyiMean t z ω a := by
  have h1t_mem : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hstep1 : 1 ≤ (renyiStep t z ω hω a ha ThompsonPoint.one).val := by
    rw [renyiStep_val]
    calc (1 : A) = ∑ j, ω j • (1 : A) := by rw [← Finset.sum_smul, hω.sum_eq_one, one_smul]
      _ ≤ ∑ j, ω j • renyiTerm t z (a j) (ThompsonPoint.one : ThompsonPoint A).val :=
          Finset.sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left (by
            change 1 ≤ renyiTerm t z (a j) 1
            rw [renyiTerm_one_eq ht htz (ha j)]
            simpa only [CFC.one_rpow] using CFC.rpow_le_rpow h1t_mem (h1a j)) (hω.nonneg j)
  have hiter : ∀ k : ℕ, 1 ≤ ((renyiStep t z ω hω a ha)^[k] ThompsonPoint.one).val := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep1.trans (renyiStep_mono ht htz hz hω ha ih)
  exact ge_of_tendsto (tendsto_iterate_renyiStep ht htz hz hω ha ThompsonPoint.one)
    (Eventually.of_forall hiter)

private lemma sum_rpow_rpow_one_sub {n : ℕ} (ω : Fin n → ℝ) (a : Fin n → A)
    (ha : ∀ j, IsStrictlyPositive (a j)) (t p : ℝ) :
    ∑ j, ω j • ((a j) ^ p) ^ (1 - t) = ∑ j, ω j • ((a j) ^ (1 - t)) ^ p :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [CFC.rpow_rpow (a j) p (1 - t) (ha j), CFC.rpow_rpow (a j) (1 - t) p (ha j), mul_comm]

/-- `Theorem \ref{T:Renyi-LE}` (i): when `a j ≤ 1` for all `j`, the right limit
`lim_{p → 0⁺} R_{t,z}(ω; A^p)^{1/p}` satisfies
`nearOrder L_pos (logEuclidMean ω (fun j ↦ (a j) ^ (1 - t)))`. -/
theorem nearOrder_renyiMean_pos_limit_logEuclidMean {t z : ℝ}
    (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) (ha1 : ∀ j, a j ≤ 1)
    {L_pos : A} (hL_pos_sp : IsStrictlyPositive L_pos)
    (hL_pos : Tendsto (fun p : ℝ ↦ (renyiMean t z ω (fun j ↦ (a j) ^ p)) ^ (1 / p))
      (𝓝[>] (0 : ℝ)) (𝓝 L_pos)) :
    nearOrder L_pos (logEuclidMean ω (fun j ↦ (a j) ^ (1 - t))) := by
  let b : Fin n → A := fun j ↦ (a j) ^ (1 - t)
  have hb : ∀ j, IsStrictlyPositive (b j) := fun j ↦ (ha j).rpow _ (1 - t)
  have hq_tend : Tendsto (fun p : ℝ ↦ quasiArithMean p ω b) (𝓝[>] (0 : ℝ))
      (𝓝 (logEuclidMean ω b)) :=
    (tendsto_quasiArithMean_zero hω hb).mono_left (nhdsWithin_mono 0 fun _ hr ↦ ne_of_gt hr)
  have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      IsStrictlyPositive ((renyiMean t z ω (fun j ↦ (a j) ^ p)) ^ (1 / p)) ∧
      IsStrictlyPositive (quasiArithMean p ω b) ∧
      nearOrder ((renyiMean t z ω (fun j ↦ (a j) ^ p)) ^ (1 / p)) (quasiArithMean p ω b) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      p (hp0 : 0 < p) (hp1 : p < 1)
    have hap : ∀ j, IsStrictlyPositive ((a j) ^ p) := fun j ↦ (ha j).rpow _ p
    have hap1 : ∀ j, (a j) ^ p ≤ 1 := fun j ↦ by
      simpa only [CFC.one_rpow] using CFC.rpow_le_rpow ⟨hp0.le, hp1.le⟩ (ha1 j)
    have hRp := renyiMean_isStrictlyPositive ht htz hz hω hap
    have hle := renyiMean_le_sum_rpow ht htz hz hω hap
      (renyiMean_le_one_of_le_one ht htz hz hω hap hap1)
    rw [sum_rpow_rpow_one_sub ω a ha t p] at hle
    have hS := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (hb j).rpow _ p
    exact ⟨hRp.rpow _ _, isStrictlyPositive_quasiArithMean p hω hb,
      nearOrder_rpow_of_one_le ((one_le_div hp0).mpr hp1.le) hRp hS (nearOrder_of_le hRp hle)⟩
  exact nearOrder_of_tendsto hL_pos hq_tend hL_pos_sp (isStrictlyPositive_logEuclidMean ω b) hev

/-- `Theorem \ref{T:Renyi-LE}` (ii): when `1 ≤ a j` for all `j`, the left limit
`lim_{p → 0⁻} R_{t,z}(ω; A^p)^{1/p}` satisfies
`nearOrder (logEuclidMean ω (fun j ↦ (a j) ^ (1 - t))) L_neg`. -/
theorem logEuclidMean_nearOrder_renyiMean_neg_limit {t z : ℝ}
    (ht : 0 ≤ t) (htz : t < z) (hz : z ≤ 1)
    {n : ℕ} {ω : Fin n → ℝ} (hω : IsPosProbVec ω)
    {a : Fin n → A} (ha : ∀ j, IsStrictlyPositive (a j)) (h1a : ∀ j, 1 ≤ a j)
    {L_neg : A} (hL_neg_sp : IsStrictlyPositive L_neg)
    (hL_neg : Tendsto (fun p : ℝ ↦ (renyiMean t z ω (fun j ↦ (a j) ^ p)) ^ (1 / p))
      (𝓝[<] (0 : ℝ)) (𝓝 L_neg)) :
    nearOrder (logEuclidMean ω (fun j ↦ (a j) ^ (1 - t))) L_neg := by
  let b : Fin n → A := fun j ↦ (a j) ^ (1 - t)
  have hb : ∀ j, IsStrictlyPositive (b j) := fun j ↦ (ha j).rpow _ (1 - t)
  have hq_tend : Tendsto (fun p : ℝ ↦ quasiArithMean p ω b) (𝓝[<] (0 : ℝ))
      (𝓝 (logEuclidMean ω b)) :=
    (tendsto_quasiArithMean_zero hω hb).mono_left (nhdsWithin_mono 0 fun _ hr ↦ ne_of_lt hr)
  have hev : ∀ᶠ p in 𝓝[<] (0 : ℝ),
      IsStrictlyPositive (quasiArithMean p ω b) ∧
      IsStrictlyPositive ((renyiMean t z ω (fun j ↦ (a j) ^ p)) ^ (1 / p)) ∧
      nearOrder (quasiArithMean p ω b) ((renyiMean t z ω (fun j ↦ (a j) ^ p)) ^ (1 / p)) := by
    filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with
      p (hp0 : p < 0) (hp1 : -1 < p)
    have hap : ∀ j, IsStrictlyPositive ((a j) ^ p) := fun j ↦ (ha j).rpow _ p
    have hap1 : ∀ j, (a j) ^ p ≤ 1 := fun j ↦ by
      simpa only [CFC.one_rpow] using
        rpow_le_rpow_of_mem_Icc_neg_one_zero ⟨hp1.le, hp0.le⟩ isStrictlyPositive_one (h1a j)
    have hRp := renyiMean_isStrictlyPositive ht htz hz hω hap
    have hle := renyiMean_le_sum_rpow ht htz hz hω hap
      (renyiMean_le_one_of_le_one ht htz hz hω hap hap1)
    rw [sum_rpow_rpow_one_sub ω a ha t p] at hle
    have hS := isStrictlyPositive_sum hω.pos hω.sum_eq_one fun j ↦ (hb j).rpow _ p
    have h1p : 1 / p ≤ -1 := by
      have h1 : 1 ≤ 1 / (-p) := (one_le_div (neg_pos.mpr hp0)).mpr (by linarith)
      rw [div_neg] at h1; linarith
    exact ⟨isStrictlyPositive_quasiArithMean p hω hb, hRp.rpow _ _,
      nearOrder_rpow_of_le_neg_one h1p hRp hS (nearOrder_of_le hRp hle)⟩
  exact nearOrder_of_tendsto hq_tend hL_neg (isStrictlyPositive_logEuclidMean ω b) hL_neg_sp hev

end TheoremRenyiLE

end Papers.arxiv_2407_07438
