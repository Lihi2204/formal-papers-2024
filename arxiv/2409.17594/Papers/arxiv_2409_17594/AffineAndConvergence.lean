module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaspreet Kaur, Meenu Goyal, Khursheed J.
   Ansari, "Fractional $\alpha$-Bernstein-Kantorovich operators of order $\beta$: A new
   construction and approximation results", arXiv:2409.17594, https://arxiv.org/abs/2409.17594.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17594.KantorovichOperators

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine-Preserving Operators and Bivariate Convergence & Modulus Estimates

Formalizes moments, affine reproduction, and uniform convergence of $A_{n, \alpha}^\beta$, together
with Volkov uniform convergence, complete and partial modulus-of-continuity bounds, and
$\mathrm{Lip}_M(\gamma_1, \gamma_2)$ rates for $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$,
proved under standard Lean axioms.

## Main declarations
- `affineFracKantorovichOp_one`, `affineFracKantorovichOp_id`, `affineFracKantorovichOp_sq`,
  `affineFracKantorovichOp_sq_deg_one`, `affineFracKantorovichOp_affine`,
  `tendsto_affineFracKantorovichOp_Icc_two`, `tendsto_affineFracKantorovichOp_sq`,
  `tendsto_affineFracKantorovichOp_of_eqOn`, `tendsto_affineFracKantorovichOp_extendUnitInterval`.
- `tendsto_bivariateFracKantorovichOp`, `tendsto_bivariateFracKantorovichOp_diag`,
  `abs_bivariateFracKantorovichOp_sub_le_mul_completeModulus`,
  `abs_bivariateFracKantorovichOp_sub_le_completeModulus`,
  `abs_bivariateFracKantorovichOp_sub_le_mul_partialModulus`,
  `abs_bivariateFracKantorovichOp_sub_le_partialModulus`, `IsBivariateLipschitz`,
  `isBivariateLipschitz_const`, `isBivariateLipschitz_bivariateCoordX_zero_right`,
  `isBivariateLipschitz_bivariateCoordY_zero_left`, `isBivariateLipschitz_iff_exists_const`,
  `apply_rpow_abs_sub_le_centralMoment_two_rpow`,
  `abs_bivariateFracKantorovichOp_sub_le_of_bivariateLipschitz`,
  `IsAdditiveBivariateLipschitz`, `isAdditiveBivariateLipschitz_affine`,
  `isAdditiveBivariateLipschitz_bivariateCoordX`, `isAdditiveBivariateLipschitz_bivariateCoordY`,
  `abs_bivariateFracKantorovichOp_sub_le_of_additiveBivariateLipschitz`,
  `additiveBivariateLipschitz_midpoint_witness`.

## Source correspondence
- `arXiv:2409.17594v1`, Section 2: Lemma 1, Theorem 1, and Corollary 1.
- `arXiv:2409.17594v1`, Section 3: Theorem 2, Definition 4 & Theorem 3, Definition 5 & Theorem
  4, Definition 6, and Theorem 6.

## Formalization notes
- See `README.md` (`## Formalization Notes`) and `Counterexamples.lean` for formal counterexamples
  on Lemma 1(3) at $n = 1$, Theorems 3–4 unrooted $\delta^2$ arguments, and Definition 6 / Theorem 6
  multiplicative vs. additive Lipschitz classes.
-/

@[expose] public section

namespace Papers.arxiv_2409_17594

open Filter MeasureTheory Set Topology
open scoped Polynomial unitInterval

private lemma exists_abs_sub_le_add_mul_dist_sq {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : X, |f x - f y| ≤ ε + C * dist x y ^ 2 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  have hM0 : 0 ≤ ‖f‖ := norm_nonneg f
  refine ⟨2 * ‖f‖ / δ ^ 2, by positivity, fun x y ↦ ?_⟩
  by_cases hxy : dist x y < δ
  · have hlt := hδ hxy; rw [Real.dist_eq] at hlt
    linarith [show 0 ≤ (2 * ‖f‖ / δ ^ 2) * dist x y ^ 2 by positivity]
  · have hsq : 1 ≤ dist x y ^ 2 / δ ^ 2 :=
      (one_le_div (sq_pos_of_pos hδ_pos)).mpr (pow_le_pow_left₀ hδ_pos.le (not_lt.mp hxy) 2)
    have hfy : |f x - f y| ≤ 2 * ‖f‖ := (abs_sub _ _).trans
      ((add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm y)).trans_eq (by ring))
    have hscale : 2 * ‖f‖ ≤ (2 * ‖f‖ / δ ^ 2) * dist x y ^ 2 := (mul_one (2 * ‖f‖)).symm.trans_le
      ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
    linarith

/-! ### Affine-Preserving Moments, Reproduction, and Uniform Convergence -/

section AffinePreservingMomentsAndConvergence
private lemma affineScaleFactor_eq_of_ne_zero {n : ℕ} (hn : n ≠ 0) (k : ℕ) (β : ℝ) :
    affineScaleFactor n k β =
      ((k : ℝ) * ((n : ℝ) + 1) * (β + 1)) / ((n : ℝ) * ((k : ℝ) * (β + 1) + 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn
private lemma affineScaledArg_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {β : ℝ} (hβ0 : 0 < β) (t : ℝ) :
    affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1)) =
      (((k : ℝ) * (β + 1)) / ((n : ℝ) * ((k : ℝ) * (β + 1) + 1))) * ((k : ℝ) + t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < (k : ℝ) * (β + 1) + 1 := by positivity
  rw [affineScaleFactor_eq_of_ne_zero (by omega)]
  field_simp [hn_pos.ne', hn1_pos.ne', hden_pos.ne']
private lemma intervalIntegrable_one_sub_rpow {β : ℝ} (hβ0 : 0 < β) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1)) volume 0 1 := by
  simpa [mul_one] using intervalIntegrable_one_sub_rpow_mul hβ0 (g := fun _ ↦ 1) continuousOn_const
private lemma affineCell_moment_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {β : ℝ} (hβ0 : 0 < β) :
    Real.Gamma (β + 1) / Real.Gamma β * (∫ t in (0 : ℝ)..1,
      (1 - t) ^ (β - 1) * (affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1)))) =
      (k : ℝ) / n := by
  let c : ℝ := ((k : ℝ) * (β + 1)) / ((n : ℝ) * ((k : ℝ) * (β + 1) + 1))
  have i0 := intervalIntegrable_one_sub_rpow hβ0
  have i1 := intervalIntegrable_one_sub_rpow_mul hβ0 (g := fun t ↦ t) continuousOn_id
  have hsplit : (fun t : ℝ ↦
      (1 - t) ^ (β - 1) * (affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1)))) =
      fun t ↦ (c * (k : ℝ)) * (1 - t) ^ (β - 1) + c * ((1 - t) ^ (β - 1) * t) := by
    ext t
    rw [affineScaledArg_eq hn k hβ0 t]
    dsimp [c]
    ring
  rw [hsplit, intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb1_pos : (0 : ℝ) < β + 1 := by linarith
  have hden_pos : (0 : ℝ) < (k : ℝ) * (β + 1) + 1 := by positivity
  have hlin : Real.Gamma (β + 1) / Real.Gamma β *
      (c * (k : ℝ) * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
        c * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) =
      c * (k : ℝ) * (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
      c * (Real.Gamma (β + 1) / Real.Gamma β *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) := by ring
  rw [hlin, fracKernel_moment_zero hβ0, fracKernel_moment_one hβ0]
  dsimp [c]; field_simp [hn_pos.ne', hb1_pos.ne', hden_pos.ne']
private lemma affineCell_moment_two {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {β : ℝ} (hβ0 : 0 < β) :
    Real.Gamma (β + 1) / Real.Gamma β * (∫ t in (0 : ℝ)..1,
      (1 - t) ^ (β - 1) * (affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1))) ^ 2) =
      (k : ℝ) ^ 2 / (n : ℝ) ^ 2 +
        (β / (2 + β)) * (((k : ℝ) / n) ^ 2 / ((n : ℝ) * ((k : ℝ) / n) * (β + 1) + 1) ^ 2) := by
  let c : ℝ := ((k : ℝ) * (β + 1)) / ((n : ℝ) * ((k : ℝ) * (β + 1) + 1))
  have i0 := intervalIntegrable_one_sub_rpow hβ0
  have i1 := intervalIntegrable_one_sub_rpow_mul hβ0 (g := fun t ↦ t) continuousOn_id
  have i2 := intervalIntegrable_one_sub_rpow_mul hβ0 (g := fun t ↦ t ^ 2) (continuousOn_id.pow 2)
  have hsplit : (fun t : ℝ ↦
      (1 - t) ^ (β - 1) * (affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1))) ^ 2) =
      fun t ↦ ((c ^ 2 * (k : ℝ) ^ 2) * (1 - t) ^ (β - 1) +
        (2 * c ^ 2 * (k : ℝ)) * ((1 - t) ^ (β - 1) * t)) +
        c ^ 2 * ((1 - t) ^ (β - 1) * t ^ 2) := by
    ext t
    rw [affineScaledArg_eq hn k hβ0 t]
    dsimp [c]
    ring
  rw [hsplit, intervalIntegral.integral_add ((i0.const_mul _).add (i1.const_mul _))
    (i2.const_mul _), intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb1_pos : (0 : ℝ) < β + 1 := by linarith
  have hb2_pos : (0 : ℝ) < β + 2 := by linarith
  have h2b_pos : (0 : ℝ) < 2 + β := by linarith
  have hden_pos : (0 : ℝ) < (k : ℝ) * (β + 1) + 1 := by positivity
  have hlin : Real.Gamma (β + 1) / Real.Gamma β *
      ((c ^ 2 * (k : ℝ) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
        (2 * c ^ 2 * (k : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) +
        c ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ 2) =
      c ^ 2 * (k : ℝ) ^ 2 *
        (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
      2 * c ^ 2 * (k : ℝ) *
        (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) +
      c ^ 2 * (Real.Gamma (β + 1) / Real.Gamma β *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ 2) := by ring
  rw [hlin, fracKernel_moment_zero hβ0, fracKernel_moment_one hβ0, fracKernel_moment_two hβ0,
    mul_div_cancel₀ (k : ℝ) hn_pos.ne']
  dsimp [c]; field_simp [hn_pos.ne', hb1_pos.ne', hb2_pos.ne', h2b_pos.ne', hden_pos.ne']; ring
/-- Constant reproduction $A_{n, \alpha}^\beta(1) = 1$ for $\alpha \in [0, 1]$ and $\beta > 0$. -/
@[simp]
theorem affineFracKantorovichOp_one (n : ℕ) (α β : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) :
    affineFracKantorovichOp n α β hα0 hα1 hβ0 1 = 1 := by
  ext x; rw [affineFracKantorovichOp_apply]
  have hcongr : ∀ k ∈ Finset.range (n + 1),
      alphaBernsteinBasis n k α x * (Real.Gamma (β + 1) / Real.Gamma β *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) *
          (1 : C(Icc (0 : ℝ) 2, ℝ)) (affineCellPt n k β t)) =
      alphaBernsteinBasis n k α x := fun k _ ↦ by
    have hk : (Real.Gamma (β + 1) / Real.Gamma β * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) *
        (1 : C(Icc (0 : ℝ) 2, ℝ)) (affineCellPt n k β t)) = 1 := by
      simpa using fracKernel_moment_zero hβ0
    rw [hk, mul_one]
  rw [Finset.sum_congr rfl hcongr, sum_alphaBernsteinBasis, ContinuousMap.one_apply]
/-- First moment $A_{n, \alpha}^\beta(e_1; x) = x$ for $n \ge 1$, $\alpha \in [0, 1]$, $\beta > 0$.
-/
theorem affineFracKantorovichOp_id {n : ℕ} (hn : 1 ≤ n) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    affineFracKantorovichOp n α β hα0 hα1 hβ0 (ContinuousMap.restrict (Icc 0 2) (.id ℝ)) x = x := by
  have hf_eq : ContinuousMap.restrict (Icc (0 : ℝ) 2) (.id ℝ) = ⟨fun u ↦ id (u : ℝ),
      continuousOn_id.comp_continuous continuous_subtype_val Subtype.prop⟩ := by ext u; rfl
  rw [hf_eq, affineFracKantorovichOp_apply_ext n α β hα0 hα1 hβ0 id continuousOn_id x]
  simp only [id_eq]; simp_rw [affineCell_moment_one hn _ hβ0]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x * ((k : ℝ) / n)) =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * alphaBernsteinBasis n k α x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    sum_mul_alphaBernsteinBasis]; field_simp [hn_pos.ne']
/-- Second moment $A_{n, \alpha}^\beta(e_2; x) = x^2 + \frac{n + 2(1 - \alpha)}{n^2} x(1 - x) +
\frac{\beta}{2 + \beta} T_{n, \alpha}\bigl(\frac{t^2}{(n t (\beta + 1) + 1)^2}; x\bigr)$ ($n \ge 2$,
$\alpha \in [0, 1]$, $\beta > 0$). -/
theorem affineFracKantorovichOp_sq {n : ℕ} (hn : 2 ≤ n) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    affineFracKantorovichOp n α β hα0 hα1 hβ0 (ContinuousMap.restrict (Icc 0 2) (.id ℝ) ^ 2) x =
      (x : ℝ) ^ 2 + ((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ)) +
        (β / (2 + β)) * alphaBernsteinOp n α hα0 hα1
          ⟨fun t ↦ (t : ℝ) ^ 2 / ((n : ℝ) * (t : ℝ) * (β + 1) + 1) ^ 2,
            Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by
              have ht0 : 0 ≤ (t : ℝ) := t.2.1; positivity⟩ x := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hf_eq : ContinuousMap.restrict (Icc (0 : ℝ) 2) (.id ℝ) ^ 2 = ⟨fun u ↦ (u : ℝ) ^ 2,
      (continuousOn_id.pow 2).comp_continuous continuous_subtype_val Subtype.prop⟩ := by ext u; rfl
  rw [hf_eq, affineFracKantorovichOp_apply_ext n α β hα0 hα1 hβ0 (fun u ↦ u ^ 2)
    (continuousOn_id.pow 2) x]; simp_rw [affineCell_moment_two hn1 _ hβ0]
  let G : ℝ → ℝ := fun u ↦ u ^ 2 / ((n : ℝ) * u * (β + 1) + 1) ^ 2
  have hT := alphaBernsteinOp_apply_ext hn1 α hα0 hα1 G
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by have := hu.1; positivity) x
  have hsplit : (∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x *
      ((k : ℝ) ^ 2 / (n : ℝ) ^ 2 + (β / (2 + β)) * G ((k : ℝ) / n))) =
      (1 / (n : ℝ) ^ 2) * (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * alphaBernsteinBasis n k α x) +
      (β / (2 + β)) *
        ∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x * G ((k : ℝ) / n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change (∑ k ∈ Finset.range (n + 1), alphaBernsteinBasis n k α x *
      ((k : ℝ) ^ 2 / (n : ℝ) ^ 2 + (β / (2 + β)) * G ((k : ℝ) / n))) = _
  rw [hsplit, sum_sq_mul_alphaBernsteinBasis hn, ← hT, show (1 / (n : ℝ) ^ 2) *
      ((n : ℝ) ^ 2 * (x : ℝ) ^ 2 + ((n : ℝ) + 2 * (1 - α)) * (x : ℝ) * (1 - (x : ℝ))) =
      (x : ℝ) ^ 2 + ((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ)) by
    field_simp [hn_pos.ne']]

/-- Degree-$1$ second moment $A_{1, \alpha}^\beta(e_2; x) =
x + \frac{\beta x}{(2 + \beta)(\beta + 2)^2}$ for all $\alpha \in [0, 1]$ and $\beta > 0$
(complementing `affineFracKantorovichOp_sq`; see `affineFracKantorovichOp_sq_counterexample_deg_one`
for $\alpha \ne 1$). -/
theorem affineFracKantorovichOp_sq_deg_one (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    affineFracKantorovichOp 1 α β hα0 hα1 hβ0 (ContinuousMap.restrict (Icc 0 2) (.id ℝ) ^ 2) x =
      (x : ℝ) + β * (x : ℝ) / ((2 + β) * (β + 2) ^ 2) := by
  have hf_eq : ContinuousMap.restrict (Icc (0 : ℝ) 2) (.id ℝ) ^ 2 =
      ⟨fun u ↦ (u : ℝ) ^ 2,
        (continuousOn_id.pow 2).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
    ext u; rfl
  rw [hf_eq, affineFracKantorovichOp_apply_ext 1 α β hα0 hα1 hβ0 (fun u ↦ u ^ 2)
    (continuousOn_id.pow 2) x, Finset.sum_range_succ, Finset.sum_range_one,
    affineCell_moment_two le_rfl 0 hβ0, affineCell_moment_two le_rfl 1 hβ0,
    (alphaBernsteinBasis_one_deg α x).1, (alphaBernsteinBasis_one_deg α x).2]
  have hb2 : β + 2 ≠ 0 := by linarith
  have h2b : 2 + β ≠ 0 := by linarith
  field_simp [hb2, h2b]
  ring

/-- Affine reproduction $A_{n, \alpha}^\beta(a t + b; x) = a x + b$ ($n \ge 1$, $\alpha \in [0, 1]$,
$\beta > 0$). -/
theorem affineFracKantorovichOp_affine {n : ℕ} (hn : 1 ≤ n) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (a b : ℝ) (x : unitInterval) :
    affineFracKantorovichOp n α β hα0 hα1 hβ0 ⟨fun t ↦ a * (t : ℝ) + b, by fun_prop⟩ x =
      a * (x : ℝ) + b := by
  have hlin : (⟨fun t : Icc (0 : ℝ) 2 ↦ a * (t : ℝ) + b, by fun_prop⟩ : C(Icc (0 : ℝ) 2, ℝ)) =
      a • ContinuousMap.restrict (Icc 0 2) (.id ℝ) + b • 1 := by ext t; simp [smul_eq_mul]
  rw [hlin, map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, affineFracKantorovichOp_id hn, affineFracKantorovichOp_one,
    ContinuousMap.one_apply, smul_eq_mul, smul_eq_mul, mul_one]
private lemma affineFracKantorovichOp_sq_dist_le {n : ℕ} (hn : 2 ≤ n) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    affineFracKantorovichOp n α β hα0 hα1 hβ0
        ⟨fun u ↦ ((u : ℝ) - (x : ℝ)) ^ 2, by fun_prop⟩ x ≤ 3 / (n : ℝ) := by
  let e₁ : C(Icc (0 : ℝ) 2, ℝ) := ContinuousMap.restrict (Icc 0 2) (.id ℝ)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hdecomp : (⟨fun u : Icc (0 : ℝ) 2 ↦ ((u : ℝ) - (x : ℝ)) ^ 2, by fun_prop⟩ :
      C(Icc (0 : ℝ) 2, ℝ)) = e₁ ^ 2 - (2 * (x : ℝ)) • e₁ + ((x : ℝ) ^ 2) • 1 := by
    ext u; simp [e₁, smul_eq_mul]; ring
  rw [hdecomp, map_add, map_sub, map_smul, map_smul, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    smul_eq_mul, affineFracKantorovichOp_sq hn, affineFracKantorovichOp_id hn1,
    affineFracKantorovichOp_one, ContinuousMap.one_apply]
  let g : C(unitInterval, ℝ) :=
    ⟨fun t ↦ (t : ℝ) ^ 2 / ((n : ℝ) * (t : ℝ) * (β + 1) + 1) ^ 2,
      Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by
        have ht0 : 0 ≤ (t : ℝ) := t.2.1; positivity⟩
  have hg_le : g ≤ (1 / (n : ℝ)) • (1 : C(unitInterval, ℝ)) :=
    ContinuousMap.le_def.mpr fun t ↦ by
      change (t : ℝ) ^ 2 / ((n : ℝ) * (t : ℝ) * (β + 1) + 1) ^ 2 ≤ (1 / (n : ℝ)) * 1
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      rw [mul_one, div_le_div_iff₀ (by positivity) hn_pos]
      have hntβ : 0 ≤ (n : ℝ) * (t : ℝ) * β := by positivity
      have h1 : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * (t : ℝ) * (β + 1) + 1 := by linarith
      nlinarith [pow_le_pow_left₀ (by positivity) h1 2, sq_nonneg (t : ℝ)]
  have hTg : alphaBernsteinOp n α hα0 hα1 g x ≤ 1 / (n : ℝ) := by
    calc alphaBernsteinOp n α hα0 hα1 g x
        ≤ alphaBernsteinOp n α hα0 hα1 ((1 / (n : ℝ)) • 1) x :=
          (alphaBernsteinOp n α hα0 hα1).monotone hg_le x
      _ = 1 / (n : ℝ) := by rw [map_smul, alphaBernsteinOp_one]; simp
  have hTg_nn : 0 ≤ alphaBernsteinOp n α hα0 hα1 g x :=
    (alphaBernsteinOp n α hα0 hα1).map_nonneg
      (ContinuousMap.le_def.mpr fun t ↦ by change 0 ≤ g t; dsimp [g]; positivity) x
  have hterm2 : (β / (2 + β)) * alphaBernsteinOp n α hα0 hα1 g x ≤ 1 / (n : ℝ) :=
    (mul_le_mul ((div_le_one (by linarith)).mpr (by linarith)) hTg hTg_nn zero_le_one).trans_eq
      (one_mul _)
  have hterm1 :
      ((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ)) ≤ 2 / (n : ℝ) := by
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.2.2
    calc ((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ))
        = (((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2) * ((x : ℝ) * (1 - (x : ℝ))) := by ring
      _ ≤ ((2 * (n : ℝ)) / (n : ℝ) ^ 2) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity))
            (by nlinarith [sq_nonneg (x : ℝ)]) (mul_nonneg hx0 hx1) (by positivity)
      _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  change (x : ℝ) ^ 2 + ((n : ℝ) + 2 * (1 - α)) / (n : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ)) +
      (β / (2 + β)) * alphaBernsteinOp n α hα0 hα1 g x - 2 * (x : ℝ) * (x : ℝ) +
      (x : ℝ) ^ 2 * 1 ≤ 3 / (n : ℝ)
  linarith [show (x : ℝ) ^ 2 - 2 * (x : ℝ) * (x : ℝ) + (x : ℝ) ^ 2 * 1 = 0 by ring,
    show 2 / (n : ℝ) + 1 / (n : ℝ) = 3 / (n : ℝ) by ring]

/-- For $\alpha \in [0, 1]$, $\beta > 0$, and $f \in C([0, 2], \mathbb{R})$,
$A_{n, \alpha}^\beta(f)$ converges uniformly on $[0, 1]$ to $f|_{[0, 1]}$ as $n \to \infty$. -/
theorem tendsto_affineFracKantorovichOp_Icc_two (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (f : C(Icc (0 : ℝ) 2, ℝ)) :
    Tendsto (fun n ↦ affineFracKantorovichOp n α β hα0 hα1 hβ0 f) atTop
      (𝓝 ⟨fun x : unitInterval ↦ f ⟨(x : ℝ), x.2.1, x.2.2.trans (by norm_num)⟩, by fun_prop⟩) := by
  let f₀ : C(unitInterval, ℝ) :=
    ⟨fun x : unitInterval ↦ f ⟨(x : ℝ), x.2.1, x.2.2.trans (by norm_num)⟩, by fun_prop⟩
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨C, hC0, hC⟩ := exists_abs_sub_le_add_mul_dist_sq f (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C * 3 / (ε / 2))
  refine ⟨max 2 N₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 N₀).trans hn
  have hnN : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right 2 N₀).trans hn)
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have htail_lt : C * (3 / (n : ℝ)) < ε / 2 := by
    have h1 := (div_lt_iff₀ (half_pos hε)).mp (hN₀.trans_le hnN)
    rw [show C * (3 / (n : ℝ)) = (C * 3) / (n : ℝ) by ring, div_lt_iff₀ hn_pos]; linarith
  have hnorm_le : ‖affineFracKantorovichOp n α β hα0 hα1 hβ0 f - f₀‖ ≤
      ε / 2 + C * (3 / (n : ℝ)) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    let A := affineFracKantorovichOp n α β hα0 hα1 hβ0
    let w : C(Icc (0 : ℝ) 2, ℝ) := ⟨fun u ↦ ((u : ℝ) - (x : ℝ)) ^ 2, by fun_prop⟩
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    have hsub : A f x - f₀ x = A (f - f₀ x • 1) x := by
      rw [map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        affineFracKantorovichOp_one, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    have hdom : |f - f₀ x • (1 : C(Icc (0 : ℝ) 2, ℝ))| ≤ (ε / 2) • 1 + C • w :=
      ContinuousMap.le_def.mpr fun u ↦ by
        let x' : Icc (0 : ℝ) 2 := ⟨(x : ℝ), x.2.1, x.2.2.trans (by norm_num)⟩
        change |f u - f x' * 1| ≤ (ε / 2) * 1 + C * ((u : ℝ) - (x : ℝ)) ^ 2
        simpa [Subtype.dist_eq, Real.dist_eq, sq_abs] using hC u x'
    rw [hsub]
    calc |A (f - f₀ x • 1) x|
        ≤ A ((ε / 2) • 1 + C • w) x := (A.abs_apply_le_apply_abs _ x).trans (A.monotone hdom x)
      _ = ε / 2 + C * A w x := by
          rw [map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            ContinuousMap.smul_apply, affineFracKantorovichOp_one, ContinuousMap.one_apply,
            smul_eq_mul, smul_eq_mul, mul_one]
      _ ≤ ε / 2 + C * (3 / (n : ℝ)) := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (affineFracKantorovichOp_sq_dist_le hn2 α β hα0 hα1 hβ0 x) hC0)
  linarith

/-- For $\alpha \in [0, 1]$, $\beta > 0$, and $f \in C([0, 1], \mathbb{R})$ extended to $[0, 2]$
via `Set.projIcc`, $A_{n, \alpha}^\beta$ converges uniformly to $f$ on $[0, 1]$ as $n \to \infty$.
-/
theorem tendsto_affineFracKantorovichOp_extendUnitInterval (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (f : C(unitInterval, ℝ)) :
    Tendsto
      (fun n ↦ affineFracKantorovichOp n α β hα0 hα1 hβ0
        ⟨fun u : Icc (0 : ℝ) 2 ↦ f (Set.projIcc 0 1 zero_le_one u),
          f.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩)
      atTop (𝓝 f) := by
  have h := tendsto_affineFracKantorovichOp_Icc_two α β hα0 hα1 hβ0
    ⟨fun u : Icc (0 : ℝ) 2 ↦ f (Set.projIcc 0 1 zero_le_one u),
      f.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
  convert h using 2
  ext x
  simp

/-- Uniform convergence $A_{n, \alpha}^\beta(e_2) \to e_2|_{[0, 1]}$ on $[0, 1]$ as $n \to \infty$
(`main.tex:329`). -/
theorem tendsto_affineFracKantorovichOp_sq (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) :
    Tendsto
      (fun n ↦ affineFracKantorovichOp n α β hα0 hα1 hβ0
        (ContinuousMap.restrict (Icc 0 2) (.id ℝ) ^ 2))
      atTop (𝓝 (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2)) := by
  have h := tendsto_affineFracKantorovichOp_Icc_two α β hα0 hα1 hβ0
    (ContinuousMap.restrict (Icc 0 2) (.id ℝ) ^ 2)
  convert h using 2
  ext x
  simp

/-- **Theorem 1** (`main.tex:320-322`) for any continuous extension: for every
$f \in C([0, 1], \mathbb{R})$ and every continuous extension $F \in C([0, 2], \mathbb{R})$ agreeing
with $f$ on $[0, 1]$, $A_{n, \alpha}^\beta(F)$ converges uniformly to $f$ on $[0, 1]$. -/
theorem tendsto_affineFracKantorovichOp_of_eqOn (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (f : C(unitInterval, ℝ))
    (F : C(Icc (0 : ℝ) 2, ℝ))
    (hF : ∀ x : unitInterval, F ⟨(x : ℝ), x.2.1, x.2.2.trans (by norm_num)⟩ = f x) :
    Tendsto (fun n ↦ affineFracKantorovichOp n α β hα0 hα1 hβ0 F) atTop (𝓝 f) := by
  have h := tendsto_affineFracKantorovichOp_Icc_two α β hα0 hα1 hβ0 F
  convert h using 2
  ext x
  exact (hF x).symm

end AffinePreservingMomentsAndConvergence

/-! ### Bivariate Uniform Convergence, Moduli of Continuity, and Lipschitz Rates -/

section BivariateConvergenceAndModuli

private lemma abs_bivariateFracKantorovichOp_sub_le_apply (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f g : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval)
    (hfg : ∀ q : unitInterval × unitInterval, |f q - f p| ≤ g q) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ g p := by
  let K := bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
  have hsub : K f p - f p = K (f - f p • 1) p := by
    rw [map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      bivariateFracKantorovichOp_one, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  have hdom : |f - f p • (1 : C(unitInterval × unitInterval, ℝ))| ≤ g :=
    ContinuousMap.le_def.mpr fun q ↦ by change |f q - f p * 1| ≤ g q; simpa using hfg q
  rw [hsub]; exact (K.abs_apply_le_apply_abs _ p).trans (K.monotone hdom p)

private lemma bivariateDeltaSqX_le (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    bivariateDeltaSqX n α β hα0 hα1 hβ0 x ≤ 25 / ((n : ℝ) + 1) := by
  let d : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)
  have hcs := (fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0).apply_mul_sq_le (d ^ 2) 1 x
  rw [mul_one, one_pow, fracAlphaBernsteinKantorovichOp_one, ContinuousMap.one_apply, mul_one,
    show (d ^ 2) ^ 2 = d ^ 4 by ext t; simp; ring] at hcs
  have hsq : (bivariateDeltaSqX n α β hα0 hα1 hβ0 x) ^ 2 ≤ (25 / ((n : ℝ) + 1)) ^ 2 :=
    hcs.trans ((fracAlphaBernsteinKantorovichOp_centralMoment_four_le n α β hα0 hα1 hβ0 x).trans
      (by rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have ha := (bivariateDeltaSqX_pos n α β hα0 hα1 hβ0 x).le
  simpa [Real.sqrt_sq ha, Real.sqrt_sq (by positivity : 0 ≤ 25 / ((n : ℝ) + 1))] using
    Real.sqrt_le_sqrt hsq
private lemma bivariateDeltaSqY_le (m : ℕ) (α₂ β₂ : ℝ)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₂ : 0 < β₂) (y : unitInterval) :
    bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ y ≤ 25 / ((m : ℝ) + 1) :=
  bivariateDeltaSqX_le m α₂ β₂ hα₂0 hα₂1 hβ₂ y

/-- For $\alpha_1, \alpha_2 \in [0, 1]$, $\beta_1, \beta_2 > 0$, and $f \in C(I^2, \mathbb{R})$,
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(f)$ converges uniformly to $f$ along
`atTop ×ˢ atTop`. -/
theorem tendsto_bivariateFracKantorovichOp (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (f : C(unitInterval × unitInterval, ℝ)) :
    Tendsto (fun nm : ℕ × ℕ ↦
      bivariateFracKantorovichOp nm.1 nm.2 α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f)
      (atTop ×ˢ atTop) (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨C, hC0, hC⟩ := exists_abs_sub_le_add_mul_dist_sq f (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (C * 50 / (ε / 2))
  refine Filter.mem_of_superset (prod_mem_prod (mem_atTop N) (mem_atTop N)) ?_
  rintro ⟨n, m⟩ ⟨hn, hm⟩; dsimp only [Set.mem_ofPred_eq] at hn hm ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hn1_ge : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have hm1_ge : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
  have htail_lt : C * (25 / ((n : ℝ) + 1) + 25 / ((m : ℝ) + 1)) < ε / 2 := by
    have hsum_le : 25 / ((n : ℝ) + 1) + 25 / ((m : ℝ) + 1) ≤ 50 / ((N : ℝ) + 1) := by
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 25) hN1_pos hn1_ge
      have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 25) hN1_pos hm1_ge
      linarith [show 25 / ((N : ℝ) + 1) + 25 / ((N : ℝ) + 1) = 50 / ((N : ℝ) + 1) by ring]
    have hlt_N1 := (div_lt_iff₀ (half_pos hε)).mp
      (hN.trans (show (N : ℝ) < (N : ℝ) + 1 by linarith))
    refine (mul_le_mul_of_nonneg_left hsum_le hC0).trans_lt ?_
    rw [show C * (50 / ((N : ℝ) + 1)) = (C * 50) / ((N : ℝ) + 1) by ring, div_lt_iff₀ hN1_pos]
    linarith
  have hnorm_le :
      ‖bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f - f‖ ≤
        ε / 2 + C * (25 / ((n : ℝ) + 1) + 25 / ((m : ℝ) + 1)) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun p ↦ ?_
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    let wx : C(unitInterval × unitInterval, ℝ) :=
      ⟨fun q ↦ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2, by fun_prop⟩
    let wy : C(unitInterval × unitInterval, ℝ) :=
      ⟨fun q ↦ ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2, by fun_prop⟩
    have hb := abs_bivariateFracKantorovichOp_sub_le_apply n m α₁ α₂ β₁ β₂
      hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f ((ε / 2) • 1 + C • (wx + wy)) p fun q ↦ by
        change |f q - f p| ≤
          (ε / 2) * 1 + C * (((q.1 : ℝ) - (p.1 : ℝ)) ^ 2 + ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2)
        have hd : dist q p ^ 2 ≤ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2 + ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2 := by
          rw [Prod.dist_eq]
          rcases max_choice (dist q.1 p.1) (dist q.2 p.2) with hmax | hmax <;>
            rw [hmax] <;> simp only [Subtype.dist_eq, Real.dist_eq, sq_abs]
          · exact le_add_of_nonneg_right (sq_nonneg _)
          · exact le_add_of_nonneg_left (sq_nonneg _)
        simpa using (hC q p).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hC0))
    refine hb.trans ?_
    rw [map_add, map_smul, map_smul, map_add, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.smul_apply, ContinuousMap.add_apply, bivariateFracKantorovichOp_one,
      ContinuousMap.one_apply, smul_eq_mul, smul_eq_mul, mul_one,
      bivariateFracKantorovichOp_sub_coordX_sq, bivariateFracKantorovichOp_sub_coordY_sq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (bivariateDeltaSqX_le n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1)
        (bivariateDeltaSqY_le m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2)) hC0)
  linarith

/-- For $\alpha_1, \alpha_2 \in [0, 1]$, $\beta_1, \beta_2 > 0$, and $f \in C(I^2, \mathbb{R})$,
the diagonal sequence $K_{n, n, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(f)$ converges uniformly to
$f$ on $I^2$ as $n \to \infty$. -/
theorem tendsto_bivariateFracKantorovichOp_diag (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (f : C(unitInterval × unitInterval, ℝ)) :
    Tendsto (fun n : ℕ ↦ bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f)
      atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_prod_iff.mp ((Metric.tendsto_nhds.mp
    (tendsto_bivariateFracKantorovichOp α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f)) ε hε)
  obtain ⟨N₁, hN₁⟩ := mem_atTop_sets.mp ht₁; obtain ⟨N₂, hN₂⟩ := mem_atTop_sets.mp ht₂
  exact ⟨max N₁ N₂, fun n hn ↦ @hsub (n, n)
    ⟨hN₁ n ((le_max_left N₁ N₂).trans hn), hN₂ n ((le_max_right N₁ N₂).trans hn)⟩⟩

private lemma fracOp_abs_sub_le (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) :
    fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0
        |ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)| x ≤
      Real.sqrt (bivariateDeltaSqX n α β hα0 hα1 hβ0 x) := by
  have hcs :=
    (fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0).apply_abs_sub_le_sqrt_centralMoment_two x
  rw [fracAlphaBernsteinKantorovichOp_one, ContinuousMap.one_apply, one_mul] at hcs; exact hcs
private lemma fracOp_one_add_inv_abs_le (n : ℕ) (α β : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (x : unitInterval) {δ : ℝ} (hδ : 0 < δ) :
    fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ0
        (1 + δ⁻¹ • |ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)|) x ≤
      1 + Real.sqrt (bivariateDeltaSqX n α β hα0 hα1 hβ0 x) / δ := by
  rw [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    fracAlphaBernsteinKantorovichOp_one, ContinuousMap.one_apply, smul_eq_mul, div_eq_inv_mul]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (fracOp_abs_sub_le n α β hα0 hα1 hβ0 x) (inv_nonneg.mpr hδ.le))

/-- First-coordinate Cauchy–Schwarz bound for $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$
with $\alpha_1, \alpha_2 \in [0, 1]$ and $\beta_1, \beta_2 > 0$. -/
lemma bivariateFracKantorovichOp_abs_sub_coordX_le (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ |(q.1 : ℝ) - (p.1 : ℝ)|, by fun_prop⟩ p ≤
      Real.sqrt (bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1) := by
  have heq : (⟨fun q : unitInterval × unitInterval ↦ |(q.1 : ℝ) - (p.1 : ℝ)|,
      by fun_prop⟩ : C(unitInterval × unitInterval, ℝ)) =
      ⟨fun q ↦ |ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (p.1 : ℝ)| q.1 *
        (1 : C(unitInterval, ℝ)) q.2, by fun_prop⟩ := by ext q; simp
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
    ContinuousMap.one_apply, mul_one]
  exact fracOp_abs_sub_le n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1

/-- Second-coordinate Cauchy–Schwarz bound for $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$
with $\alpha_1, \alpha_2 \in [0, 1]$ and $\beta_1, \beta_2 > 0$. -/
lemma bivariateFracKantorovichOp_abs_sub_coordY_le (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ |(q.2 : ℝ) - (p.2 : ℝ)|, by fun_prop⟩ p ≤
      Real.sqrt (bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2) := by
  have heq : (⟨fun q : unitInterval × unitInterval ↦ |(q.2 : ℝ) - (p.2 : ℝ)|,
      by fun_prop⟩ : C(unitInterval × unitInterval, ℝ)) =
      ⟨fun q ↦ (1 : C(unitInterval, ℝ)) q.1 *
        |ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (p.2 : ℝ)| q.2, by fun_prop⟩ := by
    ext q; simp
  rw [heq, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
    ContinuousMap.one_apply, one_mul]
  exact fracOp_abs_sub_le m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2

/-- Parameterized complete modulus-of-continuity bound for
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$ with $\alpha_1, \alpha_2 \in [0, 1]$,
$\beta_1, \beta_2 > 0$, and $\delta_1, \delta_2 > 0$. -/
theorem abs_bivariateFracKantorovichOp_sub_le_mul_completeModulus (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      f.bivariateCompleteModulus δ₁ δ₂ *
        (1 + Real.sqrt (bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1) / δ₁) *
        (1 + Real.sqrt (bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2) / δ₂) := by
  let u : C(unitInterval, ℝ) :=
    1 + δ₁⁻¹ • |ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (p.1 : ℝ)|
  let v : C(unitInterval, ℝ) :=
    1 + δ₂⁻¹ • |ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (p.2 : ℝ)|
  have hb := abs_bivariateFracKantorovichOp_sub_le_apply n m α₁ α₂ β₁ β₂
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f
    (f.bivariateCompleteModulus δ₁ δ₂ • ⟨fun q ↦ u q.1 * v q.2, by fun_prop⟩) p
    fun q ↦ (f.abs_sub_le_mul_bivariateCompleteModulus q p hδ₁ hδ₂).trans_eq (by
      change _ = f.bivariateCompleteModulus δ₁ δ₂ * (u q.1 * v q.2)
      simp [u, v, smul_eq_mul, div_eq_inv_mul]; ring)
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, bivariateFracKantorovichOp_tensor] at hb
  refine hb.trans ?_; rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (fracOp_one_add_inv_abs_le n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1 hδ₁)
      (fracOp_one_add_inv_abs_le m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2 hδ₂)
      ((fracAlphaBernsteinKantorovichOp m α₂ β₂ hα₂0 hα₂1 hβ₂).map_nonneg
        (ContinuousMap.le_def.mpr fun s ↦ by
          change 0 ≤ 1 + δ₂⁻¹ * |(s : ℝ) - (p.2 : ℝ)|; positivity) p.2) (by positivity))
    (f.bivariateCompleteModulus_nonneg δ₁ δ₂)

/-- Complete modulus-of-continuity bound $|K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(f; x, y)
- f(x, y)| \le 4\,\omega\bigl(f; \sqrt{\delta_{n, \alpha_1, \beta_1}^2(x)},
\sqrt{\delta_{m, \alpha_2, \beta_2}^2(y)}\bigr)$ for $\alpha_1, \alpha_2 \in [0, 1]$ and
$\beta_1, \beta_2 > 0$. -/
theorem abs_bivariateFracKantorovichOp_sub_le_completeModulus (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      4 * f.bivariateCompleteModulus (Real.sqrt (bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1))
        (Real.sqrt (bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2)) := by
  have hδ₁ := Real.sqrt_pos.mpr (bivariateDeltaSqX_pos n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1)
  have hδ₂ := Real.sqrt_pos.mpr (bivariateDeltaSqY_pos m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2)
  have hb := abs_bivariateFracKantorovichOp_sub_le_mul_completeModulus
    n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p hδ₁ hδ₂
  rw [div_self hδ₁.ne', div_self hδ₂.ne'] at hb; linarith

/-- Parameterized partial moduli-of-continuity bound for
$K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$ with $\alpha_1, \alpha_2 \in [0, 1]$,
$\beta_1, \beta_2 > 0$, and $\delta_1, \delta_2 > 0$. -/
theorem abs_bivariateFracKantorovichOp_sub_le_mul_partialModulus (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      (1 + Real.sqrt (bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1) / δ₁) * f.partialModulusFst δ₁ +
      (1 + Real.sqrt (bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2) / δ₂) *
        f.partialModulusSnd δ₂ := by
  let gx : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ |(q.1 : ℝ) - (p.1 : ℝ)|, by fun_prop⟩
  let gy : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ |(q.2 : ℝ) - (p.2 : ℝ)|, by fun_prop⟩
  let ω₁ : ℝ := f.partialModulusFst δ₁; let ω₂ : ℝ := f.partialModulusSnd δ₂
  have hb := abs_bivariateFracKantorovichOp_sub_le_apply n m α₁ α₂ β₁ β₂
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f ((ω₁ + ω₂) • 1 + (ω₁ / δ₁) • gx + (ω₂ / δ₂) • gy) p fun q ↦ by
      have htri : |f q - f p| ≤ |f (q.1, q.2) - f (p.1, q.2)| + |f (p.1, q.2) - f (p.1, p.2)| := by
        simpa [show (f (q.1, q.2) - f (p.1, q.2)) + (f (p.1, q.2) - f (p.1, p.2)) =
          f q - f p by ring] using abs_add_le (f (q.1, q.2) - f (p.1, q.2))
            (f (p.1, q.2) - f (p.1, p.2))
      change |f q - f p| ≤ (ω₁ + ω₂) * 1 + (ω₁ / δ₁) * |(q.1 : ℝ) - (p.1 : ℝ)| +
        (ω₂ / δ₂) * |(q.2 : ℝ) - (p.2 : ℝ)|
      exact (htri.trans (add_le_add (f.abs_sub_fst_le_mul_partialModulusFst q.1 p.1 q.2 hδ₁)
        (f.abs_sub_snd_le_mul_partialModulusSnd p.1 q.2 p.2 hδ₂))).trans_eq
        (by dsimp [ω₁, ω₂]; ring)
  rw [map_add, map_add, map_smul, map_smul, map_smul, ContinuousMap.add_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, bivariateFracKantorovichOp_one, ContinuousMap.one_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one] at hb
  have hx := mul_le_mul_of_nonneg_left
    (bivariateFracKantorovichOp_abs_sub_coordX_le n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p)
    (div_nonneg (f.partialModulusFst_nonneg δ₁) hδ₁.le)
  have hy := mul_le_mul_of_nonneg_left
    (bivariateFracKantorovichOp_abs_sub_coordY_le n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p)
    (div_nonneg (f.partialModulusSnd_nonneg δ₂) hδ₂.le)
  dsimp [gx, gy, ω₁, ω₂] at hb hx hy
  linarith [show f.partialModulusFst δ₁ + f.partialModulusSnd δ₂ +
      f.partialModulusFst δ₁ / δ₁ * Real.sqrt (bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1) +
      f.partialModulusSnd δ₂ / δ₂ * Real.sqrt (bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2) =
    (1 + Real.sqrt (bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1) / δ₁) * f.partialModulusFst δ₁ +
    (1 + Real.sqrt (bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2) / δ₂) *
      f.partialModulusSnd δ₂ by ring]

/-- Partial moduli-of-continuity bound $|K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(f; x, y)
- f(x, y)| \le 2\bigl[\omega^1\bigl(f; \sqrt{\delta_{n, \alpha_1, \beta_1}^2(x)}\bigr) +
\omega^2\bigl(f; \sqrt{\delta_{m, \alpha_2, \beta_2}^2(y)}\bigr)\bigr]$ for
$\alpha_1, \alpha_2 \in [0, 1]$ and $\beta_1, \beta_2 > 0$. -/
theorem abs_bivariateFracKantorovichOp_sub_le_partialModulus (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      2 * (f.partialModulusFst (Real.sqrt (bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1)) +
          f.partialModulusSnd (Real.sqrt (bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2))) := by
  have hδ₁ := Real.sqrt_pos.mpr (bivariateDeltaSqX_pos n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1)
  have hδ₂ := Real.sqrt_pos.mpr (bivariateDeltaSqY_pos m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2)
  have hb := abs_bivariateFracKantorovichOp_sub_le_mul_partialModulus
    n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p hδ₁ hδ₂
  rw [div_self hδ₁.ne', div_self hδ₂.ne'] at hb; linarith

/-- Bivariate Hölder–Lipschitz class $\mathrm{Lip}_M(\gamma_1, \gamma_2)$ on $I^2 = [0, 1]^2$
(`main.tex:461-465`, Definition 6). -/
def IsBivariateLipschitz (M γ₁ γ₂ : ℝ) (f : C(unitInterval × unitInterval, ℝ)) : Prop :=
  ∀ p q : unitInterval × unitInterval,
    |f p - f q| ≤ M * |(p.1 : ℝ) - (q.1 : ℝ)| ^ γ₁ * |(p.2 : ℝ) - (q.2 : ℝ)| ^ γ₂

lemma isBivariateLipschitz_def (M γ₁ γ₂ : ℝ) (f : C(unitInterval × unitInterval, ℝ)) :
    IsBivariateLipschitz M γ₁ γ₂ f ↔ ∀ p q : unitInterval × unitInterval,
      |f p - f q| ≤ M * |(p.1 : ℝ) - (q.1 : ℝ)| ^ γ₁ * |(p.2 : ℝ) - (q.2 : ℝ)| ^ γ₂ := Iff.rfl

/-- Every constant function on $I^2$ belongs to $\mathrm{Lip}_M(\gamma_1, \gamma_2)$ for all
$M \ge 0$ and $\gamma_1, \gamma_2 \in \mathbb{R}$. -/
theorem isBivariateLipschitz_const (c : ℝ) {M γ₁ γ₂ : ℝ} (hM : 0 ≤ M) :
    IsBivariateLipschitz M γ₁ γ₂ (ContinuousMap.const (unitInterval × unitInterval) c) := by
  intro p q
  rw [ContinuousMap.const_apply, ContinuousMap.const_apply, sub_self, abs_zero]
  exact mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) γ₁))
    (Real.rpow_nonneg (abs_nonneg _) γ₂)

/-- Non-constant producer on $I^2$ at $\gamma_2 = 0$: the first coordinate projection $e_{10}$
satisfies `IsBivariateLipschitz 1 1 0 bivariateCoordX`. -/
theorem isBivariateLipschitz_bivariateCoordX_zero_right :
    IsBivariateLipschitz 1 1 0 bivariateCoordX := by
  intro p q
  simp

/-- Non-constant producer on $I^2$ at $\gamma_1 = 0$: the second coordinate projection $e_{01}$
satisfies `IsBivariateLipschitz 1 0 1 bivariateCoordY`. -/
theorem isBivariateLipschitz_bivariateCoordY_zero_left :
    IsBivariateLipschitz 1 0 1 bivariateCoordY := by
  intro p q
  simp

/-- Exact characterization of `IsBivariateLipschitz` (`main.tex:461-465`) when $M \ge 0$ and
$\gamma_1, \gamma_2 > 0$: a function $f \in C(I^2, \mathbb{R})$ satisfies the multiplicative bound
$|f(t, s) - f(x, y)| \le M |t - x|^{\gamma_1} |s - y|^{\gamma_2}$ on $I^2$ if and only if $f$ is
constant. -/
theorem isBivariateLipschitz_iff_exists_const {M γ₁ γ₂ : ℝ} (hM : 0 ≤ M)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (f : C(unitInterval × unitInterval, ℝ)) :
    IsBivariateLipschitz M γ₁ γ₂ f ↔
      ∃ c : ℝ, f = ContinuousMap.const (unitInterval × unitInterval) c := by
  refine ⟨fun hf ↦ ⟨f (0, 0), ?_⟩, ?_⟩
  · ext p
    have h1 := hf p (0, p.2)
    rw [sub_self, abs_zero, Real.zero_rpow hγ₂.ne', mul_zero] at h1
    have hp1 : f p = f (0, p.2) := sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    have h2 := hf (0, p.2) (0, 0)
    rw [show ((0 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ) = 0 by ring, abs_zero,
      Real.zero_rpow hγ₁.ne', mul_zero, zero_mul] at h2
    have hp2 : f (0, p.2) = f (0, 0) := sub_eq_zero.mp (abs_nonpos_iff.mp h2)
    exact hp1.trans hp2
  · rintro ⟨c, rfl⟩
    exact isBivariateLipschitz_const c hM

/-- Hölder/Jensen inequality $L(|t - x|^\gamma; x) \le (L((t - x)^2; x))^{\gamma / 2}$ for a
unit-preserving positive linear operator $L$ on `C(unitInterval, ℝ)` with $\gamma \in (0, 1]$ and
positive second central moment at $x$. -/
theorem apply_rpow_abs_sub_le_centralMoment_two_rpow
    (L : C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ)) (hL1 : L 1 = 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x : unitInterval) (hμ : 0 < L.centralMoment 2 x) :
    L ⟨fun t ↦ |(t : ℝ) - (x : ℝ)| ^ γ,
        Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hγ0.le⟩ x ≤
      (L.centralMoment 2 x) ^ (γ / 2) := by
  let A : ℝ := L.centralMoment 2 x; let θ : ℝ := γ / 2
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : 0 ≤ 1 - θ := by dsimp [θ]; linarith
  have hAθ_pos : 0 < A ^ θ := Real.rpow_pos_of_pos hμ θ
  let g : C(unitInterval, ℝ) :=
    ⟨fun t ↦ |(t : ℝ) - (x : ℝ)| ^ γ, Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hγ0.le⟩
  let d : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ) - .const _ (x : ℝ)
  have hpt : g ≤ (A ^ θ * (1 - θ)) • 1 + (A ^ θ * (θ / A)) • (d ^ 2) :=
    ContinuousMap.le_def.mpr fun t ↦ by
      change |(t : ℝ) - (x : ℝ)| ^ γ ≤
        (A ^ θ * (1 - θ)) * 1 + (A ^ θ * (θ / A)) * ((t : ℝ) - (x : ℝ)) ^ 2
      let u : ℝ := |(t : ℝ) - (x : ℝ)|
      have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0 hθ1
        (div_nonneg (sq_nonneg u) hμ.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one] at hgm
      have hlhs : (u ^ 2 / A) ^ θ * A ^ θ = u ^ γ := by
        rw [Real.div_rpow (sq_nonneg u) hμ.le θ, div_mul_cancel₀ _ hAθ_pos.ne',
          ← Real.rpow_two u, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; dsimp [θ]; ring
      have hmul := mul_le_mul_of_nonneg_right hgm hAθ_pos.le; rw [hlhs] at hmul
      exact hmul.trans_eq (by rw [show u ^ 2 = ((t : ℝ) - (x : ℝ)) ^ 2 from sq_abs _]; ring)
  calc L g x
      ≤ L ((A ^ θ * (1 - θ)) • 1 + (A ^ θ * (θ / A)) • (d ^ 2)) x := L.monotone hpt x
    _ = (A ^ θ * (1 - θ)) * L 1 x + (A ^ θ * (θ / A)) * L.centralMoment 2 x := by
        rw [map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]; rfl
    _ = A ^ θ := by
        rw [hL1, ContinuousMap.one_apply, mul_one]
        change A ^ θ * (1 - θ) + A ^ θ * (θ / A) * A = A ^ θ
        rw [mul_assoc, div_mul_cancel₀ θ hμ.ne']; ring

/-- For $f \in \mathrm{Lip}_M(\gamma_1, \gamma_2)$ with $M \ge 0$, $\gamma_1, \gamma_2 \in (0, 1]$,
$\alpha_1, \alpha_2 \in [0, 1]$, and $\beta_1, \beta_2 > 0$,
$|K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(f; x, y) - f(x, y)| \le
M\,\bigl[\delta_{n, \alpha_1, \beta_1}^2(x)\bigr]^{\gamma_1 / 2}
\bigl[\delta_{m, \alpha_2, \beta_2}^2(y)\bigr]^{\gamma_2 / 2}$. -/
theorem abs_bivariateFracKantorovichOp_sub_le_of_bivariateLipschitz (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {M γ₁ γ₂ : ℝ} (hM : 0 ≤ M) (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1)
    {f : C(unitInterval × unitInterval, ℝ)} (hf : IsBivariateLipschitz M γ₁ γ₂ f)
    (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      M * (bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1) ^ (γ₁ / 2) *
        (bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2) ^ (γ₂ / 2) := by
  let K₁ := fracAlphaBernsteinKantorovichOp n α₁ β₁ hα₁0 hα₁1 hβ₁
  let K₂ := fracAlphaBernsteinKantorovichOp m α₂ β₂ hα₂0 hα₂1 hβ₂
  let u : C(unitInterval, ℝ) :=
    ⟨fun t ↦ |(t : ℝ) - (p.1 : ℝ)| ^ γ₁, Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hγ₁0.le⟩
  let v : C(unitInterval, ℝ) :=
    ⟨fun s ↦ |(s : ℝ) - (p.2 : ℝ)| ^ γ₂, Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hγ₂0.le⟩
  have hb := abs_bivariateFracKantorovichOp_sub_le_apply n m α₁ α₂ β₁ β₂
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f (M • ⟨fun q ↦ u q.1 * v q.2, by fun_prop⟩) p fun q ↦ by
      change |f q - f p| ≤ M * (|(q.1 : ℝ) - (p.1 : ℝ)| ^ γ₁ * |(q.2 : ℝ) - (p.2 : ℝ)| ^ γ₂)
      simpa [mul_assoc] using hf q p
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, bivariateFracKantorovichOp_tensor] at hb
  have hu := apply_rpow_abs_sub_le_centralMoment_two_rpow K₁
    (fracAlphaBernsteinKantorovichOp_one n α₁ β₁ hα₁0 hα₁1 hβ₁) hγ₁0 hγ₁1 p.1
    (bivariateDeltaSqX_pos n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1)
  have hv := apply_rpow_abs_sub_le_centralMoment_two_rpow K₂
    (fracAlphaBernsteinKantorovichOp_one m α₂ β₂ hα₂0 hα₂1 hβ₂) hγ₂0 hγ₂1 p.2
    (bivariateDeltaSqY_pos m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2)
  have kv_nn : 0 ≤ K₂ v p.2 :=
    K₂.map_nonneg (ContinuousMap.le_def.mpr fun s ↦ Real.rpow_nonneg (abs_nonneg _) _) p.2
  have hdx_nn := Real.rpow_nonneg (bivariateDeltaSqX_pos n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1).le (γ₁ / 2)
  refine hb.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv kv_nn hdx_nn) hM

/-- Standard non-degenerate additive bivariate Hölder–Lipschitz class on $I^2 = [0, 1]^2$:
$|f(t, s) - f(x, y)| \le M (|t - x|^{\gamma_1} + |s - y|^{\gamma_2})$ (see `README.md`
`## Formalization Notes` Item 5). -/
def IsAdditiveBivariateLipschitz (M γ₁ γ₂ : ℝ) (f : C(unitInterval × unitInterval, ℝ)) : Prop :=
  ∀ p q : unitInterval × unitInterval,
    |f p - f q| ≤ M * (|(p.1 : ℝ) - (q.1 : ℝ)| ^ γ₁ + |(p.2 : ℝ) - (q.2 : ℝ)| ^ γ₂)

private lemma abs_sub_le_rpow_of_unitInterval (x y : unitInterval) {γ : ℝ} (hγ1 : γ ≤ 1) :
    |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ) - (y : ℝ)| ^ γ := by
  let r : ℝ := |(x : ℝ) - (y : ℝ)|
  change r ≤ r ^ γ
  rcases eq_or_lt_of_le (abs_nonneg ((x : ℝ) - (y : ℝ))) with hr0 | hr_pos
  · dsimp [r]
    rw [← hr0]
    exact Real.rpow_nonneg le_rfl γ
  · have hr_le : r ≤ 1 := abs_le.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ γ := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le hγ1

/-- Every bivariate affine function $(t, s) \mapsto a t + b s + c$ on $I^2$ belongs to
`IsAdditiveBivariateLipschitz (max |a| |b|) γ₁ γ₂` for all $\gamma_1, \gamma_2 \le 1$. -/
theorem isAdditiveBivariateLipschitz_affine (a b c : ℝ) {γ₁ γ₂ : ℝ}
    (hγ₁1 : γ₁ ≤ 1) (hγ₂1 : γ₂ ≤ 1) :
    IsAdditiveBivariateLipschitz (max |a| |b|) γ₁ γ₂
      ⟨fun q ↦ a * (q.1 : ℝ) + b * (q.2 : ℝ) + c, by fun_prop⟩ := by
  intro p q
  simp only [ContinuousMap.coe_mk]
  have hdiff : a * (p.1 : ℝ) + b * (p.2 : ℝ) + c - (a * (q.1 : ℝ) + b * (q.2 : ℝ) + c) =
      a * ((p.1 : ℝ) - (q.1 : ℝ)) + b * ((p.2 : ℝ) - (q.2 : ℝ)) := by ring
  rw [hdiff]
  have htri := abs_add_le (a * ((p.1 : ℝ) - (q.1 : ℝ))) (b * ((p.2 : ℝ) - (q.2 : ℝ)))
  rw [abs_mul, abs_mul] at htri
  have hx := abs_sub_le_rpow_of_unitInterval p.1 q.1 hγ₁1
  have hy := abs_sub_le_rpow_of_unitInterval p.2 q.2 hγ₂1
  have ha : |a| * |(p.1 : ℝ) - (q.1 : ℝ)| ≤ max |a| |b| * |(p.1 : ℝ) - (q.1 : ℝ)| ^ γ₁ :=
    mul_le_mul (le_max_left |a| |b|) hx (abs_nonneg _) (le_trans (abs_nonneg a) (le_max_left _ _))
  have hb : |b| * |(p.2 : ℝ) - (q.2 : ℝ)| ≤ max |a| |b| * |(p.2 : ℝ) - (q.2 : ℝ)| ^ γ₂ :=
    mul_le_mul (le_max_right |a| |b|) hy (abs_nonneg _) (le_trans (abs_nonneg a) (le_max_left _ _))
  linarith

/-- Non-constant producer: $e_{10}$ belongs to `IsAdditiveBivariateLipschitz 1 γ₁ γ₂` for all
$\gamma_1 \le 1$ and $\gamma_2 \in \mathbb{R}$. -/
theorem isAdditiveBivariateLipschitz_bivariateCoordX {γ₁ : ℝ} (hγ₁1 : γ₁ ≤ 1) (γ₂ : ℝ) :
    IsAdditiveBivariateLipschitz 1 γ₁ γ₂ bivariateCoordX := by
  intro p q
  rw [one_mul]
  have hx := abs_sub_le_rpow_of_unitInterval p.1 q.1 hγ₁1
  have hy : 0 ≤ |(p.2 : ℝ) - (q.2 : ℝ)| ^ γ₂ := Real.rpow_nonneg (abs_nonneg _) γ₂
  change |(p.1 : ℝ) - (q.1 : ℝ)| ≤ _
  linarith

/-- Non-constant producer: $e_{01}$ belongs to `IsAdditiveBivariateLipschitz 1 γ₁ γ₂` for all
$\gamma_1 \in \mathbb{R}$ and $\gamma_2 \le 1$. -/
theorem isAdditiveBivariateLipschitz_bivariateCoordY (γ₁ : ℝ) {γ₂ : ℝ} (hγ₂1 : γ₂ ≤ 1) :
    IsAdditiveBivariateLipschitz 1 γ₁ γ₂ bivariateCoordY := by
  intro p q
  rw [one_mul]
  have hx : 0 ≤ |(p.1 : ℝ) - (q.1 : ℝ)| ^ γ₁ := Real.rpow_nonneg (abs_nonneg _) γ₁
  have hy := abs_sub_le_rpow_of_unitInterval p.2 q.2 hγ₂1
  change |(p.2 : ℝ) - (q.2 : ℝ)| ≤ _
  linarith

/-- Quantitative Hölder–Lipschitz approximation rate for `IsAdditiveBivariateLipschitz`:
$$|K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(f; x, y) - f(x, y)| \le
M\,\Bigl(\bigl[\delta_{n, \alpha_1, \beta_1}^2(x)\bigr]^{\gamma_1 / 2} +
\bigl[\delta_{m, \alpha_2, \beta_2}^2(y)\bigr]^{\gamma_2 / 2}\Bigr).$$ -/
theorem abs_bivariateFracKantorovichOp_sub_le_of_additiveBivariateLipschitz
    (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {M γ₁ γ₂ : ℝ} (hM : 0 ≤ M) (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1) (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1)
    {f : C(unitInterval × unitInterval, ℝ)} (hf : IsAdditiveBivariateLipschitz M γ₁ γ₂ f)
    (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      M * ((bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1) ^ (γ₁ / 2) +
        (bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2) ^ (γ₂ / 2)) := by
  let K₁ := fracAlphaBernsteinKantorovichOp n α₁ β₁ hα₁0 hα₁1 hβ₁
  let K₂ := fracAlphaBernsteinKantorovichOp m α₂ β₂ hα₂0 hα₂1 hβ₂
  let u : C(unitInterval, ℝ) :=
    ⟨fun t ↦ |(t : ℝ) - (p.1 : ℝ)| ^ γ₁,
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hγ₁0.le⟩
  let v : C(unitInterval, ℝ) :=
    ⟨fun s ↦ |(s : ℝ) - (p.2 : ℝ)| ^ γ₂,
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hγ₂0.le⟩
  let gu : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun q ↦ u q.1 * (1 : C(unitInterval, ℝ)) q.2, by fun_prop⟩
  let gv : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun q ↦ (1 : C(unitInterval, ℝ)) q.1 * v q.2, by fun_prop⟩
  have hb := abs_bivariateFracKantorovichOp_sub_le_apply n m α₁ α₂ β₁ β₂
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f (M • (gu + gv)) p fun q ↦ by
      change |f q - f p| ≤
        M * (|(q.1 : ℝ) - (p.1 : ℝ)| ^ γ₁ * 1 + 1 * |(q.2 : ℝ) - (p.2 : ℝ)| ^ γ₂)
      simpa using hf q p
  rw [map_smul, map_add, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
    bivariateFracKantorovichOp_tensor, bivariateFracKantorovichOp_tensor,
    fracAlphaBernsteinKantorovichOp_one, fracAlphaBernsteinKantorovichOp_one] at hb
  simp only [ContinuousMap.one_apply, mul_one, one_mul] at hb
  have hu := apply_rpow_abs_sub_le_centralMoment_two_rpow K₁
    (fracAlphaBernsteinKantorovichOp_one n α₁ β₁ hα₁0 hα₁1 hβ₁) hγ₁0 hγ₁1 p.1
    (bivariateDeltaSqX_pos n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1)
  have hv := apply_rpow_abs_sub_le_centralMoment_two_rpow K₂
    (fracAlphaBernsteinKantorovichOp_one m α₂ β₂ hα₂0 hα₂1 hβ₂) hγ₂0 hγ₂1 p.2
    (bivariateDeltaSqY_pos m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2)
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add hu hv) hM)

/-- Concrete joint-hypothesis non-vacuity witness on the non-constant function
$f(t, s) = t + 2 s$ at the interior midpoint $(1/2, 1/2) \in I^2$ with $\gamma_1 = \gamma_2 = 1/2$
and $M = 2 > 0$. -/
theorem additiveBivariateLipschitz_midpoint_witness (n m : ℕ) :
    let f : C(unitInterval × unitInterval, ℝ) :=
      ⟨fun q ↦ 1 * (q.1 : ℝ) + 2 * (q.2 : ℝ) + 0, by fun_prop⟩
    let p₀ : unitInterval × unitInterval :=
      (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
    f (0, 0) ≠ f (1, 1) ∧
    IsAdditiveBivariateLipschitz 2 (1 / 2) (1 / 2) f ∧
    |bivariateFracKantorovichOp n m (1 / 2) (1 / 2) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        f p₀ - f p₀| ≤
      2 * ((bivariateDeltaSqX n (1 / 2) (1 / 2)
              (by norm_num) (by norm_num) (by norm_num) p₀.1) ^ ((1 / 2 : ℝ) / 2) +
            (bivariateDeltaSqY m (1 / 2) (1 / 2)
              (by norm_num) (by norm_num) (by norm_num) p₀.2) ^ ((1 / 2 : ℝ) / 2)) := by
  intro f p₀
  have hmax : max |(1 : ℝ)| |(2 : ℝ)| = 2 := by norm_num
  have hf : IsAdditiveBivariateLipschitz 2 (1 / 2) (1 / 2) f :=
    hmax ▸ isAdditiveBivariateLipschitz_affine 1 2 0 (by norm_num) (by norm_num)
  refine ⟨by simp [f]; norm_num, hf, ?_⟩
  exact abs_bivariateFracKantorovichOp_sub_le_of_additiveBivariateLipschitz n m
    (1 / 2) (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf p₀

end BivariateConvergenceAndModuli

end Papers.arxiv_2409_17594
