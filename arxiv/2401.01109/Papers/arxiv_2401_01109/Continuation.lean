module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Övgü Gürel Yılmaz, Sofiya Ostrovska, Mehmet
   Turan, "The impact of the limit $q$-Durrmeyer operator on continuous functions",
   arXiv:2401.01109, https://arxiv.org/abs/2401.01109. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ThreeCircles
public import PaperLib.NumericalAnalysis.FiniteDifference.DividedDifference
public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Order.ProjIcc

/-!
# Analytic Continuation and Divided-Difference Series for the Limit $q$-Durrmeyer Operator

This module formalizes the complex analytic continuation, entire growth bound, and Newton
divided-difference power-series expansion of Gupta's limit $q$-Durrmeyer operator $D_{\infty, q}$
for $q \in (0, 1)$ and $f \in C([0, 1], \mathbb{C})$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_01109.closedDisc`, `Papers.arxiv_2401_01109.maxModulus`,
  `Papers.arxiv_2401_01109.ofRealContinuousMap`, `Papers.arxiv_2401_01109.ofReal_qPochhammer`,
  `Papers.arxiv_2401_01109.ofReal_qPochhammerInf`: closed discs $\Delta_r$, maximum-modulus
  functional $M(r; F)$, continuous real-to-complex embedding on $[0, 1]$, and real-to-complex
  $q$-Pochhammer bridges.
* `Papers.arxiv_2401_01109.qDurrmeyerBasis`, `Papers.arxiv_2401_01109.qIntegralIcc`,
  `Papers.arxiv_2401_01109.qDurrmeyerCoeff`, `Papers.arxiv_2401_01109.qDurrmeyerCoeff_eq_tsum`,
  `Papers.arxiv_2401_01109.norm_qDurrmeyerCoeff_le`,
  `Papers.arxiv_2401_01109.limitQDurrmeyerIcc`, `Papers.arxiv_2401_01109.limitQDurrmeyer`:
  Durrmeyer basis, Jackson $q$-integral, moments $A_{\infty k}(f)$, interval operator on $[0, 1]$,
  and entire double-series operator on $\mathbb{C}$.
* `Papers.arxiv_2401_01109.tauDisc`, `Papers.arxiv_2401_01109.tauEntire`,
  `Papers.arxiv_2401_01109.differentiable_tauEntire`,
  `Papers.arxiv_2401_01109.tauEntire_eq_tauDisc_of_norm_lt_one`,
  `Papers.arxiv_2401_01109.existsUnique_entire_continuation_tauDisc`: entire continuation of
  $\tau(z) = (z; q)_\infty \sum_{k=0}^\infty z^k / (q; q)_k^2$.
* `Papers.arxiv_2401_01109.differentiable_limitQDurrmeyer`,
  `Papers.arxiv_2401_01109.limitQDurrmeyer_eq_tsum_on_ball`,
  `Papers.arxiv_2401_01109.limitQDurrmeyer_ofReal_eq`,
  `Papers.arxiv_2401_01109.existsUnique_entire_continuation_limitQDurrmeyerIcc`,
  `Papers.arxiv_2401_01109.maxModulus_limitQDurrmeyer_le`,
  `Papers.arxiv_2401_01109.isBigO_maxModulus_limitQDurrmeyer`: entire continuation and growth
  bound $M(r; D_{\infty, q} f) = O((-r; q)_\infty)$.
* `Papers.arxiv_2401_01109.rhoSeries`, `Papers.arxiv_2401_01109.auxGenFun`,
  `Papers.arxiv_2401_01109.qNode`, `Papers.arxiv_2401_01109.qDividedDiff`,
  `Papers.arxiv_2401_01109.qDividedDiff_eq_sum`,
  `Papers.arxiv_2401_01109.hasSum_limitQDurrmeyer_dividedDiff`,
  `Papers.arxiv_2401_01109.limitQDurrmeyer_eq_tsum_dividedDiff`: generating series $\rho$, $g$,
  nodal weights, and global divided-difference expansion of $D_{\infty, q} f$.

## Source correspondence

Corresponds to `arXiv:2401.01109` (`main.tex`):
* Equations `\label{euler}` (1.1)–`\label{Akf}` (1.6) & Definition 1.1: `qIntegralIcc`,
  `qDurrmeyerBasis`, `qDurrmeyerCoeff`, `qDurrmeyerCoeff_eq_tsum`, `norm_qDurrmeyerCoeff_le`,
  `limitQDurrmeyerIcc`, `closedDisc`, `maxModulus`.
* Section 3 Lemma (`\label{tau1}` (3.1)): `tauDisc`, `tauEntire`, `differentiable_tauEntire`,
  `tauEntire_eq_tauDisc_of_norm_lt_one`, `existsUnique_entire_continuation_tauDisc`.
* Theorem 2.1 (`\label{ancont}`, `\label{analy}`, `\label{dinf}`) & Corollary 2.2 (`\label{est}`,
  `\label{growth}`): `limitQDurrmeyer`, `differentiable_limitQDurrmeyer`,
  `limitQDurrmeyer_eq_tsum_on_ball`, `limitQDurrmeyer_ofReal_eq`,
  `existsUnique_entire_continuation_limitQDurrmeyerIcc`, `maxModulus_limitQDurrmeyer_le`,
  `isBigO_maxModulus_limitQDurrmeyer`.
* Equation `\label{ro}` (2.3) & Theorem 2.3 (`\label{divi}`): `rhoSeries`, `auxGenFun`,
  `qDurrmeyerCoeff_eq_auxGenFun_pow`, `qDividedDiff_eq_sum`, `hasSum_limitQDurrmeyer_dividedDiff`,
  `limitQDurrmeyer_eq_tsum_dividedDiff`.
-/

@[expose] public section

namespace Papers.arxiv_2401_01109

/-! ### Closed discs, maximum modulus, and real-to-complex bridges -/

/-- The closed disc $\Delta_r = \{z \in \mathbb{C} : \lVert z \rVert \le r\}$ centered at the
origin. -/
noncomputable def closedDisc (r : ℝ) : Set ℂ := Metric.closedBall 0 r

/-- Definitional equality for `closedDisc`. -/
theorem closedDisc_def (r : ℝ) : closedDisc r = Metric.closedBall 0 r := rfl

/-- Membership in `closedDisc r` is equivalent to `‖z‖ ≤ r`. -/
@[simp, grind =]
theorem mem_closedDisc {r : ℝ} {z : ℂ} : z ∈ closedDisc r ↔ ‖z‖ ≤ r := by simp [closedDisc_def]

/-- The maximum modulus $M(r; F) = \sup_{z \in \Delta_r} \lVert F(z) \rVert$ of $F : \mathbb{C} \to
\mathbb{C}$ on `closedDisc r`. -/
noncomputable def maxModulus (r : ℝ) (F : ℂ → ℂ) : ℝ :=
  sSup ((fun z ↦ ‖F z‖) '' closedDisc r)

/-- Definitional formula for `maxModulus`. -/
theorem maxModulus_def (r : ℝ) (F : ℂ → ℂ) :
    maxModulus r F = sSup ((fun z ↦ ‖F z‖) '' closedDisc r) := rfl

/-- At radius `0`, `maxModulus 0 F` evaluates to `‖F 0‖`. -/
@[simp, grind =]
theorem maxModulus_zero (F : ℂ → ℂ) : maxModulus 0 F = ‖F 0‖ := by
  simp [maxModulus_def, closedDisc_def]

private lemma closedDisc_nonempty {r : ℝ} (hr : 0 ≤ r) : (closedDisc r).Nonempty :=
  ⟨0, by simpa using hr⟩

private lemma bddAbove_norm_image_closedDisc {r : ℝ} {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedDisc r)) : BddAbove ((fun z ↦ ‖F z‖) '' closedDisc r) :=
  (isCompact_closedBall (0 : ℂ) r).bddAbove_image hF.norm

/-- Pointwise bound `‖F z‖ ≤ maxModulus r F` for `F` continuous on `closedDisc r` and
`z ∈ closedDisc r`. -/
theorem norm_le_maxModulus {r : ℝ} {F : ℂ → ℂ} (hF : ContinuousOn F (closedDisc r))
    {z : ℂ} (hz : z ∈ closedDisc r) : ‖F z‖ ≤ maxModulus r F :=
  le_csSup (bddAbove_norm_image_closedDisc hF) ⟨z, hz, rfl⟩

/-- `maxModulus r F` is nonnegative for every `r : ℝ` and `F : ℂ → ℂ`. -/
theorem maxModulus_nonneg (r : ℝ) (F : ℂ → ℂ) : 0 ≤ maxModulus r F := by
  rw [maxModulus_def]; exact Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg (F z))

/-- Least-upper-bound characterization of `maxModulus r F` for `0 ≤ r` and `F` continuous on
`closedDisc r`. -/
theorem maxModulus_le_iff {r B : ℝ} {F : ℂ → ℂ} (hr : 0 ≤ r)
    (hF : ContinuousOn F (closedDisc r)) :
    maxModulus r F ≤ B ↔ ∀ z ∈ closedDisc r, ‖F z‖ ≤ B := by
  rw [maxModulus_def, csSup_le_iff (bddAbove_norm_image_closedDisc hF)
    ((closedDisc_nonempty hr).image _), Set.forall_mem_image]

/-- Compactness attainment: for `0 ≤ r` and `F` continuous on `closedDisc r`, `maxModulus r F` is
the greatest element of `(fun z ↦ ‖F z‖) '' closedDisc r`. -/
theorem isGreatest_maxModulus {r : ℝ} {F : ℂ → ℂ} (hr : 0 ≤ r)
    (hF : ContinuousOn F (closedDisc r)) :
    IsGreatest ((fun z ↦ ‖F z‖) '' closedDisc r) (maxModulus r F) := by
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn (closedDisc_nonempty hr) hF.norm
  have heq : maxModulus r F = ‖F z₀‖ := le_antisymm
    ((csSup_le_iff (bddAbove_norm_image_closedDisc hF) ((closedDisc_nonempty hr).image _)).mpr
      (Set.forall_mem_image.mpr fun z hz ↦ isMaxOn_iff.mp hmax z hz))
    (norm_le_maxModulus hF hz₀)
  exact ⟨heq ▸ ⟨z₀, hz₀, rfl⟩, fun _ hx ↦ le_csSup (bddAbove_norm_image_closedDisc hF) hx⟩

/-- Triangle inequality for `maxModulus` on `closedDisc r` when `0 ≤ r` and both functions are
continuous on `closedDisc r`. -/
theorem maxModulus_add_le {r : ℝ} {F G : ℂ → ℂ} (hr : 0 ≤ r)
    (hF : ContinuousOn F (closedDisc r)) (hG : ContinuousOn G (closedDisc r)) :
    maxModulus r (fun z ↦ F z + G z) ≤ maxModulus r F + maxModulus r G := by
  have hFG : ContinuousOn (fun z ↦ F z + G z) (closedDisc r) := hF.add hG
  rw [maxModulus_le_iff hr hFG]
  exact fun z hz ↦ (norm_add_le (F z) (G z)).trans
    (add_le_add (norm_le_maxModulus hF hz) (norm_le_maxModulus hG hz))

/-- Maximum modulus of a constant function on `closedDisc r` for `0 ≤ r`. -/
@[simp]
theorem maxModulus_const {r : ℝ} (hr : 0 ≤ r) (c : ℂ) : maxModulus r (fun _ ↦ c) = ‖c‖ := by
  rw [maxModulus_def, (closedDisc_nonempty hr).image_const, csSup_singleton]

/-- Maximum modulus principle bridge: when `0 ≤ r` and `F` is holomorphic on `Metric.ball 0 r` and
continuous on its closure, `maxModulus r F` agrees with `Complex.circleMaxNorm F 0 r`. -/
theorem maxModulus_eq_circleMaxNorm {r : ℝ} {F : ℂ → ℂ} (hr : 0 ≤ r)
    (hF : DiffContOnCl ℂ F (Metric.ball 0 r)) :
    maxModulus r F = Complex.circleMaxNorm F 0 r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · have hcont : ContinuousOn F (closedDisc r) := by
      rw [closedDisc_def, ← closure_ball (0 : ℂ) hr_pos.ne']; exact hF.continuousOn
    have hcont_sph : ContinuousOn F (Metric.sphere 0 r) :=
      hcont.mono Metric.sphere_subset_closedBall
    refine le_antisymm ((maxModulus_le_iff hr hcont).mpr fun z hz ↦
      Complex.norm_le_circleMaxNorm_of_mem_closedBall hcont hF.differentiableOn hz) ?_
    rw [Complex.circleMaxNorm_le_iff hr hcont_sph]
    exact fun z hz ↦ norm_le_maxModulus hcont (Metric.sphere_subset_closedBall hz)

/-- Continuous embedding of a real-valued continuous function on `[0, 1]` into
`C(Set.Icc (0 : ℝ) 1, ℂ)`. -/
def ofRealContinuousMap (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun x := (f x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp f.continuous

/-- Pointwise evaluation of `ofRealContinuousMap`. -/
@[simp, grind =]
theorem ofRealContinuousMap_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Set.Icc (0 : ℝ) 1) :
    ofRealContinuousMap f x = (f x : ℂ) := rfl

/-- The supremum norm on `C(Set.Icc (0 : ℝ) 1, ℂ)` is preserved by `ofRealContinuousMap`. -/
@[simp]
theorem norm_ofRealContinuousMap (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖ofRealContinuousMap f‖ = ‖f‖ := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
    simpa using ContinuousMap.norm_coe_le_norm f x)
    ((ContinuousMap.norm_le _ (norm_nonneg (ofRealContinuousMap f))).mpr fun x ↦ by
      simpa using ContinuousMap.norm_coe_le_norm (ofRealContinuousMap f) x)

/-- Casting `TauCeti.qPochhammer a q n` from `ℝ` to `ℂ` commutes with the finite $q$-Pochhammer
symbol. -/
theorem ofReal_qPochhammer (a q : ℝ) (n : ℕ) :
    ((TauCeti.qPochhammer a q n : ℝ) : ℂ) = TauCeti.qPochhammer (a : ℂ) (q : ℂ) n :=
  TauCeti.map_qPochhammer Complex.ofRealHom a q n

/-- Casting `TauCeti.qPochhammerInf a q` from `ℝ` to `ℂ` commutes with the infinite $q$-Pochhammer
symbol for `|q| < 1`. -/
theorem ofReal_qPochhammerInf {q : ℝ} (hq : |q| < 1) (a : ℝ) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hmap := ((TauCeti.multipliable_one_sub_pow_mul hq' a).hasProd.map
    Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  congr 1
  simpa only [Function.comp_def, Complex.ofRealHom_eq_coe, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_pow] using hmap.symm

/-! ### Durrmeyer basis, Jackson $q$-integral coefficients, and operator definitions -/

/-- The limit $q$-Durrmeyer basis function $p_{\infty k}(q; z) = (z; q)_\infty z^k / (q; q)_k$. -/
noncomputable def qDurrmeyerBasis (q : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  TauCeti.qPochhammerInf z (q : ℂ) * z ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k

/-- Definitional formula for `qDurrmeyerBasis`. -/
theorem qDurrmeyerBasis_def (q : ℝ) (k : ℕ) (z : ℂ) :
    qDurrmeyerBasis q k z =
      TauCeti.qPochhammerInf z (q : ℂ) * z ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k := rfl

/-- At `z = 0`, `qDurrmeyerBasis q k 0` equals `1` if `k = 0` and `0` otherwise. -/
@[simp]
theorem qDurrmeyerBasis_zero_right (q : ℝ) (k : ℕ) :
    qDurrmeyerBasis q k 0 = if k = 0 then 1 else 0 := by
  cases k <;> simp [qDurrmeyerBasis_def]

/-- At `z = 1`, `qDurrmeyerBasis q k 1` vanishes because `(1; q)_∞ = 0`. -/
@[simp]
theorem qDurrmeyerBasis_one_right (q : ℝ) (k : ℕ) : qDurrmeyerBasis q k 1 = 0 := by
  simp [qDurrmeyerBasis_def]

/-- Real-interval Jackson $q$-integral $\int_0^a F(t)\,d_q t = (1 - q) a \sum_{j=0}^\infty q^j
F(a q^j)$ for complex-valued functions on $\mathbb{R}$. -/
noncomputable def qIntegralIcc (q a : ℝ) (F : ℝ → ℂ) : ℂ :=
  ((1 - q : ℝ) : ℂ) * (a : ℂ) * ∑' j : ℕ, (q : ℂ) ^ j * F (a * q ^ j)

/-- Definitional formula for `qIntegralIcc`. -/
theorem qIntegralIcc_def (q a : ℝ) (F : ℝ → ℂ) :
    qIntegralIcc q a F = ((1 - q : ℝ) : ℂ) * (a : ℂ) * ∑' j : ℕ, (q : ℂ) ^ j * F (a * q ^ j) :=
  rfl

/-- Compatibility between `qIntegralIcc` and `QCalculus.jacksonIntegral` when the integrand is
restricted from `ℂ → ℂ`. -/
theorem qIntegralIcc_eq_jacksonIntegral (q a : ℝ) (G : ℂ → ℂ) :
    qIntegralIcc q a (fun t : ℝ ↦ G (t : ℂ)) = QCalculus.jacksonIntegral (q : ℂ) G (a : ℂ) := by
  rw [qIntegralIcc_def, QCalculus.jacksonIntegral_def, Complex.ofReal_sub, Complex.ofReal_one]
  exact congrArg _ (tsum_congr fun j ↦ by rw [Complex.ofReal_mul, Complex.ofReal_pow])

/-- The $k$-th limit $q$-Durrmeyer coefficient $A_{\infty k}(f)$ defined as the Jackson
$q$-integral $\frac{q^{-k}}{1 - q} \int_0^1 f(t) p_{\infty k}(q; q t)\,d_q t$. -/
noncomputable def qDurrmeyerCoeff (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (k : ℕ) : ℂ :=
  ((q : ℂ) ^ k)⁻¹ / (1 - (q : ℂ)) *
    qIntegralIcc q 1
      (fun t ↦ Set.IccExtend zero_le_one f t * qDurrmeyerBasis q k ((q * t : ℝ) : ℂ))

/-- Definitional formula for `qDurrmeyerCoeff`. -/
theorem qDurrmeyerCoeff_def (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (k : ℕ) :
    qDurrmeyerCoeff q f k =
      ((q : ℂ) ^ k)⁻¹ / (1 - (q : ℂ)) *
        qIntegralIcc q 1
          (fun t ↦ Set.IccExtend zero_le_one f t * qDurrmeyerBasis q k ((q * t : ℝ) : ℂ)) := rfl

private lemma q_norm_lt_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq₀]; exact hq₁

/-- Every power `q ^ j` belongs to `[0, 1]` when `0 < q < 1`. -/
theorem q_pow_mem_Icc {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (j : ℕ) :
    q ^ j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg hq₀.le j, pow_le_one₀ hq₀.le hq₁.le⟩

private lemma qPochhammerInf_self_pos' {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < TauCeti.qPochhammerInf q q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  exact (ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq q) fun m ↦
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le m).le).lt_of_ne'
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

private lemma qPochhammer_self_ge_inf {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (j : ℕ) :
    TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q j := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  have hle_one : ∀ {a : ℝ}, 0 ≤ a → a < 1 → TauCeti.qPochhammerInf a q ≤ 1 := fun ha₀ ha₁ ↦
    le_of_tendsto' (TauCeti.tendsto_qPochhammer hq _) fun n ↦ by
      rw [TauCeti.qPochhammer_def]
      exact Finset.prod_le_one₀ (fun k _ ↦ by
        linarith [mul_le_mul ha₁.le (pow_le_one₀ hq₀.le hq₁.le) (pow_nonneg hq₀.le k) zero_le_one])
        (fun k _ ↦ by linarith [mul_nonneg ha₀ (pow_nonneg hq₀.le k)])
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q j]
  exact mul_le_of_le_one_right (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le j).le
    (hle_one (mul_nonneg hq₀.le (pow_nonneg hq₀.le j))
      ((mul_le_of_le_one_right hq₀.le (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hq₁))

private lemma norm_qPochhammer_self_ge {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (j : ℕ) :
    TauCeti.qPochhammerInf q q ≤ ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖ := by
  rw [← ofReal_qPochhammer, Complex.norm_real,
    Real.norm_of_nonneg (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le j).le]
  exact qPochhammer_self_ge_inf hq₀ hq₁ j

/-- Summability of the $j$-th series term in the expansion of `qDurrmeyerCoeff q f k` for
`0 < q < 1` and `f : C(Set.Icc (0 : ℝ) 1, ℂ)`. -/
theorem summable_qDurrmeyerCoeff_term {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (k : ℕ) :
    Summable fun j : ℕ ↦
      f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ ((k + 1) * j) /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) j := by
  have hinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos' hq₀ hq₁
  have hqk1 : ‖(q : ℂ) ^ (k + 1)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
    exact pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hqk1).mul_left
      (‖f‖ / TauCeti.qPochhammerInf q q)) fun j ↦ ?_
  rw [norm_div, norm_mul, norm_pow, mul_comm (k + 1) j, pow_mul]
  have hf_le : ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩‖ ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
  have hden_le : TauCeti.qPochhammerInf q q ≤ ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖ :=
    norm_qPochhammer_self_ge hq₀ hq₁ j
  calc ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩‖ * (‖(q : ℂ)‖ ^ j) ^ (k + 1) /
        ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖
      ≤ ‖f‖ * (‖(q : ℂ)‖ ^ j) ^ (k + 1) / TauCeti.qPochhammerInf q q := by gcongr
    _ = (‖f‖ / TauCeti.qPochhammerInf q q) * ‖(q : ℂ) ^ (k + 1)‖ ^ j := by
        rw [norm_pow, ← pow_mul, mul_comm j (k + 1), pow_mul]; ring

/-- Series expansion of the limit $q$-Durrmeyer coefficient $A_{\infty k}(f)$ for `0 < q < 1`. -/
theorem qDurrmeyerCoeff_eq_tsum {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (k : ℕ) :
    qDurrmeyerCoeff q f k =
      TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k *
        ∑' j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ ((k + 1) * j) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j := by
  have hq : ‖(q : ℂ)‖ < 1 := q_norm_lt_one hq₀ hq₁
  have h1q : 1 - (q : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq₁.ne')
  have hqk : (q : ℂ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast hq₀.ne')
  rw [qDurrmeyerCoeff_def, qIntegralIcc_def, Complex.ofReal_sub, Complex.ofReal_one]
  simp only [mul_one, one_mul]
  have hterm : ∀ j : ℕ,
      (q : ℂ) ^ j * (Set.IccExtend zero_le_one f (q ^ j) *
        qDurrmeyerBasis q k ((q * q ^ j : ℝ) : ℂ)) =
        ((q : ℂ) ^ k * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) *
          (f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ ((k + 1) * j) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) j) := fun j ↦ by
    rw [Set.IccExtend_of_mem zero_le_one f (q_pow_mem_Icc hq₀ hq₁ j),
      qDurrmeyerBasis_def, Complex.ofReal_mul, Complex.ofReal_pow,
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q : ℂ) j, mul_pow, ← pow_mul, mul_comm j k,
      show (k + 1) * j = j + k * j by ring, pow_add]
    have hqqj := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
    field_simp [hqqj]
  simp_rw [hterm]
  rw [tsum_mul_left]
  field_simp [h1q, hqk]

/-- Uniform bound on the Durrmeyer coefficients: `‖qDurrmeyerCoeff q f k‖ ≤ ‖f‖` for
`0 < q < 1`, `f : C(Set.Icc (0 : ℝ) 1, ℂ)`, and every `k : ℕ`. -/
theorem norm_qDurrmeyerCoeff_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (k : ℕ) :
    ‖qDurrmeyerCoeff q f k‖ ≤ ‖f‖ := by
  have hqq_pos : 0 < TauCeti.qPochhammer q q k := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le k
  have hinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos' hq₀ hq₁
  have hq_abs : |q| < 1 := by rwa [abs_of_pos hq₀]
  have hnorm_inf : ‖TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)‖ = TauCeti.qPochhammerInf q q := by
    rw [← ofReal_qPochhammerInf hq_abs, Complex.norm_real, Real.norm_of_nonneg hinf_pos.le]
  have hnorm_k : ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) k‖ = TauCeti.qPochhammer q q k := by
    rw [← ofReal_qPochhammer, Complex.norm_real, Real.norm_of_nonneg hqq_pos.le]
  have hqr : ‖q ^ (k + 1)‖ < 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg hq₀.le _)]
    exact pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k)
  have hq_real : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq₀.le]
  have hsum_maj : Summable fun j : ℕ ↦ ‖f‖ * ((q ^ (k + 1)) ^ j / TauCeti.qPochhammer q q j) :=
    (QCalculus.hasSum_inv_qPochhammer_mul_pow hq_real hqr).summable.mul_left ‖f‖
  have hterm_le : ∀ j : ℕ,
      ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ ((k + 1) * j) /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖ ≤
        ‖f‖ * ((q ^ (k + 1)) ^ j / TauCeti.qPochhammer q q j) := fun j ↦ by
    have hden_pos : 0 < TauCeti.qPochhammer q q j := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le j
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      ← pow_mul, ← ofReal_qPochhammer, Complex.norm_real,
      Real.norm_of_nonneg hden_pos.le, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _)
      (div_nonneg (pow_nonneg hq₀.le ((k + 1) * j)) hden_pos.le)
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_maj
  have htsum_le :
      ‖∑' j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ ((k + 1) * j) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖ ≤
        ‖f‖ / TauCeti.qPochhammerInf (q ^ (k + 1)) q :=
    (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hterm_le hsum_maj).trans_eq
        (by rw [tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow hq_real hqr, mul_one_div]))
  have hshift : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammer q q k * TauCeti.qPochhammerInf (q ^ (k + 1)) q := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_real q k, pow_succ']
  have hinf_shift_pos : 0 < TauCeti.qPochhammerInf (q ^ (k + 1)) q := by
    rw [hshift] at hinf_pos
    exact (mul_pos_iff.mp hinf_pos).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hqq_pos.not_gt)
  rw [qDurrmeyerCoeff_eq_tsum hq₀ hq₁, norm_mul, norm_div, hnorm_inf, hnorm_k]
  calc (TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q k) *
        ‖∑' j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ ((k + 1) * j) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖
      ≤ (TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q k) *
          (‖f‖ / TauCeti.qPochhammerInf (q ^ (k + 1)) q) :=
          mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = ‖f‖ := by rw [hshift]; field_simp [hinf_shift_pos.ne', hqq_pos.ne']

/-- The limit $q$-Durrmeyer operator $D_{\infty, q} f$ on `[0, 1]`, given by
$\sum_{k=0}^\infty A_{\infty k}(f) p_{\infty k}(q; x)$ for $x \in [0, 1)$ and $f(1)$ at $x = 1$. -/
noncomputable def limitQDurrmeyerIcc (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (x : Set.Icc (0 : ℝ) 1) : ℂ := by
  classical
  exact if (x : ℝ) < 1 then
    ∑' k : ℕ, qDurrmeyerCoeff q f k * qDurrmeyerBasis q k (x : ℂ)
  else
    f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

/-- Definitional formula for `limitQDurrmeyerIcc`. -/
theorem limitQDurrmeyerIcc_def (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (x : Set.Icc (0 : ℝ) 1) :
    limitQDurrmeyerIcc q f x = by
      classical
      exact if (x : ℝ) < 1 then
        ∑' k : ℕ, qDurrmeyerCoeff q f k * qDurrmeyerBasis q k (x : ℂ)
      else
        f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := rfl

/-- Evaluation of `limitQDurrmeyerIcc` at an interior point `x < 1`. -/
theorem limitQDurrmeyerIcc_of_lt_one (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) < 1) :
    limitQDurrmeyerIcc q f x =
      ∑' k : ℕ, qDurrmeyerCoeff q f k * qDurrmeyerBasis q k (x : ℂ) := by
  classical simp [limitQDurrmeyerIcc_def, hx]

/-- Evaluation of `limitQDurrmeyerIcc` at the right endpoint `x = 1`. -/
@[simp]
theorem limitQDurrmeyerIcc_one (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    limitQDurrmeyerIcc q f 1 = f 1 := by
  classical simp [limitQDurrmeyerIcc_def]

/-- The entire double-series representation of the limit $q$-Durrmeyer operator
$(D_{\infty, q} f)(z)$ on $\mathbb{C}$. -/
noncomputable def limitQDurrmeyer (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) : ℂ :=
  ∑' j : ℕ, Set.IccExtend zero_le_one f (q ^ j) * (q : ℂ) ^ j /
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
    ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
      TauCeti.qPochhammer z (q : ℂ) (n + j)

/-- Definitional formula for `limitQDurrmeyer`. -/
theorem limitQDurrmeyer_def (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    limitQDurrmeyer q f z =
      ∑' j : ℕ, Set.IccExtend zero_le_one f (q ^ j) * (q : ℂ) ^ j /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
          TauCeti.qPochhammer z (q : ℂ) (n + j) := rfl

/-- Explicit `tsum` formula for `limitQDurrmeyer` evaluating `Set.IccExtend` directly at `q ^ j`
for `0 < q < 1`. -/
theorem limitQDurrmeyer_eq_tsum {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    limitQDurrmeyer q f z =
      ∑' j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
          TauCeti.qPochhammer z (q : ℂ) (n + j) := by
  rw [limitQDurrmeyer_def]
  exact tsum_congr fun j ↦ by rw [Set.IccExtend_of_mem zero_le_one f (q_pow_mem_Icc hq₀ hq₁ j)]

private lemma choose_two_add_eq (n : ℕ) : n.choose 2 + n = n * (n + 1) / 2 := by
  rw [Nat.choose_two_right]
  have h1 : 2 ∣ n * (n - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have h2 : 2 ∣ n * (n + 1) := by
    simpa [mul_comm] using even_iff_two_dvd.mp (Nat.even_mul_pred_self (n + 1))
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  have hmul : 2 * a + 2 * n = 2 * b := by
    rw [← ha, ← hb]
    cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [ha, hb, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
  omega

private lemma norm_qPochhammer_le_qPochhammerInf_neg {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) (m : ℕ) :
    ‖TauCeti.qPochhammer z (q : ℂ) m‖ ≤ TauCeti.qPochhammerInf (-R) q := by
  have hq_real : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  have h1 : ‖TauCeti.qPochhammer z (q : ℂ) m‖ ≤ TauCeti.qPochhammer (-R) q m := by
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
    calc ‖1 - z * (q : ℂ) ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖z * (q : ℂ) ^ k‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ * q ^ k := by
          rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
      _ ≤ 1 - (-R) * q ^ k := by linarith [mul_le_mul_of_nonneg_right hz (pow_nonneg hq₀.le k)]
  have hinf1 : 1 ≤ TauCeti.qPochhammerInf (-R * q ^ m) q :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq_real (-R * q ^ m)) fun n ↦ by
      rw [TauCeti.qPochhammer_def]
      exact Finset.one_le_prod₀ fun k _ ↦ by linarith [show 0 ≤ R * q ^ m * q ^ k by positivity]
  have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_real (-R) m
  have hpos : 0 ≤ TauCeti.qPochhammer (-R) q m :=
    (TauCeti.qPochhammer_pos (by linarith) hq₀.le hq₁.le m).le
  exact h1.trans (hsplit ▸ le_mul_of_one_le_right hpos hinf1)

private lemma summable_norm_tau_term {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) n‖ * (1 + R) ^ n := by
  have hq_real : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  have heul := QCalculus.summable_norm_euler_qPochhammerInf hq_real (q * (1 + R))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) heul
  have hpow_le : q ^ (n * (n + 1) / 2) = q ^ n.choose 2 * q ^ n := by
    rw [← pow_add, choose_two_add_eq]
  have hden_nn : 0 ≤ TauCeti.qPochhammer q q n :=
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).le
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le, ← ofReal_qPochhammer,
    Complex.norm_real, Real.norm_of_nonneg hden_nn, hpow_le,
    norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, Real.norm_of_nonneg hq₀.le, Real.norm_of_nonneg hden_nn,
    Real.norm_of_nonneg (by positivity : 0 ≤ q * (1 + R))]
  exact le_of_eq (by rw [mul_pow]; ring)

private lemma qPochhammerInf_neg_nonneg' {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {R : ℝ}
    (hR : 0 ≤ R) : 0 ≤ TauCeti.qPochhammerInf (-R) q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  exact ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq (-R)) fun m ↦
    (TauCeti.qPochhammer_pos (by linarith) hq₀.le hq₁.le m).le

private lemma summable_norm_limitQDurrmeyer_inner {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) (j : ℕ) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
        TauCeti.qPochhammer z (q : ℂ) (n + j)‖ := by
  refine Summable.of_norm_bounded ((summable_norm_tau_term hq₀ hq₁ hR).mul_left
    (TauCeti.qPochhammerInf (-R) q)) fun n ↦ ?_
  rw [norm_norm, norm_mul]
  have h1 := norm_qPochhammer_le_qPochhammerInf_neg hq₀ hq₁ hR hz (n + j)
  have h2 : 1 ≤ (1 + R) ^ n := one_le_pow₀ (by linarith)
  exact (mul_le_mul_of_nonneg_left
    (h1.trans (le_mul_of_one_le_right (qPochhammerInf_neg_nonneg' hq₀ hq₁ hR) h2))
    (norm_nonneg _)).trans_eq (by ring)

private lemma norm_limitQDurrmeyer_inner_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) (j : ℕ) :
    ‖∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * TauCeti.qPochhammer z (q : ℂ) (n + j)‖ ≤
      TauCeti.qPochhammerInf (-R) q * TauCeti.qPochhammerInf (-q) q := by
  have hq_real : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  have hterm_euler : ∀ n : ℕ,
      (-1 : ℝ) ^ n * q ^ n.choose 2 * (-q) ^ n / TauCeti.qPochhammer q q n =
        q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n := fun n ↦ by
    rw [neg_pow q n, show (-1 : ℝ) ^ n * q ^ n.choose 2 * ((-1 : ℝ) ^ n * q ^ n) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (q ^ n.choose 2 * q ^ n) by ring,
      ← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul, ← pow_add, choose_two_add_eq]
  have hsum_euler := QCalculus.hasSum_euler_qPochhammerInf hq_real (-q)
  have hmaj : Summable fun n : ℕ ↦
      TauCeti.qPochhammerInf (-R) q * (q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n) :=
    (hsum_euler.summable.congr hterm_euler).mul_left _
  have hnorm_inner := summable_norm_limitQDurrmeyer_inner hq₀ hq₁ hR hz j
  refine (norm_tsum_le_tsum_norm hnorm_inner).trans
    ((hnorm_inner.tsum_le_tsum (fun n ↦ ?_) hmaj).trans_eq ?_)
  · have hden_pos : 0 < TauCeti.qPochhammer q q n := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le, ← ofReal_qPochhammer,
      Complex.norm_real, Real.norm_of_nonneg hden_pos.le,
      mul_comm (q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n)]
    exact mul_le_mul_of_nonneg_right (norm_qPochhammer_le_qPochhammerInf_neg hq₀ hq₁ hR hz (n + j))
      (div_nonneg (pow_nonneg hq₀.le _) hden_pos.le)
  · rw [tsum_mul_left, ← hsum_euler.tsum_eq]
    exact congrArg _ (tsum_congr fun n ↦ (hterm_euler n).symm)

private lemma summable_norm_limitQDurrmeyer_prod {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun j : ℕ ↦
      ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖ *
        (TauCeti.qPochhammerInf (-R) q * TauCeti.qPochhammerInf (-q) q) := by
  have hq_real : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  have hnn := mul_nonneg (qPochhammerInf_neg_nonneg' hq₀ hq₁ hR)
    (qPochhammerInf_neg_nonneg' hq₀ hq₁ hq₀.le)
  have hmaj : Summable fun j : ℕ ↦
      (‖f‖ * (TauCeti.qPochhammerInf (-R) q * TauCeti.qPochhammerInf (-q) q)) *
        (q ^ j / TauCeti.qPochhammer q q j) :=
    (QCalculus.hasSum_inv_qPochhammer_mul_pow hq_real hq_real).summable.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) hnn) (fun j ↦ ?_) hmaj
  have hden_pos : 0 < TauCeti.qPochhammer q q j := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le j
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
    ← ofReal_qPochhammer, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _)
      (pow_nonneg hq₀.le j)) hden_pos.le) hnn).trans_eq (by ring)

private lemma summable_limitQDurrmeyer_outer {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    Summable fun j : ℕ ↦
      f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
          TauCeti.qPochhammer z (q : ℂ) (n + j) := by
  refine Summable.of_norm_bounded (summable_norm_limitQDurrmeyer_prod hq₀ hq₁ f (norm_nonneg z))
    fun j ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_limitQDurrmeyer_inner_le hq₀ hq₁ (norm_nonneg z) le_rfl j)
    (norm_nonneg _)

/-- At `f = 0`, `limitQDurrmeyer q 0 z = 0`. -/
@[simp]
theorem limitQDurrmeyer_zero (q : ℝ) (z : ℂ) : limitQDurrmeyer q 0 z = 0 := by
  simp [limitQDurrmeyer_def, Set.IccExtend_apply]

/-- Additivity of `limitQDurrmeyer` in `f` for `0 < q < 1`. -/
theorem limitQDurrmeyer_add {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f g : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    limitQDurrmeyer q (f + g) z = limitQDurrmeyer q f z + limitQDurrmeyer q g z := by
  rw [limitQDurrmeyer_eq_tsum hq₀ hq₁, limitQDurrmeyer_eq_tsum hq₀ hq₁,
    limitQDurrmeyer_eq_tsum hq₀ hq₁,
    ← (summable_limitQDurrmeyer_outer hq₀ hq₁ f z).tsum_add
      (summable_limitQDurrmeyer_outer hq₀ hq₁ g z)]
  exact tsum_congr fun j ↦ by simp only [ContinuousMap.add_apply]; ring

/-- Scalar homogeneity of `limitQDurrmeyer` in `f` for `0 < q < 1`. -/
theorem limitQDurrmeyer_smul {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (c : ℂ)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    limitQDurrmeyer q (c • f) z = c * limitQDurrmeyer q f z := by
  rw [limitQDurrmeyer_eq_tsum hq₀ hq₁, limitQDurrmeyer_eq_tsum hq₀ hq₁, ← tsum_mul_left]
  exact tsum_congr fun j ↦ by simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring

/-- Subtractivity of `limitQDurrmeyer` in `f` for `0 < q < 1`. -/
theorem limitQDurrmeyer_sub {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f g : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    limitQDurrmeyer q (f - g) z = limitQDurrmeyer q f z - limitQDurrmeyer q g z := by
  rw [sub_eq_add_neg, show -g = (-1 : ℂ) • g by ext; simp, limitQDurrmeyer_add hq₀ hq₁,
    limitQDurrmeyer_smul hq₀ hq₁]; ring

/-! ### Entire analytic continuation of the auxiliary series `τ` -/

/-- Auxiliary function $\tau(z) = (z; q)_\infty \sum_{k=0}^\infty z^k / (q; q)_k^2$ defined on
the open unit disc. -/
noncomputable def tauDisc (q : ℝ) (z : ℂ) : ℂ :=
  TauCeti.qPochhammerInf z (q : ℂ) *
    ∑' k : ℕ, z ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2

/-- Entire series representation of $\tau$:
$(q; q)_\infty^{-1} \sum_{n=0}^\infty (-1)^n q^{n(n+1)/2} / (q; q)_n \cdot (z; q)_n$. -/
noncomputable def tauEntire (q : ℝ) (z : ℂ) : ℂ :=
  (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
    ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * TauCeti.qPochhammer z (q : ℂ) n

private lemma norm_qPochhammer_le_one_add_pow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖TauCeti.qPochhammer z (q : ℂ) n‖ ≤ (1 + R) ^ n := by
  rw [TauCeti.qPochhammer_def, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_).trans_eq
    (by rw [Finset.prod_const, Finset.card_range])
  have hqk_le : ‖(q : ℂ) ^ k‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]; exact pow_le_one₀ hq₀.le hq₁.le
  exact (norm_sub_le 1 (z * (q : ℂ) ^ k)).trans (by
    rw [norm_one, norm_mul]
    linarith [mul_le_mul hz hqk_le (norm_nonneg _) ((norm_nonneg z).trans hz)])

private lemma differentiable_qPochhammer_left (q : ℂ) (n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ TauCeti.qPochhammer z q n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [TauCeti.qPochhammer_succ]
    exact ih.mul
      ((differentiable_const 1).sub (differentiable_id.mul (differentiable_const (q ^ n))))

/-- For `0 < q < 1`, `tauEntire q` is differentiable everywhere on `ℂ` (an entire function). -/
theorem differentiable_tauEntire {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Differentiable ℂ (tauEntire q) := by
  rw [← differentiableOn_univ]
  have hball : ∀ R : ℝ, 0 < R → DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * TauCeti.qPochhammer z (q : ℂ) n)
      (Metric.ball 0 R) := fun R hR ↦
    Complex.differentiableOn_tsum_of_summable_norm (summable_norm_tau_term hq₀ hq₁ hR.le)
      (fun n ↦
        ((differentiable_const _).mul (differentiable_qPochhammer_left _ n)).differentiableOn)
      Metric.isOpen_ball fun n z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_qPochhammer_le_one_add_pow hq₀ hq₁ hz.le n) (norm_nonneg _)
  refine (differentiableOn_const _).mul fun z _ ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  have hmem : z ∈ Metric.ball (0 : ℂ) ((m : ℝ) + 1) := by
    simpa [Metric.mem_ball, dist_zero_right] using hm.trans (lt_add_one _)
  exact ((hball ((m : ℝ) + 1) (by positivity)).differentiableAt
    (Metric.isOpen_ball.mem_nhds hmem)).differentiableWithinAt

/-- For `0 < q < 1`, `tauEntire q` is analytic on all of `ℂ`. -/
theorem analyticOnNhd_tauEntire {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    AnalyticOnNhd ℂ (tauEntire q) Set.univ :=
  (differentiable_tauEntire hq₀ hq₁).differentiableOn.analyticOnNhd isOpen_univ

/-- For `0 < q < 1` and `‖z‖ < 1`, `tauEntire q z = tauDisc q z`. -/
theorem tauEntire_eq_tauDisc_of_norm_lt_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {z : ℂ} (hz : ‖z‖ < 1) : tauEntire q z = tauDisc q z := by
  have hq : ‖(q : ℂ)‖ < 1 := q_norm_lt_one hq₀ hq₁
  have hinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let F : ℕ → ℕ → ℂ := fun k n ↦
    ((-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
      (((q : ℂ) ^ n * z) ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k)
  have hF_sum : Summable (Function.uncurry F) := by
    have hinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos' hq₀ hq₁
    have h1 : Summable fun k : ℕ ↦ ‖z ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k‖ := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (TauCeti.qPochhammerInf q q)⁻¹)
        fun k ↦ ?_
      rw [norm_norm, norm_div, norm_pow, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hinf_pos (norm_qPochhammer_self_ge hq₀ hq₁ k)) (pow_nonneg (norm_nonneg z) k)
    have h2 : Summable fun n : ℕ ↦
        ‖(-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) n‖ := by
      simpa using summable_norm_tau_term hq₀ hq₁ le_rfl
    refine Summable.of_norm_bounded
      (h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)) fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    have hqp : ‖(q : ℂ) ^ (p.2 * p.1)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
      exact pow_le_one₀ hq₀.le hq₁.le
    rw [norm_mul, mul_pow, ← pow_mul, norm_div (((q : ℂ) ^ (p.2 * p.1) * z ^ p.1)),
      norm_mul ((q : ℂ) ^ (p.2 * p.1))]
    calc ‖(-1 : ℂ) ^ p.2 * (q : ℂ) ^ (p.2 * (p.2 + 1) / 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.2‖ *
          (‖(q : ℂ) ^ (p.2 * p.1)‖ * ‖z ^ p.1‖ / ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.1‖)
        = (‖(q : ℂ) ^ (p.2 * p.1)‖ *
            (‖z ^ p.1‖ / ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.1‖)) *
          ‖(-1 : ℂ) ^ p.2 * (q : ℂ) ^ (p.2 * (p.2 + 1) / 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.2‖ := by ring
      _ ≤ (1 * (‖z ^ p.1‖ / ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.1‖)) *
            ‖(-1 : ℂ) ^ p.2 * (q : ℂ) ^ (p.2 * (p.2 + 1) / 2) /
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.2‖ := by gcongr
      _ = _ := by rw [one_mul, ← norm_div]
  have hcol : ∀ k : ℕ, ∑' n : ℕ, F k n =
      TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
        (z ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2) := fun k ↦ by
    have hterm : ∀ n : ℕ, F k n =
        (z ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) *
          ((-1 : ℂ) ^ n * (q : ℂ) ^ n.choose 2 * ((q : ℂ) ^ (k + 1)) ^ n /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) := fun n ↦ by
      dsimp only [F]
      have hpow_qk : ((q : ℂ) ^ (k + 1)) ^ n = (q : ℂ) ^ (n * k) * (q : ℂ) ^ n := by
        rw [← pow_mul, add_mul, one_mul, mul_comm k n, pow_add]
      rw [mul_pow, ← pow_mul, hpow_qk,
        show (q : ℂ) ^ (n * (n + 1) / 2) = (q : ℂ) ^ n.choose 2 * (q : ℂ) ^ n by
          rw [← pow_add, choose_two_add_eq]]
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, QCalculus.tsum_euler_qPochhammerInf hq ((q : ℂ) ^ (k + 1))]
    have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q : ℂ) k
    rw [mul_comm (q : ℂ) ((q : ℂ) ^ k), ← pow_succ] at hshift
    have hqqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    rw [hshift]; field_simp [hqqk]
  have hrow : ∀ n : ℕ, ∑' k : ℕ, F k n =
      (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
        (TauCeti.qPochhammerInf ((q : ℂ) ^ n * z) (q : ℂ))⁻¹ := fun n ↦ by
    have hqnz : ‖(q : ℂ) ^ n * z‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hz
    change ∑' k : ℕ, ((-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) *
      (((q : ℂ) ^ n * z) ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) = _
    rw [tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow hq hqnz, one_div]
  have hmain : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
      ∑' k : ℕ, z ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2 =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
        (TauCeti.qPochhammerInf ((q : ℂ) ^ n * z) (q : ℂ))⁻¹ := by
    rw [← tsum_mul_left, tsum_congr (fun k ↦ (hcol k).symm), hF_sum.tsum_comm.symm, tsum_congr hrow]
  have hterm_eq : ∀ n : ℕ,
      (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
        TauCeti.qPochhammer z (q : ℂ) n =
      TauCeti.qPochhammerInf z (q : ℂ) *
        ((-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
          (TauCeti.qPochhammerInf ((q : ℂ) ^ n * z) (q : ℂ))⁻¹) := fun n ↦ by
    have hqnz : ‖(q : ℂ) ^ n * z‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hz
    have hnz_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqnz
    have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq z n
    rw [mul_comm z ((q : ℂ) ^ n)] at hsplit
    rw [hsplit]; field_simp [hnz_ne]
  rw [tauEntire, tauDisc, tsum_congr hterm_eq, tsum_mul_left, ← hmain]; field_simp [hinf_ne]

/-- Uniqueness of the entire continuation of `tauDisc`: for `0 < q < 1`, `tauEntire q` is the
unique entire function extending `tauDisc q` from the open unit disc `Metric.ball 0 1`. -/
theorem existsUnique_entire_continuation_tauDisc {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∃! F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = tauDisc q z := by
  refine ⟨tauEntire q, ⟨differentiable_tauEntire hq₀ hq₁, fun z hz ↦ ?_⟩, fun F ⟨hF, hFeq⟩ ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hz
    exact tauEntire_eq_tauDisc_of_norm_lt_one hq₀ hq₁ hz
  · refine (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
      (analyticOnNhd_tauEntire hq₀ hq₁) (z₀ := 0) ?_
    exact (Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos))
      fun z hz ↦ by
        rw [hFeq z hz, tauEntire_eq_tauDisc_of_norm_lt_one hq₀ hq₁ (by simpa using hz)]).frequently

/-! ### Entire continuation and maximum-modulus growth estimate for `limitQDurrmeyer` -/

private lemma differentiable_limitQDurrmeyer_inner {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (j : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * TauCeti.qPochhammer z (q : ℂ) (n + j)) := by
  rw [← differentiableOn_univ]
  intro z _
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmem : z ∈ Metric.ball (0 : ℂ) ((m : ℝ) + 1) := by
    simpa [Metric.mem_ball, dist_zero_right] using hm.trans (lt_add_one _)
  have hball : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n *
      (q : ℂ) ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
      TauCeti.qPochhammer w (q : ℂ) (n + j)) (Metric.ball 0 ((m : ℝ) + 1)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_norm_tau_term hq₀ hq₁ hm_pos.le).mul_left
        (TauCeti.qPochhammerInf (-((m : ℝ) + 1)) q))
      (fun n ↦
        ((differentiable_const _).mul (differentiable_qPochhammer_left _ (n + j))).differentiableOn)
      Metric.isOpen_ball fun n w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw; rw [norm_mul]
    have h2 : 1 ≤ (1 + ((m : ℝ) + 1)) ^ n := one_le_pow₀ (by linarith)
    exact (mul_le_mul_of_nonneg_left
      ((norm_qPochhammer_le_qPochhammerInf_neg hq₀ hq₁ hm_pos.le hw.le (n + j)).trans
        (le_mul_of_one_le_right (qPochhammerInf_neg_nonneg' hq₀ hq₁ hm_pos.le) h2))
      (norm_nonneg _)).trans_eq (by ring)
  exact (hball.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableWithinAt

/-- For `0 < q < 1` and `f : C(Set.Icc (0 : ℝ) 1, ℂ)`, `limitQDurrmeyer q f` is differentiable
everywhere on `ℂ` (an entire function). -/
theorem differentiable_limitQDurrmeyer {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) : Differentiable ℂ (limitQDurrmeyer q f) := by
  rw [← differentiableOn_univ]
  intro z _
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmem : z ∈ Metric.ball (0 : ℂ) ((m : ℝ) + 1) := by
    simpa [Metric.mem_ball, dist_zero_right] using hm.trans (lt_add_one _)
  have hball : DifferentiableOn ℂ (limitQDurrmeyer q f) (Metric.ball 0 ((m : ℝ) + 1)) := by
    have hcongr : Set.EqOn (limitQDurrmeyer q f)
        (fun w : ℂ ↦ ∑' j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
          ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n * TauCeti.qPochhammer w (q : ℂ) (n + j))
        (Metric.ball 0 ((m : ℝ) + 1)) := fun w _ ↦ limitQDurrmeyer_eq_tsum hq₀ hq₁ f w
    rw [differentiableOn_congr hcongr]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_norm_limitQDurrmeyer_prod hq₀ hq₁ f hm_pos.le)
      (fun j ↦ ((differentiable_const _).mul
        (differentiable_limitQDurrmeyer_inner hq₀ hq₁ j)).differentiableOn)
      Metric.isOpen_ball fun j w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_limitQDurrmeyer_inner_le hq₀ hq₁ hm_pos.le hw.le j) (norm_nonneg _)
  exact (hball.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableWithinAt

/-- For `0 < q < 1` and `f : C(Set.Icc (0 : ℝ) 1, ℂ)`, `limitQDurrmeyer q f` is analytic on all
of `ℂ`. -/
theorem analyticOnNhd_limitQDurrmeyer {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) : AnalyticOnNhd ℂ (limitQDurrmeyer q f) Set.univ :=
  (differentiable_limitQDurrmeyer hq₀ hq₁ f).differentiableOn.analyticOnNhd isOpen_univ

/-- Agreement of the entire continuation `limitQDurrmeyer q f z` with the defining $q$-Durrmeyer
series on the open unit disc `‖z‖ < 1`. -/
theorem limitQDurrmeyer_eq_tsum_on_ball {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {z : ℂ} (hz : ‖z‖ < 1) :
    limitQDurrmeyer q f z =
      ∑' k : ℕ, qDurrmeyerCoeff q f k * qDurrmeyerBasis q k z := by
  have hq : ‖(q : ℂ)‖ < 1 := q_norm_lt_one hq₀ hq₁
  have hq_real : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  have hinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let F : ℕ → ℕ → ℂ := fun k j ↦
    (f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) j) *
      ((q : ℂ) ^ (k * j) * z ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2)
  have hF_sum : Summable (Function.uncurry F) := by
    have hinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos' hq₀ hq₁
    have h1 : Summable fun j : ℕ ↦ ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        ((QCalculus.hasSum_inv_qPochhammer_mul_pow hq_real hq_real).summable.mul_left ‖f‖)
      have hden_pos : 0 < TauCeti.qPochhammer q q j := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le j
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
        ← ofReal_qPochhammer, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _)
        (div_nonneg (pow_nonneg hq₀.le j) hden_pos.le)
    have h2 : Summable fun k : ℕ ↦ ‖z ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2‖ := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
          ((TauCeti.qPochhammerInf q q) ^ 2)⁻¹) fun k ↦ ?_
      rw [norm_norm, norm_div, norm_pow, norm_pow, div_eq_mul_inv, mul_comm]
      have hden_sq : (TauCeti.qPochhammerInf q q) ^ 2 ≤
          ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) k‖ ^ 2 := by
        nlinarith [norm_qPochhammer_self_ge hq₀ hq₁ k, hinf_pos]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hinf_pos) hden_sq) (pow_nonneg (norm_nonneg z) k)
    refine Summable.of_norm_bounded
      (h2.mul_of_nonneg h1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)) fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    have hqp : ‖(q : ℂ) ^ (p.1 * p.2)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
      exact pow_le_one₀ hq₀.le hq₁.le
    rw [norm_mul, norm_div ((q : ℂ) ^ (p.1 * p.2) * z ^ p.1),
      norm_mul ((q : ℂ) ^ (p.1 * p.2))]
    calc ‖f ⟨q ^ p.2, q_pow_mem_Icc hq₀ hq₁ p.2⟩ * (q : ℂ) ^ p.2 /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.2‖ *
          (‖(q : ℂ) ^ (p.1 * p.2)‖ * ‖z ^ p.1‖ / ‖(TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.1) ^ 2‖)
        = (‖(q : ℂ) ^ (p.1 * p.2)‖ *
            (‖z ^ p.1‖ / ‖(TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.1) ^ 2‖)) *
          ‖f ⟨q ^ p.2, q_pow_mem_Icc hq₀ hq₁ p.2⟩ * (q : ℂ) ^ p.2 /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.2‖ := by ring
      _ ≤ (1 * (‖z ^ p.1‖ / ‖(TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.1) ^ 2‖)) *
            ‖f ⟨q ^ p.2, q_pow_mem_Icc hq₀ hq₁ p.2⟩ * (q : ℂ) ^ p.2 /
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) p.2‖ := by gcongr
      _ = _ := by rw [one_mul, ← norm_div]
  have hcol : ∀ k : ℕ,
      TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf z (q : ℂ) *
          ∑' j : ℕ, F k j = qDurrmeyerCoeff q f k * qDurrmeyerBasis q k z := fun k ↦ by
    have hterm : ∀ j : ℕ, F k j =
        (z ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2) *
          (f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ ((k + 1) * j) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) j) := fun j ↦ by
      dsimp only [F]; rw [show (k + 1) * j = j + k * j by ring, pow_add]; ring
    simp_rw [hterm]
    rw [tsum_mul_left, qDurrmeyerCoeff_eq_tsum hq₀ hq₁ f k, qDurrmeyerBasis_def]; ring
  have hrow : ∀ j : ℕ,
      TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf z (q : ℂ) *
          ∑' k : ℕ, F k j =
        f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
          ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
            TauCeti.qPochhammer z (q : ℂ) (n + j) := fun j ↦ by
    have hqjz : ‖(q : ℂ) ^ j * z‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hz
    have hqjz_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqjz
    have hterm : ∀ k : ℕ, F k j =
        (f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j) *
          (((q : ℂ) ^ j * z) ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2) := fun k ↦ by
      dsimp only [F]; rw [mul_pow, ← pow_mul, mul_comm j k]
    simp_rw [hterm]; rw [tsum_mul_left]
    have htau := tauEntire_eq_tauDisc_of_norm_lt_one hq₀ hq₁ hqjz
    rw [tauDisc, tauEntire] at htau
    have htau' : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
          ∑' k : ℕ, ((q : ℂ) ^ j * z) ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2 =
        (TauCeti.qPochhammerInf ((q : ℂ) ^ j * z) (q : ℂ))⁻¹ *
          ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
            TauCeti.qPochhammer ((q : ℂ) ^ j * z) (q : ℂ) n := by
      calc TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
              ∑' k : ℕ, ((q : ℂ) ^ j * z) ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2
          = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
              (TauCeti.qPochhammerInf ((q : ℂ) ^ j * z) (q : ℂ))⁻¹ *
              ((TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
                ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
                  TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
                  TauCeti.qPochhammer ((q : ℂ) ^ j * z) (q : ℂ) n) := by
            rw [htau]; field_simp [hqjz_ne]
        _ = _ := by field_simp [hinf_ne]
    have hsplit_z : TauCeti.qPochhammerInf z (q : ℂ) =
        TauCeti.qPochhammer z (q : ℂ) j * TauCeti.qPochhammerInf ((q : ℂ) ^ j * z) (q : ℂ) := by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq z j, mul_comm z ((q : ℂ) ^ j)]
    calc TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf z (q : ℂ) *
            (f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
              TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
              ∑' k : ℕ, ((q : ℂ) ^ j * z) ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2)
        = (f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) j) * TauCeti.qPochhammerInf z (q : ℂ) *
            (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
              ∑' k : ℕ, ((q : ℂ) ^ j * z) ^ k / (TauCeti.qPochhammer (q : ℂ) (q : ℂ) k) ^ 2) := by
          ring
      _ = (f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) j) *
            ((TauCeti.qPochhammerInf ((q : ℂ) ^ j * z) (q : ℂ) *
              (TauCeti.qPochhammerInf ((q : ℂ) ^ j * z) (q : ℂ))⁻¹) *
              (TauCeti.qPochhammer z (q : ℂ) j *
                ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
                    TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
                  TauCeti.qPochhammer ((q : ℂ) ^ j * z) (q : ℂ) n)) := by
          rw [htau', hsplit_z]; ring
      _ = _ := by
          rw [mul_inv_cancel₀ hqjz_ne, one_mul, ← tsum_mul_left]
          refine congrArg _ (tsum_congr fun n ↦ ?_)
          rw [add_comm n j, TauCeti.qPochhammer_add z (q : ℂ) j n, mul_comm z ((q : ℂ) ^ j)]
          ring
  rw [limitQDurrmeyer_eq_tsum hq₀ hq₁, tsum_congr (fun j ↦ (hrow j).symm), tsum_mul_left,
    ← hF_sum.tsum_comm.symm, ← tsum_mul_left, tsum_congr hcol]

/-- Restriction of the entire continuation `limitQDurrmeyer q f` to `[0, 1]` coincides with
`limitQDurrmeyerIcc q f`. -/
theorem limitQDurrmeyer_ofReal_eq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (x : Set.Icc (0 : ℝ) 1) :
    limitQDurrmeyer q f ((x : ℝ) : ℂ) = limitQDurrmeyerIcc q f x := by
  rcases x.2.2.eq_or_lt with hxeq | hxlt
  · have hx_eq : x = 1 := Subtype.ext hxeq
    subst hx_eq
    rw [limitQDurrmeyerIcc_one, limitQDurrmeyer_eq_tsum hq₀ hq₁, Set.Icc.coe_one,
      Complex.ofReal_one]
    have hinner : ∀ j : ℕ,
        (∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
            TauCeti.qPochhammer (1 : ℂ) (q : ℂ) (n + j)) =
          if j = 0 then 1 else 0 := fun j ↦ by
      cases j with
      | zero =>
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tsum_eq_single 0]
        · simp
        · intro n hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          simp [add_zero]
      | succ j =>
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j))]
        simp_rw [show ∀ n : ℕ, n + (j + 1) = (n + j) + 1 from fun n ↦ by omega,
          TauCeti.qPochhammer_one_left_succ, mul_zero, tsum_zero]
    simp_rw [hinner]
    rw [tsum_eq_single 0 (fun j hj ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_zero])]
    simp
  · have hnorm : ‖((x : ℝ) : ℂ)‖ < 1 := by
      rwa [Complex.norm_real, Real.norm_of_nonneg x.2.1]
    rw [limitQDurrmeyer_eq_tsum_on_ball hq₀ hq₁ f hnorm, limitQDurrmeyerIcc_of_lt_one q f hxlt]

/-- For `0 < q < 1` and `f : C(Set.Icc (0 : ℝ) 1, ℂ)`, `limitQDurrmeyer q f` is the unique entire
function extending `limitQDurrmeyerIcc q f` from `[0, 1]`. -/
theorem existsUnique_entire_continuation_limitQDurrmeyerIcc {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ∃! F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ x : Set.Icc (0 : ℝ) 1, F ((x : ℝ) : ℂ) = limitQDurrmeyerIcc q f x := by
  refine ⟨limitQDurrmeyer q f,
    ⟨differentiable_limitQDurrmeyer hq₀ hq₁ f, limitQDurrmeyer_ofReal_eq hq₀ hq₁ f⟩,
    fun F ⟨hF, hFeq⟩ ↦ ?_⟩
  refine (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (analyticOnNhd_limitQDurrmeyer hq₀ hq₁ f) (z₀ := 0) ?_
  rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
  intro U h0U hU
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  let t : ℝ := min (1 / 2) (r / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr0)
  have ht_le : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_lt : t < r := (min_le_right _ _).trans_lt (half_lt_self hr0)
  refine ⟨(t : ℂ), hrU (by simpa [Complex.norm_real, Real.norm_of_nonneg ht_pos.le] using ht_lt),
    ?_, by simpa using ht_pos.ne'⟩
  rw [hFeq ⟨t, ht_pos.le, ht_le⟩, limitQDurrmeyer_ofReal_eq hq₀ hq₁ f ⟨t, ht_pos.le, ht_le⟩]

/-- Quantitative maximum-modulus estimate: for `0 < q < 1`, `f : C(Set.Icc (0 : ℝ) 1, ℂ)`, and
`0 ≤ r`, `maxModulus r (limitQDurrmeyer q f) ≤ ‖f‖ * ((-q; q)_∞ / (q; q)_∞) * (-r; q)_∞`. -/
theorem maxModulus_limitQDurrmeyer_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {r : ℝ} (hr : 0 ≤ r) :
    maxModulus r (limitQDurrmeyer q f) ≤
      ‖f‖ * (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q) *
        TauCeti.qPochhammerInf (-r) q := by
  have hq_real : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  have hcont : ContinuousOn (limitQDurrmeyer q f) (closedDisc r) :=
    (differentiable_limitQDurrmeyer hq₀ hq₁ f).continuous.continuousOn
  rw [maxModulus_le_iff hr hcont]
  intro z hz
  rw [mem_closedDisc] at hz
  rw [limitQDurrmeyer_eq_tsum hq₀ hq₁]
  have hmaj : Summable fun j : ℕ ↦
      (‖f‖ * (TauCeti.qPochhammerInf (-r) q * TauCeti.qPochhammerInf (-q) q)) *
        (q ^ j / TauCeti.qPochhammer q q j) :=
    (QCalculus.hasSum_inv_qPochhammer_mul_pow hq_real hq_real).summable.mul_left _
  have hterm_le : ∀ j : ℕ,
      ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (q : ℂ) ^ (n * (n + 1) / 2) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n *
          TauCeti.qPochhammer z (q : ℂ) (n + j)‖ ≤
        (‖f‖ * (TauCeti.qPochhammerInf (-r) q * TauCeti.qPochhammerInf (-q) q)) *
          (q ^ j / TauCeti.qPochhammer q q j) := fun j ↦ by
    have hden_pos : 0 < TauCeti.qPochhammer q q j := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le j
    rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      ← ofReal_qPochhammer, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    exact (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _) (pow_nonneg hq₀.le j))
      hden_pos.le) (norm_limitQDurrmeyer_inner_le hq₀ hq₁ hr hz j) (norm_nonneg _)
      (div_nonneg (mul_nonneg (norm_nonneg f) (pow_nonneg hq₀.le j))
        hden_pos.le)).trans_eq (by ring)
  have houter_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  refine (norm_tsum_le_tsum_norm houter_norm).trans
    ((houter_norm.tsum_le_tsum hterm_le hmaj).trans_eq ?_)
  rw [tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow hq_real hq_real]
  ring

/-- For `0 < q < 1` and `f : C(Set.Icc (0 : ℝ) 1, ℂ)`,
`M(r; D_{\infty, q} f) = O((-r; q)_\infty)` as `r → ∞`. -/
theorem isBigO_maxModulus_limitQDurrmeyer {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =O[Filter.atTop]
      (fun r : ℝ ↦ TauCeti.qPochhammerInf (-r) q) := by
  refine Asymptotics.IsBigO.of_bound
    (‖f‖ * (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q)) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
  rw [Real.norm_of_nonneg (maxModulus_nonneg r _),
    Real.norm_of_nonneg (qPochhammerInf_neg_nonneg' hq₀ hq₁ hr)]
  exact maxModulus_limitQDurrmeyer_le hq₀ hq₁ f hr

/-! ### Generating functions `ρ`, `g`, and global divided-difference Taylor expansion -/

/-- The auxiliary power series $\rho(z) = \sum_{j=0}^\infty \frac{f(q^j) q^j}{(q; q)_j} z^j$,
analytic on $\{z : |z| < 1/q\}$. -/
noncomputable def rhoSeries (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) : ℂ :=
  ∑' j : ℕ, Set.IccExtend zero_le_one f (q ^ j) * (q : ℂ) ^ j /
    TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * z ^ j

/-- Definitional formula for `rhoSeries`. -/
theorem rhoSeries_def (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    rhoSeries q f z =
      ∑' j : ℕ, Set.IccExtend zero_le_one f (q ^ j) * (q : ℂ) ^ j /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * z ^ j := rfl

/-- Explicit `tsum` formula for `rhoSeries` when `0 < q < 1`. -/
theorem rhoSeries_eq_tsum {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    rhoSeries q f z =
      ∑' j : ℕ, f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j /
        TauCeti.qPochhammer (q : ℂ) (q : ℂ) j * z ^ j := by
  rw [rhoSeries_def]
  exact tsum_congr fun j ↦ by rw [Set.IccExtend_of_mem zero_le_one f (q_pow_mem_Icc hq₀ hq₁ j)]

/-- Coefficient sequence of `rhoSeries q f`. -/
noncomputable def rhoCoeff (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (j : ℕ) : ℂ :=
  Set.IccExtend zero_le_one f (q ^ j) * (q : ℂ) ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j

/-- Power-series representation of `rhoSeries q f` on the open disc `Metric.ball 0 (1 / q)`. -/
theorem hasFPowerSeriesOnBall_rhoSeries {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    HasFPowerSeriesOnBall (rhoSeries q f)
      (FormalMultilinearSeries.ofScalars ℂ (rhoCoeff q f)) 0 (ENNReal.ofReal (1 / q)) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (rhoCoeff q f)
  have hinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos' hq₀ hq₁
  have hrad : ENNReal.ofReal (1 / q) ≤ p.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r' _ hr' ↦ p.le_radius_of_summable ?_
    rw [ENNReal.coe_lt_ofReal] at hr'
    have hqr_lt : q * (r' : ℝ) < 1 := by rwa [mul_comm, ← lt_div_iff₀ hq₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hqr_lt).mul_left
        (‖f‖ / TauCeti.qPochhammerInf q q))
    rw [FormalMultilinearSeries.ofScalars_norm, rhoCoeff,
      Set.IccExtend_of_mem zero_le_one f (q_pow_mem_Icc hq₀ hq₁ j),
      norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le, mul_pow]
    have h1 := ContinuousMap.norm_coe_le_norm f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩
    have h2 := norm_qPochhammer_self_ge hq₀ hq₁ j
    calc ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩‖ * q ^ j /
            ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖ * (r' : ℝ) ^ j
        ≤ ‖f‖ * q ^ j / TauCeti.qPochhammerInf q q * (r' : ℝ) ^ j := by gcongr
      _ = (‖f‖ / TauCeti.qPochhammerInf q q) * (q ^ j * (r' : ℝ) ^ j) := by ring
  refine ⟨hrad, ENNReal.ofReal_pos.mpr (div_pos one_pos hq₀), fun {y} hy ↦ ?_⟩
  rw [zero_add, rhoSeries_def]
  have hsum := p.hasSum (Metric.eball_subset_eball hrad hy)
  have hsum' : HasSum (fun j : ℕ ↦ rhoCoeff q f j * y ^ j) (p.sum y) :=
    hsum.congr_fun fun j ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  rwa [← hsum'.tsum_eq] at hsum

/-- Analyticity of `rhoSeries q f` on the open disc `Metric.ball 0 (1 / q)`. -/
theorem analyticOnNhd_rhoSeries_ball {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    AnalyticOnNhd ℂ (rhoSeries q f) (Metric.ball 0 (1 / q)) := by
  have h := (hasFPowerSeriesOnBall_rhoSeries hq₀ hq₁ f).analyticOnNhd
  rwa [Metric.eball_ofReal] at h

/-- The auxiliary generating function $g(z) = (q z; q)_\infty \rho(z)$. -/
noncomputable def auxGenFun (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) : ℂ :=
  TauCeti.qPochhammerInf ((q : ℂ) * z) (q : ℂ) * rhoSeries q f z

/-- Definitional formula for `auxGenFun`. -/
theorem auxGenFun_def (q : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    auxGenFun q f z = TauCeti.qPochhammerInf ((q : ℂ) * z) (q : ℂ) * rhoSeries q f z := rfl

/-- Analyticity propagation from `rhoSeries q f` to `auxGenFun q f` on any set `s`. -/
theorem analyticOnNhd_auxGenFun_of_rhoSeries {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {s : Set ℂ} (hs : AnalyticOnNhd ℂ (rhoSeries q f) s) :
    AnalyticOnNhd ℂ (auxGenFun q f) s := by
  have hqp : AnalyticOnNhd ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) * z) (q : ℂ)) s :=
    fun _ _ ↦ ((TauCeti.differentiable_qPochhammerInf_left (q_norm_lt_one hq₀ hq₁)).comp
      ((differentiable_const (q : ℂ)).mul differentiable_id)).differentiableOn.analyticAt
      Filter.univ_mem
  exact hqp.mul hs

/-- Analyticity of `auxGenFun q f` on `Metric.ball 0 (1 / q)`. -/
theorem analyticOnNhd_auxGenFun_ball {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    AnalyticOnNhd ℂ (auxGenFun q f) (Metric.ball 0 (1 / q)) :=
  analyticOnNhd_auxGenFun_of_rhoSeries hq₀ hq₁ f (analyticOnNhd_rhoSeries_ball hq₀ hq₁ f)

/-- Identity connecting Durrmeyer coefficients and `auxGenFun`:
`qDurrmeyerCoeff q f k = auxGenFun q f ((q : ℂ) ^ k)` for `0 < q < 1`. -/
theorem qDurrmeyerCoeff_eq_auxGenFun_pow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (k : ℕ) :
    qDurrmeyerCoeff q f k = auxGenFun q f ((q : ℂ) ^ k) := by
  have hq : ‖(q : ℂ)‖ < 1 := q_norm_lt_one hq₀ hq₁
  rw [qDurrmeyerCoeff_eq_tsum hq₀ hq₁, auxGenFun_def, rhoSeries_eq_tsum hq₀ hq₁,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q : ℂ) k,
    mul_div_cancel_left₀ _ (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k)]
  exact congrArg _ (tsum_congr fun j ↦ by
    rw [show (k + 1) * j = j + k * j by ring, pow_add, ← pow_mul, mul_comm k j]; ring)

/-- The geometric node map $j \mapsto q^j$ in $\mathbb{C}$. -/
noncomputable def qNode (q : ℝ) (j : ℕ) : ℂ := (q : ℂ) ^ j

/-- Definitional formula for `qNode`. -/
theorem qNode_def (q : ℝ) (j : ℕ) : qNode q j = (q : ℂ) ^ j := rfl

/-- Simplification lemma for `qNode`. -/
@[simp]
theorem qNode_apply (q : ℝ) (j : ℕ) : qNode q j = (q : ℂ) ^ j := rfl

/-- Divided difference `G[1; q; ...; q^k]` at the geometric nodes `qNode q`. -/
noncomputable def qDividedDiff (q : ℝ) (G : ℂ → ℂ) (k : ℕ) : ℂ :=
  FiniteDifference.dividedDiff (Finset.range (k + 1)) (qNode q) G

/-- Definitional formula for `qDividedDiff`. -/
theorem qDividedDiff_def (q : ℝ) (G : ℂ → ℂ) (k : ℕ) :
    qDividedDiff q G k = FiniteDifference.dividedDiff (Finset.range (k + 1)) (qNode q) G := rfl

private lemma prod_Ico_qNode_sub (q : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    ∏ i ∈ Finset.Ico (j + 1) (k + 1), ((q : ℂ) ^ j - (q : ℂ) ^ i) =
      (q : ℂ) ^ (j * (k - j)) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - j) := by
  rw [Finset.prod_Ico_eq_prod_range, show k + 1 - (j + 1) = k - j by omega,
    show (∏ m ∈ Finset.range (k - j), ((q : ℂ) ^ j - (q : ℂ) ^ (j + 1 + m))) =
      ∏ m ∈ Finset.range (k - j), ((q : ℂ) ^ j * (1 - (q : ℂ) * (q : ℂ) ^ m)) from
      Finset.prod_congr rfl fun m _ ↦ by rw [add_assoc, pow_add, pow_add, pow_one]; ring,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul,
    ← TauCeti.qPochhammer_def]

private lemma prod_range_qNode_sub (q : ℝ) (j : ℕ) :
    ∏ i ∈ Finset.range j, ((q : ℂ) ^ j - (q : ℂ) ^ i) =
      (-1 : ℂ) ^ j * (q : ℂ) ^ (j * (j - 1) / 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) j := by
  have hrev : ∏ i ∈ Finset.range j, ((q : ℂ) ^ j - (q : ℂ) ^ i) =
      ∏ m ∈ Finset.range j, (-((q : ℂ) ^ (j - 1 - m)) * (1 - (q : ℂ) * (q : ℂ) ^ m)) := by
    rw [← Finset.prod_range_reflect (fun m ↦ -((q : ℂ) ^ (j - 1 - m)) *
      (1 - (q : ℂ) * (q : ℂ) ^ m)) j]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi
    rw [show j - 1 - (j - 1 - i) = i by omega, ← pow_succ' (q : ℂ) (j - 1 - i),
      show (j - 1 - i) + 1 = j - i by omega, show (q : ℂ) ^ j = (q : ℂ) ^ (i + (j - i)) by
        congr 1; omega, pow_add]
    ring
  rw [hrev, show (∏ m ∈ Finset.range j, (-((q : ℂ) ^ (j - 1 - m)) * (1 - (q : ℂ) * (q : ℂ) ^ m))) =
      (∏ _m ∈ Finset.range j, (-1 : ℂ)) * (∏ m ∈ Finset.range j, (q : ℂ) ^ (j - 1 - m)) *
        (∏ m ∈ Finset.range j, (1 - (q : ℂ) * (q : ℂ) ^ m)) by
      simp_rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring,
    Finset.prod_const, Finset.card_range, ← TauCeti.qPochhammer_def,
    Finset.prod_pow_eq_pow_sum, Finset.sum_range_reflect (fun i : ℕ ↦ i) j, Finset.sum_range_id]

/-- For `0 < q < 1`, the geometric node sequence `qNode q` (`j ↦ q ^ j`) is injective. -/
theorem injective_qNode {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Function.Injective (qNode q) := fun i j hij ↦ by
  have hnorm : q ^ i = q ^ j := by
    simpa [qNode_def, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le] using
      congrArg norm hij
  exact (pow_right_strictAnti₀ hq₀ hq₁).injective hnorm

/-- Explicit closed form for the Lagrange nodal weight at geometric nodes `qNode q` on
`Finset.range (k + 1)` for `0 < q < 1` and `j ≤ k`. -/
theorem nodalWeight_qNode_range {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {j k : ℕ} (hjk : j ≤ k) :
    FiniteDifference.nodalWeight (Finset.range (k + 1)) (qNode q) j =
      (-1 : ℂ) ^ j / ((q : ℂ) ^ (j * (j - 1) / 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
        (q : ℂ) ^ (j * (k - j)) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - j)) := by
  have hq : ‖(q : ℂ)‖ < 1 := q_norm_lt_one hq₀ hq₁
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq₀.ne'
  have hden : (q : ℂ) ^ (j * (j - 1) / 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
      (q : ℂ) ^ (j * (k - j)) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq_ne)
      (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j)) (pow_ne_zero _ hq_ne))
      (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k - j))
  rw [FiniteDifference.nodalWeight_eq_inv_prod, show (Finset.range (k + 1)).erase j =
    Finset.range j ∪ Finset.Ico (j + 1) (k + 1) by
      ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
  simp_rw [qNode_apply]
  rw [prod_range_qNode_sub q j, prod_Ico_qNode_sub q hjk, eq_div_iff hden, inv_mul_eq_iff_eq_mul₀]
  · have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (q : ℂ) ^ (j * (j - 1) / 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
            (q : ℂ) ^ (j * (k - j)) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - j)
        = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
            ((q : ℂ) ^ (j * (j - 1) / 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
              (q : ℂ) ^ (j * (k - j)) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - j)) := by
          rw [hsq, one_mul]
      _ = _ := by ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero j (by norm_num))
      (pow_ne_zero _ hq_ne)) (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j))
      (mul_ne_zero (pow_ne_zero _ hq_ne)
        (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k - j)))

/-- Explicit finite-sum formula for `qDividedDiff q G k` when `0 < q < 1`. -/
theorem qDividedDiff_eq_sum {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (G : ℂ → ℂ) (k : ℕ) :
    qDividedDiff q G k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j * G ((q : ℂ) ^ j) /
          ((q : ℂ) ^ (j * (j - 1) / 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) j *
            (q : ℂ) ^ (j * (k - j)) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - j)) := by
  rw [qDividedDiff_def, FiniteDifference.dividedDiff_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [qNode_apply, nodalWeight_qNode_range hq₀ hq₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ring

private lemma hexp_cauchy {m k : ℕ} (hmk : m ≤ k) :
    (k - m).choose 2 + m * (m - 1) / 2 + m * (k - m) = k * (k - 1) / 2 := by
  rw [Nat.choose_two_right]
  rcases m.even_mul_pred_self.two_dvd with ⟨a, ha⟩
  rcases (k - m).even_mul_pred_self.two_dvd with ⟨b, hb⟩
  rcases k.even_mul_pred_self.two_dvd with ⟨c, hc⟩
  rw [ha, hb, hc, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide),
    Nat.mul_div_right _ (by decide)]
  have h2eq : 2 * b + 2 * a + 2 * (m * (k - m)) = 2 * c := by
    rw [← hb, ← ha, ← hc]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    rw [Nat.add_sub_cancel_left]
    cases m with
    | zero => simp
    | succ m =>
      cases d with
      | zero => simp
      | succ d =>
        rw [show m + 1 - 1 = m from rfl, show d + 1 - 1 = d from rfl,
          show m + 1 + (d + 1) - 1 = m + d + 1 by omega]; ring
  omega

private lemma cauchy_dividedDiff_term_eq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (w : ℂ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ m * (q : ℂ) ^ m.choose 2 * w ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m) *
          (auxGenFun q f ((q : ℂ) ^ (k - m)) * w ^ (k - m) /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - m)) =
      (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) * qDividedDiff q (auxGenFun q f) k * w ^ k := by
  have hq : ‖(q : ℂ)‖ < 1 := q_norm_lt_one hq₀ hq₁
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq₀.ne'
  rw [qDividedDiff_eq_sum hq₀ hq₁, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_range_reflect _ (k + 1)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [show k + 1 - 1 - m = k - m by omega, show k - (k - m) = m by omega]
  have h1 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have h2 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k - m)
  have hpow_w : w ^ (k - m) * w ^ m = w ^ k := by rw [← pow_add, Nat.sub_add_cancel hmk]
  have hpow_neg1 : (-1 : ℂ) ^ (k - m) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ m := by
    have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℂ) ^ (k - m) = (-1 : ℂ) ^ (k - m) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) := by
          rw [hsq, mul_one]
      _ = (-1 : ℂ) ^ k * (-1 : ℂ) ^ m := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmk]
  have hqpow : (q : ℂ) ^ (k * (k - 1) / 2) =
      (q : ℂ) ^ (k - m).choose 2 * (q : ℂ) ^ (m * (m - 1) / 2) * (q : ℂ) ^ (m * (k - m)) := by
    rw [← pow_add, ← pow_add, hexp_cauchy hmk]
  have hq_exp : (q : ℂ) ^ (m * (m - 1) / 2) ≠ 0 := pow_ne_zero _ hq_ne
  have hq_exp2 : (q : ℂ) ^ (m * (k - m)) ≠ 0 := pow_ne_zero _ hq_ne
  rw [hpow_neg1]
  calc ((-1 : ℂ) ^ k * (-1 : ℂ) ^ m * (q : ℂ) ^ (k - m).choose 2 * w ^ (k - m) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - m)) *
        (auxGenFun q f ((q : ℂ) ^ m) * w ^ m / TauCeti.qPochhammer (q : ℂ) (q : ℂ) m)
      = (-1 : ℂ) ^ k * (-1 : ℂ) ^ m *
          ((q : ℂ) ^ (k - m).choose 2 * (q : ℂ) ^ (m * (m - 1) / 2) * (q : ℂ) ^ (m * (k - m))) *
          auxGenFun q f ((q : ℂ) ^ m) * (w ^ (k - m) * w ^ m) /
          ((q : ℂ) ^ (m * (m - 1) / 2) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) m *
            (q : ℂ) ^ (m * (k - m)) * TauCeti.qPochhammer (q : ℂ) (q : ℂ) (k - m)) := by
          field_simp [h1, h2, hq_exp, hq_exp2]
    _ = _ := by rw [← hqpow, hpow_w]; ring

private lemma summable_norm_auxGenFun_pow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun j : ℕ ↦ ‖auxGenFun q f ((q : ℂ) ^ j) * w ^ j /
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖ := by
  have hinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos' hq₀ hq₁
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left
      (‖f‖ / TauCeti.qPochhammerInf q q))
  rw [← qDurrmeyerCoeff_eq_auxGenFun_pow hq₀ hq₁, norm_div, norm_mul, norm_pow]
  have hA := norm_qDurrmeyerCoeff_le hq₀ hq₁ f j
  have hden := norm_qPochhammer_self_ge hq₀ hq₁ j
  calc ‖qDurrmeyerCoeff q f j‖ * ‖w‖ ^ j / ‖TauCeti.qPochhammer (q : ℂ) (q : ℂ) j‖
      ≤ ‖f‖ * ‖w‖ ^ j / TauCeti.qPochhammerInf q q := by gcongr
    _ = (‖f‖ / TauCeti.qPochhammerInf q q) * ‖w‖ ^ j := by ring

private lemma summable_dividedDiff_on_ball {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
      qDividedDiff q (auxGenFun q f) k * w ^ k :=
  ((hasSum_sum_range_mul_of_summable_norm
    (QCalculus.summable_norm_euler_qPochhammerInf (q_norm_lt_one hq₀ hq₁) w)
    (summable_norm_auxGenFun_pow hq₀ hq₁ f hw)).summable).congr fun k ↦
    cauchy_dividedDiff_term_eq hq₀ hq₁ f w k

private lemma limitQDurrmeyer_eq_tsum_dividedDiff_on_ball {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {z : ℂ} (hz : ‖z‖ < 1) :
    limitQDurrmeyer q f z =
      ∑' k : ℕ, (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
        qDividedDiff q (auxGenFun q f) k * z ^ k := by
  have hq : ‖(q : ℂ)‖ < 1 := q_norm_lt_one hq₀ hq₁
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (QCalculus.summable_norm_euler_qPochhammerInf hq z) (summable_norm_auxGenFun_pow hq₀ hq₁ f hz)
  have hright_eq :
      (∑' j : ℕ, auxGenFun q f ((q : ℂ) ^ j) * z ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j) =
        ∑' k : ℕ, qDurrmeyerCoeff q f k * z ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k :=
    tsum_congr fun k ↦ by rw [← qDurrmeyerCoeff_eq_auxGenFun_pow hq₀ hq₁]
  rw [limitQDurrmeyer_eq_tsum_on_ball hq₀ hq₁ f hz,
    show (∑' k : ℕ, qDurrmeyerCoeff q f k * qDurrmeyerBasis q k z) =
        TauCeti.qPochhammerInf z (q : ℂ) *
          ∑' k : ℕ, qDurrmeyerCoeff q f k * z ^ k / TauCeti.qPochhammer (q : ℂ) (q : ℂ) k by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [qDurrmeyerBasis_def]; ring,
    ← QCalculus.tsum_euler_qPochhammerInf hq z, ← hright_eq, hcauchy]
  exact tsum_congr fun k ↦ cauchy_dividedDiff_term_eq hq₀ hq₁ f z k

/-- Global Newton divided-difference Taylor series (`HasSum` form): for `0 < q < 1`,
`f : C(Set.Icc (0 : ℝ) 1, ℂ)`, and every `z : ℂ`, the entire function `limitQDurrmeyer q f z`
equals the convergent series
`∑' k, (-1)^k * q^(k*(k-1)/2) * qDividedDiff q (auxGenFun q f) k * z^k`. -/
theorem hasSum_limitQDurrmeyer_dividedDiff {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
      qDividedDiff q (auxGenFun q f) k * z ^ k) (limitQDurrmeyer q f z) := by
  let c : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
    qDividedDiff q (auxGenFun q f) k
  let P : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hD_diff := differentiable_limitQDurrmeyer hq₀ hq₁ f
  have hrad : (1 : ENNReal) ≤ P.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r' _ hr' ↦ P.le_radius_of_summable ?_
    rw [ENNReal.coe_lt_one_iff] at hr'
    have hs := summable_dividedDiff_on_ball hq₀ hq₁ f (w := (r' : ℂ)) (by simpa using hr')
    refine (summable_norm_iff.mpr hs).congr fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp [c, Complex.norm_real]
  have hP_ball : HasFPowerSeriesOnBall (limitQDurrmeyer q f) P 0 1 := by
    refine ⟨hrad, one_pos, fun {w} hw ↦ ?_⟩
    rw [zero_add]
    have hw' : ‖w‖ < 1 := by
      rwa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
        coe_nnNorm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at hw
    rw [limitQDurrmeyer_eq_tsum_dividedDiff_on_ball hq₀ hq₁ f hw']
    exact (summable_dividedDiff_on_ball hq₀ hq₁ f hw').hasSum.congr_fun fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hc_eq : ∀ k : ℕ,
      (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k (limitQDurrmeyer q f) 0 = c k := fun k ↦ by
    have hit := hP_ball.iteratedFDeriv_eq_sum_of_completeSpace (n := k) (fun _ ↦ (1 : ℂ))
    rw [← iteratedDeriv_eq_iteratedFDeriv] at hit
    have hperm : (∑ _σ : Equiv.Perm (Fin k), P k fun _ ↦ (1 : ℂ)) =
        (Nat.factorial k : ℂ) * c k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    rw [hit, hperm]
    have hk_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk_ne]
  refine (Complex.hasSum_taylorSeries_of_entire hD_diff 0 z).congr_fun fun k ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_comm ((Nat.factorial k : ℂ)⁻¹) (z ^ k), mul_assoc (z ^ k), hc_eq k, mul_comm]

/-- Global Newton divided-difference Taylor series (`tsum` form): for `0 < q < 1`,
`f : C(Set.Icc (0 : ℝ) 1, ℂ)`, and every `z : ℂ`,
`limitQDurrmeyer q f z = ∑' k, (-1)^k * q^(k*(k-1)/2) * qDividedDiff q (auxGenFun q f) k * z^k`.
-/
theorem limitQDurrmeyer_eq_tsum_dividedDiff {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    limitQDurrmeyer q f z =
      ∑' k : ℕ, (-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
        qDividedDiff q (auxGenFun q f) k * z ^ k :=
  (hasSum_limitQDurrmeyer_dividedDiff hq₀ hq₁ f z).tsum_eq.symm

end Papers.arxiv_2401_01109
