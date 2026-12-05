module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Hoang, Kabe Moen, Carlos Pérez, "A new
   look at subrepresentation formulas", arXiv:2406.13772 (v1), https://arxiv.org/abs/2406.13772.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import Papers.arxiv_2406_13772.Subrepresentation

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import PaperLib.Analysis.MetricMeasure.MaximalFunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Doubling Weights, Hedberg Interpolation, and Weighted Sobolev Inequalities

Formalization of Section 4 (*Consequences of our main results*) of Cong Hoang, Kabe Moen, and
Carlos Pérez, *"A new look at subrepresentation formulas"*, `arXiv:2406.13772v1`, in Lean with
standard axioms:

1. **Doubling weight APIs** (lines 920–922): equivalence between open-ball doubling and
   `MeasureTheory.IsDoublingMeasureWith` on `volume.withDensity w`, dyadic ball iteration, and
   Muckenhoupt $A_1$ doubling instantiation.
2. **Hedberg splitting and pointwise interpolation** (Theorem 4.1, lines 1075–1111): inner and
   outer dyadic annuli decomposition of $T_w g(x)$ at scale $R > 0$ using doubling, Hölder's
   inequality, and the lower Ahlfors bound $w(B(x, r)) \ge c r^d$ ($1 < p < d$), optimized over
   $R > 0$ in $[0, \infty]$.
3. **Theorem 4.1 (`\label{TwLpLq}`, lines 959–969, 1110–1118)**: strong-type $(p, q)$ boundedness
   of $T_w : L^p(w) \to L^q(w)$ for $1 < p < d$, $1 / p - 1 / q = 1 / d$, $d > 1$.
4. **Remark 4.2 (lines 973–981)**: $w(x) = \|x\|^{-1/2}$ on $\mathbb{R}^1$ is in $A_1$ and
   globally doubling, yet fails every lower Ahlfors condition $w(B(x, r)) \ge c r^d$ ($c, d > 0$).
5. **Lebesgue differentiation equivalence ($d = n$) and Corollary 4.3 (lines 985–997)**: equivalence
   between $(w\mathrm{d}y)(B(x, r)) \ge c r^n$ and $w(x) \ge c / |B(0, 1)|$ a.e. via Besicovitch
   differentiation, yielding $T_w : L^p(w) \to L^{p^*}(w)$ boundedness.
6. **Line 1004–1005 $A_1$ ball-scaling repair ($\lambda \ge 1$) and counterexample
   ($0 < \lambda < 1$)**: proof of $(w\mathrm{d}x)(B(x, \lambda r)) \le \lambda^n [w]_{A_1}
   (w\mathrm{d}x)(B(x, r))$ for $\lambda \ge 1$ and counterexample on $\mathbb{R}^2$ via
   $w(y) = \|y\|^{-1}$ for $0 < \lambda < 1$.
7. **Corollary 4.4 (lines 1007–1017) and witness on $\mathbb{R}^3$**: $A_1$-weighted Sobolev
   inequality $\|f\|_{L^{p^*}(w)} \le C \|\nabla f\|_{L^p(w)}$ for compactly supported Lipschitz
   and $C^\infty_c(\mathbb{R}^n)$ functions ($n \ge 2$, $w \ge c > 0$ a.e.), plus a nontrivial
   witness on $\mathbb{R}^3$ ($p = 2$, $p^* = 6$).

## Source correspondence & errata

* `main.tex` (`arXiv:2406.13772v1`), Section 4 (lines 918–1118).
* Lines 1004–1005 erratum: `w(B(x, \lambda r)) \le \lambda^n [w]_{A_1} w(B(x, r))` holds for
  `\lambda \ge 1` (`withDensity_ball_mul_le_of_isMuckenhouptOne_ge_one`) but fails for
  `0 < \lambda < 1` (`exists_counterexample_muckenhouptOne_ball_scaling_lt_one`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient NNReal Pointwise Topology

namespace Papers.arxiv_2406_13772

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Doubling Weight APIs -/

section DoublingWeights

/-- Open-ball doubling on `volume.withDensity w` implies global closed-ball doubling
`MeasureTheory.IsDoublingMeasureWith (K ^ 2) (volume.withDensity w)`. -/
theorem isDoublingMeasureWith_withDensity_of_ball_two_mul_le {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {K : ℝ≥0}
    (h : ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      (volume.withDensity w) (Metric.ball x (2 * r)) ≤
        (K : ℝ≥0∞) * (volume.withDensity w) (Metric.ball x r)) :
    MeasureTheory.IsDoublingMeasureWith (K ^ 2) (volume.withDensity w) :=
  MeasureTheory.isDoublingMeasureWith_of_ball_two_mul_le h

/-- Global closed-ball doubling `MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w)`
implies open-ball doubling with constant `D ^ 2`. -/
theorem withDensity_ball_two_mul_le_of_isDoublingMeasureWith {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {D : ℝ≥0}
    (h : MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w))
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (volume.withDensity w) (Metric.ball x (2 * r)) ≤
      (D : ℝ≥0∞) ^ 2 * (volume.withDensity w) (Metric.ball x r) :=
  h.measure_ball_two_mul_le x hr

/-- Dyadic iteration of open-ball doubling for `volume.withDensity w`. -/
theorem withDensity_ball_two_pow_mul_le_of_isDoublingMeasureWith {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {D : ℝ≥0}
    (h : MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (volume.withDensity w) (Metric.ball x ((2 : ℝ) ^ k * r)) ≤
      ((D : ℝ≥0∞) ^ 2) ^ k * (volume.withDensity w) (Metric.ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (volume.withDensity w) (Metric.ball x ((2 : ℝ) ^ (k + 1) * r))
        = (volume.withDensity w) (Metric.ball x (2 * ((2 : ℝ) ^ k * r))) := by
          rw [pow_succ', mul_assoc]
      _ ≤ (D : ℝ≥0∞) ^ 2 * (volume.withDensity w) (Metric.ball x ((2 : ℝ) ^ k * r)) :=
          withDensity_ball_two_mul_le_of_isDoublingMeasureWith h x (by positivity)
      _ ≤ ((D : ℝ≥0∞) ^ 2) ^ (k + 1) * (volume.withDensity w) (Metric.ball x r) := by
          conv_rhs => rw [pow_succ', mul_assoc]
          exact mul_le_mul_right ih _

/-- Every Muckenhoupt $A_1$ weight $w$ on $\mathbb{R}^n$ induces a globally doubling measure
`volume.withDensity w`. -/
theorem isDoublingMeasureWith_withDensity_of_isMuckenhouptOne {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w) :
    MeasureTheory.IsDoublingMeasureWith
      (((ENNReal.ofReal ((2 : ℝ) ^ n) *
          MeasureTheory.muckenhouptOneConst volume w).toNNReal) ^ 2)
      (volume.withDensity w) := by
  have hC_top : ENNReal.ofReal ((2 : ℝ) ^ n) * MeasureTheory.muckenhouptOneConst volume w ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2.ne
  refine isDoublingMeasureWith_withDensity_of_ball_two_mul_le fun x {r} hr ↦ ?_
  rw [ENNReal.coe_toNNReal hC_top]; exact withDensity_ball_two_mul_le_of_isMuckenhouptOne hw x hr

end DoublingWeights

/-! ### 2. Hedberg Splitting and Pointwise Interpolation (`Theorem 4.1`) -/

section HedbergInterpolation

private lemma nontrivial_euc_of_one_le {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Euc n) :=
  (Module.finrank_pos_iff (R := ℝ) (M := Euc n)).mp (by rw [finrank_euclideanSpace_fin]; omega)

private lemma withDensity_singleton_eq_zero {n : ℕ} (hn : 1 ≤ n) (w : Euc n → ℝ≥0∞) (x : Euc n) :
    (volume.withDensity w) ({x} : Set (Euc n)) = 0 := by
  have := nontrivial_euc_of_one_le hn
  rw [withDensity_apply _ (measurableSet_singleton x),
    setLIntegral_measure_zero _ _ (measure_singleton x)]

private lemma withDensity_ball_pos_of_lowerAhlfors {n : ℕ} {w : Euc n → ℝ≥0∞} {c d : ℝ}
    (hc : 0 < c) (h_ahlfors : ∀ (x : Euc n) (r : ℝ), 0 < r →
      ENNReal.ofReal (c * r ^ d) ≤ (volume.withDensity w) (Metric.ball x r))
    (x : Euc n) {r : ℝ} (hr : 0 < r) : 0 < (volume.withDensity w) (Metric.ball x r) :=
  (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hr d))).trans_le (h_ahlfors x r hr)

private lemma withDensity_ball_lt_top_of_exists_lt_top {n : ℕ} {w : Euc n → ℝ≥0∞} {D : ℝ≥0}
    (hD : MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w))
    {x : Euc n} {r₀ : ℝ} (hr₀ : 0 < r₀) (hfin₀ : (volume.withDensity w) (Metric.ball x r₀) < ∞)
    {r : ℝ} (_hr : 0 < r) : (volume.withDensity w) (Metric.ball x r) < ∞ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / r₀) one_lt_two
  exact (measure_mono (ball_subset_ball ((div_lt_iff₀ hr₀).mp hk).le)).trans_lt
    ((withDensity_ball_two_pow_mul_le_of_isDoublingMeasureWith hD k x hr₀).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)) hfin₀))

private lemma ePotentialOp_eq_zero_of_forall_ball_eq_top {n : ℕ} {w : Euc n → ℝ≥0∞}
    (g : Euc n → ℝ≥0∞) {x : Euc n}
    (htop : ∀ {r : ℝ}, 0 < r → (volume.withDensity w) (Metric.ball x r) = ∞) :
    ePotentialOp w g x = 0 := by
  rw [ePotentialOp_apply]; refine (lintegral_congr_ae (.of_forall fun y ↦ ?_)).trans lintegral_zero
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [htop (norm_sub_pos_iff.mpr (Ne.symm hyx))]

private lemma ePotentialOp_eq_zero_of_ae_zero {n : ℕ} {w : Euc n → ℝ≥0∞} {g : Euc n → ℝ≥0∞}
    (hg0 : g =ᵐ[volume.withDensity w] 0) (x : Euc n) : ePotentialOp w g x = 0 := by
  rw [ePotentialOp_apply]
  exact (lintegral_congr_ae (hg0.mono fun _ hy ↦ by simp [hy])).trans lintegral_zero

private lemma ae_zero_of_maximalFunction_eq_zero {n : ℕ} {w : Euc n → ℝ≥0∞} {g : Euc n → ℝ≥0∞}
    (hg : AEMeasurable g (volume.withDensity w))
    {x : Euc n} (hfin : ∀ {r : ℝ}, 0 < r → (volume.withDensity w) (Metric.ball x r) < ∞)
    (hM0 : TauCeti.maximalFunction (volume.withDensity w) g x = 0) :
    g =ᵐ[volume.withDensity w] 0 := by
  set μw := volume.withDensity w
  have hball0 : ∀ k : ℕ, ∫⁻ y in Metric.ball x ((k : ℝ) + 1), g y ∂μw = 0 := fun k ↦ by
    have hr : 0 < (k : ℝ) + 1 := by positivity
    have havg0 : ⨍⁻ y in Metric.ball x ((k : ℝ) + 1), g y ∂μw = 0 := le_zero_iff.mp
      (hM0 ▸ by simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_maximalFunction μw g x hr)
    rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at havg0; exact havg0.resolve_right (hfin hr).ne
  have hcov : (univ : Set (Euc n)) = ⋃ k : ℕ, Metric.ball x ((k : ℝ) + 1) := by
    ext y; simp only [mem_univ, mem_iUnion, mem_ball, true_iff]
    obtain ⟨k, hk⟩ := exists_nat_gt (dist y x); exact ⟨k, hk.trans (by linarith)⟩
  rw [← lintegral_eq_zero_iff' hg, ← setLIntegral_univ, hcov]
  exact le_zero_iff.mp ((lintegral_iUnion_le _ _).trans_eq (by simp [hball0]))

private lemma ball_subset_singleton_union_dyadic_annuli {n : ℕ} (x : Euc n) (R : ℝ) :
    Metric.ball x R ⊆ {x} ∪
      ⋃ k : ℕ, Metric.ball x (R / (2 : ℝ) ^ k) \ Metric.ball x (R / (2 : ℝ) ^ (k + 1)) := by
  intro y hy; by_cases hyx : y = x
  · exact Or.inl hyx
  · right; have hd_pos : 0 < dist y x := dist_pos.mpr hyx
    have hex : ∃ m : ℕ, R / (2 : ℝ) ^ (m + 1) ≤ dist y x := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / dist y x) one_lt_two; refine ⟨k, ?_⟩
      rw [div_le_iff₀ (pow_pos two_pos (k + 1)), ← div_le_iff₀' hd_pos]
      exact hk.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
    classical
    let m := Nat.find hex
    refine mem_iUnion.mpr ⟨m, ?_, not_lt.mpr (Nat.find_spec hex)⟩
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [hm0]; simpa using hy
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [hm']; exact not_le.mp (Nat.find_min hex (by omega))

private lemma compl_ball_subset_dyadic_annuli {n : ℕ} (x : Euc n) {R : ℝ} (hR : 0 < R) :
    (Metric.ball x R)ᶜ ⊆
      ⋃ k : ℕ, Metric.ball x ((2 : ℝ) ^ (k + 1) * R) \ Metric.ball x ((2 : ℝ) ^ k * R) := by
  intro y hy; rw [mem_compl_iff, mem_ball, not_lt] at hy
  have hex : ∃ m : ℕ, dist y x < (2 : ℝ) ^ (m + 1) * R := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist y x / R) one_lt_two; refine ⟨k, ?_⟩
    rw [← div_lt_iff₀ hR]; exact hk.trans_le (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
  classical
  let m := Nat.find hex
  refine mem_iUnion.mpr ⟨m, Nat.find_spec hex, ?_⟩
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [hm0]; simpa using hy
  · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [hm']; exact Nat.find_min hex (by omega)

private lemma lintegral_ball_ePotentialOp_le {n : ℕ} (hn : 1 ≤ n) {w : Euc n → ℝ≥0∞} {D : ℝ≥0}
    (hD : MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w)) {x : Euc n}
    (hpos : ∀ {r : ℝ}, 0 < r → 0 < (volume.withDensity w) (Metric.ball x r))
    (hfin : ∀ {r : ℝ}, 0 < r → (volume.withDensity w) (Metric.ball x r) < ∞)
    {g : Euc n → ℝ≥0∞} (hg : AEMeasurable g (volume.withDensity w)) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in Metric.ball x R,
        ENNReal.ofReal ‖x - y‖ / (volume.withDensity w) (Metric.ball x ‖x - y‖) * g y
      ∂(volume.withDensity w) ≤
      2 * (D : ℝ≥0∞) ^ 2 * ENNReal.ofReal R *
        TauCeti.maximalFunction (volume.withDensity w) g x := by
  set μw := volume.withDensity w
  set F : Euc n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ‖x - y‖ / μw (Metric.ball x ‖x - y‖) * g y
  let rn : ℕ → ℝ := fun k ↦ R / (2 : ℝ) ^ k
  have hrn_pos : ∀ k, 0 < rn k := fun k ↦ div_pos hR (pow_pos two_pos k)
  have hshell : ∀ k : ℕ, ∫⁻ y in Metric.ball x (rn k) \ Metric.ball x (rn (k + 1)), F y ∂μw ≤
      ((D : ℝ≥0∞) ^ 2 * ENNReal.ofReal R * TauCeti.maximalFunction μw g x) *
        (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    set S := Metric.ball x (rn k) \ Metric.ball x (rn (k + 1))
    have hr1 : 0 < rn (k + 1) := hrn_pos (k + 1)
    have h2r1 : 2 * rn (k + 1) = rn k := by dsimp [rn]; rw [pow_succ']; field_simp
    have hpt : ∀ y ∈ S, F y ≤ (ENNReal.ofReal (rn k) / μw (Metric.ball x (rn (k + 1)))) * g y :=
      fun y ⟨hy_in, hy_out⟩ ↦ by
        rw [mem_ball, dist_comm, dist_eq_norm] at hy_in hy_out; push Not at hy_out
        exact mul_le_mul_left (ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hy_in.le)
          (measure_mono (ball_subset_ball hy_out))) _
    have hdbl : μw (Metric.ball x (rn k)) ≤ (D : ℝ≥0∞) ^ 2 * μw (Metric.ball x (rn (k + 1))) :=
      h2r1 ▸ withDensity_ball_two_mul_le_of_isDoublingMeasureWith hD x hr1
    have hinv_le : (μw (Metric.ball x (rn (k + 1))))⁻¹ ≤
        (D : ℝ≥0∞) ^ 2 * (μw (Metric.ball x (rn k)))⁻¹ := by
      rw [← ENNReal.mul_le_mul_iff_left (hpos hr1).ne' (hfin hr1).ne,
        ENNReal.inv_mul_cancel (hpos hr1).ne' (hfin hr1).ne,
        ← ENNReal.inv_mul_cancel (hpos (hrn_pos k)).ne' (hfin (hrn_pos k)).ne]
      exact (mul_le_mul_right hdbl _).trans_eq (by ring)
    have hrnk_eq : ENNReal.ofReal (rn k) = ENNReal.ofReal R * (2⁻¹ : ℝ≥0∞) ^ k := by
      dsimp [rn]; rw [div_eq_mul_inv, ENNReal.ofReal_mul hR.le, ← inv_pow,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    calc ∫⁻ y in S, F y ∂μw
        ≤ (ENNReal.ofReal (rn k) / μw (Metric.ball x (rn (k + 1)))) * ∫⁻ y in S, g y ∂μw := by
          rw [← lintegral_const_mul'' _ hg.restrict]
          exact setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
      _ ≤ (ENNReal.ofReal (rn k) * ((D : ℝ≥0∞) ^ 2 * (μw (Metric.ball x (rn k)))⁻¹)) *
            ∫⁻ y in Metric.ball x (rn k), g y ∂μw := by
          rw [ENNReal.div_eq_inv_mul, mul_comm (ENNReal.ofReal (rn k))]
          exact mul_le_mul (mul_le_mul_left hinv_le _) (lintegral_mono_set sdiff_subset)
            zero_le zero_le
      _ = (D : ℝ≥0∞) ^ 2 * ENNReal.ofReal (rn k) * ⨍⁻ y in Metric.ball x (rn k), g y ∂μw := by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul]; ring
      _ ≤ (D : ℝ≥0∞) ^ 2 * ENNReal.ofReal (rn k) * TauCeti.maximalFunction μw g x := by
          gcongr; simpa only [eNorm_eq_self] using
            TauCeti.setLAverage_le_maximalFunction μw g x (hrn_pos k)
      _ = ((D : ℝ≥0∞) ^ 2 * ENNReal.ofReal R * TauCeti.maximalFunction μw g x) *
            (2⁻¹ : ℝ≥0∞) ^ k := by rw [hrnk_eq]; ring
  calc ∫⁻ y in Metric.ball x R, F y ∂μw
      ≤ ∫⁻ y in {x}, F y ∂μw +
          ∫⁻ y in ⋃ k : ℕ, Metric.ball x (rn k) \ Metric.ball x (rn (k + 1)), F y ∂μw :=
        (lintegral_mono_set (ball_subset_singleton_union_dyadic_annuli x R)).trans
          (lintegral_union_le _ _ _)
    _ ≤ ((D : ℝ≥0∞) ^ 2 * ENNReal.ofReal R * TauCeti.maximalFunction μw g x) *
          ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
        rw [setLIntegral_measure_zero _ _ (withDensity_singleton_eq_zero hn w x), zero_add,
          ← ENNReal.tsum_mul_left]
        exact (lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell)
    _ = 2 * (D : ℝ≥0∞) ^ 2 * ENNReal.ofReal R * TauCeti.maximalFunction μw g x := by
        rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]; ring

private lemma lintegral_compl_ball_ePotentialOp_le {n : ℕ} {w : Euc n → ℝ≥0∞} {D : ℝ≥0}
    (hD : MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w))
    {d p c : ℝ} (hp : 1 < p) (hpd : p < d) (hc : 0 < c)
    (h_ahlfors : ∀ (x : Euc n) (r : ℝ), 0 < r →
      ENNReal.ofReal (c * r ^ d) ≤ (volume.withDensity w) (Metric.ball x r))
    {x : Euc n} (hfin : ∀ {r : ℝ}, 0 < r → (volume.withDensity w) (Metric.ball x r) < ∞)
    {g : Euc n → ℝ≥0∞} (hg : AEMeasurable g (volume.withDensity w)) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in (Metric.ball x R)ᶜ,
        ENNReal.ofReal ‖x - y‖ / (volume.withDensity w) (Metric.ball x ‖x - y‖) * g y
      ∂(volume.withDensity w) ≤
      ((D : ℝ≥0∞) ^ (2 / (p / (p - 1))) *
        ENNReal.ofReal (2 * c ^ (-(1 / p)) * (1 - (2 : ℝ) ^ (1 - d / p))⁻¹)) *
        ENNReal.ofReal (R ^ (1 - d / p)) * eLpNorm g (ENNReal.ofReal p) (volume.withDensity w) := by
  set μw := volume.withDensity w
  set F : Euc n → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ‖x - y‖ / μw (Metric.ball x ‖x - y‖) * g y
  set p' : ℝ := p / (p - 1)
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp'_pos : 0 < p' := div_pos hp_pos (sub_pos.mpr hp)
  have hqp : p'.HolderConjugate p := ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).symm
  have h1_sub_inv_p' : 1 / p' - 1 = -(1 / p) := by
    have := hqp.inv_add_inv_eq_one; simp only [one_div]; linarith
  have hexp_neg : 1 - d / p < 0 := by linarith [(one_lt_div hp_pos).mpr hpd]
  have hq_lt_one : (2 : ℝ) ^ (1 - d / p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp_neg
  have hq_pos : 0 < (2 : ℝ) ^ (1 - d / p) := Real.rpow_pos_of_pos two_pos _
  have hnorm_g : (∫⁻ y, g y ^ p ∂μw) ^ (1 / p) = eLpNorm g (ENNReal.ofReal p) μw := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
    simp only [eNorm_eq_self]
  let rf : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * R
  have hrf_pos : ∀ k, 0 < rf k := fun k ↦ mul_pos (pow_pos two_pos k) hR
  have hshell : ∀ k : ℕ, ∫⁻ y in Metric.ball x (rf (k + 1)) \ Metric.ball x (rf k), F y ∂μw ≤
      ((D : ℝ≥0∞) ^ (2 / p') * ENNReal.ofReal (2 * c ^ (-(1 / p))) *
        ENNReal.ofReal (R ^ (1 - d / p)) * eLpNorm g (ENNReal.ofReal p) μw) *
        ENNReal.ofReal ((2 : ℝ) ^ (1 - d / p)) ^ k := fun k ↦ by
    set S := Metric.ball x (rf (k + 1)) \ Metric.ball x (rf k)
    have hrk : 0 < rf k := hrf_pos k
    have h2rk : 2 * rf k = rf (k + 1) := by dsimp [rf]; rw [pow_succ']; ring
    have hpt : ∀ y ∈ S, F y ≤ (ENNReal.ofReal (2 * rf k) / μw (Metric.ball x (rf k))) * g y :=
      fun y ⟨hy_in, hy_out⟩ ↦ by
        rw [mem_ball, dist_comm, dist_eq_norm, ← h2rk] at hy_in
        rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hy_out
        exact mul_le_mul_left (ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hy_in.le)
          (measure_mono (ball_subset_ball hy_out))) _
    have hhold : ∫⁻ y in S, g y ∂μw ≤
        (μw (Metric.ball x (2 * rf k))) ^ (1 / p') * eLpNorm g (ENNReal.ofReal p) μw := by
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μw.restrict S) hqp
        (f := fun _ : Euc n ↦ (1 : ℝ≥0∞)) aemeasurable_const hg.restrict
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, setLIntegral_const] at h1
      refine h1.trans (mul_le_mul (ENNReal.rpow_le_rpow
        (measure_mono (sdiff_subset.trans (by rw [h2rk]))) (by positivity)) ?_ zero_le zero_le)
      rw [← hnorm_g]; exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
    have hdbl_rpow : (μw (Metric.ball x (2 * rf k))) ^ (1 / p') ≤
        (D : ℝ≥0∞) ^ (2 / p') * (μw (Metric.ball x (rf k))) ^ (1 / p') := by
      refine (ENNReal.rpow_le_rpow (withDensity_ball_two_mul_le_of_isDoublingMeasureWith hD x hrk)
        (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_one_div]; rfl
    have hBk_combine : (μw (Metric.ball x (rf k)))⁻¹ * (μw (Metric.ball x (rf k))) ^ (1 / p') =
        (μw (Metric.ball x (rf k))) ^ (-(1 / p)) := by
      rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add (-1) (1 / p')
        (withDensity_ball_pos_of_lowerAhlfors hc h_ahlfors x hrk).ne' (hfin hrk).ne,
        show (-1 : ℝ) + 1 / p' = 1 / p' - 1 by ring, h1_sub_inv_p']
    have hBk_ahlfors : (μw (Metric.ball x (rf k))) ^ (-(1 / p)) ≤
        ENNReal.ofReal ((c * (rf k) ^ d) ^ (-(1 / p))) := by
      have hpos_cr : 0 < c * (rf k) ^ d := mul_pos hc (Real.rpow_pos_of_pos hrk d)
      rw [ENNReal.rpow_neg, Real.rpow_neg hpos_cr.le,
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hpos_cr _), ENNReal.inv_le_inv,
        ← ENNReal.ofReal_rpow_of_pos hpos_cr]
      exact ENNReal.rpow_le_rpow (h_ahlfors x (rf k) hrk) (by positivity)
    have hreal_factor : (2 * rf k) * (c * (rf k) ^ d) ^ (-(1 / p)) =
        (2 * c ^ (-(1 / p)) * R ^ (1 - d / p)) * ((2 : ℝ) ^ (1 - d / p)) ^ k := by
      have h1 : (c * (rf k) ^ d) ^ (-(1 / p)) = c ^ (-(1 / p)) * (rf k) ^ (d * (-(1 / p))) := by
        rw [Real.mul_rpow hc.le (Real.rpow_nonneg hrk.le d), ← Real.rpow_mul hrk.le]
      have h2 : rf k * (rf k) ^ (d * (-(1 / p))) = (rf k) ^ (1 - d / p) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (rf k)]
        rw [← Real.rpow_add hrk]; congr 1; ring
      have h3 : (rf k) ^ (1 - d / p) = R ^ (1 - d / p) * ((2 : ℝ) ^ (1 - d / p)) ^ k := by
        dsimp [rf]; rw [Real.mul_rpow (pow_nonneg two_pos.le k) hR.le, ← Real.rpow_natCast 2 k,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ (1 - d / p)) k,
          ← Real.rpow_mul two_pos.le]; ring_nf
      rw [h1, show 2 * rf k * (c ^ (-(1 / p)) * rf k ^ (d * -(1 / p))) =
        2 * c ^ (-(1 / p)) * (rf k * rf k ^ (d * -(1 / p))) by ring, h2, h3]; ring
    calc ∫⁻ y in S, F y ∂μw
        ≤ (ENNReal.ofReal (2 * rf k) / μw (Metric.ball x (rf k))) * ∫⁻ y in S, g y ∂μw := by
          rw [← lintegral_const_mul'' _ hg.restrict]
          exact setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
      _ ≤ (ENNReal.ofReal (2 * rf k) * (μw (Metric.ball x (rf k)))⁻¹) *
            ((D : ℝ≥0∞) ^ (2 / p') * (μw (Metric.ball x (rf k))) ^ (1 / p') *
              eLpNorm g (ENNReal.ofReal p) μw) := by
          rw [ENNReal.div_eq_inv_mul, mul_comm (μw (Metric.ball x (rf k)))⁻¹]
          exact mul_le_mul_right (hhold.trans (mul_le_mul_left hdbl_rpow _)) _
      _ ≤ (D : ℝ≥0∞) ^ (2 / p') *
            (ENNReal.ofReal (2 * rf k) * ENNReal.ofReal ((c * (rf k) ^ d) ^ (-(1 / p)))) *
            eLpNorm g (ENNReal.ofReal p) μw := by
          have hrw : (ENNReal.ofReal (2 * rf k) * (μw (Metric.ball x (rf k)))⁻¹) *
              ((D : ℝ≥0∞) ^ (2 / p') * (μw (Metric.ball x (rf k))) ^ (1 / p') *
                eLpNorm g (ENNReal.ofReal p) μw) =
              (D : ℝ≥0∞) ^ (2 / p') * (ENNReal.ofReal (2 * rf k) *
                ((μw (Metric.ball x (rf k)))⁻¹ * (μw (Metric.ball x (rf k))) ^ (1 / p'))) *
              eLpNorm g (ENNReal.ofReal p) μw := by ring
          rw [hrw, hBk_combine]; gcongr
      _ = ((D : ℝ≥0∞) ^ (2 / p') * ENNReal.ofReal (2 * c ^ (-(1 / p))) *
            ENNReal.ofReal (R ^ (1 - d / p)) * eLpNorm g (ENNReal.ofReal p) μw) *
            ENNReal.ofReal ((2 : ℝ) ^ (1 - d / p)) ^ k := by
          rw [← ENNReal.ofReal_mul (by positivity), hreal_factor,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hq_pos.le]; ring
  refine ((lintegral_mono_set (compl_ball_subset_dyadic_annuli x hR)).trans
    ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hshell))).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 hq_pos.le, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt_one),
    show (D : ℝ≥0∞) ^ (2 / p') * ENNReal.ofReal (2 * c ^ (-(1 / p))) *
      ENNReal.ofReal (R ^ (1 - d / p)) * eLpNorm g (ENNReal.ofReal p) μw *
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - d / p))⁻¹) =
      (D : ℝ≥0∞) ^ (2 / p') * (ENNReal.ofReal (2 * c ^ (-(1 / p))) *
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (1 - d / p))⁻¹)) *
      ENNReal.ofReal (R ^ (1 - d / p)) * eLpNorm g (ENNReal.ofReal p) μw by ring,
    ← ENNReal.ofReal_mul (by positivity)]

/-- **Hedberg pointwise interpolation inequality for `ePotentialOp`.**
Under global doubling of `volume.withDensity w` and the lower Ahlfors condition
`(volume.withDensity w) (Metric.ball x r) ≥ ENNReal.ofReal (c * r ^ d)` (`1 < p < d`), there is
`C : ℝ≥0` (`0 < C`) such that for every `AEMeasurable` `g : Euc n → ℝ≥0∞` and every `x`,
$$T_w g(x) \le C \, \|g\|_{L^p(w)}^{p / d} \, (M_{w\mathrm{d}x} g(x))^{1 - p / d}.$$ -/
theorem ePotentialOp_le_rpow_eLpNorm_mul_rpow_maximalFunction {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {D : ℝ≥0}
    (hD : MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w))
    {d p c : ℝ} (_hd : 1 < d) (hp : 1 < p) (hpd : p < d) (hc : 0 < c)
    (h_ahlfors : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ENNReal.ofReal (c * r ^ d) ≤ (volume.withDensity w) (Metric.ball x r)) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}, AEMeasurable g (volume.withDensity w) →
        ∀ x : EuclideanSpace ℝ (Fin n),
          ePotentialOp w g x ≤
            (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) (volume.withDensity w) ^ (p / d) *
              TauCeti.maximalFunction (volume.withDensity w) g x ^ (1 - p / d) := by
  set μw := volume.withDensity w
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hd_pos : 0 < d := hp_pos.trans hpd
  have hθ_pos : 0 < p / d := div_pos hp_pos hd_pos
  have h1θ_pos : 0 < 1 - p / d := sub_pos.mpr ((div_lt_one hd_pos).mpr hpd)
  have hD_pos : 0 < D := hD.pos_of_exists_closedBall_pos
    ⟨0, 1, zero_lt_one, (withDensity_ball_pos_of_lowerAhlfors hc h_ahlfors 0 zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)⟩
  set p' : ℝ := p / (p - 1)
  have hp'_pos : 0 < p' := div_pos hp_pos (sub_pos.mpr hp)
  have hq_lt_one : (2 : ℝ) ^ (1 - d / p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [(one_lt_div hp_pos).mpr hpd])
  set C₁ : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 2
  set C₂ : ℝ≥0∞ := (D : ℝ≥0∞) ^ (2 / p') *
    ENNReal.ofReal (2 * c ^ (-(1 / p)) * (1 - (2 : ℝ) ^ (1 - d / p))⁻¹)
  have hC₁_pos : 0 < C₁ := ENNReal.mul_pos (by norm_num)
    (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hD_pos.ne'))
  have hC12_top : C₁ + C₂ ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.coe_ne_top),
     ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
       ENNReal.ofReal_ne_top⟩
  refine ⟨(C₁ + C₂).toNNReal, ENNReal.toNNReal_pos (hC₁_pos.trans_le le_self_add).ne' hC12_top,
    fun {g} hg x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC12_top]
  by_cases hfin_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ μw (Metric.ball x r₀) < ∞
  · obtain ⟨r₀, hr₀, hfin₀⟩ := hfin_ex
    have hpos : ∀ {r : ℝ}, 0 < r → 0 < μw (Metric.ball x r) :=
      withDensity_ball_pos_of_lowerAhlfors hc h_ahlfors x
    have hfin : ∀ {r : ℝ}, 0 < r → μw (Metric.ball x r) < ∞ :=
      withDensity_ball_lt_top_of_exists_lt_top hD hr₀ hfin₀
    set A : ℝ≥0∞ := eLpNorm g (ENNReal.ofReal p) μw
    set M : ℝ≥0∞ := TauCeti.maximalFunction μw g x
    rcases eq_or_ne A 0 with hA0 | hA0
    · rw [ePotentialOp_eq_zero_of_ae_zero
        ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp_pos).ne').mp hA0) x]; exact zero_le
    rcases eq_or_ne M 0 with hM0 | hM0
    · rw [ePotentialOp_eq_zero_of_ae_zero (ae_zero_of_maximalFunction_eq_zero hg hfin hM0) x]
      exact zero_le
    rcases eq_or_ne M ∞ with hM_top | hM_top
    · rw [hM_top, ENNReal.top_rpow_of_pos h1θ_pos, ENNReal.mul_top (mul_ne_zero
        (hC₁_pos.trans_le le_self_add).ne' (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hA0)
          hθ_pos.le).ne')]; exact le_top
    rcases eq_or_ne A ∞ with hA_top | hA_top
    · rw [hA_top, ENNReal.top_rpow_of_pos hθ_pos,
        ENNReal.mul_top (hC₁_pos.trans_le le_self_add).ne',
        ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hM0) hM_top).ne']; exact le_top
    set a : ℝ := A.toReal; set m : ℝ := M.toReal
    have ha_pos : 0 < a := ENNReal.toReal_pos hA0 hA_top
    have hm_pos : 0 < m := ENNReal.toReal_pos hM0 hM_top
    set R : ℝ := (a / m) ^ (p / d)
    have hR : 0 < R := Real.rpow_pos_of_pos (div_pos ha_pos hm_pos) _
    have hterm1 : ENNReal.ofReal R * M = A ^ (p / d) * M ^ (1 - p / d) := by
      have hreal : R * m = a ^ (p / d) * m ^ (1 - p / d) := by
        dsimp [R]; rw [Real.div_rpow ha_pos.le hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le,
          mul_assoc]
        conv_lhs => arg 2; arg 2; rw [← Real.rpow_one m]
        rw [← Real.rpow_add hm_pos]; congr 2; ring
      rw [← ENNReal.ofReal_toReal hA_top, ← ENNReal.ofReal_toReal hM_top,
        ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hm_pos,
        ← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _), hreal]
    have hterm2 : ENNReal.ofReal (R ^ (1 - d / p)) * A = A ^ (p / d) * M ^ (1 - p / d) := by
      have hreal : R ^ (1 - d / p) * a = a ^ (p / d) * m ^ (1 - p / d) := by
        dsimp [R]
        rw [← Real.rpow_mul (div_pos ha_pos hm_pos).le, Real.div_rpow ha_pos.le hm_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_mul hm_pos.le,
          show p / d * (1 - d / p) * -1 = 1 - p / d by field_simp [hd_pos.ne', hp_pos.ne']; ring,
          show a ^ (p / d * (1 - d / p)) * m ^ (1 - p / d) * a =
            (a ^ (p / d * (1 - d / p)) * a) * m ^ (1 - p / d) by ring]
        conv_lhs => arg 1; arg 2; rw [← Real.rpow_one a]
        rw [← Real.rpow_add ha_pos]; congr 2; field_simp [hd_pos.ne', hp_pos.ne']; ring
      rw [← ENNReal.ofReal_toReal hA_top, ← ENNReal.ofReal_toReal hM_top,
        ENNReal.ofReal_rpow_of_pos ha_pos, ENNReal.ofReal_rpow_of_pos hm_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _), hreal]
    calc ePotentialOp w g x
        ≤ C₁ * ENNReal.ofReal R * M + C₂ * ENNReal.ofReal (R ^ (1 - d / p)) * A := by
          rw [ePotentialOp_apply, ← setLIntegral_univ, ← union_compl_self (Metric.ball x R)]
          exact (lintegral_union_le _ _ _).trans (add_le_add
            (lintegral_ball_ePotentialOp_le hn hD hpos hfin hg hR)
            (lintegral_compl_ball_ePotentialOp_le hD hp hpd hc h_ahlfors hfin hg hR))
      _ = (C₁ + C₂) * A ^ (p / d) * M ^ (1 - p / d) := by
          rw [show C₁ * ENNReal.ofReal R * M + C₂ * ENNReal.ofReal (R ^ (1 - d / p)) * A =
            C₁ * (ENNReal.ofReal R * M) + C₂ * (ENNReal.ofReal (R ^ (1 - d / p)) * A) by ring,
            hterm1, hterm2]; ring
  · push Not at hfin_ex
    rw [ePotentialOp_eq_zero_of_forall_ball_eq_top g fun {r} hr ↦ top_le_iff.mp (hfin_ex r hr)]
    exact zero_le

end HedbergInterpolation

/-! ### 3. Strong-Type $(p, q)$ Boundedness of $T_w$ (`Theorem 4.1`) -/

section Theorem41

private lemma measurable_withDensity_ball_norm {n : ℕ} {w : Euc n → ℝ≥0∞} :
    Measurable (fun p : Euc n × Euc n ↦ (volume.withDensity w) (Metric.ball p.1 ‖p.1 - p.2‖)) := by
  have hball_set : MeasurableSet {q : (Euc n × Euc n) × Euc n |
      dist q.2 q.1.1 < ‖q.1.1 - q.1.2‖} :=
    (isOpen_lt (continuous_snd.dist continuous_fst.fst)
      (continuous_fst.fst.sub continuous_fst.snd).norm).measurableSet
  have heq : (fun p : Euc n × Euc n ↦ (volume.withDensity w) (Metric.ball p.1 ‖p.1 - p.2‖)) =
      fun p ↦ ∫⁻ z, {q : (Euc n × Euc n) × Euc n |
        dist q.2 q.1.1 < ‖q.1.1 - q.1.2‖}.indicator 1 (p, z) ∂(volume.withDensity w) := by
    ext p; exact (lintegral_indicator_one
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet).symm
  rw [heq]; exact Measurable.lintegral_prod_right' (measurable_const.indicator hball_set)

private lemma measurable_ePotentialOp {n : ℕ} {w : Euc n → ℝ≥0∞}
    {g : Euc n → ℝ≥0∞} (hg : AEMeasurable g (volume.withDensity w)) :
    Measurable (ePotentialOp w g) := by
  set μw := volume.withDensity w
  have hker_meas : Measurable (fun p : Euc n × Euc n ↦
      ENNReal.ofReal ‖p.1 - p.2‖ / μw (Metric.ball p.1 ‖p.1 - p.2‖) * hg.mk g p.2) :=
    ((ENNReal.measurable_ofReal.comp (continuous_fst.sub continuous_snd).norm.measurable).div
      measurable_withDensity_ball_norm).mul (hg.measurable_mk.comp measurable_snd)
  have heq_mk : ePotentialOp w g =
      fun x ↦ ∫⁻ y, ENNReal.ofReal ‖x - y‖ / μw (Metric.ball x ‖x - y‖) * hg.mk g y ∂μw := by
    ext x; rw [ePotentialOp_apply]
    exact lintegral_congr_ae (hg.ae_eq_mk.mono fun _ hy ↦ by dsimp only; rw [hy])
  rw [heq_mk]; exact hker_meas.lintegral_prod_right'

private lemma aestronglyMeasurable_potentialOp {n : ℕ} {w : Euc n → ℝ≥0∞}
    {f : Euc n → ℝ} (hf : AEStronglyMeasurable f (volume.withDensity w)) :
    AEStronglyMeasurable (potentialOp w f) (volume.withDensity w) := by
  set μw := volume.withDensity w
  have hker_meas : Measurable (fun p : Euc n × Euc n ↦
      (‖p.1 - p.2‖ / μw.real (Metric.ball p.1 ‖p.1 - p.2‖)) * hf.mk f p.2) :=
    ((continuous_fst.sub continuous_snd).norm.measurable.div
      (ENNReal.measurable_toReal.comp measurable_withDensity_ball_norm)).mul
      (hf.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have heq_mk : potentialOp w f =
      fun x ↦ ∫ y, (‖x - y‖ / μw.real (Metric.ball x ‖x - y‖)) * hf.mk f y ∂μw := by
    ext x; rw [potentialOp_apply]
    exact integral_congr_ae (hf.ae_eq_mk.mono fun _ hy ↦ by dsimp only; rw [hy])
  rw [heq_mk]; exact hker_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

/-- **Theorem 4.1 (`\label{TwLpLq}`, extended-nonnegative form).**
Let $1 \le n$, $1 < d$, $1 < p < d$, and $1 / p - 1 / q = 1 / d$. If $w$ is a doubling weight on
$\mathbb{R}^n$ (`IsDoublingMeasureWith D (volume.withDensity w)`) satisfying the lower Ahlfors
bound `(volume.withDensity w) (Metric.ball x r) ≥ ENNReal.ofReal (c * r ^ d)` ($c > 0$), then
$T_w : L^p(w) \to L^q(w)$ is bounded. -/
theorem eLpNorm_ePotentialOp_le_of_isDoublingMeasureWith {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {D : ℝ≥0}
    (hD : MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w))
    {d p q c : ℝ} (hd : 1 < d) (hp : 1 < p) (hpd : p < d)
    (hpq : 1 / p - 1 / q = 1 / d) (hc : 0 < c)
    (h_ahlfors : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ENNReal.ofReal (c * r ^ d) ≤ (volume.withDensity w) (Metric.ball x r)) :
    ∃ C : ℝ≥0, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      AEMeasurable g (volume.withDensity w) →
      eLpNorm (ePotentialOp w g) (ENNReal.ofReal q) (volume.withDensity w) ≤
        (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) (volume.withDensity w) := by
  let μw := volume.withDensity w
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hd_pos : 0 < d := hp_pos.trans hpd
  have hq_pos : 0 < q := one_div_pos.mp (by
    have : 1 / d < 1 / p := div_lt_div_of_pos_left zero_lt_one hp_pos hpd; linarith)
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_gt1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have h1θ_pos : 0 < 1 - p / d := sub_pos.mpr ((div_lt_one hd_pos).mpr hpd)
  have h1θ_eq : 1 - p / d = p * (1 / q) := by
    have h1 : 1 - p / d = p * (1 / p - 1 / d) := by
      rw [mul_sub, mul_one_div_cancel hp_pos.ne', ← div_eq_mul_one_div]
    have h2 : 1 / p - 1 / d = 1 / q := by linarith [hpq]
    rw [h1, h2]
  have hexp_rel : (1 - p / d) * q = p := by
    rw [h1θ_eq, mul_assoc, one_div_mul_cancel hq_pos.ne', mul_one]
  obtain ⟨C_hed, hC_hed_pos, hhed⟩ :=
    ePotentialOp_le_rpow_eLpNorm_mul_rpow_maximalFunction hn hD hd hp hpd hc h_ahlfors
  let K_max : ℝ≥0∞ := (ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 3) ^ (1 / p)
  have hK_max_top : K_max ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  have hD_pos : 0 < D := hD.pos_of_exists_closedBall_pos
    ⟨0, 1, zero_lt_one, (withDensity_ball_pos_of_lowerAhlfors hc h_ahlfors 0 zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)⟩
  have hK_max_pos : 0 < K_max := ENNReal.rpow_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
    (div_pos (mul_pos hp_pos (Real.rpow_pos_of_pos two_pos p)) (sub_pos.mpr hp))).ne'
    (pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr hD_pos.ne')))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  let C_tot : ℝ≥0∞ := (C_hed : ℝ≥0∞) * K_max ^ (1 - p / d)
  have hC_tot_ne : C_tot ≠ 0 := mul_ne_zero (ENNReal.coe_ne_zero.mpr hC_hed_pos.ne')
    (ENNReal.rpow_pos hK_max_pos hK_max_top).ne'
  have hC_tot_top : C_tot ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg h1θ_pos.le hK_max_top)
  refine ⟨C_tot.toNNReal, fun g hg ↦ ?_⟩
  change eLpNorm (ePotentialOp w g) (ENNReal.ofReal q) μw ≤ (C_tot.toNNReal : ℝ≥0∞) *
    eLpNorm g (ENNReal.ofReal p) μw
  rw [ENNReal.coe_toNNReal hC_tot_top]
  set A : ℝ≥0∞ := eLpNorm g (ENNReal.ofReal p) μw
  rcases eq_or_ne A ∞ with hA_top | hA_top
  · rw [hA_top, ENNReal.mul_top hC_tot_ne]; exact le_top
  have hMg_meas : AEMeasurable (TauCeti.maximalFunction μw g) μw :=
    hD.aemeasurable_maximalFunction (by simpa only [eNorm_eq_self] using hg)
  have hmax_bound : eLpNorm (TauCeti.maximalFunction μw g) (ENNReal.ofReal p) μw ≤ K_max * A := by
    have h1 := hD.eLpNorm_maximalFunction_le (f := g)
      (by simpa only [eNorm_eq_self] using hg) hp_gt1 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp_pos.le] at h1
  have hpow_norm : eLpNorm (fun x ↦ TauCeti.maximalFunction μw g x ^ (1 - p / d))
      (ENNReal.ofReal q) μw ≤ (K_max * A) ^ (1 - p / d) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
        (hMg_meas.pow_const (1 - p / d)).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le]
    simp only [eNorm_eq_self]
    have hint_eq : (∫⁻ x, (TauCeti.maximalFunction μw g x ^ (1 - p / d)) ^ q ∂μw) ^ (1 / q) =
        eLpNorm (TauCeti.maximalFunction μw g) (ENNReal.ofReal p) μw ^ (1 - p / d) := by
      simp_rw [← ENNReal.rpow_mul, hexp_rel]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
          hMg_meas.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul]
      simp only [eNorm_eq_self]; congr 1
      rw [h1θ_eq, ← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul]
    rw [hint_eq]; exact ENNReal.rpow_le_rpow hmax_bound h1θ_pos.le
  calc eLpNorm (ePotentialOp w g) (ENNReal.ofReal q) μw
      ≤ eLpNorm (fun x ↦ (C_hed : ℝ≥0∞) * A ^ (p / d) *
          TauCeti.maximalFunction μw g x ^ (1 - p / d)) (ENNReal.ofReal q) μw :=
        eLpNorm_mono_eNorm (measurable_ePotentialOp hg).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using hhed hg x
    _ = ((C_hed : ℝ≥0∞) * A ^ (p / d)) *
          eLpNorm (fun x ↦ TauCeti.maximalFunction μw g x ^ (1 - p / d)) (ENNReal.ofReal q) μw := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
            ((hMg_meas.pow_const (1 - p / d)).const_mul _).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
            (hMg_meas.pow_const (1 - p / d)).aestronglyMeasurable,
          ENNReal.toReal_ofReal hq_pos.le]
        simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
        rw [lintegral_const_mul'' _ ((hMg_meas.pow_const _).pow_const _),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one]
    _ ≤ ((C_hed : ℝ≥0∞) * A ^ (p / d)) * (K_max * A) ^ (1 - p / d) :=
        mul_le_mul_right hpow_norm _
    _ = C_tot * A := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ_pos.le]
        rcases eq_or_ne A 0 with hA0 | hA0
        · simp [hA0, ENNReal.zero_rpow_of_pos (div_pos hp_pos hd_pos)]
        · have hrw : (C_hed : ℝ≥0∞) * A ^ (p / d) * (K_max ^ (1 - p / d) * A ^ (1 - p / d)) =
              C_tot * (A ^ (p / d) * A ^ (1 - p / d)) := by dsimp [C_tot]; ring
          rw [hrw, ← ENNReal.rpow_add (p / d) (1 - p / d) hA0 hA_top, add_sub_cancel,
            ENNReal.rpow_one]

/-- **Theorem 4.1 (`\label{TwLpLq}`, signed Bochner form).**
Under the hypotheses of `eLpNorm_ePotentialOp_le_of_isDoublingMeasureWith`, the real-valued
weighted potential operator `potentialOp w` is bounded from $L^p(w)$ to $L^q(w)$. -/
theorem eLpNorm_potentialOp_le_of_isDoublingMeasureWith {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {D : ℝ≥0}
    (hD : MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w))
    {d p q c : ℝ} (hd : 1 < d) (hp : 1 < p) (hpd : p < d)
    (hpq : 1 / p - 1 / q = 1 / d) (hc : 0 < c)
    (h_ahlfors : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ENNReal.ofReal (c * r ^ d) ≤ (volume.withDensity w) (Metric.ball x r)) :
    ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable f (volume.withDensity w) →
      eLpNorm (potentialOp w f) (ENNReal.ofReal q) (volume.withDensity w) ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  obtain ⟨C, hC⟩ :=
    eLpNorm_ePotentialOp_le_of_isDoublingMeasureWith hn hD hd hp hpd hpq hc h_ahlfors
  refine ⟨C, fun f hf ↦ ?_⟩
  let μw := volume.withDensity w
  have hpt : ∀ x : Euc n, ‖potentialOp w f x‖ₑ ≤ ePotentialOp w (fun y ↦ ‖f y‖ₑ) x := fun x ↦ by
    rw [potentialOp_apply, ePotentialOp_apply]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    by_cases hyx : y = x
    · subst hyx; simp
    · have hb_pos : 0 < μw (Metric.ball x ‖x - y‖) :=
        withDensity_ball_pos_of_lowerAhlfors hc h_ahlfors x (norm_sub_pos_iff.mpr (Ne.symm hyx))
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg _) measureReal_nonneg)]
      rcases eq_or_ne (μw (Metric.ball x ‖x - y‖)) ∞ with htop | hfin
      · rw [measureReal_def, htop]; simp
      · have hreal_pos : 0 < μw.real (Metric.ball x ‖x - y‖) :=
          ENNReal.toReal_pos hb_pos.ne' hfin
        rw [ENNReal.ofReal_div_of_pos hreal_pos, measureReal_def, ENNReal.ofReal_toReal hfin]
  calc eLpNorm (potentialOp w f) (ENNReal.ofReal q) (volume.withDensity w)
      ≤ eLpNorm (ePotentialOp w (fun y ↦ ‖f y‖ₑ)) (ENNReal.ofReal q) (volume.withDensity w) :=
        eLpNorm_mono_eNorm (aestronglyMeasurable_potentialOp hf) fun x ↦ by
          simpa only [eNorm_eq_self] using hpt x
    _ ≤ (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
        rw [← eLpNorm_eNorm f hf]; exact hC _ hf.eNorm

end Theorem41

/-! ### 4. Remark 4.2: Sharpness of the Lower Ahlfors Condition on $\mathbb{R}^1$ -/

section Remark42

/-- The radial power weight $w(x) = \|x\|^{-1/2}$ on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`). -/
@[expose] def halfInvAbsWeight (x : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x‖ ^ (-(1 / 2 : ℝ)))

/-- Definitional unfolding of `halfInvAbsWeight`. -/
theorem halfInvAbsWeight_def :
    halfInvAbsWeight =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (‖x‖ ^ (-(1 / 2 : ℝ))) := rfl

/-- Pointwise evaluation of `halfInvAbsWeight`. -/
@[simp, grind =]
theorem halfInvAbsWeight_apply (x : EuclideanSpace ℝ (Fin 1)) :
    halfInvAbsWeight x = ENNReal.ofReal (‖x‖ ^ (-(1 / 2 : ℝ))) := rfl

private def realToEuc1 : ℝ ≃ᵢ Euc 1 where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    simp [EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs]

private lemma measurePreserving_realToEuc1 : MeasurePreserving realToEuc1 volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma norm_euc1_eq_abs (z : Euc 1) : ‖z‖ = |z 0| := by
  have h1 : z = realToEuc1 (z 0) := (realToEuc1.apply_symm_apply z).symm
  conv_lhs => rw [h1]
  simpa [realToEuc1] using (realToEuc1.isometry.norm_map_of_map_zero rfl (z 0))

private lemma halfInvAbsWeight_realToEuc1_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    halfInvAbsWeight (realToEuc1 t) = MeasureTheory.realPowerWeight (-(1 / 2 : ℝ)) t := by
  rw [halfInvAbsWeight_apply, norm_euc1_eq_abs,
    MeasureTheory.realPowerWeight_apply, Real.eNorm_eq_ofReal_abs]
  change ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) = ENNReal.ofReal |t| ^ (-(1 / 2 : ℝ))
  exact (ENNReal.ofReal_rpow_of_pos (abs_pos.mpr ht)).symm

/-- The weight $w(x) = \|x\|^{-1/2}$ on $\mathbb{R}^1$ is a Muckenhoupt $A_1$ weight (`Remark 4.2`).
-/
theorem isMuckenhouptOne_halfInvAbsWeight :
    MeasureTheory.IsMuckenhouptOne volume halfInvAbsWeight := by
  obtain ⟨_, hw_pos, C, hC⟩ :=
    MeasureTheory.isMuckenhouptOne_realPowerWeight (γ := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hmp := measurePreserving_realToEuc1
  have hhalf_meas : Measurable halfInvAbsWeight :=
    ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const _)
  refine ⟨hhalf_meas.aemeasurable, ?_, C, ?_⟩
  · simp only [ae_iff, ← compl_ofPred] at hw_pos ⊢
    have hpre : realToEuc1 ⁻¹'
        (({x | 0 < halfInvAbsWeight x} ∩ {x | halfInvAbsWeight x < ∞})ᶜ) ⊆
        {(0 : ℝ)} ∪ ({t | 0 < MeasureTheory.realPowerWeight (-(1 / 2 : ℝ)) t ∧
          MeasureTheory.realPowerWeight (-(1 / 2 : ℝ)) t < ∞}ᶜ) := by
      intro t ht; by_cases ht0 : t = 0
      · exact Or.inl ht0
      · right; simp only [mem_preimage, mem_compl_iff, mem_inter_iff, mem_ofPred_eq,
          halfInvAbsWeight_realToEuc1_of_ne_zero ht0] at ht ⊢; exact ht
    change volume (({x | 0 < halfInvAbsWeight x} ∩ {x | halfInvAbsWeight x < ∞})ᶜ) = 0
    rw [← hmp.measure_preimage ((measurableSet_lt measurable_const hhalf_meas).inter
      (measurableSet_lt hhalf_meas measurable_const)).compl.nullMeasurableSet]
    exact measure_mono_null hpre (measure_union_null (measure_singleton 0) hw_pos)
  · have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    rw [MeasureTheory.isMuckenhouptOneWith_iff] at hC ⊢
    simp only [ae_iff, ← compl_ofPred] at hC ⊢
    have hsub : realToEuc1 ⁻¹' ({x | TauCeti.uncenteredMaximalFunction volume halfInvAbsWeight x ≤
        (C : ℝ≥0∞) * halfInvAbsWeight x}ᶜ) ⊆
        {(0 : ℝ)} ∪ ({t | TauCeti.uncenteredMaximalFunction volume
          (MeasureTheory.realPowerWeight (-(1 / 2 : ℝ))) t ≤
          (C : ℝ≥0∞) * MeasureTheory.realPowerWeight (-(1 / 2 : ℝ)) t}ᶜ) := by
      intro t ht; by_cases ht0 : t = 0
      · exact Or.inl ht0
      · right; simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq] at ht ⊢
        have hmax_eq : TauCeti.uncenteredMaximalFunction volume halfInvAbsWeight (realToEuc1 t) =
            TauCeti.uncenteredMaximalFunction volume
              (MeasureTheory.realPowerWeight (-(1 / 2 : ℝ))) t := by
          rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def,
            realToEuc1.surjective.iSup_congr _ fun y ↦ ?_]
          refine iSup_congr fun r ↦ ?_
          have hmem_s :
              ∀ s : ℝ, realToEuc1 s ∈ Metric.ball (realToEuc1 y) r ↔ s ∈ Metric.ball y r :=
            fun s ↦ by simp [Metric.mem_ball, ← realToEuc1.isometry.dist_eq]
          refine iSup_congr_Prop (hmem_s t) fun _ ↦ ?_
          have hball_eq : realToEuc1 ⁻¹' Metric.ball (realToEuc1 y) r = Metric.ball y r := by
            ext s; exact hmem_s s
          have hnum : ∫⁻ x in Metric.ball (realToEuc1 y) r, halfInvAbsWeight x ∂volume =
              ∫⁻ s in Metric.ball y r, MeasureTheory.realPowerWeight (-(1 / 2 : ℝ)) s ∂volume := by
            rw [← lintegral_indicator measurableSet_ball]
            conv_rhs => rw [← hball_eq,
              ← lintegral_indicator (measurableSet_ball.preimage realToEuc1.continuous.measurable)]
            rw [← hmp.lintegral_comp_emb realToEuc1.toHomeomorph.measurableEmbedding
              ((Metric.ball (realToEuc1 y) r).indicator halfInvAbsWeight)]
            refine lintegral_congr_ae (hne0.mono fun s hs ↦ ?_)
            simp only [indicator, mem_preimage, halfInvAbsWeight_realToEuc1_of_ne_zero hs]; rfl
          rw [setLAverage_eq, setLAverage_eq]; simp only [eNorm_eq_self]
          rw [hnum, ← hball_eq, ← hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
        rwa [hmax_eq, halfInvAbsWeight_realToEuc1_of_ne_zero ht0] at ht
    rw [← hmp.measure_preimage (measurableSet_le
      (TauCeti.measurable_uncenteredMaximalFunction volume halfInvAbsWeight)
      (hhalf_meas.const_mul _)).compl.nullMeasurableSet]
    exact measure_mono_null hsub (measure_union_null (measure_singleton 0) hC)

/-- The measure `volume.withDensity halfInvAbsWeight` on $\mathbb{R}^1$ is globally doubling
(`Remark 4.2`). -/
theorem exists_isDoublingMeasureWith_halfInvAbsWeight :
    ∃ D : ℝ≥0, MeasureTheory.IsDoublingMeasureWith D (volume.withDensity halfInvAbsWeight) :=
  ⟨_, isDoublingMeasureWith_withDensity_of_isMuckenhouptOne isMuckenhouptOne_halfInvAbsWeight⟩

/-- The weight $w(x) = \|x\|^{-1/2}$ on $\mathbb{R}^1$ fails every lower Ahlfors condition
$w(B(x, r)) \ge c r^d$ ($c, d > 0$), demonstrating that the lower Ahlfors hypothesis in
Theorem 4.1 cannot be omitted on unbounded spaces (`Remark 4.2`). -/
theorem not_lowerAhlfors_halfInvAbsWeight :
    ¬ ∃ (c d : ℝ), 0 < c ∧ 0 < d ∧
      ∀ (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 < r →
        ENNReal.ofReal (c * r ^ d) ≤
          (volume.withDensity halfInvAbsWeight) (Metric.ball x r) := by
  rintro ⟨c, d, hc, _, h_ahlfors⟩
  set x₀ : ℝ := (2 / c) ^ 2 + 3
  have hx₀_sub_pos : 0 < x₀ - 1 := by dsimp [x₀]; nlinarith [sq_nonneg (2 / c)]
  let x : Euc 1 := realToEuc1 x₀
  have h1 : ENNReal.ofReal c ≤ (volume.withDensity halfInvAbsWeight) (Metric.ball x 1) := by
    simpa using h_ahlfors x 1 zero_lt_one
  have hpt : ∀ y ∈ Metric.ball x 1,
      halfInvAbsWeight y ≤ ENNReal.ofReal ((x₀ - 1) ^ (-(1 / 2 : ℝ))) := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, norm_euc1_eq_abs] at hy
    have hy0 : (y - x) 0 = y 0 - x₀ := rfl
    rw [hy0] at hy
    have hnorm_ge : x₀ - 1 ≤ ‖y‖ := by
      rw [norm_euc1_eq_abs]; linarith [(abs_lt.mp hy).1, le_abs_self (y 0)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hx₀_sub_pos hnorm_ge (by norm_num))
  have hvol_ball : volume (Metric.ball x 1) = ENNReal.ofReal 2 := by
    rw [← measurePreserving_realToEuc1.measure_preimage measurableSet_ball.nullMeasurableSet]
    have hpre : realToEuc1 ⁻¹' Metric.ball x 1 = Metric.ball x₀ 1 := by
      ext t; simp [x, Metric.mem_ball, ← realToEuc1.isometry.dist_eq]
    rw [hpre, Real.volume_ball]; norm_num
  have hupper : (volume.withDensity halfInvAbsWeight) (Metric.ball x 1) ≤
      ENNReal.ofReal (2 * (x₀ - 1) ^ (-(1 / 2 : ℝ))) := by
    rw [withDensity_apply _ measurableSet_ball]
    exact (setLIntegral_mono' measurableSet_ball hpt).trans_eq (by
      rw [setLIntegral_const, hvol_ball,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx₀_sub_pos.le _), mul_comm])
  have hreal_le : c ≤ 2 * (x₀ - 1) ^ (-(1 / 2 : ℝ)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h1.trans hupper)
  have hlt : 2 * (x₀ - 1) ^ (-(1 / 2 : ℝ)) < c := by
    have hgt_sq : (2 / c) ^ 2 < x₀ - 1 := by dsimp [x₀]; linarith [sq_nonneg (2 / c)]
    have hsqrt_gt : 2 / c < (x₀ - 1) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (sq_nonneg (2 / c)) hgt_sq (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 : ((2 / c) ^ 2) ^ (1 / 2 : ℝ) = 2 / c := by
        rw [← Real.rpow_natCast (2 / c) 2, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [h2] at h1
    rw [Real.rpow_neg hx₀_sub_pos.le, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.rpow_pos_of_pos hx₀_sub_pos _)]
    have hmul := mul_lt_mul_of_pos_left hsqrt_gt hc; rw [mul_div_cancel₀ _ hc.ne'] at hmul; linarith
  linarith

end Remark42

/-! ### 5. Lebesgue Differentiation Equivalence ($d = n$) and Corollary 4.3 -/

section Corollary43

/-- If $w(y) \ge c \ge 0$ Lebesgue almost everywhere on $\mathbb{R}^n$, then
$(w\mathrm{d}y)(B(x, r)) \ge c \, |B(0, 1)| \, r^n$ for every $x \in \mathbb{R}^n$ and $r > 0$. -/
theorem lowerAhlfors_ball_of_ae_le {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ᵐ y ∂volume, ENNReal.ofReal c ≤ w y)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (c * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * r ^ n) ≤
      (volume.withDensity w) (Metric.ball x r) := by
  set ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hvol_ball : volume (Metric.ball x r) = ENNReal.ofReal (ω_n * r ^ n) := by
    rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
      mul_comm]
  rw [withDensity_apply _ measurableSet_ball, mul_assoc, ENNReal.ofReal_mul hc, ← hvol_ball,
    ← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae hw)

/-- Converse Lebesgue differentiation equivalence (`line 997`): if a locally integrable weight
$w : \mathbb{R}^n \to [0, \infty]$ ($n \ge 1$) satisfies $(w\mathrm{d}y)(B(x, r)) \ge c \, r^n$
for all $x \in \mathbb{R}^n$ and $r > 0$, then $w(x) \ge c / |B(0, 1)|$ Lebesgue almost
everywhere. -/
theorem ae_le_of_lowerAhlfors_ball {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hfin : ∀ R : ℝ, 0 < R → (volume.withDensity w) (Metric.ball 0 R) < ∞)
    {c : ℝ}
    (h_ahlfors : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ENNReal.ofReal (c * r ^ n) ≤ (volume.withDensity w) (Metric.ball x r)) :
    ∀ᵐ x ∂volume,
      ENNReal.ofReal (c / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤ w x := by
  have := nontrivial_euc_of_one_le hn
  set ω_n : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hcov : ∀ᵐ x ∂volume, ∀ m : ℕ, x ∈ Metric.ball (0 : Euc n) ((m : ℝ) + 1) →
      ENNReal.ofReal (c / ω_n) ≤ w x := by
    rw [ae_all_iff]; intro m
    let fm : Euc n → ℝ≥0∞ := (Metric.ball (0 : Euc n) ((m : ℝ) + 2)).indicator w
    have hfm_fin : (∫⁻ y, fm y ∂volume) ≠ ∞ := by
      dsimp [fm]
      rw [lintegral_indicator measurableSet_ball, ← withDensity_apply _ measurableSet_ball]
      exact (hfin ((m : ℝ) + 2) (by positivity)).ne
    filter_upwards [VitaliFamily.ae_tendsto_lintegral_div
      (Besicovitch.vitaliFamily (volume : Measure (Euc n)))
      (hw_meas.indicator measurableSet_ball) hfm_fin] with x hx hx_mem
    have htend :
        Tendsto ((fun a ↦ (∫⁻ y in a, fm y) / volume a) ∘ fun r ↦ Metric.closedBall x r)
          (𝓝[>] 0) (𝓝 (fm x)) :=
      hx.comp (Besicovitch.tendsto_filterAt (volume : Measure (Euc n)) x)
    have hx_eq : fm x = w x := indicator_of_mem (by rw [mem_ball] at hx_mem ⊢; linarith) w
    rw [hx_eq] at htend
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    dsimp only [Function.comp_apply]
    have hcb_sub : Metric.closedBall x r ⊆ Metric.ball (0 : Euc n) ((m : ℝ) + 2) := fun z hz ↦ by
      rw [mem_closedBall] at hz; rw [mem_ball] at hx_mem ⊢
      calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
        _ < r + ((m : ℝ) + 1) := add_lt_add_of_le_of_lt hz hx_mem
        _ < (m : ℝ) + 2 := by linarith [hr.2]
    have hint_eq : ∫⁻ y in Metric.closedBall x r, fm y ∂volume =
        (volume.withDensity w) (Metric.closedBall x r) := by
      rw [withDensity_apply _ measurableSet_closedBall]
      exact setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦
        indicator_of_mem (hcb_sub hy) w
    have hvol_cb : volume (Metric.closedBall x r) = ENNReal.ofReal (ω_n * r ^ n) := by
      rw [Measure.addHaar_closedBall volume x hr.1.le, finrank_euclideanSpace_fin,
        ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hr.1.le n),
        mul_comm]
    rw [hint_eq, ENNReal.le_div_iff_mul_le (.inl (by
        rw [hvol_cb]; exact (ENNReal.ofReal_pos.mpr (mul_pos hω_pos (pow_pos hr.1 n))).ne'))
      (.inl (by rw [hvol_cb]; exact ENNReal.ofReal_ne_top)), hvol_cb]
    rcases le_or_gt c 0 with hc0 | hc_pos
    · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc0 hω_pos.le), zero_mul]
      exact zero_le
    · rw [← ENNReal.ofReal_mul (div_nonneg hc_pos.le hω_pos.le),
        show (c / ω_n) * (ω_n * r ^ n) = c * r ^ n by field_simp [hω_pos.ne']]
      exact (h_ahlfors x r hr.1).trans (measure_mono ball_subset_closedBall)
  filter_upwards [hcov] with x hx
  obtain ⟨m, hm⟩ := exists_nat_gt (dist x 0); exact hx m (mem_ball.mpr (hm.trans (by linarith)))

/-- **Corollary 4.3 (`lines 985–995`).**
Let $1 \le n$, $1 < p < n$, and $1 / p - 1 / p^* = 1 / n$. If $w$ is a doubling weight on
$\mathbb{R}^n$ (`IsDoublingMeasureWith D (volume.withDensity w)`) satisfying $w(x) \ge c > 0$
Lebesgue almost everywhere, then $T_w : L^p(w) \to L^{p^*}(w)$ is bounded. -/
theorem eLpNorm_potentialOp_le_of_ae_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {D : ℝ≥0}
    (hD : MeasureTheory.IsDoublingMeasureWith D (volume.withDensity w))
    {p pStar c : ℝ} (hp : 1 < p) (hpn : p < (n : ℝ))
    (hpq : 1 / p - 1 / pStar = 1 / (n : ℝ)) (hc : 0 < c)
    (hw : ∀ᵐ x ∂volume, ENNReal.ofReal c ≤ w x) :
    ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable f (volume.withDensity w) →
      eLpNorm (potentialOp w f) (ENNReal.ofReal pStar) (volume.withDensity w) ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have := nontrivial_euc_of_one_le hn
  have hω_pos : 0 < volume.real (Metric.ball (0 : Euc n) 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  refine eLpNorm_potentialOp_le_of_isDoublingMeasureWith hn hD
    (hp.trans hpn) hp hpn hpq (mul_pos hc hω_pos) fun x r hr ↦ ?_
  simpa only [Real.rpow_natCast] using lowerAhlfors_ball_of_ae_le hc.le hw x hr

end Corollary43

/-! ### 6. Line 1004–1005 $A_1$ Ball-Scaling Repair (`λ ≥ 1`) and Counterexample (`0 < λ < 1`) -/

section BallScalingErratum

/-- **Repaired $A_1$ ball-scaling inequality (`lines 1004–1005`, $\lambda \ge 1$).**
For any $w \in A_1(\mathbb{R}^n)$, $x \in \mathbb{R}^n$, $r > 0$, and $\lambda \ge 1$,
$$(w\mathrm{d}x)(B(x, \lambda r)) \le \lambda^n [w]_{A_1} (w\mathrm{d}x)(B(x, r)).$$ -/
theorem withDensity_ball_mul_le_of_isMuckenhouptOne_ge_one {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    (x : EuclideanSpace ℝ (Fin n)) {r lam : ℝ} (hr : 0 < r) (hlam : 1 ≤ lam) :
    (volume.withDensity w) (Metric.ball x (lam * r)) ≤
      ENNReal.ofReal (lam ^ n) * MeasureTheory.muckenhouptOneConst volume w *
        (volume.withDensity w) (Metric.ball x r) :=
  withDensity_ball_mul_le_of_isMuckenhouptOne hw x hr hlam

private def invNorm2 (y : Euc 2) : ℝ≥0∞ := ENNReal.ofReal (‖y‖ ^ (-1 : ℝ))

private lemma withDensity_invNorm2_ball_zero {R : ℝ} (hR : 0 < R) :
    (volume.withDensity invNorm2) (Metric.ball (0 : Euc 2) R) =
      volume.toSphere (univ : Set (Metric.sphere (0 : Euc 2) 1)) * ENNReal.ofReal R := by
  have : Nontrivial (Euc 2) := nontrivial_euc_of_one_le (by omega)
  have hdiff : (volume.withDensity invNorm2) (Metric.ball (0 : Euc 2) R) =
      ∫⁻ y in ({(0 : Euc 2)}ᶜ : Set (Euc 2)),
        (Metric.ball (0 : Euc 2) R).indicator invNorm2 y ∂volume := by
    rw [withDensity_apply _ measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← setLIntegral_univ, show (univ : Set (Euc 2)) = {(0 : Euc 2)} ∪ ({(0 : Euc 2)}ᶜ) from
        (union_compl_self _).symm,
      lintegral_union (measurableSet_singleton _).compl disjoint_compl_right,
      setLIntegral_measure_zero _ _ (measure_singleton (0 : Euc 2)), zero_add]
  rw [hdiff, ← lintegral_subtype_comap (measurableSet_singleton _).compl]
  have hmp := volume.measurePreserving_homeomorphUnitSphereProd (E := Euc 2)
  rw [finrank_euclideanSpace_fin] at hmp
  have hmp' : MeasurePreserving (homeomorphUnitSphereProd (Euc 2)).toMeasurableEquiv
      (Measure.comap Subtype.val volume)
      (volume.toSphere.prod (Measure.volumeIoiPow (2 - 1))) := hmp
  rw [← hmp'.symm.lintegral_comp_emb
    (homeomorphUnitSphereProd (Euc 2)).toMeasurableEquiv.symm.measurableEmbedding]
  have hprod_fun : ∀ p : Metric.sphere (0 : Euc 2) 1 × Ioi (0 : ℝ),
      (Metric.ball (0 : Euc 2) R).indicator invNorm2
        ((homeomorphUnitSphereProd (Euc 2)).symm p).1 =
        (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator
          (fun t : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((t : ℝ) ^ (-1 : ℝ))) p.2 := fun p ↦ by
    have hnorm : ‖((homeomorphUnitSphereProd (Euc 2)).symm p).1‖ = (p.2 : ℝ) := by
      simpa using (homeomorphUnitSphereProd_apply_snd_coe (E := Euc 2)
        ((homeomorphUnitSphereProd (Euc 2)).symm p)).symm
    by_cases hpR : (p.2 : ℝ) < R
    · rw [indicator_of_mem (by rw [mem_ball, dist_zero_right, hnorm]; exact hpR),
        indicator_of_mem (show p.2 ∈ Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) from hpR), invNorm2, hnorm]
    · rw [indicator_of_notMem (by rw [mem_ball, dist_zero_right, hnorm]; exact hpR),
        indicator_of_notMem (show p.2 ∉ Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) from hpR)]
  refine (lintegral_congr fun p ↦ hprod_fun p).trans ?_
  have hmeas_prod : Measurable fun p : Metric.sphere (0 : Euc 2) 1 × Ioi (0 : ℝ) ↦
      (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator
        (fun t : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((t : ℝ) ^ (-1 : ℝ))) p.2 :=
    (Measurable.indicator
      (ENNReal.measurable_ofReal.comp ((measurable_subtype_coe.pow_const _).comp measurable_id))
      measurableSet_Iio).comp measurable_snd
  rw [MeasureTheory.lintegral_prod _ hmeas_prod.aemeasurable]; dsimp only
  rw [lintegral_const, mul_comm]
  have hrad : ∫⁻ t : Ioi (0 : ℝ), (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator
      (fun t : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((t : ℝ) ^ (-1 : ℝ))) t
      ∂(Measure.volumeIoiPow (2 - 1)) = ENNReal.ofReal R := by
    have h1 := lintegral_withDensity_eq_lintegral_mul (Measure.comap Subtype.val volume)
      (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const (2 - 1)))
      (Measurable.indicator
        (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const (-1 : ℝ)))
        (measurableSet_Iio : MeasurableSet (Iio (⟨R, hR⟩ : Ioi (0 : ℝ)))))
    rw [Measure.volumeIoiPow]; refine h1.trans ?_
    have h_ind_sub : ∀ x : Ioi (0 : ℝ),
        ((ENNReal.ofReal ∘ fun t : Ioi (0 : ℝ) ↦ (t : ℝ) ^ (2 - 1 : ℕ)) *
          (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator
            (ENNReal.ofReal ∘ fun t : Ioi (0 : ℝ) ↦ (t : ℝ) ^ (-1 : ℝ))) x =
        (Iio (⟨R, hR⟩ : Ioi (0 : ℝ))).indicator (fun t : Ioi (0 : ℝ) ↦
          ENNReal.ofReal ((t : ℝ) ^ (2 - 1 : ℕ)) * ENNReal.ofReal ((t : ℝ) ^ (-1 : ℝ))) x :=
      fun x ↦ by by_cases hx : x ∈ Iio (⟨R, hR⟩ : Ioi (0 : ℝ)) <;> simp [hx]
    rw [lintegral_congr h_ind_sub, lintegral_indicator measurableSet_Iio,
      setLIntegral_subtype measurableSet_Ioi _ fun a : ℝ ↦
        ENNReal.ofReal (a ^ (2 - 1 : ℕ)) * ENNReal.ofReal (a ^ (-1 : ℝ)),
      image_subtype_val_Ioi_Iio,
      setLIntegral_congr_fun (g := fun _ ↦ 1) measurableSet_Ioo fun a ha ↦ by
        simp [← ENNReal.ofReal_mul ha.1.le, Real.rpow_neg_one, mul_inv_cancel₀ ha.1.ne'],
      setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul]
  rw [hrad]

private lemma isMuckenhouptOne_invNorm2 : MeasureTheory.IsMuckenhouptOne volume invNorm2 := by
  have := nontrivial_euc_of_one_le (by omega : 1 ≤ 2)
  set ω_2 : ℝ := volume.real (Metric.ball (0 : Euc 2) 1)
  have hω_pos : 0 < ω_2 := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc 2) zero_lt_one).ne' measure_ball_lt_top.ne
  have hsphere_top : volume.toSphere (univ : Set (Metric.sphere (0 : Euc 2) 1)) < ∞ :=
    measure_lt_top _ _
  set K_real : ℝ :=
    max (9 * volume.toSphere.real (univ : Set (Metric.sphere (0 : Euc 2) 1)) / ω_2) 3
  have hK_nonneg : 0 ≤ K_real := le_max_of_le_right (by norm_num)
  refine ⟨(ENNReal.measurable_ofReal.comp
    (continuous_norm.measurable.pow_const _)).aemeasurable, ?_, Real.toNNReal K_real, ?_⟩
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc 2))] with x hx
    simp only [invNorm2, ENNReal.ofReal_pos, Real.rpow_neg_one, inv_pos, norm_pos_iff.mpr hx,
      true_and, ENNReal.ofReal_lt_top]
  · rw [MeasureTheory.isMuckenhouptOneWith_iff]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc 2))] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine TauCeti.uncenteredMaximalFunction_le fun c r hxc ↦ ?_
    have hr : 0 < r := pos_of_mem_ball hxc
    have hvol_cr : volume (Metric.ball c r) = ENNReal.ofReal (r ^ 2 * ω_2) := by
      rw [Measure.addHaar_ball_of_pos volume c hr, finrank_euclideanSpace_fin,
        ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hr.le 2)]
    simp only [eNorm_eq_self]
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal K_real hK_nonneg,
      invNorm2, ← ENNReal.ofReal_mul hK_nonneg]
    by_cases hc : ‖c‖ ≤ 2 * r
    · have hsub : Metric.ball c r ⊆ Metric.ball (0 : Euc 2) (3 * r) := fun y hy ↦ by
        rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - c) + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
          _ < 3 * r := by linarith
      have havg_le : ⨍⁻ y in Metric.ball c r, invNorm2 y ∂volume ≤ ENNReal.ofReal
          (3 * volume.toSphere.real (univ : Set (Metric.sphere (0 : Euc 2) 1)) / (r * ω_2)) := by
        rw [setLAverage_eq, hvol_cr]
        have hlint_le : ∫⁻ y in Metric.ball c r, invNorm2 y ∂volume ≤
            volume.toSphere (univ : Set (Metric.sphere (0 : Euc 2) 1)) *
              ENNReal.ofReal (3 * r) := by
          rw [← withDensity_apply _ measurableSet_ball,
            ← withDensity_invNorm2_ball_zero (by positivity : 0 < 3 * r)]
          exact measure_mono hsub
        refine (ENNReal.div_le_div_right hlint_le _).trans_eq ?_
        rw [← ofReal_measureReal hsphere_top.ne, ← ENNReal.ofReal_mul measureReal_nonneg,
          ← ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hr 2) hω_pos)]
        congr 1; field_simp [hr.ne', hω_pos.ne']
      refine havg_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hx_lt : ‖x‖ ≤ 3 * r := by
        rw [mem_ball, dist_eq_norm] at hxc
        calc ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ 3 * r := by linarith
      calc 3 * volume.toSphere.real (univ : Set (Metric.sphere (0 : Euc 2) 1)) / (r * ω_2)
          = (9 * volume.toSphere.real (univ : Set (Metric.sphere (0 : Euc 2) 1)) / ω_2) *
              (3 * r)⁻¹ := by field_simp [hr.ne', hω_pos.ne']; ring
        _ ≤ K_real * ‖x‖ ^ (-1 : ℝ) := mul_le_mul (le_max_left _ _)
            (by rw [Real.rpow_neg_one]; exact inv_anti₀ hx_pos hx_lt) (by positivity) hK_nonneg
    · push Not at hc
      have hc_pos : 0 < ‖c‖ := by linarith
      have hpt : ∀ y ∈ Metric.ball c r,
          invNorm2 y ≤ ENNReal.ofReal ((‖c‖ / 2) ^ (-1 : ℝ)) := fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy
        have hy_ge : ‖c‖ / 2 ≤ ‖y‖ := by
          have htri : ‖c‖ ≤ ‖c - y‖ + ‖y‖ := by
            simpa [sub_add_cancel] using norm_add_le (c - y) y
          rw [norm_sub_rev] at htri; linarith
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos (half_pos hc_pos) hy_ge (by norm_num))
      have havg_le : ⨍⁻ y in Metric.ball c r, invNorm2 y ∂volume ≤
          ENNReal.ofReal ((‖c‖ / 2) ^ (-1 : ℝ)) := by
        rw [setLAverage_eq]
        refine (ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_ball hpt) _).trans_eq ?_
        rw [setLIntegral_const, ENNReal.mul_div_cancel_right
          (by rw [hvol_cr]; exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr 2) hω_pos)).ne')
          (by rw [hvol_cr]; exact ENNReal.ofReal_ne_top)]
      refine havg_le.trans (ENNReal.ofReal_le_ofReal ?_)
      have hx_le : ‖x‖ ≤ 3 * (‖c‖ / 2) := by
        rw [mem_ball, dist_eq_norm] at hxc
        calc ‖x‖ = ‖(x - c) + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
          _ ≤ 3 * (‖c‖ / 2) := by linarith
      have hbound : (‖c‖ / 2) ^ (-1 : ℝ) ≤ 3 * ‖x‖ ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, Real.rpow_neg_one]
        have h1 : (3 * (‖c‖ / 2))⁻¹ ≤ ‖x‖⁻¹ := inv_anti₀ hx_pos hx_le
        have h2 : (‖c‖ / 2)⁻¹ = 3 * (3 * (‖c‖ / 2))⁻¹ := by field_simp [hc_pos.ne']
        linarith
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hx_pos.le _))

/-- **Counterexample to line 1005 for $0 < \lambda < 1$.**
On $\mathbb{R}^2$, for $w(y) = \|y\|^{-1} \in A_1$, $x = 0$, $r = 1$, and sufficiently small
$\lambda \in (0, 1)$,
$$\lambda^2 [w]_{A_1} (w\mathrm{d}y)(B(0, 1)) < (w\mathrm{d}y)(B(0, \lambda)).$$ -/
theorem exists_counterexample_muckenhouptOne_ball_scaling_lt_one :
    ∃ (w : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin 2)) (r lam : ℝ),
      0 < r ∧ lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      MeasureTheory.IsMuckenhouptOne volume w ∧
      ENNReal.ofReal (lam ^ 2) * MeasureTheory.muckenhouptOneConst volume w *
          (volume.withDensity w) (Metric.ball x r) <
        (volume.withDensity w) (Metric.ball x (lam * r)) := by
  have hw := isMuckenhouptOne_invNorm2
  set K : ℝ≥0∞ := MeasureTheory.muckenhouptOneConst volume invNorm2
  have hK_top : K < ∞ :=
    (MeasureTheory.isMuckenhouptOne_iff_muckenhouptOneConst_lt_top.mp hw).2.2
  have hKr_nn : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  set lam : ℝ := min (1 / 2) (1 / (2 * K.toReal + 1))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam_K : lam * K.toReal < 1 := by
    calc lam * K.toReal ≤ (1 / (2 * K.toReal + 1)) * K.toReal :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hKr_nn
      _ < 1 := by rw [one_div_mul_eq_div, div_lt_one (by linarith)]; linarith
  have hsphere_pos : 0 < volume.toSphere (univ : Set (Metric.sphere (0 : Euc 2) 1)) := by
    have : Nontrivial (Euc 2) := nontrivial_euc_of_one_le (by omega)
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hball0 : (volume.withDensity invNorm2) (Metric.ball (0 : Euc 2) 1) = 0 := by
      rw [withDensity_invNorm2_ball_zero zero_lt_one, h0, zero_mul]
    rw [withDensity_apply _ measurableSet_ball] at hball0
    have hae0 : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc 2) 1), invNorm2 y = 0 :=
      (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp
        (continuous_norm.measurable.pow_const _)).aemeasurable.restrict).mp hball0
    rw [ae_restrict_iff' measurableSet_ball] at hae0
    have hsub : Metric.ball (0 : Euc 2) 1 \ {(0 : Euc 2)} ⊆
        {y : Euc 2 | y ∈ Metric.ball (0 : Euc 2) 1 → invNorm2 y = 0}ᶜ := by
      intro y ⟨hyB, hy0⟩ hmem
      exact (ENNReal.ofReal_pos.mpr (by
        rw [Real.rpow_neg_one]; exact inv_pos.mpr (norm_pos_iff.mpr hy0))).ne' (hmem hyB)
    have hdiff_pos : 0 < volume (Metric.ball (0 : Euc 2) 1 \ {(0 : Euc 2)}) := by
      rw [measure_sdiff_null (measure_singleton (0 : Euc 2))]
      exact Metric.measure_ball_pos volume (0 : Euc 2) zero_lt_one
    exact hdiff_pos.ne' (measure_mono_null hsub (ae_iff.mp hae0))
  refine ⟨invNorm2, 0, 1, lam, zero_lt_one, ⟨hlam_pos, (min_le_left _ _).trans_lt (by norm_num)⟩,
    hw, ?_⟩
  change ENNReal.ofReal (lam ^ 2) * K * (volume.withDensity invNorm2) (Metric.ball 0 1) <
    (volume.withDensity invNorm2) (Metric.ball 0 (lam * 1))
  rw [mul_one, withDensity_invNorm2_ball_zero zero_lt_one,
    withDensity_invNorm2_ball_zero hlam_pos, ENNReal.ofReal_one, mul_one,
    mul_comm _ (volume.toSphere (univ : Set (Metric.sphere (0 : Euc 2) 1)))]
  refine ENNReal.mul_lt_mul_right hsphere_pos.ne' (measure_lt_top _ _).ne ?_
  have hreal_lt : lam ^ 2 * K.toReal < lam := by
    calc lam ^ 2 * K.toReal = lam * (lam * K.toReal) := by ring
      _ < lam * 1 := mul_lt_mul_of_pos_left hlam_K hlam_pos
      _ = lam := mul_one lam
  rw [← ENNReal.ofReal_toReal hK_top.ne, ← ENNReal.ofReal_mul (sq_nonneg lam)]
  exact (ENNReal.ofReal_lt_ofReal_iff hlam_pos).mpr hreal_lt

end BallScalingErratum

/-! ### 7. Corollary 4.4 and Joint Non-Vacuity Witness on $\mathbb{R}^3$ -/

section Corollary44

/-- **Corollary 4.4 (`lines 1007–1017`, compactly supported Lipschitz form).**
Let $n \ge 2$, $1 < p < n$, and $1 / p - 1 / p^* = 1 / n$. If $w \in A_1(\mathbb{R}^n)$ satisfies
$w(x) \ge c > 0$ Lebesgue almost everywhere, then there exists $C > 0$ such that
$$\|f\|_{L^{p^*}(w)} \le C \, \|\nabla f\|_{L^p(w)}$$
for all compactly supported Lipschitz functions $f : \mathbb{R}^n \to \mathbb{R}$. -/
theorem eLpNorm_le_eLpNorm_gradient_of_isMuckenhouptOne_lipschitz {n : ℕ} (hn : 2 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    {p pStar c : ℝ} (hp : 1 < p) (hpn : p < (n : ℝ))
    (hpq : 1 / p - 1 / pStar = 1 / (n : ℝ)) (hc : 0 < c)
    (hae : ∀ᵐ x ∂volume, ENNReal.ofReal c ≤ w x) :
    ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      LipschitzWith K f → HasCompactSupport f →
      eLpNorm f (ENNReal.ofReal pStar) (volume.withDensity w) ≤
        (C : ℝ≥0∞) *
          eLpNorm (fun x ↦ ‖gradient f x‖) (ENNReal.ofReal p) (volume.withDensity w) := by
  obtain ⟨c_n, hc_n_pos, hsub⟩ := exists_abs_le_potentialOp_norm_gradient hn
  obtain ⟨C_pot, hC_pot⟩ := eLpNorm_potentialOp_le_of_ae_lower_bound (by omega)
    (isDoublingMeasureWith_withDensity_of_isMuckenhouptOne hw) hp hpn hpq hc hae
  set μw := volume.withDensity w
  set α : ℝ := c_n * (MeasureTheory.muckenhouptOneConst volume w).toReal
  have hα_nn : 0 ≤ α := mul_nonneg hc_n_pos.le ENNReal.toReal_nonneg
  refine ⟨Real.toNNReal α * C_pot, fun K f hf_lip hf_supp ↦ ?_⟩
  have hpt_enorm : ∀ x : Euc n,
      ‖f x‖ₑ ≤ ENNReal.ofReal α * ‖potentialOp w (fun y ↦ ‖gradient f y‖) x‖ₑ := fun x ↦ by
    have hpot_nn : 0 ≤ potentialOp w (fun y ↦ ‖gradient f y‖) x :=
      potentialOp_nonneg (.of_forall fun _ ↦ norm_nonneg _) x
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hpot_nn,
      ← ENNReal.ofReal_mul hα_nn]
    exact ENNReal.ofReal_le_ofReal (hsub w hw K f hf_lip hf_supp x)
  calc eLpNorm f (ENNReal.ofReal pStar) μw
      ≤ eLpNorm (fun x ↦ α * potentialOp w (fun y ↦ ‖gradient f y‖) x)
          (ENNReal.ofReal pStar) μw :=
        eLpNorm_mono_eNorm hf_lip.continuous.aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hα_nn] using hpt_enorm x
    _ = ENNReal.ofReal α *
          eLpNorm (potentialOp w (fun y ↦ ‖gradient f y‖)) (ENNReal.ofReal pStar) μw := by
        simpa [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hα_nn] using
          eLpNorm_const_smul α (potentialOp w (fun y ↦ ‖gradient f y‖)) (ENNReal.ofReal pStar) μw
    _ ≤ ((Real.toNNReal α * C_pot : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun x ↦ ‖gradient f x‖) (ENNReal.ofReal p) μw := by
        rw [ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal (p := Real.toNNReal α),
          Real.coe_toNNReal α hα_nn, mul_assoc]
        exact mul_le_mul_right (hC_pot _
          (TauCeti.measurable_gradient (f := f)).norm.aestronglyMeasurable) _

/-- **Corollary 4.4 (`lines 1007–1017`, $C^\infty_c(\mathbb{R}^n)$ form).**
Let $n \ge 2$, $1 < p < n$, and $1 / p - 1 / p^* = 1 / n$. If $w \in A_1(\mathbb{R}^n)$ satisfies
$w(x) \ge c > 0$ Lebesgue almost everywhere, then there exists $C > 0$ such that
$$\|f\|_{L^{p^*}(w)} \le C \, \|\nabla f\|_{L^p(w)}$$
for all $f \in C^\infty_c(\mathbb{R}^n)$. -/
theorem eLpNorm_le_eLpNorm_gradient_of_isMuckenhouptOne {n : ℕ} (hn : 2 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : MeasureTheory.IsMuckenhouptOne volume w)
    {p pStar c : ℝ} (hp : 1 < p) (hpn : p < (n : ℝ))
    (hpq : 1 / p - 1 / pStar = 1 / (n : ℝ)) (hc : 0 < c)
    (hae : ∀ᵐ x ∂volume, ENNReal.ofReal c ≤ w x) :
    ∃ C : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      eLpNorm f (ENNReal.ofReal pStar) (volume.withDensity w) ≤
        (C : ℝ≥0∞) *
          eLpNorm (fun x ↦ ‖gradient f x‖) (ENNReal.ofReal p) (volume.withDensity w) := by
  obtain ⟨C, hC⟩ :=
    eLpNorm_le_eLpNorm_gradient_of_isMuckenhouptOne_lipschitz hn hw hp hpn hpq hc hae
  refine ⟨C, fun f hf hfc ↦ ?_⟩
  obtain ⟨K, hf_lip⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hfc (hf.of_le (by simp)) one_ne_zero
  exact hC K f hf_lip hfc

/-- **Joint non-vacuity witness on $\mathbb{R}^3$ (`n = 3`, `p = 2`, `p^* = 6`).**
Exhibits a non-constant $A_1(\mathbb{R}^3)$ weight $w \ge 1$ and a smooth compactly supported bump
function $f \in C^\infty_c(\mathbb{R}^3)$ with $f(0) = 1$, strictly positive $L^6(w)$ norm, and
finite $L^2(w)$ gradient norm satisfying all hypotheses and the conclusion of Corollary 4.4. -/
theorem exists_spatial_weighted_sobolev_witness :
    ∃ (w : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (C : ℝ≥0),
      (∃ x₁ x₂ : EuclideanSpace ℝ (Fin 3), w x₁ ≠ w x₂) ∧
      MeasureTheory.IsMuckenhouptOne volume w ∧
      (∀ᵐ x ∂volume, ENNReal.ofReal 1 ≤ w x) ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      HasCompactSupport f ∧
      f 0 = 1 ∧
      0 < eLpNorm f (ENNReal.ofReal 6) (volume.withDensity w) ∧
      eLpNorm (fun x ↦ ‖gradient f x‖) (ENNReal.ofReal 2) (volume.withDensity w) < ∞ ∧
      eLpNorm f (ENNReal.ofReal 6) (volume.withDensity w) ≤
        (C : ℝ≥0∞) *
          eLpNorm (fun x ↦ ‖gradient f x‖) (ENNReal.ofReal 2) (volume.withDensity w) := by
  let w : Euc 3 → ℝ≥0∞ := fun x ↦ if ‖x‖ < 1 then 2 else 1
  have hw_meas : Measurable w := Measurable.ite
    (isOpen_lt continuous_norm continuous_const).measurableSet measurable_const measurable_const
  have hw_bounds : ∀ x : Euc 3, 1 ≤ w x ∧ w x ≤ 2 := fun x ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_a1 : MeasureTheory.IsMuckenhouptOne volume w := by
    refine ⟨hw_meas.aemeasurable, .of_forall fun x ↦
      ⟨zero_lt_one.trans_le (hw_bounds x).1, (hw_bounds x).2.trans_lt (by norm_num)⟩, 2, ?_⟩
    rw [MeasureTheory.isMuckenhouptOneWith_iff]
    refine .of_forall fun x ↦ TauCeti.uncenteredMaximalFunction_le fun c r _ ↦ ?_
    simp only [eNorm_eq_self]
    have havg : ⨍⁻ z in Metric.ball c r, w z ∂volume ≤ 2 := by
      rw [setLAverage_eq]
      exact ENNReal.div_le_of_le_mul ((setLIntegral_mono' measurableSet_ball fun z _ ↦
        (hw_bounds z).2).trans (by rw [setLIntegral_const, mul_comm]))
    exact havg.trans ((mul_one 2).symm.trans_le (mul_le_mul_right (hw_bounds x).1 2))
  have hw_ge1 : ∀ᵐ x ∂volume, ENNReal.ofReal 1 ≤ w x :=
    .of_forall fun x ↦ by simpa only [ENNReal.ofReal_one] using (hw_bounds x).1
  obtain ⟨C, hC⟩ := eLpNorm_le_eLpNorm_gradient_of_isMuckenhouptOne (n := 3) (by omega) hw_a1
    (p := 2) (pStar := 6) (c := 1) (by norm_num) (by norm_num) (by norm_num) zero_lt_one hw_ge1
  let b : ContDiffBump (0 : Euc 3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) (⇑b) := b.contDiff
  have hf_supp : HasCompactSupport (⇑b) := b.hasCompactSupport
  have hnonconst : ∃ x₁ x₂ : Euc 3, w x₁ ≠ w x₂ := by
    refine ⟨0, WithLp.toLp 2 (fun _ : Fin 3 ↦ 2), ?_⟩
    have hnorm : ¬ ‖WithLp.toLp 2 (fun _ : Fin 3 ↦ (2 : ℝ))‖ < 1 := by
      rw [not_lt]
      have hcomp : (2 : ℝ) ≤ ‖WithLp.toLp 2 (fun _ : Fin 3 ↦ (2 : ℝ))‖ := by
        simpa using PiLp.norm_apply_le (WithLp.toLp 2 (fun _ : Fin 3 ↦ (2 : ℝ))) 0
      linarith
    simp [w, hnorm]
  have h6_pos : 0 < eLpNorm (⇑b) (ENNReal.ofReal 6) (volume.withDensity w) := by
    by_contra hle
    have hzero : eLpNorm (⇑b) (ENNReal.ofReal 6) (volume.withDensity w) = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp hle)
    rw [eLpNorm_eq_zero_iff (by norm_num)] at hzero
    have hmeas_s : MeasurableSet {x : Euc 3 | b x ≠ 0} :=
      (isOpen_ne.preimage hf_smooth.continuous).measurableSet
    change ∀ᵐ x ∂volume.withDensity w, b x = 0 at hzero
    rw [ae_iff, withDensity_apply _ hmeas_s] at hzero
    have hae_s : ∀ᵐ x ∂volume.restrict {x : Euc 3 | b x ≠ 0}, w x = 0 :=
      (lintegral_eq_zero_iff' hw_meas.aemeasurable.restrict).mp hzero
    rw [ae_restrict_iff' hmeas_s] at hae_s
    have hvol_s : volume {x : Euc 3 | b x ≠ 0} = 0 := by
      rw [← compl_compl {x : Euc 3 | b x ≠ 0}, compl_ofPred, ← ae_iff]
      exact hae_s.mono fun x hx hbx ↦ (zero_lt_one.trans_le (hw_bounds x).1).ne' (hx hbx)
    have hsub : Metric.ball (0 : Euc 3) 1 ⊆ {x : Euc 3 | b x ≠ 0} := fun z hz ↦ by
      simp [b.one_of_mem_closedBall (ball_subset_closedBall hz)]
    have : Nontrivial (Euc 3) := nontrivial_euc_of_one_le (by omega)
    exact (Metric.measure_ball_pos volume (0 : Euc 3) zero_lt_one).ne'
      (measure_mono_null hsub hvol_s)
  have h2_lt_top : eLpNorm (fun x : Euc 3 ↦ ‖gradient (⇑b) x‖)
      (ENNReal.ofReal 2) (volume.withDensity w) < ∞ := by
    obtain ⟨K, hb_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf_supp
      (hf_smooth.of_le (by simp)) one_ne_zero
    obtain ⟨R, hR⟩ := hf_supp.gradient.isBounded.subset_ball (0 : Euc 3)
    have hfin_ball : (volume.withDensity w) (Metric.ball (0 : Euc 3) (max 1 R)) < ∞ := by
      rw [withDensity_apply _ measurableSet_ball]
      exact ((setLIntegral_mono' measurableSet_ball fun x _ ↦ (hw_bounds x).2).trans_eq
        (setLIntegral_const _ _)).trans_lt (ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top)
    have hpt_bd : ∀ x : Euc 3, ‖‖gradient (⇑b) x‖‖ₑ ≤
        ‖(Metric.ball (0 : Euc 3) (max 1 R)).indicator (fun _ : Euc 3 ↦ (K : ℝ)) x‖ₑ := by
      intro x; by_cases hx : x ∈ Metric.ball (0 : Euc 3) (max 1 R)
      · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _),
          TauCeti.norm_gradient_eq_norm_fderiv, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg K.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hb_lip)
      · rw [indicator_of_notMem hx]
        have hg0 : gradient (⇑b) x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hx (ball_subset_ball (le_max_right 1 R) (hR hmem))
        simp [hg0]
    calc eLpNorm (fun x : Euc 3 ↦ ‖gradient (⇑b) x‖) (ENNReal.ofReal 2) (volume.withDensity w)
        ≤ eLpNorm ((Metric.ball (0 : Euc 3) (max 1 R)).indicator (fun _ : Euc 3 ↦ (K : ℝ)))
            (ENNReal.ofReal 2) (volume.withDensity w) := eLpNorm_mono_eNorm
          (TauCeti.measurable_gradient (f := (⇑b))).norm.aestronglyMeasurable hpt_bd
      _ = ‖(K : ℝ)‖ₑ * (volume.withDensity w) (Metric.ball (0 : Euc 3) (max 1 R)) ^
            (1 / (ENNReal.ofReal 2).toReal) := eLpNorm_indicator_const
          measurableSet_ball.nullMeasurableSet (by norm_num) ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top eNorm_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin_ball.ne)
  exact ⟨w, ⇑b, C, hnonconst, hw_a1, hw_ge1, hf_smooth, hf_supp,
    b.one_of_mem_closedBall (mem_closedBall_self zero_le_one), h6_pos, h2_lt_top,
    hC (⇑b) hf_smooth hf_supp⟩

end Corollary44

end Papers.arxiv_2406_13772

end
