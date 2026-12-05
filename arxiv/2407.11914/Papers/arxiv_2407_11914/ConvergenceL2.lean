module

public import Mathlib.Probability.Martingale.Upcrossing
public import Mathlib.Probability.Process.LimitProcess

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Probability.Martingale.Convergence

/-!
# Upcrossings, Doob's Forward Convergence Theorem, and $L^2$ Martingales

This module formalizes the second half of Section 5 (lines 560–607) of
`main.tex` (`arXiv:2407.11914v1`), covering:

1. **$L^p$ membership and $L^p$-bounded processes**: characterization of real-valued $L^p(\mu)$
   membership via finiteness of $\int |X|^p \, d\mu$ for $p > 0$, representation of the real
   $L^p$ norm as $(\int |X|^p \, d\mu)^{1/p}$, and equivalence between boundedness above of the
   sequence of real $L^p$ norms and existence of a uniform finite `ℝ≥0` bound on `eLpNorm`.
2. **Doob's upcrossing inequality and almost-sure finiteness for supermartingales**: the finite
   horizon estimate $(b - a) \mathbb{E}[U_N[a, b]] \le \mathbb{E}[(X_N - a)^-]$ for real-valued
   supermartingales, monotone-convergence passage to $U_\infty[a, b]$ under $L^1$-boundedness on
   a probability space, and $\mathbb{P}(U_\infty[a, b] = \infty) = 0$ for $a < b$.
3. **Doob's forward convergence theorem and nonnegative supermartingales**: almost-sure convergence
   of $L^1$-bounded supermartingales to an integrable limit `ℱ.limitProcess X μ` satisfying the
   Fatou bound $\mathbb{E}[|X_\infty|] \le \sup_n \mathbb{E}[|X_n|]$, together with automatic
   $L^1$-boundedness $\mathbb{E}[|X_n|] = \mathbb{E}[X_n] \le \mathbb{E}[X_0]$ and almost-sure
   convergence for nonnegative supermartingales.
4. **$L^2$-martingale increment orthogonality, Pythagorean identity, and $L^2$ convergence**:
   orthogonality $M_v - M_u \perp L^2(\mathcal{F}_u)$ and increment orthogonality across ordered
   time intervals, the Pythagorean decomposition of $\mathbb{E}[M_n^2]$, equivalence between
   $L^2$-boundedness and summability of $\sum_k \mathbb{E}[(M_{k+1} - M_k)^2]$, almost-sure and
   $L^2$ convergence to `ℱ.limitProcess M μ` with the exact tail-variance identity, a counterexample
   refuting literal convergence to $M_0$, and a non-degenerate intended-domain convergence witness.

## Main declarations

* **Definitions of $L^p$ membership and $L^p$-boundedness**:
  `MeasureTheory.memLp_real_iff_lintegral_rpow_lt_top`,
  `MeasureTheory.toReal_eLpNorm_eq_integral_abs_rpow`,
  `MeasureTheory.bddAbove_eLpNorm_toReal_iff_exists_bound`,
  `MeasureTheory.bddAbove_rpow_integral_abs_rpow_iff_exists_bound`.
* **Doob's upcrossing inequality and infinite-horizon upcrossing bounds**:
  `MeasureTheory.Supermartingale.mul_integral_upcrossingsBefore_le_integral_negPart`,
  `MeasureTheory.Supermartingale.mul_lintegral_upcrossings_le`,
  `MeasureTheory.Supermartingale.mul_lintegral_upcrossings_le_of_eLpNorm_one_bdd`,
  `MeasureTheory.Supermartingale.mul_integral_toReal_upcrossings_le`,
  `MeasureTheory.Supermartingale.measure_upcrossings_eq_top`.
* **Doob's forward convergence theorem and nonnegative supermartingales**:
  `MeasureTheory.Supermartingale.exists_ae_tendsto_of_l1_bdd`,
  `MeasureTheory.Supermartingale.ae_tendsto_limitProcess_of_l1_bdd`,
  `MeasureTheory.Supermartingale.ae_tendsto_limitProcess_of_eLpNorm_one_bdd`,
  `MeasureTheory.Supermartingale.integral_abs_le_zero_of_nonneg`,
  `MeasureTheory.Supermartingale.ae_tendsto_limitProcess_of_forall_nonneg`.
* **$L^2$-martingale orthogonality, Pythagorean identity, and $L^2$ convergence**:
  `MeasureTheory.Martingale.integral_mul_sub_eq_zero_of_memLp_two`,
  `MeasureTheory.Martingale.integral_increment_mul_increment_eq_zero`,
  `MeasureTheory.Martingale.integral_sq_eq_add_sum_increment_sq`,
  `MeasureTheory.Martingale.bddAbove_integral_sq_iff_summable_increment_sq`,
  `MeasureTheory.Martingale.bddAbove_eLpNorm_two_iff_summable_increment_sq`,
  `MeasureTheory.Martingale.l2_convergence_of_summable_increment_sq`.
* **Statement-discrepancy counterexample and intended-domain convergence witness**:
  `MeasureTheory.exists_l2_martingale_summable_increment_sq_not_tendsto_zero_val`,
  `MeasureTheory.exists_nontrivial_l2_martingale_tendsto_limitProcess`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.11914v1`), Section 5,
lines 560–607:
* Lines 561–563 ($L^p$ membership and norm $(\mathbb{E}[|X|^p])^{1/p}$ for $p > 0$):
  `MeasureTheory.memLp_real_iff_lintegral_rpow_lt_top`,
  `MeasureTheory.toReal_eLpNorm_eq_integral_abs_rpow`.
* Lines 564–566 ($L^p$-bounded processes $\sup_n \|X_n\|_p < \infty \iff \exists K,
  \|X_n\|_p \le K$):
  `MeasureTheory.bddAbove_eLpNorm_toReal_iff_exists_bound`,
  `MeasureTheory.bddAbove_rpow_integral_abs_rpow_iff_exists_bound`.
* Lines 567–569 (Doob's upcrossing lemma for supermartingales):
  `MeasureTheory.Supermartingale.mul_integral_upcrossingsBefore_le_integral_negPart`.
* Lines 571–576 (infinite-horizon upcrossing bound and $\mathbb{P}(U_\infty = \infty) = 0$):
  `MeasureTheory.Supermartingale.mul_lintegral_upcrossings_le`,
  `MeasureTheory.Supermartingale.mul_lintegral_upcrossings_le_of_eLpNorm_one_bdd`,
  `MeasureTheory.Supermartingale.mul_integral_toReal_upcrossings_le`,
  `MeasureTheory.Supermartingale.measure_upcrossings_eq_top`.
* Lines 580–585 (Doob's forward convergence theorem and Fatou $L^1$ bound):
  `MeasureTheory.Supermartingale.exists_ae_tendsto_of_l1_bdd`,
  `MeasureTheory.Supermartingale.ae_tendsto_limitProcess_of_l1_bdd`,
  `MeasureTheory.Supermartingale.ae_tendsto_limitProcess_of_eLpNorm_one_bdd`.
* Lines 586–588 (automatic $L^1$ bound and convergence for nonnegative supermartingales):
  `MeasureTheory.Supermartingale.integral_abs_le_zero_of_nonneg`,
  `MeasureTheory.Supermartingale.ae_tendsto_limitProcess_of_forall_nonneg`.
* Lines 592–597 ($M_v - M_u \perp L^2(\mathcal{F}_u)$ and increment orthogonality):
  `MeasureTheory.Martingale.integral_mul_sub_eq_zero_of_memLp_two`,
  `MeasureTheory.Martingale.integral_increment_mul_increment_eq_zero`.
* Lines 598–606 (Pythagorean theorem, $L^2$-boundedness characterization, $L^2$ convergence, and
  tail-variance identity):
  `MeasureTheory.Martingale.integral_sq_eq_add_sum_increment_sq`,
  `MeasureTheory.Martingale.bddAbove_integral_sq_iff_summable_increment_sq`,
  `MeasureTheory.Martingale.bddAbove_eLpNorm_two_iff_summable_increment_sq`,
  `MeasureTheory.Martingale.l2_convergence_of_summable_increment_sq`,
  `MeasureTheory.exists_l2_martingale_summable_increment_sq_not_tendsto_zero_val`,
  `MeasureTheory.exists_nontrivial_l2_martingale_tendsto_limitProcess`.

## Statement discrepancy note

In `main.tex` (`arXiv:2407.11914v1`), line 599 writes
"$M_n \rightarrow M_0$ almost surely in $L^2$" in the statement of the $L^2$ martingale convergence
theorem, whereas lines 604–605 of its proof write $M_n \to M_\infty$ almost surely and bound
$\mathbb{E}[(M_\infty - M_n)^2] = \sum_{k=n+1}^\infty \mathbb{E}[(M_k - M_{k-1})^2] \to 0$.
A non-constant $L^2$-martingale starting at $M_0 = 0$ with summable squared increments (such as
the one-step fair-coin martingale on `Bool`) satisfies every hypothesis of the theorem with
$\sum_{k=0}^\infty \mathbb{E}[(M_{k+1} - M_k)^2] = 1$, yet converges neither almost surely nor in
$L^2$ to $M_0$ (`exists_l2_martingale_summable_increment_sq_not_tendsto_zero_val`).
Replacing $M_0$ by the limit random variable `ℱ.limitProcess M μ` yields the sharp convergence and
tail-variance theorem (`Martingale.l2_convergence_of_summable_increment_sq`).
-/

public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2407_11914

/-! ### $L^p$ membership and $L^p$-bounded processes -/

section LpMembershipAndBoundedness

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma lintegral_enorm_rpow_eq_lintegral_ofReal_abs_rpow {p : ℝ} (hp : 0 < p)
    (X : Ω → ℝ) :
    ∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ := by
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- For a real exponent `p > 0` and an almost-everywhere strongly measurable real-valued random
variable `X`, membership `MemLp X (ENNReal.ofReal p) μ` holds if and only if the lower Lebesgue
integral `∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ` is finite. -/
theorem memLp_real_iff_lintegral_rpow_lt_top {p : ℝ} (hp : 0 < p) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) :
    MemLp X (ENNReal.ofReal p) μ ↔ ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ < ⊤ := by
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have heq : eLpNorm X (ENNReal.ofReal p) μ =
      (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hX,
      ENNReal.toReal_ofReal hp.le, lintegral_enorm_rpow_eq_lintegral_ofReal_abs_rpow hp X]
  rw [memLp_iff, heq, ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)]

/-- For a real exponent `p > 0` and `X` belonging to `L^p(μ)`, the real-valued $L^p$ seminorm
`(eLpNorm X (ENNReal.ofReal p) μ).toReal` equals `(∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)`. -/
theorem toReal_eLpNorm_eq_integral_abs_rpow {p : ℝ} (hp : 0 < p) {X : Ω → ℝ}
    (hLp : MemLp X (ENNReal.ofReal p) μ) :
    (eLpNorm X (ENNReal.ofReal p) μ).toReal = (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) := by
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hint : Integrable (fun ω ↦ |X ω| ^ p) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      (integrable_norm_rpow_iff hLp.aestronglyMeasurable hq0 ENNReal.ofReal_ne_top).mpr hLp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hLp.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, lintegral_enorm_rpow_eq_lintegral_ofReal_abs_rpow hp X,
    ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)
      hint.aestronglyMeasurable]

private lemma toReal_eLpNorm_two_sq_eq_integral_sq {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    (eLpNorm Y 2 μ).toReal ^ 2 = ∫ ω, (Y ω) ^ 2 ∂μ := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hY' : MemLp Y (ENNReal.ofReal 2) μ := h2.symm ▸ hY
  have hto := toReal_eLpNorm_eq_integral_abs_rpow (by norm_num : (0 : ℝ) < 2) hY'
  rw [h2] at hto
  rw [hto]
  have hint_nn : 0 ≤ ∫ ω, |Y ω| ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) 2
  calc
    ((∫ ω, |Y ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2
        = ((∫ ω, |Y ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) := by
          rw [Real.rpow_two]
    _ = ∫ ω, |Y ω| ^ (2 : ℝ) ∂μ := by
          rw [← Real.rpow_mul hint_nn]
          norm_num
    _ = ∫ ω, (Y ω) ^ 2 ∂μ := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [Real.rpow_two, sq_abs]

/-- For a discrete-time process `X : ℕ → Ω → ℝ` whose marginals belong to `L^p(μ)`, the range of
real-valued $L^p$ norms `n ↦ (eLpNorm (X n) (ENNReal.ofReal p) μ).toReal` is bounded above in `ℝ`
if and only if there exists a uniform finite bound `K : ℝ≥0` on `eLpNorm (X n) (ENNReal.ofReal p) μ`
for all `n : ℕ`. -/
theorem bddAbove_eLpNorm_toReal_iff_exists_bound {p : ℝ} {X : ℕ → Ω → ℝ}
    (hLp : ∀ n, MemLp (X n) (ENNReal.ofReal p) μ) :
    BddAbove (Set.range fun n ↦ (eLpNorm (X n) (ENNReal.ofReal p) μ).toReal) ↔
      ∃ K : ℝ≥0, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ K := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Real.toNNReal C, fun n ↦ ?_⟩
    rw [← ENNReal.ofReal_toReal (hLp n).eLpNorm_ne_top, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hC ⟨n, rfl⟩).trans (Real.le_coe_toNNReal C))
  · rintro ⟨K, hK⟩
    refine ⟨K, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hK n)

/-- For `p > 0` and a discrete-time process `X : ℕ → Ω → ℝ` in `L^p(μ)`, boundedness above of the
sequence `n ↦ (∫ ω, |X n ω| ^ p ∂μ) ^ (1 / p)` is equivalent to existence of a uniform bound
`K : ℝ≥0` on `eLpNorm (X n) (ENNReal.ofReal p) μ`. -/
theorem bddAbove_rpow_integral_abs_rpow_iff_exists_bound {p : ℝ} (hp : 0 < p) {X : ℕ → Ω → ℝ}
    (hLp : ∀ n, MemLp (X n) (ENNReal.ofReal p) μ) :
    BddAbove (Set.range fun n ↦ (∫ ω, |X n ω| ^ p ∂μ) ^ (1 / p)) ↔
      ∃ K : ℝ≥0, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ K := by
  have heq : (fun n ↦ (∫ ω, |X n ω| ^ p ∂μ) ^ (1 / p)) =
      fun n ↦ (eLpNorm (X n) (ENNReal.ofReal p) μ).toReal := by
    ext n
    exact (toReal_eLpNorm_eq_integral_abs_rpow hp (hLp n)).symm
  rw [heq]
  exact bddAbove_eLpNorm_toReal_iff_exists_bound hLp

end LpMembershipAndBoundedness

/-! ### Doob's upcrossing inequality for supermartingales -/

section SupermartingaleUpcrossingFinite

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma mul_upcrossingsBefore_sub_negPart_le {a b : ℝ} (hab : a < b) (X : ℕ → Ω → ℝ)
    (N : ℕ) (ω : Ω) :
    (b - a) * (upcrossingsBefore a b X N ω : ℝ) - (X N ω - a)⁻ ≤
      ∑ k ∈ Finset.range N, upcrossingStrat a b X N k ω * (X (k + 1) ω - X k ω) := by
  by_cases ha : a ≤ X N ω
  · have hneg0 : (X N ω - a)⁻ = 0 := negPart_eq_zero.mpr (sub_nonneg.mpr ha)
    rw [hneg0, sub_zero]
    simpa only [Pi.sub_apply] using mul_upcrossingsBefore_le ha hab
  · push Not at ha
    by_cases hN : N = 0
    · subst hN
      simp only [upcrossingsBefore_zero, Nat.cast_zero, mul_zero, zero_sub, Finset.range_zero,
        Finset.sum_empty, neg_nonpos]
      exact negPart_nonneg _
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    let U := upcrossingsBefore a b X N ω
    have hUN : U < N := by
      have hlt : upperCrossingTime a b X N U ω < N :=
        upperCrossingTime_lt_of_le_upcrossingsBefore hN_pos hab le_rfl
      by_contra hge
      have hle : N ≤ U := Nat.not_lt.mp hge
      exact hlt.ne (upperCrossingTime_eq_of_bound_le hab hle)
    have htele : ∀ k, ∑ n ∈ Finset.range N,
        (Set.Ico (lowerCrossingTime a b X N k ω)
          (upperCrossingTime a b X N (k + 1) ω)).indicator (fun m ↦ X (m + 1) ω - X m ω) n =
        stoppedValue X (fun ω' ↦ (upperCrossingTime a b X N (k + 1) ω' : ℕ)) ω -
          stoppedValue X (fun ω' ↦ (lowerCrossingTime a b X N k ω' : ℕ)) ω := by
      intro k
      have hflt : Finset.filter (fun i ↦ i ∈ Set.Ico (lowerCrossingTime a b X N k ω)
          (upperCrossingTime a b X N (k + 1) ω)) (Finset.range N) =
          Finset.Ico (lowerCrossingTime a b X N k ω) (upperCrossingTime a b X N (k + 1) ω) := by
        ext i
        simp only [Set.mem_Ico, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
          and_iff_right_iff_imp, and_imp]
        exact fun _ h ↦ lt_of_lt_of_le h upperCrossingTime_le
      rw [Finset.sum_indicator_eq_sum_filter, hflt,
        Finset.sum_Ico_eq_add_neg _ lowerCrossingTime_le_upperCrossingTime_succ,
        Finset.sum_range_sub fun n ↦ X n ω, Finset.sum_range_sub fun n ↦ X n ω, neg_sub,
        sub_add_sub_cancel]
      rfl
    have hrhs : ∑ k ∈ Finset.range N, upcrossingStrat a b X N k ω * (X (k + 1) ω - X k ω) =
        ∑ k ∈ Finset.range N,
          (stoppedValue X (fun ω' ↦ (upperCrossingTime a b X N (k + 1) ω' : ℕ)) ω -
            stoppedValue X (fun ω' ↦ (lowerCrossingTime a b X N k ω' : ℕ)) ω) := by
      simp_rw [upcrossingStrat, Finset.sum_mul,
        ← Set.indicator_mul_left _ _ (fun x ↦ X (x + 1) ω - X x ω), Pi.one_apply, one_mul]
      rw [Finset.sum_comm]
      simp_rw [htele]
    rw [hrhs]
    let term : ℕ → ℝ := fun k ↦
      stoppedValue X (fun ω' ↦ (upperCrossingTime a b X N (k + 1) ω' : ℕ)) ω -
        stoppedValue X (fun ω' ↦ (lowerCrossingTime a b X N k ω' : ℕ)) ω
    change (b - a) * (U : ℝ) - (X N ω - a)⁻ ≤ ∑ k ∈ Finset.range N, term k
    have hsplit : ∑ k ∈ Finset.range N, term k =
        (∑ k ∈ Finset.range U, term k) + term U + ∑ k ∈ Finset.Ico (U + 1) N, term k := by
      rw [← Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hUN)]
    rw [hsplit]
    have h_before : (b - a) * (U : ℝ) ≤ ∑ k ∈ Finset.range U, term k := by
      calc
        (b - a) * (U : ℝ) = ∑ _k ∈ Finset.range U, (b - a) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ Finset.range U, term k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact le_sub_of_le_upcrossingsBefore hN_pos hab (Finset.mem_range.mp hk)
    have h_at : -(X N ω - a)⁻ ≤ term U := by
      dsimp only [term]
      have hup_eq := upperCrossingTime_eq_of_upcrossingsBefore_lt
        (f := X) (ω := ω) hab (Nat.lt_succ_self U)
      by_cases heq : lowerCrossingTime a b X N U ω = N
      · have hsame : stoppedValue X (fun ω' ↦ (upperCrossingTime a b X N (U + 1) ω' : ℕ)) ω =
            stoppedValue X (fun ω' ↦ (lowerCrossingTime a b X N U ω' : ℕ)) ω := by
          simp only [stoppedValue, hup_eq, heq]
        rw [hsame, sub_self, neg_nonpos]
        exact negPart_nonneg _
      · have hup_val : stoppedValue X (fun ω' ↦ (upperCrossingTime a b X N (U + 1) ω' : ℕ)) ω =
            X N ω := by
          simp only [stoppedValue, hup_eq, ← ENat.some_eq_natCast, WithTop.untopD_coe]
        rw [hup_val]
        have hlow : stoppedValue X (fun ω' ↦ (lowerCrossingTime a b X N U ω' : ℕ)) ω ≤ a :=
          stoppedValue_lowerCrossingTime heq
        have hneg_eq : (X N ω - a)⁻ = a - X N ω := by
          rw [negPart_eq_neg.mpr (sub_nonpos.mpr ha.le), neg_sub]
        linarith
    have h_after : ∑ k ∈ Finset.Ico (U + 1) N, term k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      exact sub_eq_zero_of_upcrossingsBefore_lt hab (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1)
    linarith

/-- **Doob's upcrossing inequality for supermartingales**: on a finite measure space, for any real
thresholds `a` and `b`, real-valued supermartingale `X`, and finite horizon `N : ℕ`,
`(b - a) * ∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂μ ≤ ∫ ω, (X N ω - a)⁻ ∂μ`. -/
theorem Supermartingale.mul_integral_upcrossingsBefore_le_integral_negPart [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (a b : ℝ) (hX : Supermartingale X ℱ μ) (N : ℕ) :
    (b - a) * ∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂μ ≤ ∫ ω, (X N ω - a)⁻ ∂μ := by
  by_cases hab : a < b
  · have hsub_tr : Submartingale (fun n : ℕ ↦
        ∑ k ∈ Finset.range n, upcrossingStrat a b X N k * ((-X) (k + 1) - (-X) k)) ℱ μ :=
      hX.neg.sum_mul_sub hX.stronglyAdapted.upcrossingStrat (fun _ _ ↦ upcrossingStrat_le_one)
        (fun _ _ ↦ upcrossingStrat_nonneg)
    have hint_tr_nonneg : 0 ≤ ∫ ω,
        (∑ k ∈ Finset.range N, upcrossingStrat a b X N k * ((-X) (k + 1) - (-X) k)) ω ∂μ := by
      have hle := hsub_tr.setIntegral_le (Nat.zero_le N) MeasurableSet.univ
      simpa only [Measure.restrict_univ, Finset.range_zero, Finset.sum_empty, Pi.zero_apply,
        integral_zero] using hle
    have heq : (fun ω ↦ ∑ k ∈ Finset.range N,
        upcrossingStrat a b X N k ω * (X (k + 1) ω - X k ω)) =
        -fun ω ↦ (∑ k ∈ Finset.range N,
          upcrossingStrat a b X N k * ((-X) (k + 1) - (-X) k)) ω := by
      ext ω
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hint_tr_nonpos : ∫ ω,
        (∑ k ∈ Finset.range N, upcrossingStrat a b X N k ω * (X (k + 1) ω - X k ω)) ∂μ ≤ 0 := by
      rw [heq, Pi.neg_def, integral_neg]
      linarith
    have hint_U : Integrable (fun ω ↦ (b - a) * (upcrossingsBefore a b X N ω : ℝ)) μ :=
      (hX.stronglyAdapted.integrable_upcrossingsBefore hab).const_mul (b - a)
    have hint_neg : Integrable (fun ω ↦ (X N ω - a)⁻) μ :=
      ((hX.integrable N).sub (integrable_const a)).neg.pos_part
    have hint_sum : Integrable
        (fun ω ↦ ∑ k ∈ Finset.range N, upcrossingStrat a b X N k ω * (X (k + 1) ω - X k ω)) μ := by
      rw [heq]
      exact (hsub_tr.integrable N).neg
    have hmono : ∫ ω, ((b - a) * (upcrossingsBefore a b X N ω : ℝ) - (X N ω - a)⁻) ∂μ ≤
        ∫ ω, (∑ k ∈ Finset.range N, upcrossingStrat a b X N k ω * (X (k + 1) ω - X k ω)) ∂μ :=
      integral_mono (hint_U.sub hint_neg) hint_sum
        (mul_upcrossingsBefore_sub_negPart_le hab X N)
    rw [integral_sub hint_U hint_neg, integral_const_mul] at hmono
    linarith
  · have hba : b - a ≤ 0 := sub_nonpos.mpr (not_lt.mp hab)
    have hU_nn : 0 ≤ ∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂μ :=
      integral_nonneg fun _ ↦ Nat.cast_nonneg _
    exact (mul_nonpos_of_nonpos_of_nonneg hba hU_nn).trans
      (integral_nonneg fun _ ↦ negPart_nonneg _)

end SupermartingaleUpcrossingFinite

/-! ### Infinite-horizon upcrossing bounds and almost-sure finiteness -/

section SupermartingaleUpcrossingInfinite

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

/-- On a probability space, if `X` is an $L^1$-bounded real-valued supermartingale and `a < b`,
then `ENNReal.ofReal (b - a) * ∫⁻ ω, upcrossings a b X ω ∂μ` is bounded by
`ENNReal.ofReal (|a| + ⨆ m, ∫ ω, |X m ω| ∂μ)` and is strictly finite (`< ⊤`). -/
theorem Supermartingale.mul_lintegral_upcrossings_le (hX : Supermartingale X ℱ μ)
    (hbdd : BddAbove (Set.range fun m ↦ ∫ ω, |X m ω| ∂μ)) {a b : ℝ} (hab : a < b) :
    ENNReal.ofReal (b - a) * ∫⁻ ω, upcrossings a b X ω ∂μ ≤
        ENNReal.ofReal (|a| + ⨆ m, ∫ ω, |X m ω| ∂μ) ∧
      ENNReal.ofReal (b - a) * ∫⁻ ω, upcrossings a b X ω ∂μ < ⊤ := by
  have hle : ENNReal.ofReal (b - a) * ∫⁻ ω, upcrossings a b X ω ∂μ ≤
      ENNReal.ofReal (|a| + ⨆ m, ∫ ω, |X m ω| ∂μ) := by
    simp_rw [upcrossings]
    rw [lintegral_iSup (μ := μ)
      (f := fun N ω ↦ (upcrossingsBefore a b X N ω : ℝ≥0∞))
      (fun N ↦ measurable_from_top.comp (hX.stronglyAdapted.measurable_upcrossingsBefore hab))
      (fun N M hNM ω ↦ Nat.cast_le.mpr (upcrossingsBefore_mono hab hNM ω)),
      ENNReal.mul_iSup, iSup_le_iff]
    intro N
    have hU_int := hX.stronglyAdapted.integrable_upcrossingsBefore (μ := μ) (N := N) hab
    have hcast : ∫⁻ ω, (upcrossingsBefore a b X N ω : ℝ≥0∞) ∂μ =
        ENNReal.ofReal (∫ ω, (upcrossingsBefore a b X N ω : ℝ) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hU_int (.of_forall fun _ ↦ Nat.cast_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.ofReal_natCast]
    rw [hcast, ← ENNReal.ofReal_mul (sub_pos.mpr hab).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hstep1 := Supermartingale.mul_integral_upcrossingsBefore_le_integral_negPart a b hX N
    have hint_neg : Integrable (fun ω ↦ (X N ω - a)⁻) μ :=
      ((hX.integrable N).sub (integrable_const a)).neg.pos_part
    have hint_bound : Integrable (fun ω ↦ |X N ω| + |a|) μ :=
      (hX.integrable N).abs.add (integrable_const |a|)
    have hstep2 : ∫ ω, (X N ω - a)⁻ ∂μ ≤ ∫ ω, (|X N ω| + |a|) ∂μ := by
      refine integral_mono hint_neg hint_bound fun ω ↦ ?_
      have h1 : (X N ω - a)⁻ ≤ |X N ω - a| := by
        by_cases h0 : 0 ≤ X N ω - a
        · rw [negPart_eq_zero.mpr h0]
          exact abs_nonneg _
        · rw [negPart_eq_neg.mpr (le_of_not_ge h0)]
          exact neg_le_abs _
      exact h1.trans (abs_sub (X N ω) a)
    rw [integral_add (hX.integrable N).abs (integrable_const |a|), integral_const,
      probReal_univ, one_smul] at hstep2
    have hsup : ∫ ω, |X N ω| ∂μ ≤ ⨆ m, ∫ ω, |X m ω| ∂μ := le_ciSup hbdd N
    linarith
  exact ⟨hle, hle.trans_lt ENNReal.ofReal_lt_top⟩

/-- `eLpNorm` version of the infinite-horizon upcrossing inequality on a probability space: if
`∀ n, eLpNorm (X n) 1 μ ≤ R` and `a < b`, then
`ENNReal.ofReal (b - a) * ∫⁻ ω, upcrossings a b X ω ∂μ ≤ ENNReal.ofReal |a| + R`. -/
theorem Supermartingale.mul_lintegral_upcrossings_le_of_eLpNorm_one_bdd
    (hX : Supermartingale X ℱ μ) {R : ℝ≥0} (hbdd : ∀ n, eLpNorm (X n) 1 μ ≤ R)
    {a b : ℝ} (hab : a < b) :
    ENNReal.ofReal (b - a) * ∫⁻ ω, upcrossings a b X ω ∂μ ≤ ENNReal.ofReal |a| + R := by
  have hb_int : ∀ m, ∫ ω, |X m ω| ∂μ ≤ R := by
    intro m
    have hm := hbdd m
    rw [eLpNorm_one_eq_lintegral_eNorm (hX.integrable m).aestronglyMeasurable] at hm
    have heq : ∫ ω, |X m ω| ∂μ = (∫⁻ ω, ‖X m ω‖ₑ ∂μ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
        (hX.integrable m).abs.aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun ω ↦ (Real.eNorm_eq_ofReal_abs (X m ω)).symm
    rw [heq]
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hm
  have hbdd_set : BddAbove (Set.range fun m ↦ ∫ ω, |X m ω| ∂μ) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact hb_int m
  have hmain := (Supermartingale.mul_lintegral_upcrossings_le hX hbdd_set hab).1
  refine hmain.trans ?_
  have hsup_le : ⨆ m, ∫ ω, |X m ω| ∂μ ≤ R := ciSup_le hb_int
  calc
    ENNReal.ofReal (|a| + ⨆ m, ∫ ω, |X m ω| ∂μ) ≤ ENNReal.ofReal (|a| + R) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal |a| + R := by
      rw [ENNReal.ofReal_add (abs_nonneg a) R.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- On a probability space, if `X` is an $L^1$-bounded real-valued supermartingale and `a < b`,
then `(b - a) * ∫ ω, (upcrossings a b X ω).toReal ∂μ ≤ |a| + ⨆ m, ∫ ω, |X m ω| ∂μ`. -/
theorem Supermartingale.mul_integral_toReal_upcrossings_le (hX : Supermartingale X ℱ μ)
    (hbdd : BddAbove (Set.range fun m ↦ ∫ ω, |X m ω| ∂μ)) {a b : ℝ} (hab : a < b) :
    (b - a) * ∫ ω, (upcrossings a b X ω).toReal ∂μ ≤ |a| + ⨆ m, ∫ ω, |X m ω| ∂μ := by
  obtain ⟨hle, hlt⟩ := Supermartingale.mul_lintegral_upcrossings_le hX hbdd hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne_zero : ENNReal.ofReal (b - a) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hba_pos
  have hU_lt_top : ∫⁻ ω, upcrossings a b X ω ∂μ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hba_ne_zero] at hlt
    exact lt_irrefl ⊤ hlt
  have hU_meas := hX.stronglyAdapted.measurable_upcrossings hab
  rw [integral_toReal hU_meas.aemeasurable (ae_lt_top hU_meas hU_lt_top.ne)]
  have hsup_nn : 0 ≤ ⨆ m, ∫ ω, |X m ω| ∂μ :=
    (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_ciSup hbdd 0)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hba_pos.le,
    ENNReal.toReal_ofReal (add_nonneg (abs_nonneg a) hsup_nn)] at htoReal

/-- On a probability space, for any $L^1$-bounded real-valued supermartingale `X` and `a < b`, the
event of infinitely many upcrossings has probability zero: `μ {ω | upcrossings a b X ω = ⊤} = 0`. -/
theorem Supermartingale.measure_upcrossings_eq_top (hX : Supermartingale X ℱ μ)
    (hbdd : BddAbove (Set.range fun m ↦ ∫ ω, |X m ω| ∂μ)) {a b : ℝ} (hab : a < b) :
    μ {ω | upcrossings a b X ω = ⊤} = 0 := by
  obtain ⟨_, hlt⟩ := Supermartingale.mul_lintegral_upcrossings_le hX hbdd hab
  have hba_ne_zero : ENNReal.ofReal (b - a) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  have hU_lt_top : ∫⁻ ω, upcrossings a b X ω ∂μ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hba_ne_zero] at hlt
    exact lt_irrefl ⊤ hlt
  have hae : ∀ᵐ ω ∂μ, upcrossings a b X ω < ⊤ :=
    ae_lt_top (hX.stronglyAdapted.measurable_upcrossings hab) hU_lt_top.ne
  rw [ae_iff] at hae
  simpa only [not_lt, top_le_iff] using hae

end SupermartingaleUpcrossingInfinite

/-! ### Doob's forward convergence theorem and nonnegative supermartingales -/

section DoobForwardConvergence

private lemma exists_eLpNorm_one_neg_bdd_of_l1_bdd {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hX : Supermartingale X ℱ μ)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ ω, |X n ω| ∂μ)) :
    ∀ n, eLpNorm ((-X) n) 1 μ ≤ Real.toNNReal (⨆ m, ∫ ω, |X m ω| ∂μ) := by
  intro n
  rw [Pi.neg_apply, eLpNorm_neg,
    eLpNorm_one_eq_lintegral_eNorm (hX.integrable n).aestronglyMeasurable]
  have heq : ∫⁻ ω, ‖X n ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, |X n ω| ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hX.integrable n).abs
      (.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal_abs (X n ω)
  rw [heq, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal
    ((le_ciSup hbdd n).trans (Real.le_coe_toNNReal (⨆ m, ∫ ω, |X m ω| ∂μ)))

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}

/-- **Doob's forward convergence theorem (existence form)**: every $L^1$-bounded real-valued
supermartingale on a finite measure space converges `μ`-almost everywhere to a finite real limit. -/
theorem Supermartingale.exists_ae_tendsto_of_l1_bdd (hX : Supermartingale X ℱ μ)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ ω, |X n ω| ∂μ)) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) := by
  have hR := exists_eLpNorm_one_neg_bdd_of_l1_bdd hX hbdd
  have hR_iSup : ⨆ n, eLpNorm ((-X) n) 1 μ < ∞ :=
    (iSup_le hR).trans_lt ENNReal.coe_lt_top
  filter_upwards [hX.neg.exists_ae_tendsto_of_bdd hR_iSup] with ω ⟨c, hc⟩
  refine ⟨-c, ?_⟩
  simpa only [Pi.neg_apply, neg_neg] using hc.neg

/-- **Doob's forward convergence theorem (`limitProcess` and Fatou $L^1$ bound)**: if `X` is an
$L^1$-bounded real-valued supermartingale on a finite measure space, then `X n` converges
`μ`-almost everywhere to `ℱ.limitProcess X μ`, `ℱ.limitProcess X μ` is `μ`-integrable, and
`∫ ω, |ℱ.limitProcess X μ ω| ∂μ ≤ ⨆ n, ∫ ω, |X n ω| ∂μ`. -/
theorem Supermartingale.ae_tendsto_limitProcess_of_l1_bdd (hX : Supermartingale X ℱ μ)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ ω, |X n ω| ∂μ)) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) ∧
      Integrable (ℱ.limitProcess X μ) μ ∧
      ∫ ω, |ℱ.limitProcess X μ ω| ∂μ ≤ ⨆ n, ∫ ω, |X n ω| ∂μ := by
  have hR := exists_eLpNorm_one_neg_bdd_of_l1_bdd hX hbdd
  have hR_iSup : ⨆ n, eLpNorm ((-X) n) 1 μ < ∞ :=
    (iSup_le hR).trans_lt ENNReal.coe_lt_top
  have htend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) := by
    filter_upwards [hX.neg.ae_tendsto_limitProcess hR_iSup, ℱ.limitProcess_neg X] with ω h_lim h_neg
    have h_lim' : Tendsto (fun n ↦ -X n ω) atTop (𝓝 (-ℱ.limitProcess X μ ω)) := by
      simpa only [Pi.neg_apply, h_neg] using h_lim
    simpa only [neg_neg] using h_lim'.neg
  have hlim_meas : AEStronglyMeasurable (ℱ.limitProcess X μ) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hX.integrable n).aestronglyMeasurable) htend
  have hsup_nn : 0 ≤ ⨆ n, ∫ ω, |X n ω| ∂μ :=
    (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_ciSup hbdd 0)
  have hfatou : ∫⁻ ω, ‖ℱ.limitProcess X μ ω‖ₑ ∂μ ≤ ENNReal.ofReal (⨆ n, ∫ ω, |X n ω| ∂μ) := by
    have hae_liminf : ∀ᵐ ω ∂μ,
        ‖ℱ.limitProcess X μ ω‖ₑ = liminf (fun n ↦ ‖X n ω‖ₑ) atTop := by
      filter_upwards [htend] with ω hω
      exact ((continuous_eNorm.tendsto _).comp hω).liminf_eq.symm
    rw [lintegral_congr_ae hae_liminf]
    refine (lintegral_liminf_le' fun n ↦
      (hX.integrable n).aestronglyMeasurable.eNorm).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
    have heq : ∫⁻ ω, ‖X n ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, |X n ω| ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hX.integrable n).abs
        (.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal_abs (X n ω)
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd n)
  have hint_lim : Integrable (ℱ.limitProcess X μ) μ :=
    ⟨hlim_meas, hfatou.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨htend, hint_lim, ?_⟩
  have heq_lim : ∫ ω, |ℱ.limitProcess X μ ω| ∂μ = (∫⁻ ω, ‖ℱ.limitProcess X μ ω‖ₑ ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
      hint_lim.abs.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun ω ↦ (Real.eNorm_eq_ofReal_abs (ℱ.limitProcess X μ ω)).symm
  rw [heq_lim]
  simpa only [ENNReal.toReal_ofReal hsup_nn] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou

/-- `eLpNorm` version of Doob's forward convergence theorem for supermartingales: if
`∀ n, eLpNorm (X n) 1 μ ≤ R`, then `X n` converges `μ`-almost everywhere to an integrable limit
`ℱ.limitProcess X μ` with `eLpNorm (ℱ.limitProcess X μ) 1 μ ≤ R`. -/
theorem Supermartingale.ae_tendsto_limitProcess_of_eLpNorm_one_bdd (hX : Supermartingale X ℱ μ)
    {R : ℝ≥0} (hbdd : ∀ n, eLpNorm (X n) 1 μ ≤ R) :
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) ∧
      Integrable (ℱ.limitProcess X μ) μ ∧
      eLpNorm (ℱ.limitProcess X μ) 1 μ ≤ R := by
  have hneg_bdd : ∀ n, eLpNorm ((-X) n) 1 μ ≤ R := fun n ↦ by
    simpa only [Pi.neg_apply, eLpNorm_neg] using hbdd n
  have hneg_iSup : ⨆ n, eLpNorm ((-X) n) 1 μ < ∞ :=
    (iSup_le hneg_bdd).trans_lt ENNReal.coe_lt_top
  have htend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) := by
    filter_upwards [hX.neg.ae_tendsto_limitProcess hneg_iSup, ℱ.limitProcess_neg X] with ω h_lim hn
    have h_lim' : Tendsto (fun n ↦ -X n ω) atTop (𝓝 (-ℱ.limitProcess X μ ω)) := by
      simpa only [Pi.neg_apply, hn] using h_lim
    simpa only [neg_neg] using h_lim'.neg
  have hmem_neg : MemLp (ℱ.limitProcess (-X) μ) 1 μ := hX.neg.memLp_limitProcess hneg_iSup
  have hmem : MemLp (ℱ.limitProcess X μ) 1 μ := by
    refine hmem_neg.neg.ae_eq ?_
    filter_upwards [ℱ.limitProcess_neg X] with ω hω
    simp only [Pi.neg_apply, hω, neg_neg]
  have hae_liminf : ∀ᵐ ω ∂μ,
      ‖ℱ.limitProcess X μ ω‖ₑ = liminf (fun n ↦ ‖X n ω‖ₑ) atTop := by
    filter_upwards [htend] with ω hω
    exact ((continuous_eNorm.tendsto _).comp hω).liminf_eq.symm
  have hfatou : eLpNorm (ℱ.limitProcess X μ) 1 μ ≤ R := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable, lintegral_congr_ae hae_liminf]
    refine (lintegral_liminf_le' fun n ↦
      (hX.integrable n).aestronglyMeasurable.eNorm).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
    rw [← eLpNorm_one_eq_lintegral_eNorm (hX.integrable n).aestronglyMeasurable]
    exact hbdd n
  exact ⟨htend, memLp_one_iff_integrable.mp hmem, hfatou⟩

/-- Automatic $L^1$-boundedness of a nonnegative supermartingale: if `0 ≤ X n ω` for all `n` and
`ω`, then `∫ ω, |X n ω| ∂μ = ∫ ω, X n ω ∂μ ≤ ∫ ω, X 0 ω ∂μ` for every `n : ℕ`, so the sequence of
$L^1$ norms is bounded above. -/
theorem Supermartingale.integral_abs_le_zero_of_nonneg (hX : Supermartingale X ℱ μ)
    (hnonneg : ∀ n ω, 0 ≤ X n ω) :
    (∀ n, ∫ ω, |X n ω| ∂μ = ∫ ω, X n ω ∂μ ∧ ∫ ω, X n ω ∂μ ≤ ∫ ω, X 0 ω ∂μ) ∧
      BddAbove (Set.range fun n ↦ ∫ ω, |X n ω| ∂μ) := by
  have hstep : ∀ n, ∫ ω, |X n ω| ∂μ = ∫ ω, X n ω ∂μ ∧ ∫ ω, X n ω ∂μ ≤ ∫ ω, X 0 ω ∂μ := by
    intro n
    have habs : (fun ω ↦ |X n ω|) = X n := by
      ext ω
      exact abs_of_nonneg (hnonneg n ω)
    have hle := hX.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hle
    exact ⟨congrArg (fun g ↦ ∫ ω, g ω ∂μ) habs, hle⟩
  refine ⟨hstep, ⟨∫ ω, X 0 ω ∂μ, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact (hstep n).1.trans_le (hstep n).2

/-- Every pointwise-nonnegative supermartingale on a finite measure space is automatically bounded
in $L^1(\mu)$ and therefore converges `μ`-almost everywhere to `ℱ.limitProcess X μ`. -/
theorem Supermartingale.ae_tendsto_limitProcess_of_forall_nonneg (hX : Supermartingale X ℱ μ)
    (hnonneg : ∀ n ω, 0 ≤ X n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) :=
  (Supermartingale.ae_tendsto_limitProcess_of_l1_bdd hX
    (Supermartingale.integral_abs_le_zero_of_nonneg hX hnonneg).2).1

end DoobForwardConvergence

/-! ### $L^2$-martingale increment orthogonality and Pythagorean identity -/

section L2MartingaleOrthogonality

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  [SigmaFiniteFiltration μ ℱ] {M : ℕ → Ω → ℝ}

/-- Orthogonality of a future increment of an $L^2$-martingale to $L^2(\mathcal{F}_u)$: if `M` is
a real-valued martingale with `∀ n, MemLp (M n) 2 μ`, `u ≤ v`, and `Z ∈ L^2(μ)` is strongly
`ℱ u`-measurable, then `∫ ω, Z ω * (M v ω - M u ω) ∂μ = 0`. -/
theorem Martingale.integral_mul_sub_eq_zero_of_memLp_two (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {u v : ℕ} (huv : u ≤ v) {Z : Ω → ℝ}
    (hZ_meas : StronglyMeasurable[ℱ u] Z) (hZ_L2 : MemLp Z 2 μ) :
    ∫ ω, Z ω * (M v ω - M u ω) ∂μ = 0 := by
  have hinc_L2 : MemLp (M v - M u) 2 μ := (hL2 v).sub (hL2 u)
  have hprod_int : Integrable (Z * (M v - M u)) μ := hZ_L2.integrable_mul hinc_L2
  have hinc_int : Integrable (M v - M u) μ := (hM.integrable v).sub (hM.integrable u)
  have hpull : μ[Z * (M v - M u) | ℱ u] =ᵐ[μ] Z * μ[M v - M u | ℱ u] :=
    condExp_mul_of_stronglyMeasurable_left hZ_meas hprod_int hinc_int
  have hce_zero : μ[M v - M u | ℱ u] =ᵐ[μ] 0 := by
    refine (condExp_sub (hM.integrable v) (hM.integrable u) (ℱ u)).trans ?_
    filter_upwards [hM.condExp_ae_eq huv,
      (condExp_of_stronglyMeasurable (ℱ.le u) (hM.stronglyMeasurable u)
        (hM.integrable u)).eventuallyEq] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]
  have hcond_zero : μ[Z * (M v - M u) | ℱ u] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hce_zero] with ω hp hz
    simp only [Pi.mul_apply, Pi.zero_apply] at hp hz ⊢
    rw [hp, hz, mul_zero]
  change ∫ ω, (Z * (M v - M u)) ω ∂μ = 0
  rw [← integral_condExp (ℱ.le u), integral_congr_ae hcond_zero]
  simp only [Pi.zero_apply, integral_zero]

/-- $L^2$ orthogonality of martingale increments across non-overlapping ordered time intervals:
for `s ≤ t ≤ u ≤ v`, `∫ ω, (M t ω - M s ω) * (M v ω - M u ω) ∂μ = 0`. -/
theorem Martingale.integral_increment_mul_increment_eq_zero (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {s t u v : ℕ} (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) :
    ∫ ω, (M t ω - M s ω) * (M v ω - M u ω) ∂μ = 0 :=
  Martingale.integral_mul_sub_eq_zero_of_memLp_two hM hL2 huv
    (((hM.stronglyMeasurable t).mono (ℱ.mono htu)).sub
      ((hM.stronglyMeasurable s).mono (ℱ.mono (hst.trans htu))))
    ((hL2 t).sub (hL2 s))

private lemma integral_quadraticVariation_real_eq_sum_increment_sq (hL2 : ∀ n, MemLp (M n) 2 μ)
    (n : ℕ) :
    ∫ ω, quadraticVariation M n ω ∂μ =
      ∑ k ∈ Finset.range n, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ := by
  induction n with
  | zero =>
    simp only [quadraticVariation_zero, integral_zero, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    have hqv_int : Integrable (quadraticVariation M k) μ := by
      have hfn : quadraticVariation M k =
          ∑ j ∈ Finset.range k, fun ω ↦ ‖M (j + 1) ω - M j ω‖ ^ 2 := by
        ext ω
        simp only [quadraticVariation_def, Finset.sum_apply]
      rw [hfn]
      exact integrable_finsetSum' _ fun j _ ↦
        ((hL2 (j + 1)).sub (hL2 j)).integrable_norm_pow (by norm_num)
    have hinc_int : Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
      ((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num)
    simp_rw [quadraticVariation_succ]
    rw [integral_add hqv_int hinc_int, ih, Finset.sum_range_succ]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]

/-- **Pythagorean theorem for $L^2$-martingales**: for any real-valued martingale `M` on a
$\sigma$-finite filtration with `∀ n, MemLp (M n) 2 μ`,
`∫ ω, (M n ω) ^ 2 ∂μ = ∫ ω, (M 0 ω) ^ 2 ∂μ +
∑ k ∈ Finset.range n, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ`. -/
theorem Martingale.integral_sq_eq_add_sum_increment_sq (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) (n : ℕ) :
    ∫ ω, (M n ω) ^ 2 ∂μ =
      ∫ ω, (M 0 ω) ^ 2 ∂μ + ∑ k ∈ Finset.range n, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ := by
  have hpyth := hM.integral_norm_sq_eq_add_quadraticVariation hL2 n
  simp only [Real.norm_eq_abs, sq_abs] at hpyth
  rw [hpyth, integral_quadraticVariation_real_eq_sum_increment_sq hL2 n]

/-- Second-moment boundedness of a real-valued $L^2$-martingale is equivalent to summability of the
series of squared-increment expectations `∑ k, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ`. -/
theorem Martingale.bddAbove_integral_sq_iff_summable_increment_sq (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    BddAbove (Set.range fun n ↦ ∫ ω, (M n ω) ^ 2 ∂μ) ↔
      Summable (fun k ↦ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ) := by
  have ha_nn : ∀ k, 0 ≤ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ :=
    fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  constructor
  · rintro ⟨C, hC⟩
    refine summable_of_sum_range_le (c := C - ∫ ω, (M 0 ω) ^ 2 ∂μ) ha_nn fun n ↦ ?_
    have hn : ∫ ω, (M n ω) ^ 2 ∂μ ≤ C := hC ⟨n, rfl⟩
    linarith [Martingale.integral_sq_eq_add_sum_increment_sq hM hL2 n]
  · intro hsum
    refine ⟨∫ ω, (M 0 ω) ^ 2 ∂μ + ∑' k, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Martingale.integral_sq_eq_add_sum_increment_sq hM hL2 n]
    gcongr
    exact hsum.sum_le_tsum (Finset.range n) fun k _ ↦ ha_nn k

end L2MartingaleOrthogonality

/-! ### $L^2$ martingale convergence theorem and statement-discrepancy counterexample -/

section L2MartingaleConvergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}

/-- On a probability space, a real-valued $L^2$-martingale `M` is uniformly bounded in `L^2(μ)`
(`∃ R : ℝ≥0, ∀ n, eLpNorm (M n) 2 μ ≤ R`) if and only if the series of squared increments
`fun k ↦ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ` is summable. -/
theorem Martingale.bddAbove_eLpNorm_two_iff_summable_increment_sq (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    (∃ R : ℝ≥0, ∀ n, eLpNorm (M n) 2 μ ≤ R) ↔
      Summable (fun k ↦ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ) := by
  rw [← Martingale.bddAbove_integral_sq_iff_summable_increment_sq hM hL2]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨(R : ℝ) ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [← toReal_eLpNorm_two_sq_eq_integral_sq (hL2 n)]
    have hle : (eLpNorm (M n) 2 μ).toReal ≤ R := by
      simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hR n)
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
  · rintro ⟨C, hC⟩
    refine ⟨Real.toNNReal (Real.sqrt C), fun n ↦ ?_⟩
    have hsq : (eLpNorm (M n) 2 μ).toReal ^ 2 ≤ C := by
      rw [toReal_eLpNorm_two_sq_eq_integral_sq (hL2 n)]
      exact hC ⟨n, rfl⟩
    have hle_sqrt : (eLpNorm (M n) 2 μ).toReal ≤ Real.sqrt C :=
      Real.le_sqrt_of_sq_le hsq
    rw [← ENNReal.ofReal_toReal (hL2 n).eLpNorm_ne_top, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hle_sqrt.trans (Real.le_coe_toNNReal _))

/-- **$L^2$ martingale convergence theorem and tail-variance identity**: on a probability space, if
`M` is a real-valued martingale with `∀ n, MemLp (M n) 2 μ` and
`Summable (fun k ↦ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ)`, then `M` is uniformly bounded in `L^2(μ)`,
`ℱ.limitProcess M μ` belongs to `L^2(μ)`, `M n` converges to `ℱ.limitProcess M μ` both `μ`-almost
everywhere and in `L^2(μ)` (in `eLpNorm` and in mean square), and for every `n : ℕ`,
`∫ ω, (ℱ.limitProcess M μ ω - M n ω) ^ 2 ∂μ = ∑' k, ∫ ω, (M (n + k + 1) ω - M (n + k) ω) ^ 2 ∂μ`. -/
theorem Martingale.l2_convergence_of_summable_increment_sq (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ)
    (hsum : Summable (fun k ↦ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ)) :
    (∃ R : ℝ≥0, ∀ n, eLpNorm (M n) 2 μ ≤ R) ∧
      MemLp (ℱ.limitProcess M μ) 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ M n ω) atTop (𝓝 (ℱ.limitProcess M μ ω))) ∧
      Tendsto (fun n ↦ eLpNorm (M n - ℱ.limitProcess M μ) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω, (M n ω - ℱ.limitProcess M μ ω) ^ 2 ∂μ) atTop (𝓝 0) ∧
      ∀ n, ∫ ω, (ℱ.limitProcess M μ ω - M n ω) ^ 2 ∂μ =
        ∑' k : ℕ, ∫ ω, (M (n + k + 1) ω - M (n + k) ω) ^ 2 ∂μ := by
  obtain ⟨R, hR⟩ := (Martingale.bddAbove_eLpNorm_two_iff_summable_increment_sq hM hL2).mpr hsum
  have hlim_L2 : MemLp (ℱ.limitProcess M μ) 2 μ := hM.memLp_limitProcess_of_eLpNorm_bdd hR
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ M n ω) atTop (𝓝 (ℱ.limitProcess M μ ω)) :=
    hM.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hR
  have htend_eLp : Tendsto (fun n ↦ eLpNorm (M n - ℱ.limitProcess M μ) 2 μ) atTop (𝓝 0) :=
    hM.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd (p := 2) (by norm_num) (by norm_num) hR
  have htend_sq : Tendsto (fun n ↦ ∫ ω, (M n ω - ℱ.limitProcess M μ ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ≥0∞ ↦ x.toReal ^ 2) 0 :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).pow 2
    have h0 : ((0 : ℝ≥0∞).toReal ^ 2) = (0 : ℝ) := by norm_num
    rw [← h0]
    exact ((hcont.tendsto.comp htend_eLp).congr fun n ↦
      toReal_eLpNorm_two_sq_eq_integral_sq ((hL2 n).sub hlim_L2))
  refine ⟨⟨R, hR⟩, hlim_L2, hae, htend_eLp, htend_sq, fun n ↦ ?_⟩
  let a : ℕ → ℝ := fun k ↦ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ
  have hstep_r : ∀ r : ℕ,
      ∫ ω, (M (n + r) ω - M n ω) ^ 2 ∂μ = ∑ k ∈ Finset.range r, a (n + k) := by
    intro r
    have hcond := hM.condExp_norm_sub_sq_ae_eq hL2 (Nat.le_add_right n r)
    have hMn_int : Integrable (fun ω ↦ ‖M n ω‖ ^ 2) μ :=
      (hL2 n).integrable_norm_pow (by norm_num)
    have hdiff : ∫ ω, ‖M (n + r) ω - M n ω‖ ^ 2 ∂μ =
        ∫ ω, ‖M (n + r) ω‖ ^ 2 ∂μ - ∫ ω, ‖M n ω‖ ^ 2 ∂μ := by
      rw [← integral_condExp (ℱ.le n), integral_congr_ae hcond,
        integral_sub integrable_condExp hMn_int, integral_condExp (ℱ.le n)]
    simp only [Real.norm_eq_abs, sq_abs] at hdiff
    rw [hdiff, Martingale.integral_sq_eq_add_sum_increment_sq hM hL2 (n + r),
      Martingale.integral_sq_eq_add_sum_increment_sq hM hL2 n, Finset.sum_range_add]
    ring
  have htend_rhs : Tendsto (fun r ↦ ∑ k ∈ Finset.range r, a (n + k)) atTop
      (𝓝 (∑' k : ℕ, a (n + k))) :=
    (hsum.comp_injective (add_right_injective n)).hasSum.tendsto_sum_nat
  have htend_lhs : Tendsto (fun r ↦ ∫ ω, (M (n + r) ω - M n ω) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, (ℱ.limitProcess M μ ω - M n ω) ^ 2 ∂μ)) := by
    let Z : Ω → ℝ := ℱ.limitProcess M μ - M n
    have hZ_L2 : MemLp Z 2 μ := hlim_L2.sub (hL2 n)
    have hrem : Tendsto (fun r ↦ (eLpNorm ((M (n + r) - M n) - Z) 2 μ).toReal) atTop (𝓝 0) := by
      have hnat : Tendsto (fun r ↦ n + r) atTop atTop :=
        (tendsto_add_atTop_nat n).congr fun r ↦ Nat.add_comm r n
      have hshift : Tendsto (fun r ↦ eLpNorm (M (n + r) - ℱ.limitProcess M μ) 2 μ) atTop (𝓝 0) :=
        htend_eLp.comp hnat
      have h0 : (0 : ℝ≥0∞).toReal = 0 := ENNReal.toReal_zero
      rw [← h0]
      refine ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hshift).congr
        fun r ↦ ?_
      have heq_fn : (M (n + r) - M n) - Z = M (n + r) - ℱ.limitProcess M μ := by
        ext ω; dsimp only [Z, Pi.sub_apply]; ring
      simp only [Function.comp_apply, heq_fn]
    have hnorm_tend : Tendsto (fun r ↦ (eLpNorm (M (n + r) - M n) 2 μ).toReal) atTop
        (𝓝 ((eLpNorm Z 2 μ).toReal)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp hrem ε hε] with r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hr
      rw [Real.dist_eq, abs_lt]
      have hYr : MemLp (M (n + r) - M n) 2 μ := (hL2 (n + r)).sub (hL2 n)
      have h1 : eLpNorm (M (n + r) - M n) 2 μ ≤
          eLpNorm ((M (n + r) - M n) - Z) 2 μ + eLpNorm Z 2 μ := by
        have hfn : M (n + r) - M n = ((M (n + r) - M n) - Z) + Z := by ext ω; simp
        nth_rw 1 [hfn]
        exact eLpNorm_add_le one_le_two
      have h2 : eLpNorm Z 2 μ ≤
          eLpNorm ((M (n + r) - M n) - Z) 2 μ + eLpNorm (M (n + r) - M n) 2 μ := by
        have hfn : Z = -((M (n + r) - M n) - Z) + (M (n + r) - M n) := by
          ext ω; dsimp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring
        nth_rw 1 [hfn]
        refine (eLpNorm_add_le one_le_two).trans ?_
        rw [eLpNorm_neg]
      have ht1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hYr.sub hZ_L2).eLpNorm_ne_top, hZ_L2.eLpNorm_ne_top⟩) h1
      have ht2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hYr.sub hZ_L2).eLpNorm_ne_top, hYr.eLpNorm_ne_top⟩) h2
      rw [ENNReal.toReal_add (hYr.sub hZ_L2).eLpNorm_ne_top hZ_L2.eLpNorm_ne_top] at ht1
      rw [ENNReal.toReal_add (hYr.sub hZ_L2).eLpNorm_ne_top hYr.eLpNorm_ne_top] at ht2
      exact ⟨by linarith, by linarith⟩
    have hsq_tend := hnorm_tend.pow 2
    rw [toReal_eLpNorm_two_sq_eq_integral_sq hZ_L2] at hsq_tend
    refine hsq_tend.congr fun r ↦ ?_
    exact toReal_eLpNorm_two_sq_eq_integral_sq ((hL2 (n + r)).sub (hL2 n))
  have htend_lhs' : Tendsto (fun r ↦ ∑ k ∈ Finset.range r, a (n + k)) atTop
      (𝓝 (∫ ω, (ℱ.limitProcess M μ ω - M n ω) ^ 2 ∂μ)) :=
    htend_lhs.congr hstep_r
  have heq_tsum := tendsto_nhds_unique htend_lhs' htend_rhs
  simpa only [a, Nat.add_assoc] using heq_tsum

end L2MartingaleConvergence

section CounterexampleAndWitness

private lemma norm_fairCoinWalk_le_one (n : ℕ) (b : Bool) : ‖fairCoinWalk n b‖ ≤ 1 := by
  cases n with
  | zero => simp only [fairCoinWalk_zero, norm_zero, zero_le_one]
  | succ k =>
    cases b <;> simp only [fairCoinWalk_succ] <;> norm_num

private lemma memLp_two_fairCoinWalk (n : ℕ) :
    MemLp (fairCoinWalk n) 2
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) :=
  MemLp.of_bound (martingale_fairCoinWalk.integrable n).aestronglyMeasurable 1
    (.of_forall (norm_fairCoinWalk_le_one n))

private lemma hasSum_increment_sq_fairCoinWalk :
    HasSum (fun k ↦ ∫ ω, (fairCoinWalk (k + 1) ω - fairCoinWalk k ω) ^ 2
      ∂ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) 1 := by
  have heq : (fun k ↦ ∫ ω, (fairCoinWalk (k + 1) ω - fairCoinWalk k ω) ^ 2
      ∂ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩) =
      fun k ↦ if k = 0 then (1 : ℝ) else 0 := by
    ext k
    cases k with
    | zero =>
      have h0 : (fun ω ↦ (fairCoinWalk 1 ω - fairCoinWalk 0 ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext b
        cases b <;> simp only [fairCoinWalk_succ, fairCoinWalk_zero] <;> norm_num
      simp only [ ↓reduceIte, h0, integral_const, probReal_univ, one_smul]
    | succ m =>
      have hm : (fun ω ↦ (fairCoinWalk (m + 2) ω - fairCoinWalk (m + 1) ω) ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        ext b
        cases b <;> simp only [fairCoinWalk_succ, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      simp only [Nat.succ_ne_zero, ↓reduceIte, hm, integral_zero]
  rw [heq]
  exact hasSum_ite_eq 0 (1 : ℝ)

/-- **Counterexample refuting literal $M_n \to M_0$**: on `Bool` equipped with the fair-coin
Bernoulli probability measure and filtration, there exists an $L^2$-martingale `M : ℕ → Bool → ℝ`
with `∑' k, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ = 1 < ∞` that converges neither almost surely, nor
in `eLpNorm · 2`, nor in mean square to `M 0`. -/
theorem exists_l2_martingale_summable_increment_sq_not_tendsto_zero_val :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (M : ℕ → Bool → ℝ),
      Martingale M ℱ μ ∧
      (∀ n, MemLp (M n) 2 μ) ∧
      Summable (fun k ↦ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ) ∧
      ∑' k, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ = 1 ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ M n ω) atTop (𝓝 (M 0 ω))) ∧
      ¬ Tendsto (fun n ↦ eLpNorm (M n - M 0) 2 μ) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ ∫ ω, (M n ω - M 0 ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hnot_sq : ¬ Tendsto (fun n ↦ ∫ ω, (fairCoinWalk n ω - fairCoinWalk 0 ω) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    intro h0
    have hev : (fun n ↦ ∫ ω, (fairCoinWalk n ω - fairCoinWalk 0 ω) ^ 2 ∂μ) =ᶠ[atTop]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hfn : (fun ω ↦ (fairCoinWalk (m + 1) ω - fairCoinWalk 0 ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext b
        cases b <;> simp only [fairCoinWalk_succ, fairCoinWalk_zero] <;> norm_num
      simp only [hfn, integral_const, probReal_univ, one_smul]
    have h1 : Tendsto (fun n ↦ ∫ ω, (fairCoinWalk n ω - fairCoinWalk 0 ω) ^ 2 ∂μ)
        atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds.congr' hev.symm
    exact one_ne_zero (tendsto_nhds_unique h1 h0)
  refine ⟨μ, inferInstance, fairCoinFiltration, fairCoinWalk, martingale_fairCoinWalk,
    memLp_two_fairCoinWalk, hasSum_increment_sq_fairCoinWalk.summable,
    hasSum_increment_sq_fairCoinWalk.tsum_eq, ?_, ?_, hnot_sq⟩
  · intro hae
    obtain ⟨b, hb⟩ := hae.exists
    rw [fairCoinWalk_zero] at hb
    cases b with
    | true =>
      have hev : (fun n ↦ fairCoinWalk n true) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp only [fairCoinWalk_succ, ↓reduceIte]
      have h1 : Tendsto (fun n ↦ fairCoinWalk n true) atTop (𝓝 (1 : ℝ)) :=
        tendsto_const_nhds.congr' hev.symm
      exact one_ne_zero (tendsto_nhds_unique h1 hb)
    | false =>
      have hev : (fun n ↦ fairCoinWalk n false) =ᶠ[atTop] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp only [fairCoinWalk_succ, Bool.false_eq_true, ↓reduceIte]
      have hm1 : Tendsto (fun n ↦ fairCoinWalk n false) atTop (𝓝 (-1 : ℝ)) :=
        tendsto_const_nhds.congr' hev.symm
      have heq := tendsto_nhds_unique hm1 hb
      norm_num at heq
  · intro heLp
    apply hnot_sq
    have hcont : ContinuousAt (fun x : ℝ≥0∞ ↦ x.toReal ^ 2) 0 :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).pow 2
    have h0 : ((0 : ℝ≥0∞).toReal ^ 2) = (0 : ℝ) := by norm_num
    rw [← h0]
    refine (hcont.tendsto.comp heLp).congr fun n ↦ ?_
    exact toReal_eLpNorm_two_sq_eq_integral_sq
      ((memLp_two_fairCoinWalk n).sub (memLp_two_fairCoinWalk 0))

/-- **Non-degenerate intended-domain $L^2$-martingale convergence witness**: on `Bool`, there exist
a probability measure `μ`, a filtration `ℱ`, and a genuinely non-constant $L^2$-martingale
`M : ℕ → Bool → ℝ` (`M 1 true ≠ M 1 false`) with positive total increment variance
`∑' k, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ = 1` that converges almost surely and in $L^2(\mu)$ to
`ℱ.limitProcess M μ` with `∫ ω, (ℱ.limitProcess M μ ω - M 0 ω) ^ 2 ∂μ = 1`. -/
theorem exists_nontrivial_l2_martingale_tendsto_limitProcess :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)) (M : ℕ → Bool → ℝ),
      Martingale M ℱ μ ∧
      M 1 true ≠ M 1 false ∧
      (∀ n, MemLp (M n) 2 μ) ∧
      Summable (fun k ↦ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ M n ω) atTop (𝓝 (ℱ.limitProcess M μ ω))) ∧
      Tendsto (fun n ↦ eLpNorm (M n - ℱ.limitProcess M μ) 2 μ) atTop (𝓝 0) ∧
      ∫ ω, (ℱ.limitProcess M μ ω - M 0 ω) ^ 2 ∂μ = 1 := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hconv := Martingale.l2_convergence_of_summable_increment_sq martingale_fairCoinWalk
    memLp_two_fairCoinWalk hasSum_increment_sq_fairCoinWalk.summable
  refine ⟨μ, inferInstance, fairCoinFiltration, fairCoinWalk, martingale_fairCoinWalk,
    by simp only [fairCoinWalk_succ]; norm_num, memLp_two_fairCoinWalk,
    hasSum_increment_sq_fairCoinWalk.summable, hconv.2.2.1, hconv.2.2.2.1, ?_⟩
  have htail := hconv.2.2.2.2.2 0
  simp only [Nat.zero_add] at htail
  rw [htail, hasSum_increment_sq_fairCoinWalk.tsum_eq]

end CounterexampleAndWitness

end Papers.arxiv_2407_11914
