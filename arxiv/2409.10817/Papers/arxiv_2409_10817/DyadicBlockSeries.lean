module

public import Papers.arxiv_2409_10817.BernsteinBand

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dyadic Block Series, Termwise Differentiation, and Besov Embedding

This module establishes the series convergence, termwise classical and distributional
differentiation, and $B^\alpha_{\infty, \infty}$ embedding of $\mathbb{B}^\alpha$ sequences for
$\alpha > 0$ (Definition 2.3, `dfn:simpleparaproduct` of Masato Hoshino's *"A note on the Taylor
estimates of iterated paraproducts"*, `arXiv:2409.10817v1`):

* `dyadicSum`, `norm_dyadicSum_le`, `contDiff_dyadicSum`: pointwise convergent sum
  $\sum \boldsymbol{f} := \sum_{j = 0}^\infty f^j$, uniform $L^\infty$ bound, and $C^m$
  regularity for all $m < \alpha$.
* `partialDeriv_dyadicSum_eq_tsum`, `norm_partialDeriv_dyadicSum_le`: termwise differentiation
  $\partial^k (\sum \boldsymbol{f}) = \sum_{j = 0}^\infty \partial^k f^j$ and uniform bound for
  $|k| < \alpha$.
* `dyadicSumLp`, `tendsto_sum_dyadicBlock_toDistr`, `tendsto_sum_partialDerivSeq_toDistr`:
  distributional convergence of $\sum_{j < N} f^j$ and $\sum_{j < N} \partial^k f^j$ in
  $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$ for every multi-index $k \in \mathbb{N}^d$.
* `memLPBesov_dyadicSum`: continuous embedding $\mathbb{B}^\alpha \hookrightarrow
  B^\alpha_{\infty, \infty}$ for $\alpha > 0$.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section DyadicSeries

variable {d : ℕ}

/-- Pointwise series $\sum \boldsymbol{f}(x) := \sum_{j = 0}^\infty f^j(x)$ of a dyadic sequence.
-/
def dyadicSum (f : ℕ → CoordinateSpace d → ℂ) (x : CoordinateSpace d) : ℂ :=
  ∑' j : ℕ, f j x

/-- Pointwise evaluation formula for `dyadicSum`. -/
theorem dyadicSum_apply (f : ℕ → CoordinateSpace d → ℂ) (x : CoordinateSpace d) :
    dyadicSum f x = ∑' j : ℕ, f j x := by rfl

private theorem rpow_neg_nat_mul (j : ℕ) (a : ℝ) :
    (2 : ℝ) ^ (-((j : ℝ) * a)) = ((2 : ℝ) ^ (-a)) ^ j := by
  rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-a) (j : ℝ), mul_neg]

private def wordHist {m : ℕ} (r : Fin m → Fin d) : MultiIndex d :=
  fun i ↦ (List.ofFn r).count i

private theorem degree_wordHist {m : ℕ} (r : Fin m → Fin d) : (wordHist r).degree = m := by
  have hperm : (List.ofFn r).Perm (multiIndexToWord (wordHist r)) := by
    rw [List.perm_iff_count]; intro i; simp [wordHist]
  have hlen := hperm.length_eq
  rw [List.length_ofFn, length_multiIndexToWord] at hlen
  exact hlen.symm

private theorem iteratedFDeriv_dyadic_bound {R α : ℝ} (_hα : 0 < α)
    {f : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R α ∞ ∞ f) (m : ℕ) :
    ∃ C_m : ℝ, 0 ≤ C_m ∧ ∀ (j : ℕ) (x : CoordinateSpace d),
      ‖iteratedFDeriv ℝ m (f j) x‖ ≤
        C_m * dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-(α - m))) ^ j := by
  let C_m : ℝ := ∑ r : Fin m → Fin d, bernsteinConst d (wordHist r) * R ^ m
  have hCm0 : 0 ≤ C_m := Finset.sum_nonneg fun r _ ↦
    mul_nonneg (bernsteinConst_nonneg d _) (pow_nonneg hf.1.le m)
  refine ⟨C_m, hCm0, fun j x ↦ ?_⟩
  have hiter := norm_iteratedFDeriv_le_sum_partialDeriv (m := m)
    ((hf.2.1 j).of_le (by exact_mod_cast le_top)) x
  refine hiter.trans ?_
  calc ∑ r : Fin m → Fin d, ‖partialDeriv (wordHist r) (f j) x‖
      ≤ ∑ r : Fin m → Fin d,
          bernsteinConst d (wordHist r) * R ^ (wordHist r).degree * dyadicNorm α ∞ ∞ f *
            (2 : ℝ) ^ (-((j : ℝ) * (α - (wordHist r).degree))) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hpd := isDyadicBlockSeq_partialDerivSeq (wordHist r) hf
        calc ‖partialDeriv (wordHist r) (f j) x‖
            ≤ (2 : ℝ) ^ (-((j : ℝ) * (α - (wordHist r).degree))) *
                dyadicNorm (α - (wordHist r).degree) ∞ ∞ (partialDerivSeq (wordHist r) f) :=
              norm_dyadicBlock_le hpd.1 j x
          _ ≤ (2 : ℝ) ^ (-((j : ℝ) * (α - (wordHist r).degree))) *
                (bernsteinConst d (wordHist r) * R ^ (wordHist r).degree *
                  dyadicNorm α ∞ ∞ f) :=
              mul_le_mul_of_nonneg_left hpd.2 (by positivity)
          _ = _ := by ring
    _ = C_m * dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-(α - m))) ^ j := by
        simp_rw [degree_wordHist, rpow_neg_nat_mul j (α - (m : ℝ)), C_m]
        rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Pointwise uniform `L^∞` bound on `dyadicSum f` for `α > 0`. -/
theorem norm_dyadicSum_le {R α : ℝ} (hα : 0 < α) {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) (x : CoordinateSpace d) :
    ‖dyadicSum f x‖ ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * dyadicNorm α ∞ ∞ f := by
  have hr : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  have hsum : Summable (fun j : ℕ ↦ dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-α)) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  have hpt : ∀ j : ℕ, ‖f j x‖ ≤ dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-α)) ^ j := fun j ↦ by
    refine (norm_dyadicBlock_le hf j x).trans_eq ?_
    rw [rpow_neg_nat_mul j α, mul_comm]
  calc ‖∑' j : ℕ, f j x‖ ≤ ∑' j : ℕ, ‖f j x‖ := norm_tsum_le_tsum_norm <|
        hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
    _ ≤ ∑' j : ℕ, dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-α)) ^ j :=
        (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt).tsum_le_tsum hpt hsum
    _ = (1 - (2 : ℝ) ^ (-α))⁻¹ * dyadicNorm α ∞ ∞ f := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr, mul_comm]

/-- Regularity `ContDiff ℝ m (dyadicSum f)` for every `m < α` when `f ∈ 𝔹^α` (`α > 0`). -/
theorem contDiff_dyadicSum {R α : ℝ} (hα : 0 < α) {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) {m : ℕ} (hm : (m : ℝ) < α) :
    ContDiff ℝ m (dyadicSum f) := by
  let v : ℕ → ℕ → ℝ := fun n j ↦
    if hn : n ≤ m then
      (iteratedFDeriv_dyadic_bound hα hf n).choose * dyadicNorm α ∞ ∞ f *
        ((2 : ℝ) ^ (-(α - n))) ^ j
    else 0
  refine contDiff_tsum (v := v) (fun j ↦ (hf.2.1 j).of_le (by exact_mod_cast le_top))
    (fun n hn ↦ ?_) (fun n j x hn ↦ ?_)
  · have hnm : n ≤ m := Nat.cast_le.1 hn
    have hv_eq : v n = fun j ↦ (iteratedFDeriv_dyadic_bound hα hf n).choose *
        dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-(α - n))) ^ j :=
      funext fun j ↦ dite_eq_left_of_eq_true (eq_true hnm)
    rw [hv_eq]
    have han : 0 < α - n := sub_pos.2 (lt_of_le_of_lt (Nat.cast_le.2 hnm) hm)
    have hr : (2 : ℝ) ^ (-(α - n)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos han)
    exact (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  · have hnm : n ≤ m := Nat.cast_le.1 hn
    dsimp only [v]
    rw [dite_eq_left_of_eq_true (eq_true hnm)]
    exact (iteratedFDeriv_dyadic_bound hα hf n).choose_spec.2 j x

/-- Termwise differentiation of `dyadicSum f`: `∂^k (dyadicSum f) x = ∑' j, ∂^k (f j) x` whenever
`|k| < α`. -/
theorem partialDeriv_dyadicSum_eq_tsum {R α : ℝ} (hα : 0 < α) {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) {k : MultiIndex d} (hk : (k.degree : ℝ) < α)
    (x : CoordinateSpace d) :
    partialDeriv k (dyadicSum f) x = ∑' j : ℕ, partialDeriv k (f j) x := by
  let v : ℕ → ℕ → ℝ := fun n j ↦
    if hn : n ≤ k.degree then
      (iteratedFDeriv_dyadic_bound hα hf n).choose * dyadicNorm α ∞ ∞ f *
        ((2 : ℝ) ^ (-(α - n))) ^ j
    else 0
  have hv : ∀ n : ℕ, (n : ℕ∞) ≤ k.degree → Summable (v n) := fun n hn ↦ by
    have hnk : n ≤ k.degree := Nat.cast_le.1 hn
    have hv_eq : v n = fun j ↦ (iteratedFDeriv_dyadic_bound hα hf n).choose *
        dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-(α - n))) ^ j :=
      funext fun j ↦ dite_eq_left_of_eq_true (eq_true hnk)
    rw [hv_eq]
    have han : 0 < α - n := sub_pos.2 (lt_of_le_of_lt (Nat.cast_le.2 hnk) hk)
    have hr : (2 : ℝ) ^ (-(α - n)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos han)
    exact (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  have h'f : ∀ (n : ℕ) (j : ℕ) (z : CoordinateSpace d),
      (n : ℕ∞) ≤ k.degree → ‖iteratedFDeriv ℝ n (f j) z‖ ≤ v n j := fun n j z hn ↦ by
    have hnk : n ≤ k.degree := Nat.cast_le.1 hn
    dsimp only [v]
    rw [dite_eq_left_of_eq_true (eq_true hnk)]
    exact (iteratedFDeriv_dyadic_bound hα hf n).choose_spec.2 j z
  have hsum_iter : Summable fun j : ℕ ↦ iteratedFDeriv ℝ k.degree (f j) x := by
    refine .of_norm_bounded (hv k.degree le_rfl) fun j ↦ h'f k.degree j x le_rfl
  let w : Fin k.degree → CoordinateSpace d := fun i ↦
    EuclideanSpace.single ((multiIndexToWord k).get (Fin.cast (by simp) i)) (1 : ℝ)
  let evalW :
      ContinuousMultilinearMap ℝ (fun _ : Fin k.degree ↦ CoordinateSpace d) ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g w
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (∏ i : Fin k.degree, ‖w i‖)
      fun g ↦ (g.le_opNorm w).trans_eq (mul_comm _ _)
  have hcd_sum : ContDiff ℝ k.degree (dyadicSum f) := contDiff_dyadicSum hα hf hk
  rw [partialDeriv_eq_iteratedFDeriv k hcd_sum x,
    show dyadicSum f = fun y ↦ ∑' j, f j y from rfl,
    iteratedFDeriv_tsum_apply (fun j ↦ (hf.2.1 j).of_le (by exact_mod_cast le_top))
      hv h'f le_rfl x]
  change evalW (∑' j : ℕ, iteratedFDeriv ℝ k.degree (f j) x) = _
  rw [evalW.map_tsum hsum_iter]
  refine tsum_congr fun j ↦ ?_
  exact (partialDeriv_eq_iteratedFDeriv k ((hf.2.1 j).of_le (by exact_mod_cast le_top)) x).symm

/-- Pointwise uniform bound on `‖∂^k (dyadicSum f) x‖` for `|k| < α`. -/
theorem norm_partialDeriv_dyadicSum_le {R α : ℝ} (hα : 0 < α) {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) {k : MultiIndex d} (hk : (k.degree : ℝ) < α)
    (x : CoordinateSpace d) :
    ‖partialDeriv k (dyadicSum f) x‖ ≤
      (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹ *
        (bernsteinConst d k * R ^ k.degree) * dyadicNorm α ∞ ∞ f := by
  have hdk := isDyadicBlockSeq_partialDerivSeq k hf
  have hak : 0 < α - k.degree := sub_pos.2 hk
  have hsum_eq : partialDeriv k (dyadicSum f) x = dyadicSum (partialDerivSeq k f) x :=
    partialDeriv_dyadicSum_eq_tsum hα hf hk x
  rw [hsum_eq]
  refine (norm_dyadicSum_le hak hdk.1 x).trans ?_
  calc (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹ * dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k f)
      ≤ (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹ *
          (bernsteinConst d k * R ^ k.degree * dyadicNorm α ∞ ∞ f) :=
        mul_le_mul_of_nonneg_left hdk.2 (inv_nonneg.2 (sub_nonneg.2
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hak)).le))
    _ = (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹ *
          (bernsteinConst d k * R ^ k.degree) * dyadicNorm α ∞ ∞ f := by ring

/-- `MemLp` witness for `dyadicSum f` when `α > 0`. -/
theorem memLp_dyadicSum {R α : ℝ} (hα : 0 < α) {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) :
    MemLp (dyadicSum f) ∞ (volume : Measure (CoordinateSpace d)) :=
  memLp_top_of_bound
    ((contDiff_dyadicSum hα hf (m := 0) (by simpa using hα)).continuous).aestronglyMeasurable
    ((1 - (2 : ℝ) ^ (-α))⁻¹ * dyadicNorm α ∞ ∞ f) (.of_forall (norm_dyadicSum_le hα hf))

/-- Canonical `Lp ℂ ∞` element of `dyadicSum f` for `f ∈ 𝔹^α` (`α > 0`). -/
def dyadicSumLp {R α : ℝ} (hα : 0 < α) {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) : Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) :=
  (memLp_dyadicSum hα hf).toLp (dyadicSum f)

/-- Almost-everywhere equality `(dyadicSumLp hα hf : CoordinateSpace d → ℂ) =ᵐ dyadicSum f`. -/
theorem dyadicSumLp_ae_eq {R α : ℝ} (hα : 0 < α) {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) :
    (dyadicSumLp hα hf : CoordinateSpace d → ℂ) =ᵐ[volume] dyadicSum f :=
  (memLp_dyadicSum hα hf).coeFn_toLp

private theorem coeFn_lp_sum (s : Finset ℕ)
    (g : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    ((∑ j ∈ s, g j : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) =ᵐ[
      volume] fun x ↦ ∑ j ∈ s, (g j : CoordinateSpace d → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ ∞ volume] with x hx
    exact hx.trans (by simp)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (g j) (∑ i ∈ s, g i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert hj]

/-- Convergence of partial sums `∑_{j < N} (dyadicBlockLp hf j : 𝓢')` to `(dyadicSumLp hα hf : 𝓢')`
in `𝓢'(CoordinateSpace d, ℂ)`. -/
theorem tendsto_sum_dyadicBlock_toDistr {R α : ℝ} (hα : 0 < α)
    {f : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R α ∞ ∞ f) :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((dyadicBlockLp hf j : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
          𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 ((dyadicSumLp hα hf : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ))) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun φ ↦ ?_
  have hr : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  let M : ℝ := (1 - (2 : ℝ) ^ (-α))⁻¹ * dyadicNorm α ∞ ∞ f
  have hM0 : 0 ≤ M := mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr.le)) (dyadicNorm_nonneg α ∞ ∞ f)
  have hdom : Tendsto (fun N : ℕ ↦ ∫ x : CoordinateSpace d, φ x • ∑ j ∈ Finset.range N, f j x)
      atTop (𝓝 (∫ x : CoordinateSpace d, φ x • dyadicSum f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖ * M)
      (fun N ↦ φ.continuous.aestronglyMeasurable.smul
        (continuous_finsetSum (Finset.range N) fun j _ ↦
          (hf.2.1 j).continuous).aestronglyMeasurable)
      (φ.integrable.norm.mul_const M)
      (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖∑ j ∈ Finset.range N, f j x‖ ≤ ∑ j ∈ Finset.range N, ‖f j x‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N, dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-α)) ^ j := by
            refine Finset.sum_le_sum fun j _ ↦ (norm_dyadicBlock_le hf j x).trans_eq ?_
            rw [rpow_neg_nat_mul j α, mul_comm]
        _ ≤ ∑' j : ℕ, dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-α)) ^ j :=
            ((summable_geometric_of_lt_one (by positivity) hr).mul_left _).sum_le_tsum _
              fun _ _ ↦ mul_nonneg (dyadicNorm_nonneg α ∞ ∞ f) (by positivity)
        _ = M := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr, mul_comm]
    · have hpt_sum : Summable (fun j : ℕ ↦ f j x) := by
        refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
          (dyadicNorm α ∞ ∞ f)).of_norm_bounded fun j ↦ ?_
        refine (norm_dyadicBlock_le hf j x).trans_eq ?_
        rw [rpow_neg_nat_mul j α, mul_comm]
      exact tendsto_const_nhds.smul hpt_sum.hasSum.tendsto_sum_nat
  have hlhs : ∀ N : ℕ,
      (∑ j ∈ Finset.range N,
        ((dyadicBlockLp hf j : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
          𝓢'(CoordinateSpace d, ℂ))) φ =
      ∫ x : CoordinateSpace d, φ x • ∑ j ∈ Finset.range N, f j x := by
    intro N
    rw [← Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    have hae_sum : ∀ᵐ x ∂volume, ∀ j ∈ Finset.range N,
        (dyadicBlockLp hf j : CoordinateSpace d → ℂ) x = f j x :=
      ae_all_iff.2 fun j ↦ (dyadicBlockLp_ae_eq hf j).mono fun x hx _ ↦ hx
    filter_upwards [coeFn_lp_sum (Finset.range N) (dyadicBlockLp hf), hae_sum] with x hsum hx
    rw [hsum]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ hx j hj
  have hrhs :
      ((dyadicSumLp hα hf : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ)) φ =
      ∫ x : CoordinateSpace d, φ x • dyadicSum f x := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ((dyadicSumLp_ae_eq hα hf).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
  rw [hrhs]
  exact hdom.congr fun N ↦ (hlhs N).symm

/-- Distributional convergence of derivatives $\sum_{j < N} \partial^k f^j \to \partial^k
(\sum \boldsymbol{f})$ in $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$ for every
$k \in \mathbb{N}^d$. -/
theorem tendsto_sum_partialDerivSeq_toDistr {R α : ℝ} (hα : 0 < α)
    {f : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R α ∞ ∞ f) (k : MultiIndex d) :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((dyadicBlockLp (isDyadicBlockSeq_partialDerivSeq k hf).1 j :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop
      (𝓝 (partialDerivDistr k
        ((dyadicSumLp hα hf : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
          𝓢'(CoordinateSpace d, ℂ)))) := by
  have hlim := tendsto_partialDerivDistr_of_tendsto k (tendsto_sum_dyadicBlock_toDistr hα hf)
  refine hlim.congr fun N ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpd := (isDyadicBlockSeq_partialDerivSeq k hf).1
  have hmem_f := memLp_dyadicBlock hf j
  have hmem_df := memLp_dyadicBlock hpd j
  have hb_list : ∀ M : List (Fin d), M.length ≤ k.degree →
      ∃ C : ℝ, ∀ x : CoordinateSpace d, ‖TauCeti.coordinateDeriv M (f j) x‖ ≤ C := by
    intro M _
    let kM : MultiIndex d := fun i ↦ M.count i
    have hpdM := isDyadicBlockSeq_partialDerivSeq kM hf
    refine ⟨(2 : ℝ) ^ (-((j : ℝ) * (α - kM.degree))) *
        dyadicNorm (α - kM.degree) ∞ ∞ (partialDerivSeq kM f), fun x ↦ ?_⟩
    rw [coordinateDeriv_eq_partialDeriv_count M ((hf.2.1 j).of_le (by exact_mod_cast le_top))]
    exact norm_dyadicBlock_le hpdM.1 j x
  rw [dyadicBlockLp_eq_toLp hf j hmem_f, dyadicBlockLp_eq_toLp hpd j hmem_df]
  exact partialDerivDistr_toDistr_eq_partialDeriv k ((hf.2.1 j).of_le (by exact_mod_cast le_top))
    hb_list hmem_f hmem_df

/-- For `|k| < α`, the distributional derivative `partialDerivDistr k (dyadicSumLp)` equals the
classical bounded continuous derivative `partialDeriv k (dyadicSum f)`. -/
theorem partialDerivDistr_dyadicSumLp_eq {R α : ℝ} (hα : 0 < α)
    {f : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R α ∞ ∞ f)
    {k : MultiIndex d} (hk : (k.degree : ℝ) < α) :
    partialDerivDistr k
        ((dyadicSumLp hα hf : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
          𝓢'(CoordinateSpace d, ℂ)) =
      ((dyadicSumLp (sub_pos.2 hk) (isDyadicBlockSeq_partialDerivSeq k hf).1 :
        Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) := by
  have hpd := isDyadicBlockSeq_partialDerivSeq k hf
  have h1 := tendsto_sum_partialDerivSeq_toDistr hα hf k
  have h2 := tendsto_sum_dyadicBlock_toDistr (sub_pos.2 hk) hpd.1
  exact tendsto_nhds_unique h1 h2

/-- Pointwise agreement `(dyadicSumLp (α - |k|) (∂^k f) : E → ℂ) =ᵐ partialDeriv k (dyadicSum f)`
for `|k| < α`. -/
theorem partialDeriv_dyadicSum_toDistr_eq {R α : ℝ} (hα : 0 < α)
    {f : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R α ∞ ∞ f)
    {k : MultiIndex d} (hk : (k.degree : ℝ) < α)
    (hmem : MemLp (partialDeriv k (dyadicSum f)) ∞ volume) :
    partialDerivDistr k
        ((dyadicSumLp hα hf : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
          𝓢'(CoordinateSpace d, ℂ)) =
      ((hmem.toLp (partialDeriv k (dyadicSum f)) :
        Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) := by
  rw [partialDerivDistr_dyadicSumLp_eq hα hf hk]
  congr 1
  exact Lp.ext <| (dyadicSumLp_ae_eq (sub_pos.2 hk) _).trans
    (EventuallyEq.trans
      (ae_of_all volume fun x ↦ (partialDeriv_dyadicSum_eq_tsum hα hf hk x).symm)
      hmem.coeFn_toLp.symm)

private theorem fourierMultiplierCLM_eq_zero_of_isVanishingOn
    {u : 𝓢'(CoordinateSpace d, ℂ)} {U : Set (CoordinateSpace d)} {g : CoordinateSpace d → ℂ}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(CoordinateSpace d, ℂ)) U) (hgs : tsupport g ⊆ U) :
    TemperedDistribution.fourierMultiplierCLM ℂ g u = 0 := by
  by_cases hg : g.HasTemperateGrowth
  · ext ψ
    rw [TemperedDistribution.fourierMultiplierCLM_apply_apply, _root_.zero_apply]
    have hsm : tsupport (SchwartzMap.smulLeftCLM ℂ g (𝓕⁻ ψ)) ⊆ U := by
      rw [SchwartzMap.smulLeftCLM_apply hg]
      exact (tsupport_smul_subset_left _ _).trans hgs
    have huF := hu _ hsm
    rwa [TemperedDistribution.fourier_apply] at huF
  · rw [fourierMultiplierCLM_eq_zero_of_not_hasTemperateGrowth hg, _root_.zero_apply]

/-- Continuous embedding $\mathbb{B}^\alpha \hookrightarrow B^\alpha_{\infty, \infty}$ for
$\alpha > 0$. -/
theorem memLPBesov_dyadicSum {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {R α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R α ∞ ∞ f),
      MemLPBesov χ ϱ α ∞ ∞ (dyadicSumLp hα hf : 𝓢'(CoordinateSpace d, ℂ)) ∧
        lpBesovNorm χ ϱ α ∞ ∞ (dyadicSumLp hα hf : 𝓢'(CoordinateSpace d, ℂ)) ≤
          C * dyadicNorm α ∞ ∞ f := by
  obtain ⟨K, hK0, hK⟩ := exists_lpBlock_eq_and_norm_le hLP
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt ((4 / 3 : ℝ) * R + 1) (one_lt_two (α := ℝ))
  have hr : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  let C : ℝ := K * (2 : ℝ) ^ ((k₀ : ℝ) * α) * (1 - (2 : ℝ) ^ (-α))⁻¹
  have hC0 : 0 ≤ C :=
    mul_nonneg (mul_nonneg hK0 (by positivity)) (inv_nonneg.2 (sub_nonneg.2 hr.le))
  refine ⟨C, hC0, fun {f} hf ↦ ?_⟩
  let u : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := dyadicBlockLp hf
  have hvan_u : ∀ j : ℕ, IsVanishingOn (𝓕 (u j : 𝓢'(CoordinateSpace d, ℂ)) :
      𝓢'(CoordinateSpace d, ℂ)) (closedBall (0 : CoordinateSpace d) (R * 2 ^ j))ᶜ := by
    intro j
    have hseq := hf
    obtain ⟨_, _, uf, hae_f, hvan_f, _⟩ := hseq
    have hueq : u j = uf j := Lp.ext ((dyadicBlockLp_ae_eq hf j).trans (hae_f j).symm)
    exact hueq ▸ hvan_f j
  have horth : ∀ (n j : ℕ), j + k₀ + 1 ≤ n →
      lpBlock χ ϱ ((n : ℤ) - 1) (u j : 𝓢'(CoordinateSpace d, ℂ)) = 0 := by
    intro n j hjn
    have hn1 : 1 ≤ n := by omega
    have hnn : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
    rw [lpBlock_apply]
    refine fourierMultiplierCLM_eq_zero_of_isVanishingOn (hvan_u j) ?_
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    have hR2 : R < (3 / 4 : ℝ) * (2 : ℝ) ^ k₀ := by
      have h1 : (4 / 3 : ℝ) * R < (2 : ℝ) ^ k₀ := by linarith
      linarith
    have h2jk : (2 : ℝ) ^ j * (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (n - 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    have hR_lt : R * (2 : ℝ) ^ j < (3 / 4 : ℝ) * (2 : ℝ) ^ (n - 1) := by
      calc R * (2 : ℝ) ^ j < ((3 / 4 : ℝ) * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ j :=
            mul_lt_mul_of_pos_right hR2 (by positivity)
        _ = (3 / 4 : ℝ) * ((2 : ℝ) ^ j * (2 : ℝ) ^ k₀) := by ring
        _ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (n - 1) := mul_le_mul_of_nonneg_left h2jk (by norm_num)
    refine (closure_minimal (t := (ball (0 : CoordinateSpace d) ((3 / 4 : ℝ) * 2 ^ (n - 1)))ᶜ)
      (fun ξ hξ hball ↦ ?_) isOpen_ball.isClosed_compl).trans
      (Set.compl_subset_compl.2 (closedBall_subset_ball hR_lt))
    rw [mem_ball_zero_iff] at hball
    have hle_z : ‖ξ‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 1) := by
      have hp : ((2 : ℝ) ^ (n - 1) : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 1) := by
        rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact hball.le.trans_eq (by rw [hp])
    exact hξ (lpSymbol_nonneg_eq_zero_of_norm_le hLP hnn hle_z)
  choose fn hfn _ using fun n : ℕ ↦
    hK (p := ∞) ((n : ℤ) - 1) (dyadicSumLp hα hf)
  choose g hg hg_le using fun (n j : ℕ) ↦ hK (p := ∞) ((n : ℤ) - 1) (u j)
  have hf_bound (n : ℕ) : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖fn n‖ ≤ C * dyadicNorm α ∞ ∞ f := by
    have hsum_g : Summable (fun j : ℕ ↦ ‖g n j‖) := by
      refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
        (K * dyadicNorm α ∞ ∞ f)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      calc ‖g n j‖ ≤ K * ‖u j‖ := hg_le n j
        _ ≤ K * ((2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ f) :=
            mul_le_mul_of_nonneg_left (norm_dyadicBlockLp_le hf j) hK0
        _ = K * dyadicNorm α ∞ ∞ f * ((2 : ℝ) ^ (-α)) ^ j := by
            rw [rpow_neg_nat_mul j α]; ring
    have hg_d := (hsum_g.of_norm.hasSum.map (Lp.toTemperedDistributionCLM ℂ volume ∞)
      (Lp.toTemperedDistributionCLM ℂ volume ∞).continuous).tendsto_sum_nat
    have hblk_d := ((lpBlock χ ϱ ((n : ℤ) - 1)).continuous.tendsto
      ((dyadicSumLp hα hf : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ))).comp
      (tendsto_sum_dyadicBlock_toDistr hα hf)
    have hfn_eq_tsum : fn n = ∑' j : ℕ, g n j :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        refine tendsto_nhds_unique (hfn n ▸ hblk_d) (hg_d.congr fun N ↦ ?_)
        simp only [Function.comp_apply, map_sum, Lp.toTemperedDistributionCLM_apply]
        exact Finset.sum_congr rfl fun j _ ↦ (hg n j).symm
    have hg_zero : ∀ j < n - (k₀ + 1), g n j = 0 := fun j hj ↦
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, map_zero, Lp.toTemperedDistributionCLM_apply, ← hg n j]
        exact horth n j (by omega)
    have hnorm_fn : ‖fn n‖ ≤
        ∑' m : ℕ, K * ((2 : ℝ) ^ (-(((n - (k₀ + 1) + m : ℕ) : ℝ) * α)) *
          dyadicNorm α ∞ ∞ f) := by
      rw [hfn_eq_tsum]
      refine (norm_tsum_le_tsum_norm hsum_g).trans ?_
      have hsplit_g := (Summable.sum_add_tsum_nat_add (n - (k₀ + 1)) hsum_g).symm
      have hhead_zero : ∑ j ∈ Finset.range (n - (k₀ + 1)), ‖g n j‖ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hg_zero j (Finset.mem_range.1 hj), norm_zero]
      rw [hhead_zero, zero_add] at hsplit_g
      rw [hsplit_g]
      refine (hsum_g.comp_injective (add_left_injective (n - (k₀ + 1)))).tsum_le_tsum
        (fun m ↦ ?_) ?_
      · refine (hg_le n (m + (n - (k₀ + 1)))).trans ?_
        rw [add_comm m (n - (k₀ + 1))]
        exact mul_le_mul_of_nonneg_left (norm_dyadicBlockLp_le hf _) hK0
      · have heq : (fun m : ℕ ↦ K * ((2 : ℝ) ^ (-(((n - (k₀ + 1) + m : ℕ) : ℝ) * α)) *
            dyadicNorm α ∞ ∞ f)) =
          fun m : ℕ ↦ (K * ((2 : ℝ) ^ (-(((n - (k₀ + 1) : ℕ) : ℝ) * α)) *
            dyadicNorm α ∞ ∞ f)) * ((2 : ℝ) ^ (-α)) ^ m := by
          ext m
          rw [Nat.cast_add, add_mul, neg_add, Real.rpow_add two_pos, rpow_neg_nat_mul m α]
          ring
        rw [heq]
        exact (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    have hsum_val :
        ∑' m : ℕ, K * ((2 : ℝ) ^ (-(((n - (k₀ + 1) + m : ℕ) : ℝ) * α)) *
          dyadicNorm α ∞ ∞ f) =
        K * (2 : ℝ) ^ (-(((n - (k₀ + 1) : ℕ) : ℝ) * α)) * (1 - (2 : ℝ) ^ (-α))⁻¹ *
          dyadicNorm α ∞ ∞ f := by
      have heq : (fun m : ℕ ↦ K * ((2 : ℝ) ^ (-(((n - (k₀ + 1) + m : ℕ) : ℝ) * α)) *
          dyadicNorm α ∞ ∞ f)) =
        fun m : ℕ ↦ (K * ((2 : ℝ) ^ (-(((n - (k₀ + 1) : ℕ) : ℝ) * α)) *
          dyadicNorm α ∞ ∞ f)) * ((2 : ℝ) ^ (-α)) ^ m := by
        ext m
        rw [Nat.cast_add, add_mul, neg_add, Real.rpow_add two_pos, rpow_neg_nat_mul m α]
        ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
      ring
    have hexp : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) *
        (2 : ℝ) ^ (-(((n - (k₀ + 1) : ℕ) : ℝ) * α)) ≤ (2 : ℝ) ^ ((k₀ : ℝ) * α) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hle : (((n : ℤ) - 1 : ℝ) - ((n - (k₀ + 1) : ℕ) : ℝ)) ≤ (k₀ : ℝ) := by
        have h1 : (n : ℤ) - 1 - ((n - (k₀ + 1) : ℕ) : ℤ) ≤ (k₀ : ℤ) := by omega
        exact_mod_cast h1
      nlinarith
    have hdn0 : 0 ≤ dyadicNorm α ∞ ∞ f := dyadicNorm_nonneg α ∞ ∞ f
    have hinv0 : 0 ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ := inv_nonneg.2 (sub_nonneg.2 hr.le)
    calc (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖fn n‖
        ≤ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) *
            (K * (2 : ℝ) ^ (-(((n - (k₀ + 1) : ℕ) : ℝ) * α)) * (1 - (2 : ℝ) ^ (-α))⁻¹ *
              dyadicNorm α ∞ ∞ f) :=
          mul_le_mul_of_nonneg_left (hnorm_fn.trans_eq hsum_val) (by positivity)
      _ = K * ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) *
            (2 : ℝ) ^ (-(((n - (k₀ + 1) : ℕ) : ℝ) * α))) * (1 - (2 : ℝ) ^ (-α))⁻¹ *
            dyadicNorm α ∞ ∞ f := by ring
      _ ≤ K * (2 : ℝ) ^ ((k₀ : ℝ) * α) * (1 - (2 : ℝ) ^ (-α))⁻¹ * dyadicNorm α ∞ ∞ f := by
          gcongr
  exact memLPBesov_and_norm_le_of_top fn hfn hf_bound

end DyadicSeries

end Papers.arxiv_2409_10817
