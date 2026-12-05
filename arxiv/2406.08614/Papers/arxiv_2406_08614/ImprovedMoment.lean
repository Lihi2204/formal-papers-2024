module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nascimento, R. Sanchis, D. Ungaretti,
   "Percolation with random one-dimensional reinforcements", arXiv:2406.08614,
   https://arxiv.org/abs/2406.08614, DOI: https://doi.org/10.1016/j.spa.2025.104704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2406_08614.Defs
import PaperLib.Combinatorics.GraphMinor.PlanarAccessReduce
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
/-!
# Improved Moment Lemma and Infinite First Moment Criterion (`arxiv-2406.08614`, Section 2–3)
Proof of Lemma 1 (`\label{lema:improved_moment}`, de la Vallée Poussin improved moment
function and inverse ratio `g(n)/n → 0`), Proposition 1 (`\label{prop:infinite_first_moment}`,
`E[X] = ∞ ↔ R = G □ ℤ` almost surely), and concrete `[Nontrivial]` domain witnesses.
## Main declarations
- **Lemma 1**: `tendsto_inv_div_zero_of_mul_tendsto`,
  `exists_improved_moment_of_integrable`.
- **Proposition 1**:
  `overlapRegion_ne_univ_ae_of_integrable`, `overlapRegion_eq_univ_ae_of_not_integrable`,
  `overlapRegion_eq_univ_ae_iff`, `exists_finite_graph_integrable_overlapRegion_eq_univ`.
- **Nontrivial witnesses**: `exists_nontrivial_inhomBondTheta_pos_witness`,
  `exists_nontrivial_inhomBondTheta_zero_witness`,
  `exists_nontrivial_overlapRegion_ne_univ_witness`,
  `exists_nontrivial_overlapRegion_eq_univ_witness`.
## Source correspondence
- `main.tex`: `\label{lema:improved_moment}`
  (`tendsto_inv_div_zero_of_mul_tendsto`, `exists_improved_moment_of_integrable`);
  `\label{prop:infinite_first_moment}` (`overlapRegion_eq_univ_ae_iff`,
  `overlapRegion_ne_univ_ae_of_integrable`, `overlapRegion_eq_univ_ae_of_not_integrable`,
  `exists_finite_graph_integrable_overlapRegion_eq_univ`).
## Formalization notes
- Line 236: $x f(x)$ requires $f$ strictly increasing and
  continuous on $[0, \infty)$ for an inverse $g$ to exist; piecewise-linear $f$ with $f(0) = 0$
  makes $x \mapsto x f(x)$ a continuous strictly increasing bijection $[0, \infty) \to [0, \infty)$.
- Line 498: `overlapRegion_eq_univ_ae_iff` carries
  `[Infinite V]` explicitly matching Section 1 (`main.tex` line 166), with
  `exists_finite_graph_integrable_overlapRegion_eq_univ` showing necessity on
  `⊤ : SimpleGraph (Fin 2)`.
## Formalization Notes
- Lines 189–191: `not_ncard_metricBall_le_maxDeg_pow` gives a
  counterexample on `hasse ℤ` at `n = 1`, where `|B_ℤ^0(1)| = 3 > 2^1`.
-/
@[expose] public section
namespace Papers.arxiv_2406_08614
open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped ENNReal Topology
/-! ### 6. Lemma 1: Improved Moment Function -/
section ImprovedMoment
/-- Standalone asymptotic ratio lemma: if `f` is monotone with `f(x) → ∞` and `g : ℝ → ℝ`
satisfies `0 ≤ g n` and `g n * f (g n) ≤ n` for all `n : ℕ`, then `g n / n → 0`. -/
theorem tendsto_inv_div_zero_of_mul_tendsto {f g : ℝ → ℝ} (hf_mono : Monotone f)
    (hf_tend : Tendsto f atTop atTop) (hg_nonneg : ∀ n : ℕ, 0 ≤ g n)
    (hg_mul : ∀ n : ℕ, g n * f (g n) ≤ (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hf_tend (1 / ε + 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (max M 1 / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn))
  have hεn_ge : max M 1 ≤ ε * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hN.trans (Nat.cast_le.mpr (le_of_max_le_left hn))) hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h
  have hf_gt : 1 / ε < f (ε * (n : ℝ)) :=
    lt_of_lt_of_le (lt_add_one (1 / ε)) (hM (ε * (n : ℝ)) ((le_max_left M 1).trans hεn_ge))
  have hgn_lt : g n < ε * (n : ℝ) := by
    by_contra! hge
    have hmul := mul_lt_mul_of_pos_left hf_gt hε; rw [mul_one_div_cancel hε.ne'] at hmul
    have h1 : (n : ℝ) < (ε * (n : ℝ)) * f (ε * (n : ℝ)) := by
      calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ < (n : ℝ) * (ε * f (ε * (n : ℝ))) := mul_lt_mul_of_pos_left hmul hn_pos
        _ = (ε * (n : ℝ)) * f (ε * (n : ℝ)) := by ring
    have h2 : (ε * (n : ℝ)) * f (ε * (n : ℝ)) ≤ g n * f (g n) :=
      mul_le_mul hge (hf_mono hge) (one_div_pos.mpr hε |>.trans hf_gt).le (hg_nonneg n)
    linarith [hg_mul n]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hg_nonneg n) hn_pos.le)]
  exact (div_lt_iff₀ hn_pos).mpr hgn_lt
private lemma tendsto_tail_integral (μ : Measure ℕ+)
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) :
    Tendsto (fun N : ℕ ↦ ∫ k : ℕ+, (if N ≤ (k : ℕ) then (k : ℝ) else 0) ∂μ) atTop (nhds 0) := by
  suffices h : Tendsto (fun N : ℕ ↦ ∫ k : ℕ+, (if N ≤ (k : ℕ) then (k : ℝ) else 0) ∂μ) atTop
      (nhds (∫ _ : ℕ+, (0 : ℝ) ∂μ)) by simpa using h
  refine tendsto_integral_of_dominated_convergence (fun k : ℕ+ ↦ (k : ℝ))
    (fun N ↦ (Measurable.of_discrete :
      Measurable (fun k : ℕ+ ↦ if N ≤ (k : ℕ) then (k : ℝ) else 0)).aestronglyMeasurable)
    hint (fun N ↦ ae_of_all _ fun k ↦ ?_) (ae_of_all _ fun k ↦ ?_)
  · rw [Real.norm_eq_abs]; split_ifs
    · exact (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k : ℕ))).le
    · simpa only [abs_zero] using Nat.cast_nonneg (α := ℝ) (k : ℕ)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (k : ℕ)] with N hN; simp [not_le.mpr hN]
private lemma exists_next_tailCutoff (μ : Measure ℕ+)
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) (j prev : ℕ) :
    ∃ N : ℕ, prev + 1 ≤ N ∧
      ∫ k : ℕ+, (if N ≤ (k : ℕ) then (k : ℝ) else 0) ∂μ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
  have hev : ∀ᶠ N in atTop,
      ∫ k : ℕ+, (if N ≤ (k : ℕ) then (k : ℝ) else 0) ∂μ < (1 / 2 : ℝ) ^ (j + 1) :=
    tendsto_tail_integral μ hint (gt_mem_nhds (by positivity))
  rcases (hev.and (eventually_ge_atTop (prev + 1))).exists with ⟨N, hlt, hge⟩
  exact ⟨N, hge, hlt.le⟩
private noncomputable def tailCutoffs (μ : Measure ℕ+)
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Classical.choose (exists_next_tailCutoff μ hint j (tailCutoffs μ hint j))
private lemma tailCutoffs_strictMono (μ : Measure ℕ+)
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) : StrictMono (tailCutoffs μ hint) :=
  strictMono_nat_of_lt_succ fun j ↦ Nat.lt_of_succ_le
    (Classical.choose_spec (exists_next_tailCutoff μ hint j (tailCutoffs μ hint j))).1
private lemma tailCutoffs_integral_le (μ : Measure ℕ+)
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) (j : ℕ) :
    ∫ k : ℕ+, (if tailCutoffs μ hint (j + 1) ≤ (k : ℕ) then (k : ℝ) else 0) ∂μ ≤
      (1 / 2 : ℝ) ^ (j + 1) :=
  (Classical.choose_spec (exists_next_tailCutoff μ hint j (tailCutoffs μ hint j))).2
private noncomputable def improvedTerm (M : ℕ → ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 ((x - (M j : ℝ)) / ((M (j + 1) : ℝ) - (M j : ℝ))))
private lemma improvedTerm_monotone {M : ℕ → ℕ} (hM : StrictMono M) (j : ℕ) :
    Monotone (improvedTerm M j) := fun _ _ hxy ↦
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hxy _)
    (sub_pos.mpr (Nat.cast_lt.mpr (hM (Nat.lt_succ_self j)))).le))
private lemma improvedTerm_eq_zero_of_le {M : ℕ → ℕ} (hM : StrictMono M) {j : ℕ} {x : ℝ}
    (hx : x ≤ (M j : ℝ)) : improvedTerm M j x = 0 := by
  have hdiv : (x - (M j : ℝ)) / ((M (j + 1) : ℝ) - (M j : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
      (sub_pos.mpr (Nat.cast_lt.mpr (hM (Nat.lt_succ_self j)))).le
  simp [improvedTerm, min_eq_right (hdiv.trans zero_le_one), hdiv]
private lemma improvedTerm_eq_one_of_le {M : ℕ → ℕ} (hM : StrictMono M) {j : ℕ} {x : ℝ}
    (hx : (M (j + 1) : ℝ) ≤ x) : improvedTerm M j x = 1 := by
  have hden : (0 : ℝ) < (M (j + 1) : ℝ) - (M j : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (hM (Nat.lt_succ_self j)))
  have hdiv : 1 ≤ (x - (M j : ℝ)) / ((M (j + 1) : ℝ) - (M j : ℝ)) := by
    rw [one_le_div hden]; linarith
  simp [improvedTerm, min_eq_left hdiv]
private noncomputable def improvedPiecewise (M : ℕ → ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ⌈max x 0⌉₊, improvedTerm M j x
private lemma improvedPiecewise_eq_sum {M : ℕ → ℕ} (hM : StrictMono M) {x : ℝ} {N : ℕ}
    (hx : x ≤ (N : ℝ)) : improvedPiecewise M x = ∑ j ∈ Finset.range N, improvedTerm M j x := by
  rw [improvedPiecewise]
  have hzero : ∀ j : ℕ, min N ⌈max x 0⌉₊ ≤ j → improvedTerm M j x = 0 := fun j hj ↦ by
    refine improvedTerm_eq_zero_of_le hM ?_
    rcases le_total N ⌈max x 0⌉₊ with hle | hle
    · rw [min_eq_left hle] at hj; exact hx.trans (Nat.cast_le.mpr (hj.trans (hM.id_le j)))
    · rw [min_eq_right hle] at hj
      exact ((le_max_left x 0).trans (Nat.le_ceil _)).trans
        (Nat.cast_le.mpr (hj.trans (hM.id_le j)))
  have hsub : ∀ K : ℕ, min N ⌈max x 0⌉₊ ≤ K →
      ∑ j ∈ Finset.range K, improvedTerm M j x =
        ∑ j ∈ Finset.range (min N ⌈max x 0⌉₊), improvedTerm M j x := fun K hK ↦
    (Finset.sum_subset (Finset.range_mono hK) fun j _ hj ↦
      hzero j (not_lt.mp (Finset.mem_range.not.mp hj))).symm
  exact (hsub _ (min_le_right _ _)).trans (hsub _ (min_le_left _ _)).symm
private lemma continuous_improvedPiecewise {M : ℕ → ℕ} (hM : StrictMono M) :
    Continuous (improvedPiecewise M) := by
  have hcontN : ∀ N : ℕ, Continuous (fun y : ℝ ↦ ∑ j ∈ Finset.range N, improvedTerm M j y) := by
    intro N; induction N with
    | zero => simpa using continuous_const
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuous_const.max (continuous_const.min
        ((continuous_id.sub continuous_const).div_const _)))
  rw [continuous_iff_continuousAt]; intro x; obtain ⟨N, hN⟩ := exists_nat_gt x
  refine (hcontN N).continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hN] with y hy; exact (improvedPiecewise_eq_sum hM hy.le).symm
private lemma improvedPiecewise_at {M : ℕ → ℕ} (hM : StrictMono M) (n : ℕ) :
    improvedPiecewise M (M n : ℝ) = (n : ℝ) := by
  rw [improvedPiecewise_eq_sum hM (le_rfl : (M n : ℝ) ≤ (M n : ℝ))]
  have hsplit : ∑ j ∈ Finset.range (M n), improvedTerm M j (M n : ℝ) =
      ∑ j ∈ Finset.range n, improvedTerm M j (M n : ℝ) :=
    (Finset.sum_subset (Finset.range_mono (hM.id_le n)) fun j _ hj ↦
      improvedTerm_eq_zero_of_le hM (Nat.cast_le.mpr (hM.monotone
        (not_lt.mp (Finset.mem_range.not.mp hj))))).symm
  rw [hsplit, Finset.sum_congr rfl fun j hj ↦
    improvedTerm_eq_one_of_le hM (Nat.cast_le.mpr (hM.monotone (Finset.mem_range.mp hj))),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
private lemma improvedPiecewise_strictMonoOn {M : ℕ → ℕ} (hM0 : M 0 = 0) (hM : StrictMono M) :
    StrictMonoOn (improvedPiecewise M) (Set.Ici 0) := by
  intro x hx y hy hxy; obtain ⟨N, hN⟩ := exists_nat_gt y
  rw [improvedPiecewise_eq_sum hM (hxy.le.trans hN.le), improvedPiecewise_eq_sum hM hN.le]
  have hex : ∃ j : ℕ, x < (M (j + 1) : ℝ) := ⟨N, hxy.trans (hN.trans_le (Nat.cast_le.mpr
    ((hM.id_le N).trans (hM (Nat.lt_succ_self N)).le)))⟩
  classical let j : ℕ := Nat.find hex
  have hj_lt : x < (M (j + 1) : ℝ) := Nat.find_spec hex
  have hj_le : (M j : ℝ) ≤ x := by
    cases hj : j with
    | zero => simpa [hj, hM0] using hx
    | succ k => exact le_of_not_gt (Nat.find_min hex (by omega : k < Nat.find hex))
  have hjN : j < N := by
    by_contra! hle
    have h1 : (N : ℝ) ≤ (M N : ℝ) := Nat.cast_le.mpr (hM.id_le N)
    have h2 : (M N : ℝ) ≤ (M j : ℝ) := Nat.cast_le.mpr (hM.monotone hle); linarith
  refine Finset.sum_lt_sum (fun i _ ↦ improvedTerm_monotone hM i hxy.le)
    ⟨j, Finset.mem_range.mpr hjN, ?_⟩
  have hden : (0 : ℝ) < (M (j + 1) : ℝ) - (M j : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (hM (Nat.lt_succ_self j)))
  have hqx_nn : 0 ≤ (x - (M j : ℝ)) / ((M (j + 1) : ℝ) - (M j : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hj_le) hden.le
  have hqx_lt1 : (x - (M j : ℝ)) / ((M (j + 1) : ℝ) - (M j : ℝ)) < 1 := by
    rw [div_lt_one hden]; linarith
  have hq_lt : (x - (M j : ℝ)) / ((M (j + 1) : ℝ) - (M j : ℝ)) <
      (y - (M j : ℝ)) / ((M (j + 1) : ℝ) - (M j : ℝ)) :=
    div_lt_div_of_pos_right (sub_lt_sub_right hxy _) hden
  have hleft : improvedTerm M j x = min 1 ((x - (M j : ℝ)) / ((M (j + 1) : ℝ) - (M j : ℝ))) :=
    max_eq_right (le_min zero_le_one hqx_nn)
  rw [hleft, min_eq_right hqx_lt1.le]
  exact lt_of_lt_of_le (lt_min hqx_lt1 hq_lt) (le_max_right 0 _)
private noncomputable def upperMomentTerm (M : ℕ → ℕ) (j : ℕ) (k : ℕ+) : ℝ :=
  if j = 0 then (k : ℝ) else if M j ≤ (k : ℕ) then (k : ℝ) else 0
private lemma upperMomentTerm_nonneg (M : ℕ → ℕ) (j : ℕ) (k : ℕ+) :
    0 ≤ upperMomentTerm M j k := by
  dsimp [upperMomentTerm]
  split_ifs <;> [exact Nat.cast_nonneg _; exact Nat.cast_nonneg _; exact le_rfl]
private lemma enorm_mul_improvedPiecewise_le {M : ℕ → ℕ} (hM : StrictMono M) (k : ℕ+) :
    ‖(k : ℝ) * improvedPiecewise M (k : ℝ)‖ₑ ≤
      ∑' j : ℕ, ENNReal.ofReal (upperMomentTerm M j k) := by
  have hnn : 0 ≤ (k : ℝ) * improvedPiecewise M (k : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
  have hsum : (k : ℝ) * improvedPiecewise M (k : ℝ) =
      ∑ j ∈ Finset.range (k : ℕ), (k : ℝ) * improvedTerm M j (k : ℝ) := by
    rw [improvedPiecewise_eq_sum hM (le_rfl : ((k : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ)), Finset.mul_sum]
  have hle_sum : (k : ℝ) * improvedPiecewise M (k : ℝ) ≤
      ∑ j ∈ Finset.range (k : ℕ), upperMomentTerm M j k := by
    rw [hsum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [upperMomentTerm]; split_ifs with hj0 hMj
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (max_le zero_le_one (min_le_left 1 _))
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (max_le zero_le_one (min_le_left 1 _))
    · rw [improvedTerm_eq_zero_of_le hM (Nat.cast_le.mpr (le_of_not_ge hMj)), mul_zero]
  rw [Real.eNorm_of_nonneg hnn]
  calc ENNReal.ofReal ((k : ℝ) * improvedPiecewise M (k : ℝ))
      ≤ ENNReal.ofReal (∑ j ∈ Finset.range (k : ℕ), upperMomentTerm M j k) :=
        ENNReal.ofReal_le_ofReal hle_sum
    _ = ∑ j ∈ Finset.range (k : ℕ), ENNReal.ofReal (upperMomentTerm M j k) :=
        ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ upperMomentTerm_nonneg M j k)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (upperMomentTerm M j k) := sum_le_tsum (Finset.range (k : ℕ))
private lemma ennreal_tsum_nat_eq_zero_add (a : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, a n) = a 0 + ∑' n : ℕ, a (n + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable
private lemma lintegral_tsum_upperMomentTerm_lt_top (μ : Measure ℕ+)
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) (M : ℕ → ℕ)
    (hM_int : ∀ j : ℕ, ∫ k : ℕ+, (if M (j + 1) ≤ (k : ℕ) then (k : ℝ) else 0) ∂μ ≤
      (1 / 2 : ℝ) ^ (j + 1)) :
    ∫⁻ k : ℕ+, (∑' j : ℕ, ENNReal.ofReal (upperMomentTerm M j k)) ∂μ < ⊤ := by
  have h0_lt : ∫⁻ k : ℕ+, ENNReal.ofReal (upperMomentTerm M 0 k) ∂μ < ⊤ := by
    have heq0 : (fun k : ℕ+ ↦ ENNReal.ofReal (upperMomentTerm M 0 k)) =
        fun k : ℕ+ ↦ ‖(k : ℝ)‖ₑ := by ext k; simp [upperMomentTerm]
    rw [heq0]; exact hint.hasFiniteIntegral
  have hj_le : ∀ j : ℕ,
      ∫⁻ k : ℕ+, ENNReal.ofReal (upperMomentTerm M (j + 1) k) ∂μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
    intro j
    have hint_tail : Integrable (upperMomentTerm M (j + 1)) μ :=
      hint.mono' (Measurable.of_discrete).aestronglyMeasurable (ae_of_all _ fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (upperMomentTerm_nonneg M (j + 1) k)]
        dsimp [upperMomentTerm]; split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _])
    have hu_eq : ∫⁻ k : ℕ+, ENNReal.ofReal (upperMomentTerm M (j + 1) k) ∂μ =
        ENNReal.ofReal (∫ k : ℕ+, upperMomentTerm M (j + 1) k ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hint_tail
        (ae_of_all _ fun k ↦ upperMomentTerm_nonneg _ _ k)).symm
    have hg_eq : upperMomentTerm M (j + 1) =
        fun k : ℕ+ ↦ if M (j + 1) ≤ (k : ℕ) then (k : ℝ) else 0 := by
      ext k; simp [upperMomentTerm]
    rw [hu_eq, hg_eq]; exact ENNReal.ofReal_le_ofReal (hM_int j)
  have hgeom : (∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1))) < ⊤ := lt_top_iff_ne_top.mpr
    (summable_geometric_two.comp_injective Nat.succ_injective).tsum_ofReal_ne_top
  rw [lintegral_tsum fun j ↦ (Measurable.of_discrete).aemeasurable, ennreal_tsum_nat_eq_zero_add]
  exact ENNReal.add_lt_top.mpr ⟨h0_lt, lt_of_le_of_lt (tsum_le_tsum hj_le) hgeom⟩
private lemma integrable_mul_improvedPiecewise_of_cutoffs (μ : Measure ℕ+)
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) (M : ℕ → ℕ) (hM : StrictMono M)
    (hM_int : ∀ j : ℕ, ∫ k : ℕ+, (if M (j + 1) ≤ (k : ℕ) then (k : ℝ) else 0) ∂μ ≤
      (1 / 2 : ℝ) ^ (j + 1)) :
    Integrable (fun k : ℕ+ ↦ (k : ℝ) * improvedPiecewise M (k : ℝ)) μ :=
  ⟨(Measurable.of_discrete).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono (enorm_mul_improvedPiecewise_le hM))
      (lintegral_tsum_upperMomentTerm_lt_top μ hint M hM_int)⟩
/-- **Lemma 1**: for any `μ` on `ℕ+` with finite first moment,
there exist monotone `f, g : ℝ → ℝ` with `0 ≤ f`, `0 ≤ g`, `f → ∞`, `g → ∞`,
`Integrable (fun k ↦ k * f k) μ`, `g` the inverse of `x ↦ x * f x` on `[0, ∞)`, and
`g n / n → 0`. -/
theorem exists_improved_moment_of_integrable (μ : Measure ℕ+)
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) :
    ∃ f g : ℝ → ℝ,
      Monotone f ∧ (∀ x : ℝ, 0 ≤ f x) ∧ Tendsto f atTop atTop ∧
      Integrable (fun k : ℕ+ ↦ (k : ℝ) * f (k : ℝ)) μ ∧
      Monotone g ∧ (∀ y : ℝ, 0 ≤ g y) ∧ Tendsto g atTop atTop ∧
      (∀ y : ℝ, 0 ≤ y → g y * f (g y) = y) ∧ (∀ x : ℝ, 0 ≤ x → g (x * f x) = x) ∧
      Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (nhds 0) := by
  let M := tailCutoffs μ hint
  have hM : StrictMono M := tailCutoffs_strictMono μ hint
  let f : ℝ → ℝ := improvedPiecewise M
  have hf_mono : Monotone f := fun x y hxy ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt y; dsimp only [f]
    rw [improvedPiecewise_eq_sum hM (hxy.trans hN.le), improvedPiecewise_eq_sum hM hN.le]
    exact Finset.sum_le_sum fun j _ ↦ improvedTerm_monotone hM j hxy
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hf_tend : Tendsto f atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    let ⟨n, hn⟩ := exists_nat_ge b
    ⟨(M n : ℝ), fun x hx ↦ hn.trans ((improvedPiecewise_at hM n).symm.trans_le (hf_mono hx))⟩
  have hf_strict : StrictMonoOn f (Set.Ici 0) := improvedPiecewise_strictMonoOn rfl hM
  have hf_zero : f 0 = 0 := by simp [f, improvedPiecewise]
  let h : ℝ → ℝ := fun x ↦ x * f x
  have hh_zero : h 0 = 0 := by simp [h]
  have hh_strict : StrictMonoOn h (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only [h]; rcases eq_or_lt_of_le hx with rfl | hxp
    · rw [zero_mul]; exact mul_pos hxy (hf_zero ▸ hf_strict hx hy hxy)
    · have hfx := hf_zero ▸ hf_strict (le_refl 0) hx hxp; have hfl := hf_strict hx hy hxy
      exact (mul_lt_mul_of_pos_left hfl hxp).trans (mul_lt_mul_of_pos_right hxy (hfx.trans hfl))
  have hex_inv : ∀ y : ℝ, 0 ≤ y → ∃ x : ℝ, 0 ≤ x ∧ x * f x = y := fun y hy ↦ by
    let B : ℝ := max y (M 1 : ℝ); have hBn : 0 ≤ B := hy.trans (le_max_left _ _)
    have hfB : 1 ≤ f B := (by simpa using improvedPiecewise_at hM 1 :
      f (M 1 : ℝ) = 1) ▸ hf_mono (le_max_right _ _)
    have hhB : y ≤ h B := calc y ≤ B := le_max_left _ _
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * f B := mul_le_mul_of_nonneg_left hfB hBn
    obtain ⟨x, hx, hxh⟩ := intermediate_value_Icc hBn
      (continuous_id.mul (continuous_improvedPiecewise hM)).continuousOn
      ⟨le_trans (le_of_eq hh_zero) hy, hhB⟩
    exact ⟨x, hx.1, hxh⟩
  classical
  let g : ℝ → ℝ := fun y ↦ if hy : 0 ≤ y then Classical.choose (hex_inv y hy) else 0
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    by_cases hy : 0 ≤ y
    · simpa [g, hy] using (Classical.choose_spec (hex_inv y hy)).1
    · simp [g, hy]
  have hg_r : ∀ y ≥ 0, g y * f (g y) = y := fun y hy ↦ by
    simpa [g, hy] using (Classical.choose_spec (hex_inv y hy)).2
  have hg_l : ∀ x ≥ 0, g (x * f x) = x := fun x hx ↦
    hh_strict.injOn (hg_nn _) hx (hg_r _ (mul_nonneg hx (hf_nonneg x)))
  have hg_mono : Monotone g := fun y₁ y₂ hy ↦ by
    by_cases hy₂ : 0 ≤ y₂
    · by_cases hy₁ : 0 ≤ y₁
      · by_contra! hgt; have hlt := hh_strict (hg_nn y₂) (hg_nn y₁) hgt
        dsimp only [h] at hlt; rw [hg_r y₂ hy₂, hg_r y₁ hy₁] at hlt; linarith
      · simp [g, hy₁, hg_nn y₂]
    · simp [g, show ¬ 0 ≤ y₁ from fun h ↦ hy₂ (h.trans hy), hy₂]
  have hg_tend : Tendsto g atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨max b 0 * f (max b 0), fun y hy ↦
      (le_max_left b 0).trans ((hg_l (max b 0) (le_max_right b 0)).symm.trans_le (hg_mono hy))⟩
  exact ⟨f, g, hf_mono, hf_nonneg, hf_tend,
    integrable_mul_improvedPiecewise_of_cutoffs μ hint M hM (tailCutoffs_integral_le μ hint),
    hg_mono, hg_nn, hg_tend, hg_r, hg_l, tendsto_inv_div_zero_of_mul_tendsto hf_mono hf_tend
      (fun n ↦ hg_nn n) fun n ↦ (hg_r n (Nat.cast_nonneg n)).le⟩
end ImprovedMoment
/-! ### 7. Proposition 1: Infinite First Moment -/
section InfiniteFirstMoment
/-- If `μ` has finite first moment on `ℕ+` and `G` is locally finite on an infinite vertex set,
then almost surely `overlapRegion G o Λ ≠ Set.univ`. -/
theorem overlapRegion_ne_univ_ae_of_integrable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [Infinite V] (o : V) {μ : Measure ℕ+} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) :
    ∀ᵐ Λ ∂(envMeasure μ), overlapRegion G o Λ ≠ Set.univ := by
  have hsum : Summable (fun n : ℕ ↦ μ.real {k : ℕ+ | n ≤ (k : ℕ)}) :=
    (integrable_pnat_iff_summable_tail μ).mp hint
  have hae_side : ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∀ᵐ Λ ∂(envMeasure μ), ∃ N : ℕ, ∀ n ≥ N, (Λ (s * (n : ℤ)) : ℕ) < n := fun s _ ↦ by
    let E : ℕ → Set (ℤ → ℕ+) := fun n ↦ {Λ | n ≤ (Λ (s * (n : ℤ)) : ℕ)}
    have hsumE : Summable (fun n : ℕ ↦ (envMeasure μ).real (E n)) := hsum.congr fun n ↦ by
      have hpre : E n = (fun Λ : ℤ → ℕ+ ↦ Λ (s * (n : ℤ))) ⁻¹' {k : ℕ+ | n ≤ (k : ℕ)} := rfl
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply (s * (n : ℤ))) .of_discrete,
        envMeasure_def, Measure.infinitePi_map_eval]
    have h1 : ∀ᵐ Λ ∂(envMeasure μ), Λ ∉ limsup E atTop := by
      rw [ae_iff, show {a | ¬a ∉ limsup E atTop} = limsup E atTop by ext; simp]
      exact measure_limsup_eq_zero_of_summable_measureReal hsumE
    filter_upwards [h1] with Λ hΛ
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hΛ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hΛ; exact ⟨N, fun n hn ↦ lt_of_not_ge (hN n hn)⟩
  filter_upwards [hae_side 1 (Or.inl rfl), hae_side (-1) (Or.inr rfl)]
    with Λ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ h_univ
  let N : ℕ := max N₁ N₂; let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hne : (G.metricBall o (S.sup fun z ↦ (Λ z : ℕ)))ᶜ.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    exact Set.infinite_univ (hempty ▸ G.finite_metricBall o _)
  obtain ⟨w, hw⟩ := hne
  have hmem : (w, (0 : ℤ)) ∈ overlapRegion G o Λ := h_univ.symm ▸ Set.mem_univ _
  rw [mem_overlapRegion] at hmem; obtain ⟨z, hz⟩ := hmem; rw [mem_overlapBox] at hz
  have hzS : z ∈ S := by
    simp only [S, Finset.mem_Icc]
    have hlt : z.natAbs < N := by
      by_contra! hge; rcases Int.natAbs_eq z with hpos | hneg
      · have := hN₁ z.natAbs (le_trans (le_max_left _ _) hge); rw [one_mul, ← hpos] at this; omega
      · have := hN₂ z.natAbs (le_trans (le_max_right _ _) hge)
        rw [neg_one_mul, ← hneg] at this; omega
    omega
  exact hw (G.metricBall_mono (Finset.le_sup (f := fun z ↦ (Λ z : ℕ)) hzS) hz.1)
/-- If `μ` has infinite first moment on `ℕ+` and `G` is connected and locally finite, then almost
surely `overlapRegion G o Λ = Set.univ`. -/
theorem overlapRegion_eq_univ_ae_of_not_integrable {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (o : V) {μ : Measure ℕ+}
    [IsProbabilityMeasure μ] (hnot : ¬ Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ) :
    ∀ᵐ Λ ∂(envMeasure μ), overlapRegion G o Λ = Set.univ := by
  have : Countable V := hconn.countable_of_locallyFinite
  have hdiv : ¬ Summable (fun n : ℕ ↦ μ.real {k : ℕ+ | n ≤ (k : ℕ)}) := by
    rwa [← integrable_pnat_iff_summable_tail]
  have hpoint : ∀ x : V × ℤ, ∀ᵐ Λ ∂(envMeasure μ), x ∈ overlapRegion G o Λ := by
    rintro ⟨w, z⟩; let r : ℕ := G.dist o w; let φ : ℕ → ℤ := fun m ↦ z + ((r + m : ℕ) : ℤ)
    have hφ : Function.Injective φ := fun m₁ m₂ hm ↦ by dsimp only [φ] at hm; omega
    let E : ℕ → Set (ℤ → ℕ+) := fun m ↦ {Λ | r + m ≤ (Λ (φ m) : ℕ)}
    have hmE : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦
      show MeasurableSet ((fun Λ : ℤ → ℕ+ ↦ Λ (φ m)) ⁻¹' {k : ℕ+ | r + m ≤ (k : ℕ)}) from
        MeasurableSet.preimage .of_discrete (measurable_pi_apply (φ m))
    have hind_fun : iIndepFun (fun m (Λ : ℤ → ℕ+) ↦ Λ (φ m)) (envMeasure μ) := by
      rw [envMeasure_def]; exact (TauCeti.Probability.iIndepFun_eval_infinitePi _).precomp hφ
    have hind_set : iIndepSet E (envMeasure μ) := by
      rw [iIndepSet_iff_meas_biInter hmE]; intro S
      have hinter : (⋂ m ∈ S, E m) =
          ⋂ m ∈ S, (fun Λ : ℤ → ℕ+ ↦ Λ (φ m)) ⁻¹' {k : ℕ+ | r + m ≤ (k : ℕ)} := rfl
      rw [hinter]; exact hind_fun.measure_inter_preimage_eq_mul S fun _ _ ↦ .of_discrete
    have hdivE : ¬ Summable (fun m : ℕ ↦ (envMeasure μ).real (E m)) := by
      have heq : (fun m : ℕ ↦ (envMeasure μ).real (E m)) =
          fun m : ℕ ↦ μ.real {k : ℕ+ | m + r ≤ (k : ℕ)} := by
        ext m; have hpre : E m = (fun Λ : ℤ → ℕ+ ↦ Λ (φ m)) ⁻¹' {k : ℕ+ | r + m ≤ (k : ℕ)} := rfl
        rw [hpre, ← map_measureReal_apply (measurable_pi_apply (φ m)) .of_discrete,
          envMeasure_def, Measure.infinitePi_map_eval]; simp_rw [Nat.add_comm r m]
      rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ μ.real {k : ℕ+ | n ≤ (k : ℕ)}) r]; exact hdiv
    have hU_ae : ∀ᵐ Λ ∂(envMeasure μ), Λ ∈ ⋃ m : ℕ, E m := by
      rw [ae_iff, show {a | a ∉ ⋃ m, E m} = (⋃ m, E m)ᶜ from rfl,
        prob_compl_eq_zero_iff (MeasurableSet.iUnion hmE),
        hind_set.measure_iUnion_eq_one_of_not_summable hmE hdivE]
    filter_upwards [hU_ae] with Λ hΛ
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hΛ; rw [mem_overlapRegion]; refine ⟨φ m, ?_⟩
    rw [mem_overlapBox, mem_metricBall_iff, ← (hconn o w).coe_dist_eq_edist]
    have hle_m : G.dist o w + m ≤ (Λ (φ m) : ℕ) := by simpa [E, r] using hm
    dsimp only [φ] at hle_m ⊢
    exact ⟨Nat.cast_le.mpr (le_trans (Nat.le_add_right _ _) hle_m), by omega, by omega⟩
  filter_upwards [ae_all_iff.mpr hpoint] with Λ hΛ; ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ hΛ x⟩
/-- **Proposition 1**: for any locally finite connected
infinite simple graph `G` and probability law `μ` on `ℕ+`, the radii have infinite first moment
if and only if `overlapRegion G o Λ = Set.univ` almost surely under `envMeasure μ`. -/
theorem overlapRegion_eq_univ_ae_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [Infinite V] (hconn : G.Connected) (o : V) (μ : Measure ℕ+) [IsProbabilityMeasure μ] :
    ¬ Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ ↔
      (∀ᵐ Λ ∂(envMeasure μ), overlapRegion G o Λ = Set.univ) := by
  refine ⟨overlapRegion_eq_univ_ae_of_not_integrable hconn o, fun hae hint ↦ ?_⟩
  have hfalse : ∀ᵐ _Λ ∂(envMeasure μ), False := by
    filter_upwards [hae, overlapRegion_ne_univ_ae_of_integrable (G := G) o hint] with Λ h1 h2
    exact h2 h1
  exact absurd (ae_iff.mp hfalse) (by simp)
/-- Sharpness witness for `[Infinite V]` in Proposition 1: on `⊤ : SimpleGraph (Fin 2)` with
`Measure.dirac (1 : ℕ+)`, `overlapRegion G 0 Λ = Set.univ` holds everywhere. -/
theorem exists_finite_graph_integrable_overlapRegion_eq_univ :
    ∃ (G : SimpleGraph (Fin 2)) (o : Fin 2) (μ : Measure ℕ+) (_ : IsProbabilityMeasure μ),
      G.Connected ∧ Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ ∧
        (∀ Λ : ℤ → ℕ+, overlapRegion G o Λ = Set.univ) ∧
        (∀ᵐ Λ ∂(envMeasure μ), overlapRegion G o Λ = Set.univ) := by
  let G : SimpleGraph (Fin 2) := ⊤; let μ : Measure ℕ+ := Measure.dirac (1 : ℕ+)
  have hdet : ∀ Λ : ℤ → ℕ+, overlapRegion G 0 Λ = Set.univ := fun Λ ↦ by
    ext ⟨v, z⟩; simp only [mem_overlapRegion, Set.mem_univ, iff_true]; refine ⟨z, ?_⟩
    rw [mem_overlapBox, mem_metricBall_iff]
    have hdist : G.edist 0 v ≤ 1 := by
      fin_cases v
      · simp
      · exact (edist_eq_one_iff_adj.mpr (by decide : G.Adj 0 1)).le
    exact ⟨hdist.trans (Nat.cast_le.mpr (Λ z).pos), by omega, by omega⟩
  exact ⟨G, 0, μ, inferInstance, connected_top, integrable_dirac (by simp), hdet, ae_of_all _ hdet⟩
/-- Counterexample to `|B_G^x(n)| ≤ Δ_G^n` (`\label{eq:expgrowth}`, `main.tex` lines 189–191) at
`n = 1` on `hasse ℤ`: every vertex has degree `≤ 2`, yet `|B_{hasse ℤ}^0(1)| = 3 > 2^1`. -/
theorem not_ncard_metricBall_le_maxDeg_pow :
    ¬ ∀ {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (x : V) (Δ n : ℕ),
      (∀ v : V, G.degree v ≤ Δ) → 1 ≤ n → (G.metricBall x n).ncard ≤ Δ ^ n := by
  intro hall
  have hdeg : ∀ v : ℤ, (hasse ℤ).degree v ≤ 2 := fun v ↦ by
    have hsub : (hasse ℤ).neighborFinset v ⊆ {v - 1, v + 1} := fun w hw ↦ by
      rw [mem_neighborFinset, adj_hasse_int_iff] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rw [← (hasse ℤ).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by norm_num))
  have hle := hall (hasse ℤ) 0 2 1 hdeg le_rfl
  have hsub : (({-1, 0, 1} : Finset ℤ) : Set ℤ) ⊆ (hasse ℤ).metricBall 0 1 := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rw [mem_metricBall_iff, ← (connected_hasse_int 0 z).coe_dist_eq_edist, dist_hasse_int,
      Nat.cast_le]
    rcases hz with rfl | rfl | rfl <;> norm_num
  have hcard : 3 ≤ ((hasse ℤ).metricBall 0 1).ncard := by
    have h3 : (({-1, 0, 1} : Finset ℤ) : Set ℤ).ncard = 3 := by
      rw [Set.ncard_coe_finset]; decide
    exact h3 ▸ Set.ncard_le_ncard hsub ((hasse ℤ).finite_metricBall 0 1)
  omega
end InfiniteFirstMoment
/-! ### 8. Concrete `[Nontrivial]` Witnesses -/
section Witnesses
/-- Positive witness for `inhomBondTheta` on `(hasse ℤ) □ (hasse ℤ)`. -/
theorem exists_nontrivial_inhomBondTheta_pos_witness :
    ∃ (R : Set (ℤ × ℤ)) (p q : unitInterval),
      0 < inhomBondTheta ((hasse ℤ) □ (hasse ℤ)) R p q (0, 0) := by
  let G : SimpleGraph (ℤ × ℤ) := (hasse ℤ) □ (hasse ℤ); let R : Set (ℤ × ℤ) := {x | x.1 = 0}
  refine ⟨R, 0, 1, ?_⟩
  let eOf : ℤ → G.edgeSet := fun n ↦ ⟨s((0, n), (0, n + 1)),
    G.mem_edgeSet.mpr (boxProd_adj_right.mpr (adj_hasse_int_iff.mpr (.inl rfl)))⟩
  have hae_all : ∀ᵐ ω ∂(inhomBondMeasure G R 0 1), ∀ n : ℤ, ω (eOf n) = true :=
    ae_all_iff.mpr fun n ↦ ae_iff.mpr (by
      rw [show {ω : G.edgeSet → Bool | ¬ ω (eOf n) = true} =
          {ω : G.edgeSet → Bool | ω (eOf n) = false} by ext ω; cases ω (eOf n) <;> simp,
        inhomBondMeasure_def, bernoulliProdMeasure_eval_false,
        inhomBondProfile_of_mem G ((edgeInRegion_mk _).mpr ⟨rfl, rfl⟩)]
      simp)
  have hsub : {ω : G.edgeSet → Bool | ∀ n : ℤ, ω (eOf n) = true} ⊆
      G.bondInfClusterEvent (0, 0) := fun ω hω ↦ by
    rw [mem_bondInfClusterEvent]
    have hreach : ∀ k : ℕ, (G.bondOpenGraph ω).Reachable (0, 0) (0, (k : ℤ)) := fun k ↦ by
      induction k with
      | zero => exact Reachable.refl _
      | succ k ih =>
        refine ih.trans (Adj.reachable ⟨boxProd_adj_right.mpr
          (adj_hasse_int_iff.mpr (.inl (by push_cast; rfl))), ?_⟩)
        simpa [eOf, Nat.cast_succ] using hω (k : ℤ)
    exact (Set.infinite_range_of_injective (fun _ _ h ↦
      Nat.cast_injective (Prod.ext_iff.mp h).2 : Function.Injective
        fun k : ℕ ↦ ((0 : ℤ), (k : ℤ)))).mono (by rintro _ ⟨k, rfl⟩; exact hreach k)
  have hcompl : inhomBondMeasure G R 0 1 (G.bondInfClusterEvent (0, 0))ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub) (ae_iff.mp hae_all)
  rw [inhomBondTheta_def, measureReal_def,
    prob_compl_eq_zero_iff (G.measurableSet_bondInfClusterEvent (0, 0)) |>.mp hcompl,
    ENNReal.toReal_one]
  exact zero_lt_one
/-- Negative witness for `inhomBondTheta` on `(hasse ℤ) □ (hasse ℤ)`. -/
theorem exists_nontrivial_inhomBondTheta_zero_witness :
    ∃ (R : Set (ℤ × ℤ)) (p q : unitInterval),
      R.Nonempty ∧ inhomBondTheta ((hasse ℤ) □ (hasse ℤ)) R p q (0, 0) = 0 := by
  let G : SimpleGraph (ℤ × ℤ) := (hasse ℤ) □ (hasse ℤ)
  let R : Set (ℤ × ℤ) := box (hasse ℤ) 0 0 1
  refine ⟨R, 0, 1, ⟨(0, 0), by
    rw [mem_box]; exact ⟨self_mem_realMetricBall _ _ zero_le_one, by norm_num, by norm_num⟩⟩, ?_⟩
  have hR_fin : R.Finite := finite_box (hasse ℤ) 0 0 1
  have hae_all : ∀ᵐ ω ∂(inhomBondMeasure G R 0 1), ∀ e : G.edgeSet,
      ¬ edgeInRegion R e → ω e = false :=
    ae_all_iff.mpr fun e ↦ ae_iff.mpr (by
      by_cases he : edgeInRegion R e
      · have h0 : {ω : G.edgeSet → Bool | ¬ (¬ edgeInRegion R e → ω e = false)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hω ↦ hω fun hne ↦ False.elim (hne he)
        rw [h0, measure_empty]
      · have h1 : {ω : G.edgeSet → Bool | ¬ (¬ edgeInRegion R e → ω e = false)} =
            {ω : G.edgeSet → Bool | ω e = true} := by
          ext ω; refine ⟨fun h ↦ ?_, fun h himp ↦ ?_⟩
          · by_contra hne; exact h fun _ ↦ Bool.eq_false_iff.mpr hne
          · have hfl := himp he; rw [h] at hfl; exact Bool.noConfusion hfl
        rw [h1, inhomBondMeasure_def, bernoulliProdMeasure_eval_true,
          inhomBondProfile_of_notMem G he]; simp)
  have hsub_compl : G.bondInfClusterEvent (0, 0) ⊆
      {ω : G.edgeSet → Bool | ∀ e : G.edgeSet, ¬ edgeInRegion R e → ω e = false}ᶜ := by
    intro ω hinf hclosed
    refine hinf ((hR_fin.insert (0, 0)).subset fun u ⟨p⟩ ↦ ?_)
    cases p with
    | nil => exact Set.mem_insert _ _
    | @cons a b c hab q =>
      have hlast : ∀ {x y : ℤ × ℤ} (w : (G.bondOpenGraph ω).Walk x y),
          w.length = 0 ∨ y ∈ R := fun {x y} w ↦ by
        induction w with
        | nil => exact Or.inl rfl
        | @cons u₁ u₂ u₃ hu rest ih =>
          rcases ih with h0 | hu3
          · right; cases rest with
            | nil =>
              have he : edgeInRegion R ⟨s(u₁, u₂), G.mem_edgeSet.mpr hu.1⟩ := by
                by_contra hnot
                have hf := hclosed _ hnot; rw [hu.2] at hf; exact Bool.noConfusion hf
              exact he u₂ (by simp)
            | cons _ _ => simp at h0
          · exact Or.inr hu3
      rcases hlast (Walk.cons hab q) with h0 | hmem
      · simp at h0
      · exact Set.mem_insert_of_mem _ hmem
  rw [inhomBondTheta_def, measureReal_def, measure_mono_null hsub_compl (ae_iff.mp hae_all),
    ENNReal.toReal_zero]
/-- Negative witness for `overlapRegion` on `hasse ℤ` under `Measure.dirac 1`. -/
theorem exists_nontrivial_overlapRegion_ne_univ_witness :
    ∃ (μ : Measure ℕ+) (_ : IsProbabilityMeasure μ),
      Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ ∧
      ∀ᵐ Λ ∂(envMeasure μ), overlapRegion (hasse ℤ) 0 Λ ≠ Set.univ :=
  ⟨Measure.dirac 1, inferInstance, integrable_dirac (by simp),
    overlapRegion_ne_univ_ae_of_integrable (G := hasse ℤ) 0 (integrable_dirac (by simp))⟩
/-- Positive witness for `overlapRegion` on `hasse ℤ` under the St. Petersburg law on `ℕ+`. -/
theorem exists_nontrivial_overlapRegion_eq_univ_witness :
    ∃ (μ : Measure ℕ+) (_ : IsProbabilityMeasure μ),
      ¬ Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ ∧
      ∀ᵐ Λ ∂(envMeasure μ), overlapRegion (hasse ℤ) 0 Λ = Set.univ := by
  let pt : ℕ → ℕ+ := fun n ↦ ⟨2 ^ n, pow_pos (by decide) n⟩
  let μ : Measure ℕ+ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]; simp_rw [pow_succ']
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hnot_int : ¬ Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ := fun hint ↦ by
    have hlt := hint.hasFiniteIntegral; rw [HasFiniteIntegral, lintegral_sum_measure] at hlt
    have hterm : ∀ n : ℕ, ∫⁻ k : ℕ+, ‖(k : ℝ)‖ₑ
        ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)) = (2 : ℝ≥0∞)⁻¹ := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, smul_eq_mul,
        Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        show ((pt n : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ n by simp [pt], pow_succ',
        mul_assoc (2 : ℝ≥0∞)⁻¹, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ n), ← mul_pow,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]
    simp_rw [hterm] at hlt; rw [ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)] at hlt
    exact lt_irrefl ⊤ hlt
  exact ⟨μ, hprob, hnot_int,
    (overlapRegion_eq_univ_ae_iff (G := hasse ℤ) connected_hasse_int 0 μ).mp hnot_int⟩
end Witnesses
end Papers.arxiv_2406_08614
