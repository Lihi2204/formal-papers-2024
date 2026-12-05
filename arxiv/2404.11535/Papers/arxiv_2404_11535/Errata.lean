module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535,
   https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v1),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2404.11535/README.md.
-/

public import Papers.arxiv_2404_11535.DiracParametrix
public import Papers.arxiv_2404_11535.GaussianParametrix

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Source Discrepancies and Counterexamples for `arXiv:2404.11535v1`

This module formalizes compiling counterexamples on the integer line graph $\mathbb{Z}$ (satisfying
all standing hypotheses `(G1)`, `(G2)`, and `(G3)` / `(G3')`) to four literal statements in
`main.tex` (`arXiv:2404.11535v1`), alongside references to the
repaired theorems in `NeumannSeries.lean`, `GraphDistance.lean`, `GaussianParametrix.lean`, and
`DiracParametrix.lean`.

## Main declarations

- **Section 3, Lemma 3 (`\label{lem:convergence of the series}`, `main.tex:496–524`)**:
  `erratumLemma3Kernel` and `erratumLemma3_counterexample` (showing that without a uniform
  $L^1(\theta)$ bound $\sup_{(y, t)} \|f(\cdot, y; t)\|_{1, \theta} \le M_1$, even the $\ell = 2$
  self-convolution $(f * f)(0, 0; t)$ fails to be integrable).
- **Section 6.1.2 (`main.tex:1014–1020`)**:
  `erratumScaledIntLineWeight`, `erratumScaledIntLineTheta`, and
  `erratum_normalizedCombGraphDist_lower_bound` (showing that for $\eta > 1$ with
  $A(G, w, \theta) = M$, $\rho_G(0, 1) = M^{-1/2} < (M / \eta)^{-1/2}$).
- **Section 6.2 (`\label{prop. Gaussian parametrix}`, `main.tex:1049–1059, 1085–1086`)**:
  `erratumDiscreteMetricZ` and `erratum_gaussianParametrix_discreteMetricZ` (showing that for the
  discrete metric $d(x, y) = \mathbf{1}_{x \ne y}$ on $\mathbb{Z}$, $H_d(0, \cdot; 1) \notin
  L^1(\theta)$ and $H_d$ is not a parametrix).
- **Section 1.1 & Section 5 (`\eqref{eq. L of Dirac}`, `\eqref{eq. HK from dirac}`,
  `\label{prop. dirac delta HK}`, `\label{cor. amall time asy}`, `main.tex:202–204, 219–229,
  757–767, 774`)**: `erratumNonconstTheta` and `erratum_diracLaplacian_and_asymptotics` (showing
  that when $\theta$ is non-constant, $(L_{G,x} H)(0, 1; 1) = -\frac{1}{2} \ne -1 =
  \theta(0)^{-2}(-w_{0,1})$ and the unscaled small-time asymptotic formula omits $\theta(y)^{-1}$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v1`), documented in
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology Filter Interval

namespace Papers.arxiv_2404_11535

open WeightedGraph

/-! ### 1. Section 3, Lemma 3 (`\label{lem:convergence of the series}`, `main.tex:496–524`) -/

section Lemma3Counterexample

/-- Counterexample kernel $f(x, y; t) = \mathbf{1}_{\{0 \le y \le 1/t\}}$ on $\mathbb{Z}$ with unit
vertex weights $\theta \equiv 1$ (`main.tex:497–505`). -/
noncomputable def erratumLemma3Kernel (_x y : ℤ) (t : ℝ) : ℝ := by
  classical exact if 0 ≤ y ∧ (y : ℝ) ≤ 1 / t then 1 else 0

lemma erratumLemma3Kernel_def (x y : ℤ) (t : ℝ) :
    erratumLemma3Kernel x y t = by
      classical exact if 0 ≤ y ∧ (y : ℝ) ≤ 1 / t then 1 else 0 := rfl

private lemma erratumLemma3Kernel_abs_le_one (x y : ℤ) (t : ℝ) :
    |erratumLemma3Kernel x y t| ≤ 1 * t ^ (0 : ℕ) := by
  classical
  rw [erratumLemma3Kernel_def, pow_zero, mul_one]
  split_ifs <;> norm_num

private lemma erratumLemma3Kernel_inLpTheta_one (x : ℤ) (t : ℝ) :
    InLpTheta (fun _ : ℤ ↦ 1) 1 (fun y ↦ erratumLemma3Kernel x y t) := by
  classical
  rw [inLpTheta_one_iff (fun _ ↦ zero_le_one)]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
  refine summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) (N : ℤ)) fun y hy ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hy
  have hnot : ¬ (0 ≤ y ∧ (y : ℝ) ≤ 1 / t) := by
    rcases hy with hy0 | hyN
    · exact fun h ↦ not_lt.mpr h.1 hy0
    · intro h
      have hcast : ((N : ℤ) : ℝ) < (y : ℝ) := Int.cast_lt.mpr hyN
      have hN' : (N : ℝ) < (y : ℝ) := by simpa using hcast
      linarith [h.2]
  rw [erratumLemma3Kernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, norm_zero, zero_mul]

private lemma erratumLemma3Kernel_intervalIntegrable (x y : ℤ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IntervalIntegrable (fun t : ℝ ↦ erratumLemma3Kernel x y t) MeasureTheory.volume 0 t₀ := by
  classical
  by_cases hy0 : y < 0
  · have hzero : (fun t : ℝ ↦ erratumLemma3Kernel x y t) = fun _ ↦ 0 := funext fun t ↦ by
      rw [erratumLemma3Kernel_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hy0)
    rw [hzero]; exact intervalIntegrable_const
  · push Not at hy0
    rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · have hae : ∀ t ∈ Set.uIoc (0 : ℝ) t₀, 1 = erratumLemma3Kernel x 0 t := fun t ht ↦ by
        rw [Set.uIoc_of_le ht₀.le] at ht
        rw [erratumLemma3Kernel_def]
        exact (ite_eq_left_iff.mpr fun h ↦
          absurd ⟨le_rfl, by rw [Int.cast_zero]; exact one_div_nonneg.mpr ht.1.le⟩ h).symm
      exact (intervalIntegrable_const (c := (1 : ℝ))).congr hae
    · set b : ℝ := min t₀ ((y : ℝ)⁻¹)
      have hy_rpos : (0 : ℝ) < (y : ℝ) := Int.cast_pos.mpr hy_pos
      have hb_pos : 0 < b := lt_min ht₀ (inv_pos.mpr hy_rpos)
      have hb_le : b ≤ t₀ := min_le_left _ _
      have hint_ind : IntervalIntegrable
          (Set.indicator (Set.Ioc (0 : ℝ) b) (fun _ : ℝ ↦ (1 : ℝ)))
          MeasureTheory.volume 0 t₀ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.le]
        exact (MeasureTheory.integrableOn_const (hs := by simp)).indicator measurableSet_Ioc
      refine hint_ind.congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le ht₀.le] at ht
      rw [erratumLemma3Kernel_def]
      by_cases htb : t ≤ b
      · have hmem : t ∈ Set.Ioc (0 : ℝ) b := ⟨ht.1, htb⟩
        have hty : (y : ℝ) ≤ 1 / t := by
          rw [le_div_iff₀ ht.1, mul_comm, ← le_div_iff₀ hy_rpos, one_div]
          exact htb.trans (min_le_right _ _)
        rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy0, hty⟩ h]
      · push Not at htb
        have hnmem : t ∉ Set.Ioc (0 : ℝ) b := fun h ↦ not_le.mpr htb h.2
        have hty : ¬ ((y : ℝ) ≤ 1 / t) := by
          intro hle
          rw [le_div_iff₀ ht.1, mul_comm, ← le_div_iff₀ hy_rpos, one_div] at hle
          exact not_le.mpr htb (le_min ht.2 hle)
        rw [Set.indicator_of_notMem hnmem,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hty]

private lemma thetaInner_erratumLemma3Kernel_ge {t r : ℝ} (hr : 0 < r) (htr : r < t) :
    1 / (t - r) ≤ thetaInner (fun _ : ℤ ↦ 1)
      (fun z ↦ erratumLemma3Kernel 0 z (t - r))
      (fun z ↦ erratumLemma3Kernel z 0 r) := by
  classical
  have htr_pos : 0 < t - r := sub_pos.mpr htr
  let N : ℕ := ⌊1 / (t - r)⌋₊ + 1
  have hN : 1 / (t - r) < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (1 / (t - r))
  have hN_pos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  let S : Finset ℤ := Finset.Icc (0 : ℤ) ((N - 1 : ℕ) : ℤ)
  have hS_term : ∀ z ∈ S,
      erratumLemma3Kernel 0 z (t - r) * erratumLemma3Kernel z 0 r * 1 = 1 := fun z hz ↦ by
    rw [Finset.mem_Icc] at hz
    have hz_le_inv : (z : ℝ) ≤ 1 / (t - r) := by
      have hz_le_fl : (z : ℝ) ≤ ((⌊1 / (t - r)⌋₊ : ℕ) : ℝ) := by
        have hz' : z ≤ (⌊1 / (t - r)⌋₊ : ℤ) := by simpa [N] using hz.2
        exact_mod_cast hz'
      exact hz_le_fl.trans (Nat.floor_le (one_div_nonneg.mpr htr_pos.le))
    have h1 : erratumLemma3Kernel 0 z (t - r) = 1 := by
      rw [erratumLemma3Kernel_def]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz.1, hz_le_inv⟩ h
    have h2 : erratumLemma3Kernel z 0 r = 1 := by
      rw [erratumLemma3Kernel_def]
      exact ite_eq_left_iff.mpr fun h ↦
        absurd ⟨le_rfl, by rw [Int.cast_zero]; exact one_div_nonneg.mpr hr.le⟩ h
    rw [h1, h2]; ring
  have hsumm : Summable (fun z : ℤ ↦
      erratumLemma3Kernel 0 z (t - r) * erratumLemma3Kernel z 0 r * 1) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) (N : ℤ)) fun z hz ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hz
    have hnot : ¬ (0 ≤ z ∧ (z : ℝ) ≤ 1 / (t - r)) := by
      rcases hz with hz0 | hzN
      · exact fun h ↦ not_lt.mpr h.1 hz0
      · intro h
        have hcast : (N : ℝ) < (z : ℝ) := by exact_mod_cast hzN
        linarith [h.2]
    have h1 : erratumLemma3Kernel 0 z (t - r) = 0 := by
      rw [erratumLemma3Kernel_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    simp [h1]
  have hnonneg : ∀ z : ℤ,
      0 ≤ erratumLemma3Kernel 0 z (t - r) * erratumLemma3Kernel z 0 r * 1 := fun z ↦ by
    classical
    rw [erratumLemma3Kernel_def, erratumLemma3Kernel_def]
    split_ifs <;> norm_num
  have hsum_le : (∑ z ∈ S, erratumLemma3Kernel 0 z (t - r) * erratumLemma3Kernel z 0 r * 1) ≤
      thetaInner (fun _ : ℤ ↦ 1)
        (fun z ↦ erratumLemma3Kernel 0 z (t - r))
        (fun z ↦ erratumLemma3Kernel z 0 r) := by
    rw [thetaInner_def]
    exact hsumm.sum_le_tsum S fun z _ ↦ hnonneg z
  have hS_val : (∑ z ∈ S, erratumLemma3Kernel 0 z (t - r) * erratumLemma3Kernel z 0 r * 1) =
      (N : ℝ) := by
    rw [Finset.sum_congr rfl hS_term, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only [S]
    rw [Int.card_Icc]
    have hsub : ((N - 1 : ℕ) : ℤ) + 1 - 0 = (N : ℤ) := by
      have : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := Nat.cast_sub hN_pos
      omega
    rw [hsub, Int.toNat_natCast]
  linarith

/-- **Counterexample to literal Lemma 3 (`\label{lem:convergence of the series}`,
`main.tex:496–524`)**: on the integer line graph $\mathbb{Z}$ with unit weights (satisfying `(G1)`,
`(G2)`, and `(G3')`), `erratumLemma3Kernel` satisfies every hypothesis stated in Lemma 3
(integrability in $t$ on $(0, t_0]$, membership $f(x, \cdot; t) \in L^1(\theta)$ for every $t > 0$,
and uniform pointwise bound $|f(x, y; t)| \le 1 \cdot t^0$), yet the self-convolution integrand
$r \mapsto \langle f(0, \cdot; t - r), f(\cdot, 0; r) \rangle_\theta$ is bounded below by
$(t - r)^{-1}$ on $(0, t)$ and therefore fails to be interval-integrable on $[0, t]$ for every
$t > 0$. -/
theorem erratumLemma3_counterexample :
    (∀ x y : ℤ, ∀ t₀ : ℝ, 0 < t₀ →
      IntervalIntegrable (fun t : ℝ ↦ erratumLemma3Kernel x y t) MeasureTheory.volume 0 t₀) ∧
    (∀ x : ℤ, ∀ t : ℝ, 0 < t →
      InLpTheta (fun _ : ℤ ↦ 1) 1 (fun y ↦ erratumLemma3Kernel x y t)) ∧
    (∀ x y : ℤ, ∀ t : ℝ, |erratumLemma3Kernel x y t| ≤ 1 * t ^ (0 : ℕ)) ∧
    (∀ t : ℝ, 0 < t →
      ¬ IntervalIntegrable (fun r : ℝ ↦ thetaInner (fun _ : ℤ ↦ 1)
          (fun z ↦ erratumLemma3Kernel 0 z (t - r))
          (fun z ↦ erratumLemma3Kernel z 0 r))
        MeasureTheory.volume 0 t) := by
  refine ⟨fun x y _ ht₀ ↦ erratumLemma3Kernel_intervalIntegrable x y ht₀,
    fun x t _ ↦ erratumLemma3Kernel_inLpTheta_one x t,
    erratumLemma3Kernel_abs_le_one,
    fun t ht hint ↦ ?_⟩
  have hint_pos : IntervalIntegrable (fun r : ℝ ↦ 1 / (t - r)) MeasureTheory.volume 0 t := by
    have hnn_dom : ∀ᵐ r ∂MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) t),
        ‖(1 / (t - r) : ℝ)‖ ≤ thetaInner (fun _ : ℤ ↦ 1)
          (fun z ↦ erratumLemma3Kernel 0 z (t - r))
          (fun z ↦ erratumLemma3Kernel z 0 r) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun r hr ↦ ?_
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · simp only [sub_self, div_zero, norm_zero]
        rw [thetaInner_def]
        refine tsum_nonneg fun z ↦ ?_
        classical
        rw [erratumLemma3Kernel_def, erratumLemma3Kernel_def]
        split_ifs <;> norm_num
      · have hpos : 0 < 1 / (t - r) := one_div_pos.mpr (sub_pos.mpr hlt)
        rw [Real.norm_eq_abs, abs_of_pos hpos]
        exact thetaInner_erratumLemma3Kernel_ge hr.1 hlt
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le] at hint ⊢
    exact hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) hnn_dom
  have hcomp : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) MeasureTheory.volume 0 t :=
    (by simpa [one_div, sub_sub_cancel] using hint_pos.comp_sub_left t :
      IntervalIntegrable (fun u : ℝ ↦ u⁻¹) MeasureTheory.volume t 0).symm
  rw [intervalIntegrable_inv_iff, Set.uIcc_of_le ht.le] at hcomp
  rcases hcomp with h0 | hnotmem
  · exact ht.ne h0
  · exact hnotmem (Set.left_mem_Icc.mpr ht.le)

end Lemma3Counterexample

/-! ### 2. Section 6.1.2 (`main.tex:1014–1020`): Normalized Combinatorial Distance Lower Bound -/

section NormalizedCombDistCounterexample

/-- Scaled unit edge weight $w(x, y) = 2$ on $\mathbb{Z}$ (`main.tex:1014–1020`). -/
noncomputable def erratumScaledIntLineWeight (x y : ℤ) : ℝ :=
  2 * WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph x y

/-- Constant vertex weight $\theta(x) = 2$ on $\mathbb{Z}$ (`main.tex:1014–1020`). -/
def erratumScaledIntLineTheta (_x : ℤ) : ℝ := 2

private lemma erratumScaledIntLine_isGraphWeight :
    WeightedGraph.IsGraphWeight erratumScaledIntLineWeight :=
  ⟨fun x y ↦ mul_nonneg zero_le_two
      ((isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph).nonneg x y),
    fun x y ↦ by
      dsimp only [erratumScaledIntLineWeight]
      rw [(isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph).symm x y],
    fun x ↦ by
      dsimp only [erratumScaledIntLineWeight]
      rw [(isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph).diag x, mul_zero],
    fun x ↦
      ((isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph).summable x).mul_left 2⟩

private lemma erratumScaledIntLine_supportGraph_eq :
    WeightedGraph.supportGraph erratumScaledIntLineWeight erratumScaledIntLine_isGraphWeight =
      SimpleGraph.intLineGraph := by
  ext x y
  rw [WeightedGraph.supportGraph_adj]
  dsimp only [erratumScaledIntLineWeight]
  constructor
  · intro h
    have hpos : 0 < WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph x y := by linarith
    rw [← supportGraph_simpleGraphWeight SimpleGraph.intLineGraph]
    exact (WeightedGraph.supportGraph_adj
      (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      (isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph) x y).mp hpos
  · intro hadj
    rw [WeightedGraph.simpleGraphWeight_of_adj hadj]
    norm_num

/-- `(G1)` holds with $M = 2$ (and $A(G, w, \theta) = 2$) on
`(ℤ, erratumScaledIntLineWeight, 2)`. -/
noncomputable instance erratumScaledIntLine_isInfiniteWeightedGraph :
    IsInfiniteWeightedGraph ℤ erratumScaledIntLineWeight erratumScaledIntLineTheta where
  countable := inferInstance
  infinite := inferInstance
  weight_pos _ := zero_lt_two
  graphWeight := erratumScaledIntLine_isGraphWeight
  connected := by
    rw [erratumScaledIntLine_supportGraph_eq]
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top (G := SimpleGraph.intLineGraph)
      (u := u) (v := v) (by rw [SimpleGraph.edist_intLineGraph]; exact ENat.natCast_ne_top _)
    exact ⟨p⟩

/-- `(G1)` instance with $M = 2$ on `(ℤ, erratumScaledIntLineWeight, erratumScaledIntLineTheta)`. -/
instance erratumScaledIntLine_isLaplacianBounded :
    IsLaplacianBounded erratumScaledIntLineWeight erratumScaledIntLineTheta 2 where
  bound_pos := zero_lt_two
  ratio_le x := by
    have hdeg : WeightedGraph.weightedDegree erratumScaledIntLineWeight x = 4 := by
      rw [WeightedGraph.weightedDegree_def]
      have hts : (∑' y : ℤ, erratumScaledIntLineWeight x y) =
          2 * WeightedGraph.weightedDegree
            (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph) x := by
        rw [WeightedGraph.weightedDegree_def, ← tsum_mul_left]
        rfl
      rw [hts, weightedDegree_simpleGraphWeight SimpleGraph.intLineGraph x,
        SimpleGraph.intLineGraph_degree x]
      norm_num
    rw [hdeg]
    dsimp only [erratumScaledIntLineTheta]
    norm_num

/-- `(G2)` instance with $\eta = 3/2$ on `erratumScaledIntLineTheta`. -/
instance erratumScaledIntLine_hasVertexWeightLowerBound :
    HasVertexWeightLowerBound erratumScaledIntLineTheta (3 / 2) where
  lower_pos := by norm_num
  lt_sInf := by
    have hrange : Set.range erratumScaledIntLineTheta = {(2 : ℝ)} := by
      ext r; simp [erratumScaledIntLineTheta, eq_comm]
    rw [hrange, csInf_singleton]
    norm_num

/-- **Counterexample to Section 6.1.2 lower bound `(M / η)^{-1/2}` (`main.tex:1019–1020`)**:
on $G = \mathbb{Z}$ with $w_{x, x\pm 1} = 2$ and $\theta(x) = 2$ (satisfying `(G1)` with $M = 2$ and
`(G2)` with $\eta = 3/2$), the normalized combinatorial graph distance
$\rho_G = A(G, w, \theta)^{-1/2} d_G$ satisfies $\rho_G(0, 1) = 2^{-1/2} < (2 / (3/2))^{-1/2}$. -/
theorem erratum_normalizedCombGraphDist_lower_bound :
    (normalizedCombGraphDist erratumScaledIntLineWeight erratumScaledIntLineTheta 2).dist 0 1 <
      (2 / (3 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  have hA_le : laplacianSupRatio erratumScaledIntLineWeight erratumScaledIntLineTheta ≤ 2 :=
    laplacianSupRatio_le (M := 2)
  have hA_ge : 2 ≤ laplacianSupRatio erratumScaledIntLineWeight erratumScaledIntLineTheta := by
    have h0 := ratio_le_laplacianSupRatio (w := erratumScaledIntLineWeight)
      (θ := erratumScaledIntLineTheta) 2 (0 : ℤ)
    have hdeg : WeightedGraph.weightedDegree erratumScaledIntLineWeight 0 = 4 := by
      rw [WeightedGraph.weightedDegree_def]
      have hts : (∑' y : ℤ, erratumScaledIntLineWeight 0 y) =
          2 * WeightedGraph.weightedDegree
            (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph) 0 := by
        rw [WeightedGraph.weightedDegree_def, ← tsum_mul_left]
        rfl
      rw [hts, weightedDegree_simpleGraphWeight SimpleGraph.intLineGraph 0,
        SimpleGraph.intLineGraph_degree 0]
      norm_num
    rw [hdeg] at h0
    dsimp only [erratumScaledIntLineTheta] at h0
    linarith
  have hA_eq : laplacianSupRatio erratumScaledIntLineWeight erratumScaledIntLineTheta = 2 :=
    le_antisymm hA_le hA_ge
  have hd_le_one : (combGraphDist erratumScaledIntLineWeight erratumScaledIntLine_isGraphWeight
      erratumScaledIntLine_isInfiniteWeightedGraph.connected).dist 0 1 ≤ 1 := by
    have hadj : (WeightedGraph.supportGraph erratumScaledIntLineWeight
        erratumScaledIntLine_isGraphWeight).Adj 0 1 := by
      rw [erratumScaledIntLine_supportGraph_eq, SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub]
      exact Or.inl rfl
    exact SimpleGraph.weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) hadj
  have hrho_le :
      (normalizedCombGraphDist erratumScaledIntLineWeight erratumScaledIntLineTheta 2).dist 0 1 ≤
        (Real.sqrt 2)⁻¹ := by
    rw [normalizedCombGraphDist_dist, hA_eq]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg 2)) hd_le_one
  have hrhs : (2 / (3 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) = Real.sqrt (3 / 4) := by
    have hdiv : (2 / (3 / 2 : ℝ)) = (4 / 3 : ℝ) := by norm_num
    rw [hdiv, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    norm_num
  have hlt : (Real.sqrt 2)⁻¹ < Real.sqrt (3 / 4) := by
    rw [inv_lt_iff_one_lt_mul₀ (Real.sqrt_pos.mpr zero_lt_two), mul_comm,
      ← Real.sqrt_mul zero_le_two]
    have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

end NormalizedCombDistCounterexample

/-! ### 3. Section 6.2 (`main.tex:1049–1059, 1085–1086`): Gaussian Parametrix on Arbitrary
Lower-Bounded Metrics -/

section DiscreteMetricGaussianCounterexample

/-- Discrete metric $d_{\mathrm{disc}}(x, y) = \mathbf{1}_{x \ne y}$ on $\mathbb{Z}$, packaged as a
`LowerBoundedGraphMetric ℤ` with uniform off-diagonal lower bound $\delta = 1$
(`main.tex:986–993, 1049–1059`). -/
noncomputable def erratumDiscreteMetricZ : LowerBoundedGraphMetric ℤ where
  dist x y := by classical exact if x = y then 0 else 1
  dist_nonneg x y := by classical split_ifs <;> norm_num
  dist_self x := by classical simp
  dist_symm x y := by classical by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    classical
    by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all
  delta := 1
  delta_pos := zero_lt_one
  delta_le_of_ne x y hxy := by classical simp [hxy]

/-- **Counterexample to literal Proposition 7 (`\label{prop. Gaussian parametrix}`,
`main.tex:1049–1059, 1085–1086`)**: on $G = \mathbb{Z}$ with unit edge and vertex weights
(satisfying `(G1)` with $M = 2$, `(G2)` with $\eta = 1/2$, and `(G3')` with $N = 2$), the discrete
metric `erratumDiscreteMetricZ` satisfies $d_{\mathrm{disc}}(x, y) \ge 1$ for all $x \ne y$, yet
the dilated Gaussian $H_{d_{\mathrm{disc}}}(0, \cdot; 1) \notin L^1(\theta)$ and hence
$H_{d_{\mathrm{disc}}}$ is not a parametrix of order $k = 0$. -/
theorem erratum_gaussianParametrix_discreteMetricZ :
    ¬ IsParametrix (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
        (fun _ : ℤ ↦ 1) 0
        (gaussianParametrix (fun _ : ℤ ↦ 1) erratumDiscreteMetricZ.dist) := by
  intro hP
  have hl1 : InLpTheta (fun _ : ℤ ↦ 1) 1
      (fun y : ℤ ↦ gaussianParametrix (fun _ : ℤ ↦ 1) erratumDiscreteMetricZ.dist 0 y 1) :=
    IsParametrix.inLpTheta_right hP 0 (t := 1) zero_lt_one
  have hsumm : Summable
      (fun y : ℤ ↦ ‖gaussianParametrix (fun _ : ℤ ↦ 1) erratumDiscreteMetricZ.dist 0 y 1‖ * 1) :=
    (inLpTheta_one_iff (fun _ ↦ zero_le_one) _).mp hl1
  have htend := hsumm.tendsto_cofinite_zero
  rw [Metric.tendsto_nhds] at htend
  have hε : 0 < Real.exp (-1) / 2 := half_pos (Real.exp_pos (-1))
  have hev := htend (Real.exp (-1) / 2) hε
  rw [Filter.eventually_cofinite] at hev
  have hinf_compl :
      ({y : ℤ | ¬ dist (‖gaussianParametrix (fun _ : ℤ ↦ 1)
        erratumDiscreteMetricZ.dist 0 y 1‖ * 1) 0 < Real.exp (-1) / 2} ∪ {0})ᶜ.Nonempty := by
    rw [Set.compl_eq_univ_sdiff]
    exact (Set.infinite_univ.sdiff (hev.union (Set.finite_singleton 0))).nonempty
  obtain ⟨y, hy⟩ := hinf_compl
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or, not_not] at hy
  have hdist1 : erratumDiscreteMetricZ.dist 0 y = 1 := by
    classical
    dsimp only [erratumDiscreteMetricZ]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy.2
  have hval :
      |gaussianParametrix (fun _ : ℤ ↦ 1) erratumDiscreteMetricZ.dist 0 y 1| * 1 =
        Real.exp (-1) := by
    rw [gaussianParametrix_of_pos (fun _ : ℤ ↦ 1) erratumDiscreteMetricZ.dist 0 y zero_lt_one,
      hdist1]
    norm_num [Real.abs_exp]
  have hlt_exp := hy.1
  rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, hval, abs_of_pos (Real.exp_pos (-1))] at hlt_exp
  linarith [Real.exp_pos (-1)]

end DiscreteMetricGaussianCounterexample

/-! ### 4. Section 1.1 & Section 5 (`main.tex:202–204, 219–229, 757–767, 774`): Missing
$\theta(y)^{-1}$ Factor in Dirac Parametrix Expansions -/

section NonconstThetaDiracCounterexample

/-- Non-constant vertex weight $\theta(0) = 1$ and $\theta(x) = 2$ for $x \ne 0$ on $\mathbb{Z}$
(`main.tex:203, 222, 766, 774`). -/
def erratumNonconstTheta (x : ℤ) : ℝ :=
  if x = 0 then 1 else 2

/-- Unit edge weights on $\mathbb{Z}$ paired with `erratumNonconstTheta` form an infinite
connected weighted graph. -/
theorem erratumNonconstTheta_isInfiniteWeightedGraph :
    IsInfiniteWeightedGraph ℤ (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      erratumNonconstTheta where
  countable := inferInstance
  infinite := inferInstance
  weight_pos x := by dsimp only [erratumNonconstTheta]; split_ifs <;> norm_num
  graphWeight := isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph
  connected := intLine_isInfiniteWeightedGraph.connected

/-- `(G1)` holds with $M = 2$ for `(ℤ, simpleGraphWeight intLineGraph, erratumNonconstTheta)`. -/
theorem erratumNonconstTheta_isLaplacianBounded :
    IsLaplacianBounded (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      erratumNonconstTheta 2 where
  bound_pos := zero_lt_two
  ratio_le x := by
    rw [weightedDegree_simpleGraphWeight SimpleGraph.intLineGraph x,
      SimpleGraph.intLineGraph_degree x]
    dsimp only [erratumNonconstTheta]
    split_ifs <;> norm_num

/-- `(G2)` holds with $\eta = 1 / 2$ for `erratumNonconstTheta`. -/
theorem erratumNonconstTheta_hasVertexWeightLowerBound :
    HasVertexWeightLowerBound erratumNonconstTheta (1 / 2) where
  lower_pos := by norm_num
  lt_sInf := by
    have hrange : Set.range erratumNonconstTheta = {(1 : ℝ), 2} := by
      ext r
      simp only [Set.mem_range, erratumNonconstTheta, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl⟩; split_ifs <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    rw [hrange, csInf_pair]
    norm_num

/-- **Counterexample to literal `\eqref{eq. L of Dirac}` (`main.tex:774`) and unscaled
`\eqref{eq. HK from dirac}` / Corollary `\ref{cor. amall time asy}` (`main.tex:203, 222`)**:
on $G = \mathbb{Z}$ with unit edge weights and non-constant vertex weight $\theta(0) = 1$,
$\theta(x) = 2$ ($x \ne 0$) (satisfying `(G1)`, `(G2)`, and `(G3)`):
1. At $(x, y, t) = (0, 1, 1)$,
   $(L_{G,x} H)(0, 1; 1) = -\frac{1}{2} \ne -1 = \theta(0)^{-2}(-w_{0,1})$,
   refuting the $\theta(x)^{-2}$ prefactor in `\eqref{eq. L of Dirac}` (`main.tex:774`);
2. For any heat kernel $H_G$ on $(G, w, \theta)$ and any constant $C_0 > 0$, there exists
   $t \in (0, 1)$ where $\lvert H_G(0, 1; t) - (-t \delta_0(1))\rvert > C_0 t^2$, refuting the
   unscaled leading term in Corollary `\ref{cor. amall time asy}` (`main.tex:222`). -/
theorem erratum_diracLaplacian_and_asymptotics :
    heatOp (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph) erratumNonconstTheta
      (diracKernel erratumNonconstTheta) 0 1 1 = -(1 / 2) ∧
    (erratumNonconstTheta 0)⁻¹ ^ 2 * (-1 : ℝ) = -1 ∧
    ∀ (H_G : ℤ → ℤ → ℝ → ℝ),
      IsHeatKernel (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
        erratumNonconstTheta H_G →
      ∀ C₀ : ℝ, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        C₀ * t ^ 2 <
          |H_G 0 1 t - (-1 : ℝ) ^ (1 : ℕ) * (t ^ (1 : ℕ) / ((1 : ℕ).factorial : ℝ)) *
            diracDeltaCoeff (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
              erratumNonconstTheta 0 1| := by
  let _ := erratumNonconstTheta_isInfiniteWeightedGraph
  let _ := erratumNonconstTheta_isLaplacianBounded
  let _ := erratumNonconstTheta_hasVertexWeightLowerBound
  let _ := intLine_isCombinatorialLocallyFinite
  have hw01 : WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph 0 1 = 1 :=
    WeightedGraph.simpleGraphWeight_of_adj
      (SimpleGraph.intLineGraph_adj.mpr (by norm_num))
  have hδ01 :
      diracDeltaCoeff (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
        erratumNonconstTheta 0 1 = -1 := by
    rw [diracDeltaCoeff_of_ne (isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)
      erratumNonconstTheta (by decide), hw01]
    simp [erratumNonconstTheta]
  refine ⟨?_, ?_, fun H_G hHG C₀ ↦ ?_⟩
  · rw [heatOp_diracKernel (isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph), hδ01]
    simp [erratumNonconstTheta]
  · simp [erratumNonconstTheta]
  · have hsupp := supportGraph_simpleGraphWeight SimpleGraph.intLineGraph
    have hdist01 :
        (WeightedGraph.supportGraph (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
          (isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)).dist 0 1 = 1 := by
      have hadj :
          (WeightedGraph.supportGraph (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
            (isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph)).Adj 0 1 := by
        rw [hsupp, SimpleGraph.intLineGraph_adj]
        norm_num
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    obtain ⟨hC_spec, C₁, hC₁_bdd⟩ := dirac_small_time_asymptotics
      (w := WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
      (θ := erratumNonconstTheta) (M := 2) (x := 0) (y := 1)
      (by rw [hdist01])
    rw [hdist01] at hC_spec hC₁_bdd
    have hHG_eq : ∀ t : ℝ, 0 ≤ t →
        H_G 0 1 t = diracHeatKernel (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
          erratumNonconstTheta 0 1 t := fun t ht ↦ by
      rw [diracHeatKernel_def]
      exact heatKernel_eq_of_isHeatKernel (M := 2) hHG
        (isHeatKernel_parametrixHeatKernel (M := 2)
          (isParametrix_diracKernel (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
            (M := 2) (η := 1 / 2)))
        0 1 ht
    let D : ℝ := |C₀| + |C₁| + 1
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    let t : ℝ := min (1 / 2) (1 / (4 * D))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt_one⟩
    have hrem := hC_spec t ht_pos
    rw [diracPathSum_one, hδ01, ← hHG_eq t ht_pos.le] at hrem
    have hlead_true :
        (-1 : ℝ) ^ (1 : ℕ) * (t ^ (1 : ℕ) / ((1 : ℕ).factorial : ℝ)) *
          ((erratumNonconstTheta 1)⁻¹ * (-1 : ℝ)) = (1 / 2) * t := by
      simp [erratumNonconstTheta]
      ring
    have hlead_unscaled :
        (-1 : ℝ) ^ (1 : ℕ) * (t ^ (1 : ℕ) / ((1 : ℕ).factorial : ℝ)) *
          diracDeltaCoeff (WeightedGraph.simpleGraphWeight SimpleGraph.intLineGraph)
            erratumNonconstTheta 0 1 = t := by
      rw [hδ01]
      simp
    rw [hlead_true] at hrem
    rw [show (1 : ℕ) + 1 = 2 by rfl] at hrem
    refine ⟨t, ht_mem, ?_⟩
    rw [hlead_unscaled]
    have hrem_bd : |H_G 0 1 t - (1 / 2) * t| ≤ |C₁| * t ^ 2 := by
      calc |H_G 0 1 t - (1 / 2) * t|
          ≤ t ^ 2 * |C₁| := hrem.trans (mul_le_mul_of_nonneg_left
              ((hC₁_bdd t ht_mem).trans (le_abs_self C₁)) (sq_nonneg t))
        _ = |C₁| * t ^ 2 := mul_comm _ _
    have htri : (1 / 2) * t - |C₁| * t ^ 2 ≤ |H_G 0 1 t - t| := by
      have h1 : |t - (1 / 2) * t| ≤ |t - H_G 0 1 t| + |H_G 0 1 t - (1 / 2) * t| :=
        abs_sub_le t (H_G 0 1 t) ((1 / 2) * t)
      have h2 : |t - (1 / 2) * t| = (1 / 2) * t := by
        rw [show t - (1 / 2) * t = (1 / 2) * t by ring, abs_of_pos (by positivity)]
      rw [abs_sub_comm t (H_G 0 1 t)] at h1
      linarith
    have ht_small : D * t ≤ 1 / 4 := by
      have ht_le : t ≤ 1 / (4 * D) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at ht_le
      linarith
    have hsq_lt : (|C₀| + |C₁|) * t ^ 2 < (1 / 2) * t := by
      have h1 : (|C₀| + |C₁|) * t ≤ 1 / 4 := by
        have hltD : (|C₀| + |C₁|) * t ≤ D * t := by
          dsimp only [D]; nlinarith
        linarith
      calc (|C₀| + |C₁|) * t ^ 2 = ((|C₀| + |C₁|) * t) * t := by ring
        _ ≤ (1 / 4) * t := mul_le_mul_of_nonneg_right h1 ht_pos.le
        _ < (1 / 2) * t := by linarith
    have hC0_le : C₀ * t ^ 2 ≤ |C₀| * t ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg t)
    linarith

end NonconstThetaDiracCounterexample

end Papers.arxiv_2404_11535
