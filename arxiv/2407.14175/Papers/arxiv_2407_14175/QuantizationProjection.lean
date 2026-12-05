module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14175.MetricsContraction

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Quantization Projection, Categorical Bellman Update, and Basic Projection Error Bounds

This module formalizes the parameterized quantization projection $\Pi(\mu, \xi)$ for dynamic
distributional programming (DDP) algorithms under standard Lean axioms, together with the exact
categorical Bellman update formula, the pushforward/CDF/quantile characterization via
$\mathrm{pr}(\cdot \mid \xi)$, and the basic Wasserstein and Birnbaum–Orlicz projection error bounds
in terms of grid mesh $\delta(\xi)$ and tail functionals.

## Main declarations

- `Papers.«arxiv-2407.14175».GridParam`, `Papers.«arxiv-2407.14175».GridParam.delta`,
  `Papers.«arxiv-2407.14175».GridParam.center`, `Papers.«arxiv-2407.14175».GridParam.halfWidth`:
  interlaced quantization grid parameters $\Xi_m$ and their geometric characteristics.
- `Papers.«arxiv-2407.14175».GridParam.binWeight`, `Papers.«arxiv-2407.14175».quantProj`:
  CDF-difference bin weights and the quantization projection $\Pi(\mu, \xi)$.
- `Papers.«arxiv-2407.14175».DistributionalMDP.dboBinWeight`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.quantProj_dbo_eq`: exact categorical evaluation of
  $\Pi(\mathcal{T}_s \eta, \xi)$ via reward CDF differences.
- `Papers.«arxiv-2407.14175».GridParam.projMap`,
  `Papers.«arxiv-2407.14175».quantProj_eq_map_projMap`,
  `Papers.«arxiv-2407.14175».cdf_quantProj_apply`,
  `Papers.«arxiv-2407.14175».quantile_quantProj_apply`: step projection map
  $\mathrm{pr}(\cdot \mid \xi)$ and its pushforward, CDF, and quantile identities.
- `Papers.«arxiv-2407.14175».tailW`, `Papers.«arxiv-2407.14175».tailL`,
  `Papers.«arxiv-2407.14175».wOT_quantProj_le`, `Papers.«arxiv-2407.14175».lBeta_quantProj_le`:
  tail functionals and basic projection error bounds for $w_\beta$ ($\beta > 0$) and $\ell_\beta$
  ($\beta \ge 1$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`):
- Section 4 opening (`\label{sec:ddp-algorithms}`, `\label{eq:pi-def}`, `\label{thm:numericalddp}`,
  `\label{lemma:basic-bound}`).
- Appendix B opening (`\label{app:bounds}`, `\label{lemma:basic}` and proof of
  `\label{lemma:basic-bound}`).

## Formalization notes

None for the Section 4 opening and Appendix B basic projection lemmas.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-! ### 1. Quantization Grid Parameters $\Xi_m$ and Geometric Characteristics -/

/-- Interlaced quantization grid parameters $\xi = (x_1, \dots, x_m, y_1, \dots, y_{m-1}) \in \Xi_m$
satisfying $x_1 \le y_1 \le x_2 \le \dots \le y_{m-1} \le x_m$ (`\label{sec:ddp-algorithms}`),
indexed from `0` to `m - 1` on `Fin m` and `Fin (m - 1)`. -/
structure GridParam (m : ℕ) where
  /-- Nonemptiness of the support grid: $1 \le m$. -/
  hm : 1 ≤ m
  /-- Support locations $x_0, \dots, x_{m-1}$. -/
  x : Fin m → ℝ
  /-- Bin cutpoints $y_0, \dots, y_{m-2}$. -/
  y : Fin (m - 1) → ℝ
  /-- Lower interlacing bound $x_i \le y_i$ for $0 \le i < m - 1$. -/
  x_le_y : ∀ i : Fin (m - 1), x ⟨i.1, by omega⟩ ≤ y i
  /-- Upper interlacing bound $y_i \le x_{i+1}$ for $0 \le i < m - 1$. -/
  y_le_x : ∀ i : Fin (m - 1), y i ≤ x ⟨i.1 + 1, by omega⟩

namespace GridParam

section Geometry

variable {m : ℕ} (ξ : GridParam m)

lemma x_le_x_succ (i : Fin (m - 1)) :
    ξ.x ⟨i.1, by omega⟩ ≤ ξ.x ⟨i.1 + 1, by omega⟩ :=
  (ξ.x_le_y i).trans (ξ.y_le_x i)

/-- The support locations `ξ.x` are non-decreasing. -/
theorem x_mono : Monotone ξ.x := by
  have hnat : ∀ a d : ℕ, (h : a + d < m) → ξ.x ⟨a, by omega⟩ ≤ ξ.x ⟨a + d, h⟩ := by
    intro a d
    induction d with
    | zero => intro h; simp
    | succ d ih => intro h; exact (ih (by omega)).trans (ξ.x_le_x_succ ⟨a + d, by omega⟩)
  intro i j hij
  have heq : j = ⟨i.1 + (j.1 - i.1), by omega⟩ := Fin.ext (Nat.add_sub_of_le hij).symm
  rw [heq]
  exact hnat i.1 (j.1 - i.1) _

/-- The bin cutpoints `ξ.y` are non-decreasing. -/
theorem y_mono : Monotone ξ.y := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hle : (⟨i.1 + 1, by omega⟩ : Fin m) ≤ ⟨j.1, by omega⟩ := hlt
    exact (ξ.y_le_x i).trans ((ξ.x_mono hle).trans (ξ.x_le_y j))

/-- Maximum grid spacing $\delta(\xi) = \max_{1 \le i < m} |x_i - x_{i-1}|$, equal to `0` when
$m = 1$ (`\label{sec:ddp-algorithms}`). -/
def delta : ℝ :=
  if h : 2 ≤ m then
    (Finset.univ : Finset (Fin (m - 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun i ↦ |ξ.x ⟨i.1 + 1, by omega⟩ - ξ.x ⟨i.1, by omega⟩|
  else 0

lemma delta_def :
    ξ.delta =
      if h : 2 ≤ m then
        (Finset.univ : Finset (Fin (m - 1))).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          fun i ↦ |ξ.x ⟨i.1 + 1, by omega⟩ - ξ.x ⟨i.1, by omega⟩|
      else 0 := by unfold delta; rfl

lemma sub_one_lt (ξ : GridParam m) : m - 1 < m := Nat.sub_lt ξ.hm zero_lt_one

lemma delta_of_eq_one (h1 : m = 1) : ξ.delta = 0 := by rw [delta_def, dite_eq_right (by omega)]

/-- The mesh width `ξ.delta` is nonnegative. -/
theorem delta_nonneg : 0 ≤ ξ.delta := by
  rw [delta_def]; split_ifs with h
  · exact (abs_nonneg _).trans (Finset.le_sup'
      (f := fun i : Fin (m - 1) ↦ |ξ.x ⟨i.1 + 1, by omega⟩ - ξ.x ⟨i.1, by omega⟩|)
      (Finset.mem_univ ⟨0, by omega⟩))
  · exact le_rfl

/-- Every adjacent spacing $|x_{i+1} - x_i|$ is bounded by `ξ.delta`. -/
theorem abs_x_sub_le_delta (i : Fin (m - 1)) :
    |ξ.x ⟨i.1 + 1, by omega⟩ - ξ.x ⟨i.1, by omega⟩| ≤ ξ.delta := by
  rw [delta_def, dite_eq_left (by have := i.2; omega)]
  exact Finset.le_sup' (f := fun j : Fin (m - 1) ↦ |ξ.x ⟨j.1 + 1, by omega⟩ - ξ.x ⟨j.1, by omega⟩|)
    (Finset.mem_univ i)

lemma x_succ_sub_le_delta (i : Fin (m - 1)) :
    ξ.x ⟨i.1 + 1, by omega⟩ - ξ.x ⟨i.1, by omega⟩ ≤ ξ.delta :=
  (le_abs_self _).trans (ξ.abs_x_sub_le_delta i)

/-- Grid midpoint $z(\xi) = (x_{m-1} + x_0) / 2$ (`\label{sec:ddp-algorithms}`). -/
def center : ℝ := (ξ.x ⟨m - 1, ξ.sub_one_lt⟩ + ξ.x ⟨0, ξ.hm⟩) / 2

lemma center_def : ξ.center = (ξ.x ⟨m - 1, ξ.sub_one_lt⟩ + ξ.x ⟨0, ξ.hm⟩) / 2 := by
  unfold center; rfl

/-- Grid half-width $w(\xi) = (x_{m-1} - x_0) / 2$ (`\label{sec:ddp-algorithms}`). -/
def halfWidth : ℝ := (ξ.x ⟨m - 1, ξ.sub_one_lt⟩ - ξ.x ⟨0, ξ.hm⟩) / 2

lemma halfWidth_def : ξ.halfWidth = (ξ.x ⟨m - 1, ξ.sub_one_lt⟩ - ξ.x ⟨0, ξ.hm⟩) / 2 := by
  unfold halfWidth; rfl

/-- The grid half-width `ξ.halfWidth` is nonnegative. -/
theorem halfWidth_nonneg : 0 ≤ ξ.halfWidth := by
  rw [halfWidth_def]
  have hle : ξ.x ⟨0, ξ.hm⟩ ≤ ξ.x ⟨m - 1, ξ.sub_one_lt⟩ := ξ.x_mono (Nat.zero_le _)
  linarith

/-- Left endpoint identity $x_0 = z(\xi) - w(\xi)$. -/
theorem x_first_eq_center_sub_halfWidth : ξ.x ⟨0, ξ.hm⟩ = ξ.center - ξ.halfWidth := by
  rw [center_def, halfWidth_def]; ring

/-- Right endpoint identity $x_{m-1} = z(\xi) + w(\xi)$. -/
theorem x_last_eq_center_add_halfWidth : ξ.x ⟨m - 1, ξ.sub_one_lt⟩ = ξ.center + ξ.halfWidth := by
  rw [center_def, halfWidth_def]; ring

/-- Every support point $x_i$ lies in $[z(\xi) - w(\xi), z(\xi) + w(\xi)]$. -/
theorem x_mem_Icc (i : Fin m) :
    ξ.x i ∈ Set.Icc (ξ.center - ξ.halfWidth) (ξ.center + ξ.halfWidth) := by
  rw [← ξ.x_first_eq_center_sub_halfWidth, ← ξ.x_last_eq_center_add_halfWidth]
  exact ⟨ξ.x_mono (Nat.zero_le _), ξ.x_mono (by change i.1 ≤ m - 1; have := i.2; omega)⟩

/-! ### 2. Quantization Bin Weights and Projection $\Pi(\mu, \xi)$ -/

/-- CDF-difference weight $F(y_i) - F(y_{i-1})$ on bin `i : Fin m` under the boundary conventions
$F(y_{-1}) = 0$ and $F(y_{m-1}) = 1$ (`\label{eq:pi-def}`). -/
def cdfBinDiff (F : ℝ → ℝ) (i : Fin m) : ℝ :=
  if hm2 : 2 ≤ m then
    if i.1 = 0 then F (ξ.y ⟨0, by omega⟩)
    else if hi : i.1 < m - 1 then F (ξ.y ⟨i.1, hi⟩) - F (ξ.y ⟨i.1 - 1, by omega⟩)
    else 1 - F (ξ.y ⟨m - 2, by omega⟩)
  else 1

lemma cdfBinDiff_def (F : ℝ → ℝ) (i : Fin m) :
    ξ.cdfBinDiff F i =
      if hm2 : 2 ≤ m then
        if i.1 = 0 then F (ξ.y ⟨0, by omega⟩)
        else if hi : i.1 < m - 1 then F (ξ.y ⟨i.1, hi⟩) - F (ξ.y ⟨i.1 - 1, by omega⟩)
        else 1 - F (ξ.y ⟨m - 2, by omega⟩)
      else 1 := by unfold cdfBinDiff; rfl

lemma cdfBinDiff_of_eq_one (h1 : m = 1) (F : ℝ → ℝ) (i : Fin m) : ξ.cdfBinDiff F i = 1 := by
  rw [cdfBinDiff_def, dite_eq_right (by omega)]

lemma cdfBinDiff_zero_of_two_le (hm2 : 2 ≤ m) (F : ℝ → ℝ) :
    ξ.cdfBinDiff F ⟨0, ξ.hm⟩ = F (ξ.y ⟨0, by omega⟩) := by
  rw [cdfBinDiff_def, dite_eq_left hm2, ite_eq_left rfl]

lemma cdfBinDiff_of_pos_of_lt (hm2 : 2 ≤ m) (F : ℝ → ℝ) {i : Fin m}
    (hi0 : 0 < i.1) (hilt : i.1 < m - 1) :
    ξ.cdfBinDiff F i = F (ξ.y ⟨i.1, hilt⟩) - F (ξ.y ⟨i.1 - 1, by omega⟩) := by
  rw [cdfBinDiff_def, dite_eq_left hm2, ite_eq_right (by omega), dite_eq_left hilt]

lemma cdfBinDiff_last_of_two_le (hm2 : 2 ≤ m) (F : ℝ → ℝ) :
    ξ.cdfBinDiff F ⟨m - 1, ξ.sub_one_lt⟩ = 1 - F (ξ.y ⟨m - 2, by omega⟩) := by
  rw [cdfBinDiff_def, dite_eq_left hm2, ite_eq_right (by dsimp; omega),
    dite_eq_right (by dsimp; omega)]

lemma cdfBinDiff_nonneg {F : ℝ → ℝ} (hmono : Monotone F)
    (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) (i : Fin m) :
    0 ≤ ξ.cdfBinDiff F i := by
  rw [cdfBinDiff_def]; split_ifs with hm2 hi0 hilt
  · exact h0 _
  · exact sub_nonneg.mpr (hmono (ξ.y_mono (by change i.1 - 1 ≤ i.1; omega)))
  · linarith [h1 (ξ.y ⟨m - 2, by omega⟩)]
  · exact zero_le_one

/-- Telescoping partial sum of `cdfBinDiff`: for $r < m - 1$, summing `cdfBinDiff F` from `0` to
`r` yields `F (ξ.y r)`. -/
lemma sum_cdfBinDiff_le {r : ℕ} (hr : r < m - 1) (F : ℝ → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ r), ξ.cdfBinDiff F i) =
      F (ξ.y ⟨r, hr⟩) := by
  have hm2 : 2 ≤ m := by omega
  induction r with
  | zero =>
    have hset : Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ 0) = {⟨0, ξ.hm⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hset, Finset.sum_singleton, ξ.cdfBinDiff_zero_of_two_le hm2]
  | succ k ih =>
    have hpart : Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ k + 1) =
        insert (⟨k + 1, by omega⟩ : Fin m) (Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : (⟨k + 1, by omega⟩ : Fin m) ∉
        Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ k) := by simp
    rw [hpart, Finset.sum_insert hnotmem, ih (by omega),
      ξ.cdfBinDiff_of_pos_of_lt hm2 F (by dsimp; omega) hr]
    have hidx1 : (⟨(⟨k + 1, by omega⟩ : Fin m).1, hr⟩ : Fin (m - 1)) = ⟨k + 1, hr⟩ := rfl
    have hidx2 : (⟨(⟨k + 1, by omega⟩ : Fin m).1 - 1, by omega⟩ : Fin (m - 1)) =
        ⟨k, by omega⟩ := Fin.ext (by dsimp)
    rw [hidx1, hidx2]; ring

lemma sum_cdfBinDiff (F : ℝ → ℝ) : ∑ i : Fin m, ξ.cdfBinDiff F i = 1 := by
  rcases (by have := ξ.hm; omega : m = 1 ∨ 2 ≤ m) with h1 | hm2
  · subst h1; simp [ξ.cdfBinDiff_of_eq_one rfl]
  · have huniv : (Finset.univ : Finset (Fin m)) =
        insert (⟨m - 1, ξ.sub_one_lt⟩ : Fin m)
          (Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ m - 2)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
        true_iff]
      have := j.2; omega
    have hnotmem : (⟨m - 1, ξ.sub_one_lt⟩ : Fin m) ∉
        Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ m - 2) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [huniv, Finset.sum_insert hnotmem, ξ.sum_cdfBinDiff_le (by omega) F,
      ξ.cdfBinDiff_last_of_two_le hm2 F]
    ring

lemma cdfBinDiff_finset_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∑ k ∈ s, w k = 1) (F : ι → ℝ → ℝ) (i : Fin m) :
    ξ.cdfBinDiff (fun t ↦ ∑ k ∈ s, w k * F k t) i =
      ∑ k ∈ s, w k * ξ.cdfBinDiff (F k) i := by
  simp only [cdfBinDiff_def]
  split_ifs with hm2 hi0 hilt
  · rfl
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · have h1 : (1 : ℝ) - ∑ k ∈ s, w k * F k (ξ.y ⟨m - 2, by omega⟩) =
        (∑ k ∈ s, w k) - ∑ k ∈ s, w k * F k (ξ.y ⟨m - 2, by omega⟩) := by
      rw [hw]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · simp [hw]

/-- Quantization bin weight $F_\mu(y_i) - F_\mu(y_{i-1})$ of $\mu$ on bin `i : Fin m`, with
$F_\mu(y_{-1}) = 0$ and $F_\mu(y_{m-1}) = 1$ (`\label{eq:pi-def}`). -/
def binWeight (μ : ProbabilityMeasure ℝ) (i : Fin m) : ℝ :=
  ξ.cdfBinDiff (cdf (μ : Measure ℝ)) i

lemma binWeight_def (μ : ProbabilityMeasure ℝ) (i : Fin m) :
    ξ.binWeight μ i = ξ.cdfBinDiff (cdf (μ : Measure ℝ)) i := by
  unfold binWeight
  rfl

/-- Every quantization bin weight is nonnegative. -/
theorem binWeight_nonneg (μ : ProbabilityMeasure ℝ) (i : Fin m) :
    0 ≤ ξ.binWeight μ i := by
  rw [binWeight_def]
  exact ξ.cdfBinDiff_nonneg (monotone_cdf _) (cdf_nonneg _) (cdf_le_one _) i

/-- The quantization bin weights sum to `1`. -/
@[simp]
theorem sum_binWeight (μ : ProbabilityMeasure ℝ) :
    ∑ i : Fin m, ξ.binWeight μ i = 1 := by
  simp_rw [binWeight_def]
  exact ξ.sum_cdfBinDiff _

end Geometry

end GridParam

/-- Quantization projection $\Pi(\mu, \xi) = \sum_{i=1}^m (F_\mu(y_i) - F_\mu(y_{i-1}))\delta_{x_i}$
on `ProbabilityMeasure ℝ` (`\label{eq:pi-def}`). -/
def quantProj {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m) : ProbabilityMeasure ℝ :=
  mixProb (ξ.binWeight μ) (ξ.binWeight_nonneg μ) (ξ.sum_binWeight μ)
    (fun i ↦ diracProb (ξ.x i))

lemma quantProj_def {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m) :
    quantProj μ ξ =
      mixProb (ξ.binWeight μ) (ξ.binWeight_nonneg μ) (ξ.sum_binWeight μ)
        (fun i ↦ diracProb (ξ.x i)) := by
  unfold quantProj
  rfl

@[simp]
lemma coe_quantProj {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m) :
    (quantProj μ ξ : Measure ℝ) =
      ∑ i : Fin m, ENNReal.ofReal (ξ.binWeight μ i) • Measure.dirac (ξ.x i) := by
  rw [quantProj_def, coe_mixProb]
  simp_rw [coe_diracProb]

/-- Every distribution $\Pi(\mu, \xi)$ is supported on $[z(\xi) - w(\xi), z(\xi) + w(\xi)]$. -/
theorem ae_quantProj_mem_Icc {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m) :
    ∀ᵐ t ∂(quantProj μ ξ : Measure ℝ),
      t ∈ Set.Icc (ξ.center - ξ.halfWidth) (ξ.center + ξ.halfWidth) := by
  rw [ae_iff, coe_quantProj]
  simp only [sum_apply, smul_apply, smul_eq_mul, Finset.sum_eq_zero_iff, Finset.mem_univ,
    true_implies, mul_eq_zero]
  intro i
  right
  change (Measure.dirac (ξ.x i)) (Set.Icc (ξ.center - ξ.halfWidth) (ξ.center + ξ.halfWidth))ᶜ = 0
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  exact Set.indicator_of_notMem (not_not.mpr (ξ.x_mem_Icc i)) _

/-! ### 3. Categorical Bellman Projection Formula (`\label{thm:numericalddp}`) -/

private lemma integral_finset_sum_smul_dirac {ι : Type*} (s : Finset ι)
    (q : ι → ℝ) (hq_nn : ∀ j ∈ s, 0 ≤ q j) (z : ι → ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (hbdd : ∀ u, ‖f u‖ ≤ 1) :
    (∫ u : ℝ, f u ∂(∑ j ∈ s, ENNReal.ofReal (q j) • Measure.dirac (z j))) =
      ∑ j ∈ s, q j * f (z j) := by
  classical
  have hint_one : ∀ j : ι,
      Integrable f (ENNReal.ofReal (q j) • Measure.dirac (z j)) := by
    intro j
    have : IsFiniteMeasure (ENNReal.ofReal (q j) • Measure.dirac (z j)) := by
      refine ⟨?_⟩
      simp [smul_apply, smul_eq_mul]
    exact Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall hbdd)
  have hint_sum : ∀ t : Finset ι,
      Integrable f (∑ j ∈ t, ENNReal.ofReal (q j) • Measure.dirac (z j)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (hint_one a).add_measure ih
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hq_t : ∀ j ∈ t, 0 ≤ q j := fun j hj ↦ hq_nn j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hint_one a) (hint_sum t), ih hq_t,
      integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
      ENNReal.toReal_ofReal (hq_nn a (Finset.mem_insert_self a t)), smul_eq_mul]

namespace DistributionalMDP

section NumericalDDP

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Output weight $o_i$ of $\Pi(\mathcal{T}_s \eta, \xi)$ at grid index `i` when each
$\eta_{\bar{s}}$ is an $m'$-particle categorical mixture
$\sum_{j=1}^{m'} q_{\bar{s} j} \delta_{z_{\bar{s} j}}$ (`\label{thm:numericalddp}`):
$$o_i = \sum_{(a, \bar{s}) \in \mathcal{A} \times \mathcal{S}} \sum_{j=1}^{m'}
  \pi(a \mid s) p(\bar{s} \mid s, a) q_{\bar{s} j}
  [F_{sa\bar{s}}(y_i - \gamma z_{\bar{s} j}) - F_{sa\bar{s}}(y_{i-1} - \gamma z_{\bar{s} j})].$$ -/
def dboBinWeight {m m' : ℕ} (ξ : GridParam m) (q : S → Fin m' → ℝ) (z : S → Fin m' → ℝ)
    (s : S) (i : Fin m) : ℝ :=
  ∑ a : A, ∑ s' : S, ∑ j : Fin m',
    mdp.transitionWeight s a s' * q s' j *
      ξ.cdfBinDiff (fun y ↦ mdp.rewardCdf s a s' (y - mdp.γ * z s' j)) i

lemma dboBinWeight_def {m m' : ℕ} (ξ : GridParam m) (q : S → Fin m' → ℝ) (z : S → Fin m' → ℝ)
    (s : S) (i : Fin m) :
    mdp.dboBinWeight ξ q z s i =
      ∑ a : A, ∑ s' : S, ∑ j : Fin m',
        mdp.transitionWeight s a s' * q s' j *
          ξ.cdfBinDiff (fun y ↦ mdp.rewardCdf s a s' (y - mdp.γ * z s' j)) i := by
  unfold dboBinWeight
  rfl

lemma dboBinWeight_nonneg {m m' : ℕ} (ξ : GridParam m) {q : S → Fin m' → ℝ}
    (hq_nn : ∀ s' j, 0 ≤ q s' j) (z : S → Fin m' → ℝ) (s : S) (i : Fin m) :
    0 ≤ mdp.dboBinWeight ξ q z s i := by
  rw [dboBinWeight_def]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun s' _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  refine mul_nonneg (mul_nonneg (mdp.transitionWeight_nonneg s a s') (hq_nn s' j)) ?_
  refine ξ.cdfBinDiff_nonneg ?_ ?_ ?_ i
  · intro u v huv
    dsimp only
    rw [mdp.rewardCdf_apply, mdp.rewardCdf_apply]
    exact monotone_cdf _ (by linarith)
  · intro u
    rw [mdp.rewardCdf_apply]
    exact cdf_nonneg _ _
  · intro u
    rw [mdp.rewardCdf_apply]
    exact cdf_le_one _ _

lemma sum_dboBinWeight {m m' : ℕ} (ξ : GridParam m) {q : S → Fin m' → ℝ}
    (hq_sum : ∀ s', ∑ j : Fin m', q s' j = 1) (z : S → Fin m' → ℝ) (s : S) :
    ∑ i : Fin m, mdp.dboBinWeight ξ q z s i = 1 := by
  simp_rw [dboBinWeight_def]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  have hinner : ∀ a s' j,
      (∑ i : Fin m, mdp.transitionWeight s a s' * q s' j *
          ξ.cdfBinDiff (fun y ↦ mdp.rewardCdf s a s' (y - mdp.γ * z s' j)) i) =
        mdp.transitionWeight s a s' * q s' j := by
    intro a s' j
    rw [← Finset.mul_sum, ξ.sum_cdfBinDiff, mul_one]
  simp_rw [hinner, ← Finset.mul_sum, hq_sum, mul_one, mdp.sum_transitionWeight]

/-- Bin-weight identity for $\Pi(\mathcal{T}_s \eta, \xi)$ on categorical inputs
(`\label{thm:numericalddp}`). -/
theorem binWeight_dbo_eq {m m' : ℕ} (ξ : GridParam m)
    (q : S → Fin m' → ℝ) (hq_nn : ∀ s' j, 0 ≤ q s' j) (hq_sum : ∀ s', ∑ j : Fin m', q s' j = 1)
    (z : S → Fin m' → ℝ) (η : S → ProbabilityMeasure ℝ)
    (hη : ∀ s', η s' = mixProb (q s') (hq_nn s') (hq_sum s') (fun j ↦ diracProb (z s' j)))
    (s : S) (i : Fin m) :
    ξ.binWeight (mdp.dbo η s) i = mdp.dboBinWeight ξ q z s i := by
  have hcdf_eq : (cdf (mdp.dbo η s : Measure ℝ) : ℝ → ℝ) =
      fun y ↦ ∑ p : A × S × Fin m',
        (mdp.transitionWeight s p.1 p.2.1 * q p.2.1 p.2.2) *
          mdp.rewardCdf s p.1 p.2.1 (y - mdp.γ * z p.2.1 p.2.2) := by
    ext y
    rw [mdp.cdf_dbo_eq_integral, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hmeas : Measurable (fun u : ℝ ↦ mdp.rewardCdf s a s' (y - mdp.γ * u)) := by
      simp_rw [mdp.rewardCdf_apply]
      exact (monotone_cdf _).measurable.comp
        (measurable_const.sub (measurable_const.mul measurable_id))
    have hbdd : ∀ u : ℝ, ‖mdp.rewardCdf s a s' (y - mdp.γ * u)‖ ≤ 1 := by
      intro u
      rw [mdp.rewardCdf_apply, Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
    have hη_meas : (η s' : Measure ℝ) =
        ∑ j ∈ (Finset.univ : Finset (Fin m')),
          ENNReal.ofReal (q s' j) • Measure.dirac (z s' j) := by
      rw [hη s', coe_mixProb]
      simp_rw [coe_diracProb]
    rw [hη_meas,
      integral_finset_sum_smul_dirac Finset.univ (q s') (fun j _ ↦ hq_nn s' j) (z s') hmeas hbdd,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hw_sum : ∑ p : A × S × Fin m', mdp.transitionWeight s p.1 p.2.1 * q p.2.1 p.2.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, hq_sum, mul_one, mdp.sum_transitionWeight]
  rw [GridParam.binWeight_def, hcdf_eq,
    ξ.cdfBinDiff_finset_sum Finset.univ _ hw_sum, dboBinWeight_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Exact categorical evaluation of $\Pi(\mathcal{T}_s \eta, \xi)$ (`\label{thm:numericalddp}`):
when each $\eta_{\bar{s}} = \sum_{j=1}^{m'} q_{\bar{s} j} \delta_{z_{\bar{s} j}}$,
$\Pi(\mathcal{T}_s \eta, \xi) = \sum_{i=1}^m o_i \delta_{x_i}$ with weights `mdp.dboBinWeight`
determined by $m' \cdot m$ evaluations of the reward CDFs $F_{sa\bar{s}}$. -/
theorem quantProj_dbo_eq {m m' : ℕ} (ξ : GridParam m)
    (q : S → Fin m' → ℝ) (hq_nn : ∀ s' j, 0 ≤ q s' j) (hq_sum : ∀ s', ∑ j : Fin m', q s' j = 1)
    (z : S → Fin m' → ℝ) (η : S → ProbabilityMeasure ℝ)
    (hη : ∀ s', η s' = mixProb (q s') (hq_nn s') (hq_sum s') (fun j ↦ diracProb (z s' j)))
    (s : S) :
    quantProj (mdp.dbo η s) ξ =
      mixProb (mdp.dboBinWeight ξ q z s) (mdp.dboBinWeight_nonneg ξ hq_nn z s)
        (mdp.sum_dboBinWeight ξ hq_sum z s) (fun i ↦ diracProb (ξ.x i)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_quantProj, coe_mixProb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mdp.binWeight_dbo_eq ξ q hq_nn hq_sum z η hη s i, coe_diracProb]

end NumericalDDP

end DistributionalMDP

/-! ### 4. Step Projection Map $\mathrm{pr}(\cdot \mid \xi)$ and Pushforward/CDF/Quantile Lemmas -/

namespace GridParam

section ProjMap

variable {m : ℕ} (ξ : GridParam m)

/-- Number of cutpoints `ξ.y j` strictly below `t`, taking values in `{0, ..., m - 1}`. -/
def projIndex (t : ℝ) : Fin m :=
  ⟨(Finset.univ.filter (fun j : Fin (m - 1) ↦ ξ.y j < t)).card, by
    have hle : (Finset.univ.filter (fun j : Fin (m - 1) ↦ ξ.y j < t)).card ≤ m - 1 := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (m - 1)))
        (fun j ↦ ξ.y j < t)
    have := ξ.hm
    omega⟩

lemma projIndex_def (t : ℝ) :
    (ξ.projIndex t).1 = (Finset.univ.filter (fun j : Fin (m - 1) ↦ ξ.y j < t)).card := by
  unfold projIndex
  rfl

/-- Quantization step projection $\mathrm{pr}(t \mid \xi) \in \{x_0, \dots, x_{m-1}\}$ mapping
$(y_{i-1}, y_i]$ to $x_i$ with $y_{-1} = -\infty$ and $y_{m-1} = +\infty$
(`\label{app:bounds}`). -/
def projMap (t : ℝ) : ℝ :=
  ξ.x (ξ.projIndex t)

lemma projMap_def (t : ℝ) :
    ξ.projMap t = ξ.x (ξ.projIndex t) := by
  unfold projMap
  rfl

/-- Cutoff characterization of `ξ.projIndex`: `r < (ξ.projIndex t).1` iff `ξ.y r < t`. -/
lemma lt_projIndex_iff (r : Fin (m - 1)) (t : ℝ) :
    r.1 < (ξ.projIndex t).1 ↔ ξ.y r < t := by
  rw [projIndex_def]
  constructor
  · intro hcard
    by_contra hle
    have hnotlt : ∀ j : Fin (m - 1), ξ.y j < t → j.1 < r.1 := fun j hjt ↦ by
      by_contra hjge
      linarith [not_lt.mp hle, ξ.y_mono (Nat.le_of_not_lt hjge)]
    have hsub : (Finset.univ.filter (fun j : Fin (m - 1) ↦ ξ.y j < t)).card ≤
        (Finset.range r.1).card :=
      Finset.card_le_card_of_injOn (fun j ↦ j.1)
        (fun j hj ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
          (hnotlt j (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2)))
        (fun _ _ _ _ h ↦ Fin.ext h)
    rw [Finset.card_range] at hsub
    omega
  · intro hlt
    have hbij : (Finset.range (r.1 + 1)).card =
        (Finset.univ.filter (fun j : Fin (m - 1) ↦ j.1 < r.1 + 1)).card :=
      Finset.card_bij (fun k hk ↦ ⟨k, by rw [Finset.mem_range] at hk; have := r.2; omega⟩)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun j hj ↦ ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
    have hsub : (Finset.univ.filter (fun j : Fin (m - 1) ↦ j.1 < r.1 + 1)).card ≤
        (Finset.univ.filter (fun j : Fin (m - 1) ↦ ξ.y j < t)).card :=
      Finset.card_le_card fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, (ξ.y_mono (Nat.le_of_lt_succ hj.2)).trans_lt hlt⟩
    have hle := hbij.trans_le hsub
    rw [Finset.card_range] at hle
    omega

lemma projIndex_le_iff (r : Fin (m - 1)) (t : ℝ) :
    (ξ.projIndex t).1 ≤ r.1 ↔ t ≤ ξ.y r := by
  rw [← not_lt, ξ.lt_projIndex_iff, not_lt]

lemma projMap_of_eq_one (h1 : m = 1) (t : ℝ) :
    ξ.projMap t = ξ.x ⟨0, ξ.hm⟩ := by
  rw [projMap_def]
  congr 1
  ext
  have := (ξ.projIndex t).2
  dsimp
  omega

lemma projMap_of_le_y_zero (hm2 : 2 ≤ m) {t : ℝ} (ht : t ≤ ξ.y ⟨0, by omega⟩) :
    ξ.projMap t = ξ.x ⟨0, ξ.hm⟩ := by
  rw [projMap_def]
  have h0 := (ξ.projIndex_le_iff ⟨0, by omega⟩ t).mpr ht
  exact congrArg ξ.x (Fin.ext (by dsimp at h0 ⊢; omega))

lemma projMap_of_mem_Ioc {i : Fin (m - 1)} (hi : i.1 + 1 < m - 1) {t : ℝ}
    (ht1 : ξ.y i < t) (ht2 : t ≤ ξ.y ⟨i.1 + 1, hi⟩) :
    ξ.projMap t = ξ.x ⟨i.1 + 1, by omega⟩ := by
  rw [projMap_def]
  have h1 := (ξ.lt_projIndex_iff i t).mpr ht1
  have h2 := (ξ.projIndex_le_iff ⟨i.1 + 1, hi⟩ t).mpr ht2
  exact congrArg ξ.x (Fin.ext (by dsimp at h2 ⊢; omega))

lemma projMap_of_y_last_lt (hm2 : 2 ≤ m) {t : ℝ} (ht : ξ.y ⟨m - 2, by omega⟩ < t) :
    ξ.projMap t = ξ.x ⟨m - 1, ξ.sub_one_lt⟩ := by
  rw [projMap_def]
  have h1 := (ξ.lt_projIndex_iff ⟨m - 2, by omega⟩ t).mpr ht
  have h2 := (ξ.projIndex t).2
  exact congrArg ξ.x (Fin.ext (by dsimp at h1 ⊢; omega))

/-- `ξ.projMap` is non-decreasing. -/
theorem monotone_projMap : Monotone ξ.projMap := by
  intro t₁ t₂ ht
  rw [projMap_def, projMap_def]
  refine ξ.x_mono ?_
  change (ξ.projIndex t₁).1 ≤ (ξ.projIndex t₂).1
  rw [projIndex_def, projIndex_def]
  exact Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans_le ht⟩

/-- `ξ.projMap` is Borel-measurable. -/
theorem measurable_projMap : Measurable ξ.projMap :=
  ξ.monotone_projMap.measurable

lemma projMap_mem_Icc (t : ℝ) :
    ξ.projMap t ∈ Set.Icc (ξ.center - ξ.halfWidth) (ξ.center + ξ.halfWidth) := by
  rw [projMap_def]
  exact ξ.x_mem_Icc _

lemma projMap_eq_x_first_of_le {t : ℝ} (ht : t ≤ ξ.x ⟨0, ξ.hm⟩) :
    ξ.projMap t = ξ.x ⟨0, ξ.hm⟩ := by
  rcases (by have := ξ.hm; omega : m = 1 ∨ 2 ≤ m) with h1 | hm2
  · exact ξ.projMap_of_eq_one h1 t
  · exact ξ.projMap_of_le_y_zero hm2 (ht.trans (ξ.x_le_y ⟨0, by omega⟩))

lemma projMap_eq_x_last_of_lt {t : ℝ} (ht : ξ.x ⟨m - 1, ξ.sub_one_lt⟩ < t) :
    ξ.projMap t = ξ.x ⟨m - 1, ξ.sub_one_lt⟩ := by
  rcases (by have := ξ.hm; omega : m = 1 ∨ 2 ≤ m) with h1 | hm2
  · rw [ξ.projMap_of_eq_one h1 t]
    exact congrArg ξ.x (Fin.ext (by dsimp; omega))
  · have hidx : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, ξ.sub_one_lt⟩ :=
      Fin.ext (by dsimp; omega)
    have hyle : ξ.y ⟨m - 2, by omega⟩ ≤ ξ.x ⟨m - 1, ξ.sub_one_lt⟩ := by
      simpa [hidx] using ξ.y_le_x ⟨m - 2, by omega⟩
    exact ξ.projMap_of_y_last_lt hm2 (hyle.trans_lt ht)

/-- On $[x_0, x_{m-1}]$, $|\mathrm{pr}(t \mid \xi) - t| \le \delta(\xi)$. -/
theorem abs_projMap_sub_le_delta {t : ℝ}
    (ht : t ∈ Set.Icc (ξ.x ⟨0, ξ.hm⟩) (ξ.x ⟨m - 1, ξ.sub_one_lt⟩)) :
    |ξ.projMap t - t| ≤ ξ.delta := by
  rw [projMap_def]
  set k := ξ.projIndex t
  have hk_bound : k.1 < m := k.2
  rcases lt_or_ge t (ξ.x k) with hlt | hge
  · have hkpos : 0 < k.1 := by
      by_contra hk0
      have hk_eq : k = ⟨0, ξ.hm⟩ := Fin.ext (by dsimp; omega)
      have hx0 : ξ.x k = ξ.x ⟨0, ξ.hm⟩ := congrArg ξ.x hk_eq
      linarith [ht.1]
    have hy : ξ.y ⟨k.1 - 1, by omega⟩ < t :=
      (ξ.lt_projIndex_iff ⟨k.1 - 1, by omega⟩ t).mp (by dsimp; omega)
    have hx_le : ξ.x ⟨k.1 - 1, by omega⟩ ≤ ξ.y ⟨k.1 - 1, by omega⟩ :=
      ξ.x_le_y ⟨k.1 - 1, by omega⟩
    have hstep := ξ.x_succ_sub_le_delta ⟨k.1 - 1, by omega⟩
    have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
    have hkeq' : (⟨(⟨k.1 - 1, by omega⟩ : Fin (m - 1)).1 + 1, by omega⟩ : Fin m) = k := hkeq
    rw [hkeq'] at hstep
    rw [abs_of_pos (sub_pos.mpr hlt)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
    by_cases hk_last : k.1 = m - 1
    · have hk_eq : k = ⟨m - 1, ξ.sub_one_lt⟩ := Fin.ext hk_last
      have hxk : ξ.x k = ξ.x ⟨m - 1, ξ.sub_one_lt⟩ := congrArg ξ.x hk_eq
      linarith [ht.2, ξ.delta_nonneg]
    · have hklt : k.1 < m - 1 := by omega
      have hy : t ≤ ξ.y ⟨k.1, hklt⟩ :=
        (ξ.projIndex_le_iff ⟨k.1, hklt⟩ t).mp le_rfl
      have hyx : ξ.y ⟨k.1, hklt⟩ ≤ ξ.x ⟨k.1 + 1, by omega⟩ := ξ.y_le_x ⟨k.1, hklt⟩
      have hstep := ξ.x_succ_sub_le_delta ⟨k.1, hklt⟩
      have hkeq : ξ.x ⟨(⟨k.1, hklt⟩ : Fin (m - 1)).1, by omega⟩ = ξ.x k := rfl
      linarith

/-- On $[x_0, x_{m-1}]$, $|\mathrm{pr}(t \mid \xi) - t| \le 2 \delta(\xi)$
(`\label{lemma:basic-bound}` proof). -/
theorem abs_projMap_sub_le_two_mul_delta {t : ℝ}
    (ht : t ∈ Set.Icc (ξ.x ⟨0, ξ.hm⟩) (ξ.x ⟨m - 1, ξ.sub_one_lt⟩)) :
    |ξ.projMap t - t| ≤ 2 * ξ.delta :=
  (ξ.abs_projMap_sub_le_delta ht).trans (by linarith [ξ.delta_nonneg])

/-- Below $x_0$, $0 \le \mathrm{pr}(t \mid \xi) - t \le x_0 - t$. -/
theorem projMap_sub_le_of_lt_x_first {t : ℝ} (ht : t < ξ.x ⟨0, ξ.hm⟩) :
    0 ≤ ξ.projMap t - t ∧ ξ.projMap t - t ≤ ξ.x ⟨0, ξ.hm⟩ - t := by
  rw [ξ.projMap_eq_x_first_of_le ht.le]
  exact ⟨by linarith, le_rfl⟩

/-- Above $x_{m-1}$, $0 \le t - \mathrm{pr}(t \mid \xi) \le t - x_{m-1}$. -/
theorem sub_projMap_le_of_x_last_lt {t : ℝ} (ht : ξ.x ⟨m - 1, ξ.sub_one_lt⟩ < t) :
    0 ≤ t - ξ.projMap t ∧ t - ξ.projMap t ≤ t - ξ.x ⟨m - 1, ξ.sub_one_lt⟩ := by
  rw [ξ.projMap_eq_x_last_of_lt ht]
  exact ⟨by linarith, le_rfl⟩

/-- Partition interval $(y_{i-1}, y_i]$ associated with bin `i : Fin m` under $y_{-1} = -\infty$
and $y_{m-1} = +\infty$. -/
private def binSet (i : Fin m) : Set ℝ :=
  if hm2 : 2 ≤ m then
    if i.1 = 0 then Set.Iic (ξ.y ⟨0, by omega⟩)
    else if hi : i.1 < m - 1 then Set.Ioc (ξ.y ⟨i.1 - 1, by omega⟩) (ξ.y ⟨i.1, hi⟩)
    else Set.Ioi (ξ.y ⟨m - 2, by omega⟩)
  else Set.univ

private lemma measurableSet_binSet (i : Fin m) : MeasurableSet (ξ.binSet i) := by
  unfold binSet
  split_ifs
  · exact measurableSet_Iic
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi
  · exact MeasurableSet.univ

private lemma binSet_upper {i : Fin m} (hm2 : 2 ≤ m) (hi : i.1 < m - 1)
    {t : ℝ} (ht : t ∈ ξ.binSet i) :
    t ≤ ξ.y ⟨i.1, hi⟩ := by
  unfold binSet at ht
  rw [dite_eq_left hm2] at ht
  split_ifs at ht with hi0
  · have hidx : (⟨0, by omega⟩ : Fin (m - 1)) = ⟨i.1, hi⟩ := Fin.ext hi0.symm
    rwa [hidx] at ht
  · exact ht.2

private lemma binSet_lower {j : Fin m} (hm2 : 2 ≤ m) (hj0 : 0 < j.1)
    {t : ℝ} (ht : t ∈ ξ.binSet j) :
    ξ.y ⟨j.1 - 1, by have := j.2; omega⟩ < t := by
  unfold binSet at ht
  rw [dite_eq_left hm2, ite_eq_right (by omega)] at ht
  split_ifs at ht with hjlt
  · exact ht.1
  · have hidx : (⟨m - 2, by omega⟩ : Fin (m - 1)) = ⟨j.1 - 1, by have := j.2; omega⟩ :=
      Fin.ext (by have := j.2; dsimp; omega)
    rwa [hidx] at ht

private lemma pairwise_disjoint_binSet :
    Pairwise fun i j : Fin m ↦ Disjoint (ξ.binSet i) (ξ.binSet j) := by
  have hwlog : ∀ {i j : Fin m}, i < j → Disjoint (ξ.binSet i) (ξ.binSet j) := by
    intro i j hij
    have hm2 : 2 ≤ m := by have := j.2; omega
    rw [Set.disjoint_left]
    intro t hti htj
    have hilt : i.1 < m - 1 := by have := j.2; change i.1 < j.1 at hij; omega
    have hj0 : 0 < j.1 := by change i.1 < j.1 at hij; omega
    have hup := ξ.binSet_upper hm2 hilt hti
    have hlo := ξ.binSet_lower hm2 hj0 htj
    have hmono : ξ.y ⟨i.1, hilt⟩ ≤ ξ.y ⟨j.1 - 1, by have := j.2; omega⟩ := by
      refine ξ.y_mono ?_
      change i.1 ≤ j.1 - 1
      change i.1 < j.1 at hij
      omega
    linarith
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hwlog hlt
  · exact (hij rfl).elim
  · exact (hwlog hgt).symm

private lemma mem_binSet_projIndex (t : ℝ) : t ∈ ξ.binSet (ξ.projIndex t) := by
  unfold binSet
  split_ifs with hm2 hk0 hklt
  · exact (ξ.projIndex_le_iff ⟨0, by omega⟩ t).mp (by omega)
  · exact ⟨(ξ.lt_projIndex_iff ⟨(ξ.projIndex t).1 - 1, by omega⟩ t).mp (by dsimp; omega),
      (ξ.projIndex_le_iff ⟨(ξ.projIndex t).1, hklt⟩ t).mp le_rfl⟩
  · have hklast : (ξ.projIndex t).1 = m - 1 := by
      have := (ξ.projIndex t).2
      omega
    exact (ξ.lt_projIndex_iff ⟨m - 2, by omega⟩ t).mp (by dsimp; omega)
  · exact Set.mem_univ t

private lemma projMap_eq_of_mem_binSet {i : Fin m} {t : ℝ} (ht : t ∈ ξ.binSet i) :
    ξ.projMap t = ξ.x i := by
  have hi_eq : i = ξ.projIndex t := by
    by_contra hne
    exact Set.disjoint_left.mp (ξ.pairwise_disjoint_binSet hne) ht (ξ.mem_binSet_projIndex t)
  rw [hi_eq, projMap_def]

private lemma measure_binSet_eq (μ : ProbabilityMeasure ℝ) (i : Fin m) :
    (μ : Measure ℝ) (ξ.binSet i) = ENNReal.ofReal (ξ.binWeight μ i) := by
  rw [binWeight_def, cdfBinDiff_def]
  unfold binSet
  split_ifs with hm2 hi0 hilt
  · rw [cdf_eq_real, ofReal_measureReal]
  · rw [← Measure.measureReal_Ioc_eq_cdf_sub (μ : Measure ℝ)
      (ξ.y_mono (by change i.1 - 1 ≤ i.1; omega)), ofReal_measureReal]
  · rw [← Measure.measureReal_Ioi_eq_one_sub_cdf (μ : Measure ℝ), ofReal_measureReal]
  · simp

end ProjMap

end GridParam

/-- Pushforward characterization $\Pi(\mu, \xi) = \mathrm{pr}^\#(\mu \mid \xi)$
(`\label{lemma:basic}`(a)). -/
theorem quantProj_eq_map_projMap {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m) :
    (quantProj μ ξ : Measure ℝ) = (μ : Measure ℝ).map ξ.projMap := by
  ext S hS
  rw [Measure.map_apply ξ.measurable_projMap hS, coe_quantProj]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hpre : ξ.projMap ⁻¹' S =
      ⋃ i : Fin m, {t ∈ ξ.binSet i | ξ.x i ∈ S} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_sep_iff]
    constructor
    · intro ht
      refine ⟨ξ.projIndex t, ξ.mem_binSet_projIndex t, ?_⟩
      rwa [← ξ.projMap_def]
    · rintro ⟨i, hti, hxi⟩
      rwa [ξ.projMap_eq_of_mem_binSet hti]
  have hdisj : Pairwise fun i j : Fin m ↦
      Disjoint {t ∈ ξ.binSet i | ξ.x i ∈ S} {t ∈ ξ.binSet j | ξ.x j ∈ S} :=
    fun i j hij ↦ (ξ.pairwise_disjoint_binSet hij).mono
      (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hmeas : ∀ i : Fin m, MeasurableSet {t ∈ ξ.binSet i | ξ.x i ∈ S} := by
    intro i
    by_cases hx : ξ.x i ∈ S
    · simpa [hx] using ξ.measurableSet_binSet i
    · simp [hx]
  rw [hpre, measure_iUnion hdisj hmeas, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ hS]
  by_cases hx : ξ.x i ∈ S
  · simp [hx, ξ.measure_binSet_eq μ i]
  · simp [hx]

lemma cdf_quantProj_of_lt_x_first {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m)
    {t : ℝ} (ht : t < ξ.x ⟨0, ξ.hm⟩) :
    cdf (quantProj μ ξ : Measure ℝ) t = 0 := by
  rw [quantProj_eq_map_projMap, Measure.cdf_map (μ : Measure ℝ) ξ.projMap
    ξ.measurable_projMap.aemeasurable]
  have hempty : ξ.projMap ⁻¹' Set.Iic t = ∅ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact ht.trans_le (by rw [ξ.projMap_def]; exact ξ.x_mono (Nat.zero_le _))
  simp [hempty]

lemma cdf_quantProj_of_x_last_le {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m)
    {t : ℝ} (ht : ξ.x ⟨m - 1, ξ.sub_one_lt⟩ ≤ t) :
    cdf (quantProj μ ξ : Measure ℝ) t = 1 := by
  rw [quantProj_eq_map_projMap, Measure.cdf_map (μ : Measure ℝ) ξ.projMap
    ξ.measurable_projMap.aemeasurable]
  have huniv : ξ.projMap ⁻¹' Set.Iic t = Set.univ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    refine (?_ : ξ.projMap u ≤ ξ.x ⟨m - 1, ξ.sub_one_lt⟩).trans ht
    rw [ξ.projMap_def]
    refine ξ.x_mono ?_
    change (ξ.projIndex u).1 ≤ m - 1
    have := (ξ.projIndex u).2
    omega
  simp [huniv]

lemma cdf_quantProj_of_mem_Ico {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m)
    (i : Fin (m - 1)) {t : ℝ}
    (ht : t ∈ Set.Ico (ξ.x ⟨i.1, by have := i.2; omega⟩)
      (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩)) :
    cdf (quantProj μ ξ : Measure ℝ) t = cdf (μ : Measure ℝ) (ξ.y i) := by
  rw [quantProj_eq_map_projMap, Measure.cdf_map (μ : Measure ℝ) ξ.projMap
    ξ.measurable_projMap.aemeasurable, cdf_eq_real]
  have hpre : ξ.projMap ⁻¹' Set.Iic t = Set.Iic (ξ.y i) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor
    · intro hle
      by_contra hgt
      have hidx : i.1 < (ξ.projIndex u).1 :=
        (ξ.lt_projIndex_iff i u).mpr (not_le.mp hgt)
      have hxle : ξ.x ⟨i.1 + 1, by have := i.2; omega⟩ ≤ ξ.projMap u := by
        rw [ξ.projMap_def]
        exact ξ.x_mono (Nat.succ_le_of_lt hidx)
      linarith [ht.2]
    · intro hle
      have hidx : (ξ.projIndex u).1 ≤ i.1 := (ξ.projIndex_le_iff i u).mpr hle
      have hxle : ξ.projMap u ≤ ξ.x ⟨i.1, by have := i.2; omega⟩ := by
        rw [ξ.projMap_def]
        exact ξ.x_mono hidx
      exact hxle.trans ht.1
  rw [hpre]

private lemma exists_mem_Ico_x {m : ℕ} (ξ : GridParam m) {t : ℝ}
    (ht0 : ξ.x ⟨0, ξ.hm⟩ ≤ t) (ht1 : t < ξ.x ⟨m - 1, ξ.sub_one_lt⟩) :
    ∃ i : Fin (m - 1),
      t ∈ Set.Ico (ξ.x ⟨i.1, by have := i.2; omega⟩) (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ ξ.x j ≤ t)
  have hSne : S.Nonempty := ⟨⟨0, ξ.hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩⟩
  let r : Fin m := S.max' hSne
  have hxr_le : ξ.x r ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hr_lt : r.1 < m - 1 := by
    by_contra hge
    have hr_eq : r = ⟨m - 1, ξ.sub_one_lt⟩ := Fin.ext (by change r.1 = m - 1; have := r.2; omega)
    linarith [hr_eq ▸ hxr_le]
  refine ⟨⟨r.1, hr_lt⟩, hxr_le, ?_⟩
  by_contra hge_succ
  have hle_r : (⟨r.1 + 1, by omega⟩ : Fin m) ≤ r := Finset.le_max' S _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge_succ⟩)
  change r.1 + 1 ≤ r.1 at hle_r
  omega

private lemma disjoint_Ico_x {m : ℕ} (ξ : GridParam m) {i j : Fin (m - 1)} (hij : i ≠ j) :
    Disjoint
      (Set.Ico (ξ.x ⟨i.1, by have := i.2; omega⟩) (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩))
      (Set.Ico (ξ.x ⟨j.1, by have := j.2; omega⟩) (ξ.x ⟨j.1 + 1, by have := j.2; omega⟩)) := by
  rw [Set.disjoint_left]
  intro t hti htj
  rcases lt_trichotomy i j with hlt | hjeq | hgt
  · linarith [hti.2, htj.1, ξ.x_mono (show (⟨i.1 + 1, by have := i.2; omega⟩ : Fin m) ≤
      ⟨j.1, by have := j.2; omega⟩ by change i.1 + 1 ≤ j.1; change i.1 < j.1 at hlt; omega)]
  · exact hij hjeq
  · linarith [htj.2, hti.1, ξ.x_mono (show (⟨j.1 + 1, by have := j.2; omega⟩ : Fin m) ≤
      ⟨i.1, by have := i.2; omega⟩ by change j.1 + 1 ≤ i.1; change j.1 < i.1 at hgt; omega)]

/-- Explicit step-function formula for $F_{\Pi(\mu, \xi)}(t)$ (`\label{lemma:basic}`(b)):
$$F_{\Pi(\mu, \xi)}(t) = \sum_{i=1}^{m-1} F_\mu(y_i) \mathbf{1}_{[x_i, x_{i+1})}(t)
  + \mathbf{1}_{[x_m, \infty)}(t)$$
(noting that the $i = 0$ term on $(-\infty, x_1)$ carries weight $F_\mu(-\infty) = 0$). -/
theorem cdf_quantProj_apply {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m) (t : ℝ) :
    cdf (quantProj μ ξ : Measure ℝ) t =
      (∑ i : Fin (m - 1),
        (Set.Ico (ξ.x ⟨i.1, by have := i.2; omega⟩)
          (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩)).indicator
          (fun _ ↦ cdf (μ : Measure ℝ) (ξ.y i)) t) +
        (Set.Ici (ξ.x ⟨m - 1, ξ.sub_one_lt⟩)).indicator (fun _ ↦ (1 : ℝ)) t := by
  rcases lt_or_ge t (ξ.x ⟨0, ξ.hm⟩) with hlt | hge0
  · rw [cdf_quantProj_of_lt_x_first μ ξ hlt]
    have hsum0 : (∑ i : Fin (m - 1),
        (Set.Ico (ξ.x ⟨i.1, by have := i.2; omega⟩)
          (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩)).indicator
          (fun _ ↦ cdf (μ : Measure ℝ) (ξ.y i)) t) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun h ↦ by
        have h0le : ξ.x ⟨0, ξ.hm⟩ ≤ ξ.x ⟨i.1, by have := i.2; omega⟩ := ξ.x_mono (Nat.zero_le _)
        linarith [h.1]) _
    have hlast0 : (Set.Ici (ξ.x ⟨m - 1, ξ.sub_one_lt⟩)).indicator (fun _ ↦ (1 : ℝ)) t = 0 :=
      Set.indicator_of_notMem (fun h ↦ by
        have h0le : ξ.x ⟨0, ξ.hm⟩ ≤ ξ.x ⟨m - 1, ξ.sub_one_lt⟩ := ξ.x_mono (Nat.zero_le _)
        linarith [Set.mem_Ici.mp h]) _
    rw [hsum0, hlast0, add_zero]
  · rcases le_or_gt (ξ.x ⟨m - 1, ξ.sub_one_lt⟩) t with hlast | hlt_last
    · rw [cdf_quantProj_of_x_last_le μ ξ hlast]
      have hsum0 : (∑ i : Fin (m - 1),
          (Set.Ico (ξ.x ⟨i.1, by have := i.2; omega⟩)
            (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩)).indicator
            (fun _ ↦ cdf (μ : Measure ℝ) (ξ.y i)) t) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun h ↦ by
          have hle : ξ.x ⟨i.1 + 1, by have := i.2; omega⟩ ≤ ξ.x ⟨m - 1, ξ.sub_one_lt⟩ :=
            ξ.x_mono (by change i.1 + 1 ≤ m - 1; have := i.2; omega)
          linarith [h.2]) _
      rw [hsum0, zero_add, Set.indicator_of_mem (Set.mem_Ici.mpr hlast)]
    · obtain ⟨i₀, ht_Ico⟩ := exists_mem_Ico_x ξ hge0 hlt_last
      rw [Set.indicator_of_notMem (not_le.mpr hlt_last), add_zero,
        cdf_quantProj_of_mem_Ico μ ξ i₀ ht_Ico, Finset.sum_eq_single i₀]
      · rw [Set.indicator_of_mem ht_Ico]
      · exact fun j _ hjne ↦ Set.indicator_of_notMem
          (fun hj ↦ Set.disjoint_left.mp (disjoint_Ico_x ξ hjne) hj ht_Ico) _
      · exact fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim

/-- Quantile pushforward identity $F_{\Pi(\mu, \xi)}^{-1}(u) = \mathrm{pr}(F_\mu^{-1}(u) \mid \xi)$
for every $u \in (0, 1)$ (`\label{lemma:basic}`(c)). -/
theorem quantile_quantProj_apply {m : ℕ} (μ : ProbabilityMeasure ℝ) (ξ : GridParam m)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (quantProj μ ξ : Measure ℝ).quantile u = ξ.projMap ((μ : Measure ℝ).quantile u) := by
  set q := (μ : Measure ℝ).quantile u
  apply le_antisymm
  · rw [Measure.quantile_le_iff _ hu0 hu1, quantProj_eq_map_projMap,
      Measure.cdf_map (μ : Measure ℝ) ξ.projMap ξ.measurable_projMap.aemeasurable]
    have hsub : Set.Iic q ⊆ ξ.projMap ⁻¹' Set.Iic (ξ.projMap q) :=
      fun t ht ↦ ξ.monotone_projMap ht
    exact ((μ : Measure ℝ).le_cdf_quantile hu1).trans
      ((cdf_eq_real (μ : Measure ℝ) q).trans_le (measureReal_mono hsub))
  · refine le_of_forall_lt fun z hz ↦ ?_
    rw [Measure.lt_quantile_iff _ hu0 hu1, quantProj_eq_map_projMap,
      Measure.cdf_map (μ : Measure ℝ) ξ.projMap ξ.measurable_projMap.aemeasurable]
    set k := ξ.projIndex q
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, ξ.hm⟩ := Fin.ext hk0
      have hproj_q : ξ.projMap q = ξ.x ⟨0, ξ.hm⟩ := by
        rw [ξ.projMap_def]
        exact congrArg ξ.x hk_eq
      have hempty : ξ.projMap ⁻¹' Set.Iic z = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        have hx0 : ξ.x ⟨0, ξ.hm⟩ ≤ ξ.projMap t := by
          rw [ξ.projMap_def]
          exact ξ.x_mono (Nat.zero_le _)
        linarith
      simpa [hempty] using hu0
    · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      let j₀ : Fin (m - 1) := ⟨k.1 - 1, by have := k.2; omega⟩
      have hy_lt : ξ.y j₀ < q :=
        (ξ.lt_projIndex_iff j₀ q).mp (by dsimp [j₀]; omega)
      have hsub : ξ.projMap ⁻¹' Set.Iic z ⊆ Set.Iic (ξ.y j₀) := by
        intro t ht
        rw [Set.mem_preimage, Set.mem_Iic] at ht
        rw [Set.mem_Iic]
        by_contra hgt
        have hjlt : j₀.1 < (ξ.projIndex t).1 :=
          (ξ.lt_projIndex_iff j₀ t).mpr (not_le.mp hgt)
        have hkle : k ≤ ξ.projIndex t := by
          change k.1 ≤ (ξ.projIndex t).1
          dsimp [j₀] at hjlt
          omega
        have hle_proj : ξ.projMap q ≤ ξ.projMap t := by
          rw [ξ.projMap_def, ξ.projMap_def]
          exact ξ.x_mono hkle
        linarith
      have hcdf_lt : cdf (μ : Measure ℝ) (ξ.y j₀) < u :=
        ((μ : Measure ℝ).lt_quantile_iff hu0 hu1).mp hy_lt
      exact (measureReal_mono hsub).trans_lt ((cdf_eq_real (μ : Measure ℝ) (ξ.y j₀)) ▸ hcdf_lt)

/-! ### 5. Tail Functionals and Basic Projection Error Bounds (`\label{lemma:basic-bound}`) -/

/-- Wasserstein tail functional
$\mathrm{tail}_{w_\beta}(\mu, z, w) = \int_0^\infty x^{\beta - 1}
  \mathbb{P}[|X - z| > w + x]\,dx$ (`\label{sec:ddp-algorithms}`, `\label{app:bounds}`). -/
def tailW (β : ℝ) (μ : ProbabilityMeasure ℝ) (z w : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (x ^ (β - 1)) * (μ : Measure ℝ) {t : ℝ | w + x < |t - z|}

lemma tailW_def (β : ℝ) (μ : ProbabilityMeasure ℝ) (z w : ℝ) :
    tailW β μ z w =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (x ^ (β - 1)) * (μ : Measure ℝ) {t : ℝ | w + x < |t - z|} := by
  unfold tailW
  rfl

/-- Birnbaum–Orlicz tail functional
$\mathrm{tail}_{\ell_\beta}(\mu, z, w) = \int_0^\infty
  \mathbb{P}[|X - z| > w + x]^\beta\,dx$ (`\label{sec:ddp-algorithms}`, `\label{app:bounds}`). -/
def tailL (β : ℝ) (μ : ProbabilityMeasure ℝ) (z w : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi (0 : ℝ), ((μ : Measure ℝ) {t : ℝ | w + x < |t - z|}) ^ β

lemma tailL_def (β : ℝ) (μ : ProbabilityMeasure ℝ) (z w : ℝ) :
    tailL β μ z w =
      ∫⁻ x in Set.Ioi (0 : ℝ), ((μ : Measure ℝ) {t : ℝ | w + x < |t - z|}) ^ β := by
  unfold tailL
  rfl

/-- When $\mu$ is supported on $[z - w, z + w]$, `tailW β μ z w = 0`. -/
theorem tailW_eq_zero_of_ae_mem_Icc (β : ℝ) {μ : ProbabilityMeasure ℝ} {z w : ℝ}
    (hsupp : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ Set.Icc (z - w) (z + w)) :
    tailW β μ z w = 0 := by
  rw [tailW_def]
  have hzero : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (x ^ (β - 1)) * (μ : Measure ℝ) {t : ℝ | w + x < |t - z|} = 0 := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    have hm0 : (μ : Measure ℝ) {t : ℝ | w + x < |t - z|} = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hsupp)
      intro hmem
      have habs : |t - z| ≤ w := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      linarith [Set.mem_ofPred.mp ht]
    simp [hm0]
  rw [setLIntegral_congr_fun measurableSet_Ioi hzero]
  simp

/-- When $\mu$ is supported on $[z - w, z + w]$ and $\beta > 0$, `tailL β μ z w = 0`. -/
theorem tailL_eq_zero_of_ae_mem_Icc {β : ℝ} (hβ : 0 < β) {μ : ProbabilityMeasure ℝ} {z w : ℝ}
    (hsupp : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ Set.Icc (z - w) (z + w)) :
    tailL β μ z w = 0 := by
  rw [tailL_def]
  have hzero : ∀ x ∈ Set.Ioi (0 : ℝ),
      ((μ : Measure ℝ) {t : ℝ | w + x < |t - z|}) ^ β = 0 := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    have hm0 : (μ : Measure ℝ) {t : ℝ | w + x < |t - z|} = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hsupp)
      intro hmem
      have habs : |t - z| ≤ w := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      linarith [Set.mem_ofPred.mp ht]
    simp [hm0, hβ]
  rw [setLIntegral_congr_fun measurableSet_Ioi hzero]
  simp

private lemma self_le_two_rpow {β : ℝ} (hβ : 0 < β) : β ≤ (2 : ℝ) ^ β := by
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-1 / 2)
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ (Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at h2
    linarith
  have hquad : β ≤ Real.exp (β / 2) := by
    have hsq : (1 + β / 4) ^ 2 ≤ (Real.exp (β / 4)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (β / 4)]) 2
    have hexp_sq : (Real.exp (β / 4)) ^ 2 = Real.exp (β / 2) := by
      rw [sq, ← Real.exp_add]; ring_nf
    nlinarith [sq_nonneg (1 - β / 4)]
  calc β ≤ Real.exp (β / 2) := hquad
    _ = (Real.exp (1 / 2)) ^ β := by rw [← Real.exp_mul]; ring_nf
    _ ≤ (2 : ℝ) ^ β := Real.rpow_le_rpow (Real.exp_pos _).le hexp_half hβ.le

private lemma lintegral_Iio_eq_lintegral_Ioi_sub (c : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Set.Iio c, g t) = ∫⁻ x in Set.Ioi (0 : ℝ), g (c - x) := by
  rw [← lintegral_indicator measurableSet_Iio,
    ← lintegral_sub_left_eq_self ((Set.Iio c).indicator g) c,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (Set.mem_Iio.mpr (by linarith)),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
  · rw [Set.indicator_of_notMem (not_lt.mpr (by linarith [not_lt.mp hx])),
      Set.indicator_of_notMem hx]

private lemma lintegral_Ioi_eq_lintegral_Ioi_add (c : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Set.Ioi c, g t) = ∫⁻ x in Set.Ioi (0 : ℝ), g (c + x) := by
  rw [← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self ((Set.Ioi c).indicator g) c,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith)),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
  · rw [Set.indicator_of_notMem (not_lt.mpr (by linarith [not_lt.mp hx])),
      Set.indicator_of_notMem hx]

/-- Basic Wasserstein projection error bound (`\label{lemma:basic-bound}`(a)): for every
$\beta \in (0, \infty)$,
$$w_\beta(\Pi(\mu, \xi), \mu) \le 4 \max\left\{\delta(\xi)^{\beta / (1 \vee \beta)},
  \mathrm{tail}_{w_\beta}(\mu, z(\xi), w(\xi))^{1 / (1 \vee \beta)}\right\}.$$ -/
theorem wOT_quantProj_le {m : ℕ} {β : ℝ} (hβ : 0 < β) (μ : ProbabilityMeasure ℝ)
    (ξ : GridParam m) :
    wOT β (quantProj μ ξ) μ ≤
      4 * max (ENNReal.ofReal (ξ.delta ^ (β / max 1 β)))
        (tailW β μ ξ.center ξ.halfWidth ^ (1 / max 1 β)) := by
  set x₀ := ξ.x ⟨0, ξ.hm⟩
  set x₁ := ξ.x ⟨m - 1, ξ.sub_one_lt⟩
  have hm_pos : (0 : ℝ) < max 1 β := lt_of_lt_of_le zero_lt_one (le_max_left 1 β)
  have hcoup : TauCeti.IsCoupling (TauCeti.graphPlan ξ.projMap (μ : Measure ℝ))
      (μ : Measure ℝ) (quantProj μ ξ : Measure ℝ) := by
    rw [quantProj_eq_map_projMap]
    exact TauCeti.isCoupling_graphPlan_map ξ.measurable_projMap.aemeasurable
  have hcost : wOT β (quantProj μ ξ) μ ^ max (1 : ℝ) β ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (|ξ.projMap t - t| ^ β) ∂(μ : Measure ℝ) := by
    rw [wOT_symm]
    refine (wOT_rpow_max_le_lintegral hβ hcoup).trans_eq ?_
    rw [TauCeti.lintegral_graphPlan ξ.measurable_projMap.aemeasurable (by fun_prop)]
    refine lintegral_congr fun t ↦ ?_
    rw [edist_dist, Real.dist_eq, abs_sub_comm,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ.le]
  let gL : ℝ → ℝ := fun t ↦ max 0 (x₀ - t)
  let gR : ℝ → ℝ := fun t ↦ max 0 (t - x₁)
  have hpt : ∀ t : ℝ, ENNReal.ofReal (|ξ.projMap t - t| ^ β) ≤
      ENNReal.ofReal ((2 * ξ.delta) ^ β) +
        (ENNReal.ofReal (gL t ^ β) + ENNReal.ofReal (gR t ^ β)) := by
    intro t
    rcases lt_or_ge t x₀ with hlt0 | hge0
    · have hp : ξ.projMap t - t = gL t := by
        rw [ξ.projMap_eq_x_first_of_le hlt0.le]; exact (max_eq_right (by linarith)).symm
      rw [abs_of_pos (by rw [ξ.projMap_eq_x_first_of_le hlt0.le]; linarith), hp]
      exact le_add_left le_self_add
    · rcases le_or_gt t x₁ with hle1 | hgt1
      · exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
          (ξ.abs_projMap_sub_le_two_mul_delta ⟨hge0, hle1⟩) hβ.le)).trans le_self_add
      · have hp : t - ξ.projMap t = gR t := by
          rw [ξ.projMap_eq_x_last_of_lt hgt1]; exact (max_eq_right (by linarith)).symm
        rw [abs_sub_comm, abs_of_pos (by rw [ξ.projMap_eq_x_last_of_lt hgt1]; linarith), hp]
        exact le_add_left le_add_self
  have hdecomp : (∫⁻ t : ℝ, ENNReal.ofReal (|ξ.projMap t - t| ^ β) ∂(μ : Measure ℝ)) ≤
      ENNReal.ofReal ((2 * ξ.delta) ^ β) +
        ((∫⁻ t : ℝ, ENNReal.ofReal (gL t ^ β) ∂(μ : Measure ℝ)) +
          ∫⁻ t : ℝ, ENNReal.ofReal (gR t ^ β) ∂(μ : Measure ℝ)) := by
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left measurable_const, lintegral_add_left (by fun_prop), lintegral_const,
      measure_univ, mul_one]
  have hgL_eq : (∫⁻ t : ℝ, ENNReal.ofReal (gL t ^ β) ∂(μ : Measure ℝ)) =
      ENNReal.ofReal β * ∫⁻ x in Set.Ioi (0 : ℝ),
        (μ : Measure ℝ) {t : ℝ | t < x₀ - x} * ENNReal.ofReal (x ^ (β - 1)) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul (μ : Measure ℝ)
      (.of_forall fun _ ↦ le_max_left 0 _) (by fun_prop) hβ]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    have hset : {t : ℝ | x < gL t} = {t : ℝ | t < x₀ - x} := by
      ext t; simp only [Set.mem_ofPred_eq, gL, lt_max_iff]
      exact ⟨fun h ↦ by rcases h with h0 | h1 <;> linarith, fun h ↦ Or.inr (by linarith)⟩
    rw [hset]
  have hgR_eq : (∫⁻ t : ℝ, ENNReal.ofReal (gR t ^ β) ∂(μ : Measure ℝ)) =
      ENNReal.ofReal β * ∫⁻ x in Set.Ioi (0 : ℝ),
        (μ : Measure ℝ) {t : ℝ | x₁ + x < t} * ENNReal.ofReal (x ^ (β - 1)) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul (μ : Measure ℝ)
      (.of_forall fun _ ↦ le_max_left 0 _) (by fun_prop) hβ]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    have hset : {t : ℝ | x < gR t} = {t : ℝ | x₁ + x < t} := by
      ext t; simp only [Set.mem_ofPred_eq, gR, lt_max_iff]
      exact ⟨fun h ↦ by rcases h with h0 | h1 <;> linarith, fun h ↦ Or.inr (by linarith)⟩
    rw [hset]
  have htails : (∫⁻ t : ℝ, ENNReal.ofReal (gL t ^ β) ∂(μ : Measure ℝ)) +
        (∫⁻ t : ℝ, ENNReal.ofReal (gR t ^ β) ∂(μ : Measure ℝ)) =
      ENNReal.ofReal β * tailW β μ ξ.center ξ.halfWidth := by
    rw [hgL_eq, hgR_eq, ← mul_add, tailW_def]
    congr 1
    have hm1 : Measurable (fun x : ℝ ↦
        (μ : Measure ℝ) {t : ℝ | t < x₀ - x} * ENNReal.ofReal (x ^ (β - 1))) :=
      Measurable.mul (Antitone.measurable fun a b hab ↦ measure_mono fun t ht ↦ by
        simp only [Set.mem_ofPred_eq] at ht ⊢; linarith) (by fun_prop)
    rw [← lintegral_add_left hm1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    rw [← add_mul, mul_comm]
    congr 1
    have hw_nn := ξ.halfWidth_nonneg
    have hdisj : Disjoint {t : ℝ | t < x₀ - x} {t : ℝ | x₁ + x < t} := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      simp only [Set.mem_ofPred_eq, x₀, x₁, ξ.x_first_eq_center_sub_halfWidth,
        ξ.x_last_eq_center_add_halfWidth] at ht1 ht2
      linarith
    have hunion : {t : ℝ | t < x₀ - x} ∪ {t : ℝ | x₁ + x < t} =
        {t : ℝ | ξ.halfWidth + x < |t - ξ.center|} := by
      ext t
      simp only [Set.mem_union, Set.mem_ofPred_eq, x₀, x₁, ξ.x_first_eq_center_sub_halfWidth,
        ξ.x_last_eq_center_add_halfWidth, lt_abs]
      exact ⟨by rintro (h | h); exacts [Or.inr (by linarith), Or.inl (by linarith)],
        by rintro (h | h); exacts [Or.inr (by linarith), Or.inl (by linarith)]⟩
    rw [← measure_union hdisj measurableSet_Ioi, hunion]
  let M : ℝ≥0∞ := max (ENNReal.ofReal (ξ.delta ^ β)) (tailW β μ ξ.center ξ.halfWidth)
  have hrpow_bound : wOT β (quantProj μ ξ) μ ^ max (1 : ℝ) β ≤
      ENNReal.ofReal ((2 : ℝ) ^ (β + 1)) * M := by
    refine hcost.trans (hdecomp.trans ?_)
    rw [htails, Real.mul_rpow zero_le_two ξ.delta_nonneg,
      ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    have hβ_le : ENNReal.ofReal β ≤ ENNReal.ofReal ((2 : ℝ) ^ β) :=
      ENNReal.ofReal_le_ofReal (self_le_two_rpow hβ)
    calc ENNReal.ofReal ((2 : ℝ) ^ β) * ENNReal.ofReal (ξ.delta ^ β) +
            ENNReal.ofReal β * tailW β μ ξ.center ξ.halfWidth
        ≤ ENNReal.ofReal ((2 : ℝ) ^ β) * M + ENNReal.ofReal ((2 : ℝ) ^ β) * M :=
          add_le_add (by gcongr; exact le_max_left _ _) (by gcongr; exact le_max_right _ _)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (β + 1)) * M := by
          rw [← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_mul zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm 2]
  have hexp_pos : (0 : ℝ) < 1 / max 1 β := one_div_pos.mpr hm_pos
  have hpow := ENNReal.rpow_le_rpow hrpow_bound hexp_pos.le
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hm_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hexp_pos.le] at hpow
  refine hpow.trans ?_
  have h4 : ENNReal.ofReal ((2 : ℝ) ^ (β + 1)) ^ (1 / max 1 β) ≤ 4 := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos zero_lt_two _),
      ← Real.rpow_mul zero_le_two]
    have hexp_le : (β + 1) * (1 / max 1 β) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hm_pos]
      linarith [le_max_left (1 : ℝ) β, le_max_right (1 : ℝ) β]
    calc ENNReal.ofReal ((2 : ℝ) ^ ((β + 1) * (1 / max 1 β)))
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le)
      _ = 4 := by norm_num
  have hmax_pow : M ^ (1 / max 1 β) =
      max (ENNReal.ofReal (ξ.delta ^ (β / max 1 β)))
        (tailW β μ ξ.center ξ.halfWidth ^ (1 / max 1 β)) := by
    have hmono : Monotone (fun u : ℝ≥0∞ ↦ u ^ (1 / max (1 : ℝ) β)) :=
      fun _ _ h ↦ ENNReal.rpow_le_rpow h hexp_pos.le
    rw [Monotone.map_max hmono,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ξ.delta_nonneg _) hexp_pos.le,
      ← Real.rpow_mul ξ.delta_nonneg, mul_one_div]
  rw [hmax_pow]
  gcongr

/-- Basic Birnbaum–Orlicz projection error bound (`\label{lemma:basic-bound}`(b)): for every
$\beta \in [1, \infty)$,
$$\ell_\beta(\Pi(\mu, \xi), \mu) \le 4 \max\left\{\delta(\xi)^{1 / \beta},
  \mathrm{tail}_{\ell_\beta}(\mu, z(\xi), w(\xi))^{1 / \beta}\right\}.$$ -/
theorem lBeta_quantProj_le {m : ℕ} {β : ℝ} (hβ1 : 1 ≤ β) (μ : ProbabilityMeasure ℝ)
    (ξ : GridParam m) :
    lBeta β (quantProj μ ξ) μ ≤
      4 * max (ENNReal.ofReal (ξ.delta ^ (1 / β)))
        (tailL β μ ξ.center ξ.halfWidth ^ (1 / β)) := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  set x₀ := ξ.x ⟨0, ξ.hm⟩
  set x₁ := ξ.x ⟨m - 1, ξ.sub_one_lt⟩
  let g : ℝ → ℝ≥0∞ :=
    fun t ↦ ‖cdf (μ : Measure ℝ) t - cdf (quantProj μ ξ : Measure ℝ) t‖ₑ ^ β
  have hg_meas : Measurable g :=
    (((monotone_cdf _).measurable.sub (monotone_cdf _).measurable).eNorm).pow_const β
  have hlBeta_pow : lBeta β (quantProj μ ξ) μ ^ β = ∫⁻ t : ℝ, g t := by
    rw [lBeta_symm, lBeta_of_one_le hβ1, ← ENNReal.rpow_mul, one_div_mul_cancel hβ0.ne',
      ENNReal.rpow_one]
  -- Split `ℝ = (-∞, x₀) ⊔ [x₀, x₁) ⊔ [x₁, ∞)` via indicator functions.
  have hsplit : (∫⁻ t : ℝ, g t) =
      (∫⁻ t in Set.Iio x₀, g t) + (∫⁻ t in Set.Ico x₀ x₁, g t) + ∫⁻ t in Set.Ici x₁, g t := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_indicator measurableSet_Ici,
      ← lintegral_add_left (hg_meas.indicator measurableSet_Iio),
      ← lintegral_add_left (f := fun a ↦ (Set.Iio x₀).indicator g a +
        (Set.Ico x₀ x₁).indicator g a)
        ((hg_meas.indicator measurableSet_Iio).add (hg_meas.indicator measurableSet_Ico))]
    refine lintegral_congr fun t ↦ ?_
    have hxle : x₀ ≤ x₁ := ξ.x_mono (Nat.zero_le _)
    rcases lt_or_ge t x₀ with h1 | h1
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr h1),
        Set.indicator_of_notMem (fun h ↦ by linarith [h.1]),
        Set.indicator_of_notMem (fun h ↦ by linarith [Set.mem_Ici.mp h]), add_zero, add_zero]
    · rcases lt_or_ge t x₁ with h2 | h2
      · rw [Set.indicator_of_notMem (fun h ↦ not_lt.mpr h1 (Set.mem_Iio.mp h)),
          Set.indicator_of_mem (⟨h1, h2⟩ : t ∈ Set.Ico x₀ x₁),
          Set.indicator_of_notMem (fun h ↦ not_le.mpr h2 (Set.mem_Ici.mp h)), zero_add, add_zero]
      · rw [Set.indicator_of_notMem (fun h ↦ not_lt.mpr (hxle.trans h2) (Set.mem_Iio.mp h)),
          Set.indicator_of_notMem (fun h ↦ by linarith [h.2]),
          Set.indicator_of_mem (Set.mem_Ici.mpr h2), add_zero, zero_add]
  -- Left tail: `(-∞, x₀)` is bounded by `tailL`.
  have hleft : (∫⁻ t in Set.Iio x₀, g t) ≤ tailL β μ ξ.center ξ.halfWidth := by
    have hcongr : ∀ t ∈ Set.Iio x₀, g t = ((μ : Measure ℝ) (Set.Iic t)) ^ β := by
      intro t ht
      dsimp [g]
      rw [cdf_quantProj_of_lt_x_first μ ξ ht, sub_zero, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (cdf_nonneg _ _), cdf_eq_real, ofReal_measureReal]
    rw [setLIntegral_congr_fun measurableSet_Iio hcongr,
      lintegral_Iio_eq_lintegral_Ioi_sub x₀ (fun t ↦ ((μ : Measure ℝ) (Set.Iic t)) ^ β),
      tailL_def]
    have hcount : {x : ℝ | (μ : Measure ℝ) {x₀ - x} ≠ 0}.Countable := by
      have hc := (monotone_cdf (μ : Measure ℝ)).countable_not_continuousAt
      have himg : {x : ℝ | (μ : Measure ℝ) {x₀ - x} ≠ 0} =
          (fun y : ℝ ↦ x₀ - y) '' {y : ℝ | ¬ ContinuousAt (cdf (μ : Measure ℝ)) y} := by
        ext x
        simp only [Set.mem_ofPred_eq, Measure.continuousAt_cdf_iff, Set.mem_image]
        exact ⟨fun h ↦ ⟨x₀ - x, by simpa using h, by ring⟩,
          by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
      rw [himg]
      exact hc.image _
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ((μ : Measure ℝ) (Set.Iic (x₀ - x))) ^ β ≤
          ((μ : Measure ℝ) {t : ℝ | ξ.halfWidth + x < |t - ξ.center|}) ^ β := by
      have hae_vol : ∀ᵐ x ∂(volume : Measure ℝ), (μ : Measure ℝ) {x₀ - x} = 0 :=
        ae_iff.mpr (by simpa using hcount.measure_zero (volume : Measure ℝ))
      filter_upwards [ae_restrict_of_ae hae_vol, ae_restrict_mem measurableSet_Ioi] with x hx0 hx
      rw [Set.mem_Ioi] at hx
      have hdisj_pt : Disjoint (Set.Iio (x₀ - x)) {x₀ - x} :=
        Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl _ (Set.mem_Iio.mp h)
      have hIic_eq : (μ : Measure ℝ) (Set.Iic (x₀ - x)) = (μ : Measure ℝ) (Set.Iio (x₀ - x)) := by
        rw [← Set.Iio_union_right, measure_union hdisj_pt (measurableSet_singleton _), hx0,
          add_zero]
      rw [hIic_eq]
      refine ENNReal.rpow_le_rpow (measure_mono fun t ht ↦ ?_) hβ0.le
      simp only [Set.mem_Iio, Set.mem_ofPred_eq, x₀, ξ.x_first_eq_center_sub_halfWidth] at ht ⊢
      exact lt_abs.mpr (Or.inr (by linarith))
    exact lintegral_mono_ae hae
  -- Right tail: `[x₁, ∞)` is bounded by `tailL`.
  have hright : (∫⁻ t in Set.Ici x₁, g t) ≤ tailL β μ ξ.center ξ.halfWidth := by
    rw [← setLIntegral_congr Ioi_ae_eq_Ici]
    have hcongr : ∀ t ∈ Set.Ioi x₁, g t = ((μ : Measure ℝ) (Set.Ioi t)) ^ β := by
      intro t ht
      dsimp [g]
      rw [cdf_quantProj_of_x_last_le μ ξ (Set.mem_Ioi.mp ht).le, Real.eNorm_eq_ofReal_abs,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one _ _)),
        ← Measure.measureReal_Ioi_eq_one_sub_cdf (μ : Measure ℝ), ofReal_measureReal]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_Ioi_eq_lintegral_Ioi_add x₁ (fun t ↦ ((μ : Measure ℝ) (Set.Ioi t)) ^ β),
      tailL_def]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    refine ENNReal.rpow_le_rpow (measure_mono fun t ht ↦ ?_) hβ0.le
    simp only [Set.mem_Ioi, Set.mem_ofPred_eq, x₁, ξ.x_last_eq_center_add_halfWidth] at ht ⊢
    exact lt_abs.mpr (Or.inl (by linarith))
  -- Middle compact interval `[x₀, x₁)` is bounded by `ξ.delta`.
  have hmid : (∫⁻ t in Set.Ico x₀ x₁, g t) ≤ ENNReal.ofReal ξ.delta := by
    rcases (by have := ξ.hm; omega : m = 1 ∨ 2 ≤ m) with h1 | hm2
    · have hx_eq : x₀ = x₁ := congrArg ξ.x (Fin.ext (by omega))
      simp [hx_eq]
    · let binIco : Fin (m - 1) → Set ℝ := fun i ↦
        Set.Ico (ξ.x ⟨i.1, by have := i.2; omega⟩) (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩)
      have hbiUnion : (⋃ i ∈ (Finset.univ : Finset (Fin (m - 1))), binIco i) = Set.Ico x₀ x₁ := by
        ext t
        simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_Ico, binIco]
        exact ⟨fun ⟨i, h1, h2⟩ ↦ ⟨(ξ.x_mono (Nat.zero_le _)).trans h1,
          h2.trans_le (ξ.x_mono (by change i.1 + 1 ≤ m - 1; have := i.2; omega))⟩,
          fun ⟨ht0, ht1⟩ ↦ exists_mem_Ico_x ξ ht0 ht1⟩
      have hpdisj : (↑(Finset.univ : Finset (Fin (m - 1))) : Set (Fin (m - 1))).PairwiseDisjoint
          binIco := fun i _ j _ hij ↦ disjoint_Ico_x ξ hij
      rw [← hbiUnion, lintegral_biUnion_finset hpdisj (fun _ _ ↦ measurableSet_Ico)]
      let d : Fin (m - 1) → ℝ := fun i ↦
        cdf (μ : Measure ℝ) (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩) -
          cdf (μ : Measure ℝ) (ξ.x ⟨i.1, by have := i.2; omega⟩)
      have hd_nn : ∀ i : Fin (m - 1), 0 ≤ d i := fun i ↦
        sub_nonneg.mpr (monotone_cdf _ (ξ.x_le_x_succ i))
      have hd_le_one : ∀ i : Fin (m - 1), d i ≤ 1 := fun i ↦ by
        dsimp [d]
        linarith [cdf_nonneg (μ : Measure ℝ) (ξ.x ⟨i.1, by have := i.2; omega⟩),
          cdf_le_one (μ : Measure ℝ) (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩)]
      have hbin_le : ∀ i : Fin (m - 1),
          (∫⁻ t in binIco i, g t) ≤ ENNReal.ofReal (ξ.delta * d i) := by
        intro i
        have hpt_i : ∀ t ∈ binIco i, g t ≤ ENNReal.ofReal (d i ^ β) := by
          intro t ht
          dsimp [g]
          rw [cdf_quantProj_of_mem_Ico μ ξ i ht, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ0.le]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hβ0.le)
          have h1 := monotone_cdf (μ : Measure ℝ) ht.1
          have h2 := monotone_cdf (μ : Measure ℝ) ht.2.le
          have h3 := monotone_cdf (μ : Measure ℝ) (ξ.x_le_y i)
          have h4 := monotone_cdf (μ : Measure ℝ) (ξ.y_le_x i)
          exact abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
        refine (setLIntegral_mono' measurableSet_Ico hpt_i).trans ?_
        rw [setLIntegral_const, Real.volume_Ico,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hd_nn i) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hd_pow : d i ^ β ≤ d i := by
          rcases (hd_nn i).eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow hβ0.ne']
          · exact (Real.rpow_le_rpow_of_exponent_ge hpos (hd_le_one i) hβ1).trans_eq
              (Real.rpow_one _)
        have hlen_nn : 0 ≤ ξ.x ⟨i.1 + 1, by have := i.2; omega⟩ -
            ξ.x ⟨i.1, by have := i.2; omega⟩ := sub_nonneg.mpr (ξ.x_le_x_succ i)
        calc d i ^ β * (ξ.x ⟨i.1 + 1, by have := i.2; omega⟩ -
                ξ.x ⟨i.1, by have := i.2; omega⟩)
            ≤ d i * ξ.delta :=
              mul_le_mul hd_pow (ξ.x_succ_sub_le_delta i) hlen_nn (hd_nn i)
          _ = ξ.delta * d i := mul_comm _ _
      have hsum_d : ∑ i : Fin (m - 1), d i ≤ 1 := by
        let f : ℕ → ℝ := fun k ↦
          if hk : k < m then cdf (μ : Measure ℝ) (ξ.x ⟨k, hk⟩) else 0
        have heq_sum : (∑ i : Fin (m - 1), d i) =
            ∑ i : Fin (m - 1), (f (i.1 + 1) - f i.1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : i.1 + 1 < m := by have := i.2; omega
          have h2 : i.1 < m := by have := i.2; omega
          simp [f, h1, h2, d]
        have hm0 : 0 < m := ξ.hm
        rw [heq_sum, Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1) - f k) (m - 1),
          Finset.sum_range_sub]
        dsimp only [f]
        rw [dite_eq_left ξ.sub_one_lt, dite_eq_left hm0]
        linarith [cdf_nonneg (μ : Measure ℝ) x₀,
          cdf_le_one (μ : Measure ℝ) (ξ.x ⟨m - 1, ξ.sub_one_lt⟩)]
      calc ∑ i : Fin (m - 1), ∫⁻ t in binIco i, g t
          ≤ ∑ i : Fin (m - 1), ENNReal.ofReal (ξ.delta * d i) :=
            Finset.sum_le_sum fun i _ ↦ hbin_le i
        _ = ENNReal.ofReal (ξ.delta * ∑ i : Fin (m - 1), d i) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg ξ.delta_nonneg (hd_nn i)),
              Finset.mul_sum]
        _ ≤ ENNReal.ofReal ξ.delta :=
            ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ξ.delta_nonneg hsum_d)
  -- Combine the three pieces and take the `1 / β`-th power.
  let M : ℝ≥0∞ := max (ENNReal.ofReal ξ.delta) (tailL β μ ξ.center ξ.halfWidth)
  have htot : lBeta β (quantProj μ ξ) μ ^ β ≤ 4 * M := by
    rw [hlBeta_pow, hsplit]
    calc (∫⁻ t in Set.Iio x₀, g t) + (∫⁻ t in Set.Ico x₀ x₁, g t) + ∫⁻ t in Set.Ici x₁, g t
        ≤ tailL β μ ξ.center ξ.halfWidth + ENNReal.ofReal ξ.delta +
            tailL β μ ξ.center ξ.halfWidth :=
          add_le_add (add_le_add hleft hmid) hright
      _ ≤ M + M + M := add_le_add (add_le_add (le_max_right _ _) (le_max_left _ _))
          (le_max_right _ _)
      _ ≤ 4 * M := by
          have h3 : M + M + M = 3 * M := by ring
          rw [h3]
          gcongr
          norm_num
  have hexp_pos : 0 < 1 / β := one_div_pos.mpr hβ0
  have hpow := ENNReal.rpow_le_rpow htot hexp_pos.le
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hβ0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hexp_pos.le] at hpow
  refine hpow.trans ?_
  have h4 : (4 : ℝ≥0∞) ^ (1 / β) ≤ 4 := by
    have hexp_le : 1 / β ≤ 1 := div_le_one_of_le₀ hβ1 hβ0.le
    exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 4) hexp_le).trans_eq
      (ENNReal.rpow_one 4)
  have hmax_pow : M ^ (1 / β) =
      max (ENNReal.ofReal (ξ.delta ^ (1 / β)))
        (tailL β μ ξ.center ξ.halfWidth ^ (1 / β)) := by
    have hmono : Monotone (fun u : ℝ≥0∞ ↦ u ^ (1 / β)) :=
      fun _ _ h ↦ ENNReal.rpow_le_rpow h hexp_pos.le
    rw [Monotone.map_max hmono, ENNReal.ofReal_rpow_of_nonneg ξ.delta_nonneg hexp_pos.le]
  rw [hmax_pow]
  gcongr

end Papers.arxiv_2407_14175
