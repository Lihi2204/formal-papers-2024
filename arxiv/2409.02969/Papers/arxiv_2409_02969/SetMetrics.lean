module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Zhang, Liang Zhao,
Yingying Yu, Xi Lin, Yifan Chen, Han Zhao, and Qingfu Zhang, "LibMOON: A
Gradient-based MultiObjective OptimizatioN Library in PyTorch",
arXiv:2409.02969 (v1), https://arxiv.org/abs/2409.02969. Original paper
copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2409_02969/README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Set-Level Multi-Objective Performance Metrics in LibMOON (Items 1–5)

This module formalizes the first five set-level evaluation metrics from Section 3.1 ("Supported
metrics", lines 214–216) and Appendix A.3 ("Metrics", Group 1 items 1–5,
Equations 12–13, and Table 9 `\label{tab:metrics}`, lines 742–768) of `arXiv:2409.02969v1`
(*LibMOON: A Gradient-based MultiObjective OptimizatioN Library in PyTorch*):

1. **Hypervolume (`hvMetric`, lines 748–751)**: paper-aligned set identity `dominatedRegion_id_eq`
   matching $\{y \mid \exists y' \in \mathbb{S},\ y' \preceq y \preceq r\}$ to
   `Multiobjective.dominatedRegion`, Pareto-front invariance `dominatedRegion_id_paretoFinset` and
   `hypervolume_id_paretoFinset`, and the paper-indexed wrapper `hvMetric`.
2. **Point-to-set distance (`minSetDist`), Inverted Generational Distance (`igdMetric`,
   lines 752–754), and Fill Distance (`fdMetric`, Eq. 12, lines 755–758)**: nonnegativity,
   attained minimum and maximum witnesses, subset antitonicity in the approximation set `S`,
   vanishing characterizations (`minSetDist_eq_zero_iff`, `igdMetric_eq_zero_iff`,
   `fdMetric_eq_zero_iff`), and the sharp two-sided cardinality comparison
   `fdMetric_div_card_le_igdMetric` and `igdMetric_le_fdMetric_div_sqrt_card`.
3. **Minimal Pairwise Distance (`lminMetric`, lines 760–764) and Smooth Minimal Distance
   (`softMinDist`, `slminMetric`, Eq. 13, lines 765–768)**: strictly ordered off-diagonal index
   pairs `offDiagPairs`, pairwise distance lower bounds, attained minimum pair witness,
   injectivity characterization `lminMetric_pos_iff`, exact scaling relation
   `slminMetric_eq_softMinDist_div`, two-sided log-sum-exp sandwich inequalities
   `softMinDist_le_lminMetric` and `lminMetric_sub_log_card_div_le_softMinDist`, and translation
   invariance.

## Main declarations

- `Papers.arxiv_2409_02969.dominatedRegion_id_eq`,
  `Papers.arxiv_2409_02969.hypervolume_id_paretoFinset`,
  `Papers.arxiv_2409_02969.hvMetric`.
- `Papers.arxiv_2409_02969.minSetDist`, `Papers.arxiv_2409_02969.minSetDist_eq_zero_iff`,
  `Papers.arxiv_2409_02969.igdMetric`, `Papers.arxiv_2409_02969.igdMetric_anti_right`,
  `Papers.arxiv_2409_02969.igdMetric_eq_zero_iff`, `Papers.arxiv_2409_02969.fdMetric`,
  `Papers.arxiv_2409_02969.fdMetric_anti_right`, `Papers.arxiv_2409_02969.fdMetric_eq_zero_iff`,
  `Papers.arxiv_2409_02969.fdMetric_div_card_le_igdMetric`,
  `Papers.arxiv_2409_02969.igdMetric_le_fdMetric_div_sqrt_card`.
- `Papers.arxiv_2409_02969.offDiagPairs`, `Papers.arxiv_2409_02969.lminMetric`,
  `Papers.arxiv_2409_02969.lminMetric_pos_iff`, `Papers.arxiv_2409_02969.softMinDist`,
  `Papers.arxiv_2409_02969.slminMetric`,
  `Papers.arxiv_2409_02969.slminMetric_eq_softMinDist_div`,
  `Papers.arxiv_2409_02969.softMinDist_le_lminMetric`,
  `Papers.arxiv_2409_02969.lminMetric_sub_log_card_div_le_softMinDist`.

## Source correspondence

Anchored to `main.tex`:
- Section 3.1 (`\paragraph{Supported metrics.}`, lines 214–216) and Table 9 (`\label{tab:metrics}`,
  lines 796–816): overview of the ten supported metrics (note that line 215 repeats `(5)` twice in
  the inline numbering).
- Appendix A.3 (`\label{sec:metrics}`, Group 1 item 1, lines 748–751): `dominatedRegion_id_eq`,
  `dominatedRegion_id_paretoFinset`, `hypervolume_id_paretoFinset`, `hvMetric`.
- Appendix A.3 (`\label{sec:metrics}`, Group 1 item 2, lines 752–754): `minSetDist`, `igdMetric`,
  `igdMetric_anti_right`, `igdMetric_eq_zero_iff`.
- Appendix A.3 (`\label{sec:metrics}`, Group 1 item 3, Eq. 12, lines 755–758): `fdMetric`,
  `fdMetric_anti_right`, `fdMetric_eq_zero_iff`, `fdMetric_div_card_le_igdMetric`,
  `igdMetric_le_fdMetric_div_sqrt_card` (formalizing displayed Eq. 12, where the inner minimum runs
  over $\mathbf{y} \in \mathbb{S}$).
- Appendix A.3 (`\label{sec:metrics}`, Group 1 item 4, lines 760–764): `offDiagPairs`,
  `lminMetric`, `lminMetric_le_dist_of_lt`, `lminMetric_le_dist_of_ne`,
  `exists_lt_dist_eq_lminMetric`, `lminMetric_pos_iff`, `lminMetric_add_const`.
- Appendix A.3 (`\label{sec:metrics}`, Group 1 item 5, Eq. 13, lines 765–768): `softMinDist`,
  `slminMetric`, `slminMetric_eq_softMinDist_div`, `softMinDist_le_lminMetric`,
  `lminMetric_sub_log_card_div_le_softMinDist`, `softMinDist_add_const`, `slminMetric_add_const`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2409_02969

open Multiobjective

/-! ### Group 1, Item 1: Hypervolume (`hvMetric`, Appendix A.3, lines 748–751) -/

section HypervolumeMetric

variable {ι : Type*}

/-- The set `{y : ι → ℝ | ∃ y' ∈ S, y' ≤ y ∧ y ≤ r}` in Appendix A.3, Group 1, item 1 (line 750)
coincides with `Multiobjective.dominatedRegion S r`. -/
theorem dominatedRegion_id_eq (S : Finset (ι → ℝ)) (r : ι → ℝ) :
    {y : ι → ℝ | ∃ y' ∈ S, y' ≤ y ∧ y ≤ r} = dominatedRegion S r := by
  ext y
  simp only [Set.mem_ofPred_eq, mem_dominatedRegion_iff]

/-- Pruning dominated objective vectors from `S` via `paretoFinset S id` preserves
`dominatedRegion`. -/
theorem dominatedRegion_id_paretoFinset (S : Finset (ι → ℝ)) (r : ι → ℝ) :
    dominatedRegion (paretoFinset S id) r = dominatedRegion S r :=
  Set.Subset.antisymm (dominatedRegion_mono_subset (paretoFinset_subset S id) r)
    (dominatedRegion_subset_of_forall_exists_le
      (fun _ hy ↦ exists_mem_paretoFinset_le (J := id) hy) r)

/-- For a finite set of objective vectors `S : Finset (ι → ℝ)`, the hypervolume indicator depends
only on the non-dominated Pareto subset `paretoFinset S id`. -/
theorem hypervolume_id_paretoFinset [Fintype ι] (S : Finset (ι → ℝ)) (r : ι → ℝ) :
    hypervolume (paretoFinset S id) r = hypervolume S r :=
  le_antisymm (hypervolume_mono_subset (paretoFinset_subset S id) r)
    (hypervolume_le_of_forall_exists_le
      (fun _ hy ↦ exists_mem_paretoFinset_le (J := id) hy) r)

/-- Hypervolume metric $\mathrm{HV}_r(S)$ (Appendix A.3, Group 1, item 1, line 750) for a finite
objective set `S : Finset (ι → ℝ)` with respect to a reference point `r : ι → ℝ`. -/
noncomputable def hvMetric [Fintype ι] (r : ι → ℝ) (S : Finset (ι → ℝ)) : ℝ :=
  hypervolume S r

/-- Definitional equality for `hvMetric`. -/
theorem hvMetric_def [Fintype ι] (r : ι → ℝ) (S : Finset (ι → ℝ)) :
    hvMetric r S = hypervolume S r := by rfl

/-- Evaluation lemma for `hvMetric`. -/
@[simp, grind =]
theorem hvMetric_apply [Fintype ι] (r : ι → ℝ) (S : Finset (ι → ℝ)) :
    hvMetric r S = hypervolume S r := by rfl

/-- `hvMetric r S` is nonnegative. -/
theorem hvMetric_nonneg [Fintype ι] (r : ι → ℝ) (S : Finset (ι → ℝ)) :
    0 ≤ hvMetric r S :=
  hypervolume_nonneg S r

/-- `hvMetric r` depends only on the Pareto-optimal subset `paretoFinset S id`. -/
theorem hvMetric_paretoFinset [Fintype ι] (r : ι → ℝ) (S : Finset (ι → ℝ)) :
    hvMetric r (paretoFinset S id) = hvMetric r S :=
  hypervolume_id_paretoFinset S r

end HypervolumeMetric

/-! ### Group 1, Items 2–3: Inverted Generational Distance and Fill Distance -/

section ReferenceSetMetrics

variable {E : Type*}

section PseudoMetricSpace

variable [PseudoMetricSpace E]

/-- Minimum distance $\min_{y \in S} \rho(z, y)$ from a point `z : E` to a finite set
`S : Finset E` (returning `0` when `S` is empty). -/
noncomputable def minSetDist (z : E) (S : Finset E) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun y ↦ dist z y) else 0

/-- Definitional equality for `minSetDist`. -/
theorem minSetDist_def (z : E) (S : Finset E) :
    minSetDist z S = if h : S.Nonempty then S.inf' h (fun y ↦ dist z y) else 0 := by rfl

/-- When `S` is nonempty, `minSetDist z S` is the finite infimum `S.inf' h (fun y ↦ dist z y)`. -/
theorem minSetDist_of_nonempty {z : E} {S : Finset E} (h : S.Nonempty) :
    minSetDist z S = S.inf' h (fun y ↦ dist z y) := by
  simp [minSetDist_def, h]

/-- The minimum distance to the empty finset is `0`. -/
@[simp]
theorem minSetDist_empty (z : E) : minSetDist z (∅ : Finset E) = 0 := by
  simp [minSetDist_def]

/-- The minimum distance to a singleton `{y}` is `dist z y`. -/
@[simp]
theorem minSetDist_singleton (z y : E) : minSetDist z ({y} : Finset E) = dist z y := by
  rw [minSetDist_of_nonempty (Finset.singleton_nonempty y), Finset.inf'_singleton]

/-- `minSetDist z S` is always nonnegative. -/
theorem minSetDist_nonneg (z : E) (S : Finset E) : 0 ≤ minSetDist z S := by
  by_cases h : S.Nonempty
  · rw [minSetDist_of_nonempty h]
    exact Finset.le_inf' h _ fun y _ ↦ dist_nonneg
  · simp [minSetDist_def, h]

/-- For every `y ∈ S`, `minSetDist z S ≤ dist z y`. -/
theorem minSetDist_le_dist {z y : E} {S : Finset E} (hy : y ∈ S) :
    minSetDist z S ≤ dist z y := by
  rw [minSetDist_of_nonempty ⟨y, hy⟩]
  exact Finset.inf'_le (fun w ↦ dist z w) hy

/-- Lower-bound characterization of `minSetDist z S` for nonempty `S`. -/
theorem le_minSetDist_iff {z : E} {S : Finset E} {c : ℝ} (hS : S.Nonempty) :
    c ≤ minSetDist z S ↔ ∀ y ∈ S, c ≤ dist z y := by
  rw [minSetDist_of_nonempty hS, Finset.le_inf'_iff]

/-- Every nonempty finite set `S` contains a point achieving `minSetDist z S`. -/
theorem exists_mem_dist_eq_minSetDist {z : E} {S : Finset E} (hS : S.Nonempty) :
    ∃ y ∈ S, dist z y = minSetDist z S := by
  rw [minSetDist_of_nonempty hS]
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' hS (fun w ↦ dist z w)
  exact ⟨y, hy, heq.symm⟩

/-- Antitonicity of `minSetDist` in the target set: enlarging a nonempty finite set `S₁ ⊆ S₂`
can only decrease `minSetDist`. -/
theorem minSetDist_anti {z : E} {S₁ S₂ : Finset E} (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) :
    minSetDist z S₂ ≤ minSetDist z S₁ := by
  obtain ⟨y, hy, heq⟩ := exists_mem_dist_eq_minSetDist (z := z) hS₁
  rw [← heq]
  exact minSetDist_le_dist (hsub hy)

/-- If `z ∈ S`, then `minSetDist z S = 0`. -/
theorem minSetDist_self_of_mem {z : E} {S : Finset E} (hz : z ∈ S) :
    minSetDist z S = 0 :=
  le_antisymm ((minSetDist_le_dist hz).trans_eq (dist_self z)) (minSetDist_nonneg z S)

/-- Inverted Generational Distance $\mathrm{IGD}(Z, S)$ (Appendix A.3, Group 1, item 2,
lines 752–754) for a finite reference set `Z : Finset E` and finite approximation set
`S : Finset E`:
$$\mathrm{IGD}(Z, S) = \frac{1}{|Z|} \left(\sum_{z \in Z}
  \min_{y \in S} \rho(z, y)^2\right)^{1/2}.$$ -/
noncomputable def igdMetric (Z S : Finset E) : ℝ :=
  (1 / (Z.card : ℝ)) * Real.sqrt (∑ z ∈ Z, minSetDist z S ^ 2)

/-- Definitional equality for `igdMetric`. -/
theorem igdMetric_def (Z S : Finset E) :
    igdMetric Z S = (1 / (Z.card : ℝ)) * Real.sqrt (∑ z ∈ Z, minSetDist z S ^ 2) := by rfl

/-- Evaluation lemma for `igdMetric`. -/
@[simp, grind =]
theorem igdMetric_apply (Z S : Finset E) :
    igdMetric Z S = (1 / (Z.card : ℝ)) * Real.sqrt (∑ z ∈ Z, minSetDist z S ^ 2) := by rfl

/-- `igdMetric Z S` is always nonnegative. -/
theorem igdMetric_nonneg (Z S : Finset E) : 0 ≤ igdMetric Z S :=
  mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- `igdMetric` on an empty reference set is `0`. -/
theorem igdMetric_empty_left (S : Finset E) : igdMetric (∅ : Finset E) S = 0 := by
  simp [igdMetric_apply]

/-- `igdMetric` on a singleton reference set `{z}` equals `minSetDist z S`. -/
theorem igdMetric_singleton_left (z : E) (S : Finset E) :
    igdMetric ({z} : Finset E) S = minSetDist z S := by
  simp [igdMetric_apply, Real.sqrt_sq (minSetDist_nonneg z S)]

/-- Antitonicity of `igdMetric` in the approximation set: if `S₁` is nonempty and `S₁ ⊆ S₂`, then
`igdMetric Z S₂ ≤ igdMetric Z S₁`. -/
theorem igdMetric_anti_right (Z : Finset E) {S₁ S₂ : Finset E} (hS₁ : S₁.Nonempty)
    (hsub : S₁ ⊆ S₂) : igdMetric Z S₂ ≤ igdMetric Z S₁ := by
  rw [igdMetric_apply, igdMetric_apply]
  refine mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun z _ ↦ ?_)) (by positivity)
  exact pow_le_pow_left₀ (minSetDist_nonneg z S₂) (minSetDist_anti hS₁ hsub) 2

/-- Fill Distance $\mathrm{FD}(Z, S)$ (Appendix A.3, Group 1, item 3, Eq. 12, lines 755–758)
measuring the covering radius of `S` with respect to a reference set `Z`:
$$\mathrm{FD}(Z, S) = \max_{z \in Z} \min_{y \in S} \rho(z, y).$$ -/
noncomputable def fdMetric (Z S : Finset E) : ℝ :=
  if hZ : Z.Nonempty then Z.sup' hZ (fun z ↦ minSetDist z S) else 0

/-- Definitional equality for `fdMetric`. -/
theorem fdMetric_def (Z S : Finset E) :
    fdMetric Z S = if hZ : Z.Nonempty then Z.sup' hZ (fun z ↦ minSetDist z S) else 0 := by rfl

/-- When `Z` is nonempty, `fdMetric Z S` is the finite supremum
`Z.sup' hZ (fun z ↦ minSetDist z S)`. -/
theorem fdMetric_of_nonempty {Z S : Finset E} (hZ : Z.Nonempty) :
    fdMetric Z S = Z.sup' hZ (fun z ↦ minSetDist z S) := by
  simp [fdMetric_def, hZ]

/-- `fdMetric` on an empty reference set is `0`. -/
@[simp]
theorem fdMetric_empty_left (S : Finset E) : fdMetric (∅ : Finset E) S = 0 := by
  simp [fdMetric_def]

/-- `fdMetric` on a singleton reference set `{z}` equals `minSetDist z S`. -/
@[simp]
theorem fdMetric_singleton_left (z : E) (S : Finset E) :
    fdMetric ({z} : Finset E) S = minSetDist z S := by
  rw [fdMetric_of_nonempty (Finset.singleton_nonempty z), Finset.sup'_singleton]

/-- `fdMetric Z S` is always nonnegative. -/
theorem fdMetric_nonneg (Z S : Finset E) : 0 ≤ fdMetric Z S := by
  by_cases hZ : Z.Nonempty
  · obtain ⟨z, hz⟩ := hZ
    rw [fdMetric_of_nonempty ⟨z, hz⟩]
    exact (minSetDist_nonneg z S).trans (Finset.le_sup' (fun w ↦ minSetDist w S) hz)
  · simp [fdMetric_def, hZ]

/-- For every `z ∈ Z`, `minSetDist z S ≤ fdMetric Z S`. -/
theorem minSetDist_le_fdMetric {z : E} {Z : Finset E} (hz : z ∈ Z) (S : Finset E) :
    minSetDist z S ≤ fdMetric Z S := by
  rw [fdMetric_of_nonempty ⟨z, hz⟩]
  exact Finset.le_sup' (fun w ↦ minSetDist w S) hz

/-- Upper-bound characterization of `fdMetric Z S` for nonempty `Z`. -/
theorem fdMetric_le_iff {Z S : Finset E} {c : ℝ} (hZ : Z.Nonempty) :
    fdMetric Z S ≤ c ↔ ∀ z ∈ Z, minSetDist z S ≤ c := by
  rw [fdMetric_of_nonempty hZ, Finset.sup'_le_iff]

/-- Every nonempty reference set `Z` contains a point achieving `fdMetric Z S`. -/
theorem exists_mem_minSetDist_eq_fdMetric {Z S : Finset E} (hZ : Z.Nonempty) :
    ∃ z ∈ Z, minSetDist z S = fdMetric Z S := by
  rw [fdMetric_of_nonempty hZ]
  obtain ⟨z, hz, heq⟩ := Finset.exists_mem_eq_sup' hZ (fun w ↦ minSetDist w S)
  exact ⟨z, hz, heq.symm⟩

/-- Antitonicity of `fdMetric` in the approximation set: if `S₁` is nonempty and `S₁ ⊆ S₂`, then
`fdMetric Z S₂ ≤ fdMetric Z S₁`. -/
theorem fdMetric_anti_right (Z : Finset E) {S₁ S₂ : Finset E} (hS₁ : S₁.Nonempty)
    (hsub : S₁ ⊆ S₂) : fdMetric Z S₂ ≤ fdMetric Z S₁ := by
  by_cases hZ : Z.Nonempty
  · rw [fdMetric_le_iff hZ]
    exact fun z hz ↦ (minSetDist_anti hS₁ hsub).trans (minSetDist_le_fdMetric hz S₁)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZ, fdMetric_empty_left, fdMetric_empty_left]

/-- Lower bound comparing `igdMetric` and `fdMetric`: for any nonempty reference set `Z`,
`fdMetric Z S / |Z| ≤ igdMetric Z S`. -/
theorem fdMetric_div_card_le_igdMetric {Z S : Finset E} (hZ : Z.Nonempty) :
    fdMetric Z S / (Z.card : ℝ) ≤ igdMetric Z S := by
  obtain ⟨z₀, hz₀, heq⟩ := exists_mem_minSetDist_eq_fdMetric (S := S) hZ
  have hle_sum : fdMetric Z S ^ 2 ≤ ∑ z ∈ Z, minSetDist z S ^ 2 := by
    rw [← heq]
    exact Finset.single_le_sum (fun z _ ↦ sq_nonneg (minSetDist z S)) hz₀
  have hle_sqrt : fdMetric Z S ≤ Real.sqrt (∑ z ∈ Z, minSetDist z S ^ 2) := by
    rw [← Real.sqrt_sq (fdMetric_nonneg Z S)]
    exact Real.sqrt_le_sqrt hle_sum
  rw [igdMetric_apply, div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left hle_sqrt (by positivity)

/-- Upper bound comparing `igdMetric` and `fdMetric`: for any nonempty reference set `Z`,
`igdMetric Z S ≤ fdMetric Z S / √|Z|`. -/
theorem igdMetric_le_fdMetric_div_sqrt_card {Z S : Finset E} (hZ : Z.Nonempty) :
    igdMetric Z S ≤ fdMetric Z S / Real.sqrt (Z.card : ℝ) := by
  have hcard_pos : 0 < (Z.card : ℝ) := Nat.cast_pos.mpr hZ.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Z.card : ℝ) := Real.sqrt_pos.mpr hcard_pos
  have hsum_le : ∑ z ∈ Z, minSetDist z S ^ 2 ≤ (Z.card : ℝ) * fdMetric Z S ^ 2 := by
    calc
      ∑ z ∈ Z, minSetDist z S ^ 2 ≤ ∑ _z ∈ Z, fdMetric Z S ^ 2 :=
        Finset.sum_le_sum fun z hz ↦
          pow_le_pow_left₀ (minSetDist_nonneg z S) (minSetDist_le_fdMetric hz S) 2
      _ = (Z.card : ℝ) * fdMetric Z S ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hsqrt_le :
      Real.sqrt (∑ z ∈ Z, minSetDist z S ^ 2) ≤ Real.sqrt (Z.card : ℝ) * fdMetric Z S := by
    calc
      Real.sqrt (∑ z ∈ Z, minSetDist z S ^ 2) ≤
          Real.sqrt ((Z.card : ℝ) * fdMetric Z S ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (Z.card : ℝ) * Real.sqrt (fdMetric Z S ^ 2) :=
          Real.sqrt_mul hcard_pos.le _
      _ = Real.sqrt (Z.card : ℝ) * fdMetric Z S := by
          rw [Real.sqrt_sq (fdMetric_nonneg Z S)]
  rw [igdMetric_apply]
  calc
    (1 / (Z.card : ℝ)) * Real.sqrt (∑ z ∈ Z, minSetDist z S ^ 2) ≤
        (1 / (Z.card : ℝ)) * (Real.sqrt (Z.card : ℝ) * fdMetric Z S) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = fdMetric Z S / Real.sqrt (Z.card : ℝ) := by
      have hsq : (Z.card : ℝ) = Real.sqrt (Z.card : ℝ) * Real.sqrt (Z.card : ℝ) :=
        (Real.mul_self_sqrt hcard_pos.le).symm
      calc
        (1 / (Z.card : ℝ)) * (Real.sqrt (Z.card : ℝ) * fdMetric Z S) =
            (Real.sqrt (Z.card : ℝ) * fdMetric Z S) /
              (Real.sqrt (Z.card : ℝ) * Real.sqrt (Z.card : ℝ)) := by
          rw [← hsq, one_div_mul_eq_div]
        _ = fdMetric Z S / Real.sqrt (Z.card : ℝ) :=
          mul_div_mul_left (fdMetric Z S) (Real.sqrt (Z.card : ℝ)) hsqrt_pos.ne'

end PseudoMetricSpace

section MetricSpace

variable [MetricSpace E]

/-- On a `MetricSpace`, `minSetDist z S = 0` for nonempty `S` if and only if `z ∈ S`. -/
theorem minSetDist_eq_zero_iff {z : E} {S : Finset E} (hS : S.Nonempty) :
    minSetDist z S = 0 ↔ z ∈ S := by
  refine ⟨fun h0 ↦ ?_, minSetDist_self_of_mem⟩
  obtain ⟨y, hy, hdist⟩ := exists_mem_dist_eq_minSetDist (z := z) hS
  rw [h0, dist_eq_zero] at hdist
  rwa [hdist]

/-- On a `MetricSpace`, `igdMetric Z S = 0` for nonempty `Z` and `S` if and only if `Z ⊆ S`. -/
theorem igdMetric_eq_zero_iff {Z S : Finset E} (hZ : Z.Nonempty) (hS : S.Nonempty) :
    igdMetric Z S = 0 ↔ Z ⊆ S := by
  have hcard_ne : (Z.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hZ.card_pos.ne'
  have hsum_nonneg : 0 ≤ ∑ z ∈ Z, minSetDist z S ^ 2 :=
    Finset.sum_nonneg fun z _ ↦ sq_nonneg (minSetDist z S)
  rw [igdMetric_apply, mul_eq_zero, one_div, inv_eq_zero, or_iff_right hcard_ne,
    Real.sqrt_eq_zero hsum_nonneg,
    Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ sq_nonneg (minSetDist z S))]
  refine ⟨fun h z hz ↦ (minSetDist_eq_zero_iff hS).mp (sq_eq_zero_iff.mp (h z hz)),
    fun hsub z hz ↦ sq_eq_zero_iff.mpr ((minSetDist_eq_zero_iff hS).mpr (hsub hz))⟩

/-- On a `MetricSpace`, `fdMetric Z S = 0` for nonempty `Z` and `S` if and only if `Z ⊆ S`. -/
theorem fdMetric_eq_zero_iff {Z S : Finset E} (hZ : Z.Nonempty) (hS : S.Nonempty) :
    fdMetric Z S = 0 ↔ Z ⊆ S := by
  refine ⟨fun h0 z hz ↦ (minSetDist_eq_zero_iff hS).mp ?_, fun hsub ↦ ?_⟩
  · exact le_antisymm ((minSetDist_le_fdMetric hz S).trans_eq h0) (minSetDist_nonneg z S)
  · refine le_antisymm ((fdMetric_le_iff hZ).mpr fun z hz ↦ ?_) (fdMetric_nonneg Z S)
    rw [(minSetDist_eq_zero_iff hS).mpr (hsub hz)]

end MetricSpace

end ReferenceSetMetrics

/-! ### Group 1, Items 4–5: Minimal Distance and Smooth Minimal Distance -/

section PairwiseDistanceMetrics

/-- The finset of strictly ordered index pairs `{(i, j) : Fin N × Fin N | i < j}` indexing
upper-triangular pairwise comparisons $1 \le i < j \le N$. -/
def offDiagPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- Definitional equality for `offDiagPairs`. -/
theorem offDiagPairs_def (N : ℕ) :
    offDiagPairs N = Finset.univ.filter fun p ↦ p.1 < p.2 := by rfl

/-- Membership characterization for `offDiagPairs N`. -/
@[simp, grind =]
theorem mem_offDiagPairs_iff {N : ℕ} {p : Fin N × Fin N} :
    p ∈ offDiagPairs N ↔ p.1 < p.2 := by
  simp [offDiagPairs_def]

/-- `offDiagPairs N` is nonempty if and only if `2 ≤ N`. -/
theorem offDiagPairs_nonempty_iff {N : ℕ} :
    (offDiagPairs N).Nonempty ↔ 2 ≤ N := by
  constructor
  · rintro ⟨⟨i, j⟩, hp⟩
    rw [mem_offDiagPairs_iff] at hp
    have hlt : i.val < j.val := hp
    omega
  · intro hN
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    rw [mem_offDiagPairs_iff, Fin.mk_lt_mk]
    omega

section PseudoMetricSpace

variable {E : Type*} [PseudoMetricSpace E]

/-- Minimal pairwise distance
$\mathrm{l}_{\min}(Y) = \min_{1 \le i < j \le N} \rho(y^{(i)}, y^{(j)})$
(Appendix A.3, Group 1, item 4, lines 760–764; returning `0` when `N < 2`). -/
noncomputable def lminMetric {N : ℕ} (Y : Fin N → E) : ℝ :=
  if h : (offDiagPairs N).Nonempty then
    (offDiagPairs N).inf' h (fun p ↦ dist (Y p.1) (Y p.2))
  else 0

/-- Definitional equality for `lminMetric`. -/
theorem lminMetric_def {N : ℕ} (Y : Fin N → E) :
    lminMetric Y =
      if h : (offDiagPairs N).Nonempty then
        (offDiagPairs N).inf' h (fun p ↦ dist (Y p.1) (Y p.2))
      else 0 := by rfl

/-- When `offDiagPairs N` is nonempty, `lminMetric Y` equals the infimum over `offDiagPairs N`. -/
theorem lminMetric_of_nonempty {N : ℕ} (Y : Fin N → E) (h : (offDiagPairs N).Nonempty) :
    lminMetric Y = (offDiagPairs N).inf' h (fun p ↦ dist (Y p.1) (Y p.2)) := by
  simp [lminMetric_def, h]

/-- `lminMetric Y` is always nonnegative. -/
theorem lminMetric_nonneg {N : ℕ} (Y : Fin N → E) : 0 ≤ lminMetric Y := by
  by_cases h : (offDiagPairs N).Nonempty
  · rw [lminMetric_of_nonempty Y h]
    exact Finset.le_inf' h _ fun p _ ↦ dist_nonneg
  · simp [lminMetric_def, h]

/-- For every strictly ordered pair `i < j`, `lminMetric Y ≤ dist (Y i) (Y j)`. -/
theorem lminMetric_le_dist_of_lt {N : ℕ} (Y : Fin N → E) {i j : Fin N} (hij : i < j) :
    lminMetric Y ≤ dist (Y i) (Y j) := by
  have hp : (i, j) ∈ offDiagPairs N := mem_offDiagPairs_iff.mpr hij
  rw [lminMetric_of_nonempty Y ⟨(i, j), hp⟩]
  exact Finset.inf'_le (fun p : Fin N × Fin N ↦ dist (Y p.1) (Y p.2)) hp

/-- For every distinct pair `i ≠ j`, `lminMetric Y ≤ dist (Y i) (Y j)`. -/
theorem lminMetric_le_dist_of_ne {N : ℕ} (Y : Fin N → E) {i j : Fin N} (hij : i ≠ j) :
    lminMetric Y ≤ dist (Y i) (Y j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact lminMetric_le_dist_of_lt Y hlt
  · rw [dist_comm]
    exact lminMetric_le_dist_of_lt Y hgt

/-- When `2 ≤ N`, there exist indices `i < j` achieving `dist (Y i) (Y j) = lminMetric Y`. -/
theorem exists_lt_dist_eq_lminMetric {N : ℕ} (hN : 2 ≤ N) (Y : Fin N → E) :
    ∃ i j : Fin N, i < j ∧ dist (Y i) (Y j) = lminMetric Y := by
  have hne : (offDiagPairs N).Nonempty := offDiagPairs_nonempty_iff.mpr hN
  rw [lminMetric_of_nonempty Y hne]
  obtain ⟨⟨i, j⟩, hp, heq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun p : Fin N × Fin N ↦ dist (Y p.1) (Y p.2))
  exact ⟨i, j, mem_offDiagPairs_iff.mp hp, heq.symm⟩

/-- Unscaled log-sum-exp smooth minimum distance
$$-\frac{1}{h} \log \left(\sum_{1 \le i < j \le N} \exp(-h \, \rho(y^{(i)}, y^{(j)}))\right)$$
underlying the smooth minimal distance indicator $\mathrm{sl}_{\min}$ (Eq. 13). -/
noncomputable def softMinDist {N : ℕ} (h : ℝ) (Y : Fin N → E) : ℝ :=
  -(1 / h) * Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2)))

/-- Definitional equality for `softMinDist`. -/
theorem softMinDist_def {N : ℕ} (h : ℝ) (Y : Fin N → E) :
    softMinDist h Y =
      -(1 / h) * Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) := by rfl

/-- Evaluation lemma for `softMinDist`. -/
@[simp, grind =]
theorem softMinDist_apply {N : ℕ} (h : ℝ) (Y : Fin N → E) :
    softMinDist h Y =
      -(1 / h) * Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) := by rfl

/-- Smooth minimal distance $\mathrm{sl}_{\min}$ (Appendix A.3, Group 1, item 5, Eq. 13,
lines 765–768):
$$\mathrm{sl}_{\min} = -\frac{1}{h \cdot k(k - 1)} \log \left(\sum_{1 \le i < j \le N}
\exp(-h \, \rho(y^{(i)}, y^{(j)}))\right).$$ -/
noncomputable def slminMetric {N : ℕ} (h k : ℝ) (Y : Fin N → E) : ℝ :=
  -(1 / (h * (k * (k - 1)))) *
    Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2)))

/-- Definitional equality for `slminMetric`. -/
theorem slminMetric_def {N : ℕ} (h k : ℝ) (Y : Fin N → E) :
    slminMetric h k Y =
      -(1 / (h * (k * (k - 1)))) *
        Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) := by rfl

/-- Evaluation lemma for `slminMetric`. -/
@[simp, grind =]
theorem slminMetric_apply {N : ℕ} (h k : ℝ) (Y : Fin N → E) :
    slminMetric h k Y =
      -(1 / (h * (k * (k - 1)))) *
        Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) := by rfl

/-- Exact factorization `slminMetric h k Y = softMinDist h Y / (k * (k - 1))`. -/
theorem slminMetric_eq_softMinDist_div {N : ℕ} (h k : ℝ) (Y : Fin N → E) :
    slminMetric h k Y = softMinDist h Y / (k * (k - 1)) := by
  simp only [slminMetric_apply, softMinDist_apply, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Upper sandwich bound: for `2 ≤ N` and `0 < h`, `softMinDist h Y ≤ lminMetric Y`. -/
theorem softMinDist_le_lminMetric {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h) (Y : Fin N → E) :
    softMinDist h Y ≤ lminMetric Y := by
  obtain ⟨i, j, hij, heq⟩ := exists_lt_dist_eq_lminMetric hN Y
  have hp : (i, j) ∈ offDiagPairs N := mem_offDiagPairs_iff.mpr hij
  have hexp_le :
      Real.exp (-h * lminMetric Y) ≤
        ∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2)) := by
    rw [← heq]
    exact Finset.single_le_sum
      (f := fun p : Fin N × Fin N ↦ Real.exp (-h * dist (Y p.1) (Y p.2)))
      (fun p _ ↦ (Real.exp_pos _).le) hp
  have hlog_le :
      -h * lminMetric Y ≤
        Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) := by
    rw [← Real.log_exp (-h * lminMetric Y)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  rw [softMinDist_apply]
  have hne : h ≠ 0 := hh.ne'
  have hdiv :
      Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) / h ≥
        (-h * lminMetric Y) / h :=
    div_le_div_of_nonneg_right hlog_le hh.le
  calc
    -(1 / h) * Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) =
        -(Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) / h) := by ring
    _ ≤ -((-h * lminMetric Y) / h) := neg_le_neg hdiv
    _ = lminMetric Y := by field_simp

/-- Lower sandwich bound: for `2 ≤ N` and `0 < h`,
`lminMetric Y - log |(offDiagPairs N)| / h ≤ softMinDist h Y`. -/
theorem lminMetric_sub_log_card_div_le_softMinDist {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h)
    (Y : Fin N → E) :
    lminMetric Y - Real.log ((offDiagPairs N).card : ℝ) / h ≤ softMinDist h Y := by
  have hne : (offDiagPairs N).Nonempty := offDiagPairs_nonempty_iff.mpr hN
  have hcard_pos : 0 < ((offDiagPairs N).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hsum_pos : 0 < ∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2)) :=
    Finset.sum_pos (fun p _ ↦ Real.exp_pos _) hne
  have hsum_le :
      ∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2)) ≤
        ((offDiagPairs N).card : ℝ) * Real.exp (-h * lminMetric Y) := by
    calc
      ∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2)) ≤
          ∑ _p ∈ offDiagPairs N, Real.exp (-h * lminMetric Y) := by
        refine Finset.sum_le_sum fun p hp ↦ Real.exp_le_exp.mpr ?_
        have hle := lminMetric_le_dist_of_lt Y (mem_offDiagPairs_iff.mp hp)
        linarith [mul_le_mul_of_nonneg_left hle hh.le]
      _ = ((offDiagPairs N).card : ℝ) * Real.exp (-h * lminMetric Y) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hlog_le :
      Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) ≤
        Real.log ((offDiagPairs N).card : ℝ) + (-h * lminMetric Y) := by
    calc
      Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) ≤
          Real.log (((offDiagPairs N).card : ℝ) * Real.exp (-h * lminMetric Y)) :=
        Real.log_le_log hsum_pos hsum_le
      _ = Real.log ((offDiagPairs N).card : ℝ) + Real.log (Real.exp (-h * lminMetric Y)) :=
        Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne'
      _ = Real.log ((offDiagPairs N).card : ℝ) + (-h * lminMetric Y) := by
        rw [Real.log_exp]
  rw [softMinDist_apply]
  have hdiv :
      Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) / h ≤
        (Real.log ((offDiagPairs N).card : ℝ) + (-h * lminMetric Y)) / h :=
    div_le_div_of_nonneg_right hlog_le hh.le
  have hne_h : h ≠ 0 := hh.ne'
  calc
    lminMetric Y - Real.log ((offDiagPairs N).card : ℝ) / h =
        -((Real.log ((offDiagPairs N).card : ℝ) + (-h * lminMetric Y)) / h) := by
      field_simp
      ring
    _ ≤ -(Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) / h) :=
      neg_le_neg hdiv
    _ = -(1 / h) * Real.log (∑ p ∈ offDiagPairs N, Real.exp (-h * dist (Y p.1) (Y p.2))) := by
      ring

end PseudoMetricSpace

section MetricSpace

variable {E : Type*} [MetricSpace E]

/-- On a `MetricSpace` with `2 ≤ N`, `0 < lminMetric Y` if and only if `Y` is injective (all $N$
objective vectors are pairwise distinct). -/
theorem lminMetric_pos_iff {N : ℕ} (hN : 2 ≤ N) (Y : Fin N → E) :
    0 < lminMetric Y ↔ Function.Injective Y := by
  refine ⟨fun hpos i j hYij ↦ ?_, fun hinj ↦ ?_⟩
  · by_contra hij
    have hle := lminMetric_le_dist_of_ne Y hij
    rw [hYij, dist_self] at hle
    linarith
  · obtain ⟨i, j, hij, heq⟩ := exists_lt_dist_eq_lminMetric hN Y
    rw [← heq, dist_pos]
    exact fun hY ↦ hij.ne (hinj hY)

end MetricSpace

section NormedAddCommGroup

variable {F : Type*} [NormedAddCommGroup F]

/-- Translation invariance of `lminMetric`. -/
theorem lminMetric_add_const {N : ℕ} (Y : Fin N → F) (c : F) :
    lminMetric (fun i ↦ Y i + c) = lminMetric Y := by
  simp only [lminMetric_def, dist_add_right]

/-- Translation invariance of `softMinDist`. -/
theorem softMinDist_add_const {N : ℕ} (h : ℝ) (Y : Fin N → F) (c : F) :
    softMinDist h (fun i ↦ Y i + c) = softMinDist h Y := by
  simp only [softMinDist_apply, dist_add_right]

/-- Translation invariance of `slminMetric`. -/
theorem slminMetric_add_const {N : ℕ} (h k : ℝ) (Y : Fin N → F) (c : F) :
    slminMetric h k (fun i ↦ Y i + c) = slminMetric h k Y := by
  simp only [slminMetric_apply, dist_add_right]

end NormedAddCommGroup

end PairwiseDistanceMetrics

end Papers.arxiv_2409_02969
