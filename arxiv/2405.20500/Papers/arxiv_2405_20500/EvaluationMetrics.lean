module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyan Zhai, Qianli Hu, and Jiangning Chen,
"Hybrid Reinforcement Learning Framework for Mixed-Variable Problems", arXiv:2405.20500 (v1),
https://arxiv.org/abs/2405.20500. Original paper copyright (c) 2024 Haoyan Zhai, Qianli Hu, and
Jiangning Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2405_20500.GradientBandit
public import Papers.arxiv_2405_20500.ShekelBenchmark
public import Papers.arxiv_2405_20500.SyntheticBenchmarks

/-!
# Baseline Discretization, Continuous Box Rounding, and Experimental Evaluation Metrics

This module formalizes the baseline mixed-variable adaptations, the machine-learning validation
objective, and the trajectory and multi-run statistical evaluation metrics from Sections 4.2,
4.2.2, and 4.3 of Haoyan Zhai, Qianli Hu, and Jiangning Chen, *Hybrid Reinforcement Learning
Framework for Mixed-Variable Problems* (`arXiv:2405.20500v1`, <https://arxiv.org/abs/2405.20500>):

1. **Discretized Gradient Bandit baseline**: discretized action space `DiscretizedActionSpace`,
   cardinality product (`card_discretizedActionSpace`), uniform `m`-grid power scaling
   (`card_discretizedActionSpace_const_card`), strict action-space blowup and initial Softmax
   dilution (`card_lt_card_discretizedActionSpace`, `softmaxProb_zero_discretizedActionSpace_lt`),
   grid-restriction monotonicity (`sSup_uncurry_grid_le_sSup_uncurry`), strict integer-grid gap on
   `shekelTen` (`shekelTen_intGrid_sSup_lt_shekelSearchRegion`), irrationality of `sinePermOptX`
   and `sinePermMaxVal` (`irrational_sinePermOptX`, `irrational_sinePermMaxVal`), and universal
   strict rational-grid suboptimality on `sinePermBench`
   (`sinePermBench_ratGrid_max_lt_sinePermMaxVal`).
2. **Standalone BO box relaxation and nearest-discrete rounding**: clamped nearest-integer rounding
   `roundToIntIcc` with integer idempotence (`roundToIntIcc_intCast`), metric-projection optimality
   (`abs_sub_roundToIntIcc_le`), global-supremum preservation (`sSup_uncurry_roundToIntIcc_eq`), and
   piecewise-constant zero interior derivatives (`hasDerivAt_roundToIntIcc_comp_zero`), plus
   finite-domain nearest rounding `nearestInFinset` for non-consecutive token sets.
3. **Rescaled validation MAE hyperparameter objective (`-MAE / 10^5`)**: `sampleMAEOn` and
   `rescaledMAEObjective`, guarded zero characterization (`rescaledMAEObjective_eq_zero_iff`),
   and hyperparameter tuning equivalence (`isMaxOn_rescaledMAEObjective_iff_isMinOn_sampleMAEOn`,
   `isMixedGlobalMaxOn_rescaledMAEObjective_iff`).
4. **Optimality gap, adjacent rolling average, and multi-run standard deviation**:
   `absOptimalityGap`, forward `W`-point rolling average `rollingWindowAvg` (`W = 50`) with sliding
   update (`rollingWindowAvg_succ_sub`) and limit preservation (`tendsto_rollingWindowAvg_atTop`,
   `tendsto_rollingWindowAvg_fifty_atTop`), multi-seed statistics `runSampleMean`, `runSampleVar`,
   and `runSampleStd` (`R = 5, 10`) with bridges to `ProbabilityTheory.sampleMean` and
   `ProbabilityTheory.sampleStdDev`, Chebyshev bound (`abs_sub_runSampleMean_le`), zero-dispersion
   characterization (`runSampleStd_eq_zero_iff`), and joint witness
   `evaluation_metrics_nondegenerate_witness`.

## Main declarations

- `DiscretizedActionSpace`, `card_discretizedActionSpace`,
  `card_discretizedActionSpace_const_card`,
  `card_mul_two_pow_le_card_discretizedActionSpace`, `card_lt_card_discretizedActionSpace`,
  `softmaxProb_zero_discretizedActionSpace`, `softmaxProb_zero_discretizedActionSpace_lt`,
  `fiberSup_mono`, `sSup_uncurry_grid_le_sSup_uncurry`, `shekelIntGrid`,
  `shekelIntGrid_subset_shekelSearchRegion`, `shekelTen_intGrid_sSup_lt_shekelSearchRegion`,
  `irrational_sinePermOptX`, `irrational_sinePermMaxVal`, `continuous_sinePermBench`,
  `sinePermBench_ratGrid_max_lt_sinePermMaxVal`.
- `roundToIntIcc`, `roundToIntIcc_def`, `roundToIntIcc_mem_Icc`, `roundToIntIcc_mono`,
  `roundToIntIcc_eq_of_mem_Ico`, `roundToIntIcc_eq_of_mem_Ioo`, `roundToIntIcc_intCast`,
  `abs_sub_roundToIntIcc_le`, `image_uncurry_roundToIntIcc_eq`, `sSup_uncurry_roundToIntIcc_eq`,
  `hasDerivAt_roundToIntIcc_comp_zero`, `nearestInFinset`, `nearestInFinset_def`,
  `nearestInFinset_mem`, `abs_nearestInFinset_sub_le`, `nearestInFinset_of_mem`,
  `sSup_uncurry_nearestInFinset_eq`, `hasDerivAt_nearestInFinset_comp_zero`.
- `sampleMAEOn`, `sampleMAEOn_def`, `sampleMAEOn_empty`, `sampleMAEOn_nonneg`,
  `sampleMAEOn_self`, `sampleMAEOn_symm`, `sampleMAEOn_eq_zero_iff`, `sampleMAEOn_const_mul`,
  `rescaledMAEObjective`, `rescaledMAEObjective_def`, `rescaledMAEObjective_nonpos`,
  `rescaledMAEObjective_self`, `rescaledMAEObjective_symm`, `rescaledMAEObjective_eq_zero_iff`,
  `rescaledMAEObjective_le_rescaledMAEObjective_iff`,
  `rescaledMAEObjective_lt_rescaledMAEObjective_iff`, `rescaledMAEObjective_const_mul`,
  `isMaxOn_rescaledMAEObjective_iff_isMinOn_sampleMAEOn`,
  `isMixedGlobalMaxOn_rescaledMAEObjective_iff`.
- `absOptimalityGap`, `absOptimalityGap_def`, `absOptimalityGap_nonneg`, `absOptimalityGap_self`,
  `absOptimalityGap_symm`, `absOptimalityGap_eq_zero_iff`, `absOptimalityGap_of_le`,
  `absOptimalityGap_le_absOptimalityGap_iff_of_le`,
  `absOptimalityGap_lt_absOptimalityGap_iff_of_le`, `antitone_absOptimalityGap_comp`,
  `rollingWindowAvg`, `rollingWindowAvg_def`, `rollingWindowAvg_zero`, `rollingWindowAvg_one`,
  `rollingWindowAvg_zero_step_succ`, `rollingWindowAvg_const`, `rollingWindowAvg_mono`,
  `rollingWindowAvg_mem_Icc`, `rollingWindowAvg_succ_sub`, `tendsto_rollingWindowAvg_atTop`,
  `tendsto_rollingWindowAvg_fifty_atTop`.
- `runSampleMean`, `runSampleVar`, `runSampleStd`, `runSampleMean_eq_sampleMean`,
  `runSampleVar_eq_sampleVariance`, `runSampleStd_eq_sampleStdDev`, `runSampleMean_const`,
  `runSampleVar_nonneg`, `runSampleStd_nonneg`, `runSampleStd_sq`, `runSampleMean_add_const`,
  `runSampleVar_add_const`, `runSampleStd_add_const`, `runSampleStd_const_mul_abs`,
  `runSampleStd_const_mul`, `runSampleStd_absOptimalityGap_of_le`, `abs_sub_runSampleMean_le`,
  `sup_abs_sub_runSampleMean_le`, `runSampleStd_eq_zero_iff`, `runSampleStd_pos_iff`,
  `evaluation_metrics_nondegenerate_witness`.

## Source correspondence

Anchored to `arXiv:2405.20500v1`:

- Sections 4.2 and 4.3: continuous discretization for vanilla Gradient Bandit
  (`DiscretizedActionSpace`, `card_lt_card_discretizedActionSpace`,
  `softmaxProb_zero_discretizedActionSpace_lt`, `sinePermBench_ratGrid_max_lt_sinePermMaxVal`) and
  box relaxation with nearest-domain rounding for Bayesian Optimization (`roundToIntIcc`,
  `abs_sub_roundToIntIcc_le`, `sSup_uncurry_roundToIntIcc_eq`,
  `hasDerivAt_roundToIntIcc_comp_zero`, `nearestInFinset`).
- Section 4.2.2: rescaled negative validation MAE objective $-\mathrm{MAE} / 10^5$
  (`rescaledMAEObjective`, `isMaxOn_rescaledMAEObjective_iff_isMinOn_sampleMAEOn`).
- Section 4.2.1 and Section 4.3 (*Results*, Figures 2, 3, and 4): absolute optimality gap
  (`absOptimalityGap`), adjacent 50-point rolling average (`rollingWindowAvg`,
  `rollingWindowAvg_succ_sub`, `tendsto_rollingWindowAvg_fifty_atTop`), and 5-seed / 10-seed
  standard deviation (`runSampleMean`, `runSampleVar`, `runSampleStd`,
  `runSampleStd_eq_zero_iff`).
-/

public section
noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2405_20500.Optimization

/-! ### 1. Discretized Gradient Bandit Baseline: Action-Space Blowup and Irrationality Gap -/

section DiscretizedBaseline

/-- Product action space `A × ((i : Fin d) → {x : ℝ // x ∈ G i})` obtained when `d` continuous
coordinates are segmented into finite grids `G : Fin d → Finset ℝ` for vanilla Gradient Bandit. -/
abbrev DiscretizedActionSpace (A : Type*) {d : ℕ} (G : Fin d → Finset ℝ) : Type _ :=
  A × ((i : Fin d) → {x : ℝ // x ∈ G i})

/-- Exact combinatorial cardinality `Fintype.card A * ∏ i, (G i).card` of
`DiscretizedActionSpace A G`. -/
theorem card_discretizedActionSpace {A : Type*} [Fintype A] {d : ℕ} (G : Fin d → Finset ℝ) :
    Fintype.card (DiscretizedActionSpace A G) = Fintype.card A * ∏ i : Fin d, (G i).card := by
  rw [Fintype.card_prod, Fintype.card_pi]; simp only [Fintype.card_coe]

/-- Uniform `m`-grid specialization: if `(G i).card = m` for all `i`, the discretized action space
has cardinality `Fintype.card A * m ^ d`. -/
theorem card_discretizedActionSpace_const_card {A : Type*} [Fintype A] {d m : ℕ}
    (G : Fin d → Finset ℝ) (hG : ∀ i : Fin d, (G i).card = m) :
    Fintype.card (DiscretizedActionSpace A G) = Fintype.card A * m ^ d := by
  rw [card_discretizedActionSpace]
  simp only [hG, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exponential lower bound `Fintype.card A * 2 ^ d ≤ Fintype.card (DiscretizedActionSpace A G)`
whenever `∀ i, 2 ≤ (G i).card`. -/
theorem card_mul_two_pow_le_card_discretizedActionSpace {A : Type*} [Fintype A] {d : ℕ}
    (G : Fin d → Finset ℝ) (hG : ∀ i : Fin d, 2 ≤ (G i).card) :
    Fintype.card A * 2 ^ d ≤ Fintype.card (DiscretizedActionSpace A G) := by
  rw [card_discretizedActionSpace]
  refine Nat.mul_le_mul_left (Fintype.card A) ?_
  calc
    2 ^ d = ∏ _i : Fin d, 2 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin d, (G i).card := Finset.prod_le_prod fun i _ ↦ hG i

/-- Strict action-space enlargement (Section 4.3 line 275) over intact `Fintype.card A` whenever
`A` is nonempty, `0 < d`, and `∀ i, 2 ≤ (G i).card`. -/
theorem card_lt_card_discretizedActionSpace {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (hd : 0 < d) (G : Fin d → Finset ℝ) (hG : ∀ i : Fin d, 2 ≤ (G i).card) :
    Fintype.card A < Fintype.card (DiscretizedActionSpace A G) := by
  calc
    Fintype.card A = Fintype.card A * 1 := (Nat.mul_one _).symm
    _ < Fintype.card A * 2 ^ d :=
      Nat.mul_lt_mul_of_pos_left (Nat.one_lt_two_pow hd.ne') Fintype.card_pos
    _ ≤ Fintype.card (DiscretizedActionSpace A G) :=
      card_mul_two_pow_le_card_discretizedActionSpace G hG

/-- Closed-form initial Softmax probability at `H_0 = 0` on `DiscretizedActionSpace A G`. -/
theorem softmaxProb_zero_discretizedActionSpace {A : Type*} [Fintype A] {d : ℕ}
    (G : Fin d → Finset ℝ) (p : DiscretizedActionSpace A G) :
    softmaxProb (0 : DiscretizedActionSpace A G → ℝ) p =
      ((Fintype.card A : ℝ) * ∏ i : Fin d, ((G i).card : ℝ))⁻¹ := by
  rw [softmaxProb_zero_apply, card_discretizedActionSpace, Nat.cast_mul, Nat.cast_prod]

/-- Strict initial uniform Softmax probability dilution under continuous discretization at `H_0 = 0`
whenever `0 < d` and `∀ i, 2 ≤ (G i).card`. -/
theorem softmaxProb_zero_discretizedActionSpace_lt {A : Type*} [Fintype A] {d : ℕ}
    (hd : 0 < d) (G : Fin d → Finset ℝ) (hG : ∀ i : Fin d, 2 ≤ (G i).card)
    (p : DiscretizedActionSpace A G) (a : A) :
    softmaxProb (0 : DiscretizedActionSpace A G → ℝ) p < softmaxProb (0 : A → ℝ) a := by
  have hne : Nonempty A := ⟨a⟩
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [softmaxProb_zero_apply, softmaxProb_zero_apply]
  exact inv_strictAnti₀ hA_pos (Nat.cast_lt.mpr (card_lt_card_discretizedActionSpace hd G hG))

/-- Fiberwise grid-restriction bound for nonempty `sG ⊆ sX` and bounded-above `f a '' sX`. -/
theorem fiberSup_mono {A X : Type*} {f : A → X → ℝ} {sG sX : Set X} {a : A}
    (hsG : sG.Nonempty) (hsub : sG ⊆ sX) (hbdd : BddAbove (f a '' sX)) :
    fiberSup f sG a ≤ fiberSup f sX a :=
  fiberSup_le hsG fun _ hx ↦ le_fiberSup hbdd (hsub hx)

/-- Joint grid-restriction supremum bound for nonempty `sA`, nonempty `sG ⊆ sX`, and bounded-above
`Function.uncurry f '' (sA ×ˢ sX)`. -/
theorem sSup_uncurry_grid_le_sSup_uncurry {A X : Type*} (f : A → X → ℝ) {sA : Set A}
    {sG sX : Set X} (hsA : sA.Nonempty) (hsG : sG.Nonempty) (hsub : sG ⊆ sX)
    (hbdd : BddAbove (Function.uncurry f '' (sA ×ˢ sX))) :
    sSup (Function.uncurry f '' (sA ×ˢ sG)) ≤ sSup (Function.uncurry f '' (sA ×ˢ sX)) :=
  csSup_le_csSup hbdd ((hsA.prod hsG).image (Function.uncurry f))
    (Set.image_mono (Set.prod_mono_right hsub))

/-- Embedded integer grid `{0, 1, …, 10}^4 ⊆ ℝ^4` discretizing the continuous coordinates of
`shekelSearchRegion` to unit-spaced integers. -/
def shekelIntGrid : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | ∀ j : Fin 4, ∃ k : ℤ, k ∈ Set.Icc 0 10 ∧ x j = (k : ℝ)}

lemma shekelIntGrid_def :
    shekelIntGrid =
      {x : Fin 4 → ℝ | ∀ j : Fin 4, ∃ k : ℤ, k ∈ Set.Icc 0 10 ∧ x j = (k : ℝ)} := by rfl

/-- Every point of `shekelIntGrid` belongs to `shekelSearchRegion`. -/
theorem shekelIntGrid_subset_shekelSearchRegion : shekelIntGrid ⊆ shekelSearchRegion := by
  intro x hx
  rw [shekelIntGrid_def] at hx
  obtain ⟨k₂, hk₂, hx₂⟩ := hx 2
  obtain ⟨k₃, hk₃, hx₃⟩ := hx 3
  exact mem_shekelSearchRegion_iff.mpr ⟨hx 0, hx 1,
    hx₂ ▸ ⟨by exact_mod_cast hk₂.1, by exact_mod_cast hk₂.2⟩,
    hx₃ ▸ ⟨by exact_mod_cast hk₃.1, by exact_mod_cast hk₃.2⟩⟩

/-- Strict integer-grid discretization gap on `shekelTen`: restricting `[0, 10]^2` to `{0, …, 10}^2`
yields maximum `shekelTen (fun _ ↦ 4)`, strictly below `sSup (shekelTen '' shekelSearchRegion)`. -/
theorem shekelTen_intGrid_sSup_lt_shekelSearchRegion :
    sSup (shekelTen '' shekelIntGrid) = shekelTen (fun _ ↦ 4) ∧
      sSup (shekelTen '' shekelIntGrid) < sSup (shekelTen '' shekelSearchRegion) := by
  have h4_mem : (fun _ : Fin 4 ↦ (4 : ℝ)) ∈ shekelIntGrid := by
    rw [shekelIntGrid_def]; exact fun _ ↦ ⟨4, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hle4 : ∀ x ∈ shekelIntGrid, shekelTen x ≤ shekelTen (fun _ ↦ 4) := by
    intro x hx; rw [shekelIntGrid_def] at hx; choose k _ hxk using hx; rw [funext hxk]
    by_cases hk4 : k = fun _ ↦ 4
    · rw [hk4]; norm_num
    · exact (shekelTen_lt_const_four_of_int_ne hk4).le
  have hsup_grid : sSup (shekelTen '' shekelIntGrid) = shekelTen (fun _ ↦ 4) :=
    le_antisymm
      (csSup_le ⟨shekelTen (fun _ ↦ 4), Set.mem_image_of_mem _ h4_mem⟩
        (Set.forall_mem_image.mpr hle4))
      (le_csSup ⟨shekelTen (fun _ ↦ 4), Set.forall_mem_image.mpr hle4⟩
        (Set.mem_image_of_mem _ h4_mem))
  obtain ⟨xStar, hxStar, hmaxStar⟩ := exists_isMaxOn_shekelTen_shekelSearchRegion
  have hlt_star := (eq_four_of_isMaxOn_shekelTen_shekelSearchRegion hxStar hmaxStar).2.2.1
  have hbdd_reg : BddAbove (shekelTen '' shekelSearchRegion) :=
    ⟨shekelTen xStar, Set.forall_mem_image.mpr fun y hy ↦ isMaxOn_iff.mp hmaxStar y hy⟩
  exact ⟨hsup_grid,
    hsup_grid.trans_lt (hlt_star.trans_le (le_csSup hbdd_reg (Set.mem_image_of_mem _ hxStar)))⟩

private lemma not_isSquare_twenty_six : ¬ IsSquare (26 : ℕ) := by
  rintro ⟨k, hk⟩
  by_cases hk5 : k ≤ 5
  · have hsq : k * k ≤ 25 := Nat.mul_le_mul hk5 hk5; omega
  · have hk6 : 6 ≤ k := by omega
    have hsq : 36 ≤ k * k := Nat.mul_le_mul hk6 hk6; omega

private lemma irrational_sqrt_twenty_six : Irrational (Real.sqrt 26) :=
  irrational_sqrt_ofNat_iff.mpr not_isSquare_twenty_six

/-- The unique optimal first continuous coordinate `sinePermOptX = √26 - 3` is irrational. -/
theorem irrational_sinePermOptX : Irrational sinePermOptX := by
  rw [sinePermOptX_def]; simpa using irrational_sqrt_twenty_six.sub_natCast 3

/-- The global maximum value `sinePermMaxVal = (5 + √26) / 2` of `sinePermBench` is irrational. -/
theorem irrational_sinePermMaxVal : Irrational sinePermMaxVal := by
  rw [sinePermMaxVal_def]
  simpa using (irrational_sqrt_twenty_six.ratCast_add 5).div_ratCast (by norm_num : (2 : ℚ) ≠ 0)

/-- Joint continuity of `(x, y) ↦ sinePermBench u v w x y` on `ℝ × ℝ` for fixed `(u, v, w)`. -/
theorem continuous_sinePermBench (u v w : SinePermToken) :
    Continuous (fun xy : ℝ × ℝ ↦ sinePermBench u v w xy.1 xy.2) := by
  have heq : (fun xy : ℝ × ℝ ↦ sinePermBench u v w xy.1 xy.2) =
      (fun p : ℝ × ℝ ↦ sinePermKernel p.1 p.2) ∘
        (fun xy : ℝ × ℝ ↦
          (((permU u : ℤ) : ℝ) + ((permV v : ℤ) : ℝ) + ((permW w : ℤ) : ℝ) + xy.1, xy.2)) := by
    ext xy; exact sinePermBench_def u v w xy.1 xy.2
  rw [heq]
  exact continuous_sinePermKernel.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)

/-- Universal rational-grid suboptimality theorem for `sinePermBench` (`f_3`): for **every**
nonempty finite rational grid `gx : Finset ℚ` in `[1/2, 8]` and **every** nonempty compact set
`sy ⊆ [1/10, 5]`, the maximum of `sinePermBench` over `SinePermToken³ × gx × sy` is strictly less
than `sinePermMaxVal`. -/
theorem sinePermBench_ratGrid_max_lt_sinePermMaxVal {gx : Finset ℚ} (hgx : gx.Nonempty)
    (hgx_sub : ∀ q ∈ gx, (q : ℝ) ∈ Set.Icc (1 / 2) 8) {sy : Set ℝ}
    (hsy_comp : IsCompact sy) (hsy : sy.Nonempty) (hsy_sub : sy ⊆ Set.Icc (1 / 10) 5) :
    sSup ((fun p : (SinePermToken × SinePermToken × SinePermToken) × ℝ × ℝ ↦
        sinePermBench p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) ''
      (Set.univ ×ˢ ((↑(gx.image ((↑) : ℚ → ℝ)) : Set ℝ) ×ˢ sy))) < sinePermMaxVal := by
  let sx : Set ℝ := ↑(gx.image ((↑) : ℚ → ℝ))
  let sX : Set (ℝ × ℝ) := sx ×ˢ sy
  let f : (SinePermToken × SinePermToken × SinePermToken) → ℝ × ℝ → ℝ :=
    fun uvw xy ↦ sinePermBench uvw.1 uvw.2.1 uvw.2.2 xy.1 xy.2
  have hsx_comp : IsCompact sx := (gx.image ((↑) : ℚ → ℝ)).finite_toSet.isCompact
  have hsx_ne : sx.Nonempty := by simpa [sx] using hgx.image ((↑) : ℚ → ℝ)
  obtain ⟨⟨⟨u, v, w⟩, ⟨x, y⟩⟩, hp_max⟩ :=
    exists_isMixedGlobalMaxOn_of_finite_isCompact (f := f) (Set.toFinite _)
      ⟨(token7, token13, token10), Set.mem_univ _⟩ (hsx_comp.prod hsy_comp) (hsx_ne.prod hsy)
      (fun uvw _ ↦ (continuous_sinePermBench uvw.1 uvw.2.1 uvw.2.2).continuousOn)
  have hsup_eq : sSup (Function.uncurry f '' (Set.univ ×ˢ sX)) = sinePermBench u v w x y :=
    hp_max.sSup_eq
  have hp_mem := (isMixedGlobalMaxOn_iff.mp hp_max).1
  obtain ⟨q, hq_gx, hqx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp_mem.2.1)
  have hxy_box : (x, y) ∈ sinePermContBox :=
    mem_sinePermContBox.mpr ⟨hqx ▸ hgx_sub q hq_gx, hsy_sub hp_mem.2.2⟩
  have hne_max : sinePermBench u v w x y ≠ sinePermMaxVal := fun heq ↦
    irrational_sinePermOptX.ne_rat q
      ((eq_opt_of_sinePermBench_eq_sinePermMaxVal hxy_box heq).2.2.2.symm.trans hqx.symm)
  change sSup (Function.uncurry f '' (Set.univ ×ˢ sX)) < sinePermMaxVal
  rw [hsup_eq]
  exact lt_of_le_of_ne (sinePermBench_le_sinePermMaxVal u v w hxy_box) hne_max

end DiscretizedBaseline

/-! ### 2. Continuous Box Relaxation and Nearest-Discrete Rounding for Standalone BO -/

section BoxRounding

/-- Clamped nearest-integer rounding `max lo (min hi ⌊z + 1 / 2⌋)` onto `Set.Icc lo hi`
(Section 4.2 line 190). -/
def roundToIntIcc (lo hi : ℤ) (z : ℝ) : ℤ := max lo (min hi ⌊z + 1 / 2⌋)

lemma roundToIntIcc_def (lo hi : ℤ) (z : ℝ) :
    roundToIntIcc lo hi z = max lo (min hi ⌊z + 1 / 2⌋) := by rfl

/-- Whenever `lo ≤ hi`, `roundToIntIcc lo hi z` lies in `Set.Icc lo hi`. -/
theorem roundToIntIcc_mem_Icc {lo hi : ℤ} (hle : lo ≤ hi) (z : ℝ) :
    roundToIntIcc lo hi z ∈ Set.Icc lo hi := by
  rw [roundToIntIcc_def]; exact ⟨le_max_left lo _, max_le hle (min_le_left hi _)⟩

/-- `roundToIntIcc lo hi` is monotone on `ℝ`. -/
theorem roundToIntIcc_mono (lo hi : ℤ) : Monotone (roundToIntIcc lo hi) := fun _ _ hz ↦ by
  rw [roundToIntIcc_def, roundToIntIcc_def]
  exact max_le_max_left lo (min_le_min_left hi (Int.floor_mono (by linarith)))

/-- On `[k - 1 / 2, k + 1 / 2)` for `k ∈ Set.Icc lo hi`, `roundToIntIcc lo hi z = k`. -/
theorem roundToIntIcc_eq_of_mem_Ico {lo hi k : ℤ} (hk : k ∈ Set.Icc lo hi) {z : ℝ}
    (hz : z ∈ Set.Ico ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :
    roundToIntIcc lo hi z = k := by
  have hfloor : ⌊z + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [roundToIntIcc_def, hfloor, min_eq_right hk.2, max_eq_right hk.1]

/-- On `(k - 1 / 2, k + 1 / 2)` for `k ∈ Set.Icc lo hi`, `roundToIntIcc lo hi z = k`. -/
theorem roundToIntIcc_eq_of_mem_Ioo {lo hi k : ℤ} (hk : k ∈ Set.Icc lo hi) {z : ℝ}
    (hz : z ∈ Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :
    roundToIntIcc lo hi z = k :=
  roundToIntIcc_eq_of_mem_Ico hk ⟨hz.1.le, hz.2⟩

/-- Exact idempotence of `roundToIntIcc` at every integer point `k ∈ Set.Icc lo hi`. -/
@[simp, grind =]
theorem roundToIntIcc_intCast {lo hi k : ℤ} (hk : k ∈ Set.Icc lo hi) :
    roundToIntIcc lo hi (k : ℝ) = k :=
  roundToIntIcc_eq_of_mem_Ioo hk ⟨by linarith, by linarith⟩

private lemma abs_floor_add_half_sub_le (z : ℝ) (k : ℤ) :
    |((⌊z + 1 / 2⌋ : ℤ) : ℝ) - z| ≤ |(k : ℝ) - z| := by
  set m : ℤ := ⌊z + 1 / 2⌋
  have hm_le : (m : ℝ) ≤ z + 1 / 2 := Int.floor_le (z + 1 / 2)
  have hm_gt : z + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (z + 1 / 2)
  have hm_abs : |(m : ℝ) - z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have habs_k : z - (k : ℝ) ≤ |(k : ℝ) - z| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · exact le_rfl
  · have hmk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith [le_abs_self ((k : ℝ) - z)]

/-- Metric-projection optimality: for `lo ≤ hi`, `z : ℝ`, and every `k ∈ Set.Icc lo hi`,
`|((roundToIntIcc lo hi z : ℤ) : ℝ) - z| ≤ |(k : ℝ) - z|`. -/
theorem abs_sub_roundToIntIcc_le {lo hi : ℤ} (hle : lo ≤ hi) (z : ℝ) {k : ℤ}
    (hk : k ∈ Set.Icc lo hi) :
    |((roundToIntIcc lo hi z : ℤ) : ℝ) - z| ≤ |(k : ℝ) - z| := by
  rw [roundToIntIcc_def]
  set m : ℤ := ⌊z + 1 / 2⌋
  have hm_le : (m : ℝ) ≤ z + 1 / 2 := Int.floor_le (z + 1 / 2)
  have hm_gt : z + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (z + 1 / 2)
  by_cases hlo : m < lo
  · rw [min_eq_right (hlo.le.trans hle), max_eq_left hlo.le]
    have hmlo : (m : ℝ) + 1 ≤ (lo : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlo
    have hlo_k : (lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · push Not at hlo
    by_cases hhi : hi < m
    · rw [min_eq_left hhi.le, max_eq_right hle]
      have hhim : (hi : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hhi
      have hk_hi : (k : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hk.2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · push Not at hhi
      rw [min_eq_right hhi, max_eq_right hlo]; exact abs_floor_add_half_sub_le z k

/-- Exact equality of objective value sets between the rounded box relaxation on
`Set.Icc (lo : ℝ) (hi : ℝ) ×ˢ sX` and `Set.Icc lo hi ×ˢ sX` whenever `lo ≤ hi`. -/
theorem image_uncurry_roundToIntIcc_eq {X : Type*} (f : ℤ → X → ℝ) {lo hi : ℤ} (hle : lo ≤ hi)
    (sX : Set X) :
    (fun p : ℝ × X ↦ f (roundToIntIcc lo hi p.1) p.2) '' (Set.Icc (lo : ℝ) (hi : ℝ) ×ˢ sX) =
      Function.uncurry f '' (Set.Icc lo hi ×ˢ sX) := by
  ext y; constructor
  · rintro ⟨⟨z, x⟩, ⟨_, hx⟩, rfl⟩
    exact ⟨(roundToIntIcc lo hi z, x), ⟨roundToIntIcc_mem_Icc hle z, hx⟩, rfl⟩
  · rintro ⟨⟨k, x⟩, ⟨hk, hx⟩, rfl⟩
    refine ⟨((k : ℝ), x), Set.mk_mem_prod ⟨Int.cast_le.mpr hk.1, Int.cast_le.mpr hk.2⟩ hx, ?_⟩
    simp only [roundToIntIcc_intCast hk, Function.uncurry_apply_pair]

/-- Zero global-optimum loss under continuous box relaxation for `lo ≤ hi`, nonempty `sX`, and
bounded-above `f`. -/
theorem sSup_uncurry_roundToIntIcc_eq {X : Type*} (f : ℤ → X → ℝ) {lo hi : ℤ} (hle : lo ≤ hi)
    {sX : Set X} (hsX : sX.Nonempty)
    (hbdd : BddAbove (Function.uncurry f '' (Set.Icc lo hi ×ˢ sX))) :
    sSup ((fun p : ℝ × X ↦ f (roundToIntIcc lo hi p.1) p.2) ''
        (Set.Icc (lo : ℝ) (hi : ℝ) ×ˢ sX)) =
      sSup (Function.uncurry f '' (Set.Icc lo hi ×ˢ sX)) := by
  obtain ⟨x₀, hx₀⟩ := hsX
  have hne_rel : (Set.Icc (lo : ℝ) (hi : ℝ) ×ˢ sX).Nonempty :=
    ⟨((lo : ℝ), x₀), Set.mk_mem_prod ⟨le_rfl, Int.cast_le.mpr hle⟩ hx₀⟩
  have hne_int : (Set.Icc lo hi ×ˢ sX).Nonempty := ⟨(lo, x₀), ⟨le_rfl, hle⟩, hx₀⟩
  have hbdd_rel : BddAbove ((fun p : ℝ × X ↦ f (roundToIntIcc lo hi p.1) p.2) ''
      (Set.Icc (lo : ℝ) (hi : ℝ) ×ˢ sX)) := by
    rw [image_uncurry_roundToIntIcc_eq f hle sX]; exact hbdd
  refine le_antisymm
    (csSup_le (hne_rel.image _) (Set.forall_mem_image.mpr fun ⟨z, x⟩ ⟨_, hx⟩ ↦
      le_csSup hbdd ⟨(roundToIntIcc lo hi z, x), ⟨roundToIntIcc_mem_Icc hle z, hx⟩, rfl⟩))
    (csSup_le (hne_int.image _) (Set.forall_mem_image.mpr fun ⟨k, x⟩ ⟨hk, hx⟩ ↦ ?_))
  have hmem : f (roundToIntIcc lo hi (k : ℝ)) x ∈
      (fun p : ℝ × X ↦ f (roundToIntIcc lo hi p.1) p.2) '' (Set.Icc (lo : ℝ) (hi : ℝ) ×ˢ sX) :=
    ⟨((k : ℝ), x), Set.mk_mem_prod ⟨Int.cast_le.mpr hk.1, Int.cast_le.mpr hk.2⟩ hx, rfl⟩
  simpa only [roundToIntIcc_intCast hk, Function.uncurry_apply_pair] using le_csSup hbdd_rel hmem

/-- Piecewise-constant flat interior cells: inside `(k - 1 / 2, k + 1 / 2)` for `k ∈ Set.Icc lo hi`,
`w ↦ f (roundToIntIcc lo hi w) x` has derivative `0`. -/
theorem hasDerivAt_roundToIntIcc_comp_zero {X : Type*} (f : ℤ → X → ℝ) (x : X)
    {lo hi k : ℤ} (hk : k ∈ Set.Icc lo hi) {z : ℝ}
    (hz : z ∈ Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :
    HasDerivAt (fun w : ℝ ↦ f (roundToIntIcc lo hi w) x) 0 z := by
  have hev : (fun w : ℝ ↦ f (roundToIntIcc lo hi w) x) =ᶠ[nhds z] fun _ ↦ f k x :=
    Filter.eventually_of_mem (Ioo_mem_nhds hz.1 hz.2) fun w hw ↦ by
      dsimp only; rw [roundToIntIcc_eq_of_mem_Ioo hk hw]
  exact (hasDerivAt_const z (f k x)).congr_of_eventuallyEq hev

/-- Canonical nearest-element projection onto a finite discrete subset `S : Finset ℝ` (breaking
ties toward the smallest minimizer in `S`, totalized to `0` on `∅`). -/
def nearestInFinset (S : Finset ℝ) (z : ℝ) : ℝ :=
  if hS : S.Nonempty then
    (@Finset.filter ℝ (fun a ↦ |a - z| ≤ S.inf' hS (fun b ↦ |b - z|))
      (Classical.decPred _) S).min'
      (let ⟨a, ha, had⟩ := Finset.exists_mem_eq_inf' hS (fun b ↦ |b - z|)
       ⟨a, (@Finset.mem_filter ℝ _ (Classical.decPred _) S a).mpr ⟨ha, had.symm.le⟩⟩)
  else 0

lemma nearestInFinset_def (S : Finset ℝ) (z : ℝ) :
    nearestInFinset S z =
      if hS : S.Nonempty then
        (@Finset.filter ℝ (fun a ↦ |a - z| ≤ S.inf' hS (fun b ↦ |b - z|))
          (Classical.decPred _) S).min'
          (let ⟨a, ha, had⟩ := Finset.exists_mem_eq_inf' hS (fun b ↦ |b - z|)
           ⟨a, (@Finset.mem_filter ℝ _ (Classical.decPred _) S a).mpr ⟨ha, had.symm.le⟩⟩)
      else 0 := by rfl
@[simp] lemma nearestInFinset_empty (z : ℝ) : nearestInFinset ∅ z = 0 := by
  simp [nearestInFinset_def]
/-- For every nonempty `S : Finset ℝ` and `z : ℝ`, `nearestInFinset S z ∈ S`. -/
theorem nearestInFinset_mem {S : Finset ℝ} (hS : S.Nonempty) (z : ℝ) :
    nearestInFinset S z ∈ S := by
  simp only [nearestInFinset_def, hS, ↓reduceDIte]
  exact ((@Finset.mem_filter ℝ _ (Classical.decPred _) S _).mp (Finset.min'_mem _ _)).1
/-- Nearest-point optimality: for nonempty `S`, `z : ℝ`, and `a ∈ S`,
`|nearestInFinset S z - z| ≤ |a - z|`. -/
theorem abs_nearestInFinset_sub_le {S : Finset ℝ} (hS : S.Nonempty) (z : ℝ) {a : ℝ}
    (ha : a ∈ S) : |nearestInFinset S z - z| ≤ |a - z| := by
  have hmem_filt : nearestInFinset S z ∈
      @Finset.filter ℝ (fun c ↦ |c - z| ≤ S.inf' hS (fun b ↦ |b - z|))
        (Classical.decPred _) S := by
    simp only [nearestInFinset_def, hS, ↓reduceDIte]; exact Finset.min'_mem _ _
  exact (((@Finset.mem_filter ℝ _ (Classical.decPred _) S _).mp hmem_filt).2).trans
    (Finset.inf'_le (fun b ↦ |b - z|) ha)
/-- Exact idempotence of `nearestInFinset` at every point `a ∈ S`. -/
@[simp, grind =]
theorem nearestInFinset_of_mem {S : Finset ℝ} {a : ℝ} (ha : a ∈ S) :
    nearestInFinset S a = a := by
  have hle := abs_nearestInFinset_sub_le ⟨a, ha⟩ a ha
  rw [sub_self, abs_zero] at hle; exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Zero global-optimum loss under `[min S, max S]` box relaxation for nonempty finite discrete
domains `S : Finset ℝ` when `sX` is nonempty and `f` is bounded above. -/
theorem sSup_uncurry_nearestInFinset_eq {X : Type*} (f : ℝ → X → ℝ) {S : Finset ℝ}
    (hS : S.Nonempty) {sX : Set X} (hsX : sX.Nonempty)
    (hbdd : BddAbove (Function.uncurry f '' ((↑S : Set ℝ) ×ˢ sX))) :
    sSup ((fun p : ℝ × X ↦ f (nearestInFinset S p.1) p.2) ''
        (Set.Icc (S.min' hS) (S.max' hS) ×ˢ sX)) =
      sSup (Function.uncurry f '' ((↑S : Set ℝ) ×ˢ sX)) := by
  obtain ⟨x₀, hx₀⟩ := hsX
  have hmin_Icc : S.min' hS ∈ Set.Icc (S.min' hS) (S.max' hS) :=
    ⟨le_rfl, Finset.min'_le S _ (Finset.max'_mem S hS)⟩
  have hne_rel : (Set.Icc (S.min' hS) (S.max' hS) ×ˢ sX).Nonempty :=
    ⟨(S.min' hS, x₀), Set.mk_mem_prod hmin_Icc hx₀⟩
  have hne_S : ((↑S : Set ℝ) ×ˢ sX).Nonempty :=
    ⟨(S.min' hS, x₀), Set.mk_mem_prod (Finset.min'_mem S hS) hx₀⟩
  have hbdd_rel : BddAbove ((fun p : ℝ × X ↦ f (nearestInFinset S p.1) p.2) ''
      (Set.Icc (S.min' hS) (S.max' hS) ×ˢ sX)) := by
    obtain ⟨U, hU⟩ := hbdd
    exact ⟨U, Set.forall_mem_image.mpr fun ⟨z, x⟩ ⟨_, hx⟩ ↦
      hU ⟨(nearestInFinset S z, x), Set.mk_mem_prod (nearestInFinset_mem hS z) hx, rfl⟩⟩
  refine le_antisymm
    (csSup_le (hne_rel.image _) (Set.forall_mem_image.mpr fun ⟨z, x⟩ ⟨_, hx⟩ ↦
      le_csSup hbdd ⟨(nearestInFinset S z, x), Set.mk_mem_prod (nearestInFinset_mem hS z) hx, rfl⟩))
    (csSup_le (hne_S.image _) (Set.forall_mem_image.mpr fun ⟨a, x⟩ ⟨ha, hx⟩ ↦ ?_))
  have ha_mem : a ∈ S := Finset.mem_coe.mp ha
  have ha_Icc : a ∈ Set.Icc (S.min' hS) (S.max' hS) :=
    ⟨Finset.min'_le S a ha_mem, Finset.le_max' S a ha_mem⟩
  have hmem : f (nearestInFinset S a) x ∈
      (fun p : ℝ × X ↦ f (nearestInFinset S p.1) p.2) ''
        (Set.Icc (S.min' hS) (S.max' hS) ×ˢ sX) :=
    ⟨(a, x), Set.mk_mem_prod ha_Icc hx, rfl⟩
  simpa only [nearestInFinset_of_mem ha_mem, Function.uncurry_apply_pair] using
    le_csSup hbdd_rel hmem

/-- Zero derivative inside `(a - δ, a + δ)` when `a ∈ S` is separated by `2 * δ` from `S \ {a}`. -/
theorem hasDerivAt_nearestInFinset_comp_zero {X : Type*} (f : ℝ → X → ℝ) (x : X)
    {S : Finset ℝ} {a δ : ℝ} (ha : a ∈ S) (hsep : ∀ b ∈ S, b ≠ a → 2 * δ ≤ |b - a|) {z : ℝ}
    (hz : z ∈ Set.Ioo (a - δ) (a + δ)) :
    HasDerivAt (fun w : ℝ ↦ f (nearestInFinset S w) x) 0 z := by
  have hev : (fun w : ℝ ↦ f (nearestInFinset S w) x) =ᶠ[nhds z] fun _ ↦ f a x := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hz.1 hz.2) fun w hw ↦ ?_
    have hEq : nearestInFinset S w = a := by
      by_contra hne
      have h2d := hsep _ (nearestInFinset_mem ⟨a, ha⟩ w) hne
      have haw : |a - w| < δ := abs_lt.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
      have hnw := abs_nearestInFinset_sub_le ⟨a, ha⟩ w ha
      have htri := abs_sub_le (nearestInFinset S w) w a
      rw [abs_sub_comm w a] at htri; linarith
    dsimp only; rw [hEq]
  exact (hasDerivAt_const z (f a x)).congr_of_eventuallyEq hev

end BoxRounding

/-! ### 3. Rescaled Validation MAE Hyperparameter Objective (`-MAE / 10^5`) -/

section RescaledMAE

variable {ι : Type*}

/-- Sample mean absolute error $|s|^{-1} \sum_{i \in s} |\mathrm{pred}(i) - \mathrm{target}(i)|$
on a finite validation index set `s : Finset ι` (totalized to `0` on `∅`). -/
def sampleMAEOn (s : Finset ι) (pred target : ι → ℝ) : ℝ :=
  (∑ i ∈ s, |pred i - target i|) / (s.card : ℝ)

/-- Definitional expansion of `sampleMAEOn`. -/
lemma sampleMAEOn_def (s : Finset ι) (pred target : ι → ℝ) :
    sampleMAEOn s pred target = (∑ i ∈ s, |pred i - target i|) / (s.card : ℝ) := by rfl

/-- On an empty validation set `∅`, `sampleMAEOn` evaluates to `0`. -/
@[simp] lemma sampleMAEOn_empty (pred target : ι → ℝ) :
    sampleMAEOn (∅ : Finset ι) pred target = 0 := by
  simp [sampleMAEOn_def]

/-- Nonnegativity of `sampleMAEOn`. -/
theorem sampleMAEOn_nonneg (s : Finset ι) (pred target : ι → ℝ) :
    0 ≤ sampleMAEOn s pred target :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- Exact predictions achieve zero `sampleMAEOn`. -/
@[simp, grind =]
theorem sampleMAEOn_self (s : Finset ι) (target : ι → ℝ) :
    sampleMAEOn s target target = 0 := by
  simp [sampleMAEOn_def]

/-- Symmetry of `sampleMAEOn` in predictions and targets. -/
theorem sampleMAEOn_symm (s : Finset ι) (pred target : ι → ℝ) :
    sampleMAEOn s pred target = sampleMAEOn s target pred := by
  rw [sampleMAEOn_def, sampleMAEOn_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (pred i) (target i)

/-- On a nonempty validation set `s`, `sampleMAEOn s pred target = 0` iff `pred` and `target`
agree on `s`. -/
theorem sampleMAEOn_eq_zero_iff {s : Finset ι} (hs : s.Nonempty) (pred target : ι → ℝ) :
    sampleMAEOn s pred target = 0 ↔ ∀ i ∈ s, pred i = target i := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [sampleMAEOn_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [abs_eq_zero, sub_eq_zero]

/-- Positive homogeneity of `sampleMAEOn` for `0 ≤ c`. -/
theorem sampleMAEOn_const_mul {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (pred target : ι → ℝ) :
    sampleMAEOn s (fun i ↦ c * pred i) (fun i ↦ c * target i) = c * sampleMAEOn s pred target := by
  rw [sampleMAEOn_def, sampleMAEOn_def, ← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]

/-- Rescaled negative validation MAE $-\mathrm{MAE}_s(\mathrm{pred}, \mathrm{target}) / 10^5$
maximized for Walmart XGBoost hyperparameter tuning (Section 4.2.2 line 242). -/
def rescaledMAEObjective (s : Finset ι) (pred target : ι → ℝ) : ℝ :=
  -sampleMAEOn s pred target / (10 ^ 5 : ℝ)

lemma rescaledMAEObjective_def (s : Finset ι) (pred target : ι → ℝ) :
    rescaledMAEObjective s pred target =
      -sampleMAEOn s pred target / (10 ^ 5 : ℝ) := by rfl
@[simp] lemma rescaledMAEObjective_empty (pred target : ι → ℝ) :
    rescaledMAEObjective (∅ : Finset ι) pred target = 0 := by
  rw [rescaledMAEObjective_def, sampleMAEOn_empty]; norm_num
/-- Nonpositivity of `rescaledMAEObjective`. -/
theorem rescaledMAEObjective_nonpos (s : Finset ι) (pred target : ι → ℝ) :
    rescaledMAEObjective s pred target ≤ 0 := by
  rw [rescaledMAEObjective_def]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sampleMAEOn_nonneg s pred target)) (by norm_num)
/-- Zero validation error yields `rescaledMAEObjective s target target = 0`. -/
@[simp, grind =]
theorem rescaledMAEObjective_self (s : Finset ι) (target : ι → ℝ) :
    rescaledMAEObjective s target target = 0 := by
  rw [rescaledMAEObjective_def, sampleMAEOn_self]; norm_num
/-- Symmetry of `rescaledMAEObjective` in predictions and targets. -/
theorem rescaledMAEObjective_symm (s : Finset ι) (pred target : ι → ℝ) :
    rescaledMAEObjective s pred target = rescaledMAEObjective s target pred := by
  rw [rescaledMAEObjective_def, rescaledMAEObjective_def, sampleMAEOn_symm]

/-- On a nonempty validation set `s`, `rescaledMAEObjective s pred target = 0` iff `pred` and
`target` agree on `s`. -/
theorem rescaledMAEObjective_eq_zero_iff {s : Finset ι} (hs : s.Nonempty) (pred target : ι → ℝ) :
    rescaledMAEObjective s pred target = 0 ↔ ∀ i ∈ s, pred i = target i := by
  rw [rescaledMAEObjective_def, div_eq_zero_iff, or_iff_left (by norm_num : (10 ^ 5 : ℝ) ≠ 0),
    neg_eq_zero, sampleMAEOn_eq_zero_iff hs]
/-- Order-reversing correspondence between `rescaledMAEObjective` and `sampleMAEOn`. -/
theorem rescaledMAEObjective_le_rescaledMAEObjective_iff (s : Finset ι)
    (pred₁ pred₂ target : ι → ℝ) :
    rescaledMAEObjective s pred₁ target ≤ rescaledMAEObjective s pred₂ target ↔
      sampleMAEOn s pred₂ target ≤ sampleMAEOn s pred₁ target := by
  rw [rescaledMAEObjective_def, rescaledMAEObjective_def,
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10 ^ 5), neg_le_neg_iff]
/-- Strict order-reversing correspondence between `rescaledMAEObjective` and
`sampleMAEOn`. -/
theorem rescaledMAEObjective_lt_rescaledMAEObjective_iff (s : Finset ι)
    (pred₁ pred₂ target : ι → ℝ) :
    rescaledMAEObjective s pred₁ target < rescaledMAEObjective s pred₂ target ↔
      sampleMAEOn s pred₂ target < sampleMAEOn s pred₁ target := by
  rw [rescaledMAEObjective_def, rescaledMAEObjective_def,
    div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10 ^ 5), neg_lt_neg_iff]
/-- Positive homogeneity of `rescaledMAEObjective` for `0 ≤ c`. -/
theorem rescaledMAEObjective_const_mul {c : ℝ} (hc : 0 ≤ c) (s : Finset ι)
    (pred target : ι → ℝ) :
    rescaledMAEObjective s (fun i ↦ c * pred i) (fun i ↦ c * target i) =
      c * rescaledMAEObjective s pred target := by
  rw [rescaledMAEObjective_def, rescaledMAEObjective_def, sampleMAEOn_const_mul hc]; ring

/-- Hyperparameter tuning equivalence: maximizing `rescaledMAEObjective` over `sΘ` is equivalent to
minimizing validation `sampleMAEOn` over `sΘ`. -/
theorem isMaxOn_rescaledMAEObjective_iff_isMinOn_sampleMAEOn {Θ : Type*} (s : Finset ι)
    (predOf : Θ → ι → ℝ) (target : ι → ℝ) (sΘ : Set Θ) (θStar : Θ) :
    IsMaxOn (fun θ ↦ rescaledMAEObjective s (predOf θ) target) sΘ θStar ↔
      IsMinOn (fun θ ↦ sampleMAEOn s (predOf θ) target) sΘ θStar := by
  simp only [isMaxOn_iff, isMinOn_iff, rescaledMAEObjective_le_rescaledMAEObjective_iff]
/-- Mixed-variable hyperparameter tuning equivalence connecting `IsMixedGlobalMaxOn` over `sA ×ˢ sX`
directly to validation MAE minimization. -/
theorem isMixedGlobalMaxOn_rescaledMAEObjective_iff {A X : Type*} (s : Finset ι)
    (predOf : A → X → ι → ℝ) (target : ι → ℝ) (sA : Set A) (sX : Set X) (pStar : A × X) :
    IsMixedGlobalMaxOn (fun a x ↦ rescaledMAEObjective s (predOf a x) target) sA sX pStar ↔
      pStar ∈ sA ×ˢ sX ∧
        IsMinOn (fun p : A × X ↦ sampleMAEOn s (predOf p.1 p.2) target)
          (sA ×ˢ sX) pStar := by
  rw [isMixedGlobalMaxOn_iff]
  exact and_congr_right' (isMaxOn_rescaledMAEObjective_iff_isMinOn_sampleMAEOn s
    (fun p : A × X ↦ predOf p.1 p.2) target (sA ×ˢ sX) pStar)

end RescaledMAE

/-! ### 4. Absolute Optimality Gap, Adjacent Rolling Average, and Multi-Run Standard Deviation -/

section OptimalityGapAndRolling

/-- Absolute optimality gap $|f^* - y|$ between the global maximum `fStar` and `y`
(Section 4.2.1 line 191 and Figure 2 caption, Section 4.3 line 250). -/
def absOptimalityGap (fStar y : ℝ) : ℝ := |fStar - y|
lemma absOptimalityGap_def (fStar y : ℝ) : absOptimalityGap fStar y = |fStar - y| := by rfl
/-- Nonnegativity of `absOptimalityGap`. -/
theorem absOptimalityGap_nonneg (fStar y : ℝ) : 0 ≤ absOptimalityGap fStar y := abs_nonneg _
/-- Zero gap at `y = fStar`. -/
@[simp, grind =]
theorem absOptimalityGap_self (fStar : ℝ) : absOptimalityGap fStar fStar = 0 := by
  simp [absOptimalityGap_def]
/-- Symmetry of `absOptimalityGap`. -/
theorem absOptimalityGap_symm (fStar y : ℝ) :
    absOptimalityGap fStar y = absOptimalityGap y fStar := abs_sub_comm fStar y
/-- `absOptimalityGap fStar y = 0` holds iff `y = fStar`. -/
theorem absOptimalityGap_eq_zero_iff {fStar y : ℝ} :
    absOptimalityGap fStar y = 0 ↔ y = fStar := by
  rw [absOptimalityGap_def, abs_eq_zero, sub_eq_zero, eq_comm]
/-- On feasible evaluations `y ≤ fStar`, `absOptimalityGap fStar y = fStar - y`. -/
theorem absOptimalityGap_of_le {fStar y : ℝ} (hy : y ≤ fStar) :
    absOptimalityGap fStar y = fStar - y := by
  rw [absOptimalityGap_def, abs_of_nonneg (sub_nonneg.mpr hy)]
/-- Order-reversal on feasible objective values (`y₁ ≤ fStar`, `y₂ ≤ fStar`). -/
theorem absOptimalityGap_le_absOptimalityGap_iff_of_le {fStar y₁ y₂ : ℝ}
    (hy₁ : y₁ ≤ fStar) (hy₂ : y₂ ≤ fStar) :
    absOptimalityGap fStar y₂ ≤ absOptimalityGap fStar y₁ ↔ y₁ ≤ y₂ := by
  rw [absOptimalityGap_of_le hy₁, absOptimalityGap_of_le hy₂]; constructor <;> intro h <;> linarith
/-- Strict order-reversal on feasible objective values (`y₁ ≤ fStar`, `y₂ ≤ fStar`). -/
theorem absOptimalityGap_lt_absOptimalityGap_iff_of_le {fStar y₁ y₂ : ℝ}
    (hy₁ : y₁ ≤ fStar) (hy₂ : y₂ ≤ fStar) :
    absOptimalityGap fStar y₂ < absOptimalityGap fStar y₁ ↔ y₁ < y₂ := by
  rw [absOptimalityGap_of_le hy₁, absOptimalityGap_of_le hy₂]; constructor <;> intro h <;> linarith
/-- Along any monotone running-best trajectory bounded above by `fStar`, the absolute optimality
gap is antitone in `t`. -/
theorem antitone_absOptimalityGap_comp {fStar : ℝ} {bestTraj : ℕ → ℝ}
    (hmono : Monotone bestTraj) (hle : ∀ t, bestTraj t ≤ fStar) :
    Antitone (fun t ↦ absOptimalityGap fStar (bestTraj t)) :=
  fun t₁ t₂ ht ↦ (absOptimalityGap_le_absOptimalityGap_iff_of_le (hle t₁) (hle t₂)).mpr (hmono ht)

/-- Forward adjacent `W`-point rolling average $W^{-1} \sum_{j = 0}^{W - 1} \mathrm{traj}(t + j)$
(totalized to `0` at `W = 0`; `W = 50` in Figures 2 and 3, Section 4.3 lines 250 and 257). -/
def rollingWindowAvg (W : ℕ) (traj : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ j ∈ Finset.range W, traj (t + j)) / (W : ℝ)
lemma rollingWindowAvg_def (W : ℕ) (traj : ℕ → ℝ) (t : ℕ) :
    rollingWindowAvg W traj t = (∑ j ∈ Finset.range W, traj (t + j)) / (W : ℝ) := by rfl
@[simp, grind =] lemma rollingWindowAvg_zero (traj : ℕ → ℝ) (t : ℕ) :
    rollingWindowAvg 0 traj t = 0 := by simp [rollingWindowAvg_def]
@[simp, grind =] lemma rollingWindowAvg_one (traj : ℕ → ℝ) (t : ℕ) :
    rollingWindowAvg 1 traj t = traj t := by simp [rollingWindowAvg_def]
/-- At `t = 0`, `rollingWindowAvg (W + 1) traj 0` coincides with `runningRewardAvg traj W`. -/
theorem rollingWindowAvg_zero_step_succ (W : ℕ) (traj : ℕ → ℝ) :
    rollingWindowAvg (W + 1) traj 0 = runningRewardAvg traj W := by
  rw [rollingWindowAvg_def, runningRewardAvg_def]; simp only [zero_add, Nat.cast_add, Nat.cast_one]
/-- On positive window width `0 < W`, `rollingWindowAvg W` preserves constant trajectories. -/
theorem rollingWindowAvg_const {W : ℕ} (hW : 0 < W) (c : ℝ) (t : ℕ) :
    rollingWindowAvg W (fun _ ↦ c) t = c := by
  rw [rollingWindowAvg_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hW.ne')]
/-- Pointwise monotonicity of `rollingWindowAvg W` in `traj`. -/
theorem rollingWindowAvg_mono (W : ℕ) {traj₁ traj₂ : ℕ → ℝ} (hle : ∀ k, traj₁ k ≤ traj₂ k)
    (t : ℕ) : rollingWindowAvg W traj₁ t ≤ rollingWindowAvg W traj₂ t := by
  rw [rollingWindowAvg_def, rollingWindowAvg_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hle (t + j)) (Nat.cast_nonneg W)

/-- Guarded interval enclosure: for `0 < W`, `traj (t + j) ∈ Set.Icc lo hi` across `j < W` implies
`rollingWindowAvg W traj t ∈ Set.Icc lo hi`. -/
theorem rollingWindowAvg_mem_Icc {W : ℕ} (hW : 0 < W) {traj : ℕ → ℝ} {lo hi : ℝ} {t : ℕ}
    (hmem : ∀ j < W, traj (t + j) ∈ Set.Icc lo hi) :
    rollingWindowAvg W traj t ∈ Set.Icc lo hi := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  rw [rollingWindowAvg_def]
  refine ⟨(le_div_iff₀ hW_pos).mpr ?_, (div_le_iff₀ hW_pos).mpr ?_⟩
  · calc
      lo * (W : ℝ) = ∑ _j ∈ Finset.range W, lo := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.range W, traj (t + j) :=
        Finset.sum_le_sum fun j hj ↦ (hmem j (Finset.mem_range.mp hj)).1
  · calc
      ∑ j ∈ Finset.range W, traj (t + j) ≤ ∑ _j ∈ Finset.range W, hi :=
        Finset.sum_le_sum fun j hj ↦ (hmem j (Finset.mem_range.mp hj)).2
      _ = hi * (W : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Exact one-step sliding-window difference replacing `traj t` by `traj (t + W)`. -/
theorem rollingWindowAvg_succ_sub (W : ℕ) (traj : ℕ → ℝ) (t : ℕ) :
    rollingWindowAvg W traj (t + 1) - rollingWindowAvg W traj t =
      (traj (t + W) - traj t) / (W : ℝ) := by
  rw [rollingWindowAvg_def, rollingWindowAvg_def, ← sub_div]; congr 1
  have h1 := Finset.sum_range_succ (fun j ↦ traj (t + j)) W
  have h2 := Finset.sum_range_succ' (fun j ↦ traj (t + j)) W
  have hshift : (∑ j ∈ Finset.range W, traj (t + (j + 1))) =
      ∑ j ∈ Finset.range W, traj (t + 1 + j) :=
    Finset.sum_congr rfl fun j _ ↦ congrArg traj (by omega)
  rw [add_zero, hshift] at h2; linarith

private lemma tendsto_sum_range_shift (W : ℕ) {traj : ℕ → ℝ} {L : ℝ}
    (htend : Filter.Tendsto traj Filter.atTop (nhds L)) :
    Filter.Tendsto (fun t ↦ ∑ j ∈ Finset.range W, traj (t + j))
      Filter.atTop (nhds ((W : ℝ) * L)) := by
  induction W with
  | zero => simp
  | succ n ih =>
    have hlast : Filter.Tendsto (fun t ↦ traj (t + n)) Filter.atTop (nhds L) :=
      htend.comp (Filter.tendsto_add_atTop_nat n)
    simpa only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_one_mul] using ih.add hlast

/-- Convergence preservation: for `0 < W`, `traj → L` implies `rollingWindowAvg W traj → L`. -/
theorem tendsto_rollingWindowAvg_atTop {W : ℕ} (hW : 0 < W) {traj : ℕ → ℝ} {L : ℝ}
    (htend : Filter.Tendsto traj Filter.atTop (nhds L)) :
    Filter.Tendsto (rollingWindowAvg W traj) Filter.atTop (nhds L) := by
  have hdiv := (tendsto_sum_range_shift W htend).div_const (W : ℝ)
  rw [mul_div_cancel_left₀ L (Nat.cast_ne_zero.mpr hW.ne')] at hdiv
  exact hdiv.congr fun t ↦ (rollingWindowAvg_def W traj t).symm
/-- Specialization of `tendsto_rollingWindowAvg_atTop` to `W = 50` (Figures 2 and 3). -/
theorem tendsto_rollingWindowAvg_fifty_atTop {traj : ℕ → ℝ} {L : ℝ}
    (htend : Filter.Tendsto traj Filter.atTop (nhds L)) :
    Filter.Tendsto (rollingWindowAvg 50 traj) Filter.atTop (nhds L) :=
  tendsto_rollingWindowAvg_atTop (by decide : 0 < 50) htend

end OptimalityGapAndRolling

section MultiRunDispersion

/-- Empirical mean $R^{-1} \sum_i \mathrm{runs}_i$ across `R` random-seed runs (`R = 5, 10`). -/
def runSampleMean {R : ℕ} (runs : Fin R → ℝ) : ℝ := (∑ i : Fin R, runs i) / (R : ℝ)
/-- Empirical population-normalized variance $R^{-1} \sum_i (\mathrm{runs}_i - \mu)^2$. -/
def runSampleVar {R : ℕ} (runs : Fin R → ℝ) : ℝ :=
  (∑ i : Fin R, (runs i - runSampleMean runs) ^ 2) / (R : ℝ)
/-- Empirical sample standard deviation $\sqrt{\mathrm{runSampleVar}(\mathrm{runs})}$ across `R`
random-seed runs (Figure 4 and Section 4.3 line 277). -/
def runSampleStd {R : ℕ} (runs : Fin R → ℝ) : ℝ := Real.sqrt (runSampleVar runs)

lemma runSampleMean_def {R : ℕ} (runs : Fin R → ℝ) :
    runSampleMean runs = (∑ i : Fin R, runs i) / (R : ℝ) := by rfl
lemma runSampleVar_def {R : ℕ} (runs : Fin R → ℝ) :
    runSampleVar runs = (∑ i : Fin R, (runs i - runSampleMean runs) ^ 2) / (R : ℝ) := by rfl
lemma runSampleStd_def {R : ℕ} (runs : Fin R → ℝ) :
    runSampleStd runs = Real.sqrt (runSampleVar runs) := by rfl

/-- Exact bridge identifying `runSampleMean` with `ProbabilityTheory.sampleMean` on `Fin R`. -/
theorem runSampleMean_eq_sampleMean {R : ℕ} (runs : Fin R → ℝ) :
    runSampleMean runs = ProbabilityTheory.sampleMean runs := by
  rw [runSampleMean_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
/-- Exact bridge identifying `runSampleVar` with `ProbabilityTheory.sampleVariance` on `Fin R`. -/
theorem runSampleVar_eq_sampleVariance {R : ℕ} (runs : Fin R → ℝ) :
    runSampleVar runs = ProbabilityTheory.sampleVariance runs := by
  rw [runSampleVar_def, runSampleMean_eq_sampleMean, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, Fintype.card_fin]
/-- Exact bridge identifying `runSampleStd` with `ProbabilityTheory.sampleStdDev` on `Fin R`. -/
theorem runSampleStd_eq_sampleStdDev {R : ℕ} (runs : Fin R → ℝ) :
    runSampleStd runs = ProbabilityTheory.sampleStdDev runs := by
  rw [runSampleStd_def, runSampleVar_eq_sampleVariance, ProbabilityTheory.sampleStdDev_def]

@[simp, grind =] lemma runSampleMean_zero (runs : Fin 0 → ℝ) : runSampleMean runs = 0 := by
  simp [runSampleMean_def]
@[simp, grind =] lemma runSampleVar_zero (runs : Fin 0 → ℝ) : runSampleVar runs = 0 := by
  simp [runSampleVar_def]
@[simp, grind =] lemma runSampleStd_zero (runs : Fin 0 → ℝ) : runSampleStd runs = 0 := by
  simp [runSampleStd_def]

/-- For `0 < R`, `runSampleMean` of `fun _ ↦ c` equals `c`. -/
theorem runSampleMean_const {R : ℕ} (hR : 0 < R) (c : ℝ) :
    runSampleMean (fun _ : Fin R ↦ c) = c := by
  rw [runSampleMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hR.ne')]
/-- Nonnegativity of `runSampleVar`. -/
theorem runSampleVar_nonneg {R : ℕ} (runs : Fin R → ℝ) : 0 ≤ runSampleVar runs :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg R)
/-- Nonnegativity of `runSampleStd`. -/
theorem runSampleStd_nonneg {R : ℕ} (runs : Fin R → ℝ) : 0 ≤ runSampleStd runs :=
  Real.sqrt_nonneg _
/-- Squaring `runSampleStd` recovers `runSampleVar`. -/
@[simp, grind =]
theorem runSampleStd_sq {R : ℕ} (runs : Fin R → ℝ) : runSampleStd runs ^ 2 = runSampleVar runs := by
  rw [runSampleStd_def]; exact Real.sq_sqrt (runSampleVar_nonneg runs)

/-- Shift equivariance of `runSampleMean` for `0 < R`. -/
theorem runSampleMean_add_const {R : ℕ} (hR : 0 < R) (runs : Fin R → ℝ) (c : ℝ) :
    runSampleMean (fun i ↦ runs i + c) = runSampleMean runs + c := by
  rw [runSampleMean_def, runSampleMean_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hR.ne')]
/-- Shift invariance of `runSampleVar` for `0 < R`. -/
theorem runSampleVar_add_const {R : ℕ} (hR : 0 < R) (runs : Fin R → ℝ) (c : ℝ) :
    runSampleVar (fun i ↦ runs i + c) = runSampleVar runs := by
  rw [runSampleVar_def, runSampleVar_def, runSampleMean_add_const hR]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Shift invariance of `runSampleStd` for `0 < R`. -/
theorem runSampleStd_add_const {R : ℕ} (hR : 0 < R) (runs : Fin R → ℝ) (c : ℝ) :
    runSampleStd (fun i ↦ runs i + c) = runSampleStd runs := by
  rw [runSampleStd_def, runSampleStd_def, runSampleVar_add_const hR]
/-- Scale homogeneity of `runSampleStd` under any scalar `a : ℝ`. -/
theorem runSampleStd_const_mul_abs {R : ℕ} (a : ℝ) (runs : Fin R → ℝ) :
    runSampleStd (fun i ↦ a * runs i) = |a| * runSampleStd runs := by
  rw [runSampleStd_eq_sampleStdDev, runSampleStd_eq_sampleStdDev,
    ProbabilityTheory.sampleStdDev_const_mul]
/-- Positive scale homogeneity of `runSampleStd` for `0 ≤ a`. -/
theorem runSampleStd_const_mul {R : ℕ} {a : ℝ} (ha : 0 ≤ a) (runs : Fin R → ℝ) :
    runSampleStd (fun i ↦ a * runs i) = a * runSampleStd runs := by
  rw [runSampleStd_const_mul_abs, abs_of_nonneg ha]

/-- Optimality-gap dispersion invariance for `0 < R` and feasible terminal runs
`∀ i, runs i ≤ fStar`. -/
theorem runSampleStd_absOptimalityGap_of_le {R : ℕ} (hR : 0 < R) {fStar : ℝ} {runs : Fin R → ℝ}
    (hle : ∀ i : Fin R, runs i ≤ fStar) :
    runSampleStd (fun i ↦ absOptimalityGap fStar (runs i)) = runSampleStd runs := by
  have hfun : (fun i : Fin R ↦ absOptimalityGap fStar (runs i)) =
      fun i : Fin R ↦ (-1 : ℝ) * runs i + fStar := by
    ext i; rw [absOptimalityGap_of_le (hle i)]; ring
  rw [hfun, runSampleStd_add_const hR, runSampleStd_const_mul_abs]; norm_num

/-- Finite-sample Chebyshev / maximum-deviation bound `|runs i - μ| ≤ √R * runSampleStd runs`. -/
theorem abs_sub_runSampleMean_le {R : ℕ} (runs : Fin R → ℝ) (i : Fin R) :
    |runs i - runSampleMean runs| ≤ Real.sqrt (R : ℝ) * runSampleStd runs := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr i.pos
  have hsq : |runs i - runSampleMean runs| ^ 2 ≤ (Real.sqrt (R : ℝ) * runSampleStd runs) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hR_pos.le, runSampleStd_sq, runSampleVar_def,
      mul_div_cancel₀ _ hR_pos.ne']
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (runs j - runSampleMean runs))
      (Finset.mem_univ i)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (runSampleStd_nonneg runs))
/-- Guarded `Finset.sup'` maximum-deviation bound across all `R` seeds for `0 < R`. -/
theorem sup_abs_sub_runSampleMean_le {R : ℕ} (hR : 0 < R) (runs : Fin R → ℝ) :
    Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun i ↦ |runs i - runSampleMean runs|) ≤
      Real.sqrt (R : ℝ) * runSampleStd runs :=
  Finset.sup'_le _ _ fun i _ ↦ abs_sub_runSampleMean_le runs i

/-- Zero-dispersion stability characterization (Section 4.3 line 277): for `0 < R`,
`runSampleStd runs = 0` holds iff all `R` random-seed runs achieve the exact same value. -/
theorem runSampleStd_eq_zero_iff {R : ℕ} (hR : 0 < R) (runs : Fin R → ℝ) :
    runSampleStd runs = 0 ↔ ∀ i j : Fin R, runs i = runs j := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [runSampleStd_def, Real.sqrt_eq_zero (runSampleVar_nonneg runs), runSampleVar_def,
    div_eq_zero_iff, or_iff_left hR_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro hall i j
    have hi := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
    have hj := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j (Finset.mem_univ j)))
    exact hi.trans hj.symm
  · intro hpair i _
    have hconst : runs = fun _ : Fin R ↦ runs ⟨0, hR⟩ := funext fun j ↦ hpair j ⟨0, hR⟩
    rw [hconst, runSampleMean_const hR]; norm_num

/-- Strict dispersion positivity characterization for `0 < R`. -/
theorem runSampleStd_pos_iff {R : ℕ} (hR : 0 < R) (runs : Fin R → ℝ) :
    0 < runSampleStd runs ↔ ∃ i j : Fin R, runs i ≠ runs j := by
  have hne : runSampleStd runs ≠ 0 ↔ ∃ i j : Fin R, runs i ≠ runs j := by
    have h := not_congr (runSampleStd_eq_zero_iff hR runs); push Not at h; exact h
  rw [← hne]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (runSampleStd_nonneg runs) h.symm⟩

end MultiRunDispersion

/-! ### 5. Joint Non-Degenerate Evaluation Witness -/

section NondegenerateWitness

/-- Joint non-degenerate evaluation witness simultaneously instantiating `shekelTen` (`d = 2,
m = 11`, `121 < 14641`), `sinePermBench` on rational grid `{1, 2, 3}`, `roundToIntIcc 0 10` on
`shekelSearchRegion`, `rescaledMAEObjective` on `Fin 4` validation data, and `rollingWindowAvg 50`
with `runSampleStd` on `Fin 5` and `Fin 10`. -/
theorem evaluation_metrics_nondegenerate_witness :
    let ShekelDisc := {k : ℤ // k ∈ Finset.Icc (0 : ℤ) 10} × {k : ℤ // k ∈ Finset.Icc (0 : ℤ) 10}
    let Gshekel : Fin 2 → Finset ℝ := fun _ ↦ (Finset.Icc (0 : ℤ) 10).image ((↑) : ℤ → ℝ)
    let gxSine : Finset ℚ := {1, 2, 3}
    let salesTarget : Fin 4 → ℝ := ![100000, 200000, 150000, 250000]
    let salesPred₁ : Fin 4 → ℝ := ![110000, 190000, 160000, 220000]
    let salesPred₂ : Fin 4 → ℝ := ![105000, 195000, 150000, 240000]
    let gapTraj : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
    let runs5Opt : Fin 5 → ℝ := fun _ ↦ sinePermMaxVal
    let runs5Base : Fin 5 → ℝ := ![10, 9, 8, 10, 8]
    let runs10Hyb : Fin 10 → ℝ := ![-1, -1, -2, -1, -1, -1, -2, -1, -1, -1]
    let runs10Base : Fin 10 → ℝ := ![-1, -5, -2, -6, -1, -5, -2, -6, -1, -5]
    (Fintype.card ShekelDisc = 121 ∧
      Fintype.card (DiscretizedActionSpace ShekelDisc Gshekel) = 14641 ∧
      sSup (shekelTen '' shekelIntGrid) < sSup (shekelTen '' shekelSearchRegion)) ∧
    sSup ((fun p : (SinePermToken × SinePermToken × SinePermToken) × ℝ × ℝ ↦
        sinePermBench p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) ''
      (Set.univ ×ˢ ((↑(gxSine.image ((↑) : ℚ → ℝ)) : Set ℝ) ×ˢ Set.Icc (1 / 10) 5))) <
        sinePermMaxVal ∧
    ((∀ w : Fin 4 → ℝ, (∀ j, w j ∈ Set.Icc (0 : ℝ) 10) →
        ![((roundToIntIcc 0 10 (w 0) : ℤ) : ℝ), ((roundToIntIcc 0 10 (w 1) : ℤ) : ℝ),
          w 2, w 3] ∈ shekelSearchRegion) ∧
      roundToIntIcc 0 10 (41 / 10) = 4 ∧
      HasDerivAt
        (fun z : ℝ ↦ shekelTen ![((roundToIntIcc 0 10 z : ℤ) : ℝ), 4, 4, 4]) 0 (41 / 10)) ∧
    (rescaledMAEObjective Finset.univ salesPred₁ salesTarget = -3 / 20 ∧
      rescaledMAEObjective Finset.univ salesPred₂ salesTarget = -1 / 20 ∧
      rescaledMAEObjective Finset.univ salesPred₁ salesTarget <
        rescaledMAEObjective Finset.univ salesPred₂ salesTarget) ∧
    (rollingWindowAvg 50 gapTraj 1 < rollingWindowAvg 50 gapTraj 0 ∧
      Filter.Tendsto (rollingWindowAvg 50 gapTraj) Filter.atTop (nhds 0) ∧
      runSampleStd runs5Opt = 0 ∧
      0 < runSampleStd runs5Base ∧
      0 < runSampleStd runs10Hyb ∧
      runSampleStd runs10Hyb < runSampleStd runs10Base) := by
  intro ShekelDisc Gshekel gxSine salesTarget salesPred₁ salesPred₂ gapTraj runs5Opt runs5Base
    runs10Hyb runs10Base
  have hIcc11 : (Finset.Icc (0 : ℤ) 10).card = 11 := by decide
  have hShekelDisc_card : Fintype.card ShekelDisc = 121 := by
    dsimp only [ShekelDisc]; rw [Fintype.card_prod, Fintype.card_coe, hIcc11]
  have hGshekel_card : ∀ i : Fin 2, (Gshekel i).card = 11 := fun _ ↦ by
    dsimp only [Gshekel]; rw [Finset.card_image_of_injective _ Int.cast_injective, hIcc11]
  have hDisc14641 : Fintype.card (DiscretizedActionSpace ShekelDisc Gshekel) = 14641 := by
    rw [card_discretizedActionSpace_const_card Gshekel hGshekel_card, hShekelDisc_card]; norm_num
  have hSineGap :
      sSup ((fun p : (SinePermToken × SinePermToken × SinePermToken) × ℝ × ℝ ↦
          sinePermBench p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) ''
        (Set.univ ×ˢ ((↑(gxSine.image ((↑) : ℚ → ℝ)) : Set ℝ) ×ˢ Set.Icc (1 / 10) 5))) <
          sinePermMaxVal := by
    refine sinePermBench_ratGrid_max_lt_sinePermMaxVal ⟨1, by simp [gxSine]⟩ (fun q hq ↦ ?_)
      isCompact_Icc ⟨1, by norm_num⟩ Set.Subset.rfl
    simp only [gxSine, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  have hRoundMem : ∀ w : Fin 4 → ℝ, (∀ j, w j ∈ Set.Icc (0 : ℝ) 10) →
      ![((roundToIntIcc 0 10 (w 0) : ℤ) : ℝ), ((roundToIntIcc 0 10 (w 1) : ℤ) : ℝ),
        w 2, w 3] ∈ shekelSearchRegion := fun w hw ↦ by
    rw [mem_shekelSearchRegion_iff]
    exact ⟨⟨roundToIntIcc 0 10 (w 0), roundToIntIcc_mem_Icc (by decide) (w 0), rfl⟩,
      ⟨roundToIntIcc 0 10 (w 1), roundToIntIcc_mem_Icc (by decide) (w 1), rfl⟩, hw 2, hw 3⟩
  have hRound41 : roundToIntIcc 0 10 (41 / 10) = 4 :=
    roundToIntIcc_eq_of_mem_Ioo (k := 4) ⟨by decide, by decide⟩ ⟨by norm_num, by norm_num⟩
  have hDeriv41 :
      HasDerivAt
        (fun z : ℝ ↦ shekelTen ![((roundToIntIcc 0 10 z : ℤ) : ℝ), 4, 4, 4]) 0 (41 / 10) :=
    hasDerivAt_roundToIntIcc_comp_zero (fun k (_ : Unit) ↦ shekelTen ![(k : ℝ), 4, 4, 4]) ()
      (k := 4) ⟨by decide, by decide⟩ ⟨by norm_num, by norm_num⟩
  have hMAE₁ : rescaledMAEObjective Finset.univ salesPred₁ salesTarget = -3 / 20 := by
    rw [rescaledMAEObjective_def, sampleMAEOn_def, Fin.sum_univ_four,
      Finset.card_univ, Fintype.card_fin]; norm_num [salesPred₁, salesTarget]
  have hMAE₂ : rescaledMAEObjective Finset.univ salesPred₂ salesTarget = -1 / 20 := by
    rw [rescaledMAEObjective_def, sampleMAEOn_def, Fin.sum_univ_four,
      Finset.card_univ, Fintype.card_fin]; norm_num [salesPred₂, salesTarget]
  have hRollDec : rollingWindowAvg 50 gapTraj 1 < rollingWindowAvg 50 gapTraj 0 := by
    have hdiff := rollingWindowAvg_succ_sub 50 gapTraj 0
    have hlt : gapTraj 50 < gapTraj 0 := by norm_num [gapTraj]
    have hneg : (gapTraj (0 + 50) - gapTraj 0) / (50 : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by simpa using sub_neg.mpr hlt) (by norm_num)
    linarith
  have hGapTend : Filter.Tendsto gapTraj Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have hRollTend : Filter.Tendsto (rollingWindowAvg 50 gapTraj) Filter.atTop (nhds 0) :=
    tendsto_rollingWindowAvg_fifty_atTop hGapTend
  have hStd5Opt : runSampleStd runs5Opt = 0 :=
    (runSampleStd_eq_zero_iff (by decide : 0 < 5) runs5Opt).mpr fun _ _ ↦ rfl
  have hStd5Base : 0 < runSampleStd runs5Base :=
    (runSampleStd_pos_iff (by decide : 0 < 5) runs5Base).mpr ⟨0, 1, by norm_num [runs5Base]⟩
  have hStd10Hyb_pos : 0 < runSampleStd runs10Hyb :=
    (runSampleStd_pos_iff (by decide : 0 < 10) runs10Hyb).mpr ⟨0, 2, by norm_num [runs10Hyb]⟩
  have hSum10 : ∀ g : Fin 10 → ℝ,
      ∑ i : Fin 10, g i =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := fun g ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + 0))))))))) = _
    ring
  have hVar10Hyb : runSampleVar runs10Hyb = 4 / 25 := by
    have hmean : runSampleMean runs10Hyb = -6 / 5 := by
      rw [runSampleMean_def, hSum10]; norm_num [runs10Hyb]
    rw [runSampleVar_def, hmean, hSum10]; norm_num [runs10Hyb]
  have hVar10Base : runSampleVar runs10Base = 106 / 25 := by
    have hmean : runSampleMean runs10Base = -17 / 5 := by
      rw [runSampleMean_def, hSum10]; norm_num [runs10Base]
    rw [runSampleVar_def, hmean, hSum10]; norm_num [runs10Base]
  have hStd10Lt : runSampleStd runs10Hyb < runSampleStd runs10Base := by
    rw [runSampleStd_def, runSampleStd_def, hVar10Hyb, hVar10Base]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨⟨hShekelDisc_card, hDisc14641, shekelTen_intGrid_sSup_lt_shekelSearchRegion.2⟩,
    hSineGap, ⟨hRoundMem, hRound41, hDeriv41⟩,
    ⟨hMAE₁, hMAE₂, by rw [hMAE₁, hMAE₂]; norm_num⟩,
    ⟨hRollDec, hRollTend, hStd5Opt, hStd5Base, hStd10Hyb_pos, hStd10Lt⟩⟩

end NondegenerateWitness

end Papers.arxiv_2405_20500.Optimization

end
end
