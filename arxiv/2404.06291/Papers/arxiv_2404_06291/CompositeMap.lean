module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanjing Bao, Rachel Kuske, Daniil
   Yurchenko, Igor Belykh, "Computer-Assisted Global Analysis for Vibro-Impact Dynamics: A
   Reduced Smooth Maps Approach", arXiv:2404.06291, https://arxiv.org/abs/2404.06291. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Composite Piecewise-Polynomial Return Map for the Vibro-Impact Pair Model

Formalization of the composite approximate return map $\mathcal{M}$ for the non-dimensionalized
vibro-impact (VI) pair model from Lanjing Bao, Rachel Kuske, Daniil Yurchenko, and Igor Belykh,
*Computer-assisted global analysis for vibro-impact dynamics: a reduced smooth maps approach*
(`arXiv:2404.06291`).

## Main declarations

- **Diagonal proximity filter and approximation error metrics**:
  - `Papers.arxiv_2404_06291.diagonalFilter`, `Papers.arxiv_2404_06291.diagonalFilterUnion`,
    `Papers.arxiv_2404_06291.vibroDefaultDelta`:
    state-space filter selecting nonzero coordinates whose return-map ratios lie strictly within
    $(1 / \delta, \delta)$ on both components, together with its parameter union over
    $d \in [26/100, 35/100]$ and default threshold $\delta = 6/5$.
  - `Papers.arxiv_2404_06291.one_lt_of_mem_diagonalFilter`,
    `Papers.arxiv_2404_06291.diagonalFilter_eq_empty_of_le_one`,
    `Papers.arxiv_2404_06291.diagonalFilter_mono`,
    `Papers.arxiv_2404_06291.diagonalFilterUnion_mono`,
    `Papers.arxiv_2404_06291.mem_diagonalFilter_of_fixedPt`,
    `Papers.arxiv_2404_06291.mem_diagonalFilter_iff_of_fixedPt`:
    sharp threshold characterization, monotonicity in $\delta$, and nonzero fixed-point inclusion.
  - `Papers.arxiv_2404_06291.sampleMean`, `Papers.arxiv_2404_06291.sse`,
    `Papers.arxiv_2404_06291.sst`, `Papers.arxiv_2404_06291.rSquared`:
    finite-sample mean, summation squared error ($\mathrm{SSE}$), summation squared total
    ($\mathrm{SST}$), and coefficient of determination $R^2 = 1 - \mathrm{SSE} / \mathrm{SST}$ on
    `Fin n → ℝ`, with `Papers.arxiv_2404_06291.sse_nonneg`,
    `Papers.arxiv_2404_06291.sse_eq_zero_iff`, `Papers.arxiv_2404_06291.sst_nonneg`,
    `Papers.arxiv_2404_06291.rSquared_le_one`, and `Papers.arxiv_2404_06291.rSquared_eq_one_iff`.
- **Exact rational polynomial approximations and separability**:
  - `Papers.arxiv_2404_06291.r1CoeffA`, `Papers.arxiv_2404_06291.r1CoeffB`,
    `Papers.arxiv_2404_06291.mapF1`, `Papers.arxiv_2404_06291.mapG1`:
    coupled bivariate cubic-quadratic return map $(f_1, g_1)$ on $\mathcal{R}_1$.
  - `Papers.arxiv_2404_06291.r2CoeffA`, `Papers.arxiv_2404_06291.r2CoeffB`,
    `Papers.arxiv_2404_06291.mapF2`, `Papers.arxiv_2404_06291.mapG2`:
    separable quintic return map $(f_2, g_2)$ on $\mathcal{R}_2$.
  - `Papers.arxiv_2404_06291.r3CoeffA`, `Papers.arxiv_2404_06291.r3CoeffB`,
    `Papers.arxiv_2404_06291.mapF3`, `Papers.arxiv_2404_06291.mapG3`:
    $d$-independent bivariate quintic return map $(f_3, g_3)$ on $\mathcal{R}_3$.
  - `Papers.arxiv_2404_06291.r4CoeffA`, `Papers.arxiv_2404_06291.r4CoeffB`,
    `Papers.arxiv_2404_06291.mapF4`, `Papers.arxiv_2404_06291.mapG4`:
    separable degree-$(8, 4)$ return map $(f_4, g_4)$ on $\mathcal{R}_4$.
  - `Papers.arxiv_2404_06291.r5CoeffA`, `Papers.arxiv_2404_06291.r5CoeffB`,
    `Papers.arxiv_2404_06291.mapF5`, `Papers.arxiv_2404_06291.mapG5`:
    separable modulus-quartic and cubic return map $(f_5, g_5)$ on $\mathcal{R}_5$.
  - `Papers.arxiv_2404_06291.IsSeparableMap`: planar coordinate-decoupling predicate distinguishing
    separable transient approximations ($\mathcal{R}_2, \mathcal{R}_4, \mathcal{R}_5$) from coupled
    2D maps ($\mathcal{R}_1, \mathcal{R}_3$).
- **State-space partition, composite map, and cobweb validation**:
  - `Papers.arxiv_2404_06291.resetRegion`, `Papers.arxiv_2404_06291.regionR1`,
    `Papers.arxiv_2404_06291.regionR2`, `Papers.arxiv_2404_06291.regionR3`,
    `Papers.arxiv_2404_06291.regionR4`, `Papers.arxiv_2404_06291.regionR5`,
    `Papers.arxiv_2404_06291.pairwiseDisjoint_stateRegions`:
    six pairwise disjoint state-space regions and coordinate-projection overlap witnesses between
    $\mathcal{R}_1$ and $\mathcal{R}_2$.
  - `Papers.arxiv_2404_06291.compositeMap` and
    `Papers.arxiv_2404_06291.compositeMap_of_mem_resetRegion`,
    `compositeMap_of_mem_regionR1`..`compositeMap_of_mem_regionR5`:
    piecewise composite return map $\mathcal{M}$ and exact region-wise evaluation formulas,
    together with benchmark state-membership and cobweb navigation theorems.

## Source correspondence

- `SIADS_computer_assisted_global_analysis.tex`:
  - Section 4 (`\label{S4algorithm}`, `\label{S4.1}`, `\label{S4.2}`):
    `\eqref{compositemapM}` (`compositeMap`), `\label{separable}` (`IsSeparableMap`,
    `isSeparableMap_regionR2Map`, `isSeparableMap_regionR4Map`, `isSeparableMap_regionR5Map`),
    `\eqref{r1uniond}` (`diagonalFilter`, `diagonalFilterUnion`, `vibroDefaultDelta`),
    `\eqref{cubic2dv}`–`\eqref{cubic2dp}` (`mapF1`, `mapG1`), `\eqref{r2map}` (`mapF2`, `mapG2`),
    `\label{R1R2overlap}` (`disjoint_regionR1_regionR2`,
    `fst_image_regionR1_inter_regionR2_nonempty`, `snd_image_regionR1_inter_regionR2_nonempty`).
  - Section 5 (`\label{S5validation}`, `\label{test}`, `\label{glosmallic}`):
    `not_isSeparableMap_regionR1Map`, `not_isSeparableMap_regionR3Map`,
    `mem_regionR3_benchmark_initial`, `mem_regionR4_benchmark_pi_div_two`.
- `SIADS_Appendix.tex`:
  - Appendix A.3 (`\label{appendix-R1}`, `\label{TableDeltaErr}`):
    `diagonalFilter_mono`, `diagonalFilterUnion_mono`, `sampleMean`, `sse`, `sst`, `rSquared`,
    `sse_nonneg`, `sse_eq_zero_iff`, `sst_nonneg`, `rSquared_le_one`, `rSquared_eq_one_iff`.
  - Appendices A.4–A.6 (`\label{appR2}`, `\label{AppR4}`, `\eqref{R4eqn}`, `\label{appendixR3}`,
    `\eqref{Apr3eqn}`, `\label{AppendixR5}`, `\eqref{R5eqn}`):
    `regionR2`..`regionR5`, `mapF3`..`mapG5`, `mapF5_nonneg`.
  - Appendix A.7 (`\label{algo_code}`): `resetRegion`, `regionR1`, `compositeMap`,
    `compositeMap_of_mem_resetRegion`,
    `compositeMap_of_mem_regionR1`..`compositeMap_of_mem_regionR5`.
  - Appendix A.8 (`\label{NaviFig13}`): `mem_regionR4_cobweb_step1`, `mem_regionR2_cobweb_step2`,
    `mem_regionR1_cobweb_step3`, `mem_regionR1_cobweb_step4`,
    `mem_regionR1_compositeMap_cobweb_step3`, and projection-overlap disambiguation lemmas.
- `Supplements_computer_assisted_global_analysis.tex`:
  - Section II (`\label{coefficients}`, `\eqref{region1_eqn}`, `\eqref{Supr2eqn}`,
    `\eqref{Supr3eqn}`, `\eqref{r4eqn}`, `\eqref{r5eqn}`): exact rational coefficient vectors
    `r1CoeffA`..`r5CoeffB`.

-/

@[expose] public section

namespace Papers.arxiv_2404_06291

/-! ### Diagonal Proximity Filter and Regression Error Metrics -/

section FilterAndMetrics

/-- Diagonal proximity filter selecting planar states $p = (v, \varphi)$ with $\delta > 0$,
$v \ne 0$, $\varphi \ne 0$, and componentwise return ratios strictly inside $(1 / \delta, \delta)$
under a planar return map $P$. -/
def diagonalFilter (δ : ℝ) (P : ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < δ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
    1 / δ < |(P p).2 / p.2| ∧ |(P p).2 / p.2| < δ ∧
    1 / δ < |(P p).1 / p.1| ∧ |(P p).1 / p.1| < δ}

lemma diagonalFilter_def (δ : ℝ) (P : ℝ × ℝ → ℝ × ℝ) :
    diagonalFilter δ P =
      {p | 0 < δ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
        1 / δ < |(P p).2 / p.2| ∧ |(P p).2 / p.2| < δ ∧
        1 / δ < |(P p).1 / p.1| ∧ |(P p).1 / p.1| < δ} := rfl

@[simp, grind =]
lemma mem_diagonalFilter_iff {δ : ℝ} {P : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} :
    p ∈ diagonalFilter δ P ↔
      0 < δ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
        1 / δ < |(P p).2 / p.2| ∧ |(P p).2 / p.2| < δ ∧
        1 / δ < |(P p).1 / p.1| ∧ |(P p).1 / p.1| < δ := Iff.rfl

/-- Union of `diagonalFilter δ (P d)` across the parameter interval $d \in [26/100, 35/100]$. -/
def diagonalFilterUnion (δ : ℝ) (P : ℝ → ℝ × ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  ⋃ d ∈ Set.Icc (26 / 100 : ℝ) (35 / 100), diagonalFilter δ (P d)

lemma diagonalFilterUnion_def (δ : ℝ) (P : ℝ → ℝ × ℝ → ℝ × ℝ) :
    diagonalFilterUnion δ P =
      ⋃ d ∈ Set.Icc (26 / 100 : ℝ) (35 / 100), diagonalFilter δ (P d) := rfl

@[simp, grind =]
lemma mem_diagonalFilterUnion_iff {δ : ℝ} {P : ℝ → ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} :
    p ∈ diagonalFilterUnion δ P ↔
      ∃ d ∈ Set.Icc (26 / 100 : ℝ) (35 / 100), p ∈ diagonalFilter δ (P d) := by
  simp only [diagonalFilterUnion_def, Set.mem_iUnion, exists_prop]

/-- Default diagonal proximity threshold $\delta = 6 / 5$ ($1.2$) for the VI pair model. -/
noncomputable def vibroDefaultDelta : ℝ := 6 / 5

lemma vibroDefaultDelta_def : vibroDefaultDelta = 6 / 5 := rfl

/-- The default proximity threshold $\delta = 6/5$ strictly exceeds $1$. -/
theorem one_lt_vibroDefaultDelta : 1 < vibroDefaultDelta := by
  rw [vibroDefaultDelta_def]; norm_num

/-- Membership in `diagonalFilter δ P` forces $\delta > 1$. -/
theorem one_lt_of_mem_diagonalFilter {δ : ℝ} {P : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hp : p ∈ diagonalFilter δ P) : 1 < δ := by
  rcases hp with ⟨hδ, _, _, hlo, hhi, _, _⟩
  have hsq : 1 < δ * δ := (div_lt_iff₀ hδ).mp (hlo.trans hhi)
  nlinarith

/-- For $\delta \le 1$, `diagonalFilter δ P` is empty because $(1 / \delta, \delta)$ is empty. -/
theorem diagonalFilter_eq_empty_of_le_one {δ : ℝ} (hδ : δ ≤ 1) (P : ℝ × ℝ → ℝ × ℝ) :
    diagonalFilter δ P = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hp ↦ (one_lt_of_mem_diagonalFilter hp).not_ge hδ

/-- Monotonicity of `diagonalFilter` with respect to the threshold $\delta$. -/
theorem diagonalFilter_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (P : ℝ × ℝ → ℝ × ℝ) :
    diagonalFilter δ₁ P ⊆ diagonalFilter δ₂ P := by
  rintro p ⟨hpos₁, hp1, hp2, h2lo, h2hi, h1lo, h1hi⟩
  have hinv : 1 / δ₂ ≤ 1 / δ₁ := one_div_le_one_div_of_le hpos₁ hδ
  exact ⟨hpos₁.trans_le hδ, hp1, hp2, hinv.trans_lt h2lo, h2hi.trans_le hδ,
    hinv.trans_lt h1lo, h1hi.trans_le hδ⟩

/-- Monotonicity of `diagonalFilterUnion` with respect to the threshold $\delta$. -/
theorem diagonalFilterUnion_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (P : ℝ → ℝ × ℝ → ℝ × ℝ) :
    diagonalFilterUnion δ₁ P ⊆ diagonalFilterUnion δ₂ P := by
  intro p hp
  rcases mem_diagonalFilterUnion_iff.mp hp with ⟨d, hd, hpd⟩
  exact mem_diagonalFilterUnion_iff.mpr ⟨d, hd, diagonalFilter_mono hδ (P d) hpd⟩

/-- Inclusion of each parameter slice $d \in [26/100, 35/100]$ into `diagonalFilterUnion`. -/
theorem diagonalFilter_subset_diagonalFilterUnion {δ d : ℝ} (P : ℝ → ℝ × ℝ → ℝ × ℝ)
    (hd : d ∈ Set.Icc (26 / 100 : ℝ) (35 / 100)) :
    diagonalFilter δ (P d) ⊆ diagonalFilterUnion δ P :=
  fun _ hp ↦ mem_diagonalFilterUnion_iff.mpr ⟨d, hd, hp⟩

/-- Every fixed point of $P$ with nonzero coordinates belongs to `diagonalFilter δ P` for all
$\delta > 1$. -/
theorem mem_diagonalFilter_of_fixedPt {δ : ℝ} {P : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hδ : 1 < δ) (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0) (hfp : P p = p) :
    p ∈ diagonalFilter δ P := by
  have hpos : 0 < δ := zero_lt_one.trans hδ
  have hinv : 1 / δ < 1 := (div_lt_one hpos).mpr hδ
  rw [mem_diagonalFilter_iff, hfp, div_self hp1, div_self hp2, abs_one]
  exact ⟨hpos, hp1, hp2, hinv, hδ, hinv, hδ⟩

/-- At a fixed point $P(p) = p$, membership in `diagonalFilter δ P` holds if and only if
$\delta > 1$ and both coordinates of $p$ are nonzero. -/
theorem mem_diagonalFilter_iff_of_fixedPt {δ : ℝ} {P : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hfp : P p = p) :
    p ∈ diagonalFilter δ P ↔ 1 < δ ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 :=
  ⟨fun hp ↦ ⟨one_lt_of_mem_diagonalFilter hp, hp.2.1, hp.2.2.1⟩,
    fun ⟨hδ, hp1, hp2⟩ ↦ mem_diagonalFilter_of_fixedPt hδ hp1 hp2 hfp⟩

/-- Arithmetic mean $\bar{y} = \frac{1}{n} \sum_{i=0}^{n-1} y_i$ of a finite sample
`y : Fin n → ℝ`. -/
noncomputable def sampleMean {n : ℕ} (y : Fin n → ℝ) : ℝ := (∑ i, y i) / n

lemma sampleMean_def {n : ℕ} (y : Fin n → ℝ) : sampleMean y = (∑ i, y i) / n := rfl

/-- Summation squared error $\mathrm{SSE}(y, \hat{y}) = \sum_{i=0}^{n-1} (y_i - \hat{y}_i)^2$
between exact values $y$ and approximations $\hat{y}$. -/
noncomputable def sse {n : ℕ} (y yhat : Fin n → ℝ) : ℝ := ∑ i, (y i - yhat i) ^ 2

lemma sse_def {n : ℕ} (y yhat : Fin n → ℝ) : sse y yhat = ∑ i, (y i - yhat i) ^ 2 := rfl

/-- Summation squared total $\mathrm{SST}(y) = \sum_{i=0}^{n-1} (y_i - \bar{y})^2$ around the
sample mean `sampleMean y`. -/
noncomputable def sst {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, (y i - sampleMean y) ^ 2

lemma sst_def {n : ℕ} (y : Fin n → ℝ) : sst y = ∑ i, (y i - sampleMean y) ^ 2 := rfl

/-- Coefficient of determination $R^2(y, \hat{y}) = 1 - \mathrm{SSE}(y, \hat{y}) / \mathrm{SST}(y)$
for finite samples `y yhat : Fin n → ℝ`. -/
noncomputable def rSquared {n : ℕ} (y yhat : Fin n → ℝ) : ℝ := 1 - sse y yhat / sst y

lemma rSquared_def {n : ℕ} (y yhat : Fin n → ℝ) : rSquared y yhat = 1 - sse y yhat / sst y := rfl

@[simp, grind =]
lemma sse_self {n : ℕ} (y : Fin n → ℝ) : sse y y = 0 := by simp [sse_def]

lemma sse_symm {n : ℕ} (y yhat : Fin n → ℝ) : sse y yhat = sse yhat y := by
  simp only [sse_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of the summation squared error $\mathrm{SSE}(y, \hat{y})$. -/
theorem sse_nonneg {n : ℕ} (y yhat : Fin n → ℝ) : 0 ≤ sse y yhat :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The summation squared error vanishes if and only if $y = \hat{y}$ pointwise. -/
@[simp]
theorem sse_eq_zero_iff {n : ℕ} (y yhat : Fin n → ℝ) : sse y yhat = 0 ↔ y = yhat := by
  rw [sse_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))), ?_⟩
  rintro rfl _ _
  simp

/-- Strict positivity of $\mathrm{SSE}(y, \hat{y})$ holds if and only if $y \ne \hat{y}$. -/
theorem sse_pos_iff {n : ℕ} (y yhat : Fin n → ℝ) : 0 < sse y yhat ↔ y ≠ yhat := by
  rw [ne_eq, ← sse_eq_zero_iff]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (sse_nonneg y yhat) (Ne.symm h)⟩

/-- Centered deviations $y_i - \bar{y}$ sum to zero for every finite sample `y : Fin n → ℝ`. -/
theorem sum_sub_sampleMean_eq_zero {n : ℕ} (y : Fin n → ℝ) :
    ∑ i, (y i - sampleMean y) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sampleMean_def]
    rw [mul_div_cancel₀ _ hn_ne, sub_self]

/-- Nonnegativity of the summation squared total $\mathrm{SST}(y)$. -/
theorem sst_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ sst y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Characterization of vanishing $\mathrm{SST}(y)$: all sample entries coincide. -/
theorem sst_eq_zero_iff {n : ℕ} (y : Fin n → ℝ) : sst y = 0 ↔ ∀ i j : Fin n, y i = y j := by
  have hsst : sst y = sse y (fun _ ↦ sampleMean y) := rfl
  rw [hsst, sse_eq_zero_iff]
  refine ⟨fun hy i j ↦ (congrFun hy i).trans (congrFun hy j).symm, fun hconst ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact funext fun i ↦ Fin.elim0 i
  · let i₀ : Fin n := ⟨0, hn⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [show y = fun _ ↦ y i₀ from funext fun i ↦ hconst i i₀]
    ext
    simp [sampleMean_def, hn_ne]

/-- For any nonconstant sample ($\mathrm{SST}(y) \ne 0$), $R^2(y, \hat{y}) \le 1$. -/
theorem rSquared_le_one {n : ℕ} {y yhat : Fin n → ℝ} (hsst : sst y ≠ 0) :
    rSquared y yhat ≤ 1 := by
  have hpos : 0 < sst y := lt_of_le_of_ne (sst_nonneg y) hsst.symm
  have hdiv : 0 ≤ sse y yhat / sst y :=
    (le_div_iff₀ hpos).mpr (by simpa using sse_nonneg y yhat)
  rw [rSquared_def]; linarith

/-- For any nonconstant sample ($\mathrm{SST}(y) \ne 0$), $R^2(y, \hat{y}) = 1$ holds if and only
if $y = \hat{y}$. -/
theorem rSquared_eq_one_iff {n : ℕ} {y yhat : Fin n → ℝ} (hsst : sst y ≠ 0) :
    rSquared y yhat = 1 ↔ y = yhat := by
  rw [rSquared_def, sub_eq_self, div_eq_zero_iff]
  simp [hsst, sse_eq_zero_iff]

/-- On any nonconstant sample ($\mathrm{SST}(y) \ne 0$), an exact predictor achieves $R^2 = 1$. -/
theorem rSquared_self {n : ℕ} {y : Fin n → ℝ} (hsst : sst y ≠ 0) : rSquared y y = 1 :=
  (rSquared_eq_one_iff hsst).mpr rfl

/-- On any nonconstant sample ($\mathrm{SST}(y) \ne 0$), any imperfect predictor has
$R^2(y, \hat{y}) < 1$. -/
theorem rSquared_lt_one_of_ne {n : ℕ} {y yhat : Fin n → ℝ}
    (hsst : sst y ≠ 0) (hne : y ≠ yhat) : rSquared y yhat < 1 :=
  lt_of_le_of_ne (rSquared_le_one hsst) (mt (rSquared_eq_one_iff hsst).mp hne)

end FilterAndMetrics

/-! ### Exact Polynomial Approximations for Regions $\mathcal{R}_1$ through $\mathcal{R}_5$ -/

section PolynomialMaps

/-- Exact rational parameter-dependent coefficients $a_0(d), \dots, a_8(d)$ of the phase map
$g_1(v, \varphi)$ on region $\mathcal{R}_1$. -/
noncomputable def r1CoeffA (d : ℝ) : Fin 9 → ℝ :=
  ![-1499 / 1000 * d ^ 2 + 1839 / 100 * d + 1021 / 100,
    -1965 / 10 * d ^ 2 + 1462 / 10 * d - 5159 / 100,
    8156 / 100 * d ^ 2 - 4797 / 100 * d - 2893 / 100,
    2571 / 10 * d ^ 2 - 1894 / 10 * d + 4534 / 100,
    3803 / 10 * d ^ 2 - 3218 / 10 * d + 1045 / 10,
    -2182 / 10 * d ^ 2 + 1252 / 10 * d + 7025 / 1000,
    -361 * d ^ 2 + 2686 / 10 * d - 5956 / 100,
    -8422 / 100 * d ^ 2 + 9169 / 100 * d - 3586 / 100,
    1674 / 10 * d ^ 2 - 1117 / 10 * d + 1411 / 100]

lemma r1CoeffA_def (d : ℝ) : r1CoeffA d =
    ![-1499 / 1000 * d ^ 2 + 1839 / 100 * d + 1021 / 100,
      -1965 / 10 * d ^ 2 + 1462 / 10 * d - 5159 / 100,
      8156 / 100 * d ^ 2 - 4797 / 100 * d - 2893 / 100,
      2571 / 10 * d ^ 2 - 1894 / 10 * d + 4534 / 100,
      3803 / 10 * d ^ 2 - 3218 / 10 * d + 1045 / 10,
      -2182 / 10 * d ^ 2 + 1252 / 10 * d + 7025 / 1000,
      -361 * d ^ 2 + 2686 / 10 * d - 5956 / 100,
      -8422 / 100 * d ^ 2 + 9169 / 100 * d - 3586 / 100,
      1674 / 10 * d ^ 2 - 1117 / 10 * d + 1411 / 100] := rfl

@[simp, grind =] lemma r1CoeffA_zero (d : ℝ) :
    r1CoeffA d 0 = -1499 / 1000 * d ^ 2 + 1839 / 100 * d + 1021 / 100 := rfl
@[simp, grind =] lemma r1CoeffA_one (d : ℝ) :
    r1CoeffA d 1 = -1965 / 10 * d ^ 2 + 1462 / 10 * d - 5159 / 100 := rfl
@[simp, grind =] lemma r1CoeffA_two (d : ℝ) :
    r1CoeffA d 2 = 8156 / 100 * d ^ 2 - 4797 / 100 * d - 2893 / 100 := rfl
@[simp, grind =] lemma r1CoeffA_three (d : ℝ) :
    r1CoeffA d 3 = 2571 / 10 * d ^ 2 - 1894 / 10 * d + 4534 / 100 := rfl
@[simp, grind =] lemma r1CoeffA_four (d : ℝ) :
    r1CoeffA d 4 = 3803 / 10 * d ^ 2 - 3218 / 10 * d + 1045 / 10 := rfl
@[simp, grind =] lemma r1CoeffA_five (d : ℝ) :
    r1CoeffA d 5 = -2182 / 10 * d ^ 2 + 1252 / 10 * d + 7025 / 1000 := rfl
@[simp, grind =] lemma r1CoeffA_six (d : ℝ) :
    r1CoeffA d 6 = -361 * d ^ 2 + 2686 / 10 * d - 5956 / 100 := rfl
@[simp, grind =] lemma r1CoeffA_seven (d : ℝ) :
    r1CoeffA d 7 = -8422 / 100 * d ^ 2 + 9169 / 100 * d - 3586 / 100 := rfl
@[simp, grind =] lemma r1CoeffA_eight (d : ℝ) :
    r1CoeffA d 8 = 1674 / 10 * d ^ 2 - 1117 / 10 * d + 1411 / 100 := rfl

/-- Exact rational parameter-dependent coefficients $b_0(d), \dots, b_8(d)$ of the velocity map
$f_1(v, \varphi)$ on region $\mathcal{R}_1$. -/
noncomputable def r1CoeffB (d : ℝ) : Fin 9 → ℝ :=
  ![-3817 / 10 * d ^ 2 + 210 * d - 2704 / 100,
    7776 / 10 * d ^ 2 - 4389 / 10 * d + 5989 / 100,
    1036 * d ^ 2 - 5673 / 10 * d + 7638 / 100,
    -4877 / 10 * d ^ 2 + 2781 / 10 * d - 3823 / 100,
    -1504 * d ^ 2 + 8601 / 10 * d - 121,
    -9614 / 10 * d ^ 2 + 5355 / 10 * d - 7531 / 100,
    5994 / 10 * d ^ 2 - 3457 / 10 * d + 4848 / 100,
    7069 / 10 * d ^ 2 - 4131 / 10 * d + 6034 / 100,
    3132 / 10 * d ^ 2 - 180 * d + 2668 / 100]

lemma r1CoeffB_def (d : ℝ) : r1CoeffB d =
    ![-3817 / 10 * d ^ 2 + 210 * d - 2704 / 100,
      7776 / 10 * d ^ 2 - 4389 / 10 * d + 5989 / 100,
      1036 * d ^ 2 - 5673 / 10 * d + 7638 / 100,
      -4877 / 10 * d ^ 2 + 2781 / 10 * d - 3823 / 100,
      -1504 * d ^ 2 + 8601 / 10 * d - 121,
      -9614 / 10 * d ^ 2 + 5355 / 10 * d - 7531 / 100,
      5994 / 10 * d ^ 2 - 3457 / 10 * d + 4848 / 100,
      7069 / 10 * d ^ 2 - 4131 / 10 * d + 6034 / 100,
      3132 / 10 * d ^ 2 - 180 * d + 2668 / 100] := rfl

@[simp, grind =] lemma r1CoeffB_zero (d : ℝ) :
    r1CoeffB d 0 = -3817 / 10 * d ^ 2 + 210 * d - 2704 / 100 := rfl
@[simp, grind =] lemma r1CoeffB_one (d : ℝ) :
    r1CoeffB d 1 = 7776 / 10 * d ^ 2 - 4389 / 10 * d + 5989 / 100 := rfl
@[simp, grind =] lemma r1CoeffB_two (d : ℝ) :
    r1CoeffB d 2 = 1036 * d ^ 2 - 5673 / 10 * d + 7638 / 100 := rfl
@[simp, grind =] lemma r1CoeffB_three (d : ℝ) :
    r1CoeffB d 3 = -4877 / 10 * d ^ 2 + 2781 / 10 * d - 3823 / 100 := rfl
@[simp, grind =] lemma r1CoeffB_four (d : ℝ) :
    r1CoeffB d 4 = -1504 * d ^ 2 + 8601 / 10 * d - 121 := rfl
@[simp, grind =] lemma r1CoeffB_five (d : ℝ) :
    r1CoeffB d 5 = -9614 / 10 * d ^ 2 + 5355 / 10 * d - 7531 / 100 := rfl
@[simp, grind =] lemma r1CoeffB_six (d : ℝ) :
    r1CoeffB d 6 = 5994 / 10 * d ^ 2 - 3457 / 10 * d + 4848 / 100 := rfl
@[simp, grind =] lemma r1CoeffB_seven (d : ℝ) :
    r1CoeffB d 7 = 7069 / 10 * d ^ 2 - 4131 / 10 * d + 6034 / 100 := rfl
@[simp, grind =] lemma r1CoeffB_eight (d : ℝ) :
    r1CoeffB d 8 = 3132 / 10 * d ^ 2 - 180 * d + 2668 / 100 := rfl

/-- Coupled polynomial velocity return map $f_1(v, \varphi)$ of degree $3$ in $v$ and degree $2$
in $\varphi$ on region $\mathcal{R}_1$. -/
noncomputable def mapF1 (d v φ : ℝ) : ℝ :=
  r1CoeffB d 0 + r1CoeffB d 1 * φ + r1CoeffB d 2 * v + r1CoeffB d 3 * φ ^ 2 +
    r1CoeffB d 4 * φ * v + r1CoeffB d 5 * v ^ 2 + r1CoeffB d 6 * φ ^ 2 * v +
    r1CoeffB d 7 * φ * v ^ 2 + r1CoeffB d 8 * v ^ 3

lemma mapF1_def (d v φ : ℝ) : mapF1 d v φ =
    r1CoeffB d 0 + r1CoeffB d 1 * φ + r1CoeffB d 2 * v + r1CoeffB d 3 * φ ^ 2 +
      r1CoeffB d 4 * φ * v + r1CoeffB d 5 * v ^ 2 + r1CoeffB d 6 * φ ^ 2 * v +
      r1CoeffB d 7 * φ * v ^ 2 + r1CoeffB d 8 * v ^ 3 := rfl

/-- Coupled polynomial phase return map $g_1(v, \varphi)$ of degree $3$ in $v$ and degree $2$ in
$\varphi$ on region $\mathcal{R}_1$. -/
noncomputable def mapG1 (d v φ : ℝ) : ℝ :=
  r1CoeffA d 0 + r1CoeffA d 1 * φ + r1CoeffA d 2 * v + r1CoeffA d 3 * φ ^ 2 +
    r1CoeffA d 4 * φ * v + r1CoeffA d 5 * v ^ 2 + r1CoeffA d 6 * φ ^ 2 * v +
    r1CoeffA d 7 * φ * v ^ 2 + r1CoeffA d 8 * v ^ 3

lemma mapG1_def (d v φ : ℝ) : mapG1 d v φ =
    r1CoeffA d 0 + r1CoeffA d 1 * φ + r1CoeffA d 2 * v + r1CoeffA d 3 * φ ^ 2 +
      r1CoeffA d 4 * φ * v + r1CoeffA d 5 * v ^ 2 + r1CoeffA d 6 * φ ^ 2 * v +
      r1CoeffA d 7 * φ * v ^ 2 + r1CoeffA d 8 * v ^ 3 := rfl

/-- Exact rational parameter-dependent coefficients $a_{20}(d), \dots, a_{25}(d)$ of the separable
quintic phase map $g_2(\varphi)$ on region $\mathcal{R}_2$. -/
noncomputable def r2CoeffA (d : ℝ) : Fin 6 → ℝ :=
  ![-3147213 / 10 * d ^ 5 + 49184199 / 100 * d ^ 4 - 30660036 / 100 * d ^ 3 +
      952808 / 10 * d ^ 2 - 1475775 / 100 * d + 91099 / 100,
    325450865 / 100 * d ^ 5 - 509102458 / 100 * d ^ 4 + 317665007 / 100 * d ^ 3 -
      98812892 / 100 * d ^ 2 + 15319185 / 100 * d - 946561 / 100,
    -1271681741 / 100 * d ^ 5 + 1991483337 / 100 * d ^ 4 - 1243981501 / 100 * d ^ 3 +
      387367824 / 100 * d ^ 2 - 60118149 / 100 * d + 3718701 / 100,
    2306718696 / 100 * d ^ 5 - 36172597397 / 1000 * d ^ 4 + 2262538093 / 100 * d ^ 3 -
      705463367 / 100 * d ^ 2 + 109627323 / 100 * d - 6790179 / 100,
    -1835297856 / 100 * d ^ 5 + 2882168794 / 100 * d ^ 4 - 1805322319 / 100 * d ^ 3 +
      563692709 / 100 * d ^ 2 - 87718351 / 100 * d + 5440905 / 100,
    4085295603 / 1000 * d ^ 5 - 643141718 / 100 * d ^ 4 + 403834916 / 100 * d ^ 3 -
      126398202 / 100 * d ^ 2 + 19716556 / 100 * d - 1225901 / 100]

lemma r2CoeffA_def (d : ℝ) : r2CoeffA d =
    ![-3147213 / 10 * d ^ 5 + 49184199 / 100 * d ^ 4 - 30660036 / 100 * d ^ 3 +
        952808 / 10 * d ^ 2 - 1475775 / 100 * d + 91099 / 100,
      325450865 / 100 * d ^ 5 - 509102458 / 100 * d ^ 4 + 317665007 / 100 * d ^ 3 -
        98812892 / 100 * d ^ 2 + 15319185 / 100 * d - 946561 / 100,
      -1271681741 / 100 * d ^ 5 + 1991483337 / 100 * d ^ 4 - 1243981501 / 100 * d ^ 3 +
        387367824 / 100 * d ^ 2 - 60118149 / 100 * d + 3718701 / 100,
      2306718696 / 100 * d ^ 5 - 36172597397 / 1000 * d ^ 4 + 2262538093 / 100 * d ^ 3 -
        705463367 / 100 * d ^ 2 + 109627323 / 100 * d - 6790179 / 100,
      -1835297856 / 100 * d ^ 5 + 2882168794 / 100 * d ^ 4 - 1805322319 / 100 * d ^ 3 +
        563692709 / 100 * d ^ 2 - 87718351 / 100 * d + 5440905 / 100,
      4085295603 / 1000 * d ^ 5 - 643141718 / 100 * d ^ 4 + 403834916 / 100 * d ^ 3 -
        126398202 / 100 * d ^ 2 + 19716556 / 100 * d - 1225901 / 100] := rfl

/-- Exact rational parameter-dependent coefficients $b_{20}(d), \dots, b_{25}(d)$ of the separable
quintic velocity map $f_2(v)$ on region $\mathcal{R}_2$. -/
noncomputable def r2CoeffB (d : ℝ) : Fin 6 → ℝ :=
  ![-842379187 / 100 * d ^ 4 + 101625926 / 10 * d ^ 3 - 45518259 / 10 * d ^ 2 +
      8959038 / 10 * d - 65176,
    390531154 / 10 * d ^ 4 - 470897892 / 10 * d ^ 3 + 210897099 / 10 * d ^ 2 -
      41527878 / 10 * d + 3024417 / 10,
    -721679604 / 10 * d ^ 4 + 869373291 / 10 * d ^ 3 - 389149226 / 10 * d ^ 2 +
      76623876 / 10 * d - 5583475 / 10,
    665151614 / 10 * d ^ 4 - 800257683 / 10 * d ^ 3 + 357891336 / 10 * d ^ 2 -
      70438527 / 10 * d + 51334519 / 100,
    -305879956 / 10 * d ^ 4 + 367461309 / 10 * d ^ 3 - 164148818 / 10 * d ^ 2 +
      32284206 / 10 * d - 2352471 / 10,
    56098129 / 10 * d ^ 4 - 67283732 / 10 * d ^ 3 + 30017796 / 10 * d ^ 2 -
      5898599 / 10 * d + 429677 / 10]

lemma r2CoeffB_def (d : ℝ) : r2CoeffB d =
    ![-842379187 / 100 * d ^ 4 + 101625926 / 10 * d ^ 3 - 45518259 / 10 * d ^ 2 +
        8959038 / 10 * d - 65176,
      390531154 / 10 * d ^ 4 - 470897892 / 10 * d ^ 3 + 210897099 / 10 * d ^ 2 -
        41527878 / 10 * d + 3024417 / 10,
      -721679604 / 10 * d ^ 4 + 869373291 / 10 * d ^ 3 - 389149226 / 10 * d ^ 2 +
        76623876 / 10 * d - 5583475 / 10,
      665151614 / 10 * d ^ 4 - 800257683 / 10 * d ^ 3 + 357891336 / 10 * d ^ 2 -
        70438527 / 10 * d + 51334519 / 100,
      -305879956 / 10 * d ^ 4 + 367461309 / 10 * d ^ 3 - 164148818 / 10 * d ^ 2 +
        32284206 / 10 * d - 2352471 / 10,
      56098129 / 10 * d ^ 4 - 67283732 / 10 * d ^ 3 + 30017796 / 10 * d ^ 2 -
        5898599 / 10 * d + 429677 / 10] := rfl

/-- Separable quintic velocity return map $f_2(v)$ on region $\mathcal{R}_2$. -/
noncomputable def mapF2 (d v : ℝ) : ℝ :=
  r2CoeffB d 0 * v ^ 5 + r2CoeffB d 1 * v ^ 4 + r2CoeffB d 2 * v ^ 3 +
    r2CoeffB d 3 * v ^ 2 + r2CoeffB d 4 * v + r2CoeffB d 5

lemma mapF2_def (d v : ℝ) : mapF2 d v =
    r2CoeffB d 0 * v ^ 5 + r2CoeffB d 1 * v ^ 4 + r2CoeffB d 2 * v ^ 3 +
      r2CoeffB d 3 * v ^ 2 + r2CoeffB d 4 * v + r2CoeffB d 5 := rfl

/-- Separable quintic phase return map $g_2(\varphi)$ on region $\mathcal{R}_2$. -/
noncomputable def mapG2 (d φ : ℝ) : ℝ :=
  r2CoeffA d 0 * φ ^ 5 + r2CoeffA d 1 * φ ^ 4 + r2CoeffA d 2 * φ ^ 3 +
    r2CoeffA d 3 * φ ^ 2 + r2CoeffA d 4 * φ + r2CoeffA d 5

lemma mapG2_def (d φ : ℝ) : mapG2 d φ =
    r2CoeffA d 0 * φ ^ 5 + r2CoeffA d 1 * φ ^ 4 + r2CoeffA d 2 * φ ^ 3 +
      r2CoeffA d 3 * φ ^ 2 + r2CoeffA d 4 * φ + r2CoeffA d 5 := rfl

/-- Constant exact rational coefficients $a_{300}, \dots, a_{319}$ of the bivariate phase map
$g_3(v, \varphi)$ on region $\mathcal{R}_3$. -/
noncomputable def r3CoeffA : Fin 20 → ℝ :=
  ![-4708 / 100000000, 99 / 100, 3456 / 1000, 483 / 10000, -1135 / 100,
    -1329 / 100, -6063 / 100000, 3933 / 100, 1117 / 10, 7026 / 100,
    2214 / 100000, -4586 / 100, -2356 / 10, -3234 / 10, -148,
    1832 / 100, 143, 3319 / 10, 3084 / 10, 1142 / 10]

lemma r3CoeffA_def : r3CoeffA =
    ![-4708 / 100000000, 99 / 100, 3456 / 1000, 483 / 10000, -1135 / 100,
      -1329 / 100, -6063 / 100000, 3933 / 100, 1117 / 10, 7026 / 100,
      2214 / 100000, -4586 / 100, -2356 / 10, -3234 / 10, -148,
      1832 / 100, 143, 3319 / 10, 3084 / 10, 1142 / 10] := rfl

/-- Constant exact rational coefficients $b_{300}, \dots, b_{317}$ of the bivariate velocity map
$f_3(v, \varphi)$ on region $\mathcal{R}_3$. -/
noncomputable def r3CoeffB : Fin 18 → ℝ :=
  ![3311 / 100000000, 2375 / 10000000, 4358 / 10000, -1751 / 10000000, 268 / 1000,
    1895 / 1000, 8499 / 1000000000, -3043 / 10000, -1054 / 100, -1281 / 100,
    9745 / 100000, 168 / 10, 4431 / 100, 2958 / 100, -8853 / 1000,
    -3848 / 100, -5193 / 100, -2449 / 100]

lemma r3CoeffB_def : r3CoeffB =
    ![3311 / 100000000, 2375 / 10000000, 4358 / 10000, -1751 / 10000000, 268 / 1000,
      1895 / 1000, 8499 / 1000000000, -3043 / 10000, -1054 / 100, -1281 / 100,
      9745 / 100000, 168 / 10, 4431 / 100, 2958 / 100, -8853 / 1000,
      -3848 / 100, -5193 / 100, -2449 / 100] := rfl

/-- Parameter-independent bivariate polynomial velocity return map $f_3(v, \varphi)$ of degree $5$
in $v$ and degree $3$ in $\varphi$ on region $\mathcal{R}_3$. -/
noncomputable def mapF3 (v φ : ℝ) : ℝ :=
  r3CoeffB 0 + r3CoeffB 1 * φ + r3CoeffB 2 * v + r3CoeffB 3 * φ ^ 2 +
    r3CoeffB 4 * φ * v + r3CoeffB 5 * v ^ 2 + r3CoeffB 6 * φ ^ 3 +
    r3CoeffB 7 * φ ^ 2 * v + r3CoeffB 8 * φ * v ^ 2 + r3CoeffB 9 * v ^ 3 +
    r3CoeffB 10 * φ ^ 3 * v + r3CoeffB 11 * φ ^ 2 * v ^ 2 +
    r3CoeffB 12 * φ * v ^ 3 + r3CoeffB 13 * v ^ 4 +
    r3CoeffB 14 * φ ^ 3 * v ^ 2 + r3CoeffB 15 * φ ^ 2 * v ^ 3 +
    r3CoeffB 16 * φ * v ^ 4 + r3CoeffB 17 * v ^ 5

lemma mapF3_def (v φ : ℝ) : mapF3 v φ =
    r3CoeffB 0 + r3CoeffB 1 * φ + r3CoeffB 2 * v + r3CoeffB 3 * φ ^ 2 +
      r3CoeffB 4 * φ * v + r3CoeffB 5 * v ^ 2 + r3CoeffB 6 * φ ^ 3 +
      r3CoeffB 7 * φ ^ 2 * v + r3CoeffB 8 * φ * v ^ 2 + r3CoeffB 9 * v ^ 3 +
      r3CoeffB 10 * φ ^ 3 * v + r3CoeffB 11 * φ ^ 2 * v ^ 2 +
      r3CoeffB 12 * φ * v ^ 3 + r3CoeffB 13 * v ^ 4 +
      r3CoeffB 14 * φ ^ 3 * v ^ 2 + r3CoeffB 15 * φ ^ 2 * v ^ 3 +
      r3CoeffB 16 * φ * v ^ 4 + r3CoeffB 17 * v ^ 5 := rfl

/-- Parameter-independent bivariate polynomial phase return map $g_3(v, \varphi)$ of degree $5$ in
$v$ and degree $4$ in $\varphi$ on region $\mathcal{R}_3$. -/
noncomputable def mapG3 (v φ : ℝ) : ℝ :=
  r3CoeffA 0 + r3CoeffA 1 * φ + r3CoeffA 2 * v + r3CoeffA 3 * φ ^ 2 +
    r3CoeffA 4 * φ * v + r3CoeffA 5 * v ^ 2 + r3CoeffA 6 * φ ^ 3 +
    r3CoeffA 7 * φ ^ 2 * v + r3CoeffA 8 * φ * v ^ 2 + r3CoeffA 9 * v ^ 3 +
    r3CoeffA 10 * φ ^ 4 + r3CoeffA 11 * φ ^ 3 * v +
    r3CoeffA 12 * φ ^ 2 * v ^ 2 + r3CoeffA 13 * φ * v ^ 3 +
    r3CoeffA 14 * v ^ 4 + r3CoeffA 15 * φ ^ 4 * v +
    r3CoeffA 16 * φ ^ 3 * v ^ 2 + r3CoeffA 17 * φ ^ 2 * v ^ 3 +
    r3CoeffA 18 * φ * v ^ 4 + r3CoeffA 19 * v ^ 5

lemma mapG3_def (v φ : ℝ) : mapG3 v φ =
    r3CoeffA 0 + r3CoeffA 1 * φ + r3CoeffA 2 * v + r3CoeffA 3 * φ ^ 2 +
      r3CoeffA 4 * φ * v + r3CoeffA 5 * v ^ 2 + r3CoeffA 6 * φ ^ 3 +
      r3CoeffA 7 * φ ^ 2 * v + r3CoeffA 8 * φ * v ^ 2 + r3CoeffA 9 * v ^ 3 +
      r3CoeffA 10 * φ ^ 4 + r3CoeffA 11 * φ ^ 3 * v +
      r3CoeffA 12 * φ ^ 2 * v ^ 2 + r3CoeffA 13 * φ * v ^ 3 +
      r3CoeffA 14 * v ^ 4 + r3CoeffA 15 * φ ^ 4 * v +
      r3CoeffA 16 * φ ^ 3 * v ^ 2 + r3CoeffA 17 * φ ^ 2 * v ^ 3 +
      r3CoeffA 18 * φ * v ^ 4 + r3CoeffA 19 * v ^ 5 := rfl

/-- Exact integer-polynomial coefficients $a_{40}(d), \dots, a_{44}(d)$ of the separable quartic
phase map $g_4(\varphi)$ on region $\mathcal{R}_4$. -/
def r4CoeffA (d : ℝ) : Fin 5 → ℝ :=
  ![-25564661 * d ^ 5 + 38856593 * d ^ 4 - 23532532 * d ^ 3 + 7099885 * d ^ 2 -
      1067289 * d + 63961,
    187346514 * d ^ 5 - 284624988 * d ^ 4 + 172304032 * d ^ 3 - 51964934 * d ^ 2 +
      7808829 * d - 467815,
    -508479594 * d ^ 5 + 772240827 * d ^ 4 - 467346559 * d ^ 3 + 140905675 * d ^ 2 -
      21168395 * d + 1267853,
    605074088 * d ^ 5 - 918738962 * d ^ 4 + 555892718 * d ^ 3 - 167571538 * d ^ 2 +
      25170155 * d - 1507297,
    -267117434 * d ^ 5 + 405554166 * d ^ 4 - 245366553 * d ^ 3 + 73959909 * d ^ 2 -
      11108535 * d + 665192]

lemma r4CoeffA_def (d : ℝ) : r4CoeffA d =
    ![-25564661 * d ^ 5 + 38856593 * d ^ 4 - 23532532 * d ^ 3 + 7099885 * d ^ 2 -
        1067289 * d + 63961,
      187346514 * d ^ 5 - 284624988 * d ^ 4 + 172304032 * d ^ 3 - 51964934 * d ^ 2 +
        7808829 * d - 467815,
      -508479594 * d ^ 5 + 772240827 * d ^ 4 - 467346559 * d ^ 3 + 140905675 * d ^ 2 -
        21168395 * d + 1267853,
      605074088 * d ^ 5 - 918738962 * d ^ 4 + 555892718 * d ^ 3 - 167571538 * d ^ 2 +
        25170155 * d - 1507297,
      -267117434 * d ^ 5 + 405554166 * d ^ 4 - 245366553 * d ^ 3 + 73959909 * d ^ 2 -
        11108535 * d + 665192] := rfl

/-- Exact integer-polynomial coefficients $b_{40}(d), \dots, b_{48}(d)$ of the separable degree-$8$
velocity map $f_4(v)$ on region $\mathcal{R}_4$. -/
def r4CoeffB (d : ℝ) : Fin 9 → ℝ :=
  ![-33678323446 * d ^ 4 + 39732483684 * d ^ 3 - 17535685854 * d ^ 2 +
      3431234055 * d - 251148526,
    83698133214 * d ^ 4 - 98744923307 * d ^ 3 + 43580936553 * d ^ 2 -
      8527653549 * d + 624188381,
    -87552753895 * d ^ 4 + 103292995807 * d ^ 3 - 45588589509 * d ^ 2 +
      8920591453 * d - 652957616,
    50107657144 * d ^ 4 - 59115843570 * d ^ 3 + 26090961385 * d ^ 2 -
      5105403132 * d + 373701618,
    -17068153916 * d ^ 4 + 20136255271 * d ^ 3 - 8887112566 * d ^ 2 +
      1738997288 * d - 127289906,
    3522641275 * d ^ 4 - 4155665872 * d ^ 3 + 1834037891 * d ^ 2 - 358869361 * d + 26267846,
    -427643189 * d ^ 4 + 504439390 * d ^ 3 - 222608632 * d ^ 2 + 43555467 * d - 3187931,
    27780980 * d ^ 4 - 32762498 * d ^ 3 + 14455481 * d ^ 2 - 2827938 * d + 206958,
    -737999 * d ^ 4 + 869871 * d ^ 3 - 383650 * d ^ 2 + 75032 * d - 5489]

lemma r4CoeffB_def (d : ℝ) : r4CoeffB d =
    ![-33678323446 * d ^ 4 + 39732483684 * d ^ 3 - 17535685854 * d ^ 2 +
        3431234055 * d - 251148526,
      83698133214 * d ^ 4 - 98744923307 * d ^ 3 + 43580936553 * d ^ 2 -
        8527653549 * d + 624188381,
      -87552753895 * d ^ 4 + 103292995807 * d ^ 3 - 45588589509 * d ^ 2 +
        8920591453 * d - 652957616,
      50107657144 * d ^ 4 - 59115843570 * d ^ 3 + 26090961385 * d ^ 2 -
        5105403132 * d + 373701618,
      -17068153916 * d ^ 4 + 20136255271 * d ^ 3 - 8887112566 * d ^ 2 +
        1738997288 * d - 127289906,
      3522641275 * d ^ 4 - 4155665872 * d ^ 3 + 1834037891 * d ^ 2 - 358869361 * d + 26267846,
      -427643189 * d ^ 4 + 504439390 * d ^ 3 - 222608632 * d ^ 2 + 43555467 * d - 3187931,
      27780980 * d ^ 4 - 32762498 * d ^ 3 + 14455481 * d ^ 2 - 2827938 * d + 206958,
      -737999 * d ^ 4 + 869871 * d ^ 3 - 383650 * d ^ 2 + 75032 * d - 5489] := rfl

/-- Separable degree-$8$ polynomial velocity return map $f_4(v)$ on region $\mathcal{R}_4$. -/
def mapF4 (d v : ℝ) : ℝ :=
  r4CoeffB d 0 * v ^ 8 + r4CoeffB d 1 * v ^ 7 + r4CoeffB d 2 * v ^ 6 +
    r4CoeffB d 3 * v ^ 5 + r4CoeffB d 4 * v ^ 4 + r4CoeffB d 5 * v ^ 3 +
    r4CoeffB d 6 * v ^ 2 + r4CoeffB d 7 * v + r4CoeffB d 8

lemma mapF4_def (d v : ℝ) : mapF4 d v =
    r4CoeffB d 0 * v ^ 8 + r4CoeffB d 1 * v ^ 7 + r4CoeffB d 2 * v ^ 6 +
      r4CoeffB d 3 * v ^ 5 + r4CoeffB d 4 * v ^ 4 + r4CoeffB d 5 * v ^ 3 +
      r4CoeffB d 6 * v ^ 2 + r4CoeffB d 7 * v + r4CoeffB d 8 := rfl

/-- Separable quartic polynomial phase return map $g_4(\varphi)$ on region $\mathcal{R}_4$. -/
def mapG4 (d φ : ℝ) : ℝ :=
  r4CoeffA d 0 * φ ^ 4 + r4CoeffA d 1 * φ ^ 3 + r4CoeffA d 2 * φ ^ 2 +
    r4CoeffA d 3 * φ + r4CoeffA d 4

lemma mapG4_def (d φ : ℝ) : mapG4 d φ =
    r4CoeffA d 0 * φ ^ 4 + r4CoeffA d 1 * φ ^ 3 + r4CoeffA d 2 * φ ^ 2 +
      r4CoeffA d 3 * φ + r4CoeffA d 4 := rfl

/-- Exact rational parameter-dependent coefficients $a_{50}(d), \dots, a_{53}(d)$ of the separable
cubic phase map $g_5(\varphi)$ on region $\mathcal{R}_5$. -/
noncomputable def r5CoeffA (d : ℝ) : Fin 4 → ℝ :=
  ![206498 / 100 * d ^ 4 - 123118 / 100 * d ^ 3 - 753328 / 10000 * d ^ 2 +
      138871 / 1000 * d - 19476 / 1000,
    -19752202 / 1000 * d ^ 4 + 12355348 / 1000 * d ^ 3 + 119244 / 1000 * d ^ 2 -
      1133696 / 1000 * d + 166629 / 1000,
    6142879 / 100 * d ^ 4 - 3936233 / 100 * d ^ 3 + 662836 / 1000 * d ^ 2 +
      317732 / 100 * d - 485139 / 1000,
    -6236662 / 100 * d ^ 4 + 402452 / 10 * d ^ 3 - 107883 / 100 * d ^ 2 -
      30681 / 10 * d + 48249 / 100]

lemma r5CoeffA_def (d : ℝ) : r5CoeffA d =
    ![206498 / 100 * d ^ 4 - 123118 / 100 * d ^ 3 - 753328 / 10000 * d ^ 2 +
        138871 / 1000 * d - 19476 / 1000,
      -19752202 / 1000 * d ^ 4 + 12355348 / 1000 * d ^ 3 + 119244 / 1000 * d ^ 2 -
        1133696 / 1000 * d + 166629 / 1000,
      6142879 / 100 * d ^ 4 - 3936233 / 100 * d ^ 3 + 662836 / 1000 * d ^ 2 +
        317732 / 100 * d - 485139 / 1000,
      -6236662 / 100 * d ^ 4 + 402452 / 10 * d ^ 3 - 107883 / 100 * d ^ 2 -
        30681 / 10 * d + 48249 / 100] := rfl

/-- Exact rational parameter-dependent coefficients $b_{50}(d), \dots, b_{54}(d)$ of the separable
modulus-quartic velocity map $f_5(v)$ on region $\mathcal{R}_5$. -/
noncomputable def r5CoeffB (d : ℝ) : Fin 5 → ℝ :=
  ![-3327935009 * d ^ 4 + 4251589868 * d ^ 3 - 2036587076 * d ^ 2 + 433686951 * d - 34659098,
    49128168 * d ^ 4 - 628668996 * d ^ 3 + 301980243 * d ^ 2 - 64578564 * d + 5193379,
    -24532591 * d ^ 4 + 31293322 * d ^ 3 - 15007193 * d ^ 2 + 3211068 * d - 259329,
    438110 * d ^ 4 - 552384 * d ^ 3 + 262235 * d ^ 2 - 556903 / 10 * d + 449638 / 100,
    -58882 / 10000 * d ^ 4 + 72206 / 10000 * d ^ 3 - 32965 / 10000 * d ^ 2 +
      6646 / 10000 * d - 499 / 10000]

lemma r5CoeffB_def (d : ℝ) : r5CoeffB d =
    ![-3327935009 * d ^ 4 + 4251589868 * d ^ 3 - 2036587076 * d ^ 2 + 433686951 * d - 34659098,
      49128168 * d ^ 4 - 628668996 * d ^ 3 + 301980243 * d ^ 2 - 64578564 * d + 5193379,
      -24532591 * d ^ 4 + 31293322 * d ^ 3 - 15007193 * d ^ 2 + 3211068 * d - 259329,
      438110 * d ^ 4 - 552384 * d ^ 3 + 262235 * d ^ 2 - 556903 / 10 * d + 449638 / 100,
      -58882 / 10000 * d ^ 4 + 72206 / 10000 * d ^ 3 - 32965 / 10000 * d ^ 2 +
        6646 / 10000 * d - 499 / 10000] := rfl

/-- Separable modulus-quartic velocity return map
$f_5(v) = |b_{50} v^4 + b_{51} v^3 + b_{52} v^2 + b_{53} v + b_{54}|$ on region $\mathcal{R}_5$. -/
noncomputable def mapF5 (d v : ℝ) : ℝ :=
  |r5CoeffB d 0 * v ^ 4 + r5CoeffB d 1 * v ^ 3 + r5CoeffB d 2 * v ^ 2 +
    r5CoeffB d 3 * v + r5CoeffB d 4|

lemma mapF5_def (d v : ℝ) : mapF5 d v =
    |r5CoeffB d 0 * v ^ 4 + r5CoeffB d 1 * v ^ 3 + r5CoeffB d 2 * v ^ 2 +
      r5CoeffB d 3 * v + r5CoeffB d 4| := rfl

/-- Separable cubic phase return map $g_5(\varphi)$ on region $\mathcal{R}_5$. -/
noncomputable def mapG5 (d φ : ℝ) : ℝ :=
  r5CoeffA d 0 * φ ^ 3 + r5CoeffA d 1 * φ ^ 2 + r5CoeffA d 2 * φ + r5CoeffA d 3

lemma mapG5_def (d φ : ℝ) : mapG5 d φ =
    r5CoeffA d 0 * φ ^ 3 + r5CoeffA d 1 * φ ^ 2 + r5CoeffA d 2 * φ + r5CoeffA d 3 := rfl

/-- Nonnegativity of `mapF5 d v`. -/
theorem mapF5_nonneg (d v : ℝ) : 0 ≤ mapF5 d v := abs_nonneg _

/-- Continuity of the uncurried bivariate velocity map $(v, \varphi) \mapsto f_1(v, \varphi)$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_mapF1 (d : ℝ) : Continuous (Function.uncurry (mapF1 d)) := by
  rw [show Function.uncurry (mapF1 d) = fun p : ℝ × ℝ ↦ mapF1 d p.1 p.2 from
    funext fun ⟨_, _⟩ ↦ rfl]
  simp only [mapF1_def]; fun_prop

/-- Continuity of the uncurried bivariate phase map $(v, \varphi) \mapsto g_1(v, \varphi)$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_mapG1 (d : ℝ) : Continuous (Function.uncurry (mapG1 d)) := by
  rw [show Function.uncurry (mapG1 d) = fun p : ℝ × ℝ ↦ mapG1 d p.1 p.2 from
    funext fun ⟨_, _⟩ ↦ rfl]
  simp only [mapG1_def]; fun_prop

/-- Continuity of the separable velocity map $v \mapsto f_2(v)$ on $\mathbb{R}$. -/
theorem continuous_mapF2 (d : ℝ) : Continuous (mapF2 d) := by
  rw [funext (mapF2_def d)]; fun_prop

/-- Continuity of the separable phase map $\varphi \mapsto g_2(\varphi)$ on $\mathbb{R}$. -/
theorem continuous_mapG2 (d : ℝ) : Continuous (mapG2 d) := by
  rw [funext (mapG2_def d)]; fun_prop

/-- Continuity of the uncurried bivariate velocity map $(v, \varphi) \mapsto f_3(v, \varphi)$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_mapF3 : Continuous (Function.uncurry mapF3) := by
  rw [show Function.uncurry mapF3 = fun p : ℝ × ℝ ↦ mapF3 p.1 p.2 from
    funext fun ⟨_, _⟩ ↦ rfl]
  simp only [mapF3_def]; fun_prop

/-- Continuity of the uncurried bivariate phase map $(v, \varphi) \mapsto g_3(v, \varphi)$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_mapG3 : Continuous (Function.uncurry mapG3) := by
  rw [show Function.uncurry mapG3 = fun p : ℝ × ℝ ↦ mapG3 p.1 p.2 from
    funext fun ⟨_, _⟩ ↦ rfl]
  simp only [mapG3_def]; fun_prop

/-- Continuity of the separable velocity map $v \mapsto f_4(v)$ on $\mathbb{R}$. -/
theorem continuous_mapF4 (d : ℝ) : Continuous (mapF4 d) := by
  rw [funext (mapF4_def d)]; fun_prop

/-- Continuity of the separable phase map $\varphi \mapsto g_4(\varphi)$ on $\mathbb{R}$. -/
theorem continuous_mapG4 (d : ℝ) : Continuous (mapG4 d) := by
  rw [funext (mapG4_def d)]; fun_prop

/-- Continuity of the separable modulus-quartic velocity map $v \mapsto f_5(v)$ on $\mathbb{R}$. -/
theorem continuous_mapF5 (d : ℝ) : Continuous (mapF5 d) := by
  rw [funext (mapF5_def d)]
  exact continuous_abs.comp (by fun_prop)

/-- Continuity of the separable cubic phase map $\varphi \mapsto g_5(\varphi)$ on $\mathbb{R}$. -/
theorem continuous_mapG5 (d : ℝ) : Continuous (mapG5 d) := by
  rw [funext (mapG5_def d)]; fun_prop

/-- A planar map $M : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$ is separable if
it decouples into univariate component maps $(v, \varphi) \mapsto (f(v), g(\varphi))$. -/
def IsSeparableMap (M : ℝ × ℝ → ℝ × ℝ) : Prop := ∃ f g : ℝ → ℝ, M = Prod.map f g

lemma isSeparableMap_def (M : ℝ × ℝ → ℝ × ℝ) :
    IsSeparableMap M = ∃ f g : ℝ → ℝ, M = Prod.map f g := rfl

@[simp, grind =]
lemma isSeparableMap_iff {M : ℝ × ℝ → ℝ × ℝ} :
    IsSeparableMap M ↔ ∃ f g : ℝ → ℝ, M = Prod.map f g := Iff.rfl

/-- Every coordinate-product map `Prod.map f g` satisfies `IsSeparableMap`. -/
theorem isSeparableMap_prod_map (f g : ℝ → ℝ) : IsSeparableMap (Prod.map f g) := ⟨f, g, rfl⟩

/-- Separability of the region-$\mathcal{R}_2$ approximate map
$(v, \varphi) \mapsto (f_2(v), g_2(\varphi))$. -/
theorem isSeparableMap_regionR2Map (d : ℝ) :
    IsSeparableMap (fun p : ℝ × ℝ ↦ (mapF2 d p.1, mapG2 d p.2)) :=
  ⟨mapF2 d, mapG2 d, funext fun ⟨_, _⟩ ↦ rfl⟩

/-- Separability of the region-$\mathcal{R}_4$ approximate map
$(v, \varphi) \mapsto (f_4(v), g_4(\varphi))$. -/
theorem isSeparableMap_regionR4Map (d : ℝ) :
    IsSeparableMap (fun p : ℝ × ℝ ↦ (mapF4 d p.1, mapG4 d p.2)) :=
  ⟨mapF4 d, mapG4 d, funext fun ⟨_, _⟩ ↦ rfl⟩

/-- Separability of the region-$\mathcal{R}_5$ approximate map
$(v, \varphi) \mapsto (f_5(v), g_5(\varphi))$. -/
theorem isSeparableMap_regionR5Map (d : ℝ) :
    IsSeparableMap (fun p : ℝ × ℝ ↦ (mapF5 d p.1, mapG5 d p.2)) :=
  ⟨mapF5 d, mapG5 d, funext fun ⟨_, _⟩ ↦ rfl⟩

/-- Genuine coordinate coupling on region $\mathcal{R}_1$: at $d = 35/100$, the polynomial map
$(v, \varphi) \mapsto (f_1(v, \varphi), g_1(v, \varphi))$ is not separable. -/
theorem not_isSeparableMap_regionR1Map :
    ¬ IsSeparableMap (fun p : ℝ × ℝ ↦ (mapF1 (35 / 100) p.1 p.2, mapG1 (35 / 100) p.1 p.2)) := by
  rintro ⟨f, _, hfg⟩
  have heq : mapF1 (35 / 100) 0 0 = mapF1 (35 / 100) 0 1 :=
    (congrArg Prod.fst (congrFun hfg (0, 0))).trans (congrArg Prod.fst (congrFun hfg (0, 1))).symm
  rw [mapF1_def, mapF1_def] at heq
  norm_num at heq

/-- Genuine coordinate coupling on region $\mathcal{R}_3$: the polynomial map
$(v, \varphi) \mapsto (f_3(v, \varphi), g_3(v, \varphi))$ is not separable. -/
theorem not_isSeparableMap_regionR3Map :
    ¬ IsSeparableMap (fun p : ℝ × ℝ ↦ (mapF3 p.1 p.2, mapG3 p.1 p.2)) := by
  rintro ⟨f, _, hfg⟩
  have heq : mapF3 0 0 = mapF3 0 1 :=
    (congrArg Prod.fst (congrFun hfg (0, 0))).trans (congrArg Prod.fst (congrFun hfg (0, 1))).symm
  rw [mapF3_def, mapF3_def, r3CoeffB_def] at heq
  norm_num at heq

end PolynomialMaps

/-! ### State-Space Partition and the Composite Return Map $\mathcal{M}$ -/

section CompositeMap

private lemma pi_gt_314 : (314 / 100 : ℝ) < Real.pi := by
  simpa only [(by norm_num : (3.14 : ℝ) = 314 / 100)] using Real.pi_gt_d2

private lemma pi_lt_315 : Real.pi < 315 / 100 := by
  simpa only [(by norm_num : (3.15 : ℝ) = 315 / 100)] using Real.pi_lt_d2

/-- Phase reset region $\{ (v, \varphi) \mid \varphi > \pi \lor \varphi < 0 \}$ outside the primary
phase strip $[0, \pi]$. -/
def resetRegion : Set (ℝ × ℝ) := {p | p.2 > Real.pi ∨ p.2 < 0}

lemma resetRegion_def : resetRegion = {p | p.2 > Real.pi ∨ p.2 < 0} := rfl

@[simp, grind =]
lemma mem_resetRegion_iff {p : ℝ × ℝ} : p ∈ resetRegion ↔ p.2 > Real.pi ∨ p.2 < 0 := Iff.rfl

/-- Potentially attracting rectangular region
$\mathcal{R}_1 = [63/100, 94/100] \times [15/100, 45/100]$. -/
def regionR1 : Set (ℝ × ℝ) :=
  {p | 63 / 100 ≤ p.1 ∧ p.1 ≤ 94 / 100 ∧ 15 / 100 ≤ p.2 ∧ p.2 ≤ 45 / 100}

lemma regionR1_def :
    regionR1 = {p | 63 / 100 ≤ p.1 ∧ p.1 ≤ 94 / 100 ∧ 15 / 100 ≤ p.2 ∧ p.2 ≤ 45 / 100} := rfl

@[simp, grind =]
lemma mem_regionR1_iff {p : ℝ × ℝ} :
    p ∈ regionR1 ↔ 63 / 100 ≤ p.1 ∧ p.1 ≤ 94 / 100 ∧ 15 / 100 ≤ p.2 ∧ p.2 ≤ 45 / 100 := Iff.rfl

/-- Classical decidability of membership in `regionR1` from real coordinate inequalities. -/
noncomputable instance instDecidableMemRegionR1 (p : ℝ × ℝ) : Decidable (p ∈ regionR1) :=
  inferInstanceAs
    (Decidable (63 / 100 ≤ p.1 ∧ p.1 ≤ 94 / 100 ∧ 15 / 100 ≤ p.2 ∧ p.2 ≤ 45 / 100))

/-- Transient BTB upper region $\mathcal{R}_2$ surrounding $\mathcal{R}_1$ within
$\varphi \in [0, \pi]$, $v > 63/100 - 53/100\,\varphi$, and $v > 55/100$. -/
def regionR2 : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ Real.pi ∧ p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100 ∧
    p ∉ regionR1}

lemma regionR2_def : regionR2 =
    {p | 0 ≤ p.2 ∧ p.2 ≤ Real.pi ∧ p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100 ∧
      p ∉ regionR1} := rfl

@[simp, grind =]
lemma mem_regionR2_iff {p : ℝ × ℝ} :
    p ∈ regionR2 ↔
      0 ≤ p.2 ∧ p.2 ≤ Real.pi ∧ p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100 ∧
        p ∉ regionR1 := Iff.rfl

/-- Transient lower-triangular BB region $\mathcal{R}_3$ defined by $0 \le \varphi \le \pi$ and
$0 < v < 63/100 - 53/100\,\varphi$. -/
def regionR3 : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ Real.pi ∧ 0 < p.1 ∧ p.1 < 63 / 100 - 53 / 100 * p.2}

lemma regionR3_def :
    regionR3 = {p | 0 ≤ p.2 ∧ p.2 ≤ Real.pi ∧ 0 < p.1 ∧ p.1 < 63 / 100 - 53 / 100 * p.2} := rfl

@[simp, grind =]
lemma mem_regionR3_iff {p : ℝ × ℝ} :
    p ∈ regionR3 ↔ 0 ≤ p.2 ∧ p.2 ≤ Real.pi ∧ 0 < p.1 ∧ p.1 < 63 / 100 - 53 / 100 * p.2 := Iff.rfl

/-- Transient BTB intermediate-phase small-velocity region $\mathcal{R}_4$ defined by
$v > 63/100 - 53/100\,\varphi$, $11/10 < \varphi < 5/2$, and $v < 55/100$. -/
def regionR4 : Set (ℝ × ℝ) :=
  {p | p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧ p.1 < 55 / 100}

lemma regionR4_def : regionR4 =
    {p | p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧ p.1 < 55 / 100} := rfl

@[simp, grind =]
lemma mem_regionR4_iff {p : ℝ × ℝ} :
    p ∈ regionR4 ↔
      p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧ p.1 < 55 / 100 := Iff.rfl

/-- Transient BB large-phase small-velocity region
$\mathcal{R}_5 = \{ (v, \varphi) \mid 5/2 < \varphi < \pi \land v < 55/100 \}$. -/
def regionR5 : Set (ℝ × ℝ) := {p | 5 / 2 < p.2 ∧ p.2 < Real.pi ∧ p.1 < 55 / 100}

lemma regionR5_def : regionR5 = {p | 5 / 2 < p.2 ∧ p.2 < Real.pi ∧ p.1 < 55 / 100} := rfl

@[simp, grind =]
lemma mem_regionR5_iff {p : ℝ × ℝ} :
    p ∈ regionR5 ↔ 5 / 2 < p.2 ∧ p.2 < Real.pi ∧ p.1 < 55 / 100 := Iff.rfl

/-- Product-interval decomposition of `regionR1`. -/
theorem regionR1_eq_prod :
    regionR1 = Set.Icc (63 / 100) (94 / 100) ×ˢ Set.Icc (15 / 100) (45 / 100) := by
  ext ⟨v, φ⟩
  simp only [mem_regionR1_iff, Set.mem_prod, Set.mem_Icc]
  tauto

/-- Compactness of the rectangular region $\mathcal{R}_1$. -/
theorem isCompact_regionR1 : IsCompact regionR1 := by
  rw [regionR1_eq_prod]
  exact isCompact_Icc.prod isCompact_Icc

theorem disjoint_resetRegion_regionR1 : Disjoint resetRegion regionR1 :=
  Set.disjoint_left.mpr fun _ hp h1 ↦ by
    have hpi := pi_gt_314
    rcases hp with hgt | hlt <;> linarith [h1.2.2.1, h1.2.2.2]

theorem disjoint_resetRegion_regionR2 : Disjoint resetRegion regionR2 :=
  Set.disjoint_left.mpr fun _ hp h2 ↦ by rcases hp with hgt | hlt <;> linarith [h2.1, h2.2.1]

theorem disjoint_resetRegion_regionR3 : Disjoint resetRegion regionR3 :=
  Set.disjoint_left.mpr fun _ hp h3 ↦ by rcases hp with hgt | hlt <;> linarith [h3.1, h3.2.1]

theorem disjoint_resetRegion_regionR4 : Disjoint resetRegion regionR4 :=
  Set.disjoint_left.mpr fun _ hp h4 ↦ by
    have hpi := pi_gt_314
    rcases hp with hgt | hlt <;> linarith [h4.2.1, h4.2.2.1]

theorem disjoint_resetRegion_regionR5 : Disjoint resetRegion regionR5 :=
  Set.disjoint_left.mpr fun _ hp h5 ↦ by rcases hp with hgt | hlt <;> linarith [h5.1, h5.2.1]

/-- Disjointness of `regionR1` and `regionR2`. -/
theorem disjoint_regionR1_regionR2 : Disjoint regionR1 regionR2 :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2.2.2 h1

theorem disjoint_regionR1_regionR3 : Disjoint regionR1 regionR3 :=
  Set.disjoint_left.mpr fun _ h1 h3 ↦ by linarith [h1.1, h1.2.2.1, h3.2.2.2]

theorem disjoint_regionR1_regionR4 : Disjoint regionR1 regionR4 :=
  Set.disjoint_left.mpr fun _ h1 h4 ↦ by linarith [h1.2.2.2, h4.2.1]

theorem disjoint_regionR1_regionR5 : Disjoint regionR1 regionR5 :=
  Set.disjoint_left.mpr fun _ h1 h5 ↦ by linarith [h1.2.2.2, h5.1]

theorem disjoint_regionR2_regionR3 : Disjoint regionR2 regionR3 :=
  Set.disjoint_left.mpr fun _ h2 h3 ↦ by linarith [h2.2.2.1, h3.2.2.2]

theorem disjoint_regionR2_regionR4 : Disjoint regionR2 regionR4 :=
  Set.disjoint_left.mpr fun _ h2 h4 ↦ by linarith [h2.2.2.2.1, h4.2.2.2]

theorem disjoint_regionR2_regionR5 : Disjoint regionR2 regionR5 :=
  Set.disjoint_left.mpr fun _ h2 h5 ↦ by linarith [h2.2.2.2.1, h5.2.2]

theorem disjoint_regionR3_regionR4 : Disjoint regionR3 regionR4 :=
  Set.disjoint_left.mpr fun _ h3 h4 ↦ by linarith [h3.2.2.2, h4.1]

/-- Disjointness of `regionR3` and `regionR5`: on $\mathcal{R}_5$, $\varphi > 5/2$ forces
$63/100 - 53/100\,\varphi < 0$, whereas $v > 0$ on $\mathcal{R}_3$. -/
theorem disjoint_regionR3_regionR5 : Disjoint regionR3 regionR5 :=
  Set.disjoint_left.mpr fun _ h3 h5 ↦ by linarith [h3.2.2.1, h3.2.2.2, h5.1]

theorem disjoint_regionR4_regionR5 : Disjoint regionR4 regionR5 :=
  Set.disjoint_left.mpr fun _ h4 h5 ↦ by linarith [h4.2.2.1, h5.1]

/-- Indexed family of the six state-space regions
`![resetRegion, regionR1, regionR2, regionR3, regionR4, regionR5]`. -/
def stateRegionFamily : Fin 6 → Set (ℝ × ℝ) :=
  ![resetRegion, regionR1, regionR2, regionR3, regionR4, regionR5]

lemma stateRegionFamily_def :
    stateRegionFamily = ![resetRegion, regionR1, regionR2, regionR3, regionR4, regionR5] := rfl

/-- Pairwise disjointness of the collection
`{resetRegion, regionR1, regionR2, regionR3, regionR4, regionR5}`. -/
theorem pairwiseDisjoint_stateRegions :
    ({resetRegion, regionR1, regionR2, regionR3, regionR4, regionR5} :
      Set (Set (ℝ × ℝ))).PairwiseDisjoint id := by
  rintro s hs t ht hst
  dsimp only [Function.onFun, id]
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hst
    | exact disjoint_resetRegion_regionR1 | exact disjoint_resetRegion_regionR1.symm
    | exact disjoint_resetRegion_regionR2 | exact disjoint_resetRegion_regionR2.symm
    | exact disjoint_resetRegion_regionR3 | exact disjoint_resetRegion_regionR3.symm
    | exact disjoint_resetRegion_regionR4 | exact disjoint_resetRegion_regionR4.symm
    | exact disjoint_resetRegion_regionR5 | exact disjoint_resetRegion_regionR5.symm
    | exact disjoint_regionR1_regionR2 | exact disjoint_regionR1_regionR2.symm
    | exact disjoint_regionR1_regionR3 | exact disjoint_regionR1_regionR3.symm
    | exact disjoint_regionR1_regionR4 | exact disjoint_regionR1_regionR4.symm
    | exact disjoint_regionR1_regionR5 | exact disjoint_regionR1_regionR5.symm
    | exact disjoint_regionR2_regionR3 | exact disjoint_regionR2_regionR3.symm
    | exact disjoint_regionR2_regionR4 | exact disjoint_regionR2_regionR4.symm
    | exact disjoint_regionR2_regionR5 | exact disjoint_regionR2_regionR5.symm
    | exact disjoint_regionR3_regionR4 | exact disjoint_regionR3_regionR4.symm
    | exact disjoint_regionR3_regionR5 | exact disjoint_regionR3_regionR5.symm
    | exact disjoint_regionR4_regionR5 | exact disjoint_regionR4_regionR5.symm

/-- All six state-space regions `resetRegion`, `regionR1`, `regionR2`, `regionR3`, `regionR4`, and
`regionR5` are pairwise disjoint as an indexed family on `Fin 6`. -/
theorem pairwise_disjoint_stateRegionFamily :
    Pairwise (Function.onFun Disjoint stateRegionFamily) := by
  intro i j hij
  dsimp only [Function.onFun]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact disjoint_resetRegion_regionR1 | exact disjoint_resetRegion_regionR1.symm
    | exact disjoint_resetRegion_regionR2 | exact disjoint_resetRegion_regionR2.symm
    | exact disjoint_resetRegion_regionR3 | exact disjoint_resetRegion_regionR3.symm
    | exact disjoint_resetRegion_regionR4 | exact disjoint_resetRegion_regionR4.symm
    | exact disjoint_resetRegion_regionR5 | exact disjoint_resetRegion_regionR5.symm
    | exact disjoint_regionR1_regionR2 | exact disjoint_regionR1_regionR2.symm
    | exact disjoint_regionR1_regionR3 | exact disjoint_regionR1_regionR3.symm
    | exact disjoint_regionR1_regionR4 | exact disjoint_regionR1_regionR4.symm
    | exact disjoint_regionR1_regionR5 | exact disjoint_regionR1_regionR5.symm
    | exact disjoint_regionR2_regionR3 | exact disjoint_regionR2_regionR3.symm
    | exact disjoint_regionR2_regionR4 | exact disjoint_regionR2_regionR4.symm
    | exact disjoint_regionR2_regionR5 | exact disjoint_regionR2_regionR5.symm
    | exact disjoint_regionR3_regionR4 | exact disjoint_regionR3_regionR4.symm
    | exact disjoint_regionR3_regionR5 | exact disjoint_regionR3_regionR5.symm
    | exact disjoint_regionR4_regionR5 | exact disjoint_regionR4_regionR5.symm

/-- Although `regionR1` and `regionR2` are disjoint in $\mathbb{R}^2$, their velocity projections
`Prod.fst '' regionR1` and `Prod.fst '' regionR2` overlap (witnessed at $v = 799/1000$). -/
theorem fst_image_regionR1_inter_regionR2_nonempty :
    (Prod.fst '' regionR1 ∩ Prod.fst '' regionR2).Nonempty := by
  refine ⟨799 / 1000, ⟨(799 / 1000, 298 / 1000), ?_, rfl⟩, ⟨(799 / 1000, 1150 / 1000), ?_, rfl⟩⟩
  · rw [mem_regionR1_iff]; norm_num
  · rw [mem_regionR2_iff, mem_regionR1_iff]
    have hpi := pi_gt_314
    refine ⟨by norm_num, by linarith, by norm_num, by norm_num, ?_⟩
    norm_num

/-- Although `regionR1` and `regionR2` are disjoint in $\mathbb{R}^2$, their phase projections
`Prod.snd '' regionR1` and `Prod.snd '' regionR2` overlap (witnessed at $\varphi = 298/1000$). -/
theorem snd_image_regionR1_inter_regionR2_nonempty :
    (Prod.snd '' regionR1 ∩ Prod.snd '' regionR2).Nonempty := by
  refine ⟨298 / 1000, ⟨(843 / 1000, 298 / 1000), ?_, rfl⟩, ⟨(3 / 5, 298 / 1000), ?_, rfl⟩⟩
  · rw [mem_regionR1_iff]; norm_num
  · rw [mem_regionR2_iff, mem_regionR1_iff]
    have hpi := pi_gt_314
    refine ⟨by norm_num, by linarith, by norm_num, by norm_num, ?_⟩
    norm_num

/-- Piecewise-polynomial composite approximate return map $\mathcal{M}(v, \varphi)$ parameterized
by $d \in \mathbb{R}$, following the exact cascading conditional structure on the VI state
space. -/
noncomputable def compositeMap (d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 > Real.pi ∨ p.2 < 0 then (p.1, 6 / 5)
  else if p ∈ regionR1 then (mapF1 d p.1 p.2, mapG1 d p.1 p.2)
  else if p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100 then (mapF2 d p.1, mapG2 d p.2)
  else if p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧ p.1 < 55 / 100 then
    (mapF4 d p.1, mapG4 d p.2)
  else if 5 / 2 < p.2 ∧ p.2 < Real.pi ∧ p.1 < 55 / 100 then (mapF5 d p.1, mapG5 d p.2)
  else if p.1 < 63 / 100 - 53 / 100 * p.2 then (mapF3 p.1 p.2, mapG3 p.1 p.2)
  else p

lemma compositeMap_def (d : ℝ) (p : ℝ × ℝ) :
    compositeMap d p =
      if p.2 > Real.pi ∨ p.2 < 0 then (p.1, 6 / 5)
      else if p ∈ regionR1 then (mapF1 d p.1 p.2, mapG1 d p.1 p.2)
      else if p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100 then (mapF2 d p.1, mapG2 d p.2)
      else if p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧ p.1 < 55 / 100 then
        (mapF4 d p.1, mapG4 d p.2)
      else if 5 / 2 < p.2 ∧ p.2 < Real.pi ∧ p.1 < 55 / 100 then (mapF5 d p.1, mapG5 d p.2)
      else if p.1 < 63 / 100 - 53 / 100 * p.2 then (mapF3 p.1 p.2, mapG3 p.1 p.2)
      else p := rfl

/-- Evaluation of `compositeMap` on `resetRegion`: phase resets to $6/5$ while velocity is
preserved. -/
theorem compositeMap_of_mem_resetRegion {d : ℝ} {p : ℝ × ℝ} (hp : p ∈ resetRegion) :
    compositeMap d p = (p.1, 6 / 5) := by
  have h1 : p.2 > Real.pi ∨ p.2 < 0 := hp
  simp only [compositeMap_def, h1, ↓reduceIte]

/-- Evaluation of `compositeMap` on `regionR1` via $(f_1, g_1)$. -/
theorem compositeMap_of_mem_regionR1 {d : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionR1) :
    compositeMap d p = (mapF1 d p.1 p.2, mapG1 d p.1 p.2) := by
  have hnot_reset : ¬ (p.2 > Real.pi ∨ p.2 < 0) :=
    Set.disjoint_right.mp disjoint_resetRegion_regionR1 hp
  simp only [compositeMap_def, hnot_reset, hp, ↓reduceIte]

/-- Evaluation of `compositeMap` on `regionR2` via $(f_2, g_2)$. -/
theorem compositeMap_of_mem_regionR2 {d : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionR2) :
    compositeMap d p = (mapF2 d p.1, mapG2 d p.2) := by
  have hnot_reset : ¬ (p.2 > Real.pi ∨ p.2 < 0) :=
    Set.disjoint_right.mp disjoint_resetRegion_regionR2 hp
  rcases hp with ⟨_, _, hline, hv, hnot_r1⟩
  rw [compositeMap_def]
  split_ifs <;> tauto

/-- Evaluation of `compositeMap` on `regionR4` via $(f_4, g_4)$. -/
theorem compositeMap_of_mem_regionR4 {d : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionR4) :
    compositeMap d p = (mapF4 d p.1, mapG4 d p.2) := by
  have hnot_reset : ¬ (p.2 > Real.pi ∨ p.2 < 0) :=
    Set.disjoint_right.mp disjoint_resetRegion_regionR4 hp
  have hnot_r1 : p ∉ regionR1 := Set.disjoint_right.mp disjoint_regionR1_regionR4 hp
  have hnot_b3 : ¬ (p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100) := fun ⟨_, hv⟩ ↦ by
    linarith [hp.2.2.2]
  have hb4 : p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧ p.1 < 55 / 100 := hp
  rw [compositeMap_def]
  split_ifs; tauto

/-- Evaluation of `compositeMap` on `regionR5` via $(f_5, g_5)$. -/
theorem compositeMap_of_mem_regionR5 {d : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionR5) :
    compositeMap d p = (mapF5 d p.1, mapG5 d p.2) := by
  have hnot_reset : ¬ (p.2 > Real.pi ∨ p.2 < 0) :=
    Set.disjoint_right.mp disjoint_resetRegion_regionR5 hp
  have hnot_r1 : p ∉ regionR1 := Set.disjoint_right.mp disjoint_regionR1_regionR5 hp
  have hnot_b3 : ¬ (p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100) := fun ⟨_, hv⟩ ↦ by
    linarith [hp.2.2]
  have hnot_r4 : ¬ (p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧
      p.1 < 55 / 100) := Set.disjoint_right.mp disjoint_regionR4_regionR5 hp
  have hb5 : 5 / 2 < p.2 ∧ p.2 < Real.pi ∧ p.1 < 55 / 100 := hp
  rw [compositeMap_def]
  split_ifs; tauto

/-- Evaluation of `compositeMap` on `regionR3` via $(f_3, g_3)$. -/
theorem compositeMap_of_mem_regionR3 {d : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionR3) :
    compositeMap d p = (mapF3 p.1 p.2, mapG3 p.1 p.2) := by
  have hnot_reset : ¬ (p.2 > Real.pi ∨ p.2 < 0) :=
    Set.disjoint_right.mp disjoint_resetRegion_regionR3 hp
  have hnot_r1 : p ∉ regionR1 := Set.disjoint_right.mp disjoint_regionR1_regionR3 hp
  have hnot_b3 : ¬ (p.1 > 63 / 100 - 53 / 100 * p.2 ∧ p.1 > 55 / 100) := fun ⟨hl, _⟩ ↦ by
    linarith [hp.2.2.2]
  have hnot_r4 : ¬ (p.1 > 63 / 100 - 53 / 100 * p.2 ∧ 11 / 10 < p.2 ∧ p.2 < 5 / 2 ∧
      p.1 < 55 / 100) := Set.disjoint_right.mp disjoint_regionR3_regionR4.symm hp
  have hnot_r5 : ¬ (5 / 2 < p.2 ∧ p.2 < Real.pi ∧ p.1 < 55 / 100) :=
    Set.disjoint_right.mp disjoint_regionR3_regionR5.symm hp
  have hb6 : p.1 < 63 / 100 - 53 / 100 * p.2 := hp.2.2.2
  rw [compositeMap_def]
  split_ifs; tauto

/-- On `regionR2`, `compositeMap d` agrees with the separable map `Prod.map (mapF2 d) (mapG2 d)`. -/
theorem eqOn_compositeMap_regionR2 (d : ℝ) :
    Set.EqOn (compositeMap d) (Prod.map (mapF2 d) (mapG2 d)) regionR2 :=
  fun _ hp ↦ compositeMap_of_mem_regionR2 hp

/-- On `regionR4`, `compositeMap d` agrees with the separable map `Prod.map (mapF4 d) (mapG4 d)`. -/
theorem eqOn_compositeMap_regionR4 (d : ℝ) :
    Set.EqOn (compositeMap d) (Prod.map (mapF4 d) (mapG4 d)) regionR4 :=
  fun _ hp ↦ compositeMap_of_mem_regionR4 hp

/-- On `regionR5`, `compositeMap d` agrees with the separable map `Prod.map (mapF5 d) (mapG5 d)`. -/
theorem eqOn_compositeMap_regionR5 (d : ℝ) :
    Set.EqOn (compositeMap d) (Prod.map (mapF5 d) (mapG5 d)) regionR5 :=
  fun _ hp ↦ compositeMap_of_mem_regionR5 hp

/-- Continuity of `compositeMap d` restricted to `regionR1`. -/
theorem continuousOn_compositeMap_regionR1 (d : ℝ) : ContinuousOn (compositeMap d) regionR1 :=
  ((continuous_mapF1 d).prodMk (continuous_mapG1 d)).continuousOn.congr
    fun _ hp ↦ compositeMap_of_mem_regionR1 hp

/-- Continuity of `compositeMap d` restricted to `regionR2`. -/
theorem continuousOn_compositeMap_regionR2 (d : ℝ) : ContinuousOn (compositeMap d) regionR2 :=
  ((continuous_mapF2 d).prodMap (continuous_mapG2 d)).continuousOn.congr
    (eqOn_compositeMap_regionR2 d)

/-- Continuity of `compositeMap d` restricted to `regionR3`. -/
theorem continuousOn_compositeMap_regionR3 (d : ℝ) : ContinuousOn (compositeMap d) regionR3 :=
  (continuous_mapF3.prodMk continuous_mapG3).continuousOn.congr
    fun _ hp ↦ compositeMap_of_mem_regionR3 hp

/-- Continuity of `compositeMap d` restricted to `regionR4`. -/
theorem continuousOn_compositeMap_regionR4 (d : ℝ) : ContinuousOn (compositeMap d) regionR4 :=
  ((continuous_mapF4 d).prodMap (continuous_mapG4 d)).continuousOn.congr
    (eqOn_compositeMap_regionR4 d)

/-- Continuity of `compositeMap d` restricted to `regionR5`. -/
theorem continuousOn_compositeMap_regionR5 (d : ℝ) : ContinuousOn (compositeMap d) regionR5 :=
  ((continuous_mapF5 d).prodMap (continuous_mapG5 d)).continuousOn.congr
    (eqOn_compositeMap_regionR5 d)

/-- Resetting a state $p \in \mathrm{resetRegion}$ with velocity $p_1 > 55/100$ places the next
state directly into the transient region `regionR2`. -/
theorem compositeMap_mem_regionR2_of_mem_resetRegion {d : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ resetRegion) (hv : 55 / 100 < p.1) : compositeMap d p ∈ regionR2 := by
  rw [compositeMap_of_mem_resetRegion hp, mem_regionR2_iff, mem_regionR1_iff]
  have hpi := pi_gt_314
  refine ⟨by norm_num, by linarith, by linarith, hv, ?_⟩
  norm_num

/-! ### Benchmark Region Memberships and Cobweb Navigation Validation -/

/-- The small-coordinate validation initial state $(1/5, 1/10)$ ($v_0 = 0.2, \varphi_0 = 0.1$)
belongs to `regionR3`. -/
theorem mem_regionR3_benchmark_initial : ((1 / 5 : ℝ), 1 / 10) ∈ regionR3 := by
  rw [mem_regionR3_iff]
  have hpi := pi_gt_314
  exact ⟨by norm_num, by linarith, by norm_num, by norm_num⟩

/-- The intermediate-phase validation initial state $(7/20, \pi/2)$
($v_0 = 0.35, \varphi_0 = \pi/2$) belongs to `regionR4`. -/
theorem mem_regionR4_benchmark_pi_div_two : ((7 / 20 : ℝ), Real.pi / 2) ∈ regionR4 := by
  rw [mem_regionR4_iff]
  have hlo := pi_gt_314
  have hhi := pi_lt_315
  exact ⟨by linarith, by linarith, by linarith, by norm_num⟩

/-- Cobweb navigation Step 1 output $(93/1000, 2116/1000)$ ($v_1 = 0.093, \varphi_1 = 2.116$)
belongs to `regionR4`. -/
theorem mem_regionR4_cobweb_step1 : ((93 / 1000 : ℝ), 2116 / 1000) ∈ regionR4 := by
  rw [mem_regionR4_iff]; norm_num

/-- Cobweb navigation Step 2 output $(799/1000, 1150/1000)$ ($v_2 = 0.799, \varphi_2 = 1.150$)
belongs to `regionR2`. -/
theorem mem_regionR2_cobweb_step2 : ((799 / 1000 : ℝ), 1150 / 1000) ∈ regionR2 := by
  rw [mem_regionR2_iff, mem_regionR1_iff]
  have hpi := pi_gt_314
  refine ⟨by norm_num, by linarith, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Cobweb navigation Step 3 output $(843/1000, 298/1000)$ ($v_3 = 0.843, \varphi_3 = 0.298$)
belongs to `regionR1`. -/
theorem mem_regionR1_cobweb_step3 : ((843 / 1000 : ℝ), 298 / 1000) ∈ regionR1 := by
  rw [mem_regionR1_iff]; norm_num

/-- Cobweb navigation Step 4 benchmark state $(844/1000, 396/1000)$
($v_4 = 0.844, \varphi_4 = 0.396$) belongs to `regionR1`. -/
theorem mem_regionR1_cobweb_step4 : ((844 / 1000 : ℝ), 396 / 1000) ∈ regionR1 := by
  rw [mem_regionR1_iff]; norm_num

/-- Applying the exact composite map at $d = 35/100$ to the Step 3 cobweb state
$(843/1000, 298/1000) \in \mathcal{R}_1$ keeps the trajectory inside $\mathcal{R}_1$. -/
theorem mem_regionR1_compositeMap_cobweb_step3 :
    compositeMap (35 / 100) (843 / 1000, 298 / 1000) ∈ regionR1 := by
  rw [compositeMap_of_mem_regionR1 mem_regionR1_cobweb_step3, mem_regionR1_iff,
    mapF1_def, mapG1_def]
  norm_num

/-- Benchmark state $(12/100, 305/100)$ ($v_k = 0.12, \varphi_k = 3.05$) belongs to `regionR5`. -/
theorem mem_regionR5_benchmark : ((12 / 100 : ℝ), 305 / 100) ∈ regionR5 := by
  rw [mem_regionR5_iff]
  have hpi := pi_gt_314
  exact ⟨by norm_num, by linarith, by norm_num⟩

/-- Cobweb Step 1 projection-overlap disambiguation: $v_0 = 1/5$ lies in the velocity projections of
$\mathcal{R}_3$, $\mathcal{R}_4$, and $\mathcal{R}_5$, while $\varphi_0 = 1/10$ lies in the phase
projections of $\mathcal{R}_2$ and $\mathcal{R}_3$, with $(1/5, 1/10) \in \mathcal{R}_3$. -/
theorem cobweb_step1_projection_overlap :
    (1 / 5 : ℝ) ∈ Prod.fst '' regionR3 ∧
      (1 / 5 : ℝ) ∈ Prod.fst '' regionR4 ∧
      (1 / 5 : ℝ) ∈ Prod.fst '' regionR5 ∧
      (1 / 10 : ℝ) ∈ Prod.snd '' regionR2 ∧
      (1 / 10 : ℝ) ∈ Prod.snd '' regionR3 := by
  have hpi := pi_gt_314
  refine ⟨⟨(1 / 5, 1 / 10), mem_regionR3_benchmark_initial, rfl⟩,
    ⟨(1 / 5, 2), by rw [mem_regionR4_iff]; norm_num, rfl⟩,
    ⟨(1 / 5, 3), ⟨by norm_num, by linarith, by norm_num⟩, rfl⟩,
    ⟨(4 / 5, 1 / 10), ?_, rfl⟩,
    ⟨(1 / 5, 1 / 10), mem_regionR3_benchmark_initial, rfl⟩⟩
  rw [mem_regionR2_iff, mem_regionR1_iff]
  refine ⟨by norm_num, by linarith, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Cobweb Step 2 projection-overlap disambiguation: $v_1 = 93/1000$ lies in the velocity
projections of $\mathcal{R}_3$, $\mathcal{R}_4$, and $\mathcal{R}_5$, while $\varphi_1 = 2116/1000$
lies in the phase projections of $\mathcal{R}_2$ and $\mathcal{R}_4$. -/
theorem cobweb_step2_projection_overlap :
    (93 / 1000 : ℝ) ∈ Prod.fst '' regionR3 ∧
      (93 / 1000 : ℝ) ∈ Prod.fst '' regionR4 ∧
      (93 / 1000 : ℝ) ∈ Prod.fst '' regionR5 ∧
      (2116 / 1000 : ℝ) ∈ Prod.snd '' regionR2 ∧
      (2116 / 1000 : ℝ) ∈ Prod.snd '' regionR4 := by
  have hpi := pi_gt_314
  refine ⟨⟨(93 / 1000, 1 / 10), ⟨by norm_num, by linarith, by norm_num, by norm_num⟩, rfl⟩,
    ⟨(93 / 1000, 2116 / 1000), mem_regionR4_cobweb_step1, rfl⟩,
    ⟨(93 / 1000, 3), ⟨by norm_num, by linarith, by norm_num⟩, rfl⟩,
    ⟨(4 / 5, 2116 / 1000), ?_, rfl⟩,
    ⟨(93 / 1000, 2116 / 1000), mem_regionR4_cobweb_step1, rfl⟩⟩
  rw [mem_regionR2_iff, mem_regionR1_iff]
  refine ⟨by norm_num, by linarith, by norm_num, by norm_num, ?_⟩
  norm_num

end CompositeMap

end Papers.arxiv_2404_06291
