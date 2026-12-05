module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791v1,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14791.AvgCaseAlg
public import Papers.arxiv_2412_14791.AvgCaseErrorChar
public import Papers.arxiv_2412_14791.AvgCaseExp
public import Papers.arxiv_2412_14791.WorstCase

/-!
# Main Results: Average-Case and Worst-Case Tractability with Gevrey Kernels

This module states and proves the headline results of Wanting Lu and Heping Wang,
*Average case tractability of multivariate approximation with Gevrey type kernels*
(`arXiv:2412.14791`, DOI `10.1016/j.jco.2025.101957`), directly in terms of the genuine
operator-theoretic minimal errors:

- `minWorstCaseError`: `e^{wor}(n, d)` for `S_d : G^{α,β,p}(𝕋^d) → L²(𝕋^d, ℝ)`
- `minAvgCaseError`: `e^{avg}(n, d)` for `APP_d : C(𝕋^d, ℝ) → L²(𝕋^d, ℝ)` under the zero-mean
  Gaussian measure `gevreyGaussianMeasure` with covariance kernel `gevreyKernel`
- `minWorstCaseLInfError`: `e_∞^{wor}(n, d)` for `S_{∞,d} : G_ℂ^{α,β,p}(𝕋^d) → L∞(𝕋^d, ℂ)`

All proofs rely solely on standard Lean axioms.

## Main declarations

- `infoComplexity_minWorstCaseError_eq_spectral`, `infoComplexity_minAvgCaseError_eq_spectral`,
  `infoComplexity_minWorstCaseLInfError_eq_minAvgCaseError`: operator-to-spectral bridges
- `lemma_2_1`: complete worst-case tractability and exponential convergence classification
- `theorem_2_2`: complete average-case algebraic tractability classification
- `theorem_2_3`: complete average-case exponential convergence and tractability classification
- `remark_2_5_alg_tractability`, `remark_2_5_exp_tractability`: transfer of Theorems 2.2 and 2.3
  to worst-case `L∞` approximation
- `lemma_3_2`, `lemma_3_3`: operator-level versions of Section 3 auxiliary lemmas (with Lemma 3.1
  in `LatticeCount.lean`)

## Source correspondence

Section 2.2 eq. (2.33), Section 2.4 (Lemma 2.1, Theorems 2.2 and 2.3, Remarks 2.4 and 2.5), and
Section 3 (Lemmas 3.1–3.3) in `main.tex` (`arXiv:2412.14791`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2412_14791

/-! ### Operator-level information complexity bridges -/

/-- For `d ≥ 1`, worst-case information complexity on `minWorstCaseError` coincides with the
spectral worst-case information complexity. -/
theorem infoComplexity_minWorstCaseError_eq_spectral {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    infoComplexity (minWorstCaseError α β p hα hβ hp) cri ε d =
      infoComplexity (spectralWorErr α β p) cri ε d := by
  simp only [infoComplexity_def, minWorstCaseError_eq_spectralWorErr hd hα hβ hp]

/-- In the worst-case setting, the normalized and absolute error criteria coincide since
`e^{wor}(0, d) = 1`. -/
theorem infoComplexity_minWorstCaseError_nor_eq_abs {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    infoComplexity (minWorstCaseError α β p hα hβ hp) .nor ε d =
      infoComplexity (minWorstCaseError α β p hα hβ hp) .abs ε d := by
  simp only [infoComplexity_def, criValue_nor, criValue_abs,
    minWorstCaseError_zero_eq_one hd hα hβ hp]

/-- For `d ≥ 1`, average-case information complexity on `minAvgCaseError` coincides with the
spectral average-case information complexity. -/
theorem infoComplexity_minAvgCaseError_eq_spectral {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    infoComplexity (minAvgCaseError α β p) cri ε d =
      infoComplexity (spectralAvgErr α β p) cri ε d := by
  simp only [infoComplexity_def, minAvgCaseError_eq_spectralAvgErr hd hα hβ hp]

/-- Comparison `n^{NOR}(ε, d) ≤ n^{ABS}(ε, d)` in the average-case setting. -/
theorem infoComplexity_minAvgCaseError_nor_le_abs {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    infoComplexity (minAvgCaseError α β p) .nor ε d ≤
      infoComplexity (minAvgCaseError α β p) .abs ε d := by
  rw [infoComplexity_minAvgCaseError_eq_spectral hα hβ hp .nor hd ε,
    infoComplexity_minAvgCaseError_eq_spectral hα hβ hp .abs hd ε]
  exact infoComplexity_spectralAvgErr_nor_le_abs hd hα hβ hp hε

/-- Information-complexity equality between worst-case `L∞` and average-case `L²` approximation:
for `d ≥ 1` and `★ ∈ {ABS, NOR}`, `n_∞^{wor, ★}(ε, d) = n^{avg, ★}(ε, d)`. -/
theorem infoComplexity_minWorstCaseLInfError_eq_minAvgCaseError {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri ε d =
      infoComplexity (minAvgCaseError α β p) cri ε d := by
  simp only [infoComplexity_def, minWorstCaseLInfError_eq_minAvgCaseError hd hα hβ hp]

/-! ### Section 3 auxiliary lemmas in operator form -/

/-- Sufficient trace-power condition for average-case ALG-`(s, t)`-weak tractability directly on
`minAvgCaseError`. -/
theorem lemma_3_2 {α β p t τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (cri : ErrorCriterion) (ht : 0 < t) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hlim : Tendsto (fun d : ℕ ↦
      Real.log ((∑' j : ℕ, (gevreyEig d α β p j) ^ τ) ^ (1 / τ) /
        criValue (minAvgCaseError α β p 0 d) cri) / (d : ℝ) ^ t) atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    IsAlgWeaklyTractableST (infoComplexity (minAvgCaseError α β p) cri) s t := by
  have hlim' : Tendsto (fun d : ℕ ↦
      Real.log ((∑' j : ℕ, (gevreyEig d α β p j) ^ τ) ^ (1 / τ) /
        criValue (spectralAvgErr α β p 0 d) cri) / (d : ℝ) ^ t) atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    rw [minAvgCaseError_eq_spectralAvgErr hd hα hβ hp]
  exact (isAlgWeaklyTractableST_congr fun d hd ε _ _ ↦
    infoComplexity_minAvgCaseError_eq_spectral hα hβ hp cri hd ε).mpr
    (lemma_3_2_spectral hα hβ hp cri ht hτ0 hτ1 hlim' hs)

/-- Lower bound on normalized average-case information complexity directly on `minAvgCaseError`:
for `d ≥ 1` and `ε > 0`, `n^{NOR}(ε, d) ≥ (1 - ε²) · (e^{avg}(0, d))²`. -/
theorem lemma_3_3 {d : ℕ} (hd : 1 ≤ d) {α β p ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hε0 : 0 < ε) :
    (1 - ε ^ 2) * (minAvgCaseError α β p 0 d) ^ 2 ≤
      (infoComplexity (minAvgCaseError α β p) .nor ε d : ℝ) := by
  rw [minAvgCaseError_eq_spectralAvgErr hd hα hβ hp,
    spectralAvgErr_zero_sq hd hα hβ hp,
    infoComplexity_minAvgCaseError_eq_spectral hα hβ hp .nor hd ε]
  exact lemma_3_3_spectral hd hα hβ hp hε0

/-! ### Lemma 2.1: Worst-case tractability and exponential convergence -/

/-- Complete worst-case algebraic and exponential tractability classification for the periodic
Gevrey embedding `S_d : G^{α,β,p}(𝕋^d) → L²(𝕋^d, ℝ)` under either `ABS` or `NOR`. -/
theorem lemma_2_1 {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    (¬ IsAlgPT (infoComplexity (minWorstCaseError α β p hα hβ hp) cri) ∧
      ¬ IsAlgSPT (infoComplexity (minWorstCaseError α β p hα hβ hp) cri)) ∧
    (IsAlgQPT (infoComplexity (minWorstCaseError α β p hα hβ hp) cri) ↔ p ≤ α) ∧
    (IsAlgUWT (infoComplexity (minWorstCaseError α β p hα hβ hp) cri) ∧
      (∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
        IsAlgWeaklyTractableST (infoComplexity (minWorstCaseError α β p hα hβ hp) cri) s t) ∧
      IsAlgWT (infoComplexity (minWorstCaseError α β p hα hβ hp) cri)) ∧
    (IsExpConv (minWorstCaseError α β p hα hβ hp) ∧
      (∀ d ≥ 1, expConvExponent (minWorstCaseError α β p hα hβ hp) d = α / (d : ℝ)) ∧
      ¬ IsUExpConv (minWorstCaseError α β p hα hβ hp)) ∧
    (¬ IsExpUWT (infoComplexity (minWorstCaseError α β p hα hβ hp) cri)) ∧
    (IsExpWT (infoComplexity (minWorstCaseError α β p hα hβ hp) cri) ↔ p < α) ∧
    (∀ s > (0 : ℝ), ∀ t > (0 : ℝ),
      IsExpWeaklyTractableST (infoComplexity (minWorstCaseError α β p hα hβ hp) cri) s t ↔
        1 < t ∨ p / α < s) := by
  have hcomp : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      infoComplexity (minWorstCaseError α β p hα hβ hp) cri ε d =
        infoComplexity (spectralWorErr α β p) cri ε d :=
    fun d hd ε _ _ ↦ infoComplexity_minWorstCaseError_eq_spectral hα hβ hp cri hd ε
  have herr : ∀ d ≥ 1, ∀ n : ℕ,
      minWorstCaseError α β p hα hβ hp n d = spectralWorErr α β p n d :=
    fun d hd n ↦ minWorstCaseError_eq_spectralWorErr hd hα hβ hp n
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [isAlgPT_congr hcomp]; exact not_isAlgPT_spectralWorErr hα hβ hp cri
  · rw [isAlgSPT_congr hcomp]; exact not_isAlgSPT_spectralWorErr hα hβ hp cri
  · rw [isAlgQPT_congr hcomp]; exact isAlgQPT_spectralWorErr_iff hα hβ hp cri
  · rw [isAlgUWT_congr hcomp]; exact isAlgUWT_spectralWorErr hα hβ hp cri
  · intro s hs t ht
    rw [isAlgWeaklyTractableST_congr hcomp]
    exact isAlgWeaklyTractableST_spectralWorErr hα hβ hp cri hs ht
  · rw [isAlgWT_congr hcomp]; exact isAlgWT_spectralWorErr hα hβ hp cri
  · rw [isExpConv_congr herr]; exact isExpConv_spectralWorErr hα hβ hp
  · intro d hd
    rw [expConvExponent_congr (herr d hd)]
    exact expConvExponent_spectralWorErr hα hβ hp hd
  · rw [isUExpConv_congr herr]; exact not_isUExpConv_spectralWorErr hα hβ hp
  · rw [isExpUWT_congr hcomp]; exact not_isExpUWT_spectralWorErr hα hβ hp cri
  · rw [isExpWT_congr hcomp]; exact isExpWT_spectralWorErr_iff hα hβ hp cri
  · intro s hs t ht
    rw [isExpWeaklyTractableST_congr hcomp]
    exact isExpWeaklyTractableST_spectralWorErr_iff hα hβ hp cri hs ht

/-! ### Theorem 2.2: Average-case algebraic tractability -/

/-- Complete average-case algebraic tractability classification for
`APP_d : C(𝕋^d, ℝ) → L²(𝕋^d, ℝ)` under the zero-mean Gevrey Gaussian measure
`gevreyGaussianMeasure`, for either `ABS` or `NOR`. -/
theorem theorem_2_2 {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    (∀ s > (0 : ℝ), ∀ t > (1 : ℝ),
      IsAlgWeaklyTractableST (infoComplexity (minAvgCaseError α β p) cri) s t) ∧
    (∀ s > (0 : ℝ), ∀ t > (0 : ℝ), t ≤ 1 →
      (IsAlgWeaklyTractableST (infoComplexity (minAvgCaseError α β p) cri) s t ↔
        IsAlgWT (infoComplexity (minAvgCaseError α β p) cri)) ∧
      (IsAlgWT (infoComplexity (minAvgCaseError α β p) cri) ↔
        IsAlgUWT (infoComplexity (minAvgCaseError α β p) cri)) ∧
      (IsAlgUWT (infoComplexity (minAvgCaseError α β p) cri) ↔ p < α)) ∧
    (¬ IsAlgQPT (infoComplexity (minAvgCaseError α β p) cri) ∧
      ¬ IsAlgPT (infoComplexity (minAvgCaseError α β p) cri) ∧
      ¬ IsAlgSPT (infoComplexity (minAvgCaseError α β p) cri)) ∧
    (SuffersCurseOfDim (infoComplexity (minAvgCaseError α β p) cri) ↔ α ≤ p) := by
  have hcomp : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      infoComplexity (minAvgCaseError α β p) cri ε d =
        infoComplexity (spectralAvgErr α β p) cri ε d :=
    fun d hd ε _ _ ↦ infoComplexity_minAvgCaseError_eq_spectral hα hβ hp cri hd ε
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs t ht
    rw [isAlgWeaklyTractableST_congr hcomp]
    exact isAlgWeaklyTractableST_spectralAvgErr_of_one_lt_t hα hβ hp cri hs ht
  · intro s hs t ht0 ht1
    rw [isAlgWeaklyTractableST_congr hcomp, isAlgWT_congr hcomp, isAlgUWT_congr hcomp,
      isAlgWeaklyTractableST_spectralAvgErr_iff_of_t_le_one hα hβ hp cri hs ht0 ht1,
      isAlgWT_spectralAvgErr_iff hα hβ hp cri,
      isAlgUWT_spectralAvgErr_iff hα hβ hp cri]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · rw [isAlgQPT_congr hcomp]; exact not_isAlgQPT_spectralAvgErr hα hβ hp cri
  · rw [isAlgPT_congr hcomp]; exact not_isAlgPT_spectralAvgErr hα hβ hp cri
  · rw [isAlgSPT_congr hcomp]; exact not_isAlgSPT_spectralAvgErr hα hβ hp cri
  · rw [suffersCurseOfDim_congr hcomp]; exact suffersCurseOfDim_spectralAvgErr_iff hα hβ hp cri

/-! ### Theorem 2.3: Average-case exponential convergence and EXP-tractability -/

/-- **Theorem 2.3**: Complete average-case exponential convergence and exponential tractability
classification for `APP_d : C(𝕋^d, ℝ) → L²(𝕋^d, ℝ)` under the zero-mean Gevrey Gaussian measure
`gevreyGaussianMeasure`, for either `ABS` or `NOR`. -/
theorem theorem_2_3 {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    (IsExpConv (minAvgCaseError α β p) ∧
      (∀ d ≥ 1, expConvExponent (minAvgCaseError α β p) d = α / (d : ℝ)) ∧
      ¬ IsUExpConv (minAvgCaseError α β p)) ∧
    (¬ IsExpUWT (infoComplexity (minAvgCaseError α β p) cri) ∧
      ¬ IsExpQPT (infoComplexity (minAvgCaseError α β p) cri) ∧
      ¬ IsExpPT (infoComplexity (minAvgCaseError α β p) cri) ∧
      ¬ IsExpSPT (infoComplexity (minAvgCaseError α β p) cri)) ∧
    (IsExpWT (infoComplexity (minAvgCaseError α β p) cri) ↔ p < α) ∧
    (∀ s > (0 : ℝ), ∀ t > (1 : ℝ),
      IsExpWeaklyTractableST (infoComplexity (minAvgCaseError α β p) cri) s t) ∧
    (∀ s > (0 : ℝ), s ≤ 1 → ∀ t > (0 : ℝ), t ≤ 1 →
      (IsExpWeaklyTractableST (infoComplexity (minAvgCaseError α β p) cri) s t ↔ p / α < s)) ∧
    (∀ s > (1 : ℝ), ∀ t > (0 : ℝ), t ≤ 1 →
      (IsExpWeaklyTractableST (infoComplexity (minAvgCaseError α β p) cri) s t ↔ p < α)) := by
  have hcomp : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      infoComplexity (minAvgCaseError α β p) cri ε d =
        infoComplexity (spectralAvgErr α β p) cri ε d :=
    fun d hd ε _ _ ↦ infoComplexity_minAvgCaseError_eq_spectral hα hβ hp cri hd ε
  have herr : ∀ d ≥ 1, ∀ n : ℕ,
      minAvgCaseError α β p n d = spectralAvgErr α β p n d :=
    fun d hd n ↦ minAvgCaseError_eq_spectralAvgErr hd hα hβ hp n
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [isExpConv_congr herr]; exact isExpConv_spectralAvgErr hα hβ hp
  · intro d hd
    rw [expConvExponent_congr (herr d hd)]
    exact expConvExponent_spectralAvgErr hα hβ hp hd
  · rw [isUExpConv_congr herr]; exact not_isUExpConv_spectralAvgErr hα hβ hp
  · rw [isExpUWT_congr hcomp]; exact not_isExpUWT_spectralAvgErr hα hβ hp cri
  · rw [isExpQPT_congr hcomp]; exact not_isExpQPT_spectralAvgErr hα hβ hp cri
  · rw [isExpPT_congr hcomp]; exact not_isExpPT_spectralAvgErr hα hβ hp cri
  · rw [isExpSPT_congr hcomp]; exact not_isExpSPT_spectralAvgErr hα hβ hp cri
  · rw [isExpWT_congr hcomp]; exact isExpWT_spectralAvgErr_iff hα hβ hp cri
  · intro s hs t ht
    rw [isExpWeaklyTractableST_congr hcomp]
    exact isExpWeaklyTractableST_spectralAvgErr_of_one_lt_t hα hβ hp cri hs ht
  · intro s hs0 hs1 t ht0 ht1
    rw [isExpWeaklyTractableST_congr hcomp]
    exact isExpWeaklyTractableST_spectralAvgErr_iff_of_s_le_one hα hβ hp cri hs0 hs1 ht0 ht1
  · intro s hs t ht0 ht1
    rw [isExpWeaklyTractableST_congr hcomp]
    exact isExpWeaklyTractableST_spectralAvgErr_iff_of_one_lt_s hα hβ hp cri hs ht0 ht1

/-! ### Remark 2.5: Transfer of Theorems 2.2 and 2.3 to worst-case `L∞` approximation -/

/-- **Remark 2.5 (ALG-tractability)**: Theorem 2.2 holds verbatim for the worst-case `L∞`
approximation problem `S_{∞,d} : G_ℂ^{α,β,p}(𝕋^d) → L∞(𝕋^d, ℂ)`. -/
theorem remark_2_5_alg_tractability {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (cri : ErrorCriterion) :
    (∀ s > (0 : ℝ), ∀ t > (1 : ℝ),
      IsAlgWeaklyTractableST (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) s t) ∧
    (∀ s > (0 : ℝ), ∀ t > (0 : ℝ), t ≤ 1 →
      (IsAlgWeaklyTractableST (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) s t ↔
        IsAlgWT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri)) ∧
      (IsAlgWT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) ↔
        IsAlgUWT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri)) ∧
      (IsAlgUWT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) ↔ p < α)) ∧
    (¬ IsAlgQPT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) ∧
      ¬ IsAlgPT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) ∧
      ¬ IsAlgSPT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri)) ∧
    (SuffersCurseOfDim (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) ↔ α ≤ p) := by
  have hcomp : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri ε d =
        infoComplexity (minAvgCaseError α β p) cri ε d :=
    fun d hd ε _ _ ↦ infoComplexity_minWorstCaseLInfError_eq_minAvgCaseError hα hβ hp cri hd ε
  have h := theorem_2_2 hα hβ hp cri
  refine ⟨fun s hs t ht ↦ (isAlgWeaklyTractableST_congr hcomp).mpr (h.1 s hs t ht),
    fun s hs t ht0 ht1 ↦ ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [isAlgWeaklyTractableST_congr hcomp, isAlgWT_congr hcomp, isAlgUWT_congr hcomp]
    exact h.2.1 s hs t ht0 ht1
  · rw [isAlgQPT_congr hcomp]; exact h.2.2.1.1
  · rw [isAlgPT_congr hcomp]; exact h.2.2.1.2.1
  · rw [isAlgSPT_congr hcomp]; exact h.2.2.1.2.2
  · rw [suffersCurseOfDim_congr hcomp]; exact h.2.2.2

/-- **Remark 2.5 (EXP-tractability)**: Theorem 2.3 holds verbatim for the worst-case `L∞`
approximation problem `S_{∞,d} : G_ℂ^{α,β,p}(𝕋^d) → L∞(𝕋^d, ℂ)`. -/
theorem remark_2_5_exp_tractability {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (cri : ErrorCriterion) :
    (IsExpConv (minWorstCaseLInfError α β p hα hβ hp) ∧
      (∀ d ≥ 1, expConvExponent (minWorstCaseLInfError α β p hα hβ hp) d = α / (d : ℝ)) ∧
      ¬ IsUExpConv (minWorstCaseLInfError α β p hα hβ hp)) ∧
    (¬ IsExpUWT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) ∧
      ¬ IsExpQPT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) ∧
      ¬ IsExpPT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) ∧
      ¬ IsExpSPT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri)) ∧
    (IsExpWT (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) ↔ p < α) ∧
    (∀ s > (0 : ℝ), ∀ t > (1 : ℝ),
      IsExpWeaklyTractableST (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) s t) ∧
    (∀ s > (0 : ℝ), s ≤ 1 → ∀ t > (0 : ℝ), t ≤ 1 →
      (IsExpWeaklyTractableST (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) s t ↔
        p / α < s)) ∧
    (∀ s > (1 : ℝ), ∀ t > (0 : ℝ), t ≤ 1 →
      (IsExpWeaklyTractableST (infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri) s t ↔
        p < α)) := by
  have hcomp : ∀ d ≥ 1, ∀ ε : ℝ, 0 < ε → ε < 1 →
      infoComplexity (minWorstCaseLInfError α β p hα hβ hp) cri ε d =
        infoComplexity (minAvgCaseError α β p) cri ε d :=
    fun d hd ε _ _ ↦ infoComplexity_minWorstCaseLInfError_eq_minAvgCaseError hα hβ hp cri hd ε
  have herr : ∀ d ≥ 1, ∀ n : ℕ,
      minWorstCaseLInfError α β p hα hβ hp n d = minAvgCaseError α β p n d :=
    fun d hd n ↦ minWorstCaseLInfError_eq_minAvgCaseError hd hα hβ hp n
  have h := theorem_2_3 hα hβ hp cri
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [isExpConv_congr herr]; exact h.1.1
  · intro d hd
    rw [expConvExponent_congr (herr d hd)]
    exact h.1.2.1 d hd
  · rw [isUExpConv_congr herr]; exact h.1.2.2
  · rw [isExpUWT_congr hcomp]; exact h.2.1.1
  · rw [isExpQPT_congr hcomp]; exact h.2.1.2.1
  · rw [isExpPT_congr hcomp]; exact h.2.1.2.2.1
  · rw [isExpSPT_congr hcomp]; exact h.2.1.2.2.2
  · rw [isExpWT_congr hcomp]; exact h.2.2.1
  · intro s hs t ht
    rw [isExpWeaklyTractableST_congr hcomp]
    exact h.2.2.2.1 s hs t ht
  · intro s hs0 hs1 t ht0 ht1
    rw [isExpWeaklyTractableST_congr hcomp]
    exact h.2.2.2.2.1 s hs0 hs1 t ht0 ht1
  · intro s hs t ht0 ht1
    rw [isExpWeaklyTractableST_congr hcomp]
    exact h.2.2.2.2.2 s hs t ht0 ht1

end Papers.arxiv_2412_14791
