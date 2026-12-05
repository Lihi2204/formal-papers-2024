module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, "Bounds and
   Approximations for the Distribution of a Sum of Lognormal Random Variables", arXiv:2405.09283
   (v1), https://arxiv.org/abs/2405.09283. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.MeanInequalities

/-!
# Tangential Mean, GM–TM–AM Inequality, and Spread Bounds (`arXiv:2405.09283`)

This module formalizes the tangential mean $\mathrm{TM}(\mathbf{y}, \delta)$ and its weighted
generalization, the geometric–tangential–arithmetic mean inequality ($\mathrm{GM} \le \mathrm{TM}
\le \mathrm{AM}$) with its strict equality characterizations, Sándor's monotonicity theorem in the
shift parameter $\delta$, and the entrywise min–max and spread squeeze bounds.

## Main declarations

* `Papers.«arxiv-2405.09283».weightedArithMean`, `Papers.«arxiv-2405.09283».weightedGeomMean`,
  `Papers.«arxiv-2405.09283».weightedTangentialMean`: weighted arithmetic, geometric, and
  tangential means over a finite index set, with `_def` and bridge identities.
* `Papers.«arxiv-2405.09283».arithMean`, `Papers.«arxiv-2405.09283».geomMean`,
  `Papers.«arxiv-2405.09283».tangentialMean`: unweighted arithmetic, geometric, and tangential means
  on `Fin n → ℝ`, with `_def` and bridge identities.
* `Papers.«arxiv-2405.09283».geomMean_le_tangentialMean`,
  `Papers.«arxiv-2405.09283».tangentialMean_le_arithMean`,
  `Papers.«arxiv-2405.09283».geomMean_le_tangentialMean_le_arithMean`,
  `Papers.«arxiv-2405.09283».geomMean_le_arithMean` (and weighted counterparts): the fundamental
  $\mathrm{GM} \le \mathrm{TM} \le \mathrm{AM}$ inequalities.
* `Papers.«arxiv-2405.09283».geomMean_eq_tangentialMean_iff`,
  `Papers.«arxiv-2405.09283».tangentialMean_eq_arithMean_iff`: exact equality conditions (equality
  holds if and only if all entries agree, for $\delta > 0$ on the left and $\delta \ge 0$ on the
  right).
* `Papers.«arxiv-2405.09283».tangentialMean_le_of_le`,
  `Papers.«arxiv-2405.09283».tangentialMean_strictMonoOn`: monotonicity and strict monotonicity of
  $\delta \mapsto \mathrm{TM}(\mathbf{y}, \delta)$ on $[0, \infty)$.
* `Papers.«arxiv-2405.09283».inf'_le_geomMean`, `Papers.«arxiv-2405.09283».arithMean_le_sup'`,
  `Papers.«arxiv-2405.09283».inf'_le_tangentialMean`,
  `Papers.«arxiv-2405.09283».tangentialMean_le_sup'`,
  `Papers.«arxiv-2405.09283».arithMean_sub_geomMean_le_sup'_sub_inf'`,
  `Papers.«arxiv-2405.09283».arithMean_sub_tangentialMean_le_sup'_sub_inf'`,
  `Papers.«arxiv-2405.09283».tendsto_arithMean_sub_geomMean_of_tendsto_sup'_sub_inf'`,
  `Papers.«arxiv-2405.09283».tendsto_arithMean_sub_tangentialMean_of_tendsto_sup'_sub_inf'`:
  min–max bounds and the squeeze limit as the entrywise spread vanishes.

## Source correspondence

* Section II.A (`arXiv:2405.09283v1`, lines 115–129):
  - Footnote 1 (weighted tangential mean): `weightedArithMean`, `weightedGeomMean`,
    `weightedTangentialMean`.
  - Eqs. (5)–(7) (`\label{eq:TM}`, unweighted AM, GM, TM): `arithMean`, `geomMean`,
    `tangentialMean`.
  - Eq. (8) (`\label{eq:amgm}`, $\mathrm{GM} \le \mathrm{TM} \le \mathrm{AM}$ and equality
    condition): `geomMean_le_tangentialMean`, `tangentialMean_le_arithMean`,
    `geomMean_le_tangentialMean_le_arithMean`, `geomMean_eq_tangentialMean_iff`,
    `tangentialMean_eq_arithMean_iff`.
  - Monotonicity in $\delta$ (line 125, citing Sándor): `tangentialMean_le_of_le`,
    `tangentialMean_monoOn`, `tangentialMean_strictMonoOn`.
* Section II.C (`arXiv:2405.09283v1`, lines 183–196):
  - Min–max bounds ($\min_i y_i \le \mathrm{GM}, \mathrm{TM}, \mathrm{AM} \le \max_i y_i$):
    `inf'_le_geomMean`, `inf'_le_tangentialMean`, `inf'_le_arithMean`, `geomMean_le_sup'`,
    `tangentialMean_le_sup'`, `arithMean_le_sup'`.
  - Spread bounds (`\label{eq:bndlim}`): `arithMean_sub_geomMean_le_sup'_sub_inf'`,
    `arithMean_sub_tangentialMean_le_sup'_sub_inf'`.
  - Squeeze limit as $\max_i y_i - \min_i y_i \to 0$ (`\label{eq:st}`):
    `tendsto_arithMean_sub_geomMean_of_tendsto_sup'_sub_inf'`,
    `tendsto_arithMean_sub_tangentialMean_of_tendsto_sup'_sub_inf'`.

-/

public section

open Filter Topology Real

namespace Papers.arxiv_2405_09283

/-! ### Definitions and basic identities -/

/-- Weighted arithmetic mean $\sum_{i \in s} w_i y_i$ of a real-valued family `y` on `s`
with weights `w`. -/
@[expose] noncomputable def weightedArithMean {ι : Type*} (s : Finset ι) (w y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * y i

/-- Unfolding lemma for `weightedArithMean`. -/
theorem weightedArithMean_def {ι : Type*} (s : Finset ι) (w y : ι → ℝ) :
    weightedArithMean s w y = ∑ i ∈ s, w i * y i :=
  rfl

/-- Weighted geometric mean $\prod_{i \in s} y_i^{w_i}$ of a real-valued family `y` on `s`
with weights `w`. -/
@[expose] noncomputable def weightedGeomMean {ι : Type*} (s : Finset ι) (w y : ι → ℝ) : ℝ :=
  ∏ i ∈ s, y i ^ w i

/-- Unfolding lemma for `weightedGeomMean`. -/
theorem weightedGeomMean_def {ι : Type*} (s : Finset ι) (w y : ι → ℝ) :
    weightedGeomMean s w y = ∏ i ∈ s, y i ^ w i :=
  rfl

/-- Weighted tangential mean $\prod_{i \in s} (\delta + y_i)^{w_i} - \delta$ of a real-valued
family `y` on `s` with weights `w` and shift parameter `δ`. -/
@[expose] noncomputable def weightedTangentialMean {ι : Type*} (s : Finset ι) (w y : ι → ℝ)
    (δ : ℝ) : ℝ :=
  (∏ i ∈ s, (δ + y i) ^ w i) - δ

/-- Unfolding lemma for `weightedTangentialMean`. -/
theorem weightedTangentialMean_def {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (δ : ℝ) :
    weightedTangentialMean s w y δ = (∏ i ∈ s, (δ + y i) ^ w i) - δ :=
  rfl

/-- Arithmetic mean $\frac{1}{n} \sum_{i=1}^n y_i$ of a finite tuple `y : Fin n → ℝ`. -/
@[expose] noncomputable def arithMean {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  (∑ i, y i) / n

/-- Unfolding lemma for `arithMean`. -/
theorem arithMean_def {n : ℕ} (y : Fin n → ℝ) :
    arithMean y = (∑ i, y i) / n :=
  rfl

/-- Geometric mean $\left(\prod_{i=1}^n y_i\right)^{1/n}$ of a finite tuple `y : Fin n → ℝ`. -/
@[expose] noncomputable def geomMean {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  (∏ i, y i) ^ ((n : ℝ)⁻¹)

/-- Unfolding lemma for `geomMean`. -/
theorem geomMean_def {n : ℕ} (y : Fin n → ℝ) :
    geomMean y = (∏ i, y i) ^ ((n : ℝ)⁻¹) :=
  rfl

/-- Tangential mean $\left(\prod_{i=1}^n (\delta + y_i)\right)^{1/n} - \delta$ of a finite tuple
`y : Fin n → ℝ` with shift parameter `δ`. -/
@[expose] noncomputable def tangentialMean {n : ℕ} (y : Fin n → ℝ) (δ : ℝ) : ℝ :=
  (∏ i, (δ + y i)) ^ ((n : ℝ)⁻¹) - δ

/-- Unfolding lemma for `tangentialMean`. -/
theorem tangentialMean_def {n : ℕ} (y : Fin n → ℝ) (δ : ℝ) :
    tangentialMean y δ = (∏ i, (δ + y i)) ^ ((n : ℝ)⁻¹) - δ :=
  rfl

@[simp]
theorem weightedTangentialMean_zero {ι : Type*} (s : Finset ι) (w y : ι → ℝ) :
    weightedTangentialMean s w y 0 = weightedGeomMean s w y := by
  simp [weightedTangentialMean_def, weightedGeomMean_def]

@[simp]
theorem tangentialMean_zero {n : ℕ} (y : Fin n → ℝ) :
    tangentialMean y 0 = geomMean y := by
  simp [tangentialMean_def, geomMean_def]

@[simp]
theorem weightedArithMean_empty {ι : Type*} (w y : ι → ℝ) :
    weightedArithMean ∅ w y = 0 := by
  simp [weightedArithMean_def]

@[simp]
theorem weightedGeomMean_empty {ι : Type*} (w y : ι → ℝ) :
    weightedGeomMean ∅ w y = 1 := by
  simp [weightedGeomMean_def]

@[simp]
theorem weightedTangentialMean_empty {ι : Type*} (w y : ι → ℝ) (δ : ℝ) :
    weightedTangentialMean ∅ w y δ = 1 - δ := by
  simp [weightedTangentialMean_def]

@[simp]
theorem weightedArithMean_const {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw' : ∑ i ∈ s, w i = 1) (c : ℝ) :
    weightedArithMean s w (fun _ ↦ c) = c := by
  rw [weightedArithMean_def, ← Finset.sum_mul, hw', one_mul]

@[simp]
theorem weightedGeomMean_const {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1) {c : ℝ} (hc : 0 ≤ c) :
    weightedGeomMean s w (fun _ ↦ c) = c := by
  rw [weightedGeomMean_def, ← rpow_sum_of_nonneg hc hw, hw', rpow_one]

@[simp]
theorem weightedTangentialMean_const {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1) {c δ : ℝ} (hδc : 0 ≤ δ + c) :
    weightedTangentialMean s w (fun _ ↦ c) δ = c := by
  rw [weightedTangentialMean_def, ← rpow_sum_of_nonneg hδc hw, hw', rpow_one, add_sub_cancel_left]

@[simp]
theorem arithMean_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    arithMean (fun _ : Fin n ↦ c) = c := by
  rw [arithMean_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn.ne')]

@[simp]
theorem geomMean_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    geomMean (fun _ : Fin n ↦ c) = c := by
  rw [geomMean_def, Finset.prod_const, Finset.card_fin,
    pow_rpow_inv_natCast hc hn.ne']

@[simp]
theorem tangentialMean_const {n : ℕ} (hn : 0 < n) {c δ : ℝ} (hδc : 0 ≤ δ + c) :
    tangentialMean (fun _ : Fin n ↦ c) δ = c := by
  rw [tangentialMean_def, Finset.prod_const, Finset.card_fin,
    pow_rpow_inv_natCast hδc hn.ne', add_sub_cancel_left]

/-- Bridge between `arithMean` and `weightedArithMean` with uniform weights `1 / n`. -/
theorem arithMean_eq_weightedArithMean {n : ℕ} (y : Fin n → ℝ) :
    arithMean y = weightedArithMean Finset.univ (fun _ ↦ (n : ℝ)⁻¹) y := by
  rw [arithMean_def, weightedArithMean_def, ← Finset.mul_sum, inv_mul_eq_div]

/-- Bridge between `geomMean` and `weightedGeomMean` with uniform weights `1 / n`. -/
theorem geomMean_eq_weightedGeomMean {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) :
    geomMean y = weightedGeomMean Finset.univ (fun _ ↦ (n : ℝ)⁻¹) y := by
  rw [geomMean_def, weightedGeomMean_def, finsetProd_rpow _ _ fun i _ ↦ hy i]

/-- Bridge between `tangentialMean` and `weightedTangentialMean` with uniform weights `1 / n`. -/
theorem tangentialMean_eq_weightedTangentialMean {n : ℕ} {y : Fin n → ℝ} {δ : ℝ}
    (hδy : ∀ i, 0 ≤ δ + y i) :
    tangentialMean y δ = weightedTangentialMean Finset.univ (fun _ ↦ (n : ℝ)⁻¹) y δ := by
  rw [tangentialMean_def, weightedTangentialMean_def, finsetProd_rpow _ _ fun i _ ↦ hδy i]

/-- Expresses `weightedTangentialMean` as a shifted `weightedGeomMean`. -/
theorem weightedTangentialMean_eq_weightedGeomMean_sub {ι : Type*} (s : Finset ι)
    (w y : ι → ℝ) (δ : ℝ) :
    weightedTangentialMean s w y δ = weightedGeomMean s w (fun i ↦ δ + y i) - δ :=
  rfl

/-- Expresses `tangentialMean` as a shifted `geomMean`. -/
theorem tangentialMean_eq_geomMean_sub {n : ℕ} (y : Fin n → ℝ) (δ : ℝ) :
    tangentialMean y δ = geomMean (fun i ↦ δ + y i) - δ :=
  rfl

/-- Translation equivariance of `weightedArithMean` when weights sum to `1`. -/
theorem weightedArithMean_add_const {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw' : ∑ i ∈ s, w i = 1) (y : ι → ℝ) (δ : ℝ) :
    weightedArithMean s w (fun i ↦ δ + y i) = δ + weightedArithMean s w y := by
  simp only [weightedArithMean_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw',
    one_mul]

/-- Translation equivariance of `arithMean` for `0 < n`. -/
theorem arithMean_add_const {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (δ : ℝ) :
    arithMean (fun i ↦ δ + y i) = δ + arithMean y := by
  rw [arithMean_eq_weightedArithMean, arithMean_eq_weightedArithMean]
  exact weightedArithMean_add_const Finset.univ (by simp [hn.ne']) y δ

private theorem uniform_weights_pos {n : ℕ} (hn : 0 < n) :
    (0 : ℝ) < (n : ℝ)⁻¹ :=
  inv_pos.2 (Nat.cast_pos.2 hn)

private theorem uniform_weights_sum {n : ℕ} (hn : 0 < n) :
    ∑ _ : Fin n, ((n : ℝ)⁻¹) = 1 := by
  simp [hn.ne']

/-! ### The GM–TM–AM inequality and equality conditions -/

/-- **GM–TM inequality (weighted).** For nonnegative weights summing to `1`, nonnegative entries
`y`, and `0 ≤ δ`, the weighted geometric mean is at most the weighted tangential mean. -/
theorem weightedGeomMean_le_weightedTangentialMean {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 ≤ y i)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    weightedGeomMean s w y ≤ weightedTangentialMean s w y δ := by
  rw [weightedGeomMean_def, weightedTangentialMean_def, le_sub_iff_add_le']
  have h := prod_rpow_add_prod_rpow_le_prod_add_rpow s hw hw' (fun _ _ ↦ hδ) hy
  rwa [← rpow_sum_of_nonneg hδ hw, hw', rpow_one] at h

/-- **TM–AM inequality (weighted).** For nonnegative weights summing to `1`, nonnegative entries
`y`, and `0 ≤ δ`, the weighted tangential mean is at most the weighted arithmetic mean. -/
theorem weightedTangentialMean_le_weightedArithMean {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 ≤ y i)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    weightedTangentialMean s w y δ ≤ weightedArithMean s w y := by
  rw [weightedTangentialMean_eq_weightedGeomMean_sub, sub_le_iff_le_add',
    ← weightedArithMean_add_const s hw']
  exact geom_mean_le_arith_mean_weighted s w (fun i ↦ δ + y i) hw hw'
    fun i hi ↦ add_nonneg hδ (hy i hi)

/-- **GM–TM–AM inequality chain (weighted).** -/
theorem weightedGeomMean_le_weightedTangentialMean_le_weightedArithMean {ι : Type*} (s : Finset ι)
    {w y : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1)
    (hy : ∀ i ∈ s, 0 ≤ y i) {δ : ℝ} (hδ : 0 ≤ δ) :
    weightedGeomMean s w y ≤ weightedTangentialMean s w y δ ∧
      weightedTangentialMean s w y δ ≤ weightedArithMean s w y :=
  ⟨weightedGeomMean_le_weightedTangentialMean s hw hw' hy hδ,
    weightedTangentialMean_le_weightedArithMean s hw hw' hy hδ⟩

/-- **GM–TM inequality.** For `0 < n`, nonnegative `y : Fin n → ℝ`, and `0 ≤ δ`,
`geomMean y ≤ tangentialMean y δ`. -/
theorem geomMean_le_tangentialMean {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) {δ : ℝ} (hδ : 0 ≤ δ) :
    geomMean y ≤ tangentialMean y δ := by
  rw [geomMean_eq_weightedGeomMean hy,
    tangentialMean_eq_weightedTangentialMean fun i ↦ add_nonneg hδ (hy i)]
  exact weightedGeomMean_le_weightedTangentialMean Finset.univ
    (fun _ _ ↦ (uniform_weights_pos hn).le) (uniform_weights_sum hn) (fun i _ ↦ hy i) hδ

/-- **TM–AM inequality.** For `0 < n`, nonnegative `y : Fin n → ℝ`, and `0 ≤ δ`,
`tangentialMean y δ ≤ arithMean y`. -/
theorem tangentialMean_le_arithMean {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) {δ : ℝ} (hδ : 0 ≤ δ) :
    tangentialMean y δ ≤ arithMean y := by
  rw [arithMean_eq_weightedArithMean,
    tangentialMean_eq_weightedTangentialMean fun i ↦ add_nonneg hδ (hy i)]
  exact weightedTangentialMean_le_weightedArithMean Finset.univ
    (fun _ _ ↦ (uniform_weights_pos hn).le) (uniform_weights_sum hn) (fun i _ ↦ hy i) hδ

/-- **GM–TM–AM inequality chain.** For `0 < n`, nonnegative `y : Fin n → ℝ`, and `0 ≤ δ`,
`geomMean y ≤ tangentialMean y δ ≤ arithMean y`. -/
theorem geomMean_le_tangentialMean_le_arithMean {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) {δ : ℝ} (hδ : 0 ≤ δ) :
    geomMean y ≤ tangentialMean y δ ∧ tangentialMean y δ ≤ arithMean y :=
  ⟨geomMean_le_tangentialMean hn hy hδ, tangentialMean_le_arithMean hn hy hδ⟩

/-- **GM–AM inequality.** For `0 < n` and nonnegative `y : Fin n → ℝ`,
`geomMean y ≤ arithMean y`. -/
theorem geomMean_le_arithMean {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) :
    geomMean y ≤ arithMean y := by
  simpa only [tangentialMean_zero] using tangentialMean_le_arithMean hn hy le_rfl

private theorem const_add_prod_rpow_lt_prod_const_add_rpow {ι : Type*} (s : Finset ι)
    {w z : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (hw' : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 ≤ z i) {c : ℝ} (hc : 0 < c) (hne : ∃ j ∈ s, ∃ k ∈ s, z j ≠ z k) :
    c + ∏ i ∈ s, z i ^ w i < ∏ i ∈ s, (c + z i) ^ w i := by
  have hw0 : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ (hw i hi).le
  have hcz : ∀ i ∈ s, 0 < c + z i := fun i hi ↦ add_pos_of_pos_of_nonneg hc (hz i hi)
  have hfactor {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
      ∏ i ∈ s, f i ^ w i =
        (∏ i ∈ s, (f i / (c + z i)) ^ w i) * ∏ i ∈ s, (c + z i) ^ w i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← mul_rpow (div_nonneg (hf i hi) (hcz i hi).le) (hcz i hi).le,
      div_mul_cancel₀ _ (hcz i hi).ne']
  have hc1 : c = ∏ i ∈ s, c ^ w i := by
    rw [← rpow_sum_of_nonneg hc.le hw0, hw', rpow_one]
  nth_rw 1 [hc1]
  rw [hfactor fun _ _ ↦ hc.le, hfactor hz, ← add_mul]
  refine mul_lt_of_lt_one_left (Finset.prod_pos fun i hi ↦ rpow_pos_of_pos (hcz i hi) _) ?_
  have hlt : ∏ i ∈ s, (c / (c + z i)) ^ w i < ∑ i ∈ s, w i * (c / (c + z i)) := by
    refine (geom_mean_lt_arith_mean_weighted_iff_of_pos s w (fun i ↦ c / (c + z i))
      hw hw' fun i hi ↦ div_nonneg hc.le (hcz i hi).le).2 ?_
    rcases hne with ⟨j, hj, k, hk, hjk⟩
    refine ⟨j, hj, k, hk, fun heq ↦ hjk ?_⟩
    rw [div_eq_div_iff (hcz j hj).ne' (hcz k hk).ne'] at heq
    exact add_left_cancel (mul_left_cancel₀ hc.ne' heq.symm)
  have hle : ∏ i ∈ s, (z i / (c + z i)) ^ w i ≤ ∑ i ∈ s, w i * (z i / (c + z i)) :=
    geom_mean_le_arith_mean_weighted s w (fun i ↦ z i / (c + z i)) hw0 hw'
      fun i hi ↦ div_nonneg (hz i hi) (hcz i hi).le
  calc ∏ i ∈ s, (c / (c + z i)) ^ w i + ∏ i ∈ s, (z i / (c + z i)) ^ w i
      < ∑ i ∈ s, w i * (c / (c + z i)) + ∑ i ∈ s, w i * (z i / (c + z i)) :=
        add_lt_add_of_lt_of_le hlt hle
    _ = ∑ i ∈ s, w i * ((c + z i) / (c + z i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [add_div, mul_add]
    _ = 1 := by
        refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans hw'
        rw [div_self (hcz i hi).ne', mul_one]

/-- **TM–AM equality characterization (weighted).** For strictly positive weights summing to `1`,
nonnegative `y`, and `0 ≤ δ`, equality holds if and only if all entries on `s` agree. -/
theorem weightedTangentialMean_eq_weightedArithMean_iff {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hw' : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 ≤ y i)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    weightedTangentialMean s w y δ = weightedArithMean s w y ↔
      ∀ j ∈ s, ∀ k ∈ s, y j = y k := by
  rw [weightedTangentialMean_eq_weightedGeomMean_sub, sub_eq_iff_eq_add',
    ← weightedArithMean_add_const s hw', weightedGeomMean_def, weightedArithMean_def,
    geom_mean_eq_arith_mean_weighted_iff_of_pos s w (fun i ↦ δ + y i) hw hw'
      fun i hi ↦ add_nonneg hδ (hy i hi)]
  simp only [add_right_inj]

/-- **GM–TM equality characterization (weighted).** For strictly positive weights summing to `1`,
nonnegative `y`, and `0 < δ`, equality holds if and only if all entries on `s` agree. -/
theorem weightedGeomMean_eq_weightedTangentialMean_iff {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hw' : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 ≤ y i)
    {δ : ℝ} (hδ : 0 < δ) :
    weightedGeomMean s w y = weightedTangentialMean s w y δ ↔
      ∀ j ∈ s, ∀ k ∈ s, y j = y k := by
  constructor
  · intro heq j hj k hk
    by_contra hne
    have hlt := const_add_prod_rpow_lt_prod_const_add_rpow s hw hw' hy hδ ⟨j, hj, k, hk, hne⟩
    rw [weightedGeomMean_def, weightedTangentialMean_def] at heq
    linarith
  · intro hconst
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hw'
    rcases hne with ⟨i₀, hi₀⟩
    have hcongr_g : weightedGeomMean s w y = weightedGeomMean s w (fun _ ↦ y i₀) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [hconst i hi i₀ hi₀]
    have hcongr_t : weightedTangentialMean s w y δ =
        weightedTangentialMean s w (fun _ ↦ y i₀) δ := by
      simp only [weightedTangentialMean_def]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by rw [hconst i hi i₀ hi₀]
    rw [hcongr_g, hcongr_t,
      weightedGeomMean_const s (fun i hi ↦ (hw i hi).le) hw' (hy i₀ hi₀),
      weightedTangentialMean_const s (fun i hi ↦ (hw i hi).le) hw' (add_nonneg hδ.le (hy i₀ hi₀))]

/-- **TM–AM equality characterization.** For `0 < n`, nonnegative `y : Fin n → ℝ`, and `0 ≤ δ`,
`tangentialMean y δ = arithMean y` if and only if all entries of `y` are equal. -/
theorem tangentialMean_eq_arithMean_iff {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) {δ : ℝ} (hδ : 0 ≤ δ) :
    tangentialMean y δ = arithMean y ↔ ∀ i j, y i = y j := by
  rw [arithMean_eq_weightedArithMean,
    tangentialMean_eq_weightedTangentialMean fun i ↦ add_nonneg hδ (hy i),
    weightedTangentialMean_eq_weightedArithMean_iff Finset.univ
      (fun _ _ ↦ uniform_weights_pos hn) (uniform_weights_sum hn) (fun i _ ↦ hy i) hδ]
  simp

/-- **GM–TM equality characterization.** For `0 < n`, nonnegative `y : Fin n → ℝ`, and `0 < δ`,
`geomMean y = tangentialMean y δ` if and only if all entries of `y` are equal. -/
theorem geomMean_eq_tangentialMean_iff {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) {δ : ℝ} (hδ : 0 < δ) :
    geomMean y = tangentialMean y δ ↔ ∀ i j, y i = y j := by
  rw [geomMean_eq_weightedGeomMean hy,
    tangentialMean_eq_weightedTangentialMean fun i ↦ add_nonneg hδ.le (hy i),
    weightedGeomMean_eq_weightedTangentialMean_iff Finset.univ
      (fun _ _ ↦ uniform_weights_pos hn) (uniform_weights_sum hn) (fun i _ ↦ hy i) hδ]
  simp

/-- Strict inequality `geomMean y < tangentialMean y δ` when `0 < δ` and entries are not all
equal. -/
theorem geomMean_lt_tangentialMean_of_ne {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hne : ∃ i j, y i ≠ y j) {δ : ℝ} (hδ : 0 < δ) :
    geomMean y < tangentialMean y δ := by
  refine lt_of_le_of_ne (geomMean_le_tangentialMean hn hy hδ.le) fun heq ↦ ?_
  rcases hne with ⟨i, j, hij⟩
  exact hij ((geomMean_eq_tangentialMean_iff hn hy hδ).1 heq i j)

/-- Strict inequality `tangentialMean y δ < arithMean y` when `0 ≤ δ` and entries are not all
equal. -/
theorem tangentialMean_lt_arithMean_of_ne {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hne : ∃ i j, y i ≠ y j) {δ : ℝ} (hδ : 0 ≤ δ) :
    tangentialMean y δ < arithMean y := by
  refine lt_of_le_of_ne (tangentialMean_le_arithMean hn hy hδ) fun heq ↦ ?_
  rcases hne with ⟨i, j, hij⟩
  exact hij ((tangentialMean_eq_arithMean_iff hn hy hδ).1 heq i j)

/-! ### Monotonicity in the shift parameter `δ` -/

/-- **Sándor's monotonicity theorem (weighted).** For nonnegative weights summing to `1` and
nonnegative `y`, `weightedTangentialMean s w y δ` is monotone increasing for `0 ≤ δ`. -/
theorem weightedTangentialMean_le_of_le {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 ≤ y i)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    weightedTangentialMean s w y δ₁ ≤ weightedTangentialMean s w y δ₂ := by
  have hsub : 0 ≤ δ₂ - δ₁ := sub_nonneg.2 hδ
  have h := prod_rpow_add_prod_rpow_le_prod_add_rpow s hw hw' (fun _ _ ↦ hsub)
    fun i hi ↦ add_nonneg hδ₁ (hy i hi)
  rw [← rpow_sum_of_nonneg hsub hw, hw', rpow_one] at h
  have hprod : ∏ i ∈ s, (δ₂ - δ₁ + (δ₁ + y i)) ^ w i = ∏ i ∈ s, (δ₂ + y i) ^ w i :=
    Finset.prod_congr rfl fun i _ ↦ by ring_nf
  rw [hprod] at h
  simp only [weightedTangentialMean_def]
  linarith

/-- `weightedTangentialMean s w y` is `MonotoneOn` `[0, ∞)`. -/
theorem weightedTangentialMean_monoOn {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 ≤ y i) :
    MonotoneOn (weightedTangentialMean s w y) (Set.Ici 0) :=
  fun _ hδ₁ _ _ hδ ↦ weightedTangentialMean_le_of_le s hw hw' hy hδ₁ hδ

/-- **Strict monotonicity of the weighted tangential mean.** When weights are strictly positive
and not all entries of `y` on `s` agree, `weightedTangentialMean s w y δ` is strictly increasing
for `0 ≤ δ`. -/
theorem weightedTangentialMean_lt_of_lt {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hw' : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hne : ∃ j ∈ s, ∃ k ∈ s, y j ≠ y k) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ < δ₂) :
    weightedTangentialMean s w y δ₁ < weightedTangentialMean s w y δ₂ := by
  rcases hne with ⟨j, hj, k, hk, hjk⟩
  have hlt := const_add_prod_rpow_lt_prod_const_add_rpow s hw hw'
    (fun i hi ↦ add_nonneg hδ₁ (hy i hi)) (sub_pos.2 hδ)
    ⟨j, hj, k, hk, fun heq ↦ hjk (add_left_cancel heq)⟩
  have hprod : ∏ i ∈ s, (δ₂ - δ₁ + (δ₁ + y i)) ^ w i = ∏ i ∈ s, (δ₂ + y i) ^ w i :=
    Finset.prod_congr rfl fun i _ ↦ by ring_nf
  rw [hprod] at hlt
  simp only [weightedTangentialMean_def]
  linarith

/-- `weightedTangentialMean s w y` is `StrictMonoOn` `[0, ∞)` when weights are strictly positive
and not all entries agree. -/
theorem weightedTangentialMean_strictMonoOn {ι : Type*} (s : Finset ι) {w y : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hw' : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hne : ∃ j ∈ s, ∃ k ∈ s, y j ≠ y k) :
    StrictMonoOn (weightedTangentialMean s w y) (Set.Ici 0) :=
  fun _ hδ₁ _ _ hδ ↦ weightedTangentialMean_lt_of_lt s hw hw' hy hne hδ₁ hδ

/-- **Sándor's monotonicity theorem.** For `0 < n` and nonnegative `y : Fin n → ℝ`,
`tangentialMean y δ` is monotone increasing for `0 ≤ δ`. -/
theorem tangentialMean_le_of_le {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    tangentialMean y δ₁ ≤ tangentialMean y δ₂ := by
  rw [tangentialMean_eq_weightedTangentialMean fun i ↦ add_nonneg hδ₁ (hy i),
    tangentialMean_eq_weightedTangentialMean fun i ↦ add_nonneg (hδ₁.trans hδ) (hy i)]
  exact weightedTangentialMean_le_of_le Finset.univ
    (fun _ _ ↦ (uniform_weights_pos hn).le) (uniform_weights_sum hn) (fun i _ ↦ hy i) hδ₁ hδ

/-- `tangentialMean y` is `MonotoneOn` `[0, ∞)`. -/
theorem tangentialMean_monoOn {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) :
    MonotoneOn (tangentialMean y) (Set.Ici 0) :=
  fun _ hδ₁ _ _ hδ ↦ tangentialMean_le_of_le hn hy hδ₁ hδ

/-- **Strict monotonicity of the tangential mean.** When `0 < n`, `y` is nonnegative, and not all
entries of `y` are equal, `tangentialMean y δ` is strictly increasing for `0 ≤ δ`. -/
theorem tangentialMean_lt_of_lt {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hne : ∃ i j, y i ≠ y j) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ < δ₂) :
    tangentialMean y δ₁ < tangentialMean y δ₂ := by
  rcases hne with ⟨i, j, hij⟩
  rw [tangentialMean_eq_weightedTangentialMean fun k ↦ add_nonneg hδ₁ (hy k),
    tangentialMean_eq_weightedTangentialMean fun k ↦ add_nonneg (hδ₁.trans hδ.le) (hy k)]
  exact weightedTangentialMean_lt_of_lt Finset.univ
    (fun _ _ ↦ uniform_weights_pos hn) (uniform_weights_sum hn) (fun k _ ↦ hy k)
    ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩ hδ₁ hδ

/-- `tangentialMean y` is `StrictMonoOn` `[0, ∞)` when entries are not all equal. -/
theorem tangentialMean_strictMonoOn {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hne : ∃ i j, y i ≠ y j) :
    StrictMonoOn (tangentialMean y) (Set.Ici 0) :=
  fun _ hδ₁ _ _ hδ ↦ tangentialMean_lt_of_lt hn hy hne hδ₁ hδ

/-- `tangentialMean y` is `StrictMonoOn` `(0, ∞)` when entries are not all equal. -/
theorem tangentialMean_strictMonoOn_Ioi {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hne : ∃ i j, y i ≠ y j) :
    StrictMonoOn (tangentialMean y) (Set.Ioi 0) :=
  (tangentialMean_strictMonoOn hn hy hne).mono Set.Ioi_subset_Ici_self

/-! ### Entrywise extrema bounds and spread squeeze limit -/

/-- Lower bound on the geometric mean by the minimum entry (for `0 < n` and nonnegative `y`). -/
theorem inf'_le_geomMean {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y ≤ geomMean y := by
  set hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set m : ℝ := Finset.univ.inf' hne y
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne y
  have hm0 : 0 ≤ m := (hy i₀).trans_eq hi₀.symm
  have hprod : ∏ _ : Fin n, m ≤ ∏ i : Fin n, y i :=
    Finset.prod_le_prod₀ (fun _ _ ↦ hm0) fun i _ ↦ Finset.inf'_le y (Finset.mem_univ i)
  rw [← geomMean_const hn hm0, geomMean_def, geomMean_def]
  exact rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ hm0) hprod (inv_nonneg.2 (Nat.cast_nonneg n))

/-- Lower bound on the tangential mean by the minimum entry (for `0 < n`, nonnegative `y`, and
`0 ≤ δ`). -/
theorem inf'_le_tangentialMean {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y ≤ tangentialMean y δ :=
  (inf'_le_geomMean hn hy).trans (geomMean_le_tangentialMean hn hy hδ)

/-- Lower bound on the arithmetic mean by the minimum entry (for `0 < n`). -/
theorem inf'_le_arithMean {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y ≤ arithMean y := by
  set hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set m : ℝ := Finset.univ.inf' hne y
  rw [← arithMean_const hn m, arithMean_def, arithMean_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ Finset.inf'_le y (Finset.mem_univ i))
    (Nat.cast_nonneg n)

/-- Upper bound on the arithmetic mean by the maximum entry (for `0 < n`). -/
theorem arithMean_le_sup' {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    arithMean y ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y := by
  set hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set M : ℝ := Finset.univ.sup' hne y
  rw [← arithMean_const hn M, arithMean_def, arithMean_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ Finset.le_sup' y (Finset.mem_univ i))
    (Nat.cast_nonneg n)

/-- Upper bound on the tangential mean by the maximum entry (for `0 < n`, nonnegative `y`, and
`0 ≤ δ`). -/
theorem tangentialMean_le_sup' {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    tangentialMean y δ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y :=
  (tangentialMean_le_arithMean hn hy hδ).trans (arithMean_le_sup' hn y)

/-- Upper bound on the geometric mean by the maximum entry (for `0 < n` and nonnegative `y`). -/
theorem geomMean_le_sup' {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) :
    geomMean y ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y :=
  (geomMean_le_arithMean hn hy).trans (arithMean_le_sup' hn y)

/-- The AM–GM gap is bounded above by the entrywise spread `max_i y_i - min_i y_i`. -/
theorem arithMean_sub_geomMean_le_sup'_sub_inf' {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) :
    arithMean y - geomMean y ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y :=
  sub_le_sub (arithMean_le_sup' hn y) (inf'_le_geomMean hn hy)

/-- The AM–TM gap is bounded above by the entrywise spread `max_i y_i - min_i y_i`. -/
theorem arithMean_sub_tangentialMean_le_sup'_sub_inf' {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : ∀ i, 0 ≤ y i) {δ : ℝ} (hδ : 0 ≤ δ) :
    arithMean y - tangentialMean y δ ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) y :=
  sub_le_sub (arithMean_le_sup' hn y) (inf'_le_tangentialMean hn hy hδ)

/-- **Squeeze limit for the AM–GM gap.** Along any filter on which `max_i y_i - min_i y_i → 0`,
the difference `arithMean (y a) - geomMean (y a)` converges to `0`. -/
theorem tendsto_arithMean_sub_geomMean_of_tendsto_sup'_sub_inf' {α : Type*} {l : Filter α}
    {n : ℕ} (hn : 0 < n) {y : α → Fin n → ℝ} (hy : ∀ a i, 0 ≤ y a i)
    (hlim : Tendsto (fun a ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (y a) -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (y a)) l (𝓝 0)) :
    Tendsto (fun a ↦ arithMean (y a) - geomMean (y a)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun a ↦ sub_nonneg.2 (geomMean_le_arithMean hn (hy a)))
    (fun a ↦ arithMean_sub_geomMean_le_sup'_sub_inf' hn (hy a))

/-- **Squeeze limit for the AM–TM gap.** Along any filter on which `max_i y_i - min_i y_i → 0`,
for any nonnegative shift family `δ`, the difference `arithMean (y a) - tangentialMean (y a) (δ a)`
converges to `0`. -/
theorem tendsto_arithMean_sub_tangentialMean_of_tendsto_sup'_sub_inf' {α : Type*} {l : Filter α}
    {n : ℕ} (hn : 0 < n) {y : α → Fin n → ℝ} (hy : ∀ a i, 0 ≤ y a i)
    {δ : α → ℝ} (hδ : ∀ a, 0 ≤ δ a)
    (hlim : Tendsto (fun a ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (y a) -
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (y a)) l (𝓝 0)) :
    Tendsto (fun a ↦ arithMean (y a) - tangentialMean (y a) (δ a)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun a ↦ sub_nonneg.2 (tangentialMean_le_arithMean hn (hy a) (hδ a)))
    (fun a ↦ arithMean_sub_tangentialMean_le_sup'_sub_inf' hn (hy a) (hδ a))

end Papers.arxiv_2405_09283
