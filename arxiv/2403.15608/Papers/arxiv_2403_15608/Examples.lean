module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elizabeth Sattler,
"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts",
arXiv:2403.15608 (v1), https://arxiv.org/abs/2403.15608v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2403_15608.CorePressure

/-!
# Golden-Mean Dimension Equations, SFT Transfer Matrix, and Spandl Entropy Specialization

This module formalizes the golden-mean $S$-gap shift example and the Spandl topological entropy
specialization from Elizabeth Sattler, *"Hausdorff and box dimension bounds for subfractals induced
by $S$-gap shifts"*, `arXiv:2403.15608v1`:

1. **Golden-mean shift series and algebraic dimension equations**:
   For `goldenMeanGapSet = {s : ℕ | 1 ≤ s}` (whose $S$-gap shift equals
   `SymbolicDynamics.FullShift.goldenMeanSubshift`), the geometric block series evaluates to
   $\sum_{s \ge 1} c_0^{s h} c_1^h = c_1^h c_0^h / (1 - c_0^h)$ for $h > 0$, characterizing the
   zeros of both $Q$ (`corePressure`) and $P$ (`sGapPressure`) by $c_0^h + c_0^h c_1^h = 1$, and
   yielding the closed-form homogeneous zero
   $h = \log((1 + \sqrt{5}) / 2) / (-\log r)$ when $c_0 = c_1 = r \in (0, 1)$.
2. **Golden-mean SFT transfer matrix and maximal eigenvalue equivalence**:
   Defines the $2 \times 2$ transfer matrix `goldenMeanMatrix c t` and its Perron eigenvalue
   `goldenMeanMaxEigenvalue c t`, computes its trace, determinant, characteristic polynomial, and
   explicit nonzero eigenvector, proves spectral maximality among real characteristic roots, and
   establishes `goldenMeanMaxEigenvalue c h = 1 ↔ sGapPressure goldenMeanGapSet c h = 0` for all
   $h \in \mathbb{R}$.
3. **Spandl topological entropy specialization**:
   At uniform contraction weight $c = e^{-1}$, `sGapPressure S (fun _ ↦ Real.exp (-1)) 0` equals
   the word-complexity growth limit $\lim_{n \to \infty} \frac{1}{n} \log \#\mathcal{L}_n(X_S)$ and
   Bowen--Dinaburg cover entropy, satisfies $P(t) = P(0) - t$, coincides with `sGapPressureZero`,
   and for nontrivial $S$ yields $\lambda = e^{-h_{\mathrm{top}}} \in (0, 1)$ with
   $h_{\mathrm{top}} = \log(\lambda^{-1})$ and $\sum_{s \in S} \lambda^{s + 1} = 1$.

## Main declarations

* `Papers.arxiv_2403_15608.goldenMeanGapSet`,
  `Papers.arxiv_2403_15608.sGapSubshift_goldenMeanGapSet`,
  `Papers.arxiv_2403_15608.tsum_goldenMeanGapSet_rpow`,
  `Papers.arxiv_2403_15608.corePressure_goldenMeanGapSet_eq_zero_iff`,
  `Papers.arxiv_2403_15608.sGapPressure_goldenMeanGapSet_eq_zero_iff`,
  `Papers.arxiv_2403_15608.sGapPressureZero_goldenMeanGapSet_eq`,
  `Papers.arxiv_2403_15608.upper_sGapPressureZero_goldenMeanGapSet_eq`,
  `Papers.arxiv_2403_15608.rpow_sGapPressureZero_goldenMeanGapSet_const`,
  `Papers.arxiv_2403_15608.sGapPressureZero_goldenMeanGapSet_const`.
* `Papers.arxiv_2403_15608.goldenMeanMatrix`,
  `Papers.arxiv_2403_15608.goldenMeanMaxEigenvalue`,
  `Papers.arxiv_2403_15608.trace_goldenMeanMatrix`,
  `Papers.arxiv_2403_15608.det_goldenMeanMatrix`,
  `Papers.arxiv_2403_15608.charpoly_goldenMeanMatrix`,
  `Papers.arxiv_2403_15608.aeval_goldenMeanMaxEigenvalue_charpoly`,
  `Papers.arxiv_2403_15608.exists_eigenvector_goldenMeanMaxEigenvalue`,
  `Papers.arxiv_2403_15608.abs_le_goldenMeanMaxEigenvalue_of_aeval_charpoly_eq_zero`,
  `Papers.arxiv_2403_15608.le_goldenMeanMaxEigenvalue_of_aeval_charpoly_eq_zero`,
  `Papers.arxiv_2403_15608.goldenMeanMaxEigenvalue_eq_one_iff`,
  `Papers.arxiv_2403_15608.goldenMeanMaxEigenvalue_eq_one_iff_sGapPressure_eq_zero`,
  `Papers.arxiv_2403_15608.goldenMeanMaxEigenvalue_sGapPressureZero`.
* `Papers.arxiv_2403_15608.tendsto_log_card_sGapLangFinset_div`,
  `Papers.arxiv_2403_15608.coverEntropy_sGapSubshift_eq_sGapPressure_zero`,
  `Papers.arxiv_2403_15608.sGapPressure_const`,
  `Papers.arxiv_2403_15608.sGapPressure_exp_neg_one`,
  `Papers.arxiv_2403_15608.sGapPressureZero_exp_neg_one`,
  `Papers.arxiv_2403_15608.sGapPressure_exp_neg_one_zero_pos_iff_nontrivial`,
  `Papers.arxiv_2403_15608.exp_neg_sGapPressure_zero_mem_Ioo`,
  `Papers.arxiv_2403_15608.sGapPressure_zero_eq_log_inv_exp_neg`,
  `Papers.arxiv_2403_15608.tsum_exp_neg_sGapPressure_zero_pow_succ_eq_one`,
  `Papers.arxiv_2403_15608.existsUnique_mem_Ioo_tsum_pow_succ_eq_one`,
  `Papers.arxiv_2403_15608.sGapPressure_exp_neg_one_zero_eq_log_inv_of_tsum_eq_one`.

## Source correspondence

* Section 1 (`arXiv:2403.15608v1`, lines 76--79): Spandl topological entropy formula
  $\sum_{s \in S} \lambda^{s + 1} = 1$ with $h_{\mathrm{top}} = \log(\lambda^{-1})$ recovered from
  the topological pressure zero at uniform weight $e^{-1}$.
* Section 4 (`arXiv:2403.15608v1`, lines 427--437): golden-mean shift as the $S$-gap shift for
  $S = \{s \in \mathbb{N} : 1 \le s\}$, series evaluation
  $\sum_{n=1}^\infty c_0^{n h} c_1^h = c_1^h c_0^h / (1 - c_0^h)$, algebraic dimension equations
  $c_0^h + c_0^h c_1^h = 1$ and $\bar{c}_0^H + \bar{c}_0^H \bar{c}_1^H = 1$, and equivalence with
  the SFT transfer-matrix maximal-eigenvalue condition $\rho(h) = 1$.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function Polynomial Set SymbolicDynamics.FullShift
open scoped BigOperators Topology

namespace Papers.arxiv_2403_15608

/-! ### 1. Golden-mean shift series and algebraic dimension equations -/

section GoldenMeanSeries
/-- The positive-integer gap set `{s : ℕ | 1 ≤ s}` presenting the golden-mean shift as an $S$-gap
shift. -/
def goldenMeanGapSet : Set ℕ := {s : ℕ | 1 ≤ s}
/-- Definitional expansion of `goldenMeanGapSet`. -/
theorem goldenMeanGapSet_def : goldenMeanGapSet = {s : ℕ | 1 ≤ s} := rfl
/-- Membership characterization for `goldenMeanGapSet`. -/
@[simp, grind =] theorem mem_goldenMeanGapSet_iff {s : ℕ} :
    s ∈ goldenMeanGapSet ↔ 1 ≤ s := Iff.rfl
/-- `goldenMeanGapSet` is nonempty (witnessed by `1`). -/
theorem goldenMeanGapSet_nonempty : goldenMeanGapSet.Nonempty :=
  ⟨1, mem_goldenMeanGapSet_iff.mpr le_rfl⟩
/-- `goldenMeanGapSet` has at least two distinct elements (witnessed by `1` and `2`). -/
theorem goldenMeanGapSet_nontrivial : goldenMeanGapSet.Nontrivial :=
  ⟨1, mem_goldenMeanGapSet_iff.mpr le_rfl, 2, mem_goldenMeanGapSet_iff.mpr (by decide), by decide⟩
/-- The one-sided $S$-gap shift over `goldenMeanGapSet` coincides with
`SymbolicDynamics.FullShift.goldenMeanSubshift` (forbidden word `11`). -/
theorem sGapSubshift_goldenMeanGapSet :
    sGapSubshift goldenMeanGapSet = SymbolicDynamics.FullShift.goldenMeanSubshift := by
  rw [goldenMeanGapSet_def]; exact sGapSubshift_posNat_eq_goldenMeanSubshift

/-- **Geometric block-series evaluation on `goldenMeanGapSet`**: for contraction weights
`0 < c i < 1` and `0 < h`,
$\sum_{s \in S} c_0^{s h} c_1^h = \frac{c_1^h c_0^h}{1 - c_0^h}$. -/
theorem tsum_goldenMeanGapSet_rpow {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {h : ℝ} (hh : 0 < h) :
    ∑' s : goldenMeanGapSet, (c false) ^ ((s.1 : ℝ) * h) * (c true) ^ h =
      (c true) ^ h * (c false) ^ h / (1 - (c false) ^ h) := by
  let e : ℕ ≃ goldenMeanGapSet :=
    { toFun := fun n ↦ ⟨n + 1, mem_goldenMeanGapSet_iff.mpr (Nat.succ_pos n)⟩
      invFun := fun s ↦ s.1 - 1
      left_inv := fun n ↦ Nat.add_sub_cancel n 1
      right_inv := fun s ↦ Subtype.ext (Nat.sub_add_cancel (mem_goldenMeanGapSet_iff.mp s.2)) }
  rw [← Equiv.tsum_eq e]
  have hterm : ∀ n : ℕ, (c false) ^ (((e n).1 : ℝ) * h) * (c true) ^ h =
      ((c false) ^ h) ^ n * ((c true) ^ h * (c false) ^ h) := fun n ↦ by
    change (c false) ^ (((n + 1 : ℕ) : ℝ) * h) * (c true) ^ h = _
    rw [mul_comm _ h, Real.rpow_mul (hc₀ false).le, Real.rpow_natCast, pow_succ]; ring
  simp_rw [hterm]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (Real.rpow_nonneg (hc₀ false).le h)
    (Real.rpow_lt_one (hc₀ false).le (hc₁ false) hh)]
  ring

/-- **Algebraic characterization of `corePressure goldenMeanGapSet c h = 0` for `h > 0`**: for
contraction weights `0 < c i < 1` and `0 < h`, `corePressure goldenMeanGapSet c h = 0` holds if and
only if `(c false) ^ h + (c false) ^ h * (c true) ^ h = 1`. -/
theorem corePressure_goldenMeanGapSet_eq_zero_iff {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {h : ℝ} (hh : 0 < h) :
    corePressure goldenMeanGapSet c h = 0 ↔
      (c false) ^ h + (c false) ^ h * (c true) ^ h = 1 := by
  rw [corePressure_eq_zero_iff_tsum_eq_one goldenMeanGapSet_nonempty hc₀ hc₁ hh,
    tsum_goldenMeanGapSet_rpow hc₀ hc₁ hh]
  have hsub_pos : 0 < 1 - (c false) ^ h :=
    sub_pos.mpr (Real.rpow_lt_one (hc₀ false).le (hc₁ false) hh)
  rw [div_eq_iff hsub_pos.ne']
  exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩

/-- **Unconditional algebraic characterization of `sGapPressure goldenMeanGapSet c h = 0`**: for
contraction weights `0 < c i < 1` and any real `h : ℝ`, `sGapPressure goldenMeanGapSet c h = 0`
holds if and only if `(c false) ^ h + (c false) ^ h * (c true) ^ h = 1`. -/
theorem sGapPressure_goldenMeanGapSet_eq_zero_iff {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {h : ℝ} :
    sGapPressure goldenMeanGapSet c h = 0 ↔
      (c false) ^ h + (c false) ^ h * (c true) ^ h = 1 := by
  refine ⟨fun hp ↦ ?_, fun halg ↦ ?_⟩
  · have hh_eq : h = sGapPressureZero goldenMeanGapSet c := by
      rw [sGapPressureZero_def,
        eq_pressureZero_iff (sGapSubshift_nonempty goldenMeanGapSet_nonempty) hc₀ hc₁,
        ← sGapPressure_def]
      exact hp
    have hh_pos : 0 < h := hh_eq ▸
      (sGapPressureZero_pos_iff_nontrivial goldenMeanGapSet_nonempty hc₀ hc₁).mpr
        goldenMeanGapSet_nontrivial
    have htsum := (sGapPressure_eq_zero_iff_tsum_eq_one goldenMeanGapSet_nonempty hc₀ hc₁ hh_pos).mp
      hp
    exact (corePressure_goldenMeanGapSet_eq_zero_iff hc₀ hc₁ hh_pos).mp
      ((corePressure_eq_zero_iff_tsum_eq_one goldenMeanGapSet_nonempty hc₀ hc₁ hh_pos).mpr htsum)
  · have hh_pos : 0 < h := by
      by_contra! hle
      have hf1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hc₀ false) (hc₁ false).le hle
      have ht1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hc₀ true) (hc₁ true).le hle
      linarith [one_le_mul_of_one_le_of_one_le hf1 ht1]
    have hq0 := (corePressure_goldenMeanGapSet_eq_zero_iff hc₀ hc₁ hh_pos).mpr halg
    have htsum :=
      (corePressure_eq_zero_iff_tsum_eq_one goldenMeanGapSet_nonempty hc₀ hc₁ hh_pos).mp hq0
    exact (sGapPressure_eq_zero_iff_tsum_eq_one goldenMeanGapSet_nonempty hc₀ hc₁ hh_pos).mpr htsum

/-- **Algebraic equation satisfied by `sGapPressureZero goldenMeanGapSet c`**: for contraction
weights `0 < c i < 1`, the pressure zero `h = sGapPressureZero goldenMeanGapSet c` satisfies
`(c false) ^ h + (c false) ^ h * (c true) ^ h = 1`. -/
theorem sGapPressureZero_goldenMeanGapSet_eq {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    (c false) ^ (sGapPressureZero goldenMeanGapSet c) +
      (c false) ^ (sGapPressureZero goldenMeanGapSet c) *
        (c true) ^ (sGapPressureZero goldenMeanGapSet c) = 1 :=
  (sGapPressure_goldenMeanGapSet_eq_zero_iff hc₀ hc₁).mp
    (sGapPressure_sGapPressureZero goldenMeanGapSet_nonempty hc₀ hc₁)

/-- **Algebraic equation at the upper pressure zero $H$ on `goldenMeanGapSet`**: when
`0 < c i ≤ cBar i < 1`, `H = sGapPressureZero goldenMeanGapSet cBar` satisfies
`(cBar false) ^ H + (cBar false) ^ H * (cBar true) ^ H = 1`. -/
theorem upper_sGapPressureZero_goldenMeanGapSet_eq {c cBar : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ cBar i) (hcBar₁ : ∀ i, cBar i < 1) :
    (cBar false) ^ (sGapPressureZero goldenMeanGapSet cBar) +
      (cBar false) ^ (sGapPressureZero goldenMeanGapSet cBar) *
        (cBar true) ^ (sGapPressureZero goldenMeanGapSet cBar) = 1 :=
  sGapPressureZero_goldenMeanGapSet_eq (fun i ↦ (hc₀ i).trans_le (hle i)) hcBar₁

/-- **Homogeneous golden-mean contraction power**: for `0 < r < 1`, raising `r` to
`sGapPressureZero goldenMeanGapSet (fun _ ↦ r)` yields the reciprocal golden ratio
$(\sqrt{5} - 1) / 2$. -/
theorem rpow_sGapPressureZero_goldenMeanGapSet_const {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    r ^ (sGapPressureZero goldenMeanGapSet (fun _ ↦ r)) = (Real.sqrt 5 - 1) / 2 := by
  let x : ℝ := r ^ (sGapPressureZero goldenMeanGapSet (fun _ ↦ r))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hr₀ _
  have heq : x + x * x = 1 :=
    sGapPressureZero_goldenMeanGapSet_eq (c := fun _ ↦ r) (fun _ ↦ hr₀) (fun _ ↦ hr₁)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hfac : (x - (Real.sqrt 5 - 1) / 2) * (x + (Real.sqrt 5 + 1) / 2) = 0 := by
    calc
      (x - (Real.sqrt 5 - 1) / 2) * (x + (Real.sqrt 5 + 1) / 2)
          = x + x * x - (Real.sqrt 5 ^ 2 - 1) / 4 := by ring
      _ = 1 - (5 - 1) / 4 := by rw [heq, hsq5]
      _ = 0 := by norm_num
  rcases mul_eq_zero.mp hfac with hleft | hright <;> linarith

/-- **Closed-form homogeneous golden-mean dimension zero**: for `0 < r < 1`,
`sGapPressureZero goldenMeanGapSet (fun _ ↦ r) = Real.log ((1 + Real.sqrt 5) / 2) / (-Real.log r)`.
-/
theorem sGapPressureZero_goldenMeanGapSet_const {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    sGapPressureZero goldenMeanGapSet (fun _ ↦ r) =
      Real.log ((1 + Real.sqrt 5) / 2) / (-Real.log r) := by
  let h : ℝ := sGapPressureZero goldenMeanGapSet (fun _ ↦ r)
  have hrpow : r ^ h = (Real.sqrt 5 - 1) / 2 :=
    rpow_sGapPressureZero_goldenMeanGapSet_const hr₀ hr₁
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
  have hprod : r ^ h * ((1 + Real.sqrt 5) / 2) = 1 := by
    rw [hrpow]
    calc
      (Real.sqrt 5 - 1) / 2 * ((1 + Real.sqrt 5) / 2)
          = (Real.sqrt 5 ^ 2 - 1) / 4 := by ring
      _ = 1 := by rw [hsq5]; norm_num
  have hlog : h * Real.log r + Real.log ((1 + Real.sqrt 5) / 2) = 0 := by
    have := congrArg Real.log hprod
    rwa [Real.log_mul (Real.rpow_pos_of_pos hr₀ h).ne' hphi_pos.ne',
      Real.log_rpow hr₀, Real.log_one] at this
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr₀ hr₁
  rw [eq_div_iff (neg_ne_zero.mpr hlogr_neg.ne)]
  linarith
end GoldenMeanSeries

/-! ### 2. Golden-mean SFT transfer matrix and maximal-eigenvalue equivalence -/

section GoldenMeanTransferMatrix
/-- The $2 \times 2$ weighted SFT transfer matrix
$\begin{bmatrix} c_0^t & c_1^t \\ c_0^t & 0 \end{bmatrix}$ associated with the golden-mean shift. -/
def goldenMeanMatrix (c : Bool → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(c false) ^ t, (c true) ^ t], ![(c false) ^ t, 0]]
/-- Definitional expansion of `goldenMeanMatrix`. -/
theorem goldenMeanMatrix_def (c : Bool → ℝ) (t : ℝ) :
    goldenMeanMatrix c t = Matrix.of ![![(c false) ^ t, (c true) ^ t], ![(c false) ^ t, 0]] := rfl
/-- `(0, 0)`-entry of `goldenMeanMatrix c t`. -/
@[simp] theorem goldenMeanMatrix_zero_zero (c : Bool → ℝ) (t : ℝ) :
    goldenMeanMatrix c t 0 0 = (c false) ^ t := rfl
/-- `(0, 1)`-entry of `goldenMeanMatrix c t`. -/
@[simp] theorem goldenMeanMatrix_zero_one (c : Bool → ℝ) (t : ℝ) :
    goldenMeanMatrix c t 0 1 = (c true) ^ t := rfl
/-- `(1, 0)`-entry of `goldenMeanMatrix c t`. -/
@[simp] theorem goldenMeanMatrix_one_zero (c : Bool → ℝ) (t : ℝ) :
    goldenMeanMatrix c t 1 0 = (c false) ^ t := rfl
/-- `(1, 1)`-entry of `goldenMeanMatrix c t`. -/
@[simp] theorem goldenMeanMatrix_one_one (c : Bool → ℝ) (t : ℝ) :
    goldenMeanMatrix c t 1 1 = 0 := rfl

/-- The maximal (Perron) eigenvalue
$\rho(t) = \frac{1}{2}\bigl(c_0^t + \sqrt{c_0^{2t} + 4 c_0^t c_1^t}\bigr)$ of
`goldenMeanMatrix c t`. -/
def goldenMeanMaxEigenvalue (c : Bool → ℝ) (t : ℝ) : ℝ :=
  ((c false) ^ t + Real.sqrt ((c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t)) / 2
/-- Definitional expansion of `goldenMeanMaxEigenvalue`. -/
theorem goldenMeanMaxEigenvalue_def (c : Bool → ℝ) (t : ℝ) :
    goldenMeanMaxEigenvalue c t =
      ((c false) ^ t + Real.sqrt ((c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t)) / 2 :=
  rfl

/-- The trace of `goldenMeanMatrix c t` equals `(c false) ^ t`. -/
theorem trace_goldenMeanMatrix (c : Bool → ℝ) (t : ℝ) :
    Matrix.trace (goldenMeanMatrix c t) = (c false) ^ t := by
  rw [Matrix.trace_fin_two, goldenMeanMatrix_zero_zero, goldenMeanMatrix_one_one, add_zero]

/-- The determinant of `goldenMeanMatrix c t` equals `-(c false) ^ t * (c true) ^ t`. -/
theorem det_goldenMeanMatrix (c : Bool → ℝ) (t : ℝ) :
    Matrix.det (goldenMeanMatrix c t) = -(c false) ^ t * (c true) ^ t := by
  rw [Matrix.det_fin_two, goldenMeanMatrix_zero_zero, goldenMeanMatrix_zero_one,
    goldenMeanMatrix_one_zero, goldenMeanMatrix_one_one]
  ring

/-- **Characteristic polynomial of `goldenMeanMatrix c t`**:
`(goldenMeanMatrix c t).charpoly = X^2 - C (c_0^t) * X - C (c_0^t * c_1^t)`. -/
theorem charpoly_goldenMeanMatrix (c : Bool → ℝ) (t : ℝ) :
    (goldenMeanMatrix c t).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((c false) ^ t) * Polynomial.X -
        Polynomial.C ((c false) ^ t * (c true) ^ t) := by
  rw [Matrix.charpoly, Matrix.det_fin_two,
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    goldenMeanMatrix_zero_zero, goldenMeanMatrix_zero_one,
    goldenMeanMatrix_one_zero, goldenMeanMatrix_one_one]
  simp only [map_zero, sub_zero, map_mul]; ring

private theorem goldenMeanDiscr_eq {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (t : ℝ) :
    (c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t =
      ((c false) ^ t) ^ 2 + 4 * (c false) ^ t * (c true) ^ t := by
  rw [mul_comm 2 t, Real.rpow_mul (hc₀ false).le, Real.rpow_two]

private theorem goldenMeanDiscr_pos {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (t : ℝ) :
    0 < (c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t := by
  have hf : 0 < (c false) ^ t := Real.rpow_pos_of_pos (hc₀ false) t
  have ht : 0 < (c true) ^ t := Real.rpow_pos_of_pos (hc₀ true) t
  rw [goldenMeanDiscr_eq hc₀ t]; positivity

/-- Strict positivity of `goldenMeanMaxEigenvalue c t` for positive weights `0 < c i`. -/
theorem goldenMeanMaxEigenvalue_pos {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (t : ℝ) :
    0 < goldenMeanMaxEigenvalue c t := by
  rw [goldenMeanMaxEigenvalue_def]
  have hf : 0 < (c false) ^ t := Real.rpow_pos_of_pos (hc₀ false) t
  linarith [Real.sqrt_nonneg ((c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t)]

/-- `goldenMeanMaxEigenvalue c t` is a root of `(goldenMeanMatrix c t).charpoly` whenever
`0 < c i` for each `i`. -/
theorem aeval_goldenMeanMaxEigenvalue_charpoly {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (t : ℝ) :
    Polynomial.aeval (goldenMeanMaxEigenvalue c t) (goldenMeanMatrix c t).charpoly = 0 := by
  rw [charpoly_goldenMeanMatrix]
  simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C]
  rw [goldenMeanMaxEigenvalue_def]
  have hsq : Real.sqrt ((c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t) ^ 2 =
      ((c false) ^ t) ^ 2 + 4 * (c false) ^ t * (c true) ^ t := by
    rw [Real.sq_sqrt (goldenMeanDiscr_pos hc₀ t).le, goldenMeanDiscr_eq hc₀ t]
  calc
    (((c false) ^ t + Real.sqrt ((c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t)) / 2) ^ 2 -
        (c false) ^ t *
          (((c false) ^ t +
            Real.sqrt ((c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t)) / 2) -
        (c false) ^ t * (c true) ^ t
        = (Real.sqrt ((c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t) ^ 2 -
            (((c false) ^ t) ^ 2 + 4 * (c false) ^ t * (c true) ^ t)) / 4 := by ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

/-- **Explicit eigenvector witness for `goldenMeanMaxEigenvalue c t`**: for `0 < c i`, there exists
a nonzero vector `v : Fin 2 → ℝ` satisfying
`(goldenMeanMatrix c t).mulVec v = goldenMeanMaxEigenvalue c t • v`. -/
theorem exists_eigenvector_goldenMeanMaxEigenvalue {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (t : ℝ) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      (goldenMeanMatrix c t).mulVec v = goldenMeanMaxEigenvalue c t • v := by
  let ρ : ℝ := goldenMeanMaxEigenvalue c t
  let v : Fin 2 → ℝ := ![ρ, (c false) ^ t]
  have hroot := aeval_goldenMeanMaxEigenvalue_charpoly hc₀ t
  rw [charpoly_goldenMeanMatrix] at hroot
  simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply] at hroot
  have hv_ne : v ≠ 0 := fun hv0 ↦
    (Real.rpow_pos_of_pos (hc₀ false) t).ne' (by simpa [v] using congrFun hv0 1)
  refine ⟨v, hv_ne, ?_⟩
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      goldenMeanMatrix_zero_zero, goldenMeanMatrix_zero_one, Pi.smul_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, ρ]
    linarith
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      goldenMeanMatrix_one_zero, goldenMeanMatrix_one_one, Pi.smul_apply, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, ρ]
    ring

/-- **Spectral maximality of `goldenMeanMaxEigenvalue c t` in absolute value**: for `0 < c i`, every
real root `μ` of `(goldenMeanMatrix c t).charpoly` satisfies `|μ| ≤ goldenMeanMaxEigenvalue c t`. -/
theorem abs_le_goldenMeanMaxEigenvalue_of_aeval_charpoly_eq_zero {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) {t μ : ℝ}
    (hμ : Polynomial.aeval μ (goldenMeanMatrix c t).charpoly = 0) :
    |μ| ≤ goldenMeanMaxEigenvalue c t := by
  rw [charpoly_goldenMeanMatrix] at hμ
  simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply] at hμ
  let D : ℝ := (c false) ^ (2 * t) + 4 * (c false) ^ t * (c true) ^ t
  have hsq : (2 * μ - (c false) ^ t) ^ 2 = D := by
    dsimp [D]; rw [goldenMeanDiscr_eq hc₀ t]
    calc
      (2 * μ - (c false) ^ t) ^ 2
          = 4 * (μ ^ 2 - (c false) ^ t * μ - (c false) ^ t * (c true) ^ t) +
              (((c false) ^ t) ^ 2 + 4 * (c false) ^ t * (c true) ^ t) := by ring
      _ = ((c false) ^ t) ^ 2 + 4 * (c false) ^ t * (c true) ^ t := by rw [hμ]; ring
  have habs : |2 * μ - (c false) ^ t| = Real.sqrt D := by
    have h := congrArg Real.sqrt hsq; rwa [Real.sqrt_sq_eq_abs] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs.le
  have hf_nn : 0 ≤ (c false) ^ t := Real.rpow_nonneg (hc₀ false).le t
  rw [goldenMeanMaxEigenvalue_def]
  exact abs_le.mpr ⟨by dsimp [D] at hlo; linarith, by dsimp [D] at hhi; linarith⟩

/-- Every real root `μ` of `(goldenMeanMatrix c t).charpoly` satisfies
`μ ≤ goldenMeanMaxEigenvalue c t` when `0 < c i`. -/
theorem le_goldenMeanMaxEigenvalue_of_aeval_charpoly_eq_zero {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) {t μ : ℝ}
    (hμ : Polynomial.aeval μ (goldenMeanMatrix c t).charpoly = 0) :
    μ ≤ goldenMeanMaxEigenvalue c t :=
  (le_abs_self μ).trans (abs_le_goldenMeanMaxEigenvalue_of_aeval_charpoly_eq_zero hc₀ hμ)

/-- **Algebraic characterization of unit maximal eigenvalue**: for positive weights `0 < c i` and
every `h : ℝ`, `goldenMeanMaxEigenvalue c h = 1` holds if and only if
`(c false) ^ h + (c false) ^ h * (c true) ^ h = 1`. -/
theorem goldenMeanMaxEigenvalue_eq_one_iff {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) {h : ℝ} :
    goldenMeanMaxEigenvalue c h = 1 ↔
      (c false) ^ h + (c false) ^ h * (c true) ^ h = 1 := by
  let a : ℝ := (c false) ^ h
  let b : ℝ := (c true) ^ h
  let D : ℝ := (c false) ^ (2 * h) + 4 * (c false) ^ h * (c true) ^ h
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (hc₀ false) h
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (hc₀ true) h
  have hD_eq : D = a ^ 2 + 4 * a * b := goldenMeanDiscr_eq hc₀ h
  have hD_pos : 0 < D := goldenMeanDiscr_pos hc₀ h
  rw [goldenMeanMaxEigenvalue_def]
  change (a + Real.sqrt D) / 2 = 1 ↔ a + a * b = 1
  refine ⟨fun h1 ↦ ?_, fun halg ↦ ?_⟩
  · have hsqrt : Real.sqrt D = 2 - a := by linarith
    have hsq : D = (2 - a) ^ 2 := by rw [← Real.sq_sqrt hD_pos.le, hsqrt]
    rw [hD_eq] at hsq; linarith
  · have ha_lt2 : a < 2 := by linarith [mul_pos ha_pos hb_pos]
    have hD_sq : D = (2 - a) ^ 2 := by rw [hD_eq]; linarith
    have hsqrt : Real.sqrt D = 2 - a := by rw [hD_sq, Real.sqrt_sq (by linarith)]
    linarith

/-- **Equivalence of the SFT eigenvalue criterion and the $S$-gap topological pressure zero**: for
contraction weights `0 < c i < 1` and every `h : ℝ`,
`goldenMeanMaxEigenvalue c h = 1 ↔ sGapPressure goldenMeanGapSet c h = 0`. -/
theorem goldenMeanMaxEigenvalue_eq_one_iff_sGapPressure_eq_zero {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {h : ℝ} :
    goldenMeanMaxEigenvalue c h = 1 ↔ sGapPressure goldenMeanGapSet c h = 0 :=
  (goldenMeanMaxEigenvalue_eq_one_iff hc₀).trans
    (sGapPressure_goldenMeanGapSet_eq_zero_iff hc₀ hc₁).symm

/-- At `sGapPressureZero goldenMeanGapSet c`, the maximal eigenvalue of `goldenMeanMatrix` equals
`1`. -/
@[simp] theorem goldenMeanMaxEigenvalue_sGapPressureZero {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    goldenMeanMaxEigenvalue c (sGapPressureZero goldenMeanGapSet c) = 1 :=
  (goldenMeanMaxEigenvalue_eq_one_iff_sGapPressure_eq_zero hc₀ hc₁).mpr
    (sGapPressure_sGapPressureZero goldenMeanGapSet_nonempty hc₀ hc₁)
end GoldenMeanTransferMatrix

/-! ### 3. Spandl topological entropy specialization -/

section SpandlEntropy
private theorem exp_neg_one_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
private theorem exp_neg_one_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

/-- **Topological word-complexity growth limit via `sGapPressure` at $e^{-1}$**: for any nonempty
gap set `S`, `Real.log #(sGapLangFinset S n) / n` converges as `n → ∞` to
`sGapPressure S (fun _ ↦ Real.exp (-1)) 0`. -/
theorem tendsto_log_card_sGapLangFinset_div {S : Set ℕ} (hS : S.Nonempty) :
    Tendsto (fun n : ℕ ↦ Real.log ((sGapLangFinset S n).card : ℝ) / (n : ℝ)) atTop
      (𝓝 (sGapPressure S (fun _ ↦ Real.exp (-1)) 0)) := by
  have htend := tendsto_log_pressureSum_div (sGapSubshift_nonempty hS)
    (fun _ : Bool ↦ exp_neg_one_pos) 0
  rw [sGapPressure_def]
  refine htend.congr fun n ↦ ?_
  rw [pressureSum_apply_zero, sGapLangFinset_def]

/-- **Bowen--Dinaburg cover entropy of `sGapSubshift S` equals `sGapPressure` at `(e⁻¹, 0)`**: for
any nonempty gap set `S`, `Dynamics.coverEntropy (shift 1) (sGapSubshift S)` equals
`sGapPressure S (fun _ ↦ Real.exp (-1)) 0` coerced to `EReal`. -/
theorem coverEntropy_sGapSubshift_eq_sGapPressure_zero {S : Set ℕ} (hS : S.Nonempty) :
    Dynamics.coverEntropy (shift (1 : ℕ)) (sGapSubshift S : Set (ℕ → Bool)) =
      ((sGapPressure S (fun _ ↦ Real.exp (-1)) 0 : ℝ) : EReal) := by
  rw [coverEntropy_shift_eq_sInf_log_wordComplexity (sGapSubshift_nonempty hS)
      ((sGapSubshift S).mapsTo 1),
    sGapPressure_def, subshiftPressure_zero_eq_sInf_wordComplexity (sGapSubshift_nonempty hS)]
  simp only [Subshift.wordComplexity_eq]

/-- **Affine shift formula for uniform contraction weights**: for any nonempty gap set `S`,
`0 < r`, and `t : ℝ`,
`sGapPressure S (fun _ ↦ r) t = sGapPressure S (fun _ ↦ r) 0 + t * Real.log r`. -/
theorem sGapPressure_const {S : Set ℕ} (hS : S.Nonempty) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    sGapPressure S (fun _ ↦ r) t = sGapPressure S (fun _ ↦ r) 0 + t * Real.log r := by
  have hY := sGapSubshift_nonempty hS
  have hc : ∀ _ : Bool, 0 < r := fun _ ↦ hr
  rw [sGapPressure_def, sGapPressure_def]
  rcases le_total 0 t with ht | ht
  · have hup := subshiftPressure_le_add_mul_log_max hY hc ht
    have hlo := mul_log_min_le_subshiftPressure_sub hY hc ht
    rw [max_self, sub_zero] at hup; rw [min_self, sub_zero] at hlo; linarith
  · have hup := subshiftPressure_le_add_mul_log_max hY hc ht
    have hlo := mul_log_min_le_subshiftPressure_sub hY hc ht
    rw [max_self, zero_sub, neg_mul] at hup; rw [min_self, zero_sub, neg_mul] at hlo; linarith

/-- **Linear pressure decay at $c = e^{-1}$**: for any nonempty gap set `S` and `t : ℝ`,
`sGapPressure S (fun _ ↦ Real.exp (-1)) t = sGapPressure S (fun _ ↦ Real.exp (-1)) 0 - t`. -/
theorem sGapPressure_exp_neg_one {S : Set ℕ} (hS : S.Nonempty) (t : ℝ) :
    sGapPressure S (fun _ ↦ Real.exp (-1)) t =
      sGapPressure S (fun _ ↦ Real.exp (-1)) 0 - t := by
  rw [sGapPressure_const hS exp_neg_one_pos t, Real.log_exp]; ring

/-- **Identification of topological entropy with `sGapPressureZero` at $e^{-1}$**: for any nonempty
gap set `S`, `sGapPressureZero S (fun _ ↦ Real.exp (-1))` equals
`sGapPressure S (fun _ ↦ Real.exp (-1)) 0`. -/
theorem sGapPressureZero_exp_neg_one {S : Set ℕ} (hS : S.Nonempty) :
    sGapPressureZero S (fun _ ↦ Real.exp (-1)) =
      sGapPressure S (fun _ ↦ Real.exp (-1)) 0 := by
  symm
  rw [sGapPressureZero_def,
    eq_pressureZero_iff (sGapSubshift_nonempty hS) (fun _ ↦ exp_neg_one_pos)
      (fun _ ↦ exp_neg_one_lt_one),
    ← sGapPressure_def, sGapPressure_exp_neg_one hS, sub_self]

/-- For a nonempty gap set `S`, `0 < sGapPressure S (fun _ ↦ Real.exp (-1)) 0` holds if and only if
`S.Nontrivial`. -/
theorem sGapPressure_exp_neg_one_zero_pos_iff_nontrivial {S : Set ℕ} (hS : S.Nonempty) :
    0 < sGapPressure S (fun _ ↦ Real.exp (-1)) 0 ↔ S.Nontrivial := by
  rw [← sGapPressureZero_exp_neg_one hS]
  exact sGapPressureZero_pos_iff_nontrivial hS (fun _ ↦ exp_neg_one_pos)
    (fun _ ↦ exp_neg_one_lt_one)

/-- When `S` is nontrivial, `λ = Real.exp (-sGapPressure S (fun _ ↦ Real.exp (-1)) 0)` lies in
`Set.Ioo 0 1`. -/
theorem exp_neg_sGapPressure_zero_mem_Ioo {S : Set ℕ} (hS : S.Nontrivial) :
    Real.exp (-sGapPressure S (fun _ ↦ Real.exp (-1)) 0) ∈ Ioo (0 : ℝ) 1 := by
  have hpos := (sGapPressure_exp_neg_one_zero_pos_iff_nontrivial hS.nonempty).mpr hS
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)⟩

/-- Logarithmic reciprocal identity
`h_top = Real.log ((Real.exp (-h_top))⁻¹)` for `h_top = sGapPressure S (fun _ ↦ Real.exp (-1)) 0`.
-/
theorem sGapPressure_zero_eq_log_inv_exp_neg (S : Set ℕ) :
    sGapPressure S (fun _ ↦ Real.exp (-1)) 0 =
      Real.log ((Real.exp (-sGapPressure S (fun _ ↦ Real.exp (-1)) 0))⁻¹) := by
  rw [← Real.exp_neg, neg_neg, Real.log_exp]

private theorem exp_neg_one_rpow_block_eq_pow (s : ℕ) (t : ℝ) :
    Real.exp (-1) ^ ((s : ℝ) * t) * Real.exp (-1) ^ t = (Real.exp (-t)) ^ (s + 1) := by
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- **Spandl topological entropy series equation**: for any nontrivial gap set `S`, setting
`λ = Real.exp (-sGapPressure S (fun _ ↦ Real.exp (-1)) 0)` gives
`∑' s : S, λ ^ (s.1 + 1) = 1`. -/
theorem tsum_exp_neg_sGapPressure_zero_pow_succ_eq_one {S : Set ℕ} (hS : S.Nontrivial) :
    ∑' s : S, (Real.exp (-sGapPressure S (fun _ ↦ Real.exp (-1)) 0)) ^ (s.1 + 1) = 1 := by
  have htsum := tsum_sGapPressureZero_eq_one hS (c := fun _ ↦ Real.exp (-1))
    (fun _ ↦ exp_neg_one_pos) (fun _ ↦ exp_neg_one_lt_one)
  rw [sGapPressureZero_exp_neg_one hS.nonempty] at htsum
  exact (tsum_congr fun s : S ↦ (exp_neg_one_rpow_block_eq_pow s.1 _).symm).trans htsum

/-- **Spandl entropy determination from $\sum_{s \in S} \lambda^{s + 1} = 1$**: for any nonempty
gap set `S` and `0 < lam < 1` satisfying `∑' s : S, lam ^ (s.1 + 1) = 1`, the topological entropy
rate `sGapPressure S (fun _ ↦ Real.exp (-1)) 0` equals `Real.log (lam⁻¹)`. -/
theorem sGapPressure_exp_neg_one_zero_eq_log_inv_of_tsum_eq_one {S : Set ℕ} (hS : S.Nonempty)
    {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (hsum : ∑' s : S, lam ^ (s.1 + 1) = 1) :
    sGapPressure S (fun _ ↦ Real.exp (-1)) 0 = Real.log (lam⁻¹) := by
  let t : ℝ := Real.log (lam⁻¹)
  have ht_pos : 0 < t := by
    dsimp [t]; rw [Real.log_inv]; exact neg_pos.mpr (Real.log_neg hlam₀ hlam₁)
  have hexp_t : Real.exp (-t) = lam := by
    dsimp [t]; rw [Real.log_inv, neg_neg, Real.exp_log hlam₀]
  have hblock : ∑' s : S, Real.exp (-1) ^ ((s.1 : ℝ) * t) * Real.exp (-1) ^ t = 1 := by
    refine (tsum_congr fun s : S ↦ ?_).trans hsum
    rw [exp_neg_one_rpow_block_eq_pow, hexp_t]
  have hp0 : sGapPressure S (fun _ ↦ Real.exp (-1)) t = 0 :=
    (sGapPressure_eq_zero_iff_tsum_eq_one hS (fun _ ↦ exp_neg_one_pos)
      (fun _ ↦ exp_neg_one_lt_one) ht_pos).mpr hblock
  rw [sGapPressure_exp_neg_one hS t] at hp0
  linarith

/-- **Existence and uniqueness of Spandl's parameter $\lambda \in (0, 1)$**: for any nontrivial gap
set `S`, `Real.exp (-sGapPressure S (fun _ ↦ Real.exp (-1)) 0)` is the unique `lam ∈ Ioo 0 1`
satisfying `∑' s : S, lam ^ (s.1 + 1) = 1`. -/
theorem existsUnique_mem_Ioo_tsum_pow_succ_eq_one {S : Set ℕ} (hS : S.Nontrivial) :
    ∃! lam : ℝ, lam ∈ Ioo (0 : ℝ) 1 ∧ ∑' s : S, lam ^ (s.1 + 1) = 1 := by
  refine ⟨Real.exp (-sGapPressure S (fun _ ↦ Real.exp (-1)) 0),
    ⟨exp_neg_sGapPressure_zero_mem_Ioo hS, tsum_exp_neg_sGapPressure_zero_pow_succ_eq_one hS⟩,
    fun lam ⟨hIoo, hsum⟩ ↦ ?_⟩
  have hlog := sGapPressure_exp_neg_one_zero_eq_log_inv_of_tsum_eq_one hS.nonempty
    hIoo.1 hIoo.2 hsum
  rw [hlog, Real.log_inv, neg_neg, Real.exp_log hIoo.1]
end SpandlEntropy

end Papers.arxiv_2403_15608
