module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Novikau, I. Joseph, "Estimating QSVT
   angles for matrix inversion with large condition numbers", arXiv:2408.15453,
   https://arxiv.org/abs/2408.15453, DOI: https://doi.org/10.1016/j.jcp.2025.113767. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15453.Defs
public import Papers.arxiv_2408_15453.QSVTCircuit

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2408_15453.QSP
import Papers.arxiv_2408_15453.RegInv

/-!
# QSVT Angle Estimation Algorithm and Matrix-Inversion Error Bounds (`arXiv:2408.15453`, Sec. 3)

Formalizes the structural, algebraic, convexity, complexity, and perturbation properties of the
metaparameter QSVT angle estimation algorithm from Section 3 (Eqs. (21)–(30), Table 1) of
`arXiv:2408.15453`.

## Main results

* **Angle count and sign split (Eqs. (22), (26)):**
  `estNumAngles_even`, `estNumAngles_bounds`, `estNumAngles_self`, `estNumAngles_mono`,
  `estNumAngles_le_linear`, `numPosAngles_add_numNegAngles`,
  `numPosAngles_eq_numNegAngles_iff`, `numNegAngles_eq_numPosAngles_add_one`.
* **Normalization and convex least-squares losses (Eqs. (21), (23)–(25), (29)):**
  `maxAbsAngle_nonneg`, `abs_le_maxAbsAngle`, `abs_normalizeAngles_le_one`,
  `exists_abs_normalizeAngles_eq_one`, `amplLoss_nonneg`, `envLoss_nonneg`,
  `convexOn_amplLoss`, `convexOn_envLoss`.
* **Even Chebyshev envelope (Eqs. (27)–(28)):**
  `envGrid_mem_Icc`, `envApprox_eq_chebyshevT`, `envApprox_even`.
* **End-to-end Stage II structural and complexity guarantees (Table 1, Eq. (30)):**
  `reconstructNormEnvelope_symmetric`, `estimateTheta_symmetric`, `estimatePhi_symmetric`,
  `estimateAlpha_symmetric`, `estimateAlpha_qsp_valid`, `stageIIOpCount_linear_bound`.
* **QSVT matrix-inversion perturbation and output-state error bounds (Eqs. (9), (11), (20)):**
  `qsvt_matrix_inversion_error_bound`, `qsvt_oddCircuit_inversion_error_bound`,
  `qsvt_output_state_error_bound`, `qsvt_hermitian_inversion_error_bound`.
-/

public section

namespace Papers.arxiv_2408_15453

open scoped Matrix

/-! ### Angle-Count Estimation (Eq. (22)) and Sign Split (Eq. (26)) -/

/-- The parity-adjusted angle count `N_a = N_{a,0} + (N_{a,0} mod 2)` is always even
(Sec. 3, Eq. (22b) `\label{eq:Na-parity-condition}`). -/
theorem estNumAngles_even (N_ref : ℕ) (κ_0 κ_ref : ℝ) :
    Even (estNumAngles N_ref κ_0 κ_ref) := by
  rw [estNumAngles_eq]
  set n := estNumAnglesRaw N_ref κ_0 κ_ref
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k, ?_⟩; omega
  · refine ⟨k + 1, ?_⟩; omega

/-- Tight rounding bounds `N_{a,0} ≤ N_a ≤ N_{a,0} + 1` (Eq. (22b)). -/
theorem estNumAngles_bounds (N_ref : ℕ) (κ_0 κ_ref : ℝ) :
    estNumAnglesRaw N_ref κ_0 κ_ref ≤ estNumAngles N_ref κ_0 κ_ref ∧
    estNumAngles N_ref κ_0 κ_ref ≤ estNumAnglesRaw N_ref κ_0 κ_ref + 1 := by
  rw [estNumAngles_eq]
  have hmod : estNumAnglesRaw N_ref κ_0 κ_ref % 2 ≤ 1 := by omega
  omega

/-- Fixed point at the reference condition number: when `κ_ref > 0` and `N_{a,ref}` is even,
evaluating Eq. (22) at `κ_0 = κ_ref` recovers `N_a = N_{a,ref}` exactly. -/
theorem estNumAngles_self {N_ref : ℕ} (hEven : Even N_ref) {κ_ref : ℝ} (hκ : 0 < κ_ref) :
    estNumAngles N_ref κ_ref κ_ref = N_ref := by
  rw [estNumAngles_eq, estNumAnglesRaw_eq]
  have hdiv : (N_ref : ℝ) * κ_ref / κ_ref = (N_ref : ℝ) := by field_simp [hκ.ne']
  rw [hdiv, Nat.floor_natCast]
  rcases hEven with ⟨k, rfl⟩
  omega

/-- Monotonicity of `estNumAngles` in `κ_0` for `κ_ref > 0`. -/
theorem estNumAngles_mono (N_ref : ℕ) {κ_ref κ_1 κ_2 : ℝ}
    (hκ : 0 < κ_ref) (h12 : κ_1 ≤ κ_2) :
    estNumAngles N_ref κ_1 κ_ref ≤ estNumAngles N_ref κ_2 κ_ref := by
  rw [estNumAngles_eq, estNumAngles_eq]
  have hraw : estNumAnglesRaw N_ref κ_1 κ_ref ≤ estNumAnglesRaw N_ref κ_2 κ_ref := by
    rw [estNumAnglesRaw_eq, estNumAnglesRaw_eq]
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg N_ref)) hκ.le)
  omega

/-- Linear upper bound `(N_a : ℝ) ≤ (N_{a,ref} / κ_ref) * κ_0 + 1` for `κ_ref > 0`, `κ_0 ≥ 0`. -/
theorem estNumAngles_le_linear (N_ref : ℕ) {κ_0 κ_ref : ℝ}
    (hκ0 : 0 ≤ κ_0) (hκ : 0 < κ_ref) :
    (estNumAngles N_ref κ_0 κ_ref : ℝ) ≤ (N_ref : ℝ) * κ_0 / κ_ref + 1 := by
  have hle : (estNumAngles N_ref κ_0 κ_ref : ℝ) ≤ (estNumAnglesRaw N_ref κ_0 κ_ref : ℝ) + 1 := by
    exact_mod_cast (estNumAngles_bounds N_ref κ_0 κ_ref).2
  have hfl : (estNumAnglesRaw N_ref κ_0 κ_ref : ℝ) ≤ (N_ref : ℝ) * κ_0 / κ_ref := by
    rw [estNumAnglesRaw_eq]
    exact Nat.floor_le (by positivity)
  linarith

/-- For any even `N_a`, `N_pos + N_neg = N_a / 2` (Sec. 3, Eq. (26)). -/
theorem numPosAngles_add_numNegAngles (N_a : ℕ) :
    numPosAngles N_a + numNegAngles N_a = N_a / 2 := by
  rw [numPosAngles_eq, numNegAngles_eq]
  omega

/-- For even `N_a`, `N_pos = N_neg` if and only if `N_a mod 4 = 0`
(Sec. 3, Eq. (26), `main.tex:432`). -/
theorem numPosAngles_eq_numNegAngles_iff {N_a : ℕ} (hEven : Even N_a) :
    numPosAngles N_a = numNegAngles N_a ↔ N_a % 4 = 0 := by
  rw [numPosAngles_eq, numNegAngles_eq]
  rcases hEven with ⟨k, rfl⟩
  omega

/-- When `N_a mod 4 = 2`, there is exactly one more negative half-angle than positive:
`N_neg = N_pos + 1`. -/
theorem numNegAngles_eq_numPosAngles_add_one {N_a : ℕ} (hmod : N_a % 4 = 2) :
    numNegAngles N_a = numPosAngles N_a + 1 := by
  rw [numPosAngles_eq, numNegAngles_eq]
  omega

/-! ### Maximum Amplitude, Angle Normalization, and Convex Least-Squares Losses -/

/-- `maxAbsAngle θ` is nonnegative. -/
theorem maxAbsAngle_nonneg {N_a : ℕ} (θ : Fin N_a → ℝ) : 0 ≤ maxAbsAngle θ := by
  by_cases h : 0 < N_a
  · rw [maxAbsAngle_of_pos h]
    have hmem : |θ ⟨0, h⟩| ∈ Finset.univ.image fun j : Fin N_a ↦ |θ j| :=
      Finset.mem_image.mpr ⟨⟨0, h⟩, Finset.mem_univ _, rfl⟩
    exact le_trans (abs_nonneg _) (Finset.le_max' _ _ hmem)
  · have h0 : N_a = 0 := by omega
    subst h0
    rw [maxAbsAngle_zero]

/-- Every shifted angle satisfies `|θ_j| ≤ θ_max` (Sec. 3, Eq. (21)). -/
theorem abs_le_maxAbsAngle {N_a : ℕ} (θ : Fin N_a → ℝ) (j : Fin N_a) :
    |θ j| ≤ maxAbsAngle θ := by
  have h : 0 < N_a := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
  rw [maxAbsAngle_of_pos h]
  have hmem : |θ j| ∈ Finset.univ.image (fun i : Fin N_a ↦ |θ i|) :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  exact Finset.le_max' _ _ hmem

/-- For `N_a > 0`, `θ_max` is attained at some index `j`. -/
theorem exists_abs_eq_maxAbsAngle {N_a : ℕ} (h : 0 < N_a) (θ : Fin N_a → ℝ) :
    ∃ j : Fin N_a, |θ j| = maxAbsAngle θ := by
  rw [maxAbsAngle_of_pos h]
  have hmem := Finset.max'_mem (Finset.univ.image fun j : Fin N_a ↦ |θ j|)
    ⟨|θ ⟨0, h⟩|, Finset.mem_image.mpr ⟨⟨0, h⟩, Finset.mem_univ _, rfl⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- Normalized angles `θ̃_j = θ_j / θ_max` satisfy `|θ̃_j| ≤ 1` (Sec. 3, Eq. (25)). -/
theorem abs_normalizeAngles_le_one {N_a : ℕ} (θ : Fin N_a → ℝ) (j : Fin N_a) :
    |normalizeAngles θ j| ≤ 1 := by
  rw [normalizeAngles_eq, abs_div, abs_of_nonneg (maxAbsAngle_nonneg θ)]
  by_cases h0 : maxAbsAngle θ = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < maxAbsAngle θ := lt_of_le_of_ne (maxAbsAngle_nonneg θ) (Ne.symm h0)
    exact (div_le_one hpos).mpr (abs_le_maxAbsAngle θ j)

/-- Whenever `θ_max > 0` (`N_a > 0`), some normalized angle attains `|θ̃_j| = 1`. -/
theorem exists_abs_normalizeAngles_eq_one {N_a : ℕ} (h : 0 < N_a)
    {θ : Fin N_a → ℝ} (hpos : 0 < maxAbsAngle θ) :
    ∃ j : Fin N_a, |normalizeAngles θ j| = 1 := by
  obtain ⟨j, hj⟩ := exists_abs_eq_maxAbsAngle h θ
  refine ⟨j, ?_⟩
  rw [normalizeAngles_eq, abs_div, hj, abs_of_pos hpos, div_self hpos.ne']

/-- Nonnegativity of the QSP minimization loss `L(α) ≥ 0` (Eq. (17)). -/
theorem qspLoss_nonneg {m : ℕ} (α : Fin (2 * m + 2) → ℝ) (Fbar : ℝ → ℝ) :
    0 ≤ qspLoss α Fbar := by
  rw [qspLoss_eq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of the amplitude least-squares loss `L_ampl(c) ≥ 0` (Eq. (24)). -/
theorem amplLoss_nonneg {N_ref : ℕ} (N_ampl : ℕ) (κ_refs θ_maxs : Fin N_ref → ℝ)
    (c : ℕ → ℝ) : 0 ≤ amplLoss N_ampl κ_refs θ_maxs c := by
  rw [amplLoss_eq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of the envelope least-squares loss `L_sh(c) ≥ 0` (Eq. (29)). -/
theorem envLoss_nonneg (M N_sh : ℕ) (G c : ℕ → ℝ) : 0 ≤ envLoss M N_sh G c := by
  rw [envLoss_eq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Helper: convex combination inequality for squares `(a x + b y)² ≤ a x² + b y²`. -/
private lemma sq_convex_comb_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = a * (1 - a) * x ^ 2 + b * (1 - b) * y ^ 2 - 2 * a * b * x * y := by ring
      _ = a * b * x ^ 2 + b * a * y ^ 2 - 2 * a * b * x * y := by
          have h1 : 1 - a = b := by linarith
          have h2 : 1 - b = a := by linarith
          rw [h1, h2]
      _ = a * b * (x - y) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (x - y) ^ 2 := by positivity
  linarith

/-- Convexity of the amplitude least-squares objective `L_ampl(c)` in the metaparameters `c`
(Sec. 3, Eq. (24) `\label{eq:L-ampl}`). -/
theorem convexOn_amplLoss {N_ref : ℕ} (N_ampl : ℕ) (κ_refs θ_maxs : Fin N_ref → ℝ) :
    ConvexOn ℝ Set.univ (amplLoss N_ampl κ_refs θ_maxs) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
  simp only [amplLoss_eq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlin : amplSeries N_ampl (a • c₁ + b • c₂) (κ_refs j) - θ_maxs j =
      a * (amplSeries N_ampl c₁ (κ_refs j) - θ_maxs j) +
      b * (amplSeries N_ampl c₂ (κ_refs j) - θ_maxs j) := by
    simp only [amplSeries_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ l ∈ Finset.range N_ampl, (a * c₁ l + b * c₂ l) / κ_refs j ^ l =
        a * (∑ l ∈ Finset.range N_ampl, c₁ l / κ_refs j ^ l) +
        b * (∑ l ∈ Finset.range N_ampl, c₂ l / κ_refs j ^ l) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    calc a * (∑ l ∈ Finset.range N_ampl, c₁ l / κ_refs j ^ l) +
          b * (∑ l ∈ Finset.range N_ampl, c₂ l / κ_refs j ^ l) - θ_maxs j
        = a * (∑ l ∈ Finset.range N_ampl, c₁ l / κ_refs j ^ l) +
          b * (∑ l ∈ Finset.range N_ampl, c₂ l / κ_refs j ^ l) - (a + b) * θ_maxs j := by
          rw [hab, one_mul]
      _ = _ := by ring
  rw [hlin]
  exact sq_convex_comb_le ha hb hab

/-- Convexity of the envelope least-squares objective `L_sh(c)` in the metaparameters `c`
(Sec. 3, Eq. (29) `\label{eq:L-sh}`). -/
theorem convexOn_envLoss (M N_sh : ℕ) (G : ℕ → ℝ) :
    ConvexOn ℝ Set.univ (envLoss M N_sh G) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
  simp only [envLoss_eq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlin : envApprox N_sh (a • c₁ + b • c₂) (envGrid M j) - G j =
      a * (envApprox N_sh c₁ (envGrid M j) - G j) +
      b * (envApprox N_sh c₂ (envGrid M j) - G j) := by
    simp only [envApprox_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ l ∈ Finset.range N_sh,
          (a * c₁ l + b * c₂ l) * Real.cos (2 * (l : ℝ) * Real.arccos (envGrid M j)) =
        a * (∑ l ∈ Finset.range N_sh,
              c₁ l * Real.cos (2 * (l : ℝ) * Real.arccos (envGrid M j))) +
        b * (∑ l ∈ Finset.range N_sh,
              c₂ l * Real.cos (2 * (l : ℝ) * Real.arccos (envGrid M j))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    calc a * (∑ l ∈ Finset.range N_sh, c₁ l * Real.cos (2 * (l : ℝ) * Real.arccos (envGrid M j))) +
          b * (∑ l ∈ Finset.range N_sh, c₂ l * Real.cos (2 * (l : ℝ) * Real.arccos (envGrid M j))) -
          G j
        = a * (∑ l ∈ Finset.range N_sh, c₁ l * Real.cos (2 * (l : ℝ) * Real.arccos (envGrid M j))) +
          b * (∑ l ∈ Finset.range N_sh, c₂ l * Real.cos (2 * (l : ℝ) * Real.arccos (envGrid M j))) -
          (a + b) * G j := by rw [hab, one_mul]
      _ = _ := by ring
  rw [hlin]
  exact sq_convex_comb_le ha hb hab

/-! ### Even Chebyshev Envelope Representation (Eqs. (27)–(28)) -/

/-- The envelope grid starts at `r_0 = 0`. -/
theorem envGrid_zero (M : ℕ) : envGrid M 0 = 0 := by
  rw [envGrid_eq]; simp

/-- For `M ≥ 2`, the last envelope grid point is `r_{M-1} = 1`. -/
theorem envGrid_last {M : ℕ} (hM : 2 ≤ M) : envGrid M (M - 1) = 1 := by
  rw [envGrid_eq]
  have hne : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_self hne

/-- For `M ≥ 2` and `j < M`, the envelope grid node `r_j` lies in `[0, 1]` (Sec. 3, Eq. (27)). -/
theorem envGrid_mem_Icc {M j : ℕ} (hM : 2 ≤ M) (hj : j < M) :
    envGrid M j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [envGrid_eq, Set.mem_Icc]
  have hpos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · positivity
  · rw [div_le_one hpos]
    exact_mod_cast (by omega : j ≤ M - 1)

/-- **Chebyshev Representation of the Envelope (Sec. 3, Eq. (28) `\label{eq:series-env-pos}`):**
For every `r ∈ [-1, 1]`, the cosine-arccos envelope `Ḡ(r) = ∑ c_l cos(2 l arccos r)` equals the
even-degree Chebyshev polynomial series `∑ c_l T_{2l}(r)`. -/
theorem envApprox_eq_chebyshevT (N_sh : ℕ) (c : ℕ → ℝ) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    envApprox N_sh c r =
      ∑ l ∈ Finset.range N_sh, c l * (Polynomial.Chebyshev.T ℝ (2 * l : ℕ)).eval r := by
  rw [envApprox_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  have hcos : Real.cos (Real.arccos r) = r := Real.cos_arccos hr.1 hr.2
  have hT := Polynomial.Chebyshev.T_real_cos (n := ((2 * l : ℕ) : ℤ)) (θ := Real.arccos r)
  rw [hcos] at hT
  have harg : ((((2 * l : ℕ) : ℤ) : ℝ) * Real.arccos r) = 2 * (l : ℝ) * Real.arccos r := by
    push_cast; ring
  rw [harg] at hT
  exact hT.symm

/-- **Evenness of the Envelope on `[-1, 1]` (Sec. 3, `main.tex:437`):**
For every `r ∈ [-1, 1]`, `Ḡ(-r) = Ḡ(r)`. -/
theorem envApprox_even (N_sh : ℕ) (c : ℕ → ℝ) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    envApprox N_sh c (-r) = envApprox N_sh c r := by
  have hneg : -r ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [envApprox_eq_chebyshevT N_sh c hneg, envApprox_eq_chebyshevT N_sh c hr]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  rw [Polynomial.Chebyshev.T_eval_neg]
  have hev : Even ((2 * l : ℕ) : ℤ) := ⟨l, by push_cast; ring⟩
  have hpow : (((2 * l : ℕ) : ℤ).negOnePow : ℝ) = 1 := by
    rw [Int.negOnePow_even _ hev]; simp
  rw [hpow, one_mul]

/-! ### Stage II Reconstruction Symmetry, QSP Validity, and Linear Complexity Scaling -/

/-- The mirror-reconstructed normalized envelope `θ̃̄` is always inversion-symmetric
(Sec. 3, Table 1 Step II.3, `main.tex:491`). -/
theorem reconstructNormEnvelope_symmetric (p : QSVTMetaParams) (N_a : ℕ) :
    IsSymmetricAngles (reconstructNormEnvelope p N_a) := by
  rw [isSymmetricAngles_iff]
  intro j
  rw [reconstructNormEnvelope_eq, reconstructNormEnvelope_eq]
  have hmin : min j.1 (N_a - 1 - j.1) = min j.rev.1 (N_a - 1 - j.rev.1) := by
    simp only [Fin.val_rev]
    have h1 : N_a - 1 - (N_a - (j.1 + 1)) = j.1 := by omega
    have h2 : N_a - (j.1 + 1) = N_a - 1 - j.1 := by omega
    rw [h1, h2, min_comm]
  simp only [hmin]

/-- The estimated shifted angles `θ̄` satisfy exact inversion symmetry (Sec. 3, Eq. (30)). -/
theorem estimateTheta_symmetric (p : QSVTMetaParams) (κ_0 : ℝ) :
    IsSymmetricAngles (estimateTheta p κ_0) := by
  rw [isSymmetricAngles_iff]
  intro j
  rw [estimateTheta_eq, estimateTheta_eq]
  have hsym := (isSymmetricAngles_iff _).mp
    (reconstructNormEnvelope_symmetric p (estNumAngles p.nAnglesRef κ_0 p.kappaRef)) j
  rw [hsym]

/-- The estimated QSVT angles `φ̄` satisfy exact inversion symmetry (Table 1 Step II.5). -/
theorem estimatePhi_symmetric (p : QSVTMetaParams) (κ_0 : ℝ) :
    IsSymmetricAngles (estimatePhi p κ_0) := by
  have hfun : estimatePhi p κ_0 = thetaToPhi (estimateTheta p κ_0) := by
    ext j
    rw [estimatePhi_eq, thetaToPhi_eq]
  rw [hfun]
  exact isSymmetricAngles_thetaToPhi (estimateTheta_symmetric p κ_0)

/-- The estimated QSP angles `ᾱ` satisfy exact inversion symmetry. -/
theorem estimateAlpha_symmetric (p : QSVTMetaParams) (κ_0 : ℝ)
    {n : ℕ} (h : estNumAngles p.nAnglesRef κ_0 p.kappaRef = n + 1) :
    IsSymmetricAngles (estimateAlpha p κ_0 h) := by
  have hcast_sym :
      IsSymmetricAngles (fun i : Fin (n + 1) ↦ estimateTheta p κ_0 (Fin.cast h.symm i)) := by
    rw [isSymmetricAngles_iff]
    intro i
    have hsym := (isSymmetricAngles_iff _).mp (estimateTheta_symmetric p κ_0) (Fin.cast h.symm i)
    have hrev : (Fin.cast h.symm i).rev = Fin.cast h.symm i.rev := by
      ext
      simp only [Fin.val_rev, Fin.val_cast]
      omega
    rw [hsym, hrev]
  have hfun : estimateAlpha p κ_0 h =
      thetaToAlpha (fun i : Fin (n + 1) ↦ estimateTheta p κ_0 (Fin.cast h.symm i)) :=
    funext (estimateAlpha_eq p κ_0 h)
  rw [hfun]
  exact isSymmetricAngles_thetaToAlpha hcast_sym

/-- **End-to-End QSP Validity of Estimated Angles (Sec. 2.2 & Sec. 3, Table 1):**
Whenever the angle-estimation algorithm produces an even positive count `N_a = 2m + 2`,
the estimated QSP angles `ᾱ` are inversion-symmetric and generate a symmetric `SU(2)` QSP
unitary whose real part `P[ᾱ]` is a bounded (`|P[ᾱ](s)| ≤ 1`) odd real polynomial of degree
`≤ 2m + 1` on `[-1, 1]`. -/
theorem estimateAlpha_qsp_valid (p : QSVTMetaParams) (κ_0 : ℝ)
    {m : ℕ} (h : estNumAngles p.nAnglesRef κ_0 p.kappaRef = 2 * m + 2) :
    let αbar := estimateAlpha p κ_0 h
    IsSymmetricAngles αbar ∧
      (∀ s : ℝ, |s| ≤ 1 →
        qspUnitary αbar s ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        (qspUnitary αbar s)ᵀ = qspUnitary αbar s ∧
        |qspPoly αbar s| ≤ 1 ∧
        qspPoly αbar (-s) = -qspPoly αbar s) ∧
      ∃ P : Polynomial ℝ,
        P.natDegree ≤ 2 * m + 1 ∧
        (∀ s : ℝ, P.eval (-s) = -P.eval s) ∧
        (∀ s : ℝ, |s| ≤ 1 → qspPoly αbar s = P.eval s) := by
  intro αbar
  have hsym : IsSymmetricAngles αbar := estimateAlpha_symmetric p κ_0 h
  obtain ⟨P, hdeg, hpar, heval⟩ := qspPoly_exists_real_poly αbar
  have hodd : ∀ s : ℝ, P.eval (-s) = -P.eval s := by
    intro s
    rw [hpar s, Odd.neg_one_pow ⟨m, rfl⟩]
    ring
  refine ⟨hsym, ?_, P, hdeg, hodd, heval⟩
  intro s hs
  exact ⟨qspUnitary_mem_specialUnitaryGroup αbar hs,
    qspUnitary_isSymm_of_symmetric hsym s,
    abs_qspPoly_le_one αbar hs,
    qspPoly_odd_of_odd_deg αbar hs⟩

/-- **Linear-in-`κ_0` Complexity Scaling of Stage II (Sec. 1.4, 4.3, 5, `main.tex:151, 659, 685`):**
For fixed metaparameters `p` with `p.kappaRef > 0` and any target `κ_0 ≥ 0`, the Stage II
operation count scales at most linearly in `κ_0`. -/
theorem stageIIOpCount_linear_bound (p : QSVTMetaParams) {κ_0 : ℝ}
    (hκref : 0 < p.kappaRef) (hκ0 : 0 ≤ κ_0) :
    (stageIIOpCount p κ_0 : ℝ) ≤
      (((p.nSh : ℝ) + 4) / 2) * ((p.nAnglesRef : ℝ) * κ_0 / p.kappaRef + 1) + (p.nAmpl : ℝ) := by
  rw [stageIIOpCount_eq]
  set N_a := estNumAngles p.nAnglesRef κ_0 p.kappaRef
  have hEven : Even N_a := estNumAngles_even p.nAnglesRef κ_0 p.kappaRef
  have hsum : numPosAngles N_a + numNegAngles N_a = N_a / 2 := numPosAngles_add_numNegAngles N_a
  have hhalf : ((N_a / 2 : ℕ) : ℝ) = (N_a : ℝ) / 2 := by
    rcases hEven with ⟨k, hk⟩
    have hdiv : N_a / 2 = k := by omega
    rw [hdiv, hk]
    push_cast
    ring
  have hNa_le : (N_a : ℝ) ≤ (p.nAnglesRef : ℝ) * κ_0 / p.kappaRef + 1 :=
    estNumAngles_le_linear p.nAnglesRef hκ0 hκref
  rw [hsum]
  push_cast
  rw [hhalf]
  have hcoef : (0 : ℝ) ≤ ((p.nSh : ℝ) + 4) / 2 := by positivity
  calc (N_a : ℝ) / 2 * (p.nSh : ℝ) + (p.nAmpl : ℝ) + 2 * (N_a : ℝ)
      = (((p.nSh : ℝ) + 4) / 2) * (N_a : ℝ) + (p.nAmpl : ℝ) := by ring
    _ ≤ (((p.nSh : ℝ) + 4) / 2) * ((p.nAnglesRef : ℝ) * κ_0 / p.kappaRef + 1) + (p.nAmpl : ℝ) := by
        gcongr

/-! ### End-to-End QSVT Matrix-Inversion Perturbation and Output-State Error Bounds -/

/-- **QSVT Matrix-Inversion Operator-Norm Perturbation Bound (Sec. 1.4, 2.1, 3, Eqs. (9), (20)):**
Let `A` be an invertible `N × N` complex matrix (`N > 0`) with `‖A‖ ≤ 1` and ordered SVD
`A = U_l · diag(s) · U_rᴴ`. If `κ_0 ≥ ‖A‖⁻¹ · ρ_A` (`κ_0 > 0`), `η > 0`, and QSP angles `α`
achieve `|P[α](x) - (η / κ_0) · ℱ(x)| ≤ ε` on `invDomain κ_0`, then the QSVT singular-value
transformation on `Aᴴ` approximates `(η / κ_0) · A⁻¹` in spectral operator norm within
`ε + η · exp(-25)`. -/
theorem qsvt_matrix_inversion_error_bound {N m : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0)
    (hnorm : Matrix.OrderedSVD.spectralOpNorm A ≤ 1)
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ)
    (hSVD : A = qsvtTransform U_l U_r
      (fun k : Fin N ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩)
      (fun x ↦ (x : ℂ)))
    {κ_0 η ε : ℝ} (hκ0 : 0 < κ_0) (hη : 0 < η) (hε : 0 ≤ ε)
    (hκ_ge : (Matrix.OrderedSVD.spectralOpNorm A)⁻¹ * matrixConditionNumber A ≤ κ_0)
    (α : Fin (2 * m + 2) → ℝ)
    (happrox : ∀ x ∈ invDomain κ_0, |qspPoly α x - normalizedTarget η κ_0 x| ≤ ε) :
    let s : Fin N → ℝ := fun k ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩
    Matrix.OrderedSVD.spectralOpNorm
      (qsvtTransform U_r U_l s (fun x ↦ (qspPoly α x : ℂ)) -
        ((η / κ_0 : ℝ) : ℂ) • A⁻¹) ≤ ε + η * Real.exp (-25) := by
  intro s
  have hs_pos : ∀ i : Fin N, 0 < s i := fun i ↦
    lt_of_lt_of_le (minSingVal_pos_of_det_ne_zero hN hA) (minSingVal_le_singVal hN A i)
  have hAinv : A⁻¹ = qsvtTransform U_r U_l s (fun x ↦ (x : ℂ)⁻¹) := by
    rw [hSVD]
    exact (qsvtTransform_inv_swapped_eq_inv U_l U_r s (fun i ↦ (hs_pos i).ne')).2.symm
  have hsmul : ((η / κ_0 : ℝ) : ℂ) • A⁻¹ =
      qsvtTransform U_r U_l s (fun x ↦ ((η / κ_0 * x⁻¹ : ℝ) : ℂ)) := by
    rw [hAinv, qsvtTransform_eq, qsvtTransform_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab; push_cast; ring
    · simp
  rw [hsmul]
  refine qsvtTransform_sub_spectralOpNorm_le U_r U_l s _ _ (by positivity) fun i ↦ ?_
  have hmem : s i ∈ invDomain κ_0 := singVal_mem_invDomain hN hA hnorm hκ0 hκ_ge i
  have h1 := happrox (s i) hmem
  have h2 := normalizedTarget_err_le (η := η) hκ0 hmem
  rw [abs_of_pos hη] at h2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc |qspPoly α (s i) - η / κ_0 * (s i)⁻¹|
      = |(qspPoly α (s i) - normalizedTarget η κ_0 (s i)) +
          (normalizedTarget η κ_0 (s i) - η / κ_0 * (s i)⁻¹)| := by ring_nf
    _ ≤ |qspPoly α (s i) - normalizedTarget η κ_0 (s i)| +
        |normalizedTarget η κ_0 (s i) - η / κ_0 * (s i)⁻¹| := abs_add_le _ _
    _ ≤ ε + η * Real.exp (-25) := add_le_add h1 h2

/-- **Full QSVT Circuit Matrix-Inversion Error Bound (Eqs. (3), (9), (11), (16), (20)):**
Combines `qsvtOddCircuit_eq_qsvtTransform` with `qsvt_matrix_inversion_error_bound`:
running the QSVT circuit (Eq. (3)) on `svdBlockEncoding U_r U_l s` (block encoding of `Aᴴ`)
with `φ = alphaToPhi α` yields `(i^{2m+1} · η / κ_0) · A⁻¹` up to spectral operator norm
error `ε + η · exp(-25)`. -/
theorem qsvt_oddCircuit_inversion_error_bound {N m : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0)
    (hnorm : Matrix.OrderedSVD.spectralOpNorm A ≤ 1)
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ)
    (hSVD : A = qsvtTransform U_l U_r
      (fun k : Fin N ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩)
      (fun x ↦ (x : ℂ)))
    {κ_0 η ε : ℝ} (hκ0 : 0 < κ_0) (hη : 0 < η) (hε : 0 ≤ ε)
    (hκ_ge : (Matrix.OrderedSVD.spectralOpNorm A)⁻¹ * matrixConditionNumber A ≤ κ_0)
    (α : Fin (2 * m + 2) → ℝ)
    (happrox : ∀ x ∈ invDomain κ_0, |qspPoly α x - normalizedTarget η κ_0 x| ≤ ε) :
    let s : Fin N → ℝ := fun k ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩
    Matrix.OrderedSVD.spectralOpNorm
      (qsvtOddCircuit false (svdBlockEncoding U_r U_l s) (alphaToPhi α) -
        (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • A⁻¹) ≤ ε + η * Real.exp (-25) := by
  intro s
  rw [qsvtOddCircuit_eq_qsvtTransform]
  have hfactor :
      (Complex.I ^ (2 * m + 1)) • qsvtTransform U_r U_l s (fun x ↦ (qspPoly α x : ℂ)) -
        (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • A⁻¹ =
      (Complex.I ^ (2 * m + 1)) •
        (qsvtTransform U_r U_l s (fun x ↦ (qspPoly α x : ℂ)) -
          ((η / κ_0 : ℝ) : ℂ) • A⁻¹) := by
    rw [smul_sub, mul_smul]
  rw [hfactor, Matrix.OrderedSVD.spectralOpNorm_smul]
  have hInorm : ‖Complex.I ^ (2 * m + 1)‖ = 1 := by
    rw [norm_pow, Complex.norm_I, one_pow]
  rw [hInorm, one_mul]
  exact qsvt_matrix_inversion_error_bound hN hA hnorm U_l U_r hSVD hκ0 hη hε hκ_ge α happrox

/-- **QSVT Output-State Error Bound (Sec. 2.1, Eq. (11) `\label{eq:qsvt-output-res}`):**
For any normalized initial state `init : EuclideanSpace ℂ (Fin N)` (`‖init‖ = 1`), the
projected QSVT output state approximates `(i^{2m+1} · η / κ_0) · A⁻¹ init` in Euclidean norm
within `ε + η · exp(-25)`. -/
theorem qsvt_output_state_error_bound {N m : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0)
    (hnorm : Matrix.OrderedSVD.spectralOpNorm A ≤ 1)
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ)
    (hSVD : A = qsvtTransform U_l U_r
      (fun k : Fin N ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩)
      (fun x ↦ (x : ℂ)))
    {κ_0 η ε : ℝ} (hκ0 : 0 < κ_0) (hη : 0 < η) (hε : 0 ≤ ε)
    (hκ_ge : (Matrix.OrderedSVD.spectralOpNorm A)⁻¹ * matrixConditionNumber A ≤ κ_0)
    (α : Fin (2 * m + 2) → ℝ)
    (happrox : ∀ x ∈ invDomain κ_0, |qspPoly α x - normalizedTarget η κ_0 x| ≤ ε)
    (init : EuclideanSpace ℂ (Fin N)) (hinit : ‖init‖ = 1) :
    let s : Fin N → ℝ := fun k ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩
    ‖Matrix.toEuclideanLin (qsvtOddCircuit false (svdBlockEncoding U_r U_l s) (alphaToPhi α)) init -
      (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • Matrix.toEuclideanLin A⁻¹ init‖ ≤
        ε + η * Real.exp (-25) := by
  intro s
  have hlin :
      Matrix.toEuclideanLin
          (qsvtOddCircuit false (svdBlockEncoding U_r U_l s) (alphaToPhi α)) init -
        (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • Matrix.toEuclideanLin A⁻¹ init =
      Matrix.toEuclideanLin
        (qsvtOddCircuit false (svdBlockEncoding U_r U_l s) (alphaToPhi α) -
          (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • A⁻¹) init := by
    simp [map_sub, map_smul]
  rw [hlin]
  calc ‖Matrix.toEuclideanLin
          (qsvtOddCircuit false (svdBlockEncoding U_r U_l s) (alphaToPhi α) -
            (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • A⁻¹) init‖
      ≤ Matrix.OrderedSVD.spectralOpNorm
          (qsvtOddCircuit false (svdBlockEncoding U_r U_l s) (alphaToPhi α) -
            (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • A⁻¹) * ‖init‖ :=
        Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul _ init
    _ = Matrix.OrderedSVD.spectralOpNorm
          (qsvtOddCircuit false (svdBlockEncoding U_r U_l s) (alphaToPhi α) -
            (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • A⁻¹) := by
        rw [hinit, mul_one]
    _ ≤ ε + η * Real.exp (-25) :=
        qsvt_oddCircuit_inversion_error_bound hN hA hnorm U_l U_r hSVD hκ0 hη hε hκ_ge α happrox

/-- **Hermitian QSVT Matrix-Inversion Error Bound (matching unswapped Eq. (2) directly):**
When `A` is Hermitian (`Aᴴ = A`, as for `A_ℱ` and `A_sin` in Sec. 4.1), the unswapped QSVT
circuit `qsvtOddCircuit false (svdBlockEncoding U_l U_r s)` directly approximates
`(i^{2m+1} · η / κ_0) · A⁻¹` within `ε + η · exp(-25)`. -/
theorem qsvt_hermitian_inversion_error_bound {N m : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.det ≠ 0) (hH : A.IsHermitian)
    (hnorm : Matrix.OrderedSVD.spectralOpNorm A ≤ 1)
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ)
    (hSVD : A = qsvtTransform U_l U_r
      (fun k : Fin N ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩)
      (fun x ↦ (x : ℂ)))
    {κ_0 η ε : ℝ} (hκ0 : 0 < κ_0) (hη : 0 < η) (hε : 0 ≤ ε)
    (hκ_ge : (Matrix.OrderedSVD.spectralOpNorm A)⁻¹ * matrixConditionNumber A ≤ κ_0)
    (α : Fin (2 * m + 2) → ℝ)
    (happrox : ∀ x ∈ invDomain κ_0, |qspPoly α x - normalizedTarget η κ_0 x| ≤ ε) :
    let s : Fin N → ℝ := fun k ↦ Matrix.OrderedSVD.singVal A ⟨k.1, by simp [k.2]⟩
    Matrix.OrderedSVD.spectralOpNorm
      (qsvtOddCircuit false (svdBlockEncoding U_l U_r s) (alphaToPhi α) -
        (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • A⁻¹) ≤ ε + η * Real.exp (-25) := by
  intro s
  have hs_pos : ∀ i : Fin N, 0 < s i := fun i ↦
    lt_of_lt_of_le (minSingVal_pos_of_det_ne_zero hN hA) (minSingVal_le_singVal hN A i)
  have hAinv : A⁻¹ = qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)⁻¹) := by
    have hiff := qsvtTransform_inv_eq_inv_iff_isHermitian U_l U_r s (fun i ↦ (hs_pos i).ne')
    rw [← hSVD] at hiff
    exact (hiff.mpr hH).symm
  rw [qsvtOddCircuit_eq_qsvtTransform]
  have hfactor :
      (Complex.I ^ (2 * m + 1)) • qsvtTransform U_l U_r s (fun x ↦ (qspPoly α x : ℂ)) -
        (Complex.I ^ (2 * m + 1) * ((η / κ_0 : ℝ) : ℂ)) • A⁻¹ =
      (Complex.I ^ (2 * m + 1)) •
        (qsvtTransform U_l U_r s (fun x ↦ (qspPoly α x : ℂ)) -
          ((η / κ_0 : ℝ) : ℂ) • A⁻¹) := by
    rw [smul_sub, mul_smul]
  rw [hfactor, Matrix.OrderedSVD.spectralOpNorm_smul]
  have hInorm : ‖Complex.I ^ (2 * m + 1)‖ = 1 := by
    rw [norm_pow, Complex.norm_I, one_pow]
  rw [hInorm, one_mul]
  have hsmul : ((η / κ_0 : ℝ) : ℂ) • A⁻¹ =
      qsvtTransform U_l U_r s (fun x ↦ ((η / κ_0 * x⁻¹ : ℝ) : ℂ)) := by
    rw [hAinv, qsvtTransform_eq, qsvtTransform_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab; push_cast; ring
    · simp
  rw [hsmul]
  refine qsvtTransform_sub_spectralOpNorm_le U_l U_r s _ _ (by positivity) fun i ↦ ?_
  have hmem : s i ∈ invDomain κ_0 := singVal_mem_invDomain hN hA hnorm hκ0 hκ_ge i
  have h1 := happrox (s i) hmem
  have h2 := normalizedTarget_err_le (η := η) hκ0 hmem
  rw [abs_of_pos hη] at h2
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc |qspPoly α (s i) - η / κ_0 * (s i)⁻¹|
      = |(qspPoly α (s i) - normalizedTarget η κ_0 (s i)) +
          (normalizedTarget η κ_0 (s i) - η / κ_0 * (s i)⁻¹)| := by ring_nf
    _ ≤ |qspPoly α (s i) - normalizedTarget η κ_0 (s i)| +
        |normalizedTarget η κ_0 (s i) - η / κ_0 * (s i)⁻¹| := abs_add_le _ _
    _ ≤ ε + η * Real.exp (-25) := add_le_add h1 h2

end Papers.arxiv_2408_15453
