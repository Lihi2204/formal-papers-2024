module

public import PaperLib.Analysis.Fourier.CrystallineMeasure
public import PaperLib.Analysis.Fourier.MeyerKolountzakis

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Meyer–Kolountzakis Spectral-Gap Grids and Inductive Shift Selection

Formalization of Lemmas 3 and 4 and the inductive geometric construction from S. Yu. Favorov,
*"The crystalline measure that is not a Fourier Quasicrystal"* (`arXiv:2401.01121`,
`main.tex`):

1. **Lemma 3 (`\label{L3}`, lines 203–209)**: `meyer_kolountzakis_grid_exists`, producing for
   every `α ∈ (0, 1/6)` and integer `M > 2` a normalized `M`-periodic grid measure `σ_M` whose
   support and Fourier support both lie in `M⁻¹ℤ \ [-α M, α M]`.
2. **Lemma 4 (`\label{L4}`, lines 214–236)**: `period_grid_shift_sub_bound`, bounding
   `‖(σ_M^{h + τ} - σ_M^h)(φ)‖ ≤ 6 M² ‖φ‖_{2,1} ‖c‖_∞ τ` for `M > 2`, `|h| < M / 3`, and
   `0 < τ < 1`.
3. **Dyadic scale and step sequences (`main.tex` lines 245–260)**: `scaleSeq n = 32 ^ (n + 1)` and
   `tauSeq n = 1 / (8 * scaleSeq n * 2 ^ ((n + 1) ^ 2))`, satisfying `0 < τ_n < 1 / (4 M_n)`,
   `τ_n → 0`, `log τ_n / log λ_n → -∞`, and `∑' n, τ_n^{1/3} M_n^2 < ∞`.
4. **Inductive pigeonhole shift selection (`main.tex` lines 265–319)**: `selectedGridIndex`,
   `shiftSeq`, and `centerSeq`, choosing `|h_n| < M_n / 32` and `λ_n ∈ [M_n, 2 M_n)` so that
   `(λ_n - 1/(2λ_n), λ_n + 1/(2λ_n))` isolates the single dipole `δ_{λ_n + τ_n} - δ_{λ_n}` of
   `σ_{M_n}^{h_n + τ_n} - σ_{M_n}^{h_n}` and is disjoint from the support of all `p ≠ n` terms.

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2401_01121.meyer_kolountzakis_grid_exists`
* `Papers.arxiv_2401_01121.period_grid_shift_sub_bound`
* `Papers.arxiv_2401_01121.scaleSeq`
* `Papers.arxiv_2401_01121.tauSeq`
* `Papers.arxiv_2401_01121.mkCoeff`
* `Papers.arxiv_2401_01121.mkPeakIndex`
* `Papers.arxiv_2401_01121.mkGrid`
* `Papers.arxiv_2401_01121.selectedGridIndex`
* `Papers.arxiv_2401_01121.shiftSeq`
* `Papers.arxiv_2401_01121.centerSeq`

## Source correspondence

* `main.tex` (`arXiv:2401.01121`):
  * `\label{L3}` (lines 203–209): `meyer_kolountzakis_grid_exists`.
  * `\label{L4}` (lines 214–236): `period_grid_shift_sub_bound`.
  * Theorem proof setup (lines 245–260): `scaleSeq`, `tauSeq`, `mkCoeff`, `mkPeakIndex`,
    `mkGrid`, `summable_tauSeq_rpow_mul_scaleSeq_sq`.
  * Inductive interval isolation (lines 265–319): `selectedGridIndex`, `shiftSeq`, `centerSeq`,
    `log_tauSeq_div_log_centerSeq_tendsto_atBot`, `shiftSeq_abs_lt`,
    `disjoint_shifted_mkGrid_of_ne`, `shifted_mkGrid_local_dipole`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2401_01121

public section

noncomputable section

open Complex Filter Finset MeasureTheory Set Topology
open scoped FourierTransform SchwartzMap Topology

/-! ### Section 1: Lemmas 3 and 4 — Meyer–Kolountzakis grids and shift-difference estimate -/

/-- **Lemma 3 (`\label{L3}`, lines 203–209)**: for `α ∈ (0, 1/6)` and every integer `M > 2`, there
exists a normalized `M`-periodic weight vector `c : Fin (M ^ 2) → ℂ` with `c j₀ = 1` and
`|c j| ≤ 1` whose associated `M`-periodic grid measure `σ_M` and its Fourier transform `𝓕 σ_M`
both have distributional support contained in `M⁻¹ℤ \ [-α M, α M]`. -/
theorem meyer_kolountzakis_grid_exists {α : ℝ} (hα0 : 0 < α) (hα6 : α < 1 / 6)
    {M : ℕ} (hM : 2 < M) :
    ∃ (c : Fin (M ^ 2) → ℂ) (j₀ : Fin (M ^ 2)),
      c j₀ = 1 ∧ (∀ j, ‖c j‖ ≤ 1) ∧
      (∀ j : Fin (M ^ 2), (j : ℝ) ≤ α * (M ^ 2 : ℝ) ∨ (1 - α) * (M ^ 2 : ℝ) ≤ (j : ℝ) →
        c j = 0) ∧
      (∀ r : Fin (M ^ 2), (r : ℝ) ≤ α * (M ^ 2 : ℝ) ∨ (1 - α) * (M ^ 2 : ℝ) ≤ (r : ℝ) →
        SchwartzMap.discreteDualCoeff M c r = 0) ∧
      (TemperedDistribution.distSupport (SchwartzMap.periodGridTemperedDistribution M c) ⊆
        {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (M : ℝ)} \ Set.Icc (-(α * (M : ℝ))) (α * (M : ℝ))) ∧
      (TemperedDistribution.distSupport
          (𝓕 (SchwartzMap.periodGridTemperedDistribution M c)) ⊆
        {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (M : ℝ)} \ Set.Icc (-(α * (M : ℝ))) (α * (M : ℝ))) := by
  simpa only [TemperedDistribution.distSupport_def, neg_mul] using
    SchwartzMap.exists_meyerKolountzakis_periodGrid hα0 hα6 hM

/-- **Lemma 4 (`\label{L4}`, lines 214–236)**: for `M > 2`, `|h| < M / 3`, and `0 < τ < 1`, the
shift difference `σ_M^{h + τ} - σ_M^h` satisfies
`‖(σ_M^{h + τ} - σ_M^h)(φ)‖ ≤ 6 M² ‖φ‖_{2,1} ‖c‖_∞ τ`. -/
theorem period_grid_shift_sub_bound {M : ℕ} (hM : 2 < M) (c : Fin (M ^ 2) → ℂ)
    {h τ : ℝ} (hh : |h| < (M : ℝ) / 3) (hτ0 : 0 < τ) (hτ1 : τ < 1) (φ : 𝓢(ℝ, ℂ)) :
    ‖((SchwartzMap.periodGridTemperedDistribution M c).translate (h + τ) -
      (SchwartzMap.periodGridTemperedDistribution M c).translate h) φ‖ ≤
      6 * (M : ℝ) ^ 2 * SchwartzMap.weightedSeminorm 2 1 φ *
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩)
          fun j ↦ ‖c j‖) * τ :=
  SchwartzMap.norm_periodGrid_shift_sub_le hM c hh hτ0 hτ1 φ

/-! ### Section 2: Dyadic scale sequence `M_n = 32^{n+1}` and step sequence `τ_n` -/

/-- Dyadic grid period `M_n = 32^{n+1}` (corresponding to `32^n` for `n ≥ 1` in `main.tex`). -/
def scaleSeq (n : ℕ) : ℕ := 32 ^ (n + 1)

/-- Each scale `M_n` satisfies `M_n ≥ 32 > 2`. -/
theorem thirtyTwo_le_scaleSeq (n : ℕ) : 32 ≤ scaleSeq n := by
  have h1 : 32 ^ 1 ≤ 32 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simpa [scaleSeq] using h1

/-- Recurrence `M_{n+1} = 32 * M_n`. -/
theorem scaleSeq_succ (n : ℕ) : scaleSeq (n + 1) = 32 * scaleSeq n := by
  simp [scaleSeq, pow_succ']

/-- Monotonicity: if `p < n` then `32 * M_p ≤ M_n`. -/
theorem thirtyTwo_mul_scaleSeq_le {p n : ℕ} (hpn : p < n) : 32 * scaleSeq p ≤ scaleSeq n := by
  have hpow : 32 ^ (p + 2) ≤ 32 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simpa [scaleSeq, pow_succ'] using hpow

/-- Geometric sum bound `31 * ∑_{p < n} M_p < M_n`. -/
theorem thirtyOne_mul_sum_scaleSeq_lt (n : ℕ) :
    31 * ∑ p ∈ Finset.range n, scaleSeq p < scaleSeq n := by
  induction n with
  | zero => simp [scaleSeq]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, scaleSeq_succ]
    omega

/-- Divisibility `16 ∣ M_n`. -/
theorem sixteen_dvd_scaleSeq (n : ℕ) : 16 ∣ scaleSeq n := by
  refine dvd_trans (by norm_num : 16 ∣ 32) ?_
  rw [show scaleSeq n = 32 * 32 ^ n by simp [scaleSeq, pow_succ']]
  exact dvd_mul_right 32 _

/-- Divisibility `32 ∣ M_n ^ 2`. -/
theorem thirtyTwo_dvd_scaleSeq_sq (n : ℕ) : 32 ∣ scaleSeq n ^ 2 := by
  rw [sq, show scaleSeq n = 32 * 32 ^ n by simp [scaleSeq, pow_succ']]
  exact dvd_mul_of_dvd_left (dvd_mul_right 32 _) _

/-- Dipole separation sequence `τ_n = 1 / (8 M_n 2^{(n+1)^2})`. -/
def tauSeq (n : ℕ) : ℝ := 1 / (8 * (scaleSeq n : ℝ) * (2 : ℝ) ^ ((n + 1) ^ 2))

/-- Positivity `0 < τ_n`. -/
theorem tauSeq_pos (n : ℕ) : 0 < tauSeq n := by
  unfold tauSeq
  have hM : (0 : ℝ) < (scaleSeq n : ℝ) := by exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
  positivity

/-- Upper bound `τ_n < 1 / (4 M_n)`. -/
theorem tauSeq_lt_quarter_inv_scaleSeq (n : ℕ) : tauSeq n < 1 / (4 * (scaleSeq n : ℝ)) := by
  unfold tauSeq
  have hM : (0 : ℝ) < (scaleSeq n : ℝ) := by exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n + 1) ^ 2) := by
    have hexp : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ ((n + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
    simpa using h1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `τ_n < 1` for every `n`. -/
theorem tauSeq_lt_one (n : ℕ) : tauSeq n < 1 := by
  have hM : (32 : ℝ) ≤ (scaleSeq n : ℝ) := by exact_mod_cast thirtyTwo_le_scaleSeq n
  calc tauSeq n < 1 / (4 * (scaleSeq n : ℝ)) := tauSeq_lt_quarter_inv_scaleSeq n
    _ < 1 := by rw [div_lt_one (by linarith)]; linarith

/-- `τ_n → 0` as `n → ∞`. -/
theorem tauSeq_tendsto_zero : Tendsto tauSeq atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun n ↦ (tauSeq_pos n).le) (fun n ↦ ?_) ht
  have hM : (32 : ℝ) ≤ (scaleSeq n : ℝ) := by exact_mod_cast thirtyTwo_le_scaleSeq n
  have hn : (n : ℝ) + 1 ≤ 4 * (scaleSeq n : ℝ) := by
    have hpow : n + 1 ≤ 32 ^ (n + 1) := by
      have : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self).le
      exact this.trans (Nat.pow_le_pow_left (by norm_num) _)
    have hpow_r : ((n + 1 : ℕ) : ℝ) ≤ (scaleSeq n : ℝ) := by exact_mod_cast hpow
    push_cast at hpow_r
    linarith
  calc tauSeq n ≤ 1 / (4 * (scaleSeq n : ℝ)) := (tauSeq_lt_quarter_inv_scaleSeq n).le
    _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hn

private lemma tauSeq_rpow_mul_scaleSeq_sq_le_tail (k : ℕ) :
    (tauSeq (k + 27)) ^ (1 / 3 : ℝ) * (scaleSeq (k + 27) : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) ^ (k + 27) := by
  have hpow_exp :
      3 * (k + 27) + 30 * (k + 27 + 1) ≤ 3 + 5 * (k + 27 + 1) + (k + 27 + 1) ^ 2 := by
    have hk2 : 0 ≤ k ^ 2 := Nat.zero_le _
    ring_nf at *
    omega
  set n : ℕ := k + 27
  have hM_pos : (0 : ℝ) < (scaleSeq n : ℝ) := by
    exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
  have hden_le :
      ((2 : ℝ) ^ n * (scaleSeq n : ℝ) ^ 2) ^ (3 : ℕ) ≤
        8 * (scaleSeq n : ℝ) * (2 : ℝ) ^ ((n + 1) ^ 2) := by
    have hscale_eq : (scaleSeq n : ℝ) = (2 : ℝ) ^ (5 * (n + 1)) := by
      dsimp only [scaleSeq]
      push_cast
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← pow_mul]
    rw [hscale_eq, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num)
      (by linarith [show n * 3 + 5 * (n + 1) * (2 * 3) = 3 * n + 30 * (n + 1) by ring])
  set y : ℝ := ((1 / 2 : ℝ) ^ n) / (scaleSeq n : ℝ) ^ 2
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have htau_le : tauSeq n ≤ y ^ (3 : ℕ) := by
    have hy3 : y ^ (3 : ℕ) = 1 / ((2 : ℝ) ^ n * (scaleSeq n : ℝ) ^ 2) ^ (3 : ℕ) := by
      dsimp only [y]
      rw [div_pow, one_div, inv_pow, div_eq_mul_inv, inv_pow ((2 : ℝ) ^ n) 3, ← mul_inv, ← mul_pow,
        one_div]
    rw [hy3]
    unfold tauSeq
    exact one_div_le_one_div_of_le (by positivity) hden_le
  have hrpow_le : (tauSeq n) ^ (1 / 3 : ℝ) ≤ y := by
    have h1 := Real.rpow_le_rpow (tauSeq_pos n).le htau_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le] at h1
    norm_num at h1
    exact h1
  calc (tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2
      ≤ y * (scaleSeq n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hrpow_le (sq_nonneg _)
    _ = (1 / 2 : ℝ) ^ n := by dsimp only [y]; exact div_mul_cancel₀ _ (sq_pos_of_pos hM_pos).ne'

/-- Summability of `∑' n, τ_n^{1/3} M_n^2` (`main.tex` line 260). -/
theorem summable_tauSeq_rpow_mul_scaleSeq_sq :
    Summable (fun n : ℕ ↦ (tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2) := by
  rw [← summable_nat_add_iff 27]
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 27)) :=
    (summable_nat_add_iff 27).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  exact hgeom.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.rpow_nonneg (tauSeq_pos _).le _) (sq_nonneg _))
    tauSeq_rpow_mul_scaleSeq_sq_le_tail

/-! ### Section 3: Meyer–Kolountzakis grid weights at scales `M_n` -/

private lemma mkGrid_exists_spec (n : ℕ) :
    ∃ (c : Fin (scaleSeq n ^ 2) → ℂ) (j₀ : Fin (scaleSeq n ^ 2)),
      c j₀ = 1 ∧ (∀ j, ‖c j‖ ≤ 1) ∧
      (TemperedDistribution.distSupport
          (SchwartzMap.periodGridTemperedDistribution (scaleSeq n) c) ⊆
        {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (scaleSeq n : ℝ)} \
          Set.Icc (-((scaleSeq n : ℝ) / 8)) ((scaleSeq n : ℝ) / 8)) ∧
      (TemperedDistribution.distSupport
          (𝓕 (SchwartzMap.periodGridTemperedDistribution (scaleSeq n) c)) ⊆
        {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (scaleSeq n : ℝ)} \
          Set.Icc (-((scaleSeq n : ℝ) / 8)) ((scaleSeq n : ℝ) / 8)) := by
  obtain ⟨c, j₀, hj₀, hbd, _, _, hsupp, hfupp⟩ :=
    meyer_kolountzakis_grid_exists (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1 / 6) (by linarith [thirtyTwo_le_scaleSeq n])
  refine ⟨c, j₀, hj₀, hbd, ?_, ?_⟩
  · simpa [one_div, div_eq_mul_inv, mul_comm] using hsupp
  · simpa [one_div, div_eq_mul_inv, mul_comm] using hfupp

/-- Meyer–Kolountzakis weight vector `c^{(n)}` at scale `M_n` with `α = 1/8`. -/
def mkCoeff (n : ℕ) : Fin (scaleSeq n ^ 2) → ℂ :=
  (mkGrid_exists_spec n).choose

/-- Distinguished index `j'_n` where `c^{(n)}_{j'_n} = 1`. -/
def mkPeakIndex (n : ℕ) : Fin (scaleSeq n ^ 2) :=
  (mkGrid_exists_spec n).choose_spec.choose

/-- `M_n`-periodic Meyer–Kolountzakis grid measure `σ_{M_n}` (`main.tex` line 253). -/
def mkGrid (n : ℕ) : 𝓢'(ℝ, ℂ) :=
  SchwartzMap.periodGridTemperedDistribution (scaleSeq n) (mkCoeff n)

/-- Definitional unfolding of `mkGrid`. -/
theorem mkGrid_def (n : ℕ) :
    mkGrid n = SchwartzMap.periodGridTemperedDistribution (scaleSeq n) (mkCoeff n) := by
  unfold mkGrid; rfl

/-- Normalization `c^{(n)}_{j'_n} = 1`. -/
theorem mkCoeff_peak (n : ℕ) : mkCoeff n (mkPeakIndex n) = 1 :=
  (mkGrid_exists_spec n).choose_spec.choose_spec.1

/-- Uniform coefficient bound `‖c^{(n)}_j‖ ≤ 1`. -/
theorem mkCoeff_norm_le_one (n : ℕ) (j : Fin (scaleSeq n ^ 2)) : ‖mkCoeff n j‖ ≤ 1 :=
  (mkGrid_exists_spec n).choose_spec.choose_spec.2.1 j

/-- Spatial spectral-gap containment `supp(σ_{M_n}) ⊆ M_n⁻¹ℤ \ [-M_n/8, M_n/8]`. -/
theorem dsupport_mkGrid_subset (n : ℕ) :
    TemperedDistribution.distSupport (mkGrid n) ⊆
      {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (scaleSeq n : ℝ)} \
        Set.Icc (-((scaleSeq n : ℝ) / 8)) ((scaleSeq n : ℝ) / 8) :=
  (mkGrid_exists_spec n).choose_spec.choose_spec.2.2.1

/-- Frequency spectral-gap containment `supp(𝓕 σ_{M_n}) ⊆ M_n⁻¹ℤ \ [-M_n/8, M_n/8]`. -/
theorem dsupport_fourier_mkGrid_subset (n : ℕ) :
    TemperedDistribution.distSupport (𝓕 (mkGrid n)) ⊆
      {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (scaleSeq n : ℝ)} \
        Set.Icc (-((scaleSeq n : ℝ) / 8)) ((scaleSeq n : ℝ) / 8) :=
  (mkGrid_exists_spec n).choose_spec.choose_spec.2.2.2

/-! ### Section 4: Inductive pigeonhole selection of `j''_n`, `h_n`, and `λ_n` -/

/-- Candidate subgrid indices `j ∈ Fin (M_n^2)` satisfying `|j - j'_n| ≤ M_n^2 / 32 - 1`, so that
the half-open cell `I_{n,j} = [M_n + j/M_n, M_n + (j+1)/M_n)` lies strictly inside Favorov's
window `I_n = [M_n, 2M_n) ∩ (M_n + j'_n/M_n - M_n/32, M_n + j'_n/M_n + M_n/32)`. -/
def validSubgridIndices (n : ℕ) : Finset (Fin (scaleSeq n ^ 2)) :=
  Finset.univ.filter fun j : Fin (scaleSeq n ^ 2) ↦
    Int.natAbs ((j : ℤ) - ((mkPeakIndex n : ℕ) : ℤ)) ≤ scaleSeq n ^ 2 / 32 - 1

/-- Half-open subgrid interval `I_{n,j} = [M_n + j/M_n, M_n + (j+1)/M_n)` (`main.tex` line 279). -/
def subgridInterval (n : ℕ) (j : Fin (scaleSeq n ^ 2)) : Set ℝ :=
  Set.Ico ((scaleSeq n : ℝ) + (j : ℝ) / (scaleSeq n : ℝ))
    ((scaleSeq n : ℝ) + ((j : ℝ) + 1) / (scaleSeq n : ℝ))

private lemma subgridInterval_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin (scaleSeq n ^ 2))) (subgridInterval n) := by
  intro j₁ _ j₂ _ hne
  have hM_pos : (0 : ℝ) < (scaleSeq n : ℝ) := by
    exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [subgridInterval, Set.mem_Ico] at hx₁ hx₂
  have hlt_or_gt : (j₁ : ℕ) < (j₂ : ℕ) ∨ (j₂ : ℕ) < (j₁ : ℕ) :=
    Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  rcases hlt_or_gt with h12 | h21
  · have hle : ((j₁ : ℕ) + 1 : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast h12
    have hdiv : (((j₁ : ℕ) + 1 : ℝ)) / (scaleSeq n : ℝ) ≤ (j₂ : ℝ) / (scaleSeq n : ℝ) :=
      div_le_div_of_nonneg_right hle hM_pos.le
    linarith
  · have hle : ((j₂ : ℕ) + 1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast h21
    have hdiv : (((j₂ : ℕ) + 1 : ℝ)) / (scaleSeq n : ℝ) ≤ (j₁ : ℝ) / (scaleSeq n : ℝ) :=
      div_le_div_of_nonneg_right hle hM_pos.le
    linarith

private lemma card_validSubgridIndices_ge (n : ℕ) :
    scaleSeq n ^ 2 / 32 ≤ (validSubgridIndices n).card := by
  set K : ℕ := scaleSeq n ^ 2 / 32
  have hK32 : 32 * K = scaleSeq n ^ 2 := Nat.mul_div_cancel' (thirtyTwo_dvd_scaleSeq_sq n)
  have hM32 : 32 ≤ scaleSeq n := thirtyTwo_le_scaleSeq n
  have hK_pos : 1 ≤ K := by nlinarith
  set j' : ℕ := (mkPeakIndex n : ℕ)
  have hj'_lt : j' < scaleSeq n ^ 2 := (mkPeakIndex n).2
  by_cases hj'K : K ≤ j'
  · let f : Fin K → Fin (scaleSeq n ^ 2) := fun t ↦
      ⟨j' - K + 1 + t.1, by have ht : t.1 < K := t.2; omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have : j' - K + 1 + a.1 = j' - K + 1 + b.1 := Fin.mk.inj hab
      exact Fin.ext (by omega)
    have hf_mem : ∀ t : Fin K, f t ∈ validSubgridIndices n := fun t ↦ by
      have ht : t.1 < K := t.2
      rw [validSubgridIndices, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change Int.natAbs (((j' - K + 1 + t.1 : ℕ) : ℤ) - (j' : ℤ)) ≤ K - 1
      omega
    calc K = (Finset.univ : Finset (Fin K)).card := by simp
      _ = ((Finset.univ : Finset (Fin K)).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (validSubgridIndices n).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ ↦ hf_mem t)
  · let f : Fin K → Fin (scaleSeq n ^ 2) := fun t ↦
      ⟨t.1, by have ht : t.1 < K := t.2; omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ Fin.ext (Fin.mk.inj hab)
    have hf_mem : ∀ t : Fin K, f t ∈ validSubgridIndices n := fun t ↦ by
      have ht : t.1 < K := t.2
      rw [validSubgridIndices, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change Int.natAbs ((t.1 : ℤ) - (j' : ℤ)) ≤ K - 1
      omega
    calc K = (Finset.univ : Finset (Fin K)).card := by simp
      _ = ((Finset.univ : Finset (Fin K)).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (validSubgridIndices n).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ ↦ hf_mem t)

private lemma subgridInterval_subset_window (n : ℕ) {j : Fin (scaleSeq n ^ 2)}
    (hj : j ∈ validSubgridIndices n) :
    subgridInterval n j ⊆
      Set.Ioo
        ((scaleSeq n : ℝ) + ((mkPeakIndex n : ℕ) : ℝ) / (scaleSeq n : ℝ) -
          (scaleSeq n : ℝ) / 32)
        ((scaleSeq n : ℝ) + ((mkPeakIndex n : ℕ) : ℝ) / (scaleSeq n : ℝ) +
          (scaleSeq n : ℝ) / 32) := by
  rw [validSubgridIndices, Finset.mem_filter] at hj
  set K : ℕ := scaleSeq n ^ 2 / 32
  have hK32 : 32 * K = scaleSeq n ^ 2 := Nat.mul_div_cancel' (thirtyTwo_dvd_scaleSeq_sq n)
  have hM32 : 32 ≤ scaleSeq n := thirtyTwo_le_scaleSeq n
  have hK_pos : 1 ≤ K := by nlinarith
  have hM_pos : (0 : ℝ) < (scaleSeq n : ℝ) := by exact_mod_cast (by linarith)
  have habs_nat : Int.natAbs ((j : ℤ) - ((mkPeakIndex n : ℕ) : ℤ)) ≤ K - 1 := hj.2
  have hlo_int : ((mkPeakIndex n : ℕ) : ℤ) + 1 ≤ (j : ℤ) + (K : ℤ) := by omega
  have hhi_int : (j : ℤ) + 1 ≤ ((mkPeakIndex n : ℕ) : ℤ) + (K : ℤ) := by omega
  have hK_real : (K : ℝ) = (scaleSeq n : ℝ) ^ 2 / 32 := by
    have h32K : (32 : ℝ) * (K : ℝ) = (scaleSeq n : ℝ) ^ 2 := by exact_mod_cast hK32
    linarith
  have hlo_r : (((mkPeakIndex n : ℕ) : ℝ) + 1) ≤ (j : ℝ) + (K : ℝ) := by exact_mod_cast hlo_int
  have hhi_r : (j : ℝ) + 1 ≤ (((mkPeakIndex n : ℕ) : ℝ) + (K : ℝ)) := by exact_mod_cast hhi_int
  intro x hx
  rw [subgridInterval, Set.mem_Ico] at hx
  rw [Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · have hdiv : (((mkPeakIndex n : ℕ) : ℝ) - (K : ℝ)) / (scaleSeq n : ℝ) <
        (j : ℝ) / (scaleSeq n : ℝ) := by
      rw [div_lt_div_iff₀ hM_pos hM_pos]
      nlinarith
    have hKdiv : (K : ℝ) / (scaleSeq n : ℝ) = (scaleSeq n : ℝ) / 32 := by
      rw [hK_real]; field_simp
    linarith [sub_div (((mkPeakIndex n : ℕ) : ℝ)) (K : ℝ) (scaleSeq n : ℝ)]
  · have hdiv : ((j : ℝ) + 1) / (scaleSeq n : ℝ) ≤
        (((mkPeakIndex n : ℕ) : ℝ) + (K : ℝ)) / (scaleSeq n : ℝ) := by
      rw [div_le_div_iff₀ hM_pos hM_pos]
      nlinarith
    have hKdiv : (K : ℝ) / (scaleSeq n : ℝ) = (scaleSeq n : ℝ) / 32 := by
      rw [hK_real]; field_simp
    have hlt_one : (0 : ℝ) < 1 / (scaleSeq n : ℝ) := by positivity
    linarith [add_div (((mkPeakIndex n : ℕ) : ℝ)) (K : ℝ) (scaleSeq n : ℝ)]

private lemma card_badSubgridIndices_le (p n : ℕ) (a : ℝ)
    [DecidablePred fun j : Fin (scaleSeq n ^ 2) ↦
      ∃ m : ℤ, (m : ℝ) / (scaleSeq p : ℝ) + a ∈ subgridInterval n j] :
    ((validSubgridIndices n).filter fun j : Fin (scaleSeq n ^ 2) ↦
      ∃ m : ℤ, (m : ℝ) / (scaleSeq p : ℝ) + a ∈ subgridInterval n j).card ≤
      scaleSeq p * scaleSeq n / 16 := by
  let S := (validSubgridIndices n).filter fun j : Fin (scaleSeq n ^ 2) ↦
    ∃ m : ℤ, (m : ℝ) / (scaleSeq p : ℝ) + a ∈ subgridInterval n j
  have hMp_pos : (0 : ℝ) < (scaleSeq p : ℝ) := by
    exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq p])
  have hMn_pos : (0 : ℝ) < (scaleSeq n : ℝ) := by
    exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
  set L : ℝ :=
    (scaleSeq n : ℝ) + ((mkPeakIndex n : ℕ) : ℝ) / (scaleSeq n : ℝ) - (scaleSeq n : ℝ) / 32
  set N : ℕ := scaleSeq p * scaleSeq n / 16
  have hN16 : 16 * N = scaleSeq p * scaleSeq n :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (sixteen_dvd_scaleSeq n) _)
  have hN_real : (N : ℝ) = (scaleSeq p : ℝ) * ((scaleSeq n : ℝ) / 16) := by
    have h16N : (16 : ℝ) * (N : ℝ) = (scaleSeq p : ℝ) * (scaleSeq n : ℝ) := by exact_mod_cast hN16
    linarith
  let m₀ : ℤ := ⌊(scaleSeq p : ℝ) * (L - a)⌋ + 1
  have hm₀_eq : (m₀ : ℝ) = (⌊(scaleSeq p : ℝ) * (L - a)⌋ : ℝ) + 1 := by
    dsimp only [m₀]; push_cast; rfl
  have hm_bounds : ∀ (j : Fin (scaleSeq n ^ 2)), j ∈ S →
      ∃ m : ℤ, (m : ℝ) / (scaleSeq p : ℝ) + a ∈ subgridInterval n j ∧
        m₀ ≤ m ∧ m < m₀ + (N : ℤ) := by
    intro j hj
    dsimp only [S] at hj
    rw [Finset.mem_filter] at hj
    obtain ⟨m, hm⟩ := hj.2
    refine ⟨m, hm, ?_, ?_⟩
    · have hx := subgridInterval_subset_window n hj.1 hm
      rw [Set.mem_Ioo] at hx
      have hsub : L - a < (m : ℝ) / (scaleSeq p : ℝ) := by
        dsimp only [L] at hx ⊢
        linarith [hx.1]
      rw [lt_div_iff₀ hMp_pos] at hsub
      have hfloor : ⌊(scaleSeq p : ℝ) * (L - a)⌋ < m := Int.floor_lt.mpr (by linarith)
      omega
    · have hx := subgridInterval_subset_window n hj.1 hm
      rw [Set.mem_Ioo] at hx
      have hsub : (m : ℝ) / (scaleSeq p : ℝ) < L + (scaleSeq n : ℝ) / 16 - a := by
        dsimp only [L] at hx ⊢
        linarith [hx.2]
      have hlt2 : (m : ℝ) < (scaleSeq p : ℝ) * (L - a) + (N : ℝ) := by
        have hmul := (div_lt_iff₀ hMp_pos).mp hsub
        rw [hN_real]
        linarith
      have hlt_floor : (scaleSeq p : ℝ) * (L - a) < (⌊(scaleSeq p : ℝ) * (L - a)⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hlt3 : (m : ℝ) < (m₀ : ℝ) + (N : ℝ) := by rw [hm₀_eq]; linarith
      have hlt4 : (m : ℝ) < ((m₀ + (N : ℤ) : ℤ) : ℝ) := by
        push_cast; exact hlt3
      exact Int.cast_lt.mp hlt4
  let witness : Fin (scaleSeq n ^ 2) → ℕ := fun j ↦
    if hj : j ∈ S then ((hm_bounds j hj).choose - m₀).toNat else 0
  have hw_mem : ∀ j ∈ S, witness j ∈ Finset.range N := fun j hj ↦ by
    dsimp only [witness]
    split_ifs
    rw [Finset.mem_range]
    obtain ⟨_, hge, hlt⟩ := (hm_bounds j hj).choose_spec
    omega
  have hw_inj : Set.InjOn witness (S : Set (Fin (scaleSeq n ^ 2))) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only [witness] at heq
    split_ifs at heq with h1 h2
    · obtain ⟨hm₁, hge₁, _⟩ := (hm_bounds j₁ hj₁).choose_spec
      obtain ⟨hm₂, hge₂, _⟩ := (hm_bounds j₂ hj₂).choose_spec
      have hm_eq : (hm_bounds j₁ hj₁).choose = (hm_bounds j₂ hj₂).choose := by omega
      rw [hm_eq] at hm₁
      exact (subgridInterval_pairwiseDisjoint n).eq (Finset.mem_univ j₁) (Finset.mem_univ j₂)
        (Set.not_disjoint_iff.mpr ⟨_, hm₁, hm₂⟩)
    · exact absurd (Finset.mem_coe.mp hj₂) h2
    · exact absurd (Finset.mem_coe.mp hj₁) h1
    · exact absurd (Finset.mem_coe.mp hj₁) h1
  calc S.card = (S.image witness).card := (Finset.card_image_of_injOn hw_inj).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card (Finset.image_subset_iff.mpr hw_mem)
    _ = N := Finset.card_range N

private lemma exists_goodSubgridIndex (n : ℕ) (h_prev : ∀ p < n, ℝ) :
    ∃ j'' : Fin (scaleSeq n ^ 2), j'' ∈ validSubgridIndices n ∧
      ∀ (p : ℕ) (hp : p < n) (m : ℤ),
        (m : ℝ) / (scaleSeq p : ℝ) + h_prev p hp ∉ subgridInterval n j'' ∧
        (m : ℝ) / (scaleSeq p : ℝ) + (h_prev p hp + tauSeq p) ∉ subgridInterval n j'' := by
  classical
  let bad₀ : ℕ → Finset (Fin (scaleSeq n ^ 2)) := fun p ↦
    if hp : p < n then
      (validSubgridIndices n).filter fun j ↦
        ∃ m : ℤ, (m : ℝ) / (scaleSeq p : ℝ) + h_prev p hp ∈ subgridInterval n j
    else ∅
  let bad₁ : ℕ → Finset (Fin (scaleSeq n ^ 2)) := fun p ↦
    if hp : p < n then
      (validSubgridIndices n).filter fun j ↦
        ∃ m : ℤ, (m : ℝ) / (scaleSeq p : ℝ) + (h_prev p hp + tauSeq p) ∈ subgridInterval n j
    else ∅
  let badAll : Finset (Fin (scaleSeq n ^ 2)) :=
    (Finset.range n).biUnion fun p ↦ bad₀ p ∪ bad₁ p
  have hbad_lt : badAll.card < (validSubgridIndices n).card := by
    have hsum_le : badAll.card ≤ ∑ p ∈ Finset.range n, (scaleSeq p * scaleSeq n / 8) := by
      calc badAll.card
          ≤ ∑ p ∈ Finset.range n, (bad₀ p ∪ bad₁ p).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Finset.range n, ((bad₀ p).card + (bad₁ p).card) :=
            Finset.sum_le_sum fun p _ ↦ Finset.card_union_le _ _
        _ ≤ ∑ p ∈ Finset.range n, (scaleSeq p * scaleSeq n / 8) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpn : p < n := Finset.mem_range.mp hp
            dsimp only [bad₀, bad₁]
            split_ifs
            have hc₀ := card_badSubgridIndices_le p n (h_prev p hpn)
            have hc₁ := card_badSubgridIndices_le p n (h_prev p hpn + tauSeq p)
            have hdvd : 16 ∣ scaleSeq p * scaleSeq n :=
              dvd_mul_of_dvd_right (sixteen_dvd_scaleSeq n) _
            omega
    have hmul31 :
        31 * ∑ p ∈ Finset.range n, (scaleSeq p * scaleSeq n / 8) < scaleSeq n ^ 2 / 8 := by
      have hdvd8 : ∀ p : ℕ, 8 ∣ scaleSeq p * scaleSeq n := fun p ↦
        dvd_trans (by norm_num : 8 ∣ 16) (dvd_mul_of_dvd_right (sixteen_dvd_scaleSeq n) _)
      have h8sum :
          8 * ∑ p ∈ Finset.range n, (scaleSeq p * scaleSeq n / 8) =
            (∑ p ∈ Finset.range n, scaleSeq p) * scaleSeq n := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        exact Nat.mul_div_cancel' (hdvd8 p)
      have h8sq : 8 * (scaleSeq n ^ 2 / 8) = scaleSeq n ^ 2 :=
        Nat.mul_div_cancel' (dvd_trans (by norm_num : 8 ∣ 32) (thirtyTwo_dvd_scaleSeq_sq n))
      have h31 := thirtyOne_mul_sum_scaleSeq_lt n
      have hM_pos : 1 ≤ scaleSeq n := by linarith [thirtyTwo_le_scaleSeq n]
      have hmul_pos : 31 * (∑ p ∈ Finset.range n, scaleSeq p) * scaleSeq n < scaleSeq n ^ 2 := by
        rw [sq]
        exact Nat.mul_lt_mul_of_pos_right h31 hM_pos
      have h8_31 :
          8 * (31 * ∑ p ∈ Finset.range n, (scaleSeq p * scaleSeq n / 8)) <
            8 * (scaleSeq n ^ 2 / 8) := by
        calc 8 * (31 * ∑ p ∈ Finset.range n, (scaleSeq p * scaleSeq n / 8))
            = 31 * (8 * ∑ p ∈ Finset.range n, (scaleSeq p * scaleSeq n / 8)) := by ring
          _ = 31 * (∑ p ∈ Finset.range n, scaleSeq p) * scaleSeq n := by rw [h8sum]; ring
          _ < scaleSeq n ^ 2 := hmul_pos
          _ = 8 * (scaleSeq n ^ 2 / 8) := h8sq.symm
      omega
    have hdiv32 : 4 * (scaleSeq n ^ 2 / 32) = scaleSeq n ^ 2 / 8 := by
      have h32 : 32 * (scaleSeq n ^ 2 / 32) = scaleSeq n ^ 2 :=
        Nat.mul_div_cancel' (thirtyTwo_dvd_scaleSeq_sq n)
      have h8 : 8 * (scaleSeq n ^ 2 / 8) = scaleSeq n ^ 2 :=
        Nat.mul_div_cancel' (dvd_trans (by norm_num : 8 ∣ 32) (thirtyTwo_dvd_scaleSeq_sq n))
      omega
    have hcard_valid := card_validSubgridIndices_ge n
    omega
  obtain ⟨j'', hj''_valid, hj''_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨j'', hj''_valid, fun p hp m ↦ ⟨fun hm₀ ↦ hj''_not_bad ?_, fun hm₁ ↦ hj''_not_bad ?_⟩⟩
  · refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_range.mpr hp, Finset.mem_union_left _ ?_⟩
    dsimp only [bad₀]
    split_ifs
    rw [Finset.mem_filter]
    exact ⟨hj''_valid, m, hm₀⟩
  · refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_range.mpr hp, Finset.mem_union_right _ ?_⟩
    dsimp only [bad₁]
    split_ifs
    rw [Finset.mem_filter]
    exact ⟨hj''_valid, m, hm₁⟩

private def shiftFromIndex (n : ℕ) (j : Fin (scaleSeq n ^ 2)) : ℝ :=
  ((j : ℕ) : ℝ) / (scaleSeq n : ℝ) - ((mkPeakIndex n : ℕ) : ℝ) / (scaleSeq n : ℝ) +
    1 / (2 * (scaleSeq n : ℝ))

private def selectedGridAux : ∀ n : ℕ, Fin (scaleSeq n ^ 2) :=
  Nat.lt_wfRel.wf.fix fun n rec_fn ↦
    (exists_goodSubgridIndex n fun p hp ↦ shiftFromIndex p (rec_fn p hp)).choose

private lemma selectedGridAux_eq (n : ℕ) :
    selectedGridAux n =
      (exists_goodSubgridIndex n fun p _ ↦ shiftFromIndex p (selectedGridAux p)).choose :=
  WellFounded.fix_eq _ _ n

/-- Inductively selected subgrid index `j''_n ∈ Fin (M_n^2)` (`main.tex` line 301). -/
def selectedGridIndex (n : ℕ) : Fin (scaleSeq n ^ 2) :=
  selectedGridAux n

/-- Shift parameter `h_n = j''_n / M_n - j'_n / M_n + 1 / (2 M_n)` (`main.tex` line 311). -/
def shiftSeq (n : ℕ) : ℝ :=
  shiftFromIndex n (selectedGridIndex n)

/-- Dipole base point `λ_n = M_n + j''_n / M_n + 1 / (2 M_n)` (`main.tex` line 316). -/
def centerSeq (n : ℕ) : ℝ :=
  (scaleSeq n : ℝ) + ((selectedGridIndex n : ℕ) : ℝ) / (scaleSeq n : ℝ) +
    1 / (2 * (scaleSeq n : ℝ))

private lemma selectedGridIndex_spec (n : ℕ) :
    selectedGridIndex n ∈ validSubgridIndices n ∧
      ∀ (p : ℕ) (_ : p < n) (m : ℤ),
        (m : ℝ) / (scaleSeq p : ℝ) + shiftSeq p ∉ subgridInterval n (selectedGridIndex n) ∧
        (m : ℝ) / (scaleSeq p : ℝ) + (shiftSeq p + tauSeq p) ∉
          subgridInterval n (selectedGridIndex n) := by
  have h := (exists_goodSubgridIndex n fun p _ ↦ shiftFromIndex p (selectedGridAux p)).choose_spec
  simpa only [selectedGridIndex, shiftSeq, ← selectedGridAux_eq n] using h

/-- Shift bound `|h_n| < M_n / 32` (`main.tex` line 313). -/
theorem shiftSeq_abs_lt (n : ℕ) : |shiftSeq n| < (scaleSeq n : ℝ) / 32 := by
  have hj := (selectedGridIndex_spec n).1
  rw [validSubgridIndices, Finset.mem_filter] at hj
  set M : ℕ := scaleSeq n
  set K : ℕ := M ^ 2 / 32
  have hK32 : 32 * K = M ^ 2 := Nat.mul_div_cancel' (thirtyTwo_dvd_scaleSeq_sq n)
  have hM32 : 32 ≤ M := thirtyTwo_le_scaleSeq n
  have hK_pos : 1 ≤ K := by nlinarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by linarith)
  have habs_nat : Int.natAbs (((selectedGridIndex n : ℕ) : ℤ) - ((mkPeakIndex n : ℕ) : ℤ)) ≤
      K - 1 := hj.2
  have hdiff_r : |((selectedGridIndex n : ℕ) : ℝ) - ((mkPeakIndex n : ℕ) : ℝ)| ≤ (K : ℝ) - 1 := by
    have h1 : (Int.natAbs (((selectedGridIndex n : ℕ) : ℤ) - ((mkPeakIndex n : ℕ) : ℤ)) : ℝ) ≤
        ((K - 1 : ℕ) : ℝ) := by exact_mod_cast habs_nat
    rw [Nat.cast_sub hK_pos, Nat.cast_one] at h1
    simpa using h1
  have hK_real : (K : ℝ) = (M : ℝ) ^ 2 / 32 := by
    have h32K : (32 : ℝ) * (K : ℝ) = (M : ℝ) ^ 2 := by exact_mod_cast hK32
    linarith
  have hdiv_le :
      |((selectedGridIndex n : ℕ) : ℝ) / (M : ℝ) - ((mkPeakIndex n : ℕ) : ℝ) / (M : ℝ)| ≤
        (M : ℝ) / 32 - 1 / (M : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos, sub_mul,
      div_mul_cancel₀ _ hM_pos.ne']
    have hKM : ((K : ℝ) - 1) ≤ (M : ℝ) / 32 * (M : ℝ) - 1 := by
      rw [hK_real]; ring_nf; linarith
    exact hdiff_r.trans hKM
  calc |shiftSeq n|
      ≤ |((selectedGridIndex n : ℕ) : ℝ) / (M : ℝ) - ((mkPeakIndex n : ℕ) : ℝ) / (M : ℝ)| +
          |1 / (2 * (M : ℝ))| := abs_add_le _ _
    _ = |((selectedGridIndex n : ℕ) : ℝ) / (M : ℝ) - ((mkPeakIndex n : ℕ) : ℝ) / (M : ℝ)| +
          1 / (2 * (M : ℝ)) := by rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (M : ℝ)))]
    _ ≤ ((M : ℝ) / 32 - 1 / (M : ℝ)) + 1 / (2 * (M : ℝ)) := add_le_add hdiv_le le_rfl
    _ < (M : ℝ) / 32 := by
        have : 1 / (2 * (M : ℝ)) < 1 / (M : ℝ) :=
          div_lt_div_of_pos_left zero_lt_one hM_pos (by linarith)
        linarith

/-- Combined shift bound `|h_n + τ_n| < M_n / 16` (`main.tex` line 262). -/
theorem shiftSeq_add_tauSeq_abs_lt (n : ℕ) : |shiftSeq n + tauSeq n| < (scaleSeq n : ℝ) / 16 := by
  have hM : (32 : ℝ) ≤ (scaleSeq n : ℝ) := by exact_mod_cast thirtyTwo_le_scaleSeq n
  calc |shiftSeq n + tauSeq n|
      ≤ |shiftSeq n| + |tauSeq n| := abs_add_le _ _
    _ < (scaleSeq n : ℝ) / 32 + 1 := add_lt_add (shiftSeq_abs_lt n)
        (by rw [abs_of_pos (tauSeq_pos n)]; exact tauSeq_lt_one n)
    _ ≤ (scaleSeq n : ℝ) / 16 := by linarith

/-- Lower bound `M_n ≤ λ_n` (`main.tex` line 265). -/
theorem scaleSeq_le_centerSeq (n : ℕ) : (scaleSeq n : ℝ) ≤ centerSeq n := by
  unfold centerSeq
  have hM_pos : (0 : ℝ) < (scaleSeq n : ℝ) := by
    exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
  have h1 : (0 : ℝ) ≤ ((selectedGridIndex n : ℕ) : ℝ) / (scaleSeq n : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ 1 / (2 * (scaleSeq n : ℝ)) := by positivity
  linarith

/-- Upper bound `λ_n < 2 M_n` (`main.tex` line 275). -/
theorem centerSeq_lt_two_mul_scaleSeq (n : ℕ) : centerSeq n < 2 * (scaleSeq n : ℝ) := by
  unfold centerSeq
  have hM_pos : (0 : ℝ) < (scaleSeq n : ℝ) := by
    exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
  have hj_le : ((selectedGridIndex n : ℕ) : ℝ) + 1 ≤ (scaleSeq n : ℝ) ^ 2 := by
    have : (selectedGridIndex n : ℕ) + 1 ≤ scaleSeq n ^ 2 := (selectedGridIndex n).2
    exact_mod_cast this
  have hdiv : (((selectedGridIndex n : ℕ) : ℝ) + 1) / (scaleSeq n : ℝ) ≤ (scaleSeq n : ℝ) := by
    rw [div_le_iff₀ hM_pos]
    nlinarith
  have hhalf : 1 / (2 * (scaleSeq n : ℝ)) < 1 / (scaleSeq n : ℝ) :=
    div_lt_div_of_pos_left zero_lt_one hM_pos (by linarith)
  linarith [add_div (((selectedGridIndex n : ℕ) : ℝ)) 1 (scaleSeq n : ℝ)]

/-- `λ_n → ∞` as `n → ∞`. -/
theorem centerSeq_tendsto_atTop : Tendsto centerSeq atTop atTop := by
  refine tendsto_atTop_mono scaleSeq_le_centerSeq ?_
  refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  have hpow : n ≤ 32 ^ (n + 1) := by
    have : n ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self).le.trans' (Nat.le_succ n)
    exact this.trans (Nat.pow_le_pow_left (by norm_num) _)
  exact_mod_cast hpow

/-- Growth condition `log τ_n / log λ_n → -∞` (`main.tex` lines 147, 320). -/
theorem log_tauSeq_div_log_centerSeq_tendsto_atBot :
    Tendsto (fun n : ℕ ↦ Real.log (tauSeq n) / Real.log (centerSeq n)) atTop atBot := by
  have hnum : Tendsto (fun n : ℕ ↦ -((n + 1 : ℕ) : ℝ)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_atBot_mono (fun n : ℕ ↦ ?_) (hnum.atBot_div_const (by norm_num : (0 : ℝ) < 6))
  have hM : (32 : ℝ) ≤ (scaleSeq n : ℝ) := by exact_mod_cast thirtyTwo_le_scaleSeq n
  have hlam_ge : (32 : ℝ) ≤ centerSeq n := hM.trans (scaleSeq_le_centerSeq n)
  have hlog_lam_pos : 0 < Real.log (centerSeq n) := Real.log_pos (by linarith)
  have hlog_lam_le : Real.log (centerSeq n) ≤ 6 * ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hlam_lt : centerSeq n ≤ (2 : ℝ) ^ (6 * (n + 1)) := by
      have hM_eq : (scaleSeq n : ℝ) = (2 : ℝ) ^ (5 * (n + 1)) := by
        dsimp only [scaleSeq]
        push_cast
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← pow_mul]
      calc centerSeq n ≤ 2 * (scaleSeq n : ℝ) := (centerSeq_lt_two_mul_scaleSeq n).le
        _ = (2 : ℝ) ^ (5 * (n + 1) + 1) := by rw [hM_eq, ← pow_succ']
        _ ≤ (2 : ℝ) ^ (6 * (n + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc Real.log (centerSeq n) ≤ Real.log ((2 : ℝ) ^ (6 * (n + 1))) :=
          Real.log_le_log (by linarith) hlam_lt
      _ = 6 * ((n + 1 : ℕ) : ℝ) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  have hlog_tau_le : Real.log (tauSeq n) ≤ -(((n + 1 : ℕ) : ℝ) ^ 2 * Real.log 2) := by
    have htau_le : tauSeq n ≤ ((2 : ℝ) ^ ((n + 1) ^ 2))⁻¹ := by
      unfold tauSeq
      rw [one_div]
      exact inv_anti₀ (by positivity)
        (by nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ ((n + 1) ^ 2) from one_le_pow₀ (by norm_num)])
    calc Real.log (tauSeq n) ≤ Real.log (((2 : ℝ) ^ ((n + 1) ^ 2))⁻¹) :=
          Real.log_le_log (tauSeq_pos n) htau_le
      _ = -(((n + 1 : ℕ) : ℝ) ^ 2 * Real.log 2) := by
          rw [Real.log_inv, Real.log_pow]; push_cast; ring
  rw [div_le_div_iff₀ hlog_lam_pos (by norm_num)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- Open dipole window `(λ_n - 1/(2λ_n), λ_n + 1/(2λ_n))` lies inside `I_{n, j''_n}`
(`main.tex` line 318). -/
theorem centerSeq_window_subset_subgridInterval (n : ℕ) :
    Set.Ioo (centerSeq n - 1 / (2 * centerSeq n)) (centerSeq n + 1 / (2 * centerSeq n)) ⊆
      subgridInterval n (selectedGridIndex n) := by
  have hM_le : (scaleSeq n : ℝ) ≤ centerSeq n := scaleSeq_le_centerSeq n
  have hM_pos : (0 : ℝ) < (scaleSeq n : ℝ) := by
    exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
  have hwin_le : 1 / (2 * centerSeq n) ≤ 1 / (2 * (scaleSeq n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  intro x hx
  rw [Set.mem_Ioo] at hx
  have hx_lo : centerSeq n - 1 / (2 * (scaleSeq n : ℝ)) < x := by linarith [hx.1]
  have hx_hi : x < centerSeq n + 1 / (2 * (scaleSeq n : ℝ)) := by linarith [hx.2]
  have hcenter : centerSeq n =
      (scaleSeq n : ℝ) + ((selectedGridIndex n : ℕ) : ℝ) / (scaleSeq n : ℝ) +
        1 / (2 * (scaleSeq n : ℝ)) := rfl
  rw [hcenter] at hx_lo hx_hi
  rw [subgridInterval, Set.mem_Ico]
  refine ⟨by linarith, ?_⟩
  have hhalf : 1 / (2 * (scaleSeq n : ℝ)) + 1 / (2 * (scaleSeq n : ℝ)) = 1 / (scaleSeq n : ℝ) := by
    ring
  have hadd :
      (scaleSeq n : ℝ) + ((selectedGridIndex n : ℕ) : ℝ) / (scaleSeq n : ℝ) +
        1 / (scaleSeq n : ℝ) =
      (scaleSeq n : ℝ) + (((selectedGridIndex n : ℕ) : ℝ) + 1) / (scaleSeq n : ℝ) := by
    rw [add_div]; ring
  linarith

private lemma distSupport_shifted_mkGrid_subset (p : ℕ) (a : ℝ) :
    TemperedDistribution.distSupport ((mkGrid p).translate a) ⊆
      {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (scaleSeq p : ℝ) + a} := by
  intro x hx
  simp only [TemperedDistribution.distSupport_def] at hx
  rw [TemperedDistribution.dsupport_translate] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : y ∈ TemperedDistribution.distSupport (mkGrid p) := by
    simpa only [TemperedDistribution.distSupport_def] using hy
  obtain ⟨m, rfl⟩ := (dsupport_mkGrid_subset p hy').1
  exact ⟨m, rfl⟩

private lemma dsupport_sub_subset (u v : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.distSupport (u - v) ⊆
      TemperedDistribution.distSupport u ∪ TemperedDistribution.distSupport v := by
  intro x hx
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  simp only [TemperedDistribution.distSupport_def, Distribution.notMem_dsupport_iff] at hnot
  obtain ⟨U, huU, hUo, hxU⟩ := hnot.1
  obtain ⟨V, hvV, hVo, hxV⟩ := hnot.2
  have hx_not : x ∉ TemperedDistribution.distSupport (u - v) := by
    simp only [TemperedDistribution.distSupport_def, Distribution.notMem_dsupport_iff]
    refine ⟨U ∩ V, fun ψ hψ ↦ ?_, hUo.inter hVo, ⟨hxU, hxV⟩⟩
    rw [sub_apply, huU ψ (hψ.trans Set.inter_subset_left),
      hvV ψ (hψ.trans Set.inter_subset_right), sub_zero]
  exact hx_not hx

/-- Disjointness of `supp(σ_{M_p}^{h_p + τ_p} - σ_{M_p}^{h_p})` from
`(λ_n - 1/(2λ_n), λ_n + 1/(2λ_n))` for all `p ≠ n` (`main.tex` equation `\eqref{i1}`,
lines 270–272). -/
theorem disjoint_shifted_mkGrid_of_ne {p n : ℕ} (hpn : p ≠ n) :
    Disjoint
      (TemperedDistribution.distSupport
        ((mkGrid p).translate (shiftSeq p + tauSeq p) - (mkGrid p).translate (shiftSeq p)))
      (Set.Ioo (centerSeq n - 1 / (2 * centerSeq n)) (centerSeq n + 1 / (2 * centerSeq n))) := by
  rw [Set.disjoint_left]
  intro x hx_supp hx_win
  have hsub := dsupport_sub_subset
    ((mkGrid p).translate (shiftSeq p + tauSeq p)) ((mkGrid p).translate (shiftSeq p))
  rcases lt_or_gt_of_ne hpn with hlt | hgt
  · have hx_int := centerSeq_window_subset_subgridInterval n hx_win
    rcases hsub hx_supp with hx1 | hx0
    · obtain ⟨m, rfl⟩ := distSupport_shifted_mkGrid_subset p (shiftSeq p + tauSeq p) hx1
      exact ((selectedGridIndex_spec n).2 p hlt m).2 hx_int
    · obtain ⟨m, rfl⟩ := distSupport_shifted_mkGrid_subset p (shiftSeq p) hx0
      exact ((selectedGridIndex_spec n).2 p hlt m).1 hx_int
  · have hx_int := centerSeq_window_subset_subgridInterval n hx_win
    rw [subgridInterval, Set.mem_Ico] at hx_int
    have hM_pos : (0 : ℝ) < (scaleSeq n : ℝ) := by
      exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
    have hj_le : ((selectedGridIndex n : ℕ) : ℝ) + 1 ≤ (scaleSeq n : ℝ) ^ 2 := by
      have : (selectedGridIndex n : ℕ) + 1 ≤ scaleSeq n ^ 2 := (selectedGridIndex n).2
      exact_mod_cast this
    have hx_upper : x < 2 * (scaleSeq n : ℝ) := by
      have hdiv : (((selectedGridIndex n : ℕ) : ℝ) + 1) / (scaleSeq n : ℝ) ≤ (scaleSeq n : ℝ) := by
        rw [div_le_iff₀ hM_pos]; nlinarith
      linarith
    have hx_lower : 0 ≤ x := by
      have : (0 : ℝ) ≤ ((selectedGridIndex n : ℕ) : ℝ) / (scaleSeq n : ℝ) := by positivity
      linarith
    have hgap_p : 2 * (scaleSeq n : ℝ) ≤ (scaleSeq p : ℝ) / 16 := by
      have h32 : (32 : ℝ) * (scaleSeq n : ℝ) ≤ (scaleSeq p : ℝ) := by
        exact_mod_cast thirtyTwo_mul_scaleSeq_le hgt
      linarith
    rcases hsub hx_supp with hx1 | hx0
    · simp only [TemperedDistribution.distSupport_def] at hx1
      rw [TemperedDistribution.dsupport_translate] at hx1
      obtain ⟨y, hy, rfl⟩ := hx1
      have hy' : y ∈ TemperedDistribution.distSupport (mkGrid p) := by
        simpa only [TemperedDistribution.distSupport_def] using hy
      have hy_gap := (dsupport_mkGrid_subset p hy').2
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy_gap
      have habs := shiftSeq_add_tauSeq_abs_lt p
      rw [abs_lt] at habs
      rcases hy_gap with hneg | hpos <;> linarith
    · simp only [TemperedDistribution.distSupport_def] at hx0
      rw [TemperedDistribution.dsupport_translate] at hx0
      obtain ⟨y, hy, rfl⟩ := hx0
      have hy' : y ∈ TemperedDistribution.distSupport (mkGrid p) := by
        simpa only [TemperedDistribution.distSupport_def] using hy
      have hy_gap := (dsupport_mkGrid_subset p hy').2
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy_gap
      have habs := shiftSeq_abs_lt p
      rw [abs_lt] at habs
      rcases hy_gap with hneg | hpos <;> linarith

/-- Local dipole restriction on `(λ_n - 1/(2λ_n), λ_n + 1/(2λ_n))` (`main.tex` equation `\eqref{i}`,
lines 266–268): `(σ_{M_n}^{h_n + τ_n} - σ_{M_n}^{h_n})(ψ) = ψ(λ_n + τ_n) - ψ(λ_n)` whenever
`tsupport ψ ⊆ (λ_n - 1/(2λ_n), λ_n + 1/(2λ_n))`. -/
theorem shifted_mkGrid_local_dipole (n : ℕ) (ψ : 𝓢(ℝ, ℂ))
    (hsupp : tsupport (ψ : ℝ → ℂ) ⊆
      Set.Ioo (centerSeq n - 1 / (2 * centerSeq n)) (centerSeq n + 1 / (2 * centerSeq n))) :
    ((mkGrid n).translate (shiftSeq n + tauSeq n) - (mkGrid n).translate (shiftSeq n)) ψ =
      ψ (centerSeq n + tauSeq n) - ψ (centerSeq n) := by
  set M : ℕ := scaleSeq n
  set j' : ℕ := (mkPeakIndex n : ℕ)
  set j'' : ℕ := (selectedGridIndex n : ℕ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
  have hlam_ge : (M : ℝ) ≤ centerSeq n := scaleSeq_le_centerSeq n
  have h_eval_shift :
      ∀ (a : ℝ), (∀ (k : ℤ) (j : Fin (scaleSeq n ^ 2)), ¬ (k = 1 ∧ j = mkPeakIndex n) →
        (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + a ∉
          Set.Ioo (centerSeq n - 1 / (2 * centerSeq n)) (centerSeq n + 1 / (2 * centerSeq n))) →
      ((mkGrid n).translate a) ψ =
        ψ ((M : ℝ) + (j' : ℝ) / (M : ℝ) + a) := by
    intro a hout
    rw [TemperedDistribution.translate_apply, mkGrid,
      SchwartzMap.periodGridTemperedDistribution_apply]
    simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    have htsum :
        (∑' k : ℤ, ∑ j : Fin (scaleSeq n ^ 2),
          mkCoeff n j * ψ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + a)) =
          ∑ j : Fin (scaleSeq n ^ 2),
            mkCoeff n j * ψ ((1 : ℤ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + a) := by
      refine tsum_eq_single (1 : ℤ) fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ (k = 1 ∧ j = mkPeakIndex n) := fun h ↦ hk h.1
      have h0 : ψ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + a) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hout k j hnot (hsupp hm)
      simp [h0]
    rw [htsum, Finset.sum_eq_single (mkPeakIndex n)]
    · simp [mkCoeff_peak, j']
    · intro j _ hj
      have hnot : ¬ ((1 : ℤ) = 1 ∧ j = mkPeakIndex n) := fun h ↦ hj h.2
      have h0 : ψ ((1 : ℤ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + a) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hout 1 j hnot (hsupp hm)
      simp only [Int.cast_one, one_mul] at h0
      simp [h0, M]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hgrid_sep : ∀ (k : ℤ) (j : Fin (scaleSeq n ^ 2)), ¬ (k = 1 ∧ j = mkPeakIndex n) →
      1 / (M : ℝ) ≤ |((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + shiftSeq n) - centerSeq n| := by
    intro k j hnot
    have hdiff_eq :
        ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + shiftSeq n) - centerSeq n =
          ((k * (M : ℤ) ^ 2 + (j : ℤ) - ((M : ℤ) ^ 2 + (j' : ℤ)) : ℤ) : ℝ) / (M : ℝ) := by
      unfold shiftSeq shiftFromIndex centerSeq
      dsimp only [M, j', j'']
      push_cast
      field_simp
      ring
    rw [hdiff_eq, abs_div, abs_of_pos hM_pos]
    refine div_le_div_of_nonneg_right ?_ hM_pos.le
    have hne_int : k * (M : ℤ) ^ 2 + (j : ℤ) - ((M : ℤ) ^ 2 + (j' : ℤ)) ≠ 0 := by
      intro heq
      have hM2_pos : (0 : ℤ) < (M : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hM_pos)
      have hk_eq : k = 1 := by
        have hj_lt : (j : ℤ) < (M : ℤ) ^ 2 := by exact_mod_cast j.2
        have hj'_lt : (j' : ℤ) < (M : ℤ) ^ 2 := by exact_mod_cast (mkPeakIndex n).2
        nlinarith
      subst hk_eq
      have hj_eq : (j : ℕ) = j' := by omega
      exact hnot ⟨rfl, Fin.ext hj_eq⟩
    have h1 : (1 : ℤ) ≤ |k * (M : ℤ) ^ 2 + (j : ℤ) - ((M : ℤ) ^ 2 + (j' : ℤ))| :=
      Int.one_le_abs hne_int
    exact_mod_cast h1
  have h1 : ((mkGrid n).translate (shiftSeq n + tauSeq n)) ψ = ψ (centerSeq n + tauSeq n) := by
    have hpt :
        (M : ℝ) + (j' : ℝ) / (M : ℝ) + (shiftSeq n + tauSeq n) = centerSeq n + tauSeq n := by
      unfold shiftSeq shiftFromIndex centerSeq
      dsimp only [M, j', j'']
      ring
    rw [← hpt]
    refine h_eval_shift (shiftSeq n + tauSeq n) fun k j hnot hin ↦ ?_
    rw [Set.mem_Ioo] at hin
    have hsep := hgrid_sep k j hnot
    have htau_pos := tauSeq_pos n
    have htau_lt := tauSeq_lt_quarter_inv_scaleSeq n
    have hwin_lt : 1 / (2 * centerSeq n) ≤ 1 / (2 * (M : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have habs_lt :
        |((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (shiftSeq n + tauSeq n)) - centerSeq n| <
          1 / (2 * (M : ℝ)) := by
      rw [abs_lt]; constructor <;> linarith
    have htri :
        |((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + shiftSeq n) - centerSeq n| ≤
          |((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (shiftSeq n + tauSeq n)) - centerSeq n| +
            tauSeq n := by
      have : ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + shiftSeq n) - centerSeq n =
          (((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + (shiftSeq n + tauSeq n)) - centerSeq n) -
            tauSeq n := by ring
      rw [this]
      calc |_ - tauSeq n| ≤ |_| + |tauSeq n| := abs_sub _ _
        _ = |_| + tauSeq n := by rw [abs_of_pos htau_pos]
    have h12_34 : 1 / (2 * (M : ℝ)) + 1 / (4 * (M : ℝ)) = 3 / (4 * (M : ℝ)) := by ring
    have h14 : 1 / (M : ℝ) = 3 / (4 * (M : ℝ)) + 1 / (4 * (M : ℝ)) := by ring
    linarith
  have h0 : ((mkGrid n).translate (shiftSeq n)) ψ = ψ (centerSeq n) := by
    have hpt : (M : ℝ) + (j' : ℝ) / (M : ℝ) + shiftSeq n = centerSeq n := by
      unfold shiftSeq shiftFromIndex centerSeq
      dsimp only [M, j', j'']
      ring
    rw [← hpt]
    refine h_eval_shift (shiftSeq n) fun k j hnot hin ↦ ?_
    rw [Set.mem_Ioo] at hin
    have hsep := hgrid_sep k j hnot
    have hwin_lt : 1 / (2 * centerSeq n) ≤ 1 / (2 * (M : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have habs_lt : |((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) + shiftSeq n) - centerSeq n| <
        1 / (2 * (M : ℝ)) := by
      rw [abs_lt]; constructor <;> linarith
    have h12 : 1 / (2 * (M : ℝ)) < 1 / (M : ℝ) :=
      div_lt_div_of_pos_left zero_lt_one hM_pos (by linarith)
    linarith
  rw [sub_apply, h1, h0]

end

end

end Papers.arxiv_2401_01121
