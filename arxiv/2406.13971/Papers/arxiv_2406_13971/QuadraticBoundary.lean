module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Liu, "Complex fractal trainability
   boundary can arise from trivial non-convexity", arXiv:2406.13971 (v1),
   https://arxiv.org/abs/2406.13971v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13971.Dynamics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Basic

/-!
# Exact Trainability Boundary for the Unperturbed Quadratic Loss

Closed-form gradient descent dynamics, stability threshold `0 ≤ s ≤ 1`, coarse-grained boundary
segment count `|B_N| = 1` on `[0, 3/2]`, and counterexample to the misstated boundary `s = 0`
for the unperturbed quadratic objective `f₀(x) = x²` in Yizhou Liu,
*Complex fractal trainability boundary can arise from trivial non-convexity*
(`arXiv:2406.13971v1`).

## Main declarations

- `Papers.arxiv_2406_13971.gdStep_quadLoss`, `gdIter_quadLoss`, `quadLoss_gdIter`: closed-form
  gradient descent step, iterate `x^(k) = (1 - 2s)^k x^(0)`, and loss along trajectories of `f₀`.
- `Papers.arxiv_2406_13971.tendsto_gdIter_quadLoss_zero_iff`, `isBoundedTraj_quadLoss_iff`,
  `tendsto_quadLoss_gdIter_atTop_of_not_mem_Icc`: exact convergence (`0 < s < 1`), boundedness
  (`0 ≤ s ≤ 1`), and divergence (`s ∉ [0, 1]`) characterization for `x₀ ≠ 0`.
- `Papers.arxiv_2406_13971.boundarySegmentCount_quadLoss_of_not_mem_grid`,
  `dyadic_gridPoint_ne_one`, `boundarySegmentCount_quadLoss_dyadic`: proof that `|B_N| = 1` on
  `[0, 3/2]` whenever grid points avoid `s = 1`, and in particular for all dyadic grids `N = 2^n`
  with `n ≥ 1`.
- `Papers.arxiv_2406_13971.quadLoss_bounded_at_zero`, `quadLoss_bounded_on_Icc_zero_one`,
  `quadLoss_unbounded_of_gt_one`: formal refutation of the caption statement at `main.tex:353`
  that the unique trainability boundary of `f₀` on `[0, 1.5]` is `s = 0`.

## Source correspondence

- Methods (`main.tex:174-178`): `gdStep_quadLoss`, `gdIter_quadLoss`,
  `tendsto_gdIter_quadLoss_zero_iff`, `isBoundedTraj_quadLoss_iff`.
- Methods & Figure S2 (`main.tex:170-172, 178, 353`):
  `boundarySegmentCount_quadLoss_of_not_mem_grid`, `dyadic_gridPoint_ne_one`,
  `boundarySegmentCount_quadLoss_dyadic`.

## Formalization Notes

- `main.tex:353` (`fig:SIsanity` caption): states that `f₀(x) = x²` has its unique trainability
  boundary on `[0, 1.5]` at `s = 0`, contradicting `main.tex:174-178` (`s = 1`).
  `quadLoss_bounded_at_zero`, `quadLoss_bounded_on_Icc_zero_one`, and
  `quadLoss_unbounded_of_gt_one` prove that trajectories remain bounded throughout `[0, 1]`
  (including `s = 0`) and diverge for `s > 1`.
-/

namespace Papers.arxiv_2406_13971

public section

section QuadraticDynamics

/-- One gradient descent step on `quadLoss` multiplies `x` by `1 - 2s`. -/
theorem gdStep_quadLoss (s x : ℝ) :
    gdStep quadLoss s x = (1 - 2 * s) * x := by
  rw [gdStep_real_apply, deriv_quadLoss]
  ring

/-- The `k`-th gradient descent iterate on `quadLoss` from `x₀` is `(1 - 2s)^k * x₀`. -/
theorem gdIter_quadLoss (s x₀ : ℝ) (k : ℕ) :
    gdIter quadLoss s x₀ k = (1 - 2 * s) ^ k * x₀ := by
  induction k with
  | zero =>
    rw [gdIter_zero, pow_zero, one_mul]
  | succ k ih =>
    rw [gdIter_succ, ih, gdStep_quadLoss, pow_succ']
    ring

/-- The quadratic loss at the `k`-th iterate is `(1 - 2s)^(2k) * x₀²`. -/
theorem quadLoss_gdIter (s x₀ : ℝ) (k : ℕ) :
    quadLoss (gdIter quadLoss s x₀ k) = (1 - 2 * s) ^ (2 * k) * x₀ ^ 2 := by
  rw [quadLoss_apply, gdIter_quadLoss, mul_pow, ← pow_mul, mul_comm k 2]

end QuadraticDynamics

section StabilityCharacterization

/-- Strict contraction condition `|1 - 2s| < 1` holds iff `0 < s ∧ s < 1`. -/
theorem abs_one_sub_two_mul_lt_one_iff (s : ℝ) :
    |1 - 2 * s| < 1 ↔ 0 < s ∧ s < 1 := by
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

/-- Non-expansion condition `|1 - 2s| ≤ 1` holds iff `0 ≤ s ∧ s ≤ 1`. -/
theorem abs_one_sub_two_mul_le_one_iff (s : ℝ) :
    |1 - 2 * s| ≤ 1 ↔ 0 ≤ s ∧ s ≤ 1 := by
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith

/-- For nonzero `x₀`, gradient descent on `quadLoss` converges to `0` iff `0 < s < 1`. -/
theorem tendsto_gdIter_quadLoss_zero_iff {s x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    Filter.Tendsto (gdIter quadLoss s x₀) Filter.atTop (nhds 0) ↔ 0 < s ∧ s < 1 := by
  constructor
  · intro h
    have hmul : Filter.Tendsto (fun k ↦ gdIter quadLoss s x₀ k * x₀⁻¹)
        Filter.atTop (nhds (0 * x₀⁻¹)) := h.mul_const x₀⁻¹
    have hpow : Filter.Tendsto (fun k ↦ (1 - 2 * s) ^ k) Filter.atTop (nhds 0) := by
      simpa [gdIter_quadLoss, mul_inv_cancel_right₀ hx₀] using hmul
    have habs : |1 - 2 * s| < 1 := by
      simpa [Real.norm_eq_abs] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hpow
    exact (abs_one_sub_two_mul_lt_one_iff s).mp habs
  · intro hs
    have habs : |1 - 2 * s| < 1 := (abs_one_sub_two_mul_lt_one_iff s).mpr hs
    have hpow : Filter.Tendsto (fun k ↦ (1 - 2 * s) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    have heq : gdIter quadLoss s x₀ = fun k ↦ (1 - 2 * s) ^ k * x₀ :=
      funext (gdIter_quadLoss s x₀)
    rw [heq]
    simpa using hpow.mul_const x₀

/-- For nonzero `x₀`, the trajectory on `quadLoss` is bounded iff `0 ≤ s ≤ 1`. -/
theorem isBoundedTraj_quadLoss_iff {s x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    IsBoundedTraj quadLoss s x₀ ↔ 0 ≤ s ∧ s ≤ 1 := by
  constructor
  · intro hb
    by_contra hs
    have hnotle : ¬(|1 - 2 * s| ≤ 1) := fun hle ↦ hs ((abs_one_sub_two_mul_le_one_iff s).mp hle)
    have hgt : 1 < |1 - 2 * s| := lt_of_not_ge hnotle
    have hpow : Filter.Tendsto (fun k ↦ |1 - 2 * s| ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt
    obtain ⟨M, hM⟩ := (isBoundedTraj_iff_exists_norm_le quadLoss s x₀).mp hb
    have hx₀pos : 0 < |x₀| := abs_pos.mpr hx₀
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hpow (M / |x₀| + 1))
    have h1 : M / |x₀| + 1 ≤ |1 - 2 * s| ^ K := hK K le_rfl
    have h2 : |1 - 2 * s| ^ K * |x₀| ≤ M := by
      simpa [gdIter_quadLoss, Real.norm_eq_abs, abs_mul, abs_pow] using hM K
    have h3 : |1 - 2 * s| ^ K ≤ M / |x₀| := (le_div_iff₀ hx₀pos).mpr h2
    linarith
  · intro hs
    have hle : |1 - 2 * s| ≤ 1 := (abs_one_sub_two_mul_le_one_iff s).mpr hs
    refine (isBoundedTraj_iff_exists_norm_le quadLoss s x₀).mpr ⟨|x₀|, fun k ↦ ?_⟩
    rw [gdIter_quadLoss, Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |1 - 2 * s| ^ k * |x₀| ≤ 1 ^ k * |x₀| := by
        gcongr
      _ = |x₀| := by simp

/-- For nonzero `x₀` and `s ∉ [0, 1]`, the quadratic loss along gradient descent diverges to
`+∞`. -/
theorem tendsto_quadLoss_gdIter_atTop_of_not_mem_Icc {s x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hs : ¬(0 ≤ s ∧ s ≤ 1)) :
    Filter.Tendsto (fun k ↦ quadLoss (gdIter quadLoss s x₀ k)) Filter.atTop Filter.atTop := by
  have hnotle : ¬(|1 - 2 * s| ≤ 1) := fun hle ↦ hs ((abs_one_sub_two_mul_le_one_iff s).mp hle)
  have hgt : 1 < |1 - 2 * s| := lt_of_not_ge hnotle
  have hsq : 1 < (1 - 2 * s) ^ 2 := by
    have h1 : 1 < |1 - 2 * s| ^ 2 := by nlinarith
    simpa [sq_abs] using h1
  have hpow : Filter.Tendsto (fun k ↦ ((1 - 2 * s) ^ 2) ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hsq
  have hx₂ : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hpow (B / x₀ ^ 2))
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  rw [quadLoss_gdIter, pow_mul]
  exact (div_le_iff₀ hx₂).mp (hK k hk)

end StabilityCharacterization

section CoarseGrainedBoundary

private theorem gridPoint_zero_three_halves_nonneg (N j : ℕ) :
    0 ≤ gridPoint 0 (3 / 2) N j := by
  simpa [gridPoint_zero] using gridPoint_mono (sMin := 0) (sMax := 3 / 2) (by norm_num) N
    (Nat.zero_le j)

/-- On `[0, 3/2]`, if no grid point equals `1`, then `quadLoss` has exactly `1` boundary segment
(`|B_N| = 1`) for every `N ≥ 1` and `x₀ ≠ 0`. -/
theorem boundarySegmentCount_quadLoss_of_not_mem_grid {x₀ : ℝ} (hx₀ : x₀ ≠ 0) {N : ℕ}
    (hN : 1 ≤ N) (hAvoid : ∀ j : ℕ, j ≤ N → gridPoint 0 (3 / 2) N j ≠ 1) :
    boundarySegmentCount (fun s ↦ ¬IsBoundedTraj quadLoss s x₀) 0 (3 / 2) N = 1 := by
  classical
  have hN0 : N ≠ 0 := by omega
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun j ↦ gridPoint 0 (3 / 2) N j ≤ 1)
  have h0S : 0 ∈ S := by
    simp [S]
  have hS : S.Nonempty := ⟨0, h0S⟩
  let m : ℕ := S.max' hS
  have hmS : m ∈ S := Finset.max'_mem S hS
  have hmLeN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmS).1)
  have hmLe1 : gridPoint 0 (3 / 2) N m ≤ 1 := (Finset.mem_filter.mp hmS).2
  have hmNeN : m ≠ N := by
    intro hEq
    rw [hEq, gridPoint_self 0 (3 / 2) hN0] at hmLe1
    norm_num at hmLe1
  have hmLtN : m < N := Nat.lt_of_le_of_ne hmLeN hmNeN
  have hm1Gt1 : 1 < gridPoint 0 (3 / 2) N (m + 1) := by
    by_contra hLe
    push Not at hLe
    have hm1S : m + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hLe⟩
    have : m + 1 ≤ m := Finset.le_max' S (m + 1) hm1S
    omega
  let j₀ : Fin N := ⟨m, hmLtN⟩
  have hSeg : boundarySegments (fun s ↦ ¬IsBoundedTraj quadLoss s x₀) 0 (3 / 2) N = {j₀} := by
    ext j
    rw [mem_boundarySegments_iff, Finset.mem_singleton]
    have hdiv (k : ℕ) : ¬IsBoundedTraj quadLoss (gridPoint 0 (3 / 2) N k) x₀ ↔
        1 < gridPoint 0 (3 / 2) N k := by
      rw [isBoundedTraj_quadLoss_iff hx₀]
      have h0 : 0 ≤ gridPoint 0 (3 / 2) N k := gridPoint_zero_three_halves_nonneg N k
      constructor
      · intro hnot
        by_contra hle
        exact hnot ⟨h0, not_lt.mp hle⟩
      · intro hgt hcc
        linarith [hcc.2]
    rw [hdiv j.1, hdiv (j.1 + 1)]
    constructor
    · intro hopp
      have hmono : gridPoint 0 (3 / 2) N j.1 ≤ gridPoint 0 (3 / 2) N (j.1 + 1) :=
        gridPoint_mono (by norm_num) N (Nat.le_succ j.1)
      have hjLe1 : gridPoint 0 (3 / 2) N j.1 ≤ 1 := by
        by_contra hgt
        push Not at hgt
        exact hopp ⟨fun _ ↦ lt_of_lt_of_le hgt hmono, fun _ ↦ hgt⟩
      have hj1Gt1 : 1 < gridPoint 0 (3 / 2) N (j.1 + 1) := by
        by_contra hle
        push Not at hle
        exact hopp ⟨fun hgt ↦ False.elim (not_lt.mpr hjLe1 hgt),
          fun hgt ↦ False.elim (not_lt.mpr hle hgt)⟩
      have hjm : j.1 ≤ m := by
        by_contra hgt
        have hstep : gridPoint 0 (3 / 2) N (m + 1) ≤ gridPoint 0 (3 / 2) N j.1 :=
          gridPoint_mono (by norm_num) N (by omega)
        linarith
      have hmj : m ≤ j.1 := by
        by_contra hgt
        have hstep : gridPoint 0 (3 / 2) N (j.1 + 1) ≤ gridPoint 0 (3 / 2) N m :=
          gridPoint_mono (by norm_num) N (by omega)
        linarith
      exact Fin.ext (by dsimp [j₀]; omega)
    · intro hjEq
      subst hjEq
      have hj₀Lt1 : gridPoint 0 (3 / 2) N j₀.1 < 1 :=
        lt_of_le_of_ne hmLe1 (hAvoid j₀.1 hmLeN)
      intro hiff
      linarith [hiff.mpr hm1Gt1]
  change (boundarySegments (fun s ↦ ¬IsBoundedTraj quadLoss s x₀) 0 (3 / 2) N).card = 1
  rw [hSeg, Finset.card_singleton]

/-- No dyadic grid point `j * ((3/2) / 2^n)` equals `1`. -/
theorem dyadic_gridPoint_ne_one {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    gridPoint 0 (3 / 2) (2 ^ n) j ≠ 1 := by
  intro hEq
  rw [gridPoint_apply] at hEq
  have h2le : (2 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn
  have hpow : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by linarith
  have hmul : (j : ℝ) * (3 / 2) = ((2 ^ n : ℕ) : ℝ) := by
    field_simp [hpow] at hEq
    linarith
  have hreal : ((3 * j : ℕ) : ℝ) = ((2 ^ (n + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hnat : 3 * j = 2 ^ (n + 1) := Nat.cast_injective hreal
  have hdvd3 : 3 ∣ 2 ^ (n + 1) := ⟨j, hnat.symm⟩
  have hdvd2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hdvd3
  omega

/-- For every dyadic refinement `N = 2^n` (`n ≥ 1`) and `x₀ ≠ 0`, `|B_{2^n}| = 1` on
`[0, 3/2]`. -/
theorem boundarySegmentCount_quadLoss_dyadic {x₀ : ℝ} (hx₀ : x₀ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    boundarySegmentCount (fun s ↦ ¬IsBoundedTraj quadLoss s x₀) 0 (3 / 2) (2 ^ n) = 1 :=
  boundarySegmentCount_quadLoss_of_not_mem_grid hx₀ (Nat.one_le_two_pow)
    (fun j _ ↦ dyadic_gridPoint_ne_one hn j)

end CoarseGrainedBoundary

section ErratumCounterexample

/-- At `s = 0`, every gradient descent trajectory on `quadLoss` is constant and bounded. -/
theorem quadLoss_bounded_at_zero (x₀ : ℝ) :
    IsBoundedTraj quadLoss 0 x₀ := by
  refine (isBoundedTraj_iff_exists_norm_le quadLoss 0 x₀).mpr ⟨|x₀|, fun k ↦ ?_⟩
  simp [gdIter_quadLoss, Real.norm_eq_abs]

/-- For every `s ∈ [0, 1]`, the gradient descent trajectory on `quadLoss` is bounded. -/
theorem quadLoss_bounded_on_Icc_zero_one (x₀ : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsBoundedTraj quadLoss s x₀ := by
  have hle : |1 - 2 * s| ≤ 1 := (abs_one_sub_two_mul_le_one_iff s).mpr ⟨hs0, hs1⟩
  refine (isBoundedTraj_iff_exists_norm_le quadLoss s x₀).mpr ⟨|x₀|, fun k ↦ ?_⟩
  rw [gdIter_quadLoss, Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |1 - 2 * s| ^ k * |x₀| ≤ 1 ^ k * |x₀| := by gcongr
    _ = |x₀| := by simp

/-- For every `s > 1` and `x₀ ≠ 0`, the gradient descent trajectory on `quadLoss` is unbounded. -/
theorem quadLoss_unbounded_of_gt_one {x₀ : ℝ} (hx₀ : x₀ ≠ 0) {s : ℝ} (hs : 1 < s) :
    ¬IsBoundedTraj quadLoss s x₀ := by
  rw [isBoundedTraj_quadLoss_iff hx₀]
  rintro ⟨_, hs1⟩
  linarith

end ErratumCounterexample

end

end Papers.arxiv_2406_13971
