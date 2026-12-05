module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Defs
import Papers.arxiv_2405_00606.EulerAllocation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Portfolio Changes, Commitment-Period Allocation, and Example 4

This module formalizes Section 6 (including Example 4) of Lars Holden, *Some properties of Euler
capital allocation* (`arXiv:2405.00606v1`):

1. **Marginal increments and commitment-period allocation**: For a subadditive, positively
   homogeneous risk functional differentiable at unit weights, each asset's marginal risk
   increment is bounded above by its Euler allocation, so summing marginal increments over all
   assets never exceeds total portfolio risk. For multi-period investment commitments, we define
   both continuous-time and discrete-time expected commitment-period Euler allocations and verify
   scenario/constant reductions.
2. **Example 4 (Two-year renewal portfolio)**: General two-year renewal RORAC operator
   (`twoYearExpectedRorac`) with expectation identity, exact rational verification of the Example 4
   two-year expected RORAC table under uniform renewal, and refutation of the decimal-point
   misprint `0.51` (actual value `0.05075`, rounded to `0.051`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_00606

section PortfolioChanges

variable {Ω : Type*}

private lemma leave_one_out_weighted_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ) (i : ι) :
    (fun ω ↦ ∑ j : ι, Function.update (fun _ : ι ↦ (1 : ℝ)) i 0 j * X j ω) =
      portfolio X - X i := by
  ext ω
  simp only [Pi.sub_apply, portfolio_apply]
  have hsplit : ∑ j : ι, X j ω = X i ω + ∑ j ∈ Finset.univ.erase i, X j ω := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hupd : ∑ j : ι, Function.update (fun _ : ι ↦ (1 : ℝ)) i 0 j * X j ω =
      ∑ j ∈ Finset.univ.erase i, X j ω := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Function.update_of_ne hne]
  linarith

private lemma directional_leave_one_out {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ} (hpos : IsPosHomogeneous V ρ)
    {X : ι → Ω → ℝ} (hport : portfolio X ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) (i : ι) :
    eulerAllocationDir ρ X (Function.update (fun _ : ι ↦ (1 : ℝ)) i 0) =
      ρ (portfolio X) - eulerAllocation ρ X i := by
  have hv : Function.update (fun _ : ι ↦ (1 : ℝ)) i 0 + Pi.single i (1 : ℝ) =
      (fun _ : ι ↦ (1 : ℝ)) := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  have hadd := eulerAllocationDir_add ρ X
    (Function.update (fun _ : ι ↦ (1 : ℝ)) i 0) (Pi.single i (1 : ℝ))
  rw [hv] at hadd
  have hmem : (fun ω ↦ ∑ j : ι, (1 : ℝ) * X j ω) ∈ V := by
    simpa [portfolio_def] using hport
  have hone : eulerAllocationDir ρ X (fun _ ↦ 1) = ρ (portfolio X) := by
    rw [eulerAllocationDir_apply, euler_homogeneous_identity hpos hmem hdiff, portfolioRisk_one]
  have hsingle : eulerAllocationDir ρ X (Pi.single i 1) = eulerAllocation ρ X i := by
    rw [eulerAllocationDir_apply, eulerAllocation_apply]
  linarith

/-- Marginal risk increment bound for an asset in a finite portfolio: if `ρ` is subadditive and
positively homogeneous on `V` and `portfolioRisk ρ X` is differentiable at unit weights, then the
marginal risk contribution `ρ (portfolio X) - ρ (portfolio X - X i)` does not exceed its Euler
allocation `eulerAllocation ρ X i`. -/
theorem marginal_increment_le_eulerAllocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hsub : IsSubadditive V ρ) (hpos : IsPosHomogeneous V ρ)
    {X : ι → Ω → ℝ} (hport : portfolio X ∈ V) (i : ι)
    (hZ : portfolio X - X i ∈ V)
    (hsmul : ∀ {h : ℝ}, 0 < h → h • (portfolio X - X i) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) :
    ρ (portfolio X) - ρ (portfolio X - X i) ≤ eulerAllocation ρ X i := by
  set v : ι → ℝ := Function.update (fun _ : ι ↦ (1 : ℝ)) i 0
  set Z : Ω → ℝ := portfolio X - X i
  set φ : ℝ → ℝ := fun h ↦ ρ (portfolio X + h • Z)
  have hZ_eq : (fun ω ↦ ∑ j : ι, v j * X j ω) = Z := leave_one_out_weighted_sum X i
  have hderiv : HasDerivAt φ (eulerAllocationDir ρ X v) 0 := by
    have hd := hasDerivAt_risk_add_smul_dir hdiff v
    rwa [hZ_eq] at hd
  have hslopes : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
      (nhdsWithin 0 (Ioi 0)) (nhds (eulerAllocationDir ρ X v)) := by
    have h1 : Tendsto (fun h : ℝ ↦ (φ h - φ 0) / h)
        (nhdsWithin 0 {0}ᶜ) (nhds (eulerAllocationDir ρ X v)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero
    exact h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0), (φ h - φ 0) / h ≤ ρ Z := by
    refine eventually_nhdsWithin_of_forall fun h hh ↦ ?_
    have hmem : 0 < h := hh
    have hle : φ h ≤ φ 0 + h * ρ Z := by
      have h1 : ρ (portfolio X + h • Z) ≤ ρ (portfolio X) + ρ (h • Z) :=
        (isSubadditive_iff.mp hsub) (portfolio X) hport (h • Z) (hsmul hmem)
      have h2 : ρ (h • Z) = h * ρ Z := (isPosHomogeneous_iff.mp hpos) Z hZ h hmem
      have h0 : φ 0 = ρ (portfolio X) := by simp [φ]
      linarith
    exact (div_le_iff₀ hmem).mpr (by linarith)
  have hdir_le : eulerAllocationDir ρ X v ≤ ρ Z := le_of_tendsto hslopes hev
  have hdir_eq : eulerAllocationDir ρ X v = ρ (portfolio X) - eulerAllocation ρ X i :=
    directional_leave_one_out hpos hport hdiff i
  linarith

/-- Sum of marginal risk increments never exceeds total portfolio risk: for a finite portfolio
`X : ι → Ω → ℝ`, if `ρ` is subadditive and positively homogeneous on `V` and `portfolioRisk ρ X` is
differentiable at unit weights, then `∑ i, (ρ (portfolio X) - ρ (portfolio X - X i)) ≤
ρ (portfolio X)`. -/
theorem sum_marginal_le_risk {ι : Type*} [Fintype ι]
    {V : Set (Ω → ℝ)} {ρ : (Ω → ℝ) → ℝ}
    (hsub : IsSubadditive V ρ) (hpos : IsPosHomogeneous V ρ)
    {X : ι → Ω → ℝ} (hport : portfolio X ∈ V)
    (hleave : ∀ i, portfolio X - X i ∈ V)
    (hsmul : ∀ i, ∀ {h : ℝ}, 0 < h → h • (portfolio X - X i) ∈ V)
    (hdiff : DifferentiableAt ℝ (portfolioRisk ρ X) (fun _ ↦ 1)) :
    ∑ i : ι, (ρ (portfolio X) - ρ (portfolio X - X i)) ≤ ρ (portfolio X) := by
  classical
  calc
    ∑ i : ι, (ρ (portfolio X) - ρ (portfolio X - X i))
      ≤ ∑ i : ι, eulerAllocation ρ X i :=
        Finset.sum_le_sum fun i _ ↦
          marginal_increment_le_eulerAllocation hsub hpos hport i (hleave i) (hsmul i) hdiff
    _ = ρ (portfolio X) := euler_full_allocation hpos hport hdiff

/-- Expected average Euler capital allocation over a continuous commitment period `[0, T]` for a
new investment `X_new` added to a time-varying portfolio `X_port` across random future portfolio
regimes distributed according to `Q : Measure S`. -/
noncomputable def commitmentPeriodAllocation {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (ρ : (Ω → ℝ) → ℝ) (X_port X_new : ℝ → S → Ω → ℝ) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s, eulerAllocation ρ ![X_port t s, X_new t s] 1 ∂Q

/-- Definitional equality for `commitmentPeriodAllocation`. -/
lemma commitmentPeriodAllocation_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (ρ : (Ω → ℝ) → ℝ) (X_port X_new : ℝ → S → Ω → ℝ) (T : ℝ) :
    commitmentPeriodAllocation Q ρ X_port X_new T =
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s, eulerAllocation ρ ![X_port t s, X_new t s] 1 ∂Q := by
  unfold commitmentPeriodAllocation; rfl

/-- Pointwise evaluation of `commitmentPeriodAllocation`. -/
@[simp] lemma commitmentPeriodAllocation_apply {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (ρ : (Ω → ℝ) → ℝ) (X_port X_new : ℝ → S → Ω → ℝ) (T : ℝ) :
    commitmentPeriodAllocation Q ρ X_port X_new T =
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ s, eulerAllocation ρ ![X_port t s, X_new t s] 1 ∂Q := by
  unfold commitmentPeriodAllocation; rfl

/-- Discrete-time expected average Euler capital allocation over `N` commitment periods and random
future portfolio regimes distributed according to `Q : Measure S`. -/
noncomputable def discreteCommitmentAllocation {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (ρ : (Ω → ℝ) → ℝ) (X_port X_new : ℕ → S → Ω → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ s, eulerAllocation ρ ![X_port t s, X_new t s] 1 ∂Q

/-- Definitional equality for `discreteCommitmentAllocation`. -/
lemma discreteCommitmentAllocation_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (ρ : (Ω → ℝ) → ℝ) (X_port X_new : ℕ → S → Ω → ℝ) (N : ℕ) :
    discreteCommitmentAllocation Q ρ X_port X_new N =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ s, eulerAllocation ρ ![X_port t s, X_new t s] 1 ∂Q := by
  unfold discreteCommitmentAllocation; rfl

/-- Pointwise evaluation of `discreteCommitmentAllocation`. -/
@[simp] lemma discreteCommitmentAllocation_apply {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (ρ : (Ω → ℝ) → ℝ) (X_port X_new : ℕ → S → Ω → ℝ) (N : ℕ) :
    discreteCommitmentAllocation Q ρ X_port X_new N =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ∫ s, eulerAllocation ρ ![X_port t s, X_new t s] 1 ∂Q := by
  unfold discreteCommitmentAllocation; rfl

/-- For a positive horizon `0 < T` and time-invariant scenario portfolios `(X₀ s, X₁ s)`, the
continuous commitment-period allocation reduces to the scenario expectation
`∫ s, eulerAllocation ρ ![X₀ s, X₁ s] 1 ∂Q`. -/
theorem commitmentPeriodAllocation_scenario_const {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (ρ : (Ω → ℝ) → ℝ) {X_port X_new : ℝ → S → Ω → ℝ}
    {X₀ X₁ : S → Ω → ℝ} {T : ℝ} (hT : 0 < T)
    (hport : ∀ t s, X_port t s = X₀ s) (hnew : ∀ t s, X_new t s = X₁ s) :
    commitmentPeriodAllocation Q ρ X_port X_new T =
      ∫ s, eulerAllocation ρ ![X₀ s, X₁ s] 1 ∂Q := by
  simp only [commitmentPeriodAllocation_apply, hport, hnew, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hT), one_mul]

/-- For a scenario probability measure `Q`, positive horizon `0 < T`, and constant portfolio `X₀`
and new investment `X₁` across times and scenarios, the continuous commitment-period allocation
reduces to the static Euler allocation `eulerAllocation ρ ![X₀, X₁] 1`. -/
theorem commitmentPeriodAllocation_const {S : Type*} [MeasurableSpace S] (Q : Measure S)
    [IsProbabilityMeasure Q] (ρ : (Ω → ℝ) → ℝ) {X_port X_new : ℝ → S → Ω → ℝ}
    {X₀ X₁ : Ω → ℝ} {T : ℝ} (hT : 0 < T)
    (hport : ∀ t s, X_port t s = X₀) (hnew : ∀ t s, X_new t s = X₁) :
    commitmentPeriodAllocation Q ρ X_port X_new T = eulerAllocation ρ ![X₀, X₁] 1 := by
  rw [commitmentPeriodAllocation_scenario_const Q ρ hT hport hnew, integral_const, probReal_univ,
    one_smul]

/-- For a positive discrete horizon `0 < N` and time-invariant scenario portfolios `(X₀ s, X₁ s)`,
the discrete commitment-period allocation reduces to `∫ s, eulerAllocation ρ ![X₀ s, X₁ s] 1 ∂Q`.
-/
theorem discreteCommitmentAllocation_scenario_const {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (ρ : (Ω → ℝ) → ℝ) {X_port X_new : ℕ → S → Ω → ℝ}
    {X₀ X₁ : S → Ω → ℝ} {N : ℕ} (hN : 0 < N)
    (hport : ∀ t s, X_port t s = X₀ s) (hnew : ∀ t s, X_new t s = X₁ s) :
    discreteCommitmentAllocation Q ρ X_port X_new N =
      ∫ s, eulerAllocation ρ ![X₀ s, X₁ s] 1 ∂Q := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  simp only [discreteCommitmentAllocation_apply, hport, hnew, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]

/-- For a scenario probability measure `Q`, positive discrete horizon `0 < N`, and constant
portfolio `X₀` and new investment `X₁` across times and scenarios, the discrete commitment-period
allocation reduces to the static Euler allocation `eulerAllocation ρ ![X₀, X₁] 1`. -/
theorem discreteCommitmentAllocation_const {S : Type*} [MeasurableSpace S] (Q : Measure S)
    [IsProbabilityMeasure Q] (ρ : (Ω → ℝ) → ℝ) {X_port X_new : ℕ → S → Ω → ℝ}
    {X₀ X₁ : Ω → ℝ} {N : ℕ} (hN : 0 < N)
    (hport : ∀ t s, X_port t s = X₀) (hnew : ∀ t s, X_new t s = X₁) :
    discreteCommitmentAllocation Q ρ X_port X_new N = eulerAllocation ρ ![X₀, X₁] 1 := by
  rw [discreteCommitmentAllocation_scenario_const Q ρ hN hport hnew, integral_const, probReal_univ,
    one_smul]

end PortfolioChanges

section RenewalPortfolioExample

/-- Expected average annual RORAC over a two-year commitment period for a single-year RORAC matrix
`r : Fin 2 → Fin 2 → ℝ`, when the companion asset has initial type `j` in year 1 and renews
uniformly across `{0, 1}` in year 2. -/
noncomputable def twoYearExpectedRorac (r : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (r i j + (1 / 2 : ℝ) * (r i 0 + r i 1))

/-- Definitional equality for `twoYearExpectedRorac`. -/
lemma twoYearExpectedRorac_def (r : Fin 2 → Fin 2 → ℝ) :
    twoYearExpectedRorac r =
      fun i j ↦ (1 / 2 : ℝ) * (r i j + (1 / 2 : ℝ) * (r i 0 + r i 1)) := by
  unfold twoYearExpectedRorac; rfl

/-- Pointwise evaluation of `twoYearExpectedRorac`. -/
@[simp] lemma twoYearExpectedRorac_apply (r : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    twoYearExpectedRorac r i j = (1 / 2 : ℝ) * (r i j + (1 / 2 : ℝ) * (r i 0 + r i 1)) := by
  unfold twoYearExpectedRorac; rfl

/-- Single-year RORAC matrix for a new investment of type `i` paired with an existing investment
of type `j` (`0` = asset type 1, `1` = asset type 2). -/
noncomputable def ex4OneYearRorac : Fin 2 → Fin 2 → ℝ :=
  ![![30 / 1000, 33 / 1000], ![71 / 1000, 44 / 1000]]

/-- Definitional equality for `ex4OneYearRorac`. -/
lemma ex4OneYearRorac_def :
    ex4OneYearRorac = ![![30 / 1000, 33 / 1000], ![71 / 1000, 44 / 1000]] := by
  unfold ex4OneYearRorac; rfl

/-- Pointwise evaluation of `ex4OneYearRorac`. -/
@[simp] lemma ex4OneYearRorac_apply (i j : Fin 2) :
    ex4OneYearRorac i j =
      (![![(30 : ℝ) / 1000, 33 / 1000], ![71 / 1000, 44 / 1000]] : Fin 2 → Fin 2 → ℝ) i j := by
  unfold ex4OneYearRorac; rfl

/-- Expected average annual RORAC over a two-year commitment period when the companion asset has
initial type `j` in year 1 and renews uniformly across `{0, 1}` in year 2. -/
noncomputable def ex4TwoYearExpectedRorac (i j : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * (ex4OneYearRorac i j + (1 / 2 : ℝ) * (ex4OneYearRorac i 0 + ex4OneYearRorac i 1))

/-- Definitional equality for `ex4TwoYearExpectedRorac`. -/
lemma ex4TwoYearExpectedRorac_def (i j : Fin 2) :
    ex4TwoYearExpectedRorac i j =
      (1 / 2 : ℝ) *
        (ex4OneYearRorac i j + (1 / 2 : ℝ) * (ex4OneYearRorac i 0 + ex4OneYearRorac i 1)) := by
  unfold ex4TwoYearExpectedRorac; rfl

/-- Pointwise evaluation of `ex4TwoYearExpectedRorac`. -/
@[simp] lemma ex4TwoYearExpectedRorac_apply (i j : Fin 2) :
    ex4TwoYearExpectedRorac i j =
      (1 / 2 : ℝ) *
        (ex4OneYearRorac i j + (1 / 2 : ℝ) * (ex4OneYearRorac i 0 + ex4OneYearRorac i 1)) := by
  unfold ex4TwoYearExpectedRorac; rfl

/-- Expresses `ex4TwoYearExpectedRorac i j` via the general renewal operator
`twoYearExpectedRorac ex4OneYearRorac`. -/
theorem ex4TwoYearExpectedRorac_eq_twoYearExpectedRorac (i j : Fin 2) :
    ex4TwoYearExpectedRorac i j = twoYearExpectedRorac ex4OneYearRorac i j := by
  simp only [ex4TwoYearExpectedRorac_apply, twoYearExpectedRorac_apply]

/-- Exact two-year expected RORAC for `(X₁, X₁)` is `0.03075` (rounded to `0.031`). -/
theorem ex4TwoYearExpectedRorac_zero_zero :
    ex4TwoYearExpectedRorac 0 0 = 3075 / 100000 := by
  simp only [ex4TwoYearExpectedRorac_apply, ex4OneYearRorac_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Exact two-year expected RORAC for `(X₁, X₂)` is `0.03225` (rounded to `0.032`). -/
theorem ex4TwoYearExpectedRorac_zero_one :
    ex4TwoYearExpectedRorac 0 1 = 3225 / 100000 := by
  simp only [ex4TwoYearExpectedRorac_apply, ex4OneYearRorac_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Exact two-year expected RORAC for `(X₂, X₁)` is `0.06425` (rounded to `0.064`). -/
theorem ex4TwoYearExpectedRorac_one_zero :
    ex4TwoYearExpectedRorac 1 0 = 6425 / 100000 := by
  simp only [ex4TwoYearExpectedRorac_apply, ex4OneYearRorac_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Exact two-year expected RORAC for `(X₂, X₂)` is `0.05075` (rounded to `0.051`). -/
theorem ex4TwoYearExpectedRorac_one_one :
    ex4TwoYearExpectedRorac 1 1 = 5075 / 100000 := by
  simp only [ex4TwoYearExpectedRorac_apply, ex4OneYearRorac_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- Refutation of the prose decimal misprint `(0.044 + (0.044 + 0.071) / 2) / 2 = 0.51`: the
exact value is `0.05075 ≠ 0.51`. -/
theorem ex4TwoYearExpectedRorac_one_one_ne_paper_typo :
    ex4TwoYearExpectedRorac 1 1 ≠ 51 / 100 := by
  rw [ex4TwoYearExpectedRorac_one_one]
  norm_num

/-- Expresses the general two-year renewal operator `twoYearExpectedRorac r i j` as the two-year
discrete expectation over uniform renewal across companion asset types in year 2. -/
theorem twoYearExpectedRorac_eq_expectation (r : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    twoYearExpectedRorac r i j =
      (2 : ℝ)⁻¹ * (r i j +
        ∫ s : Fin 2, r i s ∂uniformOn (Set.univ : Set (Fin 2))) := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  have hreal : ∀ s : Fin 2, (uniformOn (Set.univ : Set (Fin 2))).real {s} = 1 / 2 := by
    intro s
    rw [measureReal_def, uniformOn_univ]
    simp [Fintype.card_fin, ENNReal.toReal_inv]
  rw [hreal 0, hreal 1]
  simp only [twoYearExpectedRorac_apply, smul_eq_mul]
  ring

/-- Expresses `ex4TwoYearExpectedRorac i j` as the two-year discrete expectation over uniform
renewal across companion asset types in year 2. -/
theorem ex4TwoYearExpectedRorac_eq_expectation (i j : Fin 2) :
    ex4TwoYearExpectedRorac i j =
      (2 : ℝ)⁻¹ * (ex4OneYearRorac i j +
        ∫ s : Fin 2, ex4OneYearRorac i s ∂uniformOn (Set.univ : Set (Fin 2))) := by
  rw [ex4TwoYearExpectedRorac_eq_twoYearExpectedRorac, twoYearExpectedRorac_eq_expectation]

end RenewalPortfolioExample

end Papers.arxiv_2405_00606
