module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Savita Chaturvedi and Amit N. Kumar,
"Distribution of a Unified (k_1,k_2,...,k_m)-run", arXiv:2410.00571v1 (2024),
https://arxiv.org/abs/2410.00571. Original paper copyright (c) 2024 Savita Chaturvedi and
Amit N. Kumar, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_00571.WaitingTime

/-!
# Waiting-Time PMF and Moment Recurrences for Unified Runs

This module completes Section 3 (`\label{11:sec3}`, `DOAUKR.tex` lines 474–495) of
`arXiv:2410.00571v1` by establishing:

1. **Part 1 (Coefficient and PMF Recurrences + Counterexample, `\label{11:sec3}` lines 478–483)**:
   the exact power-series multiplication identities for both `survivalDiffPowGFSeries` and
   `generalWaitingPGFSeries` (when `kOpt ⟨m - 1, _⟩ = none`), initial conditions, sharp repaired
   recurrences for `survivalDiffPowGFSeries` coefficients, `unboundedLastWaitingPMF`, and
   `atLeastWaitingPMF`, plus a genuine-carrier counterexample `paperCor32i_counterexample` to the
   printed RHS/LHS mismatch on `DOAUKR.tex` lines 480–481.
2. **Part 2 (Almost-Sure Finiteness, Geometric Tail Decay, and Moment Summability)**:
   under `∀ i, 0 < p i` and `kOpt ⟨m - 1, _⟩ = none`, exponential block-avoidance tail bounds give
   `generalWaitingTime_eq_top_ae_zero`, `tsum_generalWaitingPMF_eq_one`, geometric decay
   `generalWaitingPMF μ m ℓ kOpt ξ r s ≤ C * ρ ^ s`, and convergence of all raw moments
   `summable_pow_mul_generalWaitingPMF`.
3. **Part 3 (Moment Recurrences + Counterexample, `\label{11:sec3}` lines 484–490)**:
   sharp repaired moment recurrences `generalWaitingMoment_recurrence_of_none`,
   `unboundedLastWaitingMoment_recurrence`, and `atLeastWaitingMoment_recurrence`, plus a
   genuine-carrier 3-state counterexample `paperCor32ii_counterexample` (solving `μ_{1,1} = 18`
   and `μ_{1,2} = 540`) showing `-1 ≠ -24` on `DOAUKR.tex` lines 486–487.

## Main declarations

* `Papers.«arxiv-2410.00571».mul_survivalDiffPowGFSeries_eq`,
  `Papers.«arxiv-2410.00571».mul_generalWaitingPGFSeries_eq_of_none`: exact polynomial-series
  identities.
* `Papers.«arxiv-2410.00571».survivalDiffPowCoeff_recurrence`,
  `Papers.«arxiv-2410.00571».unboundedLastWaitingPMF_recurrence`,
  `Papers.«arxiv-2410.00571».atLeastWaitingPMF_recurrence`: sharp repaired coefficient and PMF
  recurrences.
* `Papers.«arxiv-2410.00571».paperCor32i_counterexample`: two-state IID counterexample (`0 ≠ 1 /
  4`).
* `Papers.«arxiv-2410.00571».generalWaitingTime_eq_top_ae_zero`,
  `Papers.«arxiv-2410.00571».tsum_generalWaitingPMF_eq_one`,
  `Papers.«arxiv-2410.00571».exists_geometric_bound_generalWaitingPMF`,
  `Papers.«arxiv-2410.00571».summable_pow_mul_generalWaitingPMF`: almost-sure finiteness,
  geometric tail decay, and moment summability for all orders `n`.
* `Papers.«arxiv-2410.00571».generalWaitingMoment_recurrence_of_none`,
  `Papers.«arxiv-2410.00571».unboundedLastWaitingMoment_recurrence`,
  `Papers.«arxiv-2410.00571».atLeastWaitingMoment_recurrence`: sharp repaired moment recurrences.
* `Papers.«arxiv-2410.00571».paperCor32ii_counterexample`: three-state uniform IID counterexample
  (`μ_{1,1} = 18`, `μ_{1,2} = 540`, `-1 ≠ -24`).

## Source correspondence

* Section 3 (`\label{11:sec3}`, `DOAUKR.tex` lines 474–495 of `arXiv:2410.00571v1`).
-/

public section

namespace Papers.arxiv_2410_00571

open MeasureTheory ProbabilityTheory

/-! ### Part 1: Waiting-Time Coefficient and PMF Recurrences (`DOAUKR.tex` lines 478–483) -/

section CoeffPMFRecurrences

private lemma toPowerSeries_finsetSum' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    (∑ i ∈ s, f i).toPowerSeries = ∑ i ∈ s, (f i).toPowerSeries :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

private lemma coeff_monomial_toPowerSeries_mul' (d : ℕ) (c : ℝ) (F : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n ((Polynomial.monomial d c).toPowerSeries * F) =
      if d ≤ n then c * PowerSeries.coeff (n - d) F else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

private lemma generalRunProdPoly_unboundedLast_eq {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ)
    (ℓ k : Fin m → ℕ) :
    generalRunProdPoly m p ℓ (unboundedLastOpt k) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ ⟨m - 1, by omega⟩ ∉ S),
        Polynomial.monomial (∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1))
          ((-1 : ℝ) ^ S.card * (∏ i ∈ Sᶜ, p i ^ ℓ i) * (∏ i ∈ S, p i ^ (k i + 1))) := by
  let a0 : Fin m := ⟨m - 1, by omega⟩
  let fac : Fin m → Polynomial ℝ := fun i ↦
    if i = a0 then Polynomial.monomial (ℓ i) (p i ^ ℓ i)
    else Polynomial.monomial (k i + 1) (-p i ^ (k i + 1)) +
      Polynomial.monomial (ℓ i) (p i ^ ℓ i)
  have hfac_eq : ∀ i, generalBlockPoly (p i) (ℓ i) (unboundedLastOpt k i) = fac i := fun i ↦ by
    by_cases hi : i.1 + 1 < m
    · have hne : i ≠ a0 := fun h ↦ by
        have hv : i.1 = a0.1 := congrArg Fin.val h
        have ha0 : a0.1 = m - 1 := rfl
        omega
      rw [unboundedLastOpt_of_lt k hi, generalBlockPoly_some, blockDiffPoly_def,
        show fac i = Polynomial.monomial (k i + 1) (-p i ^ (k i + 1)) +
          Polynomial.monomial (ℓ i) (p i ^ ℓ i) from ite_eq_right hne,
        map_neg, sub_eq_neg_add]
    · have heq : i = a0 := Fin.ext (show i.1 = m - 1 by have := i.isLt; omega)
      rw [unboundedLastOpt_of_not_lt k hi, generalBlockPoly_none,
        show fac i = Polynomial.monomial (ℓ i) (p i ^ ℓ i) from ite_eq_left heq]
  have hprod_eq : generalRunProdPoly m p ℓ (unboundedLastOpt k) = ∏ i : Fin m, fac i := by
    rw [generalRunProdPoly_def]; exact Finset.prod_congr rfl fun i _ ↦ hfac_eq i
  rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ fac (Finset.mem_univ a0)]
  have hrest : ∏ i ∈ Finset.univ.erase a0, fac i =
      ∏ i ∈ Finset.univ.erase a0, (Polynomial.monomial (k i + 1) (-p i ^ (k i + 1)) +
        Polynomial.monomial (ℓ i) (p i ^ ℓ i)) :=
    Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
  have ha0_fac : fac a0 = Polynomial.monomial (ℓ a0) (p a0 ^ ℓ a0) := ite_eq_left rfl
  rw [hrest, ha0_fac, Finset.prod_add, Finset.mul_sum]
  have hbij : (Finset.univ.erase a0).powerset =
      Finset.univ.filter (fun S : Finset (Fin m) ↦ a0 ∉ S) := by
    ext S; simp [Finset.subset_iff, Finset.mem_erase]
  rw [hbij]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have ha0_not : a0 ∉ S := (Finset.mem_filter.mp hS).2
  have hdiff : Finset.univ.erase a0 \ S = Sᶜ \ {a0} := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_compl, Finset.mem_singleton]; tauto
  have ha0_compl : a0 ∈ Sᶜ := Finset.mem_compl.mpr ha0_not
  have hpm : ∀ (s : Finset (Fin m)) (deg : Fin m → ℕ) (wt : Fin m → ℝ),
      ∏ i ∈ s, Polynomial.monomial (deg i) (wt i) =
        Polynomial.monomial (∑ i ∈ s, deg i) (∏ i ∈ s, wt i) := by
    intro s deg wt
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx, ih,
        Polynomial.monomial_mul_monomial]
  rw [hdiff, hpm S (fun i ↦ k i + 1) (fun i ↦ -p i ^ (k i + 1)),
    hpm (Sᶜ \ {a0}) ℓ (fun i ↦ p i ^ ℓ i),
    Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, Finset.prod_neg]
  refine congrArg₂ (fun d c ↦ Polynomial.monomial d c) ?_ ?_
  · have hdeg := Finset.add_sum_erase Sᶜ ℓ ha0_compl
    rw [← Finset.sdiff_singleton_eq_erase] at hdeg
    omega
  · have hwt := Finset.mul_prod_erase Sᶜ (fun i ↦ p i ^ ℓ i) ha0_compl
    rw [← Finset.sdiff_singleton_eq_erase] at hwt
    linear_combination ((-1 : ℝ) ^ S.card * ∏ i ∈ S, p i ^ (k i + 1)) * hwt

private lemma coeff_generalRunProdPoly_unboundedLast_mul {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ)
    (ℓ k : Fin m → ℕ) (F : PowerSeries ℝ) (s : ℕ) :
    PowerSeries.coeff s ((generalRunProdPoly m p ℓ (unboundedLastOpt k)).toPowerSeries * F) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦
          ⟨m - 1, by omega⟩ ∉ S ∧ ∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1) ≤ s),
        (-1 : ℝ) ^ S.card * (∏ i ∈ Sᶜ, p i ^ ℓ i) * (∏ i ∈ S, p i ^ (k i + 1)) *
          PowerSeries.coeff (s - (∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1))) F := by
  rw [generalRunProdPoly_unboundedLast_eq hm p ℓ k, toPowerSeries_finsetSum', Finset.sum_mul,
    map_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : ⟨m - 1, by omega⟩ ∉ S
  · rw [ite_eq_left hS, coeff_monomial_toPowerSeries_mul']
    by_cases hle : ∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1) ≤ s
    · simp [hS, hle]
    · simp [hS, hle]
  · simp [hS]

section FormalSeriesIdentities

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
  (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
  (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j)
include hm hmeas hindep hprob

/-- Polynomial-series recurrence identity for `survivalDiffPowGFSeries μ m ℓ k ξ r` (`r ≥ 1`). -/
theorem mul_survivalDiffPowGFSeries_eq {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (hℓk : ∀ i, ℓ i ≤ k i) {r : ℕ} (hr : 1 ≤ r) :
    ((1 - Polynomial.X) * internalFactorPoly m p).toPowerSeries *
        survivalDiffPowGFSeries μ m ℓ k ξ r =
      (runProdPoly m p ℓ k).toPowerSeries *
        (survivalDiffPowGFSeries μ m ℓ k ξ (r - 1) -
          survivalDiffPowGFSeries μ m ℓ k ξ r) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel]
  have h1 : survivalDiffGFSeries μ m ℓ k ξ =
      (runProdPoly m p ℓ k).toPowerSeries * (waitingDenPoly m p ℓ k).toPowerSeries⁻¹ :=
    survivalDiffGFSeries_eq μ hm hmeas hindep hprob hℓ hℓk
  have hW : PowerSeries.constantCoeff (waitingDenPoly m p ℓ k).toPowerSeries ≠ 0 :=
    constantCoeff_toPowerSeries_waitingDenPoly_ne_zero p (by omega) hℓ
  have hmul1 : (waitingDenPoly m p ℓ k).toPowerSeries * survivalDiffGFSeries μ m ℓ k ξ =
      (runProdPoly m p ℓ k).toPowerSeries := by
    rw [h1, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hW, mul_one]
  have hden : (waitingDenPoly m p ℓ k).toPowerSeries =
      ((1 - Polynomial.X) * internalFactorPoly m p).toPowerSeries +
        (runProdPoly m p ℓ k).toPowerSeries := by
    rw [waitingDenPoly_def]; push_cast; rfl
  have hstep1 : ((1 - Polynomial.X) * internalFactorPoly m p).toPowerSeries *
        survivalDiffGFSeries μ m ℓ k ξ =
      (runProdPoly m p ℓ k).toPowerSeries * (1 - survivalDiffGFSeries μ m ℓ k ξ) := by
    linear_combination hmul1 - congrArg (· * survivalDiffGFSeries μ m ℓ k ξ) hden
  rw [survivalDiffPowGFSeries_def, survivalDiffPowGFSeries_def, pow_succ]
  linear_combination (survivalDiffGFSeries μ m ℓ k ξ ^ r') * hstep1

/-- Polynomial-series recurrence identity for `generalWaitingPGFSeries μ m ℓ kOpt ξ r` when
`kOpt ⟨m - 1, _⟩ = none` and `r ≥ 1`. -/
theorem mul_generalWaitingPGFSeries_eq_of_none {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k)
    (hlast : kOpt ⟨m - 1, by omega⟩ = none) {r : ℕ} (hr : 1 ≤ r) :
    ((1 - Polynomial.X) * internalFactorPoly m p).toPowerSeries *
        generalWaitingPGFSeries μ m ℓ kOpt ξ r =
      (generalRunProdPoly m p ℓ kOpt).toPowerSeries *
        (generalWaitingPGFSeries μ m ℓ kOpt ξ (r - 1) -
          generalWaitingPGFSeries μ m ℓ kOpt ξ r) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel]
  have h1 : generalWaitingPGFSeries μ m ℓ kOpt ξ 1 =
      (generalRunProdPoly m p ℓ kOpt).toPowerSeries *
        (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries⁻¹ := by
    simpa using generalWaitingPGFSeries_rational_of_none μ hm hmeas hindep hprob hℓ hℓk hlast 1
  have hW : PowerSeries.constantCoeff (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries ≠ 0 :=
    constantCoeff_toPowerSeries_generalWaitingDenPoly_ne_zero p kOpt (by omega) hℓ
  have hmul1 : (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries *
        generalWaitingPGFSeries μ m ℓ kOpt ξ 1 =
      (generalRunProdPoly m p ℓ kOpt).toPowerSeries := by
    rw [h1, mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hW, mul_one]
  have hden : (generalWaitingDenPoly m p ℓ kOpt).toPowerSeries =
      ((1 - Polynomial.X) * internalFactorPoly m p).toPowerSeries +
        (generalRunProdPoly m p ℓ kOpt).toPowerSeries := by
    rw [generalWaitingDenPoly_def]; push_cast; rfl
  have hstep1 : ((1 - Polynomial.X) * internalFactorPoly m p).toPowerSeries *
        generalWaitingPGFSeries μ m ℓ kOpt ξ 1 =
      (generalRunProdPoly m p ℓ kOpt).toPowerSeries *
        (1 - generalWaitingPGFSeries μ m ℓ kOpt ξ 1) := by
    linear_combination hmul1 - congrArg (· * generalWaitingPGFSeries μ m ℓ kOpt ξ 1) hden
  rw [generalWaitingPGFSeries_eq_pow_of_none μ hm hmeas hindep hprob hℓ hlast (r' + 1),
    generalWaitingPGFSeries_eq_pow_of_none μ hm hmeas hindep hprob hℓ hlast r', pow_succ]
  linear_combination (generalWaitingPGFSeries μ m ℓ kOpt ξ 1 ^ r') * hstep1

end FormalSeriesIdentities

section SurvivalDiffCoeffRecurrence

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Initial condition for `survivalDiffPowGFSeries` at `r = 0`: `[X^s] ψ_0 = δ_{s, 0}`. -/
@[simp, grind =] theorem coeff_survivalDiffPowGFSeries_zero (m : ℕ) (ℓ k : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) (s : ℕ) :
    PowerSeries.coeff s (survivalDiffPowGFSeries μ m ℓ k ξ 0) = if s = 0 then 1 else 0 := by
  rw [survivalDiffPowGFSeries_def, pow_zero, PowerSeries.coeff_one]

variable [IsProbabilityMeasure μ]

private lemma order_ge_of_survivalDiffGFSeries {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {s : ℕ} (hs : s < ∑ i : Fin m, ℓ i) :
    PowerSeries.coeff s (survivalDiffGFSeries μ m ℓ k ξ) = 0 := by
  rw [survivalDiffGFSeries_eq μ hm hmeas hindep hprob hℓ hℓk,
    coeff_runProdPoly_toPowerSeries_mul]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  exfalso
  have hle : subsetDeg ℓ k S ≤ s := (Finset.mem_filter.mp hS).2
  have hsum : ∑ i : Fin m, ℓ i ≤ subsetDeg ℓ k S := le_subsetDeg hℓk S
  omega

/-- Vanishing initial condition for `survivalDiffPowGFSeries`: `[X^s] ψ_r = 0` for
`s < r * ∑ i, ℓ i`. -/
theorem coeff_survivalDiffPowGFSeries_eq_zero_of_lt {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {r s : ℕ} (hs : s < r * ∑ i : Fin m, ℓ i) :
    PowerSeries.coeff s (survivalDiffPowGFSeries μ m ℓ k ξ r) = 0 := by
  induction r generalizing s with
  | zero => simp at hs
  | succ r ih =>
    rw [survivalDiffPowGFSeries_def, pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
    have hsplit : ab.1 < r * ∑ i : Fin m, ℓ i ∨ ab.2 < ∑ i : Fin m, ℓ i := by
      have : (r + 1) * ∑ i : Fin m, ℓ i = r * ∑ i : Fin m, ℓ i + ∑ i : Fin m, ℓ i := by ring
      omega
    rcases hsplit with h1 | h2
    · rw [← survivalDiffPowGFSeries_def, ih h1, zero_mul]
    · rw [order_ge_of_survivalDiffGFSeries μ hm hmeas hindep hprob hℓ hℓk h2, mul_zero]

/-- Sharp repaired coefficient recurrence for `survivalDiffPowGFSeries μ m ℓ k ξ r` (`1 ≤ r`,
`m - 1 ≤ s`), summing over all $2^m$ subsets `S : Finset (Fin m)` with `subsetDeg ℓ k S ≤ s`. -/
theorem survivalDiffPowCoeff_recurrence {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {r s : ℕ} (hr : 1 ≤ r) (hs : m - 1 ≤ s) :
    PowerSeries.coeff s (survivalDiffPowGFSeries μ m ℓ k ξ r) +
        (∑ j ∈ Finset.Icc 1 (m - 2), (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
          PowerSeries.coeff (s - j) (survivalDiffPowGFSeries μ m ℓ k ξ r)) -
        alphaCoeff m p (m - 2) *
          PowerSeries.coeff (s - (m - 1)) (survivalDiffPowGFSeries μ m ℓ k ξ r) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ s),
        subsetWeight p ℓ k S *
          (PowerSeries.coeff (s - subsetDeg ℓ k S) (survivalDiffPowGFSeries μ m ℓ k ξ (r - 1)) -
            PowerSeries.coeff (s - subsetDeg ℓ k S) (survivalDiffPowGFSeries μ m ℓ k ξ r)) := by
  have hmul := congrArg (PowerSeries.coeff s)
    (mul_survivalDiffPowGFSeries_eq μ hm hmeas hindep hprob hℓ hℓk hr)
  rw [coeff_one_sub_X_mul_internalFactorPoly_toPowerSeries_mul p hm _ hs,
    coeff_runProdPoly_toPowerSeries_mul] at hmul
  simpa only [map_sub] using hmul

end SurvivalDiffCoeffRecurrence

section WaitingPMFRecurrences

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
  (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
  (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j)
include hm hmeas hindep hprob

/-- Sharp repaired PMF recurrence for `unboundedLastWaitingPMF μ m ℓ k ξ r s` (`1 ≤ r`,
`m - 1 ≤ s`), summing over subsets `S : Finset (Fin m)` not containing the last state. -/
theorem unboundedLastWaitingPMF_recurrence {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (hℓk : ∀ i, ℓ i ≤ k i) {r s : ℕ} (hr : 1 ≤ r) (hs : m - 1 ≤ s) :
    unboundedLastWaitingPMF μ m ℓ k ξ r s +
        (∑ j ∈ Finset.Icc 1 (m - 2), (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
          unboundedLastWaitingPMF μ m ℓ k ξ r (s - j)) -
        alphaCoeff m p (m - 2) * unboundedLastWaitingPMF μ m ℓ k ξ r (s - (m - 1)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦
          ⟨m - 1, by omega⟩ ∉ S ∧ ∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1) ≤ s),
        (-1 : ℝ) ^ S.card * (∏ i ∈ Sᶜ, p i ^ ℓ i) * (∏ i ∈ S, p i ^ (k i + 1)) *
          (unboundedLastWaitingPMF μ m ℓ k ξ (r - 1) (s - (∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1))) -
            unboundedLastWaitingPMF μ m ℓ k ξ r (s - (∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1)))) := by
  have hlast : unboundedLastOpt k ⟨m - 1, by omega⟩ = none :=
    unboundedLastOpt_of_not_lt k (by omega : ¬ (m - 1) + 1 < m)
  have hℓkOpt : ∀ i k', unboundedLastOpt k i = some k' → ℓ i ≤ k' := fun i k' hk' ↦ by
    by_cases hi : i.1 + 1 < m
    · rw [unboundedLastOpt_of_lt k hi, Option.some.injEq] at hk'; exact hk' ▸ hℓk i
    · simp [unboundedLastOpt_of_not_lt k hi] at hk'
  have hmul := congrArg (PowerSeries.coeff s)
    (mul_generalWaitingPGFSeries_eq_of_none μ hm hmeas hindep hprob hℓ hℓkOpt hlast hr)
  rw [coeff_one_sub_X_mul_internalFactorPoly_toPowerSeries_mul p hm _ hs,
    coeff_generalRunProdPoly_unboundedLast_mul hm p ℓ k _ s] at hmul
  simpa only [coeff_generalWaitingPGFSeries, ← unboundedLastWaitingPMF_def, map_sub] using hmul

/-- Sharp repaired PMF recurrence for `atLeastWaitingPMF μ m ℓ ξ r s` (`1 ≤ r`,
`r * ∑ i, ℓ i ≤ s`). -/
theorem atLeastWaitingPMF_recurrence {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    {r s : ℕ} (hr : 1 ≤ r) (hs : r * ∑ i : Fin m, ℓ i ≤ s) :
    atLeastWaitingPMF μ m ℓ ξ r s +
        (∑ j ∈ Finset.Icc 1 (m - 2), (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
          atLeastWaitingPMF μ m ℓ ξ r (s - j)) -
        alphaCoeff m p (m - 2) * atLeastWaitingPMF μ m ℓ ξ r (s - (m - 1)) =
      (∏ i : Fin m, p i ^ ℓ i) *
        (atLeastWaitingPMF μ m ℓ ξ (r - 1) (s - ∑ i : Fin m, ℓ i) -
          atLeastWaitingPMF μ m ℓ ξ r (s - ∑ i : Fin m, ℓ i)) := by
  have hs_m : m - 1 ≤ s := by
    have hsum : m ≤ ∑ i : Fin m, ℓ i := by
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, ℓ i := Finset.sum_le_sum fun i _ ↦ hℓ i
    have hrsum : ∑ i : Fin m, ℓ i ≤ r * ∑ i : Fin m, ℓ i := Nat.le_mul_of_pos_left _ hr
    omega
  have hmul := congrArg (PowerSeries.coeff s)
    (mul_generalWaitingPGFSeries_eq_of_none μ hm hmeas hindep hprob hℓ
      (kOpt := fun _ ↦ none) (fun _ _ h ↦ by cases h) rfl hr)
  have hprod : generalRunProdPoly m p ℓ (fun _ ↦ none) =
      Polynomial.monomial (∑ i : Fin m, ℓ i) (∏ i : Fin m, p i ^ ℓ i) := by
    rw [generalRunProdPoly_def]
    simp only [generalBlockPoly_none]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
        Polynomial.monomial_mul_monomial]
  rw [coeff_one_sub_X_mul_internalFactorPoly_toPowerSeries_mul p hm _ hs_m,
    hprod, coeff_monomial_toPowerSeries_mul'] at hmul
  have hdeg : ∑ i : Fin m, ℓ i ≤ s :=
    (Nat.le_mul_of_pos_left (∑ i : Fin m, ℓ i) hr).trans hs
  rw [ite_eq_left hdeg] at hmul
  simpa only [coeff_generalWaitingPGFSeries, ← atLeastWaitingPMF_def, map_sub] using hmul

end WaitingPMFRecurrences

section Counterexample32i

private lemma fairTwoState_nonneg' : ∀ i : Fin 2, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num
private lemma fairTwoState_sum' : ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
  rw [Fin.sum_univ_two]; norm_num

private lemma prod_map_fairTwoState' (w : List (Fin 2)) :
    (w.map (![1 / 2, 1 / 2] : Fin 2 → ℝ)).prod = (1 / 2 : ℝ) ^ w.length := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    have ha : (![1 / 2, 1 / 2] : Fin 2 → ℝ) a = 1 / 2 := by fin_cases a <;> rfl
    rw [List.map_cons, List.prod_cons, ha, ih, List.length_cons, pow_succ']

private lemma measureReal_fairTwoState_pred' (n : ℕ) (P : List (Fin 2) → Prop) [DecidablePred P] :
    (multiStateIIDMeasure (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        fairTwoState_nonneg' fairTwoState_sum').real
      {ω | P (prefixWord (fun t ω' ↦ ω' t) n ω)} =
      (((Finset.univ : Finset (Fin n → Fin 2)).filter (fun f ↦ P (List.ofFn f))).card : ℝ) *
        (1 / 2 : ℝ) ^ n := by
  rw [measureReal_prefixWord_pred
    (multiStateIIDMeasure (![1 / 2, 1 / 2] : Fin 2 → ℝ) fairTwoState_nonneg' fairTwoState_sum')
    measurable_multiStateCoord (iIndepFun_multiStateCoord _ fairTwoState_nonneg' fairTwoState_sum')
    (measureReal_multiStateCoord_eq _ fairTwoState_nonneg' fairTwoState_sum') n P]
  have hconst : ∀ w ∈ (wordsOfLength 2 n).filter P,
      (w.map (![1 / 2, 1 / 2] : Fin 2 → ℝ)).prod = (1 / 2 : ℝ) ^ n := fun w hw ↦ by
    rw [Finset.mem_filter, mem_wordsOfLength_iff] at hw; rw [prod_map_fairTwoState', hw.1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, wordsOfLength_def,
    Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h ↦ List.ofFn_inj.mp h)]

private def rawRunBlocks' {m : ℕ} (w : List (Fin m)) : List (Fin m × ℕ) :=
  w.foldr (fun a acc ↦ match acc with
    | [] => [(a, 1)]
    | (b, r) :: rest => if a = b then (b, r + 1) :: rest else (a, 1) :: (b, r) :: rest) []

private lemma runBlocks_eq_rawRunBlocks' {m : ℕ} (w : List (Fin m)) :
    runBlocks w = rawRunBlocks' w := by
  induction w with
  | nil => simp [rawRunBlocks']
  | cons a ws ih =>
    rw [runBlocks_cons, rawRunBlocks', List.foldr_cons, ← rawRunBlocks', ih]
    rcases rawRunBlocks' ws with _ | ⟨⟨b, r⟩, rest⟩ <;> rfl

private def rawAtLeastCount11 (w : List (Fin 2)) : ℕ :=
  ((List.range (rawRunBlocks' w).length).filter fun b ↦
    decide (b + 2 ≤ (rawRunBlocks' w).length) &&
      (decide ((((rawRunBlocks' w).drop b).take 2).length = 2) &&
        (List.finRange 2).all fun q ↦
          match (((rawRunBlocks' w).drop b).take 2)[q.1]? with
          | some (c, r) => decide (c = q) && decide (1 ≤ r)
          | none => false)).length

private lemma atLeastRunWordCount_two_one_eq (w : List (Fin 2)) :
    generalRunWordCount 2 ![1, 1] (fun _ ↦ none) w = rawAtLeastCount11 w := by
  rw [generalRunWordCount_def, runBlocks_eq_rawRunBlocks' w, rawAtLeastCount11]
  refine congrArg List.length (List.filter_congr fun b _ ↦ ?_)
  congr 1; rw [isGeneralRunWindow_def]; congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun q ↦ imp_congr_right fun _ ↦ ?_
  have hℓq : (![1, 1] : Fin 2 → ℕ) q = 1 := by fin_cases q <;> rfl
  cases (((rawRunBlocks' w).drop b).take 2)[q.1]? <;> simp [hℓq]

private lemma prefixWord_take' {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) {j n : ℕ}
    (hjn : j ≤ n) (ω : Ω) : (prefixWord ξ n ω).take j = prefixWord ξ j ω := by
  rw [prefixWord_def, prefixWord_def]; exact List.ext_getElem (by simp [hjn]) fun _ _ _ ↦ by simp

/-- Genuine-carrier counterexample to the printed waiting-time PMF recurrence (`DOAUKR.tex` lines
480–481): on the canonical fair two-state IID space with `ℓ = ![1, 1]` and `r = 1, s = 2`, the
LHS evaluates to `0` whereas the RHS equals `1 / 4` (`0 ≠ 1 / 4`), both for `atLeastWaitingPMF`
($E_1 \prec E_1$) and for `survivalDiffPowGFSeries` with `k = ![1, 1]`. -/
theorem paperCor32i_counterexample :
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ₂ := multiStateIIDMeasure p
      (fun i ↦ by fin_cases i <;> norm_num [p]) (by rw [Fin.sum_univ_two]; norm_num [p])
    let ξ : ℕ → (ℕ → Fin 2) → Fin 2 := fun t ω ↦ ω t
    let h := atLeastWaitingPMF μ₂ 2 ![1, 1] ξ
    (h 1 2 +
        (∑ j ∈ Finset.Icc 1 (2 - 1),
          (alphaCoeff 2 p j - alphaCoeff 2 p (j - 1)) * h 1 (2 - j)) -
        alphaCoeff 2 p (2 - 2) * h 1 (2 - 2 + 1) +
        (∏ i : Fin 2, p i ^ (![1, 1] i)) * (h 1 (2 - 2) - h 0 (2 - 2)) = 0 ∧
      (-(∏ i : Fin 2, p i ^ (![1, 1] i)) * (h 1 (2 - 2) - h 0 (2 - 2)) = 1 / 4)) ∧
      ((0 : ℝ) ≠ 1 / 4) := by
  intro p μ₂ ξ h
  have hμ₂ : μ₂ = multiStateIIDMeasure p fairTwoState_nonneg' fairTwoState_sum' := by congr
  have h10 : h 1 0 = 0 := by
    rw [show h 1 0 = generalWaitingPMF μ₂ 2 ![1, 1] (fun _ ↦ none) ξ 1 0 from
      atLeastWaitingPMF_def μ₂ 2 ![1, 1] ξ 1 0]
    exact generalWaitingPMF_eq_zero_of_lt μ₂ ![1, 1] (fun _ ↦ none) ξ (by simp)
  have h11 : h 1 1 = 0 := by
    rw [show h 1 1 = generalWaitingPMF μ₂ 2 ![1, 1] (fun _ ↦ none) ξ 1 1 from
      atLeastWaitingPMF_def μ₂ 2 ![1, 1] ξ 1 1]
    exact generalWaitingPMF_eq_zero_of_lt μ₂ ![1, 1] (fun _ ↦ none) ξ (by simp)
  have h00 : h 0 0 = 1 := by simp [h, atLeastWaitingPMF_def]
  have h12 : h 1 2 = 1 / 4 := by
    have hset : ({ω | generalWaitingTime 2 ![1, 1] (fun _ ↦ none) ξ 1 ω = ((2 : ℕ) : ℕ∞)} :
        Set (ℕ → Fin 2)) = {ω | 1 ≤ rawAtLeastCount11 (prefixWord ξ 2 ω) ∧
          ∀ j ∈ Finset.range 2, rawAtLeastCount11 ((prefixWord ξ 2 ω).take j) < 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, generalWaitingTime_eq_coe_iff, Finset.mem_range,
        generalRunRV_def, atLeastRunWordCount_two_one_eq]
      exact and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by rw [prefixWord_take' _ hj.le]
    have hc : ((Finset.univ : Finset (Fin 2 → Fin 2)).filter (fun f ↦
        1 ≤ rawAtLeastCount11 (List.ofFn f) ∧
          ∀ j ∈ Finset.range 2, rawAtLeastCount11 ((List.ofFn f).take j) < 1)).card = 1 := by
      decide
    have hpred := measureReal_fairTwoState_pred' 2
      (fun w ↦ 1 ≤ rawAtLeastCount11 w ∧ ∀ j ∈ Finset.range 2, rawAtLeastCount11 (w.take j) < 1)
    rw [hc] at hpred
    rw [show h 1 2 = generalWaitingPMF μ₂ 2 ![1, 1] (fun _ ↦ none) ξ 1 2 from
      atLeastWaitingPMF_def μ₂ 2 ![1, 1] ξ 1 2, generalWaitingPMF_def, hset, hμ₂]
    change (multiStateIIDMeasure p fairTwoState_nonneg' fairTwoState_sum').real
      {ω | 1 ≤ rawAtLeastCount11 (prefixWord ξ 2 ω) ∧
        ∀ j ∈ Finset.range 2, rawAtLeastCount11 ((prefixWord ξ 2 ω).take j) < 1} = 1 / 4
    rw [hpred]; norm_num
  have ha0 : alphaCoeff 2 p 0 = 1 := alphaCoeff_zero 2 p
  have ha1 : alphaCoeff 2 p 1 = 0 := alphaCoeff_eq_zero_of_gt p (by decide)
  have hprod : (∏ i : Fin 2, p i ^ (![1, 1] i)) = 1 / 4 := by
    rw [Fin.prod_univ_two]; norm_num [p]
  refine ⟨⟨?_, ?_⟩, by norm_num⟩
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, show 2 - 1 = 1 by rfl,
      show 2 - 2 + 1 = 1 by rfl, h12, h11, h10, h00, ha0, ha1, hprod]
    norm_num
  · simp only [Nat.sub_self, h10, h00, hprod]; norm_num

end Counterexample32i

end CoeffPMFRecurrences

/-! ### Part 2: Almost-Sure Finiteness, Geometric Tail Decay, and Moment Summability -/

section GeometricTailMoments

private lemma prefixWord_add' {Ω : Type*} {m : ℕ} (ξ : ℕ → Ω → Fin m) (s d : ℕ) (ω : Ω) :
    prefixWord ξ (s + d) ω = prefixWord ξ s ω ++ prefixWord (fun t ω' ↦ ξ (s + t) ω') d ω := by
  rw [prefixWord_def, prefixWord_def, prefixWord_def, List.ofFn_add]; rfl

private lemma shieldedBlock_forces_run {m : ℕ} (hm : 2 ≤ m) {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (u : List (Fin m)) :
    let a0 : Fin m := ⟨m - 1, by omega⟩
    let wTarget : List (Fin m) := [a0] ++ (List.finRange m).flatMap (fun q ↦ List.replicate (ℓ q) q)
    1 ≤ generalRunWordCount m ℓ kOpt (u ++ wTarget) := by
  intro a0 wTarget
  let mid : List (Fin m) := (List.finRange m).flatMap (fun q ↦ List.replicate (ℓ q) q)
  have hmid_blocks : runBlocks mid = (List.finRange m).map (fun q ↦ (q, ℓ q)) := by
    symm; refine eq_runBlocks_of_isChain_pos ?_ ?_ ?_
    · intro p hp; rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact hℓ q
    · rw [List.isChain_map]; exact (List.nodup_finRange m).isChain
    · simp only [mid, List.flatMap_map]
  have hmid_head : mid.head? = some ⟨0, by omega⟩ := by
    have hh := head?_map_fst_runBlocks mid
    rw [hmid_blocks] at hh
    rw [← hh]
    have hhead : ((List.finRange m).map (fun q ↦ (q, ℓ q))).head? =
        some (⟨0, by omega⟩, ℓ ⟨0, by omega⟩) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]; simp
    rw [hhead]; rfl
  have ha0_ne0 : a0 ≠ ⟨0, by omega⟩ := by simp [a0, Fin.ext_iff]; omega
  have hw_blocks : runBlocks ((u ++ [a0]) ++ mid) = runBlocks (u ++ [a0]) ++ runBlocks mid := by
    refine runBlocks_append_of_ne fun x y hx hy ↦ ?_
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq] at hx
    rw [hmid_head, Option.some.injEq] at hy
    subst hx hy; exact ha0_ne0
  have hsplit_eq : u ++ wTarget = (u ++ [a0]) ++ mid := by simp [wTarget, mid, List.append_assoc]
  rw [hsplit_eq, generalRunWordCount_def, hw_blocks, hmid_blocks]
  refine List.length_pos_of_mem (a := (runBlocks (u ++ [a0])).length) ?_
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp; omega, ⟨by simp, ?_⟩⟩
  rw [List.drop_left, List.take_of_length_le (by simp), isGeneralRunWindow_eq_true_iff]
  refine ⟨by simp, fun q ↦ ⟨ℓ q, ?_, ?_⟩⟩
  · rw [List.getElem?_eq_getElem (by simp)]; simp
  · cases hk : kOpt q with
    | none => simp
    | some k => simp [hℓk q k hk]

private lemma prod_map_nonneg {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i) :
    ∀ w : List (Fin m), 0 ≤ (w.map p).prod
  | [] => by simp
  | a :: ws => mul_nonneg (hp0 a) (prod_map_nonneg hp0 ws)

private lemma prod_map_pos {m : ℕ} {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i) :
    ∀ w : List (Fin m), 0 < (w.map p).prod
  | [] => by simp
  | a :: ws => mul_pos (hp_pos a) (prod_map_pos hp_pos ws)

private lemma prod_map_le_one {m : ℕ} {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    ∀ w : List (Fin m), (w.map p).prod ≤ 1
  | [] => by simp
  | a :: ws => by
    rw [List.map_cons, List.prod_cons]
    have hws0 := prod_map_nonneg hp0 ws
    have hws1 := prod_map_le_one hp0 hp1 ws
    calc p a * (ws.map p).prod ≤ 1 * (ws.map p).prod := mul_le_mul_of_nonneg_right (hp1 a) hws0
      _ = (ws.map p).prod := one_mul _
      _ ≤ 1 := hws1

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma measureReal_avoiding_target {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    {kOpt : Fin m → Option ℕ} (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) :
    let a0 : Fin m := ⟨m - 1, by omega⟩
    let wTarget : List (Fin m) := [a0] ++ (List.finRange m).flatMap (fun q ↦ List.replicate (ℓ q) q)
    let B : ℕ := wTarget.length
    ∀ q : ℕ, μ.real {ω | ((q * B : ℕ) : ℕ∞) < generalWaitingTime m ℓ kOpt ξ 1 ω} ≤
      (1 - (wTarget.map p).prod) ^ q := by
  intro a0 wTarget B q
  have hB_pos : 0 < B := by simp [B, wTarget]
  let wVec : Fin B → Fin m := fun t ↦ wTarget[t.1]
  let blockVec : ℕ → Ω → (Fin B → Fin m) := fun b ω t ↦ ξ (b * B + t.1) ω
  let blockSet : ℕ → Set Ω := fun b ↦ {ω | blockVec b ω ≠ wVec}
  have heq_wTarget : ∀ b ω, blockVec b ω = wVec ↔
      prefixWord (fun t ω' ↦ ξ (b * B + t) ω') B ω = wTarget := fun b ω ↦ by
    constructor
    · intro h
      have hof : prefixWord (fun t ω' ↦ ξ (b * B + t) ω') B ω =
          List.ofFn (fun t : Fin B ↦ blockVec b ω t) := by rw [prefixWord_def]
      rw [hof, h]
      refine List.ext_getElem List.length_ofFn fun t ht _ ↦ ?_
      rw [List.getElem_ofFn]
    · intro h
      funext t
      have hget := congrArg (fun l : List (Fin m) ↦ l[t.1]?) h
      have htB : t.1 < wTarget.length := t.isLt
      rw [prefixWord_def, List.getElem?_ofFn] at hget
      simp only [t.isLt, ↓reduceDIte] at hget
      rw [List.getElem?_eq_getElem htB, Option.some.injEq] at hget
      exact hget
  have hsub : ({ω : Ω | ((q * B : ℕ) : ℕ∞) < generalWaitingTime m ℓ kOpt ξ 1 ω} : Set Ω) ⊆
      ⋂ b ∈ Finset.range q, blockSet b := by
    intro ω hω
    rw [Set.mem_iInter₂]
    intro b hb
    rw [Finset.mem_range] at hb
    dsimp only [blockSet]
    rw [Set.mem_ofPred_eq]
    intro heq
    have hlt := (lt_generalWaitingTime_iff ℓ kOpt ξ 1 (q * B) ω).mp hω
      ((b + 1) * B) (Nat.mul_le_mul_right B (by omega))
    have hpref : prefixWord ξ ((b + 1) * B) ω = prefixWord ξ (b * B) ω ++ wTarget := by
      rw [show (b + 1) * B = b * B + B by ring, prefixWord_add' ξ (b * B) B ω]
      exact congrArg (prefixWord ξ (b * B) ω ++ ·) ((heq_wTarget b ω).mp heq)
    have hge1 : 1 ≤ generalRunRV m ℓ kOpt ξ ((b + 1) * B) ω := by
      rw [generalRunRV_def, hpref]
      exact shieldedBlock_forces_run hm hℓ hℓk (prefixWord ξ (b * B) ω)
    omega
  have hprob_b : ∀ b : ℕ, μ.real (blockSet b) = 1 - (wTarget.map p).prod := fun b ↦ by
    have hset_eq : ({ω : Ω | blockVec b ω = wVec} : Set Ω) =
        {ω : Ω | prefixWord (fun t ω' ↦ ξ (b * B + t) ω') B ω = wTarget} := by
      ext ω; exact heq_wTarget b ω
    have hmeas_w : MeasurableSet ({ω : Ω | blockVec b ω = wVec} : Set Ω) := by
      rw [hset_eq]; exact measurableSet_prefixWord_eq (fun t ↦ hmeas (b * B + t)) B wTarget
    change μ.real ({ω : Ω | blockVec b ω = wVec} : Set Ω)ᶜ = _
    rw [probReal_compl_eq_one_sub hmeas_w, hset_eq]
    have hind_shift : iIndepFun (fun t ω' ↦ ξ (b * B + t) ω') μ :=
      hindep.precomp (g := fun t ↦ b * B + t) (fun s t h ↦ Nat.add_left_cancel h)
    have hprob_shift : ∀ t j, μ.real {ω | ξ (b * B + t) ω = j} = p j := fun t j ↦ hprob _ j
    rw [measureReal_prefixWord_eq_prod μ hind_shift hprob_shift (w := wTarget) rfl]
  have hprod_fin_gen : ∀ S : Finset ℕ,
      μ (⋂ b ∈ S, blockVec b ⁻¹' ({wVec}ᶜ)) = ∏ b ∈ S, μ (blockVec b ⁻¹' ({wVec}ᶜ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [measure_univ]
    | insert b T hbT ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert hbT]
      let Ib : Finset ℕ := Finset.Ico (b * B) ((b + 1) * B)
      let IT : Finset ℕ := T.biUnion (fun b' ↦ Finset.Ico (b' * B) ((b' + 1) * B))
      have hdisj : Disjoint Ib IT := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_Ico] at ht1
        rw [Finset.mem_biUnion] at ht2
        rcases ht2 with ⟨b', hb', htb'⟩
        rw [Finset.mem_Ico] at htb'
        have hne : b ≠ b' := fun heq ↦ hbT (heq ▸ hb')
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (b + 1) * B ≤ b' * B := Nat.mul_le_mul_right B hlt; omega
        · have : (b' + 1) * B ≤ b * B := Nat.mul_le_mul_right B hgt; omega
      let φb : (Ib → Fin m) → (Fin B → Fin m) := fun f t ↦
        f ⟨b * B + t.1, Finset.mem_Ico.mpr
          ⟨Nat.le_add_right _ _, by rw [add_mul, one_mul]; exact Nat.add_lt_add_left t.isLt _⟩⟩
      have hφb_meas : Measurable φb := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply _
      have hbf_eq : blockVec b = φb ∘ fun ω (i : Ib) ↦ ξ i.1 ω := rfl
      let ψT : (IT → Fin m) → (T → Fin B → Fin m) := fun f b' t ↦
        f ⟨b'.1 * B + t.1, Finset.mem_biUnion.mpr ⟨b'.1, b'.2, Finset.mem_Ico.mpr
          ⟨Nat.le_add_right _ _, by rw [add_mul, one_mul]; exact Nat.add_lt_add_left t.isLt _⟩⟩⟩
      have hψT_meas : Measurable ψT :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hT_indep := (hindep.indepFun_finset Ib IT hdisj hmeas).comp hφb_meas hψT_meas
      have hsetT_eq : (⋂ i ∈ T, blockVec i ⁻¹' ({wVec}ᶜ)) =
          (ψT ∘ fun ω (i : IT) ↦ ξ i.1 ω) ⁻¹' {g : T → Fin B → Fin m | ∀ i : T, g i ≠ wVec} := by
        ext ω; simp [ψT, blockVec]
      have hsetb_eq : blockVec b ⁻¹' ({wVec}ᶜ) =
          (φb ∘ fun ω (i : Ib) ↦ ξ i.1 ω) ⁻¹' ({wVec}ᶜ) := by rw [← hbf_eq]
      have hmeas_b : MeasurableSet (({wVec}ᶜ : Set (Fin B → Fin m))) :=
        (measurableSet_singleton wVec).compl
      have hmeas_T : MeasurableSet ({g : T → Fin B → Fin m | ∀ i : T, g i ≠ wVec}) := by
        have : ({g : T → Fin B → Fin m | ∀ i : T, g i ≠ wVec} : Set (T → Fin B → Fin m)) =
            ⋂ i : T, (fun g : T → Fin B → Fin m ↦ g i) ⁻¹' ({wVec}ᶜ) := by ext g; simp
        rw [this]; exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) hmeas_b
      rw [hsetb_eq, hsetT_eq, hT_indep.measure_inter_preimage_eq_mul _ _ hmeas_b hmeas_T,
        ← hsetb_eq, ← hsetT_eq, ih]
  have hprod_fin : μ (⋂ b ∈ Finset.range q, blockSet b) =
      ∏ b ∈ Finset.range q, μ (blockSet b) :=
    hprod_fin_gen (Finset.range q)
  have hle_real : μ.real {ω | ((q * B : ℕ) : ℕ∞) < generalWaitingTime m ℓ kOpt ξ 1 ω} ≤
      μ.real (⋂ b ∈ Finset.range q, blockSet b) :=
    measureReal_mono hsub
  have hprod_real : μ.real (⋂ b ∈ Finset.range q, blockSet b) =
      (1 - (wTarget.map p).prod) ^ q := by
    rw [measureReal_def, hprod_fin, ENNReal.toReal_prod]
    simp only [← measureReal_def, hprob_b, Finset.prod_const, Finset.card_range]
  exact hle_real.trans_eq hprod_real

/-- Almost-sure finiteness of `generalWaitingTime m ℓ kOpt ξ r` for every `r : ℕ` whenever
`2 ≤ m`, `∀ i, 0 < p i`, `∀ i, 1 ≤ ℓ i`, `∀ i k, kOpt i = some k → ℓ i ≤ k`, and
`kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalWaitingTime_eq_top_ae_zero {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {kOpt : Fin m → Option ℕ}
    (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (r : ℕ) : μ {ω | generalWaitingTime m ℓ kOpt ξ r ω = ⊤} = 0 := by
  let a0 : Fin m := ⟨m - 1, by omega⟩
  let wTarget : List (Fin m) := [a0] ++ (List.finRange m).flatMap (fun q ↦ List.replicate (ℓ q) q)
  let B : ℕ := wTarget.length
  have hw_pos : 0 < (wTarget.map p).prod := prod_map_pos hp_pos wTarget
  have hw_le1 : (wTarget.map p).prod ≤ 1 :=
    prod_map_le_one (fun i ↦ (hp_pos i).le) (fun i ↦ prob_le_one_of_iid μ hprob i) wTarget
  let ρ₁ : ℝ := 1 - (wTarget.map p).prod
  have hρ₁_nonneg : 0 ≤ ρ₁ := sub_nonneg.mpr hw_le1
  have hρ₁_lt1 : ρ₁ < 1 := sub_lt_self 1 hw_pos
  have h1_aux : ∀ (ξ' : ℕ → Ω → Fin m), (∀ t, Measurable (ξ' t)) → iIndepFun ξ' μ →
      (∀ t j, μ.real {ω | ξ' t ω = j} = p j) →
      μ {ω | generalWaitingTime m ℓ kOpt ξ' 1 ω = ⊤} = 0 := fun ξ' hmeas' hind' hprob' ↦ by
    have hle_q : ∀ q : ℕ, μ {ω | generalWaitingTime m ℓ kOpt ξ' 1 ω = ⊤} ≤
        ENNReal.ofReal (ρ₁ ^ q) := fun q ↦ by
      have hsub : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ' 1 ω = ⊤} : Set Ω) ⊆
          {ω | ((q * B : ℕ) : ℕ∞) < generalWaitingTime m ℓ kOpt ξ' 1 ω} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω]; exact ENat.natCast_lt_top _
      calc
        μ {ω | generalWaitingTime m ℓ kOpt ξ' 1 ω = ⊤}
            ≤ μ {ω | ((q * B : ℕ) : ℕ∞) < generalWaitingTime m ℓ kOpt ξ' 1 ω} :=
              measure_mono hsub
        _ = ENNReal.ofReal
              (μ.real {ω | ((q * B : ℕ) : ℕ∞) < generalWaitingTime m ℓ kOpt ξ' 1 ω}) :=
              (ofReal_measureReal).symm
        _ ≤ ENNReal.ofReal (ρ₁ ^ q) :=
              ENNReal.ofReal_le_ofReal
                (measureReal_avoiding_target μ hm hmeas' hind' hprob' hℓ hℓk q)
    have htend : Filter.Tendsto (fun q : ℕ ↦ ENNReal.ofReal (ρ₁ ^ q)) Filter.atTop (nhds 0) := by
      have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₁_nonneg hρ₁_lt1)
      simpa [Function.comp_def] using ht
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_q) bot_le
  induction r with
  | zero =>
    have hemp : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ 0 ω = ⊤} : Set Ω) = ∅ := by
      ext ω; simp
    rw [hemp, measure_empty]
  | succ r ih =>
    have hsub : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ (r + 1) ω = ⊤} : Set Ω) ⊆
        {ω | generalWaitingTime m ℓ kOpt ξ r ω = ⊤} ∪
          ⋃ s : ℕ, {ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞) ∧
            generalWaitingTime m ℓ kOpt (fun t ω' ↦ ξ (s + t) ω') 1 ω = ⊤} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω
      cases hTr : generalWaitingTime m ℓ kOpt ξ r ω with
      | top => exact Or.inl hTr
      | coe s =>
        refine Or.inr (Set.mem_iUnion.mpr ⟨s, hTr, ?_⟩)
        have hren := generalWaitingTime_succ_eq_add_of_eq_coe hm hℓ hlast ξ hTr
        rw [hω] at hren
        cases hT1 : generalWaitingTime m ℓ kOpt (fun t ω' ↦ ξ (s + t) ω') 1 ω with
        | top => rfl
        | coe d => rw [hT1, ← Nat.cast_add] at hren; exact absurd hren (ENat.natCast_ne_top _).symm
    refine measure_mono_null hsub (measure_union_null ih ?_)
    refine measure_iUnion_null fun s ↦ ?_
    have hsub_s : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω = (s : ℕ∞) ∧
        generalWaitingTime m ℓ kOpt (fun t ω' ↦ ξ (s + t) ω') 1 ω = ⊤} : Set Ω) ⊆
        {ω | generalWaitingTime m ℓ kOpt (fun t ω' ↦ ξ (s + t) ω') 1 ω = ⊤} :=
      fun _ h ↦ h.2
    exact measure_mono_null hsub_s (h1_aux (fun t ω' ↦ ξ (s + t) ω') (fun t ↦ hmeas (s + t))
      (hindep.precomp fun a b hab ↦ by omega) (fun t j ↦ hprob (s + t) j))

/-- Total PMF sum `∑' s : ℕ, generalWaitingPMF μ m ℓ kOpt ξ r s = 1` under positive state
probabilities and `kOpt ⟨m - 1, _⟩ = none`. -/
theorem tsum_generalWaitingPMF_eq_one {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {kOpt : Fin m → Option ℕ}
    (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (r : ℕ) : ∑' s : ℕ, generalWaitingPMF μ m ℓ kOpt ξ r s = 1 := by
  have hhas := hasSum_generalWaitingPMF μ ℓ kOpt hmeas r
  have htop : μ {ω | generalWaitingTime m ℓ kOpt ξ r ω = ⊤} = 0 :=
    generalWaitingTime_eq_top_ae_zero μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast r
  have hlt : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω < ⊤} : Set Ω) =
      ({ω : Ω | generalWaitingTime m ℓ kOpt ξ r ω = ⊤} : Set Ω)ᶜ := by
    ext ω; simp [lt_top_iff_ne_top]
  rw [hhas.tsum_eq, hlt,
    probReal_compl_eq_one_sub (measurableSet_generalWaitingTime_eq_top ℓ kOpt hmeas r),
    measureReal_def, htop, ENNReal.toReal_zero, sub_zero]

/-- Exponential / geometric tail decay of `generalWaitingPMF μ m ℓ kOpt ξ r s` in `s` for every
`r : ℕ`, whenever `2 ≤ m`, `∀ i, 0 < p i`, `∀ i, 1 ≤ ℓ i`, `∀ i k, kOpt i = some k → ℓ i ≤ k`,
and `kOpt ⟨m - 1, _⟩ = none`. -/
theorem exists_geometric_bound_generalWaitingPMF {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {kOpt : Fin m → Option ℕ}
    (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (r : ℕ) : ∃ C > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ s : ℕ, generalWaitingPMF μ m ℓ kOpt ξ r s ≤ C * ρ ^ s := by
  let a0 : Fin m := ⟨m - 1, by omega⟩
  let wTarget : List (Fin m) := [a0] ++ (List.finRange m).flatMap (fun q ↦ List.replicate (ℓ q) q)
  let B : ℕ := wTarget.length
  have hB_pos : 0 < B := by simp [B, wTarget]
  have hw_pos : 0 < (wTarget.map p).prod := prod_map_pos hp_pos wTarget
  have hw_le1 : (wTarget.map p).prod ≤ 1 :=
    prod_map_le_one (fun i ↦ (hp_pos i).le) (fun i ↦ prob_le_one_of_iid μ hprob i) wTarget
  let ρ₁ : ℝ := 1 - (wTarget.map p).prod
  have hρ₁_nonneg : 0 ≤ ρ₁ := sub_nonneg.mpr hw_le1
  have hρ₁_lt1 : ρ₁ < 1 := sub_lt_self 1 hw_pos
  have hroot : ∃ ρ₀ ∈ Set.Ioo (0 : ℝ) 1, ρ₁ ≤ ρ₀ ^ B := by
    have hlim : Filter.Tendsto (fun x : ℝ ↦ x ^ B) (nhds (1 : ℝ)) (nhds (1 : ℝ)) := by
      simpa using (continuous_pow B : Continuous (fun x : ℝ ↦ x ^ B)).tendsto 1
    rw [Metric.tendsto_nhds_nhds] at hlim
    obtain ⟨δ, hδ_pos, hδ⟩ := hlim ((1 - ρ₁) / 2) (by linarith)
    let ρ₀ : ℝ := max (1 / 2 : ℝ) (1 - min (δ / 2) (1 / 2))
    have hρ₀_ge : 1 / 2 ≤ ρ₀ := le_max_left _ _
    have hρ₀_lt : ρ₀ < 1 :=
      max_lt (by norm_num) (by linarith [lt_min (half_pos hδ_pos) (by norm_num : (0 : ℝ) < 1 / 2)])
    have hdist : dist ρ₀ 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : 1 - min (δ / 2) (1 / 2) ≤ ρ₀ := le_max_right _ _
      linarith [min_le_left (δ / 2) (1 / 2)]
    have hval := hδ hdist
    rw [Real.dist_eq, abs_lt] at hval
    exact ⟨ρ₀, ⟨by linarith, hρ₀_lt⟩, by linarith⟩
  obtain ⟨ρ₀, ⟨hρ₀_pos, hρ₀_lt1⟩, hρ₁_le⟩ := hroot
  have h1_bound : ∀ s : ℕ, generalWaitingPMF μ m ℓ kOpt ξ 1 s ≤ (1 / ρ₀ ^ B) * ρ₀ ^ s := by
    intro s
    by_cases hs : s ≤ B
    · have hpow_le : ρ₀ ^ B ≤ ρ₀ ^ s := pow_le_pow_of_le_one hρ₀_pos.le hρ₀_lt1.le hs
      have hrhs : 1 ≤ (1 / ρ₀ ^ B) * ρ₀ ^ s := by
        rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos hρ₀_pos B), one_mul]
        exact hpow_le
      exact (generalWaitingPMF_le_one μ m ℓ kOpt ξ 1 s).trans hrhs
    · have hsB : B < s := Nat.lt_of_not_ge hs
      let q : ℕ := (s - 1) / B
      have hqB_lt : q * B < s := by
        have hdm := Nat.div_mul_le_self (s - 1) B
        exact Nat.lt_of_le_of_lt hdm (Nat.sub_lt (Nat.zero_lt_of_lt hsB) one_pos)
      have hs_le_q1B : s ≤ (q + 1) * B := by
        have hdm := Nat.lt_div_mul_add (a := s - 1) hB_pos
        dsimp only [q]
        linarith [Nat.sub_add_cancel (by omega : 1 ≤ s)]
      have hsub_ev : ({ω : Ω | generalWaitingTime m ℓ kOpt ξ 1 ω = (s : ℕ∞)} : Set Ω) ⊆
          {ω | ((q * B : ℕ) : ℕ∞) < generalWaitingTime m ℓ kOpt ξ 1 ω} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω, Nat.cast_lt]; exact hqB_lt
      have hpmf_le : generalWaitingPMF μ m ℓ kOpt ξ 1 s ≤ ρ₁ ^ q := by
        rw [generalWaitingPMF_def]
        exact (measureReal_mono hsub_ev).trans
          (measureReal_avoiding_target μ hm hmeas hindep hprob hℓ hℓk q)
      have hpow1 : ρ₁ ^ q ≤ (ρ₀ ^ B) ^ q := pow_le_pow_left₀ hρ₁_nonneg hρ₁_le q
      have hpow2 : (ρ₀ ^ B) ^ q = ρ₀ ^ (q * B) := by rw [← pow_mul, mul_comm B q]
      have hpow3 : ρ₀ ^ ((q + 1) * B) ≤ ρ₀ ^ s :=
        pow_le_pow_of_le_one hρ₀_pos.le hρ₀_lt1.le hs_le_q1B
      have hpow4 : ρ₀ ^ (q * B) = (1 / ρ₀ ^ B) * ρ₀ ^ ((q + 1) * B) := by
        rw [add_mul, one_mul, pow_add, one_div, mul_comm (ρ₀ ^ (q * B)) (ρ₀ ^ B),
          ← mul_assoc, inv_mul_cancel₀ (pow_pos hρ₀_pos B).ne', one_mul]
      calc generalWaitingPMF μ m ℓ kOpt ξ 1 s
          ≤ ρ₁ ^ q := hpmf_le
        _ ≤ ρ₀ ^ (q * B) := hpow1.trans_eq hpow2
        _ = (1 / ρ₀ ^ B) * ρ₀ ^ ((q + 1) * B) := hpow4
        _ ≤ (1 / ρ₀ ^ B) * ρ₀ ^ s :=
            mul_le_mul_of_nonneg_left hpow3 (one_div_nonneg.mpr (pow_nonneg hρ₀_pos.le B))
  have hind_r : ∀ r : ℕ, ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ s : ℕ, generalWaitingPMF μ m ℓ kOpt ξ r s ≤ C * ρ ^ s := by
    intro r
    induction r with
    | zero =>
      refine ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, fun s ↦ ?_⟩
      rcases eq_or_ne s 0 with rfl | hs0
      · simp
      · simp only [generalWaitingPMF_zero, hs0, ↓reduceIte, one_mul]; positivity
    | succ r ih =>
      obtain ⟨C, hC_pos, ρ, ⟨hρ_pos, hρ_lt1⟩, hC_bound⟩ := ih
      let ρ' : ℝ := max ρ ρ₀
      have hρ'_pos : 0 < ρ' := lt_max_iff.mpr (Or.inl hρ_pos)
      have hρ'_lt1 : ρ' < 1 := max_lt hρ_lt1 hρ₀_lt1
      let θ : ℝ := (1 + ρ') / 2
      have hθ_pos : 0 < θ := by dsimp [θ]; linarith
      have hρ'_lt_θ : ρ' < θ := by dsimp [θ]; linarith
      have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
      let ratio : ℝ := ρ' / θ
      have hrat_nonneg : 0 ≤ ratio := div_nonneg hρ'_pos.le hθ_pos.le
      have hrat_lt1 : ratio < 1 := (div_lt_one hθ_pos).mpr hρ'_lt_θ
      have hlim_zero : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ratio ^ n)
          Filter.atTop (nhds 0) := by
        have hnorm : ‖ratio‖ < 1 := by
          simpa [Real.norm_eq_abs, abs_of_nonneg hrat_nonneg] using hrat_lt1
        have hs1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero
        have hs0 := (summable_geometric_of_lt_one hrat_nonneg hrat_lt1).tendsto_atTop_zero
        simpa [add_mul, one_mul] using hs1.add hs0
      rw [Metric.tendsto_atTop] at hlim_zero
      obtain ⟨N, hN⟩ := hlim_zero 1 one_pos
      let M : ℝ := 1 + ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ratio ^ n
      have hM_pos : 0 < M := by
        have hsum0 : 0 ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ratio ^ n :=
          Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) (pow_nonneg hrat_nonneg n)
        linarith
      have hpoly_bound : ∀ s : ℕ, ((s : ℝ) + 1) * ρ' ^ s ≤ M * θ ^ s := fun s ↦ by
        have hrat_bound : ((s : ℝ) + 1) * ratio ^ s ≤ M := by
          by_cases hsN : s < N
          · have hmem : s ∈ Finset.range N := Finset.mem_range.mpr hsN
            have hle := Finset.single_le_sum (f := fun n : ℕ ↦ ((n : ℝ) + 1) * ratio ^ n)
              (fun n _ ↦ mul_nonneg (by positivity) (pow_nonneg hrat_nonneg n)) hmem
            linarith
          · have hle := hN s (Nat.not_lt.mp hsN)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg
              (mul_nonneg (by positivity) (pow_nonneg hrat_nonneg s))] at hle
            have hsum0 : 0 ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ratio ^ n :=
              Finset.sum_nonneg fun n _ ↦ mul_nonneg (by positivity) (pow_nonneg hrat_nonneg n)
            linarith
        calc ((s : ℝ) + 1) * ρ' ^ s
            = (((s : ℝ) + 1) * ratio ^ s) * θ ^ s := by
                rw [show ratio = ρ' / θ from rfl, div_pow, mul_assoc,
                  div_mul_cancel₀ _ (pow_pos hθ_pos s).ne']
          _ ≤ M * θ ^ s := mul_le_mul_of_nonneg_right hrat_bound (pow_nonneg hθ_pos.le s)
      let C₁ : ℝ := 1 / ρ₀ ^ B
      have hC₁_pos : 0 < C₁ := one_div_pos.mpr (pow_pos hρ₀_pos B)
      refine ⟨C * C₁ * M, mul_pos (mul_pos hC_pos hC₁_pos) hM_pos, θ, ⟨hθ_pos, hθ_lt1⟩, fun s ↦ ?_⟩
      rw [generalWaitingPMF_succ_eq_sum_of_none μ hm hmeas hindep hprob hℓ hlast r s]
      have hstep1 : ∑ t ∈ Finset.range (s + 1),
            generalWaitingPMF μ m ℓ kOpt ξ r t * generalWaitingPMF μ m ℓ kOpt ξ 1 (s - t) ≤
          ∑ t ∈ Finset.range (s + 1), (C * ρ ^ t) * (C₁ * ρ₀ ^ (s - t)) :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul (hC_bound t) (h1_bound (s - t))
          (generalWaitingPMF_nonneg _ _ _ _ _ _ _) (mul_nonneg hC_pos.le (pow_nonneg hρ_pos.le t))
      have hstep2 : ∑ t ∈ Finset.range (s + 1), (C * ρ ^ t) * (C₁ * ρ₀ ^ (s - t)) ≤
          ∑ t ∈ Finset.range (s + 1), (C * ρ' ^ t) * (C₁ * ρ' ^ (s - t)) :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le (le_max_left _ _) t) hC_pos.le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₀_pos.le (le_max_right _ _) (s - t))
            hC₁_pos.le)
          (mul_nonneg hC₁_pos.le (pow_nonneg hρ₀_pos.le _))
          (mul_nonneg hC_pos.le (pow_nonneg hρ'_pos.le _))
      have hstep3 : ∑ t ∈ Finset.range (s + 1), (C * ρ' ^ t) * (C₁ * ρ' ^ (s - t)) =
          (C * C₁) * (((s : ℝ) + 1) * ρ' ^ s) := by
        have hterm : ∀ t ∈ Finset.range (s + 1),
            (C * ρ' ^ t) * (C₁ * ρ' ^ (s - t)) = (C * C₁) * ρ' ^ s := fun t ht ↦ by
          have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          calc (C * ρ' ^ t) * (C₁ * ρ' ^ (s - t))
              = (C * C₁) * (ρ' ^ t * ρ' ^ (s - t)) := by ring
            _ = (C * C₁) * ρ' ^ (t + (s - t)) := by rw [pow_add]
            _ = (C * C₁) * ρ' ^ s := by rw [Nat.add_sub_of_le hts]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring
      have hstep4 : (C * C₁) * (((s : ℝ) + 1) * ρ' ^ s) ≤ (C * C₁ * M) * θ ^ s := by
        calc (C * C₁) * (((s : ℝ) + 1) * ρ' ^ s)
            ≤ (C * C₁) * (M * θ ^ s) :=
              mul_le_mul_of_nonneg_left (hpoly_bound s) (mul_pos hC_pos hC₁_pos).le
          _ = (C * C₁ * M) * θ ^ s := by ring
      exact hstep1.trans (hstep2.trans (hstep3 ▸ hstep4))
  obtain ⟨C, hC_pos, ρ, ⟨hρ_pos, hρ_lt1⟩, hbound⟩ := hind_r r
  exact ⟨C, hC_pos, ρ, ⟨hρ_pos.le, hρ_lt1⟩, hbound⟩

/-- Moment summability: `fun s : ℕ ↦ (s : ℝ) ^ n * generalWaitingPMF μ m ℓ kOpt ξ r s` is
summable for all `r, n : ℕ` whenever `2 ≤ m`, `∀ i, 0 < p i`, `∀ i, 1 ≤ ℓ i`,
`∀ i k, kOpt i = some k → ℓ i ≤ k`, and `kOpt ⟨m - 1, _⟩ = none`. -/
theorem summable_pow_mul_generalWaitingPMF {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {kOpt : Fin m → Option ℕ}
    (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (r n : ℕ) :
    Summable (fun s : ℕ ↦ (s : ℝ) ^ n * generalWaitingPMF μ m ℓ kOpt ξ r s) := by
  obtain ⟨C, _, ρ, ⟨hρ_0, hρ_1⟩, hbound⟩ :=
    exists_geometric_bound_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast r
  have hgeom : Summable (fun s : ℕ ↦ C * ((s : ℝ) ^ n * ρ ^ s)) :=
    (summable_pow_mul_geometric_of_norm_lt_one n
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hρ_0] using hρ_1)).mul_left C
  refine Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (by positivity)
    (generalWaitingPMF_nonneg _ _ _ _ _ _ _)) (fun s ↦ ?_) hgeom
  calc (s : ℝ) ^ n * generalWaitingPMF μ m ℓ kOpt ξ r s
      ≤ (s : ℝ) ^ n * (C * ρ ^ s) := mul_le_mul_of_nonneg_left (hbound s) (by positivity)
    _ = C * ((s : ℝ) ^ n * ρ ^ s) := by ring

/-- Zero-order raw waiting-time moment equals `1` under positive state probabilities and
`kOpt ⟨m - 1, _⟩ = none`. -/
theorem generalWaitingMoment_zero_right {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {kOpt : Fin m → Option ℕ}
    (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (r : ℕ) : generalWaitingMoment μ m ℓ kOpt ξ r 0 = 1 := by
  rw [generalWaitingMoment_def]
  simpa using tsum_generalWaitingPMF_eq_one μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast r

end GeometricTailMoments

/-! ### Part 3: Repaired Moment Recurrences and Three-State Counterexample -/

section MomentRecurrences

private lemma tsum_shift_generalWaitingPMF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {kOpt : Fin m → Option ℕ}
    (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (r n d : ℕ) :
    (∑' s : ℕ, (s : ℝ) ^ n * (if d ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - d) else 0)) =
      ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (d : ℝ) ^ (n - u) *
        generalWaitingMoment μ m ℓ kOpt ξ r u := by
  let g : ℕ → ℝ := fun s ↦
    (s : ℝ) ^ n * (if d ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - d) else 0)
  have hg_zero : ∀ s < d, g s = 0 := fun s hs ↦ by
    simp [g, show ¬ d ≤ s by omega]
  have hshift_eq : ∀ s : ℕ, g (s + d) =
      ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (d : ℝ) ^ (n - u) *
        ((s : ℝ) ^ u * generalWaitingPMF μ m ℓ kOpt ξ r s) := fun s ↦ by
    simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add]
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have hs_u : ∀ u ∈ Finset.range (n + 1), Summable (fun s : ℕ ↦
      (Nat.choose n u : ℝ) * (d : ℝ) ^ (n - u) *
        ((s : ℝ) ^ u * generalWaitingPMF μ m ℓ kOpt ξ r s)) := fun u _ ↦
    (summable_pow_mul_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast r u).mul_left _
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff d]
    simp_rw [hshift_eq]
    exact summable_sum hs_u
  have hsum_d := hg_sum.sum_add_tsum_nat_add d
  have hz : ∑ i ∈ Finset.range d, g i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hg_zero i (Finset.mem_range.mp hi)
  rw [show (∑' s : ℕ, (s : ℝ) ^ n *
      (if d ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - d) else 0)) = ∑' s : ℕ, g s from rfl,
    ← hsum_d, hz, zero_add]
  simp_rw [hshift_eq]; rw [Summable.tsum_finsetSum hs_u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [tsum_mul_left, ← generalWaitingMoment_def]

private lemma summable_if_generalWaitingPMF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {kOpt : Fin m → Option ℕ}
    (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    (r n d : ℕ) :
    Summable (fun s : ℕ ↦
      (s : ℝ) ^ n * (if d ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - d) else 0)) := by
  rw [← summable_nat_add_iff d]
  have hshift_eq : ∀ s : ℕ, ((s + d : ℕ) : ℝ) ^ n *
        (if d ≤ s + d then generalWaitingPMF μ m ℓ kOpt ξ r (s + d - d) else 0) =
      ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (d : ℝ) ^ (n - u) *
        ((s : ℝ) ^ u * generalWaitingPMF μ m ℓ kOpt ξ r s) := fun s ↦ by
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add]
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  simp_rw [hshift_eq]
  exact summable_sum fun u _ ↦
    (summable_pow_mul_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast r u).mul_left _

private lemma natDegree_one_sub_X_mul_internalFactorPoly_le_of_two {m : ℕ} (hm : 2 ≤ m)
    (p : Fin m → ℝ) :
    ((1 - Polynomial.X) * internalFactorPoly m p).natDegree ≤ m - 1 := by
  calc ((1 - Polynomial.X) * internalFactorPoly m p).natDegree
      ≤ (1 - Polynomial.X : Polynomial ℝ).natDegree + (internalFactorPoly m p).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 1 + (m - 2) := add_le_add (by compute_degree!) (natDegree_internalFactorPoly_le m p)
    _ = m - 1 := by omega

private lemma natDegree_generalRunProdPoly_le {m : ℕ} (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) :
    (generalRunProdPoly m p ℓ kOpt).natDegree ≤
      ∑ i : Fin m, match kOpt i with | none => ℓ i | some k => k + 1 := by
  rw [generalRunProdPoly_def]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  cases hk : kOpt i with
  | none => rw [generalBlockPoly_none]; exact Polynomial.natDegree_monomial_le _
  | some k =>
    rw [generalBlockPoly_some, blockDiffPoly_def]
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    exact sup_le ((Polynomial.natDegree_monomial_le _).trans ((hℓk i k hk).trans (Nat.le_succ k)))
      (Polynomial.natDegree_monomial_le _)

private lemma sum_range_eq_sum_range_of_zero {f : ℕ → ℝ} {a b : ℕ}
    (ha : ∀ i, a ≤ i → f i = 0) (hb : ∀ i, b ≤ i → f i = 0) :
    ∑ i ∈ Finset.range a, f i = ∑ i ∈ Finset.range b, f i := by
  have hle : ∀ x y, x ≤ y → (∀ i, x ≤ i → f i = 0) →
      ∑ i ∈ Finset.range x, f i = ∑ i ∈ Finset.range y, f i := fun x y hxy hx ↦ by
    rw [Finset.sum_subset (Finset.range_mono hxy)]
    intro i _ hnot; rw [Finset.mem_range, not_lt] at hnot; exact hx i hnot
  rcases le_total a b with hab | hba
  · exact hle a b hab ha
  · exact (hle b a hba hb).symm

/-- Sharp repaired moment recurrence for `generalWaitingMoment μ m ℓ kOpt ξ r n` when `2 ≤ m`,
`∀ i, 0 < p i`, `∀ i, 1 ≤ ℓ i`, `∀ i k, kOpt i = some k → ℓ i ≤ k`, `kOpt ⟨m - 1, _⟩ = none`, and
`1 ≤ r`. -/
theorem generalWaitingMoment_recurrence_of_none {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {kOpt : Fin m → Option ℕ}
    (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (hlast : kOpt ⟨m - 1, by omega⟩ = none)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ j ∈ Finset.range m, ((1 - Polynomial.X) * internalFactorPoly m p).coeff j *
        ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (j : ℝ) ^ (n - u) *
          generalWaitingMoment μ m ℓ kOpt ξ r u =
      ∑ d ∈ Finset.range
          ((∑ i : Fin m, match kOpt i with | none => ℓ i | some k => k + 1) + 1),
        (generalRunProdPoly m p ℓ kOpt).coeff d *
          ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (d : ℝ) ^ (n - u) *
            (generalWaitingMoment μ m ℓ kOpt ξ (r - 1) u -
              generalWaitingMoment μ m ℓ kOpt ξ r u) := by
  let LPoly := (1 - Polynomial.X) * internalFactorPoly m p
  let RPoly := generalRunProdPoly m p ℓ kOpt
  let D : ℕ := ∑ i : Fin m, match kOpt i with | none => ℓ i | some k => k + 1
  have hLdeg : LPoly.natDegree ≤ m - 1 := natDegree_one_sub_X_mul_internalFactorPoly_le_of_two hm p
  have hRdeg : RPoly.natDegree ≤ D := natDegree_generalRunProdPoly_le p ℓ kOpt hℓk
  have hcoeff_eq : ∀ s : ℕ,
      ∑ j ∈ Finset.range m, LPoly.coeff j *
          (if j ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - j) else 0) =
        ∑ d ∈ Finset.range (D + 1), RPoly.coeff d *
          (if d ≤ s then
            generalWaitingPMF μ m ℓ kOpt ξ (r - 1) (s - d) -
              generalWaitingPMF μ m ℓ kOpt ξ r (s - d)
          else 0) := fun s ↦ by
    have hmul := congrArg (PowerSeries.coeff s)
      (mul_generalWaitingPGFSeries_eq_of_none μ hm hmeas hindep hprob hℓ hℓk hlast hr)
    have hL : PowerSeries.coeff s (LPoly.toPowerSeries * generalWaitingPGFSeries μ m ℓ kOpt ξ r) =
        ∑ j ∈ Finset.range m, LPoly.coeff j *
          (if j ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - j) else 0) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j t ↦ PowerSeries.coeff j LPoly.toPowerSeries *
          PowerSeries.coeff t (generalWaitingPGFSeries μ m ℓ kOpt ξ r))]
      have hsub : ∑ j ∈ Finset.range (s + 1), PowerSeries.coeff j LPoly.toPowerSeries *
            PowerSeries.coeff (s - j) (generalWaitingPGFSeries μ m ℓ kOpt ξ r) =
          ∑ j ∈ Finset.range (s + 1), LPoly.coeff j *
            (if j ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - j) else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_coe, coeff_generalWaitingPGFSeries, ite_eq_left (by omega)]
      rw [hsub]
      refine sum_range_eq_sum_range_of_zero (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · rw [ite_eq_right (by omega), mul_zero]
      · have hjm : LPoly.natDegree < j := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjm, zero_mul]
    have hR : PowerSeries.coeff s (RPoly.toPowerSeries *
          (generalWaitingPGFSeries μ m ℓ kOpt ξ (r - 1) -
            generalWaitingPGFSeries μ m ℓ kOpt ξ r)) =
        ∑ d ∈ Finset.range (D + 1), RPoly.coeff d *
          (if d ≤ s then
            generalWaitingPMF μ m ℓ kOpt ξ (r - 1) (s - d) -
              generalWaitingPMF μ m ℓ kOpt ξ r (s - d)
          else 0) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun d t ↦ PowerSeries.coeff d RPoly.toPowerSeries *
          PowerSeries.coeff t (generalWaitingPGFSeries μ m ℓ kOpt ξ (r - 1) -
            generalWaitingPGFSeries μ m ℓ kOpt ξ r))]
      have hsub : ∑ d ∈ Finset.range (s + 1), PowerSeries.coeff d RPoly.toPowerSeries *
            PowerSeries.coeff (s - d) (generalWaitingPGFSeries μ m ℓ kOpt ξ (r - 1) -
              generalWaitingPGFSeries μ m ℓ kOpt ξ r) =
          ∑ d ∈ Finset.range (s + 1), RPoly.coeff d *
            (if d ≤ s then
              generalWaitingPMF μ m ℓ kOpt ξ (r - 1) (s - d) -
                generalWaitingPMF μ m ℓ kOpt ξ r (s - d)
            else 0) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        rw [Polynomial.coeff_coe, map_sub, coeff_generalWaitingPGFSeries,
          coeff_generalWaitingPGFSeries, ite_eq_left (by omega)]
      rw [hsub]
      refine sum_range_eq_sum_range_of_zero (fun d hd ↦ ?_) (fun d hd ↦ ?_)
      · rw [ite_eq_right (by omega), mul_zero]
      · have hdR : RPoly.natDegree < d := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdR, zero_mul]
    rw [← hL, ← hR]; exact hmul
  have hsum_lhs : (∑' s : ℕ, (s : ℝ) ^ n *
        ∑ j ∈ Finset.range m, LPoly.coeff j *
          (if j ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - j) else 0)) =
      ∑ j ∈ Finset.range m, LPoly.coeff j *
        ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (j : ℝ) ^ (n - u) *
          generalWaitingMoment μ m ℓ kOpt ξ r u := by
    have hswap : ∀ s : ℕ, (s : ℝ) ^ n *
        ∑ j ∈ Finset.range m, LPoly.coeff j *
          (if j ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - j) else 0) =
        ∑ j ∈ Finset.range m, LPoly.coeff j *
          ((s : ℝ) ^ n * (if j ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - j) else 0)) := by
      intro s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hswap]
    have hsum_j : ∀ j ∈ Finset.range m, Summable (fun s : ℕ ↦ LPoly.coeff j *
        ((s : ℝ) ^ n * (if j ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - j) else 0))) :=
      fun j _ ↦ (summable_if_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast
        r n j).mul_left _
    rw [Summable.tsum_finsetSum hsum_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left,
      tsum_shift_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast r n j]
  have hsum_rhs : (∑' s : ℕ, (s : ℝ) ^ n *
        ∑ d ∈ Finset.range (D + 1), RPoly.coeff d *
          (if d ≤ s then
            generalWaitingPMF μ m ℓ kOpt ξ (r - 1) (s - d) -
              generalWaitingPMF μ m ℓ kOpt ξ r (s - d)
          else 0)) =
      ∑ d ∈ Finset.range (D + 1), RPoly.coeff d *
        ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (d : ℝ) ^ (n - u) *
          (generalWaitingMoment μ m ℓ kOpt ξ (r - 1) u -
            generalWaitingMoment μ m ℓ kOpt ξ r u) := by
    have hswap : ∀ s : ℕ, (s : ℝ) ^ n *
        ∑ d ∈ Finset.range (D + 1), RPoly.coeff d *
          (if d ≤ s then
            generalWaitingPMF μ m ℓ kOpt ξ (r - 1) (s - d) -
              generalWaitingPMF μ m ℓ kOpt ξ r (s - d)
          else 0) =
        ∑ d ∈ Finset.range (D + 1), RPoly.coeff d *
          ((s : ℝ) ^ n * (if d ≤ s then generalWaitingPMF μ m ℓ kOpt ξ (r - 1) (s - d) else 0) -
            (s : ℝ) ^ n * (if d ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - d) else 0)) := by
      intro s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by
        split_ifs <;> ring
    simp_rw [hswap]
    have hsum_d : ∀ d ∈ Finset.range (D + 1), Summable (fun s : ℕ ↦ RPoly.coeff d *
        ((s : ℝ) ^ n * (if d ≤ s then generalWaitingPMF μ m ℓ kOpt ξ (r - 1) (s - d) else 0) -
          (s : ℝ) ^ n * (if d ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - d) else 0))) :=
      fun d _ ↦
        ((summable_if_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast (r - 1) n d).sub
          (summable_if_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast
            r n d)).mul_left _
    rw [Summable.tsum_finsetSum hsum_d]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [tsum_mul_left, Summable.tsum_sub
      (summable_if_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast (r - 1) n d)
      (summable_if_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast r n d),
      tsum_shift_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast (r - 1) n d,
      tsum_shift_generalWaitingPMF μ hm hmeas hindep hprob hp_pos hℓ hℓk hlast r n d,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ by ring
  have htsum_eq : (∑' s : ℕ, (s : ℝ) ^ n *
        ∑ j ∈ Finset.range m, LPoly.coeff j *
          (if j ≤ s then generalWaitingPMF μ m ℓ kOpt ξ r (s - j) else 0)) =
      ∑' s : ℕ, (s : ℝ) ^ n *
        ∑ d ∈ Finset.range (D + 1), RPoly.coeff d *
          (if d ≤ s then
            generalWaitingPMF μ m ℓ kOpt ξ (r - 1) (s - d) -
              generalWaitingPMF μ m ℓ kOpt ξ r (s - d)
          else 0) := by
    refine tsum_congr fun s ↦ ?_; rw [hcoeff_eq s]
  change (∑ j ∈ Finset.range m, _) = ∑ d ∈ Finset.range (D + 1), _
  rw [← hsum_lhs, ← hsum_rhs]; exact htsum_eq

end MomentRecurrences

section ExplicitMomentCorollaries

private lemma lhs_internalFactor_moment_sum {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ)
    (M : ℕ → ℕ → ℝ) (r n : ℕ) :
    ∑ j ∈ Finset.range m, ((1 - Polynomial.X) * internalFactorPoly m p).coeff j *
        ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (j : ℝ) ^ (n - u) * M r u =
      M r n +
        (∑ j ∈ Finset.Icc 1 (m - 2), (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
          ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (j : ℝ) ^ (n - u) * M r u) -
        alphaCoeff m p (m - 2) *
          ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (n - u) *
            M r u := by
  have hsplit : Finset.range m = insert 0 (insert (m - 1) (Finset.Icc 1 (m - 2))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_mem : (0 : ℕ) ∉ insert (m - 1) (Finset.Icc 1 (m - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hm1_mem : m - 1 ∉ Finset.Icc 1 (m - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert h0_mem, Finset.sum_insert hm1_mem,
    coeff_one_sub_X_mul_internalFactorPoly p hm 0, ite_eq_left rfl, one_mul,
    coeff_one_sub_X_mul_internalFactorPoly p hm (m - 1),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hsum0 : ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * ((0 : ℕ) : ℝ) ^ (n - u) *
      M r u = M r n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro u hu hne; rw [Finset.mem_range] at hu; simp [zero_pow (by omega : n - u ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hIcc : ∑ j ∈ Finset.Icc 1 (m - 2),
        ((1 - Polynomial.X) * internalFactorPoly m p).coeff j *
          ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (j : ℝ) ^ (n - u) * M r u =
      ∑ j ∈ Finset.Icc 1 (m - 2), (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
        ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (j : ℝ) ^ (n - u) * M r u := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [coeff_one_sub_X_mul_internalFactorPoly p hm j, ite_eq_right (by omega), ite_eq_left hj.2]
  rw [hsum0, hIcc]; ring

/-- Sharp repaired moment recurrence for `unboundedLastWaitingMoment μ m ℓ k ξ r n` (`1 ≤ r`,
positive state probabilities `∀ i, 0 < p i`), showing both the full `2^(m-1)` subset sum and the
correct binomial shift `(j : ℝ) ^ (n - u)` on the LHS. -/
theorem unboundedLastWaitingMoment_recurrence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    unboundedLastWaitingMoment μ m ℓ k ξ r n +
        (∑ j ∈ Finset.Icc 1 (m - 2), (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
          ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (j : ℝ) ^ (n - u) *
            unboundedLastWaitingMoment μ m ℓ k ξ r u) -
        alphaCoeff m p (m - 2) *
          ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (n - u) *
            unboundedLastWaitingMoment μ m ℓ k ξ r u =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ ⟨m - 1, by omega⟩ ∉ S),
        (-1 : ℝ) ^ S.card * (∏ i ∈ Sᶜ, p i ^ ℓ i) * (∏ i ∈ S, p i ^ (k i + 1)) *
          ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) *
            ((∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1) : ℕ) : ℝ) ^ (n - u) *
            (unboundedLastWaitingMoment μ m ℓ k ξ (r - 1) u -
              unboundedLastWaitingMoment μ m ℓ k ξ r u) := by
  have hlast : unboundedLastOpt k ⟨m - 1, by omega⟩ = none :=
    unboundedLastOpt_of_not_lt k (by omega : ¬ (m - 1) + 1 < m)
  have hℓkOpt : ∀ i k', unboundedLastOpt k i = some k' → ℓ i ≤ k' := fun i k' hk' ↦ by
    by_cases hi : i.1 + 1 < m
    · rw [unboundedLastOpt_of_lt k hi, Option.some.injEq] at hk'; exact hk' ▸ hℓk i
    · simp [unboundedLastOpt_of_not_lt k hi] at hk'
  have hrec := generalWaitingMoment_recurrence_of_none μ hm hmeas hindep hprob hp_pos hℓ hℓkOpt
    hlast hr n
  have hm_eq : ∀ s t, generalWaitingMoment μ m ℓ (unboundedLastOpt k) ξ s t =
      unboundedLastWaitingMoment μ m ℓ k ξ s t := fun s t ↦ by
    simp only [unboundedLastWaitingMoment_def, unboundedLastWaitingPMF_def,
      generalWaitingMoment_def]
  simp_rw [hm_eq] at hrec
  have hLHS := lhs_internalFactor_moment_sum hm p (unboundedLastWaitingMoment μ m ℓ k ξ) r n
  rw [← hLHS, hrec]
  let D : ℕ := ∑ i : Fin m, match unboundedLastOpt k i with | none => ℓ i | some k' => k' + 1
  let F : ℕ → ℝ := fun d ↦
    ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (d : ℝ) ^ (n - u) *
      (unboundedLastWaitingMoment μ m ℓ k ξ (r - 1) u -
        unboundedLastWaitingMoment μ m ℓ k ξ r u)
  rw [generalRunProdPoly_unboundedLast_eq hm p ℓ k]
  simp_rw [Polynomial.finsetSum_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hdeg_le : ∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1) ≤ D := by
    have hmem := (Finset.mem_filter.mp hS).2
    dsimp only [D]
    have hsplit_D : (∑ i : Fin m,
          match unboundedLastOpt k i with | none => ℓ i | some k' => k' + 1) =
        (∑ i ∈ Sᶜ, match unboundedLastOpt k i with | none => ℓ i | some k' => k' + 1) +
        (∑ i ∈ S, match unboundedLastOpt k i with | none => ℓ i | some k' => k' + 1) :=
      (Finset.sum_compl_add_sum S _).symm
    rw [hsplit_D]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i hi ↦ ?_)
    · by_cases hlt : i.1 + 1 < m
      · rw [unboundedLastOpt_of_lt k hlt]; exact (hℓk i).trans (Nat.le_succ _)
      · rw [unboundedLastOpt_of_not_lt k hlt]
    · have hne : i ≠ ⟨m - 1, by omega⟩ := fun heq ↦ hmem (heq ▸ hi)
      have hlt : i.1 + 1 < m := by
        have hi_lt : i.1 < m := i.isLt
        by_contra hnot
        have hi_eq : i.1 = m - 1 := by omega
        exact hne (Fin.ext (hi_eq.trans (Fin.val_mk _).symm))
      rw [unboundedLastOpt_of_lt k hlt]
  have hsum_d : ∑ d ∈ Finset.range (D + 1),
        (Polynomial.monomial (∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1))
          ((-1 : ℝ) ^ S.card * (∏ i ∈ Sᶜ, p i ^ ℓ i) * (∏ i ∈ S, p i ^ (k i + 1)))).coeff d * F d =
      (-1 : ℝ) ^ S.card * (∏ i ∈ Sᶜ, p i ^ ℓ i) * (∏ i ∈ S, p i ^ (k i + 1)) *
        F (∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1)) := by
    rw [Finset.sum_eq_single (∑ i ∈ Sᶜ, ℓ i + ∑ i ∈ S, (k i + 1))]
    · simp
    · intro d _ hne
      simp [Polynomial.coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg_le)) hnot
  exact hsum_d

/-- Sharp repaired moment recurrence for `atLeastWaitingMoment μ m ℓ ξ r n` (`1 ≤ r`, positive
state probabilities `∀ i, 0 < p i`), with the exact binomial shift `(j : ℝ) ^ (n - u)` on the
LHS and `((∑ i, ℓ i : ℕ) : ℝ) ^ (n - u)` on the RHS. -/
theorem atLeastWaitingMoment_recurrence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (hp_pos : ∀ i, 0 < p i)
    {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    atLeastWaitingMoment μ m ℓ ξ r n +
        (∑ j ∈ Finset.Icc 1 (m - 2), (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
          ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * (j : ℝ) ^ (n - u) *
            atLeastWaitingMoment μ m ℓ ξ r u) -
        alphaCoeff m p (m - 2) *
          ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (n - u) *
            atLeastWaitingMoment μ m ℓ ξ r u =
      (∏ i : Fin m, p i ^ ℓ i) *
        ∑ u ∈ Finset.range (n + 1), (Nat.choose n u : ℝ) * ((∑ i : Fin m, ℓ i : ℕ) : ℝ) ^ (n - u) *
          (atLeastWaitingMoment μ m ℓ ξ (r - 1) u - atLeastWaitingMoment μ m ℓ ξ r u) := by
  have hrec := generalWaitingMoment_recurrence_of_none μ hm hmeas hindep hprob hp_pos hℓ
    (kOpt := fun _ ↦ none) (fun _ _ h ↦ by cases h) rfl hr n
  have hm_eq : ∀ s t, generalWaitingMoment μ m ℓ (fun _ ↦ none) ξ s t =
      atLeastWaitingMoment μ m ℓ ξ s t := fun s t ↦ by
    simp only [atLeastWaitingMoment_def, atLeastWaitingPMF_def, generalWaitingMoment_def]
  simp_rw [hm_eq] at hrec
  have hLHS := lhs_internalFactor_moment_sum hm p (atLeastWaitingMoment μ m ℓ ξ) r n
  have hprod : generalRunProdPoly m p ℓ (fun _ ↦ none) =
      Polynomial.monomial (∑ i : Fin m, ℓ i) (∏ i : Fin m, p i ^ ℓ i) := by
    rw [generalRunProdPoly_def]
    simp only [generalBlockPoly_none]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
        Polynomial.monomial_mul_monomial]
  rw [← hLHS, hrec, hprod]
  rw [Finset.sum_eq_single (∑ i : Fin m, ℓ i)]
  · simp
  · intro d _ hne
    simp [Polynomial.coeff_monomial, hne]
  · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; simp

end ExplicitMomentCorollaries

section Counterexample32ii

private lemma unifThreeState_nonneg : ∀ i : Fin 3, 0 ≤ (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i := by
  intro i; fin_cases i <;> norm_num
private lemma unifThreeState_sum : ∑ i : Fin 3, (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i = 1 := by
  rw [Fin.sum_univ_three]; norm_num

/-- Genuine-carrier counterexample to the printed waiting-time moment recurrence (`DOAUKR.tex`
lines 486–487): on the canonical uniform three-state IID space (`p = ![1 / 3, 1 / 3, 1 / 3]`,
`ℓ = ![1, 1, 1]`, `r = 1`, `n = 2`), the repaired recurrence yields `μ_{1,1} = 18` and
`μ_{1,2} = 540`, whereas the printed LHS and printed `k_i → ∞` RHS evaluate to `-1` and `-24`
respectively (`-1 ≠ -24`). -/
theorem paperCor32ii_counterexample :
    let p : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let μ₃ := multiStateIIDMeasure p
      (fun i ↦ by fin_cases i <;> norm_num [p]) (by rw [Fin.sum_univ_three]; norm_num [p])
    let ξ : ℕ → (ℕ → Fin 3) → Fin 3 := fun t ω ↦ ω t
    let μ := atLeastWaitingMoment μ₃ 3 ![1, 1, 1] ξ
    (μ 1 1 = 18 ∧ μ 1 2 = 540) ∧
      ((μ 1 2 - ∑ u ∈ Finset.range 3, (Nat.choose 2 u : ℝ) * μ 1 u +
          (Nat.factorial 2 / Nat.factorial (2 - 1) : ℝ) * alphaCoeff 3 p 1 * μ 1 (2 - 1) -
          (Nat.factorial 2 / Nat.factorial (2 - 1) : ℝ) * alphaCoeff 3 p 1 *
            ∑ u ∈ Finset.range 3, (Nat.choose 2 u : ℝ) * μ 1 (2 - 1) = -1) ∧
        (-(∏ i : Fin 3, p i ^ (![1, 1, 1] i)) *
            ∑ u ∈ Finset.range 3, (Nat.choose 2 u : ℝ) * ((3 : ℕ) : ℝ) ^ (2 - u) *
              (μ 1 u - μ 0 u) = -24)) ∧
      ((-1 : ℝ) ≠ -24) := by
  intro p μ₃ ξ μ
  have hp_pos : ∀ i : Fin 3, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hℓ : ∀ i : Fin 3, 1 ≤ (![1, 1, 1] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hmeas : ∀ t, Measurable (ξ t) := measurable_multiStateCoord
  have hμ₃ : μ₃ = multiStateIIDMeasure p unifThreeState_nonneg unifThreeState_sum := by congr
  have hindep : iIndepFun ξ μ₃ := by
    rw [hμ₃]; exact iIndepFun_multiStateCoord p unifThreeState_nonneg unifThreeState_sum
  have hprob : ∀ t j, μ₃.real {ω | ξ t ω = j} = p j := by
    rw [hμ₃]; exact measureReal_multiStateCoord_eq p unifThreeState_nonneg unifThreeState_sum
  have ha0 : alphaCoeff 3 p 0 = 1 := alphaCoeff_zero 3 p
  have ha1 : alphaCoeff 3 p 1 = -(1 / 3 : ℝ) := by
    rw [alphaCoeff_def, internalFactorPoly_def]
    have hfilt : (Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ i.1 ∧ i.1 + 1 < 3)) = {1} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.prod_singleton]
    have hp1 : p 1 = 1 / 3 := rfl
    rw [hp1, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
    norm_num
  have hprod : (∏ i : Fin 3, p i ^ (![1, 1, 1] i)) = 1 / 27 := by
    rw [Fin.prod_univ_three]; norm_num [p]
  have hsum_ℓ : ∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) i = 3 := by
    rw [Fin.sum_univ_three]; rfl
  have hμ00 : μ 0 0 = 1 := by simp [μ, atLeastWaitingMoment_zero_left]
  have hμ01 : μ 0 1 = 0 := by simp [μ, atLeastWaitingMoment_zero_left]
  have hμ02 : μ 0 2 = 0 := by simp [μ, atLeastWaitingMoment_zero_left]
  have hμ10 : μ 1 0 = 1 := by
    have heq : μ 1 0 = generalWaitingMoment μ₃ 3 ![1, 1, 1] (fun _ ↦ none) ξ 1 0 := by
      dsimp only [μ]
      rw [atLeastWaitingMoment_def, generalWaitingMoment_def]
      simp_rw [atLeastWaitingPMF_def]
    rw [heq]
    exact generalWaitingMoment_zero_right μ₃ (by decide) hmeas hindep hprob hp_pos hℓ
      (fun _ _ h ↦ by cases h) rfl 1
  have hrec1 := atLeastWaitingMoment_recurrence μ₃ (by decide) hmeas hindep hprob hp_pos hℓ
    (r := 1) le_rfl 1
  have hrec2 := atLeastWaitingMoment_recurrence μ₃ (by decide) hmeas hindep hprob hp_pos hℓ
    (r := 1) le_rfl 2
  change μ 1 1 + (∑ j ∈ Finset.Icc 1 1, (alphaCoeff 3 p j - alphaCoeff 3 p (j - 1)) *
      ∑ u ∈ Finset.range 2, (Nat.choose 1 u : ℝ) * (j : ℝ) ^ (1 - u) * μ 1 u) -
      alphaCoeff 3 p 1 *
        ∑ u ∈ Finset.range 2, (Nat.choose 1 u : ℝ) * ((2 : ℕ) : ℝ) ^ (1 - u) * μ 1 u =
    (∏ i : Fin 3, p i ^ (![1, 1, 1] i)) *
      ∑ u ∈ Finset.range 2, (Nat.choose 1 u : ℝ) *
        ((∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) i : ℕ) : ℝ) ^ (1 - u) * (μ 0 u - μ 1 u) at hrec1
  change μ 1 2 + (∑ j ∈ Finset.Icc 1 1, (alphaCoeff 3 p j - alphaCoeff 3 p (j - 1)) *
      ∑ u ∈ Finset.range 3, (Nat.choose 2 u : ℝ) * (j : ℝ) ^ (2 - u) * μ 1 u) -
      alphaCoeff 3 p 1 *
        ∑ u ∈ Finset.range 3, (Nat.choose 2 u : ℝ) * ((2 : ℕ) : ℝ) ^ (2 - u) * μ 1 u =
    (∏ i : Fin 3, p i ^ (![1, 1, 1] i)) *
      ∑ u ∈ Finset.range 3, (Nat.choose 2 u : ℝ) *
        ((∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ℕ) i : ℕ) : ℝ) ^ (2 - u) * (μ 0 u - μ 1 u) at hrec2
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.sub_self, ha0, ha1, hprod, hsum_ℓ, hμ00, hμ01, hμ02, hμ10] at hrec1 hrec2
  norm_num at hrec1 hrec2
  have h18 : μ 1 1 = 18 := by linarith
  have h540 : μ 1 2 = 540 := by linarith
  refine ⟨⟨h18, h540⟩, ⟨?_, ?_⟩, by norm_num⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha1, hμ10, h18, h540]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hprod, hμ00, hμ01, hμ02,
      hμ10, h18, h540]
    norm_num

end Counterexample32ii

end Papers.arxiv_2410_00571
