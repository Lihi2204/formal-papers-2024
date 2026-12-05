module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia S. Brennan, Alain Goriely, "A
   network aggregation model for the dynamics and treatment of neurodegenerative diseases at the
   brain scale", arXiv:2407.03905 (v1), https://arxiv.org/abs/2407.03905v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_03905.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds
import Papers.arxiv_2407_03905.LocalClearance

/-!
# Therapeutic Strategies: Size-Interval Targeting and Periodic Dosing

Formalization of Section 4 of Georgia S. Brennan and Alain Goriely, *A network aggregation model
for the dynamics and treatment of neurodegenerative diseases at the brain scale*
(`arXiv:2407.03905v1`), proved under standard Lean axioms.

## Main declarations

- **Interval-clearance moment closure**: `intervalClearance_moment_closure`.
- **Exact steady-state interval targeting**: `intervalClearance_steadyCond2`,
  `intervalClearance_steadyCond1`, `intervalClearance_steadyProfile_le_shift`,
  `intervalClearance_steadyMassFactor_lt_shift`, `intervalSteadyMass`, `intervalSteadyMass_def`,
  `intervalSteadyMass_eq_aggMass`, `intervalClearance_existsUnique_steadyMass`,
  `intervalClearance_steadyMass_lt_shift`.
- **Geometric-sum and leading-order truncation analysis**: `geomWeightedSum_closedForm`,
  `geomRatio_lt_iff_div_lt`, `geomWeightedInterval_strictAnti`, `geomIntervalRemoval_strictAnti`,
  `leadingOrderInterval_strictAnti_explicit`, `leadingOrderInterval_strictAnti_eventually`.
- **Periodic exponential dosing and toxicity limit**: `drugClearanceProfile_periodic`,
  `drugClearanceProfile_eq_on_Ico`, `drugClearanceProfile_bounds`,
  `drugClearance_period_integral`, `drugClearance_interval_integral`,
  `drugClearance_cycleAverage_strictAnti_B`, `drugClearance_constantSupply_limit`.

## Source correspondence

Corresponds to `drug_model_paper.tex` (`arXiv:2407.03905v1`):
- Section 4.1 (lines 616–713): `\eqref{eq:cl_interval}`, repaired `\eqref{eq:vivo4Minterval}`
  (summing over $n_0 \le i \le n_1$), fixed-point formulas, geometric-sum closed form, and
  leading-order interval shift inequalities.
- Section 4.2 (lines 715–780): `\eqref{eq:drugprofile}`, toxicity budget `\eqref{constraints}`,
  single-cycle and finite-horizon integrals, cycle-average monotonicity in $B$, and the
  constant-supply limit $B \to 0^+$.
-/

public section

namespace Papers.arxiv_2407_03905

open Filter MeasureTheory Topology

/-! ### Interval Clearance Moment Closure -/

private noncomputable def intervalLocalRhs
    (m0 kN k2 KM kPlus lamA lamDrug : ℝ) (n0 n1 : ℕ)
    (p : ℝ → ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  match k with
  | 0 => -intervalClearance lamA lamDrug n0 n1 2 * p t 2 + kN * m0 ^ 2 -
      2 * kPlus * m0 * p t 2 +
      k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)
  | n + 1 => -intervalClearance lamA lamDrug n0 n1 (n + 3) * p t (n + 3) +
      2 * kPlus * m0 * (p t (n + 2) - p t (n + 3))

private theorem intervalLocal_hasDerivAt {m0 kN k2 KM kPlus lamA lamDrug : ℝ} {n0 n1 : ℕ}
    {p : ℝ → ℕ → ℝ}
    (hp : IsVivoLocalSol m0 kN k2 KM kPlus (intervalClearance lamA lamDrug n0 n1) p)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ p s (k + 2))
      (intervalLocalRhs m0 kN k2 KM kPlus lamA lamDrug n0 n1 p k t) t := by
  rw [isVivoLocalSol_def] at hp
  rcases hp t with ⟨h2, hi⟩
  cases k with
  | zero => exact h2
  | succ n => exact hi (n + 3) (by omega)

private lemma intervalClearance_eq_add_ite (lamA lamDrug : ℝ) (n0 n1 i : ℕ) :
    intervalClearance lamA lamDrug n0 n1 i =
      lamA + if n0 ≤ i ∧ i ≤ n1 then lamDrug else 0 := by
  by_cases h : n0 ≤ i ∧ i ≤ n1 <;> simp [h]

private lemma tsum_ite_interval_eq {n0 n1 : ℕ} (hn0 : 2 ≤ n0) (hn01 : n0 ≤ n1)
    (f : ℕ → ℝ) :
    Summable (fun k : ℕ ↦ if n0 ≤ k + 2 ∧ k + 2 ≤ n1 then f (k + 2) else 0) ∧
      (∑' k : ℕ, if n0 ≤ k + 2 ∧ k + 2 ≤ n1 then f (k + 2) else 0) =
        ∑ i ∈ Finset.Icc n0 n1, f i := by
  let s : Finset ℕ := Finset.Icc (n0 - 2) (n1 - 2)
  have hzero : ∀ k : ℕ, k ∉ s →
      (if n0 ≤ k + 2 ∧ k + 2 ≤ n1 then f (k + 2) else 0) = 0 := fun k hk ↦ by
    simp only [s, Finset.mem_Icc, not_and, not_le] at hk
    split_ifs <;> [omega; rfl]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  have hcongr : ∑ k ∈ s, (if n0 ≤ k + 2 ∧ k + 2 ≤ n1 then f (k + 2) else 0) =
      ∑ k ∈ s, f (k + 2) := Finset.sum_congr rfl fun k hk ↦ by
    simp only [s, Finset.mem_Icc] at hk
    split_ifs <;> [rfl; omega]
  rw [hcongr]
  refine Finset.sum_bij (fun k _ ↦ k + 2)
    (fun k hk ↦ by simp only [s, Finset.mem_Icc] at hk ⊢; omega)
    (fun a _ b _ hab ↦ by omega)
    (fun i hi ↦ ⟨i - 2, by simp only [s, Finset.mem_Icc] at hi ⊢; omega,
      by simp only [Finset.mem_Icc] at hi; omega⟩)
    (fun _ _ ↦ rfl)

private theorem summable_of_local_hasDerivAt
    {f f' : ℕ → ℝ → ℝ}
    (hf : ∀ k t, HasDerivAt (f k) (f' k t) t)
    {t₀ : ℝ} (hs0 : Summable (f · t₀))
    (hdom : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖f' k s‖ ≤ u k) :
    ∀ t : ℝ, Summable (f · t) := by
  let S : Set ℝ := {t | Summable (f · t)}
  have hlocal : ∀ t : ℝ, ∃ r > 0, ∀ s ∈ Set.Ioo (t - r) (t + r),
      Summable (fun k ↦ f k s - f k t) := by
    intro t
    obtain ⟨r, hr, u, hu, hbound⟩ := hdom t
    refine ⟨r, hr, fun s hs ↦ ?_⟩
    have hdiff : ∀ k : ℕ, ‖f k s - f k t‖ ≤ u k * ‖s - t‖ := fun k ↦
      (convex_Ioo (t - r) (t + r)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (hf k x).hasDerivWithinAt)
        (fun x hx ↦ hbound x hx k)
        ⟨by linarith, by linarith⟩ hs
    exact Summable.of_norm_bounded (hu.mul_right ‖s - t‖) hdiff
  have hclopen : IsClopen S := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro t ht
      obtain ⟨r, hr, hsub⟩ := hlocal t
      refine ⟨Set.Ioo (t - r) (t + r), fun s hs hsS ↦ ht ?_, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩
      have heq : (fun k ↦ f k t) = fun k ↦ f k s - (f k s - f k t) := by ext k; ring
      change Summable (fun k ↦ f k t)
      rw [heq]
      exact hsS.sub (hsub s hs)
    · rw [isOpen_iff_forall_mem_open]
      intro t ht
      obtain ⟨r, hr, hsub⟩ := hlocal t
      refine ⟨Set.Ioo (t - r) (t + r), fun s hs ↦ ?_, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
      have heq : (fun k ↦ f k s) = fun k ↦ f k t + (f k s - f k t) := by ext k; ring
      change Summable (fun k ↦ f k s)
      rw [heq]
      exact ht.add (hsub s hs)
  have hS_univ : S = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left (Set.Nonempty.ne_empty ⟨t₀, hs0⟩)
  intro t
  have ht : t ∈ S := hS_univ.symm ▸ Set.mem_univ t
  exact ht

/-- Termwise moment closure for the local size-resolved ODE system under interval-boosted
clearance, recovering the closed number and mass moment equations with finite interval loss
sums over `n0 ≤ i ≤ n1`. -/
theorem intervalClearance_moment_closure
    {m0 kN k2 KM kPlus lamA lamDrug : ℝ} {n0 n1 : ℕ}
    (hn0 : 2 ≤ n0) (hn01 : n0 ≤ n1) {p : ℝ → ℕ → ℝ}
    (hp : IsVivoLocalSol m0 kN k2 KM kPlus (intervalClearance lamA lamDrug n0 n1) p)
    {t₀ : ℝ} (hm0 : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t₀ (k + 2))
    (hdom : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2)) s‖ ≤ u k) :
    ∀ t : ℝ,
      HasDerivAt (fun s ↦ aggNumber (p s))
        (-lamA * aggNumber (p t) - lamDrug * ∑ i ∈ Finset.Icc n0 n1, p t i +
          kN * m0 ^ 2 + k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t ∧
      HasDerivAt (fun s ↦ aggMass (p s))
        (-lamA * aggMass (p t) -
          lamDrug * ∑ i ∈ Finset.Icc n0 n1, (i : ℝ) * p t i +
          2 * kN * m0 ^ 2 + 2 * kPlus * m0 * aggNumber (p t) +
          2 * k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t := by
  let dp := intervalLocalRhs m0 kN k2 KM kPlus lamA lamDrug n0 n1 p
  have hnorm_le : ∀ (k : ℕ) (x : ℝ), ‖x‖ ≤ ‖((k + 2 : ℕ) : ℝ) * x‖ := fun k x ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hmul : ‖x‖ ≤ ((k + 2 : ℕ) : ℝ) * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hk1
    rwa [← Real.norm_of_nonneg (Nat.cast_nonneg (k + 2)), ← norm_mul] at hmul
  have hp0 : Summable fun k : ℕ ↦ p t₀ (k + 2) :=
    Summable.of_norm_bounded hm0.norm fun k ↦ hnorm_le k (p t₀ (k + 2))
  have hdom_m : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖((k + 2 : ℕ) : ℝ) * dp k s‖ ≤ u k := by
    intro t
    obtain ⟨r, hr, u, hu, hbound⟩ := hdom t
    refine ⟨r, hr, u, hu, fun s hs k ↦ ?_⟩
    dsimp [dp]; rw [← (intervalLocal_hasDerivAt hp k s).deriv]; exact hbound s hs k
  have hdom_p : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖dp k s‖ ≤ u k := by
    intro t
    obtain ⟨r, hr, u, hu, hbound⟩ := hdom_m t
    exact ⟨r, hr, u, hu, fun s hs k ↦ (hnorm_le k (dp k s)).trans (hbound s hs k)⟩
  have hp_all : ∀ t : ℝ, Summable fun k : ℕ ↦ p t (k + 2) :=
    summable_of_local_hasDerivAt (f := fun k s ↦ p s (k + 2))
      (fun k s ↦ intervalLocal_hasDerivAt hp k s) hp0 hdom_p
  have hm_all : ∀ t : ℝ, Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2) :=
    summable_of_local_hasDerivAt (f := fun k s ↦ ((k + 2 : ℕ) : ℝ) * p s (k + 2))
      (fun k s ↦ (intervalLocal_hasDerivAt hp k s).const_mul ((k + 2 : ℕ) : ℝ)) hm0 hdom_m
  intro t
  obtain ⟨r, hr, u, hu, hbound_m⟩ := hdom_m t
  have ht_mem : t ∈ Set.Ioo (t - r) (t + r) := ⟨by linarith, by linarith⟩
  have hp_sum := hp_all t
  have hm_sum := hm_all t
  have hP_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ intervalLocal_hasDerivAt hp k y)
    (fun k y hy ↦ (hnorm_le k (dp k y)).trans (hbound_m y hy k))
    ht_mem hp_sum ht_mem
  have hM_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ (intervalLocal_hasDerivAt hp k y).const_mul ((k + 2 : ℕ) : ℝ))
    (fun k y hy ↦ hbound_m y hy k)
    ht_mem hm_sum ht_mem
  have hp_shift : Summable fun n : ℕ ↦ p t (n + 3) := (summable_nat_add_iff 1).2 hp_sum
  have hm_shift : Summable fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) * p t (n + 3) :=
    (summable_nat_add_iff 1).2 hm_sum
  obtain ⟨hP_drug_sum, hP_drug_eq⟩ := tsum_ite_interval_eq hn0 hn01 (fun i ↦ lamDrug * p t i)
  obtain ⟨hM_drug_sum, hM_drug_eq⟩ :=
    tsum_ite_interval_eq hn0 hn01 (fun i ↦ lamDrug * ((i : ℝ) * p t i))
  let drugP : ℕ → ℝ := fun k ↦ if n0 ≤ k + 2 ∧ k + 2 ≤ n1 then lamDrug * p t (k + 2) else 0
  let baseP : ℕ → ℝ := fun k ↦ match k with
    | 0 => kN * m0 ^ 2 - 2 * kPlus * m0 * p t 2 +
        k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)
    | n + 1 => 2 * kPlus * m0 * (p t (n + 2) - p t (n + 3))
  have hbaseP_sum : Summable baseP :=
    (summable_nat_add_iff 1).mp ((hp_sum.sub hp_shift).mul_left (2 * kPlus * m0))
  have hdp_decomp : (fun k ↦ dp k t) =
      fun k ↦ (-lamA * p t (k + 2) - drugP k) + baseP k := by
    ext k; cases k with
    | zero =>
      dsimp [dp, intervalLocalRhs, drugP, baseP]
      rw [intervalClearance_eq_add_ite]; split_ifs <;> ring
    | succ n =>
      dsimp [dp, intervalLocalRhs, drugP, baseP]
      rw [intervalClearance_eq_add_ite]; split_ifs <;> ring
  have hbaseP_eq : (∑' k : ℕ, baseP k) = kN * m0 ^ 2 +
      k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t) := by
    rw [hbaseP_sum.tsum_eq_zero_add]
    have htail : (∑' n : ℕ, baseP (n + 1)) =
        2 * kPlus * m0 * ((∑' n : ℕ, p t (n + 2)) - ∑' n : ℕ, p t (n + 3)) := by
      rw [show (fun n ↦ baseP (n + 1)) = fun n ↦ 2 * kPlus * m0 * (p t (n + 2) - p t (n + 3))
        from rfl, tsum_mul_left, hp_sum.tsum_sub hp_shift]
    rw [htail, hp_sum.tsum_eq_zero_add]; dsimp [baseP]; ring
  have hP_eq : (∑' k : ℕ, dp k t) =
      -lamA * aggNumber (p t) - lamDrug * ∑ i ∈ Finset.Icc n0 n1, p t i +
        kN * m0 ^ 2 + k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t) := by
    rw [hdp_decomp, ((hp_sum.mul_left (-lamA)).sub hP_drug_sum).tsum_add hbaseP_sum,
      (hp_sum.mul_left (-lamA)).tsum_sub hP_drug_sum, tsum_mul_left, hP_drug_eq,
      ← Finset.mul_sum, hbaseP_eq, aggNumber_def]
    ring
  let drugM : ℕ → ℝ := fun k ↦
    if n0 ≤ k + 2 ∧ k + 2 ≤ n1 then lamDrug * (((k + 2 : ℕ) : ℝ) * p t (k + 2)) else 0
  let baseM : ℕ → ℝ := fun k ↦ match k with
    | 0 => 2 * (kN * m0 ^ 2 - 2 * kPlus * m0 * p t 2 +
        k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t))
    | n + 1 => 2 * kPlus * m0 * ((((n + 2 : ℕ) : ℝ) * p t (n + 2) -
        ((n + 3 : ℕ) : ℝ) * p t (n + 3)) + p t (n + 2))
  have hbaseM_sum : Summable baseM :=
    (summable_nat_add_iff 1).mp (((hm_sum.sub hm_shift).add hp_sum).mul_left (2 * kPlus * m0))
  have hdm_decomp : (fun k ↦ ((k + 2 : ℕ) : ℝ) * dp k t) =
      fun k ↦ (-lamA * (((k + 2 : ℕ) : ℝ) * p t (k + 2)) - drugM k) + baseM k := by
    ext k; cases k with
    | zero =>
      dsimp [dp, intervalLocalRhs, drugM, baseM]
      rw [intervalClearance_eq_add_ite]; norm_num; split_ifs <;> ring
    | succ n =>
      dsimp [dp, intervalLocalRhs, drugM, baseM]
      rw [intervalClearance_eq_add_ite]; push_cast; split_ifs <;> ring
  have hbaseM_eq : (∑' k : ℕ, baseM k) = 2 * kN * m0 ^ 2 + 2 * kPlus * m0 * aggNumber (p t) +
      2 * k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t) := by
    rw [hbaseM_sum.tsum_eq_zero_add]
    have htail : (∑' n : ℕ, baseM (n + 1)) = 2 * kPlus * m0 *
        (((∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * p t (n + 2)) -
          ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * p t (n + 3)) + ∑' n : ℕ, p t (n + 2)) := by
      rw [show (fun n ↦ baseM (n + 1)) = fun n ↦ 2 * kPlus * m0 *
          ((((n + 2 : ℕ) : ℝ) * p t (n + 2) - ((n + 3 : ℕ) : ℝ) * p t (n + 3)) +
            p t (n + 2)) from rfl,
        tsum_mul_left, (hm_sum.sub hm_shift).tsum_add hp_sum, hm_sum.tsum_sub hm_shift]
    rw [htail, hm_sum.tsum_eq_zero_add, aggNumber_def,
      show (∑' n : ℕ, ((n + 1 + 2 : ℕ) : ℝ) * p t (n + 1 + 2)) =
        ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * p t (n + 3) from rfl]
    dsimp [baseM]; norm_num; ring
  have hM_eq : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * dp k t) =
      -lamA * aggMass (p t) - lamDrug * ∑ i ∈ Finset.Icc n0 n1, (i : ℝ) * p t i +
        2 * kN * m0 ^ 2 + 2 * kPlus * m0 * aggNumber (p t) +
        2 * k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t) := by
    rw [hdm_decomp, ((hm_sum.mul_left (-lamA)).sub hM_drug_sum).tsum_add hbaseM_sum,
      (hm_sum.mul_left (-lamA)).tsum_sub hM_drug_sum, tsum_mul_left, hM_drug_eq,
      ← Finset.mul_sum, hbaseM_eq, aggMass_def]
    ring
  exact ⟨(funext fun s ↦ aggNumber_def (p s)) ▸ hP_eq ▸ hP_deriv,
    (funext fun s ↦ aggMass_def (p s)) ▸ hM_eq ▸ hM_deriv⟩

/-! ### Exact ODE Smaller-Aggregate Interval Targeting -/

/-- Every interval-boosted clearance profile with positive background clearance and nonnegative
drug increment satisfies the steady-state summability condition. -/
theorem intervalClearance_steadyCond2 {lamA lamDrug kPlus m0 : ℝ} {n0 n1 : ℕ}
    (hlamA : 0 < lamA) (hlamDrug : 0 ≤ lamDrug) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    SteadyCond2 kPlus m0 (intervalClearance lamA lamDrug n0 n1) := by
  rw [steadyCond2_def]
  have hconst := constClearance_steadyCond2 hlamA hkPlus hm0
  rw [steadyCond2_def] at hconst
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) ?_)
    (fun k ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)) hconst
  · exact steadyProfile_nonneg hkPlus.le hm0.le
      (fun i _ ↦ by rw [intervalClearance_eq_add_ite]; split_ifs <;> linarith) _
  · rw [steadyProfile_def, steadyProfile_def]
    refine Finset.prod_le_prod₀
      (fun j _ ↦ by
        rw [stepFactor_def]
        exact div_nonneg (by positivity)
          (by rw [intervalClearance_eq_add_ite]; split_ifs <;> positivity))
      fun j _ ↦ ?_
    rw [stepFactor_def, stepFactor_def]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [intervalClearance_eq_add_ite]; split_ifs <;> linarith

/-- Every interval-boosted clearance profile with positive background clearance and nonnegative
drug increment satisfies the vanishing tail condition. -/
theorem intervalClearance_steadyCond1 {lamA lamDrug kPlus m0 : ℝ} {n0 n1 : ℕ}
    (hlamA : 0 < lamA) (hlamDrug : 0 ≤ lamDrug) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    SteadyCond1 kPlus m0 (intervalClearance lamA lamDrug n0 n1) :=
  steadyCond2_imp_cond1 (intervalClearance_steadyCond2 hlamA hlamDrug hkPlus hm0)

private lemma intervalClearance_steadyProfile_factor {kPlus m0 lamA lamDrug : ℝ}
    (hkPlus : 0 < kPlus) (hm0 : 0 < m0) (hlamA : 0 < lamA) (hlamDrug : 0 ≤ lamDrug)
    {a b : ℕ} (ha : 3 ≤ a) (i : ℕ) :
    steadyProfile kPlus m0 (intervalClearance lamA lamDrug a b) i =
      ((lamA + 2 * kPlus * m0) / (lamA + lamDrug + 2 * kPlus * m0)) ^
        (min i b + 1 - a) *
      steadyProfile kPlus m0 (fun _ ↦ lamA) i := by
  let q := (lamA + 2 * kPlus * m0) / (lamA + lamDrug + 2 * kPlus * m0)
  have hstep : ∀ j : ℕ, stepFactor kPlus m0 (intervalClearance lamA lamDrug a b) j =
      (if a ≤ j ∧ j ≤ b then q else 1) * stepFactor kPlus m0 (fun _ ↦ lamA) j := fun j ↦ by
    rw [stepFactor_def, stepFactor_def]
    by_cases h : a ≤ j ∧ j ≤ b
    · rw [intervalClearance_of_mem h]; dsimp [q]
      have h0 : lamA + 2 * kPlus * m0 ≠ 0 := by positivity
      have h1 : lamA + lamDrug + 2 * kPlus * m0 ≠ 0 := by positivity
      split_ifs; field_simp
    · rw [intervalClearance_of_not_mem h]; split_ifs; rw [one_mul]
  rw [steadyProfile_def, steadyProfile_def]
  have hprod :
      (∏ j ∈ Finset.Icc 3 i, stepFactor kPlus m0 (intervalClearance lamA lamDrug a b) j) =
        (∏ j ∈ Finset.Icc 3 i, if a ≤ j ∧ j ≤ b then q else 1) *
          ∏ j ∈ Finset.Icc 3 i, stepFactor kPlus m0 (fun _ ↦ lamA) j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ hstep j
  have hfilter :
      (Finset.Icc 3 i).filter (fun j ↦ a ≤ j ∧ j ≤ b) = Finset.Icc a (min i b) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    hfilter, Nat.card_Icc]

/-- Shifting the boosted clearance interval strictly upward in aggregate size leaves the
normalized steady-state length profile pointwise larger (and strictly larger across the swept
sizes from `n0` up to `n1 + d - 1`). -/
theorem intervalClearance_steadyProfile_le_shift
    {kPlus m0 lamA lamDrug : ℝ} {n0 n1 d : ℕ}
    (hkPlus : 0 < kPlus) (hm0 : 0 < m0) (hlamA : 0 < lamA) (hlamDrug : 0 < lamDrug)
    (hn0 : 3 ≤ n0) (hn01 : n0 ≤ n1) (hd : 1 ≤ d) :
    (∀ i : ℕ,
      steadyProfile kPlus m0 (intervalClearance lamA lamDrug n0 n1) i ≤
        steadyProfile kPlus m0 (intervalClearance lamA lamDrug (n0 + d) (n1 + d)) i) ∧
    (∀ i : ℕ, n0 ≤ i → i < n1 + d →
      steadyProfile kPlus m0 (intervalClearance lamA lamDrug n0 n1) i <
        steadyProfile kPlus m0 (intervalClearance lamA lamDrug (n0 + d) (n1 + d)) i) := by
  let q := (lamA + 2 * kPlus * m0) / (lamA + lamDrug + 2 * kPlus * m0)
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one (by positivity)]; linarith
  have hbase_pos : ∀ i : ℕ, 0 < steadyProfile kPlus m0 (fun _ ↦ lamA) i :=
    fun i ↦ steadyProfile_pos hkPlus hm0 (fun _ _ ↦ hlamA.le) i
  have hpow_anti : ∀ {m n : ℕ}, m ≤ n → q ^ n ≤ q ^ m := fun {m n} hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => nlinarith [pow_nonneg hq0.le k, pow_succ q k]
  refine ⟨fun i ↦ ?_, fun i hi0 hi1 ↦ ?_⟩
  · rw [intervalClearance_steadyProfile_factor hkPlus hm0 hlamA hlamDrug.le hn0 i,
      intervalClearance_steadyProfile_factor hkPlus hm0 hlamA hlamDrug.le (by omega) i]
    exact mul_le_mul_of_nonneg_right (hpow_anti (by omega)) (hbase_pos i).le
  · rw [intervalClearance_steadyProfile_factor hkPlus hm0 hlamA hlamDrug.le hn0 i,
      intervalClearance_steadyProfile_factor hkPlus hm0 hlamA hlamDrug.le (by omega) i]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)) (hbase_pos i)

/-- Targeting smaller aggregates strictly decreases the steady-state normalized mass factor
relative to targeting a shifted interval of larger aggregates. -/
theorem intervalClearance_steadyMassFactor_lt_shift
    {kPlus m0 lamA lamDrug : ℝ} {n0 n1 d : ℕ}
    (hkPlus : 0 < kPlus) (hm0 : 0 < m0) (hlamA : 0 < lamA) (hlamDrug : 0 < lamDrug)
    (hn0 : 3 ≤ n0) (hn01 : n0 ≤ n1) (hd : 1 ≤ d) :
    steadyMassFactor kPlus m0 (intervalClearance lamA lamDrug n0 n1) <
      steadyMassFactor kPlus m0 (intervalClearance lamA lamDrug (n0 + d) (n1 + d)) := by
  have hs1 := intervalClearance_steadyCond2 (n0 := n0) (n1 := n1) hlamA hlamDrug.le hkPlus hm0
  have hs2 :=
    intervalClearance_steadyCond2 (n0 := n0 + d) (n1 := n1 + d) hlamA hlamDrug.le hkPlus hm0
  rw [steadyCond2_def] at hs1 hs2
  obtain ⟨hle, hlt⟩ :=
    intervalClearance_steadyProfile_le_shift hkPlus hm0 hlamA hlamDrug hn0 hn01 hd
  rw [steadyMassFactor_def, steadyMassFactor_def, aggMass_def, aggMass_def]
  refine Summable.tsum_lt_tsum (i := n0 - 2)
    (fun k ↦ mul_le_mul_of_nonneg_left (hle (k + 2)) (by positivity)) ?_ hs1 hs2
  rw [show n0 - 2 + 2 = n0 by omega]
  exact mul_lt_mul_of_pos_left (hlt n0 le_rfl (by omega)) (by positivity)

/-- Equilibrium total aggregate mass for the interval-boosted clearance model with dimer
clearance $\lambda_2 =
  \mathrm{intervalClearance}(\lambda_a, \lambda_{\mathrm{drug}}, n_0, n_1, 2)$. -/
noncomputable def intervalSteadyMass (k2 KM kPlus m0 lamA lamDrug : ℝ) (n0 n1 : ℕ) : ℝ :=
  Real.sqrt (KM * (-intervalClearance lamA lamDrug n0 n1 2 - 2 * kPlus * m0 +
    k2 * m0 ^ 2 * steadyMassFactor kPlus m0 (intervalClearance lamA lamDrug n0 n1))) /
    Real.sqrt (intervalClearance lamA lamDrug n0 n1 2 + 2 * kPlus * m0)

theorem intervalSteadyMass_def (k2 KM kPlus m0 lamA lamDrug : ℝ) (n0 n1 : ℕ) :
    intervalSteadyMass k2 KM kPlus m0 lamA lamDrug n0 n1 =
      Real.sqrt (KM * (-intervalClearance lamA lamDrug n0 n1 2 - 2 * kPlus * m0 +
        k2 * m0 ^ 2 * steadyMassFactor kPlus m0 (intervalClearance lamA lamDrug n0 n1))) /
        Real.sqrt (intervalClearance lamA lamDrug n0 n1 2 + 2 * kPlus * m0) := by
  rfl

private lemma intervalClearance_steadyMassFactor_pos {lamA lamDrug kPlus m0 : ℝ} {n0 n1 : ℕ}
    (hlamA : 0 < lamA) (hlamDrug : 0 ≤ lamDrug) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    0 < steadyMassFactor kPlus m0 (intervalClearance lamA lamDrug n0 n1) := by
  have hC2 := intervalClearance_steadyCond2 (n0 := n0) (n1 := n1) hlamA hlamDrug hkPlus hm0
  rw [steadyCond2_def] at hC2
  rw [steadyMassFactor_def, aggMass_def, hC2.tsum_eq_zero_add]
  have htail : 0 ≤ ∑' k : ℕ, ((k + 1 + 2 : ℕ) : ℝ) *
      steadyProfile kPlus m0 (intervalClearance lamA lamDrug n0 n1) (k + 1 + 2) :=
    tsum_nonneg fun k ↦ mul_nonneg (by positivity)
      (steadyProfile_nonneg hkPlus.le hm0.le
        (fun i _ ↦ by rw [intervalClearance_eq_add_ite]; split_ifs <;> linarith) _)
  have h0 : ((0 + 2 : ℕ) : ℝ) *
      steadyProfile kPlus m0 (intervalClearance lamA lamDrug n0 n1) (0 + 2) = 2 := by simp
  linarith

/-- Any positive summable steady state of the interval-boosted local system satisfies the
supercriticality condition and has total aggregate mass equal to `intervalSteadyMass`. -/
theorem intervalSteadyMass_eq_aggMass
    {lamA lamDrug kPlus m0 k2 KM : ℝ} {n0 n1 : ℕ}
    (hlamA : 0 < lamA) (hlamDrug : 0 ≤ lamDrug) (hkPlus : 0 < kPlus) (hm0 : 0 < m0)
    (hk2 : 0 < k2) (hKM : 0 < KM) {pStar : ℕ → ℝ}
    (hp_nonneg : ∀ i ≥ 2, 0 ≤ pStar i)
    (hp_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * pStar (k + 2))
    (hM_pos : 0 < aggMass pStar)
    (hsteady : (-intervalClearance lamA lamDrug n0 n1 2 * pStar 2 -
        2 * kPlus * m0 * pStar 2 +
        k2 * satFactor KM (aggMass pStar) * m0 ^ 2 * aggMass pStar = 0) ∧
      (∀ i ≥ 3, -intervalClearance lamA lamDrug n0 n1 i * pStar i +
        2 * kPlus * m0 * (pStar (i - 1) - pStar i) = 0)) :
    SteadyCond3 k2 kPlus m0 (intervalClearance lamA lamDrug n0 n1) ∧
      aggMass pStar = intervalSteadyMass k2 KM kPlus m0 lamA lamDrug n0 n1 := by
  have hlam_pos : ∀ i ≥ 2, 0 < intervalClearance lamA lamDrug n0 n1 i := fun i _ ↦ by
    rw [intervalClearance_eq_add_ite]; split_ifs <;> linarith
  obtain ⟨_, hC3, hprof, hp2⟩ := (vivo_steady_state_iff hlam_pos hkPlus hm0 hk2 hKM
    hp_nonneg hp_sum hM_pos).mp hsteady
  have hDelta_pos := intervalClearance_steadyMassFactor_pos (n0 := n0) (n1 := n1)
    hlamA hlamDrug hkPlus hm0
  have hM_eq : aggMass pStar =
      steadyMassFactor kPlus m0 (intervalClearance lamA lamDrug n0 n1) * pStar 2 := by
    rw [aggMass_def, steadyMassFactor_def, aggMass_def, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by rw [hprof (k + 2) (by omega)]; ring
  refine ⟨hC3, ?_⟩
  rw [hM_eq, hp2, intervalSteadyMass_def]
  field_simp [hDelta_pos.ne']

/-- Under supercriticality, the interval-boosted local system admits a positive summable steady
state whose total aggregate mass is uniquely given by `intervalSteadyMass`. -/
theorem intervalClearance_existsUnique_steadyMass
    {lamA lamDrug kPlus m0 k2 KM : ℝ} {n0 n1 : ℕ}
    (hlamA : 0 < lamA) (hlamDrug : 0 ≤ lamDrug) (hkPlus : 0 < kPlus) (hm0 : 0 < m0)
    (hk2 : 0 < k2) (hKM : 0 < KM)
    (hC3 : SteadyCond3 k2 kPlus m0 (intervalClearance lamA lamDrug n0 n1)) :
    (∃ pStar : ℕ → ℝ,
      (∀ i ≥ 2, 0 ≤ pStar i) ∧
      Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * pStar (k + 2)) ∧
      0 < aggMass pStar ∧
      (-intervalClearance lamA lamDrug n0 n1 2 * pStar 2 - 2 * kPlus * m0 * pStar 2 +
        k2 * satFactor KM (aggMass pStar) * m0 ^ 2 * aggMass pStar = 0) ∧
      (∀ i ≥ 3, -intervalClearance lamA lamDrug n0 n1 i * pStar i +
        2 * kPlus * m0 * (pStar (i - 1) - pStar i) = 0)) ∧
    (∀ pStar : ℕ → ℝ,
      (∀ i ≥ 2, 0 ≤ pStar i) →
      Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * pStar (k + 2)) →
      0 < aggMass pStar →
      (-intervalClearance lamA lamDrug n0 n1 2 * pStar 2 - 2 * kPlus * m0 * pStar 2 +
        k2 * satFactor KM (aggMass pStar) * m0 ^ 2 * aggMass pStar = 0) →
      (∀ i ≥ 3, -intervalClearance lamA lamDrug n0 n1 i * pStar i +
        2 * kPlus * m0 * (pStar (i - 1) - pStar i) = 0) →
      aggMass pStar = intervalSteadyMass k2 KM kPlus m0 lamA lamDrug n0 n1) := by
  let lam := intervalClearance lamA lamDrug n0 n1
  have hlam_pos : ∀ i ≥ 2, 0 < lam i := fun i _ ↦ by
    dsimp [lam]; rw [intervalClearance_eq_add_ite]; split_ifs <;> linarith
  have hC2 := intervalClearance_steadyCond2 (n0 := n0) (n1 := n1) hlamA hlamDrug hkPlus hm0
  have hDelta_pos := intervalClearance_steadyMassFactor_pos (n0 := n0) (n1 := n1)
    hlamA hlamDrug hkPlus hm0
  have hrad_pos : 0 < -lam 2 - 2 * kPlus * m0 + k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam := by
    simpa [steadyCond3_def] using hC3
  let p2 : ℝ := Real.sqrt (KM * (-lam 2 - 2 * kPlus * m0 +
    k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam)) /
    (steadyMassFactor kPlus m0 lam * Real.sqrt (lam 2 + 2 * kPlus * m0))
  have hp2_pos : 0 < p2 := div_pos (Real.sqrt_pos.mpr (mul_pos hKM hrad_pos))
    (mul_pos hDelta_pos (Real.sqrt_pos.mpr (by have := hlam_pos 2 le_rfl; positivity)))
  let pStar : ℕ → ℝ := fun i ↦ steadyProfile kPlus m0 lam i * p2
  have hp_nn : ∀ i ≥ 2, 0 ≤ pStar i := fun i _ ↦ mul_nonneg
    (steadyProfile_nonneg hkPlus.le hm0.le (fun j hj ↦ (hlam_pos j hj).le) i) hp2_pos.le
  have hp_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * pStar (k + 2) := by
    have hC2' := hC2; rw [steadyCond2_def] at hC2'
    rw [show (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * pStar (k + 2)) =
      fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 lam (k + 2)) * p2 by
        ext k; dsimp [pStar]; ring]
    exact hC2'.mul_right p2
  have hM_pos : 0 < aggMass pStar := by
    rw [show aggMass pStar = steadyMassFactor kPlus m0 lam * p2 by
      rw [aggMass_def, steadyMassFactor_def, aggMass_def, ← tsum_mul_right]
      exact tsum_congr fun k ↦ by dsimp [pStar]; ring]
    exact mul_pos hDelta_pos hp2_pos
  have hpStar2 : pStar 2 = p2 := by dsimp [pStar]; simp
  have hsteady := (vivo_steady_state_iff hlam_pos hkPlus hm0 hk2 hKM hp_nn hp_sum hM_pos).mpr
    ⟨hC2, hC3, fun i _ ↦ by dsimp [pStar]; simp, hpStar2⟩
  refine ⟨⟨pStar, hp_nn, hp_sum, hM_pos, hsteady.1, hsteady.2⟩,
    fun q hq_nn hq_sum hqM hq1 hq2 ↦ ?_⟩
  exact (intervalSteadyMass_eq_aggMass hlamA hlamDrug hkPlus hm0 hk2 hKM
    hq_nn hq_sum hqM ⟨hq1, hq2⟩).2

/-- Whenever the interval-targeted clearance profile `(n0, n1)` is supercritical, shifting the
interval upward to `(n0 + d, n1 + d)` preserves supercriticality and strictly increases the
equilibrium toxic mass. -/
theorem intervalClearance_steadyMass_lt_shift
    {k2 KM kPlus m0 lamA lamDrug : ℝ} {n0 n1 d : ℕ}
    (hk2 : 0 < k2) (hKM : 0 < KM) (hkPlus : 0 < kPlus) (hm0 : 0 < m0)
    (hlamA : 0 < lamA) (hlamDrug : 0 < lamDrug)
    (hn0 : 3 ≤ n0) (hn01 : n0 ≤ n1) (hd : 1 ≤ d)
    (hC3 : SteadyCond3 k2 kPlus m0 (intervalClearance lamA lamDrug n0 n1)) :
    SteadyCond3 k2 kPlus m0 (intervalClearance lamA lamDrug (n0 + d) (n1 + d)) ∧
      intervalSteadyMass k2 KM kPlus m0 lamA lamDrug n0 n1 <
        intervalSteadyMass k2 KM kPlus m0 lamA lamDrug (n0 + d) (n1 + d) := by
  have hDelta_lt := intervalClearance_steadyMassFactor_lt_shift
    hkPlus hm0 hlamA hlamDrug hn0 hn01 hd
  rw [steadyCond3_def, intervalClearance_of_not_mem (by omega : ¬ (n0 ≤ 2 ∧ 2 ≤ n1))] at hC3
  have hk2m_pos : 0 < k2 * m0 ^ 2 := by positivity
  have hrad_lt :
      -lamA - 2 * kPlus * m0 +
        k2 * m0 ^ 2 * steadyMassFactor kPlus m0 (intervalClearance lamA lamDrug n0 n1) <
      -lamA - 2 * kPlus * m0 +
        k2 * m0 ^ 2 * steadyMassFactor kPlus m0
          (intervalClearance lamA lamDrug (n0 + d) (n1 + d)) := by
    linarith [mul_lt_mul_of_pos_left hDelta_lt hk2m_pos]
  have hC3_shift :
      SteadyCond3 k2 kPlus m0 (intervalClearance lamA lamDrug (n0 + d) (n1 + d)) := by
    rw [steadyCond3_def, intervalClearance_of_not_mem (by omega : ¬ (n0 + d ≤ 2 ∧ 2 ≤ n1 + d))]
    linarith
  refine ⟨hC3_shift, ?_⟩
  rw [intervalSteadyMass_def, intervalSteadyMass_def,
    intervalClearance_of_not_mem (by omega : ¬ (n0 ≤ 2 ∧ 2 ≤ n1)),
    intervalClearance_of_not_mem (by omega : ¬ (n0 + d ≤ 2 ∧ 2 ≤ n1 + d))]
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left hrad_lt hKM)) (Real.sqrt_pos.mpr (by positivity))

/-! ### Geometric-Sum Truncation Analysis -/

private lemma geomWeightedStep (a lam : ℝ) (ha : 0 < a) (hlam : 0 < lam) (n : ℕ) :
    ((a + lam) / lam ^ 2) * ((a + lam * (n : ℝ)) * (a / (a + lam)) ^ n -
      (a + lam * ((n + 1 : ℕ) : ℝ)) * (a / (a + lam)) ^ (n + 1)) =
      (n : ℝ) * (a / (a + lam)) ^ n := by
  rw [pow_succ (a / (a + lam)) n]
  have hden : a + lam ≠ 0 := by positivity
  have hlam_ne : lam ≠ 0 := hlam.ne'
  rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
  have hlin : ((a + lam) / lam ^ 2) * ((a + lam * (n : ℝ)) -
      (a + lam * ((n : ℝ) + 1)) * (a / (a + lam))) = (n : ℝ) := by field_simp; ring
  calc ((a + lam) / lam ^ 2) * ((a + lam * (n : ℝ)) * (a / (a + lam)) ^ n -
        (a + lam * ((n : ℝ) + 1)) * ((a / (a + lam)) ^ n * (a / (a + lam))))
      = (((a + lam) / lam ^ 2) * ((a + lam * (n : ℝ)) -
          (a + lam * ((n : ℝ) + 1)) * (a / (a + lam)))) * (a / (a + lam)) ^ n := by ring
    _ = (n : ℝ) * (a / (a + lam)) ^ n := by rw [hlin]

/-- Exact closed form for the weighted geometric sum `∑ k ∈ [n1, n2], k * (a / (a + lam)) ^ k`. -/
theorem geomWeightedSum_closedForm {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    {n1 n2 : ℕ} (hn : n1 ≤ n2) :
    ∑ k ∈ Finset.Icc n1 n2, (k : ℝ) * (a / (a + lam)) ^ k =
      ((a + lam) / lam ^ 2) *
        ((a + lam * (n1 : ℝ)) * (a / (a + lam)) ^ n1 -
          (a + lam * ((n2 + 1 : ℕ) : ℝ)) * (a / (a + lam)) ^ (n2 + 1)) := by
  induction n2, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    exact (geomWeightedStep a lam ha hlam n1).symm
  | succ m hm ih =>
    have hIcc : Finset.Icc n1 (m + 1) = insert (m + 1) (Finset.Icc n1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, ← geomWeightedStep a lam ha hlam (m + 1)]
    ring

/-- Equivalence between the geometric-ratio threshold `a / (a + lam) < n1 / (n1 + 1)` and the
clearance lower bound `a / n1 < lam` for `a = 2 * kPlus * m0`. -/
theorem geomRatio_lt_iff_div_lt {kPlus m0 lam : ℝ} {n1 : ℕ}
    (hkPlus : 0 < kPlus) (hm0 : 0 < m0) (hlam : 0 < lam) (hn1 : 1 ≤ n1) :
    2 * kPlus * m0 / (2 * kPlus * m0 + lam) < (n1 : ℝ) / ((n1 + 1 : ℕ) : ℝ) ↔
      2 * kPlus * m0 / (n1 : ℝ) < lam := by
  have ha : 0 < 2 * kPlus * m0 := by positivity
  have hn1_pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hn1s_pos : (0 : ℝ) < ((n1 + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) hn1s_pos, div_lt_iff₀ hn1_pos]
  push_cast
  constructor <;> intro h <;> nlinarith

private lemma weightedRatio_mul_lt {r : ℝ} {n1 k : ℕ} (hn1 : 1 ≤ n1) (hk : n1 ≤ k)
    (hr : r < (n1 : ℝ) / ((n1 + 1 : ℕ) : ℝ)) : ((k + 1 : ℕ) : ℝ) * r < (k : ℝ) := by
  have hks_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hrat : (n1 : ℝ) / ((n1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hks_pos]
    push_cast
    have : (n1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  rw [mul_comm, ← lt_div_iff₀ hks_pos]
  exact lt_of_lt_of_le hr hrat

private lemma sum_Icc_shift_lt {f : ℕ → ℝ} {n1 n2 d : ℕ}
    (hn12 : n1 ≤ n2) (hd : 1 ≤ d) (hstep : ∀ k : ℕ, n1 ≤ k → f (k + 1) < f k) :
    ∑ k ∈ Finset.Icc (n1 + d) (n2 + d), f k < ∑ k ∈ Finset.Icc n1 n2, f k := by
  have hshift_lt : ∀ m ≥ 1, ∀ k ≥ n1, f (k + m) < f k := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => exact hstep
    | succ m hm ih => exact fun k hk ↦ (hstep (k + m) (by omega)).trans (ih k hk)
  have hsum_shift :
      ∑ k ∈ Finset.Icc n1 n2, f (k + d) = ∑ k ∈ Finset.Icc (n1 + d) (n2 + d), f k :=
    Finset.sum_bij (fun k _ ↦ k + d)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun a _ b _ hab ↦ by omega)
      (fun j hj ↦ ⟨j - d, by simp only [Finset.mem_Icc] at hj ⊢; omega,
        by simp only [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ rfl)
  rw [← hsum_shift]
  refine Finset.sum_lt_sum_of_nonempty ⟨n1, Finset.mem_Icc.mpr ⟨le_rfl, hn12⟩⟩ fun k hk ↦ ?_
  exact hshift_lt d hd k (Finset.mem_Icc.mp hk).1

/-- Shifting an interval `[n1, n2]` (`n1 ≥ 1`) upward strictly decreases the weighted geometric
sum `∑ k, k * r ^ k` whenever `r = 2 k+ m0 / (2 k+ m0 + lam) < n1 / (n1 + 1)`. -/
theorem geomWeightedInterval_strictAnti {kPlus m0 lam : ℝ} {n1 n2 d : ℕ}
    (hkPlus : 0 < kPlus) (hm0 : 0 < m0) (hlam : 0 < lam)
    (hn1 : 1 ≤ n1) (hn12 : n1 ≤ n2) (hd : 1 ≤ d)
    (hr : 2 * kPlus * m0 / (2 * kPlus * m0 + lam) < (n1 : ℝ) / ((n1 + 1 : ℕ) : ℝ)) :
    ∑ k ∈ Finset.Icc (n1 + d) (n2 + d),
        (k : ℝ) * (2 * kPlus * m0 / (2 * kPlus * m0 + lam)) ^ k <
      ∑ k ∈ Finset.Icc n1 n2,
        (k : ℝ) * (2 * kPlus * m0 / (2 * kPlus * m0 + lam)) ^ k := by
  let r := 2 * kPlus * m0 / (2 * kPlus * m0 + lam)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  refine sum_Icc_shift_lt hn12 hd fun k hk ↦ ?_
  have hmul := weightedRatio_mul_lt hn1 hk hr
  rw [pow_succ']
  nlinarith [pow_pos hr_pos k]

/-- Shifting an interval `[n1, n2]` of aggregate sizes (`n1 ≥ 2`) upward strictly decreases
the constant-clearance equilibrium interval mass `∑ k ∈ [n1, n2], k * Δ_k` whenever
`2 k+ m0 / (2 k+ m0 + lam) < n1 / (n1 + 1)`. -/
theorem geomIntervalRemoval_strictAnti {kPlus m0 lam : ℝ} {n1 n2 d : ℕ}
    (hkPlus : 0 < kPlus) (hm0 : 0 < m0) (hlam : 0 < lam)
    (hn1 : 2 ≤ n1) (hn12 : n1 ≤ n2) (hd : 1 ≤ d)
    (hr : 2 * kPlus * m0 / (2 * kPlus * m0 + lam) < (n1 : ℝ) / ((n1 + 1 : ℕ) : ℝ)) :
    ∑ k ∈ Finset.Icc (n1 + d) (n2 + d),
        (k : ℝ) * steadyProfile kPlus m0 (fun _ ↦ lam) k <
      ∑ k ∈ Finset.Icc n1 n2,
        (k : ℝ) * steadyProfile kPlus m0 (fun _ ↦ lam) k := by
  let r := 2 * kPlus * m0 / (2 * kPlus * m0 + lam)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hprof : ∀ k : ℕ, 2 ≤ k → steadyProfile kPlus m0 (fun _ ↦ lam) k = r ^ (k - 2) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [steadyProfile_succ kPlus m0 (fun _ ↦ lam) hm, ih, stepFactor_def,
        show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ']
      congr 1; dsimp [r]; rw [add_comm lam (2 * kPlus * m0)]
  refine sum_Icc_shift_lt hn12 hd fun k hk ↦ ?_
  rw [hprof (k + 1) (by omega), hprof k (hn1.trans hk),
    show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']
  have hmul := weightedRatio_mul_lt (by omega : 1 ≤ n1) hk hr
  nlinarith [pow_pos hr_pos (k - 2)]

/-- Explicit sufficient condition on `ξ > 0` for the leading-order truncation comparison
`(n1 + d) ξ^(n1 + d) - (n2 + d) ξ^(n2 + d) < n1 ξ^n1 - n2 ξ^n2`. -/
theorem leadingOrderInterval_strictAnti_explicit {n1 n2 d : ℕ} {xi : ℝ}
    (hn1 : 1 ≤ n1) (hn12 : n1 < n2) (hd : 1 ≤ d) (hxi : 0 < xi)
    (hcond : (n1 + d : ℝ) * xi ^ d + (n2 : ℝ) * xi ^ (n2 - n1) < (n1 : ℝ)) :
    (n1 + d : ℝ) * xi ^ (n1 + d) - (n2 + d : ℝ) * xi ^ (n2 + d) <
      (n1 : ℝ) * xi ^ n1 - (n2 : ℝ) * xi ^ n2 := by
  have hmul := mul_lt_mul_of_pos_right hcond (pow_pos hxi n1)
  have hexp1 : xi ^ d * xi ^ n1 = xi ^ (n1 + d) := by rw [← pow_add, add_comm]
  have hexp2 : xi ^ (n2 - n1) * xi ^ n1 = xi ^ n2 := by
    rw [← pow_add, Nat.sub_add_cancel hn12.le]
  have htail_pos : 0 < (n2 + d : ℝ) * xi ^ (n2 + d) := by
    have hn2_pos : (0 : ℝ) < n2 := by exact_mod_cast (by omega : 0 < n2)
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  nlinarith [hexp1, hexp2, hmul]

/-- For sufficiently small `ξ > 0`, shifting an interval `[n1, n2]` upward strictly decreases
the leading-order geometric truncation `n1 ξ^n1 - n2 ξ^n2`. -/
theorem leadingOrderInterval_strictAnti_eventually {n1 n2 d : ℕ}
    (hn1 : 1 ≤ n1) (hn12 : n1 < n2) (hd : 1 ≤ d) :
    ∃ xi0 > 0, ∀ xi ∈ Set.Ioo (0 : ℝ) xi0,
      (n1 + d : ℝ) * xi ^ (n1 + d) - (n2 + d : ℝ) * xi ^ (n2 + d) <
        (n1 : ℝ) * xi ^ n1 - (n2 : ℝ) * xi ^ n2 := by
  have hn1_pos : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast (by omega : 0 < n1)
  have hn2_pos : (0 : ℝ) < (n2 : ℝ) := by exact_mod_cast (by omega : 0 < n2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hden_pos : 0 < (n1 + d : ℝ) + (n2 : ℝ) := by positivity
  refine ⟨min 1 ((n1 : ℝ) / ((n1 + d : ℝ) + (n2 : ℝ))), lt_min zero_lt_one
    (div_pos hn1_pos hden_pos), fun xi ⟨hxi_pos, hxi_lt⟩ ↦ ?_⟩
  have hxi1 : xi < 1 := lt_of_lt_of_le hxi_lt (min_le_left _ _)
  have hxi_bnd : xi < (n1 : ℝ) / ((n1 + d : ℝ) + (n2 : ℝ)) :=
    lt_of_lt_of_le hxi_lt (min_le_right _ _)
  have hpow_le : ∀ {m : ℕ}, 1 ≤ m → xi ^ m ≤ xi := fun {m} hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k _ ih => rw [pow_succ]; nlinarith
  have hmul : ((n1 + d : ℝ) + (n2 : ℝ)) * xi < (n1 : ℝ) := by
    linarith [(lt_div_iff₀ hden_pos).mp hxi_bnd]
  have hcond : (n1 + d : ℝ) * xi ^ d + (n2 : ℝ) * xi ^ (n2 - n1) < (n1 : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left (hpow_le hd) (by positivity : 0 ≤ (n1 + d : ℝ)),
      mul_le_mul_of_nonneg_left (hpow_le (by omega : 1 ≤ n2 - n1)) hn2_pos.le]
  exact leadingOrderInterval_strictAnti_explicit hn1 hn12 hd hxi_pos hcond

/-! ### Periodic Exponential Dosing Profile and Toxicity Constraint -/

/-- The exponential drug clearance profile is periodic with period `B` whenever `B ≠ 0`. -/
theorem drugClearanceProfile_periodic (lamDrug A : ℝ) {B : ℝ} (hB : B ≠ 0) (lamA : ℝ) :
    Function.Periodic (drugClearanceProfile lamDrug A B lamA) B := fun t ↦ by
  rw [drugClearanceProfile_def, drugClearanceProfile_def, add_div, div_self hB,
    Int.fract_add_one]

/-- On each dosing interval `[k B, (k + 1) B)`, the periodic drug clearance profile simplifies
to `lamDrug * exp (-A * (t - k * B)) + lamA`. -/
theorem drugClearanceProfile_eq_on_Ico (lamDrug A : ℝ) {B : ℝ} (hB : 0 < B) (lamA : ℝ)
    (k : ℤ) {t : ℝ} (ht : t ∈ Set.Ico ((k : ℝ) * B) (((k : ℝ) + 1) * B)) :
    drugClearanceProfile lamDrug A B lamA t =
      lamDrug * Real.exp (-A * (t - (k : ℝ) * B)) + lamA := by
  rw [drugClearanceProfile_def]
  have hk : ⌊t / B⌋ = k := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hB).mpr ht.1, (div_lt_iff₀ hB).mpr ht.2⟩
  rw [show B * Int.fract (t / B) = t - (k : ℝ) * B by
    rw [← Int.self_sub_floor, hk]; field_simp [hB.ne']]

/-- Uniform pointwise upper and lower bounds on the periodic exponential drug clearance profile
for `B > 0`, `A ≥ 0`, and `lamDrug ≥ 0`. -/
theorem drugClearanceProfile_bounds {lamDrug A B : ℝ} (hB : 0 < B) (hA : 0 ≤ A)
    (hlam : 0 ≤ lamDrug) (lamA t : ℝ) :
    lamA + lamDrug * Real.exp (-A * B) ≤ drugClearanceProfile lamDrug A B lamA t ∧
      drugClearanceProfile lamDrug A B lamA t ≤ lamA + lamDrug := by
  rw [drugClearanceProfile_def]
  have h0 : 0 ≤ B * Int.fract (t / B) := mul_nonneg hB.le (Int.fract_nonneg _)
  have h1 : B * Int.fract (t / B) ≤ B := mul_le_of_le_one_right hB.le (Int.fract_lt_one _).le
  have hexp_lo := Real.exp_le_exp.mpr (by nlinarith : -A * B ≤ -A * (B * Int.fract (t / B)))
  have hexp_hi := Real.exp_le_one_iff.mpr (by nlinarith : -A * (B * Int.fract (t / B)) ≤ 0)
  constructor <;> nlinarith

private lemma drugClearance_ae_eq_exp_on_Ioc (lamDrug A : ℝ) {B b : ℝ}
    (hB : 0 < B) (hb0 : 0 ≤ b) (hbB : b ≤ B) (lamA : ℝ) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 b →
      drugClearanceProfile lamDrug A B lamA t = lamDrug * Real.exp (-A * t) + lamA := by
  have hne : ∀ᵐ t ∂volume, t ≠ b := compl_mem_ae_iff.mpr (Real.volume_singleton)
  filter_upwards [hne] with t ht hmem
  rw [Set.uIoc_of_le hb0] at hmem
  have htIco : t ∈ Set.Ico (((0 : ℤ) : ℝ) * B) ((((0 : ℤ) : ℝ) + 1) * B) := by
    simp only [Int.cast_zero, zero_mul, zero_add, one_mul, Set.mem_Ico]
    exact ⟨hmem.1.le, (lt_of_le_of_ne hmem.2 ht).trans_le hbB⟩
  simpa using drugClearanceProfile_eq_on_Ico lamDrug A hB lamA 0 htIco

private lemma drugClearance_intervalIntegrable (lamDrug A : ℝ) {B : ℝ} (hB : 0 < B)
    (lamA a₁ a₂ : ℝ) :
    IntervalIntegrable (drugClearanceProfile lamDrug A B lamA) volume a₁ a₂ := by
  have hint_cont : IntervalIntegrable (fun t : ℝ ↦ lamDrug * Real.exp (-A * t) + lamA)
      volume 0 B := (by fun_prop : Continuous fun t : ℝ ↦ lamDrug * Real.exp (-A * t) + lamA)
        |>.intervalIntegrable 0 B
  have h0B : IntervalIntegrable (drugClearanceProfile lamDrug A B lamA) volume 0 B := by
    refine hint_cont.congr_ae ?_
    change ∀ᵐ t ∂volume.restrict (Set.uIoc 0 B),
      lamDrug * Real.exp (-A * t) + lamA = drugClearanceProfile lamDrug A B lamA t
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [drugClearance_ae_eq_exp_on_Ioc lamDrug A hB hB.le le_rfl lamA] with t ht hm
    exact (ht hm).symm
  exact (drugClearanceProfile_periodic lamDrug A hB.ne' lamA).intervalIntegrable₀ hB.ne' h0B a₁ a₂

private lemma drugClearance_integral_of_le (lamDrug : ℝ) {A B b : ℝ}
    (hA : A ≠ 0) (hB : 0 < B) (hb0 : 0 ≤ b) (hbB : b ≤ B) :
    ∫ t in (0 : ℝ)..b, drugClearanceProfile lamDrug A B 0 t =
      (lamDrug / A) * (1 - Real.exp (-A * b)) := by
  have hcongr : ∫ t in (0 : ℝ)..b, drugClearanceProfile lamDrug A B 0 t =
      ∫ t in (0 : ℝ)..b, lamDrug * Real.exp (-A * t) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [drugClearance_ae_eq_exp_on_Ioc lamDrug A hB hb0 hbB 0] with t ht hmem
      simpa using ht hmem)
  rw [hcongr]
  let F : ℝ → ℝ := fun t ↦ -(lamDrug / A) * Real.exp (-A * t)
  have hderiv : ∀ x ∈ Set.uIcc 0 b, HasDerivAt F (lamDrug * Real.exp (-A * x)) x := fun x _ ↦ by
    have hexp : HasDerivAt (fun t ↦ Real.exp (-A * t)) (-A * Real.exp (-A * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-A)).exp
    simpa only [F, show -(lamDrug / A) * (-A * Real.exp (-A * x)) =
        lamDrug * Real.exp (-A * x) by field_simp] using
      hexp.const_mul (-(lamDrug / A))
  have hint : IntervalIntegrable (fun t : ℝ ↦ lamDrug * Real.exp (-A * t)) volume 0 b :=
    (by fun_prop : Continuous fun t : ℝ ↦ lamDrug * Real.exp (-A * t)).intervalIntegrable 0 b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; rw [mul_zero, Real.exp_zero]; ring

/-- Integral of the drug-induced clearance increment over one full dosing period `[0, B]`. -/
theorem drugClearance_period_integral (lamDrug : ℝ) {A B : ℝ} (hA : A ≠ 0) (hB : 0 < B) :
    ∫ t in (0 : ℝ)..B, drugClearanceProfile lamDrug A B 0 t =
      (lamDrug / A) * (1 - Real.exp (-A * B)) :=
  drugClearance_integral_of_le lamDrug hA hB hB.le le_rfl

/-- Exact integral of the drug-induced clearance increment over `[0, tMax]` split into `N` full
periods of length `B` and a remainder `r = B * Int.fract (tMax / B)`. -/
theorem drugClearance_interval_integral (lamDrug : ℝ) {A B tMax : ℝ}
    (hA : A ≠ 0) (hB : 0 < B) (htMax : 0 ≤ tMax) :
    let N : ℕ := Int.toNat ⌊tMax / B⌋
    let r : ℝ := B * Int.fract (tMax / B)
    ∫ t in (0 : ℝ)..tMax, drugClearanceProfile lamDrug A B 0 t =
      (lamDrug / A) * ((N : ℝ) * (1 - Real.exp (-A * B)) + (1 - Real.exp (-A * r))) := by
  intro N r
  let f := drugClearanceProfile lamDrug A B 0
  have hper := drugClearanceProfile_periodic lamDrug A hB.ne' 0
  have hint := drugClearance_intervalIntegrable lamDrug A hB 0
  have hN_int : (N : ℤ) = ⌊tMax / B⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg htMax hB.le))
  have hsplit_tMax : (N : ℝ) * B + r = tMax := by
    dsimp [r]; rw [show (N : ℝ) = ((N : ℤ) : ℝ) from rfl, hN_int, ← Int.self_sub_floor]
    field_simp [hB.ne']; ring
  have hr0 : 0 ≤ r := mul_nonneg hB.le (Int.fract_nonneg _)
  have hrB : r ≤ B := mul_le_of_le_one_right hB.le (Int.fract_lt_one _).le
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 ((N : ℝ) * B)) (hint ((N : ℝ) * B) ((N : ℝ) * B + r))
  rw [hsplit_tMax] at hadj
  have hfull : ∫ t in (0 : ℝ)..((N : ℝ) * B), f t = (N : ℝ) * ∫ t in (0 : ℝ)..B, f t := by
    simpa [zsmul_eq_mul] using hper.intervalIntegral_add_zsmul_eq (N : ℤ) 0 hint
  have hrem : ∫ t in ((N : ℝ) * B)..tMax, f t = ∫ t in (0 : ℝ)..r, f t := by
    have hcomp := intervalIntegral.integral_comp_add_right f ((N : ℝ) * B) (a := 0) (b := r)
    simp only [zero_add] at hcomp
    rw [← hsplit_tMax, add_comm ((N : ℝ) * B) r, ← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simpa [nsmul_eq_mul] using (hper.nsmul N) t
  rw [← hadj, hfull, hrem, drugClearance_period_integral lamDrug hA hB,
    drugClearance_integral_of_le lamDrug hA hB hr0 hrB]
  ring

/-- For fixed `A > 0` and `lamDrug > 0`, the single-period average drug-induced clearance
`(1 / B) * ∫ t in 0..B, drugClearanceProfile lamDrug A B 0 t` is strictly decreasing in the
dosing period `B > 0` and converges to `lamDrug` as `B → 0⁺`. -/
theorem drugClearance_cycleAverage_strictAnti_B {A lamDrug : ℝ}
    (hA : 0 < A) (hlam : 0 < lamDrug) :
    StrictAntiOn
      (fun B ↦ (1 / B) * ∫ t in (0 : ℝ)..B, drugClearanceProfile lamDrug A B 0 t)
      (Set.Ioi 0) ∧
    Tendsto
      (fun B ↦ (1 / B) * ∫ t in (0 : ℝ)..B, drugClearanceProfile lamDrug A B 0 t)
      (𝓝[>] 0) (nhds lamDrug) := by
  let g : ℝ → ℝ := fun x ↦ (1 - Real.exp (-x)) / x
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (continuousOn_const.sub (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).continuousOn).div
      continuousOn_id fun _ hx ↦ (Set.mem_Ioi.mp hx).ne'
  have hg_deriv : ∀ x ∈ interior (Set.Ioi (0 : ℝ)), deriv g x < 0 := fun x hx ↦ by
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have hexp_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using ((hasDerivAt_id x).neg).exp
      simpa only [zero_sub, neg_neg] using h1.const_sub 1
    have hq : HasDerivAt g ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
      hexp_d.div (hasDerivAt_id x) hx_pos.ne'
    rw [hq.deriv]
    have hprod : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hx_pos.ne') (Real.exp_pos (-x))
    rw [hprod] at hmul
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hx_pos)
  have hg_anti := strictAntiOn_of_deriv_neg (convex_Ioi 0) hg_cont hg_deriv
  have havg_eq : ∀ B ∈ Set.Ioi (0 : ℝ),
      (1 / B) * ∫ t in (0 : ℝ)..B, drugClearanceProfile lamDrug A B 0 t = lamDrug * g (A * B) :=
    fun B hB ↦ by
      have hB_pos : 0 < B := hB
      rw [drugClearance_period_integral lamDrug hA.ne' hB_pos]
      dsimp [g]; field_simp [hA.ne', hB_pos.ne']
  refine ⟨fun B₁ hB₁ B₂ hB₂ hlt ↦ ?_, ?_⟩
  · dsimp only; rw [havg_eq B₁ hB₁, havg_eq B₂ hB₂]
    exact mul_lt_mul_of_pos_left
      (hg_anti (mul_pos hA hB₁) (mul_pos hA hB₂) (mul_lt_mul_of_pos_left hlt hA)) hlam
  · have hlow : Tendsto (fun B : ℝ ↦ lamDrug / (1 + A * B)) (𝓝[>] 0) (nhds lamDrug) := by
      have hcont : ContinuousAt (fun B : ℝ ↦ lamDrug / (1 + A * B)) 0 :=
        continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with B hB
      have hB_pos : 0 < B := hB
      have hAB_pos : 0 < A * B := mul_pos hA hB_pos
      rw [havg_eq B hB]
      have hexp_le : Real.exp (-(A * B)) ≤ (1 + A * B)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (A * B)])
      have hsub : A * B / (1 + A * B) ≤ 1 - Real.exp (-(A * B)) := by
        have : A * B / (1 + A * B) = 1 - (1 + A * B)⁻¹ := by field_simp; ring
        linarith
      have hle : 1 / (1 + A * B) ≤ g (A * B) := by
        dsimp [g]; rw [div_le_div_iff₀ (by positivity) hAB_pos]
        nlinarith [show A * B / (1 + A * B) * (1 + A * B) = A * B by field_simp]
      nlinarith [show lamDrug / (1 + A * B) = lamDrug * (1 / (1 + A * B)) by ring]
    · filter_upwards [self_mem_nhdsWithin] with B hB
      have hB_pos : 0 < B := hB
      have hAB_pos : 0 < A * B := mul_pos hA hB_pos
      rw [havg_eq B hB]
      have hle : g (A * B) ≤ 1 := by
        dsimp [g]
        exact (div_le_one hAB_pos).mpr (by linarith [Real.add_one_le_exp (-(A * B))])
      nlinarith

/-- Under the integrated toxicity constraint over `[0, tMax]`, the optimal clearance amplitude
`CMax / I(B)` is well defined for all `B > 0`, converges to `CMax / tMax` as `B → 0⁺`, and
drives the periodic clearance profile uniformly on `ℝ` toward the constant-supply profile
`CMax / tMax + lamA`. -/
theorem drugClearance_constantSupply_limit {A tMax CMax : ℝ}
    (hA : 0 < A) (htMax : 0 < tMax) (hCMax : 0 ≤ CMax) :
    let I : ℝ → ℝ := fun B ↦ ∫ t in (0 : ℝ)..tMax, Real.exp (-A * (B * Int.fract (t / B)))
    let lamDrugOpt : ℝ → ℝ := fun B ↦ CMax / I B
    (∀ B : ℝ, 0 < B → 0 < I B) ∧
    Tendsto I (𝓝[>] 0) (nhds tMax) ∧
    (∀ B : ℝ, 0 < B →
      ∫ t in (0 : ℝ)..tMax, drugClearanceProfile (lamDrugOpt B) A B 0 t = CMax) ∧
    Tendsto lamDrugOpt (𝓝[>] 0) (nhds (CMax / tMax)) ∧
    (∀ (lamA : ℝ) {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ B ∈ Set.Ioo (0 : ℝ) δ, ∀ t : ℝ,
      |drugClearanceProfile (lamDrugOpt B) A B lamA t - (CMax / tMax + lamA)| < ε) := by
  intro I lamDrugOpt
  have hI_bounds : ∀ B : ℝ, 0 < B → tMax * Real.exp (-A * B) ≤ I B ∧ I B ≤ tMax := fun B hB ↦ by
    have hInt_prof : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-A * (B * Int.fract (t / B))))
        volume 0 tMax := by
      rw [show (fun t : ℝ ↦ Real.exp (-A * (B * Int.fract (t / B)))) =
        drugClearanceProfile 1 A B 0 by ext t; simp [drugClearanceProfile_def]]
      exact drugClearance_intervalIntegrable 1 A hB 0 0 tMax
    have hlo_pt : ∀ t ∈ Set.Icc (0 : ℝ) tMax,
        Real.exp (-A * B) ≤ Real.exp (-A * (B * Int.fract (t / B))) := fun t _ ↦ by
      simpa only [drugClearanceProfile_def, zero_add, add_zero, one_mul] using
        (drugClearanceProfile_bounds hB hA.le zero_le_one 0 t).1
    have hhi_pt : ∀ t ∈ Set.Icc (0 : ℝ) tMax,
        Real.exp (-A * (B * Int.fract (t / B))) ≤ (1 : ℝ) := fun t _ ↦ by
      simpa only [drugClearanceProfile_def, zero_add, add_zero, one_mul] using
        (drugClearanceProfile_bounds hB hA.le zero_le_one 0 t).2
    have hlo := intervalIntegral.integral_mono_on htMax.le
      (continuous_const.intervalIntegrable 0 tMax) hInt_prof hlo_pt
    have hhi := intervalIntegral.integral_mono_on htMax.le
      hInt_prof (continuous_const.intervalIntegrable 0 tMax) hhi_pt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hI_pos : ∀ B : ℝ, 0 < B → 0 < I B := fun B hB ↦
    lt_of_lt_of_le (mul_pos htMax (Real.exp_pos _)) (hI_bounds B hB).1
  have hI_tend : Tendsto I (𝓝[>] 0) (nhds tMax) := by
    have hlow : Tendsto (fun B : ℝ ↦ tMax * Real.exp (-A * B)) (𝓝[>] 0) (nhds tMax) := by
      simpa using ((by fun_prop : Continuous fun B : ℝ ↦ tMax * Real.exp (-A * B)).tendsto 0)
        |>.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with B hB; exact (hI_bounds B hB).1
    · filter_upwards [self_mem_nhdsWithin] with B hB; exact (hI_bounds B hB).2
  have hconstraint : ∀ B : ℝ, 0 < B →
      ∫ t in (0 : ℝ)..tMax, drugClearanceProfile (lamDrugOpt B) A B 0 t = CMax := fun B hB ↦ by
    rw [show (fun t : ℝ ↦ drugClearanceProfile (lamDrugOpt B) A B 0 t) =
      fun t : ℝ ↦ lamDrugOpt B * Real.exp (-A * (B * Int.fract (t / B))) by
        ext t; simp [drugClearanceProfile_def], intervalIntegral.integral_const_mul]
    dsimp [lamDrugOpt]; exact div_mul_cancel₀ CMax (hI_pos B hB).ne'
  have hlam_tend : Tendsto lamDrugOpt (𝓝[>] 0) (nhds (CMax / tMax)) :=
    tendsto_const_nhds.div hI_tend htMax.ne'
  refine ⟨hI_pos, hI_tend, hconstraint, hlam_tend, fun lamA {ε} hε ↦ ?_⟩
  let err : ℝ → ℝ := fun B ↦
    lamDrugOpt B * (1 - Real.exp (-A * B)) + |lamDrugOpt B - CMax / tMax|
  have herr_tend : Tendsto err (𝓝[>] 0) (nhds 0) := by
    have hexp : Tendsto (fun B : ℝ ↦ 1 - Real.exp (-A * B)) (𝓝[>] 0) (nhds 0) := by
      simpa using ((by fun_prop : Continuous fun B : ℝ ↦ 1 - Real.exp (-A * B)).tendsto 0)
        |>.mono_left nhdsWithin_le_nhds
    have hdiff : Tendsto (fun B : ℝ ↦ |lamDrugOpt B - CMax / tMax|) (𝓝[>] 0) (nhds 0) := by
      simpa only [sub_self, abs_zero] using
        (hlam_tend.sub (tendsto_const_nhds (x := CMax / tMax))).abs
    simpa only [mul_zero, add_zero] using (hlam_tend.mul hexp).add hdiff
  obtain ⟨δ, hδ_pos, hδ_err⟩ :=
    (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (herr_tend.eventually (Iio_mem_nhds hε))
  refine ⟨δ, hδ_pos, fun B hB t ↦ ?_⟩
  have hlam_nn : 0 ≤ lamDrugOpt B := div_nonneg hCMax (hI_pos B hB.1).le
  have hexp_bnd := drugClearanceProfile_bounds hB.1 hA.le zero_le_one 0 t
  simp only [drugClearanceProfile_def, zero_add, add_zero, one_mul] at hexp_bnd
  have hdiff_exp : |Real.exp (-A * (B * Int.fract (t / B))) - 1| ≤ 1 - Real.exp (-A * B) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_bnd.2)]; linarith [hexp_bnd.1]
  have hbound_t : |drugClearanceProfile (lamDrugOpt B) A B lamA t - (CMax / tMax + lamA)| ≤
      err B := by
    rw [drugClearanceProfile_def, show lamDrugOpt B * Real.exp (-A * (B * Int.fract (t / B))) +
      lamA - (CMax / tMax + lamA) =
      lamDrugOpt B * (Real.exp (-A * (B * Int.fract (t / B))) - 1) +
        (lamDrugOpt B - CMax / tMax) by ring]
    calc |lamDrugOpt B * (Real.exp (-A * (B * Int.fract (t / B))) - 1) +
          (lamDrugOpt B - CMax / tMax)|
        ≤ |lamDrugOpt B * (Real.exp (-A * (B * Int.fract (t / B))) - 1)| +
            |lamDrugOpt B - CMax / tMax| := abs_add_le _ _
      _ = lamDrugOpt B * |Real.exp (-A * (B * Int.fract (t / B))) - 1| +
            |lamDrugOpt B - CMax / tMax| := by rw [abs_mul, abs_of_nonneg hlam_nn]
      _ ≤ lamDrugOpt B * (1 - Real.exp (-A * B)) + |lamDrugOpt B - CMax / tMax| := by gcongr
  exact lt_of_le_of_lt hbound_t (hδ_err hB)

end Papers.arxiv_2407_03905
