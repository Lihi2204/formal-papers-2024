module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Fred Espen Benth, Giulia
   Pucci, "Installation of renewable capacities to meet emission targets and demand under
   uncertainty", arXiv:2407.05774, https://arxiv.org/abs/2407.05774. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05774.TwoInterventions
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Case III: Multiple Renewable Capacity Interventions

Formalizes Section 5 (`\eqref{Nintervention}`, `\eqref{800}`, `\eqref{5}`, `\eqref{6}`, and
`Theorem` at line 803) of Agram, Benth, and Pucci (`arXiv:2407.05774`):

* **`N`-intervention emissions (`\eqref{800}`)**: `multiIntEmissions` and its exact linear
  reduction `e_F (T D - V ∑_{i=1}^N (T - t_i) ξ_i)` under `D ≥ (∑_{i=1}^N ξ_i) V`.
* **First-order stationarity collapse (`\eqref{5}`, `\eqref{6}`)**:
  `multiInt_firstOrder_stationary_collapse` showing that every interior critical point satisfies
  `t̂_i = T - 1 / ρ` for all `i = 1, …, N`.
* **Global optimality of a single intervention (`Theorem 5.1`, line 803)**:
  `multiInt_reduces_to_single_global` and `theorem5_1_multiInterventions_optimal_is_single`,
  proving via `N`-point Jensen convexity of `reducedCost` on `(-∞, T)` and discrete
  Cauchy–Schwarz that for any `N ≥ 1`, any feasible `N`-intervention schedule is outperformed by
  the optimal single intervention `(t̂, ξ̂_ε)` of Theorem 3.1, with strict inequality whenever
  two positive expansions are scheduled at distinct times.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2407_05774

/-- Multi-intervention accumulated emissions `E(T)` for `n` deterministic intervention times
`times : Fin n → ℝ` and capacities `caps : Fin n → ℝ` under time-independent demand `D` and
capacity factor `V`. -/
def multiIntEmissions {Ω : Type*} (e_F T : ℝ) {n : ℕ} (times caps : Fin n → ℝ)
    (D V : Ω → ℝ) (ω : Ω) : ℝ :=
  e_F * ∫ s in (0 : ℝ)..T,
    max (D ω - (∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ s), caps i) * V ω) 0

/-- Unfolding lemma for `multiIntEmissions`. -/
theorem multiIntEmissions_def {Ω : Type*} (e_F T : ℝ) {n : ℕ} (times caps : Fin n → ℝ)
    (D V : Ω → ℝ) (ω : Ω) :
    multiIntEmissions e_F T times caps D V ω =
      e_F * ∫ s in (0 : ℝ)..T,
        max (D ω - (∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ s), caps i) * V ω) 0 := rfl

private lemma intervalIntegrable_indicator_ge {t T c : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s : ℝ ↦ if t ≤ s then c else 0) volume 0 T := by
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ if t ≤ s then c else 0) volume 0 t := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    change ∀ᵐ s ∂volume.restrict (uIoc 0 t), (0 : ℝ) = if t ≤ s then c else 0
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le ht0]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hne hs
    have hnot : ¬ (t ≤ s) := not_le.mpr (lt_of_le_of_ne hs.2 hne)
    simp [hnot]
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ if t ≤ s then c else 0) volume t T := by
    refine (intervalIntegrable_const (c := c)).congr_ae ?_
    change ∀ᵐ s ∂volume.restrict (uIoc t T), c = if t ≤ s then c else 0
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le htT]
    filter_upwards with s hs
    simp [hs.1.le]
  exact hint1.trans hint2

private lemma intervalIntegral_indicator_ge {t T c : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫ s in (0 : ℝ)..T, if t ≤ s then c else 0) = (T - t) * c := by
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ if t ≤ s then c else 0) volume 0 t := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    change ∀ᵐ s ∂volume.restrict (uIoc 0 t), (0 : ℝ) = if t ≤ s then c else 0
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le ht0]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hne hs
    have hnot : ¬ (t ≤ s) := not_le.mpr (lt_of_le_of_ne hs.2 hne)
    simp [hnot]
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ if t ≤ s then c else 0) volume t T := by
    refine (intervalIntegrable_const (c := c)).congr_ae ?_
    change ∀ᵐ s ∂volume.restrict (uIoc t T), c = if t ≤ s then c else 0
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le htT]
    filter_upwards with s hs
    simp [hs.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : (∫ s in (0 : ℝ)..t, if t ≤ s then c else 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
    rw [Set.uIoc_of_le ht0]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hne hs
    have hnot : ¬ (t ≤ s) := not_le.mpr (lt_of_le_of_ne hs.2 hne)
    simp [hnot]
  have h2 : (∫ s in t..T, if t ≤ s then c else 0) = (T - t) * c := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ c)]
    · simp [smul_eq_mul]
    · rw [Set.uIoc_of_le htT]
      filter_upwards with s hs
      simp [hs.1.le]
  rw [h1, h2, zero_add]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert k s' hk ih =>
    have hfk := hf k (Finset.mem_insert_self k s')
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hk] using hfk.add hfs

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hk ih =>
    simp only [Finset.sum_insert hk]
    have hfk : IntervalIntegrable (f k) volume a b := hf k (Finset.mem_insert_self k s')
    have hfs : IntervalIntegrable (fun x ↦ ∑ i ∈ s', f i x) volume a b :=
      intervalIntegrable_finset_sum s' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add hfk hfs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- When total renewable generation `(∑ i, caps i) * V ω` cannot exceed demand `D ω` (with
`0 ≤ times i ≤ T`, `0 ≤ caps i`, and `0 ≤ V ω`), `multiIntEmissions` simplifies to
`e_F (T D - V ∑_{i=1}^n (T - t_i) ξ_i)` (`\eqref{800}`). -/
theorem multiIntEmissions_eq_linear {Ω : Type*} (e_F T : ℝ) {n : ℕ} (times caps : Fin n → ℝ)
    (D V : Ω → ℝ) (ω : Ω)
    (ht : ∀ i, 0 ≤ times i ∧ times i ≤ T) (hcaps : ∀ i, 0 ≤ caps i)
    (hV : 0 ≤ V ω) (hDV : (∑ i, caps i) * V ω ≤ D ω) :
    multiIntEmissions e_F T times caps D V ω =
      e_F * (T * D ω - V ω * ∑ i, (T - times i) * caps i) := by
  rw [multiIntEmissions_def]
  have hcongr : ∀ s ∈ uIcc (0 : ℝ) T,
      max (D ω - (∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ s), caps i) * V ω) 0 =
        D ω - ∑ i : Fin n, if times i ≤ s then caps i * V ω else 0 := by
    intro s _
    have hsum_le : (∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ s), caps i) ≤ ∑ i, caps i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ ↦ hcaps i)
    have hnonneg : 0 ≤ D ω - (∑ i ∈ Finset.univ.filter (fun i ↦ times i ≤ s), caps i) * V ω := by
      nlinarith
    rw [max_eq_left hnonneg, Finset.sum_mul, Finset.sum_filter]
  rw [intervalIntegral.integral_congr hcongr]
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ D ω) volume 0 T := intervalIntegrable_const
  have hint_sum : IntervalIntegrable
      (fun s : ℝ ↦ ∑ i : Fin n, if times i ≤ s then caps i * V ω else 0) volume 0 T :=
    intervalIntegrable_finset_sum Finset.univ fun i _ ↦
      intervalIntegrable_indicator_ge (ht i).1 (ht i).2
  rw [intervalIntegral.integral_sub hint_const hint_sum,
    intervalIntegral_finset_sum Finset.univ fun i _ ↦
      intervalIntegrable_indicator_ge (ht i).1 (ht i).2]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hsum_eval : (∑ i : Fin n, ∫ s in (0 : ℝ)..T, if times i ≤ s then caps i * V ω else 0) =
      V ω * ∑ i : Fin n, (T - times i) * caps i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_indicator_ge (ht i).1 (ht i).2]
    ring
  rw [hsum_eval]

/-- **Section 5 First-Order Stationarity Collapse (`\eqref{5}`, `\eqref{6}`, lines 822–838)**:
for any interior critical point with `0 < ρ`, `t₀ ≠ T`, and `caps i ≠ 0` for `i ≠ 0`, equations
`\eqref{5}` and `\eqref{6}` force `t_i = T - 1 / ρ` for every `i ≠ 0`. -/
theorem multiInt_firstOrder_stationary_collapse {ρ T : ℝ} {n : ℕ} [NeZero n]
    {times caps : Fin n → ℝ}
    (hρ : 0 < ρ) (ht0 : times 0 ≠ T)
    (hcaps : ∀ i : Fin n, i ≠ 0 → caps i ≠ 0)
    (hfoc_t : ∀ i : Fin n, i ≠ 0 →
      (1 / (T - times 0)) * caps i * Real.exp (-ρ * times 0) -
      ρ * caps i * Real.exp (-ρ * times i) = 0)
    (hfoc_xi : ∀ i : Fin n, i ≠ 0 →
      Real.exp (-ρ * times i) -
        (1 / (T - times 0)) * (T - times i) * Real.exp (-ρ * times 0) = 0) :
    ∀ i : Fin n, i ≠ 0 → times i = T - 1 / ρ := by
  intro i hi
  have ht1_ne : T - times 0 ≠ 0 := sub_ne_zero.mpr ht0.symm
  have hexp0_ne : Real.exp (-ρ * times 0) ≠ 0 := (Real.exp_pos _).ne'
  have h1 := hfoc_t i hi
  have h2 := hfoc_xi i hi
  have hexp_i : Real.exp (-ρ * times i) =
      (1 / ((T - times 0) * ρ)) * Real.exp (-ρ * times 0) := by
    have h1' : caps i * ((1 / (T - times 0)) * Real.exp (-ρ * times 0) -
        ρ * Real.exp (-ρ * times i)) = 0 := by
      convert h1 using 1
      ring
    have h1'' : (1 / (T - times 0)) * Real.exp (-ρ * times 0) -
        ρ * Real.exp (-ρ * times i) = 0 :=
      (mul_eq_zero.mp h1').resolve_left (hcaps i hi)
    have h1''' : ρ * Real.exp (-ρ * times i) =
        (1 / (T - times 0)) * Real.exp (-ρ * times 0) := by linarith
    calc
      Real.exp (-ρ * times i) = (ρ * Real.exp (-ρ * times i)) / ρ := by field_simp [hρ.ne']
      _ = ((1 / (T - times 0)) * Real.exp (-ρ * times 0)) / ρ := by rw [h1''']
      _ = (1 / ((T - times 0) * ρ)) * Real.exp (-ρ * times 0) := by
        field_simp [ht1_ne, hρ.ne']
  rw [hexp_i] at h2
  have h3 : (1 / (T - times 0)) * (1 / ρ - (T - times i)) *
      Real.exp (-ρ * times 0) = 0 := by
    rw [← h2]
    field_simp [ht1_ne, hρ.ne']
  have h4 : (1 / (T - times 0)) * (1 / ρ - (T - times i)) = 0 :=
    (mul_eq_zero.mp h3).resolve_right hexp0_ne
  have h5 : 1 / ρ - (T - times i) = 0 :=
    (mul_eq_zero.mp h4).resolve_left (one_div_ne_zero ht1_ne)
  linarith

/-- Feasibility predicate for an `n`-intervention schedule `(times, caps)` under total
capacity constraint `∑ i, caps i ≤ ξ_M` and quantile target `∑ i, (T - times i) * caps i = z_ε`. -/
def FeasibleMultiInterventions (T ξ_M z_ε : ℝ) {n : ℕ} (times caps : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ times i ∧ times i ≤ T) ∧ (∀ i, 0 ≤ caps i) ∧ (∑ i, caps i ≤ ξ_M) ∧
    (∑ i, (T - times i) * caps i = z_ε)

/-- Characterization of `FeasibleMultiInterventions`. -/
@[simp]
theorem feasibleMultiInterventions_iff (T ξ_M z_ε : ℝ) {n : ℕ} (times caps : Fin n → ℝ) :
    FeasibleMultiInterventions T ξ_M z_ε times caps ↔
      (∀ i, 0 ≤ times i ∧ times i ≤ T) ∧ (∀ i, 0 ≤ caps i) ∧ (∑ i, caps i ≤ ξ_M) ∧
        (∑ i, (T - times i) * caps i = z_ε) := Iff.rfl

/-- **Global `n`-point Jensen + Cauchy–Schwarz reduction**: for any `n : ℕ` and any feasible
`n`-intervention schedule `(times, caps)`, the quantile-weighted intervention time
`t̄ = (∑ i, (T - times i) * caps i * times i) / z_ε` and consolidated capacity
`ξ̄ = z_ε / (T - t̄)` form a feasible single intervention whose cost is at most
`∑ i, oneIntCost κ ρ (times i) (caps i)`, with strict inequality whenever two positive
expansions occur at distinct times. -/
theorem multiInt_reduces_to_single_global {κ ρ T ξ_M z_ε : ℝ} (hκ : 0 < κ) (hz : 0 < z_ε)
    {n : ℕ} {times caps : Fin n → ℝ}
    (hfeas : FeasibleMultiInterventions T ξ_M z_ε times caps) :
    let u : Fin n → ℝ := fun i ↦ (T - times i) * caps i
    let t_bar := (∑ i, u i * times i) / z_ε
    let ξ_bar := z_ε / (T - t_bar)
    FeasibleOneIntervention T ξ_M z_ε t_bar ξ_bar ∧
      oneIntCost κ ρ t_bar ξ_bar ≤ ∑ i, oneIntCost κ ρ (times i) (caps i) ∧
      (∀ i j, i ≠ j → 0 < caps i → 0 < caps j → times i ≠ times j →
        oneIntCost κ ρ t_bar ξ_bar < ∑ k, oneIntCost κ ρ (times k) (caps k)) := by
  intro u t_bar ξ_bar
  rcases hfeas with ⟨ht_mem, hcaps0, hξsum, hbind⟩
  have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦ mul_nonneg (by linarith [(ht_mem i).2]) (hcaps0 i)
  have husum : ∑ i, u i = z_ε := hbind
  have hTt_bar : T - t_bar = (∑ i, (T - times i) * u i) / z_ε := by
    dsimp only [t_bar]
    rw [sub_div' hz.ne', ← husum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcs : z_ε ^ 2 ≤ (∑ i, caps i) * (∑ i, (T - times i) * u i) := by
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt (caps i)) (fun i ↦ Real.sqrt (caps i) * (T - times i))
    have hlhs : (∑ i : Fin n, Real.sqrt (caps i) * (Real.sqrt (caps i) * (T - times i))) = z_ε := by
      rw [← husum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq : Real.sqrt (caps i) * Real.sqrt (caps i) = caps i :=
        Real.mul_self_sqrt (hcaps0 i)
      calc
        Real.sqrt (caps i) * (Real.sqrt (caps i) * (T - times i)) =
            (Real.sqrt (caps i) * Real.sqrt (caps i)) * (T - times i) := by ring
        _ = caps i * (T - times i) := by rw [hsq]
        _ = u i := by dsimp only [u]; ring
    have hrhs1 : (∑ i : Fin n, Real.sqrt (caps i) ^ 2) = ∑ i, caps i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hcaps0 i)
    have hrhs2 : (∑ i : Fin n, (Real.sqrt (caps i) * (T - times i)) ^ 2) =
        ∑ i, (T - times i) * u i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        (Real.sqrt (caps i) * (T - times i)) ^ 2 =
            Real.sqrt (caps i) ^ 2 * (T - times i) ^ 2 := by ring
        _ = caps i * (T - times i) ^ 2 := by rw [Real.sq_sqrt (hcaps0 i)]
        _ = (T - times i) * u i := by dsimp only [u]; ring
    rw [hlhs, hrhs1, hrhs2] at hcs_raw
    exact hcs_raw
  have hsum_pos : 0 < ∑ i, caps i := by
    by_contra hle
    push Not at hle
    have hzero : ∑ i, caps i = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hcaps0 i)
    rw [hzero, zero_mul] at hcs
    nlinarith [sq_pos_of_pos hz]
  have hTt_bar_pos : 0 < T - t_bar := by
    rw [hTt_bar]
    refine div_pos ?_ hz
    by_contra hle
    push Not at hle
    have hle0 : (∑ i, caps i) * (∑ i, (T - times i) * u i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hsum_pos.le hle
    nlinarith [sq_pos_of_pos hz]
  have hξ_bar_le : ξ_bar ≤ ξ_M := by
    refine le_trans ?_ hξsum
    dsimp only [ξ_bar]
    rw [div_le_iff₀ hTt_bar_pos, hTt_bar]
    have hmul : (∑ i, caps i) * ((∑ i, (T - times i) * u i) / z_ε) =
        ((∑ i, caps i) * (∑ i, (T - times i) * u i)) / z_ε := (mul_div_assoc _ _ _).symm
    rw [hmul, le_div_iff₀ hz]
    nlinarith
  have ht_bar_nonneg : 0 ≤ t_bar := by
    dsimp only [t_bar]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_nonneg i) (ht_mem i).1) hz.le
  have hfeas_bar : FeasibleOneIntervention T ξ_M z_ε t_bar ξ_bar := by
    refine ⟨ht_bar_nonneg, by linarith, div_pos hz hTt_bar_pos, hξ_bar_le, ?_⟩
    dsimp only [ξ_bar]
    exact mul_div_cancel₀ z_ε hTt_bar_pos.ne'
  have hcost_bar : oneIntCost κ ρ t_bar ξ_bar = reducedCost κ ρ T z_ε t_bar :=
    oneIntCost_eq_reducedCost κ ρ T z_ε t_bar ξ_bar (sub_pos.mp hTt_bar_pos) hfeas_bar.2.2.2.2
  let S_lt := Finset.univ.filter (fun i : Fin n ↦ times i < T)
  let S_ge := Finset.univ.filter (fun i : Fin n ↦ ¬ (times i < T))
  have hu_ge_zero : ∀ i ∈ S_ge, u i = 0 := by
    intro i hi
    simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have hTeq : times i = T := le_antisymm (ht_mem i).2 hi
    simp [u, hTeq]
  have hsum_u_lt : ∑ i ∈ S_lt, u i = z_ε := by
    rw [← husum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ times i < T)]
    have h0 : ∑ i ∈ S_ge, u i = 0 := Finset.sum_eq_zero hu_ge_zero
    dsimp only [S_lt, S_ge] at h0 ⊢
    linarith
  have hsum_ut_lt : ∑ i ∈ S_lt, u i * times i = t_bar * z_ε := by
    have hsplit : ∑ i : Fin n, u i * times i =
        (∑ i ∈ S_lt, u i * times i) + (∑ i ∈ S_ge, u i * times i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ times i < T)
        (fun i ↦ u i * times i)).symm
    have h0 : ∑ i ∈ S_ge, u i * times i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hu_ge_zero i hi, zero_mul]
    dsimp only [t_bar]
    rw [div_mul_cancel₀ _ hz.ne', hsplit, h0, add_zero]
  let w : Fin n → ℝ := fun i ↦ u i / z_ε
  have hw_nonneg : ∀ i ∈ S_lt, 0 ≤ w i := fun i _ ↦ div_nonneg (hu_nonneg i) hz.le
  have hw_sum : ∑ i ∈ S_lt, w i = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, hsum_u_lt, div_self hz.ne']
  have ht_comb : ∑ i ∈ S_lt, w i * times i = t_bar := by
    dsimp only [w]
    have h1 : (∑ i ∈ S_lt, (u i / z_ε) * times i) = (∑ i ∈ S_lt, u i * times i) / z_ε := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hsum_ut_lt, mul_div_cancel_right₀ _ hz.ne']
  have hS_lt_mem : ∀ i ∈ S_lt, times i ∈ Iio T := by
    intro i hi
    simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  have hterm_lt : ∀ i ∈ S_lt,
      oneIntCost κ ρ (times i) (caps i) = w i * reducedCost κ ρ T z_ε (times i) := by
    intro i hi
    have hiT : times i < T := hS_lt_mem i hi
    have hne : T - times i ≠ 0 := sub_ne_zero.mpr hiT.ne'
    rw [oneIntCost_def, reducedCost_def]
    dsimp only [w, u]
    field_simp [hz.ne', hne]
  have hconv := strictConvexOn_reducedCost (ρ := ρ) (T := T) hκ hz
  have hjen_le : reducedCost κ ρ T z_ε t_bar ≤
      ∑ i ∈ S_lt, w i * reducedCost κ ρ T z_ε (times i) := by
    rw [← ht_comb]
    simpa only [smul_eq_mul] using hconv.convexOn.map_sum_le hw_nonneg hw_sum hS_lt_mem
  have hsum_split : ∑ i : Fin n, oneIntCost κ ρ (times i) (caps i) =
      (∑ i ∈ S_lt, w i * reducedCost κ ρ T z_ε (times i)) +
        ∑ i ∈ S_ge, oneIntCost κ ρ (times i) (caps i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ times i < T)]
    congr 1
    exact Finset.sum_congr rfl hterm_lt
  have hge_nonneg : 0 ≤ ∑ i ∈ S_ge, oneIntCost κ ρ (times i) (caps i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg hκ.le (hcaps0 i)) (Real.exp_pos _).le
  refine ⟨hfeas_bar, ?_, ?_⟩
  · rw [hcost_bar, hsum_split]
    linarith
  · intro i j hij hci hcj htij
    rw [hcost_bar, hsum_split]
    by_cases hi_lt : times i < T
    · by_cases hj_lt : times j < T
      · have hi_mem : i ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩
        have hj_mem : j ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩
        have hwi_pos : 0 < w i := div_pos (mul_pos (sub_pos.mpr hi_lt) hci) hz
        have hwj_pos : 0 < w j := div_pos (mul_pos (sub_pos.mpr hj_lt) hcj) hz
        have hjen_lt : reducedCost κ ρ T z_ε t_bar <
            ∑ k ∈ S_lt, w k * reducedCost κ ρ T z_ε (times k) := by
          rw [← ht_comb]
          have hiff := hconv.map_sum_lt_iff_of_nonneg' hw_nonneg hw_sum hS_lt_mem
          simp only [smul_eq_mul] at hiff
          rw [hiff]
          by_cases hti_bar : times i = ∑ k ∈ S_lt, w k * times k
          · exact ⟨j, hj_mem, hwj_pos.ne', fun htj_bar ↦ htij (hti_bar.trans htj_bar.symm)⟩
          · exact ⟨i, hi_mem, hwi_pos.ne', hti_bar⟩
        linarith
      · have hj_mem : j ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩
        have hge_pos : 0 < ∑ k ∈ S_ge, oneIntCost κ ρ (times k) (caps k) := by
          refine Finset.sum_pos' (fun k _ ↦
            mul_nonneg (mul_nonneg hκ.le (hcaps0 k)) (Real.exp_pos _).le)
            ⟨j, hj_mem, mul_pos (mul_pos hκ hcj) (Real.exp_pos _)⟩
        linarith
    · have hi_mem : i ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_lt⟩
      have hge_pos : 0 < ∑ k ∈ S_ge, oneIntCost κ ρ (times k) (caps k) := by
        refine Finset.sum_pos' (fun k _ ↦
          mul_nonneg (mul_nonneg hκ.le (hcaps0 k)) (Real.exp_pos _).le)
          ⟨i, hi_mem, mul_pos (mul_pos hκ hci) (Real.exp_pos _)⟩
      linarith

/-- **Theorem 5.1 (`Section 5`, line 803)** — Optimality of a single intervention over `n`
interventions: for any `n : ℕ`, any discount rate `ρ > 0`, and `0 < z_ε / T ≤ ξ_M`, the optimal
single intervention `(t̂, ξ̂_ε)` from Theorem 3.2 (`theorem3_1_optimal_solution`) achieves cost
at most
`∑ i, oneIntCost κ ρ (times i) (caps i)` for every feasible `n`-intervention schedule
`(times, caps)`, with strict inequality whenever two positive expansions occur at distinct
times. -/
theorem theorem5_1_multiInterventions_optimal_is_single {κ ρ T ξ_M z_ε : ℝ} (hκ : 0 < κ)
    (hρ : 0 < ρ) (hT : 0 < T) (hξM : 0 < ξ_M) (hz : 0 < z_ε) (hq : z_ε / T ≤ ξ_M) :
    ∃ t_hat ξ_hat,
      FeasibleOneIntervention T ξ_M z_ε t_hat ξ_hat ∧
        ∀ (n : ℕ) (times caps : Fin n → ℝ),
          FeasibleMultiInterventions T ξ_M z_ε times caps →
            oneIntCost κ ρ t_hat ξ_hat ≤ ∑ i, oneIntCost κ ρ (times i) (caps i) ∧
              (∀ i j, i ≠ j → 0 < caps i → 0 < caps j → times i ≠ times j →
                oneIntCost κ ρ t_hat ξ_hat < ∑ k, oneIntCost κ ρ (times k) (caps k)) := by
  obtain ⟨t_hat, ξ_hat, hfeas1, hopt1, _⟩ :=
    theorem3_1_optimal_solution hκ hρ hT hξM hz hq
  refine ⟨t_hat, ξ_hat, hfeas1, fun n times caps hfeasN ↦ ?_⟩
  obtain ⟨hfeas_bar, hle_bar, hlt_bar⟩ := multiInt_reduces_to_single_global hκ hz hfeasN
  have hle_hat := hopt1 _ _ hfeas_bar
  exact ⟨hle_hat.trans hle_bar, fun i j hij hci hcj htij ↦
    hle_hat.trans_lt (hlt_bar i j hij hci hcj htij)⟩

end Papers.arxiv_2407_05774
