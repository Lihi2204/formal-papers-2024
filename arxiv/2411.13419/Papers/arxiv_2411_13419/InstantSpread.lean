module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13419.IndependenceBridge

import Mathlib.Analysis.PSeries
import Papers.arxiv_2411_13419.AnalyticEstimates

/-!
# Instantaneous Fire Spread with Non-Zero Burning Durations

Formalization of the instantaneous-spread regime (`Δ = 0`, `θ ≥ 0`) on `ℕ`, establishing:
1. Recursive simultaneous-burn stretches `(stretchActive, stretchStartSite, stretchStartTime,
   stretchEndSite)` beyond site `m`, pathwise equivalence with `fireReaches`, `fireReach`, and
   `siteFireTime`, and the memoryless geometric jump law and conditional stretch-length tail bound
   relative to `recordSpatialSigma ξ θ 0 m`.
2. Almost-sure absence of infinite fires (`firstInfFire = ⊤`), finiteness of every `fireReach`,
   and strict monotonicity and unboundedness of `recordMax`.
3. Asymptotic upper and lower logarithmic bounds `(1 ± ε) * log` for first-fire arrival times
   along sites and record maxima.

All declarations are proved under standard Lean axioms.

## Source correspondence

`revision1__1_.tex`:
* Simultaneous-burn stretch and jump decomposition (lines 484–489, 638–656): `stretchExtra`,
  `stretchActive`, `stretchStartSite`, `stretchStartTime`, `stretchEndSite`, `instantStopProb`,
  `measureReal_inter_stretchActive`, `measureReal_inter_stretchActive_and_le_sub_le`.
* `\label{t:tau0}` (lines 480–489): `ae_firstInfFire_eq_top_zero_delta`,
  `ae_forall_fireReach_lt_top_zero_delta`, `measureReal_firstInfFire_eq_top_zero_delta`,
  `ae_strictMono_recordMax_zero_delta`.
* `\label{Lemma 2}` (lines 494–507): `recordFireIdx_first_at_recordMax`,
  `recordFireIdx_succ_first_at_succ`, `siteFireTime_le_xi_succ_of_recordMax_eq_coe`,
  `ae_eventually_siteFireTime_recordMax_lt_mul_log`.
* `\label{Lemma 3}` (lines 510–531): `measureReal_siteFireTime_lt_one_sub_mul_log_lt_exp`,
  `ae_eventually_one_sub_mul_log_le_siteFireTime`,
  `ae_eventually_one_sub_mul_log_le_siteFireTime_recordMax`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal Topology

/-! ### 1. First-Passage Stretch and Jump Decomposition Beyond Site `m` (`Δ = 0`) -/

section StretchDecomposition

/-- Number of additional consecutive sites right of `x` already occupied at time `t` before the
first vacant site `x + 1 + u` satisfying `t < ξ (x + 1 + u) 0` (`0` if none exists). -/
noncomputable def stretchExtra (ξ : ℕ → ℕ → ℝ) (x : ℕ) (t : ℝ) : ℕ :=
  @dite ℕ (∃ u : ℕ, t < ξ (x + 1 + u) 0) (Classical.propDecidable _)
    (fun hex ↦ @Nat.find _ (Classical.decPred _) hex) (fun _ ↦ 0)

/-- Definitional expansion of `stretchExtra`. -/
theorem stretchExtra_def (ξ : ℕ → ℕ → ℝ) (x : ℕ) (t : ℝ) :
    stretchExtra ξ x t =
      @dite ℕ (∃ u : ℕ, t < ξ (x + 1 + u) 0) (Classical.propDecidable _)
        (fun hex ↦ @Nat.find _ (Classical.decPred _) hex) (fun _ ↦ 0) := by
  unfold stretchExtra; rfl

/-- Every offset `u < stretchExtra ξ x t` satisfies `ξ (x + 1 + u) 0 ≤ t`. -/
theorem xi_le_of_lt_stretchExtra {ξ : ℕ → ℕ → ℝ} {x u : ℕ} {t : ℝ}
    (hu : u < stretchExtra ξ x t) : ξ (x + 1 + u) 0 ≤ t := by
  rw [stretchExtra_def] at hu
  by_cases hex : ∃ v : ℕ, t < ξ (x + 1 + v) 0
  · rw [dite_eq_left_of_eq_true (eq_true hex)] at hu
    exact not_lt.mp (@Nat.find_min _ (Classical.decPred _) hex u hu)
  · rw [dite_eq_right_of_eq_false (eq_false hex)] at hu; omega

/-- A vacant stopper exists right of `x` at time `t` iff
`t < ξ (x + 1 + stretchExtra ξ x t) 0`. -/
theorem exists_lt_xi_iff_lt_xi_stretchExtra (ξ : ℕ → ℕ → ℝ) (x : ℕ) (t : ℝ) :
    (∃ u : ℕ, t < ξ (x + 1 + u) 0) ↔ t < ξ (x + 1 + stretchExtra ξ x t) 0 := by
  refine ⟨fun hex ↦ ?_, fun hlt ↦ ⟨stretchExtra ξ x t, hlt⟩⟩
  rw [stretchExtra_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact @Nat.find_spec _ (Classical.decPred _) hex

/-- Local characterization of `stretchExtra ξ x t = u₀` with a vacant stopper at `x + 1 + u₀`. -/
theorem stretchExtra_eq_and_lt_xi_iff (ξ : ℕ → ℕ → ℝ) (x u₀ : ℕ) (t : ℝ) :
    (stretchExtra ξ x t = u₀ ∧ t < ξ (x + 1 + u₀) 0) ↔
      (∀ u < u₀, ξ (x + 1 + u) 0 ≤ t) ∧ t < ξ (x + 1 + u₀) 0 := by
  refine ⟨fun ⟨heq, hlt⟩ ↦ ⟨fun _ hu ↦ xi_le_of_lt_stretchExtra (heq ▸ hu), hlt⟩,
    fun ⟨hle, hlt⟩ ↦ ⟨?_, hlt⟩⟩
  have hex : ∃ u : ℕ, t < ξ (x + 1 + u) 0 := ⟨u₀, hlt⟩
  rw [stretchExtra_def, dite_eq_left_of_eq_true (eq_true hex)]
  refine le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex u₀ hlt) (not_lt.mp fun h_lt ↦ ?_)
  exact not_le_of_gt (@Nat.find_spec _ (Classical.decPred _) hex) (hle _ h_lt)

/-- Lower bound characterization of `stretchExtra` whenever a vacant stopper exists. -/
theorem le_stretchExtra_iff_of_exists {ξ : ℕ → ℕ → ℝ} {x L : ℕ} {t : ℝ}
    (hex : ∃ u : ℕ, t < ξ (x + 1 + u) 0) :
    L ≤ stretchExtra ξ x t ↔ ∀ u < L, ξ (x + 1 + u) 0 ≤ t := by
  refine ⟨fun hL _ hu ↦ xi_le_of_lt_stretchExtra (hu.trans_le hL), fun hle ↦ ?_⟩
  rw [stretchExtra_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact not_lt.mp fun hlt ↦ not_le_of_gt (@Nat.find_spec _ (Classical.decPred _) hex) (hle _ hlt)

private noncomputable def stretchPair (ξ θ : ℕ → ℕ → ℝ) (m : ℕ) : ℕ → ℕ × ℝ
  | 0 => (m + 1, siteFireTime ξ θ 0 (m + 1) 0)
  | j + 1 =>
    let p := stretchPair ξ θ m j
    let y := p.1 + stretchExtra ξ p.1 p.2
    (y + 1, ξ (y + 1) 0)

/-- Starting site of the `(j + 1)`-st simultaneous-burn stretch beyond site `m`. -/
noncomputable def stretchStartSite (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) : ℕ := (stretchPair ξ θ m j).1

/-- Arrival time of the `(j + 1)`-st simultaneous-burn stretch beyond site `m`. -/
noncomputable def stretchStartTime (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) : ℝ := (stretchPair ξ θ m j).2

/-- Rightmost site of the `(j + 1)`-st simultaneous-burn stretch beyond site `m`. -/
noncomputable def stretchEndSite (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) : ℕ :=
  stretchStartSite ξ θ m j + stretchExtra ξ (stretchStartSite ξ θ m j) (stretchStartTime ξ θ m j)

/-- Predicate asserting that the first fire reaching `m + 1` makes at least `j` positive-delay
jumps after its initial stretch (so stretch `j` is active). -/
def stretchActive (ξ θ : ℕ → ℕ → ℝ) (m : ℕ) : ℕ → Prop
  | 0 => True
  | j + 1 =>
    stretchActive ξ θ m j ∧
      stretchStartTime ξ θ m j < ξ (stretchEndSite ξ θ m j + 1) 0 ∧
      0 < θ (stretchEndSite ξ θ m j) 0 ∧
      ξ (stretchEndSite ξ θ m j + 1) 0 < stretchStartTime ξ θ m j + θ (stretchEndSite ξ θ m j) 0

@[simp, grind =]
theorem stretchStartSite_zero (ξ θ : ℕ → ℕ → ℝ) (m : ℕ) : stretchStartSite ξ θ m 0 = m + 1 := by
  unfold stretchStartSite stretchPair; rfl

@[simp, grind =]
theorem stretchStartTime_zero (ξ θ : ℕ → ℕ → ℝ) (m : ℕ) :
    stretchStartTime ξ θ m 0 = siteFireTime ξ θ 0 (m + 1) 0 := by
  unfold stretchStartTime stretchPair; rfl

/-- Definitional expansion of `stretchEndSite`. -/
theorem stretchEndSite_def (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) :
    stretchEndSite ξ θ m j =
      stretchStartSite ξ θ m j +
        stretchExtra ξ (stretchStartSite ξ θ m j) (stretchStartTime ξ θ m j) := by
  unfold stretchEndSite; rfl

@[simp, grind =]
theorem stretchEndSite_zero (ξ θ : ℕ → ℕ → ℝ) (m : ℕ) :
    stretchEndSite ξ θ m 0 = (m + 1) + stretchExtra ξ (m + 1) (siteFireTime ξ θ 0 (m + 1) 0) := by
  rw [stretchEndSite_def, stretchStartSite_zero, stretchStartTime_zero]

@[simp, grind =]
theorem stretchStartSite_succ (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) :
    stretchStartSite ξ θ m (j + 1) = stretchEndSite ξ θ m j + 1 := by
  unfold stretchStartSite stretchEndSite stretchPair; rfl

@[simp, grind =]
theorem stretchStartTime_succ (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) :
    stretchStartTime ξ θ m (j + 1) = ξ (stretchEndSite ξ θ m j + 1) 0 := by
  unfold stretchStartTime stretchEndSite stretchPair; rfl

@[simp]
theorem stretchActive_zero (ξ θ : ℕ → ℕ → ℝ) (m : ℕ) : stretchActive ξ θ m 0 := by
  unfold stretchActive; trivial

@[simp, grind =]
theorem stretchActive_succ (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) :
    stretchActive ξ θ m (j + 1) ↔
      stretchActive ξ θ m j ∧
        stretchStartTime ξ θ m j < ξ (stretchEndSite ξ θ m j + 1) 0 ∧
        0 < θ (stretchEndSite ξ θ m j) 0 ∧
        ξ (stretchEndSite ξ θ m j + 1) 0 <
          stretchStartTime ξ θ m j + θ (stretchEndSite ξ θ m j) 0 := by
  conv_lhs => unfold stretchActive

/-- Step characterization of `stretchActive` at `j + 1` via existence of a vacant stopper. -/
theorem stretchActive_succ_iff_exists (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) :
    stretchActive ξ θ m (j + 1) ↔
      stretchActive ξ θ m j ∧
        (∃ u : ℕ, stretchStartTime ξ θ m j < ξ (stretchStartSite ξ θ m j + 1 + u) 0) ∧
        0 < θ (stretchEndSite ξ θ m j) 0 ∧
        ξ (stretchEndSite ξ θ m j + 1) 0 <
          stretchStartTime ξ θ m j + θ (stretchEndSite ξ θ m j) 0 := by
  rw [stretchActive_succ, exists_lt_xi_iff_lt_xi_stretchExtra, stretchEndSite_def]
  have heq : stretchStartSite ξ θ m j + 1 +
      stretchExtra ξ (stretchStartSite ξ θ m j) (stretchStartTime ξ θ m j) =
      stretchStartSite ξ θ m j +
        stretchExtra ξ (stretchStartSite ξ θ m j) (stretchStartTime ξ θ m j) + 1 := by omega
  rw [heq]

/-- `stretchActive` is downward-closed in `j`. -/
theorem stretchActive_of_le {ξ θ : ℕ → ℕ → ℝ} {m i j : ℕ} (hij : i ≤ j)
    (hj : stretchActive ξ θ m j) : stretchActive ξ θ m i := by
  induction j, hij using Nat.le_induction with
  | base => exact hj
  | succ l _ ih => exact ih ((stretchActive_succ ξ θ m l).mp hj).1

/-- Every stretch satisfies `stretchStartSite ≤ stretchEndSite`. -/
theorem stretchStartSite_le_stretchEndSite (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) :
    stretchStartSite ξ θ m j ≤ stretchEndSite ξ θ m j := by
  rw [stretchEndSite_def]; exact Nat.le_add_right _ _

/-- Lower bound `m + 1 + j ≤ stretchStartSite ξ θ m j`. -/
theorem add_le_stretchStartSite (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) :
    m + 1 + j ≤ stretchStartSite ξ θ m j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := stretchStartSite_le_stretchEndSite ξ θ m j
    rw [stretchStartSite_succ]; omega

private lemma succ_le_stretchStartSite (ξ θ : ℕ → ℕ → ℝ) (m j : ℕ) :
    m + 1 ≤ stretchStartSite ξ θ m j :=
  (Nat.le_add_right (m + 1) j).trans (add_le_stretchStartSite ξ θ m j)

/-- Nonnegativity of `stretchStartTime` on any active stretch given `0 ≤ siteFireTime (m + 1) 0`.
-/
theorem stretchStartTime_nonneg {ξ θ : ℕ → ℕ → ℝ} {m j : ℕ}
    (h0 : 0 ≤ siteFireTime ξ θ 0 (m + 1) 0) (hact : stretchActive ξ θ m j) :
    0 ≤ stretchStartTime ξ θ m j := by
  induction j with
  | zero => simpa using h0
  | succ l ihl =>
    obtain ⟨hl, hlt, _, _⟩ := (stretchActive_succ ξ θ m l).mp hact
    rw [stretchStartTime_succ]; exact (ihl hl).trans hlt.le

/-- Telescoping identity decomposing `stretchEndSite ξ θ m J - m` as the sum of stretch lengths.
-/
theorem stretchEndSite_sub_eq_sum (ξ θ : ℕ → ℕ → ℝ) (m J : ℕ) :
    stretchEndSite ξ θ m J - m =
      ∑ j ∈ Finset.range (J + 1), (stretchEndSite ξ θ m j - stretchStartSite ξ θ m j + 1) := by
  induction J with
  | zero =>
    have hle := stretchStartSite_le_stretchEndSite ξ θ m 0
    rw [Finset.range_one, Finset.sum_singleton, stretchStartSite_zero]
    rw [stretchStartSite_zero] at hle; omega
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih, stretchStartSite_succ]
    have h1 :=
      (succ_le_stretchStartSite ξ θ m J).trans (stretchStartSite_le_stretchEndSite ξ θ m J)
    have h2 : stretchEndSite ξ θ m J + 1 ≤ stretchEndSite ξ θ m (J + 1) := by
      rw [← stretchStartSite_succ]; exact stretchStartSite_le_stretchEndSite ξ θ m (J + 1)
    omega

private lemma siteFireCount_eq_zero_of_le {ξ θ Δ : ℕ → ℕ → ℝ} {x y k : ℕ}
    (hxy : x ≤ y) (hc : siteFireCount ξ θ Δ x k = 0) : siteFireCount ξ θ Δ y k = 0 := by
  induction y, hxy using Nat.le_induction with
  | base => exact hc
  | succ _ _ ih => exact siteFireCount_succ_eq_zero_of_eq_zero ih

private lemma fireReaches_and_siteFireTime_within_stretch {ξ θ : ℕ → ℕ → ℝ} {x₀ r u : ℕ}
    (hθ : ∀ z j, 0 ≤ θ z j) (hc : siteFireCount ξ θ 0 x₀ r = 0) (hr : fireReaches ξ θ 0 x₀ r)
    (hocc : ∀ v < u, ξ (x₀ + 1 + v) 0 ≤ siteFireTime ξ θ 0 x₀ 0) :
    fireReaches ξ θ 0 (x₀ + u) r ∧ siteFireTime ξ θ 0 (x₀ + u) 0 = siteFireTime ξ θ 0 x₀ 0 := by
  induction u with
  | zero => simp [hr]
  | succ u ih =>
    obtain ⟨hru, htu⟩ := ih fun v hv ↦ hocc v (Nat.lt_succ_of_lt hv)
    have hcu := siteFireCount_eq_zero_of_le (Nat.le_add_right x₀ u) hc
    have hξu : ξ (x₀ + u + 1) 0 ≤ siteFireTime ξ θ 0 (x₀ + u) 0 := by
      have heq : x₀ + u + 1 = x₀ + 1 + u := by omega
      rw [heq, htu]; exact hocc u (Nat.lt_succ_self u)
    have hr_succ : fireReaches ξ θ 0 (x₀ + u + 1) r := by
      rw [fireReaches_succ_iff_of_siteFireCount_eq_zero hcu hru]
      rcases eq_or_lt_of_le (hθ (x₀ + u) 0) with hθ0 | hθpos
      · exact Or.inl ⟨hθ0.symm, by simpa using hξu⟩
      · exact Or.inr ⟨hθpos, by simp; linarith⟩
    have ht_succ := fireArrivalTime_succ_of_siteFireCount_eq_zero hcu hr_succ
    have h_assoc : x₀ + (u + 1) = x₀ + u + 1 := by omega
    rw [h_assoc]; refine ⟨hr_succ, ?_⟩
    rw [ht_succ.2, ht_succ.1]; simp only [Pi.zero_apply, add_zero]; rw [max_eq_right hξu, htu]

/-- Pathwise propagation along active simultaneous-burn stretches for the first fire `r` reaching
`m + 1`: every `x ∈ [stretchStartSite j, stretchEndSite j]` is burned at `stretchStartTime j`, and
`stretchStartTime j` lies in
`[siteFireTime (m + 1) 0, siteFireTime (m + 1) 0 + ∑ l < j, θ (endSite l) 0]`. -/
theorem fireReaches_and_siteFireTime_of_stretchActive {ξ θ : ℕ → ℕ → ℝ} {m r j : ℕ}
    (hθ : ∀ z i, 0 ≤ θ z i) (hc : siteFireCount ξ θ 0 (m + 1) r = 0)
    (hr : fireReaches ξ θ 0 (m + 1) r) (hact : stretchActive ξ θ m j) :
    (∀ x, stretchStartSite ξ θ m j ≤ x → x ≤ stretchEndSite ξ θ m j →
      fireReaches ξ θ 0 x r ∧ siteFireTime ξ θ 0 x 0 = stretchStartTime ξ θ m j) ∧
    siteFireTime ξ θ 0 (m + 1) 0 ≤ stretchStartTime ξ θ m j ∧
    stretchStartTime ξ θ m j ≤
      siteFireTime ξ θ 0 (m + 1) 0 + ∑ l ∈ Finset.range j, θ (stretchEndSite ξ θ m l) 0 := by
  have hstart : fireReaches ξ θ 0 (stretchStartSite ξ θ m j) r ∧
      siteFireTime ξ θ 0 (stretchStartSite ξ θ m j) 0 = stretchStartTime ξ θ m j ∧
      siteFireTime ξ θ 0 (m + 1) 0 ≤ stretchStartTime ξ θ m j ∧
      stretchStartTime ξ θ m j ≤
        siteFireTime ξ θ 0 (m + 1) 0 + ∑ l ∈ Finset.range j, θ (stretchEndSite ξ θ m l) 0 := by
    induction j with
    | zero => simp [hr]
    | succ l ih =>
      obtain ⟨hact_l, hlt_xi, hθ_pos, hxi_lt⟩ := (stretchActive_succ ξ θ m l).mp hact
      obtain ⟨hr_s, ht_s, hlo_l, hhi_l⟩ := ih hact_l
      set x₀ := stretchStartSite ξ θ m l
      set y := stretchEndSite ξ θ m l
      have hcx₀ := siteFireCount_eq_zero_of_le (succ_le_stretchStartSite ξ θ m l) hc
      obtain ⟨hry, hty⟩ := fireReaches_and_siteFireTime_within_stretch hθ hcx₀ hr_s
        fun v hv ↦ ht_s ▸ xi_le_of_lt_stretchExtra hv
      rw [(stretchEndSite_def ξ θ m l).symm] at hry hty
      have hty' : siteFireTime ξ θ 0 (stretchEndSite ξ θ m l) 0 = stretchStartTime ξ θ m l :=
        hty.trans ht_s
      have hcy := siteFireCount_eq_zero_of_le
        ((succ_le_stretchStartSite ξ θ m l).trans (stretchStartSite_le_stretchEndSite ξ θ m l)) hc
      have hry1 : fireReaches ξ θ 0 (y + 1) r := by
        rw [fireReaches_succ_iff_of_siteFireCount_eq_zero hcy hry]
        exact Or.inr ⟨hθ_pos, by simpa [hty'] using hxi_lt⟩
      have ht_y1 := fireArrivalTime_succ_of_siteFireCount_eq_zero hcy hry1
      rw [stretchStartSite_succ, stretchStartTime_succ, Finset.sum_range_succ]
      refine ⟨hry1, ?_, by linarith, by linarith⟩
      rw [ht_y1.2, ht_y1.1]; simp only [Pi.zero_apply, add_zero, hty']
      exact max_eq_left hlt_xi.le
  obtain ⟨hr_s, ht_s, hlo, hhi⟩ := hstart
  refine ⟨fun x hx₁ hx₂ ↦ ?_, hlo, hhi⟩
  have hcx₀ := siteFireCount_eq_zero_of_le (succ_le_stretchStartSite ξ θ m j) hc
  have hu_le : x - stretchStartSite ξ θ m j ≤
      stretchExtra ξ (stretchStartSite ξ θ m j) (stretchStartTime ξ θ m j) := by
    have := stretchEndSite_def ξ θ m j; omega
  obtain ⟨hrx, htx⟩ := fireReaches_and_siteFireTime_within_stretch
    (u := x - stretchStartSite ξ θ m j) hθ hcx₀ hr_s
    fun v hv ↦ ht_s ▸ xi_le_of_lt_stretchExtra (hv.trans_le hu_le)
  rw [Nat.add_sub_of_le hx₁] at hrx htx
  exact ⟨hrx, htx.trans ht_s⟩

/-- Pathwise stretch termination: if stretch `j` is active with a vacant stopper and stretch
`j + 1` is inactive, then `fireReach ξ θ 0 r = stretchEndSite ξ θ m j`. -/
theorem fireReach_eq_stretchEndSite_of_not_stretchActive_succ {ξ θ : ℕ → ℕ → ℝ} {m r j : ℕ}
    (hξ : ∀ z i, 0 < ξ z i) (hθ : ∀ z i, 0 ≤ θ z i)
    (hc : siteFireCount ξ θ 0 (m + 1) r = 0) (hr : fireReaches ξ θ 0 (m + 1) r)
    (hact : stretchActive ξ θ m j)
    (hstop : stretchStartTime ξ θ m j < ξ (stretchEndSite ξ θ m j + 1) 0)
    (hnact : ¬ stretchActive ξ θ m (j + 1)) :
    fireReach ξ θ 0 r = (stretchEndSite ξ θ m j : ℕ∞) ∧
      ∀ x, m + 1 ≤ x → x ≤ stretchEndSite ξ θ m j →
        siteFireTime ξ θ 0 (stretchEndSite ξ θ m j) 0 -
            ∑ l ∈ Finset.range j, θ (stretchEndSite ξ θ m l) 0 ≤ siteFireTime ξ θ 0 x 0 ∧
        siteFireTime ξ θ 0 x 0 ≤ siteFireTime ξ θ 0 (stretchEndSite ξ θ m j) 0 := by
  obtain ⟨hwithin, _, hhi⟩ := fireReaches_and_siteFireTime_of_stretchActive hθ hc hr hact
  obtain ⟨hry, hty⟩ := hwithin (stretchEndSite ξ θ m j)
    (stretchStartSite_le_stretchEndSite ξ θ m j) le_rfl
  have hcy := siteFireCount_eq_zero_of_le
    ((succ_le_stretchStartSite ξ θ m j).trans (stretchStartSite_le_stretchEndSite ξ θ m j)) hc
  have hnot_y1 : ¬ fireReaches ξ θ 0 (stretchEndSite ξ θ m j + 1) r := by
    rw [fireReaches_succ_iff_of_siteFireCount_eq_zero hcy hry]
    rintro (⟨_, hle⟩ | ⟨hθpos, hlt⟩)
    · simp only [Pi.zero_apply, add_zero, hty] at hle; exact not_lt_of_ge hle hstop
    · simp only [Pi.zero_apply, add_zero, hty] at hlt
      exact hnact ((stretchActive_succ ξ θ m j).mpr ⟨hact, hstop, hθpos, hlt⟩)
  refine ⟨(fireReach_eq_coe_iff ξ θ 0 r _).mpr ⟨hry, hnot_y1⟩, fun x hx₁ hx₂ ↦ ?_⟩
  have hlo_x := siteFireTime_mono_left_zero_delta hξ hθ hx₁
    ⟨r, siteFireCount_eq_zero_of_le hx₁ hc, fireReaches_mono_left hx₂ hry⟩
  have hhi_x := siteFireTime_mono_left_zero_delta hξ hθ hx₂ ⟨r, hcy, hry⟩
  exact ⟨by linarith [hty], hhi_x⟩

/-- Existence of the terminal active stretch `j < K` whenever `¬ stretchActive ξ θ m K`. -/
theorem exists_lt_stretchActive_and_fireReach_eq_of_not_stretchActive {ξ θ : ℕ → ℕ → ℝ}
    {m r K : ℕ} (hξ : ∀ z i, 0 < ξ z i) (hθ : ∀ z i, 0 ≤ θ z i)
    (hc : siteFireCount ξ θ 0 (m + 1) r = 0) (hr : fireReaches ξ θ 0 (m + 1) r)
    (hstop : ∀ j < K, stretchActive ξ θ m j →
      stretchStartTime ξ θ m j < ξ (stretchEndSite ξ θ m j + 1) 0)
    (hnK : ¬ stretchActive ξ θ m K) :
    ∃ j < K, stretchActive ξ θ m j ∧ ¬ stretchActive ξ θ m (j + 1) ∧
      fireReach ξ θ 0 r = (stretchEndSite ξ θ m j : ℕ∞) ∧
      ∀ x, m + 1 ≤ x → x ≤ stretchEndSite ξ θ m j →
        siteFireTime ξ θ 0 (stretchEndSite ξ θ m j) 0 -
            ∑ l ∈ Finset.range j, θ (stretchEndSite ξ θ m l) 0 ≤ siteFireTime ξ θ 0 x 0 ∧
        siteFireTime ξ θ 0 x 0 ≤ siteFireTime ξ θ 0 (stretchEndSite ξ θ m j) 0 := by
  classical
  have hex : ∃ J, ¬ stretchActive ξ θ m J := ⟨K, hnK⟩
  let J := Nat.find hex
  have hJ_not : ¬ stretchActive ξ θ m J := Nat.find_spec hex
  have hJ_le : J ≤ K := Nat.find_min' hex hnK
  have hJ_pos : 0 < J := by
    by_contra h0; exact hJ_not ((by omega : J = 0) ▸ stretchActive_zero ξ θ m)
  have hact_prev : stretchActive ξ θ m (J - 1) :=
    not_not.mp (Nat.find_min hex (by omega : J - 1 < J))
  have hnact_succ : ¬ stretchActive ξ θ m (J - 1 + 1) := by
    simpa [Nat.sub_add_cancel hJ_pos] using hJ_not
  exact ⟨J - 1, by omega, hact_prev, hnact_succ,
    fireReach_eq_stretchEndSite_of_not_stretchActive_succ hξ hθ hc hr hact_prev
      (hstop (J - 1) (by omega) hact_prev) hnact_succ⟩

/-- Per-stretch stopping probability `p_* = ∫ ω, exp (-θ ω 0 0) ∂P` when `Δ = 0`. -/
noncomputable def instantStopProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : Ω → ℕ → ℕ → ℝ) : ℝ :=
  ∫ ω, Real.exp (-θ ω 0 0) ∂P

/-- Definitional expansion of `instantStopProb`. -/
theorem instantStopProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : Ω → ℕ → ℕ → ℝ) : instantStopProb P θ = ∫ ω, Real.exp (-θ ω 0 0) ∂P := by
  unfold instantStopProb; rfl

/-- Under `IsForestFireProcess`, `instantStopProb P θ = ∫ ω, exp (-max 0 (θ ω 0 0)) ∂P`. -/
theorem instantStopProb_eq_integral_max_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsForestFireProcess P ξ θ Δ) :
    instantStopProb P θ = ∫ ω, Real.exp (-max 0 (θ ω 0 0)) ∂P := by
  rw [instantStopProb_def]
  exact integral_congr_ae ((hff.ae_theta_nonneg 0 0).mono fun _ hω ↦ by
    dsimp only; rw [max_eq_right hω])

private lemma integrable_and_integral_exp_neg_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Θ : Ω → ℝ} (hΘ : Measurable Θ)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ Θ ω) :
    Integrable (fun ω ↦ Real.exp (-Θ ω)) P ∧ ∫ ω, Real.exp (-Θ ω) ∂P ≤ 1 := by
  have hint : Integrable (fun ω ↦ Real.exp (-Θ ω)) P :=
    Integrable.of_bound
      ((Real.continuous_exp.comp continuous_neg).measurable.comp hΘ).aestronglyMeasurable 1
      (hnn.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω))
  refine ⟨hint, ?_⟩
  calc ∫ ω, Real.exp (-Θ ω) ∂P
      ≤ ∫ _ω, (1 : ℝ) ∂P := integral_mono_ae hint (integrable_const 1)
        (hnn.mono fun _ hω ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr hω))
    _ = 1 := by simp

/-- Under `IsForestFireProcess`, `instantStopProb P θ ∈ (0, 1]`. -/
theorem instantStopProb_mem_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (hff : IsForestFireProcess P ξ θ Δ) :
    instantStopProb P θ ∈ Set.Ioc 0 1 := by
  have := hff.isProbabilityMeasure
  rw [instantStopProb_def]
  refine ⟨integral_exp_neg_nonneg (hff.measurable_theta 0 0).aemeasurable
    (hff.ae_theta_nonneg 0 0), ?_⟩
  exact (integrable_and_integral_exp_neg_le_one (hff.measurable_theta 0 0)
    (hff.ae_theta_nonneg 0 0)).2

@[simp]
theorem instantStopProb_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ₀ : ℝ) :
    instantStopProb P (fun _ _ _ ↦ θ₀) = Real.exp (-θ₀) := by simp [instantStopProb_def]

/-- Almost surely under `IsIndepForestFire P ξ θ Δ`, every spatial suffix
`(ξ ω (x + 1 + u) 0)_u` is unbounded above, providing a finite vacant stopper for every stretch.
-/
theorem ae_forall_exists_lt_xi_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ Δ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ Δ) :
    ∀ᵐ ω ∂P, ∀ (x : ℕ) (t : ℝ), ∃ u : ℕ, t < ξ ω (x + 1 + u) 0 := by
  have := h.isProbabilityMeasure
  have hnull : ∀ (x N : ℕ), P {ω | ∀ u : ℕ, ξ ω (x + 1 + u) 0 ≤ (N : ℝ)} = 0 := fun x N ↦ by
    have hprob := measureReal_forall_le_of_iIndepFun_expMeasure_one
      (h.iIndepFun_xi_first_from (x + 1)) (fun u ↦ h.hasLaw_xi (x + 1 + u) 0)
      (s := fun _ ↦ (N : ℝ)) (fun _ ↦ Nat.cast_nonneg N)
    have hq0 : 0 ≤ 1 - Real.exp (-(N : ℝ)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg N)))
    have hseq0 : seqProdProb (fun _ ↦ 1 - Real.exp (-(N : ℝ))) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 (sub_lt_self 1 (Real.exp_pos _)))
        (Filter.Eventually.of_forall fun K ↦ by
          simpa using seqProdProb_le_prod_range (fun _ ↦ hq0) K))
        (seqProdProb_nonneg fun _ ↦ hq0)
    rw [hseq0] at hprob
    exact (measureReal_eq_zero_iff (h := measure_ne_top P _)).mp hprob
  have hae : ∀ᵐ ω ∂P, ∀ (x N : ℕ), ∃ u : ℕ, (N : ℝ) < ξ ω (x + 1 + u) 0 := by
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro N
    filter_upwards [compl_mem_ae_iff.mpr (hnull x N)] with ω hω
    by_contra! hall; exact hω hall
  filter_upwards [hae] with ω hω x t
  obtain ⟨N, htN⟩ := exists_nat_ge t
  obtain ⟨u, hu⟩ := hω x N
  exact ⟨u, htN.trans_lt hu⟩

private def preStretchSet (m y : ℕ) : Set (Fin 3 × ℕ × ℕ) :=
  {p | p.2.1 ≤ m ∨ (p.1 = 0 ∧ p.2.1 ≤ y ∧ p.2.2 = 0) ∨ (p.1 = 1 ∧ p.2.1 < y ∧ p.2.2 = 0)}

private def preStretchCoord {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ) (m y : ℕ) (ω : Ω)
    (q : preStretchSet m y) : ℝ :=
  driverCoord ξ θ 0 q.1 ω

@[instance_reducible]
private def preStretchSigma {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ) (m y : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (preStretchCoord ξ θ m y) inferInstance

private lemma measurableSet_le_sub {Ω : Type*} {ms : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[ms] f) (hg : Measurable[ms] g) : MeasurableSet[ms] {ω | f ω ≤ g ω} :=
  (hf.prodMk hg) (measurableSet_le measurable_fst measurable_snd)

private lemma measurableSet_lt_sub {Ω : Type*} {ms : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable[ms] f) (hg : Measurable[ms] g) : MeasurableSet[ms] {ω | f ω < g ω} :=
  (hf.prodMk hg) (measurableSet_lt measurable_fst measurable_snd)

private lemma comap_driverCoord_mono {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ)
    {A B : Set (Fin 3 × ℕ × ℕ)} (hAB : A ⊆ B) :
    MeasurableSpace.comap (fun ω (q : A) ↦ driverCoord ξ θ 0 q.1 ω) inferInstance ≤
      MeasurableSpace.comap (fun ω (q : B) ↦ driverCoord ξ θ 0 q.1 ω) inferInstance := by
  let proj : (B → ℝ) → (A → ℝ) := fun z q ↦ z ⟨q.1, hAB q.2⟩
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (⟨q.1, hAB q.2⟩ : B)
  change MeasurableSpace.comap (proj ∘ fun ω (q : B) ↦ driverCoord ξ θ 0 q.1 ω) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

private lemma preStretchSigma_mono {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ) {m y₁ y₂ : ℕ}
    (hy : y₁ ≤ y₂) : preStretchSigma ξ θ m y₁ ≤ preStretchSigma ξ θ m y₂ := by
  refine comap_driverCoord_mono ξ θ ?_
  rintro p (hm | ⟨h0, hy1, h2⟩ | ⟨h1, hy1, h2⟩)
  · exact Or.inl hm
  · exact Or.inr (Or.inl ⟨h0, hy1.trans hy, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, lt_of_lt_of_le hy1 hy, h2⟩)

private lemma preStretchSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ : Ω → ℕ → ℕ → ℝ} (hff : IsForestFireProcess P ξ θ 0) (m y : ℕ) :
    preStretchSigma ξ θ m y ≤ mΩ :=
  (measurable_pi_iff.mpr fun q : preStretchSet m y ↦ hff.measurable_driverCoord q.1).comap_le

private lemma recordSpatialSigma_le_preStretchSigma {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ)
    {m y : ℕ} (hy : m + 1 ≤ y) :
    recordSpatialSigma ξ θ 0 m ≤ preStretchSigma ξ θ m y := by
  rw [recordSpatialSigma_def, recordSpatialCoord_def, preStretchSigma]
  exact comap_driverCoord_mono ξ θ
    (A := {p : Fin 3 × ℕ × ℕ | p.2.1 ≤ m ∨ p = (0, m + 1, 0)})
    fun p hp ↦ hp.elim Or.inl fun h ↦ Or.inr (Or.inl (by subst h; exact ⟨rfl, hy, rfl⟩))

private lemma measurable_xi_zero_preStretchSigma {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ)
    {m z y : ℕ} (hzy : z ≤ y) : Measurable[preStretchSigma ξ θ m y] fun ω ↦ ξ ω z 0 := by
  have hmem : ((0 : Fin 3), z, 0) ∈ preStretchSet m y := Or.inr (Or.inl ⟨rfl, hzy, rfl⟩)
  have heq : (fun ω ↦ ξ ω z 0) =
      (fun u : preStretchSet m y → ℝ ↦ u ⟨(0, z, 0), hmem⟩) ∘ preStretchCoord ξ θ m y := by
    ext ω; simp [preStretchCoord]
  rw [heq, preStretchSigma]; exact (measurable_pi_apply _).comp (comap_measurable _)

private lemma measurable_theta_zero_preStretchSigma {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ)
    {m z y : ℕ} (hzy : z < y) : Measurable[preStretchSigma ξ θ m y] fun ω ↦ θ ω z 0 := by
  have hmem : ((1 : Fin 3), z, 0) ∈ preStretchSet m y := Or.inr (Or.inr ⟨rfl, hzy, rfl⟩)
  have heq : (fun ω ↦ θ ω z 0) =
      (fun u : preStretchSet m y → ℝ ↦ u ⟨(1, z, 0), hmem⟩) ∘ preStretchCoord ξ θ m y := by
    ext ω; simp [preStretchCoord]
  rw [heq, preStretchSigma]; exact (measurable_pi_apply _).comp (comap_measurable _)

private noncomputable def fiberStartTime {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ) (m j x : ℕ)
    (ω : Ω) : ℝ :=
  if j = 0 then siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 else ξ ω x 0

private lemma fiberStartTime_eq_stretchStartTime {Ω : Type*} {ξ θ : Ω → ℕ → ℕ → ℝ}
    {m j x : ℕ} {ω : Ω} (hx : stretchStartSite (ξ ω) (θ ω) m j = x) :
    fiberStartTime ξ θ m j x ω = stretchStartTime (ξ ω) (θ ω) m j := by
  cases j with
  | zero => simp [fiberStartTime]
  | succ _ => rw [stretchStartSite_succ] at hx; simp [fiberStartTime, ← hx]

private lemma measurable_fiberStartTime {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ) {m j x y : ℕ}
    (hmx : m + 1 ≤ x) (hxy : x ≤ y) :
    Measurable[preStretchSigma ξ θ m y] (fiberStartTime ξ θ m j x) := by
  cases j with
  | zero =>
    exact (measurable_siteFireTime_succ_zero_recordSpatialSigma ξ θ 0 m).mono
      (recordSpatialSigma_le_preStretchSigma ξ θ (hmx.trans hxy)) le_rfl
  | succ _ => exact measurable_xi_zero_preStretchSigma ξ θ hxy

private lemma measurableSet_stretchStart_fiber {Ω : Type*} (ξ θ : Ω → ℕ → ℕ → ℝ) (m j x : ℕ) :
    MeasurableSet[preStretchSigma ξ θ m x]
      {ω | stretchActive (ξ ω) (θ ω) m j ∧ stretchStartSite (ξ ω) (θ ω) m j = x} := by
  induction j generalizing x with
  | zero =>
    by_cases hx : x = m + 1
    · subst hx
      have huniv : {ω | stretchActive (ξ ω) (θ ω) m 0 ∧
          stretchStartSite (ξ ω) (θ ω) m 0 = m + 1} = Set.univ := by ext ω; simp
      rw [huniv]; exact @MeasurableSet.univ Ω (preStretchSigma ξ θ m (m + 1))
    · have hemp : {ω | stretchActive (ξ ω) (θ ω) m 0 ∧
          stretchStartSite (ξ ω) (θ ω) m 0 = x} = ∅ := by ext ω; simp [Ne.symm hx]
      rw [hemp]; exact @MeasurableSet.empty Ω (preStretchSigma ξ θ m x)
  | succ j ih =>
    by_cases hx2 : m + 2 ≤ x
    · set y := x - 1
      have hxy : x = y + 1 := by omega
      have hset_eq : {ω | stretchActive (ξ ω) (θ ω) m (j + 1) ∧
          stretchStartSite (ξ ω) (θ ω) m (j + 1) = x} =
          ⋃ z ∈ Finset.Icc (m + 1) y,
            ({ω | stretchActive (ξ ω) (θ ω) m j ∧ stretchStartSite (ξ ω) (θ ω) m j = z} ∩
              (⋂ u ∈ Finset.range (y - z),
                {ω | ξ ω (z + 1 + u) 0 ≤ fiberStartTime ξ θ m j z ω}) ∩
              {ω | fiberStartTime ξ θ m j z ω < ξ ω (y + 1) 0} ∩ {ω | 0 < θ ω y 0} ∩
              {ω | ξ ω (y + 1) 0 < fiberStartTime ξ θ m j z ω + θ ω y 0}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Set.mem_inter_iff,
          Set.mem_iInter, Finset.mem_range, hxy, stretchStartSite_succ, stretchActive_succ]
        constructor
        · rintro ⟨⟨hact_j, hlt_xi, hθ_pos, hxi_lt⟩, hend_eq⟩
          have hy_end : stretchEndSite (ξ ω) (θ ω) m j = y := by omega
          rw [hy_end] at hlt_xi hθ_pos hxi_lt
          set z := stretchStartSite (ξ ω) (θ ω) m j
          have hz_hi : z ≤ y := hy_end ▸ stretchStartSite_le_stretchEndSite (ξ ω) (θ ω) m j
          have hτ : fiberStartTime ξ θ m j z ω = stretchStartTime (ξ ω) (θ ω) m j :=
            fiberStartTime_eq_stretchStartTime rfl
          have hextra : stretchExtra (ξ ω) z (stretchStartTime (ξ ω) (θ ω) m j) = y - z := by
            have hd := stretchEndSite_def (ξ ω) (θ ω) m j
            change stretchEndSite (ξ ω) (θ ω) m j =
              z + stretchExtra (ξ ω) z (stretchStartTime (ξ ω) (θ ω) m j) at hd; omega
          refine ⟨z, ⟨succ_le_stretchStartSite (ξ ω) (θ ω) m j, hz_hi⟩,
            ⟨⟨⟨⟨⟨hact_j, rfl⟩, fun u hu ↦ ?_⟩, hτ.symm ▸ hlt_xi⟩, hθ_pos⟩, hτ.symm ▸ hxi_lt⟩⟩
          rw [hτ]; exact xi_le_of_lt_stretchExtra (hextra ▸ hu)
        · rintro ⟨z, ⟨_, hz_hi⟩, ⟨⟨⟨⟨⟨hact_j, hsz⟩, hall_le⟩, hlt_xi⟩, hθ_pos⟩, hxi_lt⟩⟩
          have hτ := fiberStartTime_eq_stretchStartTime hsz
          have hall' : ∀ u < y - z, ξ ω (z + 1 + u) 0 ≤ stretchStartTime (ξ ω) (θ ω) m j :=
            fun u hu ↦ hτ ▸ hall_le u hu
          rw [hτ] at hlt_xi hxi_lt
          have hy1 : y + 1 = z + 1 + (y - z) := by omega
          have hextra := ((stretchExtra_eq_and_lt_xi_iff (ξ ω) z (y - z) _).mpr
            ⟨hall', hy1 ▸ hlt_xi⟩).1
          have hend_y : stretchEndSite (ξ ω) (θ ω) m j = y := by
            rw [stretchEndSite_def, hsz, hextra]; omega
          rw [hend_y]; exact ⟨⟨hact_j, hlt_xi, hθ_pos, hxi_lt⟩, rfl⟩
      rw [hset_eq, hxy]; refine Finset.measurableSet_biUnion _ fun z hz ↦ ?_
      rcases Finset.mem_Icc.mp hz with ⟨hz1, hz2⟩
      have hAz := preStretchSigma_mono ξ θ (hz2.trans (Nat.le_succ y)) _ (ih z)
      have hτz := measurable_fiberStartTime ξ θ (j := j) hz1 (hz2.trans (Nat.le_succ y))
      have hξ1 := measurable_xi_zero_preStretchSigma ξ θ (m := m) (le_rfl : y + 1 ≤ y + 1)
      have hθy := measurable_theta_zero_preStretchSigma ξ θ (m := m) (Nat.lt_succ_self y)
      refine (((hAz.inter (Finset.measurableSet_biInter _ fun u hu ↦ ?_)).inter
        (measurableSet_lt_sub hτz hξ1)).inter (measurableSet_lt_sub measurable_const hθy)).inter
        (measurableSet_lt_sub hξ1 (hτz.add hθy))
      have hzu : z + 1 + u ≤ y + 1 := by have := Finset.mem_range.mp hu; omega
      exact measurableSet_le_sub (measurable_xi_zero_preStretchSigma ξ θ hzu) hτz
    · have hemp : {ω | stretchActive (ξ ω) (θ ω) m (j + 1) ∧
          stretchStartSite (ξ ω) (θ ω) m (j + 1) = x} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ heq; have := add_le_stretchStartSite (ξ ω) (θ ω) m (j + 1); omega
      rw [hemp]; exact @MeasurableSet.empty Ω (preStretchSigma ξ θ m x)

private lemma measureReal_iUnion_disjoint {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {A : ι → Set Ω}
    (hd : Pairwise (Disjoint on A)) (hm : ∀ i, MeasurableSet (A i)) :
    P.real (⋃ i, A i) = ∑' i, P.real (A i) := by
  rw [measureReal_def, measure_iUnion hd hm, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top P _]
  rfl

private lemma measureReal_jump_step_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Θ Ξ : Ω → ℝ}
    (hY : Measurable Y) (hΘ : Measurable Θ) (hΞ : Measurable Ξ) (hΘ_nn : ∀ᵐ ω ∂P, 0 ≤ Θ ω)
    (hlaw_Ξ : HasLaw Ξ (expMeasure 1) P)
    (hind_Y : IndepFun Y (fun ω ↦ (Θ ω, Ξ ω)) P) (hind_ΘΞ : IndepFun Θ Ξ P) :
    P.real {ω | 0 ≤ Y ω ∧ Y ω < Ξ ω ∧ 0 < Θ ω ∧ Ξ ω < Y ω + Θ ω} =
      (1 - ∫ ω, Real.exp (-Θ ω) ∂P) * P.real {ω | 0 ≤ Y ω ∧ Y ω < Ξ ω} := by
  let μY : Measure ℝ := P.map Y
  let μΘ : Measure ℝ := P.map Θ
  let μΞ : Measure ℝ := P.map Ξ
  have : IsProbabilityMeasure μY := ⟨by rw [Measure.map_apply hY MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure μΘ := ⟨by rw [Measure.map_apply hΘ MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure μΞ := ⟨by rw [Measure.map_apply hΞ MeasurableSet.univ]; simp⟩
  have hμΞ : μΞ = expMeasure 1 := hlaw_Ξ.map_eq
  have : IsProbabilityMeasure (expMeasure 1) := hμΞ ▸ inferInstance
  have hlaw_id : HasLaw (id : ℝ → ℝ) (expMeasure 1) (expMeasure 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hprod_all : P.map (fun ω ↦ (Y ω, (Θ ω, Ξ ω))) = μY.prod (μΘ.prod μΞ) := by
    rw [hind_Y.map_prod_eq_prod_map_map hY.aemeasurable (hΘ.prodMk hΞ).aemeasurable,
      hind_ΘΞ.map_prod_eq_prod_map_map hΘ.aemeasurable hΞ.aemeasurable]
  let M₁ : Set (ℝ × (ℝ × ℝ)) := {q | 0 ≤ q.1 ∧ q.1 < q.2.2}
  let M₂ : Set (ℝ × (ℝ × ℝ)) :=
    M₁ ∩ ({q | (0 : ℝ) < q.2.1} ∩ {q | q.2.2 < q.1 + q.2.1})
  have hM₁_meas : MeasurableSet M₁ :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
  have hM₂_meas : MeasurableSet M₂ :=
    hM₁_meas.inter
      ((measurableSet_lt (measurable_const : Measurable fun _ : ℝ × (ℝ × ℝ) ↦ (0 : ℝ))
        (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd)
          (measurable_fst.add (measurable_fst.comp measurable_snd))))
  set pStar : ℝ := ∫ ω, Real.exp (-Θ ω) ∂P
  have hpStar_le : pStar ≤ 1 := (integrable_and_integral_exp_neg_le_one hΘ hΘ_nn).2
  have hΘ_map_nn : ∀ᵐ u ∂μΘ, 0 ≤ u :=
    (ae_map_iff hΘ.aemeasurable measurableSet_Ici).mpr hΘ_nn
  obtain ⟨hint_θ, _⟩ := integrable_and_integral_exp_neg_le_one measurable_id hΘ_map_nn
  change Integrable (fun u : ℝ ↦ Real.exp (-u)) μΘ at hint_θ
  have hint_map : Integrable (fun u : ℝ ↦ 1 - Real.exp (-u)) μΘ := (integrable_const 1).sub hint_θ
  have h_int_one_sub : ∫ u, (1 - Real.exp (-u)) ∂μΘ = 1 - pStar := by
    have hmap : ∫ u, Real.exp (-u) ∂μΘ = pStar :=
      integral_map hΘ.aemeasurable
        (Real.continuous_exp.comp continuous_neg).measurable.aestronglyMeasurable
    rw [integral_sub (integrable_const 1) hint_θ, integral_const, probReal_univ, one_smul, hmap]
  classical
  let g : ℝ → ℝ≥0∞ := fun t ↦ if 0 ≤ t then ENNReal.ofReal (Real.exp (-t)) else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable)
      measurable_const
  have hslice₁ : ∀ t : ℝ, (μΘ.prod μΞ) (Prod.mk t ⁻¹' M₁) = g t := fun t ↦ by
    by_cases ht : 0 ≤ t
    · have hs1 : Prod.mk t ⁻¹' M₁ = Set.univ ×ˢ Set.Ioi t := by ext q; simp [M₁, ht]
      simp only [g, ht, ↓reduceIte]
      rw [hs1, Measure.prod_prod, measure_univ, one_mul, hμΞ,
        ← ofReal_measureReal (measure_ne_top (expMeasure 1) _)]
      exact congrArg ENNReal.ofReal (measureReal_gt_of_hasLaw_expMeasure_one hlaw_id ht)
    · have hemp : Prod.mk t ⁻¹' M₁ = ∅ := by ext q; simp [M₁, ht]
      simp [g, ht, hemp]
  have hslice₂ : ∀ t : ℝ, (μΘ.prod μΞ) (Prod.mk t ⁻¹' M₂) = ENNReal.ofReal (1 - pStar) * g t :=
    fun t ↦ by
      by_cases ht : 0 ≤ t
      · simp only [g, ht, ↓reduceIte]
        rw [Measure.prod_apply (hM₂_meas.preimage measurable_prodMk_left)]
        have hae_slice : ∀ᵐ u ∂μΘ, μΞ (Prod.mk u ⁻¹' (Prod.mk t ⁻¹' M₂)) =
            ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (1 - Real.exp (-u)) := by
          filter_upwards [hΘ_map_nn] with u hu
          rcases eq_or_lt_of_le hu with rfl | hupos
          · have hemp : Prod.mk (0 : ℝ) ⁻¹' (Prod.mk t ⁻¹' M₂) = ∅ := by ext v; simp [M₂, M₁]
            simp [hemp]
          · have hIoo : Prod.mk u ⁻¹' (Prod.mk t ⁻¹' M₂) = Set.Ioo t (t + u) := by
              ext v; simp [M₂, M₁, ht, hupos]
            have hsub : Set.Ioi t = Set.Ioo t (t + u) ∪ Set.Ici (t + u) := by
              ext v; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
              exact ⟨fun hv ↦ (lt_or_ge v (t + u)).imp_left fun hlt ↦ ⟨hv, hlt⟩,
                fun h ↦ h.elim And.left fun hge ↦ by linarith⟩
            have hdisj : Disjoint (Set.Ioo t (t + u)) (Set.Ici (t + u)) :=
              Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ not_lt_of_ge hv₂ hv₁.2
            have hu_split : (expMeasure 1).real (Set.Ioi t) =
                (expMeasure 1).real (Set.Ioo t (t + u)) +
                  (expMeasure 1).real (Set.Ici (t + u)) := by
              rw [hsub, measureReal_union hdisj measurableSet_Ici]
            have hIoi := measureReal_gt_of_hasLaw_expMeasure_one hlaw_id ht
            have hIci := measureReal_ge_of_hasLaw_expMeasure_one hlaw_id (by linarith : 0 ≤ t + u)
            have hreal_Ioo : (expMeasure 1).real (Set.Ioo t (t + u)) =
                Real.exp (-t) * (1 - Real.exp (-u)) := by
              change (expMeasure 1).real (Set.Ioi t) = _ at hIoi
              change (expMeasure 1).real (Set.Ici (t + u)) = _ at hIci
              rw [hIoi, hIci, neg_add, Real.exp_add] at hu_split; linarith
            rw [hIoo, hμΞ, ← ofReal_measureReal (measure_ne_top (expMeasure 1) _), hreal_Ioo,
              ENNReal.ofReal_mul (Real.exp_nonneg _)]
        have hm_f : Measurable fun a : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-a)) :=
          ENNReal.measurable_ofReal.comp
            (measurable_const.sub (Real.continuous_exp.comp continuous_neg).measurable)
        rw [lintegral_congr_ae hae_slice,
          lintegral_const_mul (ENNReal.ofReal (Real.exp (-t))) hm_f,
          ← ofReal_integral_eq_lintegral_ofReal hint_map
            (hΘ_map_nn.mono fun u hu ↦
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))),
          h_int_one_sub, mul_comm]
      · have hemp : Prod.mk t ⁻¹' M₂ = ∅ := by ext q; simp [M₂, M₁, ht]
        simp [g, ht, hemp]
  have hpre₂ : (fun ω ↦ (Y ω, (Θ ω, Ξ ω))) ⁻¹' M₂ =
      {ω | 0 ≤ Y ω ∧ Y ω < Ξ ω ∧ 0 < Θ ω ∧ Ξ ω < Y ω + Θ ω} := by
    ext ω; simp [M₂, M₁, and_assoc]
  have hm_eq : P {ω | 0 ≤ Y ω ∧ Y ω < Ξ ω ∧ 0 < Θ ω ∧ Ξ ω < Y ω + Θ ω} =
      ENNReal.ofReal (1 - pStar) * P {ω | 0 ≤ Y ω ∧ Y ω < Ξ ω} := by
    change _ = ENNReal.ofReal (1 - pStar) * P ((fun ω ↦ (Y ω, (Θ ω, Ξ ω))) ⁻¹' M₁)
    rw [← hpre₂, ← Measure.map_apply (hY.prodMk (hΘ.prodMk hΞ)) hM₁_meas,
      ← Measure.map_apply (hY.prodMk (hΘ.prodMk hΞ)) hM₂_meas, hprod_all,
      Measure.prod_apply hM₁_meas, Measure.prod_apply hM₂_meas]
    simp_rw [hslice₁, hslice₂]
    exact lintegral_const_mul (ENNReal.ofReal (1 - pStar)) hg_meas
  rw [measureReal_def, hm_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpStar_le), ← measureReal_def]

/-- Memoryless geometric jump law relative to `recordSpatialSigma ξ θ 0 m`: for every `J : ℕ`,
`P.real (S ∩ {ω | stretchActive (ξ ω) (θ ω) m J}) = (1 - instantStopProb P θ) ^ J * P.real S`. -/
theorem measureReal_inter_stretchActive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    (hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P)
    {m : ℕ} {S : Set Ω} (hS : MeasurableSet[recordSpatialSigma ξ θ 0 m] S) (J : ℕ) :
    P.real (S ∩ {ω | stretchActive (ξ ω) (θ ω) m J}) =
      (1 - instantStopProb P θ) ^ J * P.real S := by
  have := h.isProbabilityMeasure
  induction J with
  | zero => simp
  | succ j ih =>
    let S₀ : Set Ω := S ∩ {ω | 0 ≤ siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0}
    have hS₀_rec : MeasurableSet[recordSpatialSigma ξ θ 0 m] S₀ :=
      hS.inter (measurableSet_le_sub measurable_const
        (measurable_siteFireTime_succ_zero_recordSpatialSigma ξ θ 0 m))
    have hS₀_ae : S₀ =ᵐ[P] S := by
      filter_upwards [ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
        with ω hω
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hω (m + 1)).2.2.1.le⟩⟩
    let τ : ℕ × ℕ → Ω → ℝ := fun q ω ↦ max 0 (fiberStartTime ξ θ m j (m + 1 + q.1) ω)
    let E : ℕ × ℕ → Set Ω := fun q ↦
      let x := m + 1 + q.1
      S₀ ∩ {ω | stretchActive (ξ ω) (θ ω) m j ∧ stretchStartSite (ξ ω) (θ ω) m j = x} ∩
        ⋂ v ∈ Finset.range q.2, {ω | ξ ω (x + 1 + v) 0 ≤ τ q ω}
    let Y : ℕ × ℕ → Ω → ℝ := fun q ω ↦
      (E q).indicator (τ q) ω - (E q)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω
    let D₁ : ℕ × ℕ → Set Ω := fun q ↦ {ω | 0 ≤ Y q ω ∧ Y q ω < ξ ω (m + 1 + q.1 + q.2 + 1) 0}
    let D₂ : ℕ × ℕ → Set Ω := fun q ↦
      {ω | 0 ≤ Y q ω ∧ Y q ω < ξ ω (m + 1 + q.1 + q.2 + 1) 0 ∧
        0 < θ ω (m + 1 + q.1 + q.2) 0 ∧
        ξ ω (m + 1 + q.1 + q.2 + 1) 0 < Y q ω + θ ω (m + 1 + q.1 + q.2) 0}
    have hτ_pre : ∀ q : ℕ × ℕ, Measurable[preStretchSigma ξ θ m (m + 1 + q.1 + q.2)] (τ q) :=
      fun ⟨k, u⟩ ↦ measurable_const.max
        (measurable_fiberStartTime ξ θ (by omega) (Nat.le_add_right (m + 1 + k) u))
    have hE_pre :
        ∀ q : ℕ × ℕ, MeasurableSet[preStretchSigma ξ θ m (m + 1 + q.1 + q.2)] (E q) := by
      rintro ⟨k, u⟩
      have hS₀_y := recordSpatialSigma_le_preStretchSigma ξ θ (y := m + 1 + k + u) (by omega) _
        hS₀_rec
      have hAx := preStretchSigma_mono ξ θ (Nat.le_add_right (m + 1 + k) u) _
        (measurableSet_stretchStart_fiber ξ θ m j (m + 1 + k))
      refine (hS₀_y.inter hAx).inter (Finset.measurableSet_biInter _ fun v hv ↦ ?_)
      have hxv : m + 1 + k + 1 + v ≤ m + 1 + k + u := by have := Finset.mem_range.mp hv; omega
      exact measurableSet_le_sub (measurable_xi_zero_preStretchSigma ξ θ hxv) (hτ_pre (k, u))
    have hY_pre : ∀ q : ℕ × ℕ, Measurable[preStretchSigma ξ θ m (m + 1 + q.1 + q.2)] (Y q) :=
      fun q ↦ ((hτ_pre q).indicator (hE_pre q)).sub (measurable_const.indicator (hE_pre q).compl)
    have hY_meas : ∀ q, Measurable (Y q) := fun q ↦
      (hY_pre q).mono (preStretchSigma_le h.toIsForestFireProcess m (m + 1 + q.1 + q.2)) le_rfl
    have hY_iff : ∀ q ω, 0 ≤ Y q ω ↔ ω ∈ E q := fun q ω ↦ by
      by_cases hω : ω ∈ E q
      · simp [Y, hω, τ]
      · simp [Y, hω]
    have hτ_eq_on : ∀ (q : ℕ × ℕ) ω, ω ∈ S₀ → stretchActive (ξ ω) (θ ω) m j →
        stretchStartSite (ξ ω) (θ ω) m j = m + 1 + q.1 →
        τ q ω = stretchStartTime (ξ ω) (θ ω) m j := by
      rintro ⟨k, u⟩ ω hωS₀ hact hstart; dsimp only [τ]
      rw [fiberStartTime_eq_stretchStartTime hstart,
        max_eq_right (stretchStartTime_nonneg hωS₀.2 hact)]
    have hD₁_iff : ∀ (q : ℕ × ℕ) ω, ω ∈ D₁ q ↔
        ω ∈ S₀ ∧ stretchActive (ξ ω) (θ ω) m j ∧
          stretchStartSite (ξ ω) (θ ω) m j = m + 1 + q.1 ∧
          stretchEndSite (ξ ω) (θ ω) m j = m + 1 + q.1 + q.2 ∧
          stretchStartTime (ξ ω) (θ ω) m j < ξ ω (m + 1 + q.1 + q.2 + 1) 0 := by
      rintro ⟨k, u⟩ ω; set x := m + 1 + k
      constructor
      · rintro ⟨hY_nn, hlt_xi⟩
        have hE_mem : ω ∈ E (k, u) := (hY_iff (k, u) ω).mp hY_nn
        have hY_eq : Y (k, u) ω = τ (k, u) ω := by simp [Y, hE_mem]
        rcases hE_mem with ⟨⟨hωS₀, hact, hstart⟩, hall_v⟩
        have hτ_eq := hτ_eq_on (k, u) ω hωS₀ hact hstart
        rw [hY_eq, hτ_eq] at hlt_xi
        have hall' : ∀ v < u, ξ ω (x + 1 + v) 0 ≤ stretchStartTime (ξ ω) (θ ω) m j :=
          fun v hv ↦ by
            have hm : ξ ω (x + 1 + v) 0 ≤ τ (k, u) ω :=
              Set.mem_iInter₂.mp hall_v v (Finset.mem_range.mpr hv)
            rwa [hτ_eq] at hm
        have hx1 : x + u + 1 = x + 1 + u := by omega
        have hextra := ((stretchExtra_eq_and_lt_xi_iff (ξ ω) x u _).mpr ⟨hall', hx1 ▸ hlt_xi⟩).1
        exact ⟨hωS₀, hact, hstart, by rw [stretchEndSite_def, hstart, hextra], hlt_xi⟩
      · rintro ⟨hωS₀, hact, hstart, hend, hlt_xi⟩
        have hτ_eq := hτ_eq_on (k, u) ω hωS₀ hact hstart
        have hextra : stretchExtra (ξ ω) x (stretchStartTime (ξ ω) (θ ω) m j) = u := by
          have hd := stretchEndSite_def (ξ ω) (θ ω) m j; rw [hstart] at hd; omega
        have hE_mem : ω ∈ E (k, u) := by
          refine ⟨⟨hωS₀, hact, hstart⟩, Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
          change ξ ω (x + 1 + v) 0 ≤ τ (k, u) ω; rw [hτ_eq]
          exact xi_le_of_lt_stretchExtra (by rw [hextra]; exact Finset.mem_range.mp hv)
        have hY_eq : Y (k, u) ω = stretchStartTime (ξ ω) (θ ω) m j := by simp [Y, hE_mem, hτ_eq]
        exact ⟨(hY_iff (k, u) ω).mpr hE_mem, by simpa [hY_eq] using hlt_xi⟩
    have hD₂_iff : ∀ (q : ℕ × ℕ) ω, ω ∈ D₂ q ↔
        ω ∈ S₀ ∧ stretchActive (ξ ω) (θ ω) m (j + 1) ∧
          stretchStartSite (ξ ω) (θ ω) m j = m + 1 + q.1 ∧
          stretchEndSite (ξ ω) (θ ω) m j = m + 1 + q.1 + q.2 := by
      rintro ⟨k, u⟩ ω; constructor
      · rintro ⟨hY_nn, hlt_xi, hθ_pos, hxi_lt⟩
        obtain ⟨hωS₀, hact, hstart, hend, hlt_t⟩ := (hD₁_iff (k, u) ω).mp ⟨hY_nn, hlt_xi⟩
        have hE_mem : ω ∈ E (k, u) := (hY_iff (k, u) ω).mp hY_nn
        have hY_eq : Y (k, u) ω = stretchStartTime (ξ ω) (θ ω) m j := by
          simp [Y, hE_mem, hτ_eq_on (k, u) ω hωS₀ hact hstart]
        rw [hY_eq] at hxi_lt
        refine ⟨hωS₀, (stretchActive_succ (ξ ω) (θ ω) m j).mpr ?_, hstart, hend⟩
        rw [hend]; exact ⟨hact, hlt_t, hθ_pos, hxi_lt⟩
      · rintro ⟨hωS₀, hact1, hstart, hend⟩
        obtain ⟨hact, hlt_t, hθ_pos, hxi_lt⟩ := (stretchActive_succ (ξ ω) (θ ω) m j).mp hact1
        rw [hend] at hlt_t hθ_pos hxi_lt
        obtain ⟨hY_nn, hlt_Y⟩ := (hD₁_iff (k, u) ω).mpr ⟨hωS₀, hact, hstart, hend, hlt_t⟩
        have hE_mem : ω ∈ E (k, u) := (hY_iff (k, u) ω).mp hY_nn
        have hY_eq : Y (k, u) ω = stretchStartTime (ξ ω) (θ ω) m j := by
          simp [Y, hE_mem, hτ_eq_on (k, u) ω hωS₀ hact hstart]
        exact ⟨hY_nn, hlt_Y, hθ_pos, by rwa [hY_eq]⟩
    have hD₁_disj : Pairwise (Disjoint on D₁) := by
      rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ hne; refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
      obtain ⟨_, _, hs₁, he₁, _⟩ := (hD₁_iff (k₁, u₁) ω).mp h₁
      obtain ⟨_, _, hs₂, he₂, _⟩ := (hD₁_iff (k₂, u₂) ω).mp h₂
      ext <;> omega
    have hD₂_disj : Pairwise (Disjoint on D₂) := fun q₁ q₂ hne ↦
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦
        Set.disjoint_left.mp (hD₁_disj hne) ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩
    have hD₁_meas : ∀ q, MeasurableSet (D₁ q) := fun q ↦
      (measurableSet_le measurable_const (hY_meas q)).inter
        (measurableSet_lt (hY_meas q) (h.measurable_xi (m + 1 + q.1 + q.2 + 1) 0))
    have hD₂_meas : ∀ q, MeasurableSet (D₂ q) := fun q ↦
      (measurableSet_le measurable_const (hY_meas q)).inter
        ((measurableSet_lt (hY_meas q) (h.measurable_xi (m + 1 + q.1 + q.2 + 1) 0)).inter
          ((measurableSet_lt (measurable_const : Measurable fun _ : Ω ↦ (0 : ℝ))
            (h.measurable_theta (m + 1 + q.1 + q.2) 0)).inter
            (measurableSet_lt_sub (h.measurable_xi (m + 1 + q.1 + q.2 + 1) 0)
              ((hY_meas q).add (h.measurable_theta (m + 1 + q.1 + q.2) 0)))))
    have hstep_q : ∀ q, P.real (D₂ q) = (1 - instantStopProb P θ) * P.real (D₁ q) := by
      rintro ⟨k, u⟩; set y := m + 1 + k + u
      let T : Set (Fin 3 × ℕ × ℕ) := {(1, y, 0), (0, y + 1, 0)}
      have hdisj : Disjoint (preStretchSet m y) T := by
        refine Set.disjoint_left.mpr ?_; rintro p hp (rfl | rfl)
        · rcases hp with hm | ⟨h0, _, _⟩ | ⟨_, hlt, _⟩
          · simp at hm; omega
          · simp at h0
          · simp at hlt
        · rcases hp with hm | ⟨_, hle, _⟩ | ⟨h1, _, _⟩
          · simp at hm; omega
          · simp at hle
          · simp at h1
      have hind_UV := indepFun_driverCoord_set h (preStretchSet m y) T hdisj
      let ψ : (T → ℝ) → ℝ × ℝ :=
        fun v ↦ (v ⟨(1, y, 0), Or.inl rfl⟩, v ⟨(0, y + 1, 0), Or.inr rfl⟩)
      have hψ : Measurable ψ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hW_eq : (fun ω ↦ (θ ω y 0, ξ ω (y + 1) 0)) =
          ψ ∘ (fun ω (q : T) ↦ driverCoord ξ θ 0 q.1 ω) := by ext ω <;> simp [ψ]
      have hind_YW : IndepFun (Y (k, u)) (fun ω ↦ (θ ω y 0, ξ ω (y + 1) 0)) P := by
        rw [IndepFun_iff] at hind_UV ⊢
        intro t₁ t₂ ⟨s₁, hs₁, ht₁⟩ ⟨s₂, hs₂, ht₂⟩; rw [← ht₁, ← ht₂, hW_eq]
        exact hind_UV _ _ (hY_pre (k, u) hs₁) ⟨ψ ⁻¹' s₂, hψ hs₂, rfl⟩
      have hind_θξ : IndepFun (fun ω ↦ θ ω y 0) (fun ω ↦ ξ ω (y + 1) 0) P := by
        rw [← driverCoord_one_eq ξ θ 0 y 0, ← driverCoord_zero_eq ξ θ 0 (y + 1) 0]
        exact h.indep_driver.indepFun (by simp)
      have hp_eq : ∫ ω, Real.exp (-θ ω y 0) ∂P = instantStopProb P θ := by
        rw [instantStopProb_def]
        exact ((hident y).comp (Real.continuous_exp.comp continuous_neg).measurable).integral_eq
      rw [← hp_eq]
      exact measureReal_jump_step_indep (hY_meas (k, u)) (h.measurable_theta y 0)
        (h.measurable_xi (y + 1) 0) (h.ae_theta_nonneg y 0) (h.hasLaw_xi (y + 1) 0)
        hind_YW hind_θξ
    have hU₂_eq : (⋃ q, D₂ q) = S₀ ∩ {ω | stretchActive (ξ ω) (θ ω) m (j + 1)} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, hD₂_iff]
      refine ⟨fun ⟨_, hωS₀, hact1, _, _⟩ ↦ ⟨hωS₀, hact1⟩, fun ⟨hωS₀, hact1⟩ ↦ ?_⟩
      have hx := succ_le_stretchStartSite (ξ ω) (θ ω) m j
      have hxy := stretchStartSite_le_stretchEndSite (ξ ω) (θ ω) m j
      exact ⟨(stretchStartSite (ξ ω) (θ ω) m j - (m + 1),
        stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j),
        hωS₀, hact1, by omega, by omega⟩
    have hU₁_ae : (⋃ q, D₁ q : Set Ω) =ᵐ[P] S₀ ∩ {ω | stretchActive (ξ ω) (θ ω) m j} := by
      filter_upwards [ae_forall_exists_lt_xi_zero h] with ω hstop
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, hD₁_iff]
      refine ⟨fun ⟨_, hωS₀, hact, _, _, _⟩ ↦ ⟨hωS₀, hact⟩, fun ⟨hωS₀, hact⟩ ↦ ?_⟩
      set x := stretchStartSite (ξ ω) (θ ω) m j; set y := stretchEndSite (ξ ω) (θ ω) m j
      have hx := succ_le_stretchStartSite (ξ ω) (θ ω) m j
      have hxy := stretchStartSite_le_stretchEndSite (ξ ω) (θ ω) m j
      have hlt := (exists_lt_xi_iff_lt_xi_stretchExtra (ξ ω) x
        (stretchStartTime (ξ ω) (θ ω) m j)).mp (hstop x _)
      have hy1 : x + 1 + stretchExtra (ξ ω) x (stretchStartTime (ξ ω) (θ ω) m j) =
          m + 1 + (x - (m + 1)) + (y - x) + 1 := by
        have hd := stretchEndSite_def (ξ ω) (θ ω) m j
        change y = x + stretchExtra (ξ ω) x (stretchStartTime (ξ ω) (θ ω) m j) at hd; omega
      exact ⟨(x - (m + 1), y - x), hωS₀, hact, by omega, by omega, hy1 ▸ hlt⟩
    have hS₀_inter_ae : ∀ A : Set Ω, S₀ ∩ A =ᵐ[P] S ∩ A := fun A ↦ by
      filter_upwards [hS₀_ae] with ω hω
      simp only [Set.mem_inter_iff, hω]
    rw [← measureReal_congr (hS₀_inter_ae _), ← hU₂_eq,
      measureReal_iUnion_disjoint hD₂_disj hD₂_meas]
    simp_rw [hstep_q]
    rw [tsum_mul_left, ← measureReal_iUnion_disjoint hD₁_disj hD₁_meas,
      measureReal_congr hU₁_ae, measureReal_congr (hS₀_inter_ae _), ih, pow_succ]
    ring

/-- Conditional simultaneous-burn stretch-length tail bound: if `S` is `recordSpatialSigma`-
measurable, `0 ≤ B`, and `stretchStartTime m j ≤ B` on `S ∩ {stretchActive m j}`, then
`P.real (S ∩ {stretchActive m j ∧ L ≤ endSite - startSite}) ≤`
`(1 - exp (-B)) ^ L * P.real (S ∩ {stretchActive m j})`. -/
theorem measureReal_inter_stretchActive_and_le_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    {m j L : ℕ} {B : ℝ} (hB : 0 ≤ B) {S : Set Ω}
    (hS : MeasurableSet[recordSpatialSigma ξ θ 0 m] S)
    (ht_le : ∀ ω ∈ S, stretchActive (ξ ω) (θ ω) m j → stretchStartTime (ξ ω) (θ ω) m j ≤ B) :
    P.real (S ∩ {ω | stretchActive (ξ ω) (θ ω) m j ∧
        L ≤ stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j}) ≤
      (1 - Real.exp (-B)) ^ L * P.real (S ∩ {ω | stretchActive (ξ ω) (θ ω) m j}) := by
  have := h.isProbabilityMeasure
  let F : ℕ → Set Ω := fun k ↦
    S ∩ {ω | stretchActive (ξ ω) (θ ω) m j ∧ stretchStartSite (ξ ω) (θ ω) m j = m + 1 + k}
  let G : ℕ → Set Ω := fun k ↦ ⋂ u ∈ Finset.range L, {ω | ξ ω (m + 1 + k + 1 + u) 0 ≤ B}
  have hF_pre : ∀ k, MeasurableSet[preStretchSigma ξ θ m (m + 1 + k)] (F k) := fun k ↦
    (recordSpatialSigma_le_preStretchSigma ξ θ (by omega) _ hS).inter
      (measurableSet_stretchStart_fiber ξ θ m j (m + 1 + k))
  have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦
    preStretchSigma_le h.toIsForestFireProcess m (m + 1 + k) _ (hF_pre k)
  have hG_meas : ∀ k, MeasurableSet (G k) := fun k ↦
    Finset.measurableSet_biInter _ fun u _ ↦
      measurableSet_le (h.measurable_xi (m + 1 + k + 1 + u) 0) measurable_const
  have hF_disj : Pairwise (Disjoint on F) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (by have := h₁.2.2.symm.trans h₂.2.2; omega)
  have hFG_disj : Pairwise (Disjoint on fun k ↦ F k ∩ G k) :=
    fun _ _ hne ↦ (hF_disj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hFG_prob : ∀ k, P.real (F k ∩ G k) = (1 - Real.exp (-B)) ^ L * P.real (F k) := fun k ↦ by
    set x := m + 1 + k
    let T : Set (Fin 3 × ℕ × ℕ) := {p | ∃ u < L, p = (0, x + 1 + u, 0)}
    have hdisj : Disjoint (preStretchSet m x) T := by
      refine Set.disjoint_left.mpr ?_; rintro p hp ⟨u, _, rfl⟩
      rcases hp with hm | ⟨_, hle, _⟩ | ⟨h1, _, _⟩
      · simp at hm; omega
      · simp at hle; omega
      · simp at h1
    have hind_UV := indepFun_driverCoord_set h (preStretchSet m x) T hdisj
    let Gs : Set (T → ℝ) :=
      ⋂ u : Fin L, {z : T → ℝ | z ⟨(0, x + 1 + u.1, 0), ⟨u.1, u.2, rfl⟩⟩ ≤ B}
    have hGs_meas : MeasurableSet Gs :=
      MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply _) measurable_const
    have hG_pre : (fun ω (q : T) ↦ driverCoord ξ θ 0 q.1 ω) ⁻¹' Gs = G k := by
      ext ω; simp only [Gs, G, Set.mem_preimage, Set.mem_iInter, Finset.mem_range,
        Set.mem_ofPred_eq, driverCoord_zero]
      exact ⟨fun hu u hlt ↦ hu ⟨u, hlt⟩, fun hu u ↦ hu u.1 u.2⟩
    obtain ⟨sF, hsF, hFs_pre⟩ := hF_pre k
    have hind_FG : P (F k ∩ G k) = P (F k) * P (G k) := by
      rw [← hFs_pre, ← hG_pre]
      exact (IndepFun_iff _ _ _).mp hind_UV _ _ ⟨sF, hsF, rfl⟩ ⟨Gs, hGs_meas, rfl⟩
    have hG_val : P.real (G k) = (1 - Real.exp (-B)) ^ L := by
      have hind_xi := h.iIndepFun_xi_first_from (x + 1)
      have hm_comap : ∀ u ∈ Finset.range L,
          MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (fun ω ↦ ξ ω (x + 1 + u) 0)]
            {ω | ξ ω (x + 1 + u) 0 ≤ B} := fun _ _ ↦ ⟨Set.Iic B, measurableSet_Iic, rfl⟩
      rw [measureReal_def, hind_xi.meas_biInter hm_comap, ENNReal.toReal_prod]
      trans (∏ _u ∈ Finset.range L, (1 - Real.exp (-B)))
      · refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [← measureReal_def]
        exact measureReal_le_of_hasLaw_expMeasure_one (h.hasLaw_xi (x + 1 + u) 0) hB
      · simp
    rw [measureReal_def, hind_FG, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hG_val, mul_comm]
  have hsub_all : S ∩ {ω | stretchActive (ξ ω) (θ ω) m j ∧
      L ≤ stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j} ⊆
      ⋃ k, F k ∩ G k := by
    rintro ω ⟨hωS, hact, hL⟩
    have hx := succ_le_stretchStartSite (ξ ω) (θ ω) m j
    refine Set.mem_iUnion.mpr ⟨stretchStartSite (ξ ω) (θ ω) m j - (m + 1),
      ⟨hωS, hact, by omega⟩, ?_⟩
    simp only [G, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq, Nat.add_sub_of_le hx]
    intro u hu
    have hextra : L ≤ stretchExtra (ξ ω) (stretchStartSite (ξ ω) (θ ω) m j)
        (stretchStartTime (ξ ω) (θ ω) m j) := by
      have := stretchEndSite_def (ξ ω) (θ ω) m j; omega
    exact (xi_le_of_lt_stretchExtra (hu.trans_le hextra)).trans (ht_le ω hωS hact)
  have hU_F : (⋃ k, F k) = S ∩ {ω | stretchActive (ξ ω) (θ ω) m j} := by
    ext ω; simp only [F, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hωS, hact, _⟩ ↦ ⟨hωS, hact⟩, fun ⟨hωS, hact⟩ ↦ ?_⟩
    have hx := succ_le_stretchStartSite (ξ ω) (θ ω) m j
    exact ⟨stretchStartSite (ξ ω) (θ ω) m j - (m + 1), hωS, hact, by omega⟩
  calc P.real (S ∩ {ω | stretchActive (ξ ω) (θ ω) m j ∧
          L ≤ stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j})
      ≤ P.real (⋃ k, F k ∩ G k) := measureReal_mono hsub_all
    _ = ∑' k, P.real (F k ∩ G k) :=
        measureReal_iUnion_disjoint hFG_disj fun k ↦ (hF_meas k).inter (hG_meas k)
    _ = (1 - Real.exp (-B)) ^ L * ∑' k, P.real (F k) := by simp_rw [hFG_prob, tsum_mul_left]
    _ = (1 - Real.exp (-B)) ^ L * P.real (S ∩ {ω | stretchActive (ξ ω) (θ ω) m j}) := by
        rw [← hU_F, measureReal_iUnion_disjoint hF_disj hF_meas]

end StretchDecomposition

/-! ### 2. Almost-Sure Absence of Infinite Fires (`Δ = 0`) -/

section NoInfiniteFires

/-- When `Δ = 0` and initial burning durations `(θ · x 0)_{x : ℕ}` are identically distributed,
almost surely there is no infinite fire (`firstInfFire = ⊤`). -/
theorem ae_firstInfFire_eq_top_zero_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    (hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P) :
    ∀ᵐ ω ∂P, firstInfFire (ξ ω) (θ ω) 0 = ⊤ := by
  have := h.isProbabilityMeasure
  have hp_mem := instantStopProb_mem_Ioc h.toIsForestFireProcess
  have hq0 : 0 ≤ 1 - instantStopProb P θ := sub_nonneg.mpr hp_mem.2
  have hq1 : 1 - instantStopProb P θ < 1 := sub_lt_self 1 hp_mem.1
  have hnull_m : ∀ m : ℕ, P (⋂ J : ℕ, {ω | stretchActive (ξ ω) (θ ω) m J}) = 0 := fun m ↦ by
    have hle : ∀ J : ℕ, P.real (⋂ N : ℕ, {ω | stretchActive (ξ ω) (θ ω) m N}) ≤
        (1 - instantStopProb P θ) ^ J := fun J ↦ by
      calc P.real (⋂ N : ℕ, {ω | stretchActive (ξ ω) (θ ω) m N})
          ≤ P.real (Set.univ ∩ {ω | stretchActive (ξ ω) (θ ω) m J}) :=
            measureReal_mono fun _ hω ↦ ⟨trivial, Set.mem_iInter.mp hω J⟩
        _ = (1 - instantStopProb P θ) ^ J * P.real Set.univ :=
            measureReal_inter_stretchActive h hident MeasurableSet.univ J
        _ = (1 - instantStopProb P θ) ^ J := by simp
    exact (measureReal_eq_zero_iff (h := measure_ne_top P _)).mp
      (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) (Filter.Eventually.of_forall hle))
        measureReal_nonneg)
  have hae_not_all : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ J : ℕ, ¬ stretchActive (ξ ω) (θ ω) m J := by
    rw [ae_all_iff]; intro m
    filter_upwards [compl_mem_ae_iff.mpr (hnull_m m)] with ω hω
    by_contra! hall; exact hω (Set.mem_iInter.mpr hall)
  filter_upwards [ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun i ↦ h.ae_xi_pos z i,
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun i ↦ h.ae_theta_nonneg z i,
    ae_forall_exists_lt_xi_zero h, hae_not_all]
    with ω hξω hθω hstop hnot_all
  by_contra hne_top
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  obtain ⟨hk_top, hk_min⟩ := (firstInfFire_eq_coe_iff (ξ ω) (θ ω) 0 k).mp hk.symm
  let m : ℕ := (Finset.range k).sup fun r ↦ (fireReach (ξ ω) (θ ω) 0 r).toNat
  have hnone : ∀ r < k, ¬ fireReaches (ξ ω) (θ ω) 0 (m + 1) r := fun r hr ↦ by
    rw [← fireReach_le_coe_iff, ← ENat.natCast_toNat (hk_min r hr)]
    exact Nat.cast_le.mpr
      (Finset.le_sup (f := fun q ↦ (fireReach (ξ ω) (θ ω) 0 q).toNat) (Finset.mem_range.mpr hr))
  have hc0 : siteFireCount (ξ ω) (θ ω) 0 (m + 1) k = 0 := by
    classical
    rw [siteFireCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun r hr ↦ hnone r (Finset.mem_range.mp hr)
  have hr_m1 := (fireReach_eq_top_iff (ξ ω) (θ ω) 0 k).mp hk_top (m + 1)
  obtain ⟨J, hJ_not⟩ := hnot_all m
  have hstop_m : ∀ j < J, stretchActive (ξ ω) (θ ω) m j →
      stretchStartTime (ξ ω) (θ ω) m j < ξ ω (stretchEndSite (ξ ω) (θ ω) m j + 1) 0 := by
    intro j _ _
    have hlt := (exists_lt_xi_iff_lt_xi_stretchExtra (ξ ω)
      (stretchStartSite (ξ ω) (θ ω) m j) (stretchStartTime (ξ ω) (θ ω) m j)).mp (hstop _ _)
    have heq : stretchStartSite (ξ ω) (θ ω) m j + 1 +
        stretchExtra (ξ ω) (stretchStartSite (ξ ω) (θ ω) m j) (stretchStartTime (ξ ω) (θ ω) m j) =
        stretchEndSite (ξ ω) (θ ω) m j + 1 := by rw [stretchEndSite_def]; omega
    rwa [heq] at hlt
  obtain ⟨_, _, _, _, hreach_eq, _⟩ :=
    exists_lt_stretchActive_and_fireReach_eq_of_not_stretchActive hξω hθω hc0 hr_m1 hstop_m hJ_not
  rw [hk_top] at hreach_eq; exact ENat.top_ne_natCast _ hreach_eq

/-- Under `Δ = 0` and identically distributed `(θ · x 0)_{x : ℕ}`, almost surely every origin fire
stops after finitely many sites. -/
theorem ae_forall_fireReach_lt_top_zero_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    (hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, fireReach (ξ ω) (θ ω) 0 k < ⊤ := by
  filter_upwards [ae_firstInfFire_eq_top_zero_delta h hident] with ω hω k
  exact lt_top_iff_ne_top.mpr ((firstInfFire_eq_top_iff (ξ ω) (θ ω) 0).mp hω k)

/-- Probability-one form of `ae_firstInfFire_eq_top_zero_delta`. -/
theorem measureReal_firstInfFire_eq_top_zero_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    (hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P) :
    P.real {ω | firstInfFire (ξ ω) (θ ω) 0 = ⊤} = 1 := by
  have := h.isProbabilityMeasure
  have hae : ({ω | firstInfFire (ξ ω) (θ ω) 0 = ⊤} : Set Ω) =ᵐ[P] Set.univ :=
    (ae_firstInfFire_eq_top_zero_delta h hident).mono fun _ hω ↦ by simp [hω]
  rw [measureReal_congr hae, probReal_univ]

/-- Under `Δ = 0` and identically distributed `(θ · x 0)_{x : ℕ}`, almost surely `recordMax` is
strictly monotone, finite at every index, and unbounded. -/
theorem ae_strictMono_recordMax_zero_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    (hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P) :
    ∀ᵐ ω ∂P, StrictMono (recordMax (ξ ω) (θ ω) 0) ∧
      (∀ i, recordMax (ξ ω) (θ ω) 0 i < ⊤) ∧
      ∀ x : ℕ, ∃ i, (x : ℕ∞) ≤ recordMax (ξ ω) (θ ω) 0 i := by
  filter_upwards [ae_forall_fireReach_lt_top_zero_delta h hident,
    ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
    with ω hfin hsite
  have hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach (ξ ω) (θ ω) 0 k := fun x ↦ by
    obtain ⟨k, _, hk⟩ := (hsite x).2.2.2.2.2 0; exact ⟨k, hk⟩
  obtain ⟨_, hmono, hrec_unb⟩ :=
    strictMono_recordFireIdx_and_recordMax (fun k ↦ (hfin k).ne) hunb
  exact ⟨hmono, fun i ↦ by rw [recordMax_def]; exact hfin _, hrec_unb⟩

end NoInfiniteFires

/-! ### 3. Asymptotic Upper Logarithmic Bound Along Record Maxima -/

section UpperLogBound

private lemma ae_eventually_notMem_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ → Set Ω} {b : ℕ → ℝ}
    (hb : Summable b) (hle : ∀ᶠ n in atTop, P.real (s n) ≤ b n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
  have hsum_shift : Summable fun k ↦ P.real (s (k + N₀)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)) ((summable_nat_add_iff N₀).mpr hb)
  have htsum_ne : (∑' k, P (s (k + N₀))) ≠ ⊤ := by
    have heq : (fun k ↦ P (s (k + N₀))) = fun k ↦ ENNReal.ofReal (P.real (s (k + N₀))) :=
      funext fun _ ↦ (ofReal_measureReal (measure_ne_top P _)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_shift]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω
  exact eventually_atTop.mpr ⟨K + N₀, fun n hn ↦ by
    simpa [Nat.sub_add_cancel (by omega : N₀ ≤ n)] using hK (n - N₀) (by omega)⟩

/-- Pathwise first-hit property of `recordFireIdx` at a finite record maximum `recordMax i = n`.
-/
theorem recordFireIdx_first_at_recordMax {ξ θ Δ : ℕ → ℕ → ℝ} {i n : ℕ}
    (hfin : ∀ k, fireReach ξ θ Δ k ≠ ⊤) (hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach ξ θ Δ k)
    (hrec : recordMax ξ θ Δ i = (n : ℕ∞)) :
    siteFireCount ξ θ Δ n (recordFireIdx ξ θ Δ i) = 0 ∧
      fireReaches ξ θ Δ n (recordFireIdx ξ θ Δ i) ∧
      ¬ fireReaches ξ θ Δ (n + 1) (recordFireIdx ξ θ Δ i) := by
  have hreach : fireReach ξ θ Δ (recordFireIdx ξ θ Δ i) = (n : ℕ∞) := by
    rw [← recordMax_def]; exact hrec
  obtain ⟨hrn, hnrn1⟩ := (fireReach_eq_coe_iff ξ θ Δ (recordFireIdx ξ θ Δ i) n).mp hreach
  refine ⟨?_, hrn, hnrn1⟩
  cases i with
  | zero => simp
  | succ k =>
    obtain ⟨_, hmono_max, _⟩ := strictMono_recordFireIdx_and_recordMax hfin hunb
    have hlt_max : recordMax ξ θ Δ k < (n : ℕ∞) := hrec ▸ hmono_max (Nat.lt_succ_self k)
    classical
    rw [siteFireCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq; rw [← coe_le_fireReach_iff]
    exact not_le_of_gt
      ((fireReach_le_recordMax_of_lt_succ (Finset.mem_range.mp hq)).trans_lt hlt_max)

/-- When `recordMax ξ θ Δ i = m`, `recordFireIdx ξ θ Δ (i + 1)` is the first origin fire reaching
`m + 1`. -/
theorem recordFireIdx_succ_first_at_succ {ξ θ Δ : ℕ → ℕ → ℝ} {i m : ℕ}
    (hfin : ∀ k, fireReach ξ θ Δ k ≠ ⊤) (hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach ξ θ Δ k)
    (hrec : recordMax ξ θ Δ i = (m : ℕ∞)) :
    siteFireCount ξ θ Δ (m + 1) (recordFireIdx ξ θ Δ (i + 1)) = 0 ∧
      fireReaches ξ θ Δ (m + 1) (recordFireIdx ξ θ Δ (i + 1)) := by
  obtain ⟨_, hmono_max, _⟩ := strictMono_recordFireIdx_and_recordMax hfin hunb
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp (hfin (recordFireIdx ξ θ Δ (i + 1)))
  have hlt : (m : ℕ∞) < (M : ℕ∞) := by
    rw [hM, ← recordMax_def, ← hrec]; exact hmono_max (Nat.lt_succ_self i)
  have hm1_le : ((m + 1 : ℕ) : ℕ∞) ≤ fireReach ξ θ Δ (recordFireIdx ξ θ Δ (i + 1)) := by
    rw [← hM]; exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))
  refine ⟨?_, (coe_le_fireReach_iff ξ θ Δ (m + 1) _).mp hm1_le⟩
  classical
  rw [siteFireCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq; rw [← coe_le_fireReach_iff]
  have hle : fireReach ξ θ Δ q ≤ (m : ℕ∞) :=
    hrec ▸ fireReach_le_recordMax_of_lt_succ (Finset.mem_range.mp hq)
  exact not_le_of_gt (hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self m)))

/-- Pathwise stopping bound at a record maximum under `Δ = 0`:
`siteFireTime n 0 ≤ ξ (n + 1) 0`. -/
theorem siteFireTime_le_xi_succ_of_recordMax_eq_coe {ξ θ : ℕ → ℕ → ℝ} {i n : ℕ}
    (hfin : ∀ k, fireReach ξ θ 0 k ≠ ⊤) (hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach ξ θ 0 k)
    (hθ : 0 ≤ θ n 0) (hrec : recordMax ξ θ 0 i = (n : ℕ∞)) :
    siteFireTime ξ θ 0 n 0 ≤ ξ (n + 1) 0 ∧
      (0 < θ n 0 → siteFireTime ξ θ 0 n 0 + θ n 0 ≤ ξ (n + 1) 0) := by
  obtain ⟨hc, hrn, hnrn1⟩ := recordFireIdx_first_at_recordMax hfin hunb hrec
  rw [fireReaches_succ_iff_of_siteFireCount_eq_zero hc hrn] at hnrn1
  simp only [Pi.zero_apply, add_zero] at hnrn1
  rcases eq_or_lt_of_le hθ with h0 | hpos
  · exact ⟨(not_le.mp fun hle ↦ hnrn1 (Or.inl ⟨h0.symm, hle⟩)).le,
      fun hp ↦ False.elim (hp.ne h0)⟩
  · have hle := not_lt.mp fun hlt ↦ hnrn1 (Or.inr ⟨hpos, hlt⟩)
    exact ⟨by linarith, fun _ ↦ hle⟩

private lemma strictMono_toNat_of_strictMono_lt_top {f : ℕ → ℕ∞}
    (hmono : StrictMono f) (hfin : ∀ i, f i < ⊤) :
    StrictMono fun i ↦ (f i).toNat := fun i j hij ↦ by
  have hlt := hmono hij
  rw [← ENat.natCast_toNat (hfin i).ne, ← ENat.natCast_toNat (hfin j).ne] at hlt
  exact Nat.cast_lt.mp hlt

/-- For every `ε > 0`, under `Δ = 0` and identically distributed `(θ · x 0)_{x : ℕ}`, almost
surely `siteFireTime · m_i 0 < (1 + ε) * log m_i` for all sufficiently large record indices `i`.
-/
theorem ae_eventually_siteFireTime_recordMax_lt_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    (hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
      siteFireTime (ξ ω) (θ ω) 0 (recordMax (ξ ω) (θ ω) 0 i).toNat 0 <
        (1 + ε) * Real.log ((recordMax (ξ ω) (θ ω) 0 i).toNat : ℝ) := by
  have := h.isProbabilityMeasure
  let B : ℕ → Set Ω := fun n ↦ {ω | (1 + ε) * Real.log (n : ℝ) ≤ ξ ω (n + 1) 0}
  have hsum_b : Summable fun n : ℕ ↦ ((n : ℝ) ^ (1 + ε))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hle_B : ∀ᶠ n : ℕ in atTop, P.real (B n) ≤ ((n : ℝ) ^ (1 + ε))⁻¹ := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_nn : 0 ≤ (1 + ε) * Real.log (n : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn))
    have hprob := measureReal_ge_of_hasLaw_expMeasure_one (h.hasLaw_xi (n + 1) 0) ht_nn
    have hexp : Real.exp (-((1 + ε) * Real.log (n : ℝ))) = ((n : ℝ) ^ (1 + ε))⁻¹ := by
      rw [← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos]; congr 1; ring
    exact (hprob.trans hexp).le
  filter_upwards [ae_strictMono_recordMax_zero_delta h hident,
    ae_forall_fireReach_lt_top_zero_delta h hident,
    ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess,
    ae_all_iff.mpr fun z ↦ h.ae_theta_nonneg z 0,
    ae_eventually_notMem_of_summable_measureReal hsum_b hle_B]
    with ω ⟨hmono, hfin_rec, _⟩ hfin_reach hsite hθω hev_xi
  have hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach (ξ ω) (θ ω) 0 k := fun x ↦ by
    obtain ⟨k, _, hk⟩ := (hsite x).2.2.2.2.2 0; exact ⟨k, hk⟩
  filter_upwards [(strictMono_toNat_of_strictMono_lt_top hmono hfin_rec).tendsto_atTop.eventually
    hev_xi] with i hi
  set n := (recordMax (ξ ω) (θ ω) 0 i).toNat
  have hsft_le := (siteFireTime_le_xi_succ_of_recordMax_eq_coe (fun k ↦ (hfin_reach k).ne) hunb
    (hθω n) (ENat.natCast_toNat (hfin_rec i).ne).symm).1
  exact hsft_le.trans_lt (not_le.mp hi)

end UpperLogBound

/-! ### 4. Lower Logarithmic Tail and Eventual Lower Logarithmic Bounds -/

section LowerLogBound

/-- For every `ε : ℝ` and every `n ≥ 1`, under `Δ = 0`,
`P.real {ω | siteFireTime (ξ ω) (θ ω) 0 n 0 < (1 - ε) * log n} < exp (-n ^ ε)`. -/
theorem measureReal_siteFireTime_lt_one_sub_mul_log_lt_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    P.real {ω | siteFireTime (ξ ω) (θ ω) 0 n 0 < (1 - ε) * Real.log (n : ℝ)} <
      Real.exp (-((n : ℝ) ^ ε)) := by
  have := h.isProbabilityMeasure
  set t : ℝ := (1 - ε) * Real.log (n : ℝ)
  rcases le_or_gt t 0 with ht_le | ht_pos
  · have hnull : P {ω | siteFireTime (ξ ω) (θ ω) 0 n 0 < t} = 0 := by
      refine compl_mem_ae_iff.mp ?_
      filter_upwards [ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
        with ω hω (hlt : siteFireTime (ξ ω) (θ ω) 0 n 0 < t)
      have hpos : 0 < siteFireTime (ξ ω) (θ ω) 0 n 0 := by simpa using (hω n).2.2.1
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact Real.exp_pos _
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let G : Set Ω := ⋂ y ∈ Finset.range n, {ω | ξ ω (1 + y) 0 < t}
    have hsub_ae : ∀ᵐ ω ∂P, ω ∈ {ω | siteFireTime (ξ ω) (θ ω) 0 n 0 < t} → ω ∈ G := by
      filter_upwards [ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun i ↦ h.ae_xi_pos z i,
        ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun i ↦ h.ae_theta_nonneg z i,
        ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
        with ω hξω hθω hsite hlt_n
      refine Set.mem_iInter₂.mpr fun y hy ↦ ?_
      have hy_le : 1 + y ≤ n := by have := Finset.mem_range.mp hy; omega
      have h1 : ξ ω (1 + y) 0 ≤ siteFireTime (ξ ω) (θ ω) 0 (1 + y) 0 := by
        simpa [treeAppearanceTime_zero] using
          treeAppearanceTime_le_siteFireTime ((hsite (1 + y)).1 0)
      exact (h1.trans (siteFireTime_mono_left_zero_delta hξω hθω hy_le ((hsite n).1 0))).trans_lt
        hlt_n
    have hle_G : P.real {ω | siteFireTime (ξ ω) (θ ω) 0 n 0 < t} ≤ P.real G :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
    have hG_val : P.real G = (1 - Real.exp (-t)) ^ n := by
      have hind_xi := h.iIndepFun_xi_first_from 1
      have hm_comap : ∀ y ∈ Finset.range n,
          MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (fun ω ↦ ξ ω (1 + y) 0)]
            {ω | ξ ω (1 + y) 0 < t} := fun _ _ ↦ ⟨Set.Iio t, measurableSet_Iio, rfl⟩
      rw [measureReal_def, hind_xi.meas_biInter hm_comap, ENNReal.toReal_prod]
      trans (∏ _y ∈ Finset.range n, (1 - Real.exp (-t)))
      · refine Finset.prod_congr rfl fun y _ ↦ ?_
        rw [← measureReal_def]
        exact measureReal_lt_of_hasLaw_expMeasure_one (h.hasLaw_xi (1 + y) 0) ht_pos.le
      · simp
    have h1_nn : 0 ≤ 1 - Real.exp (-t) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht_pos.le))
    have h1_lt : 1 - Real.exp (-t) < Real.exp (-Real.exp (-t)) := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (Real.exp_pos (-t)).ne')]
    have hexp_eq : (Real.exp (-Real.exp (-t))) ^ n = Real.exp (-((n : ℝ) ^ ε)) := by
      rw [← Real.exp_nat_mul]; congr 1
      have hexp_t : Real.exp (-t) = (n : ℝ) ^ (ε - 1) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; dsimp [t]; ring
      have hmul_n : (n : ℝ) * (n : ℝ) ^ (ε - 1) = (n : ℝ) ^ ε := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hexp_t, mul_neg, hmul_n]
    exact hle_G.trans_lt (hG_val.trans_lt ((pow_lt_pow_left₀ h1_lt h1_nn (by omega)).trans_eq
      hexp_eq))

/-- For every `ε > 0`, under `Δ = 0`, almost surely `(1 - ε) * log n ≤ siteFireTime · n 0` for
all sufficiently large sites `n`. -/
theorem ae_eventually_one_sub_mul_log_le_siteFireTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (1 - ε) * Real.log (n : ℝ) ≤ siteFireTime (ξ ω) (θ ω) 0 n 0 := by
  have := h.isProbabilityMeasure
  filter_upwards [ae_eventually_notMem_of_summable_measureReal (P := P)
    (s := fun n ↦ {ω | siteFireTime (ξ ω) (θ ω) 0 n 0 < (1 - ε) * Real.log (n : ℝ)})
    (summable_exp_neg_rpow hε) (eventually_atTop.mpr ⟨1, fun n hn ↦
      (measureReal_siteFireTime_lt_one_sub_mul_log_lt_exp h ε hn).le⟩)] with ω hω
  exact hω.mono fun _ hn ↦ not_lt.mp hn

/-- Record-maximum consequence: under `Δ = 0` and identically distributed `(θ · x 0)_{x : ℕ}`,
for every `ε > 0`, almost surely `(1 - ε) * log m_i ≤ siteFireTime · m_i 0` eventually. -/
theorem ae_eventually_one_sub_mul_log_le_siteFireTime_recordMax {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ θ : Ω → ℕ → ℕ → ℝ} (h : IsIndepForestFire P ξ θ 0)
    (hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
      (1 - ε) * Real.log ((recordMax (ξ ω) (θ ω) 0 i).toNat : ℝ) ≤
        siteFireTime (ξ ω) (θ ω) 0 (recordMax (ξ ω) (θ ω) 0 i).toNat 0 := by
  filter_upwards [ae_strictMono_recordMax_zero_delta h hident,
    ae_eventually_one_sub_mul_log_le_siteFireTime h hε]
    with ω ⟨hmono, hfin, _⟩ hev
  exact (strictMono_toNat_of_strictMono_lt_top hmono hfin).tendsto_atTop.eventually hev

end LowerLogBound

end Papers.arxiv_2411_13419
