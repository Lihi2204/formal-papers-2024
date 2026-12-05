module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad El-Taha, "On BASTA for
   Discrete-Time Queues", arXiv:2410.05032v1, https://arxiv.org/abs/2410.05032v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2410_05032.BASTAScheduling

/-!
# LA-DF Pre-Arrival Distribution and BASTA for Discrete-Time Birth-Death Queues

Formalization of Lemma 3.5 (`eq:las11`, `eq:las12`) for late-arrival departures-first
(`LA-DF`) generalized birth-death models and Theorem 3.6 (`thm:BD`, `eq:bdg`, `eq:bdb=0`,
`eq:bdb=b`) characterizing the stationary pre-arrival and potential-arrival distributions
of discrete-time birth-death queues across all five scheduling rules.

## Main declarations

- `Papers.«arxiv-2410.05032».IsLADFStationary`: stationary balance connecting slot-edge
  probabilities `π(n)` and pre-arrival probabilities `π^A(n)` in a generalized `LA-DF`
  birth-death model.
- `Papers.«arxiv-2410.05032».lem_ladf_pre_arrival`: Lemma 3.5 (`eq:las11`), proving
  `π^A(n) = (1 / α) * (α(n)(1 - β(n))π(n) + α(n + 1)β(n + 1)π(n + 1))`.
- `Papers.«arxiv-2410.05032».lem_ladf_pre_arrival_const_arr`: state-independent arrival
  specialization (`eq:las12`), `π^A(n) = (1 - β(n))π(n) + β(n + 1)π(n + 1)`.
- `Papers.«arxiv-2410.05032».ladf_geom_service_isLADFStationary`,
  `Papers.«arxiv-2410.05032».ladf_geom_service_pre_arrival`: geometric-service specialization
  `π^A(n) = (1 - γ) γ^n` where `γ = α(1 - β) / (β(1 - α))` on the normalized `LA-DF` `Geo/Geo/1`
  stationary slot-edge distribution.
- `Papers.«arxiv-2410.05032».bdRatio`, `bdTailSeries`, `bdPreArrZero`, `bdPreArrDist`:
  birth-death ratio `γ(j) = α(1 - β(j)) / (β(j + 1)(1 - α))` and stationary pre-potential-arrival
  distribution (`eq:bdg`).
- `Papers.«arxiv-2410.05032».bdPreArrDist_detailed_balance`,
  `bdPreArrDist_summable_and_tsum_eq_one`, `bdPreArrDist_unique_of_detailed_balance`: detailed
  balance, normalization `∑' n, π^{PA}(n) = 1`, and uniqueness of (`eq:bdg`).
- `Papers.«arxiv-2410.05032».thm_BD_lasDA_laAF`, `thm_BD_eas_lasIA_laDF`: Theorem 3.6 (`thm:BD`,
  equations `eq:bdb=0` and `eq:bdb=b`) derived from `cor_basta1` and
  `bdPreArrDist_unique_of_detailed_balance` for the two scheduling-rule regimes `β(0) = 0` and
  `β(0) = β`.

## Source correspondence

- `main.tex` (`arXiv:2410.05032`), Section 3.1 (Lemma 3.5,
  equations `eq:las11` and `eq:las12`, geometric-service remark) and Section 3.2 (equation
  `eq:bdg` and Theorem 3.6 `thm:BD`, equations `eq:bdb=0` and `eq:bdb=b`).
-/

public section

namespace Papers.arxiv_2410_05032

open Filter Finset Topology

section LADFModel

/-- Stationary one-step transition balance for a discrete-time `LA-DF` generalized birth-death
queue with state-dependent arrival probabilities `α(n)`, service completion probabilities
`β(n)`, slot-edge distribution `π(n)`, and pre-arrival distribution `π^A(n)`:
in slot `(τ - 1, τ]`, departures precede arrivals, so seeing state `n` just before an arrival
(ending at `n + 1` at edge `τ`) arises either from `Z(τ - 1) = n` with no departure (`1 - β(n)`)
and an arrival (`α(n)`), or from `Z(τ - 1) = n + 1` with a departure (`β(n + 1)`) and an
arrival (`α(n + 1)`), normalized by `α_avg = ∑' k, α(k) * π(k)`. -/
def IsLADFStationary (α β pEdge pArr : ℕ → ℝ) : Prop :=
  Summable pEdge ∧ (∑' k : ℕ, pEdge k) = 1 ∧
  Summable (fun k : ℕ ↦ α k * pEdge k) ∧
  ∀ n : ℕ, (∑' k : ℕ, α k * pEdge k) * pArr n =
    α n * (1 - β n) * pEdge n + α (n + 1) * β (n + 1) * pEdge (n + 1)

/-- **Lemma 3.5 (`lem:ladf`, equation `eq:las11`)**: For any `LA-DF` generalized birth-death
model with state-dependent arrival and service probabilities `α(n)` and `β(n)` and average
arrival probability `α = ∑' k, α(k) * π(k) > 0`,
`π^A(n) = (1 / α) * (α(n)(1 - β(n))π(n) + α(n + 1)β(n + 1)π(n + 1))`. -/
theorem lem_ladf_pre_arrival {α β pEdge pArr : ℕ → ℝ}
    (hstat : IsLADFStationary α β pEdge pArr)
    (hα_pos : 0 < ∑' k : ℕ, α k * pEdge k) (n : ℕ) :
    pArr n =
      (1 / (∑' k : ℕ, α k * pEdge k)) *
        (α n * (1 - β n) * pEdge n + α (n + 1) * β (n + 1) * pEdge (n + 1)) := by
  have hbal := hstat.2.2.2 n
  have hne : (∑' k : ℕ, α k * pEdge k) ≠ 0 := ne_of_gt hα_pos
  rw [← hbal, one_div, inv_mul_cancel_left₀ hne]

/-- **Lemma 3.5 (`lem:ladf`, equation `eq:las12`)**: When arrivals are state-independent
(`α(k) = α₀ > 0` for all `k ≥ 0`), `∑' k, α(k) * π(k) = α₀` and
`π^A(n) = (1 - β(n))π(n) + β(n + 1)π(n + 1)`. -/
theorem lem_ladf_pre_arrival_const_arr {β pEdge pArr : ℕ → ℝ} {α₀ : ℝ}
    (hα₀_pos : 0 < α₀)
    (hstat : IsLADFStationary (fun _ ↦ α₀) β pEdge pArr) (n : ℕ) :
    pArr n = (1 - β n) * pEdge n + β (n + 1) * pEdge (n + 1) := by
  have hsum_one : (∑' k : ℕ, pEdge k) = 1 := hstat.2.1
  have havg : (∑' k : ℕ, α₀ * pEdge k) = α₀ := by
    rw [tsum_mul_left, hsum_one, mul_one]
  have h1 := lem_ladf_pre_arrival hstat (by rw [havg]; exact hα₀_pos) n
  rw [havg] at h1
  have hne : α₀ ≠ 0 := ne_of_gt hα₀_pos
  rw [h1]
  field_simp [hne]

private lemma ladf_geom_balance_zero {α₀ β₀ : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < β₀) (hβ₀_lt : β₀ < 1) :
    let γ := (α₀ * (1 - β₀)) / (β₀ * (1 - α₀))
    (1 - 0) * ((1 - α₀) * (1 - γ)) +
      β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ 1) = (1 - γ) * γ ^ 0 := by
  intro γ
  have h1mα : 1 - α₀ ≠ 0 := by linarith
  have h1mβ : 1 - β₀ ≠ 0 := by linarith
  have hβ₀_ne : β₀ ≠ 0 := by linarith
  have hrel : (1 - α₀) + β₀ * ((1 - α₀) / (1 - β₀)) * γ = 1 := by
    dsimp [γ]
    field_simp [h1mα, h1mβ, hβ₀_ne]
    ring
  calc
    (1 - 0) * ((1 - α₀) * (1 - γ)) +
        β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ 1)
        = ((1 - α₀) + β₀ * ((1 - α₀) / (1 - β₀)) * γ) * (1 - γ) := by ring
    _ = (1 - γ) * γ ^ 0 := by rw [hrel]; ring

private lemma ladf_geom_balance_succ {α₀ β₀ : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < β₀) (hβ₀_lt : β₀ < 1) (m : ℕ) :
    let γ := (α₀ * (1 - β₀)) / (β₀ * (1 - α₀))
    (1 - β₀) * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 1)) +
      β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 2)) =
      (1 - γ) * γ ^ (m + 1) := by
  intro γ
  have h1mα : 1 - α₀ ≠ 0 := by linarith
  have h1mβ : 1 - β₀ ≠ 0 := by linarith
  have hβ₀_ne : β₀ ≠ 0 := by linarith
  have hrel : (1 - β₀ + β₀ * γ) * ((1 - α₀) / (1 - β₀)) = 1 := by
    dsimp [γ]
    field_simp [h1mα, h1mβ, hβ₀_ne]
    ring
  calc
    (1 - β₀) * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 1)) +
        β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 2))
        = ((1 - β₀ + β₀ * γ) * ((1 - α₀) / (1 - β₀))) * ((1 - γ) * γ ^ (m + 1)) := by
            rw [pow_succ]
            ring
    _ = (1 - γ) * γ ^ (m + 1) := by rw [hrel, one_mul]

/-- Joint non-vacuity check for the `LA-DF` geometric-service model (`0 < α₀ < β₀ < 1`):
with `β(0) = 0`, `β(n + 1) = β₀`, and normalized stationary slot-edge distribution
`π(0) = (1 - α₀)(1 - γ)` and `π(n + 1) = ((1 - α₀) / (1 - β₀))(1 - γ) γ^{n + 1}`,
`IsLADFStationary` holds with `pArr n = (1 - γ) γ^n`. -/
theorem ladf_geom_service_isLADFStationary {α₀ β₀ : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < β₀) (hβ₀_lt : β₀ < 1) :
    let γ := (α₀ * (1 - β₀)) / (β₀ * (1 - α₀))
    IsLADFStationary
      (fun _ ↦ α₀)
      (fun n ↦ if n = 0 then 0 else β₀)
      (fun n ↦ if n = 0 then (1 - α₀) * (1 - γ)
        else ((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ n)
      (fun n ↦ (1 - γ) * γ ^ n) := by
  intro γ
  set pEdge : ℕ → ℝ := fun n ↦
    if n = 0 then (1 - α₀) * (1 - γ) else ((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ n
  have h1mα_pos : 0 < 1 - α₀ := by linarith
  have h1mβ_pos : 0 < 1 - β₀ := by linarith
  have hβ₀_pos : 0 < β₀ := lt_trans hα₀_pos hα₀_lt
  have hγ_nn : 0 ≤ γ := div_nonneg (mul_nonneg (le_of_lt hα₀_pos) (le_of_lt h1mβ_pos))
    (mul_nonneg (le_of_lt hβ₀_pos) (le_of_lt h1mα_pos))
  have hγ_lt1 : γ < 1 := by
    rw [div_lt_one (mul_pos hβ₀_pos h1mα_pos)]
    nlinarith
  have hshift : ∀ k : ℕ,
      pEdge (k + 1) = (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ) * γ ^ k := by
    intro k
    simp only [pEdge, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ']
    ring
  have hsumm_shift : Summable (fun k : ℕ ↦ pEdge (k + 1)) := by
    simpa [hshift] using
      (summable_geometric_of_lt_one hγ_nn hγ_lt1).mul_left (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ)
  have hsumm : Summable pEdge := (summable_nat_add_iff 1).mp hsumm_shift
  have h1mγ_ne : 1 - γ ≠ 0 := by linarith
  have h1mα_ne : 1 - α₀ ≠ 0 := by linarith
  have h1mβ_ne : 1 - β₀ ≠ 0 := by linarith
  have hβ₀_ne : β₀ ≠ 0 := by linarith
  have htsum_one : (∑' k : ℕ, pEdge k) = 1 := by
    rw [hsumm.tsum_eq_zero_add]
    simp only [hshift, tsum_mul_left, tsum_geometric_of_lt_one hγ_nn hγ_lt1]
    have hp0 : pEdge 0 = (1 - α₀) * (1 - γ) := by simp [pEdge]
    rw [hp0]
    have hcancel : (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ) * (1 - γ)⁻¹ =
        ((1 - α₀) / (1 - β₀)) * γ := by
      calc
        (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ) * (1 - γ)⁻¹
            = (((1 - α₀) / (1 - β₀)) * γ) * ((1 - γ) * (1 - γ)⁻¹) := by ring
        _ = ((1 - α₀) / (1 - β₀)) * γ := by rw [mul_inv_cancel₀ h1mγ_ne, mul_one]
    rw [hcancel]
    dsimp [γ]
    field_simp [h1mα_ne, h1mβ_ne, hβ₀_ne]
    ring
  refine ⟨hsumm, htsum_one, hsumm.mul_left α₀, fun n ↦ ?_⟩
  have havg : (∑' k : ℕ, α₀ * pEdge k) = α₀ := by
    rw [tsum_mul_left, htsum_one, mul_one]
  rw [havg]
  cases n with
  | zero =>
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, pEdge]
    have h0 :
        (1 - 0) * ((1 - α₀) * (1 - γ)) +
          β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ 1) = (1 - γ) * γ ^ 0 :=
      ladf_geom_balance_zero hα₀_pos hα₀_lt hβ₀_lt
    calc
      α₀ * ((1 - γ) * γ ^ 0)
          = α₀ * ((1 - 0) * ((1 - α₀) * (1 - γ)) +
              β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ 1)) := by rw [← h0]
      _ = α₀ * (1 - 0) * ((1 - α₀) * (1 - γ)) +
            α₀ * β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (0 + 1)) := by ring
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pEdge]
    have hs :
        (1 - β₀) * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 1)) +
          β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 2)) =
          (1 - γ) * γ ^ (m + 1) :=
      ladf_geom_balance_succ hα₀_pos hα₀_lt hβ₀_lt m
    calc
      α₀ * ((1 - γ) * γ ^ (m + 1))
          = α₀ * ((1 - β₀) * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 1)) +
              β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 2))) := by rw [← hs]
      _ = α₀ * (1 - β₀) * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 1)) +
            α₀ * β₀ * (((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ (m + 1 + 1)) := by ring

/-- **Geometric-Service Remark after Lemma 3.5**: For a discrete-time `LA-DF` `Geo/Geo/1`
queue with arrival probability `α₀ ∈ (0, β₀)`, geometric service completion probability
`β₀ ∈ (α₀, 1)` (`β(0) = 0`, `β(n + 1) = β₀`), ratio `γ = α₀(1 - β₀) / (β₀(1 - α₀))`, and
normalized stationary slot-edge distribution `π(0) = (1 - α₀)(1 - γ)` and
`π(n + 1) = ((1 - α₀) / (1 - β₀))(1 - γ) γ^{n + 1}`, equation `eq:las12` yields the geometric
pre-arrival distribution `π^A(n) = (1 - γ) γ^n` for all `n ≥ 0`. -/
theorem ladf_geom_service_pre_arrival {α₀ β₀ : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < β₀) (hβ₀_lt : β₀ < 1)
    {pArr : ℕ → ℝ}
    (hstat : IsLADFStationary
      (fun _ ↦ α₀)
      (fun n ↦ if n = 0 then 0 else β₀)
      (fun n ↦
        let γ := (α₀ * (1 - β₀)) / (β₀ * (1 - α₀))
        if n = 0 then (1 - α₀) * (1 - γ) else ((1 - α₀) / (1 - β₀)) * (1 - γ) * γ ^ n)
      pArr)
    (n : ℕ) :
    pArr n =
      (1 - (α₀ * (1 - β₀)) / (β₀ * (1 - α₀))) *
        ((α₀ * (1 - β₀)) / (β₀ * (1 - α₀))) ^ n := by
  have h := lem_ladf_pre_arrival_const_arr hα₀_pos hstat n
  rw [h]
  cases n with
  | zero =>
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact ladf_geom_balance_zero hα₀_pos hα₀_lt hβ₀_lt
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact ladf_geom_balance_succ hα₀_pos hα₀_lt hβ₀_lt m

end LADFModel

section BirthDeathBASTA

/-- Birth-death ratio `γ(j) = α(1 - β(j)) / (β(j + 1)(1 - α))` for `j ≥ 0`. -/
@[expose] noncomputable def bdRatio (α : ℝ) (β : ℕ → ℝ) (j : ℕ) : ℝ :=
  (α * (1 - β j)) / (β (j + 1) * (1 - α))

theorem bdRatio_def (α : ℝ) (β : ℕ → ℝ) (j : ℕ) :
    bdRatio α β j = (α * (1 - β j)) / (β (j + 1) * (1 - α)) := rfl

/-- Tail series `∑_{k=2}^∞ ∏_{j=1}^{k-1} γ(j)` indexed by `m = k - 2 ∈ ℕ`. -/
noncomputable def bdTailSeries (α : ℝ) (β : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, ∏ j ∈ Icc 1 (m + 1), bdRatio α β j

/-- Normalization constant `π^{PA}(0) = [1 + γ(0)(1 + ∑_{k=2}^∞ ∏_{j=1}^{k-1} γ(j))]⁻¹`
in equation `eq:bdg`. -/
noncomputable def bdPreArrZero (α : ℝ) (β : ℕ → ℝ) : ℝ :=
  (1 + bdRatio α β 0 * (1 + bdTailSeries α β))⁻¹

/-- Stationary pre-potential-arrival distribution `π^{PA}(n)` in equation `eq:bdg`:
- `π^{PA}(0) = [1 + γ(0)(1 + ∑_{k=2}^∞ ∏_{j=1}^{k-1} γ(j))]⁻¹`,
- `π^{PA}(n) = γ(0) (∏_{j=1}^{n-1} γ(j)) π^{PA}(0)` for `n ≥ 1`. -/
noncomputable def bdPreArrDist (α : ℝ) (β : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then bdPreArrZero α β
  else bdRatio α β 0 * (∏ j ∈ Icc 1 (n - 1), bdRatio α β j) * bdPreArrZero α β

@[simp]
theorem bdPreArrDist_zero (α : ℝ) (β : ℕ → ℝ) :
    bdPreArrDist α β 0 = bdPreArrZero α β := by
  simp [bdPreArrDist]

theorem bdPreArrDist_of_pos (α : ℝ) (β : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    bdPreArrDist α β n =
      bdRatio α β 0 * (∏ j ∈ Icc 1 (n - 1), bdRatio α β j) * bdPreArrZero α β := by
  have hne : n ≠ 0 := by omega
  simp [bdPreArrDist, hne]

/-- Detailed balance `π^{PA}(j + 1) = γ(j) * π^{PA}(j)` holds for every `j ≥ 0`. -/
theorem bdPreArrDist_detailed_balance (α : ℝ) (β : ℕ → ℝ) (j : ℕ) :
    bdPreArrDist α β (j + 1) = bdRatio α β j * bdPreArrDist α β j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [bdPreArrDist_of_pos α β le_rfl, bdPreArrDist_zero]
    simp
  · rw [bdPreArrDist_of_pos α β (by omega), bdPreArrDist_of_pos α β hj]
    simp only [Nat.add_sub_cancel]
    have hsplit : Icc 1 j = insert j (Icc 1 (j - 1)) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : j ∉ Icc 1 (j - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert hnotmem]
    ring

/-- Under nonnegativity and tail summability of `∏_{j=1}^{k-1} γ(j)`, `bdPreArrDist α β` is
summable and sums to `1`. -/
theorem bdPreArrDist_summable_and_tsum_eq_one {α : ℝ} {β : ℕ → ℝ}
    (hγ0 : 0 ≤ bdRatio α β 0)
    (hγ : ∀ j : ℕ, 1 ≤ j → 0 ≤ bdRatio α β j)
    (hsumm : Summable (fun m : ℕ ↦ ∏ j ∈ Icc 1 (m + 1), bdRatio α β j)) :
    Summable (bdPreArrDist α β) ∧ (∑' n : ℕ, bdPreArrDist α β n) = 1 := by
  have hshift2 : ∀ m : ℕ,
      bdPreArrDist α β (m + 2) =
        (bdRatio α β 0 * bdPreArrZero α β) * (∏ j ∈ Icc 1 (m + 1), bdRatio α β j) := by
    intro m
    rw [bdPreArrDist_of_pos α β (by omega)]
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    ring
  have hsumm_shift2 : Summable (fun m : ℕ ↦ bdPreArrDist α β (m + 2)) := by
    simpa [hshift2] using hsumm.mul_left (bdRatio α β 0 * bdPreArrZero α β)
  have hsumm_shift1 : Summable (fun k : ℕ ↦ bdPreArrDist α β (k + 1)) :=
    (summable_nat_add_iff 1).mp hsumm_shift2
  have hsumm_all : Summable (bdPreArrDist α β) :=
    (summable_nat_add_iff 1).mp hsumm_shift1
  have htail_nn : 0 ≤ bdTailSeries α β :=
    tsum_nonneg fun m ↦ Finset.prod_nonneg fun j hj ↦ hγ j (Finset.mem_Icc.mp hj).1
  have hdenom_pos : 0 < 1 + bdRatio α β 0 * (1 + bdTailSeries α β) := by
    have : 0 ≤ bdRatio α β 0 * (1 + bdTailSeries α β) := mul_nonneg hγ0 (by linarith)
    linarith
  have hdenom_ne : 1 + bdRatio α β 0 * (1 + bdTailSeries α β) ≠ 0 := ne_of_gt hdenom_pos
  have htsum : (∑' n : ℕ, bdPreArrDist α β n) = 1 := by
    rw [hsumm_all.tsum_eq_zero_add, hsumm_shift1.tsum_eq_zero_add]
    simp only [hshift2, tsum_mul_left]
    rw [bdPreArrDist_zero, bdPreArrDist_of_pos α β le_rfl]
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.prod_empty, mul_one]
    dsimp [bdPreArrZero, bdTailSeries]
    calc
      (1 + bdRatio α β 0 * (1 + ∑' m : ℕ, ∏ j ∈ Icc 1 (m + 1), bdRatio α β j))⁻¹ +
          (bdRatio α β 0 *
            (1 + bdRatio α β 0 * (1 + ∑' m : ℕ, ∏ j ∈ Icc 1 (m + 1), bdRatio α β j))⁻¹ +
            bdRatio α β 0 *
              (1 + bdRatio α β 0 * (1 + ∑' m : ℕ, ∏ j ∈ Icc 1 (m + 1), bdRatio α β j))⁻¹ *
              ∑' m : ℕ, ∏ j ∈ Icc 1 (m + 1), bdRatio α β j)
          = (1 + bdRatio α β 0 * (1 + ∑' m : ℕ, ∏ j ∈ Icc 1 (m + 1), bdRatio α β j)) *
              (1 + bdRatio α β 0 * (1 + ∑' m : ℕ, ∏ j ∈ Icc 1 (m + 1), bdRatio α β j))⁻¹ := by
              ring
      _ = 1 := mul_inv_cancel₀ hdenom_ne
  exact ⟨hsumm_all, htsum⟩

/-- Uniqueness of stationary solution (`eq:bdg`): any summable sequence `p : ℕ → ℝ`
satisfying `p(j + 1) = γ(j) p(j)` for all `j ≥ 0` and `∑' n, p(n) = 1` equals
`bdPreArrDist α β n` for every `n ≥ 0`. -/
theorem bdPreArrDist_unique_of_detailed_balance {α : ℝ} {β p : ℕ → ℝ}
    (hp_summ : Summable p) (hp_one : (∑' n : ℕ, p n) = 1)
    (hbal : ∀ j : ℕ, p (j + 1) = bdRatio α β j * p j)
    (hγ0 : 0 ≤ bdRatio α β 0)
    (hγ : ∀ j : ℕ, 1 ≤ j → 0 ≤ bdRatio α β j)
    (n : ℕ) :
    p n = bdPreArrDist α β n := by
  have hp_form : ∀ k : ℕ, p k = (if k = 0 then 1
      else bdRatio α β 0 * ∏ j ∈ Icc 1 (k - 1), bdRatio α β j) * p 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hbal k, ih]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Nat.ne_of_gt hk]
        have hsplit : Icc 1 k = insert k (Icc 1 (k - 1)) := by
          ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k ∉ Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.prod_insert hnotmem]
        ring
  have hshift2 : ∀ m : ℕ,
      p (m + 2) = (bdRatio α β 0 * p 0) * (∏ j ∈ Icc 1 (m + 1), bdRatio α β j) := by
    intro m
    rw [hp_form (m + 2)]
    have hsub : m + 2 - 1 = m + 1 := by omega
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, hsub]
    ring
  have hp_shift1 : Summable (fun k : ℕ ↦ p (k + 1)) := (summable_nat_add_iff 1).mpr hp_summ
  have hp_shift2 : Summable (fun m : ℕ ↦ p (m + 2)) := (summable_nat_add_iff 1).mpr hp_shift1
  have htail_nn : 0 ≤ bdTailSeries α β :=
    tsum_nonneg fun m ↦ Finset.prod_nonneg fun j hj ↦ hγ j (Finset.mem_Icc.mp hj).1
  have hdenom_pos : 0 < 1 + bdRatio α β 0 * (1 + bdTailSeries α β) := by
    have : 0 ≤ bdRatio α β 0 * (1 + bdTailSeries α β) := mul_nonneg hγ0 (by linarith)
    linarith
  have hp_sum_eq : (∑' k : ℕ, p k) = (1 + bdRatio α β 0 * (1 + bdTailSeries α β)) * p 0 := by
    rw [hp_summ.tsum_eq_zero_add, hp_shift1.tsum_eq_zero_add]
    simp only [hshift2, tsum_mul_left, bdTailSeries]
    rw [hp_form 1]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self,
      Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty, mul_one]
    ring
  have hp0 : p 0 = bdPreArrZero α β := by
    rw [hp_one] at hp_sum_eq
    dsimp [bdPreArrZero]
    exact eq_inv_of_mul_eq_one_right hp_sum_eq.symm
  rw [hp_form n, hp0]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bdPreArrDist_zero]
  · simp [bdPreArrDist_of_pos α β hn, Nat.ne_of_gt hn]

/-- **Theorem 3.6(i) (`thm:BD`, equation `eq:bdb=0`)**: For a discrete-time birth-death queue
`tr` under `LAS-DA` or `LA-AF` scheduling (`β(0) = 0`), with Bernoulli arrival probability
`α ∈ (0, 1)`, sample-path `LBA` (`HasStateArrivalRate tr {n} α`), `β(1) ≠ 0`, and normalized
stationary potential-arrival distribution `pPreArr` satisfying detailed balance
`pPreArr (j + 1) = γ(j) pPreArr j`, `cor_basta1` and `bdPreArrDist_unique_of_detailed_balance`
yield `γ(0) = α / (β(1)(1 - α))` and
- `π^A(0) = π^{PA}(0) = [1 + (α / (β(1)(1 - α)))(1 + ∑_{k=2}^∞ ∏_{j=1}^{k-1} γ(j))]⁻¹`,
- `π^A(n) = π^{PA}(n) = (α / (β(1)(1 - α))) (∏_{j=1}^{n-1} γ(j)) π^{PA}(0)` for `n ≥ 1`. -/
theorem thm_BD_lasDA_laAF (tr : QueueTrace ℕ) {r : SchedulingRule} (hr : r = .lasDA ∨ r = .laAF)
    {α β₁ : ℝ} {β pArr pPreArr : ℕ → ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hlam : HasArrivalRate tr α)
    (hlba : ∀ n : ℕ, HasStateArrivalRate tr {n} α)
    (hpArr : ∀ n : ℕ, HasArrDist tr {n} (pArr n))
    (hpPre : ∀ n : ℕ, HasPreArrDist tr {n} (pPreArr n))
    (hpPre_pos : ∀ n : ℕ, 0 < pPreArr n)
    (hpPre_summ : Summable pPreArr)
    (hpPre_one : (∑' n : ℕ, pPreArr n) = 1)
    (hbal : ∀ j : ℕ, pPreArr (j + 1) = bdRatio α β j * pPreArr j)
    (hγ0 : 0 ≤ bdRatio α β 0)
    (hγ : ∀ j : ℕ, 1 ≤ j → 0 ≤ bdRatio α β j)
    (_hβ1 : β 1 ≠ 0)
    (hβ0 : β 0 = r.zeroStateDepartureProb β₁)
    (n : ℕ) :
    (n = 0 → pArr 0 = pPreArr 0 ∧
      pPreArr 0 =
        (1 + (α / (β 1 * (1 - α))) * (1 + bdTailSeries α β))⁻¹) ∧
    (1 ≤ n → pArr n = pPreArr n ∧
      pPreArr n =
        (α / (β 1 * (1 - α))) * (∏ j ∈ Icc 1 (n - 1), bdRatio α β j) * pPreArr 0) := by
  have hbasta : ∀ k : ℕ, pArr k = pPreArr k := fun k ↦
    cor_basta1 tr r {k} hα_pos hα_lt hlam (hlba k) (hpArr k) (hpPre k) (hpPre_pos k)
  have hdist : ∀ k : ℕ, pPreArr k = bdPreArrDist α β k := fun k ↦
    bdPreArrDist_unique_of_detailed_balance hpPre_summ hpPre_one hbal hγ0 hγ k
  have hβ0_zero : β 0 = 0 := by
    rcases hr with rfl | rfl <;> simp [hβ0]
  have hγ0_eq : bdRatio α β 0 = α / (β 1 * (1 - α)) := by
    simp [bdRatio_def, hβ0_zero]
  refine ⟨fun _ ↦ ?_, fun hn ↦ ?_⟩
  · refine ⟨hbasta 0, ?_⟩
    rw [hdist 0, bdPreArrDist_zero, bdPreArrZero, hγ0_eq]
  · refine ⟨hbasta n, ?_⟩
    rw [hdist n, hdist 0, bdPreArrDist_of_pos α β hn, bdPreArrDist_zero, hγ0_eq]

/-- **Theorem 3.6(ii) (`thm:BD`, equation `eq:bdb=b`)**: For a discrete-time birth-death queue
`tr` under `EAS`, `LAS-IA`, or `LA-DF` scheduling (`β(0) = β₁`), with Bernoulli arrival
probability `α ∈ (0, 1)`, sample-path `LBA` (`HasStateArrivalRate tr {n} α`), `β(1) ≠ 0`, and
normalized stationary potential-arrival distribution `pPreArr` satisfying detailed balance
`pPreArr (j + 1) = γ(j) pPreArr j`, `cor_basta1` and `bdPreArrDist_unique_of_detailed_balance`
yield `γ(0) = α(1 - β₁) / (β(1)(1 - α))` and
- `π^A(0) = π^{PA}(0) = [1 + (α(1 - β₁) / (β(1)(1 - α)))(1 + ∑_{k=2}^∞ ∏_{j=1}^{k-1} γ(j))]⁻¹`,
- `π^A(n) = π^{PA}(n) = (α(1 - β₁) / (β(1)(1 - α))) (∏_{j=1}^{n-1} γ(j)) π^{PA}(0)` for `n ≥ 1`. -/
theorem thm_BD_eas_lasIA_laDF (tr : QueueTrace ℕ) {r : SchedulingRule}
    (hr : r = .eas ∨ r = .lasIA ∨ r = .laDF)
    {α β₁ : ℝ} {β pArr pPreArr : ℕ → ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hlam : HasArrivalRate tr α)
    (hlba : ∀ n : ℕ, HasStateArrivalRate tr {n} α)
    (hpArr : ∀ n : ℕ, HasArrDist tr {n} (pArr n))
    (hpPre : ∀ n : ℕ, HasPreArrDist tr {n} (pPreArr n))
    (hpPre_pos : ∀ n : ℕ, 0 < pPreArr n)
    (hpPre_summ : Summable pPreArr)
    (hpPre_one : (∑' n : ℕ, pPreArr n) = 1)
    (hbal : ∀ j : ℕ, pPreArr (j + 1) = bdRatio α β j * pPreArr j)
    (hγ0 : 0 ≤ bdRatio α β 0)
    (hγ : ∀ j : ℕ, 1 ≤ j → 0 ≤ bdRatio α β j)
    (_hβ1 : β 1 ≠ 0)
    (hβ0 : β 0 = r.zeroStateDepartureProb β₁)
    (n : ℕ) :
    (n = 0 → pArr 0 = pPreArr 0 ∧
      pPreArr 0 =
        (1 + (α * (1 - β₁) / (β 1 * (1 - α))) * (1 + bdTailSeries α β))⁻¹) ∧
    (1 ≤ n → pArr n = pPreArr n ∧
      pPreArr n =
        (α * (1 - β₁) / (β 1 * (1 - α))) *
          (∏ j ∈ Icc 1 (n - 1), bdRatio α β j) * pPreArr 0) := by
  have hbasta : ∀ k : ℕ, pArr k = pPreArr k := fun k ↦
    cor_basta1 tr r {k} hα_pos hα_lt hlam (hlba k) (hpArr k) (hpPre k) (hpPre_pos k)
  have hdist : ∀ k : ℕ, pPreArr k = bdPreArrDist α β k := fun k ↦
    bdPreArrDist_unique_of_detailed_balance hpPre_summ hpPre_one hbal hγ0 hγ k
  have hβ0_eq : β 0 = β₁ := by
    rcases hr with rfl | rfl | rfl <;> simp [hβ0]
  have hγ0_eq : bdRatio α β 0 = α * (1 - β₁) / (β 1 * (1 - α)) := by
    simp [bdRatio_def, hβ0_eq]
  refine ⟨fun _ ↦ ?_, fun hn ↦ ?_⟩
  · refine ⟨hbasta 0, ?_⟩
    rw [hdist 0, bdPreArrDist_zero, bdPreArrZero, hγ0_eq]
  · refine ⟨hbasta n, ?_⟩
    rw [hdist n, hdist 0, bdPreArrDist_of_pos α β hn, bdPreArrDist_zero, hγ0_eq]

/-- Geometric service specialization of Theorem 3.6 (`β(j) = β₁` for all `j ≥ 1` with
`0 < α < β₁ < 1`): the tail series evaluates in closed form to `γ / (1 - γ)` where
`γ = α(1 - β₁) / (β₁(1 - α)) < 1`, giving explicit closed-form pre-arrival probabilities
for both scheduling-rule regimes. -/
theorem thm_BD_geom_service {α β₁ : ℝ} {β : ℕ → ℝ}
    (hα_pos : 0 < α) (hα_lt : α < β₁) (hβ₁_lt : β₁ < 1)
    (hβ_geom : ∀ j : ℕ, 1 ≤ j → β j = β₁) :
    bdTailSeries α β =
      ((α * (1 - β₁)) / (β₁ * (1 - α))) / (1 - (α * (1 - β₁)) / (β₁ * (1 - α))) := by
  set γ := (α * (1 - β₁)) / (β₁ * (1 - α))
  have h1mα : 0 < 1 - α := by linarith
  have h1mβ : 0 < 1 - β₁ := by linarith
  have hβ₁_pos : 0 < β₁ := lt_trans hα_pos hα_lt
  have hγ_nonneg : 0 ≤ γ := div_nonneg (mul_nonneg (le_of_lt hα_pos) (le_of_lt h1mβ))
    (mul_nonneg (le_of_lt hβ₁_pos) (le_of_lt h1mα))
  have hγ_lt_one : γ < 1 := by
    rw [div_lt_one (mul_pos hβ₁_pos h1mα)]
    nlinarith
  have hprod : ∀ m : ℕ, (∏ j ∈ Icc 1 (m + 1), bdRatio α β j) = γ ^ (m + 1) := by
    intro m
    have hconst : ∀ j ∈ Icc 1 (m + 1), bdRatio α β j = γ := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [bdRatio_def, hβ_geom j hj1, hβ_geom (j + 1) (by omega)]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Nat.card_Icc]
    simp
  rw [bdTailSeries]
  simp_rw [hprod, pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one hγ_nonneg hγ_lt_one]
  ring

end BirthDeathBASTA

end Papers.arxiv_2410_05032
