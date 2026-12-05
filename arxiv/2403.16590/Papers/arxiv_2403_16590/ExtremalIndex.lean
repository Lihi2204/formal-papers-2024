module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor D'Arcy, Jonathan A Tawn, "Extremal
   properties of max-autoregressive moving average processes for modelling extreme river flows",
   arXiv:2403.16590 (v1), https://arxiv.org/abs/2403.16590. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.ExtremalIndex
public import Papers.arxiv_2403_16590.StationarityUniqueness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Independence.InfinitePi

/-!
# Extremal Index, O'Brien Conditional Limit, and Finite-Block Weight Formulas

Exact extremal index `θ = γ * max {β_0, ..., β_q}` for stationary `Max-ARMA(p, q)` processes
(Proposition 2), finite-block weight sum sandwiches, O'Brien's (1987) conditional limit under
`p_n = o(u_n)`, and counterexamples for two compiled-source discrepancies: `p_n = O(n)` in O'Brien's
limit (`Sections/extremal_index.tex`) and the finite-`n` formulas (`Sections/proofs.tex` L116, 120).

All results are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2403.16590».extremalIndexParam`: theoretical extremal index `γ(1) * β_M`.
* `Papers.«arxiv-2403.16590».blockMaxWeightSum`: finite-block weight sum `W(n)` and asymptotics.
* `Papers.«arxiv-2403.16590».hasExtremalIndex_causalMaxArma`,
  `Papers.«arxiv-2403.16590».hasExtremalIndex_of_isMaxArmaProcess`,
  `Papers.«arxiv-2403.16590».hasExtremalIndex_one_zero`: Proposition 2 (`HasExtremalIndex`).
* `Papers.«arxiv-2403.16590».tendsto_obrien_causalMaxArma`,
  `Papers.«arxiv-2403.16590».tendsto_obrien_of_isMaxArmaProcess`,
  `Papers.«arxiv-2403.16590».counterexample_obrien_linear_block_len`: O'Brien limit & erratum.
* `Papers.«arxiv-2403.16590».paperProofBlockMaxFormula`,
  `Papers.«arxiv-2403.16590».paperProofBlockMaxExpandedFormula`,
  `Papers.«arxiv-2403.16590».counterexample_prop2_finite_n_proof_formula`: finite-`n` erratum.

## Source correspondence

`arXiv:2403.16590v1`: `Sections/extremal_index.tex` and
`Sections/proofs.tex` (L62–137). See `README.md#formalization-notes` for both errata.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

/-! ### 1. Theoretical Extremal Index Parameter -/

section ExtremalIndexParam

/-- Theoretical extremal index `θ = γ(1) * β_M` of a stationary `Max-ARMA(p, q)` process. -/
noncomputable def extremalIndexParam {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) : ℝ :=
  gammaParam hp α β 1 * betaMax β

/-- Definitional unfolding of `extremalIndexParam`. -/
theorem extremalIndexParam_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) :
    extremalIndexParam hp α β = gammaParam hp α β 1 * betaMax β := by rfl

/-- Under stationarity, `0 < extremalIndexParam hp α β`. -/
theorem extremalIndexParam_pos {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) : 0 < extremalIndexParam hp α β :=
  mul_pos (gammaParam_pos h one_pos) ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1.betaMax_pos

/-- Under stationarity, `betaMax β ≤ ∑' τ : ℕ, gammaSeq hp α β τ`. -/
theorem betaMax_le_tsum_gammaSeq {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) : betaMax β ≤ ∑' τ : ℕ, gammaSeq hp α β τ := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  obtain ⟨j, hj⟩ := exists_eq_betaMax β
  calc betaMax β = β j := hj.symm
    _ = maCoeff β j.1 := (maCoeff_fin β j).symm
    _ ≤ gammaSeq hp α β j.1 := maCoeff_le_gammaSeq hc j.1
    _ ≤ ∑' τ : ℕ, gammaSeq hp α β τ :=
        (summable_gammaSeq h).le_tsum j.1 fun τ _ ↦ gammaSeq_nonneg hc τ

/-- Under stationarity, `extremalIndexParam hp α β ≤ 1`. -/
theorem extremalIndexParam_le_one {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) : extremalIndexParam hp α β ≤ 1 := by
  rw [extremalIndexParam_def, gammaParam_def, one_mul, inv_mul_eq_div,
    div_le_one (lt_of_lt_of_le zero_lt_one (one_le_tsum_gammaSeq h))]
  exact betaMax_le_tsum_gammaSeq h

/-- Under stationarity, `extremalIndexParam hp α β ∈ Set.Ioc 0 1`. -/
theorem extremalIndexParam_mem_Ioc {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) : extremalIndexParam hp α β ∈ Set.Ioc 0 1 :=
  ⟨extremalIndexParam_pos h, extremalIndexParam_le_one h⟩

/-- Expression of `extremalIndexParam` via `gammaParam hp α β σ` for any scale `σ > 0`. -/
theorem extremalIndexParam_eq_div_sigma {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    extremalIndexParam hp α β = (gammaParam hp α β σ / σ) * betaMax β := by
  rw [extremalIndexParam_def, gammaParam_def, gammaParam_def, one_mul,
    mul_div_cancel_left₀ _ hσ.ne']

/-- For `Max-ARMA(1, 0)`, `extremalIndexParam` reduces to `1 - α 0`. -/
theorem extremalIndexParam_one_zero {α : Fin 1 → ℝ} {β : Fin 1 → ℝ}
    (h : IsStationaryMaxArmaCoeffs (le_refl 1) α β) :
    extremalIndexParam (le_refl 1) α β = 1 - α 0 := by
  have hc := ((isStationaryMaxArmaCoeffs_iff (le_refl 1) α β).mp h).1
  have hbeta : betaMax β = 1 := le_antisymm
    (by rw [betaMax_def, Finset.sup'_le_iff]; intro j _; rw [Fin.eq_zero j, hc.beta_zero])
    hc.one_le_betaMax
  rw [extremalIndexParam_def, gammaParam_one_zero h, hbeta, mul_one]

end ExtremalIndexParam

/-! ### 2. Finite-Block Weight Sums and Asymptotic Limits -/

section BlockWeightSum

private noncomputable abbrev unitWeight {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (n : ℕ) (s : ℤ) : ℝ :=
  blockThreshWeight hp α β (fun i : Fin n ↦ (i.1 : ℤ)) (fun _ ↦ 1) s

/-- Unit-threshold finite-block innovation weight sum `W(n) = ∑' s : ℤ, w_n(s)` for
`Max-ARMA(p, q)` block maxima over `{0, ..., n - 1}`. -/
noncomputable def blockMaxWeightSum {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (n : ℕ) : ℝ :=
  ∑' s : ℤ, blockThreshWeight hp α β (fun i : Fin n ↦ (i.1 : ℤ)) (fun _ ↦ 1) s

/-- Definitional unfolding of `blockMaxWeightSum`. -/
theorem blockMaxWeightSum_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (n : ℕ) :
    blockMaxWeightSum hp α β n =
      ∑' s : ℤ, blockThreshWeight hp α β (fun i : Fin n ↦ (i.1 : ℤ)) (fun _ ↦ 1) s := by rfl

/-- `blockMaxWeightSum` is always nonnegative. -/
theorem blockMaxWeightSum_nonneg {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (n : ℕ) : 0 ≤ blockMaxWeightSum hp α β n :=
  tsum_nonneg fun s ↦ blockThreshWeight_nonneg hp α β _ _ s

private lemma unitWeight_eq_of {n p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    {s : ℤ} {v : ℝ} (hv : 0 ≤ v)
    (hub : ∀ i : Fin n, s ≤ (i.1 : ℤ) → gammaSeq hp α β ((i.1 : ℤ) - s).toNat ≤ v)
    (hlb : ∃ i : Fin n, s ≤ (i.1 : ℤ) ∧ v ≤ gammaSeq hp α β ((i.1 : ℤ) - s).toNat) :
    unitWeight hp α β n s = v := by
  obtain ⟨i, his, hiv⟩ := hlb
  refine le_antisymm ((blockThreshWeight_le_iff _ _ _ _ _ _ hv).mpr fun j hj ↦ by
    rw [div_one]; exact hub j hj) ?_
  have hle := div_le_blockThreshWeight hp α β (fun j : Fin n ↦ (j.1 : ℤ)) (fun _ ↦ 1) his
  rw [div_one] at hle; exact hiv.trans hle

private lemma blockThreshWeight_shift_const {n p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (t₀ : ℤ) {u : ℝ} (hu : 0 < u) (s : ℤ) :
    blockThreshWeight hp α β (fun i : Fin n ↦ t₀ + (i.1 : ℤ)) (fun _ ↦ u) s =
      unitWeight hp α β n (s - t₀) / u := by
  refine le_antisymm ?_ ?_
  · refine (blockThreshWeight_le_iff _ _ _ _ _ _
      (div_nonneg (blockThreshWeight_nonneg _ _ _ _ _ _) hu.le)).mpr fun i hi ↦ ?_
    have hle := div_le_blockThreshWeight hp α β (fun j : Fin n ↦ (j.1 : ℤ)) (fun _ ↦ 1)
      (show s - t₀ ≤ (i.1 : ℤ) by omega)
    rw [div_one, show ((i.1 : ℤ) - (s - t₀)).toNat = (t₀ + (i.1 : ℤ) - s).toNat by
      congr 1; omega] at hle
    exact div_le_div_of_nonneg_right hle hu.le
  · rw [div_le_iff₀ hu, blockThreshWeight_le_iff _ _ _ _ _ _
      (mul_nonneg (blockThreshWeight_nonneg _ _ _ _ _ _) hu.le)]
    intro i hi'
    have hle := div_le_blockThreshWeight hp α β (fun j : Fin n ↦ t₀ + (j.1 : ℤ)) (fun _ ↦ u)
      (show s ≤ t₀ + (i.1 : ℤ) by omega)
    rw [div_le_iff₀ hu] at hle
    rwa [div_one, show ((i.1 : ℤ) - (s - t₀)).toNat = (t₀ + (i.1 : ℤ) - s).toNat by
      congr 1; omega]

/-- Shift and threshold-scaling invariance of `∑' s : ℤ, blockThreshWeight`. -/
theorem tsum_blockThreshWeight_shift_const {n p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (t₀ : ℤ) {u : ℝ} (hu : 0 < u) :
    (∑' s : ℤ, blockThreshWeight hp α β (fun i : Fin n ↦ t₀ + (i.1 : ℤ)) (fun _ ↦ u) s) =
      blockMaxWeightSum hp α β n / u := by
  simp_rw [blockThreshWeight_shift_const hp α β t₀ hu, tsum_div_const]
  have hsub : (∑' x : ℤ, unitWeight hp α β n (x - t₀)) = ∑' s : ℤ, unitWeight hp α β n s :=
    (Equiv.subRight t₀).tsum_eq (unitWeight hp α β n)
  rw [hsub, blockMaxWeightSum_def]

/-- Geometric tail constant bounding negative-time innovation weights independently of `n`. -/
noncomputable def blockTailConstant {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) : ℝ :=
  ∑' r : ℕ, betaMax β * (alphaMax hp α) ^ ((r + 1 - q) / p)

/-- Definitional unfolding of `blockTailConstant`. -/
theorem blockTailConstant_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) :
    blockTailConstant hp α β =
      ∑' r : ℕ, betaMax β * (alphaMax hp α) ^ ((r + 1 - q) / p) := by rfl

private lemma summable_blockTail {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) :
    Summable (fun r : ℕ ↦ betaMax β * (alphaMax hp α) ^ ((r + 1 - q) / p)) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  set r := alphaMax hp α; have hr_pos := hc.alphaMax_pos; have hr_lt := h.alphaMax_lt_one
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let s : ℝ := r ^ ((1 : ℝ) / (p : ℝ))
  have hs_lt : s < 1 := Real.rpow_lt_one hr_pos.le hr_lt (by positivity)
  have hgeo : Summable (fun k : ℕ ↦ betaMax β * (r ^ (-(q : ℝ) / p - 1) * s ^ k)) :=
    ((summable_geometric_of_lt_one (Real.rpow_nonneg hr_pos.le _) hs_lt).mul_left _).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg hc.betaMax_pos.le (pow_nonneg hr_pos.le _)) (fun k ↦ ?_) hgeo
  refine mul_le_mul_of_nonneg_left ?_ hc.betaMax_pos.le
  have hsub : k ≤ (k + 1 - q) + q := by omega
  have hdiv : k + 1 - q < ((k + 1 - q) / p + 1) * p := by
    have := Nat.div_add_mod (k + 1 - q) p; have := Nat.mod_lt (k + 1 - q) hp; nlinarith
  have hk_real : ((k : ℝ) - q) / p - 1 ≤ (((k + 1 - q) / p : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
    have hcast : (k : ℝ) ≤ (((k + 1 - q) / p + 1 : ℕ) : ℝ) * p + q := by
      exact_mod_cast (by omega : k ≤ ((k + 1 - q) / p + 1) * p + q)
    push_cast at hcast; linarith
  calc r ^ ((k + 1 - q) / p) = r ^ (((k + 1 - q) / p : ℕ) : ℝ) := (Real.rpow_natCast r _).symm
    _ ≤ r ^ (((k : ℝ) - q) / p - 1) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt.le hk_real
    _ = r ^ (-(q : ℝ) / p - 1) * s ^ k := by
        rw [show ((k : ℝ) - q) / p - 1 = (-(q : ℝ) / p - 1) + ((1 : ℝ) / p) * (k : ℝ) by ring,
          Real.rpow_add hr_pos, Real.rpow_mul hr_pos.le, Real.rpow_natCast]

/-- `blockTailConstant` is always nonnegative under stationarity. -/
theorem blockTailConstant_nonneg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) : 0 ≤ blockTailConstant hp α β :=
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  tsum_nonneg fun _ ↦ mul_nonneg hc.betaMax_pos.le (pow_nonneg hc.alphaMax_pos.le _)

private lemma unitWeight_le_betaMax {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (n : ℕ) (s : ℤ) :
    unitWeight hp α β n s ≤ betaMax β :=
  (blockThreshWeight_le_iff _ _ _ _ _ s
    ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1.betaMax_pos.le).mpr
    fun _ _ ↦ by rw [div_one]; exact gammaSeq_le_betaMax h _

private lemma unitWeight_of_ge_nat {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (n : ℕ) {s : ℤ} (hs : (n : ℤ) ≤ s) :
    unitWeight hp α β n s = 0 :=
  le_antisymm ((blockThreshWeight_le_iff _ _ _ _ _ s le_rfl).mpr fun i hi ↦ by omega)
    (blockThreshWeight_nonneg hp α β _ _ s)

private lemma unitWeight_eq_betaMax_of_lt_sub {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (n k : ℕ) (hk : k + q < n) :
    unitWeight hp α β n (k : ℤ) = betaMax β := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  obtain ⟨j, hj⟩ := exists_eq_betaMax β
  refine unitWeight_eq_of hc.betaMax_pos.le (fun _ _ ↦ gammaSeq_le_betaMax h _)
    ⟨⟨k + j.1, by have := j.2; omega⟩, by dsimp; omega, ?_⟩
  rw [show (((⟨k + j.1, by have := j.2; omega⟩ : Fin n).1 : ℤ) - k).toNat = j.1 by dsimp; omega,
    ← hj, ← maCoeff_fin β j]
  exact maCoeff_le_gammaSeq hc j.1

private lemma unitWeight_neg_le {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) (n r : ℕ) :
    unitWeight hp α β n (-((r : ℤ) + 1)) ≤ betaMax β * (alphaMax hp α) ^ ((r + 1 - q) / p) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  refine (blockThreshWeight_le_iff _ _ _ _ _ _
    (mul_nonneg hc.betaMax_pos.le (pow_nonneg hc.alphaMax_pos.le _))).mpr fun i _ ↦ ?_
  rw [div_one, show ((i.1 : ℤ) - (-((r : ℤ) + 1))).toNat = i.1 + r + 1 by omega]
  exact (gammaSeq_le_betaMax_mul_pow h _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hc.alphaMax_pos.le h.alphaMax_lt_one.le
      (Nat.div_le_div_right (by omega))) hc.betaMax_pos.le)

private lemma summable_unitWeight_neg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (n : ℕ) :
    Summable (fun r : ℕ ↦ unitWeight hp α β n (-((r : ℤ) + 1))) :=
  Summable.of_nonneg_of_le (fun _ ↦ blockThreshWeight_nonneg hp α β _ _ _)
    (unitWeight_neg_le h n) (summable_blockTail h)

private lemma blockMaxWeightSum_eq_range_add_neg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (n : ℕ) :
    blockMaxWeightSum hp α β n =
      (∑ k ∈ Finset.range n, unitWeight hp α β n (k : ℤ)) +
      ∑' r : ℕ, unitWeight hp α β n (-((r : ℤ) + 1)) := by
  have hzero : ∀ k ∉ Finset.range n, unitWeight hp α β n (k : ℤ) = 0 := fun k hk ↦
    unitWeight_of_ge_nat hp α β n (Nat.cast_le.mpr (by simpa [Finset.mem_range, not_lt] using hk))
  rw [blockMaxWeightSum_def,
    tsum_of_nat_of_neg_add_one (summable_of_ne_finset_zero hzero) (summable_unitWeight_neg h n),
    tsum_eq_sum hzero]

/-- Lower sandwich bound `((n : ℝ) - q) * β_M ≤ blockMaxWeightSum hp α β n`. -/
theorem blockMaxWeightSum_ge {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) (n : ℕ) :
    ((n : ℝ) - (q : ℝ)) * betaMax β ≤ blockMaxWeightSum hp α β n := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  by_cases hnq : q ≤ n
  · rw [blockMaxWeightSum_eq_range_add_neg h n]
    have hneg_nn : 0 ≤ ∑' r : ℕ, unitWeight hp α β n (-((r : ℤ) + 1)) :=
      tsum_nonneg fun _ ↦ blockThreshWeight_nonneg hp α β _ _ _
    have hpos_ge := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n q))
      (fun k _ _ ↦ blockThreshWeight_nonneg hp α β (fun i : Fin n ↦ (i.1 : ℤ)) (fun _ ↦ 1) k)
    have hconst : ∑ k ∈ Finset.range (n - q), unitWeight hp α β n (k : ℤ) =
        ((n : ℝ) - (q : ℝ)) * betaMax β := by
      rw [Finset.sum_congr rfl fun k hk ↦
          unitWeight_eq_betaMax_of_lt_sub h n k (by rw [Finset.mem_range] at hk; omega),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hnq]
    linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr (Nat.le_of_not_le hnq)))
      hc.betaMax_pos.le).trans (blockMaxWeightSum_nonneg hp α β n)

/-- Upper sandwich bound `blockMaxWeightSum hp α β n ≤ ((n : ℝ) - q) * β_M + q * β_M + C_tail`. -/
theorem blockMaxWeightSum_le {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) (n : ℕ) :
    blockMaxWeightSum hp α β n ≤
      ((n : ℝ) - (q : ℝ)) * betaMax β + (q : ℝ) * betaMax β + blockTailConstant hp α β := by
  rw [blockMaxWeightSum_eq_range_add_neg h n]
  have hpos_le : ∑ k ∈ Finset.range n, unitWeight hp α β n (k : ℤ) ≤ (n : ℝ) * betaMax β := by
    simpa using Finset.sum_le_sum (s := Finset.range n) fun k _ ↦ unitWeight_le_betaMax h n k
  have hneg_le : (∑' r : ℕ, unitWeight hp α β n (-((r : ℤ) + 1))) ≤ blockTailConstant hp α β :=
    (summable_unitWeight_neg h n).tsum_le_tsum (unitWeight_neg_le h n) (summable_blockTail h)
  linarith

/-- Normalized block weight sum converges to `betaMax β`: `W(n) / n → β_M`. -/
theorem tendsto_blockMaxWeightSum_div {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) :
    Tendsto (fun n : ℕ ↦ blockMaxWeightSum hp α β n / (n : ℝ)) atTop (𝓝 (betaMax β)) := by
  let C := blockTailConstant hp α β
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (hinv.const_mul ((q : ℝ) * betaMax β)))
    (by simpa using tendsto_const_nhds.add (hinv.const_mul C))
    (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine le_trans ?_ (div_le_div_of_nonneg_right (blockMaxWeightSum_ge h n) hn_pos.le)
      field_simp [hn_pos.ne']; ring_nf; exact le_rfl)
    (eventually_gt_atTop 0 |>.mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine (div_le_div_of_nonneg_right (blockMaxWeightSum_le h n) hn_pos.le).trans ?_
      dsimp [C]; field_simp [hn_pos.ne']; ring_nf; exact le_rfl)

private lemma blockMaxWeightSum_succ_sub_eq {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) {m : ℕ} (hm : q ≤ m) :
    blockMaxWeightSum hp α β (m + 1) - blockMaxWeightSum hp α β m = betaMax β +
      ((∑' r : ℕ, unitWeight hp α β (m + 1) (-((r : ℤ) + 1))) -
        ∑' r : ℕ, unitWeight hp α β m (-((r : ℤ) + 1))) := by
  have hshift_pt : ∀ k : ℕ,
      unitWeight hp α β (m + 1) ((k + 1 : ℕ) : ℤ) = unitWeight hp α β m (k : ℤ) := fun k ↦ by
    refine le_antisymm ?_ ?_
    · refine (blockThreshWeight_le_iff _ _ _ _ _ _ (blockThreshWeight_nonneg _ _ _ _ _ _)).mpr
        fun i hi ↦ ?_
      let i' : Fin m := ⟨i.1 - 1, by omega⟩
      have hle := div_le_blockThreshWeight hp α β (fun j : Fin m ↦ (j.1 : ℤ)) (fun _ ↦ 1)
        (show (k : ℤ) ≤ (i'.1 : ℤ) by dsimp [i']; omega)
      rw [div_one] at hle ⊢
      rwa [show ((i.1 : ℤ) - ((k + 1 : ℕ) : ℤ)).toNat = ((i'.1 : ℤ) - k).toNat by
        dsimp [i']; omega]
    · refine (blockThreshWeight_le_iff _ _ _ _ _ _ (blockThreshWeight_nonneg _ _ _ _ _ _)).mpr
        fun i' hi' ↦ ?_
      let i : Fin (m + 1) := ⟨i'.1 + 1, by omega⟩
      have hle := div_le_blockThreshWeight hp α β (fun j : Fin (m + 1) ↦ (j.1 : ℤ)) (fun _ ↦ 1)
        (show ((k + 1 : ℕ) : ℤ) ≤ (i.1 : ℤ) by dsimp [i]; omega)
      rw [div_one] at hle ⊢
      rwa [show ((i'.1 : ℤ) - k).toNat = ((i.1 : ℤ) - ((k + 1 : ℕ) : ℤ)).toNat by
        dsimp [i]; omega]
  rw [blockMaxWeightSum_eq_range_add_neg h (m + 1), blockMaxWeightSum_eq_range_add_neg h m,
    Finset.sum_range_succ', Finset.sum_congr rfl fun k _ ↦ hshift_pt k, Nat.cast_zero,
    show unitWeight hp α β (m + 1) 0 = betaMax β by
      simpa using unitWeight_eq_betaMax_of_lt_sub h (m + 1) 0 (by omega)]
  ring

/-- Lower bound `betaMax β ≤ W(m + 1) - W(m)` for all `m ≥ q`. -/
theorem betaMax_le_blockMaxWeightSum_succ_sub {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) {m : ℕ} (hm : q ≤ m) :
    betaMax β ≤ blockMaxWeightSum hp α β (m + 1) - blockMaxWeightSum hp α β m := by
  rw [blockMaxWeightSum_succ_sub_eq h hm]
  have hmono : ∀ r : ℕ,
      unitWeight hp α β m (-((r : ℤ) + 1)) ≤ unitWeight hp α β (m + 1) (-((r : ℤ) + 1)) :=
    fun r ↦ (blockThreshWeight_le_iff _ _ _ _ _ _ (blockThreshWeight_nonneg _ _ _ _ _ _)).mpr
      fun i hi ↦ by
        let i' : Fin (m + 1) := ⟨i.1, by omega⟩
        simpa [i'] using div_le_blockThreshWeight hp α β
          (fun j : Fin (m + 1) ↦ (j.1 : ℤ)) (fun _ ↦ 1) (show -((r : ℤ) + 1) ≤ (i'.1 : ℤ) from hi)
  linarith [(summable_unitWeight_neg h m).tsum_le_tsum hmono (summable_unitWeight_neg h (m + 1))]

/-- Telescoping step limit `W(m + 1) - W(m) → betaMax β` as `m → ∞`. -/
theorem tendsto_blockMaxWeightSum_sub_succ {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) :
    Tendsto (fun m : ℕ ↦ blockMaxWeightSum hp α β (m + 1) - blockMaxWeightSum hp α β m)
      atTop (𝓝 (betaMax β)) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have htail : Tendsto (fun m : ℕ ↦ betaMax β + ∑' r : ℕ, gammaSeq hp α β (r + (m + 1)))
      atTop (𝓝 (betaMax β)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_sum_nat_add (gammaSeq hp α β)).comp (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    ((eventually_ge_atTop q).mono fun m hm ↦ betaMax_le_blockMaxWeightSum_succ_sub h hm)
    ((eventually_ge_atTop q).mono fun m hm ↦ ?_)
  rw [blockMaxWeightSum_succ_sub_eq h hm, add_le_add_iff_left,
    ← (summable_unitWeight_neg h (m + 1)).tsum_sub (summable_unitWeight_neg h m)]
  refine ((summable_unitWeight_neg h (m + 1)).sub (summable_unitWeight_neg h m)).tsum_le_tsum
    (fun r ↦ sub_le_iff_le_add'.mpr ?_)
    ((summable_gammaSeq h).comp_injective (add_left_injective (m + 1)))
  rw [blockThreshWeight_le_iff _ _ _ _ _ _
    (add_nonneg (blockThreshWeight_nonneg _ _ _ _ _ _) (gammaSeq_nonneg hc _))]
  intro i hi; rw [div_one]
  by_cases him : i.1 < m
  · let i' : Fin m := ⟨i.1, him⟩
    have hle := div_le_blockThreshWeight hp α β (fun j : Fin m ↦ (j.1 : ℤ)) (fun _ ↦ 1)
      (show -((r : ℤ) + 1) ≤ (i'.1 : ℤ) from hi)
    rw [div_one] at hle; exact le_add_of_le_of_nonneg hle (gammaSeq_nonneg hc _)
  · rw [show ((i.1 : ℤ) - (-((r : ℤ) + 1))).toNat = r + (m + 1) by omega]
    exact le_add_of_nonneg_of_le (blockThreshWeight_nonneg _ _ _ _ _ _) le_rfl

end BlockWeightSum

/-! ### 3. Proposition 2: Extremal Index of Stationary Max-ARMA(p, q) Processes -/

section Proposition2

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun y : ℝ ↦ (1 - Real.exp (-y)) / y) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1
  simpa [Function.comp_def, smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero

private lemma tendsto_div_one_sub_exp_neg :
    Tendsto (fun y : ℝ ↦ y / (1 - Real.exp (-y))) (𝓝[≠] 0) (𝓝 1) := by
  simpa [inv_div] using tendsto_one_sub_exp_neg_div.inv₀ one_ne_zero

private lemma frechet_measureReal_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hY : HasLaw Y (frechetScaleMeasure 1 s) P) : P.real {ω | Y ω ≤ c} = Real.exp (-s / c) := by
  rw [hY.measureReal_eq (p := fun y ↦ y ≤ c) measurableSet_Iic]
  let _ := isProbabilityMeasure_frechetScaleMeasure one_pos hs
  change (frechetScaleMeasure 1 s).real (Set.Iic c) = _
  rw [← cdf_eq_real, cdf_frechetScaleMeasure_of_pos one_pos hs hc, Real.rpow_neg_one, inv_div]
  congr 2; ring

private lemma hasExtremalIndex_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {μ : Measure ℝ} {θ : ℝ} (hY : HasExtremalIndex Y P μ θ)
    (hXY : ∀ i : ℕ, X i =ᵐ[P] Y i) : HasExtremalIndex X P μ θ := by
  rw [hasExtremalIndex_iff_forall_lt] at hY ⊢
  obtain ⟨hP, hlaw, hθ, hlim⟩ := hY; let _ : IsProbabilityMeasure P := hP
  refine ⟨hP, fun i ↦ (hlaw i).congr (hXY i), hθ, fun τ hτ u hu ↦
    (hlim hτ u hu).congr fun n ↦ measureReal_congr ?_⟩
  filter_upwards [ae_all_iff.mpr hXY] with ω hω
  exact forall₂_congr fun i _ ↦ by rw [hω i]

/-- **Proposition 2 (Causal Realization)**: Any causal `Max-ARMA(p, q)` process with stationary
coefficients and `Fréchet(γ(σ))` innovations has extremal index `extremalIndexParam hp α β` with
respect to its marginal law `frechetScaleMeasure 1 σ`. -/
theorem hasExtremalIndex_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [hP : IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam hp α β σ)) P) (t₀ : ℤ) :
    HasExtremalIndex (fun n : ℕ ↦ fun ω ↦ causalMaxArma hp α β Z (t₀ + n) ω) P
      (frechetScaleMeasure 1 σ) (extremalIndexParam hp α β) := by
  let μ := frechetScaleMeasure 1 σ
  rw [hasExtremalIndex_iff_forall_lt]
  refine ⟨hP, fun i ↦ hasLaw_causalMaxArma_of_gammaParam h hσ hind hZ (t₀ + i),
    Ioc_subset_Icc_self (extremalIndexParam_mem_Ioc h), fun τ _ u hu ↦ ?_⟩
  have hS0 : Tendsto (fun n : ℕ ↦ survivalFun μ (u n)) atTop (𝓝 0) := by
    have hmul := hu.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hmul
    exact hmul.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      dsimp only [Function.comp_def]; field_simp [Nat.cast_ne_zero.mpr hn.ne']; rfl)
  have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n := by
    filter_upwards [hS0.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    by_contra! hle
    rw [survivalFun_def, cdf_frechetScaleMeasure_of_nonpos one_pos hσ hle, sub_zero] at hn
    exact lt_irrefl 1 hn
  have hS_eq : ∀ {y : ℝ}, 0 < y → survivalFun μ y = 1 - Real.exp (-σ / y) := fun {y} hy ↦ by
    rw [survivalFun_def, cdf_frechetScaleMeasure_of_pos one_pos hσ hy, Real.rpow_neg_one, inv_div]
    congr 2; ring
  have hsig_u : Tendsto (fun n : ℕ ↦ σ / u n) atTop (𝓝 0) := by
    have hexp1 : Tendsto (fun n : ℕ ↦ Real.exp (-σ / u n)) atTop (𝓝 1) := by
      have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hS0).congr'
        (hu_pos.mono fun n hn ↦ by rw [hS_eq hn, sub_sub_cancel])
      simpa using hsub
    have hlog := ((continuousAt_log one_ne_zero).tendsto.comp hexp1).neg
    rw [Real.log_one, neg_zero] at hlog
    exact hlog.congr' (hu_pos.mono fun n _ ↦ by
      dsimp only [Function.comp_apply]; rw [Real.log_exp, neg_div, neg_neg])
  have hnu : Tendsto (fun n : ℕ ↦ (n : ℝ) * (σ / u n)) atTop (𝓝 τ) := by
    have hrat := tendsto_div_one_sub_exp_neg.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsig_u
        (hu_pos.mono fun n hn ↦ (div_pos hσ hn).ne'))
    have hmul := hu.mul hrat
    rw [mul_one] at hmul
    refine hmul.congr' ((hu_pos.and (eventually_gt_atTop 0)).mono fun n ⟨hun, _⟩ ↦ ?_)
    have hSn : 0 < 1 - Real.exp (-(σ / u n)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hσ hun)))
    dsimp only [Function.comp_def]; rw [hS_eq hun, neg_div]; field_simp [hSn.ne']
  have hcoeff : Tendsto (fun n : ℕ ↦ -(gammaParam hp α β σ / σ) *
      (blockMaxWeightSum hp α β n / (n : ℝ)) * ((n : ℝ) * (σ / u n))) atTop
      (𝓝 (-extremalIndexParam hp α β * τ)) := by
    have hlim := ((tendsto_const_nhds (x := -(gammaParam hp α β σ / σ))).mul
      (tendsto_blockMaxWeightSum_div h)).mul hnu
    rwa [neg_mul, ← extremalIndexParam_eq_div_sigma hp α β hσ] at hlim
  refine ((Real.continuous_exp.tendsto _).comp hcoeff).congr'
    ((hu_pos.and (eventually_gt_atTop 0)).mono fun n ⟨hun, hn0⟩ ↦ ?_)
  dsimp only
  have hev : {ω | ∀ i < n, causalMaxArma hp α β Z (t₀ + i) ω ≤ u n} =
      {ω | ∀ i : Fin n, causalMaxArma hp α β Z (t₀ + (i.1 : ℤ)) ω ≤ u n} := by
    ext ω; simp only [Set.mem_ofPred_eq]; exact ⟨fun H i ↦ H i.1 i.2, fun H i hi ↦ H ⟨i, hi⟩⟩
  rw [hev, measureReal_forall_causalMaxArma_le h (gammaParam_pos h hσ) hind hZ
      (fun i : Fin n ↦ t₀ + (i.1 : ℤ)) (fun _ ↦ hun),
    tsum_blockThreshWeight_shift_const hp α β t₀ hun]
  refine congrArg Real.exp ?_
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  calc -(gammaParam hp α β σ / σ) * (blockMaxWeightSum hp α β n / (n : ℝ)) *
        ((n : ℝ) * (σ / u n))
      = -gammaParam hp α β σ * (blockMaxWeightSum hp α β n *
          (((n : ℝ) / (n : ℝ)) * (σ / σ)) / u n) := by ring
    _ = -gammaParam hp α β σ * (blockMaxWeightSum hp α β n / u n) := by
          rw [div_self hn', div_self hσ.ne', mul_one, mul_one]

/-- **Proposition 2**: Every stationary `Max-ARMA(p, q)` process with `Fréchet(σ)` marginals has
extremal index `θ = extremalIndexParam hp α β = γ(1) * max {β_0, ..., β_q}`. -/
theorem hasExtremalIndex_of_isMaxArmaProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    {γ σ : ℝ} (hX : IsMaxArmaProcess P X Z hp α β γ) (hstat_X : IsTwoSidedStationary P X)
    (hσ : 0 < σ) (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P) (t₀ : ℤ) :
    HasExtremalIndex (fun n : ℕ ↦ fun ω ↦ X (t₀ + n) ω) P
      (frechetScaleMeasure 1 σ) (extremalIndexParam hp α β) := by
  obtain ⟨hstat, hγ_eq, hae⟩ :=
    isStationaryMaxArmaCoeffs_and_gammaParam_of_isMaxArmaProcess hX hstat_X hσ hX0
  obtain ⟨hP, _, _, hind, hZ, _, _, _⟩ := (isMaxArmaProcess_iff P X Z hp α β γ).mp hX
  let _ : IsProbabilityMeasure P := hP; subst hγ_eq
  exact hasExtremalIndex_congr (hasExtremalIndex_causalMaxArma hstat hσ hind hZ t₀)
    fun n ↦ hae (t₀ + n)

/-- Robinson–Tawn (2000) specialization of Proposition 2 for `Max-ARMA(1, 0)`: `θ = 1 - α₁`. -/
theorem hasExtremalIndex_one_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {α : Fin 1 → ℝ} {β : Fin 1 → ℝ} {γ σ : ℝ}
    (hX : IsMaxArmaProcess P X Z (le_refl 1) α β γ) (hstat_X : IsTwoSidedStationary P X)
    (hσ : 0 < σ) (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P) (t₀ : ℤ) :
    HasExtremalIndex (fun n : ℕ ↦ fun ω ↦ X (t₀ + n) ω) P
      (frechetScaleMeasure 1 σ) (1 - α 0) := by
  obtain ⟨hstat, _, _⟩ :=
    isStationaryMaxArmaCoeffs_and_gammaParam_of_isMaxArmaProcess hX hstat_X hσ hX0
  rw [← extremalIndexParam_one_zero hstat]
  exact hasExtremalIndex_of_isMaxArmaProcess hX hstat_X hσ hX0 t₀

end Proposition2

/-! ### 4. O'Brien (1987) Conditional Limit and `O(n)` Erratum Counterexample -/

section OBrien

private lemma obrien_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam hp α β σ)) P) (t₀ : ℤ)
    {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 0 < v) :
    P.real {ω | v < causalMaxArma hp α β Z t₀ ω ∧
        ∀ i ∈ Finset.Ico 1 k, causalMaxArma hp α β Z (t₀ + i) ω ≤ v} /
      P.real {ω | v < causalMaxArma hp α β Z t₀ ω} =
      (Real.exp (-gammaParam hp α β σ * blockMaxWeightSum hp α β (k - 1) / v) -
        Real.exp (-gammaParam hp α β σ * blockMaxWeightSum hp α β k / v)) /
        (1 - Real.exp (-σ / v)) := by
  let X := causalMaxArma hp α β Z; let γ := gammaParam hp α β σ
  have hγ : 0 < γ := gammaParam_pos h hσ
  have hZm : ∀ s : ℤ, AEMeasurable (Z s) P := fun s ↦ (hZ s).aemeasurable
  let A : Set Ω := {ω | ∀ i ∈ Finset.Ico 1 k, X (t₀ + i) ω ≤ v}
  let B : Set Ω := {ω | X t₀ ω ≤ v}
  have hA_meas : NullMeasurableSet A P := by
    rw [show A = ⋂ i ∈ Finset.Ico 1 k, X (t₀ + i) ⁻¹' Set.Iic v by ext ω; simp [A]]
    exact NullMeasurableSet.biInter (Finset.countable_toSet (Finset.Ico 1 k)) fun i _ ↦
      (aemeasurable_causalMaxArma hp α β hZm _).nullMeasurableSet_preimage measurableSet_Iic
  have hB_meas : NullMeasurableSet B P :=
    (aemeasurable_causalMaxArma hp α β hZm t₀).nullMeasurableSet_preimage measurableSet_Iic
  have hPA : P.real A = Real.exp (-γ * blockMaxWeightSum hp α β (k - 1) / v) := by
    have hA_fin : A = {ω | ∀ j : Fin (k - 1), X ((t₀ + 1) + (j.1 : ℤ)) ω ≤ v} := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Finset.mem_Ico]
      exact ⟨fun hA j ↦ (show (t₀ + 1) + (j.1 : ℤ) = t₀ + ((j.1 + 1 : ℕ) : ℤ) by
          push_cast; ring) ▸ hA (j.1 + 1) ⟨by omega, by omega⟩,
        fun hF i ⟨hi1, hik⟩ ↦ (show t₀ + (i : ℤ) = (t₀ + 1) +
          (((⟨i - 1, by omega⟩ : Fin (k - 1)).1 : ℤ)) by dsimp; omega) ▸ hF ⟨i - 1, by omega⟩⟩
    rw [hA_fin, measureReal_forall_causalMaxArma_le h hγ hind hZ _ (fun _ ↦ hv),
      tsum_blockThreshWeight_shift_const hp α β (t₀ + 1) hv, mul_div_assoc]
  have hPAB : P.real (A ∩ B) = Real.exp (-γ * blockMaxWeightSum hp α β k / v) := by
    have hAB_fin : A ∩ B = {ω | ∀ j : Fin k, X (t₀ + (j.1 : ℤ)) ω ≤ v} := by
      ext ω; simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_Ico]
      refine ⟨fun ⟨hA, hB⟩ j ↦ ?_,
        fun hF ↦ ⟨fun i ⟨_, hik⟩ ↦ hF ⟨i, hik⟩, by simpa using hF ⟨0, hk⟩⟩⟩
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · simpa [hj0] using hB
      · exact hA j.1 ⟨hjpos, j.2⟩
    rw [hAB_fin, measureReal_forall_causalMaxArma_le h hγ hind hZ _ (fun _ ↦ hv),
      tsum_blockThreshWeight_shift_const hp α β t₀ hv, mul_div_assoc]
  have hset : {ω | v < X t₀ ω ∧ ∀ i ∈ Finset.Ico 1 k, X (t₀ + i) ω ≤ v} = A \ (A ∩ B) := by
    ext ω; simp only [A, B, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le]
    tauto
  have hnum : P.real {ω | v < X t₀ ω ∧ ∀ i ∈ Finset.Ico 1 k, X (t₀ + i) ω ≤ v} =
      Real.exp (-γ * blockMaxWeightSum hp α β (k - 1) / v) -
        Real.exp (-γ * blockMaxWeightSum hp α β k / v) := by
    rw [hset, measureReal_def,
      measure_sdiff Set.inter_subset_left (hA_meas.inter hB_meas) (measure_ne_top P _),
      ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_left) (measure_ne_top P _),
      ← measureReal_def, ← measureReal_def, hPA, hPAB]
  have hden : P.real {ω | v < X t₀ ω} = 1 - Real.exp (-σ / v) := by
    rw [(hasLaw_causalMaxArma_of_gammaParam h hσ hind hZ t₀).measureReal_eq
      (p := fun y ↦ v < y) measurableSet_Ioi]
    let _ := isProbabilityMeasure_frechetScaleMeasure one_pos hσ
    change (frechetScaleMeasure 1 σ).real (Set.Ioi v) = _
    rw [← survivalFun_eq_measureReal_Ioi, survivalFun_def,
      cdf_frechetScaleMeasure_of_pos one_pos hσ hv, Real.rpow_neg_one, inv_div]
    congr 2; ring
  rw [hnum, hden]

/-- **O'Brien (1987) Conditional Limit (Eq. (3.1))**: under `p_n → ∞`, `u_n → ∞`, and
`p_n / u_n → 0`, the conditional probability `P(X_{t₀} > u_n, max_{1 ≤ i < p_n} X_{t₀+i} ≤ u_n
| X_{t₀} > u_n)` converges to `extremalIndexParam hp α β`. -/
theorem tendsto_obrien_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam hp α β σ)) P) (t₀ : ℤ)
    {p_n : ℕ → ℕ} (hp_top : Tendsto p_n atTop atTop) {u : ℕ → ℝ}
    (hu_top : Tendsto u atTop atTop)
    (hpu : Tendsto (fun n : ℕ ↦ (p_n n : ℝ) / u n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | u n < causalMaxArma hp α β Z t₀ ω ∧
        ∀ i ∈ Finset.Ico 1 (p_n n), causalMaxArma hp α β Z (t₀ + i) ω ≤ u n} /
      P.real {ω | u n < causalMaxArma hp α β Z t₀ ω}) atTop
      (𝓝 (extremalIndexParam hp α β)) := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  let γ := gammaParam hp α β σ; have hγ : 0 < γ := gammaParam_pos h hσ
  let W := blockMaxWeightSum hp α β; let C := blockTailConstant hp α β
  have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n := hu_top.eventually_gt_atTop 0
  have hp_ge : ∀ᶠ n : ℕ in atTop, q + 1 ≤ p_n n := hp_top.eventually_ge_atTop (q + 1)
  have hdiv_u : ∀ {f : ℕ → ℝ} {L : ℝ}, Tendsto f atTop (𝓝 L) →
      Tendsto (fun n : ℕ ↦ f n / u n) atTop (𝓝 0) := fun hf ↦ by
    simpa [div_eq_mul_inv] using hf.mul (tendsto_inv_atTop_zero.comp hu_top)
  have hm_top : Tendsto (fun n : ℕ ↦ p_n n - 1) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hp_top (b + 1); ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  have hW_diff : Tendsto (fun n : ℕ ↦ W (p_n n) - W (p_n n - 1)) atTop (𝓝 (betaMax β)) :=
    ((tendsto_blockMaxWeightSum_sub_succ h).comp hm_top).congr'
      (hp_ge.mono fun n hn ↦ by dsimp [W]; rw [show p_n n - 1 + 1 = p_n n by omega])
  have hW_pos : ∀ᶠ n : ℕ in atTop, 0 < W (p_n n) - W (p_n n - 1) := hp_ge.mono fun n hn ↦ by
    have hge := betaMax_le_blockMaxWeightSum_succ_sub h (by omega : q ≤ p_n n - 1)
    rw [show p_n n - 1 + 1 = p_n n by omega] at hge; exact lt_of_lt_of_le hc.betaMax_pos hge
  have hWm_div : Tendsto (fun n : ℕ ↦ W (p_n n - 1) / u n) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦ (p_n n : ℝ) / u n * betaMax β + C / u n) atTop (𝓝 0) := by
      simpa using (hpu.mul (tendsto_const_nhds (x := betaMax β))).add
        (hdiv_u (tendsto_const_nhds (x := C)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (hu_pos.mono fun n hn ↦ div_nonneg (blockMaxWeightSum_nonneg hp α β _) hn.le)
      (hu_pos.mono fun n hn ↦ ?_)
    have hle := blockMaxWeightSum_le h (p_n n - 1)
    have hm_le : ((p_n n - 1 : ℕ) : ℝ) ≤ (p_n n : ℝ) := Nat.cast_le.mpr (Nat.sub_le (p_n n) 1)
    have hW_le : W (p_n n - 1) ≤ (p_n n : ℝ) * betaMax β + C := by
      have := mul_le_mul_of_nonneg_right hm_le hc.betaMax_pos.le; dsimp [W, C]; linarith
    exact (div_le_div_of_nonneg_right hW_le hn.le).trans_eq (by ring)
  have hf1 : Tendsto (fun n : ℕ ↦ Real.exp (-γ * W (p_n n - 1) / u n)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ -γ * (W (p_n n - 1) / u n)) atTop (𝓝 (-γ * 0)) :=
      (tendsto_const_nhds (x := -γ)).mul hWm_div
    rw [mul_zero] at hlim
    have hexp := (Real.continuous_exp.tendsto 0).comp hlim
    rw [Real.exp_zero] at hexp
    exact hexp.congr fun n ↦ by
      dsimp only [Function.comp_apply]; congr 1; ring
  have hf2 : Tendsto (fun n : ℕ ↦ (1 - Real.exp (-(γ * (W (p_n n) - W (p_n n - 1)) / u n))) /
      (γ * (W (p_n n) - W (p_n n - 1)) / u n)) atTop (𝓝 1) :=
    tendsto_one_sub_exp_neg_div.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hdiv_u (tendsto_const_nhds.mul hW_diff))
      ((hu_pos.and hW_pos).mono fun n ⟨hun, hdn⟩ ↦ (div_pos (mul_pos hγ hdn) hun).ne'))
  have hf3 : Tendsto (fun n : ℕ ↦ (σ / u n) / (1 - Real.exp (-(σ / u n)))) atTop (𝓝 1) :=
    tendsto_div_one_sub_exp_neg.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hdiv_u tendsto_const_nhds) (hu_pos.mono fun n hn ↦ (div_pos hσ hn).ne'))
  have hf4 : Tendsto (fun n : ℕ ↦ γ * (W (p_n n) - W (p_n n - 1)) / σ)
      atTop (𝓝 (extremalIndexParam hp α β)) := by
    have hlim := ((tendsto_const_nhds (x := γ)).mul hW_diff).div_const σ
    rwa [← div_mul_eq_mul_div, ← extremalIndexParam_eq_div_sigma hp α β hσ] at hlim
  have hprod : Tendsto (fun n : ℕ ↦ Real.exp (-γ * W (p_n n - 1) / u n) *
      ((1 - Real.exp (-(γ * (W (p_n n) - W (p_n n - 1)) / u n))) /
        (γ * (W (p_n n) - W (p_n n - 1)) / u n)) *
      ((σ / u n) / (1 - Real.exp (-(σ / u n)))) * (γ * (W (p_n n) - W (p_n n - 1)) / σ))
      atTop (𝓝 (extremalIndexParam hp α β)) := by
    simpa [one_mul] using ((hf1.mul hf2).mul hf3).mul hf4
  refine hprod.congr' ((hu_pos.and (hp_ge.and hW_pos)).mono fun n ⟨hun, hpn, hdn⟩ ↦ ?_)
  dsimp only; rw [obrien_prob_eq h hσ hind hZ t₀ (by omega : 1 ≤ p_n n) hun]
  have hexp_diff : Real.exp (-γ * W (p_n n) / u n) = Real.exp (-γ * W (p_n n - 1) / u n) *
      Real.exp (-(γ * (W (p_n n) - W (p_n n - 1)) / u n)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden1 : γ * (W (p_n n) - W (p_n n - 1)) / u n ≠ 0 := (div_pos (mul_pos hγ hdn) hun).ne'
  have hden2 : 1 - Real.exp (-(σ / u n)) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hσ hun)))).ne'
  rw [hexp_diff, neg_div]; field_simp [hden1, hden2, hσ.ne', hun.ne']; ring

/-- **O'Brien (1987) Conditional Limit for Arbitrary Stationary `Max-ARMA(p, q)` Processes**. -/
theorem tendsto_obrien_of_isMaxArmaProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    {γ σ : ℝ} (hX : IsMaxArmaProcess P X Z hp α β γ) (hstat_X : IsTwoSidedStationary P X)
    (hσ : 0 < σ) (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P) (t₀ : ℤ)
    {p_n : ℕ → ℕ} (hp_top : Tendsto p_n atTop atTop) {u : ℕ → ℝ}
    (hu_top : Tendsto u atTop atTop)
    (hpu : Tendsto (fun n : ℕ ↦ (p_n n : ℝ) / u n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | u n < X t₀ ω ∧ ∀ i ∈ Finset.Ico 1 (p_n n), X (t₀ + i) ω ≤ u n} /
      P.real {ω | u n < X t₀ ω}) atTop (𝓝 (extremalIndexParam hp α β)) := by
  obtain ⟨hstat, hγ_eq, hae⟩ :=
    isStationaryMaxArmaCoeffs_and_gammaParam_of_isMaxArmaProcess hX hstat_X hσ hX0
  obtain ⟨hP, _, _, hind, hZ, _, _, _⟩ := (isMaxArmaProcess_iff P X Z hp α β γ).mp hX
  let _ : IsProbabilityMeasure P := hP; subst hγ_eq
  refine (tendsto_obrien_causalMaxArma hstat hσ hind hZ t₀ hp_top hu_top hpu).congr fun n ↦ ?_
  have h1 : P.real {ω | u n < X t₀ ω ∧ ∀ i ∈ Finset.Ico 1 (p_n n), X (t₀ + i) ω ≤ u n} =
      P.real {ω | u n < causalMaxArma hp α β Z t₀ ω ∧
        ∀ i ∈ Finset.Ico 1 (p_n n), causalMaxArma hp α β Z (t₀ + i) ω ≤ u n} :=
    measureReal_congr ((ae_all_iff.mpr hae).mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, hω])
  have h2 : P.real {ω | u n < X t₀ ω} = P.real {ω | u n < causalMaxArma hp α β Z t₀ ω} :=
    measureReal_congr ((hae t₀).mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, hω])
  rw [h1, h2]

private lemma isStationaryMaxArmaCoeffs_one_zero_half :
    IsStationaryMaxArmaCoeffs (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ)] := by
  rw [isStationaryMaxArmaCoeffs_iff, isMaxArmaCoeffs_iff]
  refine ⟨⟨fun i ↦ by fin_cases i; norm_num, by norm_num, rfl,
    fun j ↦ by fin_cases j; norm_num, by norm_num⟩, fun i ↦ by fin_cases i; norm_num⟩

private lemma blockMaxWeightSum_one_zero_half {n : ℕ} (hn : 1 ≤ n) :
    blockMaxWeightSum (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ)] n = (n : ℝ) + 1 := by
  have hb0 : (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 := rfl
  have ha0 : (![(1 / 2 : ℝ)] : Fin 1 → ℝ) 0 = 1 / 2 := rfl
  have hk : ∀ k ∈ Finset.range n,
      unitWeight (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ)] n (k : ℤ) = 1 := fun k hkn ↦
    unitWeight_eq_of zero_le_one
      (fun _ _ ↦ by rw [gammaSeq_one_zero hb0, ha0]; exact pow_le_one₀ (by norm_num) (by norm_num))
      ⟨⟨k, Finset.mem_range.mp hkn⟩, by dsimp; omega, by
        rw [show (((⟨k, Finset.mem_range.mp hkn⟩ : Fin n).1 : ℤ) - k).toNat = 0 by dsimp; omega,
          gammaSeq_zero, hb0]⟩
  have hr : ∀ r : ℕ,
      unitWeight (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ)] n (-((r : ℤ) + 1)) =
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := fun r ↦
    unitWeight_eq_of (by positivity)
      (fun i _ ↦ by
        rw [gammaSeq_one_zero hb0, ha0, ← pow_succ']
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      ⟨⟨0, hn⟩, by dsimp; omega, by
        rw [show (((⟨0, hn⟩ : Fin n).1 : ℤ) - (-((r : ℤ) + 1))).toNat = r + 1 by dsimp; omega,
          gammaSeq_one_zero hb0, ha0, pow_succ']⟩
  rw [blockMaxWeightSum_eq_range_add_neg isStationaryMaxArmaCoeffs_one_zero_half n,
    Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  simp_rw [hr]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- **Erratum Counterexample (`Sections/extremal_index.tex` Eq. (3.1))**:
The paper states O'Brien's conditional limit holds for `p_n = O(n)` rather than `p_n = o(n)`.
For stationary `Max-ARMA(1, 0)` with `α₁ = 1/2`, `β₀ = 1`, `σ = 1`, `p_n = n`, and `u_n = n`,
the conditional limit equals `exp (-1/2) * (1/2) ≠ 1/2 = θ`. -/
theorem counterexample_obrien_linear_block_len :
    let α : Fin 1 → ℝ := ![(1 / 2 : ℝ)]
    let β : Fin 1 → ℝ := ![(1 : ℝ)]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Z : ℤ → Ω → ℝ),
      IsMaxArmaProcess P X Z (le_refl 1) α β (gammaParam (le_refl 1) α β 1) ∧
      IsTwoSidedStationary P X ∧
      (∀ t : ℤ, HasLaw (X t) (frechetScaleMeasure 1 1) P) ∧
      Tendsto (fun n : ℕ ↦
        P.real {ω | (n : ℝ) < X 1 ω ∧ ∀ i ∈ Finset.Ico 1 n, X (1 + i) ω ≤ (n : ℝ)} /
        P.real {ω | (n : ℝ) < X 1 ω}) atTop (𝓝 (Real.exp (-(1 / 2)) * (1 / 2))) ∧
      Real.exp (-(1 / 2)) * (1 / 2) ≠ extremalIndexParam (le_refl 1) α β ∧
      extremalIndexParam (le_refl 1) α β = 1 / 2 := by
  let α : Fin 1 → ℝ := ![(1 / 2 : ℝ)]; let β : Fin 1 → ℝ := ![(1 : ℝ)]
  have hstat := isStationaryMaxArmaCoeffs_one_zero_half
  have hγ : gammaParam (le_refl 1) α β 1 = 1 / 2 := by rw [gammaParam_one_zero hstat]; norm_num [α]
  have hθ : extremalIndexParam (le_refl 1) α β = 1 / 2 := by
    rw [extremalIndexParam_one_zero hstat]; norm_num [α]
  have hγ_pos : 0 < gammaParam (le_refl 1) α β 1 := gammaParam_pos hstat one_pos
  let _ := isProbabilityMeasure_frechetScaleMeasure one_pos hγ_pos
  let Ω := ℤ → ℝ
  let P : Measure Ω :=
    Measure.infinitePi fun _ : ℤ ↦ frechetScaleMeasure 1 (gammaParam (le_refl 1) α β 1)
  let Z : ℤ → Ω → ℝ := fun s ω ↦ ω s; let X : ℤ → Ω → ℝ := causalMaxArma (le_refl 1) α β Z
  have hind : iIndepFun Z P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam (le_refl 1) α β 1)) P :=
    fun s ↦ ⟨(measurable_pi_apply s).aemeasurable, Measure.infinitePi_map_eval _ s⟩
  refine ⟨Ω, inferInstance, P, X, Z, isMaxArmaProcess_causalMaxArma hstat hγ_pos hind hZ,
    isTwoSidedStationary_causalMaxArma (le_refl 1) α β hγ_pos hind hZ,
    fun t ↦ hasLaw_causalMaxArma_of_gammaParam hstat one_pos hind hZ t, ?_, ?_, hθ⟩
  · have hc_div : ∀ {c : ℝ}, 0 < c → Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝[≠] 0) :=
      fun {c} hc ↦ tendsto_nhdsWithin_iff.mpr
        ⟨(by simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)),
          (eventually_gt_atTop 0).mono fun n hn ↦ Set.mem_compl_singleton_iff.mpr (by positivity)⟩
    have hlim_main : Tendsto (fun n : ℕ ↦ Real.exp (-(1 / 2 : ℝ)) *
        ((1 - Real.exp (-((1 / 2 : ℝ) / (n : ℝ)))) / ((1 / 2 : ℝ) / (n : ℝ))) *
        (((1 : ℝ) / (n : ℝ)) / (1 - Real.exp (-((1 : ℝ) / (n : ℝ))))) * (1 / 2 : ℝ))
        atTop (𝓝 (Real.exp (-(1 / 2)) * (1 / 2))) := by
      simpa [mul_assoc] using ((tendsto_const_nhds.mul
        (tendsto_one_sub_exp_neg_div.comp (hc_div (by norm_num : (0 : ℝ) < 1 / 2)))).mul
        (tendsto_div_one_sub_exp_neg.comp (hc_div one_pos))).mul tendsto_const_nhds
    refine hlim_main.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    dsimp only; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [obrien_prob_eq hstat one_pos hind hZ 1 (by omega : 1 ≤ n) hn_pos,
      blockMaxWeightSum_one_zero_half (by omega : 1 ≤ n - 1),
      blockMaxWeightSum_one_zero_half (by omega : 1 ≤ n), hγ,
      show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]]
    have hexp_n : Real.exp (-(1 / 2 : ℝ) * ((n : ℝ) + 1) / (n : ℝ)) =
        Real.exp (-(1 / 2 : ℝ)) * Real.exp (-((1 / 2 : ℝ) / (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1; field_simp [hn_pos.ne']; ring
    have hexp_1 : Real.exp (-(1 / 2 : ℝ) * (n : ℝ) / (n : ℝ)) = Real.exp (-(1 / 2 : ℝ)) := by
      congr 1; field_simp [hn_pos.ne']
    have hden2 : 1 - Real.exp (-((1 : ℝ) / (n : ℝ))) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))).ne'
    rw [hexp_n, hexp_1]; field_simp [(by positivity : (1 / 2 : ℝ) / (n : ℝ) ≠ 0), hden2, hn_pos.ne']
  · rw [hθ]; linarith [Real.exp_lt_one_iff.mpr (show -(1 / 2 : ℝ) < 0 by norm_num)]

end OBrien

/-! ### 5. Erratum Counterexample to Finite-`n` Proof Formula (`proofs.tex` L116, L120) -/

section FiniteProofFormulaErratum

/-- Prefix maximum `β_{M:j} = max_{0 ≤ k ≤ j} β_k` used in `Sections/proofs.tex:114–120`. -/
def betaPrefixMaxNat {q : ℕ} (β : Fin (q + 1) → ℝ) (j : ℕ) : ℝ :=
  (Finset.univ.filter (fun k : Fin (q + 1) ↦ k.1 ≤ j)).sup'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩ β

/-- Definitional unfolding of `betaPrefixMaxNat`. -/
theorem betaPrefixMaxNat_def {q : ℕ} (β : Fin (q + 1) → ℝ) (j : ℕ) :
    betaPrefixMaxNat β j =
      (Finset.univ.filter (fun k : Fin (q + 1) ↦ k.1 ≤ j)).sup'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩ β := by rfl

/-- Exact RHS expression for `Pr(M_n / n ≤ x)` claimed in `Sections/proofs.tex:116`. -/
noncomputable def paperProofBlockMaxFormula {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Z : ℤ → Ω → ℝ) {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  P.real {ω | X 1 ω ≤ (n : ℝ) * x} *
    (∏ j ∈ Finset.range q,
      P.real {ω | Z ((n : ℤ) - (j : ℤ)) ω ≤ (n : ℝ) * x / betaPrefixMaxNat β j}) *
    (∏ i ∈ Finset.Icc 2 (n - q),
      P.real {ω | Z (i : ℤ) ω ≤ (n : ℝ) * x / betaMax β}) *
    Real.exp (-(gammaParam hp α β 1 / ((n : ℝ) * x)) * (betaMax β - 1))

/-- Definitional unfolding of `paperProofBlockMaxFormula`. -/
theorem paperProofBlockMaxFormula_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Z : ℤ → Ω → ℝ) {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (n : ℕ) (x : ℝ) :
    paperProofBlockMaxFormula P X Z hp α β n x =
      P.real {ω | X 1 ω ≤ (n : ℝ) * x} *
        (∏ j ∈ Finset.range q,
          P.real {ω | Z ((n : ℤ) - (j : ℤ)) ω ≤ (n : ℝ) * x / betaPrefixMaxNat β j}) *
        (∏ i ∈ Finset.Icc 2 (n - q),
          P.real {ω | Z (i : ℤ) ω ≤ (n : ℝ) * x / betaMax β}) *
        Real.exp (-(gammaParam hp α β 1 / ((n : ℝ) * x)) * (betaMax β - 1)) := by rfl

/-- Expanded asymptotic expression for `Pr(M_n / n ≤ x)` claimed in `Sections/proofs.tex:120`. -/
noncomputable def paperProofBlockMaxExpandedFormula {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(1 / ((n : ℝ) * x)) *
      (1 + gammaParam hp α β 1 * ∑ j ∈ Finset.range q, betaPrefixMaxNat β j)) *
    Real.exp (-(gammaParam hp α β 1 * betaMax β / x) * (1 - ((q : ℝ) - 2) / (n : ℝ))) *
    Real.exp (-(gammaParam hp α β 1 / ((n : ℝ) * x)) * (betaMax β - 1))

/-- Definitional unfolding of `paperProofBlockMaxExpandedFormula`. -/
theorem paperProofBlockMaxExpandedFormula_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (n : ℕ) (x : ℝ) :
    paperProofBlockMaxExpandedFormula hp α β n x =
      Real.exp (-(1 / ((n : ℝ) * x)) *
          (1 + gammaParam hp α β 1 * ∑ j ∈ Finset.range q, betaPrefixMaxNat β j)) *
        Real.exp (-(gammaParam hp α β 1 * betaMax β / x) * (1 - ((q : ℝ) - 2) / (n : ℝ))) *
        Real.exp (-(gammaParam hp α β 1 / ((n : ℝ) * x)) * (betaMax β - 1)) := by rfl

private lemma isStationaryMaxArmaCoeffs_one_two :
    IsStationaryMaxArmaCoeffs (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ), 0, 2] := by
  rw [isStationaryMaxArmaCoeffs_iff, isMaxArmaCoeffs_iff]
  refine ⟨⟨fun i ↦ by fin_cases i; norm_num, by norm_num, rfl,
    fun j ↦ by fin_cases j <;> norm_num, by norm_num⟩, fun i ↦ by fin_cases i; norm_num⟩

private lemma gammaSeq_one_two_one :
    gammaSeq (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ), 0, 2] 1 = 1 / 2 := by
  have hc := ((isStationaryMaxArmaCoeffs_iff (le_refl 1) ![(1 / 2 : ℝ)]
    ![(1 : ℝ), 0, 2]).mp isStationaryMaxArmaCoeffs_one_two).1
  have hfil : Finset.univ.filter (fun i : Fin 1 ↦ i.1 + 1 ≤ 1) = {0} := by
    ext i; fin_cases i; simp
  rw [gammaSeq_eq_max_dp hc (by decide : 1 ≤ 1)]
  simp only [hfil, Finset.sup'_singleton, Fin.val_zero, zero_add, Nat.sub_self, gammaSeq_zero]
  have hb1 : maCoeff ![(1 : ℝ), 0, 2] 1 = 0 := by simp [maCoeff_of_le]
  have ha0 : (![(1 / 2 : ℝ)] : Fin 1 → ℝ) 0 = 1 / 2 := rfl
  rw [hb1, ha0]; norm_num

private lemma gammaSeq_one_two_add_two (k : ℕ) :
    gammaSeq (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ), 0, 2] (k + 2) = 2 * (1 / 2 : ℝ) ^ k := by
  have hc := ((isStationaryMaxArmaCoeffs_iff (le_refl 1) ![(1 / 2 : ℝ)]
    ![(1 : ℝ), 0, 2]).mp isStationaryMaxArmaCoeffs_one_two).1
  have ha0 : (![(1 / 2 : ℝ)] : Fin 1 → ℝ) 0 = 1 / 2 := rfl
  induction k with
  | zero =>
    have hfil : Finset.univ.filter (fun i : Fin 1 ↦ i.1 + 1 ≤ 2) = {0} := by
      ext i; fin_cases i; simp
    rw [Nat.zero_add, gammaSeq_eq_max_dp hc (by decide : 1 ≤ 2)]
    simp only [hfil, Finset.sup'_singleton, Fin.val_zero, zero_add]
    have hb2 : maCoeff ![(1 : ℝ), 0, 2] 2 = 2 := by simp [maCoeff_of_le]
    rw [show (2 : ℕ) - 1 = 1 from rfl, gammaSeq_one_two_one, hb2, ha0]; norm_num
  | succ k ih =>
    have hfil : Finset.univ.filter (fun i : Fin 1 ↦ i.1 + 1 ≤ k + 1 + 2) = {0} := by
      ext i; fin_cases i; simp
    rw [gammaSeq_eq_max_dp hc (by omega : 1 ≤ k + 1 + 2)]
    simp only [hfil, Finset.sup'_singleton, Fin.val_zero, zero_add]
    have hma : maCoeff ![(1 : ℝ), 0, 2] (k + 1 + 2) = 0 := maCoeff_of_gt _ (by omega)
    rw [show k + 1 + 2 - 1 = k + 2 by omega, hma, ha0, ih, max_eq_right (by positivity),
      pow_succ']; ring

private lemma gammaSeq_one_two_le_two (τ : ℕ) :
    gammaSeq (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ), 0, 2] τ ≤ 2 := by
  rcases τ with _ | _ | k
  · rw [gammaSeq_zero]; norm_num
  · rw [gammaSeq_one_two_one]; norm_num
  · rw [gammaSeq_one_two_add_two]
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]

private lemma gammaParam_one_two :
    gammaParam (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ), 0, 2] 1 = 2 / 11 := by
  have hs := summable_gammaSeq isStationaryMaxArmaCoeffs_one_two
  have hsum : ∑' τ : ℕ, gammaSeq (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ), 0, 2] τ = 11 / 2 := by
    rw [← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
      gammaSeq_zero, gammaSeq_one_two_one]
    simp_rw [gammaSeq_one_two_add_two]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [gammaParam_def, one_mul, hsum]; norm_num

private lemma blockMaxWeightSum_one_two_four :
    blockMaxWeightSum (le_refl 1) ![(1 / 2 : ℝ)] ![(1 : ℝ), 0, 2] 4 = 12 := by
  let α : Fin 1 → ℝ := ![(1 / 2 : ℝ)]; let β : Fin 3 → ℝ := ![(1 : ℝ), 0, 2]
  let w := unitWeight (le_refl 1) α β 4
  have g0 : gammaSeq (le_refl 1) α β 0 = 1 := gammaSeq_zero _ _ _
  have g1 : gammaSeq (le_refl 1) α β 1 = 1 / 2 := gammaSeq_one_two_one
  have g2 : gammaSeq (le_refl 1) α β 2 = 2 := by simpa [α, β] using gammaSeq_one_two_add_two 0
  have h3 : w 3 = 1 := unitWeight_eq_of zero_le_one
    (fun i hi ↦ by rw [show ((i.1 : ℤ) - 3).toNat = 0 by omega, g0])
    ⟨3, by decide, by rw [show (((3 : Fin 4).1 : ℤ) - 3).toNat = 0 by decide, g0]⟩
  have h2 : w 2 = 1 := unitWeight_eq_of zero_le_one
    (fun i hi ↦ by
      rcases show i.1 = 2 ∨ i.1 = 3 by omega with h | h
      · rw [show ((i.1 : ℤ) - 2).toNat = 0 by omega, g0]
      · rw [show ((i.1 : ℤ) - 2).toNat = 1 by omega, g1]; norm_num)
    ⟨2, by decide, by rw [show (((2 : Fin 4).1 : ℤ) - 2).toNat = 0 by decide, g0]⟩
  have hw2 : ∀ s ∈ ({-2, -1, 0, 1} : Finset ℤ), w s = 2 := fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    let i : Fin 4 := ⟨(s + 2).toNat, by omega⟩
    refine unitWeight_eq_of (by norm_num) (fun _ _ ↦ gammaSeq_one_two_le_two _)
      ⟨i, by dsimp [i]; omega, ?_⟩
    rw [show ((i.1 : ℤ) - s).toNat = 2 by dsimp [i]; omega, g2]
  have hm_tail : ∀ k : ℕ, w (-(((k + 2 : ℕ) : ℤ) + 1)) = (1 / 2 : ℝ) ^ k := fun k ↦
    unitWeight_eq_of (by positivity)
      (fun i _ ↦ by
        rw [show ((i.1 : ℤ) - (-(((k + 2 : ℕ) : ℤ) + 1))).toNat = (i.1 + k + 1) + 2 by omega,
          gammaSeq_one_two_add_two, pow_succ]
        calc 2 * ((1 / 2 : ℝ) ^ (i.1 + k) * (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ (i.1 + k) := by ring
          _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      ⟨0, by dsimp; omega, by
        rw [show (((0 : Fin 4).1 : ℤ) - (-(((k + 2 : ℕ) : ℤ) + 1))).toNat = (k + 1) + 2 by
          dsimp; omega, gammaSeq_one_two_add_two, pow_succ]
        linarith⟩
  have hstat := isStationaryMaxArmaCoeffs_one_two
  rw [blockMaxWeightSum_eq_range_add_neg hstat 4]
  have hpos : ∑ k ∈ Finset.range 4, w (k : ℤ) = 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    change w 0 + w 1 + w 2 + w 3 = 6
    rw [hw2 0 (by decide), hw2 1 (by decide), h2, h3]; norm_num
  have hneg : ∑' r : ℕ, w (-((r : ℤ) + 1)) = 6 := by
    rw [← (summable_unitWeight_neg hstat 4).sum_add_tsum_nat_add 2,
      Finset.sum_range_succ, Finset.sum_range_one]
    change w (-1) + w (-2) + ∑' k : ℕ, w (-(((k + 2 : ℕ) : ℤ) + 1)) = 6
    rw [hw2 (-1) (by decide), hw2 (-2) (by decide)]
    simp_rw [hm_tail]; rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  change (∑ k ∈ Finset.range 4, w (k : ℤ)) + ∑' r : ℕ, w (-((r : ℤ) + 1)) = 12
  rw [hpos, hneg]; norm_num

/-- **Erratum Counterexample (`Sections/proofs.tex` lines 116 and 120)**:
For stationary `Max-ARMA(1, 2)` with `α = ![1/2]`, `β = ![1, 0, 2]`, `σ = 1`, `n = 4 > q = 2`,
and `x = 1`:
- the true block-maximum probability equals `exp (-γ * 12 / 4)`,
- `Sections/proofs.tex:116` (`paperProofBlockMaxFormula`) evaluates to `exp (-γ * (21 / 2) / 4)`,
- `Sections/proofs.tex:120` (`paperProofBlockMaxExpandedFormula`) gives `exp (-γ * (33 / 2) / 4)`.
All three values are strictly distinct. -/
theorem counterexample_prop2_finite_n_proof_formula :
    let α : Fin 1 → ℝ := ![(1 / 2 : ℝ)]
    let β : Fin 3 → ℝ := ![(1 : ℝ), 0, 2]
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Z : ℤ → Ω → ℝ),
      IsStationaryMaxArmaCoeffs (le_refl 1) α β ∧
      IsMaxArmaProcess P X Z (le_refl 1) α β (gammaParam (le_refl 1) α β 1) ∧
      IsTwoSidedStationary P X ∧
      (∀ t : ℤ, HasLaw (X t) (frechetScaleMeasure 1 1) P) ∧
      P.real {ω | ∀ i : Fin 4, X ((i.1 : ℤ) + 1) ω ≤ 4} =
        Real.exp (-gammaParam (le_refl 1) α β 1 * 12 / 4) ∧
      paperProofBlockMaxFormula P X Z (le_refl 1) α β 4 1 =
        Real.exp (-gammaParam (le_refl 1) α β 1 * (21 / 2) / 4) ∧
      paperProofBlockMaxExpandedFormula (le_refl 1) α β 4 1 =
        Real.exp (-gammaParam (le_refl 1) α β 1 * (33 / 2) / 4) ∧
      P.real {ω | ∀ i : Fin 4, X ((i.1 : ℤ) + 1) ω ≤ 4} ≠
        paperProofBlockMaxFormula P X Z (le_refl 1) α β 4 1 ∧
      P.real {ω | ∀ i : Fin 4, X ((i.1 : ℤ) + 1) ω ≤ 4} ≠
        paperProofBlockMaxExpandedFormula (le_refl 1) α β 4 1 := by
  let α : Fin 1 → ℝ := ![(1 / 2 : ℝ)]; let β : Fin 3 → ℝ := ![(1 : ℝ), 0, 2]
  have hstat := isStationaryMaxArmaCoeffs_one_two
  have hγ : gammaParam (le_refl 1) α β 1 = 2 / 11 := gammaParam_one_two
  have hγ_pos : 0 < gammaParam (le_refl 1) α β 1 := gammaParam_pos hstat one_pos
  let _ := isProbabilityMeasure_frechetScaleMeasure one_pos hγ_pos
  let Ω := ℤ → ℝ
  let P : Measure Ω :=
    Measure.infinitePi fun _ : ℤ ↦ frechetScaleMeasure 1 (gammaParam (le_refl 1) α β 1)
  let Z : ℤ → Ω → ℝ := fun s ω ↦ ω s; let X : ℤ → Ω → ℝ := causalMaxArma (le_refl 1) α β Z
  have hind : iIndepFun Z P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 (gammaParam (le_refl 1) α β 1)) P :=
    fun s ↦ ⟨(measurable_pi_apply s).aemeasurable, Measure.infinitePi_map_eval _ s⟩
  have hXlaw : ∀ t : ℤ, HasLaw (X t) (frechetScaleMeasure 1 1) P :=
    fun t ↦ hasLaw_causalMaxArma_of_gammaParam hstat one_pos hind hZ t
  have hbp : ∀ j ≤ 1, betaPrefixMaxNat β j = 1 := fun j hj ↦ by
    rw [betaPrefixMaxNat_def]
    exact le_antisymm (Finset.sup'_le _ _ fun k hk ↦ by
        rw [Finset.mem_filter] at hk
        fin_cases k <;> simp at hk <;> [norm_num [β]; norm_num [β]; omega])
      (Finset.le_sup' β (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Nat.zero_le _⟩))
  have hbm : betaMax β = 2 := le_antisymm
    (by rw [betaMax_def, Finset.sup'_le_iff]; intro j _; fin_cases j <;> norm_num [β])
    (by simpa [β] using le_betaMax β 2)
  have htrue : P.real {ω | ∀ i : Fin 4, X ((i.1 : ℤ) + 1) ω ≤ 4} =
      Real.exp (-gammaParam (le_refl 1) α β 1 * 12 / 4) := by
    have hset : {ω | ∀ i : Fin 4, X ((i.1 : ℤ) + 1) ω ≤ 4} =
        {ω | ∀ i : Fin 4, X (1 + (i.1 : ℤ)) ω ≤ (4 : ℝ)} := by
      ext ω; simp only [Set.mem_ofPred_eq]; exact forall_congr' fun i ↦ by rw [add_comm]
    rw [hset, measureReal_forall_causalMaxArma_le hstat hγ_pos hind hZ
        (fun i : Fin 4 ↦ 1 + (i.1 : ℤ)) (fun _ ↦ by norm_num),
      tsum_blockThreshWeight_shift_const (le_refl 1) α β 1 (by norm_num),
      blockMaxWeightSum_one_two_four, mul_div_assoc]
  have hf116 : paperProofBlockMaxFormula P X Z (le_refl 1) α β 4 1 =
      Real.exp (-gammaParam (le_refl 1) α β 1 * (21 / 2) / 4) := by
    rw [paperProofBlockMaxFormula_def]
    norm_num [Finset.prod_range_succ, hbp 0 (by omega), hbp 1 (by omega), hbm]
    rw [frechet_measureReal_Iic one_pos (by norm_num) (hXlaw 1),
      frechet_measureReal_Iic hγ_pos (by norm_num) (hZ 4),
      frechet_measureReal_Iic hγ_pos (by norm_num) (hZ 3),
      frechet_measureReal_Iic hγ_pos (by norm_num) (hZ 2),
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hγ]
    congr 1; norm_num
  have hf120 : paperProofBlockMaxExpandedFormula (le_refl 1) α β 4 1 =
      Real.exp (-gammaParam (le_refl 1) α β 1 * (33 / 2) / 4) := by
    rw [paperProofBlockMaxExpandedFormula_def]
    norm_num [Finset.sum_range_succ, hbp 0 (by omega), hbp 1 (by omega), hbm]
    rw [← Real.exp_add, ← Real.exp_add, hγ]; congr 1; norm_num
  refine ⟨Ω, inferInstance, P, X, Z, hstat,
    isMaxArmaProcess_causalMaxArma hstat hγ_pos hind hZ,
    isTwoSidedStationary_causalMaxArma (le_refl 1) α β hγ_pos hind hZ,
    hXlaw, htrue, hf116, hf120, ?_, ?_⟩
  · rw [htrue, hf116, hγ]; intro heq; have hinj := Real.exp_injective heq; norm_num at hinj
  · rw [htrue, hf120, hγ]; intro heq; have hinj := Real.exp_injective heq; norm_num at hinj

end FiniteProofFormulaErratum

end Papers.arxiv_2403_16590
