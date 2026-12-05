module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.PrefixCoverage
public import Papers.arxiv_2411_11277.MWU
public import Papers.arxiv_2411_11277.MWUMPC
public import Papers.arxiv_2411_11277.MWUSolver
public import Papers.arxiv_2411_11277.Rounding
public import Papers.arxiv_2411_11277.RoundingMPC
public import Papers.arxiv_2411_11277.Subsampling
public import Papers.arxiv_2411_11277.MPCGreedy
public import Papers.arxiv_2411_11277.MPCCombinators
import Cslib.Probability.PMF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fixed-Universe End-to-End MPC Solver (`arxiv-2411.11277`)

This module constructs and verifies the fixed-universe `AllCovered` end-to-end MPC solver
(`main.tex:200-289`) composing frequency broadcast, Theorem 2 LP solving (both `Õ(N)`-bandwidth and
wide-memory single-batch variants), rescaling, Lemma 1 batched randomized rounding, Lemma 3 masked
prefix-coverage pruning, and the deterministic MPC greedy fallback (`main.tex:140`).

## Main definitions

* `fixedEps`, `fixedTargetR`, `fixedRoundingDenom`: internal LP, bi-criteria budget, and rounding
  discretization parameters.
* `fixedUniverseSteps`, `fixedUniverseRounds`, `fixedUniverseBandwidth`: complete fixed-universe
  MPC pipeline and its `n`-independent round and bandwidth upper bounds across all `n ≤ N`.

## Main results

* `length_fixedUniverseSteps_le`: uniform round-count bound across all `n ≤ N`.
* `fixedUniverseSteps_spec`: strict symmetric bandwidth, cardinality `≤ k`, and `≥ 1 - m^(-d)`
  high-probability `(1 - e⁻¹ - ε)`-approximation on every `AllCovered` instance.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators ENNReal
open Cslib.Probability.PMF
open Cslib.Algorithms.Lean.Submodular

/-- Internal LP accuracy parameter `ε₁ = min (1 / 4) (ε * c_k / 16)` used in the fixed-universe
pipeline. -/
@[expose] noncomputable def fixedEps (c_k ε : ℝ) : ℝ :=
  min (1 / 4) (ε * c_k / 16)

/-- Bi-criteria fractional budget `r_b = min m (k + ⌈2 ε₁ m⌉)` rounded in Stage 4 of the
fixed-universe pipeline. -/
@[expose] noncomputable def fixedTargetR (m k : ℕ) (c_k ε : ℝ) : ℕ :=
  min m (k + Nat.ceil (2 * fixedEps c_k ε * (m : ℝ)))

/-- Data-independent discretization denominator `D_r` for Stage 4 rounding on `AllCovered`
instances (`n > 0, k > 0`), guaranteeing rounding discretization loss `≤ (ε/4) * L' / 4`. -/
@[expose] noncomputable def fixedRoundingDenom (n m k : ℕ) (c_k ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (32 * (n : ℝ) * (fixedTargetR m k c_k ε : ℝ) * (m : ℝ) / ε))

/-- Pushforward identity for `PMF.toOuterMeasure`. -/
theorem pmf_toOuterMeasure_map {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have h1 : ∀ b, s.indicator (p.map f) b =
      ∑' a, (if b = f a then (f ⁻¹' s).indicator p a else 0) := by
    intro b
    by_cases hb : b ∈ s
    · simp only [Set.indicator_of_mem hb, PMF.map_apply]
      refine tsum_congr fun a ↦ ?_
      by_cases hfa : b = f a
      · subst hfa; simp [hb]
      · simp [hfa]
    · simp only [Set.indicator_of_notMem hb]
      symm
      rw [tsum_eq_zero_iff]
      intro a
      by_cases hfa : b = f a
      · subst hfa; simp [hb]
      · simp [hfa]
  simp_rw [h1]
  rw [tsum_comm]
  exact tsum_congr fun a ↦ tsum_ite_eq (f a) _

/-- Monotonicity of `(p.toOuterMeasure s).toReal` in the event set `s`. -/
theorem pmf_toOuterMeasure_toReal_mono {α : Type*} (p : PMF α) {s t : Set α} (hst : s ⊆ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun a ↦ Set.indicator_le_self t p a).trans_eq p.tsum_coe))
    (p.toOuterMeasure.mono hst)

/-- Complement additivity `(p.toOuterMeasure s).toReal + (p.toOuterMeasure sᶜ).toReal = 1`. -/
theorem pmf_toOuterMeasure_toReal_add_compl {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal + (p.toOuterMeasure sᶜ).toReal = 1 := by
  have hle1 : ∀ u : Set α, p.toOuterMeasure u ≠ ⊤ := fun u ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun a ↦ Set.indicator_le_self u p a).trans_eq p.tsum_coe)
  have hsum : p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    have h1 : ∀ a, s.indicator p a + sᶜ.indicator p a = p a := fun a ↦ by
      by_cases ha : a ∈ s <;> simp [ha]
    simp_rw [h1]
    exact p.tsum_coe
  rw [← ENNReal.toReal_add (hle1 s) (hle1 sᶜ), hsum, ENNReal.toReal_one]

/-- Constructive fixed-universe `AllCovered` MPC solver (`main.tex:200-289`):
starting from `encodeFinset (S u)` on each machine `u : Fin m`, outputs `encodeFinset out_u`
(`m` bits) where machine `0` holds a subset `I` of size `≤ k` achieving `(1 - e⁻¹ - ε) * OPT`
with probability `≥ 1 - m^(-d)`. When `wide = false`, uses the `Õ(N)`-bandwidth LP solver; when
`wide = true`, uses the wide-memory single-batch LP solver (`main.tex:129`). -/
noncomputable def fixedUniverseSteps (n m k N d : ℕ) (c_k ε : ℝ) (wide : Bool) :
    List (MPCRound m) :=
  let ε₁ := fixedEps c_k ε
  if n = 0 then
    [localComputeRound m fun _ _ ↦ encodeFinset (∅ : Finset (Fin m))]
  else if (k : ℝ) ≤ 10 / ε₁ then
    let rInitG := localComputeRound m fun _ mem ↦
      mem ++ encodeFinset (∅ : Finset (Fin n)) ++ encodeFinset (∅ : Finset (Fin m))
    let rOutG := localComputeRound m fun _ mem ↦ mem.drop (n + n)
    [rInitG] ++ (mpcGreedyProtocol n m k).steps ++ [rOutG]
  else
    let T := mwuT N ε₁
    let bs := mwuBits m N T
    let lB := Nat.clog 2 (n + 1) + 1
    let wF := Nat.clog 2 (m + 1) + 1
    let r_b := fixedTargetR m k c_k ε
    let D_r := fixedRoundingDenom n m k c_k ε
    let hD_r : 0 < D_r := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    let G_r := roundingBatchSize m
    let B_r := roundingNumBatches 4 (ε / 4) d
    let carLen := roundCarrierLen n m + 1 + m * bs.tB
    let rFreq := computeFreqSteps n m
    let rToLP := localComputeRound m fun _ mem ↦
      let setU := decodeFinset n (mem.take n)
      let freqs := decodeNatVec n wF (mem.drop n)
      encodeLPCarrier bs lB setU freqs (lpBestInit n m)
    let rLP := if wide then (lpSolverWideProtocol n m k N ε₁).steps
      else (lpSolverProtocol n m k N ε₁).steps
    let rToRound := localComputeRound m fun v mem ↦
      let dec := decodeLPCarrier n m bs lB mem
      let st := dec.2.2
      let tail : List Bool :=
        if v.val = 0 then st.fromMWU :: encodeNatVec bs.tB st.zSum
        else List.replicate (1 + m * bs.tB) false
      encodeRoundCarrier dec.1 (∅ : Finset (Fin m)) 0 ++ tail
    let extractSet : List Bool → Finset (Fin n) := fun car ↦
      (decodeRoundCarrier n m (car.take (roundCarrierLen n m))).1
    let extractCounts : List Bool → Fin m → ℕ := fun car ↦
      let tail := car.drop (roundCarrierLen n m)
      let fromMWU := tail.headD false
      let zSum := decodeNatVec m bs.tB (tail.drop 1)
      let z : Fin m → ℝ :=
        if fromMWU then fun j ↦ (zSum j : ℝ) / (T : ℝ)
        else fun j ↦ if j.val < m - k then 1 else 0
      let y' : Fin m → ℝ := fun j ↦ 1 - z j / (1 + ε₁)
      discretizeCounts D_r r_b y'
    let extractBest : List Bool → List Bool × ℕ := fun car ↦
      let dec := decodeRoundCarrier n m (car.take (roundCarrierLen n m))
      (dec.2.1, dec.2.2)
    let updateBest : List Bool → List Bool → ℕ → List Bool := fun car mask cov ↦
      let base := car.take (roundCarrierLen n m)
      let tail := car.drop (roundCarrierLen n m)
      encodeFinset (decodeRoundCarrier n m base).1 ++ mask ++
        encodeNat (Nat.clog 2 (n + 1) + 1) cov ++ tail
    let batchR := roundingBatchSteps n m r_b G_r D_r carLen hD_r
      extractSet extractCounts extractBest updateBest
    let rRound := repeatSteps batchR B_r
    let rPrepBcast := localComputeRound m fun v mem ↦
      let dec := decodeRoundCarrier n m (mem.take (roundCarrierLen n m))
      if v.val = 0 then encodeFinset dec.1 ++ dec.2.1 else encodeFinset dec.1
    let rBcast := carryStateSteps n (broadcastTreeSteps m)
    let rPrune := pruneMaskedSteps n m k
    rFreq ++ [rToLP] ++ rLP ++ [rToRound] ++ rRound ++ [rPrepBcast] ++ rBcast ++ rPrune

/-- Uniform (`n`-independent) round-count upper bound for `fixedUniverseSteps n m k N d c_k ε wide`
across all `n ≤ N`. -/
@[expose] noncomputable def fixedUniverseRounds (m N d : ℕ) (c_k ε : ℝ) (wide : Bool) : ℕ :=
  let ε₁ := fixedEps c_k ε
  let T := mwuT N ε₁
  let lpR :=
    if wide then T * (3 * Nat.clog 2 m + 4) + 2
    else (Nat.ceil (4 / ε₁) + 2) * (T * (3 * Nat.clog 2 m + 4) + 2)
  let mainR := (2 * Nat.clog 2 m + 1) + 1 + lpR + 1 +
    roundingNumBatches 4 (ε / 4) d * (2 * Nat.clog 2 m + 3) +
    1 + Nat.clog 2 m + (2 * Nat.log 2 m + 3)
  let greedyR := (Nat.floor (10 / ε₁)) * (4 * Nat.clog 2 m + 3) + 2
  max 1 (max greedyR mainR)

/-- Uniform (`n`-independent) strict symmetric bandwidth bound for `fixedUniverseSteps` across all
`n ≤ N`. -/
@[expose] noncomputable def fixedUniverseBandwidth (m N : ℕ) (c_k ε : ℝ) (wide : Bool) : ℕ :=
  let ε₁ := fixedEps c_k ε
  let T := mwuT N ε₁
  let bs := mwuBits m N T
  let G_lp := if wide then lpNumGuesses N ε₁ else lpBatchSize N
  let bFreq := N + N * (Nat.clog 2 (m + 1) + 1)
  let bLP := lpBatchBandwidth N m N T G_lp
  let bRound := roundingBatchBandwidth (roundCarrierLen N m + 1 + m * bs.tB) N m
    (roundingBatchSize m)
  let bPrune := pruneMaskedBandwidth N m
  let bGreedy := mpcGreedyBandwidth N m
  max (max bFreq bLP) (max (max bRound bPrune) (max bGreedy (N + m)))

/-- `fixedUniverseSteps` always has length at most `fixedUniverseRounds` for all `n` and `0 < m`. -/
theorem length_fixedUniverseSteps_le {n m k N d : ℕ} (hm : 0 < m) {c_k ε : ℝ} (wide : Bool)
    (hc_pos : 0 < c_k) (hε_pos : 0 < ε) :
    (fixedUniverseSteps n m k N d c_k ε wide).length ≤
      fixedUniverseRounds m N d c_k ε wide := by
  let ε₁ := fixedEps c_k ε
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  unfold fixedUniverseSteps fixedUniverseRounds
  dsimp only
  by_cases hn0 : n = 0
  · simp [hn0]
  · by_cases hgreed : (k : ℝ) ≤ 10 / fixedEps c_k ε
    · simp only [hn0, ↓reduceIte, hgreed]
      have hk_le : k ≤ Nat.floor (10 / ε₁) := Nat.le_floor hgreed
      have hgreed_len : (mpcGreedyProtocol n m k).steps.length = k * (4 * Nat.clog 2 m + 3) :=
        (mpcGreedyProtocol_spec hm (fun _ : Fin m ↦ (∅ : Finset (Fin n)))).1
      simp only [List.length_append, List.length_singleton, hgreed_len]
      have hmul : k * (4 * Nat.clog 2 m + 3) ≤
          Nat.floor (10 / fixedEps c_k ε) * (4 * Nat.clog 2 m + 3) :=
        Nat.mul_le_mul_right _ hk_le
      exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right 1 _))
    · simp only [hn0, ↓reduceIte, hgreed]
      simp only [List.length_append, List.length_singleton, length_computeFreqSteps,
        length_repeatSteps, length_roundingBatchSteps, length_carryStateSteps,
        length_broadcastTreeSteps]
      have hprune_le := length_pruneMaskedSteps_le n m k
      have hlp_le :
          (if wide = true then (lpSolverWideProtocol n m k N (fixedEps c_k ε)).steps
           else (lpSolverProtocol n m k N (fixedEps c_k ε)).steps).length ≤
          (if wide = true then mwuT N (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) + 2
           else (Nat.ceil (4 / fixedEps c_k ε) + 2) *
             (mwuT N (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) + 2)) := by
        cases wide
        · simp only [Bool.false_eq_true, ↓reduceIte, length_lpSolverProtocol_steps]
          exact Nat.mul_le_mul_right _ (lpNumBatches_le_uniform n hε₁_pos)
        · simp [length_lpSolverWideProtocol_steps]
      exact le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right 1 _))

/-- Monotonicity helper: `lpBatchBandwidth` is monotone in `n` and `G`. -/
theorem lpBatchBandwidth_mono {n₁ n₂ m N T G₁ G₂ : ℕ} (hn : n₁ ≤ n₂) (hG : G₁ ≤ G₂) :
    lpBatchBandwidth n₁ m N T G₁ ≤ lpBatchBandwidth n₂ m N T G₂ :=
  lpBatchBandwidth_mono_n_G hn hG

/-- Pure arithmetic bounds for the rescaled LP solution in the main branch of
`fixedUniverseSteps_spec`. -/
private theorem fixed_lp_rescale_bounds {n m k : ℕ} (hm : 2 ≤ m) (hn_pos : 0 < n)
    (hk_pos : 0 < k)
    {c_k ε : ℝ} (hc_pos : 0 < c_k) (hc_le : c_k ≤ 1)
    (hk_omega : c_k * (m : ℝ) ≤ (k : ℝ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hgreed : 10 / fixedEps c_k ε < (k : ℝ))
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    {x' : Fin n → ℝ} {y' : Fin m → ℝ}
    (hbox' : InUnitBox x' y')
    (hobj' : (1 - 4 * fixedEps c_k ε) * (optCoverage S k : ℝ) ≤ ∑ i : Fin n, x' i)
    (hsumy' : ∑ j : Fin m, y' j ≤ (k : ℝ) + 2 * fixedEps c_k ε * (m : ℝ)) :
    let r_b := fixedTargetR m k c_k ε
    let L' := ∑ i : Fin n, x' i
    0 < r_b ∧
    ∑ j : Fin m, y' j ≤ (r_b : ℝ) ∧
    1 ≤ optCoverage S k ∧
    (1 - ε / 4) * (optCoverage S k : ℝ) ≤ L' ∧
    (1 / 2 : ℝ) * (optCoverage S k : ℝ) ≤ L' ∧
    0 < L' ∧
    (r_b : ℝ) ≤ (1 + ε / 4) * (k : ℝ) ∧
    (optCoverage S r_b : ℝ) ≤ 4 * L' := by
  intro r_b L'
  let ε₁ := fixedEps c_k ε
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_ck : ε₁ ≤ ε * c_k / 16 := min_le_right _ _
  have hr_pos : 0 < r_b := by
    simp only [r_b, fixedTargetR]; exact lt_min (by omega) (by omega)
  have hsumy_rb : ∑ j : Fin m, y' j ≤ (r_b : ℝ) := by
    simp only [r_b, fixedTargetR, Nat.cast_min, le_min_iff]
    refine ⟨?_, ?_⟩
    · calc
        ∑ j : Fin m, y' j ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hbox'.2 j).2
        _ = (m : ℝ) := by simp
    · push_cast
      have hceil : 2 * ε₁ * (m : ℝ) ≤ (Nat.ceil (2 * ε₁ * (m : ℝ)) : ℝ) := Nat.le_ceil _
      linarith
  have hopt_pos : 1 ≤ optCoverage S k := by
    have h0 : 0 < freq S ⟨0, hn_pos⟩ := hcov ⟨0, hn_pos⟩
    rw [freq_eq_card_filter] at h0
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp h0
    have hj₀' : ⟨0, hn_pos⟩ ∈ S j₀ := (Finset.mem_filter.mp hj₀).2
    have hcard1 : ({j₀} : Finset (Fin m)).card ≤ k := by simp; omega
    have hcov1 : 1 ≤ coverage S {j₀} := by
      rw [coverage_eq_card_covered, covered_eq_biUnion]
      refine Finset.card_pos.mpr ⟨⟨0, hn_pos⟩, Finset.mem_biUnion.mpr ⟨j₀, by simp, hj₀'⟩⟩
    exact hcov1.trans (coverage_le_optCoverage S hcard1)
  have hL'_ge_opt : (1 - ε / 4) * (optCoverage S k : ℝ) ≤ L' := by
    have h4 : 4 * ε₁ ≤ ε / 4 := by nlinarith
    have hopt_nn : 0 ≤ (optCoverage S k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hL'_ge_half : (1 / 2 : ℝ) * (optCoverage S k : ℝ) ≤ L' := by
    have hopt_nn : 0 ≤ (optCoverage S k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hL'_pos : 0 < L' := by
    have h1 : (1 : ℝ) ≤ (optCoverage S k : ℝ) := by exact_mod_cast hopt_pos
    linarith
  have hrb_le_gamma : (r_b : ℝ) ≤ (1 + ε / 4) * (k : ℝ) := by
    have h1 : r_b ≤ k + Nat.ceil (2 * ε₁ * (m : ℝ)) := Nat.min_le_right _ _
    have h2 : (r_b : ℝ) ≤ (k : ℝ) + (Nat.ceil (2 * ε₁ * (m : ℝ)) : ℝ) := by exact_mod_cast h1
    have hceil_lt : (Nat.ceil (2 * ε₁ * (m : ℝ)) : ℝ) < 2 * ε₁ * (m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2em : 2 * ε₁ * (m : ℝ) ≤ (ε / 8) * (k : ℝ) := by
      have hm_le : (m : ℝ) ≤ (k : ℝ) / c_k := (le_div_iff₀ hc_pos).mpr (by linarith)
      have hmul : 2 * ε₁ * (m : ℝ) ≤ 2 * (ε * c_k / 16) * ((k : ℝ) / c_k) := by
        have h1' : 2 * ε₁ ≤ 2 * (ε * c_k / 16) := by linarith
        exact mul_le_mul h1' hm_le (by positivity) (by positivity)
      have hsimp : 2 * (ε * c_k / 16) * ((k : ℝ) / c_k) = (ε / 8) * (k : ℝ) := by
        field_simp [hc_pos.ne']; ring
      linarith
    have hone_le : (1 : ℝ) ≤ (ε / 8) * (k : ℝ) := by
      have hε₁_le_e : ε₁ ≤ ε / 16 := by nlinarith
      have h10 : 10 ≤ ε₁ * (k : ℝ) := by
        have := (div_lt_iff₀ hε₁_pos).mp hgreed
        linarith
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  have hrb_le_2k : r_b ≤ 2 * k := by
    have h2 : (r_b : ℝ) ≤ 2 * (k : ℝ) := by
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    exact_mod_cast h2
  have hopt_rb_le : (optCoverage S r_b : ℝ) ≤ 4 * L' := by
    have h1 : optCoverage S r_b ≤ optCoverage S (2 * k) :=
      optCoverage_mono S hrb_le_2k
    have h2 : optCoverage S (2 * k) ≤ 2 * optCoverage S k := by
      have hmul := optCoverage_mul_le S (show k ≤ 2 * k by omega)
      have hmul' : k * optCoverage S (2 * k) ≤ k * (2 * optCoverage S k) := by
        calc
          k * optCoverage S (2 * k) ≤ (2 * k) * optCoverage S k := hmul
          _ = k * (2 * optCoverage S k) := by ring
      exact Nat.le_of_mul_le_mul_left hmul' hk_pos
    have h3 : (optCoverage S r_b : ℝ) ≤ 2 * (optCoverage S k : ℝ) := by
      exact_mod_cast h1.trans h2
    linarith
  exact ⟨hr_pos, hsumy_rb, hopt_pos, hL'_ge_opt, hL'_ge_half, hL'_pos, hrb_le_gamma, hopt_rb_le⟩

/-- Pure real arithmetic bounds for the rounding discretization loss and high-probability exponent
in the main branch of `fixedUniverseSteps_spec`. -/
private theorem fixed_rounding_prob_bounds {n m k d : ℕ} (hm0 : 0 < m)
    {c_k ε L' : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    {optK optRb : ℕ} (hopt_pos : 1 ≤ optK)
    (hL'_ge_opt : (1 - ε / 4) * (optK : ℝ) ≤ L')
    (hL'_ge_half : (1 / 2 : ℝ) * (optK : ℝ) ≤ L')
    (hL'_pos : 0 < L') (hopt_rb_le : (optRb : ℝ) ≤ 4 * L') :
    let r_b := fixedTargetR m k c_k ε
    let D_r := fixedRoundingDenom n m k c_k ε
    let G_r := roundingBatchSize m
    let B_r := roundingNumBatches 4 (ε / 4) d
    let LHat : ℝ := L' - (n : ℝ) * (r_b : ℝ) * (m : ℝ) / (D_r : ℝ)
    0 < LHat ∧
    (optRb : ℝ) ≤ 8 * LHat ∧
    (1 - Real.exp (-1) - ε / 4) * L' ≤ (1 - Real.exp (-1) - ε / 8) * LHat ∧
    (1 - Real.exp (-1) - ε) * (optK : ℝ) ≤
      (1 - ε / 4) * ((1 - Real.exp (-1) - ε / 4) * L') ∧
    Real.exp (-(((B_r * G_r : ℕ) : ℝ) * (ε / 8) / (2 * 8))) ≤ ((m : ℝ) ^ d)⁻¹ := by
  intro r_b D_r G_r B_r LHat
  have hD_r : 0 < D_r := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hloss : (n : ℝ) * (r_b : ℝ) * (m : ℝ) / (D_r : ℝ) ≤ (ε / 4) * L' / 4 := by
    have hD_ge : 32 * (n : ℝ) * (r_b : ℝ) * (m : ℝ) / ε ≤ (D_r : ℝ) := by
      have h1 : Nat.ceil (32 * (n : ℝ) * (r_b : ℝ) * (m : ℝ) / ε) ≤ D_r := le_max_right _ _
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hD_pos : (0 : ℝ) < (D_r : ℝ) := Nat.cast_pos.mpr hD_r
    have h1 : (n : ℝ) * (r_b : ℝ) * (m : ℝ) / (D_r : ℝ) ≤ ε / 32 := by
      rw [div_le_iff₀ hD_pos]
      have hmul := mul_le_mul_of_nonneg_left hD_ge hε_pos.le
      rw [mul_div_cancel₀ _ hε_pos.ne'] at hmul
      linarith
    have hL'_half : (1 / 2 : ℝ) ≤ L' := by
      have h1' : (1 : ℝ) ≤ (optK : ℝ) := by exact_mod_cast hopt_pos
      linarith
    nlinarith
  have hLHat_ge : (3 / 4 : ℝ) * L' ≤ LHat := by
    have hε_lt : ε / 4 ≤ 1 := by linarith
    simp only [LHat]; nlinarith
  have hLHat_pos : 0 < LHat := by linarith
  have hoptHat : (optRb : ℝ) ≤ 8 * LHat := by linarith
  have hexp_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith)
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hthresh_round :
      (1 - Real.exp (-1) - ε / 4) * L' ≤ (1 - Real.exp (-1) - ε / 8) * LHat := by
    have h1 : 0 ≤ 1 - Real.exp (-1) - ε / 8 := by linarith
    have h2 : 1 - Real.exp (-1) - ε / 8 ≤ 1 := by linarith
    have hloss_nn : 0 ≤ (n : ℝ) * (r_b : ℝ) * (m : ℝ) / (D_r : ℝ) := by positivity
    simp only [LHat]; nlinarith
  have hthresh_final :
      (1 - Real.exp (-1) - ε) * (optK : ℝ) ≤
        (1 - ε / 4) * ((1 - Real.exp (-1) - ε / 4) * L') := by
    have hopt_nn : 0 ≤ (optK : ℝ) := Nat.cast_nonneg _
    have hA : 0 ≤ 1 - Real.exp (-1) - ε / 4 := by linarith
    have hprod1 : 1 - Real.exp (-1) - ε / 2 ≤ (1 - Real.exp (-1) - ε / 4) * (1 - ε / 4) := by
      nlinarith
    have hmid1 : (1 - Real.exp (-1) - ε / 2) * (optK : ℝ) ≤
        (1 - Real.exp (-1) - ε / 4) * L' :=
      (mul_le_mul_of_nonneg_right hprod1 hopt_nn).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hL'_ge_opt hA)
    have hprod2 : 1 - Real.exp (-1) - ε ≤ (1 - ε / 4) * (1 - Real.exp (-1) - ε / 2) := by
      nlinarith
    exact (mul_le_mul_of_nonneg_right hprod2 hopt_nn).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmid1 (by linarith))
  have hexp_bound : Real.exp (-(((B_r * G_r : ℕ) : ℝ) * (ε / 8) / (2 * 8))) ≤ ((m : ℝ) ^ d)⁻¹ := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
    have hB_ge : 8 * (4 : ℝ) * (d : ℝ) / (ε / 4) ≤ (B_r : ℝ) := by
      have h1 : Nat.ceil (8 * (4 : ℝ) * (d : ℝ) / (ε / 4)) ≤ B_r := le_max_right _ _
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hG_ge : Real.log (m : ℝ) ≤ (G_r : ℝ) := log_le_roundingBatchSize hm0
    have hprod_ge : (d : ℝ) * Real.log (m : ℝ) ≤
        ((B_r * G_r : ℕ) : ℝ) * (ε / 8) / (2 * 8) := by
      rw [Nat.cast_mul]
      have h1 : (d : ℝ) * (G_r : ℝ) ≤ (B_r : ℝ) * (G_r : ℝ) * (ε / 8) / (2 * 8) := by
        have hmul := mul_le_mul_of_nonneg_right hB_ge
          (by positivity : (0 : ℝ) ≤ (G_r : ℝ) * (ε / 8) / (2 * 8))
        have hsimp : (8 * (4 : ℝ) * (d : ℝ) / (ε / 4)) * ((G_r : ℝ) * (ε / 8) / (2 * 8)) =
            (d : ℝ) * (G_r : ℝ) := by field_simp [hε_pos.ne']; ring
        have hassoc : (B_r : ℝ) * ((G_r : ℝ) * (ε / 8) / (2 * 8)) =
            (B_r : ℝ) * (G_r : ℝ) * (ε / 8) / (2 * 8) := by ring
        linarith
      have h2 : (d : ℝ) * Real.log (m : ℝ) ≤ (d : ℝ) * (G_r : ℝ) :=
        mul_le_mul_of_nonneg_left hG_ge (Nat.cast_nonneg d)
      linarith
    calc
      Real.exp (-(((B_r * G_r : ℕ) : ℝ) * (ε / 8) / (2 * 8)))
          ≤ Real.exp (-((d : ℝ) * Real.log (m : ℝ))) :=
            Real.exp_le_exp.mpr (neg_le_neg hprod_ge)
      _ = ((m : ℝ) ^ d)⁻¹ := by
            rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
  exact ⟨hLHat_pos, hoptHat, hthresh_round, hthresh_final, hexp_bound⟩

/-- End-to-end fixed-universe specification for `fixedUniverseSteps`:
on any `AllCovered` instance `S : Fin m → Finset (Fin n)` with `n ≤ N`, `m ≤ N`, `2 ≤ N`,
`2 ≤ m`, `0 < k ≤ m`, `c_k * m ≤ k`, `0 < c_k ≤ 1`, `0 < ε ≤ 1 / 4`:
1. Satisfies `WithinStrictBandwidth (fixedUniverseBandwidth m N c_k ε wide)`.
2. Every memory configuration in the output support has machine `0` holding a `m`-bit encoding of
   a subset `I` of size `≤ k`.
3. Machine `0`'s decoded subset covers at least `(1 - e⁻¹ - ε) * optCoverage S k` elements with
   probability at least `1 - ((m : ℝ) ^ d)⁻¹`. -/
theorem fixedUniverseSteps_spec {n m k N d : ℕ} (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hn : n ≤ N) (hmN : m ≤ N) (hk_pos : 0 < k) (hk_le : k ≤ m)
    {c_k ε : ℝ} (hc_pos : 0 < c_k) (hc_le : c_k ≤ 1)
    (hk_omega : c_k * (m : ℝ) ≤ (k : ℝ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (wide : Bool)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S) :
    let steps := fixedUniverseSteps n m k N d c_k ε wide
    let B := fixedUniverseBandwidth m N c_k ε wide
    let dist := runSteps steps (fun u ↦ encodeFinset (S u))
    WithinStrictBandwidth B steps (fun u ↦ encodeFinset (S u)) ∧
    (∀ mem ∈ dist.support, (decodeFinset m (mem ⟨0, by omega⟩)).card ≤ k) ∧
    1 - ((m : ℝ) ^ d)⁻¹ ≤
      (dist.toOuterMeasure
        {mem | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
          (coverage S (decodeFinset m (mem ⟨0, by omega⟩)) : ℝ)}).toReal := by
  intro steps B dist
  have hm0 : 0 < m := by omega
  let ε₁ := fixedEps c_k ε
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_le : ε₁ ≤ 1 / 4 := min_le_left _ _
  have hε₁_ck : ε₁ ≤ ε * c_k / 16 := min_le_right _ _
  have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
    intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
  have hB_ge_greedy : mpcGreedyBandwidth n m ≤ B := by
    have h1 : mpcGreedyBandwidth n m ≤ mpcGreedyBandwidth N m := mpcGreedyBandwidth_mono_n hn
    have h2 : mpcGreedyBandwidth N m ≤ B := by
      unfold B fixedUniverseBandwidth
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact h1.trans h2
  have hB_ge_nm : n + m ≤ B := by
    have h1 : N + m ≤ B := by
      unfold B fixedUniverseBandwidth
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  by_cases hn0 : n = 0
  · subst hn0
    have hsteps_eq : steps = [localComputeRound m fun _ _ ↦ encodeFinset (∅ : Finset (Fin m))] := by
      simp [steps, fixedUniverseSteps]
    have hrun : dist = PMF.pure (fun _ ↦ encodeFinset (∅ : Finset (Fin m))) := by
      dsimp only [dist]; rw [hsteps_eq, runSteps_cons, step_localComputeRound, PMF.pure_bind,
        runSteps_nil]
    have hbw : WithinStrictBandwidth B steps (fun u ↦ encodeFinset (S u)) := by
      rw [hsteps_eq]
      exact withinStrictBandwidth_localComputeRound _ _
        (fun u ↦ by simp only [length_encodeFinset]; omega)
        (fun u ↦ by simp only [length_encodeFinset]; omega)
    have hopt0 : optCoverage S k = 0 := Nat.eq_zero_of_le_zero (optCoverage_le_n S k)
    refine ⟨hbw, ?_, ?_⟩
    · intro mem hmem
      rw [hrun, PMF.support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      simp [decodeFinset_encodeFinset]
    · rw [hrun, hopt0, PMF.toOuterMeasure_pure_apply]
      simp
  · by_cases hgreed : (k : ℝ) ≤ 10 / ε₁
    · let rInitG := localComputeRound m fun _ mem ↦
        mem ++ encodeFinset (∅ : Finset (Fin n)) ++ encodeFinset (∅ : Finset (Fin m))
      let rOutG := localComputeRound m fun _ mem ↦ mem.drop (n + n)
      have hsteps_eq : steps = [rInitG] ++ (mpcGreedyProtocol n m k).steps ++ [rOutG] := by
        simp [steps, fixedUniverseSteps, hn0, hgreed, ε₁, rInitG, rOutG]
      obtain ⟨_, hgbw, _, hgcard, hgapprox, hgrun⟩ := mpcGreedyProtocol_spec hm0 S
      let greedyOut := submodularGreedy (fun I ↦ (coverage S I : ℝ)) (List.finRange m) k
      let memG0 : Fin m → List Bool := fun u ↦
        encodeFinset (S u) ++ encodeFinset (∅ : Finset (Fin n)) ++ encodeFinset (∅ : Finset (Fin m))
      let memG1 : Fin m → List Bool := fun u ↦
        encodeFinset (S u) ++ encodeFinset (covered S greedyOut) ++ encodeFinset greedyOut
      have hgbw' : WithinStrictBandwidth (mpcGreedyBandwidth n m)
          (mpcGreedyProtocol n m k).steps memG0 := by
        rw [MPCProtocol.withinStrictBandwidth_iff] at hgbw
        simpa only [mpcGreedyProtocol_init] using hgbw
      have hrun1 : runSteps [rInitG] (fun u ↦ encodeFinset (S u)) = PMF.pure memG0 := by
        rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
      have hbw1 : WithinStrictBandwidth B [rInitG] (fun u ↦ encodeFinset (S u)) :=
        withinStrictBandwidth_localComputeRound _ _
          (fun u ↦ by simp only [length_encodeFinset]; omega)
          (fun u ↦ by
            have := greedyCarrierLen_le_mpcGreedyBandwidth n m
            simp only [List.length_append, length_encodeFinset]; omega)
      have hbw2 : WithinStrictBandwidth B (mpcGreedyProtocol n m k).steps memG0 :=
        withinStrictBandwidth_mono hB_ge_greedy hgbw'
      have hrun3 : runSteps [rOutG] memG1 = PMF.pure (fun _ ↦ encodeFinset greedyOut) := by
        rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
        congr 1; funext u
        dsimp only [memG1]
        rw [List.drop_left' (by simp [length_encodeFinset])]
      have hbw3 : WithinStrictBandwidth B [rOutG] memG1 :=
        withinStrictBandwidth_localComputeRound _ _
          (fun u ↦ by
            have := greedyCarrierLen_le_mpcGreedyBandwidth n m
            simp only [memG1, List.length_append, length_encodeFinset]; omega)
          (fun u ↦ by
            dsimp only [memG1]
            rw [List.drop_left' (by simp [length_encodeFinset]), length_encodeFinset]; omega)
      have hrun_all : dist = PMF.pure (fun _ ↦ encodeFinset greedyOut) := by
        dsimp only [dist]
        rw [hsteps_eq, runSteps_append, runSteps_append, hrun1, PMF.pure_bind, hgrun,
          PMF.pure_bind, hrun3]
      have hbw_all : WithinStrictBandwidth B steps (fun u ↦ encodeFinset (S u)) := by
        rw [hsteps_eq]
        refine withinStrictBandwidth_append (withinStrictBandwidth_append hbw1 ?_) ?_
        · intro m1 hm1; have := hsupp (hrun1 ▸ hm1); subst this; exact hbw2
        · intro m2 hm2
          rw [runSteps_append, hrun1, PMF.pure_bind, hgrun] at hm2
          have := hsupp hm2; subst this; exact hbw3
      refine ⟨hbw_all, ?_, ?_⟩
      · intro mem hmem
        rw [hrun_all, PMF.support_pure, Set.mem_singleton_iff] at hmem
        subst hmem
        simpa [decodeFinset_encodeFinset] using hgcard
      · rw [hrun_all, PMF.toOuterMeasure_pure_apply]
        have hmem_in : (fun _ : Fin m ↦ encodeFinset greedyOut) ∈
            {mem : Fin m → List Bool | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
              (coverage S (decodeFinset m (mem ⟨0, by omega⟩)) : ℝ)} := by
          simp only [Set.mem_ofPred_eq, decodeFinset_encodeFinset]
          have h1 : (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
              (1 - Real.exp (-1)) * (optCoverage S k : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          exact h1.trans hgapprox
        simp [hmem_in]
    · -- Main LP + Rounding + Pruning branch (`0 < n` and `10 / ε₁ < k`)
      push Not at hgreed
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hε₁_inv : 1 / ε₁ < (N : ℝ) / 10 := by
        have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hk_le.trans hmN)
        have h10 : 10 / ε₁ = 10 * (1 / ε₁) := by ring
        linarith
      let T := mwuT N ε₁
      let bs := mwuBits m N T
      let lB := Nat.clog 2 (n + 1) + 1
      let wF := Nat.clog 2 (m + 1) + 1
      let r_b := fixedTargetR m k c_k ε
      let D_r := fixedRoundingDenom n m k c_k ε
      have hD_r : 0 < D_r := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
      have : Nonempty (Fin D_r) := ⟨⟨0, hD_r⟩⟩
      let G_r := roundingBatchSize m
      let B_r := roundingNumBatches 4 (ε / 4) d
      let carLen := roundCarrierLen n m + 1 + m * bs.tB
      -- Bandwidth inequalities
      have hB_freq : n + n * wF ≤ B := by
        have h1 : n + n * wF ≤ N + N * wF := by
          have := Nat.mul_le_mul_right wF hn; omega
        have h2 : N + N * wF ≤ B := by
          unfold B fixedUniverseBandwidth
          exact le_trans (le_max_left _ _) (le_max_left _ _)
        exact h1.trans h2
      have hB_lp :
          lpBatchBandwidth n m N T (if wide then lpNumGuesses n ε₁ else lpBatchSize n) ≤ B := by
        have hG_le : (if wide then lpNumGuesses n ε₁ else lpBatchSize n) ≤
            (if wide then lpNumGuesses N ε₁ else lpBatchSize N) := by
          cases wide
          · exact lpBatchSize_mono hn
          · exact lpNumGuesses_mono hn hε₁_pos
        have h1 := lpBatchBandwidth_mono (m := m) (N := N) (T := T) hn hG_le
        have h2 : lpBatchBandwidth N m N T
            (if wide then lpNumGuesses N ε₁ else lpBatchSize N) ≤ B := by
          unfold B fixedUniverseBandwidth
          exact le_trans (le_max_right _ _) (le_max_left _ _)
        exact h1.trans h2
      have hB_round : roundingBatchBandwidth carLen n m G_r ≤ B := by
        have h1 : roundingBatchBandwidth carLen n m G_r ≤
            roundingBatchBandwidth (roundCarrierLen N m + 1 + m * bs.tB) N m G_r :=
          roundingBatchBandwidth_mono (by
            have := roundCarrierLen_mono_n (m := m) hn; dsimp only [carLen]; omega) hn
        have h2 : roundingBatchBandwidth (roundCarrierLen N m + 1 + m * bs.tB) N m G_r ≤ B := by
          unfold B fixedUniverseBandwidth
          exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        exact h1.trans h2
      have hB_prune : pruneMaskedBandwidth n m ≤ B := by
        have h1 : pruneMaskedBandwidth n m ≤ pruneMaskedBandwidth N m :=
          pruneMaskedBandwidth_mono_n hn
        have h2 : pruneMaskedBandwidth N m ≤ B := by
          unfold B fixedUniverseBandwidth
          exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        exact h1.trans h2
      have hB_lpCar : lpCarrierLen n m bs lB ≤ B :=
        (lpCarrierLen_le_lpBatchBandwidth n m N T _).trans hB_lp
      have hB_carLen : carLen ≤ B :=
        (carLen_le_roundingBatchBandwidth carLen n m G_r).trans hB_round
      -- Define each stage matching fixedUniverseSteps
      let rFreq := computeFreqSteps n m
      let rToLP := localComputeRound m fun _ mem ↦
        let setU := decodeFinset n (mem.take n)
        let freqs := decodeNatVec n wF (mem.drop n)
        encodeLPCarrier bs lB setU freqs (lpBestInit n m)
      let rLP := if wide then (lpSolverWideProtocol n m k N ε₁).steps
        else (lpSolverProtocol n m k N ε₁).steps
      let rToRound := localComputeRound m fun v mem ↦
        let dec := decodeLPCarrier n m bs lB mem
        let st := dec.2.2
        let tail : List Bool :=
          if v.val = 0 then st.fromMWU :: encodeNatVec bs.tB st.zSum
          else List.replicate (1 + m * bs.tB) false
        encodeRoundCarrier dec.1 (∅ : Finset (Fin m)) 0 ++ tail
      let extractSet : List Bool → Finset (Fin n) := fun car ↦
        (decodeRoundCarrier n m (car.take (roundCarrierLen n m))).1
      let extractCounts : List Bool → Fin m → ℕ := fun car ↦
        let tail := car.drop (roundCarrierLen n m)
        let fromMWU := tail.headD false
        let zSum := decodeNatVec m bs.tB (tail.drop 1)
        let z : Fin m → ℝ :=
          if fromMWU then fun j ↦ (zSum j : ℝ) / (T : ℝ)
          else fun j ↦ if j.val < m - k then 1 else 0
        let y' : Fin m → ℝ := fun j ↦ 1 - z j / (1 + ε₁)
        discretizeCounts D_r r_b y'
      let extractBest : List Bool → List Bool × ℕ := fun car ↦
        let dec := decodeRoundCarrier n m (car.take (roundCarrierLen n m))
        (dec.2.1, dec.2.2)
      let updateBest : List Bool → List Bool → ℕ → List Bool := fun car mask cov ↦
        let base := car.take (roundCarrierLen n m)
        let tail := car.drop (roundCarrierLen n m)
        encodeFinset (decodeRoundCarrier n m base).1 ++ mask ++
          encodeNat (Nat.clog 2 (n + 1) + 1) cov ++ tail
      let batchR := roundingBatchSteps n m r_b G_r D_r carLen hD_r
        extractSet extractCounts extractBest updateBest
      let rRound := repeatSteps batchR B_r
      let rPrepBcast := localComputeRound m fun v mem ↦
        let dec := decodeRoundCarrier n m (mem.take (roundCarrierLen n m))
        if v.val = 0 then encodeFinset dec.1 ++ dec.2.1 else encodeFinset dec.1
      let rBcast := carryStateSteps n (broadcastTreeSteps m)
      let rPrune := pruneMaskedSteps n m k
      have hng : ¬ (k : ℝ) ≤ 10 / fixedEps c_k ε := not_le.mpr hgreed
      have hsteps_eq :
          steps = rFreq ++ [rToLP] ++ rLP ++ [rToRound] ++ rRound ++ [rPrepBcast] ++ rBcast ++
            rPrune := by
        simp only [steps, fixedUniverseSteps, hn0, hng, ↓reduceIte]
        rfl
      -- Stage 1: computeFreqSteps
      obtain ⟨hrun_f, hbw_f_raw⟩ := computeFreqSteps_spec hm0 S
      have hbw_f : WithinStrictBandwidth B rFreq (fun u ↦ encodeFinset (S u)) :=
        withinStrictBandwidth_mono hB_freq hbw_f_raw
      let memF : Fin m → List Bool := fun u ↦ encodeFinset (S u) ++ encodeNatVec wF (freq S)
      -- Stage 2: rToLP
      have hm_lt_wF : m < 2 ^ wF := by
        have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
        have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ wF :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        omega
      let memLP0 : Fin m → List Bool :=
        fun u ↦ encodeLPCarrier bs lB (S u) (freq S) (lpBestInit n m)
      have hrun_toLP : runSteps [rToLP] memF = PMF.pure memLP0 := by
        rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
        congr 1; funext u
        simp only [memF, memLP0, List.take_left' (length_encodeFinset (S u)),
          List.drop_left' (length_encodeFinset (S u)), decodeFinset_encodeFinset,
          decodeNatVec_encodeNatVec (fun i ↦ lt_of_le_of_lt (freq_le_m S i) hm_lt_wF)]
      have hbw_toLP : WithinStrictBandwidth B [rToLP] memF :=
        withinStrictBandwidth_localComputeRound _ memF
          (fun u ↦ by simp only [memF, List.length_append, length_encodeFinset, length_encodeNatVec]
                      exact hB_freq)
          (fun u ↦ by simp only [length_encodeLPCarrier]; exact hB_lpCar)
      -- Stage 3: rLP (either standard or wide-memory)
      have hlp_exists : ∃ st : LPBestState n m,
          runSteps rLP memLP0 = PMF.pure (fun u ↦ encodeLPCarrier bs lB (S u) (freq S) st) ∧
          WithinStrictBandwidth B rLP memLP0 ∧
          st.bestL ≤ n ∧ (∀ i, st.xSum i ≤ T) ∧ (∀ j, st.zSum j ≤ T) ∧
          lpBestDecode k T st = lpSolverEval S k N ε₁ := by
        cases wide
        · obtain ⟨st, hr, hb, hL, hx, hz, hd⟩ :=
            lpSolverProtocol_runSteps hm0 S hcov hN hn hmN hk_le hε₁_pos hε₁_le hε₁_inv
          exact ⟨st, hr, withinStrictBandwidth_mono hB_lp hb, hL, hx, hz, hd⟩
        · obtain ⟨st, hr, hb, hL, hx, hz, hd⟩ :=
            lpSolverWideProtocol_runSteps hm0 S hcov hN hn hmN hk_le hε₁_pos hε₁_le hε₁_inv
          exact ⟨st, hr, withinStrictBandwidth_mono hB_lp hb, hL, hx, hz, hd⟩
      obtain ⟨st, hrun_lp, hbw_lp, hst_L, hst_x, hst_z, hst_dec⟩ := hlp_exists
      let memLP1 : Fin m → List Bool := fun u ↦ encodeLPCarrier bs lB (S u) (freq S) st
      -- Bit-width bounds for decoding memLP1
      have hf_lt : ∀ i, freq S i < 2 ^ bs.fB := fun i ↦ by
        have h1 : freq S i ≤ m := freq_le_m S i
        have h2 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
        have h3 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ bs.fB :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        omega
      have hl_lt : st.bestL < 2 ^ lB := by
        have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
        have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ lB :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        omega
      have ht_lt : ∀ a ≤ T, a < 2 ^ bs.tB := fun a ha ↦ by
        have h1 : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog (by decide) (T + 1)
        have h2 : 2 ^ Nat.clog 2 (T + 1) ≤ 2 ^ bs.tB :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        omega
      -- LP solution properties + rescaling
      let x : Fin n → ℝ := (lpSolverEval S k N ε₁).1
      let z : Fin m → ℝ := (lpSolverEval S k N ε₁).2
      obtain ⟨hbox_xz, hsum_x, hsum_z, happrox_pi1⟩ :=
        lpSolverEval_spec S hcov hN hn hmN hk_le hε₁_pos hε₁_le hε₁_inv
      have hsum_x' : (1 - ε₁) * (optCoverage S k : ℝ) ≤ ∑ i : Fin n, x i := hsum_x
      have happrox_pi1' : ApproxPi1 S k ε₁ x z := happrox_pi1
      let x' : Fin n → ℝ := fun i ↦ x i / (1 + ε₁)
      let y' : Fin m → ℝ := fun j ↦ 1 - z j / (1 + ε₁)
      obtain ⟨hbox', hobj', hsumy', hcov'⟩ :=
        lp_rescale S hcov hk_le hε₁_pos.le happrox_pi1' hsum_x'
      have hbox_xy : InUnitBox x' y' := hbox'
      have hobj_xy : (1 - 4 * ε₁) * (optCoverage S k : ℝ) ≤ ∑ i : Fin n, x' i := hobj'
      have hsumy_xy : ∑ j : Fin m, y' j ≤ (k : ℝ) + 2 * ε₁ * (m : ℝ) := hsumy'
      have hcov_xy : ∀ i : Fin n, x' i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y' j := hcov'
      let L' : ℝ := ∑ i : Fin n, x' i
      obtain ⟨hr_pos, hsumy_rb, hopt_pos, hL'_ge_opt, hL'_ge_half, hL'_pos, hrb_le_gamma,
          hopt_rb_le⟩ :=
        fixed_lp_rescale_bounds hm hn_pos hk_pos hc_pos hc_le hk_omega hε_pos hε_le
          hgreed S hcov hbox_xy hobj_xy hsumy_xy
      -- Stage 4: rToRound and B_r batches of roundingBatchSteps
      let tail0 : List Bool := st.fromMWU :: encodeNatVec bs.tB st.zSum
      let tailPad : List Bool := List.replicate (1 + m * bs.tB) false
      have htail0_len : tail0.length = 1 + m * bs.tB := by
        simp [tail0, length_encodeNatVec]; omega
      let memR : Finset (Fin m) → Fin m → List Bool := fun curI v ↦
        if v.val = 0 then encodeRoundCarrier (S v) curI (coverage S curI) ++ tail0
        else encodeRoundCarrier (S v) (∅ : Finset (Fin m)) 0 ++ tailPad
      have hrun_toRound : runSteps [rToRound] memLP1 = PMF.pure (memR ∅) := by
        rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
        congr 1; funext v
        dsimp only [memLP1, memR]
        rw [decodeLPCarrier_encodeLPCarrier hf_lt hl_lt (fun i ↦ ht_lt _ (hst_x i))
          (fun j ↦ ht_lt _ (hst_z j))]
        split_ifs <;> simp [coverage_empty, tail0, tailPad]
      have hbw_toRound : WithinStrictBandwidth B [rToRound] memLP1 :=
        withinStrictBandwidth_localComputeRound _ memLP1
          (fun u ↦ by simp only [memLP1, length_encodeLPCarrier]; exact hB_lpCar)
          (fun v ↦ by
            simp only [memLP1, decodeLPCarrier_encodeLPCarrier hf_lt hl_lt
              (fun i ↦ ht_lt _ (hst_x i)) (fun j ↦ ht_lt _ (hst_z j))]
            split_ifs
            · simp only [List.length_append, length_encodeRoundCarrier, List.length_cons,
                length_encodeNatVec]
              unfold carLen at hB_carLen; omega
            · simp only [List.length_append, length_encodeRoundCarrier, List.length_replicate]
              unfold carLen at hB_carLen; omega)
      -- Verify extractCounts on memR curI ⟨0, hm0⟩ produces discretizeCounts D_r r_b y'
      let counts := discretizeCounts D_r r_b y'
      have hextract_counts : ∀ curI : Finset (Fin m),
          extractCounts (memR curI ⟨0, hm0⟩) = counts := by
        intro curI
        dsimp only [extractCounts, memR, tail0]
        simp only [↓reduceIte, List.drop_left' (length_encodeRoundCarrier _ _ _), List.headD_cons,
          List.drop_succ_cons, List.drop_zero,
          decodeNatVec_encodeNatVec (fun j ↦ ht_lt _ (hst_z j))]
        have hz_eq : (if st.fromMWU = true then fun j ↦ (st.zSum j : ℝ) / (T : ℝ)
            else fun j : Fin m ↦ if j.val < m - k then (1 : ℝ) else 0) = z := by
          have h2 := congrArg Prod.snd hst_dec
          cases hfw : st.fromMWU
          · rw [lpBestDecode_of_false k T st hfw] at h2; simpa [z, hfw] using h2
          · rw [lpBestDecode_of_true k T st hfw] at h2; simpa [z, hfw] using h2
        simp only [hz_eq, counts, y']
      let batchDist : PMF (Fin G_r → Fin r_b → Fin D_r) :=
        pi (fun _ : Fin G_r ↦ pi (fun _ : Fin r_b ↦ uniformOfFintype (Fin D_r)))
      let IsOf : (Fin G_r → Fin r_b → Fin D_r) → Fin G_r → Finset (Fin m) := fun draw g ↦
        selectedSets (fun t ↦ discreteDraw D_r counts (draw g t))
      let foldBatches : ∀ b : ℕ, (Fin b → Fin G_r → Fin r_b → Fin D_r) → Finset (Fin m) :=
        fun b draws ↦ (List.finRange b).foldl (fun acc j ↦ bestSetsUpdate S acc (IsOf (draws j))) ∅
      have hfold_spec : ∀ b (draws : Fin b → Fin G_r → Fin r_b → Fin D_r),
          (foldBatches b draws).card ≤ r_b ∧
          ∀ j : Fin b, ∀ g : Fin G_r,
            coverage S (IsOf (draws j) g) ≤ coverage S (foldBatches b draws) := by
        intro b draws
        have haux : ∀ (l : List (Fin b)) (acc : Finset (Fin m)), acc.card ≤ r_b →
            let res := l.foldl (fun a j ↦ bestSetsUpdate S a (IsOf (draws j))) acc
            res.card ≤ r_b ∧ coverage S acc ≤ coverage S res ∧
              ∀ j ∈ l, ∀ g : Fin G_r, coverage S (IsOf (draws j) g) ≤ coverage S res := by
          intro l
          induction l with
          | nil => intro acc hacc; exact ⟨hacc, le_rfl, fun _ h ↦ by simp at h⟩
          | cons j rest ih =>
            intro acc hacc
            simp only [List.foldl_cons]
            obtain ⟨h1, h2, h3⟩ := bestSetsUpdate_spec S hacc
              (fun g ↦ card_selectedSets_le (fun t ↦ discreteDraw D_r counts (draws j g t)))
            obtain ⟨r1, r2, r3⟩ := ih _ h1
            refine ⟨r1, h2.trans r2, fun j' hj' g ↦ ?_⟩
            rcases List.mem_cons.mp hj' with rfl | hmem
            · exact (h3 g).trans r2
            · exact r3 j' hmem g
        obtain ⟨h1, _, h3⟩ := haux (List.finRange b) ∅ (by simp)
        exact ⟨h1, fun j g ↦ h3 j (List.mem_finRange j) g⟩
      have hrun_batches : ∀ b : ℕ,
          runSteps (repeatSteps batchR b) (memR ∅) =
            (pi (fun _ : Fin b ↦ batchDist)).map (fun draws ↦ memR (foldBatches b draws)) ∧
          WithinStrictBandwidth B (repeatSteps batchR b) (memR ∅) := by
        intro b
        induction b with
        | zero =>
          have h0 : memR (foldBatches 0 Fin.elim0) = memR ∅ := by
            simp [foldBatches]
          have hpi0 : pi (fun _ : Fin 0 ↦ batchDist) = PMF.pure Fin.elim0 := by
            ext f; rw [pi_apply, PMF.pure_apply]
            have hf : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
            subst hf; simp
          refine ⟨?_, ?_⟩
          · rw [show repeatSteps batchR 0 = [] from rfl, runSteps_nil, hpi0]
            simp only [PMF.map, PMF.pure_bind, Function.comp_apply, h0]
          · rw [show repeatSteps batchR 0 = [] from rfl]
            intro v
            dsimp only [memR]
            split_ifs <;> simp only [List.length_append, length_encodeRoundCarrier, htail0_len,
              List.length_replicate, tailPad] <;> (unfold carLen at hB_carLen; omega)
        | succ b ih =>
          obtain ⟨ih_run, ih_bw⟩ := ih
          have hone : ∀ curI : Finset (Fin m),
              runSteps batchR (memR curI) =
                batchDist.map (fun draw ↦ memR (bestSetsUpdate S curI (IsOf draw))) ∧
              WithinStrictBandwidth B batchR (memR curI) := by
            intro curI
            have hlen : ∀ u, (memR curI u).length = carLen := fun u ↦ by
              dsimp only [memR]
              split_ifs <;> simp only [List.length_append, length_encodeRoundCarrier, htail0_len,
                List.length_replicate, tailPad, carLen] <;> omega
            have hset : ∀ u, extractSet (memR curI u) = S u := fun u ↦ by
              dsimp only [extractSet, memR]
              split_ifs
              · rw [List.take_left' (length_encodeRoundCarrier _ _ _),
                  decodeRoundCarrier_encodeRoundCarrier (coverage_le_n S curI)]
              · rw [List.take_left' (length_encodeRoundCarrier _ _ _),
                  decodeRoundCarrier_encodeRoundCarrier (Nat.zero_le n)]
            have hbest : extractBest (memR curI ⟨0, hm0⟩) =
                (encodeFinset curI, coverage S curI) := by
              dsimp only [extractBest, memR]
              simp only [↓reduceIte, List.take_left' (length_encodeRoundCarrier _ _ _),
                decodeRoundCarrier_encodeRoundCarrier (coverage_le_n S curI)]
            have hupd : ∀ mask cov, mask.length = m → cov ≤ n →
                (updateBest (memR curI ⟨0, hm0⟩) mask cov).length = carLen := by
              intro mask cov hml _
              dsimp only [updateBest, memR]
              simp only [↓reduceIte, List.length_append, length_encodeFinset, hml, length_encodeNat]
              rw [List.drop_left' (length_encodeRoundCarrier _ _ _), htail0_len]
              dsimp only [carLen]
              rw [roundCarrierLen_eq]
              omega
            obtain ⟨hr1, hb1⟩ := roundingBatchSteps_spec hm0 hD_r S
              extractSet extractCounts extractBest updateBest
              (memR curI) curI hlen hset hbest hupd
            refine ⟨?_, withinStrictBandwidth_mono hB_round hb1⟩
            rw [hr1]
            congr 1; funext draw v
            by_cases hv : v.val = 0
            · have hv0 : v = ⟨0, hm0⟩ := Fin.ext hv
              subst hv0
              simp only [↓reduceIte, hextract_counts curI]
              dsimp only [memR, updateBest]
              simp only [↓reduceIte, List.take_left' (length_encodeRoundCarrier _ _ _),
                List.drop_left' (length_encodeRoundCarrier _ _ _),
                decodeRoundCarrier_encodeRoundCarrier (coverage_le_n S curI)]
              rfl
            · simp [memR, hv]
          change runSteps (repeatSteps batchR b ++ batchR) (memR ∅) = _ ∧
            WithinStrictBandwidth B (repeatSteps batchR b ++ batchR) (memR ∅)
          refine ⟨?_, ?_⟩
          · rw [runSteps_append, ih_run, PMF.bind_map]
            have hfn : (fun draws ↦ runSteps batchR (memR (foldBatches b draws))) =
                fun draws ↦ batchDist.map (fun draw ↦
                  memR (bestSetsUpdate S (foldBatches b draws) (IsOf draw))) :=
              funext fun draws ↦ (hone (foldBatches b draws)).1
            change (pi (fun _ : Fin b ↦ batchDist)).bind
              (fun draws ↦ runSteps batchR (memR (foldBatches b draws))) = _
            rw [hfn]
            let e : (Fin b → Fin G_r → Fin r_b → Fin D_r) × (Fin G_r → Fin r_b → Fin D_r) ≃
                (Fin (b + 1) → Fin G_r → Fin r_b → Fin D_r) :=
              { toFun := fun p ↦ Fin.snoc p.1 p.2
                invFun := fun f ↦ (Fin.init f, f (Fin.last b))
                left_inv := fun ⟨a, x⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last]
                right_inv := fun f ↦ Fin.snoc_init_self f }
            have hpi_snoc :
                (pi (fun _ : Fin b ↦ batchDist)).bind (fun draws ↦
                  batchDist.map (fun draw ↦ Fin.snoc draws draw)) =
                pi (fun _ : Fin (b + 1) ↦ batchDist) := by
              ext f
              have h1 : ((pi (fun _ : Fin b ↦ batchDist)).bind (fun draws ↦
                  batchDist.map (fun draw ↦ (draws, draw)))).map e f =
                  pi (fun _ : Fin (b + 1) ↦ batchDist) f := by
                rw [map_equiv_apply, bind_map_prodMk_apply]
                have h1' : (pi (fun _ : Fin b ↦ batchDist)) (e.symm f).1 =
                    ∏ i : Fin b, batchDist (f i.castSucc) := by rw [pi_apply]; rfl
                have h2' : (pi (fun _ : Fin (b + 1) ↦ batchDist)) f =
                    (∏ i : Fin b, batchDist (f i.castSucc)) * batchDist (f (Fin.last b)) := by
                  rw [pi_apply, Fin.prod_univ_castSucc]
                rw [h1', h2']; rfl
              simpa [PMF.map_bind, PMF.map_comp, Function.comp_def, e] using h1
            have hfold_snoc : ∀ (draws : Fin b → Fin G_r → Fin r_b → Fin D_r)
                (draw : Fin G_r → Fin r_b → Fin D_r),
                foldBatches (b + 1) (Fin.snoc draws draw) =
                  bestSetsUpdate S (foldBatches b draws) (IsOf draw) := by
              intro draws draw
              unfold foldBatches
              have hrange : List.finRange (b + 1) =
                  (List.finRange b).map Fin.castSucc ++ [Fin.last b] := by
                apply List.ext_getElem
                · simp
                · intro i hi _
                  by_cases hib : i < b
                  · rw [List.getElem_append_left (by simp; omega)]; simp [Fin.castSucc]
                  · have hi_eq : i = b := by simp at hi; omega
                    rw [List.getElem_append_right (by simp; omega)]; simp [hi_eq, Fin.last]
              rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
              simp [Fin.snoc_castSucc, Fin.snoc_last]
            rw [← hpi_snoc, PMF.map_bind]
            congr 1; funext draws
            rw [PMF.map_comp]
            congr 1; funext draw
            simp [Function.comp_apply, hfold_snoc]
          · refine withinStrictBandwidth_append ih_bw fun m' hm' ↦ ?_
            rw [ih_run, PMF.mem_support_map_iff] at hm'
            obtain ⟨draws, _, rfl⟩ := hm'
            exact (hone (foldBatches b draws)).2
      obtain ⟨hrun_round, hbw_round⟩ := hrun_batches B_r
      -- Stage 5 + 6: rPrepBcast ++ rBcast ++ rPrune for any curI
      have htail_prune : ∀ curI : Finset (Fin m),
          ∃ A : Finset (Fin m),
            runSteps ([rPrepBcast] ++ rBcast ++ rPrune) (memR curI) =
              PMF.pure (fun v ↦ if v.val = 0 then encodeFinset A
                else encodeFinset (∅ : Finset (Fin m))) ∧
            WithinStrictBandwidth B ([rPrepBcast] ++ rBcast ++ rPrune) (memR curI) ∧
            A ⊆ curI ∧ A.card ≤ k ∧
            ((curI.card : ℝ) ≤ (1 + ε / 4) * (k : ℝ) →
              (1 - ε / 4) * (coverage S curI : ℝ) ≤ (coverage S A : ℝ)) := by
        intro curI
        let scrP : Fin m → List Bool := fun v ↦ if v.val = 0 then encodeFinset curI else []
        let memP1 : Fin m → List Bool := fun v ↦ encodeFinset (S v) ++ scrP v
        let memP2 : Fin m → List Bool := fun v ↦ encodeFinset (S v) ++ encodeFinset curI
        have hrun_p1 : runSteps [rPrepBcast] (memR curI) = PMF.pure memP1 := by
          rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
          congr 1; funext v
          dsimp only [memR, memP1, scrP]
          by_cases hv : v.val = 0
          · simp only [hv, ↓reduceIte, List.take_left' (length_encodeRoundCarrier _ _ _),
              decodeRoundCarrier_encodeRoundCarrier (coverage_le_n S curI)]
          · simp only [hv, ↓reduceIte, List.take_left' (length_encodeRoundCarrier _ _ _),
              decodeRoundCarrier_encodeRoundCarrier (Nat.zero_le n), List.append_nil]
        have hbw_p1 : WithinStrictBandwidth B [rPrepBcast] (memR curI) :=
          withinStrictBandwidth_localComputeRound _ (memR curI)
            (fun v ↦ by
              dsimp only [memR]
              split_ifs <;> simp only [List.length_append, length_encodeRoundCarrier, htail0_len,
                List.length_replicate, tailPad] <;> (unfold carLen at hB_carLen; omega))
            (fun v ↦ by
              dsimp only [memR]
              by_cases hv : v.val = 0
              · simp only [hv, ↓reduceIte, List.take_left' (length_encodeRoundCarrier _ _ _),
                  decodeRoundCarrier_encodeRoundCarrier (coverage_le_n S curI),
                  List.length_append, length_encodeFinset]
                exact hB_ge_nm
              · simp only [hv, ↓reduceIte, List.take_left' (length_encodeRoundCarrier _ _ _),
                  decodeRoundCarrier_encodeRoundCarrier (Nat.zero_le n), length_encodeFinset]
                omega)
        obtain ⟨hb_run, hb_bw⟩ := broadcastTreeSteps_spec (B := m) hm0 (encodeFinset curI) scrP
          (by simp [scrP]) (fun u ↦ by dsimp only [scrP]; split_ifs <;> simp)
        have hrun_p2 : runSteps rBcast memP1 = PMF.pure memP2 := by
          rw [runSteps_carryStateSteps _ (fun u ↦ encodeFinset (S u)) scrP
            (fun u ↦ length_encodeFinset _), hb_run]
          simp [PMF.map, PMF.pure_bind, Function.comp_apply, memP2]
        have hbw_p2 : WithinStrictBandwidth B rBcast memP1 :=
          withinStrictBandwidth_mono hB_ge_nm
            (withinStrictBandwidth_carryStateSteps _ (fun u ↦ encodeFinset (S u)) scrP
              (fun u ↦ length_encodeFinset _) hb_bw)
        obtain ⟨A, hpr_run, hpr_bw, hAsub, hAcard, hAcov⟩ := pruneMaskedSteps_spec (k :=
          k) hm0 S curI
        refine ⟨A, ?_, ?_, hAsub, hAcard, fun hle ↦ hAcov (by positivity) hle⟩
        · rw [runSteps_append, runSteps_append, hrun_p1, PMF.pure_bind, hrun_p2, PMF.pure_bind,
            hpr_run]
        · refine withinStrictBandwidth_append (withinStrictBandwidth_append hbw_p1 ?_) ?_
          · intro m1 hm1; have := hsupp (hrun_p1 ▸ hm1); subst this; exact hbw_p2
          · intro m2 hm2
            rw [runSteps_append, hrun_p1, PMF.pure_bind, hrun_p2] at hm2
            have := hsupp hm2; subst this
            exact withinStrictBandwidth_mono hB_prune hpr_bw
      choose pruneOf hprune_run hprune_bw hprune_sub hprune_card hprune_cov using htail_prune
      -- Assemble entire execution and bandwidth
      let phiOut : (Fin B_r → Fin G_r → Fin r_b → Fin D_r) → Fin m → List Bool := fun draws v ↦
        if v.val = 0 then encodeFinset (pruneOf (foldBatches B_r draws))
        else encodeFinset (∅ : Finset (Fin m))
      have hrun_full : dist = (pi (fun _ : Fin B_r ↦ batchDist)).map phiOut := by
        dsimp only [dist]
        have hassoc : steps =
            ((rFreq ++ [rToLP] ++ rLP ++ [rToRound]) ++ rRound) ++
              ([rPrepBcast] ++ rBcast ++ rPrune) := by
          rw [hsteps_eq]; simp only [List.append_assoc]
        have hpre : runSteps (rFreq ++ [rToLP] ++ rLP ++ [rToRound]) (fun u ↦ encodeFinset (S u)) =
            PMF.pure (memR ∅) := by
          rw [runSteps_append, runSteps_append, runSteps_append, hrun_f, PMF.pure_bind,
            hrun_toLP, PMF.pure_bind, hrun_lp, PMF.pure_bind, hrun_toRound]
        rw [hassoc, runSteps_append, runSteps_append, hpre, PMF.pure_bind, hrun_round, PMF.bind_map]
        have hfn : (fun draws ↦ runSteps ([rPrepBcast] ++ rBcast ++ rPrune)
            (memR (foldBatches B_r draws))) = fun draws ↦ PMF.pure (phiOut draws) :=
          funext fun draws ↦ hprune_run (foldBatches B_r draws)
        change (pi (fun _ : Fin B_r ↦ batchDist)).bind
          (fun draws ↦ runSteps ([rPrepBcast] ++ rBcast ++ rPrune)
            (memR (foldBatches B_r draws))) = _
        rw [hfn]
        rfl
      have hbw_full : WithinStrictBandwidth B steps (fun u ↦ encodeFinset (S u)) := by
        have hassoc : steps =
            ((rFreq ++ [rToLP] ++ rLP ++ [rToRound]) ++ rRound) ++
              ([rPrepBcast] ++ rBcast ++ rPrune) := by
          rw [hsteps_eq]; simp only [List.append_assoc]
        have hpre_run : runSteps (rFreq ++ [rToLP] ++ rLP ++ [rToRound])
            (fun u ↦ encodeFinset (S u)) = PMF.pure (memR ∅) := by
          rw [runSteps_append, runSteps_append, runSteps_append, hrun_f, PMF.pure_bind,
            hrun_toLP, PMF.pure_bind, hrun_lp, PMF.pure_bind, hrun_toRound]
        have hpre_bw : WithinStrictBandwidth B (rFreq ++ [rToLP] ++ rLP ++ [rToRound])
            (fun u ↦ encodeFinset (S u)) := by
          refine withinStrictBandwidth_append (withinStrictBandwidth_append
            (withinStrictBandwidth_append hbw_f ?_) ?_) ?_
          · intro m1 hm1; have := hsupp (hrun_f ▸ hm1); subst this; exact hbw_toLP
          · intro m2 hm2
            rw [runSteps_append, hrun_f, PMF.pure_bind, hrun_toLP] at hm2
            have := hsupp hm2; subst this; exact hbw_lp
          · intro m3 hm3
            rw [runSteps_append, runSteps_append, hrun_f, PMF.pure_bind, hrun_toLP, PMF.pure_bind,
              hrun_lp] at hm3
            have := hsupp hm3; subst this; exact hbw_toRound
        rw [hassoc]
        refine withinStrictBandwidth_append (withinStrictBandwidth_append hpre_bw ?_) ?_
        · intro m4 hm4; have := hsupp (hpre_run ▸ hm4); subst this; exact hbw_round
        · intro m5 hm5
          rw [runSteps_append, hpre_run, PMF.pure_bind, hrun_round, PMF.mem_support_map_iff] at hm5
          obtain ⟨draws, _, rfl⟩ := hm5
          exact hprune_bw (foldBatches B_r draws)
      -- Probability analysis using lem_rounding_hp_prob (C₀ = 4, ε_r = ε / 4)
      obtain ⟨hsum_c, hboxHat, hcovHat, hsumY, hsumX⟩ :=
        discretizeCounts_spec S hr_pos hD_r (le_refl L') hcov_xy hsumy_rb hbox_xy
      let yHat : Fin m → ℝ := fun j ↦ (counts j : ℝ) * (r_b : ℝ) / (D_r : ℝ)
      let LHat : ℝ := L' - (n : ℝ) * (r_b : ℝ) * (m : ℝ) / (D_r : ℝ)
      obtain ⟨hLHat_pos, hoptHat, hthresh_round, hthresh_final, hexp_le⟩ :=
        fixed_rounding_prob_bounds (n := n) (k := k) (d := d) (c_k := c_k) hm0 hε_pos hε_le
          hopt_pos hL'_ge_opt hL'_ge_half hL'_pos hopt_rb_le
      let μHat := roundingTrialPMF yHat r_b (fun j ↦ (hboxHat.2 j).1) hsumY hr_pos
      let eIdx : Fin (B_r * G_r) ≃ Fin B_r × Fin G_r := finProdFinEquiv.symm
      have hmap_trial :
          (pi (fun _ : Fin r_b ↦ uniformOfFintype (Fin D_r))).map
            (fun u t ↦ discreteDraw D_r counts (u t)) = μHat := by
        rw [← pi_map (f := fun (_ : Fin r_b) (x : Fin D_r) ↦ discreteDraw D_r counts x)]
        dsimp only [μHat]
        rw [roundingTrialPMF_eq_pi]
        congr 1; funext _
        exact map_uniform_discreteDraw counts hr_pos hD_r hsum_c
      have hmap_all :
          (pi (fun _ : Fin B_r ↦ batchDist)).map
            (fun draws (idx : Fin (B_r * G_r)) (t : Fin r_b) ↦
              discreteDraw D_r counts (draws (eIdx idx).1 (eIdx idx).2 t)) =
          pi (fun _ : Fin (B_r * G_r) ↦ μHat) := by
        have hflat :
            (pi (fun _ : Fin B_r ↦ pi (fun _ : Fin G_r ↦
              pi (fun _ : Fin r_b ↦ uniformOfFintype (Fin D_r))))).map
              (fun draws (idx : Fin (B_r * G_r)) ↦ draws (eIdx idx).1 (eIdx idx).2) =
            pi (fun _ : Fin (B_r * G_r) ↦ pi (fun _ : Fin r_b ↦ uniformOfFintype (Fin D_r))) := by
          let eF : (Fin B_r → Fin G_r → Fin r_b → Fin D_r) ≃
              (Fin (B_r * G_r) → Fin r_b → Fin D_r) :=
            { toFun := fun f idx ↦ f (eIdx idx).1 (eIdx idx).2
              invFun := fun g b g' ↦ g (eIdx.symm (b, g'))
              left_inv := fun f ↦ by funext b g'; simp
              right_inv := fun g ↦ by funext idx; simp }
          ext u
          change ((pi (fun _ : Fin B_r ↦ pi (fun _ : Fin G_r ↦
            pi (fun _ : Fin r_b ↦ uniformOfFintype (Fin D_r))))).map eF) u = _
          rw [map_equiv_apply, pi_apply, pi_apply]
          simp_rw [pi_apply]
          rw [← Fintype.prod_prod_type']
          exact Fintype.prod_equiv eIdx.symm _ _ (fun p ↦ by simp [eF])
        have hcomp :
            (pi (fun _ : Fin B_r ↦ batchDist)).map
              (fun draws (idx : Fin (B_r * G_r)) (t : Fin r_b) ↦
                discreteDraw D_r counts (draws (eIdx idx).1 (eIdx idx).2 t)) =
            ((pi (fun _ : Fin B_r ↦ batchDist)).map
              (fun draws (idx : Fin (B_r * G_r)) ↦ draws (eIdx idx).1 (eIdx idx).2)).map
              (fun u idx t ↦ discreteDraw D_r counts (u idx t)) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, hflat,
          ← pi_map (f := fun (_ : Fin (B_r * G_r)) (u : Fin r_b → Fin D_r) (t : Fin r_b) ↦
            discreteDraw D_r counts (u t))]
        simp_rw [hmap_trial]
      refine ⟨hbw_full, ?_, ?_⟩
      · intro mem hmem
        rw [hrun_full, PMF.mem_support_map_iff] at hmem
        obtain ⟨draws, _, rfl⟩ := hmem
        simp only [phiOut, ↓reduceIte, decodeFinset_encodeFinset]
        exact hprune_card (foldBatches B_r draws)
      · let succSet : Set (Fin m → List Bool) :=
          {mem | (1 - Real.exp (-1) - ε) * (optCoverage S k : ℝ) ≤
            (coverage S (decodeFinset m (mem ⟨0, by omega⟩)) : ℝ)}
        let failAll : Set (Fin (B_r * G_r) → Fin r_b → Option (Fin m)) :=
          {Ω | ∀ idx : Fin (B_r * G_r),
            (coverage S (selectedSets (Ω idx)) : ℝ) < (1 - Real.exp (-1) - ε / 8) * LHat}
        let psi : (Fin B_r → Fin G_r → Fin r_b → Fin D_r) →
            Fin (B_r * G_r) → Fin r_b → Option (Fin m) :=
          fun draws idx t ↦ discreteDraw D_r counts (draws (eIdx idx).1 (eIdx idx).2 t)
        have hsub_fail : phiOut ⁻¹' succSetᶜ ⊆ psi ⁻¹' failAll := by
          intro draws hdraws idx
          simp only [Set.mem_preimage, Set.mem_compl_iff, succSet, Set.mem_ofPred_eq, not_le,
            phiOut, ↓reduceIte, decodeFinset_encodeFinset] at hdraws
          have hcard_fb : ((foldBatches B_r draws).card : ℝ) ≤ (1 + ε / 4) * (k : ℝ) := by
            have h1 : ((foldBatches B_r draws).card : ℝ) ≤ (r_b : ℝ) := by
              exact_mod_cast (hfold_spec B_r draws).1
            exact h1.trans hrb_le_gamma
          have hpr := hprune_cov (foldBatches B_r draws) hcard_fb
          have hle_best : (coverage S (selectedSets (psi draws idx)) : ℝ) ≤
              (coverage S (foldBatches B_r draws) : ℝ) := by
            exact_mod_cast (hfold_spec B_r draws).2 (eIdx idx).1 (eIdx idx).2
          have h1e4 : (0 : ℝ) < 1 - ε / 4 := by linarith
          have hcov_fb_lt : (coverage S (foldBatches B_r draws) : ℝ) <
              (1 - Real.exp (-1) - ε / 4) * L' := by
            by_contra hge
            push Not at hge
            have hmul := mul_le_mul_of_nonneg_left hge h1e4.le
            linarith
          linarith
        have hle1 : (dist.toOuterMeasure succSetᶜ).toReal ≤
            ((pi (fun _ : Fin (B_r * G_r) ↦ μHat)).toOuterMeasure failAll).toReal := by
          rw [hrun_full, pmf_toOuterMeasure_map, ← hmap_all, pmf_toOuterMeasure_map]
          exact pmf_toOuterMeasure_toReal_mono _ hsub_fail
        have hle2 := lem_rounding_hp_prob S (B_r * G_r) hr_pos hsumX hcovHat hsumY hboxHat
          hLHat_pos (by norm_num : (0 : ℝ) < 8) (by linarith : 0 < ε / 8)
          (by linarith : ε / 8 ≤ 8) hoptHat
        have hadd := pmf_toOuterMeasure_toReal_add_compl dist succSet
        linarith

/-- Monotonicity of `fixedUniverseRounds` in `N` for `1 ≤ N₁ ≤ N₂`. -/
theorem fixedUniverseRounds_mono_N {m N₁ N₂ d : ℕ} (h1 : 1 ≤ N₁) (h12 : N₁ ≤ N₂)
    {c_k ε : ℝ} (wide : Bool) :
    fixedUniverseRounds m N₁ d c_k ε wide ≤ fixedUniverseRounds m N₂ d c_k ε wide := by
  unfold fixedUniverseRounds
  dsimp only
  have hT := mwuT_mono_N h1 h12 (ε := fixedEps c_k ε)
  have hmul1 : mwuT N₁ (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) ≤
      mwuT N₂ (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) := Nat.mul_le_mul_right _ hT
  have hlp :
      (if wide = true then mwuT N₁ (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) + 2
       else (Nat.ceil (4 / fixedEps c_k ε) + 2) *
         (mwuT N₁ (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) + 2)) ≤
      (if wide = true then mwuT N₂ (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) + 2
       else (Nat.ceil (4 / fixedEps c_k ε) + 2) *
         (mwuT N₂ (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) + 2)) := by
    cases wide
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.mul_le_mul_left _ (by omega)
    · simp only [↓reduceIte]; omega
  exact max_le_max le_rfl (max_le_max le_rfl (by omega))

end Papers.arxiv_2411_11277

end
