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
public import Papers.arxiv_2411_11277.MWU
public import Papers.arxiv_2411_11277.MWUSolver
public import Papers.arxiv_2411_11277.MPCGreedy
public import Papers.arxiv_2411_11277.MainPipeline
import Papers.arxiv_2411_11277.PrefixCoverage
import Papers.arxiv_2411_11277.ParMPC
import Papers.arxiv_2411_11277.MWUMPC
import Papers.arxiv_2411_11277.Rounding
import Papers.arxiv_2411_11277.Subsampling
import Papers.arxiv_2411_11277.MPCCombinators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Deterministic Value Approximation (`main.tex:131`)

This module formalizes the deterministic value-approximation result stated in the introduction of
`arXiv:2411.11277` (`main.tex:131`): when only a numerical approximation to `optCoverage S k` in the
interval `[(1 - ε) * OPT, OPT / (1 - e⁻¹ - ε)]` is required, both randomized stages (universe
subsampling and randomized LP rounding) can be eliminated completely.

The protocol runs purely deterministic MPC rounds (every round has a `Subsingleton` coin type on
every machine):
1. Compress the universe to the active elements `activeUniverse S` via `computeFreqSteps`.
2. Dispatch on `n' = (activeUniverse S).card ≤ n`:
   - If `n' = 0`, output `0`.
   - If `0 < n'` and `k ≤ 10 / ε₁`, run `mpcGreedyProtocol` and output `cov / (1 - e⁻¹)`.
   - If `0 < n'` and `10 / ε₁ < k`, run `lpSolverProtocol` directly on the active universe (without
     subsampling or rounding) and output the fractional LP objective `∑ i, x i`.

## Main definitions

* `detValueApproxRounds`: exact round count `O((1 / (c_k³ ε³)) · log (max n m) · log m)` (which
  equals `O((1 / ε³) · log n · log m)` for constant `c_k` and `m ≤ n`).
* `detValueApproxBandwidth`: strict symmetric per-machine per-round bit bandwidth `Õ(max n m)`.
* `detValueApproxProtocol`: constructive purely deterministic bitstring MPC protocol outputting a
  real value approximation to `optCoverage S k`.

## Main results

* `detValueApproxProtocol_det`: every round of `detValueApproxProtocol` is structurally
  deterministic (`∀ r ∈ proto.steps, ∀ u, Subsingleton (r.Coin u)`).
* `thm_deterministic_value_approx`: deterministic MPC value approximation (`main.tex:131`) lying
  in `[(1 - ε) * optCoverage S k, optCoverage S k / (1 - e⁻¹ - ε)]`.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators
open Cslib.Algorithms.Lean.Submodular

/-! ### Deterministic Value Approximation Protocol Definitions (`main.tex:131`) -/

/-- Inner dispatched round count for `detValueApproxProtocol`. -/
@[expose] noncomputable def detValueApproxInnerRounds (n m : ℕ) (c_k ε : ℝ) : ℕ :=
  let N := max n m
  let ε₁ := fixedEps c_k ε
  let T := mwuT N ε₁
  let greedyR := Nat.floor (10 / ε₁) * (4 * Nat.clog 2 m + 3) + 2
  let lpR := (2 * Nat.clog 2 m + 3) +
    (Nat.ceil (4 / ε₁) + 2) * (T * (3 * Nat.clog 2 m + 4) + 2)
  max 1 (max greedyR lpR)

/-- Total exact round count of `detValueApproxProtocol`:
`O((1 / (c_k³ ε³)) · log (max n m) · log m)`. -/
@[expose] noncomputable def detValueApproxRounds (n m : ℕ) (c_k ε : ℝ) : ℕ :=
  (2 * Nat.clog 2 m + 2) + detValueApproxInnerRounds n m c_k ε

/-- Strict symmetric per-machine per-round bit bandwidth of `detValueApproxProtocol`:
`Õ(max n m)` bits. -/
@[expose] noncomputable def detValueApproxBandwidth (n m : ℕ) (c_k ε : ℝ) : ℕ :=
  let N := max n m
  let ε₁ := fixedEps c_k ε
  let T := mwuT N ε₁
  let wTag := Nat.clog 2 (n + 1) + 1
  let wVal := Nat.clog 2 (n * max T 1 + 1) + 1
  let wF := Nat.clog 2 (m + 1) + 1
  let bInner := max (max (N + N * wF) (lpBatchBandwidth N m N T (lpBatchSize N)))
    (max (mpcGreedyBandwidth N m) (1 + wVal))
  wTag + bInner

/-- Branch-specific deterministic MPC rounds for active universe size `t : Fin (n + 1)`. -/
private noncomputable def detValueBranchRaw (n m k : ℕ) (c_k ε : ℝ) (t : Fin (n + 1)) :
    List (MPCRound m) :=
  let N := max n m
  let ε₁ := fixedEps c_k ε
  let T := mwuT N ε₁
  let wVal := Nat.clog 2 (n * max T 1 + 1) + 1
  let wF := Nat.clog 2 (m + 1) + 1
  if t.val = 0 then
    [localComputeRound m fun _ _ ↦ [false] ++ encodeNat wVal 0]
  else if (k : ℝ) ≤ 10 / ε₁ then
    let rInitG := localComputeRound m fun _ mem ↦
      encodeFinset (decodeFinset t.val mem) ++
        encodeFinset (∅ : Finset (Fin t.val)) ++ encodeFinset (∅ : Finset (Fin m))
    let rOutG := localComputeRound m fun _ mem ↦
      let covSet := decodeFinset t.val ((mem.drop t.val).take t.val)
      [true] ++ encodeNat wVal covSet.card
    [rInitG] ++ (mpcGreedyProtocol t.val m k).steps ++ [rOutG]
  else
    let bs := mwuBits m N T
    let lB := Nat.clog 2 (t.val + 1) + 1
    let rToLP := localComputeRound m fun _ mem ↦
      encodeLPCarrier bs lB (decodeFinset t.val (mem.take t.val))
        (decodeNatVec t.val wF (mem.drop t.val)) (lpBestInit t.val m)
    let rOutLP := localComputeRound m fun _ mem ↦
      let st := (decodeLPCarrier t.val m bs lB mem).2.2
      [false] ++ encodeNat wVal (if st.fromMWU then ∑ i : Fin t.val, st.xSum i else 0)
    computeFreqSteps t.val m ++ [rToLP] ++ (lpSolverProtocol t.val m k N ε₁).steps ++ [rOutLP]

/-- Constructive purely deterministic MPC protocol (`main.tex:131`) computing a real-valued
approximation to `optCoverage S k` in `[(1 - ε) * optCoverage S k, optCoverage S k / (1 - e⁻¹ - ε)]`
in `detValueApproxRounds n m c_k ε = O((1 / (c_k³ ε³)) · log (max n m) · log m)` rounds and
`detValueApproxBandwidth n m c_k ε = Õ(max n m)` strict symmetric bandwidth. -/
noncomputable def detValueApproxProtocol (n m k : ℕ) (c_k ε : ℝ) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ ℝ) :=
  let N := max n m
  let ε₁ := fixedEps c_k ε
  let T := mwuT N ε₁
  let wTag := Nat.clog 2 (n + 1) + 1
  let wF := Nat.clog 2 (m + 1) + 1
  let R := detValueApproxInnerRounds n m c_k ε
  let rAct := localComputeRound m fun _ mem ↦
    let setU := decodeFinset n (mem.take n)
    let freqs := decodeNatVec n wF (mem.drop n)
    let active : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < freqs i)
    let e := active.orderEmbOfFin rfl
    let setU' : Finset (Fin active.card) := Finset.univ.filter (fun idx ↦ e idx ∈ setU)
    encodeNat wTag active.card ++ encodeFinset setU'
  let branchSteps : Fin (n + 1) → List (MPCRound m) :=
    fun t ↦ padSteps R (detValueBranchRaw n m k c_k ε t)
  { init := fun _ setJ ↦ encodeFinset setJ
    steps := computeFreqSteps n m ++ [rAct] ++ dispatchSteps (n + 1) wTag R branchSteps
    output := fun _ mem ↦
      let pay := mem.drop wTag
      if pay.headD false then
        ((decodeNat (pay.drop 1) : ℕ) : ℝ) / (1 - Real.exp (-1))
      else
        ((decodeNat (pay.drop 1) : ℕ) : ℝ) / (T : ℝ) }

/-- Every round of `detValueApproxProtocol` is structurally deterministic (`Subsingleton` coin
type on every machine). -/
theorem detValueApproxProtocol_det (n m k : ℕ) (c_k ε : ℝ) :
    ∀ r ∈ (detValueApproxProtocol n m k c_k ε).steps, ∀ u, Subsingleton (r.Coin u) := by
  intro r hr u
  unfold detValueApproxProtocol at hr
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with (hfreq | rfl) | hdisp
  · exact computeFreqSteps_det n m r hfreq u
  · exact localComputeRound_det _ u
  · refine dispatchSteps_det _ (fun t r' hr' v ↦ padSteps_det _ ?_ r' hr' v) r hdisp u
    intro r0 hr0 w
    unfold detValueBranchRaw at hr0
    dsimp only at hr0
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte, List.mem_singleton] at hr0
      subst hr0
      exact localComputeRound_det _ w
    · by_cases hgr : (k : ℝ) ≤ 10 / fixedEps c_k ε
      · simp only [ht0, ↓reduceIte, hgr, List.mem_append, List.mem_singleton] at hr0
        rcases hr0 with (rfl | hgr') | rfl
        · exact localComputeRound_det _ w
        · exact mpcGreedyProtocol_det t.val m k r0 hgr' w
        · exact localComputeRound_det _ w
      · simp only [ht0, ↓reduceIte, hgr, List.mem_append, List.mem_singleton] at hr0
        rcases hr0 with ((hf | rfl) | hlp) | rfl
        · exact computeFreqSteps_det t.val m r0 hf w
        · exact localComputeRound_det _ w
        · exact lpSolverProtocol_det t.val m k _ _ r0 hlp w
        · exact localComputeRound_det _ w

/-! ### Arithmetic Helper Lemmas for Value Interval Bounds -/

private theorem det_lp_upper_bound {n' m k : ℕ} (hk_le : k ≤ m)
    {c_k ε : ℝ} (hc_pos : 0 < c_k) (hc_le : c_k ≤ 1)
    (hk_omega : c_k * (m : ℝ) ≤ (k : ℝ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hgreed : 10 / fixedEps c_k ε < (k : ℝ))
    (S' : Fin m → Finset (Fin n')) (hcov' : AllCovered S')
    {x : Fin n' → ℝ} {z : Fin m → ℝ}
    (happrox : ApproxPi1 S' k (fixedEps c_k ε) x z)
    (hobj : (1 - fixedEps c_k ε) * (optCoverage S' k : ℝ) ≤ ∑ i : Fin n', x i) :
    ∑ i : Fin n', x i ≤ (optCoverage S' k : ℝ) / (1 - Real.exp (-1) - ε) := by
  let ε₁ := fixedEps c_k ε
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_le : ε₁ ≤ 1 / 4 := min_le_left _ _
  have hε₁_ck : ε₁ ≤ ε * c_k / 16 := min_le_right _ _
  have hε₁_eps : ε₁ ≤ ε / 16 := by nlinarith
  obtain ⟨hbox', _, hsumy', hcov_y'⟩ := lp_rescale S' hcov' hk_le hε₁_pos.le happrox hobj
  let x' : Fin n' → ℝ := fun i ↦ x i / (1 + ε₁)
  let r_b : ℕ := Nat.ceil ((k : ℝ) + 2 * ε₁ * (m : ℝ))
  have hk_gt40 : (40 : ℝ) < (k : ℝ) := by
    have h40 : (40 : ℝ) ≤ 10 / ε₁ := by
      rw [le_div_iff₀ hε₁_pos]; linarith
    linarith
  have hk_pos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    simp [hk0] at hk_gt40
    linarith
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_le_rb : k ≤ r_b := by
    have hleR : (k : ℝ) ≤ (r_b : ℝ) := by
      have hnn : 0 ≤ 2 * ε₁ * (m : ℝ) := by positivity
      exact le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast hleR
  have hrb_pos : 0 < r_b := lt_of_lt_of_le hk_pos hk_le_rb
  have hsumy_rb : ∑ j : Fin m, (1 - z j / (1 + ε₁)) ≤ (r_b : ℝ) :=
    hsumy'.trans (Nat.le_ceil _)
  have hrb_ub : (r_b : ℝ) ≤ (1 + ε / 4) * (k : ℝ) := by
    have hceil_lt : (r_b : ℝ) < (k : ℝ) + 2 * ε₁ * (m : ℝ) + 1 := by
      exact Nat.ceil_lt_add_one (by positivity)
    have h2m : 2 * ε₁ * (m : ℝ) ≤ (ε / 8) * (k : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : 2 * ε₁ * (m : ℝ) ≤ 2 * (ε * c_k / 16) * (m : ℝ) := by nlinarith
      have h2 : 2 * (ε * c_k / 16) * (m : ℝ) = (ε / 8) * (c_k * (m : ℝ)) := by ring
      nlinarith
    have h1_lt : (1 : ℝ) < (ε / 160) * (k : ℝ) := by
      have h10 : 10 < (k : ℝ) * ε₁ := (div_lt_iff₀ hε₁_pos).mp hgreed
      nlinarith
    linarith
  have h1e_pos : (0 : ℝ) < 1 + ε₁ := by linarith
  have hsumx' : ∑ i : Fin n', x' i = (∑ i : Fin n', x i) / (1 + ε₁) := (Finset.sum_div ..).symm
  have hgap := exists_coverage_ge_of_lp S' hrb_pos (le_refl (∑ i : Fin n', x' i))
    hcov_y' hsumy_rb hbox'
  rw [hsumx'] at hgap
  have hopt_mul : (optCoverage S' r_b : ℝ) ≤ (1 + ε / 4) * (optCoverage S' k : ℝ) := by
    have hnat : (k : ℝ) * (optCoverage S' r_b : ℝ) ≤ (r_b : ℝ) * (optCoverage S' k : ℝ) := by
      exact_mod_cast optCoverage_mul_le S' hk_le_rb
    have hopt_nn : (0 : ℝ) ≤ (optCoverage S' k : ℝ) := Nat.cast_nonneg _
    have hstep : (k : ℝ) * (optCoverage S' r_b : ℝ) ≤
        (k : ℝ) * ((1 + ε / 4) * (optCoverage S' k : ℝ)) := by
      calc
        (k : ℝ) * (optCoverage S' r_b : ℝ) ≤ (r_b : ℝ) * (optCoverage S' k : ℝ) := hnat
        _ ≤ ((1 + ε / 4) * (k : ℝ)) * (optCoverage S' k : ℝ) :=
          mul_le_mul_of_nonneg_right hrb_ub hopt_nn
        _ = (k : ℝ) * ((1 + ε / 4) * (optCoverage S' k : ℝ)) := by ring
    exact le_of_mul_le_mul_left hstep hk_posR
  have hexp_pos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt_half : Real.exp (-1) < 1 / 2 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr he1
  set α : ℝ := 1 - Real.exp (-1)
  have hα_gt : 1 / 2 < α := by linarith
  have hα_lt : α < 1 := by linarith
  have hα_pos : 0 < α := by linarith
  have hαε_pos : 0 < α - ε := by linarith
  have hval_le : α * (∑ i : Fin n', x i) ≤
      (1 + ε₁) * (1 + ε / 4) * (optCoverage S' k : ℝ) := by
    have h1 : α * ((∑ i : Fin n', x i) / (1 + ε₁)) ≤ (1 + ε / 4) * (optCoverage S' k : ℝ) :=
      hgap.trans hopt_mul
    have h2 := mul_le_mul_of_nonneg_right h1 h1e_pos.le
    have h3 : α * ((∑ i : Fin n', x i) / (1 + ε₁)) * (1 + ε₁) = α * ∑ i : Fin n', x i := by
      field_simp [h1e_pos.ne']
    nlinarith
  have hprod_le : (1 + ε₁) * (1 + ε / 4) * (α - ε) ≤ α := by
    have hfac : (1 + ε₁) * (1 + ε / 4) ≤ 1 + ε / 2 := by nlinarith
    have hstep : (1 + ε₁) * (1 + ε / 4) * (α - ε) ≤ (1 + ε / 2) * (α - ε) :=
      mul_le_mul_of_nonneg_right hfac hαε_pos.le
    nlinarith
  have hopt_nn : (0 : ℝ) ≤ (optCoverage S' k : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hαε_pos]
  have hmul : α * ((∑ i : Fin n', x i) * (α - ε)) ≤ α * (optCoverage S' k : ℝ) := by
    calc
      α * ((∑ i : Fin n', x i) * (α - ε))
          = (α * (∑ i : Fin n', x i)) * (α - ε) := by ring
      _ ≤ ((1 + ε₁) * (1 + ε / 4) * (optCoverage S' k : ℝ)) * (α - ε) :=
          mul_le_mul_of_nonneg_right hval_le hαε_pos.le
      _ = ((1 + ε₁) * (1 + ε / 4) * (α - ε)) * (optCoverage S' k : ℝ) := by ring
      _ ≤ α * (optCoverage S' k : ℝ) := mul_le_mul_of_nonneg_right hprod_le hopt_nn
  exact le_of_mul_le_mul_left hmul hα_pos

/-! ### Main Deterministic Value Approximation Theorem (`main.tex:131`) -/

/-- Deterministic MPC Value Approximation (`main.tex:131`):
under `k ≥ c_k * m`, `2 ≤ m`, `k ≤ m`, `0 < c_k ≤ 1`, `0 < ε ≤ 1 / 4`, the purely deterministic
protocol `detValueApproxProtocol n m k c_k ε` runs in
`detValueApproxRounds n m c_k ε = O((1 / (c_k³ ε³)) · log (max n m) · log m)` rounds with strict
symmetric per-machine per-round bandwidth `detValueApproxBandwidth n m c_k ε = Õ(max n m)` bits
and deterministically outputs `val : ℝ` on every machine satisfying
`(1 - ε) * optCoverage S k ≤ val ≤ optCoverage S k / (1 - e⁻¹ - ε)`. -/
theorem thm_deterministic_value_approx {n m k : ℕ} (hm : 2 ≤ m) (hk_le : k ≤ m)
    {c_k ε : ℝ} (hc_pos : 0 < c_k) (hc_le : c_k ≤ 1)
    (hk_omega : c_k * (m : ℝ) ≤ (k : ℝ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (S : Fin m → Finset (Fin n)) :
    let proto := detValueApproxProtocol n m k c_k ε
    (∀ r ∈ proto.steps, ∀ u, Subsingleton (r.Coin u)) ∧
    proto.rounds = detValueApproxRounds n m c_k ε ∧
    proto.WithinStrictBandwidth (detValueApproxBandwidth n m c_k ε) S ∧
    ∃ val : ℝ,
      proto.run S = PMF.pure (fun _ ↦ val) ∧
      (1 - ε) * (optCoverage S k : ℝ) ≤ val ∧
      val ≤ (optCoverage S k : ℝ) / (1 - Real.exp (-1) - ε) := by
  intro proto
  let N := max n m
  let ε₁ := fixedEps c_k ε
  let T := mwuT N ε₁
  let wTag := Nat.clog 2 (n + 1) + 1
  let wVal := Nat.clog 2 (n * max T 1 + 1) + 1
  let wF := Nat.clog 2 (m + 1) + 1
  let R := detValueApproxInnerRounds n m c_k ε
  let bInner := max (max (N + N * wF) (lpBatchBandwidth N m N T (lpBatchSize N)))
    (max (mpcGreedyBandwidth N m) (1 + wVal))
  let B := detValueApproxBandwidth n m c_k ε
  have hm0 : 0 < m := by omega
  have hN2 : 2 ≤ N := le_trans hm (le_max_right n m)
  have hmN : m ≤ N := le_max_right n m
  have hnN : n ≤ N := le_max_left n m
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_le : ε₁ ≤ 1 / 4 := min_le_left _ _
  have hε₁_eps : ε₁ ≤ ε := by
    have h1 : ε₁ ≤ ε * c_k / 16 := min_le_right _ _
    nlinarith
  have hT_pos : 0 < T := mwuT_pos hN2 hε₁_pos
  have hmaxT : max T 1 = T := max_eq_left hT_pos
  have hwTag_lt : ∀ x ≤ n, x < 2 ^ wTag := fun x hx ↦ by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ wTag :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hwVal_lt : ∀ x ≤ n * T, x < 2 ^ wVal := fun x hx ↦ by
    have h1 : n * max T 1 + 1 ≤ 2 ^ Nat.clog 2 (n * max T 1 + 1) :=
      Nat.le_pow_clog (by decide) (n * max T 1 + 1)
    have h2 : 2 ^ Nat.clog 2 (n * max T 1 + 1) ≤ 2 ^ wVal :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have h3 : n * T = n * max T 1 := by rw [hmaxT]
    omega
  have hwF_lt : ∀ x ≤ m, x < 2 ^ wF := fun x hx ↦ by
    have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
    have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ wF :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hB_eq : B = wTag + bInner := rfl
  have hB_freq : n + n * wF ≤ B := by
    have h1 : n + n * wF ≤ N + N * wF := Nat.add_le_add hnN (Nat.mul_le_mul_right wF hnN)
    have h2 : N + N * wF ≤ bInner := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hB_tag_n : wTag + n ≤ B := by
    have h1 : n ≤ N + N * wF := le_trans hnN (Nat.le_add_right N (N * wF))
    have h2 : N + N * wF ≤ bInner := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hbranch_len : ∀ t : Fin (n + 1), (detValueBranchRaw n m k c_k ε t).length ≤ R := by
    intro t
    unfold detValueBranchRaw R detValueApproxInnerRounds
    dsimp only
    by_cases ht0 : t.val = 0
    · simp only [ht0, ↓reduceIte, List.length_singleton]
      exact le_max_left 1 _
    · by_cases hgr : (k : ℝ) ≤ 10 / fixedEps c_k ε
      · simp only [ht0, ↓reduceIte, hgr, List.length_append, List.length_singleton]
        have hk_le_fl : k ≤ Nat.floor (10 / fixedEps c_k ε) := Nat.le_floor hgr
        have hgr_len : (mpcGreedyProtocol t.val m k).steps.length = k * (4 * Nat.clog 2 m + 3) :=
          (mpcGreedyProtocol_spec hm0 (fun _ : Fin m ↦ (∅ : Finset (Fin t.val)))).1
        rw [hgr_len]
        have hmul : k * (4 * Nat.clog 2 m + 3) ≤
            Nat.floor (10 / fixedEps c_k ε) * (4 * Nat.clog 2 m + 3) :=
          Nat.mul_le_mul_right _ hk_le_fl
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right 1 _))
      · simp only [ht0, ↓reduceIte, hgr, List.length_append, List.length_singleton,
          length_computeFreqSteps]
        have hlp_len : (lpSolverProtocol t.val m k (max n m) (fixedEps c_k ε)).steps.length =
            lpNumBatches t.val (fixedEps c_k ε) * (mwuT (max n m) (fixedEps c_k ε) *
              (3 * Nat.clog 2 m + 4) + 2) :=
          length_lpSolverProtocol_steps t.val m k (max n m) (fixedEps c_k ε)
        rw [hlp_len]
        have hnb := lpNumBatches_le_uniform t.val hε₁_pos
        have hmul : lpNumBatches t.val (fixedEps c_k ε) *
              (mwuT (max n m) (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) + 2) ≤
            (Nat.ceil (4 / fixedEps c_k ε) + 2) *
              (mwuT (max n m) (fixedEps c_k ε) * (3 * Nat.clog 2 m + 4) + 2) :=
          Nat.mul_le_mul_right _ hnb
        exact le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right 1 _))
  -- Exact round count
  have hrounds : proto.rounds = detValueApproxRounds n m c_k ε := by
    rw [MPCProtocol.rounds_eq_length]
    unfold proto detValueApproxProtocol detValueApproxRounds
    simp only [List.length_append, List.length_singleton, length_computeFreqSteps,
      length_dispatchSteps]
  -- Stage 1: computeFreqSteps n m
  let mem0 : Fin m → List Bool := fun u ↦ encodeFinset (S u)
  let mem1 : Fin m → List Bool := fun u ↦ encodeFinset (S u) ++ encodeNatVec wF (freq S)
  obtain ⟨hrun1, hbw1_raw⟩ := computeFreqSteps_spec hm0 S
  have hbw1 : WithinStrictBandwidth B (computeFreqSteps n m) mem0 :=
    withinStrictBandwidth_mono hB_freq hbw1_raw
  -- Stage 2: active universe compression
  let active : Finset (Fin n) := activeUniverse S
  have hact_eq : Finset.univ.filter (fun i : Fin n ↦ 0 < freq S i) = active :=
    filter_freq_pos_eq_activeUniverse S
  let n' : ℕ := active.card
  have hn'_le : n' ≤ n := (Finset.card_le_univ active).trans_eq (Fintype.card_fin n)
  let t₀ : Fin (n + 1) := ⟨n', by omega⟩
  let S' : Fin m → Finset (Fin n') := reindexedSubsample S active
  have hopt_eq : optCoverage S' k = optCoverage S k := by
    rw [optCoverage_reindexedSubsample]
    have hSf : (fun j ↦ S j ∩ active) = S := by
      funext j
      ext i
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hi
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
    rw [hSf]
  have hcov' : AllCovered S' := allCovered_reindexedSubsample S (Finset.Subset.refl _)
  let rAct : MPCRound m := localComputeRound m fun _ mem ↦
    let setU := decodeFinset n (mem.take n)
    let freqs := decodeNatVec n wF (mem.drop n)
    let act : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < freqs i)
    let e := act.orderEmbOfFin rfl
    let setU' : Finset (Fin act.card) := Finset.univ.filter (fun idx ↦ e idx ∈ setU)
    encodeNat wTag act.card ++ encodeFinset setU'
  let tagBits : List Bool := encodeNat wTag t₀.val
  let pay0 : Fin m → List Bool := fun u ↦ encodeFinset (S' u)
  let mem2 : Fin m → List Bool := fun u ↦ tagBits ++ pay0 u
  have hrAct_eval : ∀ u : Fin m,
      (let setU := decodeFinset n ((mem1 u).take n)
       let freqs := decodeNatVec n wF ((mem1 u).drop n)
       let act : Finset (Fin n) := Finset.univ.filter (fun i ↦ 0 < freqs i)
       let e := act.orderEmbOfFin rfl
       let setU' : Finset (Fin act.card) := Finset.univ.filter (fun idx ↦ e idx ∈ setU)
       encodeNat wTag act.card ++ encodeFinset setU') = mem2 u := by
    intro u
    dsimp only [mem1, mem2, tagBits, pay0, t₀, n', S']
    rw [reindexedSubsample_apply, List.take_left' (length_encodeFinset (S u)),
      List.drop_left' (length_encodeFinset (S u)), decodeFinset_encodeFinset,
      decodeNatVec_encodeNatVec (fun i ↦ hwF_lt (freq S i) (freq_le_m S i))]
    have hact_rew : ∀ (H₁ H₂ : Finset (Fin n)), H₁ = H₂ →
        encodeNat wTag H₁.card ++
          encodeFinset (Finset.univ.filter fun idx : Fin H₁.card ↦
            H₁.orderEmbOfFin rfl idx ∈ S u) =
        encodeNat wTag H₂.card ++
          encodeFinset (Finset.univ.filter fun idx : Fin H₂.card ↦
            H₂.orderEmbOfFin rfl idx ∈ S u) := by
      rintro _ _ rfl; rfl
    exact hact_rew _ _ hact_eq
  have hrun2 : runSteps [rAct] mem1 = PMF.pure mem2 := by
    rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
    congr 1; funext u
    exact hrAct_eval u
  have hbw2 : WithinStrictBandwidth B [rAct] mem1 :=
    withinStrictBandwidth_localComputeRound _ mem1
      (fun u ↦ by
        simp only [mem1, List.length_append, length_encodeFinset, length_encodeNatVec]
        exact hB_freq)
      (fun u ↦ by
        rw [hrAct_eval u]
        simp only [mem2, tagBits, pay0, List.length_append, length_encodeNat, length_encodeFinset]
        omega)
  -- Stage 3: branch analysis for t₀ : Fin (n + 1)
  have hbranch_res : ∃ (flag : Bool) (valNat : ℕ) (val : ℝ),
      valNat < 2 ^ wVal ∧
      (if flag then (valNat : ℝ) / (1 - Real.exp (-1)) else (valNat : ℝ) / (T : ℝ)) = val ∧
      runSteps (detValueBranchRaw n m k c_k ε t₀) pay0 =
        PMF.pure (fun _ ↦ [flag] ++ encodeNat wVal valNat) ∧
      WithinStrictBandwidth bInner (detValueBranchRaw n m k c_k ε t₀) pay0 ∧
      (1 - ε) * (optCoverage S k : ℝ) ≤ val ∧
      val ≤ (optCoverage S k : ℝ) / (1 - Real.exp (-1) - ε) := by
    by_cases ht0 : t₀.val = 0
    · -- Case 1: active universe is empty (`optCoverage S k = 0`)
      have hn'0 : n' = 0 := ht0
      have hopt0 : optCoverage S k = 0 := by
        rw [← hopt_eq]
        have hle := optCoverage_le_n S' k
        omega
      refine ⟨false, 0, 0, by positivity, by simp, ?_, ?_, by simp [hopt0], by simp [hopt0]⟩
      · unfold detValueBranchRaw
        dsimp only
        simp only [ht0, ↓reduceIte, runSteps_cons, step_localComputeRound, PMF.pure_bind,
          runSteps_nil]
        rfl
      · unfold detValueBranchRaw
        dsimp only
        simp only [ht0, ↓reduceIte]
        refine withinStrictBandwidth_localComputeRound _ pay0
          (fun u ↦ by simp only [pay0, length_encodeFinset, hn'0]; exact Nat.zero_le _)
          (fun _ ↦ by
            simp only [List.length_append, List.length_singleton, length_encodeNat]
            exact le_trans (le_max_right _ _) (le_max_right _ _))
    · by_cases hgr : (k : ℝ) ≤ 10 / fixedEps c_k ε
      · -- Case 2: deterministic MPC greedy branch (`k ≤ 10 / ε₁`)
        let greedyOut := submodularGreedy (fun I ↦ (coverage S' I : ℝ)) (List.finRange m) k
        let g : ℕ := coverage S' greedyOut
        let val : ℝ := (g : ℝ) / (1 - Real.exp (-1))
        obtain ⟨_, hbw_g_proto, _, hcard_g, hcov_g, hrun_g⟩ := mpcGreedyProtocol_spec hm0 S' (k :=
          k)
        have hg_le_n' : g ≤ n' := coverage_le_n S' greedyOut
        have hg_lt : g < 2 ^ wVal := hwVal_lt g (by
          have : n' ≤ n * T := le_trans hn'_le (Nat.le_mul_of_pos_right n hT_pos)
          omega)
        have hB_greed : mpcGreedyBandwidth n' m ≤ bInner :=
          (mpcGreedyBandwidth_mono_n (hn'_le.trans hnN)).trans
            (le_trans (le_max_left _ _) (le_max_right _ _))
        have hB_out : 1 + wVal ≤ bInner := le_trans (le_max_right _ _) (le_max_right _ _)
        let rInitG : MPCRound m := localComputeRound m fun _ mem ↦
          encodeFinset (decodeFinset t₀.val mem) ++
            encodeFinset (∅ : Finset (Fin t₀.val)) ++ encodeFinset (∅ : Finset (Fin m))
        let rOutG : MPCRound m := localComputeRound m fun _ mem ↦
          let covSet := decodeFinset t₀.val ((mem.drop t₀.val).take t₀.val)
          [true] ++ encodeNat wVal covSet.card
        let memG0 : Fin m → List Bool := fun u ↦
          encodeFinset (S' u) ++ encodeFinset (∅ : Finset (Fin n')) ++
            encodeFinset (∅ : Finset (Fin m))
        let memG1 : Fin m → List Bool := fun u ↦
          encodeFinset (S' u) ++ encodeFinset (covered S' greedyOut) ++ encodeFinset greedyOut
        have hrun_ig : runSteps [rInitG] pay0 = PMF.pure memG0 := by
          rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
          congr 1; funext u
          simp [pay0, memG0, decodeFinset_encodeFinset]
        have hbw_ig : WithinStrictBandwidth bInner [rInitG] pay0 :=
          withinStrictBandwidth_localComputeRound _ pay0
            (fun u ↦ by
              have hlen : (pay0 u).length = n' := length_encodeFinset (S' u)
              have h1 : n' ≤ mpcGreedyBandwidth n' m := n_le_mpcGreedyBandwidth n' m
              omega)
            (fun u ↦ by
              have hlen : (encodeFinset (decodeFinset t₀.val (pay0 u)) ++
                  encodeFinset (∅ : Finset (Fin t₀.val)) ++
                  encodeFinset (∅ : Finset (Fin m))).length = n' + n' + m := by
                simp only [List.length_append, length_encodeFinset, t₀]
              have h1 : n' + n' + m ≤ mpcGreedyBandwidth n' m :=
                greedyCarrierLen_le_mpcGreedyBandwidth n' m
              omega)
        have hbw_g : WithinStrictBandwidth bInner (mpcGreedyProtocol n' m k).steps memG0 := by
          have hinit_eq : (fun u ↦ (mpcGreedyProtocol n' m k).init u (S' u)) = memG0 :=
            funext fun u ↦ mpcGreedyProtocol_init n' m k u (S' u)
          exact withinStrictBandwidth_mono hB_greed (hinit_eq ▸ hbw_g_proto)
        have hrun_og : runSteps [rOutG] memG1 = PMF.pure (fun _ ↦ [true] ++ encodeNat wVal g) := by
          rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
          congr 1; funext u
          dsimp only [memG1, g, t₀]
          rw [coverage_eq_card_covered, List.append_assoc,
            List.drop_left' (length_encodeFinset (S' u)),
            List.take_left' (length_encodeFinset (covered S' greedyOut)),
            decodeFinset_encodeFinset]
        have hbw_og : WithinStrictBandwidth bInner [rOutG] memG1 :=
          withinStrictBandwidth_localComputeRound _ memG1
            (fun u ↦ by
              have hlen : (memG1 u).length = n' + n' + m := by
                simp only [memG1, List.length_append, length_encodeFinset]
              have h1 : n' + n' + m ≤ mpcGreedyBandwidth n' m :=
                greedyCarrierLen_le_mpcGreedyBandwidth n' m
              omega)
            (fun _ ↦ by
              simp only [List.length_append, List.length_singleton, length_encodeNat]
              exact hB_out)
        have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
          intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
        have hexp_lt_half : Real.exp (-1) < 1 / 2 := by
          have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [Real.exp_neg, one_div]
          exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr he1
        have hα_pos : (0 : ℝ) < 1 - Real.exp (-1) := by linarith
        have hαε_pos : (0 : ℝ) < 1 - Real.exp (-1) - ε := by linarith
        have hval_lo : (1 - ε) * (optCoverage S k : ℝ) ≤ val := by
          rw [← hopt_eq]
          have hopt_le_val : (optCoverage S' k : ℝ) ≤ val := by
            dsimp only [val, g]
            rw [le_div_iff₀ hα_pos]
            linarith [hcov_g]
          have hopt_nn : (0 : ℝ) ≤ (optCoverage S' k : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hval_hi : val ≤ (optCoverage S k : ℝ) / (1 - Real.exp (-1) - ε) := by
          rw [← hopt_eq]
          have hg_le_opt : (g : ℝ) ≤ (optCoverage S' k : ℝ) := by
            exact_mod_cast coverage_le_optCoverage S' hcard_g
          have h1 : val ≤ (optCoverage S' k : ℝ) / (1 - Real.exp (-1)) :=
            div_le_div_of_nonneg_right hg_le_opt hα_pos.le
          have h2 : (optCoverage S' k : ℝ) / (1 - Real.exp (-1)) ≤
              (optCoverage S' k : ℝ) / (1 - Real.exp (-1) - ε) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hαε_pos (by linarith)
          exact h1.trans h2
        refine ⟨true, g, val, hg_lt, by simp [val], ?_, ?_, hval_lo, hval_hi⟩
        · unfold detValueBranchRaw
          dsimp only
          simp only [ht0, ↓reduceIte, hgr]
          change runSteps ([rInitG] ++ (mpcGreedyProtocol n' m k).steps ++ [rOutG]) pay0 = _
          rw [runSteps_append, runSteps_append, hrun_ig, PMF.pure_bind, hrun_g, PMF.pure_bind,
            hrun_og]
        · unfold detValueBranchRaw
          dsimp only
          simp only [ht0, ↓reduceIte, hgr]
          change WithinStrictBandwidth bInner
            ([rInitG] ++ (mpcGreedyProtocol n' m k).steps ++ [rOutG]) pay0
          refine withinStrictBandwidth_append (withinStrictBandwidth_append hbw_ig ?_) ?_
          · intro m1 hm1; have := hsupp (hrun_ig ▸ hm1); subst this; exact hbw_g
          · intro m2 hm2
            rw [runSteps_append, hrun_ig, PMF.pure_bind, hrun_g] at hm2
            have := hsupp hm2; subst this; exact hbw_og
      · -- Case 3: deterministic LP branch (`10 / ε₁ < k`, no subsampling or rounding)
        have hgreed : 10 / ε₁ < (k : ℝ) := lt_of_not_ge hgr
        have hε₁_inv : 1 / ε₁ < (N : ℝ) / 10 := by
          have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hk_le.trans hmN)
          have h1 : 1 / ε₁ < (k : ℝ) / 10 := by
            have := (div_lt_iff₀ hε₁_pos).mp hgreed
            rw [div_lt_iff₀ hε₁_pos]
            linarith
          linarith
        let bs := mwuBits m N T
        let lB := Nat.clog 2 (n' + 1) + 1
        obtain ⟨st, hrun_lp, hbw_lp_raw, hst_L, hst_x, hst_z, hst_dec⟩ :=
          lpSolverProtocol_runSteps hm0 S' hcov' hN2 (hn'_le.trans hnN) hmN hk_le
            hε₁_pos hε₁_le hε₁_inv
        have hspec_lp := lpSolverEval_spec S' hcov' hN2 (hn'_le.trans hnN) hmN hk_le
          hε₁_pos hε₁_le hε₁_inv
        let sol := lpSolverEval S' k N ε₁
        let valNat : ℕ := if st.fromMWU then ∑ i : Fin n', st.xSum i else 0
        let val : ℝ := ∑ i : Fin n', sol.1 i
        have hvalNat_le : valNat ≤ n * T := by
          dsimp only [valNat]
          split_ifs
          · calc
              ∑ i : Fin n', st.xSum i ≤ ∑ _i : Fin n', T := Finset.sum_le_sum fun i _ ↦ hst_x i
              _ = n' * T := by simp
              _ ≤ n * T := Nat.mul_le_mul_right T hn'_le
          · exact Nat.zero_le _
        have hvalNat_lt : valNat < 2 ^ wVal := hwVal_lt valNat hvalNat_le
        have hval_eq : (valNat : ℝ) / (T : ℝ) = val := by
          have hsol_eq : sol.1 = (lpBestDecode k T st).1 := by
            simpa [sol] using congrArg Prod.fst hst_dec.symm
          dsimp only [val, valNat]
          rw [hsol_eq]
          cases hfm : st.fromMWU
          · rw [lpBestDecode_of_false k T st hfm]; simp
          · rw [lpBestDecode_of_true k T st hfm]
            simp only [↓reduceIte, Nat.cast_sum, Finset.sum_div]
        have hB_freq' : n' + n' * wF ≤ bInner := by
          have h1 : n' + n' * wF ≤ N + N * wF :=
            Nat.add_le_add (hn'_le.trans hnN) (Nat.mul_le_mul_right wF (hn'_le.trans hnN))
          exact h1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
        have hB_lp : lpBatchBandwidth n' m N T (lpBatchSize n') ≤ bInner := by
          have hG_mono : lpBatchSize n' ≤ lpBatchSize N := lpBatchSize_mono (hn'_le.trans hnN)
          exact (lpBatchBandwidth_mono (hn'_le.trans hnN) hG_mono).trans
            (le_trans (le_max_right _ _) (le_max_left _ _))
        have hB_car : lpCarrierLen n' m bs lB ≤ bInner :=
          (lpCarrierLen_le_lpBatchBandwidth n' m N T (lpBatchSize n')).trans hB_lp
        have hB_out : 1 + wVal ≤ bInner := le_trans (le_max_right _ _) (le_max_right _ _)
        let rToLP : MPCRound m := localComputeRound m fun _ mem ↦
          encodeLPCarrier bs lB (decodeFinset t₀.val (mem.take t₀.val))
            (decodeNatVec t₀.val wF (mem.drop t₀.val)) (lpBestInit t₀.val m)
        let rOutLP : MPCRound m := localComputeRound m fun _ mem ↦
          let st' := (decodeLPCarrier t₀.val m bs lB mem).2.2
          [false] ++ encodeNat wVal (if st'.fromMWU then ∑ i : Fin t₀.val, st'.xSum i else 0)
        let memF : Fin m → List Bool := fun u ↦ encodeFinset (S' u) ++ encodeNatVec wF (freq S')
        let memLP0 : Fin m → List Bool := fun u ↦
          encodeLPCarrier bs lB (S' u) (freq S') (lpBestInit n' m)
        let memLP1 : Fin m → List Bool := fun u ↦ encodeLPCarrier bs lB (S' u) (freq S') st
        obtain ⟨hrun_f', hbw_f'_raw⟩ := computeFreqSteps_spec hm0 S'
        have hbw_f' : WithinStrictBandwidth bInner (computeFreqSteps n' m) pay0 :=
          withinStrictBandwidth_mono hB_freq' hbw_f'_raw
        have hrun_tolp : runSteps [rToLP] memF = PMF.pure memLP0 := by
          rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
          congr 1; funext u
          dsimp only [memF, memLP0, t₀]
          rw [List.take_left' (length_encodeFinset (S' u)),
            List.drop_left' (length_encodeFinset (S' u)),
            decodeFinset_encodeFinset,
            decodeNatVec_encodeNatVec (fun i ↦ hwF_lt (freq S' i) (freq_le_m S' i))]
        have hbw_tolp : WithinStrictBandwidth bInner [rToLP] memF :=
          withinStrictBandwidth_localComputeRound _ memF
            (fun u ↦ by
              simp only [memF, List.length_append, length_encodeFinset, length_encodeNatVec]
              exact hB_freq')
            (fun u ↦ by
              rw [length_encodeLPCarrier]
              exact hB_car)
        have hbw_lp : WithinStrictBandwidth bInner (lpSolverProtocol n' m k N ε₁).steps memLP0 :=
          withinStrictBandwidth_mono hB_lp hbw_lp_raw
        have hdec_lp1 : ∀ u, decodeLPCarrier n' m bs lB (memLP1 u) = (S' u, freq S', st) := by
          intro u
          refine decodeLPCarrier_encodeLPCarrier (fun i ↦ ?_) ?_ (fun i ↦ ?_) (fun j ↦ ?_)
          · have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
            have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ bs.fB :=
              Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
            have h3 := freq_le_m S' i
            omega
          · have h1 : n' + 1 ≤ 2 ^ Nat.clog 2 (n' + 1) := Nat.le_pow_clog (by decide) (n' + 1)
            have h2 : 2 ^ Nat.clog 2 (n' + 1) ≤ 2 ^ lB :=
              Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
            omega
          · have h1 : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog (by decide) (T + 1)
            have h2 : 2 ^ Nat.clog 2 (T + 1) ≤ 2 ^ bs.tB :=
              Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
            have h3 := hst_x i
            omega
          · have h1 : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog (by decide) (T + 1)
            have h2 : 2 ^ Nat.clog 2 (T + 1) ≤ 2 ^ bs.tB :=
              Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
            have h3 := hst_z j
            omega
        have hrun_outlp :
            runSteps [rOutLP] memLP1 = PMF.pure (fun _ ↦ [false] ++ encodeNat wVal valNat) := by
          rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
          congr 1; funext u
          dsimp only [t₀, valNat]
          rw [hdec_lp1 u]
        have hbw_outlp : WithinStrictBandwidth bInner [rOutLP] memLP1 :=
          withinStrictBandwidth_localComputeRound _ memLP1
            (fun u ↦ by
              simp only [memLP1, length_encodeLPCarrier]
              exact hB_car)
            (fun _ ↦ by
              simp only [List.length_append, List.length_singleton, length_encodeNat]
              exact hB_out)
        have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
          intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
        have hval_lo : (1 - ε) * (optCoverage S k : ℝ) ≤ val := by
          rw [← hopt_eq]
          have hopt_nn : (0 : ℝ) ≤ (optCoverage S' k : ℝ) := Nat.cast_nonneg _
          have hobj : (1 - ε₁) * (optCoverage S' k : ℝ) ≤ val := hspec_lp.2.1
          nlinarith
        have hval_hi : val ≤ (optCoverage S k : ℝ) / (1 - Real.exp (-1) - ε) := by
          rw [← hopt_eq]
          exact det_lp_upper_bound hk_le hc_pos hc_le hk_omega hε_pos hε_le hgreed S' hcov'
            hspec_lp.2.2.2 hspec_lp.2.1
        refine ⟨false, valNat, val, hvalNat_lt, by simp [hval_eq], ?_, ?_, hval_lo, hval_hi⟩
        · unfold detValueBranchRaw
          dsimp only
          simp only [ht0, ↓reduceIte, hgr]
          change runSteps (computeFreqSteps n' m ++ [rToLP] ++
            (lpSolverProtocol n' m k N ε₁).steps ++ [rOutLP]) pay0 = _
          rw [runSteps_append, runSteps_append, runSteps_append, hrun_f', PMF.pure_bind,
            hrun_tolp, PMF.pure_bind, hrun_lp, PMF.pure_bind, hrun_outlp]
        · unfold detValueBranchRaw
          dsimp only
          simp only [ht0, ↓reduceIte, hgr]
          change WithinStrictBandwidth bInner (computeFreqSteps n' m ++ [rToLP] ++
            (lpSolverProtocol n' m k N ε₁).steps ++ [rOutLP]) pay0
          refine withinStrictBandwidth_append
            (withinStrictBandwidth_append (withinStrictBandwidth_append hbw_f' ?_) ?_) ?_
          · intro m1 hm1; have := hsupp (hrun_f' ▸ hm1); subst this; exact hbw_tolp
          · intro m2 hm2
            rw [runSteps_append, hrun_f', PMF.pure_bind, hrun_tolp] at hm2
            have := hsupp hm2; subst this; exact hbw_lp
          · intro m3 hm3
            rw [runSteps_append, runSteps_append, hrun_f', PMF.pure_bind, hrun_tolp,
              PMF.pure_bind, hrun_lp] at hm3
            have := hsupp hm3; subst this; exact hbw_outlp
  -- Combine all 3 stages via padSteps_spec and dispatchSteps_spec
  obtain ⟨flag, valNat, val, hvalNat_lt, hdec_val, hbr_run, hbr_bw, hval_lo, hval_hi⟩ := hbranch_res
  let branchSteps : Fin (n + 1) → List (MPCRound m) :=
    fun t ↦ padSteps R (detValueBranchRaw n m k c_k ε t)
  obtain ⟨hpad_run, hpad_bw⟩ := padSteps_spec (R :=
    R) (detValueBranchRaw n m k c_k ε t₀) pay0 hbr_bw
  obtain ⟨hdisp_run, hdisp_bw⟩ := dispatchSteps_spec branchSteps
    (fun t ↦ length_padSteps (hbranch_len t)) t₀ (hwTag_lt n' hn'_le) pay0 hpad_bw
  have hrun3 : runSteps (dispatchSteps (n + 1) wTag R branchSteps) mem2 =
      PMF.pure (fun _ ↦ tagBits ++ ([flag] ++ encodeNat wVal valNat)) := by
    change runSteps (dispatchSteps (n + 1) wTag R branchSteps) (fun u ↦ tagBits ++ pay0 u) = _
    rw [hdisp_run, hpad_run, hbr_run]
    simp [PMF.map, PMF.pure_bind, tagBits]
  have hbw3 : WithinStrictBandwidth B (dispatchSteps (n + 1) wTag R branchSteps) mem2 := hdisp_bw
  have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
    intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
  refine ⟨detValueApproxProtocol_det n m k c_k ε, hrounds, ?_, val, ?_, hval_lo, hval_hi⟩
  · rw [MPCProtocol.withinStrictBandwidth_iff]
    dsimp only [proto, detValueApproxProtocol]
    change WithinStrictBandwidth B
      (computeFreqSteps n m ++ [rAct] ++ dispatchSteps (n + 1) wTag R branchSteps) mem0
    refine withinStrictBandwidth_append (withinStrictBandwidth_append hbw1 ?_) ?_
    · intro m1 hm1; have := hsupp (hrun1 ▸ hm1); subst this; exact hbw2
    · intro m2 hm2
      rw [runSteps_append, hrun1, PMF.pure_bind, hrun2] at hm2
      have := hsupp hm2; subst this; exact hbw3
  · rw [MPCProtocol.run_eq_map]
    dsimp only [proto, detValueApproxProtocol]
    change (runSteps (computeFreqSteps n m ++ [rAct] ++ dispatchSteps (n + 1) wTag R branchSteps)
      mem0).map _ = _
    rw [runSteps_append, runSteps_append, hrun1, PMF.pure_bind, hrun2, PMF.pure_bind, hrun3]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply]
    congr 1; funext _
    rw [List.drop_left' (length_encodeNat wTag t₀.val)]
    simp only [List.cons_append, List.nil_append, List.headD_cons, List.drop_succ_cons,
      List.drop_zero, decodeNat_encodeNat hvalNat_lt]
    exact hdec_val

end Papers.arxiv_2411_11277

end
