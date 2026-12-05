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
public import Papers.arxiv_2411_11277.Oracle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic

/-!
# Multiplicative Weights Update Algorithm and Correctness (Lemma 6)

This module formalizes the state-carrying MPC round combinator (`carryStateRound` /
`carryStateSteps`), Algorithm 2 (`alg:mwu`, `main.tex:389-418`), and Lemma 6
(`main.tex:450-519`) of Bui and Vu (`arXiv:2411.11277`).

## Main definitions

- `carryStateRound`, `carryStateSteps`, `localComputeRound`: Lift MPC subprotocols while
  preserving a fixed-width local state prefix on every machine.
- `MWUState`, `mwuWeightOfFreq`, `mwuWeight`, `mwuStep`, `mwuIter`, `mwuOutput`, `mwuT`:
  Pure functional formalization of Algorithm 2 (`alg:mwu`).

## Main results

- `runSteps_carryStateSteps`, `withinStrictBandwidth_carryStateSteps`: Execution and strict
  bandwidth preservation for state-carrying MPC subprotocols.
- `mwu_weight_poly_bound`: Uniform polynomial weight bound `w_i^{(t)} ≤ N^8` across all
  `t ≤ mwuT N ε`.
- `lem_mwu_correctness`: Exact `Ψ₁` specification of Algorithm 2 (Lemma 6, `main.tex:450-519`):
  completeness when `Π₁` is feasible, `(1 + ε)`-approximate feasibility whenever it outputs
  `some`, and exact infeasibility soundness whenever it outputs `none`.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators
open Cslib.Probability.PMF

/-! ### State-Carrying MPC Combinator -/

/-- Lift a single MPC round `r` acting on a scratch suffix so that every machine simultaneously
preserves an immutable local prefix of exact length `locLen` with zero additional network
traffic. -/
@[expose] noncomputable def carryStateRound {m : ℕ} (locLen : ℕ) (r : MPCRound m) : MPCRound m where
  Coin := r.Coin
  coinDist := r.coinDist
  send u mem c v := r.send u (mem.drop locLen) c v
  update v mem c inbox := mem.take locLen ++ r.update v (mem.drop locLen) c inbox

/-- Lift a sequence of MPC rounds `rs` while preserving a fixed-length local state prefix on
every machine. -/
@[expose] noncomputable def carryStateSteps {m : ℕ} (locLen : ℕ) (rs : List (MPCRound m)) :
    List (MPCRound m) :=
  rs.map (carryStateRound locLen)

/-- Exact round count of `carryStateSteps`. -/
@[simp] theorem length_carryStateSteps {m : ℕ} (locLen : ℕ) (rs : List (MPCRound m)) :
    (carryStateSteps locLen rs).length = rs.length := by
  simp [carryStateSteps]

/-- Single-step next-memory identity for `carryStateRound`. -/
theorem nextMem_carryStateRound {m : ℕ} {locLen : ℕ} (r : MPCRound m)
    (loc scr : Fin m → List Bool) (hloc : ∀ u, (loc u).length = locLen)
    (c : (u : Fin m) → r.Coin u) :
    (carryStateRound locLen r).nextMem (fun u ↦ loc u ++ scr u) c =
      fun v ↦ loc v ++ r.nextMem scr c v := by
  funext v
  simp only [MPCRound.nextMem_apply, carryStateRound, List.take_left' (hloc _),
    List.drop_left' (hloc _)]

/-- Single-step execution of `carryStateRound` preserves `loc` and advances `scr` by `r.step`. -/
theorem step_carryStateRound {m : ℕ} {locLen : ℕ} (r : MPCRound m)
    (loc scr : Fin m → List Bool) (hloc : ∀ u, (loc u).length = locLen) :
    (carryStateRound locLen r).step (fun u ↦ loc u ++ scr u) =
      (r.step scr).map (fun scr' u ↦ loc u ++ scr' u) := by
  rw [MPCRound.step_eq_map, MPCRound.step_eq_map]
  rw [PMF.map_comp]
  change (pi r.coinDist).map ((carryStateRound locLen r).nextMem (fun u ↦ loc u ++ scr u)) =
    (pi r.coinDist).map ((fun scr' u ↦ loc u ++ scr' u) ∘ r.nextMem scr)
  congr 1
  funext c
  exact nextMem_carryStateRound r loc scr hloc c

/-- Multi-step execution of `carryStateSteps` preserves `loc` and advances `scr` by `runSteps`. -/
theorem runSteps_carryStateSteps {m : ℕ} {locLen : ℕ} (rs : List (MPCRound m))
    (loc scr : Fin m → List Bool) (hloc : ∀ u, (loc u).length = locLen) :
    runSteps (carryStateSteps locLen rs) (fun u ↦ loc u ++ scr u) =
      (runSteps rs scr).map (fun scr' u ↦ loc u ++ scr' u) := by
  induction rs generalizing scr with
  | nil =>
    simp [carryStateSteps, PMF.map, PMF.pure_bind]
  | cons r rs ih =>
    simp only [carryStateSteps, List.map_cons, runSteps_cons]
    rw [step_carryStateRound r loc scr hloc, PMF.map_bind, PMF.bind_map]
    congr 1
    funext scr'
    exact ih scr'

/-- `carryStateSteps` adds at most `locLen` to the strict symmetric bandwidth bound of `rs`. -/
theorem withinStrictBandwidth_carryStateSteps {m : ℕ} {locLen B : ℕ} (rs : List (MPCRound m))
    (loc scr : Fin m → List Bool) (hloc : ∀ u, (loc u).length = locLen)
    (hbw : WithinStrictBandwidth B rs scr) :
    WithinStrictBandwidth (locLen + B) (carryStateSteps locLen rs) (fun u ↦ loc u ++ scr u) := by
  induction rs generalizing scr with
  | nil =>
    intro u
    rw [List.length_append, hloc u]
    exact Nat.add_le_add_left (hbw u) locLen
  | cons r rs ih =>
    refine ⟨fun u ↦ ?_, fun c hc ↦ ?_⟩
    · rw [List.length_append, hloc u]
      exact Nat.add_le_add_left (hbw.1 u) locLen
    · obtain ⟨hsent, hrecv, hrest⟩ := hbw.2 c hc
      refine ⟨fun u ↦ ?_, fun v ↦ ?_, ?_⟩
      · have heq : ∀ v, (carryStateRound locLen r).send u (loc u ++ scr u) (c u) v =
            r.send u (scr u) (c u) v := fun v ↦ by
          simp only [carryStateRound, List.drop_left' (hloc u)]
        simp_rw [heq]
        exact (hsent u).trans (Nat.le_add_left B locLen)
      · have heq : ∀ u, (carryStateRound locLen r).send u (loc u ++ scr u) (c u) v =
            r.send u (scr u) (c u) v := fun u ↦ by
          simp only [carryStateRound, List.drop_left' (hloc u)]
        simp_rw [heq]
        exact (hrecv v).trans (Nat.le_add_left B locLen)
      · rw [nextMem_carryStateRound r loc scr hloc c]
        exact ih (r.nextMem scr c) hrest

/-- Helper: execute a single deterministic local-computation round (zero inter-machine traffic). -/
@[expose] noncomputable def localComputeRound (m : ℕ) (f : Fin m → List Bool → List Bool) :
    MPCRound m :=
  MPCRound.det (fun _ _ _ ↦ []) (fun v mem _ ↦ f v mem)

/-- Single-step execution of `localComputeRound`. -/
theorem step_localComputeRound {m : ℕ} (f : Fin m → List Bool → List Bool)
    (mem : Fin m → List Bool) :
    (localComputeRound m f).step mem = PMF.pure (fun v ↦ f v (mem v)) := by
  unfold localComputeRound
  rw [MPCRound.step_det]

/-- Strict bandwidth verification for a single `localComputeRound`. -/
theorem withinStrictBandwidth_localComputeRound {m B : ℕ} (f : Fin m → List Bool → List Bool)
    (mem : Fin m → List Bool)
    (hmem : ∀ u, (mem u).length ≤ B) (hf : ∀ u, (f u (mem u)).length ≤ B) :
    WithinStrictBandwidth B [localComputeRound m f] mem := by
  unfold localComputeRound
  exact withinStrictBandwidth_det_singleton _ _ mem hmem (fun _ ↦ by simp) (fun _ ↦ by simp) hf

/-! ### Algorithm 2: Multiplicative Weights Update (`alg:mwu`, `main.tex:389-418`) -/

/-- State maintained across iterations of Algorithm 2 (`alg:mwu`, `main.tex:389-418`):
`alive` records whether no oracle call has declared infeasibility yet;
`eCum i = ∑_{d=1}^t E_i^{(d)}` is the exact integer cumulative scaled error; `xSum` and `zSum`
accumulate the binary oracle solutions `x^{(d)}` and `z^{(d)}` for final averaging. -/
@[ext] structure MWUState (n m : ℕ) where
  /-- `true` while every oracle call so far succeeded. -/
  alive : Bool
  /-- Exact integer cumulative error `∑_{d=1}^t f_i · error_i^{(d)}` (`main.tex:404`). -/
  eCum : Fin n → ℤ
  /-- Cumulative indicator count `∑_{d=1}^t x_i^{(d)}`. -/
  xSum : Fin n → ℕ
  /-- Cumulative indicator count `∑_{d=1}^t z_j^{(d)}`. -/
  zSum : Fin m → ℕ

/-- Weight vector computed locally from element frequencies `freqs`, parameter `ε`, and cumulative
integer errors `eCum`: `w_i = 2^{-ε · eCum_i / f_i} = exp(-(ε ln 2) · eCum_i / f_i)`
(`main.tex:407`). -/
@[expose] noncomputable def mwuWeightOfFreq {n : ℕ} (freqs : Fin n → ℕ) (ε : ℝ)
    (eCum : Fin n → ℤ) (i : Fin n) : ℝ :=
  Real.exp (-(ε * Real.log 2) * ((eCum i : ℝ) / (freqs i : ℝ)))

/-- Weight vector for a set family `S` (`main.tex:407`). -/
@[expose] noncomputable def mwuWeight {n m : ℕ} (S : Fin m → Finset (Fin n)) (ε : ℝ)
    (eCum : Fin n → ℤ) (i : Fin n) : ℝ :=
  mwuWeightOfFreq (freq S) ε eCum i

/-- Exact agreement with the base-2 formula `2^{-ε · eCum_i / f_i}` in `main.tex:407`. -/
theorem mwuWeight_eq_rpow {n m : ℕ} (S : Fin m → Finset (Fin n)) (ε : ℝ)
    (eCum : Fin n → ℤ) (i : Fin n) :
    mwuWeight S ε eCum i = (2 : ℝ) ^ (-ε * (eCum i : ℝ) / (freq S i : ℝ)) := by
  unfold mwuWeight mwuWeightOfFreq
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Every MWU weight is strictly positive. -/
theorem mwuWeight_pos {n m : ℕ} (S : Fin m → Finset (Fin n)) (ε : ℝ)
    (eCum : Fin n → ℤ) (i : Fin n) :
    0 < mwuWeight S ε eCum i :=
  Real.exp_pos _

/-- Initial MWU state (`w_i^{(0)} = 1`, `eCum = 0`, `xSum = 0`, `zSum = 0`). -/
@[expose] def mwuInitState (n m : ℕ) : MWUState n m where
  alive := true
  eCum := fun _ ↦ 0
  xSum := fun _ ↦ 0
  zSum := fun _ ↦ 0

/-- One iteration of Algorithm 2 (`main.tex:393-410`). -/
@[expose] noncomputable def mwuStep {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ)
    (st : MWUState n m) : MWUState n m :=
  if !st.alive then st
  else
    let w := mwuWeight S ε st.eCum
    match oracleEval S k L N w with
    | none => { st with alive := false }
    | some (X, Z) =>
      { alive := true
        eCum := fun i ↦
          st.eCum i + ((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
            ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ))
        xSum := fun i ↦ st.xSum i + (if i ∈ X then 1 else 0)
        zSum := fun j ↦ st.zSum j + (if j ∈ Z then 1 else 0) }

/-- State after `t` iterations of Algorithm 2. -/
@[expose] noncomputable def mwuIter {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ) :
    ℕ → MWUState n m
  | 0 => mwuInitState n m
  | t + 1 => mwuStep S k L N ε (mwuIter S k L N ε t)

/-- Final averaged output of Algorithm 2 after `T` iterations (`main.tex:412-415`):
`none` if the oracle declared infeasibility in some iteration, or `some (x, z)` with
`x = (1/T) ∑ x^{(t)}` and `z = (1/T) ∑ z^{(t)}`. -/
@[expose] noncomputable def mwuOutput {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ)
    (T : ℕ) : Option ((Fin n → ℝ) × (Fin m → ℝ)) :=
  let st := mwuIter S k L N ε T
  if st.alive then
    some (fun i ↦ (st.xSum i : ℝ) / (T : ℝ), fun j ↦ (st.zSum j : ℝ) / (T : ℝ))
  else
    none

/-- Iteration count `T = ⌈5 ln(2N) / ε²⌉ = Θ(ε⁻² log N)` (`main.tex:393, 516`). -/
@[expose] noncomputable def mwuT (N : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (5 * Real.log (2 * (N : ℝ)) / ε ^ 2)

/-- Potential function `Φ^{(t)} = ∑_{i=1}^n w_i^{(t)}` (`main.tex:460-462`). -/
@[expose] noncomputable def mwuPotential {n m : ℕ} (S : Fin m → Finset (Fin n)) (ε : ℝ)
    (st : MWUState n m) : ℝ :=
  ∑ i : Fin n, mwuWeight S ε st.eCum i

/-! ### Invariants and Lemma 6 (`main.tex:450-519`) -/

/-- If the MWU state is alive at step `t + 1`, then it was alive at step `t` and the oracle
succeeded at step `t`. -/
theorem mwuIter_alive_prev {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ) {t : ℕ}
    (halive : (mwuIter S k L N ε (t + 1)).alive = true) :
    (mwuIter S k L N ε t).alive = true ∧
      ∃ X Z, oracleEval S k L N (mwuWeight S ε (mwuIter S k L N ε t).eCum) = some (X, Z) := by
  unfold mwuIter mwuStep at halive
  cases hprev : (mwuIter S k L N ε t).alive
  · simp [hprev] at halive
  · simp only [hprev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at halive
    cases hor : oracleEval S k L N (mwuWeight S ε (mwuIter S k L N ε t).eCum) with
    | none => simp [hor] at halive
    | some p => exact ⟨rfl, p.1, p.2, rfl⟩

/-- Monotonicity of `alive`: once `alive = false`, it stays `false`. -/
theorem mwuIter_alive_mono {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ)
    {s t : ℕ} (hst : s ≤ t) (halive : (mwuIter S k L N ε t).alive = true) :
    (mwuIter S k L N ε s).alive = true := by
  induction t with
  | zero =>
    have hs : s = 0 := Nat.eq_zero_of_le_zero hst
    subst hs
    exact halive
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact halive
    · exact ih (Nat.lt_succ_iff.mp hlt) (mwuIter_alive_prev S k L N ε halive).1

/-- Exact integer error bound across all iterations (`main.tex:437-444`):
`-(m + 1) * t ≤ eCum i ≤ m * t` (hence `|eCum i| ≤ (m + 1) * t`). -/
theorem mwuIter_eCum_abs_le {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ)
    (t : ℕ) (i : Fin n) :
    |(mwuIter S k L N ε t).eCum i| ≤ ((m + 1) * t : ℕ) := by
  induction t with
  | zero =>
    simp [mwuIter, mwuInitState]
  | succ t ih =>
    unfold mwuIter mwuStep
    cases hprev : (mwuIter S k L N ε t).alive
    · simp only [Bool.not_false, ↓reduceIte]
      have hle : (((m + 1) * t : ℕ) : ℤ) ≤ (((m + 1) * (t + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left (m + 1) (Nat.le_succ t)
      exact ih.trans hle
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hor : oracleEval S k L N (mwuWeight S ε (mwuIter S k L N ε t).eCum) with
      | none =>
        dsimp only
        have hle : (((m + 1) * t : ℕ) : ℤ) ≤ (((m + 1) * (t + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_le_mul_left (m + 1) (Nat.le_succ t)
        exact ih.trans hle
      | some p =>
        rcases p with ⟨X, Z⟩
        dsimp only
        have hf : freq S i ≤ m := freq_le_m S i
        have hW : (Z.filter (fun j ↦ i ∈ S j)).card ≤ freq S i := by
          rw [freq_eq_card_filter]
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ Z))
        have hE_abs :
            |((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
              ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ))| ≤ (m + 1 : ℤ) := by
          rw [abs_le]
          split_ifs <;> constructor <;> omega
        calc
          |(mwuIter S k L N ε t).eCum i +
              ((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
                ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ))|
              ≤ |(mwuIter S k L N ε t).eCum i| +
                |((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
                  ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ))| := abs_add_le _ _
          _ ≤ (((m + 1) * t : ℕ) : ℤ) + (m + 1 : ℤ) := add_le_add ih hE_abs
          _ = (((m + 1) * (t + 1) : ℕ) : ℤ) := by push_cast; ring

/-- Coordinate bounds on `xSum` and `zSum`: at step `t`, every coordinate is at most `t`,
and if alive then `∑ xSum = t * L` and `∑ zSum = t * (m - k)`. -/
theorem mwuIter_sums_spec {n m N k L : ℕ} (S : Fin m → Finset (Fin n))
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n) (ε : ℝ) (t : ℕ) :
    (∀ i, (mwuIter S k L N ε t).xSum i ≤ t) ∧
    (∀ j, (mwuIter S k L N ε t).zSum j ≤ t) ∧
    ((mwuIter S k L N ε t).alive = true →
      ∑ i : Fin n, (mwuIter S k L N ε t).xSum i = t * L ∧
      ∑ j : Fin m, (mwuIter S k L N ε t).zSum j = t * (m - k) ∧
      ∀ i : Fin n, (mwuIter S k L N ε t).eCum i =
        (t : ℤ) * (freq S i : ℤ) - ((mwuIter S k L N ε t).xSum i : ℤ) -
          ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), ((mwuIter S k L N ε t).zSum j : ℤ)) := by
  induction t with
  | zero =>
    simp [mwuIter, mwuInitState]
  | succ t ih =>
    rcases ih with ⟨hx_le, hz_le, hsum⟩
    unfold mwuIter mwuStep
    cases hprev : (mwuIter S k L N ε t).alive
    · simp only [Bool.not_false, ↓reduceIte]
      refine ⟨fun i ↦ (hx_le i).trans (Nat.le_succ t),
        fun j ↦ (hz_le j).trans (Nat.le_succ t), fun h ↦ by simp [hprev] at h⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hor : oracleEval S k L N (mwuWeight S ε (mwuIter S k L N ε t).eCum) with
      | none =>
        refine ⟨fun i ↦ (hx_le i).trans (Nat.le_succ t),
          fun j ↦ (hz_le j).trans (Nat.le_succ t), fun h ↦ by simp at h⟩
      | some p =>
        rcases p with ⟨X, Z⟩
        have hspec := oracleEval_feasible_spec S hN hn hmN hk hL
          (fun i ↦ (mwuWeight_pos S ε (mwuIter S k L N ε t).eCum i).le) hor
        rcases hspec with ⟨hXcard, hZcard, _, _⟩
        rcases hsum hprev with ⟨hxS, hzS, heEq⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i; dsimp only; split_ifs <;> have := hx_le i <;> omega
        · intro j; dsimp only; split_ifs <;> have := hz_le j <;> omega
        · intro _
          dsimp only
          refine ⟨?_, ?_, ?_⟩
          · rw [Finset.sum_add_distrib, hxS]
            have hX : ∑ i : Fin n, (if i ∈ X then 1 else 0) = L := by
              simpa [Finset.sum_boole] using hXcard
            rw [hX, Nat.succ_mul]
          · rw [Finset.sum_add_distrib, hzS]
            have hZ : ∑ j : Fin m, (if j ∈ Z then 1 else 0) = m - k := by
              simpa [Finset.sum_boole] using hZcard
            rw [hZ, Nat.succ_mul]
          · intro i
            rw [heEq i]
            have hZsum :
                ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j),
                  (((mwuIter S k L N ε t).zSum j + if j ∈ Z then 1 else 0 : ℕ) : ℤ) =
                (∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j),
                  ((mwuIter S k L N ε t).zSum j : ℤ)) +
                  ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ) := by
              have hcast :
                  ∀ j : Fin m,
                    (((mwuIter S k L N ε t).zSum j + if j ∈ Z then 1 else 0 : ℕ) : ℤ) =
                      ((mwuIter S k L N ε t).zSum j : ℤ) + (if j ∈ Z then (1 : ℤ) else 0) := by
                intro j; split_ifs <;> push_cast <;> rfl
              simp_rw [hcast]
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_boole, Finset.filter_filter]
              congr 2
              ext j
              simp [and_comm]
            rw [hZsum]
            push_cast
            split_ifs <;> ring

/-- One-step potential inequality (`main.tex:464-488`):
`Φ^{(t+1)} ≤ (1 + α²) Φ^{(t)} + α / N^5`, where `α = ε ln 2`. -/
theorem mwuPotential_step {n m N k L : ℕ} (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) {t : ℕ}
    (halive : (mwuIter S k L N ε (t + 1)).alive = true) :
    let α := ε * Real.log 2
    mwuPotential S ε (mwuIter S k L N ε (t + 1)) ≤
      (1 + α ^ 2) * mwuPotential S ε (mwuIter S k L N ε t) + α / (N : ℝ) ^ 5 := by
  intro α
  obtain ⟨hprev, X, Z, hor⟩ := mwuIter_alive_prev S k L N ε halive
  have hspec := oracleEval_feasible_spec S hN hn hmN hk hL
    (fun i ↦ (mwuWeight_pos S ε (mwuIter S k L N ε t).eCum i).le) hor
  have hlhs_le := hspec.2.2.2
  let st := mwuIter S k L N ε t
  let w := mwuWeight S ε st.eCum
  let err : Fin n → ℝ := fun i ↦
    ((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
      ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ) : ℤ) / (freq S i : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hα_pos : 0 < α := mul_pos hε_pos hlog2_pos
  have hα_le : α ≤ 1 / 4 := by
    have : ε * Real.log 2 ≤ ε * 1 := mul_le_mul_of_nonneg_left hlog2_lt.le hε_pos.le
    linarith
  have herr_abs : ∀ i : Fin n, -1 ≤ err i ∧ err i ≤ 1 := by
    intro i
    have hfi_pos : (0 : ℝ) < (freq S i : ℝ) := Nat.cast_pos.mpr (hcov i)
    have hfi_ge1 : 1 ≤ freq S i := hcov i
    have hW_le : (Z.filter (fun j ↦ i ∈ S j)).card ≤ freq S i := by
      rw [freq_eq_card_filter]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ Z))
    have hnum_le :
        (((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
          ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ) : ℤ) : ℝ) ≤ (freq S i : ℝ) := by
      push_cast
      have h1 : (0 : ℝ) ≤ (if i ∈ X then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ ((Z.filter (fun j ↦ i ∈ S j)).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hnum_ge :
        -(freq S i : ℝ) ≤
          (((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
            ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ) : ℤ) : ℝ) := by
      push_cast
      have h1 : (if i ∈ X then (1 : ℝ) else 0) ≤ (freq S i : ℝ) := by
        split_ifs
        · exact_mod_cast hfi_ge1
        · exact Nat.cast_nonneg _
      have h2 : ((Z.filter (fun j ↦ i ∈ S j)).card : ℝ) ≤ (freq S i : ℝ) := by
        exact_mod_cast hW_le
      linarith
    exact ⟨(le_div_iff₀ hfi_pos).mpr (by linarith), (div_le_iff₀ hfi_pos).mpr (by linarith)⟩
  have hnext_eq :
      mwuPotential S ε (mwuIter S k L N ε (t + 1)) =
        ∑ i : Fin n, Real.exp (-(α * err i)) * w i := by
    unfold mwuPotential mwuIter mwuStep
    simp only [hprev, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hor]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold w mwuWeight mwuWeightOfFreq
    rw [← Real.exp_add]
    congr 1
    simp only [α, err, st]
    push_cast
    ring
  rw [hnext_eq]
  have hterm_le : ∀ i : Fin n,
      Real.exp (-(α * err i)) * w i ≤ (1 - α * err i + α ^ 2) * w i := by
    intro i
    have hw_nn : 0 ≤ w i := (mwuWeight_pos S ε st.eCum i).le
    have hy_ge : -1 ≤ α * err i := by
      have h1 := (herr_abs i).1
      nlinarith
    have hexp := Real.exp_neg_le_one_sub_add_sq hy_ge
    have hsq : (α * err i) ^ 2 ≤ α ^ 2 := by
      have h1 : (err i) ^ 2 ≤ 1 := by
        have := herr_abs i
        nlinarith
      calc
        (α * err i) ^ 2 = α ^ 2 * (err i) ^ 2 := by ring
        _ ≤ α ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
        _ = α ^ 2 := mul_one _
    exact mul_le_mul_of_nonneg_right (by linarith) hw_nn
  have hsum_err : ∑ i : Fin n, err i * w i =
      ∑ i : Fin n, w i - oracleLHS S w (indicatorVec X) (indicatorVec Z) := by
    rw [oracleLHS_eq_sum]; simp only [oracleP_eq_div, indicatorVec_eq_ite]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfi_ne : (freq S i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hcov i))
    have hZeq :
        ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), (if j ∈ Z then (1 : ℝ) else 0) =
          ((Z.filter (fun j ↦ i ∈ S j)).card : ℝ) := by
      rw [Finset.sum_boole, Finset.filter_filter]
      congr 2
      ext j
      simp [and_comm]
    rw [hZeq]
    simp only [err]
    push_cast
    split_ifs <;> field_simp [hfi_ne] <;> ring
  have hsum_err_ge : -(1 / (N : ℝ) ^ 5) ≤ ∑ i : Fin n, err i * w i := by
    rw [hsum_err]
    linarith
  calc
    ∑ i : Fin n, Real.exp (-(α * err i)) * w i
        ≤ ∑ i : Fin n, (1 - α * err i + α ^ 2) * w i :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = (1 + α ^ 2) * (∑ i : Fin n, w i) - α * (∑ i : Fin n, err i * w i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (1 + α ^ 2) * (∑ i : Fin n, w i) - α * (-(1 / (N : ℝ) ^ 5)) := by
          have : α * (-(1 / (N : ℝ) ^ 5)) ≤ α * ∑ i : Fin n, err i * w i :=
            mul_le_mul_of_nonneg_left hsum_err_ge hα_pos.le
          linarith
    _ = (1 + α ^ 2) * mwuPotential S ε st + α / (N : ℝ) ^ 5 := by
          unfold mwuPotential
          ring

/-- Closed-form inductive potential bound (`main.tex:488-500`):
`Φ^{(t)} ≤ (1 + α²)^t · (2 N)`. -/
theorem mwuPotential_le {n m N k L : ℕ} (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10) {t : ℕ}
    (halive : (mwuIter S k L N ε t).alive = true) :
    let α := ε * Real.log 2
    mwuPotential S ε (mwuIter S k L N ε t) ≤ (1 + α ^ 2) ^ t * (2 * (N : ℝ)) := by
  intro α
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hα_pos : 0 < α := mul_pos hε_pos (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_le_one : 1 / (α * (N : ℝ) ^ 5) ≤ 1 := by
    rw [div_le_one (mul_pos hα_pos (pow_pos hN_pos 5))]
    have h10 : 10 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε_pos).mp hε_inv
      linarith
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN4 : (16 : ℝ) ≤ (N : ℝ) ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hN2 4
      linarith
    have h5 : 5 < α * (N : ℝ) := by
      calc
        5 = 10 * (1 / 2 : ℝ) := by norm_num
        _ < (ε * (N : ℝ)) * Real.log 2 :=
          mul_lt_mul' h10.le hlog2_gt (by norm_num) (by linarith)
        _ = α * (N : ℝ) := by ring
    calc
      (1 : ℝ) ≤ 5 * 16 := by norm_num
      _ ≤ (α * (N : ℝ)) * (N : ℝ) ^ 4 := mul_le_mul h5.le hN4 (by norm_num) (by linarith)
      _ = α * (N : ℝ) ^ 5 := by ring
  let c : ℝ := 1 / (α * (N : ℝ) ^ 5)
  have hinv :
      ∀ s ≤ t, mwuPotential S ε (mwuIter S k L N ε s) + c ≤
        (1 + α ^ 2) ^ s * (mwuPotential S ε (mwuIter S k L N ε 0) + c) := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have halive_s1 : (mwuIter S k L N ε (s + 1)).alive = true :=
        mwuIter_alive_mono S k L N ε hs halive
      have hstep := mwuPotential_step S hcov hN hn hmN hk hL hε_pos hε_le halive_s1
      have hih := ih (Nat.le_of_succ_le hs)
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      have hN5_ne : (N : ℝ) ^ 5 ≠ 0 := pow_ne_zero 5 (ne_of_gt hN_pos)
      have hα2c : α ^ 2 * c = α / (N : ℝ) ^ 5 := by
        simp only [c]
        field_simp [hα_ne, hN5_ne]
      calc
        mwuPotential S ε (mwuIter S k L N ε (s + 1)) + c
            ≤ ((1 + α ^ 2) * mwuPotential S ε (mwuIter S k L N ε s) + α / (N : ℝ) ^ 5) + c := by
              linarith
        _ = (1 + α ^ 2) * (mwuPotential S ε (mwuIter S k L N ε s) + c) := by
              rw [← hα2c]; ring
        _ ≤ (1 + α ^ 2) * ((1 + α ^ 2) ^ s * (mwuPotential S ε (mwuIter S k L N ε 0) + c)) := by
              exact mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (1 + α ^ 2) ^ (s + 1) * (mwuPotential S ε (mwuIter S k L N ε 0) + c) := by
              rw [pow_succ']; ring
  have h0 : mwuPotential S ε (mwuIter S k L N ε 0) = (n : ℝ) := by
    simp [mwuPotential, mwuIter, mwuInitState, mwuWeight, mwuWeightOfFreq]
  have hc_pos : 0 < c := div_pos one_pos (mul_pos hα_pos (pow_pos hN_pos 5))
  have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have h1_le_N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have ht := hinv t le_rfl
  rw [h0] at ht
  calc
    mwuPotential S ε (mwuIter S k L N ε t)
        ≤ mwuPotential S ε (mwuIter S k L N ε t) + c := by linarith
    _ ≤ (1 + α ^ 2) ^ t * ((n : ℝ) + c) := ht
    _ ≤ (1 + α ^ 2) ^ t * (2 * (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith

/-- Uniform polynomial weight bound across all iterations `t ≤ mwuT N ε`:
`w_i^{(t)} ≤ N^8` (validating the `O(log N)` bit-width assumption of Lemma 4). -/
theorem mwu_weight_poly_bound {n m N k L : ℕ} (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10)
    {t : ℕ} (ht : t ≤ mwuT N ε) (halive : (mwuIter S k L N ε t).alive = true) (i : Fin n) :
    mwuWeight S ε (mwuIter S k L N ε t).eCum i ≤ (N : ℝ) ^ 8 := by
  let α := ε * Real.log 2
  have hpot := mwuPotential_le S hcov hN hn hmN hk hL hε_pos hε_le hε_inv halive
  have hw_le_pot : mwuWeight S ε (mwuIter S k L N ε t).eCum i ≤
      mwuPotential S ε (mwuIter S k L N ε t) :=
    Finset.single_le_sum (fun j _ ↦ (mwuWeight_pos S ε _ j).le) (Finset.mem_univ i)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hlog_ge : (1 / 2 : ℝ) < Real.log (2 * (N : ℝ)) := by
    have h1 : Real.log 2 ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith [Real.log_two_gt_d9]
  have hT_le : (mwuT N ε : ℝ) ≤ 6 * Real.log (2 * (N : ℝ)) / ε ^ 2 := by
    have hceil := Nat.ceil_lt_add_one (a := 5 * Real.log (2 * (N : ℝ)) / ε ^ 2) (by positivity)
    have hge1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε_pos)]
      nlinarith
    have hadd : 5 * Real.log (2 * (N : ℝ)) / ε ^ 2 + 1 ≤
        6 * Real.log (2 * (N : ℝ)) / ε ^ 2 := by
      have : 6 * Real.log (2 * (N : ℝ)) / ε ^ 2 - 5 * Real.log (2 * (N : ℝ)) / ε ^ 2 =
          Real.log (2 * (N : ℝ)) / ε ^ 2 := by ring
      linarith
    unfold mwuT
    linarith
  have hpow_le_exp : (1 + α ^ 2) ^ t ≤ Real.exp ((t : ℝ) * α ^ 2) := by
    calc
      (1 + α ^ 2) ^ t ≤ (Real.exp (α ^ 2)) ^ t :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (α ^ 2) |> fun h ↦ by linarith) t
      _ = Real.exp ((t : ℝ) * α ^ 2) := (Real.exp_nat_mul (α ^ 2) t).symm
  have ht_le_T : (t : ℝ) ≤ (mwuT N ε : ℝ) := by exact_mod_cast ht
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_arg : (t : ℝ) * α ^ 2 ≤ 3 * Real.log (2 * (N : ℝ)) := by
    have hsq_lt : (Real.log 2) ^ 2 ≤ 1 / 2 := by nlinarith
    have hε2_ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε_pos)
    calc
      (t : ℝ) * α ^ 2 ≤ (mwuT N ε : ℝ) * α ^ 2 :=
        mul_le_mul_of_nonneg_right ht_le_T (sq_nonneg α)
      _ ≤ (6 * Real.log (2 * (N : ℝ)) / ε ^ 2) * (ε * Real.log 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hT_le (sq_nonneg α)
      _ = 6 * (Real.log 2) ^ 2 * Real.log (2 * (N : ℝ)) := by
        field_simp [hε2_ne]
      _ ≤ 6 * (1 / 2) * Real.log (2 * (N : ℝ)) := by
        have : 0 ≤ Real.log (2 * (N : ℝ)) := by linarith
        nlinarith
      _ = 3 * Real.log (2 * (N : ℝ)) := by ring
  have hexp_le : Real.exp ((t : ℝ) * α ^ 2) ≤ (2 * (N : ℝ)) ^ 3 := by
    calc
      Real.exp ((t : ℝ) * α ^ 2) ≤ Real.exp (3 * Real.log (2 * (N : ℝ))) :=
        Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (((3 : ℕ) : ℝ) * Real.log (2 * (N : ℝ))) := by norm_num
      _ = (Real.exp (Real.log (2 * (N : ℝ)))) ^ 3 := Real.exp_nat_mul _ 3
      _ = (2 * (N : ℝ)) ^ 3 := by rw [Real.exp_log h2N_pos]
  have h2N_le_N2 : 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  calc
    mwuWeight S ε (mwuIter S k L N ε t).eCum i
        ≤ (1 + α ^ 2) ^ t * (2 * (N : ℝ)) := hw_le_pot.trans hpot
    _ ≤ (2 * (N : ℝ)) ^ 3 * (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (hpow_le_exp.trans hexp_le) h2N_pos.le
    _ = (2 * (N : ℝ)) ^ 4 := by ring
    _ ≤ ((N : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ h2N_pos.le h2N_le_N2 4
    _ = (N : ℝ) ^ 8 := by ring

/-- Lemma 6 (`main.tex:450-519`, exact `Ψ₁` specification):
1. **Completeness**: if an exact `Π₁`-feasible solution with objective `L` exists, then Algorithm 2
   does not declare infeasibility (`mwuOutput ≠ none`).
2. **Approximate feasibility**: whenever Algorithm 2 outputs `some (x, z)`, `(x, z) ∈ P` and
   `ApproxPi1 S k ε x z` holds with literal `1 + ε` tolerance.
3. **Infeasibility soundness**: whenever Algorithm 2 outputs `none`, no exact `Π₁`-feasible
   solution with objective `L` exists. -/
theorem lem_mwu_correctness {n m N k L : ℕ} (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10) :
    let T := mwuT N ε
    ((∃ x₀ z₀, Pi1Feasible S k x₀ z₀ ∧ ∑ i : Fin n, x₀ i = (L : ℝ)) →
      (mwuOutput S k L N ε T).isSome = true) ∧
    (∀ x z, mwuOutput S k L N ε T = some (x, z) →
      ConvexRegionP n m k (L : ℝ) x z ∧ ApproxPi1 S k ε x z) ∧
    (mwuOutput S k L N ε T = none →
      ¬ ∃ x₀ z₀, Pi1Feasible S k x₀ z₀ ∧ ∑ i : Fin n, x₀ i = (L : ℝ)) := by
  intro T
  have hcomplete : (∃ x₀ z₀, Pi1Feasible S k x₀ z₀ ∧ ∑ i : Fin n, x₀ i = (L : ℝ)) →
      ∀ t, (mwuIter S k L N ε t).alive = true := by
    rintro ⟨x₀, z₀, hfeas, hsumL⟩ t
    induction t with
    | zero => rfl
    | succ t ih =>
      unfold mwuIter mwuStep
      simp only [ih, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hP0 : ConvexRegionP n m k (L : ℝ) x₀ z₀ := ⟨hfeas.1, hsumL, hfeas.2.2⟩
      obtain ⟨X, Z, hor⟩ := oracleEval_isSome_of_pi1Feasible S hcov hN hn hmN hk hL
        (fun i ↦ (mwuWeight_pos S ε (mwuIter S k L N ε t).eCum i).le) hP0 hfeas
      simp [hor]
  refine ⟨?_, ?_, ?_⟩
  · intro hex
    have halive := hcomplete hex T
    simp [mwuOutput, halive]
  · intro x z hsome
    have halive : (mwuIter S k L N ε T).alive = true := by
      by_contra h
      have hfalse : (mwuIter S k L N ε T).alive = false := Bool.eq_false_iff.mpr h
      simp [mwuOutput, hfalse] at hsome
    simp only [mwuOutput, halive, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
    rcases hsome with ⟨hx_eq, hz_eq⟩
    subst hx_eq; subst hz_eq
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
    have hT_ge : 5 * Real.log (2 * (N : ℝ)) / ε ^ 2 ≤ (T : ℝ) := Nat.le_ceil _
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge
    obtain ⟨hx_le, hz_le, hsum_fn⟩ := mwuIter_sums_spec S hN hn hmN hk hL ε T
    obtain ⟨hxS, hzS, heEq⟩ := hsum_fn halive
    have hbox : InUnitBox (fun i ↦ ((mwuIter S k L N ε T).xSum i : ℝ) / (T : ℝ))
        (fun j ↦ ((mwuIter S k L N ε T).zSum j : ℝ) / (T : ℝ)) := by
      refine ⟨fun i ↦ ⟨div_nonneg (Nat.cast_nonneg _) hT_pos.le,
          (div_le_one hT_pos).mpr (by exact_mod_cast hx_le i)⟩,
        fun j ↦ ⟨div_nonneg (Nat.cast_nonneg _) hT_pos.le,
          (div_le_one hT_pos).mpr (by exact_mod_cast hz_le j)⟩⟩
    have hsum_x : ∑ i : Fin n, ((mwuIter S k L N ε T).xSum i : ℝ) / (T : ℝ) = (L : ℝ) := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hxS, Nat.cast_mul, mul_div_cancel_left₀ _ hT_pos.ne']
    have hsum_z :
        ∑ j : Fin m, ((mwuIter S k L N ε T).zSum j : ℝ) / (T : ℝ) = (m : ℝ) - (k : ℝ) := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hzS, Nat.cast_mul, mul_div_cancel_left₀ _ hT_pos.ne',
        Nat.cast_sub hk]
    have hP : ConvexRegionP n m k (L : ℝ)
        (fun i ↦ ((mwuIter S k L N ε T).xSum i : ℝ) / (T : ℝ))
        (fun j ↦ ((mwuIter S k L N ε T).zSum j : ℝ) / (T : ℝ)) :=
      ⟨hbox, hsum_x, hsum_z⟩
    refine ⟨hP, hbox, ?_, hsum_z⟩
    intro i
    let α := ε * Real.log 2
    have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_lt : Real.log 2 < (694 / 1000 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hα_pos : 0 < α := mul_pos hε_pos (by linarith)
    have hpot := mwuPotential_le S hcov hN hn hmN hk hL hε_pos hε_le hε_inv halive
    have hw_le : mwuWeight S ε (mwuIter S k L N ε T).eCum i ≤ (1 + α ^ 2) ^ T * (2 * (N : ℝ)) :=
      (Finset.single_le_sum (fun j _ ↦ (mwuWeight_pos S ε _ j).le) (Finset.mem_univ i)).trans hpot
    have hlog_ineq :
        -α * (((mwuIter S k L N ε T).eCum i : ℝ) / (freq S i : ℝ)) ≤
          Real.log (2 * (N : ℝ)) + (T : ℝ) * α ^ 2 := by
      have h1 := Real.log_le_log (mwuWeight_pos S ε _ i) hw_le
      unfold mwuWeight mwuWeightOfFreq at h1
      rw [Real.log_exp, Real.log_mul (by positivity) h2N_pos.ne', Real.log_pow] at h1
      have hlog1 : Real.log (1 + α ^ 2) ≤ α ^ 2 := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + α ^ 2)
        linarith
      have hmul : (T : ℝ) * Real.log (1 + α ^ 2) ≤ (T : ℝ) * α ^ 2 :=
        mul_le_mul_of_nonneg_left hlog1 hT_pos.le
      linarith
    have hdiv :
        -(((mwuIter S k L N ε T).eCum i : ℝ) / ((freq S i : ℝ) * (T : ℝ))) ≤
          Real.log (2 * (N : ℝ)) / (α * (T : ℝ)) + α := by
      have hαT : 0 < α * (T : ℝ) := mul_pos hα_pos hT_pos
      have h2 := (div_le_div_iff_of_pos_right hαT).mpr hlog_ineq
      have hl :
          (-α * (((mwuIter S k L N ε T).eCum i : ℝ) / (freq S i : ℝ))) / (α * (T : ℝ)) =
            -(((mwuIter S k L N ε T).eCum i : ℝ) / ((freq S i : ℝ) * (T : ℝ))) := by
        field_simp [hα_pos.ne', hT_pos.ne']
      have hr :
          (Real.log (2 * (N : ℝ)) + (T : ℝ) * α ^ 2) / (α * (T : ℝ)) =
            Real.log (2 * (N : ℝ)) / (α * (T : ℝ)) + α := by
        field_simp [hα_pos.ne', hT_pos.ne']
      linarith
    have hfi_pos : (0 : ℝ) < (freq S i : ℝ) := Nat.cast_pos.mpr (hcov i)
    have hrew :
        (((mwuIter S k L N ε T).xSum i : ℝ) / (T : ℝ)) / (freq S i : ℝ) +
          (1 / (freq S i : ℝ)) *
            ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j),
              ((mwuIter S k L N ε T).zSum j : ℝ) / (T : ℝ) =
          1 - ((mwuIter S k L N ε T).eCum i : ℝ) / ((freq S i : ℝ) * (T : ℝ)) := by
      have he := congrArg (Int.cast (R := ℝ)) (heEq i)
      push_cast at he
      rw [he, ← Finset.sum_div]
      field_simp [hfi_pos.ne', hT_pos.ne']
      ring
    have hbound_ε : Real.log (2 * (N : ℝ)) / (α * (T : ℝ)) + α ≤ ε := by
      have hT_mul : 5 * Real.log (2 * (N : ℝ)) ≤ (T : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp hT_ge
      have hterm1 : Real.log (2 * (N : ℝ)) / (α * (T : ℝ)) ≤ ε / (5 * Real.log 2) := by
        rw [div_le_div_iff₀ (mul_pos hα_pos hT_pos) (by positivity)]
        have h1 : Real.log (2 * (N : ℝ)) * (5 * Real.log 2) =
            (5 * Real.log (2 * (N : ℝ))) * Real.log 2 := by ring
        rw [h1]
        calc
          (5 * Real.log (2 * (N : ℝ))) * Real.log 2
              ≤ ((T : ℝ) * ε ^ 2) * Real.log 2 :=
                mul_le_mul_of_nonneg_right hT_mul (by linarith)
          _ = ε * (α * (T : ℝ)) := by simp only [α]; ring
      have hconst : 1 / (5 * Real.log 2) + Real.log 2 ≤ 1 := by
        have h5 : (1 / (5 * Real.log 2) : ℝ) < 1 / (5 * (693 / 1000)) := by
          exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
        linarith
      calc
        Real.log (2 * (N : ℝ)) / (α * (T : ℝ)) + α
            ≤ ε / (5 * Real.log 2) + ε * Real.log 2 := by linarith
        _ = ε * (1 / (5 * Real.log 2) + Real.log 2) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hconst hε_pos.le
        _ = ε := mul_one ε
    linarith
  · intro hnone hex
    have halive := hcomplete hex T
    simp [mwuOutput, halive] at hnone


/-! ### Semantic API Lemmas for `localComputeRound`, `carryStateSteps`, and MWU Iteration -/

/-- Every `localComputeRound` has a `Subsingleton` coin type on every machine. -/
theorem localComputeRound_det {m : ℕ} (f : Fin m → List Bool → List Bool) (u : Fin m) :
    Subsingleton ((localComputeRound m f).Coin u) :=
  MPCRound.det_subsingleton _ _ u

/-- `carryStateRound` preserves coin-type `Subsingleton` determinism. -/
theorem carryStateRound_det {m : ℕ} (locLen : ℕ) {r : MPCRound m} {u : Fin m}
    (h : Subsingleton (r.Coin u)) : Subsingleton ((carryStateRound locLen r).Coin u) := h

/-- `carryStateSteps` preserves round-by-round determinism. -/
theorem carryStateSteps_det {m : ℕ} (locLen : ℕ) {rs : List (MPCRound m)}
    (h : ∀ r ∈ rs, ∀ u, Subsingleton (r.Coin u)) :
    ∀ r ∈ carryStateSteps locLen rs, ∀ u, Subsingleton (r.Coin u) := by
  intro r hr u
  unfold carryStateSteps at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨r', hr', rfl⟩
  exact carryStateRound_det locLen (h r' hr' u)

/-- `mwuInitState` starts alive. -/
@[simp] theorem mwuInitState_alive (n m : ℕ) : (mwuInitState n m).alive = true := rfl

/-- `mwuInitState` has zero cumulative errors. -/
@[simp] theorem mwuInitState_eCum (n m : ℕ) (i : Fin n) : (mwuInitState n m).eCum i = 0 := rfl

/-- `mwuInitState` has zero `xSum`. -/
@[simp] theorem mwuInitState_xSum (n m : ℕ) (i : Fin n) : (mwuInitState n m).xSum i = 0 := rfl

/-- `mwuInitState` has zero `zSum`. -/
@[simp] theorem mwuInitState_zSum (n m : ℕ) (j : Fin m) : (mwuInitState n m).zSum j = 0 := rfl

/-- Zero-step equation for `mwuIter`. -/
@[simp] theorem mwuIter_zero {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ) :
    mwuIter S k L N ε 0 = mwuInitState n m := rfl

/-- Successor-step equation for `mwuIter`. -/
theorem mwuIter_succ {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ) (t : ℕ) :
    mwuIter S k L N ε (t + 1) = mwuStep S k L N ε (mwuIter S k L N ε t) := rfl

/-- Single-step equation for `mwuStep` when `st.alive = true` and the oracle returns
`some (X, Z)`. -/
theorem mwuStep_of_some {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ)
    (st : MWUState n m) (hal : st.alive = true) {X : Finset (Fin n)} {Z : Finset (Fin m)}
    (hor : oracleEval S k L N (mwuWeight S ε st.eCum) = some (X, Z)) :
    mwuStep S k L N ε st =
      { alive := true
        eCum := fun i ↦ st.eCum i + ((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
          ((Z.filter fun j ↦ i ∈ S j).card : ℤ))
        xSum := fun i ↦ st.xSum i + if i ∈ X then 1 else 0
        zSum := fun j ↦ st.zSum j + if j ∈ Z then 1 else 0 } := by
  unfold mwuStep
  simp [hal, hor]

/-- Single-step equation for `mwuStep` when `st.alive = true` and the oracle returns `none`. -/
theorem mwuStep_of_none {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ)
    (st : MWUState n m) (hal : st.alive = true)
    (hor : oracleEval S k L N (mwuWeight S ε st.eCum) = none) :
    mwuStep S k L N ε st = { st with alive := false } := by
  unfold mwuStep
  simp [hal, hor]

/-- Single-step equation for `mwuStep` when `st.alive = false`. -/
theorem mwuStep_of_not_alive {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ)
    (st : MWUState n m) (hal : st.alive = false) :
    mwuStep S k L N ε st = st := by
  unfold mwuStep
  simp [hal]

/-- Output formula for `mwuOutput`. -/
theorem mwuOutput_eq_ite {n m : ℕ} (S : Fin m → Finset (Fin n)) (k L N : ℕ) (ε : ℝ) (T : ℕ) :
    mwuOutput S k L N ε T =
      let st := mwuIter S k L N ε T
      if st.alive then
        some (fun i ↦ (st.xSum i : ℝ) / (T : ℝ), fun j ↦ (st.zSum j : ℝ) / (T : ℝ))
      else none := rfl

/-- Ceiling formula for `mwuT`. -/
theorem mwuT_eq_ceil (N : ℕ) (ε : ℝ) :
    mwuT N ε = Nat.ceil (5 * Real.log (2 * (N : ℝ)) / ε ^ 2) := rfl

/-- Positivity of `mwuT N ε` for `2 ≤ N` and `0 < ε`. -/
theorem mwuT_pos {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) : 0 < mwuT N ε := by
  unfold mwuT
  refine Nat.ceil_pos.mpr ?_
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  positivity

/-- Monotonicity of `mwuT N ε` in `N` for `1 ≤ N₁ ≤ N₂`. -/
theorem mwuT_mono_N {N₁ N₂ : ℕ} (h1 : 1 ≤ N₁) (h12 : N₁ ≤ N₂) {ε : ℝ} :
    mwuT N₁ ε ≤ mwuT N₂ ε := by
  unfold mwuT
  have hlog : Real.log (2 * (N₁ : ℝ)) ≤ Real.log (2 * (N₂ : ℝ)) :=
    Real.log_le_log (by positivity) (by
      have : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast h12
      linarith)
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε))

end Papers.arxiv_2411_11277

end
