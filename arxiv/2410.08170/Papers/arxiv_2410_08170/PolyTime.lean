module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08170.PolyTimeRounds
public import Papers.arxiv_2410_08170.MainTheorems
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Genuine Multi-Tape PTM (`IsPPTOn`) Realizations of Theorems 3.1 and 1.1

This module proves the polynomial-time Multi-Tape PTM (`Cslib.Probability.IsPPTOn`) versions of
Theorem 3.1 and Theorem 1.1 on binary-encoded
integer-weighted graphs (`LCMSTInstance`, `LCMSTMainInstance`), together with concrete
non-degenerate joint-hypothesis witnesses.

## Main definitions

* `Papers.arxiv_2410_08170.LCMSTMainInstance`, `encLCMSTMainInstance`: discrete input for
  Theorem 1.1 carrying a base `LCMSTInstance` and unary failure exponent `d`.
* `Papers.arxiv_2410_08170.algStarsMainPPT`: amplified `ProbComp` realization running
  `d * (⌊log₂ n⌋ + 1)` independent trials of `algStarsRunPPT` and returning the lightest
  deactivated spanning tree.

## Main results

* `thm_expectation_polytime`: polynomial-time Theorem 3.1 combining
  `IsPPTOn`, spanning-tree/diameter guarantee `≤ (8 / ε) h` w.p. `≥ 1 - n ^ (-2)`, and expected
  weight `≤ (32 n ^ ε / ε) OPT_h`.
* `isPPTOn_algStarsMainPPT`: `algStarsMainPPT` is uniformly strict PPT.
* `thm_main_polytime`: polynomial-time Theorem 1.1 combining `IsPPTOn` with
  simultaneous diameter `≤ (8 / ε) h` and weight `≤ (128 n ^ ε / ε) OPT_h` w.p. `≥ 1 - n ^ (-d)`.
* `witnessInstance_valid`, `witness_thm_expectation_polytime`, `witness_thm_main_polytime`:
  concrete non-degenerate witnesses on a 4-vertex weighted graph.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph Turing.MultiTapeTM Cslib Cslib.Probability
open scoped NNReal ENNReal

/-! ### Theorem 3.1: Genuine Polynomial-Time Version -/

private lemma dyadic_deactivation_fail_le {inst : LCMSTInstance} (hv : inst.Valid) :
    ((inst.adj.length - 1 : ℕ) : ℝ) * (dyadicProb (algCoinBits inst) : ℝ) ^ (algRoundCount inst) ≤
      (inst.adj.length : ℝ) ^ (-(2 : ℝ)) := by
  set n := inst.adj.length
  set p := dyadicProb (algCoinBits inst)
  set R := algRoundCount inst
  have hp_le := dyadicProb_le_rpow hv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hv.two_le)
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by omega) hv.two_le)
  have hR_ge : 3 / inst.eps ≤ (R : ℝ) := algRoundCount_ge hv
  have hpR : (p : ℝ) ^ R ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
    calc (p : ℝ) ^ R
        ≤ ((n : ℝ) ^ (-inst.eps)) ^ R := pow_le_pow_left₀ (dyadicProb_pos _).le hp_le R
      _ = (n : ℝ) ^ ((-inst.eps) * (R : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      _ ≤ (n : ℝ) ^ (-(3 : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hn_one ?_
          have hε := hv.eps_pos
          have hmul := mul_le_mul_of_nonneg_left hR_ge hε.le
          have hcancel : inst.eps * (3 / inst.eps) = 3 := by field_simp [hε.ne']
          linarith
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  calc ((n - 1 : ℕ) : ℝ) * (p : ℝ) ^ R
      ≤ (n : ℝ) * (n : ℝ) ^ (-(3 : ℝ)) :=
        mul_le_mul hn1_le hpR (pow_nonneg (dyadicProb_pos _).le R) hn_pos.le
    _ = (n : ℝ) ^ (1 + -(3 : ℝ)) := by rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]
    _ = (n : ℝ) ^ (-(2 : ℝ)) := by norm_num

/-- **Theorem 3.1, Multi-Tape PTM realization**:
`algStarsPPT` is uniformly strict PPT (`Cslib.Probability.IsPPTOn`), and on every valid discrete
graph instance `inst` with `n ≥ 2` vertices and rational `ε = epsNum / epsDen ∈ (0, 1]`, the
decoded output graph `H`:
1. is a spanning tree of `inst.graph` of diameter at most `(8 / ε) h` with probability at least
   `1 - n ^ (-2)`, and
2. has expected weight at most `(32 n ^ ε / ε) * OPT_h`. -/
theorem thm_expectation_polytime :
    IsPPTOn encLCMSTInstance encBoolMat algStarsPPT ∧
    ∀ (inst : LCMSTInstance), inst.Valid →
      let n := inst.adj.length
      let μ := (ProbComp.eval (algStarsPPT inst)).map (decodeAdjGraph n)
      (1 - (n : ℝ) ^ (-(2 : ℝ)) ≤
        (μ.toOuterMeasure
          {H : SimpleGraph (Fin n) |
            inst.graph.IsSpanningTree H ∧
              (H.diam : ℝ) ≤ (8 / inst.eps) * (inst.hopBound : ℝ)}).toReal) ∧
      expectedWeight μ inst.edgeWeight ≤
        (32 * (n : ℝ) ^ inst.eps / inst.eps) *
          optWeight inst.graph inst.edgeWeight inst.hopBound := by
  refine ⟨isPPTOn_algStarsPPT, fun inst hv => ?_⟩
  set n := inst.adj.length
  set r : Fin n := ⟨inst.root, hv.root_lt⟩
  set p := dyadicProb (algCoinBits inst)
  set R := algRoundCount inst
  have hμ := eval_algStarsPPT_map_decode hv
  constructor
  · rw [hμ]
    have hdiam := diameter_prob_with_ge
      (G := inst.graph) (h := inst.hopBound)
      (pathGraph := detPathGraph inst) (nearest := detNearest inst)
      (spt := detBfsTree n r) (r := r)
      (detPathGraph_le hv) (detPathGraph_edist_le hv) (detNearest_mem hv)
      (isBFSTree_detBfsTree n r) p (dyadicProb_le_one _) R
    have hprob_fail := dyadic_deactivation_fail_le hv
    have hdiam_le : ((2 * R * inst.hopBound : ℕ) : ℝ) ≤ (8 / inst.eps) * (inst.hopBound : ℝ) := by
      push_cast
      have h2R := two_mul_algRoundCount_le hv
      have hh_nn : (0 : ℝ) ≤ (inst.hopBound : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsub :
        {H : SimpleGraph (Fin n) |
          inst.graph.IsSpanningTree H ∧ H.ediam ≤ (2 * R * inst.hopBound : ℕ) ∧
            H.diam ≤ 2 * R * inst.hopBound} ⊆
        {H : SimpleGraph (Fin n) |
          inst.graph.IsSpanningTree H ∧
            (H.diam : ℝ) ≤ (8 / inst.eps) * (inst.hopBound : ℝ)} := by
      rintro H ⟨ht, _, hd⟩
      exact ⟨ht, (by exact_mod_cast hd : (H.diam : ℝ) ≤ _).trans hdiam_le⟩
    have hmono :
        ((algStarsWithPMF (detPathGraph inst) (detNearest inst) (detBfsTree n r)
            r p (dyadicProb_le_one _) R).toOuterMeasure
          {H | inst.graph.IsSpanningTree H ∧ H.ediam ≤ (2 * R * inst.hopBound : ℕ) ∧
            H.diam ≤ 2 * R * inst.hopBound}).toReal ≤
        ((algStarsWithPMF (detPathGraph inst) (detNearest inst) (detBfsTree n r)
            r p (dyadicProb_le_one _) R).toOuterMeasure
          {H | inst.graph.IsSpanningTree H ∧
            (H.diam : ℝ) ≤ (8 / inst.eps) * (inst.hopBound : ℝ)}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsub)
    simp only [Fintype.card_fin] at hdiam
    linarith
  · rw [hμ]
    have hexp := expectedWeight_with_le hv.feasible inst.edgeWeight_nonneg
      (detPathGraph_le hv) (detPathGraph_edist_le hv) (detPathGraph_edgeWeightSum_le hv)
      (detNearest_mem hv) (detNearest_min hv) (detBfsTree_le n r)
      r (dyadicProb_pos (algCoinBits inst)) (dyadicProb_le_one (algCoinBits inst)) R
    have hcoeff : 2 * (R : ℝ) / (p : ℝ) ≤ 32 * (n : ℝ) ^ inst.eps / inst.eps := by
      have h2p := two_div_dyadicProb_le hv
      have h2R : 2 * (R : ℝ) ≤ 8 / inst.eps := by
        simpa [R] using two_mul_algRoundCount_le hv
      have hdiv : 8 / inst.eps = 2 * (4 / inst.eps) := by ring
      have hR_le : (R : ℝ) ≤ 4 / inst.eps := by linarith
      have hdiv_eq : 2 * (R : ℝ) / (p : ℝ) = (R : ℝ) * (2 / (p : ℝ)) := by ring
      rw [hdiv_eq]
      calc (R : ℝ) * (2 / (p : ℝ))
          ≤ (4 / inst.eps) * (8 * (n : ℝ) ^ inst.eps) :=
            mul_le_mul hR_le h2p (by positivity) (by have := hv.eps_pos; positivity)
        _ = 32 * (n : ℝ) ^ inst.eps / inst.eps := by ring
    exact hexp.trans (mul_le_mul_of_nonneg_right hcoeff
      (optWeight_nonneg hv.feasible inst.edgeWeight_nonneg))

/-! ### Amplified High-Probability PTM Realization (Theorem 1.1) -/

/-- Discrete input for Theorem 1.1: an `LCMSTInstance` together with the
unary polynomial failure-probability exponent `d` (targeting failure probability `≤ n ^ (-d)`). -/
structure LCMSTMainInstance where
  /-- Base LCMST graph instance. -/
  base : LCMSTInstance
  /-- Failure exponent `d : ℕ` (encoded in unary, targeting failure probability `≤ n ^ (-d)`). -/
  failureExp : ℕ
  deriving DecidableEq

/-- Canonical multi-tape Turing machine encoding of `LCMSTMainInstance`. -/
def encLCMSTMainInstance : LCMSTMainInstance ↪ List Bool :=
  ⟨fun x => encPair encLCMSTInstance encUnary (x.base, x.failureExp), by
    intro a b h
    have ht := (encPair encLCMSTInstance encUnary).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩; rfl⟩

/-- Number of independent trials `k = d * (⌊log₂ n⌋ + 1)` for `1 - n ^ (-d)` amplification. -/
def algStarsMainTrialCount (x : LCMSTMainInstance) : ℕ :=
  x.failureExp * (Nat.log 2 x.base.adj.length + 1)

/-- Fold step selecting the minimum-weight deactivated run among replicated trials. -/
def selectBestTreeStep (adj : List (List (Option ℕ)))
    (acc : Option (List (List Bool) × ℕ)) (run : List (List Bool) × Bool) :
    Option (List (List Bool) × ℕ) :=
  if run.2 then
    let wt := matEdgeWeightSum adj run.1
    acc.elim (some (run.1, wt)) fun best =>
      if wt < best.2 then some (run.1, wt) else some best
  else acc

/-- Deterministically select the lightest deactivated spanning tree among `runs`. -/
def selectBestTree (adj : List (List (Option ℕ))) (runs : List (List (List Bool) × Bool)) :
    List (List Bool) :=
  (runs.foldl (selectBestTreeStep adj) none).elim (initBoolMat adj.length) Prod.fst

/-- Genuine `ProbComp` realization of Theorem 1.1, executing `k` independent
trials of `algStarsRunPPT` and selecting the minimum-weight feasible output. -/
noncomputable def algStarsMainPPT (x : LCMSTMainInstance) : ProbComp (List (List Bool)) :=
  selectBestTree x.base.adj <$> OracleComp.replicate (algStarsMainTrialCount x)
    (algStarsRunPPT x.base)

private lemma computableInPolyTime_main_base :
    ComputableInPolyTime LCMSTMainInstance.base encLCMSTMainInstance encLCMSTInstance := by
  have h0 : ComputableInPolyTime (fun x : LCMSTMainInstance => (x.base, x.failureExp))
      encLCMSTMainInstance (encPair encLCMSTInstance encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst _ _).comp h0

private lemma computableInPolyTime_main_failureExp :
    ComputableInPolyTime LCMSTMainInstance.failureExp encLCMSTMainInstance encUnary := by
  have h0 : ComputableInPolyTime (fun x : LCMSTMainInstance => (x.base, x.failureExp))
      encLCMSTMainInstance (encPair encLCMSTInstance encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd _ _).comp h0

private lemma computableInPolyTime_algStarsMainTrialCount :
    ComputableInPolyTime algStarsMainTrialCount encLCMSTMainInstance encUnary := by
  unfold algStarsMainTrialCount
  have hlenA : ComputableInPolyTime (List.length (α := List (Option ℕ)))
      encWeightMat encUnary := by fun_prop
  have hn := hlenA.comp (computableInPolyTime_lcmst_adj.comp computableInPolyTime_main_base)
  have hL := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_log_two.comp hn) (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.unary_mul' computableInPolyTime_main_failureExp hL

private lemma computableInPolyTime_selectBestTreeStep :
    ComputableInPolyTime
      (fun q : (List (List (Option ℕ)) × Option (List (List Bool) × ℕ)) ×
          (List (List Bool) × Bool) =>
        selectBestTreeStep q.1.1 q.1.2 q.2)
      (encPair (encPair encWeightMat (encOption (encPair encBoolMat encNat)))
        (encPair encBoolMat encBool))
      (encOption (encPair encBoolMat encNat)) := by
  unfold selectBestTreeStep
  let encS := encOption (encPair encBoolMat encNat)
  let encL := encPair encWeightMat encS
  let encR := encPair encBoolMat encBool
  let encQ := encPair encL encR
  have hadj := (ComputableInPolyTime.fst encWeightMat encS).comp
    (ComputableInPolyTime.fst encL encR)
  have hacc : ComputableInPolyTime
      (fun q : (List (List (Option ℕ)) × Option (List (List Bool) × ℕ)) ×
          (List (List Bool) × Bool) => q.1.2) encQ encS :=
    (ComputableInPolyTime.snd encWeightMat encS).comp (ComputableInPolyTime.fst encL encR)
  have hmat := (ComputableInPolyTime.fst encBoolMat encBool).comp
    (ComputableInPolyTime.snd encL encR)
  have hflag := (ComputableInPolyTime.snd encBoolMat encBool).comp
    (ComputableInPolyTime.snd encL encR)
  have hwt := computableInPolyTime_matEdgeWeightSum.comp (hadj.prod hmat)
  have hcand := (ComputableInPolyTime.optionSome (encPair encBoolMat encNat)).comp (hmat.prod hwt)
  have hbody : ComputableInPolyTime
      (fun q : (List (List (Option ℕ)) × Option (List (List Bool) × ℕ)) ×
          (List (List Bool) × Bool) =>
        q.1.2.elim (some (q.2.1, matEdgeWeightSum q.1.1 q.2.1)) fun best =>
          if matEdgeWeightSum q.1.1 q.2.1 < best.2 then
            some (q.2.1, matEdgeWeightSum q.1.1 q.2.1)
          else some best) encQ encS := by
    refine ComputableInPolyTime.optionElimWithInput hacc hcand ?_
    have hwt' := hwt.comp (ComputableInPolyTime.fst encQ (encPair encBoolMat encNat))
    have hbestW := (ComputableInPolyTime.snd encBoolMat encNat).comp
      (ComputableInPolyTime.snd encQ (encPair encBoolMat encNat))
    have hlt := ComputableInPolyTime.binary_lt' hwt' hbestW
    have hite := ComputableInPolyTime.ite' hlt
      (hcand.comp (ComputableInPolyTime.fst encQ (encPair encBoolMat encNat)))
      ((ComputableInPolyTime.optionSome (encPair encBoolMat encNat)).comp
        (ComputableInPolyTime.snd encQ (encPair encBoolMat encNat)))
    convert hite using 1
    funext t; simp [decide_eq_true_eq]
  exact ComputableInPolyTime.ite' hflag hbody hacc

private lemma computableInPolyTime_selectBestTree :
    ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × List (List (List Bool) × Bool) =>
        selectBestTree p.1 p.2)
      (encPair encWeightMat (encList (encPair encBoolMat encBool))) encBoolMat := by
  unfold selectBestTree
  let encIn := encPair encWeightMat (encList (encPair encBoolMat encBool))
  let encS := encOption (encPair encBoolMat encNat)
  let B : (List (List (Option ℕ)) × List (List (List Bool) × Bool)) → ℕ :=
    fun p => 5 * (encIn p).length + 5
  have hB : PolyBounded (fun p => (encIn p).length) B := by
    dsimp [B]
    exact ((PolyBounded.const 5).mul .self).add (.const 5)
  have hfold : ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × List (List (List Bool) × Bool) =>
        p.2.foldl (selectBestTreeStep p.1) none) encIn encS := by
    refine ComputableInPolyTime.foldlWith (step := selectBestTreeStep)
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const none) computableInPolyTime_selectBestTreeStep hB ?_
    intro p i _
    have hL1 : (encWeightMat p.1).length ≤ (encIn p).length := length_le_encPair_left _ _ _
    have hL2 : (encList (encPair encBoolMat encBool) p.2).length ≤ (encIn p).length :=
      length_le_encPair_right _ _ _
    suffices ∀ (xs : List (List (List Bool) × Bool)) (acc : Option (List (List Bool) × ℕ)),
        (∀ r ∈ xs, r ∈ p.2) → (encS acc).length ≤ B p →
        (encS (xs.foldl (selectBestTreeStep p.1) acc)).length ≤ B p by
      exact this _ none (fun r hr => List.mem_of_mem_take hr) (by simp [encS, B])
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons r rest ih =>
      intro acc hxs hacc
      simp only [List.foldl_cons]
      refine ih _ (fun y hy => hxs y (List.mem_cons_of_mem r hy)) ?_
      have hrmem : r ∈ p.2 := hxs r List.mem_cons_self
      have hrmat : (encBoolMat r.1).length ≤ (encIn p).length := by
        have h1 : (encBoolMat r.1).length ≤ (encPair encBoolMat encBool r).length :=
          length_le_encPair_left _ _ _
        have h2 : (encPair encBoolMat encBool r).length ≤
            (encList (encPair encBoolMat encBool) p.2).length :=
          (List.le_sum_of_mem (List.mem_map.mpr ⟨r, hrmem, rfl⟩)).trans
            (sum_length_le_length_encList _ p.2)
        exact h1.trans (h2.trans hL2)
      have hrcand : (encS (some (r.1, matEdgeWeightSum p.1 r.1))).length ≤ B p := by
        have hw := (length_encNat_matEdgeWeightSum_le p.1 r.1).trans
          (by omega : 3 * (encWeightMat p.1).length + 2 ≤ 3 * (encIn p).length + 2)
        simp only [encS, encOption_some, List.length_cons, length_encPair, B]
        omega
      unfold selectBestTreeStep
      split_ifs
      · cases acc with
        | none => exact hrcand
        | some best =>
          dsimp only [Option.elim_some]
          split_ifs
          · exact hrcand
          · exact hacc
      · exact hacc
  have hlenA : ComputableInPolyTime (List.length (α := List (Option ℕ)))
      encWeightMat encUnary := by fun_prop
  have hfallback := computableInPolyTime_initBoolMat.comp
    (hlenA.comp (ComputableInPolyTime.fst encWeightMat (encList (encPair encBoolMat encBool))))
  exact ComputableInPolyTime.optionElimWithInput hfold hfallback
    ((ComputableInPolyTime.fst encBoolMat encNat).comp (ComputableInPolyTime.snd _ _))

/-- Strict Multi-Tape PTM certificate for `algStarsMainPPT` (Theorem 1.1). -/
theorem isPPTOn_algStarsMainPPT :
    IsPPTOn encLCMSTMainInstance encBoolMat algStarsMainPPT := by
  unfold algStarsMainPPT
  have hrun : IsPPTOn encLCMSTMainInstance (encPair encBoolMat encBool)
      (fun x => algStarsRunPPT x.base) :=
    isPPTOn_algStarsRunPPT.preprocess computableInPolyTime_main_base
  have hrep := hrun.replicate computableInPolyTime_algStarsMainTrialCount
  have hsel : ComputableInPolyTime
      (fun p : LCMSTMainInstance × List (List (List Bool) × Bool) =>
        selectBestTree p.1.base.adj p.2)
      (encPair encLCMSTMainInstance (encList (encPair encBoolMat encBool))) encBoolMat :=
    computableInPolyTime_selectBestTree.comp
      (((computableInPolyTime_lcmst_adj.comp computableInPolyTime_main_base).comp
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  exact hrep.map_with hsel

private lemma selectBestTree_spec (adj : List (List (Option ℕ)))
    (runs : List (List (List Bool) × Bool)) {run : List (List Bool) × Bool}
    (hmem : run ∈ runs) (hflag : run.2 = true) :
    ∃ r0 ∈ runs, r0.2 = true ∧ selectBestTree adj runs = r0.1 ∧
      matEdgeWeightSum adj r0.1 ≤ matEdgeWeightSum adj run.1 := by
  suffices ∀ (xs : List (List (List Bool) × Bool)) (acc : Option (List (List Bool) × ℕ)),
      (∀ best, acc = some best → best.2 = matEdgeWeightSum adj best.1 ∧
        (best.1, true) ∈ runs) →
      (∀ x ∈ xs, x ∈ runs) →
      (∀ best, xs.foldl (selectBestTreeStep adj) acc = some best →
        best.2 = matEdgeWeightSum adj best.1 ∧ (best.1, true) ∈ runs) ∧
      (∀ best, acc = some best → ∃ b', xs.foldl (selectBestTreeStep adj) acc = some b' ∧
        b'.2 ≤ best.2) ∧
      (∀ x ∈ xs, x.2 = true → ∃ b', xs.foldl (selectBestTreeStep adj) acc = some b' ∧
        b'.2 ≤ matEdgeWeightSum adj x.1) by
    obtain ⟨h1, _, h3⟩ := this runs none (by simp) (fun _ h => h)
    obtain ⟨b', hb', hle⟩ := h3 run hmem hflag
    obtain ⟨hwt, hbin⟩ := h1 b' hb'
    refine ⟨(b'.1, true), hbin, rfl, ?_, by dsimp only; omega⟩
    unfold selectBestTree
    rw [hb']; rfl
  intro xs
  induction xs with
  | nil =>
    intro acc hacc _
    exact ⟨hacc, fun b hb => ⟨b, hb, le_rfl⟩, by simp⟩
  | cons x xs ih =>
    intro acc hacc hsub
    have hacc1 : ∀ best, selectBestTreeStep adj acc x = some best →
        best.2 = matEdgeWeightSum adj best.1 ∧ (best.1, true) ∈ runs := by
      intro best hbest
      unfold selectBestTreeStep at hbest
      by_cases hx2 : x.2 = true
      · rw [ite_eq_left hx2] at hbest
        cases acc with
        | none =>
          simp only [Option.elim_none, Option.some.injEq] at hbest
          subst hbest
          exact ⟨rfl, by rw [← hx2]; exact hsub x List.mem_cons_self⟩
        | some b0 =>
          dsimp only [Option.elim_some] at hbest
          split_ifs at hbest
          · simp only [Option.some.injEq] at hbest
            subst hbest
            exact ⟨rfl, by rw [← hx2]; exact hsub x List.mem_cons_self⟩
          · simp only [Option.some.injEq] at hbest
            subst hbest
            exact hacc b0 rfl
      · rw [ite_eq_right hx2] at hbest
        exact hacc best hbest
    obtain ⟨h1, h2, h3⟩ := ih (selectBestTreeStep adj acc x) hacc1
      (fun y hy => hsub y (List.mem_cons_of_mem x hy))
    refine ⟨h1, ?_, ?_⟩
    · intro b hb
      have hstep : ∃ r, selectBestTreeStep adj acc x = some r ∧ r.2 ≤ b.2 := by
        unfold selectBestTreeStep
        by_cases hx2 : x.2 = true
        · rw [ite_eq_left hx2, hb]
          dsimp only [Option.elim_some]
          split_ifs with hlt
          · exact ⟨_, rfl, hlt.le⟩
          · exact ⟨b, rfl, le_rfl⟩
        · rw [ite_eq_right hx2]; exact ⟨b, hb, le_rfl⟩
      obtain ⟨r, hr, hrle⟩ := hstep
      obtain ⟨b', hb', hble⟩ := h2 r hr
      exact ⟨b', hb', hble.trans hrle⟩
    · intro y hy hy2
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · rw [List.foldl_cons]
        have hstep : ∃ r, selectBestTreeStep adj acc y = some r ∧
            r.2 ≤ matEdgeWeightSum adj y.1 := by
          unfold selectBestTreeStep
          rw [ite_eq_left hy2]
          cases acc with
          | none => exact ⟨_, rfl, le_rfl⟩
          | some b0 =>
            dsimp only [Option.elim_some]
            split_ifs with hlt
            · exact ⟨_, rfl, le_rfl⟩
            · exact ⟨b0, rfl, by omega⟩
        obtain ⟨r, hr, hrle⟩ := hstep
        obtain ⟨b', hb', hble⟩ := h2 r hr
        exact ⟨b', hb', hble.trans hrle⟩
      · rw [List.foldl_cons]
        exact h3 y hy' hy2

/-- **Theorem 1.1, Multi-Tape PTM realization**:
`algStarsMainPPT` is uniformly strict PPT (`Cslib.Probability.IsPPTOn`), and on every valid
discrete graph instance `x.base` with `n ≥ 2` vertices, rational `ε ∈ (0, 1]`, and failure
exponent `d : ℕ`, with probability at least `1 - n ^ (-d)` the decoded output graph `H` is a
spanning tree of `x.base.graph` with diameter at most `(8 / ε) h` and weight at most
`(128 n ^ ε / ε) OPT_h`. -/
theorem thm_main_polytime :
    IsPPTOn encLCMSTMainInstance encBoolMat algStarsMainPPT ∧
    ∀ (x : LCMSTMainInstance), x.base.Valid →
      let inst := x.base
      let n := inst.adj.length
      let μ := (ProbComp.eval (algStarsMainPPT x)).map (decodeAdjGraph n)
      1 - (n : ℝ) ^ (-(x.failureExp : ℝ)) ≤
        (μ.toOuterMeasure
          {H : SimpleGraph (Fin n) |
            inst.graph.IsSpanningTree H ∧
              (H.diam : ℝ) ≤ (8 / inst.eps) * (inst.hopBound : ℝ) ∧
              H.edgeWeightSum inst.edgeWeight ≤
                (128 * (n : ℝ) ^ inst.eps / inst.eps) *
                  optWeight inst.graph inst.edgeWeight inst.hopBound}).toReal := by
  refine ⟨isPPTOn_algStarsMainPPT, fun x hv => ?_⟩
  set inst := x.base
  set n := inst.adj.length
  set r : Fin n := ⟨inst.root, hv.root_lt⟩
  set p := dyadicProb (algCoinBits inst)
  set R := algRoundCount inst
  set B : ℝ := (32 * (n : ℝ) ^ inst.eps / inst.eps) *
    optWeight inst.graph inst.edgeWeight inst.hopBound
  have hB_nn : 0 ≤ B := by
    have hε := hv.eps_pos
    exact mul_nonneg (by positivity) (optWeight_nonneg hv.feasible inst.edgeWeight_nonneg)
  let isBad : List (List Bool) × Bool → Bool := fun run =>
    !(run.2) || decide (4 * B < (matEdgeWeightSum inst.adj run.1 : ℝ))
  have hdiam_le : ((2 * R * inst.hopBound : ℕ) : ℝ) ≤ (8 / inst.eps) * (inst.hopBound : ℝ) := by
    push_cast
    have h2R := two_mul_algRoundCount_le hv
    have hh_nn : (0 : ℝ) ≤ (inst.hopBound : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsingle_bad :
      ((ProbComp.eval (algStarsRunPPT inst)).toOuterMeasure {run | isBad run = true}).toReal ≤
        1 / 2 := by
    have hfail1 :
        ((ProbComp.eval (algStarsRunPPT inst)).toOuterMeasure {run | run.2 = false}).toReal ≤
          1 / 4 := by
      have hreal := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (prob_algStarsRunPPT_not_deactivated_le hv)
      have hnot := prob_not_allDeactivated_roundsWith_le (detPathGraph inst) (detNearest inst)
        r p (dyadicProb_le_one _) R
      simp only [Fintype.card_fin] at hnot
      have hprob_fail := dyadic_deactivation_fail_le hv
      have hn2_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 4 := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hv.two_le
        rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ n)]
        have : (4 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith
        rw [one_div]
        exact inv_anti₀ (by norm_num) this
      linarith
    have hfail2 :
        ((ProbComp.eval (algStarsRunPPT inst)).toOuterMeasure
          {run | 4 * B < (matEdgeWeightSum inst.adj run.1 : ℝ)}).toReal ≤ 1 / 4 := by
      have heq_set :
          (ProbComp.eval (algStarsRunPPT inst)).toOuterMeasure
            {run | 4 * B < (matEdgeWeightSum inst.adj run.1 : ℝ)} =
          ((ProbComp.eval (algStarsPPT inst)).map (decodeAdjGraph n)).toOuterMeasure
            {H : SimpleGraph (Fin n) | 4 * B < H.edgeWeightSum inst.edgeWeight} := by
        rw [algStarsPPT_eq_map_fst, ProbComp.eval_map, PMF.map_comp, PMF.toOuterMeasure_map_apply]
        congr 1
        ext run
        change 4 * B < (matEdgeWeightSum inst.adj run.1 : ℝ) ↔
          4 * B < (decodeAdjGraph n run.1).edgeWeightSum inst.edgeWeight
        rw [matEdgeWeightSum_cast_eq hv]
      rw [heq_set]
      have hexp := (thm_expectation_polytime.2 inst hv).2
      have : Fintype (SimpleGraph (Fin n)) := Fintype.ofFinite (SimpleGraph (Fin n))
      have hwt_sum :
          ∑ H : SimpleGraph (Fin n),
            (((ProbComp.eval (algStarsPPT inst)).map (decodeAdjGraph n)) H).toReal *
              H.edgeWeightSum inst.edgeWeight ≤ B := by
        rwa [expectedWeight_eq_sum] at hexp
      exact markov_four_mul_le _ (fun H => edgeWeightSum_nonneg H inst.edgeWeight_nonneg)
        hB_nn hwt_sum
    have hunion :
        (ProbComp.eval (algStarsRunPPT inst)).toOuterMeasure {run | isBad run = true} ≤
          (ProbComp.eval (algStarsRunPPT inst)).toOuterMeasure {run | run.2 = false} +
          (ProbComp.eval (algStarsRunPPT inst)).toOuterMeasure
            {run | 4 * B < (matEdgeWeightSum inst.adj run.1 : ℝ)} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        ← tsum_add]
      refine tsum_le_tsum fun run => ?_
      by_cases h1 : run.2 = false
      · rw [Set.indicator_of_mem (s := {r : List (List Bool) × Bool | r.2 = false}) h1]
        exact (Set.indicator_le_self _ _ run).trans le_self_add
      · have hr2 : run.2 = true := by cases h : run.2 <;> simp_all
        by_cases h2 : 4 * B < (matEdgeWeightSum inst.adj run.1 : ℝ)
        · rw [Set.indicator_of_mem
            (s := {r : List (List Bool) × Bool | 4 * B < (matEdgeWeightSum inst.adj r.1 : ℝ)}) h2]
          exact (Set.indicator_le_self _ _ run).trans le_add_self
        · have hnot : run ∉ {run | isBad run = true} := by
            simp [isBad, hr2, h2]
          rw [Set.indicator_of_notMem hnot]
          exact zero_le
    have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top (ProbComp.eval (algStarsRunPPT inst))
      {run | run.2 = false}
    have hne2 := Cslib.Probability.PMF.toOuterMeasure_ne_top (ProbComp.eval (algStarsRunPPT inst))
      {run | 4 * B < (matEdgeWeightSum inst.adj run.1 : ℝ)}
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hunion
    rw [ENNReal.toReal_add hne1 hne2] at hreal
    linarith
  set k := algStarsMainTrialCount x
  let μrep := ProbComp.eval (OracleComp.replicate k (algStarsRunPPT inst))
  let AllBad : Set (List (List (List Bool) × Bool)) := {l | ∀ b ∈ l, isBad b = true}
  have hallbad_le : (μrep.toOuterMeasure AllBad).toReal ≤ ((1 : ℝ) / 2) ^ k := by
    have hpow := ProbComp.toOuterMeasure_replicate_forall (algStarsRunPPT inst) isBad k
    change (μrep.toOuterMeasure AllBad).toReal ≤ _
    rw [hpow, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hsingle_bad k
  have hpow_le : ((1 : ℝ) / 2) ^ k ≤ (n : ℝ) ^ (-(x.failureExp : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hv.two_le)
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
    have hpow : (n : ℝ) ^ x.failureExp ≤ (2 : ℝ) ^ k := by
      calc (n : ℝ) ^ x.failureExp
          ≤ ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ x.failureExp :=
            pow_le_pow_left₀ hn_pos.le hle x.failureExp
        _ = (2 : ℝ) ^ k := by rw [← pow_mul, show k = x.failureExp * (Nat.log 2 n + 1) from rfl,
            mul_comm]
    have hinv := inv_anti₀ (pow_pos hn_pos x.failureExp) hpow
    rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    simpa [one_div, inv_pow] using hinv
  let Target : Set (SimpleGraph (Fin n)) :=
    {H : SimpleGraph (Fin n) |
      inst.graph.IsSpanningTree H ∧
        (H.diam : ℝ) ≤ (8 / inst.eps) * (inst.hopBound : ℝ) ∧
        H.edgeWeightSum inst.edgeWeight ≤
          (128 * (n : ℝ) ^ inst.eps / inst.eps) *
            optWeight inst.graph inst.edgeWeight inst.hopBound}
  have hgood_sub :
      μrep.toOuterMeasure AllBadᶜ ≤
        ((ProbComp.eval (algStarsMainPPT x)).map (decodeAdjGraph n)).toOuterMeasure Target := by
    rw [algStarsMainPPT, ProbComp.eval_map, PMF.map_comp, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun runs => ?_
    by_cases hsupp : runs ∈ μrep.support
    · by_cases hmem : runs ∈ AllBadᶜ
      · have hex : ∃ run ∈ runs, isBad run = false := by
          simp only [Set.mem_compl_iff, AllBad, Set.mem_ofPred_eq, not_forall] at hmem
          obtain ⟨run, hrun_mem, hnot⟩ := hmem
          exact ⟨run, hrun_mem, by cases h : isBad run <;> simp_all⟩
        obtain ⟨run, hrun_mem, hrun_good⟩ := hex
        have hrun_flag : run.2 = true := by
          unfold isBad at hrun_good
          cases h : run.2 <;> simp_all
        have hrun_wt : (matEdgeWeightSum inst.adj run.1 : ℝ) ≤ 4 * B := by
          unfold isBad at hrun_good
          simp only [hrun_flag, Bool.not_true, Bool.false_or, decide_eq_false_iff_not, not_lt]
            at hrun_good
          exact hrun_good
        obtain ⟨r0, hr0_mem, hr0_flag, hsel_eq, hr0_wt⟩ :=
          selectBestTree_spec inst.adj runs hrun_mem hrun_flag
        have hr0_supp : r0 ∈ (ProbComp.eval (algStarsRunPPT inst)).support :=
          ((ProbComp.mem_support_replicate_iff k (algStarsRunPPT inst) runs).mp hsupp).2 r0 hr0_mem
        obtain ⟨htree, hdiam_nat⟩ := algStarsRunPPT_support_feasible hv hr0_supp hr0_flag
        have hdiam : ((decodeAdjGraph n r0.1).diam : ℝ) ≤ (8 / inst.eps) * (inst.hopBound : ℝ) :=
          (by exact_mod_cast hdiam_nat : ((decodeAdjGraph n r0.1).diam : ℝ) ≤ _).trans hdiam_le
        have hmem_target : runs ∈ (decodeAdjGraph n ∘ selectBestTree inst.adj) ⁻¹' Target := by
          simp only [Set.mem_preimage, Function.comp_def, hsel_eq, Target, Set.mem_ofPred_eq]
          refine ⟨htree, hdiam, ?_⟩
          rw [← matEdgeWeightSum_cast_eq hv]
          have h4B : 4 * B = (128 * (n : ℝ) ^ inst.eps / inst.eps) *
              optWeight inst.graph inst.edgeWeight inst.hopBound := by
            dsimp [B]; ring
          rw [← h4B]
          exact le_trans (by exact_mod_cast hr0_wt) hrun_wt
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem_target]
      · rw [Set.indicator_of_notMem hmem]; exact zero_le
    · have hzero : μrep runs = 0 := by simpa [PMF.mem_support_iff] using hsupp
      by_cases h1 : runs ∈ AllBadᶜ
      · rw [Set.indicator_of_mem h1, hzero]; exact zero_le
      · rw [Set.indicator_of_notMem h1]; exact zero_le
  have hreal_good := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hgood_sub
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μrep AllBad
  linarith

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete 4-vertex weighted graph (`K_4`, non-uniform integer weights `u + v + 1`, `h = 2`,
`r = 0`, `ε = 1/2`) witnessing all hypotheses of `thm_expectation_polytime`. -/
def witnessInstance : LCMSTInstance where
  adj :=
    [ [none,   some 2, some 3, some 4],
      [some 2, none,   some 4, some 5],
      [some 3, some 4, none,   some 6],
      [some 4, some 5, some 6, none] ]
  hopBound := 2
  root := 0
  epsNum := 1
  epsDen := 2

/-- Concrete amplified instance (`d = 2`) witnessing all hypotheses of `thm_main_polytime`. -/
def witnessMainInstance : LCMSTMainInstance where
  base := witnessInstance
  failureExp := 2

/-- Proof that `witnessInstance` satisfies every hypothesis of `LCMSTInstance.Valid`. -/
theorem witnessInstance_valid : witnessInstance.Valid where
  two_le := by decide
  square := by decide
  symm := by
    intro u v
    rw [LCMSTInstance.weightMat_eq, LCMSTInstance.weightMat_eq]
    fin_cases u <;> fin_cases v <;> decide
  loopless := by
    intro u
    rw [LCMSTInstance.weightMat_eq]
    fin_cases u <;> decide
  root_lt := by decide
  epsNum_pos := by decide
  epsNum_le_epsDen := by decide
  feasible := by
    classical
    let T : SimpleGraph (Fin 4) :=
      { Adj := fun u v => (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }
    have hT_le : T ≤ (witnessInstance.graph : SimpleGraph (Fin 4)) := by
      intro u v huv
      refine (LCMSTInstance.graph_adj_iff witnessInstance u v).mpr ⟨?_, ?_, ?_⟩
      · intro heq; exact T.loopless.irrefl u (heq ▸ huv)
      · rw [show witnessInstance.weightMat u v =
            (witnessInstance.adj.getD u.val []).getD v.val none from
            LCMSTInstance.weightMat_eq witnessInstance u v]
        fin_cases u <;> fin_cases v <;> simp_all [T, witnessInstance]
      · rw [show witnessInstance.weightMat v u =
            (witnessInstance.adj.getD v.val []).getD u.val none from
            LCMSTInstance.weightMat_eq witnessInstance v u]
        fin_cases u <;> fin_cases v <;> simp_all [T, witnessInstance]
    have hT_conn : T.Connected := by
      refine SimpleGraph.Connected.mk fun u v => ?_
      have h0 : ∀ x : Fin 4, T.Reachable 0 x := fun x => by
        by_cases hx : x = 0
        · subst hx; exact Reachable.refl _
        · exact ⟨(show T.Adj 0 x from Or.inl ⟨rfl, hx⟩).toWalk⟩
      exact (h0 u).symm.trans (h0 v)
    have hT_card : T.edgeFinset.card = 3 := by
      have hset : T.edgeFinset = {s((0 : Fin 4), 1), s(0, 2), s(0, 3)} := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, T]
          fin_cases u <;> fin_cases v <;> decide
      rw [hset]; decide
    have hT_tree : T.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hT_conn, ?_⟩
      have hc1 : Nat.card T.edgeSet = T.edgeFinset.card := by
        rw [← T.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rw [hc1, hT_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hT_diam : T.ediam ≤ (2 : ℕ) := by
      rw [SimpleGraph.ediam_le_iff]
      intro u v
      have hd0 : ∀ x : Fin 4, T.edist 0 x ≤ 1 := fun x => by
        by_cases hx : x = 0
        · subst hx; simp
        · exact SimpleGraph.edist_le (show T.Adj 0 x from Or.inl ⟨rfl, hx⟩).toWalk
      calc T.edist u v
          ≤ T.edist u 0 + T.edist 0 v := SimpleGraph.edist_triangle
        _ = T.edist 0 u + T.edist 0 v := by rw [SimpleGraph.edist_comm]
        _ ≤ 1 + 1 := add_le_add (hd0 u) (hd0 v)
        _ = (2 : ℕ) := by norm_cast
    exact (isLengthConstrainedSpanningTree_iff.mpr ⟨⟨hT_le, hT_tree⟩, hT_diam⟩).has

/-- Concrete instantiation of `thm_expectation_polytime` on `witnessInstance`. -/
theorem witness_thm_expectation_polytime :
    let n := witnessInstance.adj.length
    let μ := (ProbComp.eval (algStarsPPT witnessInstance)).map (decodeAdjGraph n)
    (1 - (n : ℝ) ^ (-(2 : ℝ)) ≤
      (μ.toOuterMeasure
        {H : SimpleGraph (Fin n) |
          witnessInstance.graph.IsSpanningTree H ∧
            (H.diam : ℝ) ≤ (8 / witnessInstance.eps) * (witnessInstance.hopBound : ℝ)}).toReal) ∧
    expectedWeight μ witnessInstance.edgeWeight ≤
      (32 * (n : ℝ) ^ witnessInstance.eps / witnessInstance.eps) *
        optWeight witnessInstance.graph witnessInstance.edgeWeight witnessInstance.hopBound :=
  thm_expectation_polytime.2 witnessInstance witnessInstance_valid

/-- Concrete instantiation of `thm_main_polytime` on `witnessMainInstance`. -/
theorem witness_thm_main_polytime :
    let n := witnessInstance.adj.length
    let μ := (ProbComp.eval (algStarsMainPPT witnessMainInstance)).map (decodeAdjGraph n)
    1 - (n : ℝ) ^ (-(witnessMainInstance.failureExp : ℝ)) ≤
      (μ.toOuterMeasure
        {H : SimpleGraph (Fin n) |
          witnessInstance.graph.IsSpanningTree H ∧
            (H.diam : ℝ) ≤ (8 / witnessInstance.eps) * (witnessInstance.hopBound : ℝ) ∧
            H.edgeWeightSum witnessInstance.edgeWeight ≤
              (128 * (n : ℝ) ^ witnessInstance.eps / witnessInstance.eps) *
                optWeight witnessInstance.graph witnessInstance.edgeWeight
                  witnessInstance.hopBound}).toReal :=
  thm_main_polytime.2 witnessMainInstance witnessInstance_valid

end Papers.arxiv_2410_08170
