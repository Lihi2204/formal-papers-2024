module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.AmpCodec
import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Refutation of Lemma `l:HMS-tech` (`sec_codingthm.tex:448-451`)

This module constructs an explicit counterexample family `(D, ℓ := fun _ => 2, k := fun _ => 1)`
and proves under standard Lean axioms (`disprove_HMS_tech` and `disprove_HMS_tech_bits`) that
Lemma `l:HMS-tech` in `sec_codingthm.tex:448-451` is false:

* `D` does not have uniform next-bit pseudoentropy `k(n) = 1` (even against just three
  constant-time bit tests inspecting the length-0 and length-1 prefixes).
* Yet for **every** uniform strict PPT predictor `P` outputting a positive rational pair,
  for all sufficiently large `n`,
  `k(n) - listEntropy (ℓ n) (D n) <`
  `(klDiv (D n).toMeasure (predictorDist P n (ℓ n)).toMeasure).toReal`
  — equivalently `< klDivBits (D n) (predictorDist P n (ℓ n))` in base 2.

Mathematically, the obstruction is that the source cites a non-uniform (or per-$n$) lemma from
[Haitner-Mazor-Silbak23 / Vadhan-Zheng12] in a uniform setting without giving $P$ advice or
varying $\ell(n)$ to avoid a fixed predictor `P` on infinitely many $n$: even when `P` receives
$1^n$, a single uniform PPT algorithm cannot simultaneously match the first-bit marginal `u_n` of
$D_n$ infinitely often when $u_n$ diagonalizes against the first $n + 1$ PPT predictors.

Consequently, `t:HMS-uniform` (`sec_codingthm.tex:433-435`) is `DOWNSTREAM_OF_REFUTED` in this
repository's accounting (its published proof in `sec_codingthm.tex:461-488` invokes `l:HMS-tech`
directly).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Filter Turing.MultiTapeTM InformationTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Induced distribution `predictorDist` of a PPT predictor -/

private lemma list_ofFn_snoc {α : Type*} {m : ℕ} (v : Fin m → α) (b : α) :
    List.ofFn (Fin.snoc v b) = List.ofFn v ++ [b] := by
  rw [List.ofFn_succ', Fin.snoc_last, List.concat_eq_append]
  congr 2
  funext j
  rw [Fin.snoc_castSucc]

/-- Exact product weight `∏ i : Fin m, C_P(u i | take i u)` over `BitString m`. -/
private noncomputable def predictorWeightFin
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ) :
    ∀ m, BitString m → ℝ
  | 0, _ => 1
  | m + 1, u =>
    predictorWeightFin P n m (Fin.init u) *
      condProbOfPredictor P n (u (Fin.last m)) (List.ofFn (Fin.init u))

private lemma predictorWeightFin_pos
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ) :
    ∀ m (u : BitString m), 0 < predictorWeightFin P n m u
  | 0, _ => zero_lt_one
  | m + 1, u => by
    refine mul_pos (predictorWeightFin_pos P n m (Fin.init u)) ?_
    obtain ⟨v0, hv0⟩ := (ProbComp.eval (P (List.ofFn (Fin.init u), n))).support_nonempty
    have hpos_pmf : 0 < (ProbComp.eval (P (List.ofFn (Fin.init u), n)) v0).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hv0) (PMF.apply_ne_top _ _)
    have h1 := posRatOfPair_pos v0.1
    have h2 := posRatOfPair_pos v0.2
    have hterm_pos :
        0 < (ProbComp.eval (P (List.ofFn (Fin.init u), n)) v0).toReal *
          ((if u (Fin.last m) then posRatOfPair v0.2 else posRatOfPair v0.1) /
           (posRatOfPair v0.1 + posRatOfPair v0.2)) := by
      refine mul_pos hpos_pmf ?_
      split_ifs <;> positivity
    have hsum : Summable fun v : (ℕ × ℕ) × (ℕ × ℕ) =>
        (ProbComp.eval (P (List.ofFn (Fin.init u), n)) v).toReal *
          ((if u (Fin.last m) then posRatOfPair v.2 else posRatOfPair v.1) /
           (posRatOfPair v.1 + posRatOfPair v.2)) := by
      refine Summable.of_nonneg_of_le (fun v => mul_nonneg ENNReal.toReal_nonneg (by
        have ha := posRatOfPair_pos v.1; have hb := posRatOfPair_pos v.2
        split_ifs <;> positivity)) (fun v => ?_)
        (Cslib.Probability.PMF.summable_toReal (ProbComp.eval (P (List.ofFn (Fin.init u), n))))
      have ha := posRatOfPair_pos v.1; have hb := posRatOfPair_pos v.2
      have hle : (if u (Fin.last m) then posRatOfPair v.2 else posRatOfPair v.1) /
          (posRatOfPair v.1 + posRatOfPair v.2) ≤ 1 := by
        split_ifs <;> rw [div_le_one (by linarith)] <;> linarith
      simpa using mul_le_mul_of_nonneg_left hle (ENNReal.toReal_nonneg :
        0 ≤ (ProbComp.eval (P (List.ofFn (Fin.init u), n)) v).toReal)
    exact lt_of_lt_of_le hterm_pos (hsum.le_tsum v0 fun v _ => mul_nonneg ENNReal.toReal_nonneg (by
      have ha := posRatOfPair_pos v.1; have hb := posRatOfPair_pos v.2
      split_ifs <;> positivity))

private lemma predictorWeightFin_eq_prod
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ) :
    ∀ m (u : BitString m),
      predictorWeightFin P n m u =
        ∏ i : Fin m, condProbOfPredictor P n (u i) ((List.ofFn u).take i.1)
  | 0, _ => by simp [predictorWeightFin]
  | m + 1, u => by
    rw [predictorWeightFin, predictorWeightFin_eq_prod P n m (Fin.init u),
      Fin.prod_univ_castSucc]
    have hsnoc : List.ofFn u = List.ofFn (Fin.init u) ++ [u (Fin.last m)] := by
      conv_lhs => rw [← Fin.snoc_init_self u, list_ofFn_snoc]
    have hinit : ∀ i : Fin m,
        condProbOfPredictor P n (Fin.init u i) ((List.ofFn (Fin.init u)).take i.1) =
          condProbOfPredictor P n (u i.castSucc) ((List.ofFn u).take i.castSucc.1) := by
      intro i
      have htake : (List.ofFn (Fin.init u)).take i.1 = (List.ofFn u).take i.1 := by
        rw [hsnoc, List.take_append_of_le_length (by simp)]
      rw [htake]; rfl
    have hlast : List.ofFn (Fin.init u) = (List.ofFn u).take (Fin.last m).1 := by
      rw [hsnoc, Fin.val_last, List.take_left' (by simp)]
    rw [Finset.prod_congr rfl fun i _ => hinit i, hlast]

private lemma sum_predictorWeightFin
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ) :
    ∀ m, ∑ u : BitString m, predictorWeightFin P n m u = 1
  | 0 => by simp [predictorWeightFin]
  | m + 1 => by
    let e : BitString m × Bool ≃ BitString (m + 1) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun u => (Fin.init u, u (Fin.last m))
        left_inv := fun ⟨v, b⟩ => Prod.ext (by dsimp; rw [Fin.init_snoc]) (by simp)
        right_inv := fun u => Fin.snoc_init_self u }
    rw [← Fintype.sum_equiv e (fun p => predictorWeightFin P n (m + 1) (e p))
      (fun u => predictorWeightFin P n (m + 1) u) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (v : BitString m) (b : Bool),
        predictorWeightFin P n (m + 1) (e (v, b)) =
          predictorWeightFin P n m v * condProbOfPredictor P n b (List.ofFn v) := by
      intro v b
      simp [e, predictorWeightFin]
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_bool, add_comm (condProbOfPredictor P n true _),
      condProbOfPredictor_add, mul_one]
    exact sum_predictorWeightFin P n m

/-- Distribution `D^P_m` over `BitString m` induced by a positive rational predictor `P`
(`sec_codingthm.tex:445`). -/
noncomputable def predictorDistBitString
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n m : ℕ) : PMF (BitString m) :=
  ⟨fun u => ENNReal.ofReal (predictorWeightFin P n m u), by
    have hsum_real : ∑ u : BitString m, predictorWeightFin P n m u = 1 :=
      sum_predictorWeightFin P n m
    have hsum_enn : ∑ u : BitString m, ENNReal.ofReal (predictorWeightFin P n m u) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => (predictorWeightFin_pos P n m u).le),
        hsum_real, ENNReal.ofReal_one]
    exact hsum_enn ▸ hasSum_fintype _⟩

private lemma predictorDistBitString_apply
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n m : ℕ) (u : BitString m) :
    predictorDistBitString P n m u = ENNReal.ofReal (predictorWeightFin P n m u) := rfl

/-- Induced distribution `D^P_m` over `List Bool` (`sec_codingthm.tex:445`), matching
`∏_{i=0}^{m-1} C_P(u_i | u_{[i]})` on `{0, 1}^m`. -/
noncomputable def predictorDist
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n m : ℕ) : PMF (List Bool) :=
  (predictorDistBitString P n m).map List.ofFn

theorem predictorDist_apply_ofFn
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n m : ℕ) (u : BitString m) :
    (predictorDist P n m (List.ofFn u)).toReal =
      ∏ i : Fin m, condProbOfPredictor P n (u i) ((List.ofFn u).take i.1) := by
  rw [predictorDist, PMF.map_apply, tsum_eq_single u]
  · simp only [↓reduceIte, predictorDistBitString_apply]
    rw [ENNReal.toReal_ofReal (predictorWeightFin_pos P n m u).le,
      predictorWeightFin_eq_prod]
  · intro v hv
    rw [ite_eq_right fun h => absurd (List.ofFn_injective h.symm) hv]

theorem mem_support_predictorDist_iff
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n m : ℕ) (x : List Bool) :
    x ∈ (predictorDist P n m).support ↔ x.length = m := by
  constructor
  · intro hx
    rw [predictorDist, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨u, _, rfl⟩
    simp
  · intro hlen
    rw [predictorDist, PMF.mem_support_map_iff]
    refine ⟨BitString.ofList m x, ?_, BitString.ofFn_ofList hlen⟩
    simp only [PMF.mem_support_iff, predictorDistBitString_apply, ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
    exact predictorWeightFin_pos P n m _

theorem predictorDist_map_headD_two
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ) :
    (((predictorDist P n 2).map fun x => x.headD false) true).toReal =
      condProbOfPredictor P n true [] := by
  classical
  have hmap : ((predictorDist P n 2).map fun x => x.headD false) =
      (predictorDistBitString P n 2).map fun u => u 0 := by
    rw [predictorDist, PMF.map_comp]
    congr 1
  rw [hmap, PMF.map_apply,
    ENNReal.tsum_toReal_eq (fun u => by split_ifs <;> simp [PMF.apply_ne_top]),
    tsum_fintype]
  let e : (Bool × Bool) ≃ BitString 2 :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun u => (u 0, u 1)
      left_inv := fun p => Prod.ext rfl rfl
      right_inv := fun u => by ext i; fin_cases i <;> rfl }
  have hsum_eq :
      (∑ b : BitString 2,
        (@ite ℝ≥0∞ (true = b 0) (Classical.propDecidable _)
          (predictorDistBitString P n 2 b) 0).toReal) =
        ∑ p : Bool × Bool,
          (@ite ℝ≥0∞ (true = (e p) 0) (Classical.propDecidable _)
            (predictorDistBitString P n 2 (e p)) 0).toReal :=
    (Fintype.sum_equiv e
      (fun p => (@ite ℝ≥0∞ (true = (e p) 0) (Classical.propDecidable _)
        (predictorDistBitString P n 2 (e p)) 0).toReal)
      (fun b => (@ite ℝ≥0∞ (true = b 0) (Classical.propDecidable _)
        (predictorDistBitString P n 2 b) 0).toReal)
      (fun _ => rfl)).symm
  rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hcalc : ∀ b0 b1 : Bool,
      (predictorDistBitString P n 2 (e (b0, b1))).toReal =
        condProbOfPredictor P n b0 [] * condProbOfPredictor P n b1 [b0] := by
    intro b0 b1
    rw [predictorDistBitString_apply, ENNReal.toReal_ofReal (predictorWeightFin_pos P n 2 _).le]
    simp [predictorWeightFin, Fin.init, Fin.last, List.ofFn_succ, e]
  have hf_add := condProbOfPredictor_add P n [true]
  have he0 : ∀ b0 b1 : Bool, (e (b0, b1) 0) = b0 := fun _ _ => rfl
  simp only [he0, ↓reduceIte]
  rw [ite_eq_right (by decide : ¬ (true = false)), ite_eq_right (by decide : ¬ (true = false)),
    ENNReal.toReal_zero, add_zero, add_zero, hcalc true false, hcalc true true, ← mul_add,
    add_comm (condProbOfPredictor P n true [true]), hf_add, mul_one]

/-! ### Section 2: Enumerating canonical uniform PPT predictors -/

private noncomputable def predEIn : List Bool × ℕ ↪ List Bool :=
  encPair encBits encUnary

private noncomputable def predEOut : (ℕ × ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encNat encNat)

private noncomputable def decodePredOut (w : List Bool) : (ℕ × ℕ) × (ℕ × ℕ) :=
  Function.invFun predEOut w

/-- Explicit enumeration of all candidate uniform PPT rational-pair predictors. Every `P` with
`IsPPTOn predEIn predEOut P` agrees in `ProbComp.eval` with `enumCanonPred e` for some `e`. -/
private noncomputable def enumCanonPred (e : ℕ) :
    List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let params : ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool :=
    (Encodable.decode e : Option (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool)).getD (((0, 0), (0, 0)), [])
  let c := params.1.1.1
  let d := params.1.1.2
  let C := params.1.2.1
  let D := params.1.2.2
  let hdr := params.2
  fun a =>
    (fun coins =>
      let w := encPair encBits encBits (coins, predEIn a)
      let res := universalTMRunFor (hdr ++ w) (C * (w.length + 1) ^ D)
      decodePredOut (res.getD [])) <$>
      BitString.sampleList (c * ((predEIn a).length + 1) ^ d)

private lemma exists_enumCanonPred_eq_eval
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ)))
    (hP : IsPPTOn predEIn predEOut P) :
    ∃ e : ℕ, ∀ a, ProbComp.eval (enumCanonPred e a) = ProbComp.eval (P a) := by
  obtain ⟨c, d, evaluate, heval, hlaw⟩ := hP.exists_polyTime_coin_evaluator
  obtain ⟨tFn, sFn, htPoly, hsPoly, k, State, hfin, tm, hcomp⟩ := heval
  obtain ⟨C, D, htBd⟩ := polynomiallyBounded_iff_le.mp htPoly
  have hfinFintype := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr : List Bool := frame (Universal.eDesc (Universal.desc eS Universal.eBit tm))
  let params : ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool := (((c, d), (C, D)), hdr)
  refine ⟨Encodable.encode params, fun a => ?_⟩
  apply PMF.map_injective predEOut.injective
  rw [hlaw a]
  dsimp only [enumCanonPred]
  have hdec :
      ((Encodable.decode (Encodable.encode params) :
        Option (((ℕ × ℕ) × (ℕ × ℕ)) × List Bool)).getD (((0, 0), (0, 0)), [])) = params := by
    simp
  rw [hdec, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp]
  dsimp only [params]
  refine PMF.map_congr_on_support _ _ _ fun coins hcoins => ?_
  let w : List Bool := encPair encBits encBits (coins, predEIn a)
  have hca := hcomp (coins, predEIn a)
  have htm_eq :
      universalTMRunFor (hdr ++ w) (C * (w.length + 1) ^ D) =
        some (evaluate coins (predEIn a)) := by
    rw [universalTMRunFor_frame_eDesc_append eS tm w (C * (w.length + 1) ^ D)]
    exact tm.mem_runFor_iff.mpr (hca.runFrom_of_le (htBd w.length))
  have hmem_supp :
      evaluate coins (predEIn a) ∈ ((ProbComp.eval (P a)).map predEOut).support := by
    rw [hlaw a, PMF.mem_support_map_iff]
    exact ⟨coins, hcoins, rfl⟩
  rw [PMF.mem_support_map_iff] at hmem_supp
  rcases hmem_supp with ⟨y, _, hy⟩
  change predEOut (decodePredOut ((universalTMRunFor (hdr ++ w)
    (C * (w.length + 1) ^ D)).getD [])) = evaluate coins (predEIn a)
  rw [htm_eq, Option.getD_some, decodePredOut, ← hy,
    Function.leftInverse_invFun predEOut.injective y]

/-! ### Section 3: Binary entropy calculus and concavity/IVT bounds -/

private noncomputable def binEnt (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

private lemma continuous_binEnt : Continuous binEnt :=
  (Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _

private lemma hasDerivAt_binEnt {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt binEnt (Real.log ((1 - p) / p) / Real.log 2) p := by
  have h1 : HasDerivAt Real.negMulLog (-Real.log p - 1) p := Real.hasDerivAt_negMulLog hp0
  have h2_inner : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => Real.negMulLog (1 - x))
      ((-Real.log (1 - p) - 1) * (-1)) p :=
    (Real.hasDerivAt_negMulLog (sub_ne_zero.mpr hp1.symm)).comp p h2_inner
  have hadd := (h1.add h2).div_const (Real.log 2)
  have hderiv : (-Real.log p - 1 + (-Real.log (1 - p) - 1) * (-1)) / Real.log 2 =
      Real.log ((1 - p) / p) / Real.log 2 := by
    rw [Real.log_div (sub_ne_zero.mpr hp1.symm) hp0]
    ring
  rw [hderiv] at hadd
  exact hadd

private lemma binEnt_one_div_sixteen_ge : 1 / 4 ≤ binEnt (1 / 16 : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.negMulLog (1 / 16 : ℝ) / Real.log 2 = 1 / 4 := by
    have hlog16 : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
      ring
    rw [Real.negMulLog, hlog16]
    field_simp
    norm_num
  have h2 : 0 ≤ Real.negMulLog (1 - 1 / 16 : ℝ) / Real.log 2 := by
    refine div_nonneg ?_ hlog2.le
    rw [Real.negMulLog]
    have hlog_nonpos : Real.log (1 - 1 / 16 : ℝ) ≤ 0 :=
      Real.log_nonpos (by norm_num) (by norm_num)
    nlinarith
  unfold binEnt
  rw [add_div]
  linarith

private lemma binEnt_one_div_eight_le : binEnt (1 / 8 : ℝ) ≤ 9 / 16 := by
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : Real.negMulLog (1 / 8 : ℝ) / Real.log 2 = 3 / 8 := by
    have hlog8 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      ring
    rw [Real.negMulLog, hlog8]
    field_simp
  have hlog78 : Real.log (8 / 7 : ℝ) ≤ 1 / 7 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 7)]
  have h2_num : Real.negMulLog (1 - 1 / 8 : ℝ) ≤ 1 / 8 := by
    have heq : Real.negMulLog (1 - 1 / 8 : ℝ) = (7 / 8 : ℝ) * Real.log (8 / 7 : ℝ) := by
      rw [Real.negMulLog, show (1 - 1 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    rw [heq]
    nlinarith
  have h2 : Real.negMulLog (1 - 1 / 8 : ℝ) / Real.log 2 ≤ 3 / 16 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold binEnt
  rw [add_div]
  linarith

private lemma binEnt_one_div_sixtyFour_le : binEnt (1 / 64 : ℝ) ≤ 1 / 4 := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : Real.negMulLog (1 / 64 : ℝ) / Real.log 2 = 3 / 32 := by
    have hlog64 : Real.log (1 / 64 : ℝ) = -6 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
      ring
    rw [Real.negMulLog, hlog64]
    field_simp
    norm_num
  have hlog64_63 : Real.log (64 / 63 : ℝ) ≤ 1 / 63 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64 / 63)]
  have h2_num : Real.negMulLog (1 - 1 / 64 : ℝ) ≤ 1 / 64 := by
    have heq : Real.negMulLog (1 - 1 / 64 : ℝ) = (63 / 64 : ℝ) * Real.log (64 / 63 : ℝ) := by
      rw [Real.negMulLog, show (1 - 1 / 64 : ℝ) = (64 / 63 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    rw [heq]
    nlinarith
  have h2 : Real.negMulLog (1 - 1 / 64 : ℝ) / Real.log 2 ≤ 1 / 32 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  unfold binEnt
  rw [add_div]
  linarith

private lemma binEnt_one_div_three_ge : 3 / 4 ≤ binEnt (1 / 3 : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : 3 * Real.negMulLog (1 / 3 : ℝ) + 3 * Real.negMulLog (1 - 1 / 3 : ℝ) =
      Real.log (27 / 4 : ℝ) := by
    rw [Real.negMulLog, Real.negMulLog,
      show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num,
      show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num,
      show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num,
      Real.log_inv, Real.log_inv]
    have hmul : Real.log (27 / 4 : ℝ) = Real.log 3 + 2 * Real.log (3 / 2 : ℝ) := by
      rw [show (27 / 4 : ℝ) = 3 * (3 / 2 : ℝ) ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    rw [hmul]
    ring
  have hpow : (2 : ℝ) ^ (9 : ℕ) ≤ (27 / 4 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog_cmp : 9 * Real.log 2 ≤ 4 * Real.log (27 / 4 : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at h1
  unfold binEnt
  rw [le_div_iff₀ hlog2]
  linarith

private lemma concaveOn_binEnt : ConcaveOn ℝ (Set.Icc 0 1) binEnt := by
  have hc1 : ConcaveOn ℝ (Set.Icc 0 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (Set.Icc_subset_Ici_self) (convex_Icc 0 1)
  have hc2 : ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ => Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hx' : (1 - x) ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith [hx.1, hx.2]
    have hy' : (1 - y) ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith [hy.1, hy.2]
    have hlin : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
      calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
        _ = 1 - (a * x + b * y) := by rw [hab]
    simpa [smul_eq_mul, hlin] using Real.concaveOn_negMulLog.2 hx' hy' ha hb hab
  have hlog2 : (0 : ℝ) ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hsum : ConcaveOn ℝ (Set.Icc 0 1) (fun x => Real.negMulLog x + Real.negMulLog (1 - x)) :=
    hc1.add hc2
  convert hsum.smul hlog2 using 1
  ext x
  simp [binEnt, div_eq_mul_inv, smul_eq_mul, mul_comm]

private lemma strictMonoOn_binEnt : StrictMonoOn binEnt (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    continuous_binEnt.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : x ≠ 1 := by linarith [hx.2]
  have hd := hasDerivAt_binEnt hx0 hx1
  rw [hd.deriv]
  refine div_pos (Real.log_pos ?_) (Real.log_pos (by norm_num))
  rw [one_lt_div hx.1]
  linarith [hx.2]

private lemma binEnt_sub_le_mul_abs {p c : ℝ} (hp_lo : 1 / 64 ≤ p) (hp_hi : p ≤ 1 / 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    binEnt c - binEnt p ≤ 6 * |c - p| := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p ≠ 1 := by linarith
  have hderiv : HasDerivAt binEnt (Real.log ((1 - p) / p) / Real.log 2) p :=
    hasDerivAt_binEnt hp0 hp1
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0, hc1⟩
  have hbound : binEnt c - binEnt p ≤ (Real.log ((1 - p) / p) / Real.log 2) * (c - p) := by
    rcases lt_trichotomy c p with hlt | rfl | hgt
    · have hle := concaveOn_binEnt.le_slope_of_hasDerivAt hc_mem hp_mem hlt hderiv
      rw [slope_def_field] at hle
      have hpos : 0 < p - c := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      linarith
    · simp
    · have hle := concaveOn_binEnt.slope_le_of_hasDerivAt hp_mem hc_mem hgt hderiv
      rw [slope_def_field] at hle
      have hpos : 0 < c - p := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
  have hratio_le : (1 - p) / p ≤ 64 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hratio_ge : 1 ≤ (1 - p) / p := by
    rw [one_le_div (by linarith)]
    linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hslope_nn : 0 ≤ Real.log ((1 - p) / p) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio_ge) hlog2.le
  have hslope_le : Real.log ((1 - p) / p) / Real.log 2 ≤ 6 := by
    rw [div_le_iff₀ hlog2]
    have hlog_le : Real.log ((1 - p) / p) ≤ Real.log 64 :=
      Real.log_le_log (by linarith) hratio_le
    have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  calc binEnt c - binEnt p
      ≤ (Real.log ((1 - p) / p) / Real.log 2) * (c - p) := hbound
    _ ≤ (Real.log ((1 - p) / p) / Real.log 2) * |c - p| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hslope_nn
    _ ≤ 6 * |c - p| := mul_le_mul_of_nonneg_right hslope_le (abs_nonneg _)

/-! ### Section 4: Diagonalized counterexample family `(D, ℓ := fun _ => 2, k := fun _ => 1)` -/

private noncomputable def twoPointPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : ∑ b : Bool, (if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right (by decide), add_comm,
        ← ENNReal.ofReal_add (by linarith) hp0, sub_add_cancel, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

private lemma twoPointPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    twoPointPMF p hp0 hp1 b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl

private lemma twoPointPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPointPMF p hp0 hp1 true).toReal = p := by
  rw [twoPointPMF_apply, ite_eq_left rfl, ENNReal.toReal_ofReal hp0]

private lemma twoPointPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPointPMF p hp0 hp1 false).toReal = 1 - p := by
  rw [twoPointPMF_apply, ite_eq_right (by decide), ENNReal.toReal_ofReal (by linarith)]

private noncomputable def ceGridPoint (n : ℕ) (j : Fin (n + 2)) : ℝ :=
  1 / 16 + (j.1 : ℝ) / (16 * ((n + 2 : ℕ) : ℝ))

private lemma ceGridPoint_mem_Icc (n : ℕ) (j : Fin (n + 2)) :
    ceGridPoint n j ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) := by
  unfold ceGridPoint
  have hden : (0 : ℝ) < 16 * ((n + 2 : ℕ) : ℝ) := by positivity
  have hj1 : (j.1 : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast j.isLt
  constructor
  · have : 0 ≤ (j.1 : ℝ) / (16 * ((n + 2 : ℕ) : ℝ)) := by positivity
    linarith
  · have hdiv : (j.1 : ℝ) / (16 * ((n + 2 : ℕ) : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      linarith
    linarith

private lemma exists_good_grid_index (n : ℕ) :
    ∃ j : Fin (n + 2), ∀ e ≤ n,
      1 / (32 * ((n + 2 : ℕ) : ℝ)) ≤
        |ceGridPoint n j - condProbOfPredictor (enumCanonPred e) n true []| := by
  classical
  let q : Fin (n + 1) → ℝ := fun e => condProbOfPredictor (enumCanonPred e.1) n true []
  let hit (e : Fin (n + 1)) : Finset (Fin (n + 2)) :=
    Finset.univ.filter fun j => |ceGridPoint n j - q e| < 1 / (32 * ((n + 2 : ℕ) : ℝ))
  have hcard_hit : ∀ e : Fin (n + 1), (hit e).card ≤ 1 := by
    intro e
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    rw [Finset.mem_filter] at hj₁ hj₂
    by_contra hne
    have hdiff_ge : 1 / (16 * ((n + 2 : ℕ) : ℝ)) ≤ |ceGridPoint n j₁ - ceGridPoint n j₂| := by
      have hden : (0 : ℝ) < 16 * ((n + 2 : ℕ) : ℝ) := by positivity
      have hsub : ceGridPoint n j₁ - ceGridPoint n j₂ =
          ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (16 * ((n + 2 : ℕ) : ℝ)) := by
        unfold ceGridPoint; ring
      rw [hsub, abs_div, abs_of_pos hden, div_le_div_iff₀ (by positivity) hden]
      have h1_le : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
        have hv : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · have hle : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have hle : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      nlinarith
    have htri : |ceGridPoint n j₁ - ceGridPoint n j₂| ≤
        |ceGridPoint n j₁ - q e| + |ceGridPoint n j₂ - q e| := by
      calc |ceGridPoint n j₁ - ceGridPoint n j₂|
          = |(ceGridPoint n j₁ - q e) - (ceGridPoint n j₂ - q e)| := by ring_nf
        _ ≤ |ceGridPoint n j₁ - q e| + |ceGridPoint n j₂ - q e| := abs_sub _ _
    have hsum_lt : |ceGridPoint n j₁ - q e| + |ceGridPoint n j₂ - q e| <
        1 / (16 * ((n + 2 : ℕ) : ℝ)) := by
      have h2 := add_lt_add hj₁.2 hj₂.2
      rw [show (1 : ℝ) / (32 * ((n + 2 : ℕ) : ℝ)) + 1 / (32 * ((n + 2 : ℕ) : ℝ)) =
        1 / (16 * ((n + 2 : ℕ) : ℝ)) by ring] at h2
      exact h2
    linarith
  let bad : Finset (Fin (n + 2)) := Finset.univ.biUnion hit
  have hbad_card : bad.card < (Finset.univ : Finset (Fin (n + 2))).card := by
    calc bad.card
        ≤ ∑ e : Fin (n + 1), (hit e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e : Fin (n + 1), 1 := Finset.sum_le_sum fun e _ => hcard_hit e
      _ = n + 1 := by simp
      _ < n + 2 := by omega
      _ = (Finset.univ : Finset (Fin (n + 2))).card := by simp
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  refine ⟨j, fun e he => ?_⟩
  by_contra hlt
  push Not at hlt
  apply hj
  rw [Finset.mem_biUnion]
  exact ⟨⟨e, Nat.lt_succ_of_le he⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hlt⟩⟩

private noncomputable def ceU (n : ℕ) : ℝ :=
  ceGridPoint n (exists_good_grid_index n).choose

private lemma ceU_mem_Icc (n : ℕ) : ceU n ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) :=
  ceGridPoint_mem_Icc n _

private lemma ceU_avoid (n e : ℕ) (he : e ≤ n) :
    1 / (32 * ((n + 2 : ℕ) : ℝ)) ≤ |ceU n - condProbOfPredictor (enumCanonPred e) n true []| :=
  (exists_good_grid_index n).choose_spec e he

private noncomputable def ceEps (n : ℕ) : ℝ :=
  1 / (4096 * ((n + 2 : ℕ) : ℝ) ^ 2)

private lemma ceEps_pos (n : ℕ) : 0 < ceEps n := by
  unfold ceEps; positivity

private lemma ceEps_le (n : ℕ) : ceEps n ≤ 1 / 16384 := by
  unfold ceEps
  have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private lemma exists_ceAlpha (n : ℕ) :
    ∃ α ∈ Set.Icc (1 / 64 : ℝ) (1 / 3), binEnt α = 1 - ceEps n - binEnt (ceU n) := by
  have hu := ceU_mem_Icc n
  have h116 : (1 / 16 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hu_half : ceU n ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h18 : (1 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hbu_lo : 1 / 4 ≤ binEnt (ceU n) :=
    binEnt_one_div_sixteen_ge.trans (strictMonoOn_binEnt.monotoneOn h116 hu_half hu.1)
  have hbu_hi : binEnt (ceU n) ≤ 9 / 16 :=
    (strictMonoOn_binEnt.monotoneOn hu_half h18 hu.2).trans binEnt_one_div_eight_le
  have heps := ceEps_le n
  have heps_pos := ceEps_pos n
  have htarget_lo : binEnt (1 / 64 : ℝ) ≤ 1 - ceEps n - binEnt (ceU n) := by
    linarith [binEnt_one_div_sixtyFour_le]
  have htarget_hi : 1 - ceEps n - binEnt (ceU n) ≤ binEnt (1 / 3 : ℝ) := by
    linarith [binEnt_one_div_three_ge]
  exact intermediate_value_Icc (by norm_num) continuous_binEnt.continuousOn ⟨htarget_lo, htarget_hi⟩

private noncomputable def ceAlpha (n : ℕ) : ℝ :=
  (exists_ceAlpha n).choose

private lemma ceAlpha_mem_Icc (n : ℕ) : ceAlpha n ∈ Set.Icc (1 / 64 : ℝ) (1 / 3) :=
  (exists_ceAlpha n).choose_spec.1

private lemma binEnt_ceAlpha (n : ℕ) :
    binEnt (ceAlpha n) = 1 - ceEps n - binEnt (ceU n) :=
  (exists_ceAlpha n).choose_spec.2

/-- Counterexample distribution family `ceDist n` over `{0, 1}^2`: first bit is `Bern(ceU n)`,
independent second bit is `Bern(ceAlpha n)`. -/
noncomputable def ceDist (n : ℕ) : PMF (List Bool) :=
  let hu := ceU_mem_Icc n
  let hα := ceAlpha_mem_Icc n
  (twoPointPMF (ceU n) (by linarith [hu.1]) (by linarith [hu.2])).bind fun b0 =>
    (twoPointPMF (ceAlpha n) (by linarith [hα.1]) (by linarith [hα.2])).map fun b1 => [b0, b1]

private lemma ceDist_eq_bind (n : ℕ) :
    ceDist n =
      (twoPointPMF (ceU n) (by linarith [(ceU_mem_Icc n).1]) (by linarith [(ceU_mem_Icc n).2])).bind
        fun b0 =>
          (twoPointPMF (ceAlpha n) (by linarith [(ceAlpha_mem_Icc n).1])
            (by linarith [(ceAlpha_mem_Icc n).2])).map fun b1 => [b0, b1] :=
  rfl

private lemma ceDist_support_len (n : ℕ) : ∀ x ∈ (ceDist n).support, x.length = 2 := by
  intro x hx
  rw [ceDist_eq_bind] at hx
  simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_map, Set.mem_image] at hx
  rcases hx with ⟨b0, _, b1, _, rfl⟩
  rfl

private lemma ceDist_pair_toReal (n : ℕ) (b0 b1 : Bool) :
    (ceDist n [b0, b1]).toReal =
      (if b0 then ceU n else 1 - ceU n) * (if b1 then ceAlpha n else 1 - ceAlpha n) := by
  have hu := ceU_mem_Icc n
  have hα := ceAlpha_mem_Icc n
  let p0 := twoPointPMF (ceU n) (by linarith [hu.1]) (by linarith [hu.2])
  let p1 := twoPointPMF (ceAlpha n) (by linarith [hα.1]) (by linarith [hα.2])
  have hbind : ceDist n [b0, b1] = p0 b0 * p1 b1 := by
    rw [ceDist_eq_bind, PMF.bind_apply, tsum_eq_single b0]
    · simp only [PMF.map_apply]
      rw [tsum_eq_single b1]
      · simp [p0, p1]
      · intro a1 ha1
        rw [ite_eq_right fun h => absurd (List.cons.inj h).2 (by simpa using ha1.symm)]
    · intro a0 ha0
      have hzero : (p1.map fun a1 => [a0, a1]) [b0, b1] = 0 := by
        rw [PMF.map_apply]
        simp [fun a1 => (show [b0, b1] ≠ [a0, a1] from fun h => ha0 (List.cons.inj h).1.symm)]
      rw [hzero, mul_zero]
  rw [hbind, ENNReal.toReal_mul]
  cases b0 <;> cases b1 <;>
    simp [p0, p1, twoPointPMF_true, twoPointPMF_false]

private lemma ceDist_headD (n : ℕ) :
    ((ceDist n).map fun x => x.headD false) true =
      ENNReal.ofReal (ceU n) := by
  have hu := ceU_mem_Icc n
  have hα := ceAlpha_mem_Icc n
  let p0 := twoPointPMF (ceU n) (by linarith [hu.1]) (by linarith [hu.2])
  let p1 := twoPointPMF (ceAlpha n) (by linarith [hα.1]) (by linarith [hα.2])
  rw [ceDist_eq_bind, PMF.map_bind]
  have hconst : (fun b0 => (p1.map fun b1 => [b0, b1]).map fun x => x.headD false) =
      fun b0 => PMF.pure b0 := by
    funext b0
    rw [PMF.map_comp]
    ext x
    simp only [Function.comp_def, PMF.map_apply, PMF.pure_apply, List.headD_cons]
    split_ifs with hx
    · subst hx
      simpa only [tsum_fintype, Fintype.sum_bool] using p1.tsum_coe
    · simp
  change (p0.bind fun b0 => (p1.map fun b1 => [b0, b1]).map fun x => x.headD false) true =
    ENNReal.ofReal (ceU n)
  rw [hconst, PMF.bind_pure, twoPointPMF_apply, ite_eq_left rfl]

private lemma ceDist_map_headD_toReal (n : ℕ) :
    (((ceDist n).map fun x => x.headD false) true).toReal = ceU n := by
  have hu := ceU_mem_Icc n
  rw [ceDist_headD n, ENNReal.toReal_ofReal (by linarith [hu.1])]

private lemma negMulLog_mul_div (a b : ℝ) :
    Real.negMulLog (a * b) / Real.log 2 =
      (a * Real.negMulLog b + b * Real.negMulLog a) / Real.log 2 := by
  rw [Real.negMulLog_mul]
  ring

private lemma ceDist_listEntropy (n : ℕ) :
    listEntropy 2 (ceDist n) = 1 - ceEps n := by
  rw [listEntropy_eq_sum (ceDist_support_len n)]
  let e : (Bool × Bool) ≃ BitString 2 :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun u => (u 0, u 1)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun u => by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e
    (fun p => Real.negMulLog ((ceDist n (List.ofFn (e p))).toReal) / Real.log 2)
    (fun u => Real.negMulLog ((ceDist n (List.ofFn u)).toReal) / Real.log 2)
    (fun _ => rfl)]
  have hlist : ∀ b0 b1 : Bool, List.ofFn (e (b0, b1)) = [b0, b1] := fun b0 b1 => by
    simp [e, List.ofFn_succ]
  simp_rw [hlist, ceDist_pair_toReal, Fintype.sum_prod_type, Fintype.sum_bool, negMulLog_mul_div]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsum : (ceU n * Real.negMulLog (ceAlpha n) + ceAlpha n * Real.negMulLog (ceU n)) /
        Real.log 2 +
      (ceU n * Real.negMulLog (1 - ceAlpha n) + (1 - ceAlpha n) * Real.negMulLog (ceU n)) /
        Real.log 2 +
      (((1 - ceU n) * Real.negMulLog (ceAlpha n) + ceAlpha n * Real.negMulLog (1 - ceU n)) /
          Real.log 2 +
        ((1 - ceU n) * Real.negMulLog (1 - ceAlpha n) +
          (1 - ceAlpha n) * Real.negMulLog (1 - ceU n)) / Real.log 2) =
      binEnt (ceU n) + binEnt (ceAlpha n) := by
    unfold binEnt
    ring
  linarith [hsum, binEnt_ceAlpha n]

/-! ### Section 5: Verification of the two counterexample properties -/

private lemma prefixNextBitDist_ceDist_apply (n : ℕ) (x : List Bool) (b : Bool) :
    ((prefixNextBitDist (ceDist n) 2 (by omega)) (x, b)).toReal =
      if x = [] then (1 / 2 : ℝ) * (if b then ceU n else 1 - ceU n)
      else if x = [false] then ((1 - ceU n) / 2) * (if b then ceAlpha n else 1 - ceAlpha n)
      else if x = [true] then (ceU n / 2) * (if b then ceAlpha n else 1 - ceAlpha n)
      else 0 := by
  classical
  have : Nonempty (Fin 2) := ⟨⟨0, by omega⟩⟩
  rw [prefixNextBitDist_eq, PMF.bind_apply,
    ENNReal.tsum_toReal_eq (fun _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    tsum_fintype, Fin.sum_univ_two]
  have hhalf : (((2 : ℕ) : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by simp
  have hterm0 :
      ((PMF.uniformOfFintype (Fin 2) 0) *
        ((ceDist n).map fun z => (z.take 0, z.getD 0 false)) (x, b)).toReal =
      if x = [] then (1 / 2 : ℝ) * (if b then ceU n else 1 - ceU n) else 0 := by
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fin, hhalf]
    have hmap0 :
        (((ceDist n).map fun z => (z.take 0, z.getD 0 false)) (x, b)).toReal =
          if x = [] then (if b then ceU n else 1 - ceU n) else 0 := by
      rw [PMF.map_apply,
        ENNReal.tsum_toReal_eq (fun z => by split_ifs <;> simp [PMF.apply_ne_top])]
      have hlen :
          (∑' a : List Bool,
            (@ite ℝ≥0∞ ((x, b) = (a.take 0, a.getD 0 false))
              (Classical.propDecidable _) (ceDist n a) 0).toReal) =
          ∑ u : BitString 2,
            (@ite ℝ≥0∞ ((x, b) = ((List.ofFn u).take 0, (List.ofFn u).getD 0 false))
              (Classical.propDecidable _) (ceDist n (List.ofFn u)) 0).toReal :=
        tsum_list_of_len_eq (m := 2) _ fun z hz => by
          have hnot : z ∉ (ceDist n).support := fun h => hz (ceDist_support_len n z h)
          have hdz : ceDist n z = 0 := ((ceDist n).apply_eq_zero_iff z).mpr hnot
          split_ifs <;> simp [hdz]
      rw [show (∑' a : List Bool, _) = _ from hlen]
      let e : (Bool × Bool) ≃ BitString 2 :=
        { toFun := fun p => ![p.1, p.2]
          invFun := fun u => (u 0, u 1)
          left_inv := fun ⟨a0, a1⟩ => rfl
          right_inv := fun u => by ext i; fin_cases i <;> rfl }
      trans ∑ p : Bool × Bool,
          (if (x, b) = ((List.ofFn (e p)).take 0, (List.ofFn (e p)).getD 0 false) then
            ceDist n (List.ofFn (e p)) else 0).toReal
      · convert (Fintype.sum_equiv e
          (fun p => (if (x, b) = ((List.ofFn (e p)).take 0, (List.ofFn (e p)).getD 0 false) then
            ceDist n (List.ofFn (e p)) else 0).toReal)
          (fun u => (if (x, b) = ((List.ofFn u).take 0, (List.ofFn u).getD 0 false) then
            ceDist n (List.ofFn u) else 0).toReal)
          (fun _ => rfl)).symm
      have hsimp : ∀ a0 a1 : Bool,
          List.ofFn (e (a0, a1)) = [a0, a1] := fun a0 a1 => by simp [e, List.ofFn_succ]
      simp_rw [hsimp, List.take_zero, List.getD_cons_zero, Fintype.sum_prod_type, Fintype.sum_bool]
      by_cases hx : x = []
      · subst hx
        cases b <;>
          simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            ENNReal.toReal_zero, add_zero, zero_add, ceDist_pair_toReal] <;> ring
      · simp [hx]
    rw [hmap0]
    split_ifs <;> ring
  have hterm1 :
      ((PMF.uniformOfFintype (Fin 2) 1) *
        ((ceDist n).map fun z => (z.take 1, z.getD 1 false)) (x, b)).toReal =
      if x = [false] then ((1 - ceU n) / 2) * (if b then ceAlpha n else 1 - ceAlpha n)
      else if x = [true] then (ceU n / 2) * (if b then ceAlpha n else 1 - ceAlpha n)
      else 0 := by
    rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fin, hhalf]
    have hmap1 :
        (((ceDist n).map fun z => (z.take 1, z.getD 1 false)) (x, b)).toReal =
          if x = [false] then (1 - ceU n) * (if b then ceAlpha n else 1 - ceAlpha n)
          else if x = [true] then ceU n * (if b then ceAlpha n else 1 - ceAlpha n)
          else 0 := by
      rw [PMF.map_apply,
        ENNReal.tsum_toReal_eq (fun z => by split_ifs <;> simp [PMF.apply_ne_top])]
      have hlen :
          (∑' a : List Bool,
            (@ite ℝ≥0∞ ((x, b) = (a.take 1, a.getD 1 false))
              (Classical.propDecidable _) (ceDist n a) 0).toReal) =
          ∑ u : BitString 2,
            (@ite ℝ≥0∞ ((x, b) = ((List.ofFn u).take 1, (List.ofFn u).getD 1 false))
              (Classical.propDecidable _) (ceDist n (List.ofFn u)) 0).toReal :=
        tsum_list_of_len_eq (m := 2) _ fun z hz => by
          have hnot : z ∉ (ceDist n).support := fun h => hz (ceDist_support_len n z h)
          have hdz : ceDist n z = 0 := ((ceDist n).apply_eq_zero_iff z).mpr hnot
          split_ifs <;> simp [hdz]
      rw [show (∑' a : List Bool, _) = _ from hlen]
      let e : (Bool × Bool) ≃ BitString 2 :=
        { toFun := fun p => ![p.1, p.2]
          invFun := fun u => (u 0, u 1)
          left_inv := fun ⟨a0, a1⟩ => rfl
          right_inv := fun u => by ext i; fin_cases i <;> rfl }
      trans ∑ p : Bool × Bool,
          (if (x, b) = ((List.ofFn (e p)).take 1, (List.ofFn (e p)).getD 1 false) then
            ceDist n (List.ofFn (e p)) else 0).toReal
      · convert (Fintype.sum_equiv e
          (fun p => (if (x, b) = ((List.ofFn (e p)).take 1, (List.ofFn (e p)).getD 1 false) then
            ceDist n (List.ofFn (e p)) else 0).toReal)
          (fun u => (if (x, b) = ((List.ofFn u).take 1, (List.ofFn u).getD 1 false) then
            ceDist n (List.ofFn u) else 0).toReal)
          (fun _ => rfl)).symm
      have hsimp : ∀ a0 a1 : Bool,
          List.ofFn (e (a0, a1)) = [a0, a1] := fun a0 a1 => by simp [e, List.ofFn_succ]
      simp_rw [hsimp, Fintype.sum_prod_type, Fintype.sum_bool]
      by_cases hx0 : x = [false]
      · subst hx0
        cases b <;>
          simp only [List.take_succ_cons, List.take_zero, List.getD_cons_succ,
            List.getD_cons_zero, Prod.mk.injEq, List.cons.injEq, Bool.false_eq_true,
            Bool.true_eq_false, true_and, and_true, false_and, ↓reduceIte,
            ENNReal.toReal_zero, add_zero, zero_add, ceDist_pair_toReal]
      · by_cases hx1 : x = [true]
        · subst hx1
          cases b <;>
            simp only [List.take_succ_cons, List.take_zero, List.getD_cons_succ,
              List.getD_cons_zero, Prod.mk.injEq, List.cons.injEq, Bool.true_eq_false,
              Bool.false_eq_true, true_and, and_true, false_and, ↓reduceIte,
              ENNReal.toReal_zero, add_zero, zero_add, ceDist_pair_toReal]
        · simp [hx0, hx1]
    rw [hmap1]
    split_ifs <;> ring
  rw [Fin.val_zero, Fin.val_one, hterm0, hterm1]
  by_cases h0 : x = []
  · simp [h0]
  · by_cases h1 : x = [false]
    · simp [h1]
    · by_cases h2 : x = [true]
      · simp [h2]
      · simp [h0, h1, h2]

private lemma not_uniformNextBitPseudoentropy_ceDist :
    ¬ UniformNextBitPseudoentropy ceDist (fun _ => 2) (fun _ => by omega) (fun _ => 1) := by
  intro hpseudo
  let p : Polynomial ℕ := Polynomial.C 32768 * (Polynomial.X + 2) ^ 2
  have hp_pos : ∀ n, 0 < p.eval n := fun n => by simp [p]
  obtain ⟨C, hC_ent, hC_ind⟩ := hpseudo p hp_pos
  let T0 : (List Bool × Bool) × ℕ → ProbComp Bool := fun a =>
    pure (decide (a.1.1 = [] ∧ a.1.2 = true))
  let T1 : (List Bool × Bool) × ℕ → ProbComp Bool := fun a =>
    pure (decide (a.1.1 = [false] ∧ a.1.2 = true))
  let T2 : (List Bool × Bool) × ℕ → ProbComp Bool := fun a =>
    pure (decide (a.1.1 = [true] ∧ a.1.2 = true))
  let encIn := encPair (encPair encBits encBool) encUnary
  have ha_x : ComputableInPolyTime (fun a : (List Bool × Bool) × ℕ => a.1.1) encIn encBits := by
    fun_prop
  have ha_b : ComputableInPolyTime (fun a : (List Bool × Bool) × ℕ => a.1.2) encIn encBool := by
    fun_prop
  have hb_tr := ha_b.decide_eq' (ComputableInPolyTime.const true)
  have hT0_ppt : IsPPTOn encIn encBool T0 := by
    have hand := ComputableInPolyTime.bool_and.comp ((ha_x.decide_eq' (.const [])).prod hb_tr)
    exact (hand.isPPTOn).congr fun a => by
      dsimp [T0]; cases h1 : decide (a.1.1 = []) <;> cases h2 : decide (a.1.2 = true) <;>
        simp_all
  have hT1_ppt : IsPPTOn encIn encBool T1 := by
    have hand := ComputableInPolyTime.bool_and.comp
      ((ha_x.decide_eq' (.const [false])).prod hb_tr)
    exact (hand.isPPTOn).congr fun a => by
      dsimp [T1]; cases h1 : decide (a.1.1 = [false]) <;> cases h2 : decide (a.1.2 = true) <;>
        simp_all
  have hT2_ppt : IsPPTOn encIn encBool T2 := by
    have hand := ComputableInPolyTime.bool_and.comp
      ((ha_x.decide_eq' (.const [true])).prod hb_tr)
    exact (hand.isPPTOn).congr fun a => by
      dsimp [T2]; cases h1 : decide (a.1.1 = [true]) <;> cases h2 : decide (a.1.2 = true) <;>
        simp_all
  let q : Polynomial ℕ := Polynomial.C 1000000 * (Polynomial.X + 2) ^ 2
  have hq_pos : ∀ n, 0 < q.eval n := fun n => by simp [q]
  have hev0 := hC_ind T0 hT0_ppt q hq_pos
  have hev1 := hC_ind T1 hT1_ppt q hq_pos
  have hev2 := hC_ind T2 hT2_ppt q hq_pos
  obtain ⟨n, hn0, hn1, hn2⟩ := (hev0.and (hev1.and hev2)).exists
  let XBn := prefixNextBitDist (ceDist n) 2 (by omega)
  let Xn := XBn.map Prod.fst
  have hXn_apply : ∀ x : List Bool,
      (Xn x).toReal =
        if x = [] then 1 / 2
        else if x = [false] then (1 - ceU n) / 2
        else if x = [true] then ceU n / 2
        else 0 := by
    intro x
    have hmap : Xn x = XBn (x, false) + XBn (x, true) := by
      dsimp only [Xn]
      rw [PMF.map_apply]
      rw [tsum_eq_sum (s := ({(x, false), (x, true)} : Finset (List Bool × Bool)))
        (fun z hz => by
          rcases z with ⟨z1, z2⟩
          by_cases hxz : x = z1
          · exfalso; apply hz; subst hxz; cases z2 <;> simp
          · simp [hxz])]
      rw [Finset.sum_pair (show (x, false) ≠ (x, true) by simp)]
      simp
    rw [hmap, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      prefixNextBitDist_ceDist_apply, prefixNextBitDist_ceDist_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hx0 : x = []
    · simp [hx0]; ring
    · by_cases hx1 : x = [false]
      · simp [hx1]; ring
      · by_cases hx2 : x = [true]
        · simp [hx2]; ring
        · simp [hx0, hx1, hx2]
  have hC_ent_n :
      (1 : ℝ) / 2 - 1 / ((p.eval n : ℕ) : ℝ) ≤
        ∑' x, (Xn x).toReal *
          ((Real.negMulLog (C n x false).toReal + Real.negMulLog (C n x true).toReal) /
            Real.log 2) := by
    have hraw := hC_ent n
    dsimp only [XBn, Xn] at hraw ⊢
    simpa only [one_div, Nat.cast_ofNat] using hraw
  let c0 : ℝ := (C n [] true).toReal
  let c1 : ℝ := (C n [false] true).toReal
  let c2 : ℝ := (C n [true] true).toReal
  have hc_sum : ∀ x : List Bool, (C n x false).toReal + (C n x true).toReal = 1 := by
    intro x
    have h := PMF.sum_toReal (C n x)
    rwa [Fintype.sum_bool, add_comm] at h
  have hc_ent : ∀ x : List Bool,
      (Real.negMulLog (C n x false).toReal + Real.negMulLog (C n x true).toReal) / Real.log 2 =
        binEnt (C n x true).toReal := by
    intro x
    have hfl : (C n x false).toReal = 1 - (C n x true).toReal := by linarith [hc_sum x]
    rw [binEnt, hfl, add_comm]
  have htsum_C :
      (∑' x, (Xn x).toReal *
        ((Real.negMulLog (C n x false).toReal + Real.negMulLog (C n x true).toReal) /
          Real.log 2)) =
      (1 / 2 : ℝ) * binEnt c0 + ((1 - ceU n) / 2) * binEnt c1 + (ceU n / 2) * binEnt c2 := by
    rw [tsum_eq_sum (s := ({[], [false], [true]} : Finset (List Bool))) fun x hx => by
      have h0 : x ≠ [] := fun h => hx (by simp [h])
      have h1 : x ≠ [false] := fun h => hx (by simp [h])
      have h2 : x ≠ [true] := fun h => hx (by simp [h])
      simp [hXn_apply, h0, h1, h2]]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [hXn_apply [], hXn_apply [false], hXn_apply [true], hc_ent [], hc_ent [false],
      hc_ent [true]]
    simp only [↓reduceIte, show ([false] : List Bool) ≠ [] by decide,
      show ([true] : List Bool) ≠ [] by decide,
      show ([true] : List Bool) ≠ [false] by decide]
    dsimp only [c0, c1, c2]
    ring
  have htrue_ent :
      (1 / 2 : ℝ) * binEnt (ceU n) + ((1 - ceU n) / 2) * binEnt (ceAlpha n) +
        (ceU n / 2) * binEnt (ceAlpha n) =
      1 / 2 - ceEps n / 2 := by
    have heq : (1 / 2 : ℝ) * binEnt (ceU n) + ((1 - ceU n) / 2) * binEnt (ceAlpha n) +
        (ceU n / 2) * binEnt (ceAlpha n) =
        (1 / 2 : ℝ) * (binEnt (ceU n) + binEnt (ceAlpha n)) := by ring
    rw [heq, binEnt_ceAlpha]
    ring
  have hp_val : 1 / ((p.eval n : ℕ) : ℝ) = ceEps n / 8 := by
    have hp_nat : p.eval n = 32768 * (n + 2) ^ 2 := by
      simp [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hp_nat, ceEps]
    push_cast
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp
    norm_num
  have hgap_sum :
      3 * ceEps n / 8 ≤
        (1 / 2 : ℝ) * (binEnt c0 - binEnt (ceU n)) +
          ((1 - ceU n) / 2) * (binEnt c1 - binEnt (ceAlpha n)) +
          (ceU n / 2) * (binEnt c2 - binEnt (ceAlpha n)) := by
    linarith [hC_ent_n, htsum_C, htrue_ent, hp_val]
  have hT_bind : ∀ (t : List Bool × Bool → Bool) (x0 : List Bool),
      (∀ xb, t xb = true ↔ xb = (x0, true)) →
      |((XBn.bind fun xb => ProbComp.eval (pure (t xb))) true).toReal -
       (((Xn.bind fun x => (C n x).map fun b => (x, b)).bind
          fun xc => ProbComp.eval (pure (t xc))) true).toReal| =
      |(XBn (x0, true)).toReal - (Xn x0).toReal * (C n x0 true).toReal| := by
    intro t x0 ht
    have ht0 : t (x0, true) = true := (ht (x0, true)).mpr rfl
    have hL : (XBn.bind fun xb => ProbComp.eval (pure (t xb))) true = XBn (x0, true) := by
      rw [PMF.bind_apply, tsum_eq_single (x0, true)]
      · simp only [ProbComp.eval_pure, PMF.pure_apply, ht0, ↓reduceIte, mul_one]
      · intro xb hxb
        have htf : t xb = false := Bool.eq_false_iff.mpr fun h => hxb ((ht xb).mp h)
        simp only [ProbComp.eval_pure, PMF.pure_apply, htf, Bool.true_eq_false, ↓reduceIte,
          mul_zero]
    have hR :
        ((Xn.bind fun x => (C n x).map fun b => (x, b)).bind
          fun xc => ProbComp.eval (pure (t xc))) true =
        Xn x0 * C n x0 true := by
      rw [PMF.bind_apply, tsum_eq_single (x0, true)]
      · have hxc : (Xn.bind fun x => (C n x).map fun b => (x, b)) (x0, true) =
            Xn x0 * C n x0 true := by
          rw [PMF.bind_apply, tsum_eq_single x0]
          · simp
          · intro x hx
            have hm : ((C n x).map fun b => (x, b)) (x0, true) = 0 := by
              rw [PMF.map_apply]
              simp [fun b => (show (x0, true) ≠ (x, b) from fun h => hx (Prod.mk.inj h).1.symm)]
            simp [hm]
        rw [hxc]
        simp only [ProbComp.eval_pure, PMF.pure_apply, ht0, ↓reduceIte, mul_one]
      · intro xc hxc
        have htf : t xc = false := Bool.eq_false_iff.mpr fun h => hxc ((ht xc).mp h)
        simp only [ProbComp.eval_pure, PMF.pure_apply, htf, Bool.true_eq_false, ↓reduceIte,
          mul_zero]
    rw [hL, hR, ENNReal.toReal_mul]
  have hT0_val : (1 / 2 : ℝ) * |c0 - ceU n| ≤ 1 / ((q.eval n : ℕ) : ℝ) := by
    have h := hT_bind (fun xb => decide (xb.1 = [] ∧
      xb.2 = true)) [] (fun xb => by simp [Prod.ext_iff])
    have h1 := hn0
    dsimp only [T0] at h1
    change |((XBn.bind fun xb => ProbComp.eval (pure (decide (xb.1 = [] ∧ xb.2 = true))))
        true).toReal -
      (((Xn.bind fun x => (C n x).map fun b => (x, b)).bind fun xc =>
        ProbComp.eval (pure (decide (xc.1 = [] ∧ xc.2 = true)))) true).toReal| ≤
      1 / ((q.eval n : ℕ) : ℝ) at h1
    rw [h, prefixNextBitDist_ceDist_apply, hXn_apply []] at h1
    simp only [↓reduceIte] at h1
    change |1 / 2 * ceU n - 1 / 2 * c0| ≤ 1 / ((q.eval n : ℕ) : ℝ) at h1
    rw [show (1 / 2 : ℝ) * ceU n - (1 / 2 : ℝ) * c0 =
        -((1 / 2 : ℝ) * (c0 - ceU n)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
    exact h1
  have hT1_val : ((1 - ceU n) / 2) * |c1 - ceAlpha n| ≤ 1 / ((q.eval n : ℕ) : ℝ) := by
    have h := hT_bind (fun xb => decide (xb.1 = [false] ∧ xb.2 = true)) [false]
      (fun xb => by simp [Prod.ext_iff])
    have h1 := hn1
    dsimp only [T1] at h1
    change |((XBn.bind fun xb =>
        ProbComp.eval (pure (decide (xb.1 = [false] ∧ xb.2 = true)))) true).toReal -
      (((Xn.bind fun x => (C n x).map fun b => (x, b)).bind fun xc =>
        ProbComp.eval (pure (decide (xc.1 = [false] ∧ xc.2 = true)))) true).toReal| ≤
      1 / ((q.eval n : ℕ) : ℝ) at h1
    rw [h, prefixNextBitDist_ceDist_apply, hXn_apply [false]] at h1
    simp only [show ([false] : List Bool) ≠ [] by decide, ↓reduceIte] at h1
    change |(1 - ceU n) / 2 * ceAlpha n - (1 - ceU n) / 2 * c1| ≤
      1 / ((q.eval n : ℕ) : ℝ) at h1
    have hu := ceU_mem_Icc n
    rw [show ((1 - ceU n) / 2) * ceAlpha n - ((1 - ceU n) / 2) * c1 =
        -(((1 - ceU n) / 2) * (c1 - ceAlpha n)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by linarith [hu.2] : 0 ≤ (1 - ceU n) / 2)] at h1
    exact h1
  have hT2_val : (ceU n / 2) * |c2 - ceAlpha n| ≤ 1 / ((q.eval n : ℕ) : ℝ) := by
    have h := hT_bind (fun xb => decide (xb.1 = [true] ∧ xb.2 = true)) [true]
      (fun xb => by simp [Prod.ext_iff])
    have h1 := hn2
    dsimp only [T2] at h1
    change |((XBn.bind fun xb =>
        ProbComp.eval (pure (decide (xb.1 = [true] ∧ xb.2 = true)))) true).toReal -
      (((Xn.bind fun x => (C n x).map fun b => (x, b)).bind fun xc =>
        ProbComp.eval (pure (decide (xc.1 = [true] ∧ xc.2 = true)))) true).toReal| ≤
      1 / ((q.eval n : ℕ) : ℝ) at h1
    rw [h, prefixNextBitDist_ceDist_apply, hXn_apply [true]] at h1
    simp only [show ([true] : List Bool) ≠ [] by decide,
      show ([true] : List Bool) ≠ [false] by decide, ↓reduceIte] at h1
    change |ceU n / 2 * ceAlpha n - ceU n / 2 * c2| ≤ 1 / ((q.eval n : ℕ) : ℝ) at h1
    have hu := ceU_mem_Icc n
    rw [show (ceU n / 2) * ceAlpha n - (ceU n / 2) * c2 =
        -((ceU n / 2) * (c2 - ceAlpha n)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by linarith [hu.1] : 0 ≤ ceU n / 2)] at h1
    exact h1
  have hu := ceU_mem_Icc n
  have hα := ceAlpha_mem_Icc n
  have hb0 : binEnt c0 - binEnt (ceU n) ≤ 6 * |c0 - ceU n| :=
    binEnt_sub_le_mul_abs (by linarith [hu.1]) (by linarith [hu.2])
      ENNReal.toReal_nonneg (PMF.toReal_apply_le_one _ _)
  have hb1 : binEnt c1 - binEnt (ceAlpha n) ≤ 6 * |c1 - ceAlpha n| :=
    binEnt_sub_le_mul_abs hα.1 (by linarith [hα.2])
      ENNReal.toReal_nonneg (PMF.toReal_apply_le_one _ _)
  have hb2 : binEnt c2 - binEnt (ceAlpha n) ≤ 6 * |c2 - ceAlpha n| :=
    binEnt_sub_le_mul_abs hα.1 (by linarith [hα.2])
      ENNReal.toReal_nonneg (PMF.toReal_apply_le_one _ _)
  have h0 : (1 / 2 : ℝ) * (binEnt c0 - binEnt (ceU n)) ≤ 6 / ((q.eval n : ℕ) : ℝ) := by
    calc (1 / 2 : ℝ) * (binEnt c0 - binEnt (ceU n))
        ≤ (1 / 2 : ℝ) * (6 * |c0 - ceU n|) := mul_le_mul_of_nonneg_left hb0 (by norm_num)
      _ = 6 * ((1 / 2 : ℝ) * |c0 - ceU n|) := by ring
      _ ≤ 6 * (1 / ((q.eval n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hT0_val (by norm_num)
      _ = 6 / ((q.eval n : ℕ) : ℝ) := by ring
  have h1 : ((1 - ceU n) / 2) * (binEnt c1 - binEnt (ceAlpha n)) ≤ 6 / ((q.eval n : ℕ) : ℝ) := by
    calc ((1 - ceU n) / 2) * (binEnt c1 - binEnt (ceAlpha n))
        ≤ ((1 - ceU n) / 2) * (6 * |c1 - ceAlpha n|) :=
          mul_le_mul_of_nonneg_left hb1 (by linarith [hu.2])
      _ = 6 * (((1 - ceU n) / 2) * |c1 - ceAlpha n|) := by ring
      _ ≤ 6 * (1 / ((q.eval n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hT1_val (by norm_num)
      _ = 6 / ((q.eval n : ℕ) : ℝ) := by ring
  have h2 : (ceU n / 2) * (binEnt c2 - binEnt (ceAlpha n)) ≤ 6 / ((q.eval n : ℕ) : ℝ) := by
    calc (ceU n / 2) * (binEnt c2 - binEnt (ceAlpha n))
        ≤ (ceU n / 2) * (6 * |c2 - ceAlpha n|) :=
          mul_le_mul_of_nonneg_left hb2 (by linarith [hu.1])
      _ = 6 * ((ceU n / 2) * |c2 - ceAlpha n|) := by ring
      _ ≤ 6 * (1 / ((q.eval n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hT2_val (by norm_num)
      _ = 6 / ((q.eval n : ℕ) : ℝ) := by ring
  have hq_nat : q.eval n = 1000000 * (n + 2) ^ 2 := by
    simp [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  have hcmp : 18 / ((q.eval n : ℕ) : ℝ) < 3 * ceEps n / 8 := by
    have hq_r : ((q.eval n : ℕ) : ℝ) = 1000000 * ((n : ℝ) + 2) ^ 2 := by
      rw [hq_nat]; push_cast; ring
    have hce_r : 3 * ceEps n / 8 = 3 / (32768 * ((n : ℝ) + 2) ^ 2) := by
      rw [ceEps]; push_cast; field_simp; ring
    have hn_pos : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
    rw [hq_r, hce_r, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hadd6 : 6 / ((q.eval n : ℕ) : ℝ) + 6 / ((q.eval n : ℕ) : ℝ) +
      6 / ((q.eval n : ℕ) : ℝ) = 18 / ((q.eval n : ℕ) : ℝ) := by ring
  linarith [hgap_sum, h0, h1, h2, hadd6, hcmp]

/-! ### Section 6: Public counterexample witness and refutation of `l:HMS-tech` -/

/-- Explicit witness refuting `l:HMS-tech` (`sec_codingthm.tex:448-451`): `ceDist` over `{0, 1}^2`
lacks uniform next-bit pseudoentropy `1`, yet every uniform strict PPT predictor `P` has strictly
larger KL divergence than `1 - listEntropy 2 (ceDist n)` for all sufficiently large `n`. -/
theorem hmsTech_nonvacuous :
    let _ : MeasurableSpace (List Bool) := ⊤
    (∀ n x, x ∈ (ceDist n).support → x.length = 2) ∧
    ¬ UniformNextBitPseudoentropy ceDist (fun _ => 2) (fun _ => by omega) (fun _ => 1) ∧
    ∀ P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ)),
      IsPPTOn (encPair encBits encUnary)
        (encPair (encPair encNat encNat) (encPair encNat encNat)) P →
      ∀ᶠ n in atTop,
        (1 : ℝ) - listEntropy 2 (ceDist n) <
          (klDiv (ceDist n).toMeasure (predictorDist P n 2).toMeasure).toReal := by
  intro instM
  let instD : DiscreteMeasurableSpace (List Bool) := ⟨fun _ => trivial⟩
  refine ⟨ceDist_support_len, not_uniformNextBitPseudoentropy_ceDist, fun P hP => ?_⟩
  obtain ⟨e, he⟩ := exists_enumCanonPred_eq_eval P hP
  filter_upwards [eventually_ge_atTop e] with n hne
  have hcond_eq : condProbOfPredictor P n true [] =
      condProbOfPredictor (enumCanonPred e) n true [] := by
    rw [condProbOfPredictor_eq, condProbOfPredictor_eq]
    simp_rw [he]
  have hdist_ge :
      1 / (32 * ((n + 2 : ℕ) : ℝ)) ≤
        dist ((ceDist n).map fun x => x.headD false)
          ((predictorDist P n 2).map fun x => x.headD false) := by
    rw [PMF.dist_bool, ceDist_map_headD_toReal, predictorDist_map_headD_two, hcond_eq]
    exact ceU_avoid n e hne
  have hpinsker := PMF.ofReal_two_mul_dist_sq_le_klDiv
    ((ceDist n).map fun x => x.headD false)
    ((predictorDist P n 2).map fun x => x.headD false)
  have hdp := PMF.klDiv_toMeasure_map_le (ceDist n) (predictorDist P n 2) (fun x => x.headD false)
  have hkl_ge : ENNReal.ofReal (2 * (1 / (32 * ((n + 2 : ℕ) : ℝ))) ^ 2) ≤
      klDiv (ceDist n).toMeasure (predictorDist P n 2).toMeasure := by
    have hsq : 2 * (1 / (32 * ((n + 2 : ℕ) : ℝ))) ^ 2 ≤
        2 * dist ((ceDist n).map fun x => x.headD false)
          ((predictorDist P n 2).map fun x => x.headD false) ^ 2 := by
      gcongr
    exact (ENNReal.ofReal_le_ofReal hsq).trans (hpinsker.trans hdp)
  have hkl_ne_top : klDiv (ceDist n).toMeasure (predictorDist P n 2).toMeasure ≠ ⊤ := by
    have hce_back : ((ceDist n).map (BitString.ofList 2)).map List.ofFn = ceDist n := by
      rw [PMF.map_comp]
      exact (PMF.map_congr_on_support _ _ id fun x hx =>
        BitString.ofFn_ofList (ceDist_support_len n x hx)).trans (PMF.map_id _)
    have hpred_back : ((predictorDist P n 2).map (BitString.ofList 2)).map List.ofFn =
        predictorDist P n 2 := by
      rw [PMF.map_comp]
      exact (PMF.map_congr_on_support _ _ id fun x hx =>
        BitString.ofFn_ofList ((mem_support_predictorDist_iff P n 2 x).mp hx)).trans (PMF.map_id _)
    have hdp2 : klDiv (ceDist n).toMeasure (predictorDist P n 2).toMeasure ≤
        klDiv ((ceDist n).map (BitString.ofList 2)).toMeasure
          ((predictorDist P n 2).map (BitString.ofList 2)).toMeasure := by
      conv_lhs => rw [← hce_back, ← hpred_back]
      exact PMF.klDiv_toMeasure_map_le _ _ List.ofFn
    have hfin : klDiv ((ceDist n).map (BitString.ofList 2)).toMeasure
        ((predictorDist P n 2).map (BitString.ofList 2)).toMeasure ≠ ⊤ := by
      rw [PMF.klDiv_toMeasure_ne_top_iff]
      intro u _
      rw [PMF.mem_support_map_iff]
      exact ⟨List.ofFn u, (mem_support_predictorDist_iff P n 2 _).mpr List.length_ofFn,
        BitString.ofList_ofFn u⟩
    exact ne_top_of_le_ne_top hfin hdp2
  have hkl_real : 2 * (1 / (32 * ((n + 2 : ℕ) : ℝ))) ^ 2 ≤
      (klDiv (ceDist n).toMeasure (predictorDist P n 2).toMeasure).toReal := by
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (1 / (32 * ((n + 2 : ℕ) : ℝ))) ^ 2)]
    exact ENNReal.toReal_mono hkl_ne_top hkl_ge
  rw [ceDist_listEntropy]
  have hlt : 1 - (1 - ceEps n) < 2 * (1 / (32 * ((n + 2 : ℕ) : ℝ))) ^ 2 := by
    unfold ceEps
    have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
    rw [show (1 : ℝ) - (1 - 1 / (4096 * ((n + 2 : ℕ) : ℝ) ^ 2)) =
        1 / (4096 * ((n + 2 : ℕ) : ℝ) ^ 2) by ring,
      show 2 * (1 / (32 * ((n + 2 : ℕ) : ℝ))) ^ 2 =
        1 / (512 * ((n + 2 : ℕ) : ℝ) ^ 2) by ring]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hlt.trans_le hkl_real

/-- Refutation of Lemma `l:HMS-tech` (`sec_codingthm.tex:448-451`) in natural-log KL units. -/
theorem disprove_HMS_tech :
    let _ : MeasurableSpace (List Bool) := ⊤
    ¬ (∀ (D : ℕ → PMF (List Bool)) (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n) (k : ℕ → ℝ),
      (∀ n x, x ∈ (D n).support → x.length = ℓ n) →
      ¬ UniformNextBitPseudoentropy D ℓ hℓ k →
      ∃ P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ)),
        IsPPTOn (encPair encBits encUnary)
          (encPair (encPair encNat encNat) (encPair encNat encNat)) P ∧
        ∃ᶠ n in atTop,
          (klDiv (D n).toMeasure (predictorDist P n (ℓ n)).toMeasure).toReal ≤
            k n - listEntropy (ℓ n) (D n)) := by
  intro _inst h
  obtain ⟨P, hP, hfreq⟩ := h ceDist (fun _ => 2) (fun _ => by omega) (fun _ => 1)
    ceDist_support_len not_uniformNextBitPseudoentropy_ceDist
  obtain ⟨n, hle, hlt⟩ := (hfreq.and_eventually (hmsTech_nonvacuous.2.2 P hP)).exists
  linarith

/-- Refutation of Lemma `l:HMS-tech` (`sec_codingthm.tex:448-451`) in base-2 KL units. -/
theorem disprove_HMS_tech_bits :
    let _ : MeasurableSpace (List Bool) := ⊤
    ¬ (∀ (D : ℕ → PMF (List Bool)) (ℓ : ℕ → ℕ) (hℓ : ∀ n, 0 < ℓ n) (k : ℕ → ℝ),
      (∀ n x, x ∈ (D n).support → x.length = ℓ n) →
      ¬ UniformNextBitPseudoentropy D ℓ hℓ k →
      ∃ P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ)),
        IsPPTOn (encPair encBits encUnary)
          (encPair (encPair encNat encNat) (encPair encNat encNat)) P ∧
        ∃ᶠ n in atTop,
          klDivBits (D n) (predictorDist P n (ℓ n)) ≤ k n - listEntropy (ℓ n) (D n)) := by
  intro _inst h
  obtain ⟨P, hP, hfreq⟩ := h ceDist (fun _ => 2) (fun _ => by omega) (fun _ => 1)
    ceDist_support_len not_uniformNextBitPseudoentropy_ceDist
  obtain ⟨n, hle, hlt⟩ := (hfreq.and_eventually (hmsTech_nonvacuous.2.2 P hP)).exists
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hkl_nn : 0 ≤ (klDiv (ceDist n).toMeasure (predictorDist P n 2).toMeasure).toReal :=
    ENNReal.toReal_nonneg
  have hbits_ge : (klDiv (ceDist n).toMeasure (predictorDist P n 2).toMeasure).toReal ≤
      klDivBits (ceDist n) (predictorDist P n 2) := by
    rw [klDivBits_eq]
    exact (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right hkl_nn hlog2_lt.le)
  linarith

end Papers.arxiv_2409_12744
