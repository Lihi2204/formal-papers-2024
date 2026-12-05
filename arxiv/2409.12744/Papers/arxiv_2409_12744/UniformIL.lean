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


public import Papers.arxiv_2409_12744.DistInverterSampler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.ClosedForm


/-!
# Uniform Impagliazzo-Luby Distributional Inversion
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
  Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Reindexed Inverter and Uniform Impagliazzo–Luby Inversion -/

private lemma core_take_sched_eq (P : ILParams) (M : ℕ) (x : List Bool) :
    P.core M (x.take (P.sched M)) = P.core M x := by
  have h1 : P.wI M ≤ P.sched M := by rw [ILParams.sched_eq]; omega
  have h2 : P.wI M + P.wK M ≤ P.sched M := by rw [ILParams.sched_eq]; omega
  have h3 : P.wI M + P.wK M + P.rLenM M ≤ P.sched M := by rw [ILParams.sched_eq]; omega
  have h4 : P.wI M + P.wK M + P.rLenM M + P.seedLenR M ≤ P.sched M := by
    rw [ILParams.sched_eq]; omega
  have hdI : P.decodeIdx M (x.take (P.sched M)) = P.decodeIdx M x := by
    rw [ILParams.decodeIdx_eq, ILParams.decodeIdx_eq, List.take_take, Nat.min_eq_left h1]
  have hdK : P.decodeK M (x.take (P.sched M)) = P.decodeK M x := by
    rw [ILParams.decodeK_eq, ILParams.decodeK_eq, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega : P.wK M ≤ P.sched M - P.wI M)]
  have hdR : P.decodeR M (x.take (P.sched M)) = P.decodeR M x := by
    rw [ILParams.decodeR_eq, ILParams.decodeR_eq, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega : P.rLenM M ≤ P.sched M - (P.wI M + P.wK M))]
  have hdS : P.decodeS M (x.take (P.sched M)) = P.decodeS M x := by
    rw [ILParams.decodeS_eq, ILParams.decodeS_eq, List.drop_take, List.take_take,
      Nat.min_eq_left (by omega : P.seedLenR M ≤ P.sched M - (P.wI M + P.wK M + P.rLenM M))]
  rw [ILParams.core_eq, ILParams.core_eq]
  dsimp only
  rw [hdI, hdK, hdR, hdS]

private lemma func_take_sched_eq (P : ILParams) {M S : ℕ}
    (hlo : P.sched M ≤ S) (hhi : S < P.sched (M + 1))
    {x : List Bool} (hx : x.length = S) :
    P.func x = P.func (x.take (P.sched M)) := by
  have hsched0 : P.sched 0 ≤ P.sched M := P.strictMono_sched.monotone (Nat.zero_le M)
  have hS0 : P.sched 0 ≤ x.length := by rw [hx]; exact hsched0.trans hlo
  have hT0 : P.sched 0 ≤ (x.take (P.sched M)).length := by
    rw [List.length_take, hx, Nat.min_eq_left hlo]; exact hsched0
  have hparamS : GeneratorReindex.parameter P.sched x.length = M := by
    rw [hx]
    refine le_antisymm ?_ (Nat.le_findGreatest ?_ hlo)
    · by_contra hlt
      have hge : M + 1 ≤ GeneratorReindex.parameter P.sched S := Nat.succ_le_of_lt (not_le.mp hlt)
      have hfit : P.sched (GeneratorReindex.parameter P.sched S) ≤ S :=
        GeneratorReindex.parameter_fits (hsched0.trans hlo)
      have hle : P.sched (M + 1) ≤ P.sched (GeneratorReindex.parameter P.sched S) :=
        P.strictMono_sched.monotone hge
      omega
    · exact (P.strictMono_sched.id_le M).trans hlo
  have hparamT : GeneratorReindex.parameter P.sched (x.take (P.sched M)).length = M := by
    rw [List.length_take, hx, Nat.min_eq_left hlo]
    exact GeneratorReindex.parameter_apply_of_strictMono P.strictMono_sched M
  rw [ILParams.func_eq, ILParams.func_eq]
  rw [ite_eq_left hS0, ite_eq_left hT0, hparamS, hparamT, core_take_sched_eq]

/-- Reindexed PPT inverter for `P.func`: at input length `len`, searches every
`S ∈ [len, P.sched (parameter P.sched len + 1))` using `evalA`. -/
private noncomputable def reindexedILInverter (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool) (cA dA : ℕ) : Inverter :=
  fun len y => do
    let M := GeneratorReindex.parameter P.sched len
    let hi := P.sched (M + 1)
    let trials := hi - len
    let rowW := cA * (2 * hi + y.length + 2) ^ dA
    let coins ← BitString.sampleList (trials * rowW)
    let found := (List.range trials).find? fun d =>
      let cand := evalA (len + d, y) (BitString.listRow rowW d coins)
      P.func cand == y
    match found with
    | none => pure []
    | some d => pure (evalA (len + d, y) (BitString.listRow rowW d coins))

lemma computableInPolyTime_listRow :
    ComputableInPolyTime
      (fun a : (ℕ × ℕ) × List Bool => BitString.listRow a.1.1 a.1.2 a.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  unfold BitString.listRow
  fun_prop

private lemma isPPT_reindexedILInverter (P : ILParams)
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits) (cA dA : ℕ) :
    IsPPT encBits (reindexedILInverter P evalA cA dA) := by
  apply IsPPTOn.isPPT
  let EIn := encPair encUnary encBits
  have hM : ComputableInPolyTime
      (fun p : ℕ × List Bool => GeneratorReindex.parameter P.sched p.1) EIn encUnary :=
    GeneratorReindex.isPolyTime_parameter P.poly_sched (ComputableInPolyTime.fst encUnary encBits)
  have hhi : ComputableInPolyTime
      (fun p : ℕ × List Bool => P.sched (GeneratorReindex.parameter P.sched p.1 + 1))
      EIn encUnary := by
    have := P.poly_sched
    fun_prop
  have htrials : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        P.sched (GeneratorReindex.parameter P.sched p.1 + 1) - p.1) EIn encUnary := by
    fun_prop
  have hrowW : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        cA * (2 * P.sched (GeneratorReindex.parameter P.sched p.1 + 1) + p.2.length + 2) ^ dA)
      EIn encUnary := by
    have hleny : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) EIn encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp
        (ComputableInPolyTime.snd encUnary encBits)
    fun_prop
  have htot : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (P.sched (GeneratorReindex.parameter P.sched p.1 + 1) - p.1) *
          (cA * (2 * P.sched (GeneratorReindex.parameter P.sched p.1 + 1) +
            p.2.length + 2) ^ dA)) EIn encUnary :=
    ComputableInPolyTime.unary_mul.comp (htrials.prod hrowW)
  let encS := encPair EIn encBits
  have hrowW_S : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        cA * (2 * P.sched (GeneratorReindex.parameter P.sched q.1.1 + 1) +
          q.1.2.length + 2) ^ dA) encS encUnary :=
    hrowW.comp (ComputableInPolyTime.fst EIn encBits)
  have htrials_S : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        P.sched (GeneratorReindex.parameter P.sched q.1.1 + 1) - q.1.1) encS encUnary :=
    htrials.comp (ComputableInPolyTime.fst EIn encBits)
  have hrange : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        List.range (P.sched (GeneratorReindex.parameter P.sched q.1.1 + 1) - q.1.1))
      encS (encList encUnary) :=
    ComputableInPolyTime.range.comp htrials_S
  let encD := encPair encS encUnary
  have hqS := ComputableInPolyTime.fst encS encUnary
    (α := (ℕ × List Bool) × List Bool) (β := ℕ)
  have hd := ComputableInPolyTime.snd encS encUnary
    (α := (ℕ × List Bool) × List Bool) (β := ℕ)
  have hlenD : ComputableInPolyTime (fun r => r.1.1.1) encD encUnary := by fun_prop
  have hyD : ComputableInPolyTime (fun r => r.1.1.2) encD encBits := by fun_prop
  have hcoinsD : ComputableInPolyTime (fun r => r.1.2) encD encBits := by fun_prop
  have hrowWD : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × ℕ =>
        cA * (2 * P.sched (GeneratorReindex.parameter P.sched r.1.1.1 + 1) +
          r.1.1.2.length + 2) ^ dA) encD encUnary :=
    hrowW_S.comp hqS
  have hrowD : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × ℕ =>
        BitString.listRow
          (cA * (2 * P.sched (GeneratorReindex.parameter P.sched r.1.1.1 + 1) +
            r.1.1.2.length + 2) ^ dA) r.2 r.1.2) encD encBits :=
    computableInPolyTime_listRow.comp ((hrowWD.prod hd).prod hcoinsD)
  have hcandD : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × ℕ =>
        evalA (r.1.1.1 + r.2, r.1.1.2)
          (BitString.listRow
            (cA * (2 * P.sched (GeneratorReindex.parameter P.sched r.1.1.1 + 1) +
              r.1.1.2.length + 2) ^ dA) r.2 r.1.2)) encD encBits :=
    hevalA.comp (((ComputableInPolyTime.unary_add' hlenD hd).prod hyD).prod hrowD)
  have htestD : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List Bool) × ℕ =>
        P.func (evalA (r.1.1.1 + r.2, r.1.1.2)
          (BitString.listRow
            (cA * (2 * P.sched (GeneratorReindex.parameter P.sched r.1.1.1 + 1) +
              r.1.1.2.length + 2) ^ dA) r.2 r.1.2)) == r.1.1.2) encD encBool :=
    ComputableInPolyTime.beq (P.poly_func.comp hcandD) hyD
  have hfind : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        (List.range (P.sched (GeneratorReindex.parameter P.sched q.1.1 + 1) - q.1.1)).find?
          fun d => P.func (evalA (q.1.1 + d, q.1.2)
            (BitString.listRow
              (cA * (2 * P.sched (GeneratorReindex.parameter P.sched q.1.1 + 1) +
                q.1.2.length + 2) ^ dA) d q.2)) == q.1.2)
      encS (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (test := fun q d =>
      P.func (evalA (q.1.1 + d, q.1.2)
        (BitString.listRow
          (cA * (2 * P.sched (GeneratorReindex.parameter P.sched q.1.1 + 1) +
            q.1.2.length + 2) ^ dA) d q.2)) == q.1.2) hrange htestD
  have hout : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        (((List.range (P.sched (GeneratorReindex.parameter P.sched q.1.1 + 1) - q.1.1)).find?
          fun d => P.func (evalA (q.1.1 + d, q.1.2)
            (BitString.listRow
              (cA * (2 * P.sched (GeneratorReindex.parameter P.sched q.1.1 + 1) +
                q.1.2.length + 2) ^ dA) d q.2)) == q.1.2).elim []
          fun d => evalA (q.1.1 + d, q.1.2)
            (BitString.listRow
              (cA * (2 * P.sched (GeneratorReindex.parameter P.sched q.1.1 + 1) +
                q.1.2.length + 2) ^ dA) d q.2)))
      encS encBits :=
    ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const []) hcandD
  refine (IsPPTOn.of_seeded htot hout).congr fun a => ?_
  dsimp only [reindexedILInverter]
  rw [ProbComp.eval_map, BitString.eval_sampleList, ProbComp.eval_bind, BitString.eval_sampleList]
  change (BitString.uniformList _).bind (fun coins => PMF.pure _) = _
  refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  cases List.find? _ _ <;> simp [ProbComp.eval_pure]

private lemma uniformList_map_listRow {trials rowW d : ℕ} (hd : d < trials) :
    (BitString.uniformList (trials * rowW)).map (BitString.listRow rowW d) =
      BitString.uniformList rowW := by
  have hsplit : trials * rowW = d * rowW + (rowW + (trials - d - 1) * rowW) := by
    have h1 : d + 1 + (trials - d - 1) = trials := by omega
    calc trials * rowW = (d + 1 + (trials - d - 1)) * rowW := by rw [h1]
      _ = d * rowW + (rowW + (trials - d - 1) * rowW) := by ring
  rw [hsplit, BitString.uniformList_add, PMF.map_bind]
  have hrow : ∀ a ∈ (BitString.uniformList (d * rowW)).support,
      ((BitString.uniformList (rowW + (trials - d - 1) * rowW)).map fun b => a ++ b).map
        (BitString.listRow rowW d) = BitString.uniformList rowW := by
    intro a ha
    have ha_len := BitString.length_of_mem_support_uniformList ha
    rw [PMF.map_comp]
    have hcongr : ∀ b ∈ (BitString.uniformList (rowW + (trials - d - 1) * rowW)).support,
        (BitString.listRow rowW d ∘ fun b => a ++ b) b = b.take rowW := by
      intro b hb
      have hb_len := BitString.length_of_mem_support_uniformList hb
      dsimp only [Function.comp_apply, BitString.listRow]
      rw [List.drop_left' ha_len, List.take_append_of_le_length (by omega)]
    rw [Probability.PMF.map_congr_on_support _ _ _ hcongr]
    exact BitString.uniformList_take (Nat.le_add_right rowW _)
  rw [Probability.PMF.bind_congr_on_support _ _ _ hrow, PMF.bind_const]

private lemma succProbability_reindexedILInverter_ge (P : ILParams)
    {A : Inverter} {cA dA : ℕ} {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hlawA : ∀ (a : ℕ × List Bool) (length : ℕ),
      cA * ((encPair encUnary encBits a).length + 1) ^ dA ≤ length →
        ProbComp.eval (A a.1 a.2) = (BitString.uniformList length).map (evalA a))
    {M S : ℕ} (hlo : P.sched M ≤ S) (hhi : S < P.sched (M + 1)) :
    Game.succProbability (ProbComp.eval (inversionGame P.func A S)) ≤
      Game.succProbability (ProbComp.eval
        (inversionGame P.func (reindexedILInverter P evalA cA dA) (P.sched M))) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  let hi := P.sched (M + 1)
  let trials := hi - P.sched M
  let d₀ := S - P.sched M
  have hd₀ : d₀ < trials := by omega
  have hS_eq : P.sched M + d₀ = S := by omega
  have hparamM : GeneratorReindex.parameter P.sched (P.sched M) = M :=
    GeneratorReindex.parameter_apply_of_strictMono P.strictMono_sched M
  have htake : (BitString.uniformList S).map (fun x => x.take (P.sched M)) =
      BitString.uniformList (P.sched M) := BitString.uniformList_take hlo
  have hLHS : (ProbComp.eval (inversionGame P.func A S)) true =
      ((BitString.uniformList (P.sched M)).bind fun x =>
        ((ProbComp.eval (A S (P.func x))).map fun z => P.func z == P.func x)) true := by
    simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    have hpmf :
        (BitString.uniformList S).bind (fun a => (ProbComp.eval (A S (P.func a))).bind fun a_1 =>
          PMF.pure (P.func a_1 == P.func a)) =
        (BitString.uniformList (P.sched M)).bind fun x =>
          (ProbComp.eval (A S (P.func x))).map fun z => P.func z == P.func x := by
      rw [← htake, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support (BitString.uniformList S) _ _ fun x hx => ?_
      have hxlen := BitString.length_of_mem_support_uniformList hx
      dsimp only [Function.comp_apply]
      rw [func_take_sched_eq P hlo hhi hxlen]
      rfl
    exact congrArg (fun p => p true) hpmf
  have hRHS_step : ∀ x ∈ (BitString.uniformList (P.sched M)).support, ∀ y, y = P.func x →
      ((ProbComp.eval (A S y)).map fun z => P.func z == y) true ≤
        ((ProbComp.eval (reindexedILInverter P evalA cA dA (P.sched M) y)).map
          fun z => P.func z == y) true := by
    intro x _ y _
    let rowW := cA * (2 * hi + y.length + 2) ^ dA
    have hbudget : cA * ((encPair encUnary encBits (S, y)).length + 1) ^ dA ≤ rowW := by
      have hlen_sy : (encPair encUnary encBits (S, y)).length + 1 = 2 * S + y.length + 2 := by
        simp [encPair_apply, encUnary_apply, encBits_apply]
        omega
      rw [hlen_sy]
      exact Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA)
    have hevA : ((ProbComp.eval (A S y)).map fun z => P.func z == y) true =
        ((BitString.uniformList (trials * rowW)).map fun coins =>
          P.func (evalA (P.sched M + d₀, y) (BitString.listRow rowW d₀ coins)) == y) true := by
      rw [hlawA (S, y) rowW hbudget, ← uniformList_map_listRow hd₀, PMF.map_comp, PMF.map_comp]
      simp [Function.comp_def, hS_eq]
    rw [hevA]
    dsimp only [reindexedILInverter]
    rw [ProbComp.eval_bind, BitString.eval_sampleList, hparamM, PMF.map_bind]
    have hsimp : (BitString.uniformList (trials * rowW)).bind
        (fun coins => (ProbComp.eval (match (List.range trials).find? (fun d =>
          P.func (evalA (P.sched M + d, y) (BitString.listRow rowW d coins)) == y) with
          | none => pure []
          | some d => pure (evalA (P.sched M + d, y) (BitString.listRow rowW d coins)))).map
          fun z => P.func z == y) =
        (BitString.uniformList (trials * rowW)).map fun coins =>
          match (List.range trials).find? (fun d =>
            P.func (evalA (P.sched M + d, y) (BitString.listRow rowW d coins)) == y) with
          | none => P.func [] == y
          | some d => P.func (evalA (P.sched M + d, y) (BitString.listRow rowW d coins)) == y := by
      change _ = (BitString.uniformList (trials * rowW)).bind (fun coins => PMF.pure _)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
      cases List.find? _ _ <;> simp [ProbComp.eval_pure]
    rw [hsimp, PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun coins => ?_
    by_cases hhit :
        (P.func (evalA (P.sched M + d₀, y) (BitString.listRow rowW d₀ coins)) == y) = true
    · have hfind_ne : (List.range trials).find? (fun d =>
          P.func (evalA (P.sched M + d, y) (BitString.listRow rowW d coins)) == y) ≠ none := by
        intro hnone
        have := List.find?_eq_none.mp hnone d₀ (List.mem_range.mpr hd₀)
        simp [hhit] at this
      cases hres : (List.range trials).find? (fun d =>
          P.func (evalA (P.sched M + d, y) (BitString.listRow rowW d coins)) == y) with
      | none => exact absurd hres hfind_ne
      | some d₁ =>
        have hd₁_eq := List.find?_some hres
        simp only [hhit, hd₁_eq, ↓reduceIte]
        exact le_rfl
    · have hf : (P.func (evalA (P.sched M + d₀, y) (BitString.listRow rowW d₀ coins)) == y) =
          false := Bool.eq_false_iff.mpr hhit
      simp [hf]
  rw [hLHS]
  simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support (BitString.uniformList (P.sched M)) true fun x hx => ?_
  exact hRHS_step x hx (P.func x) rfl

private theorem il_distInversion_core
    (P : ILParams) (pErr C : Polynomial ℕ)
    (hpErr : ∀ M : ℕ, 0 < pErr.eval M) (hC : ∀ M : ℕ, 1 ≤ C.eval M)
    (hk_cap : ∀ M : ℕ, P.rLenM M + Nat.log 2 (C.eval M) + 1 ≤ P.rHash M)
    (hδ : ∀ M : ℕ, 2 / ((C.eval M : ℕ) : ℝ) ≤ 1 / 4)
    {A : Inverter} {cA dA : ℕ} {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hlawA : ∀ (a : ℕ × List Bool) (length : ℕ),
      cA * ((encPair encUnary encBits a).length + 1) ^ dA ≤ length →
        ProbComp.eval (A a.1 a.2) = (BitString.uniformList length).map (evalA a))
    {M : ℕ}
    (hfail : (1 - (Game.succProbability (ProbComp.eval
        (inversionGame P.func A (P.sched M))) : ℝ)) ≤
      1 / (((4 * (P.idxMax M + 2) * (P.rHash M + 2) * (P.idxMax M + 1) *
        C.eval M * pErr.eval M : ℕ) : ℝ)))
    {B T Tsamp : ℕ}
    (hB : ∀ x : List Bool, x.length = P.sched M →
      cA * ((encPair encUnary encBits (P.sched M, P.func x)).length + 1) ^ dA ≤ B)
    (htail : Real.exp (-(T : ℝ) / (48 * ((C.eval M : ℕ) : ℝ))) +
      ((P.rHash M + 1 : ℕ) : ℝ) * Real.exp (-(T : ℝ) / (24 * ((C.eval M : ℕ) : ℝ))) +
      Real.exp (-(Tsamp : ℝ) / (8 * ((C.eval M : ℕ) : ℝ))) +
      (4 / 3) * (2 / ((C.eval M : ℕ) : ℝ)) ≤ 1 / ((pErr.eval M : ℕ) : ℝ)) :
    ∀ idx ≤ P.idxMax M,
      1 - 1 / (((P.idxMax M + 1) * pErr.eval M : ℕ) : ℝ) ≤
        (((BitString.uniformList (P.rLenM M)).map fun r =>
          let u := P.keyFn M idx r
          let Pu := Finset.univ.filter fun r' : BitString (P.rLenM M) =>
            P.keyFn M idx (List.ofFn r') = u
          if hPu : Pu.Nonempty then
            decide (tvDistList (P.rLenM M)
              (ProbComp.eval (P.ilSampler evalA M idx u B T (C.eval M) Tsamp))
              ((PMF.uniformOfFinset Pu hPu).map List.ofFn) ≤ 1 / ((pErr.eval M : ℕ) : ℝ))
          else false) true).toReal := by
  classical
  intro idx hidx
  let η : ℝ := 1 / ((C.eval M : ℕ) : ℝ)
  have hCpos : 0 < ((C.eval M : ℕ) : ℝ) := by exact_mod_cast hC M
  have hη_pos : 0 < η := by positivity
  let allU : Finset (List Bool) :=
    (Finset.univ : Finset (BitString (P.rLenM M))).image fun r => P.keyFn M idx (List.ofFn r)
  have hsum_le := il_sum_plantedFailProb_le P hlawA M idx hidx hB
  have h2pow : ((2 : ℝ) ^ (P.wI M + P.wK M)) ≤
      ((4 * (P.idxMax M + 2) * (P.rHash M + 2) : ℕ) : ℝ) := by
    have hI : 2 ^ P.wI M ≤ 2 * (P.idxMax M + 2) := P.two_pow_wI_le M
    have hK : 2 ^ P.wK M ≤ 2 * (P.rHash M + 2) := P.two_pow_wK_le M
    have hmul : 2 ^ (P.wI M + P.wK M) ≤ 4 * (P.idxMax M + 2) * (P.rHash M + 2) := by
      rw [pow_add]
      calc 2 ^ P.wI M * 2 ^ P.wK M ≤ (2 * (P.idxMax M + 2)) * (2 * (P.rHash M + 2)) :=
            Nat.mul_le_mul hI hK
        _ = 4 * (P.idxMax M + 2) * (P.rHash M + 2) := by ring
    exact_mod_cast hmul
  have hfail_nn : 0 ≤ 1 - (Game.succProbability (ProbComp.eval
      (inversionGame P.func A (P.sched M))) : ℝ) := by
    have h1 : (Game.succProbability (ProbComp.eval
        (inversionGame P.func A (P.sched M))) : ℝ) ≤ 1 := by
      simpa [Game.succProbability] using
        ENNReal.toReal_mono ENNReal.one_ne_top
          (PMF.coe_le_one (ProbComp.eval (inversionGame P.func A (P.sched M))) true)
    linarith
  let denom : ℝ := (4 * (P.idxMax M + 2) * (P.rHash M + 2) : ℕ)
  have hpErr_pos : 0 < ((pErr.eval M : ℕ) : ℝ) := by exact_mod_cast hpErr M
  have hidx_pos : 0 < ((P.idxMax M + 1 : ℕ) : ℝ) := by positivity
  have havg_bound :
      ∑ k ∈ Finset.range (P.rHash M + 1), ∑ u ∈ allU,
        ((((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) *
          P.ilPlantedFailProb evalA M idx u k B) ≤
      1 / (((P.idxMax M + 1 : ℕ) : ℝ) * ((C.eval M : ℕ) : ℝ) * ((pErr.eval M : ℕ) : ℝ)) := by
    have hprod : ((2 : ℝ) ^ (P.wI M + P.wK M)) *
        (1 - (Game.succProbability (ProbComp.eval (inversionGame P.func A (P.sched M))) : ℝ)) ≤
        denom * (1 / (denom * ((P.idxMax M + 1 : ℕ) : ℝ) * ((C.eval M : ℕ) : ℝ) *
          ((pErr.eval M : ℕ) : ℝ))) := by
      refine mul_le_mul h2pow ?_ hfail_nn (by positivity)
      simpa [denom, Nat.cast_mul, mul_assoc] using hfail
    have hdenom_ne : denom ≠ 0 := by dsimp [denom]; positivity
    have heq : denom * (1 / (denom * ((P.idxMax M + 1 : ℕ) : ℝ) * ((C.eval M : ℕ) : ℝ) *
        ((pErr.eval M : ℕ) : ℝ))) =
        1 / (((P.idxMax M + 1 : ℕ) : ℝ) * ((C.eval M : ℕ) : ℝ) * ((pErr.eval M : ℕ) : ℝ)) := by
      field_simp [hdenom_ne]
    exact hsum_le.trans (hprod.trans_eq heq)
  let badU : Finset (List Bool) :=
    allU.filter fun u => ∃ k ≤ P.rHash M, η < P.ilPlantedFailProb evalA M idx u k B
  have hbad_weight :
      ∑ u ∈ badU,
        (((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) ≤
      1 / (((P.idxMax M + 1 : ℕ) : ℝ) * ((pErr.eval M : ℕ) : ℝ)) := by
    have hterm_ge : ∀ u ∈ badU,
        η * (((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
            P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) ≤
          ∑ k ∈ Finset.range (P.rHash M + 1),
            ((((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
              P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) *
              P.ilPlantedFailProb evalA M idx u k B) := by
      intro u hu
      obtain ⟨k, hk, hgt⟩ := (Finset.mem_filter.mp hu).2
      have hnonneg : ∀ j ∈ Finset.range (P.rHash M + 1), 0 ≤
          ((((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
            P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) *
            P.ilPlantedFailProb evalA M idx u j B) := fun j _ =>
        mul_nonneg (by positivity) (P.ilPlantedFailProb_nonneg evalA M idx u j B)
      calc η * (((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
              P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M))
          ≤ (((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
              P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) *
              P.ilPlantedFailProb evalA M idx u k B := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
        _ ≤ _ := Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    calc ∑ u ∈ badU, _ = η⁻¹ * ∑ u ∈ badU, η * _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          field_simp [hη_pos.ne']
      _ ≤ η⁻¹ * ∑ u ∈ badU, ∑ k ∈ Finset.range (P.rHash M + 1),
            ((((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
              P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) *
              P.ilPlantedFailProb evalA M idx u k B) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) (inv_nonneg.mpr hη_pos.le)
      _ ≤ η⁻¹ * ∑ u ∈ allU, ∑ k ∈ Finset.range (P.rHash M + 1),
            ((((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
              P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) *
              P.ilPlantedFailProb evalA M idx u k B) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (P.ilPlantedFailProb_nonneg _ _ _ _ _ _))
            (inv_nonneg.mpr hη_pos.le)
      _ = η⁻¹ * ∑ k ∈ Finset.range (P.rHash M + 1), ∑ u ∈ allU,
            ((((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
              P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) *
              P.ilPlantedFailProb evalA M idx u k B) := by
          rw [Finset.sum_comm]
      _ ≤ η⁻¹ * (1 / (((P.idxMax M + 1 : ℕ) : ℝ) * ((C.eval M : ℕ) : ℝ) *
            ((pErr.eval M : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left havg_bound (inv_nonneg.mpr hη_pos.le)
      _ = 1 / (((P.idxMax M + 1 : ℕ) : ℝ) * ((pErr.eval M : ℕ) : ℝ)) := by
          dsimp only [η]
          field_simp [hCpos.ne', hpErr_pos.ne', hidx_pos.ne']
  let pred : List Bool → Bool := fun r =>
    let u := P.keyFn M idx r
    let Pu := Finset.univ.filter fun r' : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r') = u
    if hPu : Pu.Nonempty then
      decide (tvDistList (P.rLenM M)
        (ProbComp.eval (P.ilSampler evalA M idx u B T (C.eval M) Tsamp))
        ((PMF.uniformOfFinset Pu hPu).map List.ofFn) ≤ 1 / ((pErr.eval M : ℕ) : ℝ))
    else false
  have hgood_on_compl : ∀ r : BitString (P.rLenM M),
      P.keyFn M idx (List.ofFn r) ∉ badU → pred (List.ofFn r) = true := by
    intro r hr_bad
    have hr_all : P.keyFn M idx (List.ofFn r) ∈ allU :=
      Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have hη_le : ∀ k ≤ P.rHash M,
        P.ilPlantedFailProb evalA M idx (P.keyFn M idx (List.ofFn r)) k B ≤ η := by
      intro k hk
      by_contra hlt
      exact hr_bad (Finset.mem_filter.mpr ⟨hr_all, k, hk, not_le.mp hlt⟩)
    let Pu := Finset.univ.filter fun r' : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r') = P.keyFn M idx (List.ofFn r)
    have hPu : Pu.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hdist := ilSampler_tvDist_le P (evalA := evalA) (M := M) (idx := idx) (B := B)
      (T := T) (C := C.eval M) (Tsamp := Tsamp) (u := P.keyFn M idx (List.ofFn r))
      (hC M) (hk_cap M) rfl hPu hη_le (by
        have hsum_eta : 1 / ((C.eval M : ℕ) : ℝ) + η = 2 / ((C.eval M : ℕ) : ℝ) := by
          dsimp [η]; ring
        linarith [hδ M, hsum_eta])
    have hdist' : tvDistList (P.rLenM M)
        (ProbComp.eval (P.ilSampler evalA M idx (P.keyFn M idx (List.ofFn r))
          B T (C.eval M) Tsamp))
        ((PMF.uniformOfFinset Pu hPu).map List.ofFn) ≤ 1 / ((pErr.eval M : ℕ) : ℝ) := by
      have : 1 / ((C.eval M : ℕ) : ℝ) + η = 2 / ((C.eval M : ℕ) : ℝ) := by dsimp [η]; ring
      linarith
    dsimp only [pred]
    rw [dite_eq_left hPu]
    exact decide_eq_true hdist'
  have hfalse_le : (((BitString.uniformList (P.rLenM M)).map fun r => !pred r) true).toReal ≤
      1 / (((P.idxMax M + 1 : ℕ) : ℝ) * ((pErr.eval M : ℕ) : ℝ)) := by
    rw [BitString.uniformList, PMF.map_comp, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
    have hpt : ∑ r : BitString (P.rLenM M),
          (if true = ((fun r => !pred r) ∘ List.ofFn) r then
            PMF.uniformOfFintype (BitString (P.rLenM M)) r else 0).toReal ≤
          ∑ r : BitString (P.rLenM M),
            if P.keyFn M idx (List.ofFn r) ∈ badU then 1 / (2 : ℝ) ^ (P.rLenM M) else 0 := by
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hmem : P.keyFn M idx (List.ofFn r) ∈ badU
      · rw [ite_eq_left hmem]
        cases hp : pred (List.ofFn r) <;> simp [hp, PMF.uniformOfFintype_apply, one_div]
      · simp [hgood_on_compl r hmem, hmem]
    have hl : (∑ r : BitString (P.rLenM M),
          if P.keyFn M idx (List.ofFn r) ∈ badU then 1 / (2 : ℝ) ^ (P.rLenM M) else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r) ∈ badU), 1 / (2 : ℝ) ^ (P.rLenM M) := by
      rw [← Finset.sum_filter]
    have hfib : (∑ r ∈ Finset.univ.filter (fun r : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r) ∈ badU), 1 / (2 : ℝ) ^ (P.rLenM M)) =
        ∑ u ∈ badU, ∑ r ∈ Finset.univ.filter (fun r' : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r') = u), 1 / (2 : ℝ) ^ (P.rLenM M) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun r =>
        P.keyFn M idx (List.ofFn r) ∈ badU) (t := badU)
        (g := fun r => P.keyFn M idx (List.ofFn r))
        (fun r hr => (Finset.mem_filter.mp hr).2)]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; subst h; exact ⟨hu, rfl⟩
    have hcard : (∑ u ∈ badU, ∑ r ∈ Finset.univ.filter (fun r' : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r') = u), 1 / (2 : ℝ) ^ (P.rLenM M)) =
        ∑ u ∈ badU, (((Finset.univ.filter fun r' : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r') = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) := by
      refine Finset.sum_congr rfl fun u _ => by simp [Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    have hfin : (∑ r : BitString (P.rLenM M),
          if P.keyFn M idx (List.ofFn r) ∈ badU then 1 / (2 : ℝ) ^ (P.rLenM M) else 0) ≤
        1 / (((P.idxMax M + 1 : ℕ) : ℝ) * ((pErr.eval M : ℕ) : ℝ)) := by
      rw [hl, hfib, hcard]
      exact hbad_weight
    convert hpt.trans hfin
  have hcomp := Probability.PMF.map_not_true (BitString.uniformList (P.rLenM M)) pred
  have hcomp_real : (((BitString.uniformList (P.rLenM M)).map fun r => !pred r) true).toReal =
      1 - (((BitString.uniformList (P.rLenM M)).map pred) true).toReal := by
    rw [hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  rw [hcomp_real] at hfalse_le
  push_cast at hfalse_le ⊢
  linarith

private lemma exp_neg_le_one_div_add_one {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (x + 1) := by
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos x) (by linarith)]
  linarith [Real.add_one_le_exp x]

private lemma il_tail_bound_ok (P : ILParams) (pErr C : Polynomial ℕ)
    (hpErr : ∀ M : ℕ, 0 < pErr.eval M) (hC : ∀ M : ℕ, 1 ≤ C.eval M)
    (hC_err : ∀ M : ℕ, (4 / 3 : ℝ) * (2 / ((C.eval M : ℕ) : ℝ)) ≤
      1 / (2 * ((pErr.eval M : ℕ) : ℝ)))
    (cH dH cP dP : ℕ)
    (hH : ∀ M : ℕ, P.rHash M ≤ cH * (M + 1) ^ dH)
    (hP : ∀ M : ℕ, pErr.eval M ≤ cP * (M + 1) ^ dP) :
    let T : Polynomial ℕ :=
      Polynomial.C 48 * C * ((Polynomial.C cH * (Polynomial.X + 1) ^ dH + 3) *
        (Polynomial.C 12 * (Polynomial.C cP * (Polynomial.X + 1) ^ dP + 1)))
    let Tsamp : Polynomial ℕ :=
      Polynomial.C 48 * C * (Polynomial.C cP * (Polynomial.X + 1) ^ dP + 1)
    ∀ M : ℕ, Real.exp (-((T.eval M : ℕ) : ℝ) / (48 * ((C.eval M : ℕ) : ℝ))) +
      ((P.rHash M + 1 : ℕ) : ℝ) *
        Real.exp (-((T.eval M : ℕ) : ℝ) / (24 * ((C.eval M : ℕ) : ℝ))) +
      Real.exp (-((Tsamp.eval M : ℕ) : ℝ) / (8 * ((C.eval M : ℕ) : ℝ))) +
      (4 / 3) * (2 / ((C.eval M : ℕ) : ℝ)) ≤ 1 / ((pErr.eval M : ℕ) : ℝ) := by
  intro T Tsamp M
  have hCpos : 0 < ((C.eval M : ℕ) : ℝ) := by exact_mod_cast hC M
  have hpErr_pos : 0 < ((pErr.eval M : ℕ) : ℝ) := by exact_mod_cast hpErr M
  let H₀ : ℕ := cH * (M + 1) ^ dH + 3
  let P₀ : ℕ := cP * (M + 1) ^ dP + 1
  have hH_le : P.rHash M + 1 ≤ H₀ := by have := hH M; dsimp [H₀]; omega
  have hP_le : pErr.eval M ≤ P₀ := by have := hP M; dsimp [P₀]; omega
  have hT_eq : T.eval M = 48 * C.eval M * (H₀ * (12 * P₀)) := by
    simp [T, H₀, P₀]
  have hTsamp_eq : Tsamp.eval M = 48 * C.eval M * P₀ := by
    simp [Tsamp, P₀]
  have h1_arg : ((T.eval M : ℕ) : ℝ) / (48 * ((C.eval M : ℕ) : ℝ)) =
      ((H₀ * (12 * P₀) : ℕ) : ℝ) := by
    rw [hT_eq]; push_cast; field_simp [hCpos.ne']
  have h2_arg : ((T.eval M : ℕ) : ℝ) / (24 * ((C.eval M : ℕ) : ℝ)) =
      2 * ((H₀ * (12 * P₀) : ℕ) : ℝ) := by
    rw [hT_eq]; push_cast; field_simp [hCpos.ne']; ring
  have h3_arg : ((Tsamp.eval M : ℕ) : ℝ) / (8 * ((C.eval M : ℕ) : ℝ)) = 6 * (P₀ : ℝ) := by
    rw [hTsamp_eq]; push_cast; field_simp [hCpos.ne']; ring
  have h1 : Real.exp (-((T.eval M : ℕ) : ℝ) / (48 * ((C.eval M : ℕ) : ℝ))) ≤
      1 / (6 * ((pErr.eval M : ℕ) : ℝ)) := by
    rw [show -((T.eval M : ℕ) : ℝ) / (48 * ((C.eval M : ℕ) : ℝ)) =
      -(((T.eval M : ℕ) : ℝ) / (48 * ((C.eval M : ℕ) : ℝ))) by ring, h1_arg]
    refine (exp_neg_le_one_div_add_one (by positivity)).trans (one_div_le_one_div_of_le
      (by positivity) ?_)
    have h12 : 6 * pErr.eval M ≤ H₀ * (12 * P₀) := by
      have : 1 ≤ H₀ := by dsimp [H₀]; omega
      nlinarith
    exact_mod_cast (by omega : 6 * pErr.eval M ≤ H₀ * (12 * P₀) + 1)
  have h2 : ((P.rHash M + 1 : ℕ) : ℝ) *
      Real.exp (-((T.eval M : ℕ) : ℝ) / (24 * ((C.eval M : ℕ) : ℝ))) ≤
      1 / (6 * ((pErr.eval M : ℕ) : ℝ)) := by
    rw [show -((T.eval M : ℕ) : ℝ) / (24 * ((C.eval M : ℕ) : ℝ)) =
      -(((T.eval M : ℕ) : ℝ) / (24 * ((C.eval M : ℕ) : ℝ))) by ring, h2_arg]
    have hexp : Real.exp (-(2 * ((H₀ * (12 * P₀) : ℕ) : ℝ))) ≤
        1 / (2 * ((H₀ * (12 * P₀) : ℕ) : ℝ) + 1) :=
      exp_neg_le_one_div_add_one (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (P.rHash M + 1 : ℕ))
    have hden_pos : 0 < 2 * ((H₀ * (12 * P₀) : ℕ) : ℝ) + 1 := by positivity
    calc _ ≤ ((P.rHash M + 1 : ℕ) : ℝ) * (1 / (2 * ((H₀ * (12 * P₀) : ℕ) : ℝ) + 1)) := hmul
      _ ≤ (H₀ : ℝ) / (2 * (H₀ : ℝ) * (12 * (P₀ : ℝ))) := by
          rw [mul_one_div]
          refine div_le_div₀ (by positivity) (by exact_mod_cast hH_le) (by positivity) ?_
          push_cast; nlinarith
      _ = 1 / (24 * (P₀ : ℝ)) := by
          have hHpos : (H₀ : ℝ) ≠ 0 := by dsimp [H₀]; positivity
          field_simp [hHpos]; ring
      _ ≤ 1 / (6 * ((pErr.eval M : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (by omega : 6 * pErr.eval M ≤ 24 * P₀))
  have h3 : Real.exp (-((Tsamp.eval M : ℕ) : ℝ) / (8 * ((C.eval M : ℕ) : ℝ))) ≤
      1 / (6 * ((pErr.eval M : ℕ) : ℝ)) := by
    rw [show -((Tsamp.eval M : ℕ) : ℝ) / (8 * ((C.eval M : ℕ) : ℝ)) =
      -(((Tsamp.eval M : ℕ) : ℝ) / (8 * ((C.eval M : ℕ) : ℝ))) by ring, h3_arg]
    refine (exp_neg_le_one_div_add_one (by positivity)).trans (one_div_le_one_div_of_le
      (by positivity) ?_)
    exact_mod_cast (by omega : 6 * pErr.eval M ≤ 6 * P₀ + 1)
  have h4 := hC_err M
  have hhalf : 1 / (6 * ((pErr.eval M : ℕ) : ℝ)) + 1 / (6 * ((pErr.eval M : ℕ) : ℝ)) +
      1 / (6 * ((pErr.eval M : ℕ) : ℝ)) + 1 / (2 * ((pErr.eval M : ℕ) : ℝ)) =
      1 / ((pErr.eval M : ℕ) : ℝ) := by
    field_simp [hpErr_pos.ne']
    ring
  linarith

/-- Uniform Impagliazzo–Luby distributional inversion under `¬ ∃ F, OneWay F` (`∃ᶠ M`). -/
theorem il_distInversion_of_not_oneWay
    (hnoOWF : ¬ ∃ F : List Bool → List Bool, OneWay F)
    (P : ILParams) (pErr C : Polynomial ℕ)
    (hpErr : ∀ M : ℕ, 0 < pErr.eval M) (hC : ∀ M : ℕ, 8 ≤ C.eval M)
    (hk_cap : ∀ M : ℕ, P.rLenM M + Nat.log 2 (C.eval M) + 1 ≤ P.rHash M)
    (hC_err : ∀ M : ℕ, (4 / 3 : ℝ) * (2 / ((C.eval M : ℕ) : ℝ)) ≤
      1 / (2 * ((pErr.eval M : ℕ) : ℝ))) :
    ∃ (evalA : (ℕ × List Bool) → List Bool → List Bool)
      (B T Tsamp : Polynomial ℕ),
      ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
        (encPair (encPair encUnary encBits) encBits) encBits ∧
      ∃ᶠ M in atTop,
        ∀ idx ≤ P.idxMax M,
          1 - 1 / (((P.idxMax M + 1) * pErr.eval M : ℕ) : ℝ) ≤
            (((BitString.uniformList (P.rLenM M)).map fun r =>
              let u := P.keyFn M idx r
              let Pu := Finset.univ.filter fun r' : BitString (P.rLenM M) =>
                P.keyFn M idx (List.ofFn r') = u
              if hPu : Pu.Nonempty then
                decide (tvDistList (P.rLenM M)
                  (ProbComp.eval (P.ilSampler evalA M idx u (B.eval M)
                    (T.eval M) (C.eval M) (Tsamp.eval M)))
                  ((PMF.uniformOfFinset Pu hPu).map List.ofFn) ≤
                  1 / ((pErr.eval M : ℕ) : ℝ))
              else false) true).toReal := by
  have hC1 : ∀ M : ℕ, 1 ≤ C.eval M := fun M => le_trans (by omega) (hC M)
  have hδ : ∀ M : ℕ, 2 / ((C.eval M : ℕ) : ℝ) ≤ 1 / 4 := fun M => by
    have h8 : (8 : ℝ) ≤ ((C.eval M : ℕ) : ℝ) := by exact_mod_cast hC M
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨cI, dI, hI⟩ := P.poly_idxMax.polyBounded.exists_le
  obtain ⟨cH, dH, hH⟩ := P.poly_rHash.polyBounded.exists_le
  obtain ⟨cC, dC, hCb⟩ := (ComputableInPolyTime.unary_eval C).polyBounded.exists_le
  obtain ⟨cP, dP, hPb⟩ := (ComputableInPolyTime.unary_eval pErr).polyBounded.exists_le
  let qDen : Polynomial ℕ :=
    (Polynomial.C 4 * (Polynomial.C cI * (Polynomial.X + 1) ^ dI + 2) *
      (Polynomial.C cH * (Polynomial.X + 1) ^ dH + 2) *
      (Polynomial.C cI * (Polynomial.X + 1) ^ dI + 1) *
      (Polynomial.C cC * (Polynomial.X + 1) ^ dC + 1) *
      (Polynomial.C cP * (Polynomial.X + 1) ^ dP + 1))
  have hqDen_pos : ∀ S, 0 < qDen.eval S := fun S => by simp [qDen]
  obtain ⟨A₀, hA₀_ppt, hA₀_freq⟩ :=
    exists_ppt_inverter_frequently_of_not_oneWay hnoOWF P.poly_func hqDen_pos
  obtain ⟨c₀, d₀, eval₀, heval₀, _, hlaw₀⟩ := IsPPTOn.exists_total_seeded_evaluator hA₀_ppt.on
  let A : Inverter := reindexedILInverter P eval₀ c₀ d₀
  have hA_ppt : IsPPT encBits A := isPPT_reindexedILInverter P heval₀ c₀ d₀
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := IsPPTOn.exists_total_seeded_evaluator hA_ppt.on
  obtain ⟨cS, dS, hS_bd⟩ := P.poly_sched.polyBounded.exists_le
  obtain ⟨cF, dF, hF_bd⟩ := P.poly_func.polyBounded_length.exists_le
  let Mbound : Polynomial ℕ := Polynomial.C cS * (Polynomial.X + 1) ^ dS
  let B : Polynomial ℕ :=
    Polynomial.C cA * (Polynomial.C 2 * Mbound +
      Polynomial.C cF * (Mbound + 1) ^ dF + Polynomial.C 3) ^ dA
  let T : Polynomial ℕ :=
    Polynomial.C 48 * C * ((Polynomial.C cH * (Polynomial.X + 1) ^ dH + 3) *
      (Polynomial.C 12 * (Polynomial.C cP * (Polynomial.X + 1) ^ dP + 1)))
  let Tsamp : Polynomial ℕ :=
    Polynomial.C 48 * C * (Polynomial.C cP * (Polynomial.X + 1) ^ dP + 1)
  refine ⟨evalA, B, T, Tsamp, hevalA, ?_⟩
  rw [Filter.frequently_atTop] at hA₀_freq ⊢
  intro M₀
  obtain ⟨S, hS_ge, hS⟩ := hA₀_freq (max (P.sched M₀) (P.sched 0))
  let M := GeneratorReindex.parameter P.sched S
  have hsched0 : P.sched 0 ≤ S := (le_max_right _ _).trans hS_ge
  have hS_M₀ : P.sched M₀ ≤ S := (le_max_left _ _).trans hS_ge
  have hM_ge : M₀ ≤ M := Nat.le_findGreatest ((P.strictMono_sched.id_le M₀).trans hS_M₀) hS_M₀
  have hlo : P.sched M ≤ S := GeneratorReindex.parameter_fits hsched0
  have hhi : S < P.sched (M + 1) := by
    by_contra! hge
    exact Nat.not_succ_le_self M
      (Nat.le_findGreatest ((P.strictMono_sched.id_le (M + 1)).trans hge) hge)
  have hM_le_S : M ≤ S := GeneratorReindex.parameter_le P.sched S
  have hinv_le : 1 / ((qDen.eval S : ℕ) : ℝ) ≤ 1 / ((qDen.eval M : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hqDen_pos M)
      (by exact_mod_cast qDen.monotone_eval hM_le_S)
  have hred : (Game.succProbability (ProbComp.eval (inversionGame P.func A₀ S)) : ℝ) ≤
      (Game.succProbability (ProbComp.eval (inversionGame P.func A (P.sched M))) : ℝ) := by
    exact_mod_cast succProbability_reindexedILInverter_ge P hlaw₀ hlo hhi
  have hqDen_ge : 4 * (P.idxMax M + 2) * (P.rHash M + 2) * (P.idxMax M + 1) *
      C.eval M * pErr.eval M ≤ qDen.eval M := by
    have hI_M : P.idxMax M ≤ cI * (M + 1) ^ dI := by simpa [encUnary_apply] using hI M
    have hH_M : P.rHash M ≤ cH * (M + 1) ^ dH := by simpa [encUnary_apply] using hH M
    have hC_M : C.eval M ≤ cC * (M + 1) ^ dC := by simpa [encUnary_apply] using hCb M
    have hP_M : pErr.eval M ≤ cP * (M + 1) ^ dP := by simpa [encUnary_apply] using hPb M
    simp only [qDen, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 4 (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hfail : 1 - (Game.succProbability (ProbComp.eval
      (inversionGame P.func A (P.sched M))) : ℝ) ≤
      1 / (((4 * (P.idxMax M + 2) * (P.rHash M + 2) * (P.idxMax M + 1) *
        C.eval M * pErr.eval M : ℕ) : ℝ)) := by
    have h1 : 1 - (Game.succProbability (ProbComp.eval
        (inversionGame P.func A (P.sched M))) : ℝ) ≤ 1 / ((qDen.eval M : ℕ) : ℝ) := by linarith
    have h2 : 1 / ((qDen.eval M : ℕ) : ℝ) ≤
        1 / (((4 * (P.idxMax M + 2) * (P.rHash M + 2) * (P.idxMax M + 1) *
          C.eval M * pErr.eval M : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by have := hpErr M; have := hC1 M; positivity)
        (by exact_mod_cast hqDen_ge)
    exact h1.trans h2
  have hB_ok : ∀ x : List Bool, x.length = P.sched M →
      cA * ((encPair encUnary encBits (P.sched M, P.func x)).length + 1) ^ dA ≤ B.eval M := by
    intro x hx
    have hsM : P.sched M ≤ Mbound.eval M := by
      have := hS_bd M; simpa [Mbound, encUnary_apply] using this
    have hfx : (P.func x).length ≤ cF * (P.sched M + 1) ^ dF := by
      simpa [hx] using hF_bd x
    have hbase : (encPair encUnary encBits (P.sched M, P.func x)).length + 1 ≤
        2 * Mbound.eval M + cF * (Mbound.eval M + 1) ^ dF + 3 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      have hpow : cF * (P.sched M + 1) ^ dF ≤ cF * (Mbound.eval M + 1) ^ dF :=
        Nat.mul_le_mul_left cF (Nat.pow_le_pow_left (by omega) dF)
      omega
    simpa [B] using Nat.mul_le_mul_left cA (Nat.pow_le_pow_left hbase dA)
  have htail := il_tail_bound_ok P pErr C hpErr hC1 hC_err cH dH cP dP
    (fun m => by simpa [encUnary_apply] using hH m)
    (fun m => by simpa [encUnary_apply] using hPb m) M
  refine ⟨M, hM_ge, fun idx hidx => ?_⟩
  exact il_distInversion_core P pErr C hpErr hC1 hk_cap hδ hlawA hfail hB_ok htail idx hidx

/-- Uniform Impagliazzo–Luby distributional inversion under `¬ ∃ F, IOOneWay F` (`∀ᶠ M`). -/
theorem il_distInversion_of_not_ioOneWay
    (hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F)
    (P : ILParams) (pErr C : Polynomial ℕ)
    (hpErr : ∀ M : ℕ, 0 < pErr.eval M) (hC : ∀ M : ℕ, 8 ≤ C.eval M)
    (hk_cap : ∀ M : ℕ, P.rLenM M + Nat.log 2 (C.eval M) + 1 ≤ P.rHash M)
    (hC_err : ∀ M : ℕ, (4 / 3 : ℝ) * (2 / ((C.eval M : ℕ) : ℝ)) ≤
      1 / (2 * ((pErr.eval M : ℕ) : ℝ))) :
    ∃ (evalA : (ℕ × List Bool) → List Bool → List Bool)
      (B T Tsamp : Polynomial ℕ),
      ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
        (encPair (encPair encUnary encBits) encBits) encBits ∧
      ∀ᶠ M in atTop,
        ∀ idx ≤ P.idxMax M,
          1 - 1 / (((P.idxMax M + 1) * pErr.eval M : ℕ) : ℝ) ≤
            (((BitString.uniformList (P.rLenM M)).map fun r =>
              let u := P.keyFn M idx r
              let Pu := Finset.univ.filter fun r' : BitString (P.rLenM M) =>
                P.keyFn M idx (List.ofFn r') = u
              if hPu : Pu.Nonempty then
                decide (tvDistList (P.rLenM M)
                  (ProbComp.eval (P.ilSampler evalA M idx u (B.eval M)
                    (T.eval M) (C.eval M) (Tsamp.eval M)))
                  ((PMF.uniformOfFinset Pu hPu).map List.ofFn) ≤
                  1 / ((pErr.eval M : ℕ) : ℝ))
              else false) true).toReal := by
  have hC1 : ∀ M : ℕ, 1 ≤ C.eval M := fun M => le_trans (by omega) (hC M)
  have hδ : ∀ M : ℕ, 2 / ((C.eval M : ℕ) : ℝ) ≤ 1 / 4 := fun M => by
    have h8 : (8 : ℝ) ≤ ((C.eval M : ℕ) : ℝ) := by exact_mod_cast hC M
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨cI, dI, hI⟩ := P.poly_idxMax.polyBounded.exists_le
  obtain ⟨cH, dH, hH⟩ := P.poly_rHash.polyBounded.exists_le
  obtain ⟨cC, dC, hCb⟩ := (ComputableInPolyTime.unary_eval C).polyBounded.exists_le
  obtain ⟨cP, dP, hPb⟩ := (ComputableInPolyTime.unary_eval pErr).polyBounded.exists_le
  let qDen : Polynomial ℕ :=
    (Polynomial.C 4 * (Polynomial.C cI * (Polynomial.X + 1) ^ dI + 2) *
      (Polynomial.C cH * (Polynomial.X + 1) ^ dH + 2) *
      (Polynomial.C cI * (Polynomial.X + 1) ^ dI + 1) *
      (Polynomial.C cC * (Polynomial.X + 1) ^ dC + 1) *
      (Polynomial.C cP * (Polynomial.X + 1) ^ dP + 1))
  have hqDen_pos : ∀ S, 0 < qDen.eval S := fun S => by simp [qDen]
  obtain ⟨A, hA_ppt, hA_ev⟩ :=
    exists_ppt_inverter_eventually_of_not_ioOneWay hnoIO P.poly_func hqDen_pos
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := IsPPTOn.exists_total_seeded_evaluator hA_ppt.on
  obtain ⟨cS, dS, hS_bd⟩ := P.poly_sched.polyBounded.exists_le
  obtain ⟨cF, dF, hF_bd⟩ := P.poly_func.polyBounded_length.exists_le
  let Mbound : Polynomial ℕ := Polynomial.C cS * (Polynomial.X + 1) ^ dS
  let B : Polynomial ℕ :=
    Polynomial.C cA * (Polynomial.C 2 * Mbound +
      Polynomial.C cF * (Mbound + 1) ^ dF + Polynomial.C 3) ^ dA
  let T : Polynomial ℕ :=
    Polynomial.C 48 * C * ((Polynomial.C cH * (Polynomial.X + 1) ^ dH + 3) *
      (Polynomial.C 12 * (Polynomial.C cP * (Polynomial.X + 1) ^ dP + 1)))
  let Tsamp : Polynomial ℕ :=
    Polynomial.C 48 * C * (Polynomial.C cP * (Polynomial.X + 1) ^ dP + 1)
  refine ⟨evalA, B, T, Tsamp, hevalA, ?_⟩
  rw [Filter.eventually_atTop] at hA_ev ⊢
  obtain ⟨S₀, hS₀⟩ := hA_ev
  refine ⟨S₀, fun M hM => ?_⟩
  have hS_ge : S₀ ≤ P.sched M := hM.trans (P.strictMono_sched.id_le M)
  have hS := hS₀ (P.sched M) hS_ge
  have hq_mono : qDen.eval M ≤ qDen.eval (P.sched M) :=
    qDen.monotone_eval (P.strictMono_sched.id_le M)
  have hinv_le : 1 / ((qDen.eval (P.sched M) : ℕ) : ℝ) ≤ 1 / ((qDen.eval M : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hqDen_pos M) (by exact_mod_cast hq_mono)
  have hqDen_ge : 4 * (P.idxMax M + 2) * (P.rHash M + 2) * (P.idxMax M + 1) *
      C.eval M * pErr.eval M ≤ qDen.eval M := by
    have hI_M : P.idxMax M ≤ cI * (M + 1) ^ dI := by simpa [encUnary_apply] using hI M
    have hH_M : P.rHash M ≤ cH * (M + 1) ^ dH := by simpa [encUnary_apply] using hH M
    have hC_M : C.eval M ≤ cC * (M + 1) ^ dC := by simpa [encUnary_apply] using hCb M
    have hP_M : pErr.eval M ≤ cP * (M + 1) ^ dP := by simpa [encUnary_apply] using hPb M
    simp only [qDen, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 4 (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hfail : 1 - (Game.succProbability (ProbComp.eval
      (inversionGame P.func A (P.sched M))) : ℝ) ≤
      1 / (((4 * (P.idxMax M + 2) * (P.rHash M + 2) * (P.idxMax M + 1) *
        C.eval M * pErr.eval M : ℕ) : ℝ)) := by
    have h1 : 1 - (Game.succProbability (ProbComp.eval
        (inversionGame P.func A (P.sched M))) : ℝ) ≤ 1 / ((qDen.eval M : ℕ) : ℝ) := by linarith
    have h2 : 1 / ((qDen.eval M : ℕ) : ℝ) ≤
        1 / (((4 * (P.idxMax M + 2) * (P.rHash M + 2) * (P.idxMax M + 1) *
          C.eval M * pErr.eval M : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by have := hpErr M; have := hC1 M; positivity)
        (by exact_mod_cast hqDen_ge)
    exact h1.trans h2
  have hB_ok : ∀ x : List Bool, x.length = P.sched M →
      cA * ((encPair encUnary encBits (P.sched M, P.func x)).length + 1) ^ dA ≤ B.eval M := by
    intro x hx
    have hsM : P.sched M ≤ Mbound.eval M := by
      have := hS_bd M; simpa [Mbound, encUnary_apply] using this
    have hfx : (P.func x).length ≤ cF * (P.sched M + 1) ^ dF := by
      simpa [hx] using hF_bd x
    have hbase : (encPair encUnary encBits (P.sched M, P.func x)).length + 1 ≤
        2 * Mbound.eval M + cF * (Mbound.eval M + 1) ^ dF + 3 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      have hpow : cF * (P.sched M + 1) ^ dF ≤ cF * (Mbound.eval M + 1) ^ dF :=
        Nat.mul_le_mul_left cF (Nat.pow_le_pow_left (by omega) dF)
      omega
    simpa [B] using Nat.mul_le_mul_left cA (Nat.pow_le_pow_left hbase dA)
  have htail := il_tail_bound_ok P pErr C hpErr hC1 hC_err cH dH cP dP
    (fun m => by simpa [encUnary_apply] using hH m)
    (fun m => by simpa [encUnary_apply] using hPb m) M
  intro idx hidx
  exact il_distInversion_core P pErr C hpErr hC1 hk_cap hδ hlawA hfail hB_ok htail idx hidx


end Papers.arxiv_2409_12744
