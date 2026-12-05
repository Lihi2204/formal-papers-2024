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


public import Papers.arxiv_2409_12744.UniformIL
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
# Next-Bit Extrapolation (`t:next-bit-extrapolation`, `sec_preliminaries.tex:63`)
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
  Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 2: Next-Bit Extrapolation (`t:next-bit-extrapolation`,
  `sec_preliminaries.tex:63`) -/

private lemma nextBitDist_eq_of_seeded {D : PMF (List Bool)} {rLen ℓM idx : ℕ}
    {evalS : List Bool → List Bool}
    (hD : D = (BitString.uniformList rLen).map evalS)
    (hD_len : ∀ x ∈ D.support, x.length = ℓM)
    {u : List Bool} (hidx : idx < ℓM)
    {Pu : Finset (BitString rLen)}
    (hPu_eq : Pu = Finset.univ.filter fun r : BitString rLen =>
      (evalS (List.ofFn r)).take (min idx ℓM) = u)
    (hPu : Pu.Nonempty) :
    ((PMF.uniformOfFinset Pu hPu).map List.ofFn).map (fun r => (evalS r).getD idx false) =
      nextBitDist D u := by
  rcases hPu_eq with rfl
  let Pu' := Finset.univ.filter fun r : BitString rLen =>
    (evalS (List.ofFn r)).take (min idx ℓM) = u
  have hu_len : u.length = idx := by
    rcases hPu with ⟨r₀, hr₀⟩
    have hr₀' := (Finset.mem_filter.mp hr₀).2
    have hmem : evalS (List.ofFn r₀) ∈ D.support := by
      rw [hD, PMF.mem_support_map_iff]
      refine ⟨List.ofFn r₀, ?_, rfl⟩
      rw [BitString.uniformList, PMF.mem_support_map_iff]
      exact ⟨r₀, by simp [PMF.mem_support_iff], rfl⟩
    have hlen₀ := hD_len _ hmem
    rw [← hr₀', List.length_take, hlen₀]
    omega
  have hprefix_pos : 0 < prefixProb D u := by
    rcases hPu with ⟨r₀, hr₀⟩
    have hr₀' := (Finset.mem_filter.mp hr₀).2
    have hsupp : evalS (List.ofFn r₀) ∈ D.support := by
      rw [hD, PMF.mem_support_map_iff]
      refine ⟨List.ofFn r₀, ?_, rfl⟩
      rw [BitString.uniformList, PMF.mem_support_map_iff]
      exact ⟨r₀, by simp [PMF.mem_support_iff], rfl⟩
    have hu_take : (evalS (List.ofFn r₀)).take u.length = u := by
      simpa [hu_len, Nat.min_eq_left hidx.le] using hr₀'
    have happly_le : D (evalS (List.ofFn r₀)) ≤
        (D.map fun z => decide (z.take u.length = u)) true := by
      rw [PMF.map_apply]
      have h1 : D (evalS (List.ofFn r₀)) =
          @ite ℝ≥0∞ (true = decide ((evalS (List.ofFn r₀)).take u.length = u))
            (Classical.propDecidable _) (D (evalS (List.ofFn r₀))) 0 := by
        rw [ite_eq_left (decide_eq_true hu_take).symm]
      exact h1 ▸ le_tsum (fun z => @ite ℝ≥0∞ (true = decide (z.take u.length = u))
        (Classical.propDecidable _) (D z) 0) (evalS (List.ofFn r₀))
    have hpos_enn : 0 < (D.map fun z => decide (z.take u.length = u)) true :=
      lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hsupp)) happly_le
    exact ENNReal.toReal_pos hpos_enn.ne' (PMF.apply_ne_top _ _)
  have hpref_u : prefixProb D u = (Pu'.card : ℝ) / (2 : ℝ) ^ rLen := by
    rw [prefixProb_eq]
    rw [hD, PMF.map_comp, BitString.uniformList, PMF.map_comp, PMF.map_apply,
      ENNReal.tsum_toReal_eq (fun _ => by
        split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top),
      tsum_fintype]
    trans ∑ r : BitString rLen, if r ∈ Pu' then 1 / (2 : ℝ) ^ rLen else 0
    · refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [Function.comp_def]
      by_cases hr : r ∈ Pu'
      · have hr' := (Finset.mem_filter.mp hr).2
        have ht : true = decide ((evalS (List.ofFn r)).take u.length = u) :=
          (decide_eq_true (by simpa [hu_len, Nat.min_eq_left hidx.le] using hr')).symm
        rw [ite_eq_left hr, ite_eq_left ht, PMF.uniformOfFintype_apply, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Nat.cast_pow, Nat.cast_ofNat, one_div]
      · have hne : ¬ (true = decide ((evalS (List.ofFn r)).take u.length = u)) := fun h =>
          hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [hu_len, Nat.min_eq_left hidx.le] using of_decide_eq_true h.symm⟩)
        rw [ite_eq_right hr, ite_eq_right hne, ENNReal.toReal_zero]
    · simp [Finset.sum_ite_mem, nsmul_eq_mul, div_eq_mul_inv]
  let PuT := Pu'.filter fun r : BitString rLen => (evalS (List.ofFn r)).getD idx false = true
  have hpref_ut : prefixProb D (u ++ [true]) = (PuT.card : ℝ) / (2 : ℝ) ^ rLen := by
    rw [prefixProb_eq]
    rw [hD, PMF.map_comp, BitString.uniformList, PMF.map_comp, PMF.map_apply,
      ENNReal.tsum_toReal_eq (fun _ => by
        split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top),
      tsum_fintype]
    have hiff : ∀ r : BitString rLen,
        ((evalS (List.ofFn r)).take (u ++ [true]).length = u ++ [true]) ↔ r ∈ PuT := by
      intro r
      have hmem : evalS (List.ofFn r) ∈ D.support := by
        rw [hD, PMF.mem_support_map_iff]
        refine ⟨List.ofFn r, ?_, rfl⟩
        rw [BitString.uniformList, PMF.mem_support_map_iff]
        exact ⟨r, by simp [PMF.mem_support_iff], rfl⟩
      have hlen : (evalS (List.ofFn r)).length = ℓM := hD_len _ hmem
      have hidx_lt : idx < (evalS (List.ofFn r)).length := by omega
      rw [List.length_append, List.length_singleton, hu_len]
      constructor
      · intro htake
        have htake_idx : (evalS (List.ofFn r)).take idx = u := by
          calc (evalS (List.ofFn r)).take idx =
                ((evalS (List.ofFn r)).take (idx + 1)).take idx := by
                  rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
            _ = (u ++ [true]).take idx := by rw [htake]
            _ = u := by simp [hu_len]
        have hbit : (evalS (List.ofFn r)).getD idx false = true := by
          have := congrArg (fun l : List Bool => l[idx]?) htake
          simp only [List.getElem?_take_of_lt (Nat.lt_succ_self idx)] at this
          rw [List.getElem?_eq_getElem hidx_lt] at this
          have hr : (u ++ [true])[idx]? = some true := by
            rw [List.getElem?_append_right (by omega), hu_len, Nat.sub_self]; rfl
          rw [hr] at this
          have helem : (evalS (List.ofFn r))[idx]'hidx_lt = true := Option.some.inj this
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
            helem]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [Nat.min_eq_left hidx.le] using htake_idx⟩, hbit⟩
      · intro hr
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
        have h2 := (Finset.mem_filter.mp hr).2
        have htake_idx : (evalS (List.ofFn r)).take idx = u := by
          simpa [Nat.min_eq_left hidx.le] using h1
        have helem : (evalS (List.ofFn r))[idx]'hidx_lt = true := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt] using h2
        rw [List.take_succ_eq_append_getElem hidx_lt, htake_idx, helem]
    trans ∑ r : BitString rLen, if r ∈ PuT then 1 / (2 : ℝ) ^ rLen else 0
    · refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [Function.comp_def]
      by_cases hr : r ∈ PuT
      · have ht : true = decide ((evalS (List.ofFn r)).take (u ++ [true]).length =
            u ++ [true]) := (decide_eq_true ((hiff r).mpr hr)).symm
        rw [ite_eq_left hr, ite_eq_left ht, PMF.uniformOfFintype_apply, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Nat.cast_pow, Nat.cast_ofNat, one_div]
      · have hne : ¬ (true = decide ((evalS (List.ofFn r)).take (u ++ [true]).length =
            u ++ [true])) := fun h => hr ((hiff r).mp (of_decide_eq_true h.symm))
        rw [ite_eq_right hr, ite_eq_right hne, ENNReal.toReal_zero]
    · simp [Finset.sum_ite_mem, nsmul_eq_mul, div_eq_mul_inv]
  have htrue_real :
      ((((PMF.uniformOfFinset Pu' hPu).map List.ofFn).map
        fun r => (evalS r).getD idx false) true).toReal =
      ((nextBitDist D u) true).toReal := by
    have hL : ((((PMF.uniformOfFinset Pu' hPu).map List.ofFn).map
        fun r => (evalS r).getD idx false) true).toReal =
        (PuT.card : ℝ) / (Pu'.card : ℝ) := by
      rw [PMF.map_comp, PMF.map_apply, ENNReal.tsum_toReal_eq (fun _ => by
          split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top),
        tsum_fintype]
      trans ∑ r : BitString rLen, if r ∈ PuT then (Pu'.card : ℝ)⁻¹ else 0
      · refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [Function.comp_def]
        by_cases hr : r ∈ PuT
        · have hrPu : r ∈ Pu' := (Finset.mem_filter.mp hr).1
          have hbit : true = (evalS (List.ofFn r)).getD idx false :=
            (Finset.mem_filter.mp hr).2.symm
          rw [ite_eq_left hr, ite_eq_left hbit, PMF.uniformOfFinset_apply, ite_eq_left hrPu,
            ENNReal.toReal_inv, ENNReal.toReal_natCast]
        · rw [ite_eq_right hr]
          by_cases hrPu : r ∈ Pu'
          · have hne : ¬ (true = (evalS (List.ofFn r)).getD idx false) := fun h =>
              hr (Finset.mem_filter.mpr ⟨hrPu, h.symm⟩)
            rw [ite_eq_right hne, ENNReal.toReal_zero]
          · by_cases hbit : true = (evalS (List.ofFn r)).getD idx false
            · rw [ite_eq_left hbit, PMF.uniformOfFinset_apply, ite_eq_right hrPu,
                ENNReal.toReal_zero]
            · rw [ite_eq_right hbit, ENNReal.toReal_zero]
      · simp [Finset.sum_ite_mem, nsmul_eq_mul, div_eq_mul_inv]
    have hR : ((nextBitDist D u) true).toReal = (PuT.card : ℝ) / (Pu'.card : ℝ) := by
      rw [nextBitDist_toReal_true_of_pos hprefix_pos, prefixCondProb_eq, hpref_ut, hpref_u]
      have hpow_ne : (2 : ℝ) ^ rLen ≠ 0 := by positivity
      field_simp [hpow_ne]
    rw [hL, hR]
  ext b
  cases b
  · have hsumL := PMF.sum_toReal
      (((PMF.uniformOfFinset Pu' hPu).map List.ofFn).map fun r => (evalS r).getD idx false)
    have hsumR := PMF.sum_toReal (nextBitDist D u)
    rw [Fintype.sum_bool] at hsumL hsumR
    have hf : ((((PMF.uniformOfFinset Pu' hPu).map List.ofFn).map
        fun r => (evalS r).getD idx false) false).toReal = ((nextBitDist D u) false).toReal := by
      linarith
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hf
  · exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      htrue_real

private theorem tsum_finset_sum_ennreal {ι α : Type*}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj, ih]
    rw [← tsum_add]

private lemma prob_exists_bad_prefix_le {D : PMF (List Bool)} {ℓM : ℕ}
    (bad : ℕ → List Bool → Bool) {δ : ℝ}
    (hstep : ∀ i < ℓM, (((D.map fun x => bad i (x.take i))) true).toReal ≤ δ) :
    (((D.map fun x => decide (∃ i < ℓM, bad i (x.take i) = true))) true).toReal ≤
      (ℓM : ℝ) * δ := by
  have henn :
      ((D.map fun x => decide (∃ i < ℓM, bad i (x.take i) = true))) true ≤
      ∑ i ∈ Finset.range ℓM, ((D.map fun x => bad i (x.take i))) true := by
    simp_rw [PMF.map_apply]
    rw [tsum_finset_sum_ennreal]
    refine tsum_le_tsum fun x => ?_
    by_cases hex : ∃ i < ℓM, bad i (x.take i) = true
    · rw [ite_eq_left (decide_eq_true hex).symm]
      rcases hex with ⟨i, hi, hbi⟩
      have h1 : D x = @ite ℝ≥0∞ (true = bad i (x.take i))
          (Classical.propDecidable _) (D x) 0 := by
        rw [ite_eq_left hbi.symm]
      exact le_trans (le_of_eq h1) (Finset.single_le_sum
        (f := fun j => @ite ℝ≥0∞ (true = bad j (x.take j)) (Classical.propDecidable _) (D x) 0)
        (fun _ _ => bot_le) (Finset.mem_range.mpr hi))
    · simp [hex]
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _) henn
  rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hreal
  calc _ ≤ ∑ i ∈ Finset.range ℓM, (((D.map fun x => bad i (x.take i))) true).toReal := hreal
    _ ≤ ∑ _i ∈ Finset.range ℓM, δ :=
        Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)
    _ = (ℓM : ℝ) * δ := by simp [nsmul_eq_mul]

private lemma length_of_mem_support_sampleBlockCapped {α : Type}
    (spec : BlockRejectionSpec α) (fallback : α) (trials : ℕ) (P : α → Prop)
    (hfb : P fallback) (hatt : ∀ w ∈ (BitString.uniformList spec.width).support,
      ∀ a, spec.attempt w = some a → P a)
    {x : α} (hx : x ∈ (ProbComp.eval
      (Cslib.ProbComp.sampleBlockCapped spec fallback trials)).support) :
    P x := by
  rw [Cslib.ProbComp.eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
    ← Cslib.ProbComp.eval_sampleSeededTrials, ← Cslib.ProbComp.eval_sampleBlockTrials_eq_seeded,
    PMF.mem_support_map_iff] at hx
  rcases hx with ⟨o, ho, rfl⟩
  cases o with
  | none => exact hfb
  | some a =>
    clear hfb
    induction trials with
    | zero => simp [Cslib.ProbComp.sampleBlockTrials] at ho
    | succ t ih =>
      rw [Cslib.ProbComp.sampleBlockTrials, ProbComp.eval_bind, BitString.eval_sampleList,
        PMF.mem_support_bind_iff] at ho
      rcases ho with ⟨block, hblock, hmatch⟩
      cases ha : spec.attempt block with
      | some a' =>
        simp only [ha, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmatch
        rw [Option.getD_some, Option.some.inj hmatch]
        exact hatt block hblock a' ha
      | none =>
        simp only [ha] at hmatch
        exact ih hmatch

private lemma ilSampler_support_length (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    {M idx B T C Tsamp : ℕ} {u r' : List Bool}
    (hr' : r' ∈ (ProbComp.eval (P.ilSampler evalA M idx u B T C Tsamp)).support) :
    r'.length = P.rLenM M := by
  rw [ILParams.ilSampler_eq] at hr'
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr'
  rcases hr' with ⟨k, hk, hsub⟩
  have hk_le : k ≤ P.rHash M := by
    simp only [ILParams.ilEstK_eq, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
    rcases hk with ⟨_, _, rfl⟩
    exact Nat.findGreatest_le _
  refine length_of_mem_support_sampleBlockCapped (P.ilBitBlockSpec evalA M idx u k B |> fun _ =>
    P.ilBlockSpec evalA M idx u k B) (List.replicate (P.rLenM M) false) Tsamp
    (fun l => l.length = P.rLenM M) (by simp) (fun w hw a ha => ?_) hsub
  have hw_len : w.length = P.trialWidth M B := BitString.length_of_mem_support_uniformList hw
  exact (ilTrial_eq_some_spec P hk_le hw_len ha).2.2.1

private structure NextBitILSetup (D : ℕ → PMF (List Bool)) (ℓ : ℕ → ℕ) where
  P : ILParams
  evalS : ℕ → List Bool → List Bool
  hevalS : ComputableInPolyTime (fun p : ℕ × List Bool => evalS p.1 p.2)
    (encPair encUnary encBits) encBits
  pErrMon : Polynomial ℕ
  C : Polynomial ℕ
  hpErrMon_pos : ∀ M : ℕ, 0 < pErrMon.eval M
  hC_pos : ∀ M : ℕ, 8 ≤ C.eval M
  hk_cap : ∀ M : ℕ, P.rLenM M + Nat.log 2 (C.eval M) + 1 ≤ P.rHash M
  hC_err : ∀ M : ℕ, (4 / 3 : ℝ) * (2 / ((C.eval M : ℕ) : ℝ)) ≤
    1 / (2 * ((pErrMon.eval M : ℕ) : ℝ))
  hD_eq : ∀ M : ℕ, D M = (BitString.uniformList (P.rLenM M)).map (evalS M)
  hℓ_le : ∀ M : ℕ, ℓ M ≤ P.idxMax M
  hkeyFn : ∀ M idx r, P.keyFn M idx r = (evalS M r).take (min idx (ℓ M))

private noncomputable def mkNextBitILSetup {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ}
    (hD : PolySamplable D ℓ) (pErr : Polynomial ℕ) :
    { S : NextBitILSetup D ℓ // ∀ M, pErr.eval M ≤ S.pErrMon.eval M } := by
  classical
  have hsamp := Classical.choose_spec hD.exists_sampler
  let sample := Classical.choose hD.exists_sampler
  have hS_ppt : IsPPTOn encUnary encBits sample := hsamp.1
  have hS_eval : ∀ n, ProbComp.eval (sample n) = D n := hsamp.2
  have hev := IsPPTOn.exists_total_seeded_evaluator hS_ppt
  let cs := Classical.choose hev
  let ds := Classical.choose (Classical.choose_spec hev)
  let evalS := Classical.choose (Classical.choose_spec (Classical.choose_spec hev))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hev))
  have hevalS : ComputableInPolyTime (fun p : ℕ × List Bool => evalS p.1 p.2)
      (encPair encUnary encBits) encBits := hspec.1
  have hlawS : ∀ M len, cs * ((encUnary M).length + 1) ^ ds ≤ len →
      ProbComp.eval (sample M) = (BitString.uniformList len).map (evalS M) := hspec.2.2
  have hℓb := hD.polyTime_len.polyBounded.exists_le
  let cℓ := Classical.choose hℓb
  let dℓ := Classical.choose (Classical.choose_spec hℓb)
  have hcℓ : ∀ M, ℓ M ≤ cℓ * (M + 1) ^ dℓ := fun M => by
    have h := Classical.choose_spec (Classical.choose_spec hℓb) M
    dsimp only [cℓ, dℓ]
    simpa [encUnary_apply] using h
  have hPb := (ComputableInPolyTime.unary_eval pErr).polyBounded.exists_le
  let cP := Classical.choose hPb
  let dP := Classical.choose (Classical.choose_spec hPb)
  have hcP : ∀ M, pErr.eval M ≤ cP * (M + 1) ^ dP := fun M => by
    have h := Classical.choose_spec (Classical.choose_spec hPb) M
    dsimp only [cP, dP]
    simpa [encUnary_apply] using h
  let pErrMon : Polynomial ℕ := Polynomial.C cP * (Polynomial.X + 1) ^ dP + 1
  let C : Polynomial ℕ := Polynomial.C 16 * pErrMon
  let idxMaxFn : ℕ → ℕ := fun M => cℓ * (M + 1) ^ dℓ + 1
  let rLenFn : ℕ → ℕ := fun M => cs * (2 * M + 1) ^ ds + 1
  let rHashFn : ℕ → ℕ := fun M => rLenFn M + C.eval M + 1
  let keyFn : ℕ → ℕ → List Bool → List Bool := fun M idx r => (evalS M r).take (min idx (ℓ M))
  have hC_mono : Monotone C.eval := fun a b hab => C.monotone_eval hab
  let P : ILParams :=
    { idxMax := idxMaxFn
      rLenM := rLenFn
      rHash := rHashFn
      keyFn := keyFn
      mono_idxMax := fun a b hab => by
        dsimp [idxMaxFn]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left cℓ (Nat.pow_le_pow_left (by omega) dℓ)) 1
      mono_rLenM := fun a b hab => by
        dsimp [rLenFn]
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)) 1
      mono_rHash := fun a b hab => by
        dsimp [rHashFn]
        have h1 : rLenFn a ≤ rLenFn b := Nat.add_le_add_right
          (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)) 1
        have h2 : C.eval a ≤ C.eval b := hC_mono hab
        omega
      poly_idxMax := by dsimp [idxMaxFn]; fun_prop
      poly_rLenM := by dsimp [rLenFn]; fun_prop
      poly_rHash := by
        have hC_poly : ComputableInPolyTime C.eval encUnary encUnary :=
          ComputableInPolyTime.unary_eval C
        dsimp [rHashFn, rLenFn]
        fun_prop
      poly_keyFn := by
        have hℓ_poly := hD.polyTime_len
        dsimp [keyFn]
        fun_prop }
  refine ⟨⟨P, evalS, hevalS, pErrMon, C,
    fun M => by simp [pErrMon],
    fun M => by
      have hp1 : 1 ≤ pErrMon.eval M := by simp [pErrMon]
      have hCeq : C.eval M = 16 * pErrMon.eval M := by simp [C]
      omega,
    fun M => by
      have hlog := Nat.log_le_self 2 (C.eval M)
      dsimp [P, rHashFn]
      omega,
    fun M => by
      have hCeq : ((C.eval M : ℕ) : ℝ) = 16 * ((pErrMon.eval M : ℕ) : ℝ) := by
        simp [C, Polynomial.eval_mul, Nat.cast_mul]
      rw [hCeq]
      have hpos : 0 < ((pErrMon.eval M : ℕ) : ℝ) := by
        exact_mod_cast (by simp [pErrMon] : 0 < pErrMon.eval M)
      field_simp [hpos.ne']
      norm_num,
    fun M => by
      rw [← hS_eval M]
      refine hlawS M (P.rLenM M) ?_
      have hle : ((encUnary M).length + 1) ^ ds ≤ (2 * M + 1) ^ ds :=
        Nat.pow_le_pow_left (by simp [encUnary_apply]; omega) ds
      calc cs * ((encUnary M).length + 1) ^ ds ≤ cs * (2 * M + 1) ^ ds :=
            Nat.mul_le_mul_left cs hle
        _ ≤ P.rLenM M := by simp [P, rLenFn],
    fun M => by calc ℓ M ≤ cℓ * (M + 1) ^ dℓ := hcℓ M
      _ ≤ P.idxMax M := by simp [P, idxMaxFn],
    fun _ _ _ => rfl⟩,
    fun M => by
      have hpM : pErrMon.eval M = cP * (M + 1) ^ dP + 1 := by simp [pErrMon]
      rw [hpM]
      exact (hcP M).trans (Nat.le_add_right _ 1)⟩

private noncomputable def nextBitExtrapolator (P : ILParams) (ℓ : ℕ → ℕ)
    (evalS : ℕ → List Bool → List Bool)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (B T C Tsamp : Polynomial ℕ) : List Bool × ℕ → ProbComp Bool :=
  fun (u, M) =>
    if u.length < ℓ M then do
      let r' ← P.ilSampler evalA M u.length u (B.eval M) (T.eval M) (C.eval M) (Tsamp.eval M)
      pure ((evalS M r').getD u.length false)
    else pure false

private lemma isPPTOn_nextBitExtrapolator (P : ILParams) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {evalS : ℕ → List Bool → List Bool}
    (hevalS : ComputableInPolyTime (fun p : ℕ × List Bool => evalS p.1 p.2)
      (encPair encUnary encBits) encBits)
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits)
    (B T C Tsamp : Polynomial ℕ) :
    IsPPTOn (encPair encBits encUnary) encBool
      (nextBitExtrapolator P ℓ evalS evalA B T C Tsamp) := by
  let EIn := encPair encBits encUnary
  have hu : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) EIn encBits :=
    ComputableInPolyTime.fst encBits encUnary
  have hM : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) EIn encUnary :=
    ComputableInPolyTime.snd encBits encUnary
  have hlenU : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length) EIn encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp hu
  have hpre : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (((p.2, p.1.length), p.1),
          (((B.eval p.2, T.eval p.2), C.eval p.2), Tsamp.eval p.2)))
      EIn
      (encPair (encPair (encPair encUnary encUnary) encBits)
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)) := by
    have := ComputableInPolyTime.unary_eval B
    have := ComputableInPolyTime.unary_eval T
    have := ComputableInPolyTime.unary_eval C
    have := ComputableInPolyTime.unary_eval Tsamp
    fun_prop
  have hsamp : IsPPTOn EIn encBits
      (fun p : List Bool × ℕ =>
        P.ilSampler evalA p.2 p.1.length p.1 (B.eval p.2) (T.eval p.2) (C.eval p.2)
          (Tsamp.eval p.2)) :=
    (isPPTOn_ilSampler P hevalA).preprocess hpre
  have hpost : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool => (evalS q.1.2 q.2).getD q.1.1.length false)
      (encPair EIn encBits) encBool := by
    fun_prop
  have hbranch : IsPPTOn EIn encBool
      (fun p : List Bool × ℕ =>
        (fun r' => (evalS p.2 r').getD p.1.length false) <$>
          P.ilSampler evalA p.2 p.1.length p.1 (B.eval p.2) (T.eval p.2) (C.eval p.2)
            (Tsamp.eval p.2)) :=
    hsamp.map_with hpost
  have hcond : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.1.length < ℓ p.2))
      EIn encBool :=
    ComputableInPolyTime.unary_lt' hlenU (hℓ.comp hM)
  have hite := IsPPTOn.ite hcond hbranch ((ComputableInPolyTime.const false).isPPTOn)
  refine hite.congr fun p => ?_
  rcases p with ⟨u, M⟩
  unfold nextBitExtrapolator
  simp only [bind_pure_comp]

private lemma nextBitExtrapolator_prob_good {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ}
    (hD_len : ∀ n x, x ∈ (D n).support → x.length = ℓ n)
    (S : NextBitILSetup D ℓ)
    {evalA : (ℕ × List Bool) → List Bool → List Bool} {B T Tsamp : Polynomial ℕ}
    {pErr : Polynomial ℕ} (hpErr_pos : ∀ n : ℕ, 0 < pErr.eval n)
    (hpErr_le : ∀ n : ℕ, pErr.eval n ≤ S.pErrMon.eval n)
    {n : ℕ}
    (hIL : ∀ idx ≤ S.P.idxMax n,
      1 - 1 / (((S.P.idxMax n + 1) * S.pErrMon.eval n : ℕ) : ℝ) ≤
        (((BitString.uniformList (S.P.rLenM n)).map fun r =>
          let u := S.P.keyFn n idx r
          let Pu := Finset.univ.filter fun r' : BitString (S.P.rLenM n) =>
            S.P.keyFn n idx (List.ofFn r') = u
          if hPu : Pu.Nonempty then
            decide (tvDistList (S.P.rLenM n)
              (ProbComp.eval (S.P.ilSampler evalA n idx u (B.eval n)
                (T.eval n) (S.C.eval n) (Tsamp.eval n)))
              ((PMF.uniformOfFinset Pu hPu).map List.ofFn) ≤ 1 / ((S.pErrMon.eval n : ℕ) : ℝ))
          else false) true).toReal) :
    1 - 1 / ((pErr.eval n : ℕ) : ℝ) ≤
      (((D n).map fun x =>
        decide (∀ i < ℓ n,
          dist (ProbComp.eval (nextBitExtrapolator S.P ℓ S.evalS evalA B T S.C Tsamp
            (x.take i, n)))
            (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ))) true).toReal := by
  let Ext := nextBitExtrapolator S.P ℓ S.evalS evalA B T S.C Tsamp
  let bad : ℕ → List Bool → Bool := fun i u =>
    !decide (dist (ProbComp.eval (Ext (u, n))) (nextBitDist (D n) u) ≤
      1 / ((pErr.eval n : ℕ) : ℝ))
  have hstep : ∀ i < ℓ n,
      (((D n).map fun x => bad i (x.take i)) true).toReal ≤
        1 / (((S.P.idxMax n + 1) * S.pErrMon.eval n : ℕ) : ℝ) := by
    intro i hi
    have hi_idx : i ≤ S.P.idxMax n := hi.le.trans (S.hℓ_le n)
    have hIL_i := hIL i hi_idx
    let goodR : List Bool → Bool := fun r =>
      let u := S.P.keyFn n i r
      let Pu := Finset.univ.filter fun r' : BitString (S.P.rLenM n) =>
        S.P.keyFn n i (List.ofFn r') = u
      if hPu : Pu.Nonempty then
        decide (tvDistList (S.P.rLenM n)
          (ProbComp.eval (S.P.ilSampler evalA n i u (B.eval n)
            (T.eval n) (S.C.eval n) (Tsamp.eval n)))
          ((PMF.uniformOfFinset Pu hPu).map List.ofFn) ≤ 1 / ((S.pErrMon.eval n : ℕ) : ℝ))
      else false
    have hgood_impl : ∀ r ∈ (BitString.uniformList (S.P.rLenM n)).support,
        goodR r = true → !bad i ((S.evalS n r).take i) = true := by
      intro r hr hgr
      have hrlen := BitString.length_of_mem_support_uniformList hr
      let u := S.P.keyFn n i r
      have hSr_mem : S.evalS n r ∈ (D n).support := by
        rw [S.hD_eq n, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩
      have hSr_len : (S.evalS n r).length = ℓ n := hD_len n _ hSr_mem
      have hu_eq : (S.evalS n r).take i = u := by
        dsimp only [u]; rw [S.hkeyFn, Nat.min_eq_left hi.le]
      have hu_len : u.length = i := by
        rw [← hu_eq, List.length_take, hSr_len]; exact Nat.min_eq_left hi.le
      let rBit : BitString (S.P.rLenM n) := BitString.ofList (S.P.rLenM n) r
      let Pu := Finset.univ.filter fun r' : BitString (S.P.rLenM n) =>
        S.P.keyFn n i (List.ofFn r') = u
      have hPu : Pu.Nonempty := ⟨rBit, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [rBit, BitString.ofFn_ofList hrlen, u]⟩⟩
      dsimp only [goodR] at hgr
      rw [dite_eq_left hPu] at hgr
      have htv : tvDistList (S.P.rLenM n)
          (ProbComp.eval (S.P.ilSampler evalA n i u (B.eval n)
            (T.eval n) (S.C.eval n) (Tsamp.eval n)))
          ((PMF.uniformOfFinset Pu hPu).map List.ofFn) ≤ 1 / ((S.pErrMon.eval n : ℕ) : ℝ) :=
        of_decide_eq_true hgr
      have hExt_eq : ProbComp.eval (Ext (u, n)) =
          (ProbComp.eval (S.P.ilSampler evalA n i u (B.eval n)
            (T.eval n) (S.C.eval n) (Tsamp.eval n))).map fun r' => (S.evalS n r').getD i false := by
        dsimp only [Ext, nextBitExtrapolator]
        rw [ite_eq_left (by rw [hu_len]; exact hi), hu_len, ProbComp.eval_bind]
        rfl
      have hnb_eq := nextBitDist_eq_of_seeded (S.hD_eq n) (hD_len n) hi
        (u := u) (Pu := Pu) (by ext r'; simp [Pu, S.hkeyFn]) hPu
      have hsupp1 : ∀ r' ∈ (ProbComp.eval (S.P.ilSampler evalA n i u (B.eval n)
          (T.eval n) (S.C.eval n) (Tsamp.eval n))).support, r'.length = S.P.rLenM n :=
        fun _ hr' => ilSampler_support_length S.P evalA hr'
      have hsupp2 : ∀ r' ∈ ((PMF.uniformOfFinset Pu hPu).map List.ofFn).support,
          r'.length = S.P.rLenM n := by
        intro r' hr'
        rw [PMF.mem_support_map_iff] at hr'
        rcases hr' with ⟨b, _, rfl⟩
        exact List.length_ofFn
      have hdist_le : dist (ProbComp.eval (Ext (u, n))) (nextBitDist (D n) u) ≤
          1 / ((pErr.eval n : ℕ) : ℝ) := by
        rw [hExt_eq, ← hnb_eq]
        refine (dist_map_bool_le_tvDistList _ _ hsupp1 hsupp2 _).trans (htv.trans ?_)
        exact one_div_le_one_div_of_le (by exact_mod_cast hpErr_pos n)
          (by exact_mod_cast hpErr_le n)
      have hb : bad i u = false := by
        dsimp only [bad]
        rw [Bool.not_eq_false', decide_eq_true_eq]
        exact hdist_le
      rw [hu_eq, hb]; rfl
    have hD_good :
        ((BitString.uniformList (S.P.rLenM n)).map goodR) true ≤
          ((D n).map fun x => !bad i (x.take i)) true := by
      rw [S.hD_eq n, PMF.map_comp, PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun r => ?_
      by_cases hr : r ∈ (BitString.uniformList (S.P.rLenM n)).support
      · by_cases hg : goodR r = true
        · have hb := hgood_impl r hr hg
          change (!bad i ((S.evalS n r).take i)) = true at hb
          simp [hg, hb]
        · have hg' : goodR r = false := Bool.eq_false_iff.mpr hg
          simp [hg']
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hr]
    have hD_good_real :
        1 - 1 / (((S.P.idxMax n + 1) * S.pErrMon.eval n : ℕ) : ℝ) ≤
          (((D n).map fun x => !bad i (x.take i)) true).toReal :=
      hIL_i.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hD_good)
    have hcomp := Probability.PMF.map_not_true (D n) (fun x => bad i (x.take i))
    have hcomp_real :
        (((D n).map fun x => !bad i (x.take i)) true).toReal =
          1 - (((D n).map fun x => bad i (x.take i)) true).toReal := by
      rw [hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
        ENNReal.toReal_one]
    linarith
  have hbad_all := prob_exists_bad_prefix_le bad hstep
  have hℓ_bound : (ℓ n : ℝ) * (1 / (((S.P.idxMax n + 1) * S.pErrMon.eval n : ℕ) : ℝ)) ≤
      1 / ((pErr.eval n : ℕ) : ℝ) := by
    have hidx_pos : (0 : ℝ) < (S.P.idxMax n + 1 : ℕ) := by positivity
    have hpM_pos : (0 : ℝ) < ((S.pErrMon.eval n : ℕ) : ℝ) := by exact_mod_cast S.hpErrMon_pos n
    have hp_pos : (0 : ℝ) < ((pErr.eval n : ℕ) : ℝ) := by exact_mod_cast hpErr_pos n
    calc (ℓ n : ℝ) * (1 / (((S.P.idxMax n + 1) * S.pErrMon.eval n : ℕ) : ℝ))
        ≤ (S.P.idxMax n + 1 : ℕ) * (1 / (((S.P.idxMax n +
          1 : ℕ) : ℝ) * ((S.pErrMon.eval n : ℕ) : ℝ))) := by
          push_cast
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (S.hℓ_le n).trans (Nat.le_succ _)
      _ = 1 / ((S.pErrMon.eval n : ℕ) : ℝ) := by field_simp [hidx_pos.ne']
      _ ≤ 1 / ((pErr.eval n : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hp_pos (by exact_mod_cast hpErr_le n)
  have hnot_eq : (fun x : List Bool => !decide (∃ i < ℓ n, bad i (x.take i) = true)) =
      fun x => decide (∀ i < ℓ n,
        dist (ProbComp.eval (Ext (x.take i, n)))
          (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ)) := by
    funext x
    by_cases hex : ∃ i < ℓ n, bad i (x.take i) = true
    · rw [decide_eq_true hex, Bool.not_true]
      obtain ⟨i, hi, hbi⟩ := hex
      have hnot : ¬ ∀ i < ℓ n,
          dist (ProbComp.eval (Ext (x.take i, n)))
            (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ) := by
        intro hall
        have hd : bad i (x.take i) = false := by
          simp only [bad, Bool.not_eq_false', decide_eq_true (hall i hi)]
        exact Bool.false_ne_true (hd.symm.trans hbi)
      rw [decide_eq_false hnot]
    · have hall : ∀ i < ℓ n,
          dist (ProbComp.eval (Ext (x.take i, n)))
            (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ) := by
        intro i hi
        by_contra hlt
        exact hex ⟨i, hi, by simp only [bad, decide_eq_false hlt]; rfl⟩
      rw [decide_eq_false hex, Bool.not_false, decide_eq_true hall]
  have hcomp := Probability.PMF.map_not_true (D n) (fun x => decide (∃ i < ℓ n, bad i (x.take i) =
    true))
  have hcomp_real :
      (((D n).map fun x => !decide (∃ i < ℓ n, bad i (x.take i) = true)) true).toReal =
        1 - (((D n).map fun x => decide (∃ i < ℓ n, bad i (x.take i) = true)) true).toReal := by
    rw [hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  rw [← hnot_eq, hcomp_real]
  linarith

/-- **Lemma (`t:next-bit-extrapolation`, `sec_preliminaries.tex:63`, IO OWF non-existence)**:
if standard (a.e.) one-way functions do not exist, then for every `PolySamplable D ℓ` and every
positive polynomial `pErr`, there exists a uniform PPT next-bit extrapolator `Ext` succeeding on all
indices `i < ℓ n` with probability `≥ 1 - 1 / pErr(n)` for infinitely many `n`. -/
theorem thm_nextBitExtrapolation_io
    (hnoOWF : ¬ ∃ F : List Bool → List Bool, OneWay F)
    {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ}
    (hD : PolySamplable D ℓ) {pErr : Polynomial ℕ} (hpErr : ∀ n : ℕ, 0 < pErr.eval n) :
    ∃ Ext : List Bool × ℕ → ProbComp Bool,
      IsPPTOn (encPair encBits encUnary) encBool Ext ∧
      ∃ᶠ n in atTop,
        1 - 1 / ((pErr.eval n : ℕ) : ℝ) ≤
          (((D n).map fun x =>
            decide (∀ i < ℓ n,
              dist (ProbComp.eval (Ext (x.take i, n)))
                (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ))) true).toReal := by
  obtain ⟨S, hpErr_le⟩ := mkNextBitILSetup hD pErr
  obtain ⟨evalA, B, T, Tsamp, hevalA, hfreq⟩ :=
    il_distInversion_of_not_oneWay hnoOWF S.P S.pErrMon S.C
      S.hpErrMon_pos S.hC_pos S.hk_cap S.hC_err
  refine ⟨nextBitExtrapolator S.P ℓ S.evalS evalA B T S.C Tsamp,
    isPPTOn_nextBitExtrapolator S.P hD.polyTime_len S.hevalS hevalA B T S.C Tsamp, ?_⟩
  exact hfreq.mono fun n hIL => nextBitExtrapolator_prob_good hD.support_len S hpErr hpErr_le hIL

private noncomputable def staticNextBitTable (D : ℕ → PMF (List Bool)) (ℓ : ℕ → ℕ)
    (N₀ w : ℕ) : List ((ℕ × List Bool) × ℕ) := by
  classical
  let keys : Finset (ℕ × List Bool) :=
    (Finset.range N₀).biUnion fun n =>
      (Finset.range (ℓ n)).biUnion fun i =>
        (Finset.univ : Finset (BitString i)).image fun u => (n, List.ofFn u)
  exact keys.toList.map fun (n, u) =>
    ((n, u), Nat.floor (prefixCondProb (D n) [true] u * ((2 : ℝ) ^ w)))

private lemma mem_staticNextBitTable_of_lt {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ}
    {N₀ w n i : ℕ} {x : List Bool} (hn : n < N₀) (hi : i < ℓ n) (hx : x.length = ℓ n) :
    ∃ thresh, (staticNextBitTable D ℓ N₀ w).find? (fun entry => entry.1 == (n, x.take i)) =
      some ((n, x.take i), thresh) ∧
      thresh = Nat.floor (prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w)) := by
  classical
  let keys : Finset (ℕ × List Bool) :=
    (Finset.range N₀).biUnion fun n =>
      (Finset.range (ℓ n)).biUnion fun i =>
        (Finset.univ : Finset (BitString i)).image fun u => (n, List.ofFn u)
  have hmem_keys : (n, x.take i) ∈ keys := by
    rw [Finset.mem_biUnion]
    refine ⟨n, Finset.mem_range.mpr hn, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩⟩
    refine Finset.mem_image.mpr ⟨BitString.ofList i (x.take i), Finset.mem_univ _, ?_⟩
    rw [BitString.ofFn_ofList (by rw [List.length_take, hx]; exact Nat.min_eq_left hi.le)]
  have hmem_list : (n, x.take i) ∈ keys.toList := Finset.mem_toList.mpr hmem_keys
  have hfind_some :
      ((staticNextBitTable D ℓ N₀ w).find? fun entry => entry.1 == (n, x.take i)).isSome =
        true := by
    rw [List.find?_isSome]
    refine ⟨((n, x.take i), Nat.floor (prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w))),
      List.mem_map.mpr ⟨(n, x.take i), hmem_list, rfl⟩, by simp⟩
  cases hf : (staticNextBitTable D ℓ N₀ w).find? fun entry => entry.1 == (n, x.take i) with
  | none => simp [hf] at hfind_some
  | some entry =>
    have hpred := List.find?_some hf
    have hmem := List.mem_of_find?_eq_some hf
    have heq : entry.1 = (n, x.take i) := beq_iff_eq.mp hpred
    rcases List.mem_map.mp hmem with ⟨⟨n', u'⟩, _, hpair⟩
    have hkey : (n', u') = (n, x.take i) := (congrArg Prod.fst hpair).trans heq
    refine ⟨entry.2, ?_, ?_⟩
    · exact congrArg some (Prod.ext heq rfl)
    · have h2 := (congrArg Prod.snd hpair).symm
      rw [hkey] at h2
      exact h2

private lemma prob_boundedBinaryValue_lt {w thresh : ℕ} (hthresh : thresh ≤ 2 ^ w) :
    (((BitString.uniformList w).map fun r =>
      decide (BitString.boundedBinaryValue (2 ^ w) r < thresh)) true).toReal =
      (thresh : ℝ) / (2 : ℝ) ^ w := by
  have hsum :
      ((BitString.uniformList w).map fun r =>
        decide (BitString.boundedBinaryValue (2 ^ w) r < thresh)) true =
      ∑ v ∈ Finset.range thresh,
        ((BitString.uniformList w).map fun r =>
          decide (BitString.boundedBinaryValue (2 ^ w) r = v)) true := by
    simp_rw [PMF.map_apply]
    rw [tsum_finset_sum_ennreal]
    refine tsum_congr fun r => ?_
    by_cases hlt : BitString.boundedBinaryValue (2 ^ w) r < thresh
    · have hsing :
          ∑ v ∈ Finset.range thresh,
            (if true = decide (BitString.boundedBinaryValue (2 ^ w) r = v) then
              BitString.uniformList w r else 0) = BitString.uniformList w r := by
        rw [Finset.sum_eq_single (BitString.boundedBinaryValue (2 ^ w) r)]
        · simp
        · intro v _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hlt) h
      rw [ite_eq_left (decide_eq_true hlt).symm]
      convert hsing.symm
    · have hzero :
          ∑ v ∈ Finset.range thresh,
            (if true = decide (BitString.boundedBinaryValue (2 ^ w) r = v) then
              BitString.uniformList w r else 0) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hv' : v < thresh := Finset.mem_range.mp hv
        have hne : BitString.boundedBinaryValue (2 ^ w) r ≠ v := by omega
        simp [hne]
      rw [ite_eq_right fun h => hlt (of_decide_eq_true h.symm)]
      convert hzero.symm
  rw [hsum, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have hbound : 2 ^ w - 1 < 2 ^ w := by
    have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega)
    omega
  have hterm : ∀ v ∈ Finset.range thresh,
      (((BitString.uniformList w).map fun r =>
        decide (BitString.boundedBinaryValue (2 ^ w) r = v)) true).toReal =
      1 / (2 : ℝ) ^ w := by
    intro v hv
    have hv_le : v ≤ 2 ^ w - 1 := by
      have := Finset.mem_range.mp hv
      omega
    have heq := uniformList_boundedBinaryValue_eq (bound := 2 ^ w - 1) (w := w) (v := v)
      hbound hv_le
    rw [show (2 ^ w - 1) + 1 = 2 ^ w by have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by omega); omega]
      at heq
    rw [heq, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one_div]

private lemma isPPTOn_staticOverride
    (table : List ((ℕ × List Bool) × ℕ)) (w N₀ : ℕ)
    {ExtAsymp : List Bool × ℕ → ProbComp Bool}
    (hExtAsymp_ppt : IsPPTOn (encPair encBits encUnary) encBool ExtAsymp) :
    IsPPTOn (encPair encBits encUnary) encBool fun p : List Bool × ℕ =>
      if p.2 < N₀ then
        match table.find? fun entry => entry.1 == (p.2, p.1) with
        | none => pure false
        | some (_, thresh) =>
          (fun r => decide (BitString.boundedBinaryValue (2 ^ w) r < thresh)) <$>
            BitString.sampleList w
      else ExtAsymp p := by
  let EIn := encPair encBits encUnary
  have hn : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) EIn encUnary :=
    ComputableInPolyTime.snd encBits encUnary
  have htbl : ComputableInPolyTime (fun _ : List Bool × ℕ => table) EIn
      (encList (encPair (encPair encUnary encBits) encUnary)) :=
    ComputableInPolyTime.const table
  have hfind : ComputableInPolyTime
      (fun p : List Bool × ℕ => table.find? fun entry => entry.1 == (p.2, p.1))
      EIn (encOption (encPair (encPair encUnary encBits) encUnary)) := by
    let encE := encPair EIn (encPair (encPair encUnary encBits) encUnary)
    have hq21 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ((ℕ × List Bool) × ℕ) => q.2.1)
        encE (encPair encUnary encBits) := by fun_prop
    have hq121 : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ((ℕ × List Bool) × ℕ) => (q.1.2, q.1.1))
        encE (encPair encUnary encBits) := by fun_prop
    exact ComputableInPolyTime.findWithInput
      (test := fun p entry => entry.1 == (p.2, p.1)) htbl (ComputableInPolyTime.beq hq21 hq121)
  let threshFn : List Bool × ℕ → ℕ := fun p =>
    (table.find? fun entry => entry.1 == (p.2, p.1)).elim 0 Prod.snd
  have hthresh : ComputableInPolyTime threshFn EIn encUnary :=
    ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const 0) (by fun_prop)
  have hstatic_seed : ComputableInPolyTime (fun _ : List Bool × ℕ => w) EIn encUnary :=
    ComputableInPolyTime.const w
  have hstatic_eval : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool =>
        decide (BitString.boundedBinaryValue (2 ^ w) q.2 < threshFn q.1))
      (encPair EIn encBits) encBool := by
    have hval := ComputableInPolyTime.bitsBoundedBinaryValueWithInput
      (ComputableInPolyTime.const (2 ^ w)) (ComputableInPolyTime.snd EIn encBits)
    have hthr := hthresh.comp (ComputableInPolyTime.fst EIn encBits)
    exact ComputableInPolyTime.unary_lt' hval hthr
  let staticProg : List Bool × ℕ → ProbComp Bool := fun p =>
    (fun r => decide (BitString.boundedBinaryValue (2 ^ w) r < threshFn p)) <$>
      BitString.sampleList w
  have hstatic : IsPPTOn EIn encBool staticProg :=
    IsPPTOn.of_seeded hstatic_seed hstatic_eval
  have hcond : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.2 < N₀))
      EIn encBool :=
    ComputableInPolyTime.unary_lt' hn (ComputableInPolyTime.const N₀)
  refine (IsPPTOn.ite hcond hstatic hExtAsymp_ppt).congr fun p => ?_
  dsimp only [staticProg, threshFn]
  split_ifs with hn0
  · have hmatch : ∀ o : Option ((ℕ × List Bool) × ℕ),
        ProbComp.eval ((fun r => decide (BitString.boundedBinaryValue (2 ^ w) r <
            o.elim 0 Prod.snd)) <$> BitString.sampleList w) =
        ProbComp.eval (match o with
          | none => pure false
          | some (_, thresh) =>
            (fun r => decide (BitString.boundedBinaryValue (2 ^ w) r < thresh)) <$>
              BitString.sampleList w) := by
      intro o
      cases o with
      | none =>
        simp only [Option.elim_none, Nat.not_lt_zero, decide_false, ProbComp.eval_map,
          BitString.eval_sampleList, ProbComp.eval_pure]
        ext b; cases b <;> simp
      | some entry => rfl
    exact hmatch _
  · rfl

/-- **Lemma (`t:next-bit-extrapolation`, `sec_preliminaries.tex:63`, a.e. OWF non-existence)**:
if infinitely-often one-way functions do not exist, then for every `PolySamplable D ℓ` and every
positive polynomial `pErr`, there exists a uniform PPT next-bit extrapolator `Ext` succeeding on all
indices `i < ℓ n` with probability `≥ 1 - 1 / pErr(n)` for **all** `n ∈ ℕ`. -/
theorem thm_nextBitExtrapolation_ae
    (hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F)
    {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ}
    (hD : PolySamplable D ℓ) {pErr : Polynomial ℕ} (hpErr : ∀ n : ℕ, 0 < pErr.eval n) :
    ∃ Ext : List Bool × ℕ → ProbComp Bool,
      IsPPTOn (encPair encBits encUnary) encBool Ext ∧
      ∀ n : ℕ,
        1 - 1 / ((pErr.eval n : ℕ) : ℝ) ≤
          (((D n).map fun x =>
            decide (∀ i < ℓ n,
              dist (ProbComp.eval (Ext (x.take i, n)))
                (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ))) true).toReal := by
  obtain ⟨S, hpErr_le⟩ := mkNextBitILSetup hD pErr
  obtain ⟨evalA, B, T, Tsamp, hevalA, hev⟩ :=
    il_distInversion_of_not_ioOneWay hnoIO S.P S.pErrMon S.C
      S.hpErrMon_pos S.hC_pos S.hk_cap S.hC_err
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let ExtAsymp := nextBitExtrapolator S.P ℓ S.evalS evalA B T S.C Tsamp
  have hExtAsymp_ppt : IsPPTOn (encPair encBits encUnary) encBool ExtAsymp :=
    isPPTOn_nextBitExtrapolator S.P hD.polyTime_len S.hevalS hevalA B T S.C Tsamp
  let w : ℕ := Nat.clog 2 (S.pErrMon.eval N₀ + 1) + 2
  let table : List ((ℕ × List Bool) × ℕ) := staticNextBitTable D ℓ N₀ w
  let Ext : List Bool × ℕ → ProbComp Bool := fun (u, n) =>
    if n < N₀ then
      match table.find? fun entry => entry.1 == (n, u) with
      | none => pure false
      | some (_, thresh) =>
        (fun r => decide (BitString.boundedBinaryValue (2 ^ w) r < thresh)) <$>
          BitString.sampleList w
    else ExtAsymp (u, n)
  have hExt_ppt : IsPPTOn (encPair encBits encUnary) encBool Ext :=
    isPPTOn_staticOverride table w N₀ hExtAsymp_ppt
  refine ⟨Ext, hExt_ppt, fun n => ?_⟩
  by_cases hn0 : n < N₀
  · have hpow_ge : S.pErrMon.eval N₀ + 1 ≤ 2 ^ w := by
      have h1 : S.pErrMon.eval N₀ + 1 ≤ 2 ^ Nat.clog 2 (S.pErrMon.eval N₀ + 1) :=
        Nat.le_pow_clog (by omega) _
      exact h1.trans (Nat.pow_le_pow_right (by omega) (by simp [w]))
    have hpErr_le_w : pErr.eval n ≤ 2 ^ w := by
      have h1 : pErr.eval n ≤ S.pErrMon.eval n := hpErr_le n
      have h2 : S.pErrMon.eval n ≤ S.pErrMon.eval N₀ := S.pErrMon.monotone_eval hn0.le
      omega
    have hgood_all : ∀ x ∈ (D n).support, ∀ i < ℓ n,
        dist (ProbComp.eval (Ext (x.take i, n)))
          (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ) := by
      intro x hxD i hi
      have hxlen : x.length = ℓ n := hD.support_len n x hxD
      obtain ⟨thresh, hfind, rfl⟩ :=
        mem_staticNextBitTable_of_lt (D := D) (ℓ := ℓ) (w := w) hn0 hi hxlen
      have hpref_pos : 0 < prefixProb (D n) (x.take i) := by
        have htake : x.take (x.take i).length = x.take i := by
          rw [List.length_take, hxlen, Nat.min_eq_left hi.le]
        have hle : (D n) x ≤ ((D n).map fun z => decide (z.take (x.take i).length =
          x.take i)) true := by
          rw [PMF.map_apply]
          have h1 : (D n) x = @ite ℝ≥0∞
              (true = decide (x.take (x.take i).length = x.take i))
              (Classical.propDecidable _) ((D n) x) 0 := by
            rw [ite_eq_left (decide_eq_true htake).symm]
          exact h1 ▸ le_tsum (fun a => @ite ℝ≥0∞
            (true = decide (a.take (x.take i).length = x.take i))
            (Classical.propDecidable _) ((D n) a) 0) x
        have hpos_enn : 0 < ((D n).map fun z => decide (z.take (x.take i).length =
          x.take i)) true :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hxD)) hle
        exact ENNReal.toReal_pos hpos_enn.ne' (PMF.apply_ne_top _ _)
      have hcond_nn : 0 ≤ prefixCondProb (D n) [true] (x.take i) :=
        div_nonneg (prefixProb_nonneg _ _) hpref_pos.le
      have hcond_le1 : prefixCondProb (D n) [true] (x.take i) ≤ 1 := by
        rw [prefixCondProb_eq]
        rw [div_le_one hpref_pos]
        exact prefixProb_append_le (D n) (x.take i) [true]
      have hthresh_le : Nat.floor (prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w)) ≤
        2 ^ w := by
        exact_mod_cast (Nat.floor_le (by positivity : 0 ≤
          prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w))).trans
          (by push_cast; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ w by positivity] :
            prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w) ≤ ((2 ^ w : ℕ) : ℝ))
      have hExt_eq : ((ProbComp.eval (Ext (x.take i, n))) true).toReal =
          ((Nat.floor (prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w)) : ℕ) : ℝ) /
            (2 : ℝ) ^ w := by
        dsimp only [Ext]
        rw [ite_eq_left hn0, show table.find? _ = some ((n, x.take i), _) from hfind]
        simp only [ProbComp.eval_map, BitString.eval_sampleList]
        exact prob_boundedBinaryValue_lt hthresh_le
      have hnb_eq : ((nextBitDist (D n) (x.take i)) true).toReal =
          prefixCondProb (D n) [true] (x.take i) :=
        nextBitDist_toReal_true_of_pos hpref_pos
      rw [PMF.dist_bool, hExt_eq, hnb_eq]
      have hfl1 : (Nat.floor (prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w)) : ℝ) ≤
          prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w) :=
        Nat.floor_le (by positivity)
      have hfl2 : prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w) <
          (Nat.floor (prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
      have habs : |((Nat.floor (prefixCondProb (D n) [true] (x.take i) * ((2 : ℝ) ^ w)) : ℕ) : ℝ) /
          (2 : ℝ) ^ w - prefixCondProb (D n) [true] (x.take i)| ≤ 1 / (2 : ℝ) ^ w := by
        rw [abs_sub_le_iff]
        constructor <;> rw [sub_le_iff_le_add] <;> field_simp [hpow_pos.ne'] <;> linarith
      exact habs.trans (one_div_le_one_div_of_le (by exact_mod_cast hpErr n)
        (by exact_mod_cast hpErr_le_w))
    have hmap_one : ((D n).map fun x => decide (∀ i < ℓ n,
        dist (ProbComp.eval (Ext (x.take i, n)))
          (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ))) true = 1 := by
      rw [PMF.map_apply, ← (D n).tsum_coe]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ (D n).support
      · rw [decide_eq_true (hgood_all x hx)]; simp
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
    rw [hmap_one, ENNReal.toReal_one]
    have : 0 ≤ 1 / ((pErr.eval n : ℕ) : ℝ) := by positivity
    linarith
  · have hge : N₀ ≤ n := le_of_not_gt hn0
    have heq : ((D n).map fun x => decide (∀ i < ℓ n,
        dist (ProbComp.eval (Ext (x.take i, n)))
          (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ))) =
        ((D n).map fun x => decide (∀ i < ℓ n,
          dist (ProbComp.eval (ExtAsymp (x.take i, n)))
            (nextBitDist (D n) (x.take i)) ≤ 1 / ((pErr.eval n : ℕ) : ℝ))) := by
      refine Probability.PMF.map_congr_on_support _ _ _ fun x _ => ?_
      have hExt_eq : ∀ u, Ext (u, n) = ExtAsymp (u, n) := fun u => by
        dsimp only [Ext]
        rw [ite_eq_right hn0]
      simp_rw [hExt_eq]
    rw [heq]
    exact nextBitExtrapolator_prob_good hD.support_len S hpErr hpErr_le (hN₀ n hge)


end Papers.arxiv_2409_12744
