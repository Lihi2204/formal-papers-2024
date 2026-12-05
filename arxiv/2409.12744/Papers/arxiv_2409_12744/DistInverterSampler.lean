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

public import CslibFrontier.Computability.Probabilistic.RejectionSampling
public import CslibFrontier.Probability.DDGTree.Rejection
public import Papers.arxiv_2409_12744.DistInverter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.UniformNat

/-!
# Impagliazzo–Luby Distributional Inverter Sampler and Finite Modulo Sampler

This module builds the uniform PPT empirical-threshold rejection sampler `ilSampler` on top of
`DistInverter.lean`, proves its statistical-distance bound `ilSampler_tvDist_le`, and exports the
finite modulo sampler `uniformModSample`:

* `Papers.arxiv_2409_12744.ILParams.ilEstK`, `isPPTOn_ilEstK`: empirical threshold estimator
  for the hash output length `k`.
* `Papers.arxiv_2409_12744.ILParams.ilSampler`, `isPPTOn_ilSampler`, `ilSampler_tvDist_le`:
  uniform PPT distributional preimage sampler within statistical distance `≤ ε` of `Uniform(P_u)`.
* `Papers.arxiv_2409_12744.uniformModSample`, `isPPTOn_uniformModSample`,
  `uniformModSample_tvDist_le`: `O(log ε⁻¹)`-time near-uniform modulo sampler.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString
  Cslib.BitString.LinearHash Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

private theorem tsum_finset_sum_ennreal {ι α : Type*}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj, ih]
    rw [← tsum_add]

section SamplerAnalysis

variable (P : ILParams) {evalA : (ℕ × List Bool) → List Bool → List Bool}

/-- Single-block rejection specification on `List Bool` for `ILParams.ilTrial`. -/
@[expose] def ILParams.ilBlockSpec (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (k B : ℕ) : BlockRejectionSpec (List Bool) where
  width := P.trialWidth M B
  attempt := P.ilTrial evalA M idx u k

/-- Single-block rejection specification on `BitString (P.rLenM M)`. -/
@[expose] def ILParams.ilBitBlockSpec (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (k B : ℕ) : BlockRejectionSpec (BitString (P.rLenM M)) where
  width := P.trialWidth M B
  attempt w := (P.ilTrial evalA M idx u k w).map (BitString.ofList (P.rLenM M))

lemma ilBitBlockSpec_acceptProb_eq (M idx : ℕ) (u : List Bool) (k B : ℕ) :
    (P.ilBitBlockSpec evalA M idx u k B).acceptProb.toReal = P.ilAcceptProb evalA M idx u k B := by
  have hrej : (P.ilBitBlockSpec evalA M idx u k B).rejectProb =
      ((BitString.uniformList (P.trialWidth M B)).map fun trial =>
        !(P.ilTrial evalA M idx u k trial).isSome) true := by
    simp only [BlockRejectionSpec.rejectProb, BlockRejectionSpec.singleLaw,
      ILParams.ilBitBlockSpec, PMF.map_apply]
    refine tsum_congr fun trial => ?_
    cases P.ilTrial evalA M idx u k trial <;> simp
  have h1 : (P.ilBitBlockSpec evalA M idx u k B).acceptProb.toReal =
      1 - (P.ilBitBlockSpec evalA M idx u k B).rejectProb.toReal := by
    rw [BlockRejectionSpec.acceptProb, ENNReal.toReal_sub_of_le
      (BlockRejectionSpec.rejectProb_le_one _) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hnot : ((BitString.uniformList (P.trialWidth M B)).map fun trial =>
        !(P.ilTrial evalA M idx u k trial).isSome) true +
      ((BitString.uniformList (P.trialWidth M B)).map fun trial =>
        (P.ilTrial evalA M idx u k trial).isSome) true = 1 := by
    rw [PMF.map_apply, PMF.map_apply, ← tsum_add]
    calc ∑' a, _ = ∑' a, BitString.uniformList (P.trialWidth M B) a := by
          refine tsum_congr fun a => ?_
          cases (P.ilTrial evalA M idx u k a).isSome <;> simp
      _ = 1 := (BitString.uniformList _).tsum_coe
  have h2 := congrArg ENNReal.toReal hnot
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
  rw [h1, hrej, ILParams.ilAcceptProb_eq]
  linarith

lemma ilBitBlockSpec_singleLaw_some_of_mem {M idx k B : ℕ} {u : List Bool}
    (hk : k ≤ P.rHash M) (r : BitString (P.rLenM M)) :
    (P.ilBitBlockSpec evalA M idx u k B).singleLaw (some r) =
      ((BitString.uniformList (P.trialWidth M B)).map (P.ilTrial evalA M idx u k))
        (some (List.ofFn r)) := by
  simp only [BlockRejectionSpec.singleLaw, ILParams.ilBitBlockSpec, PMF.map_apply]
  refine tsum_congr fun trial => ?_
  by_cases htrial : trial ∈ (BitString.uniformList (P.trialWidth M B)).support
  · have hlen := BitString.length_of_mem_support_uniformList htrial
    cases h : P.ilTrial evalA M idx u k trial with
    | none => simp
    | some r' =>
      obtain ⟨_, _, hrlen, _, _⟩ := ilTrial_eq_some_spec P hk hlen h
      have heq : (r = BitString.ofList (P.rLenM M) r') ↔ (List.ofFn r = r') := by
        constructor
        · intro hr; subst hr; exact BitString.ofFn_ofList hrlen
        · intro hr; subst hr; exact (BitString.ofList_ofFn r).symm
      simp [heq]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr htrial]

/-- Conditional distribution of `ilTrial` on `BitString (P.rLenM M)` given acceptance
(falling back to uniform if acceptance probability is zero). -/
@[expose] noncomputable def ILParams.ilCondDist (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (k B : ℕ) : PMF (BitString (P.rLenM M)) :=
  let spec := P.ilBitBlockSpec evalA M idx u k B
  if hacc : spec.acceptProb ≠ 0 then
    (⟨fun r => spec.singleLaw (some r) / spec.acceptProb, by
      have hsum : ∑' r, spec.singleLaw (some r) / spec.acceptProb = 1 := by
        simp only [div_eq_mul_inv, ENNReal.tsum_mul_right,
          ← BlockRejectionSpec.acceptProb_eq_tsum_some]
        exact ENNReal.mul_inv_cancel hacc (ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [BlockRejectionSpec.acceptProb]; exact tsub_le_self))
      rw [← hsum]
      exact CompleteLattice.summable.hasSum⟩ : PMF (BitString (P.rLenM M)))
  else PMF.uniformOfFintype (BitString (P.rLenM M))

lemma ilBitBlockSpec_singleLaw_eq {M idx k B : ℕ} {u : List Bool}
    (r : BitString (P.rLenM M)) :
    (P.ilBitBlockSpec evalA M idx u k B).singleLaw (some r) =
      (P.ilBitBlockSpec evalA M idx u k B).acceptProb *
        (P.ilCondDist evalA M idx u k B) r := by
  let spec := P.ilBitBlockSpec evalA M idx u k B
  by_cases hacc : spec.acceptProb = 0
  · have hzero : spec.singleLaw (some r) = 0 := by
      have htsum : ∑' r', spec.singleLaw (some r') = 0 :=
        (BlockRejectionSpec.acceptProb_eq_tsum_some spec).symm.trans hacc
      exact tsum_eq_zero_iff.mp htsum r
    simp [spec, hacc, hzero]
  · have hcond : (P.ilCondDist evalA M idx u k B) r =
        spec.singleLaw (some r) / spec.acceptProb := by
      simp [ILParams.ilCondDist, hacc, spec]
      rfl
    change spec.singleLaw (some r) = spec.acceptProb * (P.ilCondDist evalA M idx u k B r)
    rw [hcond]
    exact (ENNReal.mul_div_cancel hacc (ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [BlockRejectionSpec.acceptProb]; exact tsub_le_self))).symm

lemma ilCondDist_tvDist_le {M idx k B : ℕ} {u : List Bool} (hk : k ≤ P.rHash M)
    {Pu : Finset (BitString (P.rLenM M))}
    (hPu_eq : Pu = Finset.univ.filter fun r : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r) = u)
    (hPu : Pu.Nonempty) {δ : ℝ} (hδ1 : δ < 1)
    (hδ : (Pu.card : ℝ) / (2 : ℝ) ^ k + P.ilPlantedFailProb evalA M idx u k B ≤ δ) :
    dist (P.ilCondDist evalA M idx u k B) (PMF.uniformOfFinset Pu hPu) ≤ δ / (1 - δ) := by
  rcases hPu_eq with rfl
  have hacc_ge :
      (((Finset.univ.filter fun r : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r) = u).card : ℝ) / (2 : ℝ) ^ k) * (1 - δ) ≤
        P.ilAcceptProb evalA M idx u k B :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (ilAcceptProb_ge P hk)
  have haccept_le :
      P.ilAcceptProb evalA M idx u k B ≤
        ((Finset.univ.filter fun r : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r) = u).card : ℝ) / (2 : ℝ) ^ k :=
    ilAcceptProb_le P hk
  have hcard_pos :
      (0 : ℝ) < (Finset.univ.filter fun r : BitString (P.rLenM M) =>
        P.keyFn M idx (List.ofFn r) = u).card :=
    Nat.cast_pos.mpr hPu.card_pos
  have hacc_pos : 0 < P.ilAcceptProb evalA M idx u k B := by
    have h1 : 0 < (((Finset.univ.filter fun r : BitString (P.rLenM M) =>
        P.keyFn M idx (List.ofFn r) = u).card : ℝ) / (2 : ℝ) ^ k) * (1 - δ) := by
      have : 0 < 1 - δ := by linarith
      positivity
    linarith
  have hacc_enn : (P.ilBitBlockSpec evalA M idx u k B).acceptProb ≠ 0 := by
    intro h0
    have := ilBitBlockSpec_acceptProb_eq P (evalA := evalA) M idx u k B
    rw [h0, ENNReal.toReal_zero] at this
    linarith
  have hcond_apply : ∀ r, ((P.ilCondDist evalA M idx u k B) r).toReal =
      (((BitString.uniformList (P.trialWidth M B)).map (P.ilTrial evalA M idx u k))
        (some (List.ofFn r))).toReal / P.ilAcceptProb evalA M idx u k B := by
    intro r
    have hcond : (P.ilCondDist evalA M idx u k B) r =
        (P.ilBitBlockSpec evalA M idx u k B).singleLaw (some r) /
          (P.ilBitBlockSpec evalA M idx u k B).acceptProb := by
      simp [ILParams.ilCondDist, hacc_enn]
      rfl
    rw [hcond, ENNReal.toReal_div, ilBitBlockSpec_singleLaw_some_of_mem P hk r,
      ilBitBlockSpec_acceptProb_eq P]
  have hcond_zero :
      ∀ r ∉ Finset.univ.filter (fun r : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r) = u),
        ((P.ilCondDist evalA M idx u k B) r).toReal = 0 := by
    intro r hr
    rw [hcond_apply r]
    have h0 : ((BitString.uniformList (P.trialWidth M B)).map (P.ilTrial evalA M idx u k))
        (some (List.ofFn r)) = 0 := by
      by_contra hne
      obtain ⟨_, hkey⟩ := ilTrial_apply_some_support P hk hne
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkey⟩)
    simp [h0]
  have hunif_apply :
      ∀ r, ((PMF.uniformOfFinset (Finset.univ.filter fun r : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r) = u) hPu) r).toReal =
        if r ∈ Finset.univ.filter (fun r : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r) = u) then
          ((Finset.univ.filter fun r : BitString (P.rLenM M) =>
            P.keyFn M idx (List.ofFn r) = u).card : ℝ)⁻¹
        else 0 := by
    intro r
    rw [PMF.uniformOfFinset_apply]
    split_ifs <;> simp
  rw [PMF.dist_eq_sum_filter_lt]
  let Pu' := Finset.univ.filter fun r : BitString (P.rLenM M) =>
    P.keyFn M idx (List.ofFn r) = u
  let F := Finset.univ.filter fun r : BitString (P.rLenM M) =>
    ((PMF.uniformOfFinset Pu' hPu) r).toReal < ((P.ilCondDist evalA M idx u k B) r).toReal
  have hF_sub : F ⊆ Pu' := by
    intro r hr
    have hlt := (Finset.mem_filter.mp hr).2
    by_contra hr_n
    rw [hcond_zero r hr_n, hunif_apply r, ite_eq_right hr_n] at hlt
    exact (lt_irrefl 0) hlt
  have hterm_nonneg : 0 ≤
      1 / (2 : ℝ) ^ k / P.ilAcceptProb evalA M idx u k B - (Pu'.card : ℝ)⁻¹ := by
    have hmul : (Pu'.card : ℝ)⁻¹ * P.ilAcceptProb evalA M idx u k B ≤ 1 / (2 : ℝ) ^ k := by
      rw [inv_mul_le_iff₀ hcard_pos]
      simpa [div_eq_mul_inv, mul_comm] using haccept_le
    exact sub_nonneg.mpr ((le_div_iff₀ hacc_pos).mpr hmul)
  calc ∑ r ∈ F, (((P.ilCondDist evalA M idx u k B) r).toReal -
          ((PMF.uniformOfFinset Pu' hPu) r).toReal)
      ≤ ∑ _r ∈ F, (1 / (2 : ℝ) ^ k / P.ilAcceptProb evalA M idx u k B - (Pu'.card : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrPu : r ∈ Pu' := hF_sub hr
        rw [hcond_apply r, hunif_apply r, ite_eq_left hrPu]
        have hle : (((BitString.uniformList (P.trialWidth M B)).map (P.ilTrial evalA M idx u k))
            (some (List.ofFn r))).toReal ≤ 1 / (2 : ℝ) ^ k := by
          have := ENNReal.toReal_mono (by simp)
            (ilTrial_apply_some_le P (evalA := evalA) (idx := idx) (u := u) (B := B) hk r)
          simpa [ENNReal.toReal_inv, ENNReal.toReal_pow, one_div] using this
        exact sub_le_sub_right (div_le_div_of_nonneg_right hle hacc_pos.le) _
    _ ≤ ∑ _r ∈ Pu', (1 / (2 : ℝ) ^ k / P.ilAcceptProb evalA M idx u k B - (Pu'.card : ℝ)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ => hterm_nonneg
    _ = ((Pu'.card : ℝ) / (2 : ℝ) ^ k) / P.ilAcceptProb evalA M idx u k B - 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_sub]
        have h1 : (Pu'.card : ℝ) * (Pu'.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hcard_pos.ne'
        rw [h1]
        ring
    _ ≤ ((Pu'.card : ℝ) / (2 : ℝ) ^ k) / (((Pu'.card : ℝ) / (2 : ℝ) ^ k) * (1 - δ)) - 1 := by
        refine sub_le_sub_right (div_le_div_of_nonneg_left (by positivity) ?_ hacc_ge) 1
        have : 0 < 1 - δ := by linarith
        positivity
    _ = δ / (1 - δ) := by
        have hpos1 : ((Pu'.card : ℝ) / (2 : ℝ) ^ k) ≠ 0 := by positivity
        have hpos2 : 1 - δ ≠ 0 := by linarith
        field_simp [hpos1, hpos2]
        ring

/-- Empirical threshold estimator for `k ∈ {0, ..., P.rHash M}`. -/
@[expose] noncomputable def ILParams.ilEstK (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (B T C : ℕ) : ProbComp ℕ := do
  let rowLen := T * P.trialWidth M B
  let coins ← BitString.sampleList ((P.rHash M + 1) * rowLen)
  pure (Nat.findGreatest (fun k =>
    T / (4 * C) <
      (BitString.listRows T (P.trialWidth M B)
        ((coins.drop (k * rowLen)).take rowLen)).countP
        (fun row => (P.ilTrial evalA M idx u k row).isSome)) (P.rHash M))

theorem ILParams.ilEstK_eq (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (B T C : ℕ) :
    P.ilEstK evalA M idx u B T C = (do
      let rowLen := T * P.trialWidth M B
      let coins ← BitString.sampleList ((P.rHash M + 1) * rowLen)
      pure (Nat.findGreatest (fun k =>
        T / (4 * C) <
          (BitString.listRows T (P.trialWidth M B)
            ((coins.drop (k * rowLen)).take rowLen)).countP
            (fun row => (P.ilTrial evalA M idx u k row).isSome)) (P.rHash M))) := rfl

theorem isPPTOn_ilEstK (P : ILParams)
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits) :
    IsPPTOn
      (encPair (encPair (encPair encUnary encUnary) encBits)
        (encPair (encPair encUnary encUnary) encUnary))
      encUnary
      (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) =>
        P.ilEstK evalA a.1.1.1 a.1.1.2 a.1.2 a.2.1.1 a.2.1.2 a.2.2) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encBits)
    (encPair (encPair encUnary encUnary) encUnary)
  have hM : ComputableInPolyTime (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) => a.1.1.1)
      encIn encUnary := by fun_prop
  have hidx : ComputableInPolyTime (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) => a.1.1.2)
      encIn encUnary := by fun_prop
  have hu : ComputableInPolyTime (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) => a.1.2)
      encIn encBits := by fun_prop
  have hB : ComputableInPolyTime (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) => a.2.1.1)
      encIn encUnary := by fun_prop
  have hT : ComputableInPolyTime (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) => a.2.1.2)
      encIn encUnary := by fun_prop
  have hC : ComputableInPolyTime (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) => a.2.2)
      encIn encUnary := by fun_prop
  have hrHash := P.poly_rHash
  have htw := P.poly_trialWidth
  have htrial := P.poly_ilTrial hevalA
  have hlen : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) =>
        (P.rHash a.1.1.1 + 1) * (a.2.1.2 * P.trialWidth a.1.1.1 a.2.1.1))
      encIn encUnary := by fun_prop
  let fn : ((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) → ℕ := fun p =>
    let a := p.1
    let coins := p.2
    let rowLen := a.2.1.2 * P.trialWidth a.1.1.1 a.2.1.1
    Nat.findGreatest (fun k =>
      a.2.1.2 / (4 * a.2.2) <
        (BitString.listRows a.2.1.2 (P.trialWidth a.1.1.1 a.2.1.1)
          ((coins.drop (k * rowLen)).take rowLen)).countP
          (fun row => (P.ilTrial evalA a.1.1.1 a.1.1.2 a.1.2 k row).isSome))
      (P.rHash a.1.1.1)
  have hfn : ComputableInPolyTime fn (encPair encIn encBits) encUnary := by
    let encQ := encPair (encPair encIn encBits) encUnary
    have hpred : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) =>
          decide (q.1.1.2.1.2 / (4 * q.1.1.2.2) <
            (BitString.listRows q.1.1.2.1.2 (P.trialWidth q.1.1.1.1.1 q.1.1.2.1.1)
              ((q.1.2.drop (q.2 * (q.1.1.2.1.2 *
                P.trialWidth q.1.1.1.1.1 q.1.1.2.1.1))).take
                (q.1.1.2.1.2 * P.trialWidth q.1.1.1.1.1 q.1.1.2.1.1))).countP
              (fun row => (P.ilTrial evalA q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2 row).isSome)))
        encQ encBool := by
      have hq_T : ComputableInPolyTime
          (fun q : (((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) => q.1.1.2.1.2)
          encQ encUnary := by fun_prop
      have hq_C : ComputableInPolyTime
          (fun q : (((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) => q.1.1.2.2)
          encQ encUnary := by fun_prop
      have hq_4C : ComputableInPolyTime
          (fun q : (((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) => 4 * q.1.1.2.2)
          encQ encUnary :=
        ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hq_C
      have hthresh : ComputableInPolyTime
          (fun q : (((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) =>
            q.1.1.2.1.2 / (4 * q.1.1.2.2))
          encQ encUnary :=
        ComputableInPolyTime.unary_div.comp (hq_T.prod hq_4C)
      have hrows : ComputableInPolyTime
          (fun q : (((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) =>
            BitString.listRows q.1.1.2.1.2 (P.trialWidth q.1.1.1.1.1 q.1.1.2.1.1)
              ((q.1.2.drop (q.2 * (q.1.1.2.1.2 *
                P.trialWidth q.1.1.1.1.1 q.1.1.2.1.1))).take
                (q.1.1.2.1.2 * P.trialWidth q.1.1.1.1.1 q.1.1.2.1.1)))
          encQ (encList encBits) := by fun_prop
      let testFn : (((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) →
          List Bool → Bool := fun q row =>
        (P.ilTrial evalA q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2 row).isSome
      have htest : ComputableInPolyTime
          (fun r : ((((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) × List Bool) =>
            testFn r.1 r.2)
          (encPair encQ encBits) encBool := by
        let encR := encPair encQ encBits
        have rM : ComputableInPolyTime
            (fun r : ((((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) ×
              List Bool) => r.1.1.1.1.1.1)
            encR encUnary := by fun_prop
        have ridx : ComputableInPolyTime
            (fun r : ((((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) ×
              List Bool) => r.1.1.1.1.1.2)
            encR encUnary := by fun_prop
        have ru : ComputableInPolyTime
            (fun r : ((((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) ×
              List Bool) => r.1.1.1.1.2)
            encR encBits := by fun_prop
        have rk : ComputableInPolyTime
            (fun r : ((((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) ×
              List Bool) => r.1.2)
            encR encUnary := by fun_prop
        have rrow : ComputableInPolyTime
            (fun r : ((((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) × ℕ) ×
              List Bool) => r.2)
            encR encBits := by fun_prop
        have htest0 := ComputableInPolyTime.optionIsSome
          (htrial.comp ((((rM.prod ridx).prod ru).prod rk).prod rrow))
        refine Eq.subst (motive := fun f => ComputableInPolyTime f _ _) ?_ htest0
        funext r
        rfl
      have hcnt0 := ComputableInPolyTime.countPWithInput (test := testFn) hrows htest
      have hpred0 := ComputableInPolyTime.unary_lt' hthresh hcnt0
      refine Eq.subst (motive := fun f => ComputableInPolyTime f _ _) ?_ hpred0
      funext q
      rfl
    have hbound : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ) × List Bool) × ((ℕ × ℕ) × ℕ)) × List Bool) =>
          P.rHash p.1.1.1.1)
        (encPair encIn encBits) encUnary := by fun_prop
    exact ComputableInPolyTime.findGreatest hbound hpred
  refine (IsPPTOn.of_seeded hlen hfn).congr fun a => ?_
  dsimp only [ILParams.ilEstK, fn]
  rw [ProbComp.eval_map, ProbComp.eval_bind, BitString.eval_sampleList]
  simp only [ProbComp.eval_pure]
  exact (PMF.bind_pure_comp _ _).symm

/-- Impagliazzo–Luby uniform distributional inverter `ilSampler`: estimates `k` via `ilEstK` and
performs `Tsamp` independent block-rejection trials via `sampleBlockCapped`. -/
@[expose] noncomputable def ILParams.ilSampler (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (B T C Tsamp : ℕ) : ProbComp (List Bool) := do
  let k ← P.ilEstK evalA M idx u B T C
  Cslib.ProbComp.sampleBlockCapped (P.ilBlockSpec evalA M idx u k B)
    (List.replicate (P.rLenM M) false) Tsamp

/-- Semantic equation for `ILParams.ilSampler`. -/
theorem ILParams.ilSampler_eq (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (B T C Tsamp : ℕ) :
    P.ilSampler evalA M idx u B T C Tsamp = (do
      let k ← P.ilEstK evalA M idx u B T C
      Cslib.ProbComp.sampleBlockCapped (P.ilBlockSpec evalA M idx u k B)
        (List.replicate (P.rLenM M) false) Tsamp) := rfl

theorem isPPTOn_ilSampler (P : ILParams)
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits) :
    IsPPTOn
      (encPair (encPair (encPair encUnary encUnary) encBits)
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary))
      encBits
      (fun a : (((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) =>
        P.ilSampler evalA a.1.1.1 a.1.1.2 a.1.2 a.2.1.1.1 a.2.1.1.2 a.2.1.2 a.2.2) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encBits)
    (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
  have hpre : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) => (a.1, a.2.1))
      encIn
      (encPair (encPair (encPair encUnary encUnary) encBits)
        (encPair (encPair encUnary encUnary) encUnary)) := by fun_prop
  have hest : IsPPTOn encIn encUnary
      (fun a : (((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) =>
        P.ilEstK evalA a.1.1.1 a.1.1.2 a.1.2 a.2.1.1.1 a.2.1.1.2 a.2.1.2) :=
    (isPPTOn_ilEstK P hevalA).preprocess hpre
  let encStep := encPair encIn encUnary
  have htrials : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) => p.1.2.2)
      encStep encUnary := by fun_prop
  have hwidth : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) =>
        (P.ilBlockSpec evalA p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 p.1.2.1.1.1).width)
      encStep encUnary := by
    have hM : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) => p.1.1.1.1)
        encStep encUnary := by fun_prop
    have hB : ComputableInPolyTime
        (fun p : ((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) => p.1.2.1.1.1)
        encStep encUnary := by fun_prop
    exact P.poly_trialWidth.comp (hM.prod hB)
  have hattempt : ComputableInPolyTime
      (fun q : (((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × List Bool) =>
        (P.ilBlockSpec evalA q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.1.1.2.1.1.1).attempt q.2)
      (encPair encStep encBits) (encOption encBits) := by
    have hM : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × List Bool) =>
          q.1.1.1.1.1)
        (encPair encStep encBits) encUnary := by fun_prop
    have hidx : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × List Bool) =>
          q.1.1.1.1.2)
        (encPair encStep encBits) encUnary := by fun_prop
    have hu : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × List Bool) =>
          q.1.1.1.2)
        (encPair encStep encBits) encBits := by fun_prop
    have hk : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × List Bool) => q.1.2)
        (encPair encStep encBits) encUnary := by fun_prop
    have hrow : ComputableInPolyTime
        (fun q : (((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × List Bool) => q.2)
        (encPair encStep encBits) encBits := by fun_prop
    have hattempt0 := (P.poly_ilTrial hevalA).comp ((((hM.prod hidx).prod hu).prod hk).prod hrow)
    refine Eq.subst (motive := fun f => ComputableInPolyTime f _ _) ?_ hattempt0
    funext q
    rfl
  have hfallback : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) =>
        List.replicate (P.rLenM p.1.1.1.1) false)
      encStep encBits := by
    have := P.poly_rLenM
    fun_prop
  have hstage2 : IsPPTOn encStep encBits
      (fun p : ((((ℕ × ℕ) × List Bool) × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) =>
        Cslib.ProbComp.sampleBlockCapped
          (P.ilBlockSpec evalA p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 p.1.2.1.1.1)
          (List.replicate (P.rLenM p.1.1.1.1) false) p.1.2.2) :=
    Cslib.Probability.isPPTOn_sampleBlockCapped htrials hwidth hattempt hfallback
  exact IsPPTOn.bind_with hest hstage2

/-- **Uniform Impagliazzo–Luby Distributional Inversion Theorem**:
whenever `rHash M ≥ rLenM M + Nat.log 2 C + 1`, `C ≥ 1`, `Pu` is nonempty, and every `k ≤ rHash M`
has planted failure probability `ilPlantedFailProb ≤ η` with `1 / C + η ≤ 1 / 4`, `ilSampler`
samples within explicit exponentially-converging TV distance of `Uniform(Pu)`. -/
theorem ilSampler_tvDist_le {M idx B T C Tsamp : ℕ} {u : List Bool}
    (hC : 1 ≤ C) (hk_cap : P.rLenM M + Nat.log 2 C + 1 ≤ P.rHash M)
    {Pu : Finset (BitString (P.rLenM M))}
    (hPu_eq : Pu = Finset.univ.filter fun r : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r) = u)
    (hPu : Pu.Nonempty)
    {η : ℝ} (hη : ∀ k ≤ P.rHash M, P.ilPlantedFailProb evalA M idx u k B ≤ η)
    (hδ : 1 / (C : ℝ) + η ≤ 1 / 4) :
    tvDistList (P.rLenM M)
        (ProbComp.eval (P.ilSampler evalA M idx u B T C Tsamp))
        ((PMF.uniformOfFinset Pu hPu).map List.ofFn) ≤
      Real.exp (-(T : ℝ) / (48 * (C : ℝ))) +
        ((P.rHash M + 1 : ℕ) : ℝ) * Real.exp (-(T : ℝ) / (24 * (C : ℝ))) +
        Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) +
        (4 / 3) * (1 / (C : ℝ) + η) := by
  rcases hPu_eq with rfl
  let Pu' := Finset.univ.filter fun r : BitString (P.rLenM M) =>
    P.keyFn M idx (List.ofFn r) = u
  let target : PMF (BitString (P.rLenM M)) := PMF.uniformOfFinset Pu' hPu
  have htarget_map :
      ((PMF.uniformOfFinset Pu' hPu).map List.ofFn).map (BitString.ofList (P.rLenM M)) =
        target := by
    calc ((PMF.uniformOfFinset Pu' hPu).map List.ofFn).map (BitString.ofList (P.rLenM M))
        = (PMF.uniformOfFinset Pu' hPu).map id := by
          rw [PMF.map_comp]
          exact Probability.PMF.map_congr_on_support _ _ _ fun r _ => by
            simp [BitString.ofList_ofFn]
      _ = target := PMF.map_id _
  let rowLen : ℕ := T * P.trialWidth M B
  let estFin : PMF (Fin (P.rHash M + 1)) :=
    (ProbComp.eval (P.ilEstK evalA M idx u B T C)).map
      fun k => ⟨min k (P.rHash M), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hest_support : ∀ k ∈ (ProbComp.eval (P.ilEstK evalA M idx u B T C)).support,
      k ≤ P.rHash M := by
    intro k hk
    simp only [ILParams.ilEstK, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure,
      PMF.mem_support_bind_iff] at hk
    rcases hk with ⟨coins, _, hk_pure⟩
    have hkeq := (PMF.mem_support_pure_iff _ _).mp hk_pure
    rw [hkeq]
    exact Nat.findGreatest_le _
  have hsampler_map :
      (ProbComp.eval (P.ilSampler evalA M idx u B T C Tsamp)).map (BitString.ofList (P.rLenM M)) =
      estFin.bind fun k =>
        (P.ilBitBlockSpec evalA M idx u k.1 B).runCapped (fun _ => false) Tsamp := by
    unfold ILParams.ilSampler
    rw [ProbComp.eval_bind, PMF.map_bind]
    dsimp only [estFin]
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hk_le : k ≤ P.rHash M := hest_support k hk
    dsimp only [Function.comp_apply]
    rw [Nat.min_eq_left hk_le, ProbComp.eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
      BlockRejectionSpec.runCapped, PMF.map_comp, BlockRejectionSpec.runTrials,
      BlockRejectionSpec.runTrials, PMF.map_comp, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun w _ => ?_
    dsimp only [Function.comp_apply]
    have hdec := BlockRejectionSpec.decodeTrials_map (P.ilBlockSpec evalA M idx u k B)
      (BitString.ofList (P.rLenM M)) (P.ilBitBlockSpec evalA M idx u k B) rfl
      (fun _ => rfl) Tsamp w
    rw [hdec]
    cases (P.ilBlockSpec evalA M idx u k B).decodeTrials Tsamp w with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      funext i
      simp [BitString.ofList, List.getD_eq_getElem?_getD, i.2]
    | some _ => rfl
  rw [tvDistList_eq]
  rw [htarget_map, hsampler_map]
  let kStar : ℕ := Nat.log 2 (C * Pu'.card) + 1
  have hkStar_pos : 0 < kStar := Nat.succ_pos _
  have hkStar_lt : C * Pu'.card < 2 ^ kStar :=
    Nat.lt_pow_succ_log_self (by omega) _
  have hcard_le : Pu'.card ≤ 2 ^ P.rLenM M := by
    calc Pu'.card ≤ (Finset.univ : Finset (BitString (P.rLenM M))).card :=
          Finset.card_le_univ _
      _ = 2 ^ P.rLenM M := by simp
  have hC_lt : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by omega) C
  have hkStar_le_rHash : kStar ≤ P.rHash M := by
    have hmul_lt : C * Pu'.card < 2 ^ (P.rLenM M + Nat.log 2 C + 1) := by
      have h1 : C * Pu'.card < 2 ^ (Nat.log 2 C + 1) * 2 ^ P.rLenM M := by
        calc C * Pu'.card < 2 ^ (Nat.log 2 C + 1) * Pu'.card :=
              Nat.mul_lt_mul_of_pos_right hC_lt hPu.card_pos
          _ ≤ 2 ^ (Nat.log 2 C + 1) * 2 ^ P.rLenM M :=
              Nat.mul_le_mul_left _ hcard_le
      rwa [← pow_add, add_comm (Nat.log 2 C + 1), ← add_assoc] at h1
    have hlog_lt : Nat.log 2 (C * Pu'.card) < P.rLenM M + Nat.log 2 C + 1 :=
      (Nat.log_lt_iff_lt_pow (by omega) (by positivity)).mpr hmul_lt
    exact le_trans (by omega : kStar ≤ P.rLenM M + Nat.log 2 C + 1) hk_cap
  have hpow_kStar_le : 2 ^ kStar ≤ 2 * C * Pu'.card := by
    dsimp only [kStar]
    rw [pow_succ']
    have hlog_le : 2 ^ Nat.log 2 (C * Pu'.card) ≤ C * Pu'.card :=
      Nat.pow_log_le_self 2 (Nat.mul_pos hC hPu.card_pos).ne'
    linarith
  have hratio_ge : 1 / (2 * (C : ℝ)) ≤ (Pu'.card : ℝ) / (2 : ℝ) ^ kStar := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (2 : ℝ) ^ kStar ≤ 2 * (C : ℝ) * (Pu'.card : ℝ) := by exact_mod_cast hpow_kStar_le
    linarith
  have hratio_lt : (Pu'.card : ℝ) / (2 : ℝ) ^ kStar < 1 / (C : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : (C : ℝ) * (Pu'.card : ℝ) < (2 : ℝ) ^ kStar := by exact_mod_cast hkStar_lt
    linarith
  let good : Finset (Fin (P.rHash M + 1)) :=
    Finset.univ.filter fun k => kStar ≤ k.1 ∧ 1 / (8 * (C : ℝ)) < P.ilAcceptProb evalA M idx u k.1 B
  have hgood_dist : ∀ k ∈ good,
      dist ((P.ilBitBlockSpec evalA M idx u k.1 B).runCapped (fun _ => false) Tsamp) target ≤
        Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) + (4 / 3) * (1 / (C : ℝ) + η) := by
    intro k hk_good
    obtain ⟨hkStar_k, hacc_gt⟩ := (Finset.mem_filter.mp hk_good).2
    have hk_le : k.1 ≤ P.rHash M := Nat.lt_succ_iff.mp k.2
    have hrej_le : ((P.ilBitBlockSpec evalA M idx u k.1 B).rejectProb ^ Tsamp).toReal ≤
        Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) := by
      have hrej_real : (P.ilBitBlockSpec evalA M idx u k.1 B).rejectProb.toReal ≤
          1 - 1 / (8 * (C : ℝ)) := by
        have h1 := ilBitBlockSpec_acceptProb_eq P (evalA := evalA) M idx u k.1 B
        rw [BlockRejectionSpec.acceptProb, ENNReal.toReal_sub_of_le
          (BlockRejectionSpec.rejectProb_le_one _) ENNReal.one_ne_top, ENNReal.toReal_one] at h1
        linarith
      have hexp_base : 1 - 1 / (8 * (C : ℝ)) ≤ Real.exp (-(1 / (8 * (C : ℝ)))) := by
        linarith [Real.add_one_le_exp (-(1 / (8 * (C : ℝ))))]
      have hpow_toReal : ((P.ilBitBlockSpec evalA M idx u k.1 B).rejectProb ^ Tsamp).toReal =
          ((P.ilBitBlockSpec evalA M idx u k.1 B).rejectProb.toReal) ^ Tsamp := by
        rw [ENNReal.toReal_pow]
      rw [hpow_toReal]
      calc ((P.ilBitBlockSpec evalA M idx u k.1 B).rejectProb.toReal) ^ Tsamp
          ≤ (1 - 1 / (8 * (C : ℝ))) ^ Tsamp :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hrej_real Tsamp
        _ ≤ (Real.exp (-(1 / (8 * (C : ℝ))))) ^ Tsamp := by
            refine pow_le_pow_left₀ ?_ hexp_base Tsamp
            have : (8 : ℝ) * (C : ℝ) ≥ 8 := by
              have : (1 : ℝ) ≤ C := by exact_mod_cast hC
              linarith
            have : 1 / (8 * (C : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith
        _ = Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
    have hcap_dist :
        dist ((P.ilBitBlockSpec evalA M idx u k.1 B).runCapped (fun _ => false) Tsamp)
          (P.ilCondDist evalA M idx u k.1 B) ≤ Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) :=
      (BlockRejectionSpec.dist_runCapped_le
        (fun r => ilBitBlockSpec_singleLaw_eq P r) (fun _ => false) Tsamp).trans hrej_le
    have hratio_k : (Pu'.card : ℝ) / (2 : ℝ) ^ k.1 ≤ 1 / (C : ℝ) := by
      have hpow_le : (2 : ℝ) ^ kStar ≤ (2 : ℝ) ^ k.1 :=
        pow_le_pow_right₀ (by norm_num) hkStar_k
      calc (Pu'.card : ℝ) / (2 : ℝ) ^ k.1 ≤ (Pu'.card : ℝ) / (2 : ℝ) ^ kStar :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
        _ ≤ 1 / (C : ℝ) := hratio_lt.le
    have hcond_dist :
        dist (P.ilCondDist evalA M idx u k.1 B) target ≤ (4 / 3) * (1 / (C : ℝ) + η) := by
      have h1 := ilCondDist_tvDist_le P hk_le rfl hPu (δ := 1 / (C : ℝ) + η) (by linarith)
        (add_le_add hratio_k (hη k.1 hk_le))
      have hden : 3 / 4 ≤ 1 - (1 / (C : ℝ) + η) := by linarith
      have hnum : 0 ≤ 1 / (C : ℝ) + η := by
        have hpos : (0 : ℝ) ≤ (Pu'.card : ℝ) / (2 : ℝ) ^ k.1 := by positivity
        have hfail_nn := P.ilPlantedFailProb_nonneg evalA M idx u k.1 B
        linarith [hη k.1 hk_le]
      calc _ ≤ (1 / (C : ℝ) + η) / (1 - (1 / (C : ℝ) + η)) := h1
        _ ≤ (1 / (C : ℝ) + η) / (3 / 4) :=
            div_le_div_of_nonneg_left hnum (by positivity) hden
        _ = (4 / 3) * (1 / (C : ℝ) + η) := by ring
    exact (dist_triangle _ _ _).trans (add_le_add hcap_dist hcond_dist)
  have hbind_split :
      dist (estFin.bind fun k =>
          (P.ilBitBlockSpec evalA M idx u k.1 B).runCapped (fun _ => false) Tsamp) target ≤
        (∑ k ∈ goodᶜ, (estFin k).toReal) +
          (Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) + (4 / 3) * (1 / (C : ℝ) + η)) := by
    have hgood_nonneg : 0 ≤
      Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) + (4 / 3) * (1 / (C : ℝ) + η) := by
      have hpos : (0 : ℝ) ≤ (Pu'.card : ℝ) / (2 : ℝ) ^ kStar := by positivity
      have hfail_nn := P.ilPlantedFailProb_nonneg evalA M idx u kStar B
      have h0 : 0 ≤ 1 / (C : ℝ) + η := by
        linarith [hη kStar hkStar_le_rHash, hratio_lt]
      positivity
    have hsum_le :
        (∑ k ∈ good, (estFin k).toReal *
            (Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) + (4 / 3) * (1 / (C : ℝ) + η))) ≤
          ∑ k : Fin (P.rHash M + 1), (estFin k).toReal *
            (Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) + (4 / 3) * (1 / (C : ℝ) + η)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
        mul_nonneg ENNReal.toReal_nonneg hgood_nonneg
    calc _ ≤ ∑ k : Fin (P.rHash M + 1), (estFin k).toReal *
            dist ((P.ilBitBlockSpec evalA M idx u k.1 B).runCapped (fun _ => false) Tsamp)
              target := PMF.dist_bind_left_le _ _ _
      _ = (∑ k ∈ good, (estFin k).toReal *
            dist ((P.ilBitBlockSpec evalA M idx u k.1 B).runCapped (fun _ => false) Tsamp)
              target) +
          (∑ k ∈ goodᶜ, (estFin k).toReal *
            dist ((P.ilBitBlockSpec evalA M idx u k.1 B).runCapped (fun _ => false) Tsamp)
              target) :=
          (Finset.sum_add_sum_compl good fun k => (estFin k).toReal *
            dist ((P.ilBitBlockSpec evalA M idx u k.1 B).runCapped (fun _ => false) Tsamp)
              target).symm
      _ ≤ (∑ k ∈ good, (estFin k).toReal *
            (Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) + (4 / 3) * (1 / (C : ℝ) + η))) +
          (∑ k ∈ goodᶜ, (estFin k).toReal * 1) := by
          refine add_le_add (Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hgood_dist k hk) ENNReal.toReal_nonneg)
            (Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (PMF.dist_le_one _ _) ENNReal.toReal_nonneg)
      _ ≤ (∑ k : Fin (P.rHash M + 1), (estFin k).toReal *
            (Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) + (4 / 3) * (1 / (C : ℝ) + η))) +
          (∑ k ∈ goodᶜ, (estFin k).toReal) := by
          simp only [mul_one]
          exact add_le_add hsum_le le_rfl
      _ = (∑ k ∈ goodᶜ, (estFin k).toReal) +
            (Real.exp (-(Tsamp : ℝ) / (8 * (C : ℝ))) + (4 / 3) * (1 / (C : ℝ) + η)) := by
          rw [← Finset.sum_mul, sum_toReal, one_mul, add_comm]
  have hslice_law : ∀ k ≤ P.rHash M,
      (BitString.uniformList ((P.rHash M + 1) * rowLen)).map
          (fun coins => (coins.drop (k * rowLen)).take rowLen) =
        BitString.uniformList rowLen := by
    intro k hk
    have hsplit : (P.rHash M + 1) * rowLen = k * rowLen + (rowLen + (P.rHash M - k) * rowLen) := by
      have hk1 : k + 1 + (P.rHash M - k) = P.rHash M + 1 := by omega
      calc (P.rHash M + 1) * rowLen = (k + 1 + (P.rHash M - k)) * rowLen := by rw [hk1]
        _ = k * rowLen + (rowLen + (P.rHash M - k) * rowLen) := by ring
    rw [hsplit, BitString.uniformList_add, PMF.map_bind]
    have hdrop : ∀ a ∈ (BitString.uniformList (k * rowLen)).support,
        ((BitString.uniformList (rowLen + (P.rHash M - k) * rowLen)).map
          (fun b => a ++ b)).map (fun coins => (coins.drop (k * rowLen)).take rowLen) =
        BitString.uniformList rowLen := by
      intro a ha
      have halen := BitString.length_of_mem_support_uniformList ha
      rw [PMF.map_comp]
      have heq : ((fun coins : List Bool => (coins.drop (k * rowLen)).take rowLen) ∘
          fun b => a ++ b) = fun b => b.take rowLen := by
        funext b; dsimp only [Function.comp_apply]; rw [List.drop_left' halen]
      rw [heq]
      exact BitString.uniformList_take (Nat.le_add_right rowLen _)
    rw [Probability.PMF.bind_congr_on_support _ _ _ hdrop, PMF.bind_const]
  have hp_kStar_ge : 3 / (8 * (C : ℝ)) ≤ P.ilAcceptProb evalA M idx u kStar B := by
    have h1 : 3 / 4 ≤
      1 - (Pu'.card : ℝ) / (2 : ℝ) ^ kStar - P.ilPlantedFailProb evalA M idx u kStar B := by
      linarith [hratio_lt, hη kStar hkStar_le_rHash]
    calc 3 / (8 * (C : ℝ)) = (1 / (2 * (C : ℝ))) * (3 / 4) := by ring
      _ ≤ ((Pu'.card : ℝ) / (2 : ℝ) ^ kStar) *
            (1 - (Pu'.card : ℝ) / (2 : ℝ) ^ kStar - P.ilPlantedFailProb evalA M idx u kStar B) :=
          mul_le_mul hratio_ge h1 (by positivity) (by positivity)
      _ ≤ P.ilAcceptProb evalA M idx u kStar B := ilAcceptProb_ge P hkStar_le_rHash
  have hlow_tail :
      (((BitString.uniformList ((P.rHash M + 1) * rowLen)).map fun coins =>
        decide ((BitString.listRows T (P.trialWidth M B)
          ((coins.drop (kStar * rowLen)).take rowLen)).countP
          (fun row => (P.ilTrial evalA M idx u kStar row).isSome) ≤ T / (4 * C))) true).toReal ≤
        Real.exp (-(T : ℝ) / (48 * (C : ℝ))) := by
    have hcomp :
        (BitString.uniformList ((P.rHash M + 1) * rowLen)).map
          (fun coins => decide ((BitString.listRows T (P.trialWidth M B)
            ((coins.drop (kStar * rowLen)).take rowLen)).countP
            (fun row => (P.ilTrial evalA M idx u kStar row).isSome) ≤ T / (4 * C))) =
        (BitString.uniformList rowLen).map (fun w =>
          decide ((BitString.listRows T (P.trialWidth M B) w).countP
            (fun row => (P.ilTrial evalA M idx u kStar row).isSome) ≤ T / (4 * C))) := by
      rw [← hslice_law kStar hkStar_le_rHash, PMF.map_comp]
      rfl
    rw [hcomp]
    dsimp only [rowLen]
    simpa only [neg_div] using listRows_lower_tail_of_ge T (P.trialWidth M B) C hC
      (fun row => (P.ilTrial evalA M idx u kStar row).isSome) hp_kStar_ge
  have hup_tail : ∀ k ≤ P.rHash M, P.ilAcceptProb evalA M idx u k B ≤ 1 / (8 * (C : ℝ)) →
      (((BitString.uniformList ((P.rHash M + 1) * rowLen)).map fun coins =>
        decide (T / (4 * C) < (BitString.listRows T (P.trialWidth M B)
          ((coins.drop (k * rowLen)).take rowLen)).countP
          (fun row => (P.ilTrial evalA M idx u k row).isSome))) true).toReal ≤
        Real.exp (-(T : ℝ) / (24 * (C : ℝ))) := by
    intro k hk hpk
    have hcomp :
        (BitString.uniformList ((P.rHash M + 1) * rowLen)).map
          (fun coins => decide (T / (4 * C) < (BitString.listRows T (P.trialWidth M B)
            ((coins.drop (k * rowLen)).take rowLen)).countP
            (fun row => (P.ilTrial evalA M idx u k row).isSome))) =
        (BitString.uniformList rowLen).map (fun w =>
          decide (T / (4 * C) < (BitString.listRows T (P.trialWidth M B) w).countP
            (fun row => (P.ilTrial evalA M idx u k row).isSome))) := by
      rw [← hslice_law k hk, PMF.map_comp]
      rfl
    rw [hcomp]
    dsimp only [rowLen]
    simpa only [neg_div] using listRows_upper_tail_of_lt T (P.trialWidth M B) C hC
      (fun row => (P.ilTrial evalA M idx u k row).isSome) hpk
  let lowFin : Finset (Fin (P.rHash M + 1)) := Finset.univ.filter fun k => k.1 < kStar
  let highBadFin : Finset (Fin (P.rHash M + 1)) :=
    Finset.univ.filter fun k => kStar ≤ k.1 ∧ P.ilAcceptProb evalA M idx u k.1 B ≤ 1 / (8 * (C : ℝ))
  have hgood_comp : (Finset.univ \ good) ⊆ lowFin ∪ highBadFin := by
    intro k hk
    have hk_not : ¬ (kStar ≤ k.1 ∧ 1 / (8 * (C : ℝ)) < P.ilAcceptProb evalA M idx u k.1 B) := by
      intro h
      exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : k.1 < kStar
    · exact Or.inl ⟨Finset.mem_univ _, h1⟩
    · have h2 : kStar ≤ k.1 := Nat.le_of_not_lt h1
      have h3 : P.ilAcceptProb evalA M idx u k.1 B ≤ 1 / (8 * (C : ℝ)) := by
        by_contra hlt
        exact hk_not ⟨h2, not_le.mp hlt⟩
      exact Or.inr ⟨Finset.mem_univ _, h2, h3⟩
  let estPred : List Bool → ℕ → Prop := fun coins k =>
    T / (4 * C) <
      (BitString.listRows T (P.trialWidth M B) ((coins.drop (k * rowLen)).take rowLen)).countP
        (fun row => (P.ilTrial evalA M idx u k row).isSome)
  let pEst := fun coins : List Bool => Nat.findGreatest (estPred coins) (P.rHash M)
  have heq_map : estFin = (BitString.uniformList ((P.rHash M + 1) * rowLen)).map
      (fun coins => ⟨min (pEst coins) (P.rHash M), Nat.lt_succ_of_le (min_le_right _ _)⟩) := by
    dsimp only [estFin, ILParams.ilEstK, rowLen, pEst, estPred]
    rw [ProbComp.eval_bind, BitString.eval_sampleList]
    simp only [ProbComp.eval_pure]
    rw [show (fun a : List Bool => PMF.pure (Nat.findGreatest (fun k => T / (4 * C) <
        (BitString.listRows T (P.trialWidth M B)
          ((a.drop (k * (T * P.trialWidth M B))).take (T * P.trialWidth M B))).countP
          (fun row => (P.ilTrial evalA M idx u k row).isSome)) (P.rHash M))) =
        PMF.pure ∘ pEst from rfl, PMF.bind_pure_comp, PMF.map_comp]
    rfl
  have hlow_prob : (∑ k ∈ lowFin, (estFin k).toReal) ≤ Real.exp (-(T : ℝ) / (48 * (C : ℝ))) := by
    have hsum_enn : (∑ k ∈ lowFin, estFin k) ≤
        ((BitString.uniformList ((P.rHash M + 1) * rowLen)).map fun coins =>
          decide ((BitString.listRows T (P.trialWidth M B)
            ((coins.drop (kStar * rowLen)).take rowLen)).countP
            (fun row => (P.ilTrial evalA M idx u kStar row).isSome) ≤ T / (4 * C))) true := by
      rw [heq_map]
      simp_rw [PMF.map_apply]
      rw [tsum_finset_sum_ennreal]
      refine tsum_le_tsum fun coins => ?_
      have hp_le : pEst coins ≤ P.rHash M := Nat.findGreatest_le _
      let kVal : Fin (P.rHash M + 1) := ⟨pEst coins, Nat.lt_succ_of_le hp_le⟩
      have hmin : (⟨min (pEst coins) (P.rHash M), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin (P.rHash M + 1)) = kVal := Fin.ext (Nat.min_eq_left hp_le)
      by_cases hlt : kVal ∈ lowFin
      · have hk_lt : pEst coins < kStar := (Finset.mem_filter.mp hlt).2
        have hfalse : ¬ (T / (4 * C) < (BitString.listRows T (P.trialWidth M B)
            ((coins.drop (kStar * rowLen)).take rowLen)).countP
            (fun row => (P.ilTrial evalA M idx u kStar row).isSome)) := by
          intro htrue
          have hge : kStar ≤ pEst coins :=
            Nat.le_findGreatest (P := estPred coins) hkStar_le_rHash htrue
          omega
        have hle_cnt : (BitString.listRows T (P.trialWidth M B)
            ((coins.drop (kStar * rowLen)).take rowLen)).countP
            (fun row => (P.ilTrial evalA M idx u kStar row).isSome) ≤ T / (4 * C) :=
          Nat.le_of_not_lt hfalse
        rw [Finset.sum_eq_single kVal]
        · simp [hmin, hle_cnt]
        · intro k _ hne; simp [hmin, hne]
        · intro h; exact absurd hlt h
      · have hzero : ∑ k ∈ lowFin,
            (if k = kVal then BitString.uniformList ((P.rHash M + 1) * rowLen) coins else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => ite_eq_right fun (he : k = kVal) => hlt (he ▸ hk)
        simp_rw [hmin]
        rw [hzero]
        exact bot_le
    have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hsum_enn
    rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hreal
    exact hreal.trans hlow_tail
  have hhigh_prob :
      (∑ k ∈ highBadFin, (estFin k).toReal) ≤
        ((P.rHash M + 1 : ℕ) : ℝ) * Real.exp (-(T : ℝ) / (24 * (C : ℝ))) := by
    have hper_k : ∀ k ∈ highBadFin,
        (estFin k).toReal ≤ Real.exp (-(T : ℝ) / (24 * (C : ℝ))) := by
      intro k hk
      obtain ⟨hkStar_k, hpk⟩ := (Finset.mem_filter.mp hk).2
      have hk_le : k.1 ≤ P.rHash M := Nat.lt_succ_iff.mp k.2
      have hk_pos : 0 < k.1 := lt_of_lt_of_le hkStar_pos hkStar_k
      have hterm_enn : estFin k ≤
          ((BitString.uniformList ((P.rHash M + 1) * rowLen)).map fun coins =>
            decide (T / (4 * C) < (BitString.listRows T (P.trialWidth M B)
              ((coins.drop (k.1 * rowLen)).take rowLen)).countP
              (fun row => (P.ilTrial evalA M idx u k.1 row).isSome))) true := by
        rw [heq_map, PMF.map_apply, PMF.map_apply]
        refine tsum_le_tsum fun coins => ?_
        have hp_le : pEst coins ≤ P.rHash M := Nat.findGreatest_le _
        by_cases heq : k = ⟨min (pEst coins) (P.rHash M), Nat.lt_succ_of_le (min_le_right _ _)⟩
        · have hk_eq : pEst coins = k.1 := by
            have := congrArg Fin.val heq
            simpa [Nat.min_eq_left hp_le] using this.symm
          have hpred : estPred coins k.1 :=
            Nat.findGreatest_of_ne_zero (P := estPred coins) hk_eq hk_pos.ne'
          rw [ite_eq_left heq, ite_eq_left (decide_eq_true hpred).symm]
        · rw [ite_eq_right heq]
          exact bot_le
      exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hterm_enn).trans
        (hup_tail k.1 hk_le hpk)
    calc ∑ k ∈ highBadFin, (estFin k).toReal
        ≤ ∑ _k ∈ highBadFin, Real.exp (-(T : ℝ) / (24 * (C : ℝ))) :=
          Finset.sum_le_sum hper_k
      _ = (highBadFin.card : ℝ) * Real.exp (-(T : ℝ) / (24 * (C : ℝ))) := by
          simp [nsmul_eq_mul]
      _ ≤ ((P.rHash M + 1 : ℕ) : ℝ) * Real.exp (-(T : ℝ) / (24 * (C : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact_mod_cast (Finset.card_le_univ highBadFin).trans_eq (Fintype.card_fin _)
  have hcomp_eq : (∑ k ∈ goodᶜ, (estFin k).toReal) =
      ∑ k ∈ Finset.univ \ good, (estFin k).toReal := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp
  have hunion_le :
      ∑ k ∈ lowFin ∪ highBadFin, (estFin k).toReal ≤
        (∑ k ∈ lowFin, (estFin k).toReal) + (∑ k ∈ highBadFin, (estFin k).toReal) := by
    have hinter_nn : 0 ≤ ∑ k ∈ lowFin ∩ highBadFin, (estFin k).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    linarith [Finset.sum_union_inter (s₁ := lowFin) (s₂ := highBadFin)
      (f := fun k => (estFin k).toReal)]
  have hnot_good :
      (∑ k ∈ goodᶜ, (estFin k).toReal) ≤
        Real.exp (-(T : ℝ) / (48 * (C : ℝ))) +
          ((P.rHash M + 1 : ℕ) : ℝ) * Real.exp (-(T : ℝ) / (24 * (C : ℝ))) := by
    rw [hcomp_eq]
    calc ∑ k ∈ Finset.univ \ good, (estFin k).toReal
        ≤ ∑ k ∈ lowFin ∪ highBadFin, (estFin k).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hgood_comp fun _ _ _ => ENNReal.toReal_nonneg
      _ ≤ (∑ k ∈ lowFin, (estFin k).toReal) + (∑ k ∈ highBadFin, (estFin k).toReal) := hunion_le
      _ ≤ _ := add_le_add hlow_prob hhigh_prob
  linarith

end SamplerAnalysis

/-! ### Finite Modulo Sampler `uniformModSample` -/

/-- Uniform PPT sampler for `{0, ..., q - 1}` (returning `Fin q` for `[NeZero q]`, or `ℕ`
modulo `q`), reading `width` fair bits via `Cslib.ProbComp.sampleModNat`. -/
@[expose] noncomputable def uniformModSample (width modulus : ℕ) : ProbComp ℕ :=
  Cslib.ProbComp.sampleModNat width modulus

theorem isPPTOn_uniformModSample {α : Type} {input : α ↪ List Bool}
    {width modulus : α → ℕ}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hmodulus : ComputableInPolyTime modulus input encNat) :
    IsPPTOn input encNat (fun a => uniformModSample (width a) (modulus a)) :=
  Cslib.Probability.isPPTOn_sampleModNat hwidth hmodulus

theorem uniformModSample_tvDist_le (width q : ℕ) [NeZero q] :
    dist ((ProbComp.eval (uniformModSample width q)).map (Nat.cast : ℕ → ZMod q))
      (PMF.uniformOfFintype (ZMod q)) ≤ q / (2 : ℝ) ^ width :=
  Cslib.ProbComp.dist_map_natCast_eval_sampleModNat_le width q

end Papers.arxiv_2409_12744
