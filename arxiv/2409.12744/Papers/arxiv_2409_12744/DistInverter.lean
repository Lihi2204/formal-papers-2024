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

public import Papers.arxiv_2409_12744.ChernoffHash
public import Papers.arxiv_2409_12744.IOAmplification
public import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Probability.BitString.AffineHash.Word
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PairwiseIndependentHash
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Impagliazzo–Luby Distributional Inverter: Challenge Function & Conditional Law

This module proves the core Impagliazzo–Luby (1989) planted failure bound and conditional hash
acceptance law used by `DistInverterSampler.lean` and `Extrapolation.lean`:

* `Papers.arxiv_2409_12744.ILParams`, `ILParams.func`, `ILParams.poly_func`: uniform polytime
  hash-target challenge function.
* `Papers.arxiv_2409_12744.il_sum_plantedFailProb_le`: average planted inversion failure bound
  over all `(u, k)`.
* `Papers.arxiv_2409_12744.ilCondDist`, `ilCondDist_tvDist_le`: TV-distance bound on the
  conditional distribution of an accepted hash-inversion trial.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString
  Cslib.BitString.LinearHash Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Parameterized Challenge Function `ILParams.func` -/

/-- Fixed-schedule core parameters for Impagliazzo–Luby distributional inversion. -/
structure ILParams where
  /-- Upper bound on the key index `idx` (monotone in `M`). -/
  idxMax : ℕ → ℕ
  /-- Coin-tape length `rLenM M` used by the sampler at security parameter `M`. -/
  rLenM : ℕ → ℕ
  /-- Hash output cap `rHash M`. -/
  rHash : ℕ → ℕ
  /-- Deterministic key function `(M, idx, r) ↦ u`. -/
  keyFn : ℕ → ℕ → List Bool → List Bool
  /-- Monotonicity of `idxMax`. -/
  mono_idxMax : Monotone idxMax
  /-- Monotonicity of `rLenM`. -/
  mono_rLenM : Monotone rLenM
  /-- Monotonicity of `rHash`. -/
  mono_rHash : Monotone rHash
  /-- Polytime certificate for `idxMax`. -/
  poly_idxMax : ComputableInPolyTime idxMax encUnary encUnary
  /-- Polytime certificate for `rLenM`. -/
  poly_rLenM : ComputableInPolyTime rLenM encUnary encUnary
  /-- Polytime certificate for `rHash`. -/
  poly_rHash : ComputableInPolyTime rHash encUnary encUnary
  /-- Polytime certificate for `keyFn`. -/
  poly_keyFn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => keyFn p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encUnary) encBits) encBits

/-- Bit-width for encoding `idx ∈ {0, ..., idxMax M}` (`2 ^ wI M > idxMax M + 1`). -/
@[expose] def ILParams.wI (P : ILParams) (M : ℕ) : ℕ :=
  Nat.log 2 (P.idxMax M + 1) + 1

/-- Bit-width for encoding `k ∈ {0, ..., rHash M}` (`2 ^ wK M > rHash M + 1`). -/
@[expose] def ILParams.wK (P : ILParams) (M : ℕ) : ℕ :=
  Nat.log 2 (P.rHash M + 1) + 1

/-- Total affine-hash seed length `rHash M * rLenM M + rHash M`. -/
@[expose] def ILParams.seedLenR (P : ILParams) (M : ℕ) : ℕ :=
  P.rHash M * P.rLenM M + P.rHash M

/-- Strictly monotone input schedule `ilSched M = wI + wK + rLenM + seedLenR + M + 1`. -/
@[expose] def ILParams.sched (P : ILParams) (M : ℕ) : ℕ :=
  P.wI M + P.wK M + P.rLenM M + P.seedLenR M + M + 1

lemma ILParams.lt_two_pow_wI (P : ILParams) (M : ℕ) :
    P.idxMax M + 1 < 2 ^ P.wI M :=
  Nat.lt_pow_succ_log_self (by omega) _

lemma ILParams.two_pow_wI_le (P : ILParams) (M : ℕ) :
    2 ^ P.wI M ≤ 2 * (P.idxMax M + 2) := by
  unfold ILParams.wI
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 ((Nat.pow_log_le_self 2 (by omega)).trans (by omega))

lemma ILParams.lt_two_pow_wK (P : ILParams) (M : ℕ) :
    P.rHash M + 1 < 2 ^ P.wK M :=
  Nat.lt_pow_succ_log_self (by omega) _

lemma ILParams.two_pow_wK_le (P : ILParams) (M : ℕ) :
    2 ^ P.wK M ≤ 2 * (P.rHash M + 2) := by
  unfold ILParams.wK
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 ((Nat.pow_log_le_self 2 (by omega)).trans (by omega))

lemma ILParams.strictMono_sched (P : ILParams) : StrictMono P.sched := by
  intro a b hab
  unfold ILParams.sched ILParams.wI ILParams.wK ILParams.seedLenR
  have h1 : Nat.log 2 (P.idxMax a + 1) ≤ Nat.log 2 (P.idxMax b + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right (P.mono_idxMax hab.le) 1)
  have h2 : Nat.log 2 (P.rHash a + 1) ≤ Nat.log 2 (P.rHash b + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right (P.mono_rHash hab.le) 1)
  have h3 : P.rLenM a ≤ P.rLenM b := P.mono_rLenM hab.le
  have h4 : P.rHash a ≤ P.rHash b := P.mono_rHash hab.le
  have h5 : P.rHash a * P.rLenM a ≤ P.rHash b * P.rLenM b := Nat.mul_le_mul h4 h3
  omega

@[fun_prop]
lemma ILParams.poly_wI (P : ILParams) :
    ComputableInPolyTime P.wI encUnary encUnary := by
  have := P.poly_idxMax
  unfold ILParams.wI
  fun_prop

@[fun_prop]
lemma ILParams.poly_wK (P : ILParams) :
    ComputableInPolyTime P.wK encUnary encUnary := by
  have := P.poly_rHash
  unfold ILParams.wK
  fun_prop

@[fun_prop]
lemma ILParams.poly_seedLenR (P : ILParams) :
    ComputableInPolyTime P.seedLenR encUnary encUnary := by
  have := P.poly_rHash
  have := P.poly_rLenM
  unfold ILParams.seedLenR
  fun_prop

@[fun_prop]
lemma ILParams.poly_sched (P : ILParams) :
    ComputableInPolyTime P.sched encUnary encUnary := by
  have := P.poly_wI
  have := P.poly_wK
  have := P.poly_rLenM
  have := P.poly_seedLenR
  unfold ILParams.sched
  fun_prop

/-- Canonical framed target encoding for `ILParams.func`: outputs `true :: encPair ...`. -/
@[expose] def ilTarget (M idx : ℕ) (u : List Bool) (k : ℕ) (s z : List Bool) : List Bool :=
  encOption (encPair (encPair (encPair encUnary encUnary) encBits)
    (encPair (encPair encUnary encBits) encBits)) (some (((M, idx), u), ((k, s), z)))

theorem ilTarget_inj {M₁ M₂ idx₁ idx₂ k₁ k₂ : ℕ} {u₁ u₂ s₁ s₂ z₁ z₂ : List Bool} :
    ilTarget M₁ idx₁ u₁ k₁ s₁ z₁ = ilTarget M₂ idx₂ u₂ k₂ s₂ z₂ ↔
      M₁ = M₂ ∧ idx₁ = idx₂ ∧ u₁ = u₂ ∧ k₁ = k₂ ∧ s₁ = s₂ ∧ z₁ = z₂ := by
  simp only [ilTarget]
  rw [EmbeddingLike.apply_eq_iff_eq]
  simp [and_assoc]

theorem ilTarget_ne_nil (M idx : ℕ) (u : List Bool) (k : ℕ) (s z : List Bool) :
    ilTarget M idx u k s z ≠ [] := by
  simp [ilTarget, encOption_some]

/-- Decode `idx` field from an input word of length `≥ P.sched M`. -/
@[expose] def ILParams.decodeIdx (P : ILParams) (M : ℕ) (x : List Bool) : ℕ :=
  BitString.boundedBinaryValue (P.idxMax M + 1) (x.take (P.wI M))

/-- Decode `k` field from an input word of length `≥ P.sched M`. -/
@[expose] def ILParams.decodeK (P : ILParams) (M : ℕ) (x : List Bool) : ℕ :=
  BitString.boundedBinaryValue (P.rHash M + 1) ((x.drop (P.wI M)).take (P.wK M))

/-- Decode `r` field from an input word of length `≥ P.sched M`. -/
@[expose] def ILParams.decodeR (P : ILParams) (M : ℕ) (x : List Bool) : List Bool :=
  (x.drop (P.wI M + P.wK M)).take (P.rLenM M)

/-- Decode `s` field from an input word of length `≥ P.sched M`. -/
@[expose] def ILParams.decodeS (P : ILParams) (M : ℕ) (x : List Bool) : List Bool :=
  (x.drop (P.wI M + P.wK M + P.rLenM M)).take (P.seedLenR M)

/-- Parameterized core function for Impagliazzo–Luby distributional inversion. -/
@[expose] def ILParams.core (P : ILParams) (M : ℕ) (x : List Bool) : List Bool :=
  let idx := P.decodeIdx M x
  let k := P.decodeK M x
  if idx ≤ P.idxMax M ∧ k ≤ P.rHash M then
    let r := P.decodeR M x
    let s := P.decodeS M x
    let z := wordAffineHash k (s.take (k * P.rLenM M + k)) r
    ilTarget M idx (P.keyFn M idx r) k s z
  else []

/-- Reindexed single-argument polynomial-time function for Impagliazzo–Luby inversion. -/
@[expose] def ILParams.func (P : ILParams) (x : List Bool) : List Bool :=
  if P.sched 0 ≤ x.length then
    let M := GeneratorReindex.parameter P.sched x.length
    P.core M x
  else []

theorem ILParams.sched_eq (P : ILParams) (M : ℕ) :
    P.sched M = P.wI M + P.wK M + P.rLenM M + P.seedLenR M + M + 1 := rfl

theorem ILParams.decodeIdx_eq (P : ILParams) (M : ℕ) (x : List Bool) :
    P.decodeIdx M x = BitString.boundedBinaryValue (P.idxMax M + 1) (x.take (P.wI M)) := rfl

theorem ILParams.decodeK_eq (P : ILParams) (M : ℕ) (x : List Bool) :
    P.decodeK M x =
      BitString.boundedBinaryValue (P.rHash M + 1) ((x.drop (P.wI M)).take (P.wK M)) := rfl

theorem ILParams.decodeR_eq (P : ILParams) (M : ℕ) (x : List Bool) :
    P.decodeR M x = (x.drop (P.wI M + P.wK M)).take (P.rLenM M) := rfl

theorem ILParams.decodeS_eq (P : ILParams) (M : ℕ) (x : List Bool) :
    P.decodeS M x = (x.drop (P.wI M + P.wK M + P.rLenM M)).take (P.seedLenR M) := rfl

theorem ILParams.core_eq (P : ILParams) (M : ℕ) (x : List Bool) :
    P.core M x =
      let idx := P.decodeIdx M x
      let k := P.decodeK M x
      if idx ≤ P.idxMax M ∧ k ≤ P.rHash M then
        let r := P.decodeR M x
        let s := P.decodeS M x
        let z := wordAffineHash k (s.take (k * P.rLenM M + k)) r
        ilTarget M idx (P.keyFn M idx r) k s z
      else [] := rfl

theorem ILParams.func_eq (P : ILParams) (x : List Bool) :
    P.func x = if P.sched 0 ≤ x.length then
      P.core (GeneratorReindex.parameter P.sched x.length) x else [] := rfl

@[fun_prop]
lemma ILParams.poly_decodeIdx (P : ILParams) :
    ComputableInPolyTime (fun p : ℕ × List Bool => P.decodeIdx p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  have := P.poly_idxMax
  have := P.poly_wI
  unfold ILParams.decodeIdx
  fun_prop

@[fun_prop]
lemma ILParams.poly_decodeK (P : ILParams) :
    ComputableInPolyTime (fun p : ℕ × List Bool => P.decodeK p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  have := P.poly_rHash
  have := P.poly_wI
  have := P.poly_wK
  unfold ILParams.decodeK
  fun_prop

@[fun_prop]
lemma ILParams.poly_decodeR (P : ILParams) :
    ComputableInPolyTime (fun p : ℕ × List Bool => P.decodeR p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have := P.poly_wI
  have := P.poly_wK
  have := P.poly_rLenM
  unfold ILParams.decodeR
  fun_prop

@[fun_prop]
lemma ILParams.poly_decodeS (P : ILParams) :
    ComputableInPolyTime (fun p : ℕ × List Bool => P.decodeS p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have := P.poly_wI
  have := P.poly_wK
  have := P.poly_rLenM
  have := P.poly_seedLenR
  unfold ILParams.decodeS
  fun_prop

@[fun_prop]
theorem ILParams.poly_ilTarget :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool) =>
        ilTarget p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) encBits)
        (encPair (encPair encUnary encBits) encBits)) encBits := by
  unfold ilTarget
  exact ComputableInPolyTime.optionSome _

theorem ILParams.poly_core (P : ILParams) :
    ComputableInPolyTime (fun p : ℕ × List Bool => P.core p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hM := ComputableInPolyTime.fst encUnary encBits (α := ℕ) (β := List Bool)
  have hidxMax := P.poly_idxMax.comp hM
  have hrHash := P.poly_rHash.comp hM
  have hrLen := P.poly_rLenM.comp hM
  have hidx := P.poly_decodeIdx
  have hk := P.poly_decodeK
  have hr := P.poly_decodeR
  have hs := P.poly_decodeS
  have hsliceLen := (ComputableInPolyTime.unary_mul' hk hrLen).unary_add' hk
  have hslice := ComputableInPolyTime.bitsTakeWithInput hs hsliceLen
  have hz := computableInPolyTime_wordAffineHash hk hslice hr
  have hu := P.poly_keyFn.comp ((hM.prod hidx).prod hr)
  have htgt := ILParams.poly_ilTarget.comp (((hM.prod hidx).prod hu).prod ((hk.prod hs).prod hz))
  have hcond := ComputableInPolyTime.decide_and
      (ComputableInPolyTime.unary_le' hidx hidxMax)
      (ComputableInPolyTime.unary_le' hk hrHash)
  have hres := hcond.ite_decide htgt (ComputableInPolyTime.const ([] : List Bool))
  refine Eq.subst (motive := fun f => ComputableInPolyTime f _ _) ?_ hres
  funext p
  rfl

theorem ILParams.poly_func (P : ILParams) :
    ComputableInPolyTime P.func encBits encBits := by
  have hsched := P.poly_sched
  have hparam : ComputableInPolyTime
      (fun x : List Bool => GeneratorReindex.parameter P.sched x.length) encBits encUnary :=
    GeneratorReindex.isPolyTime_parameter hsched .length_bits
  have hcore := P.poly_core
  unfold ILParams.func
  fun_prop

theorem ILParams.func_eq_target_iff {P : ILParams} {x : List Bool} {M idx k : ℕ}
    {u s z : List Bool} :
    P.func x = ilTarget M idx u k s z →
      P.sched M ≤ x.length ∧
      idx ≤ P.idxMax M ∧ k ≤ P.rHash M ∧
      (P.decodeR M x).length = P.rLenM M ∧
      P.keyFn M idx (P.decodeR M x) = u ∧
      P.decodeS M x = s ∧
      wordAffineHash k (s.take (k * P.rLenM M + k)) (P.decodeR M x) = z := by
  intro h
  unfold ILParams.func at h
  split_ifs at h with h0
  · set M' := GeneratorReindex.parameter P.sched x.length
    unfold ILParams.core at h
    dsimp only at h
    split_ifs at h with hk
    · rcases ilTarget_inj.mp h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hfit : P.sched M' ≤ x.length := GeneratorReindex.parameter_fits h0
      have hr_len : (P.decodeR M' x).length = P.rLenM M' := by
        unfold ILParams.sched at hfit
        unfold ILParams.decodeR
        rw [List.length_take, List.length_drop]
        omega
      exact ⟨hfit, hk.1, hk.2, hr_len, rfl, rfl, rfl⟩
    · exact absurd h.symm (ilTarget_ne_nil _ _ _ _ _ _)
  · exact absurd h.symm (ilTarget_ne_nil _ _ _ _ _ _)

/-- Given any candidate preimage `cand` for target `(M, idx, u, k, s, z)`, returns `some r` where
`r = decodeR M cand` iff `P.func cand = ilTarget M idx u k s z`. -/
@[expose] def ILParams.extractR (P : ILParams) (M idx : ℕ) (u : List Bool) (k : ℕ)
    (s z cand : List Bool) : Option (List Bool) :=
  if P.func cand == ilTarget M idx u k s z then some (P.decodeR M cand) else none

theorem ILParams.extractR_eq_some_iff {P : ILParams} {M idx k : ℕ}
    {u s z cand r : List Bool} :
    P.extractR M idx u k s z cand = some r ↔
      P.func cand = ilTarget M idx u k s z ∧ r = P.decodeR M cand := by
  unfold ILParams.extractR
  split_ifs with h
  · simp [beq_iff_eq.mp h, eq_comm]
  · simp [beq_iff_eq.not.mp h]

@[fun_prop]
theorem ILParams.poly_extractR (P : ILParams) :
    ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × List Bool =>
        P.extractR a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2.1.1 a.1.2.1.2 a.1.2.2 a.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encBits)
        (encPair (encPair encUnary encBits) encBits)) encBits)
      (encOption encBits) := by
  let encTgt := encPair (encPair (encPair encUnary encUnary) encBits)
    (encPair (encPair encUnary encBits) encBits)
  let encArg := encPair encTgt encBits
  have hf : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × List Bool => P.func a.2)
      encArg encBits :=
    P.poly_func.comp (ComputableInPolyTime.snd encTgt encBits)
  have ht : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × List Bool =>
        ilTarget a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2.1.1 a.1.2.1.2 a.1.2.2)
      encArg encBits :=
    ILParams.poly_ilTarget.comp (ComputableInPolyTime.fst encTgt encBits)
  have hcond : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × List Bool =>
        P.func a.2 == ilTarget a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2.1.1 a.1.2.1.2 a.1.2.2)
      encArg encBool :=
    ComputableInPolyTime.beq hf ht
  have hM : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × List Bool => a.1.1.1.1)
      encArg encUnary :=
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encTgt encBits))))
  have hr : ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List Bool) × ((ℕ × List Bool) × List Bool)) × List Bool =>
        some (P.decodeR a.1.1.1.1 a.2))
      encArg (encOption encBits) :=
    (ComputableInPolyTime.optionSome encBits).comp
      (P.poly_decodeR.comp (hM.prod (ComputableInPolyTime.snd encTgt encBits)))
  unfold ILParams.extractR
  exact hcond.ite' hr (ComputableInPolyTime.const none)

/-! ### Section 2: Uniform Trial Format and Planted Inversion Error -/

section InversionAnalysis

variable (P : ILParams) {evalA : (ℕ × List Bool) → List Bool → List Bool}

/-- Fixed trial row width independent of `k ≤ P.rHash M`. -/
@[expose] def ILParams.trialWidth (P : ILParams) (M B : ℕ) : ℕ :=
  P.seedLenR M + P.rHash M + B

@[fun_prop]
lemma ILParams.poly_trialWidth (P : ILParams) :
    ComputableInPolyTime (fun p : ℕ × ℕ => P.trialWidth p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have := P.poly_seedLenR
  have := P.poly_rHash
  unfold ILParams.trialWidth
  fun_prop

/-- Single trial on a bit block `trial` of length `P.trialWidth M B`:
reads `s = trial.take (seedLenR M)`, `z = (trial.drop (seedLenR M)).take k`, and
`coins = trial.drop (seedLenR M + rHash M)`, runs `evalA`, and extracts `some r'` if valid. -/
@[expose] def ILParams.ilTrial (P : ILParams) (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (k : ℕ) (trial : List Bool) : Option (List Bool) :=
  let s := trial.take (P.seedLenR M)
  let z := (trial.drop (P.seedLenR M)).take k
  let coins := trial.drop (P.seedLenR M + P.rHash M)
  let cand := evalA (P.sched M, ilTarget M idx u k s z) coins
  P.extractR M idx u k s z cand

lemma ILParams.poly_ilTrial
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits) :
    ComputableInPolyTime
      (fun a : (((ℕ × ℕ) × List Bool) × ℕ) × List Bool =>
        P.ilTrial evalA a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2 a.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encBits)
      (encOption encBits) := by
  let encP0 := encPair encUnary encUnary
  let encP1 := encPair encP0 encBits
  let encP2 := encPair encP1 encUnary
  have h1 := ComputableInPolyTime.fst encP2 encBits
    (α := ((ℕ × ℕ) × List Bool) × ℕ) (β := List Bool)
  have h11 := (ComputableInPolyTime.fst encP1 encUnary
    (α := (ℕ × ℕ) × List Bool) (β := ℕ)).comp h1
  have h111 := (ComputableInPolyTime.fst encP0 encBits
    (α := ℕ × ℕ) (β := List Bool)).comp h11
  have hM := (ComputableInPolyTime.fst encUnary encUnary (α := ℕ) (β := ℕ)).comp h111
  have hidx := (ComputableInPolyTime.snd encUnary encUnary (α := ℕ) (β := ℕ)).comp h111
  have hu := (ComputableInPolyTime.snd encP0 encBits
    (α := ℕ × ℕ) (β := List Bool)).comp h11
  have hk := (ComputableInPolyTime.snd encP1 encUnary
    (α := (ℕ × ℕ) × List Bool) (β := ℕ)).comp h1
  have htrial := ComputableInPolyTime.snd encP2 encBits
    (α := ((ℕ × ℕ) × List Bool) × ℕ) (β := List Bool)
  have hsLen := P.poly_seedLenR.comp hM
  have hrHash := P.poly_rHash.comp hM
  have hsched := P.poly_sched.comp hM
  have hs := ComputableInPolyTime.bitsTakeWithInput htrial hsLen
  have hdropS := ComputableInPolyTime.bitsDropWithInput htrial hsLen
  have hz := ComputableInPolyTime.bitsTakeWithInput hdropS hk
  have hcoins :=
    ComputableInPolyTime.bitsDropWithInput htrial (ComputableInPolyTime.unary_add' hsLen hrHash)
  have htgt := ILParams.poly_ilTarget.comp (((hM.prod hidx).prod hu).prod ((hk.prod hs).prod hz))
  have hcand := hevalA.comp ((hsched.prod htgt).prod hcoins)
  have hres :=
    P.poly_extractR.comp ((((hM.prod hidx).prod hu).prod ((hk.prod hs).prod hz)).prod hcand)
  refine Eq.subst (motive := fun f => ComputableInPolyTime f _ _) ?_ hres
  funext a
  rfl

lemma ilTrial_eq_some_spec {M idx k B : ℕ} {u trial r' : List Bool}
    (hk : k ≤ P.rHash M) (htrial : trial.length = P.trialWidth M B)
    (h : P.ilTrial evalA M idx u k trial = some r') :
    let s := trial.take (P.seedLenR M)
    let z := (trial.drop (P.seedLenR M)).take k
    s.length = P.seedLenR M ∧ z.length = k ∧ r'.length = P.rLenM M ∧
    P.keyFn M idx r' = u ∧
    wordAffineHash k (s.take (k * P.rLenM M + k)) r' = z := by
  dsimp only [ILParams.ilTrial] at h
  obtain ⟨hfunc, hr'⟩ := (P.extractR_eq_some_iff).mp h
  obtain ⟨_, _, _, hr_len, hkey, _, hhash⟩ := P.func_eq_target_iff hfunc
  have htw : P.trialWidth M B = P.seedLenR M + P.rHash M + B := rfl
  have hslen : (trial.take (P.seedLenR M)).length = P.seedLenR M := by
    rw [List.length_take]; omega
  have hzlen : ((trial.drop (P.seedLenR M)).take k).length = k := by
    rw [List.length_take, List.length_drop]; omega
  rw [← hr'] at hr_len hkey hhash
  exact ⟨hslen, hzlen, hr_len, hkey, hhash⟩

private lemma uniformList_bind_apply {w : ℕ} {α : Type*} (f : List Bool → PMF α) (a : α) :
    ((BitString.uniformList w).bind f) a =
      ((2 : ℝ≥0∞) ^ w)⁻¹ * ∑ b : BitString w, f (List.ofFn b) a := by
  rw [BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [PMF.uniformOfFintype_apply]

lemma ilTrial_uniform_eq {M idx k B : ℕ} {u : List Bool} (hk : k ≤ P.rHash M) :
    (BitString.uniformList (P.trialWidth M B)).map (P.ilTrial evalA M idx u k) =
      (BitString.uniformList (P.seedLenR M)).bind fun s =>
        (BitString.uniformList k).bind fun z =>
          (BitString.uniformList B).map fun coins =>
            P.extractR M idx u k s z (evalA (P.sched M, ilTarget M idx u k s z) coins) := by
  have hlen : P.trialWidth M B = P.seedLenR M + (k + ((P.rHash M - k) + B)) := by
    unfold ILParams.trialWidth; omega
  rw [hlen, BitString.uniformList_add, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  have hslen := BitString.length_of_mem_support_uniformList hs
  rw [BitString.uniformList_add]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun z hz => ?_
  have hzlen := BitString.length_of_mem_support_uniformList hz
  rw [BitString.uniformList_add]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst : ∀ zrem ∈ (BitString.uniformList (P.rHash M - k)).support,
      (BitString.uniformList B).map
          (fun coins => P.ilTrial evalA M idx u k (s ++ (z ++ (zrem ++ coins)))) =
        (BitString.uniformList B).map fun coins =>
          P.extractR M idx u k s z (evalA (P.sched M, ilTarget M idx u k s z) coins) := by
    intro zrem hzrem
    have hzrlen := BitString.length_of_mem_support_uniformList hzrem
    refine Probability.PMF.map_congr_on_support _ _ _ fun coins _ => ?_
    dsimp only [ILParams.ilTrial]
    have htake_s : (s ++ (z ++ (zrem ++ coins))).take (P.seedLenR M) = s :=
      List.take_left' hslen
    have hdrop_s : (s ++ (z ++ (zrem ++ coins))).drop (P.seedLenR M) = z ++ (zrem ++ coins) :=
      List.drop_left' hslen
    have htake_z : ((s ++ (z ++ (zrem ++ coins))).drop (P.seedLenR M)).take k = z := by
      rw [hdrop_s, List.take_left' hzlen]
    have hdrop_all : (s ++ (z ++ (zrem ++ coins))).drop (P.seedLenR M + P.rHash M) = coins := by
      have hl : (s ++ z ++ zrem).length = P.seedLenR M + P.rHash M := by
        simp [hslen, hzlen, hzrlen]; omega
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.drop_left' hl
    rw [htake_s, htake_z, hdrop_all]
  rw [Probability.PMF.bind_congr_on_support _ _ _ hconst, PMF.bind_const]

/-- Exact acceptance probability `p_k` over `(s, z, coins)` for fixed `(M, idx, u, k)`. -/
@[expose] noncomputable def ILParams.ilAcceptProb
    (P : ILParams) (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (k B : ℕ) : ℝ :=
  (((BitString.uniformList (P.trialWidth M B)).map fun trial =>
    (P.ilTrial evalA M idx u k trial).isSome) true).toReal

theorem ILParams.ilAcceptProb_eq
    (P : ILParams) (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (k B : ℕ) :
    P.ilAcceptProb evalA M idx u k B =
      (((BitString.uniformList (P.trialWidth M B)).map fun trial =>
        (P.ilTrial evalA M idx u k trial).isSome) true).toReal := rfl

/-- Failure probability `err(idx, u, k)` of `A` on planted `(r, s)` with `r ~ Uniform(P_u)`. -/
@[expose] noncomputable def ILParams.ilPlantedFailProb
    (P : ILParams) (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (k B : ℕ) : ℝ :=
  let Pu := Finset.univ.filter fun r : BitString (P.rLenM M) =>
    P.keyFn M idx (List.ofFn r) = u
  if hPu : Pu.Nonempty then
    (((PMF.uniformOfFinset Pu hPu).bind fun r =>
      (BitString.uniformList (P.seedLenR M)).bind fun s =>
        (BitString.uniformList B).map fun coins =>
          let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
          !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
            ilTarget M idx u k s z)) true).toReal
  else 0

lemma ILParams.ilPlantedFailProb_nonneg (P : ILParams)
    (evalA : (ℕ × List Bool) → List Bool → List Bool) (M idx : ℕ) (u : List Bool) (k B : ℕ) :
    0 ≤ P.ilPlantedFailProb evalA M idx u k B := by
  unfold ILParams.ilPlantedFailProb
  dsimp only
  split_ifs <;> positivity

/-- **Upper bound on planted failure probability sum over all `u` and `k`:**
summing `(w_u * err(idx, u, k))` over all `u` and `k ≤ P.rHash M` is at most
`2^(wI M + wK M) * failProb(A)`. -/
theorem il_sum_plantedFailProb_le
    {A : Inverter} {cA dA B : ℕ} {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hlawA : ∀ (a : ℕ × List Bool) (length : ℕ),
      cA * ((encPair encUnary encBits a).length + 1) ^ dA ≤ length →
        ProbComp.eval (A a.1 a.2) = (BitString.uniformList length).map (evalA a))
    (M idx : ℕ) (hidx : idx ≤ P.idxMax M)
    (hB : ∀ x : List Bool, x.length = P.sched M →
      cA * ((encPair encUnary encBits (P.sched M, P.func x)).length + 1) ^ dA ≤ B) :
    let allU : Finset (List Bool) :=
      (Finset.univ : Finset (BitString (P.rLenM M))).image fun r => P.keyFn M idx (List.ofFn r)
    ∑ k ∈ Finset.range (P.rHash M + 1), ∑ u ∈ allU,
      ((((Finset.univ.filter fun r : BitString (P.rLenM M) =>
        P.keyFn M idx (List.ofFn r) = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) *
        P.ilPlantedFailProb evalA M idx u k B) ≤
      ((2 : ℝ) ^ (P.wI M + P.wK M)) *
        (1 - (Game.succProbability (ProbComp.eval (inversionGame P.func A (P.sched M))) : ℝ)) := by
  intro allU
  have hsched_ge : P.sched 0 ≤ P.sched M := P.strictMono_sched.monotone (Nat.zero_le M)
  have hgame_fail :
      (ProbComp.eval (inversionGame P.func A (P.sched M))) false =
      ((BitString.uniformList (P.sched M)).bind fun x =>
        (BitString.uniformList B).map fun coins =>
          !(P.func (evalA (P.sched M, P.func x) coins) == P.func x)) true := by
    have hinner : ∀ x ∈ (BitString.uniformList (P.sched M)).support,
        (ProbComp.eval (A (P.sched M) (P.func x))).bind
            (fun y => PMF.pure (P.func y == P.func x)) =
          (BitString.uniformList B).map
            (fun coins => P.func (evalA (P.sched M, P.func x) coins) == P.func x) := by
      intro x hx
      have hxlen := BitString.length_of_mem_support_uniformList hx
      rw [hlawA (P.sched M, P.func x) B (hB x hxlen), PMF.bind_map]
      exact PMF.bind_pure_comp _ _
    simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    rw [Probability.PMF.bind_congr_on_support _ _ _ hinner, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun x => ?_
    congr 1
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun coins => ?_
    cases P.func (evalA (P.sched M, P.func x) coins) == P.func x <;> simp
  have hfail_real :
      1 - (Game.succProbability (ProbComp.eval (inversionGame P.func A (P.sched M))) : ℝ) =
      ((ProbComp.eval (inversionGame P.func A (P.sched M))) false).toReal := by
    have hsum : ((ProbComp.eval (inversionGame P.func A (P.sched M))) true).toReal +
        ((ProbComp.eval (inversionGame P.func A (P.sched M))) false).toReal = 1 := by
      have h1 := (ProbComp.eval (inversionGame P.func A (P.sched M))).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h2
    have hsuc : (Game.succProbability (ProbComp.eval (inversionGame P.func A (P.sched M))) : ℝ) =
        ((ProbComp.eval (inversionGame P.func A (P.sched M))) true).toReal := by
      simp [Game.succProbability]
    linarith
  have hsplit : (BitString.uniformList (P.sched M)).bind (fun x =>
        (BitString.uniformList B).map fun coins =>
          !(P.func (evalA (P.sched M, P.func x) coins) == P.func x)) =
      (BitString.uniformList (P.wI M)).bind fun bi =>
        (BitString.uniformList (P.wK M)).bind fun bk =>
          (BitString.uniformList (P.rLenM M)).bind fun r =>
            (BitString.uniformList (P.seedLenR M)).bind fun s =>
              (BitString.uniformList (M + 1)).bind fun pad =>
                (BitString.uniformList B).map fun coins =>
                  let x := bi ++ bk ++ r ++ s ++ pad
                  !(P.func (evalA (P.sched M, P.func x) coins) == P.func x) := by
    have h1 := BitString.uniformList_add (P.wI M) (P.wK M + (P.rLenM M + (P.seedLenR M + (M + 1))))
    have h2 := BitString.uniformList_add (P.wK M) (P.rLenM M + (P.seedLenR M + (M + 1)))
    have h3 := BitString.uniformList_add (P.rLenM M) (P.seedLenR M + (M + 1))
    have h4 := BitString.uniformList_add (P.seedLenR M) (M + 1)
    have hsched_eq : P.sched M =
        P.wI M + (P.wK M + (P.rLenM M + (P.seedLenR M + (M + 1)))) := by
      unfold ILParams.sched; omega
    rw [hsched_eq, h1, PMF.bind_bind]
    congr 1 with bi : 1
    rw [PMF.bind_map, h2, PMF.bind_bind]
    congr 1 with bk : 1
    rw [PMF.bind_map, h3, PMF.bind_bind]
    congr 1 with r : 1
    rw [PMF.bind_map, h4, PMF.bind_bind]
    congr 1 with s : 1
    rw [PMF.bind_map]
    simp only [Function.comp_def, List.append_assoc]
  have hbi_eq : ∀ {bi bk r s pad : List Bool},
      bi.length = P.wI M → bk.length = P.wK M → r.length = P.rLenM M →
      s.length = P.seedLenR M → pad.length = M + 1 →
      BitString.boundedBinaryValue (P.idxMax M + 1) bi = idx →
      ∀ k ≤ P.rHash M, BitString.boundedBinaryValue (P.rHash M + 1) bk = k →
      P.func (bi ++ bk ++ r ++ s ++ pad) =
        ilTarget M idx (P.keyFn M idx r) k s
          (wordAffineHash k (s.take (k * P.rLenM M + k)) r) := by
    intro bi bk r s pad hbi hbk hr hs hpad hidx_v k hk hk_v
    have hlen_x : (bi ++ bk ++ r ++ s ++ pad).length = P.sched M := by
      unfold ILParams.sched; simp [hbi, hbk, hr, hs, hpad]; omega
    have hparam : GeneratorReindex.parameter P.sched (bi ++ bk ++ r ++ s ++ pad).length = M := by
      rw [hlen_x]
      exact GeneratorReindex.parameter_apply_of_strictMono P.strictMono_sched M
    have h0 : P.sched 0 ≤ (bi ++ bk ++ r ++ s ++ pad).length := by rw [hlen_x]; exact hsched_ge
    unfold ILParams.func
    rw [ite_eq_left h0, hparam]
    unfold ILParams.core
    dsimp only
    have hdI : P.decodeIdx M (bi ++ bk ++ r ++ s ++ pad) = idx := by
      unfold ILParams.decodeIdx
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' hbi]
      exact hidx_v
    have hdK : P.decodeK M (bi ++ bk ++ r ++ s ++ pad) = k := by
      unfold ILParams.decodeK
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' hbi,
        List.take_left' hbk]
      exact hk_v
    have hdR : P.decodeR M (bi ++ bk ++ r ++ s ++ pad) = r := by
      unfold ILParams.decodeR
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ← List.drop_drop, List.drop_left' hbi, List.drop_left' hbk, List.take_left' hr]
    have hdS : P.decodeS M (bi ++ bk ++ r ++ s ++ pad) = s := by
      unfold ILParams.decodeS
      rw [List.append_assoc, List.append_assoc, List.append_assoc,
        ← List.drop_drop, ← List.drop_drop, List.drop_left' hbi, List.drop_left' hbk,
        List.drop_left' hr, List.take_left' hs]
    rw [hdI, hdK, ite_eq_left ⟨hidx, hk⟩, hdR, hdS]
  obtain ⟨bi₀, hbi₀_val⟩ :=
    BitString.exists_binaryValue_eq (lt_trans (Nat.lt_succ_of_le hidx) (P.lt_two_pow_wI M))
  have hbi₀_bdd : BitString.boundedBinaryValue (P.idxMax M + 1) (List.ofFn bi₀) = idx := by
    rw [BitString.boundedBinaryValue_eq, hbi₀_val]; omega
  choose bk₀ hbk₀_val using fun k (hk : k < P.rHash M + 1) =>
    BitString.exists_binaryValue_eq (lt_trans hk (P.lt_two_pow_wK M))
  let failEvent : ℕ → List Bool → BitString (P.rLenM M) → ℝ≥0∞ := fun k u r =>
    ((BitString.uniformList (P.seedLenR M)).bind fun s =>
      (BitString.uniformList B).map fun coins =>
        let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
        !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
          ilTarget M idx u k s z)) true
  have hsum_enn :
      ((2 : ℝ≥0∞) ^ (P.wI M + P.wK M))⁻¹ *
        ∑ k ∈ Finset.range (P.rHash M + 1), ∑ u ∈ allU,
          ∑ r ∈ Finset.univ.filter (fun r : BitString (P.rLenM M) =>
              P.keyFn M idx (List.ofFn r) = u),
            ((2 : ℝ≥0∞) ^ (P.rLenM M))⁻¹ * failEvent k u r ≤
      (ProbComp.eval (inversionGame P.func A (P.sched M))) false := by
    rw [hgame_fail, hsplit, uniformList_bind_apply]
    have hbi_pick : ∀ g : BitString (P.wI M) → ℝ≥0∞,
        g bi₀ ≤ ∑ bi : BitString (P.wI M), g bi := fun g =>
      Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ bi₀)
    have hstep_bi :
        ((2 : ℝ≥0∞) ^ (P.wI M))⁻¹ *
          ((BitString.uniformList (P.wK M)).bind fun bk =>
            (BitString.uniformList (P.rLenM M)).bind fun r =>
              (BitString.uniformList (P.seedLenR M)).bind fun s =>
                (BitString.uniformList (M + 1)).bind fun pad =>
                  (BitString.uniformList B).map fun coins =>
                    let x := List.ofFn bi₀ ++ bk ++ r ++ s ++ pad
                    !(P.func (evalA (P.sched M, P.func x) coins) == P.func x)) true ≤
        ((2 : ℝ≥0∞) ^ (P.wI M))⁻¹ *
          ∑ bi : BitString (P.wI M),
            ((BitString.uniformList (P.wK M)).bind fun bk =>
              (BitString.uniformList (P.rLenM M)).bind fun r =>
                (BitString.uniformList (P.seedLenR M)).bind fun s =>
                  (BitString.uniformList (M + 1)).bind fun pad =>
                    (BitString.uniformList B).map fun coins =>
                      let x := List.ofFn bi ++ bk ++ r ++ s ++ pad
                      !(P.func (evalA (P.sched M, P.func x) coins) == P.func x)) true :=
      mul_le_mul_of_nonneg_left
        (hbi_pick fun bi =>
          ((BitString.uniformList (P.wK M)).bind fun bk =>
            (BitString.uniformList (P.rLenM M)).bind fun r =>
              (BitString.uniformList (P.seedLenR M)).bind fun s =>
                (BitString.uniformList (M + 1)).bind fun pad =>
                  (BitString.uniformList B).map fun coins =>
                    let x := List.ofFn bi ++ bk ++ r ++ s ++ pad
                    !(P.func (evalA (P.sched M, P.func x) coins) == P.func x)) true)
        bot_le
    refine le_trans ?_ hstep_bi
    rw [uniformList_bind_apply]
    have hmul_pow : ((2 : ℝ≥0∞) ^ (P.wI M + P.wK M))⁻¹ =
        ((2 : ℝ≥0∞) ^ (P.wI M))⁻¹ * ((2 : ℝ≥0∞) ^ (P.wK M))⁻¹ := by
      rw [pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity))]
    rw [hmul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
    let bkFin : Finset (BitString (P.wK M)) :=
      (Finset.range (P.rHash M + 1)).attach.image fun k => bk₀ k.1 (Finset.mem_range.mp k.2)
    have hbk_inj : Set.InjOn
        (fun k : {k // k ∈ Finset.range (P.rHash M + 1)} => bk₀ k.1 (Finset.mem_range.mp k.2))
        (Finset.univ : Finset {k // k ∈ Finset.range (P.rHash M + 1)}) := by
      intro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ heq
      dsimp only at heq
      have h1 := hbk₀_val k₁ (Finset.mem_range.mp hk₁)
      have h2 := hbk₀_val k₂ (Finset.mem_range.mp hk₂)
      rw [heq] at h1
      exact Subtype.ext (h1.symm.trans h2)
    have hrange_sum :
        ∑ k ∈ Finset.range (P.rHash M + 1), ∑ u ∈ allU,
          ∑ r ∈ Finset.univ.filter (fun r : BitString (P.rLenM M) =>
              P.keyFn M idx (List.ofFn r) = u),
            ((2 : ℝ≥0∞) ^ (P.rLenM M))⁻¹ * failEvent k u r =
        ∑ k ∈ (Finset.range (P.rHash M + 1)).attach,
          ((2 : ℝ≥0∞) ^ (P.rLenM M))⁻¹ *
            ∑ r : BitString (P.rLenM M),
              failEvent k.1 (P.keyFn M idx (List.ofFn r)) r := by
      rw [← Finset.sum_attach (Finset.range (P.rHash M + 1))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r)) (t := allU)
        (f := fun r => ((2 : ℝ≥0∞) ^ (P.rLenM M))⁻¹ * failEvent k.1 (P.keyFn M idx (List.ofFn r)) r)
        (fun r _ => Finset.mem_image_of_mem _ (Finset.mem_univ r))]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r hr => ?_
      rw [(Finset.mem_filter.mp hr).2]
    rw [hrange_sum]
    have hper_bk : ∀ k : {k // k ∈ Finset.range (P.rHash M + 1)},
        ((2 : ℝ≥0∞) ^ (P.rLenM M))⁻¹ *
          ∑ r : BitString (P.rLenM M), failEvent k.1 (P.keyFn M idx (List.ofFn r)) r =
        ((BitString.uniformList (P.rLenM M)).bind fun r =>
          (BitString.uniformList (P.seedLenR M)).bind fun s =>
            (BitString.uniformList (M + 1)).bind fun pad =>
              (BitString.uniformList B).map fun coins =>
                let x := List.ofFn bi₀ ++
                  List.ofFn (bk₀ k.1 (Finset.mem_range.mp k.2)) ++ r ++ s ++ pad
                !(P.func (evalA (P.sched M, P.func x) coins) == P.func x)) true := by
      intro ⟨k, hk⟩
      have hk_le : k ≤ P.rHash M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hbk_bdd : BitString.boundedBinaryValue (P.rHash M + 1)
          (List.ofFn (bk₀ k (Finset.mem_range.mp hk))) = k := by
        rw [BitString.boundedBinaryValue_eq, hbk₀_val k (Finset.mem_range.mp hk)]; omega
      rw [uniformList_bind_apply]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [failEvent]
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun s => ?_
      by_cases hs : s ∈ (BitString.uniformList (P.seedLenR M)).support
      · have hslen := BitString.length_of_mem_support_uniformList hs
        have hpad_const : ∀ pad ∈ (BitString.uniformList (M + 1)).support,
            ((BitString.uniformList B).map fun coins =>
              let x := List.ofFn bi₀ ++ List.ofFn (bk₀ k (Finset.mem_range.mp hk)) ++
                List.ofFn r ++ s ++ pad
              !(P.func (evalA (P.sched M, P.func x) coins) == P.func x)) =
            (BitString.uniformList B).map fun coins =>
              let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
              let tgt := ilTarget M idx (P.keyFn M idx (List.ofFn r)) k s z
              !(P.func (evalA (P.sched M, tgt) coins) == tgt) := by
          intro pad hpad
          have hpadlen := BitString.length_of_mem_support_uniformList hpad
          have hbi_len : (List.ofFn bi₀).length = P.wI M := List.length_ofFn
          have hbk_len : (List.ofFn (bk₀ k (Finset.mem_range.mp hk))).length = P.wK M :=
            List.length_ofFn
          have hr_len : (List.ofFn r).length = P.rLenM M := List.length_ofFn
          have hfx := hbi_eq hbi_len hbk_len hr_len hslen hpadlen hbi₀_bdd k hk_le hbk_bdd
          dsimp only
          rw [hfx]
        rw [Probability.PMF.bind_congr_on_support _ _ _ hpad_const, PMF.bind_const]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hs]
    calc ∑ k ∈ (Finset.range (P.rHash M + 1)).attach,
          ((2 : ℝ≥0∞) ^ (P.rLenM M))⁻¹ *
            ∑ r : BitString (P.rLenM M), failEvent k.1 (P.keyFn M idx (List.ofFn r)) r
        = ∑ bk ∈ bkFin,
            ((BitString.uniformList (P.rLenM M)).bind fun r =>
              (BitString.uniformList (P.seedLenR M)).bind fun s =>
                (BitString.uniformList (M + 1)).bind fun pad =>
                  (BitString.uniformList B).map fun coins =>
                    let x := List.ofFn bi₀ ++ List.ofFn bk ++ r ++ s ++ pad
                    !(P.func (evalA (P.sched M, P.func x) coins) == P.func x)) true := by
          dsimp only [bkFin]
          rw [Finset.sum_image fun k₁ _ k₂ _ heq =>
            hbk_inj (Finset.mem_univ k₁) (Finset.mem_univ k₂) heq]
          exact Finset.sum_congr rfl fun k _ => hper_bk k
      _ ≤ ∑ bk : BitString (P.wK M),
            ((BitString.uniformList (P.rLenM M)).bind fun r =>
              (BitString.uniformList (P.seedLenR M)).bind fun s =>
                (BitString.uniformList (M + 1)).bind fun pad =>
                  (BitString.uniformList B).map fun coins =>
                    let x := List.ofFn bi₀ ++ List.ofFn bk ++ r ++ s ++ pad
                    !(P.func (evalA (P.sched M, P.func x) coins) == P.func x)) true :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
  have hmul_enn :
      ∑ k ∈ Finset.range (P.rHash M + 1), ∑ u ∈ allU,
        ∑ r ∈ Finset.univ.filter (fun r : BitString (P.rLenM M) =>
            P.keyFn M idx (List.ofFn r) = u),
          ((2 : ℝ≥0∞) ^ (P.rLenM M))⁻¹ * failEvent k u r ≤
      ((2 : ℝ≥0∞) ^ (P.wI M + P.wK M)) *
        (ProbComp.eval (inversionGame P.func A (P.sched M))) false := by
    have hpos_pow : (2 : ℝ≥0∞) ^ (P.wI M + P.wK M) ≠ 0 := by positivity
    have htop_pow : (2 : ℝ≥0∞) ^ (P.wI M + P.wK M) ≠ ⊤ := by simp
    calc _ = ((2 : ℝ≥0∞) ^ (P.wI M + P.wK M)) * (((2 : ℝ≥0∞) ^ (P.wI M + P.wK M))⁻¹ * _) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hpos_pow htop_pow, one_mul]
      _ ≤ ((2 : ℝ≥0∞) ^ (P.wI M + P.wK M)) *
            (ProbComp.eval (inversionGame P.func A (P.sched M))) false :=
          mul_le_mul_of_nonneg_left hsum_enn bot_le
  have hrhs_ne_top :
      ((2 : ℝ≥0∞) ^ (P.wI M + P.wK M)) *
        (ProbComp.eval (inversionGame P.func A (P.sched M))) false ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)
  have hreal := ENNReal.toReal_mono hrhs_ne_top hmul_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, (by simp : (2 : ℝ≥0∞).toReal = 2), ← hfail_real]
    at hreal
  refine le_trans ?_ hreal
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr
    fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
    ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))]
  refine Finset.sum_le_sum fun u hu => ?_
  set Pu := Finset.univ.filter fun r : BitString (P.rLenM M) =>
    P.keyFn M idx (List.ofFn r) = u
  rcases Finset.mem_image.mp hu with ⟨r_ex, _, hr_ex⟩
  have hPu : Pu.Nonempty := ⟨r_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_ex⟩⟩
  have hcard_pos : 0 < Pu.card := hPu.card_pos
  have hfail_eq :
      (((Finset.univ.filter fun r : BitString (P.rLenM M) =>
          P.keyFn M idx (List.ofFn r) = u).card : ℝ) / (2 : ℝ) ^ (P.rLenM M)) *
        P.ilPlantedFailProb evalA M idx u k B =
      (∑ r ∈ Pu, ((2 : ℝ≥0∞) ^ (P.rLenM M))⁻¹ * failEvent k u r).toReal := by
    have hfail_enn :
        ((PMF.uniformOfFinset Pu hPu).bind fun r =>
          (BitString.uniformList (P.seedLenR M)).bind fun s =>
            (BitString.uniformList B).map fun coins =>
              let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
              !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
                ilTarget M idx u k s z)) true =
          (Pu.card : ℝ≥0∞)⁻¹ * ∑ r ∈ Pu, failEvent k u r := by
      rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
      calc ∑ r : BitString (P.rLenM M),
            (PMF.uniformOfFinset Pu hPu) r * failEvent k u r
          = ∑ r : BitString (P.rLenM M),
              if r ∈ Pu then (Pu.card : ℝ≥0∞)⁻¹ * failEvent k u r else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [PMF.uniformOfFinset_apply]
            split_ifs <;> simp
        _ = ∑ r ∈ Pu, (Pu.card : ℝ≥0∞)⁻¹ * failEvent k u r := by
            simp [Finset.sum_ite_mem]
    have hcard_ne0 : (Pu.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hplanted : P.ilPlantedFailProb evalA M idx u k B =
        ((Pu.card : ℝ)⁻¹) * (∑ r ∈ Pu, failEvent k u r).toReal := by
      unfold ILParams.ilPlantedFailProb
      dsimp only
      change (if h : Pu.Nonempty then _ else 0) = _
      rw [dite_eq_left hPu, hfail_enn, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
    have hrhs : (∑ r ∈ Pu, ((2 : ℝ≥0∞) ^ (P.rLenM M))⁻¹ * failEvent k u r).toReal =
        (((2 : ℝ) ^ (P.rLenM M))⁻¹) * (∑ r ∈ Pu, failEvent k u r).toReal := by
      rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
        (by simp : (2 : ℝ≥0∞).toReal = 2)]
    rw [hplanted, hrhs]
    have hPu_eq : (Finset.univ.filter fun r : BitString (P.rLenM M) =>
        P.keyFn M idx (List.ofFn r) = u).card = Pu.card := rfl
    rw [hPu_eq]
    field_simp [hcard_ne0]
  rw [hfail_eq]

/-! ### Section 3: Conditional Law of Accepted Trials -/

lemma ilTrial_apply_some_support {M idx k B : ℕ} {u r' : List Bool} (hk : k ≤ P.rHash M)
    (h : ((BitString.uniformList (P.trialWidth M B)).map (P.ilTrial evalA M idx u k))
      (some r') ≠ 0) :
    r'.length = P.rLenM M ∧ P.keyFn M idx r' = u := by
  by_contra hnot
  apply h
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro trial
  by_cases htrial : trial ∈ (BitString.uniformList (P.trialWidth M B)).support
  · have hlen := BitString.length_of_mem_support_uniformList htrial
    have hneq : some r' ≠ P.ilTrial evalA M idx u k trial := by
      intro heq
      obtain ⟨_, _, hrlen, hkey, _⟩ := ilTrial_eq_some_spec P hk hlen heq.symm
      exact hnot ⟨hrlen, hkey⟩
    simp [hneq]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr htrial]

lemma ilTrial_apply_some_le {M idx k B : ℕ} {u : List Bool} (hk : k ≤ P.rHash M)
    (r : BitString (P.rLenM M)) :
    ((BitString.uniformList (P.trialWidth M B)).map
      (P.ilTrial evalA M idx u k)) (some (List.ofFn r)) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [ilTrial_uniform_eq P hk, PMF.bind_apply]
  have hub : ∀ s,
      (BitString.uniformList (P.seedLenR M) s) *
        ((BitString.uniformList k).bind fun z =>
          (BitString.uniformList B).map fun coins =>
            P.extractR M idx u k s z (evalA (P.sched M, ilTarget M idx u k s z) coins))
          (some (List.ofFn r)) ≤
      (BitString.uniformList (P.seedLenR M) s) * ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    intro s
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    let z₀ : List Bool := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
    rw [PMF.bind_apply]
    have hinner : ∀ z,
        (BitString.uniformList k z) *
          ((BitString.uniformList B).map fun coins =>
            P.extractR M idx u k s z (evalA (P.sched M, ilTarget M idx u k s z) coins))
            (some (List.ofFn r)) ≤
        if z = z₀ then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0 := by
      intro z
      by_cases hz : z = z₀
      · subst hz
        rw [ite_eq_left rfl]
        have hle1 : ((BitString.uniformList B).map fun coins =>
            P.extractR M idx u k s z₀ (evalA (P.sched M, ilTarget M idx u k s z₀) coins))
              (some (List.ofFn r)) ≤ 1 := PMF.coe_le_one _ _
        have hunif_le : BitString.uniformList k z₀ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
          rw [BitString.uniformList, PMF.map_apply]
          by_cases hlen : z₀.length = k
          · rw [tsum_eq_single (BitString.ofList k z₀)]
            · simp [PMF.uniformOfFintype_apply, BitString.ofFn_ofList hlen]
            · intro b hb
              have hneq : z₀ ≠ List.ofFn b := fun h => hb (by rw [h, BitString.ofList_ofFn])
              simp [hneq]
          · rw [tsum_eq_zero_iff.mpr fun b => by
              have hneq : z₀ ≠ List.ofFn b := fun h => hlen (by rw [h, List.length_ofFn])
              simp [hneq]]
            exact bot_le
        calc _ ≤ BitString.uniformList k z₀ * 1 := mul_le_mul_of_nonneg_left hle1 bot_le
          _ = BitString.uniformList k z₀ := mul_one _
          _ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := hunif_le
      · rw [ite_eq_right hz]
        have hzero : ((BitString.uniformList B).map fun coins =>
            P.extractR M idx u k s z (evalA (P.sched M, ilTarget M idx u k s z) coins))
              (some (List.ofFn r)) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro coins
          have hneq : some (List.ofFn r) ≠
              P.extractR M idx u k s z (evalA (P.sched M, ilTarget M idx u k s z) coins) := by
            intro heq
            obtain ⟨hfunc, hr_eq⟩ := P.extractR_eq_some_iff.mp heq.symm
            obtain ⟨_, _, _, _, _, _, hhash⟩ := P.func_eq_target_iff hfunc
            rw [← hr_eq] at hhash
            exact hz hhash.symm
          simp [hneq]
        simp [hzero]
    calc ∑' z, _ ≤ ∑' z, (if z = z₀ then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0) := tsum_le_tsum hinner
      _ = ((2 : ℝ≥0∞) ^ k)⁻¹ := by simp
  calc ∑' s, _ ≤ ∑' s, (BitString.uniformList (P.seedLenR M) s) * ((2 : ℝ≥0∞) ^ k)⁻¹ :=
        tsum_le_tsum hub
    _ = (∑' s, BitString.uniformList (P.seedLenR M) s) * ((2 : ℝ≥0∞) ^ k)⁻¹ :=
        ENNReal.tsum_mul_right
    _ = ((2 : ℝ≥0∞) ^ k)⁻¹ := by rw [(BitString.uniformList (P.seedLenR M)).tsum_coe, one_mul]

/-- Per-preimage planted failure probability `err(idx, u, k, r)` over `(s, coins)`. -/
@[expose] noncomputable def ILParams.ilRFailProb
    (P : ILParams) (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (M idx : ℕ) (u : List Bool) (k B : ℕ) (r : BitString (P.rLenM M)) : ℝ :=
  (((BitString.uniformList (P.seedLenR M)).bind fun s =>
    (BitString.uniformList B).map fun coins =>
      let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
      !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
        ilTarget M idx u k s z)) true).toReal

lemma avg_rFailProb_eq_ilPlantedFailProb {M idx k B : ℕ} {u : List Bool}
    (hPu : (Finset.univ.filter fun r : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r) = u).Nonempty) :
    let Pu := Finset.univ.filter fun r : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r) = u
    ∑ r ∈ Pu, P.ilRFailProb evalA M idx u k B r =
      (Pu.card : ℝ) * P.ilPlantedFailProb evalA M idx u k B := by
  intro Pu
  let failEvent : BitString (P.rLenM M) → ℝ≥0∞ := fun r =>
    ((BitString.uniformList (P.seedLenR M)).bind fun s =>
      (BitString.uniformList B).map fun coins =>
        let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
        !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
          ilTarget M idx u k s z)) true
  have hfail_enn :
      ((PMF.uniformOfFinset Pu hPu).bind fun r =>
        (BitString.uniformList (P.seedLenR M)).bind fun s =>
          (BitString.uniformList B).map fun coins =>
            let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
            !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
              ilTarget M idx u k s z)) true =
        (Pu.card : ℝ≥0∞)⁻¹ * ∑ r ∈ Pu, failEvent r := by
    rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    calc ∑ r : BitString (P.rLenM M), (PMF.uniformOfFinset Pu hPu) r * failEvent r
        = ∑ r : BitString (P.rLenM M),
            if r ∈ Pu then (Pu.card : ℝ≥0∞)⁻¹ * failEvent r else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [PMF.uniformOfFinset_apply]
          split_ifs <;> simp
      _ = ∑ r ∈ Pu, (Pu.card : ℝ≥0∞)⁻¹ * failEvent r := by
          simp [Finset.sum_ite_mem]
  have hplanted : P.ilPlantedFailProb evalA M idx u k B =
      ((Pu.card : ℝ)⁻¹) * ∑ r ∈ Pu, P.ilRFailProb evalA M idx u k B r := by
    unfold ILParams.ilPlantedFailProb ILParams.ilRFailProb
    dsimp only
    change (if h : Pu.Nonempty then _ else 0) = _
    rw [dite_eq_left hPu, hfail_enn, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have hcard_ne0 : (Pu.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPu.card_pos.ne'
  rw [hplanted]
  field_simp [hcard_ne0]

lemma ilTrial_apply_some_ge {M idx k B : ℕ} {u : List Bool} (hk : k ≤ P.rHash M)
    {r : BitString (P.rLenM M)} (_hr : P.keyFn M idx (List.ofFn r) = u) :
    let Pu := Finset.univ.filter fun r' : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r') = u
    1 / (2 : ℝ) ^ k - (((BitString.uniformList (P.trialWidth M B)).map
        (P.ilTrial evalA M idx u k)) (some (List.ofFn r))).toReal ≤
      ((Pu.erase r).card : ℝ) / ((2 : ℝ) ^ k) ^ 2 +
        P.ilRFailProb evalA M idx u k B r / (2 : ℝ) ^ k := by
  intro Pu
  let collPred : List Bool → Bool := fun seed =>
    decide (∃ r' ∈ Pu, r' ≠ r ∧
      wordAffineHash k seed (List.ofFn r') = wordAffineHash k seed (List.ofFn r))
  have hseed_le : k * P.rLenM M + k ≤ P.seedLenR M := by
    unfold ILParams.seedLenR
    exact Nat.add_le_add (Nat.mul_le_mul_right (P.rLenM M) hk) hk
  have hcoll_take :
      (((BitString.uniformList (P.seedLenR M)).map fun s =>
        collPred (s.take (k * P.rLenM M + k))) true).toReal ≤
      ((Pu.erase r).card : ℝ) / (2 : ℝ) ^ k := by
    have hmap : (BitString.uniformList (P.seedLenR M)).map
        (fun s => collPred (s.take (k * P.rLenM M + k))) =
        (BitString.uniformList (k * P.rLenM M + k)).map collPred := by
      rw [show (fun s : List Bool => collPred (s.take (k * P.rLenM M + k))) =
          collPred ∘ (fun s => s.take (k * P.rLenM M + k)) from rfl, ← PMF.map_comp,
        BitString.uniformList_take hseed_le]
    rw [hmap]
    exact wordAffineHash_collision_prob_le k (P.rLenM M) Pu r
  have hper_s : ∀ s : List Bool,
      s ∈ (BitString.uniformList (P.seedLenR M)).support →
      let z₀ := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
      ((2 : ℝ≥0∞) ^ k)⁻¹ ≤
        ((BitString.uniformList k).bind fun z =>
          (BitString.uniformList B).map fun coins =>
            P.extractR M idx u k s z (evalA (P.sched M, ilTarget M idx u k s z) coins))
            (some (List.ofFn r)) +
        ((2 : ℝ≥0∞) ^ k)⁻¹ * (if collPred (s.take (k * P.rLenM M + k)) = true then 1 else 0) +
        ((2 : ℝ≥0∞) ^ k)⁻¹ *
          ((BitString.uniformList B).map fun coins =>
            !(P.func (evalA (P.sched M, ilTarget M idx u k s z₀) coins) ==
              ilTarget M idx u k s z₀)) true := by
    intro s _ z₀
    have hz₀_len : z₀.length = k := length_wordAffineHash _ _ _
    have huz₀ : BitString.uniformList k z₀ = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
      rw [BitString.uniformList, PMF.map_apply, tsum_eq_single (BitString.ofList k z₀)]
      · simp [PMF.uniformOfFintype_apply, BitString.ofFn_ofList hz₀_len]
      · intro b hb
        have hneq : z₀ ≠ List.ofFn b := fun h => hb (by rw [h, BitString.ofList_ofFn])
        simp [hneq]
    have hbind_ge : ((2 : ℝ≥0∞) ^ k)⁻¹ *
        ((BitString.uniformList B).map fun coins =>
          P.extractR M idx u k s z₀ (evalA (P.sched M, ilTarget M idx u k s z₀) coins))
          (some (List.ofFn r)) ≤
        ((BitString.uniformList k).bind fun z =>
          (BitString.uniformList B).map fun coins =>
            P.extractR M idx u k s z (evalA (P.sched M, ilTarget M idx u k s z) coins))
          (some (List.ofFn r)) := by
      rw [PMF.bind_apply, ← huz₀]
      exact le_tsum (f := fun z => BitString.uniformList k z *
        ((BitString.uniformList B).map fun coins =>
          P.extractR M idx u k s z (evalA (P.sched M, ilTarget M idx u k s z) coins))
          (some (List.ofFn r))) z₀
    have h1_le : (1 : ℝ≥0∞) ≤
        ((BitString.uniformList B).map fun coins =>
          P.extractR M idx u k s z₀ (evalA (P.sched M, ilTarget M idx u k s z₀) coins))
          (some (List.ofFn r)) +
        (if collPred (s.take (k * P.rLenM M + k)) = true then 1 else 0) +
        ((BitString.uniformList B).map fun coins =>
          !(P.func (evalA (P.sched M, ilTarget M idx u k s z₀) coins) ==
            ilTarget M idx u k s z₀)) true := by
      by_cases hc : collPred (s.take (k * P.rLenM M + k)) = true
      · simp only [hc, ↓reduceIte]
        calc (1 : ℝ≥0∞) ≤ _ + 1 := le_add_self
          _ ≤ _ + 1 + _ := le_self_add
      · have hc' : collPred (s.take (k * P.rLenM M + k)) = false := Bool.eq_false_iff.mpr hc
        simp only [hc', Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [← (BitString.uniformList B).tsum_coe, PMF.map_apply, PMF.map_apply, ← tsum_add]
        refine tsum_le_tsum fun coins => ?_
        let cand := evalA (P.sched M, ilTarget M idx u k s z₀) coins
        by_cases hhit : P.func cand = ilTarget M idx u k s z₀
        · have hdec_spec := P.func_eq_target_iff hhit
          let r'' := P.decodeR M cand
          have hr''_len : r''.length = P.rLenM M := hdec_spec.2.2.2.1
          have hr''_key : P.keyFn M idx r'' = u := hdec_spec.2.2.2.2.1
          have hr''_hash : wordAffineHash k (s.take (k * P.rLenM M + k)) r'' = z₀ := by
            simpa [hdec_spec.2.2.2.2.2.1] using hdec_spec.2.2.2.2.2.2
          let r' : BitString (P.rLenM M) := BitString.ofList (P.rLenM M) r''
          have hr'_list : List.ofFn r' = r'' := BitString.ofFn_ofList hr''_len
          have hr'_Pu : r' ∈ Pu :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hr'_list]; exact hr''_key⟩
          have hr'_eq : r' = r := by
            by_contra hne
            have hcol : collPred (s.take (k * P.rLenM M + k)) = true :=
              decide_eq_true ⟨r', hr'_Pu, hne, by rw [hr'_list]; exact hr''_hash⟩
            rw [hcol] at hc'
            exact Bool.false_ne_true hc'.symm
          have hextr : P.extractR M idx u k s z₀ cand = some (List.ofFn r) :=
            P.extractR_eq_some_iff.mpr ⟨hhit, by rw [← hr'_eq, hr'_list]⟩
          simp [cand, hextr]
        · have hbool : (P.func cand == ilTarget M idx u k s z₀) = false := beq_false_of_ne hhit
          simp [cand, hbool]
    have hmul1 : ((2 : ℝ≥0∞) ^ k)⁻¹ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ *
        (((BitString.uniformList B).map fun coins =>
          P.extractR M idx u k s z₀ (evalA (P.sched M, ilTarget M idx u k s z₀) coins))
          (some (List.ofFn r)) +
        (if collPred (s.take (k * P.rLenM M + k)) = true then 1 else 0) +
        ((BitString.uniformList B).map fun coins =>
          !(P.func (evalA (P.sched M, ilTarget M idx u k s z₀) coins) ==
            ilTarget M idx u k s z₀)) true) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le bot_le
    rw [mul_add, mul_add] at hmul1
    exact hmul1.trans (add_le_add (add_le_add hbind_ge le_rfl) le_rfl)
  have henn :
      ((2 : ℝ≥0∞) ^ k)⁻¹ ≤
        ((BitString.uniformList (P.trialWidth M B)).map (P.ilTrial evalA M idx u k))
          (some (List.ofFn r)) +
        ((2 : ℝ≥0∞) ^ k)⁻¹ *
          ((BitString.uniformList (P.seedLenR M)).map fun s =>
            collPred (s.take (k * P.rLenM M + k))) true +
        ((2 : ℝ≥0∞) ^ k)⁻¹ *
          ((BitString.uniformList (P.seedLenR M)).bind fun s =>
            (BitString.uniformList B).map fun coins =>
              let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
              !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
                ilTarget M idx u k s z)) true := by
    have hL : ((2 : ℝ≥0∞) ^ k)⁻¹ =
        ∑' s, BitString.uniformList (P.seedLenR M) s * ((2 : ℝ≥0∞) ^ k)⁻¹ := by
      rw [ENNReal.tsum_mul_right, (BitString.uniformList (P.seedLenR M)).tsum_coe, one_mul]
    have hR1 : ((2 : ℝ≥0∞) ^ k)⁻¹ *
        ((BitString.uniformList (P.seedLenR M)).map fun s =>
          collPred (s.take (k * P.rLenM M + k))) true =
        ∑' s, BitString.uniformList (P.seedLenR M) s *
          (((2 : ℝ≥0∞) ^ k)⁻¹ * (if collPred (s.take (k * P.rLenM M + k)) =
            true then 1 else 0)) := by
      rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun s => ?_
      by_cases hc : collPred (s.take (k * P.rLenM M + k)) = true <;> simp [hc, mul_comm]
    have hR2 : ((2 : ℝ≥0∞) ^ k)⁻¹ *
        ((BitString.uniformList (P.seedLenR M)).bind fun s =>
          (BitString.uniformList B).map fun coins =>
            let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
            !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
              ilTarget M idx u k s z)) true =
        ∑' s, BitString.uniformList (P.seedLenR M) s *
          (((2 : ℝ≥0∞) ^ k)⁻¹ *
            ((BitString.uniformList B).map fun coins =>
              let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
              !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
                ilTarget M idx u k s z)) true) := by
      rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun s => by ring
    rw [ilTrial_uniform_eq P hk, PMF.bind_apply, hR1, hR2, ← tsum_add, ← tsum_add]
    conv_lhs => rw [hL]
    refine tsum_le_tsum fun s => ?_
    by_cases hs : s ∈ (BitString.uniformList (P.seedLenR M)).support
    · have hps := hper_s s hs
      have hmul := mul_le_mul_of_nonneg_left hps
        (bot_le (a := BitString.uniformList (P.seedLenR M) s))
      refine hmul.trans_eq ?_
      rw [mul_add, mul_add]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hs]
  have hrhs_ne_top :
      ((BitString.uniformList (P.trialWidth M B)).map (P.ilTrial evalA M idx u k))
          (some (List.ofFn r)) +
        ((2 : ℝ≥0∞) ^ k)⁻¹ *
          ((BitString.uniformList (P.seedLenR M)).map fun s =>
            collPred (s.take (k * P.rLenM M + k))) true +
        ((2 : ℝ≥0∞) ^ k)⁻¹ *
          ((BitString.uniformList (P.seedLenR M)).bind fun s =>
            (BitString.uniformList B).map fun coins =>
              let z := wordAffineHash k (s.take (k * P.rLenM M + k)) (List.ofFn r)
              !(P.func (evalA (P.sched M, ilTarget M idx u k s z) coins) ==
                ilTarget M idx u k s z)) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)⟩,
      ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)⟩
  have hreal := ENNReal.toReal_mono hrhs_ne_top henn
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)⟩)
      (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_add (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    (by simp : (2 : ℝ≥0∞).toReal = 2)] at hreal
  change _ ≤ _ + ((2 : ℝ) ^ k)⁻¹ * _ + ((2 : ℝ) ^ k)⁻¹ * P.ilRFailProb evalA M idx u k B r
    at hreal
  have h1 : (((2 : ℝ) ^ k)⁻¹ *
      (((BitString.uniformList (P.seedLenR M)).map fun s =>
        collPred (s.take (k * P.rLenM M + k))) true).toReal) ≤
      ((Pu.erase r).card : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by
    calc ((2 : ℝ) ^ k)⁻¹ * _ ≤ ((2 : ℝ) ^ k)⁻¹ * (((Pu.erase r).card : ℝ) / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hcoll_take (by positivity)
      _ = ((Pu.erase r).card : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by ring
  have h2 : ((2 : ℝ) ^ k)⁻¹ * P.ilRFailProb evalA M idx u k B r =
      P.ilRFailProb evalA M idx u k B r / (2 : ℝ) ^ k := by ring
  have h3 : 1 / (2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := one_div _
  linarith

lemma ilAcceptProb_eq_sum_Pu {M idx k B : ℕ} {u : List Bool} (hk : k ≤ P.rHash M) :
    let Pu := Finset.univ.filter fun r : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r) = u
    P.ilAcceptProb evalA M idx u k B =
      ∑ r ∈ Pu, (((BitString.uniformList (P.trialWidth M B)).map
        (P.ilTrial evalA M idx u k)) (some (List.ofFn r))).toReal := by
  intro Pu
  unfold ILParams.ilAcceptProb
  let q : PMF (Option (List Bool)) :=
    (BitString.uniformList (P.trialWidth M B)).map (P.ilTrial evalA M idx u k)
  have hmap_isSome : ((BitString.uniformList (P.trialWidth M B)).map fun trial =>
      (P.ilTrial evalA M idx u k trial).isSome) true = ∑' x : List Bool, q (some x) := by
    have hq_map : (BitString.uniformList (P.trialWidth M B)).map
        (fun trial => (P.ilTrial evalA M idx u k trial).isSome) =
        q.map Option.isSome := by
      rw [PMF.map_comp]; rfl
    rw [hq_map, PMF.map_apply, Probability.tsum_option_eq]
    simp
  have hsub :
      (∑ r ∈ Pu, q (some (List.ofFn r))) = ∑' x : List Bool, q (some x) := by
    have hsupp : Function.support (fun x : List Bool => q (some x)) ⊆
        (Pu.image fun r : BitString (P.rLenM M) => List.ofFn r : Finset (List Bool)) := by
      intro x hx
      obtain ⟨hxlen, hkey⟩ := ilTrial_apply_some_support P hk (Function.mem_support.mp hx)
      refine Finset.mem_image.mpr ⟨BitString.ofList (P.rLenM M) x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, BitString.ofFn_ofList hxlen⟩
      rw [BitString.ofFn_ofList hxlen]; exact hkey
    rw [tsum_eq_sum (fun x hx => Function.notMem_support.mp fun hmem => hx (hsupp hmem)),
      Finset.sum_image (fun r₁ _ r₂ _ h => List.ofFn_inj.mp h)]
  rw [hmap_isSome, ← hsub, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]

lemma ilAcceptProb_le {M idx k B : ℕ} {u : List Bool} (hk : k ≤ P.rHash M) :
    let Pu := Finset.univ.filter fun r : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r) = u
    P.ilAcceptProb evalA M idx u k B ≤ (Pu.card : ℝ) / (2 : ℝ) ^ k := by
  intro Pu
  rw [ilAcceptProb_eq_sum_Pu P hk]
  calc ∑ r ∈ Pu, (((BitString.uniformList (P.trialWidth M B)).map
        (P.ilTrial evalA M idx u k)) (some (List.ofFn r))).toReal
      ≤ ∑ _r ∈ Pu, (1 / (2 : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun r _ => ?_
        calc (((BitString.uniformList (P.trialWidth M B)).map
                (P.ilTrial evalA M idx u k)) (some (List.ofFn r))).toReal
            ≤ (((2 : ℝ≥0∞) ^ k)⁻¹).toReal :=
              ENNReal.toReal_mono (by simp) (ilTrial_apply_some_le P hk r)
          _ = 1 / (2 : ℝ) ^ k := by simp [ENNReal.toReal_inv, ENNReal.toReal_pow, one_div]
    _ = (Pu.card : ℝ) / (2 : ℝ) ^ k := by simp [div_eq_mul_inv]

lemma ilAcceptProb_ge {M idx k B : ℕ} {u : List Bool} (hk : k ≤ P.rHash M) :
    let Pu := Finset.univ.filter fun r : BitString (P.rLenM M) =>
      P.keyFn M idx (List.ofFn r) = u
    ((Pu.card : ℝ) / (2 : ℝ) ^ k) *
        (1 - (Pu.card : ℝ) / (2 : ℝ) ^ k - P.ilPlantedFailProb evalA M idx u k B) ≤
      P.ilAcceptProb evalA M idx u k B := by
  intro Pu
  by_cases hPu : Pu.Nonempty
  · have hsum_diff :
        (Pu.card : ℝ) / (2 : ℝ) ^ k - P.ilAcceptProb evalA M idx u k B ≤
          ((Pu.card : ℝ) ^ 2) / ((2 : ℝ) ^ k) ^ 2 +
            ((Pu.card : ℝ) * P.ilPlantedFailProb evalA M idx u k B) / (2 : ℝ) ^ k := by
      have hconst : (Pu.card : ℝ) / (2 : ℝ) ^ k = ∑ _r ∈ Pu, (1 / (2 : ℝ) ^ k) := by
        simp [div_eq_mul_inv]
      rw [hconst, ilAcceptProb_eq_sum_Pu P hk, ← Finset.sum_sub_distrib]
      calc ∑ r ∈ Pu, (1 / (2 : ℝ) ^ k - (((BitString.uniformList (P.trialWidth M B)).map
              (P.ilTrial evalA M idx u k)) (some (List.ofFn r))).toReal)
          ≤ ∑ r ∈ Pu, (((Pu.erase r).card : ℝ) / ((2 : ℝ) ^ k) ^ 2 +
              P.ilRFailProb evalA M idx u k B r / (2 : ℝ) ^ k) :=
            Finset.sum_le_sum fun r hr => ilTrial_apply_some_ge P hk (Finset.mem_filter.mp hr).2
        _ = (∑ r ∈ Pu, ((Pu.erase r).card : ℝ) / ((2 : ℝ) ^ k) ^ 2) +
              (∑ r ∈ Pu, P.ilRFailProb evalA M idx u k B r) / (2 : ℝ) ^ k := by
            rw [Finset.sum_add_distrib, Finset.sum_div]
        _ ≤ (∑ _r ∈ Pu, (Pu.card : ℝ) / ((2 : ℝ) ^ k) ^ 2) +
              ((Pu.card : ℝ) * P.ilPlantedFailProb evalA M idx u k B) / (2 : ℝ) ^ k := by
            rw [avg_rFailProb_eq_ilPlantedFailProb P hPu]
            refine add_le_add (Finset.sum_le_sum fun r _ => ?_) le_rfl
            exact div_le_div_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (Finset.erase_subset r Pu)) (by positivity)
        _ = ((Pu.card : ℝ) ^ 2) / ((2 : ℝ) ^ k) ^ 2 +
              ((Pu.card : ℝ) * P.ilPlantedFailProb evalA M idx u k B) / (2 : ℝ) ^ k := by
            simp [Finset.sum_const, nsmul_eq_mul, sq, mul_div_assoc']
    have hexp :
        ((Pu.card : ℝ) / (2 : ℝ) ^ k) *
          (1 - (Pu.card : ℝ) / (2 : ℝ) ^ k - P.ilPlantedFailProb evalA M idx u k B) =
        (Pu.card : ℝ) / (2 : ℝ) ^ k -
          (((Pu.card : ℝ) ^ 2) / ((2 : ℝ) ^ k) ^ 2 +
            ((Pu.card : ℝ) * P.ilPlantedFailProb evalA M idx u k B) / (2 : ℝ) ^ k) := by
      ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hPu
    simp [hPu, ILParams.ilAcceptProb]

end InversionAnalysis

end Papers.arxiv_2409_12744

