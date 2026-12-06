module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Künnemann, Marco Patrignani, Ethan
   Cecchetti, "Computationally Bounded Robust Compilation and Universally Composable Security",
   arXiv:2401.15041v1, https://arxiv.org/abs/2401.15041, DOI:
   https://doi.org/10.1109/CSF61375.2024.00024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15041.UCConnection
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Concrete Interactive Protocol Witnesses and Separation Results

Provides a non-degenerate, intended-domain interactive protocol model inhabiting the full
`UCRCSemantics` interface together with all four paper axioms (`ax:uc-rc`, `ax:canon-env`,
`ax:nonprob-complete`, `ax:final-bit`), the perfect and statistical completeness variants, and
the canonical-environment halting property `CanonEnvHalts`.

Mirroring the single-bit commitment example in Sections 1 and 3.2 (`main.tex:326-332`,
`main.tex:582-587`), the model separates:

* Computational UC security (`CompUC`) from Perfect UC security (`PerfUC`) and Statistical UC
  security (`StatUC`), via a target protocol whose leakage bias against polynomial-time attackers
  is `2^-(n+2)` (negligible yet nonzero) while an unbounded attacker achieves constant bias `1/4`.
* Strict separation of `CRHC` (and `PRHP CH`) from `RHC` (`protoCompiler_crhc_and_not_rhc`).
* Non-symmetric behavioral refinement `PRHC (· ⊆ ·)` from equality `PRHC Eq` (`main.tex:992-994`).
* Counterexample (`ceBridge_traceBitWeight_ne_execT`,
  `ceBridge_compUC_statUC_and_unrestricted_fail`) showing why `compInd`, `compHyperOf`, and
  `statInd` must restrict to non-probabilistic environments under `Axiom 2` (`main.tex:711-716`)
  and subset-restriction `traceBitWeight`: without `nonProbEnvs`, `CompUC` and `StatUC` hold
  while unrestricted `CRHC` and Lemma 2 fail.
-/

public section

namespace Papers.arxiv_2401_15041

open Cslib.Crypto
open scoped ENNReal NNReal

/-- Actions in the concrete two-step interactive protocol model: an environment query, a
probabilistic protocol/attacker response, and the environment's final decision bit. -/
inductive ProtoAct : Type where
  /-- Environment sends a query bit `q`. -/
  | query (q : Bool)
  /-- Protocol/attacker responds with a bit `r`. -/
  | resp (r : Bool)
  /-- Environment halts and outputs final bit `b`. -/
  | out (b : Bool)
  deriving DecidableEq

/-- Final-bit extraction `β` for `ProtoAct` traces: extracts `some b` on well-formed 3-action
traces `[query q, resp r, out b]`, and `none` otherwise. -/
def protoFinalBit : List ProtoAct → Option Bool
  | [ProtoAct.query _, ProtoAct.resp _, ProtoAct.out b] => some b
  | _ => none

/-- Deterministic interactive environment strategy: chooses an initial query bit and
deterministically computes the final output bit from the protocol response. -/
@[ext]
structure DetEnv : Type where
  /-- Query bit sent to the system. -/
  input : Bool
  /-- Deterministic decision rule mapping response bit to final output bit. -/
  decide : Bool → Bool

/-- Equivalence between `DetEnv` and `Bool × (Bool → Bool)` witnessing finiteness (8 strategies). -/
def detEnvEquiv : DetEnv ≃ Bool × (Bool → Bool) where
  toFun d := (d.input, d.decide)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration instance on `DetEnv` (`8` deterministic strategies). -/
local instance instFintypeDetEnv : Fintype DetEnv :=
  Fintype.ofEquiv (Bool × (Bool → Bool)) detEnvEquiv.symm

/-- General (possibly probabilistic and possibly super-polynomial) interactive environment: a
probability distribution over deterministic strategies together with a PPT flag. -/
@[ext]
structure ProtoEnv : Type where
  /-- Distribution over deterministic strategies. -/
  dist : PMF DetEnv
  /-- Whether this environment runs in probabilistic polynomial time. -/
  ppt : Bool

/-- Embed a deterministic strategy as a point-mass environment. -/
noncomputable def ProtoEnv.ofDet (d : DetEnv) (ppt : Bool) : ProtoEnv :=
  ⟨PMF.pure d, ppt⟩

/-- Source functionalities in the concrete witness model. -/
inductive SrcProto : Type where
  /-- Ideal hiding commitment functionality (zero bias on every query). -/
  | ideal
  /-- Leaky functionality with constant `1/4` bias on `query true`. -/
  | leaky
  deriving DecidableEq

/-- Source contexts (simulators): polynomial-time vs. computationally unbounded. -/
inductive SrcSim : Type where
  /-- Polynomial-time simulator. -/
  | poly
  /-- Unbounded simulator. -/
  | unbounded
  deriving DecidableEq

/-- Target protocols in the concrete witness model. -/
inductive TrgProto : Type where
  /-- Computationally hiding commitment protocol: `2^-(n+2)` bias against PPT attackers, broken
  with `1/4` bias by unbounded attackers. -/
  | compCommit
  /-- Leaky target protocol matching `SrcProto.leaky`. -/
  | leakyProto
  deriving DecidableEq

/-- Target contexts (attackers): polynomial-time vs. computationally unbounded. -/
inductive TrgAdv : Type where
  /-- Polynomial-time attacker. -/
  | poly
  /-- Computationally unbounded attacker. -/
  | unbounded
  deriving DecidableEq

private noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ cond b (p : ℝ≥0∞) (1 - (p : ℝ≥0∞)), by
    have hsum : HasSum (fun b : Bool ↦ cond b (p : ℝ≥0∞) (1 - (p : ℝ≥0∞)))
        (∑ b : Bool, cond b (p : ℝ≥0∞) (1 - (p : ℝ≥0∞))) := hasSum_fintype _
    rw [Fintype.sum_bool] at hsum
    simpa [add_tsub_cancel_of_le (show (p : ℝ≥0∞) ≤ 1 by exact_mod_cast hp)] using hsum⟩

private lemma coinPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    coinPMF p hp b = cond b (p : ℝ≥0∞) (1 - (p : ℝ≥0∞)) :=
  rfl

private lemma half_le_one : (2⁻¹ : ℝ≥0) ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  norm_num

private lemma three_quarters_le_one : ((3 : ℝ≥0) / 4) ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

private lemma compBias_le_one (n : ℕ) : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) ^ (n + 2) ≤ 1 := by
  have hpow : (2⁻¹ : ℝ≥0) ^ (n + 2) ≤ (2⁻¹ : ℝ≥0) ^ 2 :=
    pow_le_pow_of_le_one zero_le half_le_one (by omega)
  have hsq : (2⁻¹ : ℝ≥0) ^ 2 ≤ (2⁻¹ : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have hle : (2⁻¹ : ℝ≥0) ^ (n + 2) ≤ 2⁻¹ := hpow.trans hsq
  calc (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) ^ (n + 2)
      ≤ 2⁻¹ + 2⁻¹ := add_le_add_right hle _
    _ = 1 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num

/-- Response distribution of source whole program `(S, F)` at parameter `n` on query `q`. -/
noncomputable def srcResp (_S : SrcSim) (F : SrcProto) (_n : ℕ) (q : Bool) : PMF Bool :=
  match F, q with
  | .ideal, _ => coinPMF 2⁻¹ half_le_one
  | .leaky, true => coinPMF (3 / 4) three_quarters_le_one
  | .leaky, false => coinPMF 2⁻¹ half_le_one

/-- Response distribution of target whole program `(A, π)` at parameter `n` on query `q`. -/
noncomputable def trgResp (A : TrgAdv) (π : TrgProto) (n : ℕ) (q : Bool) : PMF Bool :=
  match A, π, q with
  | .poly, .compCommit, true => coinPMF (2⁻¹ + 2⁻¹ ^ (n + 2)) (compBias_le_one n)
  | .poly, .compCommit, false => coinPMF 2⁻¹ half_le_one
  | .unbounded, .compCommit, true => coinPMF (3 / 4) three_quarters_le_one
  | .unbounded, .compCommit, false => coinPMF 2⁻¹ half_le_one
  | _, .leakyProto, true => coinPMF (3 / 4) three_quarters_le_one
  | _, .leakyProto, false => coinPMF 2⁻¹ half_le_one

/-- Trace execution of a responder `resp` with deterministic strategy `d`. -/
noncomputable def execTraceDet (resp : ℕ → Bool → PMF Bool) (n : ℕ) (d : DetEnv) :
    PMF (List ProtoAct) :=
  (resp n d.input).map fun r ↦ [ProtoAct.query d.input, ProtoAct.resp r, ProtoAct.out (d.decide r)]

/-- Final-bit execution of a responder `resp` with deterministic strategy `d`. -/
noncomputable def execOutDet (resp : ℕ → Bool → PMF Bool) (n : ℕ) (d : DetEnv) :
    Cslib.Crypto.Game :=
  (resp n d.input).map d.decide

/-- Trace execution `ExecT_n(Z, ·)` for a general (possibly probabilistic) environment `Z`. -/
noncomputable def execTraceProto (resp : ℕ → Bool → PMF Bool) (n : ℕ) (Z : ProtoEnv) :
    PMF (List ProtoAct) :=
  Z.dist.bind (execTraceDet resp n)

/-- Final-bit execution `Exec_n(Z, ·)` for a general (possibly probabilistic) environment `Z`. -/
noncomputable def execOutProto (resp : ℕ → Bool → PMF Bool) (n : ℕ) (Z : ProtoEnv) :
    Cslib.Crypto.Game :=
  Z.dist.bind (execOutDet resp n)

/-- Canonical deterministic environment `z(m)` for a parameterized trace `m`. -/
noncomputable def protoCanonEnv (m : ParamTrace ProtoAct) : ProtoEnv :=
  match m.actions with
  | [ProtoAct.query q, ProtoAct.resp r, ProtoAct.out b] =>
      ProtoEnv.ofDet ⟨q, fun r' ↦ if r' = r then b else !b⟩ true
  | _ => ProtoEnv.ofDet ⟨false, fun _ ↦ false⟩ true

private theorem execTraceDet_apply_triple (resp : ℕ → Bool → PMF Bool) (n : ℕ) (d : DetEnv)
    (q r b : Bool) :
    execTraceDet resp n d [ProtoAct.query q, ProtoAct.resp r, ProtoAct.out b] =
      if d.input = q ∧ d.decide r = b then resp n q r else 0 := by
  rw [execTraceDet, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hq : d.input = q
  · subst hq
    by_cases hd : d.decide r = b
    · cases r <;> simp [hd]
    · cases r <;> simp [hd, Ne.symm hd]
  · simp [hq, Ne.symm hq]

private theorem execTraceDet_apply_eq_zero_of_none (resp : ℕ → Bool → PMF Bool) (n : ℕ)
    (d : DetEnv) {μ : List ProtoAct} (hnone : protoFinalBit μ = none) :
    execTraceDet resp n d μ = 0 := by
  rw [execTraceDet, PMF.map_apply, tsum_eq_zero_iff]
  intro r
  split_ifs with h
  · exfalso
    rw [h] at hnone
    simp [protoFinalBit] at hnone
  · rfl

private lemma protoFinalBit_eq_some_iff {μ : List ProtoAct} {b : Bool} :
    protoFinalBit μ = some b ↔ ∃ q r, μ = [ProtoAct.query q, ProtoAct.resp r, ProtoAct.out b] := by
  constructor
  · intro hfb
    match μ, hfb with
    | [ProtoAct.query q, ProtoAct.resp r, ProtoAct.out b'], hfb =>
      simp only [protoFinalBit, Option.some.injEq] at hfb
      exact ⟨q, r, by rw [hfb]⟩
  · rintro ⟨q, r, rfl⟩
    rfl

private theorem execOutDet_apply_eq_tsum (resp : ℕ → Bool → PMF Bool) (n : ℕ) (d : DetEnv)
    (b : Bool) :
    execOutDet resp n d b =
      ∑' μ : { μ : List ProtoAct // protoFinalBit μ = some b }, execTraceDet resp n d μ.1 := by
  let S_fin : Finset { μ : List ProtoAct // protoFinalBit μ = some b } :=
    Finset.univ.image fun r : Bool ↦
      ⟨[ProtoAct.query d.input, ProtoAct.resp r, ProtoAct.out b], rfl⟩
  have hsupp : ∀ μ : { μ : List ProtoAct // protoFinalBit μ = some b },
      μ ∉ S_fin → execTraceDet resp n d μ.1 = 0 := by
    rintro ⟨μ, hfb⟩ hnot
    obtain ⟨q, r, rfl⟩ := protoFinalBit_eq_some_iff.mp hfb
    rw [execTraceDet_apply_triple]
    split_ifs with h
    · exfalso
      apply hnot
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by simp [h.1]⟩
    · rfl
  rw [tsum_eq_sum hsupp]
  have hinj : Function.Injective (fun r : Bool ↦
      (⟨[ProtoAct.query d.input, ProtoAct.resp r, ProtoAct.out b], rfl⟩ :
        { μ : List ProtoAct // protoFinalBit μ = some b })) := by
    intro r₁ r₂ h
    have h' := congrArg Subtype.val h
    simp only [List.cons.injEq, ProtoAct.resp.injEq] at h'
    exact h'.2.1
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_bool]
  rw [execOutDet, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  rw [execTraceDet_apply_triple, execTraceDet_apply_triple]
  simp only [true_and, eq_comm (a := b)]

private theorem execOutProto_apply_eq_tsum (resp : ℕ → Bool → PMF Bool) (n : ℕ) (Z : ProtoEnv)
    (b : Bool) :
    execOutProto resp n Z b =
      ∑' μ : { μ : List ProtoAct // protoFinalBit μ = some b }, execTraceProto resp n Z μ.1 := by
  rw [execOutProto, PMF.bind_apply]
  have hstep : ∀ d : DetEnv, Z.dist d * execOutDet resp n d b =
      ∑' μ : { μ : List ProtoAct // protoFinalBit μ = some b },
        Z.dist d * execTraceDet resp n d μ.1 := by
    intro d
    rw [execOutDet_apply_eq_tsum, ENNReal.tsum_mul_left]
  simp_rw [hstep]
  rw [tsum_comm]
  refine tsum_congr fun μ ↦ ?_
  rw [execTraceProto, PMF.bind_apply]

private theorem execTraceProto_ofDet_eq_canon (resp resp' : ℕ → Bool → PMF Bool)
    (n : ℕ) (d : DetEnv) (m : ParamTrace ProtoAct)
    (hpos : 0 < execTraceProto resp' n (ProtoEnv.ofDet d true) m.actions) :
    execTraceProto resp n (ProtoEnv.ofDet d true) m.actions =
      execTraceProto resp n (protoCanonEnv m) m.actions := by
  have hpos' : 0 < execTraceDet resp' n d m.actions := by
    simpa [execTraceProto, ProtoEnv.ofDet] using hpos
  cases hfb : protoFinalBit m.actions with
  | none =>
    rw [execTraceDet_apply_eq_zero_of_none resp' n d hfb] at hpos'
    exact absurd hpos' (lt_irrefl 0)
  | some b =>
    obtain ⟨q, r, hact⟩ := protoFinalBit_eq_some_iff.mp hfb
    rw [hact, execTraceDet_apply_triple] at hpos'
    split_ifs at hpos' with hmatch
    · simp only [execTraceProto, ProtoEnv.ofDet, PMF.pure_bind,
        protoCanonEnv, hact, execTraceDet_apply_triple, hmatch,
        ↓reduceIte, and_self]
    · exact absurd hpos' (lt_irrefl 0)

/-- The concrete interactive protocol semantics witnessing `UCRCSemantics` (Axioms 1, 2, and 4)
on genuinely distinct source and target languages with probabilistic and non-PPT environments. -/
noncomputable def protoBridge :
    UCRCSemantics SrcProto SrcSim (SrcSim × SrcProto)
      TrgProto TrgAdv (TrgAdv × TrgProto) ProtoAct ProtoEnv where
  srcSem :=
    { link := fun S F ↦ (S, F)
      sem := { p | execTraceProto (srcResp p.1.1 p.1.2) p.2.secParam (protoCanonEnv p.2)
          p.2.actions = (p.2.prob : ℝ≥0∞) ∧ 0 < p.2.prob } }
  trgSem :=
    { link := fun A π ↦ (A, π)
      sem := { p | execTraceProto (trgResp p.1.1 p.1.2) p.2.secParam (protoCanonEnv p.2)
          p.2.actions = (p.2.prob : ℝ≥0∞) ∧ 0 < p.2.prob } }
  pptEnvs := { Z | Z.ppt = true }
  nonProbEnvs := { Z | ∃ d : DetEnv, Z.dist = PMF.pure d }
  polySrc := { W | W.1 = .poly }
  polyTrg := { W | W.1 = .poly }
  execS := fun n Z S F ↦ execOutProto (srcResp S F) n Z
  execT := fun n Z A π ↦ execOutProto (trgResp A π) n Z
  execTS := fun n Z S F ↦ execTraceProto (srcResp S F) n Z
  execTT := fun n Z A π ↦ execTraceProto (trgResp A π) n Z
  canonEnv := protoCanonEnv
  finalBit := protoFinalBit
  ax_uc_rc_trg := fun _ _ _ ↦ Iff.rfl
  ax_uc_rc_src := fun _ _ _ ↦ Iff.rfl
  ax_canon_env_trg := by
    intro Z m ⟨d, hd⟩ hcons A π
    have hZ : execTraceProto (trgResp A π) m.secParam Z m.actions =
        execTraceProto (trgResp A π) m.secParam (ProtoEnv.ofDet d true) m.actions := by
      simp [execTraceProto, ProtoEnv.ofDet, hd]
    rw [hZ]
    rcases hcons with ⟨A', π', hpos⟩ | ⟨S', F', hpos⟩
    · have hpos' : 0 < execTraceProto (trgResp A' π') m.secParam
          (ProtoEnv.ofDet d true) m.actions := by
        simpa [execTraceProto, ProtoEnv.ofDet, hd] using hpos
      exact execTraceProto_ofDet_eq_canon (trgResp A π) (trgResp A' π') m.secParam d m hpos'
    · have hpos' : 0 < execTraceProto (srcResp S' F') m.secParam
          (ProtoEnv.ofDet d true) m.actions := by
        simpa [execTraceProto, ProtoEnv.ofDet, hd] using hpos
      exact execTraceProto_ofDet_eq_canon (trgResp A π) (srcResp S' F') m.secParam d m hpos'
  ax_canon_env_src := by
    intro Z m ⟨d, hd⟩ hcons S F
    have hZ : execTraceProto (srcResp S F) m.secParam Z m.actions =
        execTraceProto (srcResp S F) m.secParam (ProtoEnv.ofDet d true) m.actions := by
      simp [execTraceProto, ProtoEnv.ofDet, hd]
    rw [hZ]
    rcases hcons with ⟨A', π', hpos⟩ | ⟨S', F', hpos⟩
    · have hpos' : 0 < execTraceProto (trgResp A' π') m.secParam
          (ProtoEnv.ofDet d true) m.actions := by
        simpa [execTraceProto, ProtoEnv.ofDet, hd] using hpos
      exact execTraceProto_ofDet_eq_canon (srcResp S F) (trgResp A' π') m.secParam d m hpos'
    · have hpos' : 0 < execTraceProto (srcResp S' F') m.secParam
          (ProtoEnv.ofDet d true) m.actions := by
        simpa [execTraceProto, ProtoEnv.ofDet, hd] using hpos
      exact execTraceProto_ofDet_eq_canon (srcResp S F) (srcResp S' F') m.secParam d m hpos'
  ax_final_bit_trg := fun n Z A π b ↦ execOutProto_apply_eq_tsum (trgResp A π) n Z b
  ax_final_bit_src := fun n Z S F b ↦ execOutProto_apply_eq_tsum (srcResp S F) n Z b

private theorem protoBridge_nonProb_of_indist (A : TrgAdv) (π : TrgProto)
    (S : SrcSim) (F : SrcProto) (Z : ProtoEnv)
    (hnot : ¬ EnsembleIndist (fun n ↦ protoBridge.execT n Z A π)
      (fun n ↦ protoBridge.execS n Z S F)) :
    ∃ d : DetEnv, ¬ EnsembleIndist
      (fun n ↦ protoBridge.execT n (ProtoEnv.ofDet d Z.ppt) A π)
      (fun n ↦ protoBridge.execS n (ProtoEnv.ofDet d Z.ppt) S F) := by
  by_contra hall
  push Not at hall
  apply hnot
  rw [ensembleIndist_iff_negligible]
  have hsum_neg : Negligible (∑ d ∈ (Finset.univ : Finset DetEnv),
      fun n ↦ Game.advantage
        (execOutDet (trgResp A π) n d) (execOutDet (srcResp S F) n d)) :=
    Negligible.sum Finset.univ fun d _ ↦ by
      have hd := ensembleIndist_iff_negligible.mp (hall d)
      simpa [protoBridge, execOutProto, ProtoEnv.ofDet] using hd
  refine negligible_of_le hsum_neg fun n ↦ ?_
  change Game.advantage
      (Z.dist.bind (execOutDet (trgResp A π) n))
      (Z.dist.bind (execOutDet (srcResp S F) n)) ≤
    ∑ d : DetEnv, Game.advantage (execOutDet (trgResp A π) n d) (execOutDet (srcResp S F) n d)
  exact Game.advantage_bind_le_nnreal Z.dist _ _ fun d ↦
    Finset.single_le_sum (f := fun x : DetEnv ↦
      Game.advantage (execOutDet (trgResp A π) n x) (execOutDet (srcResp S F) n x))
      (fun _ _ ↦ zero_le) (Finset.mem_univ d)

/-- `protoBridge` satisfies **Axiom 3** (`NonProbEnvCompleteComp`). -/
theorem protoBridge_ax3_comp : protoBridge.NonProbEnvCompleteComp := by
  rw [UCRCSemantics.nonProbEnvCompleteComp_iff]
  intro A π S F Z hZ hnot
  obtain ⟨d, hd⟩ := protoBridge_nonProb_of_indist A π S F Z hnot
  exact ⟨ProtoEnv.ofDet d Z.ppt, ⟨d, rfl⟩, hZ, hd⟩

/-- `protoBridge` satisfies the statistical version of Axiom 3 (`NonProbEnvCompleteStat`). -/
theorem protoBridge_ax3_stat : protoBridge.NonProbEnvCompleteStat := by
  rw [UCRCSemantics.nonProbEnvCompleteStat_iff]
  intro A π S F Z hnot
  obtain ⟨d, hd⟩ := protoBridge_nonProb_of_indist A π S F Z hnot
  exact ⟨ProtoEnv.ofDet d Z.ppt, ⟨d, rfl⟩, hd⟩

/-- `protoBridge` satisfies the perfect version of Axiom 3 (`NonProbEnvCompletePerf`). -/
theorem protoBridge_ax3_perf : protoBridge.NonProbEnvCompletePerf := by
  rw [UCRCSemantics.nonProbEnvCompletePerf_iff]
  intro A π S F Z hne
  by_contra hall
  push Not at hall
  apply hne
  funext n
  have hdet : ∀ d : DetEnv, execOutDet (trgResp A π) n d = execOutDet (srcResp S F) n d := by
    intro d
    have hd := congrFun (hall (ProtoEnv.ofDet d Z.ppt) ⟨d, rfl⟩) n
    simpa [protoBridge, execOutProto, ProtoEnv.ofDet] using hd
  change Z.dist.bind (execOutDet (trgResp A π) n) = Z.dist.bind (execOutDet (srcResp S F) n)
  exact congrArg Z.dist.bind (funext hdet)

private theorem protoCanonEnv_of_none (m : ParamTrace ProtoAct)
    (hnone : protoFinalBit m.actions = none) :
    protoCanonEnv m = ProtoEnv.ofDet ⟨false, fun _ ↦ false⟩ true := by
  unfold protoCanonEnv
  split
  next q r b heq =>
    simp [heq, protoFinalBit] at hnone
  next => rfl

/-- `protoBridge` satisfies the canonical-environment halting property (`CanonEnvHalts`). -/
theorem protoBridge_canonEnvHalts : protoBridge.CanonEnvHalts := by
  rw [UCRCSemantics.canonEnvHalts_iff]
  intro m
  cases hfb : protoFinalBit m.actions with
  | none =>
    have hcanon := protoCanonEnv_of_none m hfb
    refine ⟨true, fun A π ↦ ?_, fun S F ↦ ?_⟩
    · simp [protoBridge, execOutProto, execTraceProto, hcanon, ProtoEnv.ofDet, execOutDet,
        execTraceDet_apply_eq_zero_of_none (trgResp A π) m.secParam _ hfb]
    · simp [protoBridge, execOutProto, execTraceProto, hcanon, ProtoEnv.ofDet, execOutDet,
        execTraceDet_apply_eq_zero_of_none (srcResp S F) m.secParam _ hfb]
  | some b =>
    obtain ⟨q, r, hact⟩ := protoFinalBit_eq_some_iff.mp hfb
    refine ⟨b, fun A π ↦ ?_, fun S F ↦ ?_⟩
    · simp only [protoBridge, execOutProto, execTraceProto, protoCanonEnv,
        hact, ProtoEnv.ofDet, PMF.pure_bind, execOutDet, PMF.map_apply,
        execTraceDet_apply_triple, ↓reduceIte, and_self]
      rw [tsum_fintype, Fintype.sum_bool]
      cases r <;> cases b <;> simp
    · simp only [protoBridge, execOutProto, execTraceProto, protoCanonEnv,
        hact, ProtoEnv.ofDet, PMF.pure_bind, execOutDet, PMF.map_apply,
        execTraceDet_apply_triple, ↓reduceIte, and_self]
      rw [tsum_fintype, Fintype.sum_bool]
      cases r <;> cases b <;> simp

/-- Joint non-vacuity of `protoBridge`: all four axioms, the perfect/statistical variants, and
`CanonEnvHalts` hold simultaneously, while the environment space genuinely contains both
probabilistic PPT environments and non-PPT environments. -/
theorem protoBridge_joint_nonvacuous :
    protoBridge.NonProbEnvCompleteComp ∧
    protoBridge.NonProbEnvCompletePerf ∧
    protoBridge.NonProbEnvCompleteStat ∧
    protoBridge.CanonEnvHalts ∧
    (∃ Z : ProtoEnv, Z ∈ protoBridge.pptEnvs ∧ Z ∉ protoBridge.nonProbEnvs) ∧
    (∃ Z : ProtoEnv, Z ∉ protoBridge.pptEnvs ∧ Z ∈ protoBridge.nonProbEnvs) := by
  refine ⟨protoBridge_ax3_comp, protoBridge_ax3_perf, protoBridge_ax3_stat,
    protoBridge_canonEnvHalts, ?_, ?_⟩
  · let Z_coin : ProtoEnv := ⟨(coinPMF 2⁻¹ half_le_one).map fun q ↦ ⟨q, id⟩, true⟩
    refine ⟨Z_coin, rfl, ?_⟩
    rintro ⟨d, hd⟩
    have ht := congrArg (fun μ : PMF DetEnv ↦ μ ⟨true, id⟩) hd
    have hf := congrArg (fun μ : PMF DetEnv ↦ μ ⟨false, id⟩) hd
    have hpt : ((coinPMF 2⁻¹ half_le_one).map fun q ↦ (⟨q, id⟩ : DetEnv)) ⟨true, id⟩ =
        (2⁻¹ : ℝ≥0) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      simp [coinPMF_apply]
    have hpf : ((coinPMF 2⁻¹ half_le_one).map fun q ↦ (⟨q, id⟩ : DetEnv)) ⟨false, id⟩ =
        1 - (2⁻¹ : ℝ≥0) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      simp [coinPMF_apply]
    rw [hpt, PMF.pure_apply] at ht
    rw [hpf, PMF.pure_apply] at hf
    split_ifs at ht with hdt
    · subst hdt
      simp only [DetEnv.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte] at hf
      have hne : (1 : ℝ≥0∞) - ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        intro h0
        have hle : (1 : ℝ≥0∞) ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := tsub_eq_zero_iff_le.mp h0
        have hreal : (1 : ℝ) ≤ 2⁻¹ := by
          have := ENNReal.toReal_mono ENNReal.coe_ne_top hle
          simpa using this
        norm_num at hreal
      exact hne hf
    · exact ENNReal.coe_ne_zero.mpr (by rw [← NNReal.coe_ne_zero]; norm_num) ht
  · exact ⟨ProtoEnv.ofDet ⟨true, id⟩ false, by simp [protoBridge, ProtoEnv.ofDet],
      ⟨⟨true, id⟩, rfl⟩⟩

private theorem advantage_map_bool_le (μ₁ μ₂ : PMF Bool) (f : Bool → Bool) :
    Game.advantage (μ₁.map f) (μ₂.map f) ≤ Game.advantage μ₁ μ₂ := by
  cases hf1 : f true <;> cases hf0 : f false
  · have hf : f = Function.const Bool false := funext fun b ↦ by cases b <;> assumption
    rw [hf, PMF.map_const, PMF.map_const, Game.advantage_self]
    exact zero_le
  · have hf : f = Bool.not := funext fun b ↦ by cases b <;> assumption
    rw [hf, Game.advantage_not]
  · have hf : f = id := funext fun b ↦ by cases b <;> assumption
    rw [hf, PMF.map_id, PMF.map_id]
  · have hf : f = Function.const Bool true := funext fun b ↦ by cases b <;> assumption
    rw [hf, PMF.map_const, PMF.map_const, Game.advantage_self]
    exact zero_le

private theorem advantage_compCommit_ideal_det (d : DetEnv) (n : ℕ) :
    Game.advantage (execOutDet (trgResp .poly .compCommit) n d)
      (execOutDet (srcResp .poly .ideal) n d) ≤ (2⁻¹ : ℝ≥0) ^ (n + 2) := by
  refine (advantage_map_bool_le _ _ d.decide).trans ?_
  cases hq : d.input
  · simp [trgResp, srcResp]
  · rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
      Game.coe_succProbability]
    simp only [trgResp, srcResp, coinPMF_apply, Bool.cond_true, ENNReal.coe_toReal]
    push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]

/-- Concrete compiler translating `SrcProto` to `TrgProto`: compiles the ideal hiding commitment
to the computationally hiding commitment protocol, and preserves the leaky functionality. -/
def protoCompiler : SrcProto → TrgProto
  | .ideal => .compCommit
  | .leaky => .leakyProto

/-- `TrgProto.compCommit` computationally UC-emulates `SrcProto.ideal`, using
`Cslib.Crypto.negligible_geometric` on the `2^-(n+2)` leakage bias. -/
theorem compCommit_compUC_ideal :
    CompUC protoBridge.srcSem.link protoBridge.trgSem.link
      (· ∈ protoBridge.polySrc) (· ∈ protoBridge.polyTrg) (· ∈ protoBridge.pptEnvs)
      protoBridge.execS protoBridge.execT .compCommit .ideal := by
  rw [compUC_iff]
  intro A hpoly
  have hA : A = .poly := hpoly
  subst hA
  refine ⟨.poly, rfl, fun Z _ ↦ ?_⟩
  rw [ensembleIndist_iff_negligible]
  have hneg : Negligible (fun n ↦ (2⁻¹ : ℝ≥0) ^ (n + 2)) :=
    (negligible_geometric (show (2⁻¹ : ℝ≥0) < 1 by rw [← NNReal.coe_lt_coe]; norm_num)).shift 2
  refine negligible_of_le hneg fun n ↦ ?_
  exact Game.advantage_bind_le_nnreal Z.dist _ _ fun d ↦ advantage_compCommit_ideal_det d n

/-- `TrgProto.compCommit` does **not** perfectly UC-emulate `SrcProto.ideal` (nonzero bias). -/
theorem compCommit_not_perfUC_ideal :
    ¬ PerfUC protoBridge.execS protoBridge.execT .compCommit .ideal := by
  rw [perfUC_iff]
  intro hperf
  obtain ⟨S, hS⟩ := hperf .poly
  let Z : ProtoEnv := ProtoEnv.ofDet ⟨true, id⟩ true
  have h0 := congrArg (fun g : Cslib.Crypto.Game ↦ (g true).toReal) (congrFun (hS Z) 0)
  simp only [protoBridge, execOutProto, Z, ProtoEnv.ofDet, PMF.pure_bind, execOutDet,
    PMF.map_apply, tsum_fintype, Fintype.sum_bool, trgResp, srcResp, id_eq,
    coinPMF_apply] at h0
  norm_num [ENNReal.toReal_add, ENNReal.toReal_pow] at h0

/-- `TrgProto.compCommit` does **not** statistically UC-emulate `SrcProto.ideal` (an unbounded
target attacker breaks hiding with constant bias `1/4`). -/
theorem compCommit_not_statUC_ideal :
    ¬ StatUC protoBridge.execS protoBridge.execT .compCommit .ideal := by
  rw [statUC_iff]
  intro hstat
  obtain ⟨S, hS⟩ := hstat .unbounded
  let Z : ProtoEnv := ProtoEnv.ofDet ⟨true, id⟩ false
  have hneg := ensembleIndist_iff_negligible.mp (hS Z)
  have hconst : (fun n ↦ Game.advantage (protoBridge.execT n Z .unbounded .compCommit)
      (protoBridge.execS n Z S .ideal)) = fun _ ↦ ((1 : ℝ≥0) / 4) := by
    funext n
    apply NNReal.eq
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    simp only [protoBridge, execOutProto, Z, ProtoEnv.ofDet, PMF.pure_bind, execOutDet,
      PMF.map_apply, tsum_fintype, Fintype.sum_bool, trgResp, srcResp, id_eq,
      coinPMF_apply]
    norm_num
  rw [hconst] at hneg
  exact not_negligible_const (by rw [← NNReal.coe_ne_zero]; push_cast; norm_num) hneg

/-- Strict separation of `CRHC` from `RHC` on `protoBridge`: `protoCompiler` satisfies `CRHC`
(and hence `PRHP CH` by Theorem 1 and computational UC emulation by Theorem 2), yet fails `RHC`. -/
theorem protoCompiler_crhc_and_not_rhc :
    CRHC protoBridge.srcSem protoBridge.trgSem protoBridge.consistent protoBridge.finalBit
      (· ∈ protoBridge.pptEnvs) (· ∈ protoBridge.nonProbEnvs)
      (· ∈ protoBridge.polyTrg) (· ∈ protoBridge.polySrc) protoCompiler ∧
    ¬ RHC protoBridge.srcSem protoBridge.trgSem protoCompiler := by
  constructor
  · rw [protoBridge.crhc_iff_forall_compUC protoBridge_ax3_comp]
    intro P
    cases P with
    | ideal => exact compCommit_compUC_ideal
    | leaky =>
      rw [compUC_iff]
      intro A hpoly
      have hA : A = .poly := hpoly
      subst hA
      refine ⟨.poly, rfl, fun Z _ ↦ ?_⟩
      have hresp : trgResp .poly .leakyProto = srcResp .poly .leaky := by
        funext n q
        cases q <;> rfl
      have heq : (fun n ↦ protoBridge.execT n Z .poly (protoCompiler .leaky)) =
          (fun n ↦ protoBridge.execS n Z .poly .leaky) := by
        funext n
        change execOutProto (trgResp .poly .leakyProto) n Z =
          execOutProto (srcResp .poly .leaky) n Z
        rw [hresp]
      rw [heq]
      exact ensembleIndist_refl _
  · intro hrhc
    have hperf := (protoBridge.rhc_iff_forall_perfUC protoBridge_ax3_perf
      protoBridge_canonEnvHalts protoCompiler).mp hrhc .ideal
    exact compCommit_not_perfUC_ideal hperf

/-- Non-symmetric preorder separation (`main.tex:992-994`): behavioral refinement `PRHC (· ⊆ ·)`
holds strictly more often than `PRHC Eq` (and is not symmetric). -/
theorem prhc_subset_strictly_weaker_than_eq :
    ∃ (L_S : TraceSemantics Unit Unit Unit Bool) (L_T : TraceSemantics Unit Unit Unit Bool)
      (comp : Unit → Unit),
      PRHC L_S L_T (· ⊆ ·) (fun _ ↦ True) (fun _ ↦ True) comp ∧
      ¬ PRHC L_S L_T Eq (fun _ ↦ True) (fun _ ↦ True) comp ∧
      ¬ PRHC L_S L_T (fun T₁ T₂ ↦ T₂ ⊆ T₁) (fun _ ↦ True) (fun _ ↦ True) comp := by
  let L_S : TraceSemantics Unit Unit Unit Bool :=
    { link := fun _ _ ↦ (), sem := Set.univ }
  let L_T : TraceSemantics Unit Unit Unit Bool :=
    { link := fun _ _ ↦ (), sem := { p | p.2 = true } }
  refine ⟨L_S, L_T, id, ?_, ?_, ?_⟩
  · rw [prhc_iff]
    intro _ _ _
    refine ⟨(), trivial, fun _ _ ↦ (TraceSemantics.mem_behav L_S).mpr (Set.mem_univ _)⟩
  · rw [prhc_iff]
    intro h
    obtain ⟨_, _, heq⟩ := h () () trivial
    have hmem : false ∈ L_S.behav (L_S.link () ()) :=
      (TraceSemantics.mem_behav L_S).mpr (Set.mem_univ _)
    rw [← heq, TraceSemantics.mem_behav] at hmem
    exact Bool.false_ne_true hmem
  · rw [prhc_iff]
    intro h
    obtain ⟨_, _, hsup⟩ := h () () trivial
    have hmem : false ∈ L_T.behav (L_T.link () ()) :=
      hsup ((TraceSemantics.mem_behav L_S).mpr (Set.mem_univ _))
    rw [TraceSemantics.mem_behav] at hmem
    exact Bool.false_ne_true hmem

/-!
## Counterexample for Unrestricted Environment Quantification (`compInd`, `compHyperOf`, `statInd`)

Shows why restricting the environment quantifier in `compInd` (Definition 5,
`main.tex:566-572`), `compHyperOf` (`main.tex:656-659`), and `statInd` (Section 4.1,
`main.tex:909`) to non-probabilistic environments (`nonProbEnvs`) is necessary under `Axiom 2`
(`ax:canon-env`, `main.tex:711-716`) and subset-restriction semantics `traceBitWeight`
(`main.tex:514-515`).

In the model `ceBridge` below, a PPT environment `ceUnifEnv` chooses among `2^n` queries
uniformly at random at security parameter `n`, while `.compCommit` and `.ideal` differ by a
negligible `2^-(n+2)` bias per query. Both `CompUC` and `StatUC` hold (and `CRHC` holds when
restricted to `nonProbEnvs`), yet unweighted `traceBitWeight` sums the per-query weights across
all `2^n` consistent traces, exceeding `1` and maintaining a constant `1/4` gap that refutes
unrestricted Lemma 2 and Theorem 2.
-/

/-- Actions in the `2^n`-query counterexample model. -/
inductive CeAct : Type where
  /-- Environment sends a natural-number query `k`. -/
  | query (k : ℕ)
  /-- Protocol responds with a bit `r`. -/
  | resp (r : Bool)
  /-- Environment halts and outputs final bit `b`. -/
  | out (b : Bool)
  deriving DecidableEq

/-- Final-bit extraction `β` for `CeAct` traces. -/
def ceFinalBit : List CeAct → Option Bool
  | [CeAct.query _, CeAct.resp _, CeAct.out b] => some b
  | _ => none

/-- Deterministic interactive strategy in the `CeAct` model. -/
@[ext]
structure CeDetEnv : Type where
  /-- Query index sent to the protocol. -/
  input : ℕ
  /-- Deterministic decision rule mapping response bit to final output bit. -/
  decide : Bool → Bool

/-- General security-parameter-indexed probabilistic environment in the `CeAct` model. -/
@[ext]
structure CeEnv : Type where
  /-- Security-parameter-indexed distribution over deterministic strategies. -/
  dist : ℕ → PMF CeDetEnv
  /-- Whether the environment executes in probabilistic polynomial time. -/
  ppt : Bool

/-- Embed a sequence of deterministic strategies as a non-probabilistic `CeEnv`. -/
noncomputable def CeEnv.ofDet (f : ℕ → CeDetEnv) (ppt : Bool) : CeEnv :=
  ⟨fun n ↦ PMF.pure (f n), ppt⟩

/-- Source response distribution in the `ceBridge` model. -/
noncomputable def ceSrcResp (F : SrcProto) (_n _q : ℕ) : PMF Bool :=
  match F with
  | .ideal => coinPMF 2⁻¹ half_le_one
  | .leaky => coinPMF (3 / 4) three_quarters_le_one

/-- Target response distribution in the `ceBridge` model. -/
noncomputable def ceTrgResp (π : TrgProto) (n _q : ℕ) : PMF Bool :=
  match π with
  | .compCommit => coinPMF (2⁻¹ + 2⁻¹ ^ (n + 2)) (compBias_le_one n)
  | .leakyProto => coinPMF (3 / 4) three_quarters_le_one

/-- Trace execution of a `CeAct` responder with deterministic strategy `d`. -/
noncomputable def execTraceCeDet (resp : ℕ → ℕ → PMF Bool) (n : ℕ) (d : CeDetEnv) :
    PMF (List CeAct) :=
  (resp n d.input).map fun r ↦ [CeAct.query d.input, CeAct.resp r, CeAct.out (d.decide r)]

/-- Final-bit execution of a `CeAct` responder with deterministic strategy `d`. -/
noncomputable def execOutCeDet (resp : ℕ → ℕ → PMF Bool) (n : ℕ) (d : CeDetEnv) :
    Cslib.Crypto.Game :=
  (resp n d.input).map d.decide

/-- Trace execution `ExecT_n(Z, ·)` for a `CeEnv`. -/
noncomputable def execTraceCe (resp : ℕ → ℕ → PMF Bool) (n : ℕ) (Z : CeEnv) : PMF (List CeAct) :=
  (Z.dist n).bind (execTraceCeDet resp n)

/-- Final-bit execution `Exec_n(Z, ·)` for a `CeEnv`. -/
noncomputable def execOutCe (resp : ℕ → ℕ → PMF Bool) (n : ℕ) (Z : CeEnv) : Cslib.Crypto.Game :=
  (Z.dist n).bind (execOutCeDet resp n)

/-- Canonical deterministic environment `z(m)` for a parameterized `CeAct` trace `m`. -/
noncomputable def ceCanonEnv (m : ParamTrace CeAct) : CeEnv :=
  match m.actions with
  | [CeAct.query k, CeAct.resp r, CeAct.out b] =>
      CeEnv.ofDet (fun _ ↦ ⟨k, fun r' ↦ if r' = r then b else !b⟩) true
  | _ => CeEnv.ofDet (fun _ ↦ ⟨0, fun _ ↦ false⟩) true

private theorem execTraceCeDet_apply_triple (resp : ℕ → ℕ → PMF Bool) (n : ℕ) (d : CeDetEnv)
    (k : ℕ) (r b : Bool) :
    execTraceCeDet resp n d [CeAct.query k, CeAct.resp r, CeAct.out b] =
      if d.input = k ∧ d.decide r = b then resp n k r else 0 := by
  rw [execTraceCeDet, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases hk : d.input = k
  · subst hk
    by_cases hd : d.decide r = b
    · cases r <;> simp [hd]
    · cases r <;> simp [hd, Ne.symm hd]
  · simp [hk, Ne.symm hk]

private theorem execTraceCeDet_apply_eq_zero_of_none (resp : ℕ → ℕ → PMF Bool) (n : ℕ)
    (d : CeDetEnv) {μ : List CeAct} (hnone : ceFinalBit μ = none) :
    execTraceCeDet resp n d μ = 0 := by
  rw [execTraceCeDet, PMF.map_apply, tsum_eq_zero_iff]
  intro r
  split_ifs with h
  · exfalso
    rw [h] at hnone
    simp [ceFinalBit] at hnone
  · rfl

private lemma ceFinalBit_eq_some_iff {μ : List CeAct} {b : Bool} :
    ceFinalBit μ = some b ↔ ∃ k r, μ = [CeAct.query k, CeAct.resp r, CeAct.out b] := by
  constructor
  · intro hfb
    match μ, hfb with
    | [CeAct.query k, CeAct.resp r, CeAct.out b'], hfb =>
      simp only [ceFinalBit, Option.some.injEq] at hfb
      exact ⟨k, r, by rw [hfb]⟩
  · rintro ⟨k, r, rfl⟩
    rfl

private theorem execOutCeDet_apply_eq_tsum (resp : ℕ → ℕ → PMF Bool) (n : ℕ) (d : CeDetEnv)
    (b : Bool) :
    execOutCeDet resp n d b =
      ∑' μ : { μ : List CeAct // ceFinalBit μ = some b }, execTraceCeDet resp n d μ.1 := by
  let S_fin : Finset { μ : List CeAct // ceFinalBit μ = some b } :=
    Finset.univ.image fun r : Bool ↦
      ⟨[CeAct.query d.input, CeAct.resp r, CeAct.out b], rfl⟩
  have hsupp : ∀ μ : { μ : List CeAct // ceFinalBit μ = some b },
      μ ∉ S_fin → execTraceCeDet resp n d μ.1 = 0 := by
    rintro ⟨μ, hfb⟩ hnot
    obtain ⟨k, r, rfl⟩ := ceFinalBit_eq_some_iff.mp hfb
    rw [execTraceCeDet_apply_triple]
    split_ifs with h
    · exfalso
      apply hnot
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by simp [h.1]⟩
    · rfl
  rw [tsum_eq_sum hsupp]
  have hinj : Function.Injective (fun r : Bool ↦
      (⟨[CeAct.query d.input, CeAct.resp r, CeAct.out b], rfl⟩ :
        { μ : List CeAct // ceFinalBit μ = some b })) := by
    intro r₁ r₂ h
    have h' := congrArg Subtype.val h
    simp only [List.cons.injEq, CeAct.resp.injEq] at h'
    exact h'.2.1
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_bool]
  rw [execOutCeDet, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  rw [execTraceCeDet_apply_triple, execTraceCeDet_apply_triple]
  simp only [true_and, eq_comm (a := b)]

private theorem execOutCe_apply_eq_tsum (resp : ℕ → ℕ → PMF Bool) (n : ℕ) (Z : CeEnv)
    (b : Bool) :
    execOutCe resp n Z b =
      ∑' μ : { μ : List CeAct // ceFinalBit μ = some b }, execTraceCe resp n Z μ.1 := by
  rw [execOutCe, PMF.bind_apply]
  have hstep : ∀ d : CeDetEnv, Z.dist n d * execOutCeDet resp n d b =
      ∑' μ : { μ : List CeAct // ceFinalBit μ = some b },
        Z.dist n d * execTraceCeDet resp n d μ.1 := by
    intro d
    rw [execOutCeDet_apply_eq_tsum, ENNReal.tsum_mul_left]
  simp_rw [hstep]
  rw [tsum_comm]
  refine tsum_congr fun μ ↦ ?_
  rw [execTraceCe, PMF.bind_apply]

private theorem execTraceCe_ofDet_eq_canon (resp resp' : ℕ → ℕ → PMF Bool)
    (n : ℕ) (d : CeDetEnv) (Z : CeEnv) (hd : Z.dist n = PMF.pure d) (m : ParamTrace CeAct)
    (hpos : 0 < execTraceCe resp' n Z m.actions) :
    execTraceCe resp n Z m.actions = execTraceCe resp n (ceCanonEnv m) m.actions := by
  have hpos' : 0 < execTraceCeDet resp' n d m.actions := by
    simpa [execTraceCe, hd] using hpos
  cases hfb : ceFinalBit m.actions with
  | none =>
    rw [execTraceCeDet_apply_eq_zero_of_none resp' n d hfb] at hpos'
    exact absurd hpos' (lt_irrefl 0)
  | some b =>
    obtain ⟨k, r, hact⟩ := ceFinalBit_eq_some_iff.mp hfb
    rw [hact, execTraceCeDet_apply_triple] at hpos'
    split_ifs at hpos' with hmatch
    · simp only [execTraceCe, hd, PMF.pure_bind, ceCanonEnv, CeEnv.ofDet,
        hact, execTraceCeDet_apply_triple, hmatch, ↓reduceIte, and_self]
    · exact absurd hpos' (lt_irrefl 0)

/-- The `2^n`-query counterexample instance of `UCRCSemantics` satisfying Axioms 1, 2, and 4. -/
noncomputable def ceBridge :
    UCRCSemantics SrcProto Unit SrcProto TrgProto Unit TrgProto CeAct CeEnv where
  srcSem :=
    { link := fun _ F ↦ F
      sem := { p | execTraceCe (ceSrcResp p.1) p.2.secParam (ceCanonEnv p.2)
          p.2.actions = (p.2.prob : ℝ≥0∞) ∧ 0 < p.2.prob } }
  trgSem :=
    { link := fun _ π ↦ π
      sem := { p | execTraceCe (ceTrgResp p.1) p.2.secParam (ceCanonEnv p.2)
          p.2.actions = (p.2.prob : ℝ≥0∞) ∧ 0 < p.2.prob } }
  pptEnvs := { Z | Z.ppt = true }
  nonProbEnvs := { Z | ∃ f : ℕ → CeDetEnv, ∀ n, Z.dist n = PMF.pure (f n) }
  polySrc := Set.univ
  polyTrg := Set.univ
  execS := fun n Z _ F ↦ execOutCe (ceSrcResp F) n Z
  execT := fun n Z _ π ↦ execOutCe (ceTrgResp π) n Z
  execTS := fun n Z _ F ↦ execTraceCe (ceSrcResp F) n Z
  execTT := fun n Z _ π ↦ execTraceCe (ceTrgResp π) n Z
  canonEnv := ceCanonEnv
  finalBit := ceFinalBit
  ax_uc_rc_trg := fun _ _ _ ↦ Iff.rfl
  ax_uc_rc_src := fun _ _ _ ↦ Iff.rfl
  ax_canon_env_trg := by
    intro Z m ⟨f, hf⟩ hcons _ π
    rcases hcons with ⟨_, π', hpos⟩ | ⟨_, F', hpos⟩
    · exact execTraceCe_ofDet_eq_canon (ceTrgResp π) (ceTrgResp π') m.secParam
        (f m.secParam) Z (hf m.secParam) m hpos
    · exact execTraceCe_ofDet_eq_canon (ceTrgResp π) (ceSrcResp F') m.secParam
        (f m.secParam) Z (hf m.secParam) m hpos
  ax_canon_env_src := by
    intro Z m ⟨f, hf⟩ hcons _ F
    rcases hcons with ⟨_, π', hpos⟩ | ⟨_, F', hpos⟩
    · exact execTraceCe_ofDet_eq_canon (ceSrcResp F) (ceTrgResp π') m.secParam
        (f m.secParam) Z (hf m.secParam) m hpos
    · exact execTraceCe_ofDet_eq_canon (ceSrcResp F) (ceSrcResp F') m.secParam
        (f m.secParam) Z (hf m.secParam) m hpos
  ax_final_bit_trg := fun n Z _ π b ↦ execOutCe_apply_eq_tsum (ceTrgResp π) n Z b
  ax_final_bit_src := fun n Z _ F b ↦ execOutCe_apply_eq_tsum (ceSrcResp F) n Z b

private theorem ce_advantage_compCommit_ideal_det (d : CeDetEnv) (n : ℕ) :
    Game.advantage (execOutCeDet (ceTrgResp .compCommit) n d)
      (execOutCeDet (ceSrcResp .ideal) n d) ≤ (2⁻¹ : ℝ≥0) ^ (n + 2) := by
  refine (advantage_map_bool_le _ _ d.decide).trans ?_
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability]
  simp only [ceTrgResp, ceSrcResp, coinPMF_apply, Bool.cond_true, ENNReal.coe_toReal]
  push_cast
  rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]

private theorem ce_compCommit_ideal_indist (Z : CeEnv) :
    EnsembleIndist (fun n ↦ ceBridge.execT n Z () .compCommit)
      (fun n ↦ ceBridge.execS n Z () .ideal) := by
  rw [ensembleIndist_iff_negligible]
  have hneg : Negligible (fun n ↦ (2⁻¹ : ℝ≥0) ^ (n + 2)) :=
    (negligible_geometric (show (2⁻¹ : ℝ≥0) < 1 by rw [← NNReal.coe_lt_coe]; norm_num)).shift 2
  refine negligible_of_le hneg fun n ↦ ?_
  exact Game.advantage_bind_le_nnreal (Z.dist n) _ _ fun d ↦
    ce_advantage_compCommit_ideal_det d n

private theorem ce_not_indist_of_ge_eighth {X Y : ℕ → Cslib.Crypto.Game}
    (hge : ∀ n ≥ 1, (1 / 8 : ℝ) ≤ |(X n true).toReal - (Y n true).toReal|) :
    ¬ EnsembleIndist X Y := by
  rw [ensembleIndist_iff]
  intro hind
  obtain ⟨N, hN⟩ := hind 1
  have hn1 : max N 9 + 1 ≥ 1 := by omega
  have hlt := hN (max N 9 + 1) (by omega)
  have hge' := hge (max N 9 + 1) hn1
  have hinv : ((max N 9 + 1 : ℕ) : ℝ) ^ (-(1 : ℤ)) ≤ (1 / 9 : ℝ) := by
    rw [zpow_neg, zpow_one, inv_eq_one_div]
    gcongr
    exact_mod_cast (by omega : 9 ≤ max N 9 + 1)
  have hlt9 : |(X (max N 9 + 1) true).toReal - (Y (max N 9 + 1) true).toReal| < (1 / 9 : ℝ) :=
    lt_of_lt_of_le hlt hinv
  linarith

/-- `ceBridge` satisfies **Axiom 3** (`NonProbEnvCompleteComp`, `NonProbEnvCompleteStat`, and
`NonProbEnvCompletePerf`). -/
theorem ceBridge_ax3 :
    ceBridge.NonProbEnvCompleteComp ∧
    ceBridge.NonProbEnvCompleteStat ∧
    ceBridge.NonProbEnvCompletePerf := by
  let Z0 : CeEnv := CeEnv.ofDet (fun _ ↦ ⟨0, id⟩) true
  have hZ0np : Z0 ∈ ceBridge.nonProbEnvs := ⟨fun _ ↦ ⟨0, id⟩, fun _ ↦ rfl⟩
  have hZ0ppt : Z0 ∈ ceBridge.pptEnvs := rfl
  have hcomp_leaky : ¬ EnsembleIndist (fun n ↦ ceBridge.execT n Z0 () .compCommit)
      (fun n ↦ ceBridge.execS n Z0 () .leaky) := by
    refine ce_not_indist_of_ge_eighth fun n hn ↦ ?_
    simp only [ceBridge, execOutCe, Z0, CeEnv.ofDet, PMF.pure_bind, execOutCeDet,
      PMF.map_apply, tsum_fintype, Fintype.sum_bool, ceTrgResp, ceSrcResp, id_eq,
      coinPMF_apply, Bool.cond_true, ↓reduceIte, Bool.true_eq_false, add_zero,
      ENNReal.coe_toReal]
    have hpow : (2⁻¹ : ℝ) ^ (n + 2) ≤ (1 / 8 : ℝ) := by
      have h1 : (2⁻¹ : ℝ) ^ (n + 2) ≤ (2⁻¹ : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [show (2⁻¹ : ℝ) ^ 3 = 1 / 8 by norm_num]
    have h1 : ((2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) ^ (n + 2) : ℝ≥0) =
        ((1 / 2 : ℝ) + (2⁻¹ : ℝ) ^ (n + 2) : ℝ) := by
      push_cast; norm_num
    have h34 : (((3 : ℝ≥0) / 4 : ℝ≥0) : ℝ) = 3 / 4 := by push_cast; norm_num
    rw [h1, h34, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hleaky_ideal : ¬ EnsembleIndist (fun n ↦ ceBridge.execT n Z0 () .leakyProto)
      (fun n ↦ ceBridge.execS n Z0 () .ideal) := by
    refine ce_not_indist_of_ge_eighth fun n _ ↦ ?_
    simp only [ceBridge, execOutCe, Z0, CeEnv.ofDet, PMF.pure_bind, execOutCeDet,
      PMF.map_apply, tsum_fintype, Fintype.sum_bool, ceTrgResp, ceSrcResp, id_eq,
      coinPMF_apply]
    norm_num [ENNReal.coe_toReal]
  refine ⟨?_, ?_, ?_⟩
  · rw [UCRCSemantics.nonProbEnvCompleteComp_iff]
    intro _ π _ F Z _ hnot
    cases π <;> cases F
    · exact False.elim (hnot (ce_compCommit_ideal_indist Z))
    · exact ⟨Z0, hZ0np, hZ0ppt, hcomp_leaky⟩
    · exact ⟨Z0, hZ0np, hZ0ppt, hleaky_ideal⟩
    · exfalso; apply hnot
      have heq : (fun n ↦ ceBridge.execT n Z () .leakyProto) =
          (fun n ↦ ceBridge.execS n Z () .leaky) := by
        funext n; rfl
      rw [heq]; exact ensembleIndist_refl _
  · rw [UCRCSemantics.nonProbEnvCompleteStat_iff]
    intro _ π _ F Z hnot
    cases π <;> cases F
    · exact False.elim (hnot (ce_compCommit_ideal_indist Z))
    · exact ⟨Z0, hZ0np, hcomp_leaky⟩
    · exact ⟨Z0, hZ0np, hleaky_ideal⟩
    · exfalso; apply hnot
      have heq : (fun n ↦ ceBridge.execT n Z () .leakyProto) =
          (fun n ↦ ceBridge.execS n Z () .leaky) := by
        funext n; rfl
      rw [heq]; exact ensembleIndist_refl _
  · rw [UCRCSemantics.nonProbEnvCompletePerf_iff]
    intro _ π _ F Z hne
    cases π <;> cases F
    · refine ⟨Z0, hZ0np, fun heq ↦ ?_⟩
      have h1 := congrArg (fun g : Cslib.Crypto.Game ↦ (g true).toReal) (congrFun heq 1)
      simp only [ceBridge, execOutCe, Z0, CeEnv.ofDet, PMF.pure_bind, execOutCeDet,
        PMF.map_apply, tsum_fintype, Fintype.sum_bool, ceTrgResp, ceSrcResp, id_eq,
        coinPMF_apply] at h1
      norm_num [ENNReal.toReal_add, ENNReal.toReal_pow] at h1
    · refine ⟨Z0, hZ0np, fun heq ↦ hcomp_leaky ?_⟩
      rw [heq]; exact ensembleIndist_refl _
    · refine ⟨Z0, hZ0np, fun heq ↦ hleaky_ideal ?_⟩
      rw [heq]; exact ensembleIndist_refl _
    · exact False.elim (hne rfl)

private theorem ceCanonEnv_of_none (m : ParamTrace CeAct)
    (hnone : ceFinalBit m.actions = none) :
    ceCanonEnv m = CeEnv.ofDet (fun _ ↦ ⟨0, fun _ ↦ false⟩) true := by
  unfold ceCanonEnv
  split
  next k r b heq =>
    simp [heq, ceFinalBit] at hnone
  next => rfl

/-- `ceBridge` satisfies `CanonEnvHalts`. -/
theorem ceBridge_canonEnvHalts : ceBridge.CanonEnvHalts := by
  rw [UCRCSemantics.canonEnvHalts_iff]
  intro m
  cases hfb : ceFinalBit m.actions with
  | none =>
    have hcanon := ceCanonEnv_of_none m hfb
    refine ⟨true, fun _ π ↦ ?_, fun _ F ↦ ?_⟩
    · simp [ceBridge, execOutCe, execTraceCe, hcanon, CeEnv.ofDet, execOutCeDet,
        execTraceCeDet_apply_eq_zero_of_none (ceTrgResp π) m.secParam _ hfb]
    · simp [ceBridge, execOutCe, execTraceCe, hcanon, CeEnv.ofDet, execOutCeDet,
        execTraceCeDet_apply_eq_zero_of_none (ceSrcResp F) m.secParam _ hfb]
  | some b =>
    obtain ⟨k, r, hact⟩ := ceFinalBit_eq_some_iff.mp hfb
    refine ⟨b, fun _ π ↦ ?_, fun _ F ↦ ?_⟩
    · simp only [ceBridge, execOutCe, execTraceCe, ceCanonEnv, hact, CeEnv.ofDet,
        PMF.pure_bind, execOutCeDet, PMF.map_apply, execTraceCeDet_apply_triple,
        ↓reduceIte, and_self]
      rw [tsum_fintype, Fintype.sum_bool]
      cases r <;> cases b <;> simp
    · simp only [ceBridge, execOutCe, execTraceCe, ceCanonEnv, hact, CeEnv.ofDet,
        PMF.pure_bind, execOutCeDet, PMF.map_apply, execTraceCeDet_apply_triple,
        ↓reduceIte, and_self]
      rw [tsum_fintype, Fintype.sum_bool]
      cases r <;> cases b <;> simp

private noncomputable def uniformPow2DetPMF (n : ℕ) : PMF CeDetEnv :=
  ⟨fun d ↦ if d.input < 2 ^ n ∧ d.decide = id then ((2 ^ n : ℝ≥0∞))⁻¹ else 0, by
    classical
    let s : Finset CeDetEnv := (Finset.range (2 ^ n)).image fun k ↦ ⟨k, id⟩
    have hinj : Function.Injective (fun k : ℕ ↦ (⟨k, id⟩ : CeDetEnv)) := by
      intro a b h
      exact congrArg CeDetEnv.input h
    have hsupp : ∀ d ∉ s,
        (if d.input < 2 ^ n ∧ d.decide = id then ((2 ^ n : ℝ≥0∞))⁻¹ else 0) = 0 := by
      intro d hd
      split_ifs with h
      · exfalso
        apply hd
        refine Finset.mem_image.mpr ⟨d.input, Finset.mem_range.mpr h.1, ?_⟩
        cases d
        simp only at h
        simp [h.2]
      · rfl
    have hhas : HasSum
        (fun d : CeDetEnv ↦ if d.input < 2 ^ n ∧ d.decide = id then ((2 ^ n : ℝ≥0∞))⁻¹ else 0)
        (∑ d ∈ s, if d.input < 2 ^ n ∧ d.decide = id then ((2 ^ n : ℝ≥0∞))⁻¹ else 0) :=
      hasSum_sum_of_ne_finset_zero hsupp
    have hsum : ∑ d ∈ s,
        (if d.input < 2 ^ n ∧ d.decide = id then ((2 ^ n : ℝ≥0∞))⁻¹ else 0) = 1 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      have hsimp : ∑ x ∈ Finset.range (2 ^ n),
          (if x < 2 ^ n ∧ (id : Bool → Bool) = id then ((2 ^ n : ℝ≥0∞))⁻¹ else 0) =
          ∑ _x ∈ Finset.range (2 ^ n), ((2 ^ n : ℝ≥0∞))⁻¹ :=
        Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦
          False.elim (h ⟨Finset.mem_range.mp hx, rfl⟩)
      rw [hsimp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      exact ENNReal.mul_inv_cancel (pow_ne_zero n (by norm_num)) (ENNReal.pow_ne_top (by norm_num))
    rwa [hsum] at hhas⟩

/-- Probabilistic PPT environment sampling uniformly over `2^n` queries at parameter `n`. -/
noncomputable def ceUnifEnv : CeEnv where
  dist := uniformPow2DetPMF
  ppt := true

private theorem ceUnifEnv_consistent_iff (n : ℕ) {μ : List CeAct} (hfb : ceFinalBit μ = some true) :
    ceBridge.consistent ceUnifEnv n μ ↔
      ∃ k < 2 ^ n, μ = [CeAct.query k, CeAct.resp true, CeAct.out true] := by
  rw [UCRCSemantics.consistent_iff]
  obtain ⟨k, r, rfl⟩ := ceFinalBit_eq_some_iff.mp hfb
  constructor
  · intro hcons
    have hex : ∃ d : CeDetEnv, 0 < ceUnifEnv.dist n d ∧ d.input = k ∧ d.decide r = true := by
      rcases hcons with ⟨_, π', hpos⟩ | ⟨_, F', hpos⟩
      · change 0 < ∑' d : CeDetEnv, ceUnifEnv.dist n d *
            execTraceCeDet (ceTrgResp π') n d
              [CeAct.query k, CeAct.resp r, CeAct.out true] at hpos
        by_contra hnone
        push Not at hnone
        have hzero : ∑' d : CeDetEnv, ceUnifEnv.dist n d *
            execTraceCeDet (ceTrgResp π') n d
              [CeAct.query k, CeAct.resp r, CeAct.out true] = 0 := by
          rw [tsum_eq_zero_iff]
          intro d
          by_cases hd0 : ceUnifEnv.dist n d = 0
          · simp [hd0]
          · have hnot : ¬ (d.input = k ∧ d.decide r = true) :=
              not_and.mpr (hnone d (pos_iff_ne_zero.mpr hd0))
            simp [execTraceCeDet_apply_triple, hnot]
        exact (pos_iff_ne_zero.mp hpos) hzero
      · change 0 < ∑' d : CeDetEnv, ceUnifEnv.dist n d *
            execTraceCeDet (ceSrcResp F') n d
              [CeAct.query k, CeAct.resp r, CeAct.out true] at hpos
        by_contra hnone
        push Not at hnone
        have hzero : ∑' d : CeDetEnv, ceUnifEnv.dist n d *
            execTraceCeDet (ceSrcResp F') n d
              [CeAct.query k, CeAct.resp r, CeAct.out true] = 0 := by
          rw [tsum_eq_zero_iff]
          intro d
          by_cases hd0 : ceUnifEnv.dist n d = 0
          · simp [hd0]
          · have hnot : ¬ (d.input = k ∧ d.decide r = true) :=
              not_and.mpr (hnone d (pos_iff_ne_zero.mpr hd0))
            simp [execTraceCeDet_apply_triple, hnot]
        exact (pos_iff_ne_zero.mp hpos) hzero
    obtain ⟨d, hdpos, hdk, hddec⟩ := hex
    have hmem : d.input < 2 ^ n ∧ d.decide = id := by
      by_contra hnot
      have hzero : ceUnifEnv.dist n d = 0 := by
        change (if d.input < 2 ^ n ∧ d.decide = id then ((2 ^ n : ℝ≥0∞))⁻¹ else 0) = 0
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
      exact (pos_iff_ne_zero.mp hdpos) hzero
    have hr : r = true := by
      have : id r = true := by simpa [hmem.2] using hddec
      simpa using this
    exact ⟨k, hdk ▸ hmem.1, by subst hr; rfl⟩
  · rintro ⟨k', hk', heq⟩
    simp only [List.cons.injEq, CeAct.query.injEq, CeAct.resp.injEq, and_true] at heq
    obtain ⟨hk, hr⟩ := heq
    subst hk hr
    refine Or.inr ⟨(), .ideal, ?_⟩
    change 0 < ∑' d : CeDetEnv, ceUnifEnv.dist n d *
        execTraceCeDet (ceSrcResp .ideal) n d [CeAct.query k, CeAct.resp true, CeAct.out true]
    let d0 : CeDetEnv := ⟨k, id⟩
    have hterm : 0 < ceUnifEnv.dist n d0 *
        execTraceCeDet (ceSrcResp .ideal) n d0
          [CeAct.query k, CeAct.resp true, CeAct.out true] := by
      have hd0 : ceUnifEnv.dist n d0 = ((2 ^ n : ℝ≥0∞))⁻¹ := by
        change (if d0.input < 2 ^ n ∧ d0.decide = id then ((2 ^ n : ℝ≥0∞))⁻¹ else 0) = _
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hk', rfl⟩)
      rw [hd0, execTraceCeDet_apply_triple]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, rfl⟩))]
      have hpos1 : (0 : ℝ≥0∞) < ((2 ^ n : ℝ≥0∞))⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by decide))
      have hpos2 : (0 : ℝ≥0∞) < ceSrcResp .ideal n k true := by
        simp [ceSrcResp, coinPMF_apply]
      exact ENNReal.mul_pos hpos1.ne' hpos2.ne'
    have hle : ceUnifEnv.dist n d0 *
          execTraceCeDet (ceSrcResp .ideal) n d0
            [CeAct.query k, CeAct.resp true, CeAct.out true] ≤
        ∑' d : CeDetEnv, ceUnifEnv.dist n d *
          execTraceCeDet (ceSrcResp .ideal) n d
            [CeAct.query k, CeAct.resp true, CeAct.out true] :=
      le_tsum (fun d ↦ ceUnifEnv.dist n d *
        execTraceCeDet (ceSrcResp .ideal) n d [CeAct.query k, CeAct.resp true, CeAct.out true]) d0
    exact lt_of_lt_of_le hterm hle

private def ceQueryIdx : List CeAct → ℕ
  | [CeAct.query k, _, _] => k
  | _ => 0

private lemma ceQueryIdx_lt_of_consistent {n : ℕ} {μ : List CeAct}
    (hfb : ceFinalBit μ = some true) (hcons : ceBridge.consistent ceUnifEnv n μ) :
    ceQueryIdx μ < 2 ^ n ∧ μ = [CeAct.query (ceQueryIdx μ), CeAct.resp true, CeAct.out true] := by
  obtain ⟨k, hk, rfl⟩ := (ceUnifEnv_consistent_iff n hfb).mp hcons
  exact ⟨hk, rfl⟩

private theorem traceBitWeight_ceBridge_calc (n : ℕ) (T : Set (ParamTrace CeAct)) (w : ℝ≥0)
    (hmem : ∀ k < 2 ^ n, ∀ ρ : ℝ≥0,
      (⟨[CeAct.query k, CeAct.resp true, CeAct.out true], ρ, n⟩ : ParamTrace CeAct) ∈ T ↔
        ρ = w) :
    traceBitWeight ceBridge.consistent ceBridge.finalBit T ceUnifEnv n true =
      (2 ^ n : ℝ≥0∞) * (w : ℝ≥0∞) := by
  rw [traceBitWeight_eq_tsum]
  let S := { p : List CeAct × ℝ≥0 //
    (⟨p.1, p.2, n⟩ : ParamTrace CeAct) ∈ T ∧ ceBridge.consistent ceUnifEnv n p.1 ∧
      ceBridge.finalBit p.1 = some true }
  let e : Fin (2 ^ n) ≃ S :=
    { toFun := fun k ↦
        ⟨([CeAct.query k.1, CeAct.resp true, CeAct.out true], w),
          (hmem k.1 k.2 w).mpr rfl,
          (ceUnifEnv_consistent_iff n rfl).mpr ⟨k.1, k.2, rfl⟩, rfl⟩
      invFun := fun p ↦ ⟨ceQueryIdx p.1.1, (ceQueryIdx_lt_of_consistent p.2.2.2 p.2.2.1).1⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun p ↦ by
        obtain ⟨⟨μ, ρ⟩, hpT, hcons, hfb⟩ := p
        obtain ⟨hk, hact⟩ := ceQueryIdx_lt_of_consistent hfb hcons
        have hρ : ρ = w := by
          rw [hact] at hpT
          exact (hmem _ hk ρ).mp hpT
        apply Subtype.ext
        exact Prod.ext hact.symm hρ.symm }
  have hval : ∀ x : Fin (2 ^ n), ((e x).1.2 : ℝ≥0∞) = (w : ℝ≥0∞) := fun _ ↦ rfl
  rw [← e.tsum_eq (fun x : S ↦ (x.1.2 : ℝ≥0∞))]
  simp_rw [hval, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast

private theorem traceBitWeight_ceBridge_trg (n : ℕ) :
    traceBitWeight ceBridge.consistent ceBridge.finalBit
        (ceBridge.trgSem.behav (ceBridge.trgSem.link () .compCommit)) ceUnifEnv n true =
      (2 ^ n : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) ^ (n + 2) : ℝ≥0) : ℝ≥0∞) := by
  refine traceBitWeight_ceBridge_calc n _ ((2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) ^ (n + 2)) fun k _ ρ ↦ ?_
  rw [TraceSemantics.mem_behav, ceBridge.ax_uc_rc_trg]
  simp only [ceBridge, execTraceCe, ceCanonEnv, CeEnv.ofDet, PMF.pure_bind,
    execTraceCeDet_apply_triple, ↓reduceIte, and_self, ceTrgResp, coinPMF_apply, Bool.cond_true]
  constructor
  · rintro ⟨heq, _⟩
    exact ENNReal.coe_injective heq.symm
  · rintro rfl
    exact ⟨rfl, add_pos_of_pos_of_nonneg (by positivity) zero_le⟩

private theorem traceBitWeight_ceBridge_src (n : ℕ) :
    traceBitWeight ceBridge.consistent ceBridge.finalBit
        (ceBridge.srcSem.behav (ceBridge.srcSem.link () .ideal)) ceUnifEnv n true =
      (2 ^ n : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  refine traceBitWeight_ceBridge_calc n _ (2⁻¹ : ℝ≥0) fun k _ ρ ↦ ?_
  rw [TraceSemantics.mem_behav, ceBridge.ax_uc_rc_src]
  simp only [ceBridge, execTraceCe, ceCanonEnv, CeEnv.ofDet, PMF.pure_bind,
    execTraceCeDet_apply_triple, ↓reduceIte, and_self, ceSrcResp, coinPMF_apply, Bool.cond_true]
  constructor
  · rintro ⟨heq, _⟩
    exact ENNReal.coe_injective heq.symm
  · rintro rfl
    exact ⟨rfl, by positivity⟩

/-- On the probabilistic PPT environment `ceUnifEnv`, `traceBitWeight` exceeds `1` and disagrees
with `execT` at `n = 1` (showing `traceBitWeight_behavT_eq_execT` requires `nonProbEnvs`). -/
theorem ceBridge_traceBitWeight_ne_execT :
    ceUnifEnv ∈ ceBridge.pptEnvs ∧
    ceUnifEnv ∉ ceBridge.nonProbEnvs ∧
    traceBitWeight ceBridge.consistent ceBridge.finalBit
        (ceBridge.trgSem.behav (ceBridge.trgSem.link () .compCommit)) ceUnifEnv 1 true ≠
      ceBridge.execT 1 ceUnifEnv () .compCommit true := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h0 := congrArg (fun μ : PMF CeDetEnv ↦ μ ⟨0, id⟩) (hf 1)
    have h1 := congrArg (fun μ : PMF CeDetEnv ↦ μ ⟨1, id⟩) (hf 1)
    have hp0 : ceUnifEnv.dist 1 ⟨0, id⟩ = ((2 ^ 1 : ℝ≥0∞))⁻¹ := by
      change (if (⟨0, id⟩ : CeDetEnv).input < 2 ^ 1 ∧ (⟨0, id⟩ : CeDetEnv).decide = id
        then ((2 ^ 1 : ℝ≥0∞))⁻¹ else 0) = _
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by decide, rfl⟩)
    have hp1 : ceUnifEnv.dist 1 ⟨1, id⟩ = ((2 ^ 1 : ℝ≥0∞))⁻¹ := by
      change (if (⟨1, id⟩ : CeDetEnv).input < 2 ^ 1 ∧ (⟨1, id⟩ : CeDetEnv).decide = id
        then ((2 ^ 1 : ℝ≥0∞))⁻¹ else 0) = _
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by decide, rfl⟩)
    rw [hp0, PMF.pure_apply] at h0
    rw [hp1, PMF.pure_apply] at h1
    split_ifs at h0 with hf0
    · rw [← hf0] at h1
      simp only [CeDetEnv.mk.injEq, Nat.one_ne_zero, false_and, ↓reduceIte] at h1
      exact (ENNReal.inv_ne_zero.mpr (by decide : (2 ^ 1 : ℝ≥0∞) ≠ ⊤)) h1
    · exact (ENNReal.inv_ne_zero.mpr (by decide : (2 ^ 1 : ℝ≥0∞) ≠ ⊤)) h0
  · rw [traceBitWeight_ceBridge_trg]
    intro heq
    have hle : ceBridge.execT 1 ceUnifEnv () .compCommit true ≤ 1 :=
      PMF.coe_le_one (ceBridge.execT 1 ceUnifEnv () .compCommit) true
    rw [← heq] at hle
    have hreal :
        ((2 ^ 1 : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) ^ (1 + 2) : ℝ≥0) : ℝ≥0∞)).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_mul] at hreal
    norm_num [ENNReal.toReal_pow, ENNReal.coe_toReal] at hreal

/-- Counterexample showing that if `compInd` or `statInd` omits `nonProbEnvs` (quantifying over all
PPT or all environments under subset-restriction `traceBitWeight`), then `CompUC` and `StatUC`
still hold for every source program in `ceBridge` (under Axioms 1–4 and `CanonEnvHalts`), while
the unrestricted `compInd`/`statInd` emulation and `CRHC` equivalences (Lemma 2 and Theorem 2)
fail. -/
theorem ceBridge_compUC_statUC_and_unrestricted_fail :
    (∀ P, CompUC ceBridge.srcSem.link ceBridge.trgSem.link
      (· ∈ ceBridge.polySrc) (· ∈ ceBridge.polyTrg) (· ∈ ceBridge.pptEnvs)
      ceBridge.execS ceBridge.execT (protoCompiler P) P) ∧
    (∀ P, StatUC ceBridge.execS ceBridge.execT (protoCompiler P) P) ∧
    CRHC ceBridge.srcSem ceBridge.trgSem ceBridge.consistent ceBridge.finalBit
      (· ∈ ceBridge.pptEnvs) (· ∈ ceBridge.nonProbEnvs)
      (· ∈ ceBridge.polyTrg) (· ∈ ceBridge.polySrc) protoCompiler ∧
    ¬ compInd ceBridge.consistent ceBridge.finalBit (· ∈ ceBridge.pptEnvs) (fun _ ↦ True)
      (ceBridge.trgSem.behav (ceBridge.trgSem.link () .compCommit))
      (ceBridge.srcSem.behav (ceBridge.srcSem.link () .ideal)) ∧
    ¬ statInd ceBridge.consistent ceBridge.finalBit (fun _ ↦ True)
      (ceBridge.trgSem.behav (ceBridge.trgSem.link () .compCommit))
      (ceBridge.srcSem.behav (ceBridge.srcSem.link () .ideal)) := by
  have hcompUC : ∀ P, CompUC ceBridge.srcSem.link ceBridge.trgSem.link
      (· ∈ ceBridge.polySrc) (· ∈ ceBridge.polyTrg) (· ∈ ceBridge.pptEnvs)
      ceBridge.execS ceBridge.execT (protoCompiler P) P := by
    intro P
    rw [compUC_iff]
    cases P with
    | ideal => exact fun _ _ ↦ ⟨(), trivial, fun Z _ ↦ ce_compCommit_ideal_indist Z⟩
    | leaky =>
      refine fun _ _ ↦ ⟨(), trivial, fun Z _ ↦ ?_⟩
      have heq : (fun n ↦ ceBridge.execT n Z () (protoCompiler .leaky)) =
          (fun n ↦ ceBridge.execS n Z () .leaky) := rfl
      rw [heq]
      exact ensembleIndist_refl _
  have hstatUC : ∀ P, StatUC ceBridge.execS ceBridge.execT (protoCompiler P) P := by
    intro P
    rw [statUC_iff]
    cases P with
    | ideal => exact fun _ ↦ ⟨(), fun Z ↦ ce_compCommit_ideal_indist Z⟩
    | leaky =>
      refine fun _ ↦ ⟨(), fun Z ↦ ?_⟩
      have heq : (fun n ↦ ceBridge.execT n Z () (protoCompiler .leaky)) =
          (fun n ↦ ceBridge.execS n Z () .leaky) := rfl
      rw [heq]
      exact ensembleIndist_refl _
  have hcrhc : CRHC ceBridge.srcSem ceBridge.trgSem ceBridge.consistent ceBridge.finalBit
      (· ∈ ceBridge.pptEnvs) (· ∈ ceBridge.nonProbEnvs)
      (· ∈ ceBridge.polyTrg) (· ∈ ceBridge.polySrc) protoCompiler :=
    (ceBridge.crhc_iff_forall_compUC ceBridge_ax3.1 protoCompiler).mpr hcompUC
  have hfail_weight : ¬ WeightIndist
      (fun n ↦ traceBitWeight ceBridge.consistent ceBridge.finalBit
        (ceBridge.trgSem.behav (ceBridge.trgSem.link () .compCommit)) ceUnifEnv n true)
      (fun n ↦ traceBitWeight ceBridge.consistent ceBridge.finalBit
        (ceBridge.srcSem.behav (ceBridge.srcSem.link () .ideal)) ceUnifEnv n true) := by
    rw [weightIndist_iff]
    intro hw
    obtain ⟨N, hN⟩ := hw 1
    obtain ⟨m, hm5, hmN⟩ : ∃ m, 5 ≤ m ∧ N < m := ⟨max N 5 + 1, by omega, by omega⟩
    have hlt := hN m hmN
    rw [traceBitWeight_ceBridge_trg, traceBitWeight_ceBridge_src] at hlt
    have hdiff : ennDiff
        ((2 ^ m : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) ^ (m + 2) : ℝ≥0) : ℝ≥0∞))
        ((2 ^ m : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) = (4⁻¹ : ℝ≥0∞) := by
      have hne1 : ((2 ^ m : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top (by decide)) ENNReal.coe_ne_top
      have hsplit : (2 ^ m : ℝ≥0∞) *
            (((2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) ^ (m + 2) : ℝ≥0) : ℝ≥0∞) =
          (2 ^ m : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) +
            (2 ^ m : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) ^ (m + 2) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_add, mul_add]
      have hpow4 : (2 ^ m : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) ^ (m + 2) : ℝ≥0) : ℝ≥0∞) =
          (4⁻¹ : ℝ≥0∞) := by
        have hcoe : ((2 ^ m : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) ^ (m + 2) : ℝ≥0) : ℝ≥0∞)) =
            (((2 : ℝ≥0) ^ m * (2⁻¹ : ℝ≥0) ^ (m + 2) : ℝ≥0) : ℝ≥0∞) := by
          push_cast; rfl
        rw [hcoe]
        have hnn : (2 : ℝ≥0) ^ m * (2⁻¹ : ℝ≥0) ^ (m + 2) = (4⁻¹ : ℝ≥0) := by
          rw [← NNReal.coe_inj]
          push_cast
          rw [pow_add, ← mul_assoc, ← mul_pow]
          norm_num
        rw [hnn]
        push_cast
        norm_num
      rw [hsplit, hpow4, ennDiff_add_right_self hne1]
    rw [hdiff] at hlt
    have hreal : (4⁻¹ : ℝ≥0∞).toReal < (((m : ℝ≥0∞) ^ 1)⁻¹).toReal :=
      (ENNReal.toReal_lt_toReal (by simp) (by
        rw [ENNReal.inv_ne_top, pow_one]
        exact_mod_cast (by omega : m ≠ 0))).mpr hlt
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, pow_one, ENNReal.toReal_natCast] at hreal
    have hm : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    have hinv : ((m : ℝ))⁻¹ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hm
    linarith
  refine ⟨hcompUC, hstatUC, hcrhc, ?_, ?_⟩
  · rw [compInd_iff]
    intro h
    exact hfail_weight (h ceUnifEnv rfl trivial)
  · rw [statInd_iff]
    intro h
    exact hfail_weight (h ceUnifEnv trivial)

end Papers.arxiv_2401_15041
