module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Künnemann, Marco Patrignani, Ethan
   Cecchetti, "Computationally Bounded Robust Compilation and Universally Composable Security",
   arXiv:2401.15041, https://arxiv.org/abs/2401.15041, DOI:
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
* `CRHC` (and `PRHP CH`) from `RHC` (`protoCompiler_crhc_and_not_rhc`).
* Non-symmetric behavioral refinement `PRHC (· ⊆ ·)` from equality `PRHC Eq` (`main.tex:992-994`).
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
  L_S :=
    { link := fun S F ↦ (S, F)
      sem := fun W m ↦
        execTraceProto (srcResp W.1 W.2) m.secParam (protoCanonEnv m) m.actions =
          (m.prob : ℝ≥0∞) ∧ 0 < m.prob }
  L_T :=
    { link := fun A π ↦ (A, π)
      sem := fun W m ↦
        execTraceProto (trgResp W.1 W.2) m.secParam (protoCanonEnv m) m.actions =
          (m.prob : ℝ≥0∞) ∧ 0 < m.prob }
  isPPT := fun Z ↦ Z.ppt = true
  isNonProb := fun Z ↦ ∃ d : DetEnv, Z.dist = PMF.pure d
  polyS := fun W ↦ W.1 = .poly
  polyT := fun W ↦ W.1 = .poly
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
    (∃ Z : ProtoEnv, protoBridge.isPPT Z ∧ ¬ protoBridge.isNonProb Z) ∧
    (∃ Z : ProtoEnv, ¬ protoBridge.isPPT Z ∧ protoBridge.isNonProb Z) := by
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
    CompUC protoBridge.L_S.link protoBridge.L_T.link
      protoBridge.polyS protoBridge.polyT protoBridge.isPPT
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
    CRHC protoBridge.L_S protoBridge.L_T protoBridge.consistent protoBridge.finalBit
      protoBridge.isPPT protoBridge.isNonProb protoBridge.polyT protoBridge.polyS protoCompiler ∧
    ¬ RHC protoBridge.L_S protoBridge.L_T protoCompiler := by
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
    { link := fun _ _ ↦ (), sem := fun _ _ ↦ True }
  let L_T : TraceSemantics Unit Unit Unit Bool :=
    { link := fun _ _ ↦ (), sem := fun _ b ↦ b = true }
  refine ⟨L_S, L_T, id, ?_, ?_, ?_⟩
  · rw [prhc_iff]
    intro _ _ _
    refine ⟨(), trivial, fun _ _ ↦ (TraceSemantics.mem_behav L_S).mpr trivial⟩
  · rw [prhc_iff]
    intro h
    obtain ⟨_, _, heq⟩ := h () () trivial
    have hmem : false ∈ L_S.behav (L_S.link () ()) := (TraceSemantics.mem_behav L_S).mpr trivial
    rw [← heq, TraceSemantics.mem_behav] at hmem
    exact Bool.false_ne_true hmem
  · rw [prhc_iff]
    intro h
    obtain ⟨_, _, hsup⟩ := h () () trivial
    have hmem : false ∈ L_T.behav (L_T.link () ()) :=
      hsup ((TraceSemantics.mem_behav L_S).mpr trivial)
    rw [TraceSemantics.mem_behav] at hmem
    exact Bool.false_ne_true hmem

end Papers.arxiv_2401_15041
