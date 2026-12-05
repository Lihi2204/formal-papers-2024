module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Sedghighadikolaei, Attila A Yavuz,
   "Fast and Post-Quantum Authentication for Real-time Next Generation Networks with Bloom
   Filter", arXiv:2409.10813, https://arxiv.org/abs/2409.10813. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10813.Defs
public import Papers.arxiv_2409_10813.OhbfAnalysis
public import Papers.arxiv_2409_10813.SecurityReduction
public import CslibFrontier.Crypto.Computational.OneTimeSignature.ContainmentFree
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization-Note Counterexamples for `TVPD-HORS` (`arXiv:2409.10813`)

This module proves concrete, unconditional counterexamples (under standard Lean axioms) backing
the formalization notes in `Papers/arxiv_2409_10813/README.md` (`## Formalization Notes`):

1. **Omitted distinctness in Definition 4 (`main.tex:287`)**: without `M_{r+1} ∉ {M_1, ..., M_r}`,
   `rsrLiteralExperiment` succeeds with probability `1` for every hash function.
2. **Equality `=` vs. union bound `≤` in Theorem 1 (`main.tex:648-652`)**: `InSec^{OEU-CMA}` is a
   probability `≤ 1` and equals `0` outside the valid time window, whereas the four-term sum can
   strictly exceed it (and exceed `1`).
3. **Non-adaptive Definition 5 `OHBF` (`CR` + `OW` without signing-query reveal) is insufficient
   for `OEU-CMA` (`main.tex:302-321, 644-653`)**: setting `h(s, i) = h₀(s) mod M + i · M`
   (where `M = ∏ n_j`) makes `h` injective across slot indices `i`, preserves literal Definition 5
   `CR` and `OW` identically against all public-`h` adversaries, and makes `RSR`, `SPR`, `OHBF-CR`,
   and `OHBF-OW` all `Negligible` in an unconditional random-function asymptotic family (using
   `Cslib.Crypto.OneTimeSignature.horsSet`), yet admits a 1-query replay forger winning `OEU-CMA`
   with probability `1`.
4. **Random-input `SPR` + `StrictRSR` does not prevent chosen-message collisions
   (`main.tex:293-297, 658-660`)**: introducing a single colliding pair `(m₀, m₁)` into an
   injective index map keeps `StrictRSR = 0` and `SPR ≤ 2 / 2^(κ+2)` (negligible), yet breaks
   `OEU-CMA` with probability `1`.
5. **Sign typo `-p` in proof prose (`main.tex:662`)**: `(1 - (∏ exp(-t/n_j))^(1/p))^(-p) > 1`.

## Main results

* `Papers.arxiv_2409_10813.not_rsr_without_distinctness`
* `Papers.arxiv_2409_10813.not_oeuCma_eq_sum_expired`
* `Papers.arxiv_2409_10813.ohbf_replay_preserves_cr_ow`,
  `Papers.arxiv_2409_10813.replayForger_succProbability_eq_one`,
  `Papers.arxiv_2409_10813.randomOhbfOwGame_succProbability`,
  `Papers.arxiv_2409_10813.randomOhbfCrGame_succProbability_le`,
  `Papers.arxiv_2409_10813.asymptotic_nonadaptive_ohbf_counterexample`
* `Papers.arxiv_2409_10813.asymptotic_spr_strictRsr_counterexample`
* `Papers.arxiv_2409_10813.prose_neg_exp_gt_one`
-/

public section

namespace Papers.arxiv_2409_10813

open Cslib Cslib.Crypto Cslib.BitString Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Omitted distinctness in literal Definition 4 (`main.tex:287`) -/

/-- Counterexample to literal Definition 4 (`main.tex:287`): without requiring
`M_{r+1} ∉ {M_1, ..., M_r}`, repeating any single message `x₀` wins `rsrLiteralExperiment` with
probability `1` for every `r ≥ 1` and every hash index map `idxMap`. -/
theorem not_rsr_without_distinctness {X : Type} {k t r : ℕ} (hr : 0 < r)
    (idxMap : X → Fin k → Fin t) (x₀ : X) :
    (rsrLiteralExperiment r idxMap (pure (fun _ => x₀, x₀))).succProbability = 1 := by
  have heval : ProbComp.eval (rsrLiteralExperiment r idxMap (pure (fun _ => x₀, x₀))) =
      PMF.pure true := by
    rw [eval_rsrLiteralExperiment, ProbComp.eval_pure, PMF.pure_bind]
    have hwin : rsrWinLiteral r idxMap (fun _ => x₀) x₀ = true := by
      rw [rsrWinLiteral_eq_true_iff]
      intro y hy
      exact Finset.mem_biUnion.2 ⟨⟨0, hr⟩, Finset.mem_univ _, hy⟩
    rw [hwin]
  simp only [Experiment.succProbability, heval, Game.succProbability]
  simp

/-! ### 2. Strict inequality vs. literal `=` in Theorem 1 (`main.tex:648-652`) -/

/-- Counterexample to literal equality `=` in Theorem 1 (`main.tex:648-652`): in time-valid mode
outside `[T_0, T_0 + T_Δ]`, `OEU-CMA` success probability is `0` for every forger, whereas even a
trivial constant guess achieves positive `OHBF-OW` success probability `1 / 2^l > 0`. -/
theorem not_oeuCma_eq_sum_expired (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ) {tVer : ℕ}
    (hexp : timeValid P.timeCfg tVer = false)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    (oeuCmaExperiment (tvpdHorsScheme P h idxMap tSign tVer) A).succProbability <
      (ohbfOwExperiment P h (fun _ => pure (fun _ => false, ⟨0, P.hors.ht⟩))).succProbability := by
  rw [succProbability_oeuCma_eq_zero_of_expired P h idxMap tSign hexp A]
  have hpos : (0 : ℝ≥0) <
      (ohbfOwExperiment P h (fun _ => pure (fun _ => false, ⟨0, P.hors.ht⟩))).succProbability := by
    simp only [Experiment.succProbability, Game.succProbability]
    rw [eval_ohbfOwExperiment, eval_tvpdHorsKeyGen, PMF.bind_map]
    let hzero_sk : TvpdHorsSecretKey P := fun _ _ => false
    have hmem : true ∈ ((PMF.uniformOfFintype (TvpdHorsSecretKey P)).bind fun sk =>
        (ProbComp.eval (pure (fun _ => false, ⟨0, P.hors.ht⟩))).bind fun cand =>
          PMF.pure (decide (cand.1 = sk cand.2) &&
            ohbfCheck h (ohbfInsertFin P.ohbf h fun i => (sk i, i)) cand)).support := by
      rw [PMF.mem_support_bind_iff]
      refine ⟨hzero_sk, PMF.mem_support_uniformOfFintype _, ?_⟩
      simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.mem_support_pure_iff]
      have hchk : ohbfCheck h (ohbfInsertFin P.ohbf h fun i => (hzero_sk i, i))
          (fun _ => false, ⟨0, P.hors.ht⟩) = true :=
        ohbfCheck_insertFin_of_mem P.ohbf h (fun i => (hzero_sk i, i)) ⟨0, P.hors.ht⟩
      simp [hzero_sk, hchk]
    have hne : ((PMF.uniformOfFintype (TvpdHorsSecretKey P)).bind fun sk =>
        (ProbComp.eval (pure (fun _ => false, ⟨0, P.hors.ht⟩))).bind fun cand =>
          PMF.pure (decide (cand.1 = sk cand.2) &&
            ohbfCheck h (ohbfInsertFin P.ohbf h fun i => (sk i, i)) cand)) true ≠ 0 :=
      (PMF.mem_support_iff _ _).1 hmem
    exact ENNReal.toNNReal_pos hne (PMF.apply_ne_top _ _)
  exact hpos

/-! ### 3. Replay Attack Breaking Non-Adaptive Definition 5 Sufficiency (`main.tex:302-321, 644`) -/

/-- Slot-injective, partition-invariant `OHBF` hash construction:
`h(s, i) = h₀(s) mod M + i · M`, where `M = ∏ n_j`. Its raw outputs are injective in the slot
index `i`, yet its residues modulo every partition size `n_j` depend only on `h₀(s)`. -/
def replayOhbfHash (P : OhbfParams) {l t : ℕ} (h₀ : Cslib.BitString l → ℕ) :
    Cslib.BitString l × Fin t → ℕ :=
  fun u => h₀ u.1 % ohbfModulus P + u.2.val * ohbfModulus P

/-- Raw outputs of `replayOhbfHash` distinguish every pair of distinct slot indices `i₁ ≠ i₂`. -/
theorem replayOhbfHash_index_injective (P : OhbfParams) {l t : ℕ} (h₀ : Cslib.BitString l → ℕ)
    {s₁ s₂ : Cslib.BitString l} {i₁ i₂ : Fin t}
    (heq : replayOhbfHash P h₀ (s₁, i₁) = replayOhbfHash P h₀ (s₂, i₂)) : i₁ = i₂ := by
  have hM : 0 < ohbfModulus P := ohbfModulus_pos P
  have hdiv : replayOhbfHash P h₀ (s₁, i₁) / ohbfModulus P =
      replayOhbfHash P h₀ (s₂, i₂) / ohbfModulus P := congrArg (· / ohbfModulus P) heq
  simp only [replayOhbfHash, Nat.add_mul_div_right _ _ hM,
    Nat.div_eq_of_lt (Nat.mod_lt _ hM), zero_add] at hdiv
  exact Fin.ext hdiv

/-- Modulo every partition size `n_j`, `replayOhbfHash P h₀ (s, i)` agrees with `h₀ s`. -/
theorem replayOhbfHash_mod_eq (P : OhbfParams) {l t : ℕ} (h₀ : Cslib.BitString l → ℕ)
    (u : Cslib.BitString l × Fin t) (j : Fin P.p) :
    replayOhbfHash P h₀ u % P.partSize j = h₀ u.1 % P.partSize j := by
  have hdvd : P.partSize j ∣ ohbfModulus P := partSize_dvd_ohbfModulus P j
  have h1 : (h₀ u.1 % ohbfModulus P + u.2.val * ohbfModulus P) % P.partSize j =
      (h₀ u.1 % ohbfModulus P) % P.partSize j := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, mul_zero, Nat.zero_mod, add_zero,
      Nat.mod_mod]
  rw [replayOhbfHash, h1, Nat.mod_mod_of_dvd _ hdvd]

/-- **Computational public-`h` transfer**: replacing `(s, i) ↦ h₀ s` with the slot-injective hash
`replayOhbfHash P.ohbf h₀` leaves both literal Definition 5 experiments (`ohbfCrExperiment`,
`ohbfOwExperiment`) completely identical for every adversary `B`. -/
theorem ohbf_replay_preserves_cr_ow (P : TvpdHorsParams)
    (h₀ : Cslib.BitString P.hors.l → ℕ) (B : OhbfAdversary P) :
    ohbfCrExperiment P (replayOhbfHash P.ohbf h₀) B =
      ohbfCrExperiment P (fun u => h₀ u.1) B ∧
    ohbfOwExperiment P (replayOhbfHash P.ohbf h₀) B =
      ohbfOwExperiment P (fun u => h₀ u.1) B :=
  ⟨ohbfCrExperiment_congr_mod P (replayOhbfHash_mod_eq P.ohbf h₀) B,
   ohbfOwExperiment_congr_mod P (replayOhbfHash_mod_eq P.ohbf h₀) B⟩

/-- One-query replay forger: queries `m₀` once to obtain `σ₀`, takes its first revealed secret
string `s_rep = σ₀.elems 0`, and outputs `(m₁, ({s_rep, ..., s_rep}, 0))`. -/
def replayForger (P : TvpdHorsParams) {M : Type} (m₀ m₁ : M) :
    Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P)) := fun _ => do
  let σOpt ← ProbOracleComp.query m₀
  match σOpt with
  | none => return (m₁, none)
  | some σ => return (m₁, some ⟨fun _ => σ.elems ⟨0, P.hors.hk⟩, 0⟩)

/-- **Universal 1-query `OEU-CMA` forgery against `replayOhbfHash`**: for ANY `h₀`, whenever
`m₁ ≠ m₀`, timestamps are valid, and `idxMap (m₀, 0)`, `idxMap (m₁, 0)` are injective,
`replayForger` wins `OEU-CMA` with probability `1`. -/
theorem replayForger_succProbability_eq_one (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    (h₀ : Cslib.BitString P.hors.l → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ)
    (m₀ m₁ : M) (hne : m₁ ≠ m₀)
    (htSign : timeValid P.timeCfg tSign = true) (htVer : timeValid P.timeCfg tVer = true)
    (hinj₀ : Function.Injective (idxMap (m₀, 0)))
    (hinj₁ : Function.Injective (idxMap (m₁, 0))) :
    (oeuCmaExperiment (tvpdHorsScheme P (replayOhbfHash P.ohbf h₀) idxMap tSign tVer)
      (replayForger P m₀ m₁)).succProbability = 1 := by
  have heval :
      ProbComp.eval
        (oeuCmaExperiment (tvpdHorsScheme P (replayOhbfHash P.ohbf h₀) idxMap tSign tVer)
          (replayForger P m₀ m₁)) = PMF.pure true := by
    rw [eval_oeuCmaExperiment, tvpdHorsScheme_keyGen, eval_tvpdHorsKeyGen, PMF.bind_map]
    have hfind₀ : tvpdHorsFindCtr idxMap m₀ = some 0 := tvpdHorsFindCtr_eq_some_zero hinj₀
    have hconst : ∀ sk : TvpdHorsSecretKey P,
        (ProbComp.eval ((replayForger P m₀ m₁ (ohbfInsertFin P.ohbf (replayOhbfHash P.ohbf h₀)
            fun i => (sk i, i))).runLogWith
          ((Signer.ofSign
            (tvpdHorsScheme P (replayOhbfHash P.ohbf h₀) idxMap tSign tVer).sign).oneTime
            sk))).map
          (fun ⟨⟨m, σ⟩, log⟩ =>
            (tvpdHorsScheme P (replayOhbfHash P.ohbf h₀) idxMap tSign tVer).verify
              (ohbfInsertFin P.ohbf (replayOhbfHash P.ohbf h₀) fun i => (sk i, i)) m σ &&
              freshMessage m σ log) = PMF.pure true := by
      intro sk
      have hsign₀ : tvpdHorsSign P idxMap tSign sk m₀ =
          some ⟨fun j => sk (idxMap (m₀, 0) j), 0⟩ :=
        (tvpdHorsSign_eq_some_iff P idxMap tSign sk m₀ _).2 ⟨htSign, hfind₀, rfl⟩
      simp only [replayForger, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure, ProbOracleComp.logOracle_run, Signer.oneTime_nil, Signer.ofSign_apply,
        tvpdHorsScheme_sign, hsign₀, List.nil_append, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, tvpdHorsScheme_verify, tvpdHorsVerify_some]
      have hfresh : freshMessage m₁
          (some (TvpdHorsSig.mk (fun _ => sk (idxMap (m₀, 0) ⟨0, P.hors.hk⟩)) 0))
          [(m₀, some (TvpdHorsSig.mk (fun j => sk (idxMap (m₀, 0) j)) 0))] = true := by
        simp [freshMessage, hne]
      have hver : tvpdHorsVerifySig P (replayOhbfHash P.ohbf h₀) idxMap tVer
          (ohbfInsertFin P.ohbf (replayOhbfHash P.ohbf h₀) fun i => (sk i, i)) m₁
          ⟨fun _ => sk (idxMap (m₀, 0) ⟨0, P.hors.hk⟩), 0⟩ = true := by
        rw [tvpdHorsVerifySig_eq_true_iff]
        refine ⟨htVer, hinj₁, fun j => ?_⟩
        rw [ohbfCheck_insertFin_iff]
        intro r
        refine ⟨idxMap (m₀, 0) ⟨0, P.hors.hk⟩, ?_⟩
        rw [replayOhbfHash_mod_eq, replayOhbfHash_mod_eq]
      rw [hver, hfresh]
      rfl
    simp only [Function.comp_def, hconst, PMF.bind_const]
  simp only [Experiment.succProbability, heval, Game.succProbability]
  simp

/-! ### Unconditional Random-Function Family Bounds for `OHBF-OW` and `OHBF-CR` -/

/-- Random-function family `OHBF-OW` game: draw `h₀ : BitString l → Fin M` uniformly at random,
build `h = replayOhbfHash P.ohbf (fun s => (h₀ s).val)`, and run `ohbfOwExperiment P h B`. -/
noncomputable def randomOhbfOwGame (P : TvpdHorsParams) (B : OhbfAdversary P) : Game :=
  let _ : Nonempty (Fin (ohbfModulus P.ohbf)) := ⟨⟨0, ohbfModulus_pos P.ohbf⟩⟩
  (PMF.uniformOfFintype (Cslib.BitString P.hors.l → Fin (ohbfModulus P.ohbf))).bind fun h₀ =>
    ProbComp.eval (ohbfOwExperiment P (replayOhbfHash P.ohbf fun s => (h₀ s).val) B)

/-- Random-function family `OHBF-CR` game: draw `h₀ : BitString l → Fin M` uniformly at random,
build `h = replayOhbfHash P.ohbf (fun s => (h₀ s).val)`, and run `ohbfCrExperiment P h B`. -/
noncomputable def randomOhbfCrGame (P : TvpdHorsParams) (B : OhbfAdversary P) : Game :=
  let _ : Nonempty (Fin (ohbfModulus P.ohbf)) := ⟨⟨0, ohbfModulus_pos P.ohbf⟩⟩
  (PMF.uniformOfFintype (Cslib.BitString P.hors.l → Fin (ohbfModulus P.ohbf))).bind fun h₀ =>
    ProbComp.eval (ohbfCrExperiment P (replayOhbfHash P.ohbf fun s => (h₀ s).val) B)

/-- Random-function family `TVPD-HORS` `OEU-CMA` game over uniform `h₀`. -/
noncomputable def randomTvpdHorsOeuCmaGame (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) : Game :=
  let _ : Nonempty (Fin (ohbfModulus P.ohbf)) := ⟨⟨0, ohbfModulus_pos P.ohbf⟩⟩
  (PMF.uniformOfFintype (Cslib.BitString P.hors.l → Fin (ohbfModulus P.ohbf))).bind fun h₀ =>
    ProbComp.eval
      (oeuCmaExperiment
        (tvpdHorsScheme P (replayOhbfHash P.ohbf fun s => (h₀ s).val) idxMap tSign tVer) A)

/-- Bitwise XOR on fixed-length bit strings. -/
private def xorBitString {l : ℕ} (a b : Cslib.BitString l) : Cslib.BitString l :=
  fun i => xor (a i) (b i)

private theorem xorBitString_involutive {l : ℕ} (c : Cslib.BitString l) :
    Function.Involutive (xorBitString c) := by
  intro a
  funext i
  simp only [xorBitString]
  cases c i <;> cases a i <;> rfl

private theorem xorBitString_eq_iff {l : ℕ} (a b c : Cslib.BitString l) :
    xorBitString c a = b ↔ c = xorBitString a b := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [xorBitString] at hi ⊢
    revert hi
    generalize c i = x
    generalize a i = y
    generalize b i = z
    cases x <;> cases y <;> cases z <;> decide
  · intro h
    subst h
    funext i
    simp only [xorBitString]
    cases a i <;> cases b i <;> rfl

/-- Exact XOR-shift symmetry: for any `B : OhbfAdversary P` and any fixed target index function
`pick : Cslib.BitString l × Fin t → Fin t`, the probability under uniform `(h₀, sk)` that
`s' = sk (pick (s', i'))` is identically `1 / 2^l`. -/
private theorem prob_eq_secret_under_randomOhbf (P : TvpdHorsParams) (B : OhbfAdversary P)
    (pick : Cslib.BitString P.hors.l × Fin P.hors.t → Fin P.hors.t) :
    let _ : Nonempty (Fin (ohbfModulus P.ohbf)) := ⟨⟨0, ohbfModulus_pos P.ohbf⟩⟩
    (((PMF.uniformOfFintype (Cslib.BitString P.hors.l → Fin (ohbfModulus P.ohbf))).bind fun h₀ =>
      (PMF.uniformOfFintype (TvpdHorsSecretKey P)).bind fun sk =>
        (ProbComp.eval (B (ohbfInsertFin P.ohbf (fun u : Cslib.BitString P.hors.l × Fin P.hors.t =>
            (h₀ u.1).val) (fun i => (sk i, i))))).bind fun cand =>
          PMF.pure (decide (cand.1 = sk (pick cand)))) true) =
      ((2 : ℝ≥0∞) ^ P.hors.l)⁻¹ := by
  let _ : Nonempty (Fin (ohbfModulus P.ohbf)) := ⟨⟨0, ohbfModulus_pos P.ohbf⟩⟩
  set M := ohbfModulus P.ohbf
  set H := Cslib.BitString P.hors.l → Fin M
  set SK := TvpdHorsSecretKey P
  set pkOf : H → SK → TvpdHorsPublicKey P := fun h₀ sk =>
    ohbfInsertFin P.ohbf (fun u : Cslib.BitString P.hors.l × Fin P.hors.t => (h₀ u.1).val)
      (fun i => (sk i, i))
  set lhs :=
    ((PMF.uniformOfFintype H).bind fun h₀ =>
      (PMF.uniformOfFintype SK).bind fun sk =>
        (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
          PMF.pure (decide (cand.1 = sk (pick cand)))) true
  -- For any shift `c : BitString l`, reindexing `(h₀, sk) ↦ (h₀ ∘ (xor c), xor c ∘ sk)` fixes `pk`.
  have hshift : ∀ c : Cslib.BitString P.hors.l,
      lhs = ((PMF.uniformOfFintype H).bind fun h₀ =>
        (PMF.uniformOfFintype SK).bind fun sk =>
          (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
            PMF.pure (decide (cand.1 = xorBitString c (sk (pick cand))))) true := by
    intro c
    let eH : H ≃ H :=
      { toFun := fun h₀ s => h₀ (xorBitString c s)
        invFun := fun h₀ s => h₀ (xorBitString c s)
        left_inv := fun h₀ => funext fun s => by dsimp only; rw [xorBitString_involutive]
        right_inv := fun h₀ => funext fun s => by dsimp only; rw [xorBitString_involutive] }
    let eSK : SK ≃ SK :=
      { toFun := fun sk i => xorBitString c (sk i)
        invFun := fun sk i => xorBitString c (sk i)
        left_inv := fun sk => funext fun i => xorBitString_involutive c (sk i)
        right_inv := fun sk => funext fun i => xorBitString_involutive c (sk i) }
    have hpk_inv : ∀ h₀ sk, pkOf (eH h₀) (eSK sk) = pkOf h₀ sk := by
      intro h₀ sk
      change ohbfInsertFin P.ohbf (fun u : Cslib.BitString P.hors.l × Fin P.hors.t =>
          (h₀ (xorBitString c u.1)).val) (fun i => (xorBitString c (sk i), i)) =
        ohbfInsertFin P.ohbf (fun u : Cslib.BitString P.hors.l × Fin P.hors.t =>
          (h₀ u.1).val) (fun i => (sk i, i))
      funext j idx
      simp only [ohbfInsertFin_apply]
      congr 1
      exact propext (exists_congr fun i => by rw [xorBitString_involutive])
    change ((PMF.uniformOfFintype H).bind _) true = _
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv eH, PMF.bind_map]
    refine congrArg (fun p : PMF Bool => p true) ?_
    refine congrArg (PMF.bind (PMF.uniformOfFintype H)) (funext fun h₀ => ?_)
    conv_lhs =>
      dsimp only [Function.comp_def]
      rw [← PMF.uniformOfFintype_map_equiv eSK, PMF.bind_map]
    refine congrArg (PMF.bind (PMF.uniformOfFintype SK)) (funext fun sk => ?_)
    simp only [Function.comp_def, hpk_inv]
    rfl
  -- Average `hshift c` over all `c : BitString l` (size `2^l`).
  have havg : (Fintype.card (Cslib.BitString P.hors.l) : ℝ≥0∞) * lhs = 1 := by
    calc
      (Fintype.card (Cslib.BitString P.hors.l) : ℝ≥0∞) * lhs
          = ∑ c : Cslib.BitString P.hors.l, lhs := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ c : Cslib.BitString P.hors.l,
            ((PMF.uniformOfFintype H).bind fun h₀ =>
              (PMF.uniformOfFintype SK).bind fun sk =>
                (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
                  PMF.pure (decide (cand.1 = xorBitString c (sk (pick cand))))) true := by
            refine Finset.sum_congr rfl fun c _ => hshift c
      _ = ∑ h₀ : H, (PMF.uniformOfFintype H h₀) *
            ∑ sk : SK, (PMF.uniformOfFintype SK sk) *
              ∑ cand : Cslib.BitString P.hors.l × Fin P.hors.t,
                (ProbComp.eval (B (pkOf h₀ sk)) cand) *
                  ∑ c : Cslib.BitString P.hors.l,
                    (PMF.pure (decide (cand.1 = xorBitString c (sk (pick cand))))) true := by
            simp only [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₀ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun sk _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ h₀ : H, (PMF.uniformOfFintype H h₀) *
            ∑ sk : SK, (PMF.uniformOfFintype SK sk) *
              ∑ cand : Cslib.BitString P.hors.l × Fin P.hors.t,
                (ProbComp.eval (B (pkOf h₀ sk)) cand) * 1 := by
            refine Finset.sum_congr rfl fun h₀ _ => congrArg _ ?_
            refine Finset.sum_congr rfl fun sk _ => congrArg _ ?_
            refine Finset.sum_congr rfl fun cand _ => congrArg _ ?_
            have huniq : ∀ c : Cslib.BitString P.hors.l,
                (PMF.pure (decide (cand.1 = xorBitString c (sk (pick cand))))) true =
                  if c = xorBitString (sk (pick cand)) cand.1 then 1 else 0 := by
              intro c
              by_cases hc : c = xorBitString (sk (pick cand)) cand.1
              · have heq : cand.1 = xorBitString c (sk (pick cand)) :=
                  ((xorBitString_eq_iff (sk (pick cand)) cand.1 c).2 hc).symm
                conv_lhs => rw [heq]
                simp only [decide_true, PMF.pure_apply_self]
                symm
                exact ite_eq_left_iff.2 fun h => (h hc).elim
              · have hne : cand.1 ≠ xorBitString c (sk (pick cand)) := fun h =>
                  hc ((xorBitString_eq_iff (sk (pick cand)) cand.1 c).1 h.symm)
                simp only [decide_eq_false hne, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
                symm
                exact ite_eq_right_iff.2 fun h => (hc h).elim
            simp [huniq]
      _ = 1 := by
            have hsum1 : ∀ {α : Type} [Fintype α] (p : PMF α), ∑ a : α, p a = 1 :=
              fun p => (tsum_fintype p).symm.trans p.tsum_coe
            simp only [mul_one, hsum1]
  have hcard : (Fintype.card (Cslib.BitString P.hors.l) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ P.hors.l := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard] at havg
  have hne0 : ((2 : ℝ≥0∞) ^ P.hors.l) ≠ 0 := by positivity
  have hnetop : ((2 : ℝ≥0∞) ^ P.hors.l) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have hinv := congrArg (((2 : ℝ≥0∞) ^ P.hors.l)⁻¹ * ·) havg
  rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul, mul_one] at hinv
  exact hinv

/-- **Exact `OHBF-OW` probability under uniform random `h₀`**: for EVERY adversary
`B : OhbfAdversary P`, `(randomOhbfOwGame P B).succProbability = 1 / 2^l`. -/
theorem randomOhbfOwGame_succProbability (P : TvpdHorsParams) (B : OhbfAdversary P) :
    ((randomOhbfOwGame P B).succProbability : ℝ) = ((2 : ℝ) ^ P.hors.l)⁻¹ := by
  let _ : Nonempty (Fin (ohbfModulus P.ohbf)) := ⟨⟨0, ohbfModulus_pos P.ohbf⟩⟩
  have hval : (randomOhbfOwGame P B) true = ((2 : ℝ≥0∞) ^ P.hors.l)⁻¹ := by
    have hmod : ∀ h₀ : Cslib.BitString P.hors.l → Fin (ohbfModulus P.ohbf),
        ohbfOwExperiment P (replayOhbfHash P.ohbf fun s => (h₀ s).val) B =
          ohbfOwExperiment P (fun u => (h₀ u.1).val) B :=
      fun h₀ => (ohbf_replay_preserves_cr_ow P (fun s => (h₀ s).val) B).2
    have heq : randomOhbfOwGame P B =
        (PMF.uniformOfFintype (Cslib.BitString P.hors.l → Fin (ohbfModulus P.ohbf))).bind
          fun h₀ => (PMF.uniformOfFintype (TvpdHorsSecretKey P)).bind fun sk =>
            (ProbComp.eval (B (ohbfInsertFin P.ohbf
                (fun u : Cslib.BitString P.hors.l × Fin P.hors.t => (h₀ u.1).val)
                (fun i => (sk i, i))))).bind fun cand =>
              PMF.pure (decide (cand.1 = sk cand.2)) := by
      simp only [randomOhbfOwGame, hmod, eval_ohbfOwExperiment, eval_tvpdHorsKeyGen, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun h₀ => ?_)
      refine congrArg (PMF.bind _) (funext fun sk => ?_)
      refine congrArg (PMF.bind _) (funext fun cand => ?_)
      by_cases he : cand.1 = sk cand.2
      · have hchk : ohbfCheck (fun u : Cslib.BitString P.hors.l × Fin P.hors.t => (h₀ u.1).val)
            (ohbfInsertFin P.ohbf
              (fun u : Cslib.BitString P.hors.l × Fin P.hors.t => (h₀ u.1).val)
              (fun i => (sk i, i))) cand = true := by
          have : cand = (sk cand.2, cand.2) := Prod.ext he rfl
          rw [this]
          exact ohbfCheck_insertFin_of_mem P.ohbf _ _ cand.2
        simp [he, hchk]
      · simp [he]
    rw [heq]
    exact prob_eq_secret_under_randomOhbf P B Prod.snd
  simp only [Game.succProbability, hval, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- **Upper bound on `OHBF-CR` under uniform random `h₀`**: for EVERY adversary
`B : OhbfAdversary P`,
`(randomOhbfCrGame P B).succProbability ≤ t / 2^l + exactOhbfFpp t P.ohbf`. -/
theorem randomOhbfCrGame_succProbability_le (P : TvpdHorsParams) (B : OhbfAdversary P) :
    ((randomOhbfCrGame P B).succProbability : ℝ) ≤
      (P.hors.t : ℝ) / (2 : ℝ) ^ P.hors.l + exactOhbfFpp P.hors.t P.ohbf := by
  let _ : Nonempty (Fin (ohbfModulus P.ohbf)) := ⟨⟨0, ohbfModulus_pos P.ohbf⟩⟩
  set M := ohbfModulus P.ohbf
  set H := Cslib.BitString P.hors.l → Fin M
  set SK := TvpdHorsSecretKey P
  set pkOf : H → SK → TvpdHorsPublicKey P := fun h₀ sk =>
    ohbfInsertFin P.ohbf (fun u : Cslib.BitString P.hors.l × Fin P.hors.t => (h₀ u.1).val)
      (fun i => (sk i, i))
  set μ : PMF (H × SK × (Cslib.BitString P.hors.l × Fin P.hors.t)) :=
    (PMF.uniformOfFintype H).bind fun h₀ =>
      (PMF.uniformOfFintype SK).bind fun sk =>
        (ProbComp.eval (B (pkOf h₀ sk))).map fun cand => (h₀, sk, cand)
  have hcr_eq : randomOhbfCrGame P B =
      μ.bind fun ⟨h₀, sk, cand⟩ =>
        PMF.pure (decide (cand.1 ≠ sk cand.2) &&
          ohbfCheck (fun u : Cslib.BitString P.hors.l × Fin P.hors.t => (h₀ u.1).val)
            (pkOf h₀ sk) cand) := by
    have hmod : ∀ h₀ : H,
        ohbfCrExperiment P (replayOhbfHash P.ohbf fun s => (h₀ s).val) B =
          ohbfCrExperiment P (fun u => (h₀ u.1).val) B :=
      fun h₀ => (ohbf_replay_preserves_cr_ow P (fun s => (h₀ s).val) B).1
    simp only [randomOhbfCrGame, hmod, eval_ohbfCrExperiment, eval_tvpdHorsKeyGen, PMF.bind_map,
      μ, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun h₀ => ?_)
    refine congrArg (PMF.bind _) (funext fun sk => ?_)
    rfl
  -- Split into Event A (`∃ j, cand.1 = sk j`) and Event B (`(∀ j, cand.1 ≠ sk j) ∧ ohbfCheck`).
  set gA : H × SK × (Cslib.BitString P.hors.l × Fin P.hors.t) → Bool :=
    fun ⟨_, sk, cand⟩ => decide (∃ j : Fin P.hors.t, cand.1 = sk j)
  set gB : H × SK × (Cslib.BitString P.hors.l × Fin P.hors.t) → Bool :=
    fun ⟨h₀, sk, cand⟩ =>
      decide (∀ j : Fin P.hors.t, cand.1 ≠ sk j) &&
        ohbfCheck (fun u : Cslib.BitString P.hors.l × Fin P.hors.t => (h₀ u.1).val)
          (pkOf h₀ sk) cand
  have hsplit : (randomOhbfCrGame P B).succProbability ≤
      Game.succProbability (μ.bind fun x => PMF.pure (gA x)) +
      Game.succProbability (μ.bind fun x => PMF.pure (gB x)) := by
    rw [hcr_eq]
    refine Game.succProbability_bind_pure_le_add μ fun ⟨h₀, sk, cand⟩ _ hwin => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
    by_cases hex : ∃ j : Fin P.hors.t, cand.1 = sk j
    · left; simp [gA, hex]
    · right
      have hall : ∀ j : Fin P.hors.t, cand.1 ≠ sk j := fun j hj => hex ⟨j, hj⟩
      simp [gB, hall, hwin.2]
  -- Bound Event A by `t / 2^l` via union bound over `j : Fin t`.
  have hboundA : (Game.succProbability (μ.bind fun x => PMF.pure (gA x)) : ℝ) ≤
      (P.hors.t : ℝ) / (2 : ℝ) ^ P.hors.l := by
    have hA_le : (μ.bind fun x => PMF.pure (gA x)) true ≤
        ∑ j : Fin P.hors.t, (μ.bind fun x => PMF.pure (decide (x.2.2.1 = x.2.1 j))) true := by
      simp only [PMF.bind_apply, tsum_fintype]
      rw [← Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hex : ∃ j : Fin P.hors.t, x.2.2.1 = x.2.1 j
      · rcases hex with ⟨j₀, hj₀⟩
        have h1 : (PMF.pure (gA x)) true = 1 := by
          have hex' : ∃ j : Fin P.hors.t, x.2.2.1 = x.2.1 j := ⟨j₀, hj₀⟩
          simp [gA, hex']
        rw [h1]
        have hsingle : (1 : ℝ≥0∞) ≤
            (PMF.pure (decide (x.2.2.1 = x.2.1 j₀))) true := by simp [hj₀]
        exact hsingle.trans (Finset.single_le_sum (f := fun j =>
          (PMF.pure (decide (x.2.2.1 = x.2.1 j))) true) (fun _ _ => zero_le) (Finset.mem_univ j₀))
      · have h0 : (PMF.pure (gA x)) true = 0 := by simp [gA, hex]
        rw [h0]
        exact zero_le
    have hterm : ∀ j : Fin P.hors.t,
        (μ.bind fun x => PMF.pure (decide (x.2.2.1 = x.2.1 j))) true =
          ((2 : ℝ≥0∞) ^ P.hors.l)⁻¹ := by
      intro j
      have heq : (μ.bind fun x => PMF.pure (decide (x.2.2.1 = x.2.1 j))) =
          (PMF.uniformOfFintype H).bind fun h₀ =>
            (PMF.uniformOfFintype SK).bind fun sk =>
              (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
                PMF.pure (decide (cand.1 = sk j)) := by
        simp only [μ, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun h₀ => ?_)
        refine congrArg (PMF.bind _) (funext fun sk => ?_)
        rw [PMF.bind_map]
        rfl
      rw [heq]
      exact prob_eq_secret_under_randomOhbf P B (fun _ => j)
    have hsum_eq : (∑ j : Fin P.hors.t,
        (μ.bind fun x => PMF.pure (decide (x.2.2.1 = x.2.1 j))) true) =
        (P.hors.t : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ P.hors.l)⁻¹ := by
      simp [hterm]
    rw [hsum_eq] at hA_le
    have hne_top : (P.hors.t : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ P.hors.l)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (by positivity))
    have hreal := ENNReal.toReal_mono hne_top hA_le
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ← div_eq_mul_inv] at hreal
    exact hreal
  -- Bound Event B by `exactOhbfFpp t P.ohbf`: conditioned on `sk`, splitting `h₀` into `S_sk` and
  -- `S_skᶜ` makes `h₀ cand.1` uniform on `Fin M` and independent of `pk`!
  have hboundB : (Game.succProbability (μ.bind fun x => PMF.pure (gB x)) : ℝ) ≤
      exactOhbfFpp P.hors.t P.ohbf := by
    -- Swap `h₀` and `sk` so we condition on each fixed `sk : SK`.
    have hB_swap : (μ.bind fun x => PMF.pure (gB x)) =
        (PMF.uniformOfFintype SK).bind fun sk =>
          (PMF.uniformOfFintype H).bind fun h₀ =>
            (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
              PMF.pure (gB (h₀, sk, cand)) := by
      simp only [μ, PMF.bind_bind]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun sk => ?_)
      refine congrArg (PMF.bind _) (funext fun h₀ => ?_)
      rw [PMF.bind_map]
      rfl
    -- For each fixed `sk`, prove the conditional probability is `≤ exactOhbfFpp t P.ohbf`.
    have hcond : ∀ sk : SK,
        (Game.succProbability
          ((PMF.uniformOfFintype H).bind fun h₀ =>
            (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
              PMF.pure (gB (h₀, sk, cand))) : ℝ) ≤ exactOhbfFpp P.hors.t P.ohbf := by
      intro sk
      set S : Finset (Cslib.BitString P.hors.l) := Finset.univ.image sk
      let eS : Fin S.card ≃ {s : Cslib.BitString P.hors.l // s ∈ S} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let eSplit : H ≃ ({s : Cslib.BitString P.hors.l // s ∈ S} → Fin M) ×
          ({s : Cslib.BitString P.hors.l // s ∉ S} → Fin M) :=
        { toFun := fun h₀ => (fun s => h₀ s.1, fun s => h₀ s.1)
          invFun := fun ⟨fIn, fOut⟩ s =>
            if hs : s ∈ S then fIn ⟨s, hs⟩ else fOut ⟨s, hs⟩
          left_inv := fun h₀ => funext fun s => by dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨fIn, fOut⟩ => Prod.ext
            (funext fun ⟨s, hs⟩ => by simp [hs])
            (funext fun ⟨s, hs⟩ => by simp [hs]) }
      set pkIn : ({s : Cslib.BitString P.hors.l // s ∈ S} → Fin M) → TvpdHorsPublicKey P :=
        fun fIn => ohbfInsertFin P.ohbf Fin.val (fun i : Fin S.card => fIn (eS i))
      have hpk_eq : ∀ fIn fOut, pkOf (eSplit.symm (fIn, fOut)) sk = pkIn fIn := by
        intro fIn fOut
        funext j idx
        simp only [pkOf, pkIn, ohbfInsertFin_apply, eSplit, Equiv.coe_fn_symm_mk]
        congr 1
        refine propext ⟨?_, ?_⟩
        · rintro ⟨i, hi⟩
          have hmem : sk i ∈ S := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
          refine ⟨eS.symm ⟨sk i, hmem⟩, ?_⟩
          simpa [hmem] using hi
        · rintro ⟨i, hi⟩
          obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (eS i).2
          refine ⟨k, ?_⟩
          have hmem : sk k ∈ S := hk ▸ (eS i).2
          have hsub : (⟨sk k, hmem⟩ : {s : Cslib.BitString P.hors.l // s ∈ S}) = eS i :=
            Subtype.ext hk
          simpa [hmem, hsub] using hi
      -- For fixed `fIn` and fixed `cand` with `cand.1 ∉ S`, averaging `ohbfCheck` over `fOut`
      -- evaluates `ohbfCheck` at a single uniform `y : Fin M`!
      have havgOut : ∀ (fIn : {s : Cslib.BitString P.hors.l // s ∈ S} → Fin M)
          (cand : Cslib.BitString P.hors.l × Fin P.hors.t) (hnot : cand.1 ∉ S),
          ((PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∉ S} → Fin M)).bind
            fun fOut => PMF.pure (ohbfCheck
              (fun u : Cslib.BitString P.hors.l × Fin P.hors.t =>
                (eSplit.symm (fIn, fOut) u.1).val) (pkIn fIn) cand)) true =
          ((PMF.uniformOfFintype (Fin M)).bind fun y =>
            PMF.pure (ohbfCheck Fin.val (pkIn fIn) y)) true := by
        intro fIn cand hnot
        let sOut : {s : Cslib.BitString P.hors.l // s ∉ S} := ⟨cand.1, hnot⟩
        let eCoord : ({s : Cslib.BitString P.hors.l // s ∉ S} → Fin M) ≃
            Fin M × ({t : {s : Cslib.BitString P.hors.l // s ∉ S} // t ≠ sOut} → Fin M) :=
          { toFun := fun fOut => (fOut sOut, fun t => fOut t.1)
            invFun := fun ⟨y, rest⟩ t =>
              if ht : t = sOut then y else rest ⟨t, ht⟩
            left_inv := fun fOut => funext fun t => by dsimp only; split_ifs with ht <;> simp [ht]
            right_inv := fun ⟨y, rest⟩ => Prod.ext (by simp)
              (funext fun ⟨t, ht⟩ => by simp [ht]) }
        rw [← PMF.uniformOfFintype_map_equiv eCoord.symm, PMF.bind_map]
        rw [uniformOfFintype_prod, PMF.bind_bind]
        refine congrArg (fun p : PMF Bool => p true) ?_
        refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin M))) (funext fun y => ?_)
        rw [PMF.bind_map]
        have hconst : ∀ rest : {t : {s : Cslib.BitString P.hors.l // s ∉ S} // t ≠ sOut} → Fin M,
            ohbfCheck (fun u : Cslib.BitString P.hors.l × Fin P.hors.t =>
              (eSplit.symm (fIn, eCoord.symm (y, rest)) u.1).val) (pkIn fIn) cand =
              ohbfCheck Fin.val (pkIn fIn) y := by
          intro rest
          refine ohbfCheck_congr_at (pkIn fIn) cand y fun j => ?_
          simp only [eSplit, eCoord, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte, sOut]
        simp only [Function.comp_def, hconst, PMF.bind_const]
      -- Rewrite the conditional game via `eSplit` and push `fOut` inside!
      have hgame_le :
          ((PMF.uniformOfFintype H).bind fun h₀ =>
            (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
              PMF.pure (gB (h₀, sk, cand))) true ≤
          ((PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∈ S} → Fin M)).bind
            fun fIn => (PMF.uniformOfFintype (Fin M)).bind fun y =>
              PMF.pure (ohbfCheck Fin.val (pkIn fIn) y)) true := by
        rw [← PMF.uniformOfFintype_map_equiv eSplit.symm, PMF.bind_map]
        rw [uniformOfFintype_prod, PMF.bind_bind]
        have hmap_bind :
            ((PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∈ S} → Fin M)).bind
              fun fIn =>
                ((PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∉ S} → Fin M)).map
                  fun fOut => (fIn, fOut)).bind fun p =>
                    (ProbComp.eval (B (pkOf (eSplit.symm p) sk))).bind fun cand =>
                      PMF.pure (gB (eSplit.symm p, sk, cand))) =
            ((PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∈ S} → Fin M)).bind
              fun fIn =>
                (PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∉ S} → Fin M)).bind
                  fun fOut => (ProbComp.eval (B (pkIn fIn))).bind fun cand =>
                    PMF.pure (gB (eSplit.symm (fIn, fOut), sk, cand))) := by
          refine congrArg (PMF.bind _) (funext fun fIn => ?_)
          rw [PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun fOut => ?_)
          simp only [Function.comp_def, hpk_eq]
        dsimp only [Function.comp_def]
        rw [hmap_bind]
        rw [PMF.bind_apply, tsum_fintype, PMF.bind_apply, tsum_fintype]
        refine Finset.sum_le_sum fun fIn _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        -- Swap `fOut` and `cand` (since `B (pkIn fIn)` does not depend on `fOut`)!
        have hcomm :
            ((PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∉ S} → Fin M)).bind
              fun fOut => (ProbComp.eval (B (pkIn fIn))).bind fun cand =>
                PMF.pure (gB (eSplit.symm (fIn, fOut), sk, cand))) true =
            ((ProbComp.eval (B (pkIn fIn))).bind fun cand =>
              (PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∉ S} → Fin M)).bind
                fun fOut => PMF.pure (gB (eSplit.symm (fIn, fOut), sk, cand))) true := by
          rw [PMF.bind_comm]
        rw [hcomm, PMF.bind_apply, tsum_fintype]
        have hcand_le : ∀ cand : Cslib.BitString P.hors.l × Fin P.hors.t,
            ((PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∉ S} → Fin M)).bind
              fun fOut => PMF.pure (gB (eSplit.symm (fIn, fOut), sk, cand))) true ≤
            ((PMF.uniformOfFintype (Fin M)).bind fun y =>
              PMF.pure (ohbfCheck Fin.val (pkIn fIn) y)) true := by
          intro cand
          by_cases hnot : cand.1 ∉ S
          · have hall : ∀ j : Fin P.hors.t, cand.1 ≠ sk j := fun j hj =>
              hnot (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩)
            have hgB : ∀ fOut, gB (eSplit.symm (fIn, fOut), sk, cand) =
                ohbfCheck (fun u : Cslib.BitString P.hors.l × Fin P.hors.t =>
                  (eSplit.symm (fIn, fOut) u.1).val) (pkIn fIn) cand := by
              intro fOut
              simp only [gB, hpk_eq, decide_eq_true hall, Bool.true_and]
            simp only [hgB]
            exact le_of_eq (havgOut fIn cand hnot)
          · have hnotall : ¬ ∀ j : Fin P.hors.t, cand.1 ≠ sk j := by
              push Not
              rw [not_not] at hnot
              obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hnot
              exact ⟨j, hj.symm⟩
            have hgB0 : ∀ fOut, gB (eSplit.symm (fIn, fOut), sk, cand) = false := by
              intro fOut
              simp [gB, hnotall]
            simp only [hgB0, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
            exact zero_le
        calc
          ∑ cand, ProbComp.eval (B (pkIn fIn)) cand *
              ((PMF.uniformOfFintype _).bind fun fOut =>
                PMF.pure (gB (eSplit.symm (fIn, fOut), sk, cand))) true
              ≤ ∑ cand, ProbComp.eval (B (pkIn fIn)) cand *
                  ((PMF.uniformOfFintype (Fin M)).bind fun y =>
                    PMF.pure (ohbfCheck Fin.val (pkIn fIn) y)) true :=
                Finset.sum_le_sum fun cand _ => mul_le_mul_of_nonneg_left (hcand_le cand) zero_le
          _ = (∑ cand, ProbComp.eval (B (pkIn fIn)) cand) *
                ((PMF.uniformOfFintype (Fin M)).bind fun y =>
                  PMF.pure (ohbfCheck Fin.val (pkIn fIn) y)) true := by
                rw [← Finset.sum_mul]
          _ = ((PMF.uniformOfFintype (Fin M)).bind fun y =>
                PMF.pure (ohbfCheck Fin.val (pkIn fIn) y)) true := by
                have hsumB : ∑ cand, ProbComp.eval (B (pkIn fIn)) cand = 1 :=
                  (tsum_fintype _).symm.trans (ProbComp.eval (B (pkIn fIn))).tsum_coe
                rw [hsumB, one_mul]
      -- Identify the RHS with `ohbfUniformFppGame S.card P.ohbf`!
      have hrhs_eq :
          ((PMF.uniformOfFintype ({s : Cslib.BitString P.hors.l // s ∈ S} → Fin M)).bind
            fun fIn => (PMF.uniformOfFintype (Fin M)).bind fun y =>
              PMF.pure (ohbfCheck Fin.val (pkIn fIn) y)) =
          ohbfUniformFppGame S.card P.ohbf := by
        let eIn : (Fin S.card → Fin M) ≃ ({s : Cslib.BitString P.hors.l // s ∈ S} → Fin M) :=
          Equiv.arrowCongr eS (Equiv.refl (Fin M))
        rw [ohbfUniformFppGame_eq_bind S.card P.ohbf, ← PMF.uniformOfFintype_map_equiv eIn,
          PMF.bind_map]
        refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin S.card → Fin M))) (funext fun xs => ?_)
        have hpk_xs : pkIn (eIn xs) = ohbfInsertFin P.ohbf Fin.val xs := by
          simp only [pkIn, eIn, Equiv.arrowCongr_apply]
          congr 1
          funext i
          simp
        simp only [Function.comp_def, hpk_xs]
        rfl
      have hcard_le : S.card ≤ P.hors.t := by
        calc
          S.card ≤ (Finset.univ : Finset (Fin P.hors.t)).card := Finset.card_image_le
          _ = P.hors.t := Finset.card_fin P.hors.t
      calc
        (Game.succProbability
            ((PMF.uniformOfFintype H).bind fun h₀ =>
              (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
                PMF.pure (gB (h₀, sk, cand))) : ℝ)
            ≤ ((ohbfUniformFppGame S.card P.ohbf).succProbability : ℝ) := by
              have hmono := Game.succProbability_mono (hrhs_eq ▸ hgame_le)
              exact_mod_cast hmono
        _ = exactOhbfFpp S.card P.ohbf := coe_succProbability_ohbfUniformFppGame S.card P.ohbf
        _ ≤ exactOhbfFpp P.hors.t P.ohbf := exactOhbfFpp_mono hcard_le P.ohbf
    -- Average `hcond sk` over uniform `sk : SK`!
    rw [hB_swap, Game.succProbability, PMF.bind_apply, tsum_fintype,
      ENNReal.coe_toNNReal_eq_toReal]
    rw [ENNReal.toReal_sum (fun sk _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    calc
      ∑ sk : SK, (PMF.uniformOfFintype SK sk *
          ((PMF.uniformOfFintype H).bind fun h₀ =>
            (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
              PMF.pure (gB (h₀, sk, cand))) true).toReal
          = ∑ sk : SK, (PMF.uniformOfFintype SK sk).toReal *
              (Game.succProbability
                ((PMF.uniformOfFintype H).bind fun h₀ =>
                  (ProbComp.eval (B (pkOf h₀ sk))).bind fun cand =>
                    PMF.pure (gB (h₀, sk, cand))) : ℝ) := by
              refine Finset.sum_congr rfl fun sk _ => ?_
              rw [ENNReal.toReal_mul]
              rfl
      _ ≤ ∑ sk : SK, (PMF.uniformOfFintype SK sk).toReal * exactOhbfFpp P.hors.t P.ohbf :=
            Finset.sum_le_sum fun sk _ =>
              mul_le_mul_of_nonneg_left (hcond sk) ENNReal.toReal_nonneg
      _ = (∑ sk : SK, (PMF.uniformOfFintype SK sk).toReal) * exactOhbfFpp P.hors.t P.ohbf := by
            rw [← Finset.sum_mul]
      _ = exactOhbfFpp P.hors.t P.ohbf := by
            have hsum_sk : ∑ sk : SK, PMF.uniformOfFintype SK sk = 1 :=
              (tsum_fintype _).symm.trans (PMF.uniformOfFintype SK).tsum_coe
            rw [← ENNReal.toReal_sum (fun sk _ => PMF.apply_ne_top _ _), hsum_sk,
              ENNReal.toReal_one, one_mul]
  have hsplit_real : ((randomOhbfCrGame P B).succProbability : ℝ) ≤
      (Game.succProbability (μ.bind fun x => PMF.pure (gA x)) : ℝ) +
      (Game.succProbability (μ.bind fun x => PMF.pure (gB x)) : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-! ### Asymptotic Counterexample to Non-Adaptive Definition 5 Sufficiency (`horsSet` + `OHBF`) -/

/-- Explicit containment-free index map on 2-bit messages into pairs of distinct indices in
`Fin 4`, derived directly from `Cslib.Crypto.OneTimeSignature.horsSet 4 2`. -/
def horsSet42IdxMap : (Cslib.BitString 2 × ℕ) → Fin 2 → Fin 4 := fun ⟨m, _⟩ =>
  let S := Cslib.Crypto.OneTimeSignature.horsSet 4 2 m
  have hcard : S.card = 2 := Cslib.Crypto.OneTimeSignature.card_horsSet (by decide) m
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  let a := S.min' hne
  let b := S.max' hne
  fun j => if j.val = 0 then a else b

private theorem horsSet42IdxMap_injective (m : Cslib.BitString 2) (ctr : ℕ) :
    Function.Injective (horsSet42IdxMap (m, ctr)) := by
  intro j₁ j₂ hj
  have hcard : (Cslib.Crypto.OneTimeSignature.horsSet 4 2 m).card = 2 :=
    Cslib.Crypto.OneTimeSignature.card_horsSet (by decide) m
  have hne : (Cslib.Crypto.OneTimeSignature.horsSet 4 2 m).Nonempty :=
    Finset.card_pos.1 (by omega)
  have hlt : (Cslib.Crypto.OneTimeSignature.horsSet 4 2 m).min' hne <
      (Cslib.Crypto.OneTimeSignature.horsSet 4 2 m).max' hne := by
    by_contra hge
    have hle : (Cslib.Crypto.OneTimeSignature.horsSet 4 2 m).max' hne ≤
        (Cslib.Crypto.OneTimeSignature.horsSet 4 2 m).min' hne := not_lt.1 hge
    have hsub : Cslib.Crypto.OneTimeSignature.horsSet 4 2 m ⊆
        {(Cslib.Crypto.OneTimeSignature.horsSet 4 2 m).min' hne} := by
      intro x hx
      rw [Finset.mem_singleton]
      exact le_antisymm ((Finset.le_max' _ x hx).trans hle) (Finset.min'_le _ x hx)
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton, hcard] at hc
    omega
  fin_cases j₁ <;> fin_cases j₂
  · rfl
  · simp only [horsSet42IdxMap, ↓reduceIte, one_ne_zero] at hj
    exact (ne_of_lt hlt hj).elim
  · simp only [horsSet42IdxMap, ↓reduceIte, one_ne_zero] at hj
    exact (ne_of_lt hlt hj.symm).elim
  · rfl

private theorem horsSet42IdxMap_image_eq (m : Cslib.BitString 2) (ctr : ℕ) :
    Finset.univ.image (horsSet42IdxMap (m, ctr)) =
      Cslib.Crypto.OneTimeSignature.horsSet 4 2 m := by
  have hcard : (Cslib.Crypto.OneTimeSignature.horsSet 4 2 m).card = 2 :=
    Cslib.Crypto.OneTimeSignature.card_horsSet (by decide) m
  have hne : (Cslib.Crypto.OneTimeSignature.horsSet 4 2 m).Nonempty :=
    Finset.card_pos.1 (by omega)
  have hsub : Finset.univ.image (horsSet42IdxMap (m, ctr)) ⊆
      Cslib.Crypto.OneTimeSignature.horsSet 4 2 m := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    fin_cases j
    · simpa [horsSet42IdxMap] using Finset.min'_mem _ hne
    · simpa [horsSet42IdxMap] using Finset.max'_mem _ hne
  have hcard_img : (Finset.univ.image (horsSet42IdxMap (m, ctr))).card = 2 := by
    rw [Finset.card_image_of_injective _ (horsSet42IdxMap_injective m ctr), Finset.card_fin]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Parameter family with `t = 4, k = 2, l(κ) = κ + 2`, and two consecutive (hence coprime)
partitions `n(κ) = [2^(κ+2) + 1, 2^(κ+2) + 2]`. -/
@[expose]
def replayCounterexampleParams (κ : ℕ) : TvpdHorsParams where
  hors := { t := 4, k := 2, l := κ + 2, ht := by decide, hk := by decide }
  hk_le_t := Nat.le_of_lt (by decide : 2 < 4)
  ohbf :=
    { p := 2
      partSize := ![2 ^ (κ + 2) + 1, 2 ^ (κ + 2) + 2]
      partSize_pos := fun j => by fin_cases j <;> simp
      coprime := fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · change Nat.Coprime (2 ^ (κ + 2) + 1) (2 ^ (κ + 2) + 1 + 1)
          exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
        · change Nat.Coprime (2 ^ (κ + 2) + 1 + 1) (2 ^ (κ + 2) + 1)
          exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _)
        · exact (hij rfl).elim }
  nMin := 0
  hnMin := Nat.zero_le _
  timeCfg := { highSecurity := true, t0 := 0, tDelta := 0 }

/-- **Unconditional asymptotic counterexample to Theorem 1 under non-adaptive Definition 5
`OHBF` (`main.tex:302-321, 644-653`)**: using `horsSet42IdxMap` (derived from
`Cslib.Crypto.OneTimeSignature.horsSet`) and `replayCounterexampleParams κ`:
1. `1-RSR` advantage is identically `0` (hence `Negligible`) for every adversary on `BitString 2`;
2. `SPR` advantage is identically `0` (hence `Negligible`) for every adversary on `BitString 2`;
3. `OHBF-OW` advantage in `randomOhbfOwGame` is `Negligible` for every adversary family;
4. `OHBF-CR` advantage in `randomOhbfCrGame` is `Negligible` for every adversary family;
5. Yet `replayForger` wins `randomTvpdHorsOeuCmaGame` with probability `1` for every `κ`, which is
   `¬ Negligible`. -/
theorem asymptotic_nonadaptive_ohbf_counterexample :
    (∀ A : ProbComp ((Fin 1 → Cslib.BitString 2) × Cslib.BitString 2),
      (rsrExperiment 1 (fun m => horsSet42IdxMap (m, 0)) A).succProbability = 0) ∧
    (∀ (sample : ProbComp (Cslib.BitString 2))
      (A : Cslib.BitString 2 → ProbComp (Cslib.BitString 2)),
      (sprExperiment sample (fun m => horsSet42IdxMap (m, 0)) A).succProbability = 0) ∧
    (∀ B : ∀ κ, OhbfAdversary (replayCounterexampleParams κ),
      Negligible fun κ => (randomOhbfOwGame (replayCounterexampleParams κ) (B κ)).succProbability) ∧
    (∀ B : ∀ κ, OhbfAdversary (replayCounterexampleParams κ),
      Negligible fun κ => (randomOhbfCrGame (replayCounterexampleParams κ) (B κ)).succProbability) ∧
    (∃ A : ∀ κ, Signature.Forger (TvpdHorsPublicKey (replayCounterexampleParams κ))
        (Cslib.BitString 2) (Option (TvpdHorsSig (replayCounterexampleParams κ))),
      (∀ κ, (randomTvpdHorsOeuCmaGame (replayCounterexampleParams κ)
        horsSet42IdxMap 0 0 (A κ)).succProbability = 1) ∧
      ¬ Negligible fun κ =>
        (randomTvpdHorsOeuCmaGame (replayCounterexampleParams κ)
          horsSet42IdxMap 0 0 (A κ)).succProbability) := by
  have hcf : Cslib.Crypto.OneTimeSignature.ContainmentFree
      (Cslib.Crypto.OneTimeSignature.horsSet 4 2 (v := 2)) :=
    Cslib.Crypto.OneTimeSignature.horsSet_containmentFree (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `1-RSR = 0`
    intro A
    have heval : ProbComp.eval (rsrExperiment 1 (fun m => horsSet42IdxMap (m, 0)) A) =
        PMF.pure false := by
      rw [eval_rsrExperiment]
      have hfalse : ∀ p : (Fin 1 → Cslib.BitString 2) × Cslib.BitString 2,
          rsrWin 1 (fun m => horsSet42IdxMap (m, 0)) p.1 p.2 = false := by
        intro ⟨inputs, target⟩
        rw [Bool.eq_false_iff]
        intro hwin
        obtain ⟨hne, hsub⟩ := (rsrWin_eq_true_iff 1 (fun m => horsSet42IdxMap (m, 0))
          inputs target).1 hwin
        have hsub' : Cslib.Crypto.OneTimeSignature.horsSet 4 2 target ⊆
            Cslib.Crypto.OneTimeSignature.horsSet 4 2 (inputs 0) := by
          rw [← horsSet42IdxMap_image_eq target 0, ← horsSet42IdxMap_image_eq (inputs 0) 0]
          simpa using hsub
        exact hcf (hne 0) hsub'
      simp only [hfalse, PMF.bind_const]
    simp only [Experiment.succProbability, heval, Game.succProbability]
    simp
  · -- 2. `SPR = 0`
    intro sample A
    have hinj : Function.Injective (fun m : Cslib.BitString 2 => horsSet42IdxMap (m, 0)) := by
      intro m₁ m₂ hm
      dsimp only at hm
      have hset : Cslib.Crypto.OneTimeSignature.horsSet 4 2 m₁ =
          Cslib.Crypto.OneTimeSignature.horsSet 4 2 m₂ := by
        rw [← horsSet42IdxMap_image_eq m₁ 0, ← horsSet42IdxMap_image_eq m₂ 0, hm]
      exact ((Cslib.Crypto.OneTimeSignature.containmentFree_iff _).1 hcf).1 hset
    have heval : ProbComp.eval (sprExperiment sample (fun m => horsSet42IdxMap (m, 0)) A) =
        PMF.pure false := by
      change ProbComp.eval (Cslib.Crypto.secondPreimageExperiment sample
        (fun m => horsSet42IdxMap (m, 0)) A) = PMF.pure false
      have heval_eq : ProbComp.eval (Cslib.Crypto.secondPreimageExperiment sample
          (fun m => horsSet42IdxMap (m, 0)) A) =
          Cslib.Crypto.secondPreimageExperiment (ProbComp.eval sample)
            (fun m => horsSet42IdxMap (m, 0)) (fun x => ProbComp.eval (A x)) := by
        simp only [Cslib.Crypto.secondPreimageExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
        rfl
      rw [heval_eq]
      exact Cslib.Crypto.secondPreimageExperiment_eq_pure_false_of_injective _ hinj _
    simp only [Experiment.succProbability, heval, Game.succProbability]
    simp
  · -- 3. `OHBF-OW` is `Negligible`
    intro B
    have hgeom : Negligible fun κ => ((1 / 2 : ℝ≥0) ^ κ) :=
      negligible_geometric (by norm_num)
    refine negligible_of_le hgeom fun κ => ?_
    rw [← NNReal.coe_le_coe]
    rw [randomOhbfOwGame_succProbability]
    change ((2 : ℝ) ^ (κ + 2))⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) ^ κ
    push_cast
    rw [one_div, inv_pow]
    have hpow : (2 : ℝ) ^ κ ≤ (2 : ℝ) ^ (κ + 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right κ 2)
    exact (inv_le_inv₀ (by positivity) (by positivity)).2 hpow
  · -- 4. `OHBF-CR` is `Negligible`
    intro B
    have hgeom : Negligible fun κ => (2 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) :=
      (negligible_geometric (by norm_num)).const_mul 2
    refine negligible_of_le hgeom fun κ => ?_
    rw [← NNReal.coe_le_coe]
    have hcr := randomOhbfCrGame_succProbability_le (replayCounterexampleParams κ) (B κ)
    have hfpp : exactOhbfFpp 4 (replayCounterexampleParams κ).ohbf ≤ (1 / 2 : ℝ) ^ κ := by
      have hb := exactOhbfFpp_le_prod_div 4 (replayCounterexampleParams κ).ohbf
      have hprod :
          (∏ j : Fin (replayCounterexampleParams κ).ohbf.p,
            ((4 : ℝ) / (replayCounterexampleParams κ).ohbf.partSize j)) ≤
            ((1 / 2 : ℝ) ^ κ) * ((1 / 2 : ℝ) ^ κ) := by
        change (∏ j : Fin 2, (4 : ℝ) / (![2 ^ (κ + 2) + 1, 2 ^ (κ + 2) + 2] j : ℕ)) ≤ _
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (4 : ℝ) / ((2 ^ (κ + 2) + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ κ := by
          rw [div_le_iff₀ (by positivity), one_div, inv_pow, mul_comm, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          push_cast
          have hpow : (2 : ℝ) ^ (κ + 2) = 4 * (2 : ℝ) ^ κ := by rw [pow_add]; ring
          linarith
        have h2 : (4 : ℝ) / ((2 ^ (κ + 2) + 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ κ := by
          rw [div_le_iff₀ (by positivity), one_div, inv_pow, mul_comm, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          push_cast
          have hpow : (2 : ℝ) ^ (κ + 2) = 4 * (2 : ℝ) ^ κ := by rw [pow_add]; ring
          linarith
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hsq : ((1 / 2 : ℝ) ^ κ) * ((1 / 2 : ℝ) ^ κ) ≤ (1 / 2 : ℝ) ^ κ :=
        mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      exact hb.trans (hprod.trans hsq)
    have hfirst : (4 : ℝ) / (2 : ℝ) ^ (κ + 2) = (1 / 2 : ℝ) ^ κ := by
      rw [pow_add, one_div, inv_pow]
      field_simp
      ring
    have hcr' : ((randomOhbfCrGame (replayCounterexampleParams κ) (B κ)).succProbability : ℝ) ≤
        (4 : ℝ) / (2 : ℝ) ^ (κ + 2) + exactOhbfFpp 4 (replayCounterexampleParams κ).ohbf := hcr
    calc
      ((randomOhbfCrGame (replayCounterexampleParams κ) (B κ)).succProbability : ℝ)
          ≤ (4 : ℝ) / (2 : ℝ) ^ (κ + 2) + exactOhbfFpp 4 (replayCounterexampleParams κ).ohbf := hcr'
      _ ≤ (1 / 2 : ℝ) ^ κ + (1 / 2 : ℝ) ^ κ := by linarith
      _ = ((2 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ κ) : ℝ) := by push_cast; ring
  · -- 5. `replayForger` wins `OEU-CMA` with probability `1` (not `Negligible`)
    let m₀ : Cslib.BitString 2 := fun _ => false
    let m₁ : Cslib.BitString 2 := fun _ => true
    have hne : m₁ ≠ m₀ := fun h => Bool.noConfusion (congrFun h 0)
    have hprob_one : ∀ κ, (randomTvpdHorsOeuCmaGame (replayCounterexampleParams κ)
        horsSet42IdxMap 0 0 (replayForger (replayCounterexampleParams κ) m₀ m₁)).succProbability =
        1 := by
      intro κ
      let _ : Nonempty (Fin (ohbfModulus (replayCounterexampleParams κ).ohbf)) :=
        ⟨⟨0, ohbfModulus_pos _⟩⟩
      have heach : ∀ h₀ : Cslib.BitString (replayCounterexampleParams κ).hors.l →
          Fin (ohbfModulus (replayCounterexampleParams κ).ohbf),
          ProbComp.eval (oeuCmaExperiment
            (tvpdHorsScheme (replayCounterexampleParams κ)
              (replayOhbfHash (replayCounterexampleParams κ).ohbf fun s => (h₀ s).val)
              horsSet42IdxMap 0 0)
            (replayForger (replayCounterexampleParams κ) m₀ m₁)) = PMF.pure true := by
        intro h₀
        have h1 := replayForger_succProbability_eq_one (replayCounterexampleParams κ)
          (fun s => (h₀ s).val) horsSet42IdxMap 0 0 m₀ m₁ hne
          (timeValid_of_highSecurity rfl 0) (timeValid_of_highSecurity rfl 0)
          (horsSet42IdxMap_injective m₀ 0) (horsSet42IdxMap_injective m₁ 0)
        ext b
        have htrue : ProbComp.eval (oeuCmaExperiment
            (tvpdHorsScheme (replayCounterexampleParams κ)
              (replayOhbfHash (replayCounterexampleParams κ).ohbf fun s => (h₀ s).val)
              horsSet42IdxMap 0 0)
            (replayForger (replayCounterexampleParams κ) m₀ m₁)) true = 1 := by
          have hto := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) h1
          simpa only [Experiment.succProbability, Game.succProbability,
            ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_one] using hto
        cases b
        · have hsum := Game.succProbability_add_failProbability
            (ProbComp.eval (oeuCmaExperiment
              (tvpdHorsScheme (replayCounterexampleParams κ)
                (replayOhbfHash (replayCounterexampleParams κ).ohbf fun s => (h₀ s).val)
                horsSet42IdxMap 0 0)
              (replayForger (replayCounterexampleParams κ) m₀ m₁)))
          rw [show Game.succProbability _ = 1 from h1] at hsum
          have hf0 : Game.failProbability _ = 0 :=
            add_left_cancel (hsum.trans (add_zero 1).symm)
          have hf0' := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hf0
          simpa only [Game.failProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
            ENNReal.coe_zero, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte] using hf0'
        · simp [htrue]
      have hgame : randomTvpdHorsOeuCmaGame (replayCounterexampleParams κ) horsSet42IdxMap 0 0
          (replayForger (replayCounterexampleParams κ) m₀ m₁) = PMF.pure true := by
        simp only [randomTvpdHorsOeuCmaGame, heach, PMF.bind_const]
      rw [hgame]
      simp [Game.succProbability]
    refine ⟨fun κ => replayForger (replayCounterexampleParams κ) m₀ m₁, hprob_one, fun hneg => ?_⟩
    have hconst : (fun κ => (randomTvpdHorsOeuCmaGame (replayCounterexampleParams κ)
        horsSet42IdxMap 0 0 (replayForger (replayCounterexampleParams κ) m₀ m₁)).succProbability) =
        fun _ => (1 : ℝ≥0) := funext hprob_one
    rw [hconst] at hneg
    exact not_negligible_const one_ne_zero hneg

/-! ### 4. Random-Input `SPR` + `StrictRSR` Does Not Prevent Chosen-Message Collisions -/

/-- Index map on `Fin (2 ^ (κ + 2))` mapping each message `m` to disjoint pairs `(2m, 2m+1)`,
except merging `m = 1` onto `m = 0` to introduce a single chosen-message collision. -/
def plantedCollIdxMap (κ : ℕ) : (Fin (2 ^ (κ + 2)) × ℕ) → Fin 2 → Fin (2 * 2 ^ (κ + 2)) :=
  fun ⟨m, _⟩ j =>
    let base := if m.val = 1 then 0 else m.val
    ⟨2 * base + j.val, by
      have hm : base < 2 ^ (κ + 2) := by
        dsimp only [base]
        split_ifs
        · positivity
        · exact m.isLt
      have hj : j.val < 2 := j.isLt
      omega⟩

private theorem plantedCollIdxMap_injective (κ : ℕ) (m : Fin (2 ^ (κ + 2))) (ctr : ℕ) :
    Function.Injective (plantedCollIdxMap κ (m, ctr)) := by
  intro j₁ j₂ hj
  have hval := congrArg Fin.val hj
  simp only [plantedCollIdxMap] at hval
  exact Fin.ext (by omega)

/-- **Counterexample to random-input `SPR` + `StrictRSR` (`main.tex:293-297, 658-660`)**:
on `plantedCollIdxMap κ` over `Fin (2 ^ (κ + 2))`:
1. `StrictRSR` has success probability `0` for every adversary;
2. `SPR` (uniform random challenge `x`) has success probability `≤ 2 / 2^(κ+2)` (hence `Negligible`)
   for every adversary;
3. Yet for every `TVPD-HORS` parameters with `t = 2 * 2^(κ+2), k = 2` and every `h`, the 1-query
   forger querying `0` and outputting `(1, σ)` wins `OEU-CMA` with probability `1`
   (`¬ Negligible`). -/
theorem asymptotic_spr_strictRsr_counterexample :
    (∀ κ (A : ProbComp ((Fin (2 ^ (κ + 2)) × ℕ) × (Fin (2 ^ (κ + 2)) × ℕ))),
      (strictRsrExperiment (plantedCollIdxMap κ) A).succProbability = 0) ∧
    (∀ (A : ∀ κ, Fin (2 ^ (κ + 2)) → ProbComp (Fin (2 ^ (κ + 2)))),
      Negligible fun κ =>
        (sprExperiment (ProbComp.uniform (Fin (2 ^ (κ + 2))))
          (fun m => plantedCollIdxMap κ (m, 0)) (A κ)).succProbability) ∧
    (∀ (P : ℕ → TvpdHorsParams)
      (ht : ∀ κ, (P κ).hors.t = 2 * 2 ^ (κ + 2)) (hk : ∀ κ, (P κ).hors.k = 2)
      (h : ∀ κ, Cslib.BitString (P κ).hors.l × Fin (P κ).hors.t → ℕ)
      (tSign tVer : ℕ → ℕ),
      (∀ κ, timeValid (P κ).timeCfg (tSign κ) = true) →
      (∀ κ, timeValid (P κ).timeCfg (tVer κ) = true) →
      ∃ A : ∀ κ, Signature.Forger (TvpdHorsPublicKey (P κ)) (Fin (2 ^ (κ + 2)))
          (Option (TvpdHorsSig (P κ))),
        ∀ κ, (oeuCmaExperiment
          (tvpdHorsScheme (P κ) (h κ)
            (fun x j => Fin.cast (ht κ).symm (plantedCollIdxMap κ x (Fin.cast (hk κ) j)))
            (tSign κ) (tVer κ)) (A κ)).succProbability = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `StrictRSR = 0`: images are either identical or disjoint
    intro κ A
    have heval : ProbComp.eval (strictRsrExperiment (plantedCollIdxMap κ) A) = PMF.pure false := by
      rw [eval_strictRsrExperiment]
      have hfalse : ∀ p : (Fin (2 ^ (κ + 2)) × ℕ) × (Fin (2 ^ (κ + 2)) × ℕ),
          strictRsrWin (plantedCollIdxMap κ) p.1 p.2 = false := by
        intro ⟨x₁, x₂⟩
        rw [Bool.eq_false_iff]
        intro hwin
        obtain ⟨_, hne_f, hsub⟩ := (strictRsrWin_eq_true_iff (plantedCollIdxMap κ) x₁ x₂).1 hwin
        have hmem0 : plantedCollIdxMap κ x₂ 0 ∈ Finset.univ.image (plantedCollIdxMap κ x₁) :=
          hsub (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem0
        have hval := congrArg Fin.val hj
        simp only [plantedCollIdxMap, Fin.val_zero, add_zero] at hval
        have hjlt : j.val < 2 := j.isLt
        have hbase_eq : (if x₁.1.val = 1 then 0 else x₁.1.val) =
            (if x₂.1.val = 1 then 0 else x₂.1.val) := by omega
        apply hne_f
        funext i
        apply Fin.ext
        simp only [plantedCollIdxMap, hbase_eq]
      simp only [hfalse, PMF.bind_const]
    simp only [Experiment.succProbability, heval, Game.succProbability]
    simp
  · -- 2. `SPR ≤ 2 / 2^(κ+2)` (hence `Negligible`)
    intro A
    have hgeom : Negligible fun κ => (1 / 2 : ℝ≥0) ^ κ := negligible_geometric (by norm_num)
    refine negligible_of_le hgeom fun κ => ?_
    have hle : (sprExperiment (ProbComp.uniform (Fin (2 ^ (κ + 2))))
        (fun m => plantedCollIdxMap κ (m, 0)) (A κ)).succProbability ≤ (1 / 2 : ℝ≥0) ^ κ := by
      have htrue : ProbComp.eval (sprExperiment (ProbComp.uniform (Fin (2 ^ (κ + 2))))
          (fun m => plantedCollIdxMap κ (m, 0)) (A κ)) true ≤
          (2 : ℝ≥0∞) * ((2 ^ (κ + 2) : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [eval_sprExperiment, ProbComp.eval_uniform, PMF.bind_apply, tsum_fintype]
        have hzero : ∀ x : Fin (2 ^ (κ + 2)), x.val ≠ 0 → x.val ≠ 1 →
            ((ProbComp.eval (A κ x)).bind fun x' =>
              PMF.pure (x' != x && plantedCollIdxMap κ (x', 0) == plantedCollIdxMap κ (x, 0)))
              true = 0 := by
          intro x hx0 hx1
          have hno : ∀ x' : Fin (2 ^ (κ + 2)),
              (x' != x && plantedCollIdxMap κ (x', 0) == plantedCollIdxMap κ (x, 0)) = false := by
            intro x'
            rw [Bool.and_eq_false_iff]
            by_cases hxx : x' = x
            · left; simp [hxx]
            · right
              simp only [beq_eq_false_iff_ne]
              intro heq
              have hval := congrArg (fun f => (f 0).val) heq
              simp only [plantedCollIdxMap, Fin.val_zero, add_zero, hx1, ↓reduceIte] at hval
              split_ifs at hval with hx'1
              · omega
              · exact hxx (Fin.ext (by omega))
          simp only [hno, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
        have hbound_x : ∀ x : Fin (2 ^ (κ + 2)),
            PMF.uniformOfFintype (Fin (2 ^ (κ + 2))) x *
              ((ProbComp.eval (A κ x)).bind fun x' =>
                PMF.pure (x' != x && plantedCollIdxMap κ (x', 0) == plantedCollIdxMap κ (x, 0)))
                true ≤
            if x.val = 0 ∨ x.val = 1 then ((2 ^ (κ + 2) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
          intro x
          split_ifs with h01
          · simpa only [PMF.uniformOfFintype_apply, Fintype.card_fin] using
              mul_le_of_le_one_right zero_le (PMF.coe_le_one _ true)
          · push Not at h01
            rw [hzero x h01.1 h01.2, mul_zero]
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hbound_x x
        refine hsum.trans ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : (Finset.univ.filter fun x : Fin (2 ^ (κ + 2)) => x.val = 0 ∨ x.val = 1).card
            ≤ 2 := by
          have hsub : Finset.univ.filter (fun x : Fin (2 ^ (κ + 2)) => x.val = 0 ∨ x.val = 1) ⊆
              ({⟨0, by positivity⟩, ⟨1, by
                have : 4 ≤ 2 ^ (κ + 2) := by
                  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 2 κ)
                  exact (by decide : 4 = 2 ^ 2) ▸ this
                omega⟩} : Finset (Fin (2 ^ (κ + 2)))) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hx with h0 | h1
            · exact Finset.mem_insert.2 (Or.inl (Fin.ext h0))
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Fin.ext h1))
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) zero_le
      have hreal : ((sprExperiment (ProbComp.uniform (Fin (2 ^ (κ + 2))))
          (fun m => plantedCollIdxMap κ (m, 0)) (A κ)).succProbability : ℝ) ≤
          (2 : ℝ) / (2 ^ (κ + 2) : ℝ) := by
        have hne : (2 : ℝ≥0∞) * ((2 ^ (κ + 2) : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
          ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 (by positivity))
        have hr := ENNReal.toReal_mono hne htrue
        simp only [Experiment.succProbability, Game.succProbability,
          ENNReal.coe_toNNReal_eq_toReal]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv] at hr
        exact hr
      rw [← NNReal.coe_le_coe]
      calc
        ((sprExperiment (ProbComp.uniform (Fin (2 ^ (κ + 2))))
            (fun m => plantedCollIdxMap κ (m, 0)) (A κ)).succProbability : ℝ)
            ≤ (2 : ℝ) / (2 : ℝ) ^ (κ + 2) := hreal
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) ^ κ := by
          push_cast
          rw [pow_add, one_div, inv_pow, div_le_iff₀ (by positivity)]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
          have : (2 : ℝ) ^ κ * (2 : ℝ) ^ 2 * ((2 : ℝ) ^ κ)⁻¹ = 4 := by
            field_simp
            ring
          linarith
    exact hle
  · -- 3. 1-query forger querying `0` and outputting `(1, σ)` wins `OEU-CMA` with probability `1`
    intro P ht hk h tSign tVer htS htV
    let m₀ : ∀ κ, Fin (2 ^ (κ + 2)) := fun _ => ⟨0, by positivity⟩
    let m₁ : ∀ κ, Fin (2 ^ (κ + 2)) := fun κ =>
      ⟨1, by
        have : 4 ≤ 2 ^ (κ + 2) := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 2 κ)
          exact (by decide : 4 = 2 ^ 2) ▸ this
        omega⟩
    refine ⟨fun κ _ => do
      let σOpt ← ProbOracleComp.query (m₀ κ)
      return (m₁ κ, σOpt), ?_⟩
    intro κ
    set idxM : Fin (2 ^ (κ + 2)) × ℕ → Fin (P κ).hors.k → Fin (P κ).hors.t :=
      fun x j => Fin.cast (ht κ).symm (plantedCollIdxMap κ x (Fin.cast (hk κ) j))
    have hinj₀ : Function.Injective (idxM (m₀ κ, 0)) := by
      intro j₁ j₂ hj
      have hj' := (Fin.cast_injective _).eq_iff.1 hj
      have hj'' := plantedCollIdxMap_injective κ (m₀ κ) 0 hj'
      exact (Fin.cast_injective _).eq_iff.1 hj''
    have hidx_eq : idxM (m₁ κ, 0) = idxM (m₀ κ, 0) := by
      funext j
      apply Fin.ext
      simp [idxM, plantedCollIdxMap, m₀, m₁]
    have hne : m₁ κ ≠ m₀ κ := fun heq => by
      have := congrArg Fin.val heq
      simp [m₀, m₁] at this
    have heval : ProbComp.eval (oeuCmaExperiment
        (tvpdHorsScheme (P κ) (h κ) idxM (tSign κ) (tVer κ))
        (fun _ => do let σOpt ← ProbOracleComp.query (m₀ κ); return (m₁ κ, σOpt))) =
        PMF.pure true := by
      rw [eval_oeuCmaExperiment, tvpdHorsScheme_keyGen, eval_tvpdHorsKeyGen, PMF.bind_map]
      have hfind₀ : tvpdHorsFindCtr idxM (m₀ κ) = some 0 := tvpdHorsFindCtr_eq_some_zero hinj₀
      have hconst : ∀ sk : TvpdHorsSecretKey (P κ),
          (ProbComp.eval ((do let σOpt ← ProbOracleComp.query (m₀ κ); return (m₁ κ, σOpt) :
              ProbOracleComp (fun _ : Fin (2 ^ (κ + 2)) => Option (TvpdHorsSig (P κ)))
                (Fin (2 ^ (κ + 2)) × Option (TvpdHorsSig (P κ)))).runLogWith
            ((Signer.ofSign (tvpdHorsScheme (P κ) (h κ) idxM (tSign κ) (tVer κ)).sign).oneTime
              sk))).map
            (fun ⟨⟨m, σ⟩, log⟩ =>
              (tvpdHorsScheme (P κ) (h κ) idxM (tSign κ) (tVer κ)).verify
                (ohbfInsertFin (P κ).ohbf (h κ) fun i => (sk i, i)) m σ &&
                freshMessage m σ log) = PMF.pure true := by
        intro sk
        have hsign₀ : tvpdHorsSign (P κ) idxM (tSign κ) sk (m₀ κ) =
            some ⟨fun j => sk (idxM (m₀ κ, 0) j), 0⟩ :=
          (tvpdHorsSign_eq_some_iff (P κ) idxM (tSign κ) sk (m₀ κ) _).2 ⟨htS κ, hfind₀, rfl⟩
        simp only [ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
          ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
          StateT.run_pure, ProbOracleComp.logOracle_run, Signer.oneTime_nil, Signer.ofSign_apply,
          tvpdHorsScheme_sign, hsign₀, List.nil_append, ProbComp.eval_bind, ProbComp.eval_map,
          ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, tvpdHorsScheme_verify,
          tvpdHorsVerify_some]
        have hfresh : freshMessage (m₁ κ)
            (some (TvpdHorsSig.mk (fun j => sk (idxM (m₀ κ, 0) j)) 0))
            [(m₀ κ, some (TvpdHorsSig.mk (fun j => sk (idxM (m₀ κ, 0) j)) 0))] = true := by
          simp [freshMessage, hne]
        have hver : tvpdHorsVerifySig (P κ) (h κ) idxM (tVer κ)
            (ohbfInsertFin (P κ).ohbf (h κ) fun i => (sk i, i)) (m₁ κ)
            ⟨fun j => sk (idxM (m₀ κ, 0) j), 0⟩ = true := by
          rw [tvpdHorsVerifySig_eq_true_iff]
          refine ⟨htV κ, hidx_eq ▸ hinj₀, fun j => ?_⟩
          rw [hidx_eq]
          exact ohbfCheck_insertFin_of_mem (P κ).ohbf (h κ) (fun i => (sk i, i)) (idxM (m₀ κ, 0) j)
        rw [hver, hfresh]
        rfl
      simp only [Function.comp_def, hconst, PMF.bind_const]
    simp only [Experiment.succProbability, heval, Game.succProbability]
    simp

/-! ### 5. Sign Typo `-p` in Proof Prose (`main.tex:662`) -/

/-- Counterexample confirming the sign typo `-p` at `main.tex:662`: for any `p > 0` and `t > 0`,
`(1 - (∏_{j=1}^p exp(-t / n_j))^(1/p))^(-p) > 1`, so it cannot represent a false-positive
probability in `[0, 1]`. -/
theorem prose_neg_exp_gt_one (t : ℕ) (P : OhbfParams) (hp : 0 < P.p) (ht : 0 < t) :
    (1 : ℝ) <
      (1 - (∏ j : Fin P.p, Real.exp (-(t : ℝ) / P.partSize j)) ^ (1 / (P.p : ℝ))) ^
        (-(P.p : ℤ)) := by
  have hprod : (∏ j : Fin P.p, Real.exp (-(t : ℝ) / P.partSize j)) =
      Real.exp (∑ j : Fin P.p, -(t : ℝ) / P.partSize j) :=
    (Real.exp_sum Finset.univ (fun j : Fin P.p => -(t : ℝ) / P.partSize j)).symm
  rw [hprod, ← Real.exp_mul]
  have hsum_neg : (∑ j : Fin P.p, -(t : ℝ) / P.partSize j) * (1 / (P.p : ℝ)) < 0 := by
    have hs : ∑ j : Fin P.p, -(t : ℝ) / P.partSize j < 0 :=
      Finset.sum_neg (fun j _ =>
        div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr ht))
          (Nat.cast_pos.mpr (P.partSize_pos j))) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    exact mul_neg_of_neg_of_pos hs (div_pos one_pos (Nat.cast_pos.mpr hp))
  have hexp_pos : 0 < Real.exp ((∑ j : Fin P.p, -(t : ℝ) / P.partSize j) * (1 / (P.p : ℝ))) :=
    Real.exp_pos _
  have hexp_lt1 : Real.exp ((∑ j : Fin P.p, -(t : ℝ) / P.partSize j) * (1 / (P.p : ℝ))) < 1 :=
    Real.exp_lt_one_iff.2 hsum_neg
  have hbase_pos : 0 < 1 - Real.exp ((∑ j : Fin P.p, -(t : ℝ) / P.partSize j) * (1 / (P.p : ℝ))) :=
    by linarith
  have hbase_lt1 : 1 - Real.exp ((∑ j : Fin P.p, -(t : ℝ) / P.partSize j) * (1 / (P.p : ℝ))) < 1 :=
    by linarith
  rw [zpow_neg, zpow_natCast, one_lt_inv₀ (pow_pos hbase_pos _)]
  exact pow_lt_one₀ hbase_pos.le hbase_lt1 hp.ne'

end Papers.arxiv_2409_10813
