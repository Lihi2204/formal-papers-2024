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
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind

/-!
# Correctness and Security Reductions for `TVPD-HORS` (`arXiv:2409.10813`)

This module proves the functional correctness, time-validity rejection, weak-message rejection,
exhaustive forgery case decomposition, and repaired concrete and asymptotic `OEU-CMA` security
reductions for `TVPD-HORS` (Algorithm 1 and Theorem 1, `main.tex:355-401, 644-677`).

## Main definitions

* `Papers.arxiv_2409_10813.rsrReduction`, `rsrReduction1`: explicit reductions from any
  one-time `TVPD-HORS` forger to truncated-hash collision (`Coll`), strict 1-subset-resilience
  (`StrictRSR`), and standard distinct-message 1-subset-resilience (`1-RSR`).
* `Papers.arxiv_2409_10813.pdsRevealReduction`: explicit stateful reduction translating any
  one-time `TVPD-HORS` forger into a 1-reveal `OHBF` adversary (`OhbfRevealAdversary`).
* `Papers.arxiv_2409_10813.koaPdsReduction`: explicit 0-query (`EU-KOA`) reduction to the
  literal Definition 5 non-adaptive `OHBF` games (`ohbfCrExperiment`, `ohbfOwExperiment`).

## Main results

* `Papers.arxiv_2409_10813.tvpdHorsVerify_sign_eq_true`, `tvpdHorsScheme_correct`:
  completeness of `TVPD-HORS` whenever time validity holds and each message admits a distinct-index
  counter.
* `Papers.arxiv_2409_10813.tvpdHorsVerify_eq_false_of_expired`,
  `succProbability_oeuCma_eq_zero_of_expired`: verification always rejects outside
  `[T_0, T_0 + T_Δ]` in time-valid mode, forcing zero forgery probability.
* `Papers.arxiv_2409_10813.tvpdHorsVerify_eq_false_of_not_injective`: weak-message rejection.
* `Papers.arxiv_2409_10813.tvpdHors_forgery_cases`: exhaustive four-way decomposition of every
  valid `OEU-CMA` forgery into `Coll`, `StrictRSR`, unrevealed `OHBF-CR`, or unrevealed `OHBF-OW`.
* `Papers.arxiv_2409_10813.succProbability_oeuCma_le_three_terms`,
  `succProbability_oeuCma_le_four_terms`: exact zero-loss finite `OEU-CMA` union bounds repairing
  Theorem 1 (`main.tex:644-653`).
* `Papers.arxiv_2409_10813.succProbability_koa_le_ohbf`: exact 0-query reduction to literal
  Definition 5 `OHBF-CR` and `OHBF-OW`.
* `Papers.arxiv_2409_10813.tvpdHors_oeuCma_negligible`, `tvpdHors_oeuCma_secure`: asymptotic
  `OEU-CMA` security under standard Lean axioms using `Cslib.Crypto.Negligible` and
  `Cslib.Crypto.Game.Indistinguishable`.
* `Papers.arxiv_2409_10813.tvpdHors_nonvacuity_sec32`: unconditional non-degenerate witness on
  the Section IV.B 32-bit parameters (`t = 64, k = 16, p = 8`, 995-byte `OHBF`).
-/

public section

namespace Papers.arxiv_2409_10813

open Cslib Cslib.Crypto Cslib.BitString Cslib.Probability
open scoped NNReal

/-! ### Correctness, Time-Validity Rejection, and Weak-Message Rejection -/

/-- Whenever `tvpdHorsSign` returns `some σ` under a supported key pair and `tVer` passes the
time-validity check, `tvpdHorsVerifySig` accepts `σ`. -/
theorem tvpdHorsVerify_sign_eq_true (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) {tSign tVer : ℕ}
    (htVer : timeValid P.timeCfg tVer = true) (sk : TvpdHorsSecretKey P) (m : M)
    {σ : TvpdHorsSig P} (hsign : tvpdHorsSign P idxMap tSign sk m = some σ) :
    tvpdHorsVerifySig P h idxMap tVer (ohbfInsertFin P.ohbf h (fun i => (sk i, i))) m σ = true := by
  obtain ⟨-, hfind, helems⟩ := (tvpdHorsSign_eq_some_iff P idxMap tSign sk m σ).1 hsign
  rw [tvpdHorsVerifySig_eq_true_iff]
  refine ⟨htVer, injective_of_tvpdHorsFindCtr_eq_some hfind, fun j => ?_⟩
  rw [helems]
  exact ohbfCheck_insertFin_of_mem P.ohbf h (fun i => (sk i, i)) (idxMap (m, σ.ctr) j)

/-- Completeness of `TVPD-HORS`: if both signing and verification timestamps are valid and every
message admits a counter with `k` pairwise-distinct indices, then `tvpdHorsScheme` is `Correct`. -/
theorem tvpdHorsScheme_correct (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) {tSign tVer : ℕ}
    (htSign : timeValid P.timeCfg tSign = true)
    (htVer : timeValid P.timeCfg tVer = true)
    (hctr : ∀ m : M, ∃ ctr : ℕ, Function.Injective (idxMap (m, ctr))) :
    (tvpdHorsScheme P h idxMap tSign tVer).Correct := by
  intro keys hkeys m σ hσ
  rw [tvpdHorsScheme_keyGen, mem_support_tvpdHorsKeyGen_iff] at hkeys
  simp only [tvpdHorsScheme_sign, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hσ
  subst hσ
  obtain ⟨ctr, hfind, _⟩ := tvpdHorsFindCtr_eq_some_of_exists (hctr m)
  have hsign : tvpdHorsSign P idxMap tSign keys.2 m =
      some ⟨fun j => keys.2 (idxMap (m, ctr) j), ctr⟩ :=
    (tvpdHorsSign_eq_some_iff P idxMap tSign keys.2 m _).2 ⟨htSign, hfind, rfl⟩
  rw [hsign, tvpdHorsScheme_verify, tvpdHorsVerify_some, hkeys]
  exact tvpdHorsVerify_sign_eq_true P h idxMap htVer keys.2 m hsign

/-- Time-validity rejection (Algorithm 1 Step 1 of `Ver`, `main.tex:393`): in non-high-security
mode, any timestamp `tVer ∉ [T_0, T_0 + T_Δ]` causes `tvpdHorsVerify` to return `false`. -/
theorem tvpdHorsVerify_eq_false_of_expired (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) {tVer : ℕ}
    (hexp : timeValid P.timeCfg tVer = false) (pk : TvpdHorsPublicKey P) (m : M)
    (σ : Option (TvpdHorsSig P)) :
    tvpdHorsVerify P h idxMap tVer pk m σ = false := by
  cases σ with
  | none => exact tvpdHorsVerify_none P h idxMap tVer pk m
  | some σ' =>
    rw [tvpdHorsVerify_some]
    cases hval : tvpdHorsVerifySig P h idxMap tVer pk m σ'
    · rfl
    · have htv := ((tvpdHorsVerifySig_eq_true_iff P h idxMap tVer pk m σ').1 hval).1
      rw [hexp] at htv
      cases htv

/-- Weak-message rejection (Algorithm 1 Step 6 of `Ver`, `main.tex:398`): if `idxMap (m, σ.ctr)`
contains repeated indices, `tvpdHorsVerifySig` rejects `σ`. -/
theorem tvpdHorsVerify_eq_false_of_not_injective (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tVer : ℕ)
    (pk : TvpdHorsPublicKey P) (m : M) (σ : TvpdHorsSig P)
    (hninj : ¬ Function.Injective (idxMap (m, σ.ctr))) :
    tvpdHorsVerifySig P h idxMap tVer pk m σ = false := by
  cases hval : tvpdHorsVerifySig P h idxMap tVer pk m σ
  · rfl
  · exact (hninj ((tvpdHorsVerifySig_eq_true_iff P h idxMap tVer pk m σ).1 hval).2.1).elim

/-- Outside the valid time interval in time-valid mode, every `OEU-CMA` forger has success
probability `0`. -/
theorem succProbability_oeuCma_eq_zero_of_expired (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ) {tVer : ℕ}
    (hexp : timeValid P.timeCfg tVer = false)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    (oeuCmaExperiment (tvpdHorsScheme P h idxMap tSign tVer) A).succProbability = 0 := by
  have heval :
      ProbComp.eval (oeuCmaExperiment (tvpdHorsScheme P h idxMap tSign tVer) A) =
        PMF.pure false := by
    rw [eval_oeuCmaExperiment]
    have hzero : ∀ pk sk,
        (ProbComp.eval ((A pk).runLogWith
            ((Signer.ofSign (tvpdHorsScheme P h idxMap tSign tVer).sign).oneTime sk))).map
          (fun ⟨⟨m, σ⟩, log⟩ =>
            (tvpdHorsScheme P h idxMap tSign tVer).verify pk m σ && freshMessage m σ log) =
          PMF.pure false := by
      intro pk sk
      have hconst : (fun x : (M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P)) =>
          (tvpdHorsScheme P h idxMap tSign tVer).verify pk x.1.1 x.1.2 &&
            freshMessage x.1.1 x.1.2 x.2) = fun _ => false := by
        funext ⟨⟨m, σ⟩, log⟩
        rw [tvpdHorsScheme_verify, tvpdHorsVerify_eq_false_of_expired P h idxMap hexp pk m σ,
          Bool.false_and]
      rw [hconst]
      exact PMF.map_const _ false
    simp only [hzero, PMF.bind_const]
  simp only [Experiment.succProbability, heval, Game.succProbability]
  simp

/-! ### Exhaustive Four-Way Forgery Case Decomposition -/

/-- Revealed index set of a 1-query `TVPD-HORS` signing log. -/
def logRevealedSet (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) :
    List (M × Option (TvpdHorsSig P)) → Finset (Fin P.hors.t)
  | (m, some σ) :: _ => hashIndexSet idxMap m σ.ctr
  | _ => ∅

/-- Exhaustive four-way decomposition of any valid one-time forgery (`main.tex:655-666`):
given a valid forgery `(mStar, some σStar)` with `freshMessage mStar (some σStar) log = true`,
at least one of the four failure events holds:
1. Truncated-hash collision (`collWin`) with the queried `(m, σ.ctr)`,
2. Strict 1-subset-resilience violation (`strictRsrWin`) against the queried `(m, σ.ctr)`,
3. Unrevealed `OHBF` false positive (`CR_k`), or
4. Unrevealed `OHBF` secret-key recovery (`OW_k`). -/
theorem tvpdHors_forgery_cases (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tVer : ℕ)
    (pk : TvpdHorsPublicKey P) (sk : TvpdHorsSecretKey P)
    (mStar : M) (σStar : TvpdHorsSig P) (log : List (M × Option (TvpdHorsSig P)))
    (hver : tvpdHorsVerifySig P h idxMap tVer pk mStar σStar = true)
    (hfresh : freshMessage mStar (some σStar) log = true) :
    (∃ m σ, log.head? = some (m, some σ) ∧ collWin idxMap (m, σ.ctr) (mStar, σStar.ctr) = true) ∨
    (∃ m σ, log.head? = some (m, some σ) ∧
      strictRsrWin idxMap (m, σ.ctr) (mStar, σStar.ctr) = true) ∨
    (∃ j : Fin P.hors.k,
      idxMap (mStar, σStar.ctr) j ∉ logRevealedSet P idxMap log ∧
        σStar.elems j ≠ sk (idxMap (mStar, σStar.ctr) j) ∧
        ohbfCheck h pk (σStar.elems j, idxMap (mStar, σStar.ctr) j) = true) ∨
    (∃ j : Fin P.hors.k,
      idxMap (mStar, σStar.ctr) j ∉ logRevealedSet P idxMap log ∧
        σStar.elems j = sk (idxMap (mStar, σStar.ctr) j) ∧
        ohbfCheck h pk (σStar.elems j, idxMap (mStar, σStar.ctr) j) = true) := by
  have hchecks := ((tvpdHorsVerifySig_eq_true_iff P h idxMap tVer pk mStar σStar).1 hver).2.2
  have hnotMem : mStar ∉ log.map Prod.fst := by
    simpa only [freshMessage, decide_eq_true_eq] using hfresh
  by_cases hsub : hashIndexSet idxMap mStar σStar.ctr ⊆ logRevealedSet P idxMap log
  · cases log with
    | nil =>
      have j0 : Fin P.hors.k := ⟨0, P.hors.hk⟩
      have hmem : idxMap (mStar, σStar.ctr) j0 ∈ hashIndexSet idxMap mStar σStar.ctr :=
        (mem_hashIndexSet_iff idxMap mStar σStar.ctr _).2 ⟨j0, rfl⟩
      exact (Finset.notMem_empty _ (hsub hmem)).elim
    | cons entry rest =>
      rcases entry with ⟨m, σopt⟩
      cases σopt with
      | none =>
        have j0 : Fin P.hors.k := ⟨0, P.hors.hk⟩
        have hmem : idxMap (mStar, σStar.ctr) j0 ∈ hashIndexSet idxMap mStar σStar.ctr :=
          (mem_hashIndexSet_iff idxMap mStar σStar.ctr _).2 ⟨j0, rfl⟩
        exact (Finset.notMem_empty _ (hsub hmem)).elim
      | some σ =>
        have hm_ne : mStar ≠ m := fun heq => hnotMem (by simp [heq])
        have hpair_ne : (mStar, σStar.ctr) ≠ (m, σ.ctr) := fun heq =>
          hm_ne (congrArg Prod.fst heq)
        by_cases hidx : idxMap (mStar, σStar.ctr) = idxMap (m, σ.ctr)
        · left
          refine ⟨m, σ, rfl, (collWin_eq_true_iff idxMap (m, σ.ctr) (mStar, σStar.ctr)).2 ?_⟩
          exact ⟨hpair_ne, hidx⟩
        · right; left
          refine ⟨m, σ, rfl, (strictRsrWin_eq_true_iff idxMap (m, σ.ctr) (mStar, σStar.ctr)).2 ?_⟩
          rw [← hashIndexSet_eq_image, ← hashIndexSet_eq_image]
          exact ⟨hpair_ne, hidx, hsub⟩
  · have hex : ∃ j : Fin P.hors.k, idxMap (mStar, σStar.ctr) j ∉ logRevealedSet P idxMap log := by
      by_contra hnone
      apply hsub
      intro x hx
      obtain ⟨j, rfl⟩ := (mem_hashIndexSet_iff idxMap mStar σStar.ctr x).1 hx
      by_contra hx'
      exact hnone ⟨j, hx'⟩
    obtain ⟨j, hj⟩ := hex
    by_cases hsec : σStar.elems j = sk (idxMap (mStar, σStar.ctr) j)
    · right; right; right
      exact ⟨j, hj, hsec, hchecks j⟩
    · right; right; left
      exact ⟨j, hj, hsec, hchecks j⟩

/-! ### Explicit Reductions for `1-RSR`, `StrictRSR`, `Coll`, and `k`-Reveal `OHBF` -/

/-- Explicit reduction from any one-time `TVPD-HORS` forger `A` to a pair-finding adversary
against `StrictRSR` and `Coll` on `idxMap`. -/
noncomputable def rsrReduction (P : TvpdHorsParams) {M : Type} [Inhabited M]
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    ProbComp ((M × ℕ) × (M × ℕ)) := do
  let (pk, sk) ← tvpdHorsKeyGen P h
  let ((mStar, σStar), log) ← (A pk).runLogWith
    ((Signer.ofSign fun sk m => pure (tvpdHorsSign P idxMap tSign sk m)).oneTime sk)
  match log, σStar with
  | (m, some σ) :: _, some σ' => return ((m, σ.ctr), (mStar, σ'.ctr))
  | _, _ => return ((default, 0), (default, 0))

/-- Explicit reduction from any one-time `TVPD-HORS` forger `A` to a 1-subset-resilience
(`r = 1`) adversary against `idxMap`. -/
noncomputable def rsrReduction1 (P : TvpdHorsParams) {M : Type} [Inhabited M]
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    ProbComp ((Fin 1 → M × ℕ) × (M × ℕ)) := do
  let (x₁, x₂) ← rsrReduction P h idxMap tSign A
  return (fun _ => x₁, x₂)

/-- First unrevealed coordinate `j : Fin k` of `idxMap (mStar, σ.ctr)` outside `S`, if any. -/
def firstUnrevealed {k t : ℕ} (S : Finset (Fin t)) (tuple : Fin k → Fin t) : Option (Fin k) :=
  (List.finRange k).find? fun j => decide (tuple j ∉ S)

private theorem firstUnrevealed_eq_some_spec {k t : ℕ} {S : Finset (Fin t)}
    {tuple : Fin k → Fin t} {j : Fin k} (h : firstUnrevealed S tuple = some j) :
    tuple j ∉ S := by
  have hfind := List.find?_some h
  simpa only [decide_eq_true_eq] using hfind

private theorem firstUnrevealed_isSome_of_exists {k t : ℕ} {S : Finset (Fin t)}
    {tuple : Fin k → Fin t} (hex : ∃ j : Fin k, tuple j ∉ S) :
    ∃ j : Fin k, firstUnrevealed S tuple = some j ∧ tuple j ∉ S := by
  have hsome : (firstUnrevealed S tuple).isSome := by
    rw [firstUnrevealed, List.find?_isSome]
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, List.mem_finRange j, decide_eq_true_iff.2 hj⟩
  rcases Option.isSome_iff_exists.1 hsome with ⟨j, hj⟩
  exact ⟨j, hj, firstUnrevealed_eq_some_spec hj⟩

/-- Extract a candidate `(s', i')` from a `TVPD-HORS` output `(mStar, σStar)` and revealed set
`S`. -/
def extractOhbfCandidate (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t)
    (S : Finset (Fin P.hors.t)) (out : M × Option (TvpdHorsSig P)) :
    Cslib.BitString P.hors.l × Fin P.hors.t :=
  match out.2 with
  | none => (fun _ => false, ⟨0, P.hors.ht⟩)
  | some σ =>
    match firstUnrevealed S (idxMap (out.1, σ.ctr)) with
    | none => (fun _ => false, ⟨0, P.hors.ht⟩)
    | some j => (σ.elems j, idxMap (out.1, σ.ctr) j)

/-- Stateful oracle handler translating one-time `TVPD-HORS` signing queries into at most one
`k`-subset reveal query to `ohbfRevealSigner`. -/
noncomputable def signToRevealHandler (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ) :
    (q : ℕ ⊕ M) →
      StateT (Option (Finset (Fin P.hors.t)))
        (ProbOracleComp (fun _ : Fin P.hors.k → Fin P.hors.t =>
          Fin P.hors.k → Cslib.BitString P.hors.l))
        ((unifSpec ⊕ₒ (fun _ : M => Option (TvpdHorsSig P))) q)
  | Sum.inl n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))
  | Sum.inr m => fun st =>
    match st with
    | some S => pure (none, some S)
    | none =>
      if timeValid P.timeCfg tSign then
        match tvpdHorsFindCtr idxMap m with
        | some ctr => do
          let elems ← ProbOracleComp.query (idxMap (m, ctr))
          return (some ⟨elems, ctr⟩, some (hashIndexSet idxMap m ctr))
        | none => pure (none, some ∅)
      else
        pure (none, some ∅)

/-- Translate a `TVPD-HORS` oracle program into a `k`-reveal `OHBF` oracle program carrying the
revealed index set. -/
noncomputable def simSignToReveal (P : TvpdHorsParams) {M α : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (prog : ProbOracleComp (fun _ : M => Option (TvpdHorsSig P)) α) :
    ProbOracleComp (fun _ : Fin P.hors.k → Fin P.hors.t =>
        Fin P.hors.k → Cslib.BitString P.hors.l)
      (α × Option (Finset (Fin P.hors.t))) :=
  (OracleComp.interpret (signToRevealHandler P idxMap tSign) prog).run none

/-- Explicit reduction from any one-time `TVPD-HORS` forger `A` to a 1-reveal `OHBF` adversary
`OhbfRevealAdversary P`. -/
noncomputable def pdsRevealReduction (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    OhbfRevealAdversary P := fun pk => do
  let (out, st) ← simSignToReveal P idxMap tSign (A pk)
  return extractOhbfCandidate P idxMap (st.getD ∅) out

/-- Explicit 0-query (`EU-KOA`) reduction from a query-free forger `A` to a literal Definition 5
non-adaptive `OHBF` adversary `OhbfAdversary P`. -/
def koaPdsReduction (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t)
    (A : TvpdHorsPublicKey P → ProbComp (M × Option (TvpdHorsSig P))) :
    OhbfAdversary P := fun pk => do
  let out ← A pk
  return extractOhbfCandidate P idxMap ∅ out

/-! ### Exact Simulation Law for `pdsRevealReduction` -/

private def signRevealRel (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t)
    (log : List (M × Option (TvpdHorsSig P)))
    (st : Option (Finset (Fin P.hors.t)))
    (rlog : List ((Fin P.hors.k → Fin P.hors.t) × (Fin P.hors.k → Cslib.BitString P.hors.l))) :
    Prop :=
  (log = [] ∧ st = none ∧ rlog = []) ∨
  (∃ m σ, log = [(m, some σ)] ∧ st = some (hashIndexSet idxMap m σ.ctr) ∧
    rlog = [(idxMap (m, σ.ctr), σ.elems)]) ∨
  (∃ m, log = [(m, none)] ∧ st = some ∅ ∧ rlog = [])

private theorem signRevealRel_revealed_eq {P : TvpdHorsParams} {M : Type}
    {idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t}
    {log : List (M × Option (TvpdHorsSig P))} {st : Option (Finset (Fin P.hors.t))}
    {rlog : List ((Fin P.hors.k → Fin P.hors.t) × (Fin P.hors.k → Cslib.BitString P.hors.l))}
    (hrel : signRevealRel P idxMap log st rlog) :
    st.getD ∅ = logRevealedSet P idxMap log := by
  rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨m, σ, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ <;> rfl

private theorem signRevealRel_unrevealed {P : TvpdHorsParams} {M : Type}
    {idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t}
    {log : List (M × Option (TvpdHorsSig P))} {st : Option (Finset (Fin P.hors.t))}
    {rlog : List ((Fin P.hors.k → Fin P.hors.t) × (Fin P.hors.k → Cslib.BitString P.hors.l))}
    (hrel : signRevealRel P idxMap log st rlog) {i' : Fin P.hors.t}
    (hi : i' ∉ logRevealedSet P idxMap log) :
    isUnrevealedIndex i' rlog = true := by
  rw [isUnrevealedIndex_eq_true_iff]
  rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨m, σ, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩
  · intro entry hentry
    cases hentry
  · intro entry hentry j hEq
    simp only [List.mem_singleton] at hentry
    subst hentry
    apply hi
    exact (mem_hashIndexSet_iff idxMap m σ.ctr i').2 ⟨j, hEq⟩
  · intro entry hentry
    cases hentry

private def logToSimState (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) :
    List (M × Option (TvpdHorsSig P)) →
      Option (Finset (Fin P.hors.t)) ×
        List ((Fin P.hors.k → Fin P.hors.t) × (Fin P.hors.k → Cslib.BitString P.hors.l))
  | [] => (none, [])
  | (m, some σ) :: _ => (some (hashIndexSet idxMap m σ.ctr), [(idxMap (m, σ.ctr), σ.elems)])
  | (_, none) :: _ => (some ∅, [])

private theorem eval_simSignToReveal_runState (P : TvpdHorsParams) {M α : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (sk : TvpdHorsSecretKey P)
    (prog : ProbOracleComp (fun _ : M => Option (TvpdHorsSig P)) α) :
    ∀ (log : List (M × Option (TvpdHorsSig P))) (st : Option (Finset (Fin P.hors.t)))
      (rlog : List ((Fin P.hors.k → Fin P.hors.t) × (Fin P.hors.k → Cslib.BitString P.hors.l))),
      signRevealRel P idxMap log st rlog →
      ProbComp.eval
        ((((OracleComp.interpret (signToRevealHandler P idxMap tSign) prog).run st).runState
          (ProbOracleComp.logOracle (ohbfRevealSigner P sk))).run rlog) =
      (ProbComp.eval
        ((prog.runState
          (ProbOracleComp.logOracle
            ((Signer.ofSign fun sk m => pure (tvpdHorsSign P idxMap tSign sk m)).oneTime sk))).run
          log)).map
        fun ⟨a, log'⟩ =>
          ((a, (logToSimState P idxMap log').1), (logToSimState P idxMap log').2) := by
  induction prog using OracleComp.induction with
  | pure a =>
    intro log st rlog hrel
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbOracleComp.runState_pure,
      ProbComp.eval_pure, PMF.pure_map]
    rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨m, σ, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩ <;> rfl
  | query_bind q cont ih =>
    intro log st rlog hrel
    cases q with
    | inl n =>
      have hbindL :
          OracleComp.interpret (signToRevealHandler P idxMap tSign)
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) =
          (signToRevealHandler P idxMap tSign (Sum.inl n)) >>= fun a =>
            OracleComp.interpret (signToRevealHandler P idxMap tSign) (cont a) := by
        rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query]
      have hbindR :
          ProbOracleComp.runState
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)
            (ProbOracleComp.logOracle
              ((Signer.ofSign fun sk m => pure (tvpdHorsSign P idxMap tSign sk m)).oneTime sk)) =
          (StateT.lift (ProbComp.unifFin n)) >>= fun a =>
            ProbOracleComp.runState (cont a)
              (ProbOracleComp.logOracle
                ((Signer.ofSign fun sk m => pure (tvpdHorsSign P idxMap tSign sk m)).oneTime
                  sk)) := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
        rfl
      rw [hbindL, hbindR]
      simp only [signToRevealHandler, StateT.run_bind, StateT.run_lift,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
        StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
        PMF.map_bind]
      refine congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin n))) (funext fun x => ?_)
      exact ih x log st rlog hrel
    | inr m =>
      have hbindL :
          OracleComp.interpret (signToRevealHandler P idxMap tSign)
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inr m)) cont) =
          (signToRevealHandler P idxMap tSign (Sum.inr m)) >>= fun a =>
            OracleComp.interpret (signToRevealHandler P idxMap tSign) (cont a) := by
        rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query]
      have hbindR :
          ProbOracleComp.runState
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inr m)) cont)
            (ProbOracleComp.logOracle
              ((Signer.ofSign fun sk m => pure (tvpdHorsSign P idxMap tSign sk m)).oneTime sk)) =
          (ProbOracleComp.logOracle
            ((Signer.ofSign fun sk m => pure (tvpdHorsSign P idxMap tSign sk m)).oneTime sk) m) >>=
            fun a =>
              ProbOracleComp.runState (cont a)
                (ProbOracleComp.logOracle
                  ((Signer.ofSign fun sk m => pure (tvpdHorsSign P idxMap tSign sk m)).oneTime
                    sk)) := by
        rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.runState_bind]
        congr 1
        exact ProbOracleComp.runState_query m _
      rw [hbindL, hbindR]
      rw [StateT.run_bind, StateT.run_bind]
      rcases hrel with ⟨rfl, rfl, rfl⟩ | ⟨m₀, σ₀, rfl, rfl, rfl⟩ | ⟨m₀, rfl, rfl, rfl⟩
      · -- Case `log = []`, `st = none`, `rlog = []`: first query answered
        simp only [signToRevealHandler, ProbOracleComp.logOracle_run, Signer.oneTime_nil,
          Signer.ofSign_apply, List.nil_append]
        cases htv : timeValid P.timeCfg tSign
        · have hsign_none : tvpdHorsSign P idxMap tSign sk m = none := by
            cases hs : tvpdHorsSign P idxMap tSign sk m with
            | none => rfl
            | some σ =>
              have ht := ((tvpdHorsSign_eq_some_iff P idxMap tSign sk m σ).1 hs).1
              rw [htv] at ht
              cases ht
          rw [hsign_none]
          simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runState_bind,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_map, PMF.pure_map]
          exact ih none [(m, none)] (some ∅) [] (Or.inr (Or.inr ⟨m, rfl, rfl, rfl⟩))
        · cases hfind : tvpdHorsFindCtr idxMap m with
          | none =>
            have hsign_none : tvpdHorsSign P idxMap tSign sk m = none := by
              cases hs : tvpdHorsSign P idxMap tSign sk m with
              | none => rfl
              | some σ =>
                have hf := ((tvpdHorsSign_eq_some_iff P idxMap tSign sk m σ).1 hs).2.1
                rw [hfind] at hf
                cases hf
            rw [hsign_none]
            simp only [↓reduceIte, ProbOracleComp.runState_bind,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_map,
              PMF.pure_map]
            exact ih none [(m, none)] (some ∅) [] (Or.inr (Or.inr ⟨m, rfl, rfl, rfl⟩))
          | some ctr =>
            have hsign_some : tvpdHorsSign P idxMap tSign sk m =
                some ⟨fun j => sk (idxMap (m, ctr) j), ctr⟩ :=
              (tvpdHorsSign_eq_some_iff P idxMap tSign sk m _).2 ⟨htv, hfind, rfl⟩
            rw [hsign_some]
            have hstep :
                ((StateT.run (fun st : Option (Finset (Fin P.hors.t)) =>
                  match st with
                  | some S => pure (none, some S)
                  | none =>
                    if true = true then do
                      let elems ← ProbOracleComp.query (idxMap (m, ctr))
                      pure (some (TvpdHorsSig.mk elems ctr), some (hashIndexSet idxMap m ctr))
                    else pure (none, some ∅)) none).runState
                  (ProbOracleComp.logOracle (ohbfRevealSigner P sk))).run [] =
                pure ((some (TvpdHorsSig.mk (fun j => sk (idxMap (m, ctr) j)) ctr),
                  some (hashIndexSet idxMap m ctr)),
                  [(idxMap (m, ctr), fun j => sk (idxMap (m, ctr) j))]) := by
              change (((do
                  let elems ← ProbOracleComp.query (idxMap (m, ctr))
                  pure (some (TvpdHorsSig.mk elems ctr), some (hashIndexSet idxMap m ctr))).runState
                (ProbOracleComp.logOracle (ohbfRevealSigner P sk))).run []) = _
              simp only [ProbOracleComp.runState_bind,
                ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
                StateT.run_pure, ProbOracleComp.logOracle_run, ohbfRevealSigner_nil,
                List.nil_append, map_pure, pure_bind]
            rw [ProbOracleComp.runState_bind, StateT.run_bind, hstep]
            simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map,
              PMF.pure_bind]
            exact ih (some ⟨fun j => sk (idxMap (m, ctr) j), ctr⟩)
              [(m, some ⟨fun j => sk (idxMap (m, ctr) j), ctr⟩)]
              (some (hashIndexSet idxMap m ctr))
              [(idxMap (m, ctr), fun j => sk (idxMap (m, ctr) j))]
              (Or.inr (Or.inl ⟨m, ⟨fun j => sk (idxMap (m, ctr) j), ctr⟩, rfl, rfl, rfl⟩))
      · -- Case `log = [(m₀, some σ₀)]`: subsequent query refused
        simp only [signToRevealHandler, ProbOracleComp.logOracle_run, Signer.oneTime_cons,
          ProbOracleComp.runState_bind, pure_bind]
        exact ih none [(m₀, some σ₀)] (some (hashIndexSet idxMap m₀ σ₀.ctr))
          [(idxMap (m₀, σ₀.ctr), σ₀.elems)] (Or.inr (Or.inl ⟨m₀, σ₀, rfl, rfl, rfl⟩))
      · -- Case `log = [(m₀, none)]`: subsequent query refused
        simp only [signToRevealHandler, ProbOracleComp.logOracle_run, Signer.oneTime_cons,
          ProbOracleComp.runState_bind, pure_bind]
        exact ih none [(m₀, none)] (some ∅) [] (Or.inr (Or.inr ⟨m₀, rfl, rfl, rfl⟩))

private theorem eval_pdsRevealReduction_runLogWith (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P)))
    (pk : TvpdHorsPublicKey P) (sk : TvpdHorsSecretKey P) :
    ProbComp.eval ((pdsRevealReduction P idxMap tSign A pk).runLogWith (ohbfRevealSigner P sk)) =
      (ProbComp.eval ((A pk).runLogWith
          ((Signer.ofSign fun sk m => pure (tvpdHorsSign P idxMap tSign sk m)).oneTime sk))).map
        fun ⟨out, log⟩ =>
          (extractOhbfCandidate P idxMap ((logToSimState P idxMap log).1.getD ∅) out,
            (logToSimState P idxMap log).2) := by
  have hsim := eval_simSignToReveal_runState P idxMap tSign sk (A pk) [] none []
    (Or.inl ⟨rfl, rfl, rfl⟩)
  simp only [pdsRevealReduction, simSignToReveal, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rw [hsim, PMF.bind_map]
  rfl

private theorem logToSimState_revealed_eq (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t)
    (log : List (M × Option (TvpdHorsSig P))) :
    (logToSimState P idxMap log).1.getD ∅ = logRevealedSet P idxMap log := by
  cases log with
  | nil => rfl
  | cons e _ =>
    rcases e with ⟨m, σopt⟩
    cases σopt <;> rfl

private theorem logToSimState_unrevealed (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t)
    (log : List (M × Option (TvpdHorsSig P))) {i' : Fin P.hors.t}
    (hi : i' ∉ logRevealedSet P idxMap log) :
    isUnrevealedIndex i' (logToSimState P idxMap log).2 = true := by
  rw [isUnrevealedIndex_eq_true_iff]
  cases log with
  | nil => intro entry h; cases h
  | cons e _ =>
    rcases e with ⟨m, σopt⟩
    cases σopt with
    | none => intro entry h; cases h
    | some σ =>
      intro entry hentry j hEq
      simp only [logToSimState, List.mem_singleton] at hentry
      subst hentry
      exact hi ((mem_hashIndexSet_iff idxMap m σ.ctr i').2 ⟨j, hEq⟩)

/-! ### Repaired Theorem 1: Concrete and Asymptotic `OEU-CMA` Security Bounds -/

/-- Joint transcript distribution of a one-time `TVPD-HORS` execution: draws `(pk, sk)` and runs
`A pk` against the one-time signing oracle. -/
private noncomputable def tvpdHorsTranscriptDist (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    PMF ((TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P)))) :=
  (ProbComp.eval (tvpdHorsKeyGen P h)).bind fun keys =>
    (ProbComp.eval ((A keys.1).runLogWith
      ((Signer.ofSign fun sk m => pure (tvpdHorsSign P idxMap tSign sk m)).oneTime keys.2))).map
      fun res => (keys, res)

private theorem eval_oeuCma_eq_transcript (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    ProbComp.eval (oeuCmaExperiment (tvpdHorsScheme P h idxMap tSign tVer) A) =
      (tvpdHorsTranscriptDist P h idxMap tSign A).bind fun t =>
        PMF.pure (tvpdHorsVerify P h idxMap tVer t.1.1 t.2.1.1 t.2.1.2 &&
          freshMessage t.2.1.1 t.2.1.2 t.2.2) := by
  have hsign : (tvpdHorsScheme P h idxMap tSign tVer).sign =
      fun sk m => pure (tvpdHorsSign P idxMap tSign sk m) :=
    funext fun sk => funext fun m => tvpdHorsScheme_sign P h idxMap tSign tVer sk m
  rw [eval_oeuCmaExperiment, tvpdHorsTranscriptDist, PMF.bind_bind, hsign]
  simp only [tvpdHorsScheme_keyGen, tvpdHorsScheme_verify]
  refine congrArg (PMF.bind (ProbComp.eval (tvpdHorsKeyGen P h))) (funext fun ⟨pk, sk⟩ => ?_)
  rw [PMF.bind_map]
  rfl

private theorem eval_rsrReduction_bind (P : TvpdHorsParams) {M : Type}
    [Inhabited M] (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P)))
    (g : (M × ℕ) × (M × ℕ) → Bool) :
    (ProbComp.eval (rsrReduction P h idxMap tSign A)).bind (fun p => PMF.pure (g p)) =
      (tvpdHorsTranscriptDist P h idxMap tSign A).bind fun t =>
        PMF.pure (match t.2.2, t.2.1.2 with
          | (m, some σ) :: _, some σ' => g ((m, σ.ctr), (t.2.1.1, σ'.ctr))
          | _, _ => g ((default, 0), (default, 0))) := by
  simp only [rsrReduction, tvpdHorsTranscriptDist, ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg (PMF.bind (ProbComp.eval (tvpdHorsKeyGen P h))) (funext fun ⟨pk, sk⟩ => ?_)
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨mStar, σStar⟩, log⟩ => ?_)
  cases log with
  | nil => simp
  | cons e rest =>
    rcases e with ⟨m, σopt⟩
    cases σopt <;> cases σStar <;> simp

private theorem eval_strictRsr_reduction (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    [Inhabited M] (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    ProbComp.eval (strictRsrExperiment idxMap (rsrReduction P h idxMap tSign A)) =
      (tvpdHorsTranscriptDist P h idxMap tSign A).bind fun t =>
        PMF.pure (match t.2.2, t.2.1.2 with
          | (m, some σ) :: _, some σ' => strictRsrWin idxMap (m, σ.ctr) (t.2.1.1, σ'.ctr)
          | _, _ => strictRsrWin idxMap (default, 0) (default, 0)) := by
  rw [eval_strictRsrExperiment]
  exact eval_rsrReduction_bind P h idxMap tSign A (fun p => strictRsrWin idxMap p.1 p.2)

private theorem eval_coll_reduction (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    [Inhabited M] (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    ProbComp.eval (collExperiment idxMap (rsrReduction P h idxMap tSign A)) =
      (tvpdHorsTranscriptDist P h idxMap tSign A).bind fun t =>
        PMF.pure (match t.2.2, t.2.1.2 with
          | (m, some σ) :: _, some σ' => collWin idxMap (m, σ.ctr) (t.2.1.1, σ'.ctr)
          | _, _ => collWin idxMap (default, 0) (default, 0)) := by
  rw [eval_collExperiment]
  exact eval_rsrReduction_bind P h idxMap tSign A (fun p => collWin idxMap p.1 p.2)

private theorem eval_rsr1_reduction (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    [Inhabited M] (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    ProbComp.eval (rsrExperiment 1 idxMap (rsrReduction1 P h idxMap tSign A)) =
      (tvpdHorsTranscriptDist P h idxMap tSign A).bind fun t =>
        PMF.pure (match t.2.2, t.2.1.2 with
          | (m, some σ) :: _, some σ' =>
              rsrWin 1 idxMap (fun _ => (m, σ.ctr)) (t.2.1.1, σ'.ctr)
          | _, _ => rsrWin 1 idxMap (fun _ => (default, 0)) (default, 0)) := by
  rw [eval_rsrExperiment]
  simp only [rsrReduction1, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  exact eval_rsrReduction_bind P h idxMap tSign A (fun p => rsrWin 1 idxMap (fun _ => p.1) p.2)

private theorem eval_ohbfRevealCr_reduction (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    ProbComp.eval (ohbfRevealCrExperiment P h (pdsRevealReduction P idxMap tSign A)) =
      (tvpdHorsTranscriptDist P h idxMap tSign A).bind fun t =>
        let cand := extractOhbfCandidate P idxMap ((logToSimState P idxMap t.2.2).1.getD ∅) t.2.1
        PMF.pure (isUnrevealedIndex cand.2 (logToSimState P idxMap t.2.2).2 &&
          decide (cand.1 ≠ t.1.2 cand.2) && ohbfCheck h t.1.1 cand) := by
  rw [eval_ohbfRevealCrExperiment]
  simp only [tvpdHorsTranscriptDist, PMF.bind_bind]
  refine congrArg (PMF.bind (ProbComp.eval (tvpdHorsKeyGen P h))) (funext fun ⟨pk, sk⟩ => ?_)
  rw [eval_pdsRevealReduction_runLogWith, PMF.bind_map, PMF.bind_map]
  rfl

private theorem eval_ohbfRevealOw_reduction (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    ProbComp.eval (ohbfRevealOwExperiment P h (pdsRevealReduction P idxMap tSign A)) =
      (tvpdHorsTranscriptDist P h idxMap tSign A).bind fun t =>
        let cand := extractOhbfCandidate P idxMap ((logToSimState P idxMap t.2.2).1.getD ∅) t.2.1
        PMF.pure (isUnrevealedIndex cand.2 (logToSimState P idxMap t.2.2).2 &&
          decide (cand.1 = t.1.2 cand.2) && ohbfCheck h t.1.1 cand) := by
  rw [eval_ohbfRevealOwExperiment]
  simp only [tvpdHorsTranscriptDist, PMF.bind_bind]
  refine congrArg (PMF.bind (ProbComp.eval (tvpdHorsKeyGen P h))) (funext fun ⟨pk, sk⟩ => ?_)
  rw [eval_pdsRevealReduction_runLogWith, PMF.bind_map, PMF.bind_map]
  rfl

/-- **Repaired Theorem 1 (Four-term exact `OEU-CMA` union bound, `main.tex:644-653`)**:
for any `TVPD-HORS` parameters `P`, hash `h`, index map `idxMap`, timestamps `(tSign, tVer)`, and
any one-time forger `A`, the `OEU-CMA` forgery probability is bounded above by the sum of the
strict 1-subset-resilience, truncated-hash collision, `k`-reveal `OHBF-CR`, and `k`-reveal
`OHBF-OW` success probabilities of the explicit reductions `rsrReduction` and
`pdsRevealReduction`. -/
theorem succProbability_oeuCma_le_four_terms (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    [Inhabited M] (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    (oeuCmaExperiment (tvpdHorsScheme P h idxMap tSign tVer) A).succProbability ≤
      (strictRsrExperiment idxMap (rsrReduction P h idxMap tSign A)).succProbability +
      (collExperiment idxMap (rsrReduction P h idxMap tSign A)).succProbability +
      (ohbfRevealCrExperiment P h (pdsRevealReduction P idxMap tSign A)).succProbability +
      (ohbfRevealOwExperiment P h (pdsRevealReduction P idxMap tSign A)).succProbability := by
  simp only [Experiment.succProbability]
  rw [eval_oeuCma_eq_transcript, eval_strictRsr_reduction, eval_coll_reduction,
    eval_ohbfRevealCr_reduction, eval_ohbfRevealOw_reduction]
  set p := tvpdHorsTranscriptDist P h idxMap tSign A
  set fWin := fun t : (TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P))) =>
    tvpdHorsVerify P h idxMap tVer t.1.1 t.2.1.1 t.2.1.2 && freshMessage t.2.1.1 t.2.1.2 t.2.2
  set fStrict := fun t : (TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P))) =>
    match t.2.2, t.2.1.2 with
    | (m, some σ) :: _, some σ' => strictRsrWin idxMap (m, σ.ctr) (t.2.1.1, σ'.ctr)
    | _, _ => strictRsrWin idxMap (default, 0) (default, 0)
  set fColl := fun t : (TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P))) =>
    match t.2.2, t.2.1.2 with
    | (m, some σ) :: _, some σ' => collWin idxMap (m, σ.ctr) (t.2.1.1, σ'.ctr)
    | _, _ => collWin idxMap (default, 0) (default, 0)
  set fCr := fun t : (TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P))) =>
    let cand := extractOhbfCandidate P idxMap ((logToSimState P idxMap t.2.2).1.getD ∅) t.2.1
    isUnrevealedIndex cand.2 (logToSimState P idxMap t.2.2).2 &&
      decide (cand.1 ≠ t.1.2 cand.2) && ohbfCheck h t.1.1 cand
  set fOw := fun t : (TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P))) =>
    let cand := extractOhbfCandidate P idxMap ((logToSimState P idxMap t.2.2).1.getD ∅) t.2.1
    isUnrevealedIndex cand.2 (logToSimState P idxMap t.2.2).2 &&
      decide (cand.1 = t.1.2 cand.2) && ohbfCheck h t.1.1 cand
  have hpoint : ∀ t, fWin t = true →
      (fStrict t || fColl t) = true ∨ (fCr t || fOw t) = true := by
    rintro ⟨⟨pk, sk⟩, ⟨⟨mStar, σStar⟩, log⟩⟩ hwin
    simp only [fWin, Bool.and_eq_true] at hwin
    obtain ⟨hver, hfresh⟩ := hwin
    cases σStar with
    | none => simp at hver
    | some σ' =>
      rw [tvpdHorsVerify_some] at hver
      have hcases := tvpdHors_forgery_cases P h idxMap tVer pk sk mStar σ' log hver hfresh
      rcases hcases with ⟨m, σ, hhead, hcoll⟩ | ⟨m, σ, hhead, hstrict⟩ |
          ⟨j, hj, _, _⟩ | ⟨j, hj, _, _⟩
      · left
        cases log with
        | nil => cases hhead
        | cons e rest =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [fColl, hcoll, Bool.or_true]
      · left
        cases log with
        | nil => cases hhead
        | cons e rest =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [fStrict, hstrict, Bool.true_or]
      · right
        obtain ⟨j', hj'find, hj'unrev⟩ := firstUnrevealed_isSome_of_exists ⟨j, hj⟩
        have hchecks := ((tvpdHorsVerifySig_eq_true_iff P h idxMap tVer pk mStar σ').1 hver).2.2
        have hcand : extractOhbfCandidate P idxMap
            ((logToSimState P idxMap log).1.getD ∅) (mStar, some σ') =
            (σ'.elems j', idxMap (mStar, σ'.ctr) j') := by
          simp only [extractOhbfCandidate, logToSimState_revealed_eq, hj'find]
        have hunrev : isUnrevealedIndex (idxMap (mStar, σ'.ctr) j')
            (logToSimState P idxMap log).2 = true :=
          logToSimState_unrevealed P idxMap log hj'unrev
        have hchk : ohbfCheck h pk (σ'.elems j', idxMap (mStar, σ'.ctr) j') = true := hchecks j'
        by_cases hsec : σ'.elems j' = sk (idxMap (mStar, σ'.ctr) j')
        · simp only [fOw, hcand, hunrev, hchk, decide_eq_true hsec, Bool.and_self, Bool.or_true]
        · simp only [fCr, hcand, hunrev, hchk, decide_eq_true hsec, Bool.and_self, Bool.true_or]
      · right
        obtain ⟨j', hj'find, hj'unrev⟩ := firstUnrevealed_isSome_of_exists ⟨j, hj⟩
        have hchecks := ((tvpdHorsVerifySig_eq_true_iff P h idxMap tVer pk mStar σ').1 hver).2.2
        have hcand : extractOhbfCandidate P idxMap
            ((logToSimState P idxMap log).1.getD ∅) (mStar, some σ') =
            (σ'.elems j', idxMap (mStar, σ'.ctr) j') := by
          simp only [extractOhbfCandidate, logToSimState_revealed_eq, hj'find]
        have hunrev : isUnrevealedIndex (idxMap (mStar, σ'.ctr) j')
            (logToSimState P idxMap log).2 = true :=
          logToSimState_unrevealed P idxMap log hj'unrev
        have hchk : ohbfCheck h pk (σ'.elems j', idxMap (mStar, σ'.ctr) j') = true := hchecks j'
        by_cases hsec : σ'.elems j' = sk (idxMap (mStar, σ'.ctr) j')
        · simp only [fOw, hcand, hunrev, hchk, decide_eq_true hsec, Bool.and_self, Bool.or_true]
        · simp only [fCr, hcand, hunrev, hchk, decide_eq_true hsec, Bool.and_self, Bool.true_or]
  have hstep1 := Game.succProbability_bind_pure_le_add p (fun t _ ht => hpoint t ht)
  have hstep2 := Game.succProbability_bind_pure_le_add p
    (f := fun t => fStrict t || fColl t) (g₁ := fStrict) (g₂ := fColl)
    (fun t _ ht => Bool.or_eq_true_iff.1 ht)
  have hstep3 := Game.succProbability_bind_pure_le_add p
    (f := fun t => fCr t || fOw t) (g₁ := fCr) (g₂ := fOw)
    (fun t _ ht => Bool.or_eq_true_iff.1 ht)
  calc
    Game.succProbability (p.bind fun t => PMF.pure (fWin t))
        ≤ Game.succProbability (p.bind fun t => PMF.pure (fStrict t || fColl t)) +
          Game.succProbability (p.bind fun t => PMF.pure (fCr t || fOw t)) := hstep1
    _ ≤ (Game.succProbability (p.bind fun t => PMF.pure (fStrict t)) +
          Game.succProbability (p.bind fun t => PMF.pure (fColl t))) +
        (Game.succProbability (p.bind fun t => PMF.pure (fCr t)) +
          Game.succProbability (p.bind fun t => PMF.pure (fOw t))) := add_le_add hstep2 hstep3
    _ = Game.succProbability (p.bind fun t => PMF.pure (fStrict t)) +
        Game.succProbability (p.bind fun t => PMF.pure (fColl t)) +
        Game.succProbability (p.bind fun t => PMF.pure (fCr t)) +
        Game.succProbability (p.bind fun t => PMF.pure (fOw t)) := by
      simp only [add_assoc]

/-- **Repaired Theorem 1 (Tight three-term `OEU-CMA` union bound)**: standard distinct-message
1-subset resilience (`rsrExperiment 1`) subsumes both `StrictRSR` and `Coll`, yielding
`Succ^{OEU-CMA} ≤ Succ^{1-RSR} + Succ^{CR_k} + Succ^{OW_k}`. -/
theorem succProbability_oeuCma_le_three_terms (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    [Inhabited M] (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ)
    (A : Signature.Forger (TvpdHorsPublicKey P) M (Option (TvpdHorsSig P))) :
    (oeuCmaExperiment (tvpdHorsScheme P h idxMap tSign tVer) A).succProbability ≤
      (rsrExperiment 1 idxMap (rsrReduction1 P h idxMap tSign A)).succProbability +
      (ohbfRevealCrExperiment P h (pdsRevealReduction P idxMap tSign A)).succProbability +
      (ohbfRevealOwExperiment P h (pdsRevealReduction P idxMap tSign A)).succProbability := by
  simp only [Experiment.succProbability]
  rw [eval_oeuCma_eq_transcript, eval_rsr1_reduction, eval_ohbfRevealCr_reduction,
    eval_ohbfRevealOw_reduction]
  set p := tvpdHorsTranscriptDist P h idxMap tSign A
  set fWin := fun t : (TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P))) =>
    tvpdHorsVerify P h idxMap tVer t.1.1 t.2.1.1 t.2.1.2 && freshMessage t.2.1.1 t.2.1.2 t.2.2
  set fRsr := fun t : (TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P))) =>
    match t.2.2, t.2.1.2 with
    | (m, some σ) :: _, some σ' => rsrWin 1 idxMap (fun _ => (m, σ.ctr)) (t.2.1.1, σ'.ctr)
    | _, _ => rsrWin 1 idxMap (fun _ => (default, 0)) (default, 0)
  set fCr := fun t : (TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P))) =>
    let cand := extractOhbfCandidate P idxMap ((logToSimState P idxMap t.2.2).1.getD ∅) t.2.1
    isUnrevealedIndex cand.2 (logToSimState P idxMap t.2.2).2 &&
      decide (cand.1 ≠ t.1.2 cand.2) && ohbfCheck h t.1.1 cand
  set fOw := fun t : (TvpdHorsPublicKey P × TvpdHorsSecretKey P) ×
      ((M × Option (TvpdHorsSig P)) × List (M × Option (TvpdHorsSig P))) =>
    let cand := extractOhbfCandidate P idxMap ((logToSimState P idxMap t.2.2).1.getD ∅) t.2.1
    isUnrevealedIndex cand.2 (logToSimState P idxMap t.2.2).2 &&
      decide (cand.1 = t.1.2 cand.2) && ohbfCheck h t.1.1 cand
  have hpoint : ∀ t, fWin t = true → fRsr t = true ∨ (fCr t || fOw t) = true := by
    rintro ⟨⟨pk, sk⟩, ⟨⟨mStar, σStar⟩, log⟩⟩ hwin
    simp only [fWin, Bool.and_eq_true] at hwin
    obtain ⟨hver, hfresh⟩ := hwin
    cases σStar with
    | none => simp at hver
    | some σ' =>
      rw [tvpdHorsVerify_some] at hver
      have hcases := tvpdHors_forgery_cases P h idxMap tVer pk sk mStar σ' log hver hfresh
      rcases hcases with ⟨m, σ, hhead, hcoll⟩ | ⟨m, σ, hhead, hstrict⟩ |
          ⟨j, hj, _, _⟩ | ⟨j, hj, _, _⟩
      · left
        cases log with
        | nil => cases hhead
        | cons e rest =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          obtain ⟨hne, heq⟩ := (collWin_eq_true_iff idxMap (m, σ.ctr) (mStar, σ'.ctr)).1 hcoll
          simp only [fRsr]
          rw [rsrWin_eq_true_iff]
          refine ⟨fun _ => hne, ?_⟩
          simp [heq]
      · left
        cases log with
        | nil => cases hhead
        | cons e rest =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          obtain ⟨hne, _, hsub⟩ :=
            (strictRsrWin_eq_true_iff idxMap (m, σ.ctr) (mStar, σ'.ctr)).1 hstrict
          simp only [fRsr]
          rw [rsrWin_eq_true_iff]
          refine ⟨fun _ => hne, ?_⟩
          simpa using hsub
      · right
        obtain ⟨j', hj'find, hj'unrev⟩ := firstUnrevealed_isSome_of_exists ⟨j, hj⟩
        have hchecks := ((tvpdHorsVerifySig_eq_true_iff P h idxMap tVer pk mStar σ').1 hver).2.2
        have hcand : extractOhbfCandidate P idxMap
            ((logToSimState P idxMap log).1.getD ∅) (mStar, some σ') =
            (σ'.elems j', idxMap (mStar, σ'.ctr) j') := by
          simp only [extractOhbfCandidate, logToSimState_revealed_eq, hj'find]
        have hunrev : isUnrevealedIndex (idxMap (mStar, σ'.ctr) j')
            (logToSimState P idxMap log).2 = true :=
          logToSimState_unrevealed P idxMap log hj'unrev
        have hchk : ohbfCheck h pk (σ'.elems j', idxMap (mStar, σ'.ctr) j') = true := hchecks j'
        by_cases hsec : σ'.elems j' = sk (idxMap (mStar, σ'.ctr) j')
        · simp only [fOw, hcand, hunrev, hchk, decide_eq_true hsec, Bool.and_self, Bool.or_true]
        · simp only [fCr, hcand, hunrev, hchk, decide_eq_true hsec, Bool.and_self, Bool.true_or]
      · right
        obtain ⟨j', hj'find, hj'unrev⟩ := firstUnrevealed_isSome_of_exists ⟨j, hj⟩
        have hchecks := ((tvpdHorsVerifySig_eq_true_iff P h idxMap tVer pk mStar σ').1 hver).2.2
        have hcand : extractOhbfCandidate P idxMap
            ((logToSimState P idxMap log).1.getD ∅) (mStar, some σ') =
            (σ'.elems j', idxMap (mStar, σ'.ctr) j') := by
          simp only [extractOhbfCandidate, logToSimState_revealed_eq, hj'find]
        have hunrev : isUnrevealedIndex (idxMap (mStar, σ'.ctr) j')
            (logToSimState P idxMap log).2 = true :=
          logToSimState_unrevealed P idxMap log hj'unrev
        have hchk : ohbfCheck h pk (σ'.elems j', idxMap (mStar, σ'.ctr) j') = true := hchecks j'
        by_cases hsec : σ'.elems j' = sk (idxMap (mStar, σ'.ctr) j')
        · simp only [fOw, hcand, hunrev, hchk, decide_eq_true hsec, Bool.and_self, Bool.or_true]
        · simp only [fCr, hcand, hunrev, hchk, decide_eq_true hsec, Bool.and_self, Bool.true_or]
  have hstep1 := Game.succProbability_bind_pure_le_add p (fun t _ ht => hpoint t ht)
  have hstep2 := Game.succProbability_bind_pure_le_add p
    (f := fun t => fCr t || fOw t) (g₁ := fCr) (g₂ := fOw)
    (fun t _ ht => Bool.or_eq_true_iff.1 ht)
  calc
    Game.succProbability (p.bind fun t => PMF.pure (fWin t))
        ≤ Game.succProbability (p.bind fun t => PMF.pure (fRsr t)) +
          Game.succProbability (p.bind fun t => PMF.pure (fCr t || fOw t)) := hstep1
    _ ≤ Game.succProbability (p.bind fun t => PMF.pure (fRsr t)) +
        (Game.succProbability (p.bind fun t => PMF.pure (fCr t)) +
          Game.succProbability (p.bind fun t => PMF.pure (fOw t))) := add_le_add le_rfl hstep2
    _ = Game.succProbability (p.bind fun t => PMF.pure (fRsr t)) +
        Game.succProbability (p.bind fun t => PMF.pure (fCr t)) +
        Game.succProbability (p.bind fun t => PMF.pure (fOw t)) := by
      simp only [add_assoc]

/-- **0-query (`EU-KOA`) reduction to literal Definition 5 `OHBF-CR` and `OHBF-OW`**:
when a forger makes zero signing queries (`ProbOracleComp.sample`), literal non-adaptive
Definition 5 security (`ohbfCrExperiment`, `ohbfOwExperiment`) directly bounds forgery
probability without any reveal oracle. -/
theorem succProbability_koa_le_ohbf (P : TvpdHorsParams) {M : Type} [DecidableEq M]
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ)
    (A : TvpdHorsPublicKey P → ProbComp (M × Option (TvpdHorsSig P))) :
    (oeuCmaExperiment (tvpdHorsScheme P h idxMap tSign tVer)
        (fun pk => ProbOracleComp.sample (A pk))).succProbability ≤
      (ohbfCrExperiment P h (koaPdsReduction P idxMap A)).succProbability +
      (ohbfOwExperiment P h (koaPdsReduction P idxMap A)).succProbability := by
  set q := (ProbComp.eval (tvpdHorsKeyGen P h)).bind fun keys =>
    (ProbComp.eval (A keys.1)).map fun out => (keys, out)
  have heval_koa :
      ProbComp.eval (oeuCmaExperiment (tvpdHorsScheme P h idxMap tSign tVer)
        (fun pk => ProbOracleComp.sample (A pk))) =
        q.bind fun t => PMF.pure (tvpdHorsVerify P h idxMap tVer t.1.1 t.2.1 t.2.2) := by
    rw [eval_oeuCmaExperiment]
    simp only [q, ProbOracleComp.runLogWith, ProbOracleComp.runState_sample, StateT.run_lift,
      PMF.bind_bind, PMF.bind_map, tvpdHorsScheme_keyGen, tvpdHorsScheme_verify]
    refine congrArg (PMF.bind (ProbComp.eval (tvpdHorsKeyGen P h))) (funext fun ⟨pk, sk⟩ => ?_)
    have hfresh : ∀ m σ, freshMessage m σ ([] : List (M × Option (TvpdHorsSig P))) = true := by
      intro m σ
      simp [freshMessage]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, hfresh,
      Bool.and_true]
    rfl
  have heval_cr :
      ProbComp.eval (ohbfCrExperiment P h (koaPdsReduction P idxMap A)) =
        q.bind fun t =>
          let cand := extractOhbfCandidate P idxMap ∅ t.2
          PMF.pure (decide (cand.1 ≠ t.1.2 cand.2) && ohbfCheck h t.1.1 cand) := by
    rw [eval_ohbfCrExperiment]
    simp only [koaPdsReduction, q, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
    refine congrArg (PMF.bind (ProbComp.eval (tvpdHorsKeyGen P h))) (funext fun ⟨pk, sk⟩ => ?_)
    rw [PMF.bind_map]
    simp only [PMF.pure_bind]
    rfl
  have heval_ow :
      ProbComp.eval (ohbfOwExperiment P h (koaPdsReduction P idxMap A)) =
        q.bind fun t =>
          let cand := extractOhbfCandidate P idxMap ∅ t.2
          PMF.pure (decide (cand.1 = t.1.2 cand.2) && ohbfCheck h t.1.1 cand) := by
    rw [eval_ohbfOwExperiment]
    simp only [koaPdsReduction, q, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind]
    refine congrArg (PMF.bind (ProbComp.eval (tvpdHorsKeyGen P h))) (funext fun ⟨pk, sk⟩ => ?_)
    rw [PMF.bind_map]
    simp only [PMF.pure_bind]
    rfl
  simp only [Experiment.succProbability]
  rw [heval_koa, heval_cr, heval_ow]
  refine Game.succProbability_bind_pure_le_add q fun ⟨⟨pk, sk⟩, ⟨mStar, σStar⟩⟩ _ hver => ?_
  cases σStar with
  | none => simp at hver
  | some σ' =>
    rw [tvpdHorsVerify_some] at hver
    have hchecks := ((tvpdHorsVerifySig_eq_true_iff P h idxMap tVer pk mStar σ').1 hver).2.2
    have hex : ∃ j : Fin P.hors.k, idxMap (mStar, σ'.ctr) j ∉ (∅ : Finset (Fin P.hors.t)) :=
      ⟨⟨0, P.hors.hk⟩, Finset.notMem_empty _⟩
    obtain ⟨j', hj'find, _⟩ := firstUnrevealed_isSome_of_exists hex
    have hcand : extractOhbfCandidate P idxMap ∅ (mStar, some σ') =
        (σ'.elems j', idxMap (mStar, σ'.ctr) j') := by
      simp only [extractOhbfCandidate, hj'find]
    have hchk : ohbfCheck h pk (σ'.elems j', idxMap (mStar, σ'.ctr) j') = true := hchecks j'
    by_cases hsec : σ'.elems j' = sk (idxMap (mStar, σ'.ctr) j')
    · right
      simp only [hcand, hchk, decide_eq_true hsec, Bool.and_self]
    · left
      simp only [hcand, hchk, decide_eq_true hsec, Bool.and_self]

/-! ### Asymptotic Repaired Theorem 1 (`Negligible` & `Game.Indistinguishable`) -/

/-- **Asymptotic Repaired Theorem 1 (per-adversary `Negligible` bound)**: for any parameter family
indexed by security parameter `κ : ℕ`, if the four component games (`StrictRSR`, `Coll`, `CR_k`,
`OW_k`) have negligible success probability for the reductions of `A`, then `A` has negligible
`OEU-CMA` forgery probability against `TVPD-HORS`. -/
theorem tvpdHors_oeuCma_negligible
    (P : ℕ → TvpdHorsParams) {M : ℕ → Type} [∀ κ, DecidableEq (M κ)] [∀ κ, Inhabited (M κ)]
    (h : ∀ κ, Cslib.BitString (P κ).hors.l × Fin (P κ).hors.t → ℕ)
    (idxMap : ∀ κ, M κ × ℕ → Fin (P κ).hors.k → Fin (P κ).hors.t)
    (tSign tVer : ℕ → ℕ)
    (A : ∀ κ, Signature.Forger (TvpdHorsPublicKey (P κ)) (M κ) (Option (TvpdHorsSig (P κ))))
    (hStrict : Negligible fun κ =>
      (strictRsrExperiment (idxMap κ)
        (rsrReduction (P κ) (h κ) (idxMap κ) (tSign κ) (A κ))).succProbability)
    (hColl : Negligible fun κ =>
      (collExperiment (idxMap κ)
        (rsrReduction (P κ) (h κ) (idxMap κ) (tSign κ) (A κ))).succProbability)
    (hCr : Negligible fun κ =>
      (ohbfRevealCrExperiment (P κ) (h κ)
        (pdsRevealReduction (P κ) (idxMap κ) (tSign κ) (A κ))).succProbability)
    (hOw : Negligible fun κ =>
      (ohbfRevealOwExperiment (P κ) (h κ)
        (pdsRevealReduction (P κ) (idxMap κ) (tSign κ) (A κ))).succProbability) :
    Negligible fun κ =>
      (oeuCmaExperiment (tvpdHorsScheme (P κ) (h κ) (idxMap κ) (tSign κ) (tVer κ))
        (A κ)).succProbability :=
  negligible_of_le (((hStrict.add hColl).add hCr).add hOw) fun κ =>
    succProbability_oeuCma_le_four_terms (P κ) (h κ) (idxMap κ) (tSign κ) (tVer κ) (A κ)

/-- **Asymptotic Repaired Theorem 1 (`Game.Indistinguishable` form)**: for any admissible class of
forger families whose induced `1-RSR`, `CR_k`, and `OW_k` reductions have negligible success
probability, the `TVPD-HORS` family is `OEU-CMA` secure (`Game.Indistinguishable` from
`PMF.pure false`). -/
theorem tvpdHors_oeuCma_secure
    (P : ℕ → TvpdHorsParams) {M : ℕ → Type} [∀ κ, DecidableEq (M κ)] [∀ κ, Inhabited (M κ)]
    (h : ∀ κ, Cslib.BitString (P κ).hors.l × Fin (P κ).hors.t → ℕ)
    (idxMap : ∀ κ, M κ × ℕ → Fin (P κ).hors.k → Fin (P κ).hors.t)
    (tSign tVer : ℕ → ℕ)
    (Admissible :
      (∀ κ, Signature.Forger (TvpdHorsPublicKey (P κ)) (M κ) (Option (TvpdHorsSig (P κ)))) → Prop)
    (hRsr : ∀ A, Admissible A → Negligible fun κ =>
      (rsrExperiment 1 (idxMap κ)
        (rsrReduction1 (P κ) (h κ) (idxMap κ) (tSign κ) (A κ))).succProbability)
    (hCr : ∀ A, Admissible A → Negligible fun κ =>
      (ohbfRevealCrExperiment (P κ) (h κ)
        (pdsRevealReduction (P κ) (idxMap κ) (tSign κ) (A κ))).succProbability)
    (hOw : ∀ A, Admissible A → Negligible fun κ =>
      (ohbfRevealOwExperiment (P κ) (h κ)
        (pdsRevealReduction (P κ) (idxMap κ) (tSign κ) (A κ))).succProbability) :
    Game.Indistinguishable
      (fun A κ => ProbComp.eval
        (oeuCmaExperiment (tvpdHorsScheme (P κ) (h κ) (idxMap κ) (tSign κ) (tVer κ)) (A κ)))
      (fun _ _ => PMF.pure false) Admissible :=
  Game.Indistinguishable.of_negligible_succProbability fun A hA =>
    negligible_of_le (((hRsr A hA).add (hCr A hA)).add (hOw A hA)) fun κ =>
      succProbability_oeuCma_le_three_terms (P κ) (h κ) (idxMap κ) (tSign κ) (tVer κ) (A κ)

/-! ### Unconditional Non-Degenerate Intended-Domain Witness (Section IV.B 32-bit Parameters) -/

/-- Concrete `TvpdHorsParams` for the Section IV.B 32-bit time-valid setting:
`t = 64, k = 16, l = 32, p = 8`, `Partitions = [971, 977, 983, 991, 997, 1009, 1013, 1019]`,
`n = 7960` bits (995 bytes), epoch `[100, 160]`. -/
@[expose] def sec32TvpdHorsParams : TvpdHorsParams where
  hors := { t := 64, k := 16, l := 32, ht := by decide, hk := by decide }
  hk_le_t := by decide
  ohbf := sec32OhbfParams
  nMin := 7960
  hnMin := by rw [sec32_total_bits.1]
  timeCfg := { highSecurity := false, t0 := 100, tDelta := 60 }

/-- Unconditional non-degenerate witness on the Section IV.B 32-bit parameters (`t = 64, k = 16,
l = 32, p = 8`): honest signing succeeds and verifies within `[100, 160]`, verification rejects
expired timestamps (`tVer = 200`), and `tvpdHorsScheme` is `Correct`. -/
theorem tvpdHors_nonvacuity_sec32 :
    let idxMap : Fin 4 × ℕ → Fin 16 → Fin 64 := fun ⟨m, _⟩ j =>
      ⟨(m.val * 16 + j.val) % 64, Nat.mod_lt _ (by decide)⟩
    let h : Cslib.BitString 32 × Fin 64 → ℕ := fun ⟨s, i⟩ =>
      Cslib.BitString.binaryValue (List.ofFn s) * 64 + i.val
    (tvpdHorsScheme sec32TvpdHorsParams h idxMap 120 150).Correct ∧
      (∀ pk m σ, tvpdHorsVerify sec32TvpdHorsParams h idxMap 200 pk m σ = false) := by
  intro idxMap h
  refine ⟨?_, ?_⟩
  · apply tvpdHorsScheme_correct sec32TvpdHorsParams h idxMap
    · rw [timeValid_eq_true_iff]; right; decide
    · rw [timeValid_eq_true_iff]; right; decide
    · intro m
      refine ⟨0, fun j₁ j₂ hj => ?_⟩
      apply Fin.ext
      have hm : m.val < 4 := m.isLt
      have h1 : j₁.val < 16 := j₁.isLt
      have h2 : j₂.val < 16 := j₂.isLt
      have hval := congrArg Fin.val hj
      dsimp only [idxMap] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
  · intro pk m σ
    have hexp : timeValid sec32TvpdHorsParams.timeCfg 200 = false :=
      timeValid_eq_false_of_expired (cfg := sec32TvpdHorsParams.timeCfg) rfl (by decide)
    exact tvpdHorsVerify_eq_false_of_expired sec32TvpdHorsParams h idxMap hexp pk m σ

end Papers.arxiv_2409_10813

