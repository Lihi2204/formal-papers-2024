module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14076/README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Vector
public import Papers.arxiv_2401_14076.Scheme
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Sections 3.7–3.8: Adaptive Semantic Security (Theorem 5) and Impossibility of Decryption in `R_q`

Formalizes Sections 3.7–3.8 of Shida Shamsazad, *Quantum Resistant Ciphertext-Policy Attribute-Based
Encryption Scheme with Flexible Access Structure* (`arXiv:2401.14076`, `paper.md:230-303`):

1. **Adaptive semantic security game (§3.7, `paper.md:230-243`)**: models a two-phase adaptive
   adversary with stateful `O_KeyGen(id_u, i)` oracle access maintaining the per-user queried
   attribute sets `L_{id_u}`, checking admissibility at both Challenge and Phase 2.
2. **Corrected two-hybrid Ring-LWE proof of Theorem 5 (§3.8, `paper.md:245-303`)**:
   - *Hybrid 0 → Hybrid 1* (`keyHopReduction`): replaces `(PK_0, {PK_i}, {SK_u})` with independent
     uniform elements of `R_q` via `1 + U + Q` Ring-LWE samples (using Theorem 4 with `t = p`).
   - *Hybrid 1 → Hybrid 2* (`ctHopReduction`): replaces the challenge ciphertext
     `(C', C - M_b, {C_i - PK_i · Δ_i})` with independent uniform elements of `R_q` via `2 + U`
     Ring-LWE samples using the access-tree affine-shift identity `shareMap_add_const`.
   - *Hybrid 2*: `C = d_0 + M_b` is perfectly uniform and independent of the challenge bit `b`,
     giving winning probability `≤ 1 / 2`.
3. **Cryptographic impossibility of decryption in `R_q`**: because neither hybrid uses the
   unauthorized-attribute restriction, the exact same two-hybrid bound holds for an **authorized**
   adversary holding the complete secret key for every attribute in `U`, proving that under
   Ring-LWE no PPT decryption algorithm can recover plaintexts in `R_q`.

## Main definitions

* `Papers.arxiv_2401_14076.KeyGenQuery`, `Papers.arxiv_2401_14076.KeyGenReply`,
  `Papers.arxiv_2401_14076.OracleLog`, `Papers.arxiv_2401_14076.Challenge`,
  `Papers.arxiv_2401_14076.AdaptiveAdversary`: adaptive CP-ABE oracle adversary interface (§3.7).
* `Papers.arxiv_2401_14076.cpabeGame` and `Papers.arxiv_2401_14076.cpabeUnrestrictedGame`:
  the adaptive semantic security game (§3.7) and its unrestricted (authorized-user) counterpart.
* `Papers.arxiv_2401_14076.keyHopReduction`, `Papers.arxiv_2401_14076.ctHopReduction`,
  `Papers.arxiv_2401_14076.unscaledKeyHopReduction`,
  `Papers.arxiv_2401_14076.unscaledCtHopReduction`: explicit Ring-LWE reductions.
* `Papers.arxiv_2401_14076.authorizedDecryptAdversary`: authorized adversary using any candidate
  decryption algorithm `decCand` and all attribute keys.

## Main results

* `Papers.arxiv_2401_14076.theorem_5_concrete_bound`: concrete adaptive semantic security bound
  `Pr[Succeed(A)] ≤ 1 / 2 + Adv_RLWE(A₁') + Adv_RLWE(A₂')`.
* `Papers.arxiv_2401_14076.theorem_5_adaptive_semantic_security`: asymptotic Theorem 5
  (`Pr[Succeed(A)] ≤ 1 / 2 + negl(κ)`).
* `Papers.arxiv_2401_14076.authorized_decryption_impossible_in_Rq`: even an authorized user
  holding all attribute keys has winning probability at most
  `1 / 2 + Adv_RLWE(A₁') + Adv_RLWE(A₂')` in `R_q`.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

local instance instNeZeroParamsQ (params : CPABEParams) : NeZero params.q :=
  params.neZero_q

/-! ### Adaptive Oracle Adversary and Game Definitions (§3.7) -/

/-- A query `(id_u, i)` to the `O_KeyGen` oracle (`paper.md:236`): user identifier `id_u ∈ Fin Q`
and requested attribute `i ∈ Fin U`. -/
abbrev KeyGenQuery (Q U : ℕ) : Type := Fin Q × Fin U

/-- A reply `(SK_u, SK_{i,u})` from the `O_KeyGen` oracle (`paper.md:236, 151, 157`). -/
abbrev KeyGenReply (n q : ℕ) : Type := Rq n q × Rq n q

/-- Oracle query-response specification for `O_KeyGen`. -/
abbrev KeyGenSpec (Q U n q : ℕ) : KeyGenQuery Q U → Type :=
  fun _ => KeyGenReply n q

/-- Challenger's table tracking the set `L_{id_u}` of attributes queried for each user identifier
`id_u ∈ Fin Q` (`paper.md:235`). -/
abbrev OracleLog (Q U : ℕ) : Type := Fin Q → Finset (Fin U)

/-- Challenge output `(T, M_0, M_1)` submitted by the adversary in Step 3 (`paper.md:237`). -/
@[ext]
structure Challenge (n q numAttrs : ℕ) where
  /-- Target access tree `T`. -/
  tree : AccessTree (Fin numAttrs)
  /-- First challenge message `M_0 ∈ R_q`. -/
  msg₀ : Rq n q
  /-- Second challenge message `M_1 ∈ R_q`. -/
  msg₁ : Rq n q

/-- Two-phase adaptive adversary in the CP-ABE semantic security game (§3.7, `paper.md:232-243`):
Phase 1 receives `PK`, adaptively queries `O_KeyGen`, and outputs a challenge `(T, M_0, M_1)` plus
private state `σ`; Phase 2 receives `σ` and the challenge ciphertext `CT`, adaptively queries
`O_KeyGen`, and outputs a guess `b' : Bool`. -/
structure AdaptiveAdversary (params : CPABEParams) (Q : ℕ) (σ : Type) where
  /-- Phase 1 algorithm querying `O_KeyGen` and producing the challenge and saved state. -/
  phase1 : PublicKey params.n params.q params.numAttrs →
    ProbOracleComp (KeyGenSpec Q params.numAttrs params.n params.q)
      (Challenge params.n params.q params.numAttrs × σ)
  /-- Phase 2 algorithm querying `O_KeyGen` on the saved state and challenge ciphertext. -/
  phase2 : σ → Ciphertext params.n params.q params.numAttrs →
    ProbOracleComp (KeyGenSpec Q params.numAttrs params.n params.q) Bool

/-- Check that a challenge access tree `T` is well-formed over `ℤ_q` and has distinct leaf
attributes (`L_T ⊆ U`). -/
def isTreeValid (params : CPABEParams) (T : AccessTree (Fin params.numAttrs)) : Bool :=
  T.isWellFormedBool params.q && T.hasDistinctLeavesBool

/-- `isTreeValid params T = true` characterizes `T.IsWellFormed params.q ∧ T.HasDistinctLeaves`. -/
theorem isTreeValid_eq_true_iff (params : CPABEParams) (T : AccessTree (Fin params.numAttrs)) :
    isTreeValid params T = true ↔ T.IsWellFormed params.q ∧ T.HasDistinctLeaves := by
  simp only [isTreeValid, Bool.and_eq_true, AccessTree.isWellFormedBool_eq_true_iff,
    AccessTree.hasDistinctLeavesBool_eq_true_iff]

/-- Admissibility check of §3.7 Steps 3–4 (`paper.md:237-238`): no user identifier `id_u` has
queried an attribute set `L_{id_u}` satisfying the challenge tree `T`. -/
def isLogAdmissible {Q : ℕ} (params : CPABEParams)
    (T : AccessTree (Fin params.numAttrs)) (log : OracleLog Q params.numAttrs) : Bool :=
  (List.finRange Q).all fun id => !T.evalSat (log id)

/-- `isLogAdmissible params T log = true` iff no user's queried attribute set satisfies `T`. -/
theorem isLogAdmissible_eq_true_iff {Q : ℕ} (params : CPABEParams)
    (T : AccessTree (Fin params.numAttrs)) (log : OracleLog Q params.numAttrs) :
    isLogAdmissible params T log = true ↔ ∀ id : Fin Q, ¬ T.satisfies (log id) := by
  simp only [isLogAdmissible, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.not_eq_true', ← AccessTree.evalSat_eq_true_iff, Bool.eq_false_iff]

/-- Stateful `O_KeyGen` oracle handler answering `(id_u, i)` with
`(SK_u, [a_i]_p⁻¹ · u + p · e'_i)` and recording `i ∈ L_{id_u}` (`paper.md:236, 151, 157`). -/
noncomputable def keyGenOracle (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    {Q : ℕ} (aAttr : Fin params.numAttrs → Rq params.n params.q)
    (uVec skUVec : Fin Q → Rq params.n params.q)
    (query : KeyGenQuery Q params.numAttrs) :
    StateT (OracleLog Q params.numAttrs) ProbComp (KeyGenReply params.n params.q) := fun log => do
  let e ← noiseSampler
  let pMod : ZMod params.q := (params.p : ℕ)
  let skAttr := invModP (p := params.p) (aAttr query.2) * uVec query.1 +
    pMod • Negacyclic.ofCoeffs e
  let log' := Function.update log query.1 (insert query.2 (log query.1))
  return ((skUVec query.1, skAttr), log')

/-- Run an adaptive oracle computation with `keyGenOracle` starting from query log `log`. -/
noncomputable def runWithKeyGen {α : Type} (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    {Q : ℕ} (aAttr : Fin params.numAttrs → Rq params.n params.q)
    (uVec skUVec : Fin Q → Rq params.n params.q)
    (log : OracleLog Q params.numAttrs)
    (prog : ProbOracleComp (KeyGenSpec Q params.numAttrs params.n params.q) α) :
    ProbComp (α × OracleLog Q params.numAttrs) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
      (keyGenOracle params noiseSampler aAttr uVec skUVec))
    prog).run log

/-- Running a pure computation with `runWithKeyGen` returns the value and unchanged log. -/
@[simp]
theorem runWithKeyGen_pure {α : Type} (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    {Q : ℕ} (aAttr : Fin params.numAttrs → Rq params.n params.q)
    (uVec skUVec : Fin Q → Rq params.n params.q)
    (log : OracleLog Q params.numAttrs) (x : α) :
    runWithKeyGen params noiseSampler aAttr uVec skUVec log (pure x) = pure (x, log) := by
  simp [runWithKeyGen]

/-- Randomized encryption `Enc(PK, M, T)` sampling uniform `r ← R_q`, uniform tree sharing
randomness, and fresh independent errors from `noiseSampler` (`paper.md:170-190`). -/
noncomputable def encryptSample (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (pk : PublicKey params.n params.q params.numAttrs)
    (T : AccessTree (Fin params.numAttrs))
    (msg : Rq params.n params.q) :
    ProbComp (Ciphertext params.n params.q params.numAttrs) := do
  let r ← ProbComp.uniform (Rq params.n params.q)
  let rand ← sampleTreeRandomness T
  let e'' ← noiseSampler
  let e''' ← noiseSampler
  let eLeaf ← OracleComp.replicateFin params.numAttrs noiseSampler
  return encryptWithCoins params.p pk T msg r rand
    (fun i => Negacyclic.ofCoeffs (eLeaf i))
    (Negacyclic.ofCoeffs e'') (Negacyclic.ofCoeffs e''')

/-- Core game body once `PK`, `aAttr`, `uVec`, and `skUVec` are fixed: runs Phase 1, checks
`isTreeValid` and `admPred`, encrypts `M_b` for a uniform bit `b`, runs Phase 2, checks `admPred`
again, and returns `guess == b`. -/
noncomputable def playAfterSetup (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (A : AdaptiveAdversary params Q σ)
    (pk : PublicKey params.n params.q params.numAttrs)
    (aAttr : Fin params.numAttrs → Rq params.n params.q)
    (uVec skUVec : Fin Q → Rq params.n params.q) : ProbComp Bool := do
  let ((ch, st), log₁) ← runWithKeyGen params noiseSampler aAttr uVec skUVec (fun _ => ∅)
    (A.phase1 pk)
  if isTreeValid params ch.tree && admPred ch.tree log₁ then
    let bit ← ProbComp.uniform Bool
    let ct ← encryptSample params noiseSampler pk ch.tree (if bit then ch.msg₁ else ch.msg₀)
    let (guess, log₂) ← runWithKeyGen params noiseSampler aAttr uVec skUVec log₁ (A.phase2 st ct)
    if admPred ch.tree log₂ then
      return guess == bit
    else
      return false
  else
    return false

/-- Full CP-ABE adaptive game with explicit admissibility predicate `admPred`: runs `Setup`,
pre-samples per-user key randomness `(u_id, SK_{u_id})`, and executes `playAfterSetup`. -/
noncomputable def cpabeExperimentWithAdm (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (A : AdaptiveAdversary params Q σ) : ProbComp Bool := do
  let s ← ProbComp.uniform (Rq params.n params.q)
  let a ← ProbComp.uniform (Rq params.n params.q)
  let a' ← ProbComp.uniform (Rq params.n params.q)
  let aAttr ← ProbComp.uniform (Fin params.numAttrs → Rq params.n params.q)
  let uVec ← ProbComp.uniform (Fin Q → Rq params.n params.q)
  let e0 ← noiseSampler
  let eAttr ← OracleComp.replicateFin params.numAttrs noiseSampler
  let eUser ← OracleComp.replicateFin Q noiseSampler
  let keys := setupWithCoins params.p s a a' aAttr
    (Negacyclic.ofCoeffs e0) (fun i => Negacyclic.ofCoeffs (eAttr i))
  let pMod : ZMod params.q := (params.p : ℕ)
  let skUVec : Fin Q → Rq params.n params.q :=
    fun id => uVec id * s + pMod • Negacyclic.ofCoeffs (eUser id)
  playAfterSetup params noiseSampler Q admPred A keys.1 keys.2.aAttr uVec skUVec

/-- Adaptive CP-ABE game with explicit admissibility predicate `admPred` as a `Game`. -/
noncomputable def cpabeGameWithAdm (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (A : AdaptiveAdversary params Q σ) : Game :=
  ProbComp.eval (cpabeExperimentWithAdm params noiseSampler Q admPred A)

/-- **Section 3.7 Adaptive Semantic Security Game (`paper.md:232-243`)**: the exact CP-ABE game
enforcing `isLogAdmissible` at both Challenge and Phase 2. `Game.succProbability (cpabeGame ...)`
is `Pr(Succeed(A))`. -/
noncomputable def cpabeGame (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type} (A : AdaptiveAdversary params Q σ) : Game :=
  cpabeGameWithAdm params noiseSampler Q (isLogAdmissible params) A

/-- Unrestricted CP-ABE game without the unauthorized-attribute restriction, allowing an
**authorized** adversary to obtain secret keys for all attributes `Fin params.numAttrs`. -/
noncomputable def cpabeUnrestrictedGame (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type} (A : AdaptiveAdversary params Q σ) : Game :=
  cpabeGameWithAdm params noiseSampler Q (fun _ _ => true) A

/-! ### Index Equivalences and Ring-LWE Reductions (§3.8 Two-Hybrid Proof) -/

private def unitEquivFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Subsingleton.elim 0 i

/-- Canonical index equivalence `(Unit ⊕ Fin U) ⊕ Fin Q ≃ Fin (1 + U + Q)` partitioning the
`1 + U + Q` key-hop Ring-LWE samples into `(a, {a_i}, {u_id})`. -/
def keySlotEquiv (U Q : ℕ) : (Unit ⊕ Fin U) ⊕ Fin Q ≃ Fin (1 + U + Q) :=
  ((unitEquivFinOne.sumCongr (Equiv.refl (Fin U))).trans
    (finSumFinEquiv (m := 1) (n := U))).sumCongr (Equiv.refl (Fin Q)) |>.trans
    (finSumFinEquiv (m := 1 + U) (n := Q))

/-- Canonical index equivalence `(Unit ⊕ Unit) ⊕ Fin U ≃ Fin (2 + U)` partitioning the
`2 + U` ciphertext-hop Ring-LWE samples into `(a', PK_0, {PK_i})`. -/
def ctSlotEquiv (U : ℕ) : (Unit ⊕ Unit) ⊕ Fin U ≃ Fin (2 + U) :=
  ((unitEquivFinOne.sumCongr unitEquivFinOne).trans
    (finSumFinEquiv (m := 1) (n := 1))).sumCongr (Equiv.refl (Fin U)) |>.trans
    (finSumFinEquiv (m := 2) (n := U))

/-- Unpacking a length-`(1 + U + Q)` vector into `(x0, xAttr, xUser)` via `keySlotEquiv`. -/
def unpackKeyVec {U Q : ℕ} {α : Type*} (f : Fin (1 + U + Q) → α) :
    α × (Fin U → α) × (Fin Q → α) :=
  (f (keySlotEquiv U Q (Sum.inl (Sum.inl ()))),
   fun i => f (keySlotEquiv U Q (Sum.inl (Sum.inr i))),
   fun u => f (keySlotEquiv U Q (Sum.inr u)))

/-- Equivalence between `Fin (1 + U + Q) → α` and `α × (Fin U → α) × (Fin Q → α)`. -/
def keyVecEquiv (U Q : ℕ) (α : Type*) :
    (Fin (1 + U + Q) → α) ≃ α × (Fin U → α) × (Fin Q → α) where
  toFun := unpackKeyVec
  invFun t j :=
    match (keySlotEquiv U Q).symm j with
    | Sum.inl (Sum.inl ()) => t.1
    | Sum.inl (Sum.inr i) => t.2.1 i
    | Sum.inr u => t.2.2 u
  left_inv f := by
    funext j
    cases h : (keySlotEquiv U Q).symm j with
    | inl s =>
      cases s with
      | inl u =>
        cases u
        have hj : keySlotEquiv U Q (Sum.inl (Sum.inl ())) = j :=
          ((Equiv.symm_apply_eq _).mp h).symm
        simp only [unpackKeyVec, h, hj]
      | inr i =>
        have hj : keySlotEquiv U Q (Sum.inl (Sum.inr i)) = j :=
          ((Equiv.symm_apply_eq _).mp h).symm
        simp only [unpackKeyVec, h, hj]
    | inr u =>
      have hj : keySlotEquiv U Q (Sum.inr u) = j := ((Equiv.symm_apply_eq _).mp h).symm
      simp only [unpackKeyVec, h, hj]
  right_inv t := by
    rcases t with ⟨x0, xAttr, xUser⟩
    simp [unpackKeyVec]

/-- Unpacking a length-`(2 + U)` vector into `(xPrime, x0, xAttr)` via `ctSlotEquiv`. -/
def unpackCtVec {U : ℕ} {α : Type*} (f : Fin (2 + U) → α) :
    α × α × (Fin U → α) :=
  (f (ctSlotEquiv U (Sum.inl (Sum.inl ()))),
   f (ctSlotEquiv U (Sum.inl (Sum.inr ()))),
   fun i => f (ctSlotEquiv U (Sum.inr i)))

/-- Equivalence between `Fin (2 + U) → α` and `α × α × (Fin U → α)`. -/
def ctVecEquiv (U : ℕ) (α : Type*) :
    (Fin (2 + U) → α) ≃ α × α × (Fin U → α) where
  toFun := unpackCtVec
  invFun t j :=
    match (ctSlotEquiv U).symm j with
    | Sum.inl (Sum.inl ()) => t.1
    | Sum.inl (Sum.inr ()) => t.2.1
    | Sum.inr i => t.2.2 i
  left_inv f := by
    funext j
    cases h : (ctSlotEquiv U).symm j with
    | inl s =>
      cases s with
      | inl u =>
        cases u
        have hj : ctSlotEquiv U (Sum.inl (Sum.inl ())) = j :=
          ((Equiv.symm_apply_eq _).mp h).symm
        simp only [unpackCtVec, h, hj]
      | inr u =>
        cases u
        have hj : ctSlotEquiv U (Sum.inl (Sum.inr ())) = j :=
          ((Equiv.symm_apply_eq _).mp h).symm
        simp only [unpackCtVec, h, hj]
    | inr i =>
      have hj : ctSlotEquiv U (Sum.inr i) = j := ((Equiv.symm_apply_eq _).mp h).symm
      simp only [unpackCtVec, h, hj]
  right_inv t := by
    rcases t with ⟨xPrime, x0, xAttr⟩
    simp [unpackCtVec]

/-- **Hybrid 0 → Hybrid 1 Ring-LWE distinguisher** (`paper.md:252-283`): given `1 + U + Q`
scaled Ring-LWE (or uniform) samples `(A, b)`, sets `PK_0 = b_0`, `PK_i = b_{1+i}`,
`SK_u = b_{1+U+u}`, uses `A` to answer `O_KeyGen` queries, and runs the CP-ABE adversary `adv`. -/
noncomputable def keyHopReduction (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (adv : AdaptiveAdversary params Q σ)
    (A : Matrix (Fin (1 + params.numAttrs + Q)) (Fin 1) (Fin params.n → ZMod params.q))
    (b : Fin (1 + params.numAttrs + Q) → Fin params.n → ZMod params.q) : ProbComp Bool := do
  let a' ← ProbComp.uniform (Rq params.n params.q)
  let aUnpack := unpackKeyVec (fun j => Negacyclic.ofCoeffs (A j 0))
  let bUnpack := unpackKeyVec (fun j => Negacyclic.ofCoeffs (b j))
  let pk : PublicKey params.n params.q params.numAttrs :=
    { a' := a', pk0 := bUnpack.1, pkAttr := bUnpack.2.1 }
  playAfterSetup params noiseSampler Q admPred adv pk aUnpack.2.1 aUnpack.2.2 bUnpack.2.2

/-- **Hybrid 1 → Hybrid 2 Ring-LWE distinguisher**: given `2 + U` scaled Ring-LWE (or uniform)
samples `(C, D)`, embeds `C` as `PK = (a', PK_0, {PK_i})`, simulates `O_KeyGen` with independent
uniform `(aAttr, uVec, skUVec)`, and builds the challenge ciphertext from `D` and `Share(T, q, 0)`
using `shareMap_add_const`. -/
noncomputable def ctHopReduction (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (adv : AdaptiveAdversary params Q σ)
    (C : Matrix (Fin (2 + params.numAttrs)) (Fin 1) (Fin params.n → ZMod params.q))
    (D : Fin (2 + params.numAttrs) → Fin params.n → ZMod params.q) : ProbComp Bool := do
  let cUnpack := unpackCtVec (fun j => Negacyclic.ofCoeffs (C j 0))
  let dUnpack := unpackCtVec (fun j => Negacyclic.ofCoeffs (D j))
  let pk : PublicKey params.n params.q params.numAttrs :=
    { a' := cUnpack.1, pk0 := cUnpack.2.1, pkAttr := cUnpack.2.2 }
  let aAttr ← ProbComp.uniform (Fin params.numAttrs → Rq params.n params.q)
  let uVec ← ProbComp.uniform (Fin Q → Rq params.n params.q)
  let skUVec ← ProbComp.uniform (Fin Q → Rq params.n params.q)
  let ((ch, st), log₁) ← runWithKeyGen params noiseSampler aAttr uVec skUVec (fun _ => ∅)
    (adv.phase1 pk)
  if isTreeValid params ch.tree && admPred ch.tree log₁ then
    let bit ← ProbComp.uniform Bool
    let rand ← sampleTreeRandomness ch.tree
    let delta := shareMap ch.tree 0 rand
    let ct : Ciphertext params.n params.q params.numAttrs :=
      { tree := ch.tree
        cLeaf := fun i =>
          if i ∈ ch.tree.leafAttrs then dUnpack.2.2 i + pk.pkAttr i * delta i else 0
        cPrime := dUnpack.1
        cMain := dUnpack.2.1 + (if bit then ch.msg₁ else ch.msg₀) }
    let (guess, log₂) ← runWithKeyGen params noiseSampler aAttr uVec skUVec log₁ (adv.phase2 st ct)
    if admPred ch.tree log₂ then
      return guess == bit
    else
      return false
  else
    return false

/-- Unscaled Ring-LWE distinguisher for Hop 1, pre-scaling `b` by `p ∈ ℤ_q^*` (Theorem 4). -/
noncomputable def unscaledKeyHopReduction (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (adv : AdaptiveAdversary params Q σ)
    (A : Matrix (Fin (1 + params.numAttrs + Q)) (Fin 1) (Fin params.n → ZMod params.q))
    (b : Fin (1 + params.numAttrs + Q) → Fin params.n → ZMod params.q) : ProbComp Bool :=
  keyHopReduction params noiseSampler Q admPred adv A (((params.p : ℕ) : ZMod params.q) • b)

/-- Unscaled Ring-LWE distinguisher for Hop 2, pre-scaling `D` by `p ∈ ℤ_q^*` (Theorem 4). -/
noncomputable def unscaledCtHopReduction (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (adv : AdaptiveAdversary params Q σ)
    (C : Matrix (Fin (2 + params.numAttrs)) (Fin 1) (Fin params.n → ZMod params.q))
    (D : Fin (2 + params.numAttrs) → Fin params.n → ZMod params.q) : ProbComp Bool :=
  ctHopReduction params noiseSampler Q admPred adv C (((params.p : ℕ) : ZMod params.q) • D)

/-! ### Private Distributional Helper Lemmas -/

private theorem map_apply_equiv {α β : Type*} (p : PMF α) (e : α ≃ β) (y : β) :
    (p.map e) y = p (e.symm y) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp
  · intro x hx
    have hne : y ≠ e x := fun h => hx (e.injective (by simpa using h.symm))
    simp [hne]

private theorem pi_map_keyVecEquiv {U Q : ℕ} {α : Type*} [Finite α] (μ : PMF α) :
    (PMF.pi fun _ : Fin (1 + U + Q) => μ).map (keyVecEquiv U Q α) =
      μ.bind fun x0 =>
        (PMF.pi fun _ : Fin U => μ).bind fun xAttr =>
          (PMF.pi fun _ : Fin Q => μ).map fun xUser => (x0, xAttr, xUser) := by
  ext ⟨x0, xAttr, xUser⟩
  rw [map_apply_equiv, PMF.pi_apply]
  rw [← Fintype.prod_equiv (keySlotEquiv U Q) _ _ (fun _ => rfl)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
  have h0 : (keyVecEquiv U Q α).symm (x0, xAttr, xUser)
      (keySlotEquiv U Q (Sum.inl (Sum.inl ()))) = x0 := by
    simp [keyVecEquiv]
  have h1 : ∀ i : Fin U, (keyVecEquiv U Q α).symm (x0, xAttr, xUser)
      (keySlotEquiv U Q (Sum.inl (Sum.inr i))) = xAttr i := by
    intro i; simp [keyVecEquiv]
  have h2 : ∀ u : Fin Q, (keyVecEquiv U Q α).symm (x0, xAttr, xUser)
      (keySlotEquiv U Q (Sum.inr u)) = xUser u := by
    intro u; simp [keyVecEquiv]
  simp_rw [h0, h1, h2]
  rw [PMF.bind_apply, tsum_eq_single x0]
  · rw [PMF.bind_apply, tsum_eq_single xAttr]
    · rw [PMF.map_apply, tsum_eq_single xUser]
      · simp [PMF.pi_apply, mul_assoc]
      · intro u hu; simp [hu.symm]
    · intro a ha
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun u => by simp [ha.symm]), mul_zero]
  · intro z hz
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro a
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun u => by simp [hz.symm]), mul_zero]

private theorem pi_map_ctVecEquiv {U : ℕ} {α : Type*} [Finite α] (μ : PMF α) :
    (PMF.pi fun _ : Fin (2 + U) => μ).map (ctVecEquiv U α) =
      μ.bind fun xPrime =>
        μ.bind fun x0 =>
          (PMF.pi fun _ : Fin U => μ).map fun xAttr => (xPrime, x0, xAttr) := by
  ext ⟨xPrime, x0, xAttr⟩
  rw [map_apply_equiv, PMF.pi_apply]
  rw [← Fintype.prod_equiv (ctSlotEquiv U) _ _ (fun _ => rfl)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique]
  have h0 : (ctVecEquiv U α).symm (xPrime, x0, xAttr)
      (ctSlotEquiv U (Sum.inl (Sum.inl ()))) = xPrime := by
    simp [ctVecEquiv]
  have h1 : (ctVecEquiv U α).symm (xPrime, x0, xAttr)
      (ctSlotEquiv U (Sum.inl (Sum.inr ()))) = x0 := by
    simp [ctVecEquiv]
  have h2 : ∀ i : Fin U, (ctVecEquiv U α).symm (xPrime, x0, xAttr)
      (ctSlotEquiv U (Sum.inr i)) = xAttr i := by
    intro i; simp [ctVecEquiv]
  simp_rw [h0, h1, h2]
  rw [PMF.bind_apply, tsum_eq_single xPrime]
  · rw [PMF.bind_apply, tsum_eq_single x0]
    · rw [PMF.map_apply, tsum_eq_single xAttr]
      · simp [PMF.pi_apply, mul_assoc]
      · intro a ha; simp [ha.symm]
    · intro z hz
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun a => by simp [hz.symm]), mul_zero]
  · intro z hz
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro w
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun a => by simp [hz.symm]), mul_zero]

private theorem uniform_vec_map_keyVecEquiv {U Q : ℕ} {α : Type*} [Fintype α] [Nonempty α] :
    (PMF.uniformOfFintype (Fin (1 + U + Q) → α)).map (keyVecEquiv U Q α) =
      (PMF.uniformOfFintype α).bind fun x0 =>
        (PMF.uniformOfFintype (Fin U → α)).bind fun xAttr =>
          (PMF.uniformOfFintype (Fin Q → α)).map fun xUser => (x0, xAttr, xUser) := by
  rw [PMF.uniformOfFintype_map_equiv (keyVecEquiv U Q α),
    ← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
  simp only [pmf_norm]

private theorem uniform_vec_map_ctVecEquiv {U : ℕ} {α : Type*} [Fintype α] [Nonempty α] :
    (PMF.uniformOfFintype (Fin (2 + U) → α)).map (ctVecEquiv U α) =
      (PMF.uniformOfFintype α).bind fun xPrime =>
        (PMF.uniformOfFintype α).bind fun x0 =>
          (PMF.uniformOfFintype (Fin U → α)).map fun xAttr => (xPrime, x0, xAttr) := by
  rw [PMF.uniformOfFintype_map_equiv (ctVecEquiv U α),
    ← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
  simp only [pmf_norm]

private def matColToRqEquiv (m n q : ℕ) :
    Matrix (Fin m) (Fin 1) (Fin n → ZMod q) ≃ (Fin m → Rq n q) where
  toFun A j := Negacyclic.ofCoeffs (A j 0)
  invFun v j _ := (v j).coeffs
  left_inv A := by
    ext j k c
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rfl
  right_inv v := by
    funext j
    exact Negacyclic.ofCoeffs_coeffs (v j)

private def secretToRqEquiv (n q : ℕ) :
    (Fin 1 → Fin n → ZMod q) ≃ Rq n q where
  toFun s := Negacyclic.ofCoeffs (s 0)
  invFun s _ := s.coeffs
  left_inv s := by
    funext k c
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rfl
  right_inv s := Negacyclic.ofCoeffs_coeffs s

private def vecToRqEquiv (m n q : ℕ) :
    (Fin m → Fin n → ZMod q) ≃ (Fin m → Rq n q) :=
  Equiv.arrowCongr (Equiv.refl (Fin m)) Negacyclic.coeffsEquiv.symm

private theorem matColToRqEquiv_symm_apply {m n q : ℕ} (v : Fin m → Rq n q)
    (j : Fin m) (k : Fin 1) :
    (matColToRqEquiv m n q).symm v j k = (v j).coeffs := rfl

private theorem secretToRqEquiv_symm_apply {n q : ℕ} (s : Rq n q) (k : Fin 1) :
    (secretToRqEquiv n q).symm s k = s.coeffs := rfl

private theorem vecToRqEquiv_symm_apply {m n q : ℕ} (v : Fin m → Rq n q) (j : Fin m) :
    (vecToRqEquiv m n q).symm v j = (v j).coeffs := rfl

private theorem keyVecEquiv_symm_slot0 {U Q : ℕ} {α : Type*}
    (x0 : α) (xAttr : Fin U → α) (xUser : Fin Q → α) :
    (keyVecEquiv U Q α).symm (x0, xAttr, xUser)
      (keySlotEquiv U Q (Sum.inl (Sum.inl ()))) = x0 := by
  simp [keyVecEquiv]

private theorem keyVecEquiv_symm_slot1 {U Q : ℕ} {α : Type*}
    (x0 : α) (xAttr : Fin U → α) (xUser : Fin Q → α) (i : Fin U) :
    (keyVecEquiv U Q α).symm (x0, xAttr, xUser)
      (keySlotEquiv U Q (Sum.inl (Sum.inr i))) = xAttr i := by
  simp [keyVecEquiv]

private theorem keyVecEquiv_symm_slot2 {U Q : ℕ} {α : Type*}
    (x0 : α) (xAttr : Fin U → α) (xUser : Fin Q → α) (u : Fin Q) :
    (keyVecEquiv U Q α).symm (x0, xAttr, xUser)
      (keySlotEquiv U Q (Sum.inr u)) = xUser u := by
  simp [keyVecEquiv]

private theorem ctVecEquiv_symm_slot0 {U : ℕ} {α : Type*}
    (xPrime x0 : α) (xAttr : Fin U → α) :
    (ctVecEquiv U α).symm (xPrime, x0, xAttr)
      (ctSlotEquiv U (Sum.inl (Sum.inl ()))) = xPrime := by
  simp [ctVecEquiv]

private theorem ctVecEquiv_symm_slot1 {U : ℕ} {α : Type*}
    (xPrime x0 : α) (xAttr : Fin U → α) :
    (ctVecEquiv U α).symm (xPrime, x0, xAttr)
      (ctSlotEquiv U (Sum.inl (Sum.inr ()))) = x0 := by
  simp [ctVecEquiv]

private theorem ctVecEquiv_symm_slot2 {U : ℕ} {α : Type*}
    (xPrime x0 : α) (xAttr : Fin U → α) (i : Fin U) :
    (ctVecEquiv U α).symm (xPrime, x0, xAttr)
      (ctSlotEquiv U (Sum.inr i)) = xAttr i := by
  simp [ctVecEquiv]

private theorem map_symm_map {α β : Type*} (μ : PMF α) (e : α ≃ β) :
    (μ.map e).map e.symm = μ := by
  rw [PMF.map_comp]
  have h : (e.symm ∘ e : α → α) = id := funext e.left_inv
  rw [h, PMF.map_id]

private theorem bind_comm3 {α₁ α₂ α₃ β γ : Type*}
    (μ₁ : PMF α₁) (μ₂ : PMF α₂) (μ₃ : PMF α₃) (ν : PMF β)
    (f : α₁ → α₂ → α₃ → β → PMF γ) :
    μ₁.bind (fun a₁ => μ₂.bind fun a₂ => μ₃.bind fun a₃ => ν.bind fun b => f a₁ a₂ a₃ b) =
    ν.bind (fun b => μ₁.bind fun a₁ => μ₂.bind fun a₂ => μ₃.bind fun a₃ => f a₁ a₂ a₃ b) := by
  simp_rw [PMF.bind_comm μ₃ ν, PMF.bind_comm μ₂ ν, PMF.bind_comm μ₁ ν]

private theorem ofCoeffs_moduleLWE_sample_rank1 {m n q : ℕ}
    (A : Matrix (Fin m) (Fin 1) (Fin n → ZMod q))
    (s : Fin 1 → Fin n → ZMod q)
    (e : Fin m → Fin n → ZMod q) (j : Fin m) :
    Negacyclic.ofCoeffs (ModuleLWE.sample A s e j) =
      Negacyclic.ofCoeffs (A j 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e j) := by
  have h := congrFun (ModuleLWE.ofCoeffs_comp_sample A s e) j
  simpa only [Function.comp_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.map_apply] using h

private theorem ofCoeffs_smul {n q : ℕ} (t : ZMod q) (v : Fin n → ZMod q) :
    Negacyclic.ofCoeffs (t • v) = t • Negacyclic.ofCoeffs v :=
  rfl

private theorem uniform_matKey_eq (U Q n q : ℕ) [NeZero q] :
    PMF.uniformOfFintype (Matrix (Fin (1 + U + Q)) (Fin 1) (Fin n → ZMod q)) =
      (PMF.uniformOfFintype (Rq n q)).bind fun a0 =>
      (PMF.uniformOfFintype (Fin U → Rq n q)).bind fun aAttr =>
      (PMF.uniformOfFintype (Fin Q → Rq n q)).map fun uVec =>
        (matColToRqEquiv (1 + U + Q) n q).symm
          ((keyVecEquiv U Q (Rq n q)).symm (a0, aAttr, uVec)) := by
  rw [← PMF.uniformOfFintype_map_equiv (matColToRqEquiv (1 + U + Q) n q).symm]
  conv_lhs =>
    rw [← map_symm_map (PMF.uniformOfFintype (Fin (1 + U + Q) → Rq n q))
      (keyVecEquiv U Q (Rq n q)), uniform_vec_map_keyVecEquiv]
  simp only [pmf_norm]

private theorem uniform_vecKey_eq (U Q n q : ℕ) [NeZero q] :
    PMF.uniformOfFintype (Fin (1 + U + Q) → Fin n → ZMod q) =
      (PMF.uniformOfFintype (Rq n q)).bind fun b0 =>
      (PMF.uniformOfFintype (Fin U → Rq n q)).bind fun bAttr =>
      (PMF.uniformOfFintype (Fin Q → Rq n q)).map fun bUser =>
        (vecToRqEquiv (1 + U + Q) n q).symm
          ((keyVecEquiv U Q (Rq n q)).symm (b0, bAttr, bUser)) := by
  rw [← PMF.uniformOfFintype_map_equiv (vecToRqEquiv (1 + U + Q) n q).symm]
  conv_lhs =>
    rw [← map_symm_map (PMF.uniformOfFintype (Fin (1 + U + Q) → Rq n q))
      (keyVecEquiv U Q (Rq n q)), uniform_vec_map_keyVecEquiv]
  simp only [pmf_norm]

private theorem uniform_matCt_eq (U n q : ℕ) [NeZero q] :
    PMF.uniformOfFintype (Matrix (Fin (2 + U)) (Fin 1) (Fin n → ZMod q)) =
      (PMF.uniformOfFintype (Rq n q)).bind fun a' =>
      (PMF.uniformOfFintype (Rq n q)).bind fun pk0 =>
      (PMF.uniformOfFintype (Fin U → Rq n q)).map fun pkAttr =>
        (matColToRqEquiv (2 + U) n q).symm
          ((ctVecEquiv U (Rq n q)).symm (a', pk0, pkAttr)) := by
  rw [← PMF.uniformOfFintype_map_equiv (matColToRqEquiv (2 + U) n q).symm]
  conv_lhs =>
    rw [← map_symm_map (PMF.uniformOfFintype (Fin (2 + U) → Rq n q))
      (ctVecEquiv U (Rq n q)), uniform_vec_map_ctVecEquiv]
  simp only [pmf_norm]

private theorem uniform_vecCt_eq (U n q : ℕ) [NeZero q] :
    PMF.uniformOfFintype (Fin (2 + U) → Fin n → ZMod q) =
      (PMF.uniformOfFintype (Rq n q)).bind fun dPrime =>
      (PMF.uniformOfFintype (Rq n q)).bind fun dMain =>
      (PMF.uniformOfFintype (Fin U → Rq n q)).map fun dLeaf =>
        (vecToRqEquiv (2 + U) n q).symm
          ((ctVecEquiv U (Rq n q)).symm (dPrime, dMain, dLeaf)) := by
  rw [← PMF.uniformOfFintype_map_equiv (vecToRqEquiv (2 + U) n q).symm]
  conv_lhs =>
    rw [← map_symm_map (PMF.uniformOfFintype (Fin (2 + U) → Rq n q))
      (ctVecEquiv U (Rq n q)), uniform_vec_map_ctVecEquiv]
  simp only [pmf_norm]

/-! ### Exact Two-Hybrid Game Identities (§3.8) -/

/-- **Hybrid 0 = Key-Hop Real Game**: the adaptive CP-ABE experiment is identically distributed to
the real scaled-error Ring-LWE game played by `keyHopReduction`. -/
theorem cpabeGameWithAdm_eq_keyHop_realGame (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (adv : AdaptiveAdversary params Q σ) :
    cpabeGameWithAdm params noiseSampler Q admPred adv =
      ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
        (PMF.pi fun _ : Fin (1 + params.numAttrs + Q) =>
          scaledNoise ((params.p : ℕ) : ZMod params.q) (ProbComp.eval noiseSampler))
        (keyHopReduction params noiseSampler Q admPred adv) := by
  let pMod : ZMod params.q := (params.p : ℕ)
  have hpi_scale :
      (PMF.pi fun _ : Fin (1 + params.numAttrs + Q) =>
        scaledNoise pMod (ProbComp.eval noiseSampler)) =
      (PMF.pi fun _ : Fin (1 + params.numAttrs + Q) => ProbComp.eval noiseSampler).map
        (pMod • ·) :=
    (pi_scaledNoise_eq_map pMod (ProbComp.eval noiseSampler)).symm
  have hs_eq : PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q) =
      (PMF.uniformOfFintype (Rq params.n params.q)).map (secretToRqEquiv params.n params.q).symm :=
    (PMF.uniformOfFintype_map_equiv (secretToRqEquiv params.n params.q).symm).symm
  have he_eq :
      (PMF.pi fun _ : Fin (1 + params.numAttrs + Q) => ProbComp.eval noiseSampler) =
        ((PMF.pi fun _ : Fin (1 + params.numAttrs + Q) => ProbComp.eval noiseSampler).map
          (keyVecEquiv params.numAttrs Q (Fin params.n → ZMod params.q))).map
            (keyVecEquiv params.numAttrs Q (Fin params.n → ZMod params.q)).symm :=
    (map_symm_map _ (keyVecEquiv params.numAttrs Q (Fin params.n → ZMod params.q))).symm
  unfold ModuleLWE.realGame cpabeGameWithAdm cpabeExperimentWithAdm
  rw [hpi_scale, hs_eq, he_eq, pi_map_keyVecEquiv]
  simp only [ModuleLWE.eval_realExperiment, uniform_matKey_eq, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_replicateFin, keyHopReduction, pmf_norm]
  have hA_unp : ∀ (a : Rq params.n params.q)
      (aAttr : Fin params.numAttrs → Rq params.n params.q) (uVec : Fin Q → Rq params.n params.q),
      unpackKeyVec (fun j => Negacyclic.ofCoeffs
        ((matColToRqEquiv (1 + params.numAttrs + Q) params.n params.q).symm
          ((keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm (a, aAttr, uVec)) j 0)) =
        (a, aAttr, uVec) := by
    intro a aAttr uVec
    have hf : (fun j => Negacyclic.ofCoeffs
        ((matColToRqEquiv (1 + params.numAttrs + Q) params.n params.q).symm
          ((keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm (a, aAttr, uVec)) j 0)) =
        (keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm (a, aAttr, uVec) := by
      funext j
      rw [matColToRqEquiv_symm_apply, Negacyclic.ofCoeffs_coeffs]
    rw [hf]; exact (keyVecEquiv _ _ _).apply_symm_apply _
  have hB_unp : ∀ (s a : Rq params.n params.q)
      (aAttr : Fin params.numAttrs → Rq params.n params.q) (uVec : Fin Q → Rq params.n params.q)
      (e0 : Fin params.n → ZMod params.q)
      (eAttr : Fin params.numAttrs → Fin params.n → ZMod params.q)
      (eUser : Fin Q → Fin params.n → ZMod params.q),
      unpackKeyVec (fun j => Negacyclic.ofCoeffs
        (ModuleLWE.sample
          ((matColToRqEquiv (1 + params.numAttrs + Q) params.n params.q).symm
            ((keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm (a, aAttr, uVec)))
          ((secretToRqEquiv params.n params.q).symm s)
          (pMod • (keyVecEquiv params.numAttrs Q (Fin params.n → ZMod params.q)).symm
            (e0, eAttr, eUser)) j)) =
        (a * s + pMod • Negacyclic.ofCoeffs e0,
          fun i => aAttr i * s + pMod • Negacyclic.ofCoeffs (eAttr i),
          fun id => uVec id * s + pMod • Negacyclic.ofCoeffs (eUser id)) := by
    intro s a aAttr uVec e0 eAttr eUser
    simp_rw [ofCoeffs_moduleLWE_sample_rank1]
    simp only [unpackKeyVec, matColToRqEquiv_symm_apply, secretToRqEquiv_symm_apply,
      Negacyclic.ofCoeffs_coeffs, Pi.smul_apply, ofCoeffs_smul,
      keyVecEquiv_symm_slot0, keyVecEquiv_symm_slot1, keyVecEquiv_symm_slot2]
  simp_rw [hA_unp, hB_unp]
  pmf_swap

/-- Distributional characterization of Hybrid 1 (`ModuleLWE.randomGame (keyHopReduction ...)`):
the adversary plays `playAfterSetup` against independent uniform `(a', PK_0, {PK_i}, {a_i},
{u_u}, {SK_u})`. -/
theorem keyHop_randomGame_eq (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (adv : AdaptiveAdversary params Q σ) :
    ModuleLWE.randomGame (keyHopReduction params noiseSampler Q admPred adv) =
      (PMF.uniformOfFintype (Rq params.n params.q)).bind fun a' =>
      (PMF.uniformOfFintype (Rq params.n params.q)).bind fun pk0 =>
      (PMF.uniformOfFintype (Fin params.numAttrs → Rq params.n params.q)).bind fun pkAttr =>
      (PMF.uniformOfFintype (Fin params.numAttrs → Rq params.n params.q)).bind fun aAttr =>
      (PMF.uniformOfFintype (Fin Q → Rq params.n params.q)).bind fun uVec =>
      (PMF.uniformOfFintype (Fin Q → Rq params.n params.q)).bind fun skUVec =>
        ProbComp.eval (playAfterSetup params noiseSampler Q admPred adv
          ⟨a', pk0, pkAttr⟩ aAttr uVec skUVec) := by
  rw [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, uniform_matKey_eq,
    uniform_vecKey_eq]
  simp only [keyHopReduction, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
  have hA_unp : ∀ (a0 : Rq params.n params.q)
      (aAttr : Fin params.numAttrs → Rq params.n params.q) (uVec : Fin Q → Rq params.n params.q),
      unpackKeyVec (fun j => Negacyclic.ofCoeffs
        ((matColToRqEquiv (1 + params.numAttrs + Q) params.n params.q).symm
          ((keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm (a0, aAttr, uVec)) j 0)) =
        (a0, aAttr, uVec) := by
    intro a0 aAttr uVec
    have hf : (fun j => Negacyclic.ofCoeffs
        ((matColToRqEquiv (1 + params.numAttrs + Q) params.n params.q).symm
          ((keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm (a0, aAttr, uVec)) j 0)) =
        (keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm (a0, aAttr, uVec) := by
      funext j
      rw [matColToRqEquiv_symm_apply, Negacyclic.ofCoeffs_coeffs]
    rw [hf]; exact (keyVecEquiv _ _ _).apply_symm_apply _
  have hB_unp : ∀ (pk0 : Rq params.n params.q)
      (pkAttr : Fin params.numAttrs → Rq params.n params.q)
      (skUVec : Fin Q → Rq params.n params.q),
      unpackKeyVec (fun j => Negacyclic.ofCoeffs
        ((vecToRqEquiv (1 + params.numAttrs + Q) params.n params.q).symm
          ((keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm
            (pk0, pkAttr, skUVec)) j)) = (pk0, pkAttr, skUVec) := by
    intro pk0 pkAttr skUVec
    have hf : (fun j => Negacyclic.ofCoeffs
        ((vecToRqEquiv (1 + params.numAttrs + Q) params.n params.q).symm
          ((keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm
            (pk0, pkAttr, skUVec)) j)) =
        (keyVecEquiv params.numAttrs Q (Rq params.n params.q)).symm (pk0, pkAttr, skUVec) := by
      funext j
      rw [vecToRqEquiv_symm_apply, Negacyclic.ofCoeffs_coeffs]
    rw [hf]; exact (keyVecEquiv _ _ _).apply_symm_apply _
  simp_rw [hA_unp, hB_unp, PMF.bind_const]
  pmf_swap

/-- Evaluation of `playAfterSetup` for a 0-query pure adversary whose Phase 2 decision depends
only on `ct.cMain`. -/
theorem playAfterSetup_eval_of_pure_cMain (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (T : AccessTree (Fin params.numAttrs)) (msg₀ msg₁ : Rq params.n params.q) (st : σ)
    (decideFn : Rq params.n params.q → Bool)
    (hvalid : isTreeValid params T = true)
    (hadm : admPred T (fun _ => ∅) = true)
    (pk : PublicKey params.n params.q params.numAttrs)
    (aAttr : Fin params.numAttrs → Rq params.n params.q)
    (uVec skUVec : Fin Q → Rq params.n params.q) :
    ProbComp.eval (playAfterSetup params noiseSampler Q admPred
      { phase1 := fun _ => pure ({ tree := T, msg₀ := msg₀, msg₁ := msg₁ }, st)
        phase2 := fun _ ct => pure (decideFn ct.cMain) }
      pk aAttr uVec skUVec) =
      (PMF.uniformOfFintype Bool).bind fun bit =>
      (PMF.uniformOfFintype (Rq params.n params.q)).bind fun r =>
      (ProbComp.eval noiseSampler).map fun e''' =>
        decideFn (pk.pk0 * r + (if bit then msg₁ else msg₀) +
          ((params.p : ℕ) : ZMod params.q) • Negacyclic.ofCoeffs e''') == bit := by
  simp only [playAfterSetup, encryptSample, runWithKeyGen_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, hvalid, hadm, Bool.and_self,
    ite_true, encryptWithCoins_cMain, pmf_norm, PMF.bind_const]
  refine congrArg _ (funext fun bit => congrArg _ (funext fun r => ?_))
  change (ProbComp.eval noiseSampler).map _ = (ProbComp.eval noiseSampler).map _
  refine congrArg (fun f => (ProbComp.eval noiseSampler).map f) (funext fun e''' => ?_)
  congr 2
  ring

/-- **Hybrid 1 = Key-Hop Random Game = Ct-Hop Real Game**: once `(PK_0, {PK_i}, {SK_u})` are
uniform, the adaptive game is identically distributed to the real scaled-error Ring-LWE game
played by `ctHopReduction`. -/
theorem keyHop_randomGame_eq_ctHop_realGame (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (adv : AdaptiveAdversary params Q σ) :
    ModuleLWE.randomGame (keyHopReduction params noiseSampler Q admPred adv) =
      ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
        (PMF.pi fun _ : Fin (2 + params.numAttrs) =>
          scaledNoise ((params.p : ℕ) : ZMod params.q) (ProbComp.eval noiseSampler))
        (ctHopReduction params noiseSampler Q admPred adv) := by
  let pMod : ZMod params.q := (params.p : ℕ)
  have hLHS := keyHop_randomGame_eq params noiseSampler Q admPred adv
  -- Step 2: Unpack RHS (`ModuleLWE.realGame ... (ctHopReduction ...)`).
  have hRHS :
      ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
        (PMF.pi fun _ : Fin (2 + params.numAttrs) =>
          scaledNoise pMod (ProbComp.eval noiseSampler))
        (ctHopReduction params noiseSampler Q admPred adv) =
      (PMF.uniformOfFintype (Rq params.n params.q)).bind fun a' =>
      (PMF.uniformOfFintype (Rq params.n params.q)).bind fun pk0 =>
      (PMF.uniformOfFintype (Fin params.numAttrs → Rq params.n params.q)).bind fun pkAttr =>
      (PMF.uniformOfFintype (Fin params.numAttrs → Rq params.n params.q)).bind fun aAttr =>
      (PMF.uniformOfFintype (Fin Q → Rq params.n params.q)).bind fun uVec =>
      (PMF.uniformOfFintype (Fin Q → Rq params.n params.q)).bind fun skUVec =>
        ProbComp.eval (playAfterSetup params noiseSampler Q admPred adv
          ⟨a', pk0, pkAttr⟩ aAttr uVec skUVec) := by
    have hpi_scale :
        (PMF.pi fun _ : Fin (2 + params.numAttrs) =>
          scaledNoise pMod (ProbComp.eval noiseSampler)) =
        (PMF.pi fun _ : Fin (2 + params.numAttrs) => ProbComp.eval noiseSampler).map
          (pMod • ·) :=
      (pi_scaledNoise_eq_map pMod (ProbComp.eval noiseSampler)).symm
    have hr_eq : PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q) =
        (PMF.uniformOfFintype (Rq params.n params.q)).map
          (secretToRqEquiv params.n params.q).symm :=
      (PMF.uniformOfFintype_map_equiv (secretToRqEquiv params.n params.q).symm).symm
    have he_eq :
        (PMF.pi fun _ : Fin (2 + params.numAttrs) => ProbComp.eval noiseSampler) =
          ((PMF.pi fun _ : Fin (2 + params.numAttrs) => ProbComp.eval noiseSampler).map
            (ctVecEquiv params.numAttrs (Fin params.n → ZMod params.q))).map
              (ctVecEquiv params.numAttrs (Fin params.n → ZMod params.q)).symm :=
      (map_symm_map _ (ctVecEquiv params.numAttrs (Fin params.n → ZMod params.q))).symm
    rw [ModuleLWE.realGame_eq_uniform_bind, hpi_scale, uniform_matCt_eq, hr_eq, he_eq,
      pi_map_ctVecEquiv]
    simp only [pmf_norm]
    refine congrArg _ (funext fun a' => congrArg _ (funext fun pk0 =>
      congrArg _ (funext fun pkAttr => ?_)))
    have hC_unp :
        unpackCtVec (fun j => Negacyclic.ofCoeffs
          ((matColToRqEquiv (2 + params.numAttrs) params.n params.q).symm
            ((ctVecEquiv params.numAttrs (Rq params.n params.q)).symm
              (a', pk0, pkAttr)) j 0)) = (a', pk0, pkAttr) := by
      have hf : (fun j => Negacyclic.ofCoeffs
          ((matColToRqEquiv (2 + params.numAttrs) params.n params.q).symm
            ((ctVecEquiv params.numAttrs (Rq params.n params.q)).symm
              (a', pk0, pkAttr)) j 0)) =
          (ctVecEquiv params.numAttrs (Rq params.n params.q)).symm (a', pk0, pkAttr) := by
        funext j
        rw [matColToRqEquiv_symm_apply, Negacyclic.ofCoeffs_coeffs]
      rw [hf]; exact (ctVecEquiv _ _).apply_symm_apply _
    have hD_unp : ∀ (r : Rq params.n params.q) (e'' e''' : Fin params.n → ZMod params.q)
        (eLeaf : Fin params.numAttrs → Fin params.n → ZMod params.q),
        unpackCtVec (fun j => Negacyclic.ofCoeffs
          (ModuleLWE.sample
            ((matColToRqEquiv (2 + params.numAttrs) params.n params.q).symm
              ((ctVecEquiv params.numAttrs (Rq params.n params.q)).symm (a', pk0, pkAttr)))
            ((secretToRqEquiv params.n params.q).symm r)
            (pMod • (ctVecEquiv params.numAttrs (Fin params.n → ZMod params.q)).symm
              (e'', e''', eLeaf)) j)) =
          (a' * r + pMod • Negacyclic.ofCoeffs e'',
            pk0 * r + pMod • Negacyclic.ofCoeffs e''',
            fun i => pkAttr i * r + pMod • Negacyclic.ofCoeffs (eLeaf i)) := by
      intro r e'' e''' eLeaf
      simp_rw [ofCoeffs_moduleLWE_sample_rank1]
      simp only [unpackCtVec, matColToRqEquiv_symm_apply, secretToRqEquiv_symm_apply,
        Negacyclic.ofCoeffs_coeffs, Pi.smul_apply, ofCoeffs_smul,
        ctVecEquiv_symm_slot0, ctVecEquiv_symm_slot1, ctVecEquiv_symm_slot2]
    simp only [ctHopReduction, hC_unp, hD_unp, playAfterSetup, ProbComp.eval_bind,
      ProbComp.eval_uniform, pmf_norm]
    pmf_swap with aAttr uVec skUVec out1
    by_cases hvalid : (isTreeValid params out1.1.1.tree && admPred out1.1.1.tree out1.2) = true
    · simp only [hvalid, ite_true, encryptSample, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_replicateFin, pmf_norm]
      have hdist : out1.1.1.tree.HasDistinctLeaves :=
        ((isTreeValid_eq_true_iff params out1.1.1.tree).mp (Bool.and_eq_true_iff.mp hvalid).1).2
      pmf_swap with bit r rand e'' e''' eLeaf
      have hct_eq :
          ({ tree := out1.1.1.tree
             cLeaf := fun i =>
               if i ∈ out1.1.1.tree.leafAttrs then
                 pkAttr i * r + pMod • Negacyclic.ofCoeffs (eLeaf i) +
                   pkAttr i * shareMap out1.1.1.tree 0 rand i
               else 0
             cPrime := a' * r + pMod • Negacyclic.ofCoeffs e''
             cMain := pk0 * r + pMod • Negacyclic.ofCoeffs e''' +
               (if bit then out1.1.1.msg₁ else out1.1.1.msg₀) } :
            Ciphertext params.n params.q params.numAttrs) =
          encryptWithCoins params.p ⟨a', pk0, pkAttr⟩ out1.1.1.tree
            (if bit then out1.1.1.msg₁ else out1.1.1.msg₀) r rand
            (fun i => Negacyclic.ofCoeffs (eLeaf i))
            (Negacyclic.ofCoeffs e'') (Negacyclic.ofCoeffs e''') := by
        refine Ciphertext.ext rfl ?_ ?_ ?_
        · funext i
          simp only [encryptWithCoins_cLeaf]
          split_ifs with hi
          · have hmem : i ∈ out1.1.1.tree.leafList :=
              (AccessTree.mem_leafAttrs_iff out1.1.1.tree i).mp hi
            rw [shareMap_add_const out1.1.1.tree hdist r rand hmem]
            dsimp only [pMod]
            ring
          · rfl
        · simp only [encryptWithCoins_cPrime]; dsimp only [pMod]; ring
        · simp only [encryptWithCoins_cMain]; dsimp only [pMod]; ring
      rw [hct_eq]
    · simp only [hvalid, Bool.false_eq_true, ite_false, ProbComp.eval_pure, PMF.bind_const]
  rw [hLHS, hRHS]

/-- **Hybrid 2 Winning Probability Bound**: in `ModuleLWE.randomGame (ctHopReduction ...)`, the
challenge ciphertext masks `M_b` with an independent uniform polynomial `dMain ∈ R_q`, making the
adversary's view completely independent of `b` and capping the winning probability at `1 / 2`. -/
theorem ctHop_randomGame_succProbability_le_half (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (adv : AdaptiveAdversary params Q σ) :
    (Game.succProbability
      (ModuleLWE.randomGame (ctHopReduction params noiseSampler Q admPred adv)) : ℝ) ≤ 1 / 2 := by
  have hgame :
      ModuleLWE.randomGame (ctHopReduction params noiseSampler Q admPred adv) =
        (PMF.uniformOfFintype
            (Matrix (Fin (2 + params.numAttrs)) (Fin 1) (Fin params.n → ZMod params.q))).bind
          fun C =>
        let cUnpack := unpackCtVec (fun j => Negacyclic.ofCoeffs (C j 0))
        let pk : PublicKey params.n params.q params.numAttrs :=
          { a' := cUnpack.1, pk0 := cUnpack.2.1, pkAttr := cUnpack.2.2 }
        (PMF.uniformOfFintype (Fin params.numAttrs → Rq params.n params.q)).bind fun aAttr =>
        (PMF.uniformOfFintype (Fin Q → Rq params.n params.q)).bind fun uVec =>
        (PMF.uniformOfFintype (Fin Q → Rq params.n params.q)).bind fun skUVec =>
        (ProbComp.eval (runWithKeyGen params noiseSampler aAttr uVec skUVec (fun _ => ∅)
          (adv.phase1 pk))).bind fun out1 =>
          if isTreeValid params out1.1.1.tree && admPred out1.1.1.tree out1.2 then
            (ProbComp.eval (sampleTreeRandomness out1.1.1.tree)).bind fun rand =>
            (PMF.uniformOfFintype (Rq params.n params.q)).bind fun dPrime =>
            (PMF.uniformOfFintype (Rq params.n params.q)).bind fun dMain =>
            (PMF.uniformOfFintype (Fin params.numAttrs → Rq params.n params.q)).bind fun dLeaf =>
            let delta := shareMap out1.1.1.tree 0 rand
            let ct : Ciphertext params.n params.q params.numAttrs :=
              { tree := out1.1.1.tree
                cLeaf := fun i =>
                  if i ∈ out1.1.1.tree.leafAttrs then dLeaf i + pk.pkAttr i * delta i else 0
                cPrime := dPrime
                cMain := dMain }
            (ProbComp.eval (runWithKeyGen params noiseSampler aAttr uVec skUVec out1.2
              (adv.phase2 out1.1.2 ct))).bind fun out2 =>
              if admPred out1.1.1.tree out2.2 then
                (PMF.uniformOfFintype Bool).map (fun bit => out2.1 == bit)
              else PMF.pure false
          else PMF.pure false := by
    rw [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
    refine congrArg _ (funext fun C => ?_)
    rw [uniform_vecCt_eq]
    simp only [ctHopReduction, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm]
    have hD_unp : ∀ (dPrime dMain : Rq params.n params.q)
        (dLeaf : Fin params.numAttrs → Rq params.n params.q),
        unpackCtVec (fun j => Negacyclic.ofCoeffs
          ((vecToRqEquiv (2 + params.numAttrs) params.n params.q).symm
            ((ctVecEquiv params.numAttrs (Rq params.n params.q)).symm
              (dPrime, dMain, dLeaf)) j)) = (dPrime, dMain, dLeaf) := by
      intro dPrime dMain dLeaf
      have hf : (fun j => Negacyclic.ofCoeffs
          ((vecToRqEquiv (2 + params.numAttrs) params.n params.q).symm
            ((ctVecEquiv params.numAttrs (Rq params.n params.q)).symm
              (dPrime, dMain, dLeaf)) j)) =
          (ctVecEquiv params.numAttrs (Rq params.n params.q)).symm (dPrime, dMain, dLeaf) := by
        funext j
        rw [vecToRqEquiv_symm_apply, Negacyclic.ofCoeffs_coeffs]
      rw [hf]; exact (ctVecEquiv _ _).apply_symm_apply _
    simp_rw [hD_unp]
    -- Hoist `aAttr`, `uVec`, `skUVec`, `out1` outside `(dPrime, dMain, dLeaf)` unambiguously.
    rw [bind_comm3]
    refine congrArg _ (funext fun aAttr => ?_)
    rw [bind_comm3]
    refine congrArg _ (funext fun uVec => ?_)
    rw [bind_comm3]
    refine congrArg _ (funext fun skUVec => ?_)
    rw [bind_comm3]
    refine congrArg _ (funext fun out1 => ?_)
    by_cases hvalid : (isTreeValid params out1.1.1.tree && admPred out1.1.1.tree out1.2) = true
    · simp only [hvalid, ite_true, ProbComp.eval_bind, ProbComp.eval_uniform,
        apply_ite ProbComp.eval, ProbComp.eval_pure, pmf_norm]
      have hshift_bit : ∀ (bit : Bool) (rand : TreeRandomness (Rq params.n params.q) out1.1.1.tree)
          (dPrime : Rq params.n params.q)
          (dLeaf : Fin params.numAttrs → Rq params.n params.q),
          (PMF.uniformOfFintype (Rq params.n params.q)).bind (fun dMain =>
            (ProbComp.eval (runWithKeyGen params noiseSampler aAttr uVec skUVec out1.2
              (adv.phase2 out1.1.2
                { tree := out1.1.1.tree
                  cLeaf := fun i =>
                    if i ∈ out1.1.1.tree.leafAttrs then
                      dLeaf i + (unpackCtVec (fun j => Negacyclic.ofCoeffs (C j 0))).2.2 i *
                        shareMap out1.1.1.tree 0 rand i
                    else 0
                  cPrime := dPrime
                  cMain := dMain + (if bit then out1.1.1.msg₁ else out1.1.1.msg₀) }))).bind
              fun out2 =>
                if admPred out1.1.1.tree out2.2 then PMF.pure (out2.1 == bit) else PMF.pure false) =
          (PMF.uniformOfFintype (Rq params.n params.q)).bind fun dMain =>
            (ProbComp.eval (runWithKeyGen params noiseSampler aAttr uVec skUVec out1.2
              (adv.phase2 out1.1.2
                { tree := out1.1.1.tree
                  cLeaf := fun i =>
                    if i ∈ out1.1.1.tree.leafAttrs then
                      dLeaf i + (unpackCtVec (fun j => Negacyclic.ofCoeffs (C j 0))).2.2 i *
                        shareMap out1.1.1.tree 0 rand i
                    else 0
                  cPrime := dPrime
                  cMain := dMain }))).bind fun out2 =>
              if admPred out1.1.1.tree out2.2 then
                PMF.pure (out2.1 == bit)
              else PMF.pure false := by
        intro bit rand dPrime dLeaf
        have hbij := PMF.uniformOfFintype_map_equiv
          (Equiv.addRight (if bit then out1.1.1.msg₁ else out1.1.1.msg₀))
        conv_rhs => rw [← hbij, PMF.bind_map]
        rfl
      -- Move `bit` and `rand` outside `(dPrime, dMain, dLeaf)`, swap `dMain` innermost, shift,
      -- then push `bit` all the way inside `out2`.
      rw [bind_comm3]
      conv_lhs =>
        arg 2; ext bit
        rw [bind_comm3]
        arg 2; ext rand; arg 2; ext dPrime
        rw [PMF.bind_comm]
        arg 2; ext dLeaf
        rw [hshift_bit bit rand dPrime dLeaf]
      conv_lhs =>
        arg 2; ext bit; arg 2; ext rand; arg 2; ext dPrime
        rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun rand => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun dPrime => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun dMain => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun dLeaf => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun out2 => ?_)
      by_cases hadm2 : admPred out1.1.1.tree out2.2 = true
      · simp only [hadm2, ite_true]
        rfl
      · simp only [hadm2, Bool.false_eq_true, ite_false, PMF.bind_const]
    · simp only [hvalid, Bool.false_eq_true, ite_false, ProbComp.eval_pure, PMF.bind_const]
  have hbind_le : ∀ {α : Type} (μ : PMF α) (f : α → Game),
      (∀ x, (Game.succProbability (f x) : ℝ) ≤ 1 / 2) →
      (Game.succProbability (μ.bind f) : ℝ) ≤ 1 / 2 := by
    intro α μ f hf
    have hnn : ∀ x, f x true ≤ (1 / 2 : ENNReal) := by
      intro x
      have hx := hf x
      have htop : f x true ≠ ⊤ := PMF.apply_ne_top (f x) true
      have hcoe : ((f x true).toNNReal : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
        simpa [Game.succProbability] using hx
      have hnn' : (f x true).toNNReal ≤ (1 / 2 : ℝ≥0) := NNReal.coe_le_coe.mp hcoe
      calc f x true = ((f x true).toNNReal : ENNReal) := (ENNReal.coe_toNNReal htop).symm
        _ ≤ ((1 / 2 : ℝ≥0) : ENNReal) := ENNReal.coe_le_coe.mpr hnn'
        _ = (1 / 2 : ENNReal) := by norm_num
    have hle_enn : (μ.bind f) true ≤ (1 / 2 : ENNReal) := by
      rw [PMF.bind_apply]
      calc ∑' x, μ x * f x true
          ≤ ∑' x, μ x * (1 / 2 : ENNReal) :=
            tsum_le_tsum fun x => mul_le_mul_right (hnn x) (μ x)
        _ = (∑' x, μ x) * (1 / 2 : ENNReal) := ENNReal.tsum_mul_right
        _ = 1 * (1 / 2 : ENNReal) := by rw [μ.tsum_coe]
        _ = (1 / 2 : ENNReal) := one_mul _
    have hto : ((μ.bind f) true).toNNReal ≤ ((1 / 2 : ENNReal)).toNNReal :=
      ENNReal.toNNReal_mono (by simp) hle_enn
    have hhalf : ((1 / 2 : ENNReal).toNNReal : ℝ) = 1 / 2 := by
      simp [ENNReal.toNNReal_ofNat]
    calc (Game.succProbability (μ.bind f) : ℝ)
        = (((μ.bind f) true).toNNReal : ℝ) := rfl
      _ ≤ ((1 / 2 : ENNReal).toNNReal : ℝ) := NNReal.coe_le_coe.mpr hto
      _ = 1 / 2 := hhalf
  rw [hgame]
  refine hbind_le _ _ fun C => hbind_le _ _ fun aAttr => hbind_le _ _ fun uVec =>
    hbind_le _ _ fun skUVec => hbind_le _ _ fun out1 => ?_
  split_ifs
  · refine hbind_le _ _ fun rand => hbind_le _ _ fun dPrime => hbind_le _ _ fun dMain =>
      hbind_le _ _ fun dLeaf => hbind_le _ _ fun out2 => ?_
    split_ifs
    · have hfair : (PMF.uniformOfFintype Bool).map (fun bit => out2.1 == bit) =
          PMF.uniformOfFintype Bool :=
        PMF.uniformOfFintype_map_equiv
          (Equiv.ofBijective (fun bit => out2.1 == bit) (by cases out2.1 <;> decide))
      rw [hfair]
      simp [Game.succProbability, ENNReal.toNNReal_ofNat]
    · simp [Game.succProbability]
  · simp [Game.succProbability]

/-! ### Main Security Theorems (§3.8 Theorem 5) and Authorized Decryption Impossibility -/

/-- **Two-Hybrid Concrete Bound (Unified)**: for any admissibility predicate `admPred` and any
adaptive adversary `adv`, the winning probability in `cpabeGameWithAdm` is at most
`1 / 2 + Adv_RLWE(unscaledKeyHopReduction) + Adv_RLWE(unscaledCtHopReduction)` where both
advantages are standard unscaled Ring-LWE advantages (`ModuleLWE.advantage` with `d = 1`). -/
theorem cpabeGameWithAdm_succProbability_le (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type}
    (admPred : AccessTree (Fin params.numAttrs) → OracleLog Q params.numAttrs → Bool)
    (adv : AdaptiveAdversary params Q σ) :
    (Game.succProbability (cpabeGameWithAdm params noiseSampler Q admPred adv) : ℝ) ≤
      1 / 2 +
        (ModuleLWE.advantage
          (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
          (PMF.pi fun _ : Fin (1 + params.numAttrs + Q) => ProbComp.eval noiseSampler)
          (unscaledKeyHopReduction params noiseSampler Q admPred adv) : ℝ) +
        (ModuleLWE.advantage
          (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
          (PMF.pi fun _ : Fin (2 + params.numAttrs) => ProbComp.eval noiseSampler)
          (unscaledCtHopReduction params noiseSampler Q admPred adv) : ℝ) := by
  let g0 := cpabeGameWithAdm params noiseSampler Q admPred adv
  let g1 := ModuleLWE.randomGame (keyHopReduction params noiseSampler Q admPred adv)
  let g2 := ModuleLWE.randomGame (ctHopReduction params noiseSampler Q admPred adv)
  have h01 : Game.advantage g0 g1 =
      ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
        (PMF.pi fun _ : Fin (1 + params.numAttrs + Q) => ProbComp.eval noiseSampler)
        (unscaledKeyHopReduction params noiseSampler Q admPred adv) := by
    have hscaled := scaledModuleLWE_advantage_eq params.isUnit_p_mod_q
      (ProbComp.eval noiseSampler) (keyHopReduction params noiseSampler Q admPred adv)
    unfold unscaledKeyHopReduction
    rw [← hscaled]
    change Game.advantage g0 g1 =
      Game.advantage
        (ModuleLWE.realGame _ _ (keyHopReduction params noiseSampler Q admPred adv)) g1
    rw [← cpabeGameWithAdm_eq_keyHop_realGame]
  have h12 : Game.advantage g1 g2 =
      ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
        (PMF.pi fun _ : Fin (2 + params.numAttrs) => ProbComp.eval noiseSampler)
        (unscaledCtHopReduction params noiseSampler Q admPred adv) := by
    have hscaled := scaledModuleLWE_advantage_eq params.isUnit_p_mod_q
      (ProbComp.eval noiseSampler) (ctHopReduction params noiseSampler Q admPred adv)
    unfold unscaledCtHopReduction
    rw [← hscaled]
    change Game.advantage g1 g2 =
      Game.advantage
        (ModuleLWE.realGame _ _ (ctHopReduction params noiseSampler Q admPred adv)) g2
    rw [← keyHop_randomGame_eq_ctHop_realGame]
  have h2 := ctHop_randomGame_succProbability_le_half params noiseSampler Q admPred adv
  have hdiff01 : (Game.succProbability g0 : ℝ) - (Game.succProbability g1 : ℝ) ≤
      (Game.advantage g0 g1 : ℝ) := by
    rw [Game.coe_advantage]
    exact le_abs_self _
  have hdiff12 : (Game.succProbability g1 : ℝ) - (Game.succProbability g2 : ℝ) ≤
      (Game.advantage g1 g2 : ℝ) := by
    rw [Game.coe_advantage]
    exact le_abs_self _
  rw [← h01, ← h12]
  linarith

/-- **Theorem 5 — Concrete Adaptive Semantic Security Bound (`paper.md:245-303`)**: for any valid
parameters `params`, error sampler `noiseSampler`, user-identity budget `Q`, and adaptive
adversary `adv`, `Pr(Succeed(adv))` in the Section 3.7 CP-ABE game is bounded by `1 / 2` plus
the sum of the two explicit unscaled Ring-LWE advantages. -/
theorem theorem_5_concrete_bound (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (Q : ℕ) {σ : Type} (adv : AdaptiveAdversary params Q σ) :
    (Game.succProbability (cpabeGame params noiseSampler Q adv) : ℝ) ≤
      1 / 2 +
        (ModuleLWE.advantage
          (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
          (PMF.pi fun _ : Fin (1 + params.numAttrs + Q) => ProbComp.eval noiseSampler)
          (unscaledKeyHopReduction params noiseSampler Q (isLogAdmissible params) adv) : ℝ) +
        (ModuleLWE.advantage
          (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
          (PMF.pi fun _ : Fin (2 + params.numAttrs) => ProbComp.eval noiseSampler)
          (unscaledCtHopReduction params noiseSampler Q (isLogAdmissible params) adv) : ℝ) :=
  cpabeGameWithAdm_succProbability_le params noiseSampler Q (isLogAdmissible params) adv

/-- **Theorem 5 — Asymptotic Adaptive Semantic Security (`paper.md:245-303`, Eq. (17) & (24))**:
for a family of CP-ABE parameters `P κ`, noise samplers `noiseSampler κ`, user-ID budgets `Q κ`,
and an adaptive adversary family `adv κ`, if `DecisionRLWE` holds and the two explicit Ring-LWE
reductions are PPT, then there exists a `Negligible` function `negl` such that
`Pr(Succeed(adv κ)) ≤ 1 / 2 + negl κ` for every security parameter `κ`. -/
theorem theorem_5_adaptive_semantic_security
    (P : ℕ → CPABEParams)
    (noiseSampler : (κ : ℕ) → ProbComp (Fin (P κ).n → ZMod (P κ).q))
    (Q : ℕ → ℕ) (σ : ℕ → Type)
    (adv : (κ : ℕ) → AdaptiveAdversary (P κ) (Q κ) (σ κ))
    (hRLWE_key :
      DecisionRLWE (fun κ => 1 + (P κ).numAttrs + Q κ) (fun κ => (P κ).n) (fun κ => (P κ).q)
        (fun κ => ProbComp.eval (noiseSampler κ)))
    (hRLWE_ct :
      DecisionRLWE (fun κ => 2 + (P κ).numAttrs) (fun κ => (P κ).n) (fun κ => (P κ).q)
        (fun κ => ProbComp.eval (noiseSampler κ)))
    (hPPT_key :
      ModuleLWE.Distinguisher.IsPPT (m := fun κ => 1 + (P κ).numAttrs + Q κ) (d := fun _ => 1)
        (n := fun κ => (P κ).n) (q := fun κ => (P κ).q)
        (fun κ => unscaledKeyHopReduction (P κ) (noiseSampler κ) (Q κ)
          (isLogAdmissible (P κ)) (adv κ)))
    (hPPT_ct :
      ModuleLWE.Distinguisher.IsPPT (m := fun κ => 2 + (P κ).numAttrs) (d := fun _ => 1)
        (n := fun κ => (P κ).n) (q := fun κ => (P κ).q)
        (fun κ => unscaledCtHopReduction (P κ) (noiseSampler κ) (Q κ)
          (isLogAdmissible (P κ)) (adv κ))) :
    ∃ negl : ℕ → ℝ≥0, Negligible negl ∧ ∀ κ,
      (Game.succProbability (cpabeGame (P κ) (noiseSampler κ) (Q κ) (adv κ)) : ℝ) ≤
        1 / 2 + negl κ := by
  let ε₁ : ℕ → ℝ≥0 := fun κ =>
    ModuleLWE.advantage
      (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
      (PMF.pi fun _ : Fin (1 + (P κ).numAttrs + Q κ) => ProbComp.eval (noiseSampler κ))
      (unscaledKeyHopReduction (P κ) (noiseSampler κ) (Q κ) (isLogAdmissible (P κ)) (adv κ))
  let ε₂ : ℕ → ℝ≥0 := fun κ =>
    ModuleLWE.advantage
      (PMF.uniformOfFintype (Fin 1 → Fin (P κ).n → ZMod (P κ).q))
      (PMF.pi fun _ : Fin (2 + (P κ).numAttrs) => ProbComp.eval (noiseSampler κ))
      (unscaledCtHopReduction (P κ) (noiseSampler κ) (Q κ) (isLogAdmissible (P κ)) (adv κ))
  have hneg₁ : Negligible ε₁ := hRLWE_key _ hPPT_key
  have hneg₂ : Negligible ε₂ := hRLWE_ct _ hPPT_ct
  refine ⟨ε₁ + ε₂, hneg₁.add hneg₂, fun κ => ?_⟩
  have hb := theorem_5_concrete_bound (P κ) (noiseSampler κ) (Q κ) (adv κ)
  simpa only [Pi.add_apply, NNReal.coe_add, add_assoc] using hb

private def queryAllAttributes {n q U : ℕ} (hU : 0 < U) :
    (k : ℕ) → (hk : k ≤ U) →
      ProbOracleComp (KeyGenSpec 1 U n q) (Rq n q × (Fin k → Rq n q))
  | 0, _ => do
      let reply ← ProbOracleComp.query ((0 : Fin 1), ⟨0, hU⟩)
      return (reply.1, Fin.elim0)
  | k + 1, hk => do
      let (skU, prev) ← queryAllAttributes hU k (Nat.le_of_succ_le hk)
      let reply ← ProbOracleComp.query ((0 : Fin 1), ⟨k, hk⟩)
      return (skU, Fin.snoc prev reply.2)

/-- Authorized distinguishing adversary wrapping any candidate decryption algorithm `decCand`:
queries `O_KeyGen` for **every** attribute `i : Fin params.numAttrs` of user `0`, submits a
challenge `(T, M_0, M_1)` (with `T = leaf 0`, `M_0 = 0`, `M_1 = 1`), runs `decCand pk ct sk`, and
outputs `decide (decCand pk ct sk = M_1)`. -/
def authorizedDecryptAdversary (params : CPABEParams)
    (decCand :
      PublicKey params.n params.q params.numAttrs →
      Ciphertext params.n params.q params.numAttrs →
      UserSecretKey params.n params.q params.numAttrs →
      Rp params.n params.p) :
    AdaptiveAdversary params 1
      (PublicKey params.n params.q params.numAttrs ×
        UserSecretKey params.n params.q params.numAttrs) where
  phase1 pk := do
    let (skU, skAttr) ← queryAllAttributes params.hU params.numAttrs le_rfl
    let ch : Challenge params.n params.q params.numAttrs :=
      { tree := .leaf ⟨0, params.hU⟩
        msg₀ := embedMsg (0 : Rp params.n params.p)
        msg₁ := embedMsg (1 : Rp params.n params.p) }
    return (ch, (pk, ⟨skU, skAttr⟩))
  phase2 st ct :=
    pure (decide (decCand st.1 ct st.2 = (1 : Rp params.n params.p)))

/-- **Cryptographic Impossibility of Authorized Decryption in `R_q`**: even when an authorized user
queries and receives the complete valid secret key for **every** attribute in `U`, ANY candidate
decryption algorithm `decCand` distinguishes encryptions of `0` and `1` in `R_q` with probability
at most `1 / 2` plus the sum of the two Ring-LWE advantages of its explicit reductions. Under
Ring-LWE, no PPT decryption algorithm can recover plaintexts in `R_q` even for authorized users. -/
theorem authorized_decryption_impossible_in_Rq (params : CPABEParams)
    (noiseSampler : ProbComp (Fin params.n → ZMod params.q))
    (decCand :
      PublicKey params.n params.q params.numAttrs →
      Ciphertext params.n params.q params.numAttrs →
      UserSecretKey params.n params.q params.numAttrs →
      Rp params.n params.p) :
    (Game.succProbability
      (cpabeUnrestrictedGame params noiseSampler 1
        (authorizedDecryptAdversary params decCand)) : ℝ) ≤
      1 / 2 +
        (ModuleLWE.advantage
          (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
          (PMF.pi fun _ : Fin (1 + params.numAttrs + 1) => ProbComp.eval noiseSampler)
          (unscaledKeyHopReduction params noiseSampler 1 (fun _ _ => true)
            (authorizedDecryptAdversary params decCand)) : ℝ) +
        (ModuleLWE.advantage
          (PMF.uniformOfFintype (Fin 1 → Fin params.n → ZMod params.q))
          (PMF.pi fun _ : Fin (2 + params.numAttrs) => ProbComp.eval noiseSampler)
          (unscaledCtHopReduction params noiseSampler 1 (fun _ _ => true)
            (authorizedDecryptAdversary params decCand)) : ℝ) :=
  cpabeGameWithAdm_succProbability_le params noiseSampler 1 (fun _ _ => true)
    (authorizedDecryptAdversary params decCand)

private theorem pi_uniform_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] :
    (PMF.pi fun _ : ι => PMF.uniformOfFintype α) = PMF.uniformOfFintype (ι → α) := by
  ext f
  simp [PMF.pi_apply, PMF.uniformOfFintype_apply, Fintype.card_pi, ENNReal.inv_pow]

private theorem decisionRLWE_of_uniform (m n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    DecisionRLWE m n q (fun κ => PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))) := by
  intro D _
  have hadv : ∀ κ,
      ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ)))
        (D κ) = 0 := by
    intro κ
    have hreal :
        ModuleLWE.realGame
          (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
          (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ)))
          (D κ) = ModuleLWE.randomGame (D κ) := by
      rw [ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
      refine congrArg _ (funext fun A => ?_)
      rw [pi_uniform_eq]
      have hshift : ∀ s : Fin 1 → Fin (n κ) → ZMod (q κ),
          (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind
            (fun e => ProbComp.eval (D κ A (ModuleLWE.sample A s e))) =
          (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind
            (fun b => ProbComp.eval (D κ A b)) := by
        intro s
        have hbij := PMF.uniformOfFintype_map_equiv
          (Equiv.addLeft (ModuleLWE.sample A s 0))
        conv_rhs => rw [← hbij, PMF.bind_map]
        refine congrArg _ (funext fun e => ?_)
        have hadd : ModuleLWE.sample A s 0 + e = ModuleLWE.sample A s e := by
          funext i j
          simp [ModuleLWE.sample]
        simp [hadd]
      simp_rw [hshift, PMF.bind_const]
    change Game.advantage (ModuleLWE.realGame _ _ (D κ)) (ModuleLWE.randomGame (D κ)) = 0
    rw [hreal, Game.advantage_self]
  have hfn :
      (fun κ => ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ)))
        (D κ)) = 0 := funext hadv
  change Negligible _
  rw [show (fun κ => Game.advantage
        (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
          (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))) (D κ))
        (ModuleLWE.randomGame (D κ))) = 0 from hfn]
  exact Cslib.Crypto.negligible_zero

/-- Joint non-vacuity witness for `theorem_5_adaptive_semantic_security`: on the non-degenerate
parameter family `n = 2`, `p = 3`, `q = 7`, `U = 2`, `Q = 1`, uniform noise, and an adaptive
adversary that queries `O_KeyGen` on attribute `0` for user `0` and submits a 2-of-2 AND access
tree `[leaf 0, leaf 1]` with distinct messages `0 ≠ 1`, all four hypotheses (`hRLWE_key`,
`hRLWE_ct`, `hPPT_key`, `hPPT_ct`) hold simultaneously. -/
theorem theorem_5_hypotheses_nonvacuous :
    ∃ (P : ℕ → CPABEParams)
      (noiseSampler : (κ : ℕ) → ProbComp (Fin (P κ).n → ZMod (P κ).q))
      (Q : ℕ → ℕ) (σ : ℕ → Type)
      (adv : (κ : ℕ) → AdaptiveAdversary (P κ) (Q κ) (σ κ)),
      (∀ κ, 2 ≤ (P κ).n ∧ 2 ≤ (P κ).numAttrs ∧ 1 ≤ Q κ) ∧
      DecisionRLWE (fun κ => 1 + (P κ).numAttrs + Q κ) (fun κ => (P κ).n) (fun κ => (P κ).q)
        (fun κ => ProbComp.eval (noiseSampler κ)) ∧
      DecisionRLWE (fun κ => 2 + (P κ).numAttrs) (fun κ => (P κ).n) (fun κ => (P κ).q)
        (fun κ => ProbComp.eval (noiseSampler κ)) ∧
      ModuleLWE.Distinguisher.IsPPT (m := fun κ => 1 + (P κ).numAttrs + Q κ) (d := fun _ => 1)
        (n := fun κ => (P κ).n) (q := fun κ => (P κ).q)
        (fun κ => unscaledKeyHopReduction (P κ) (noiseSampler κ) (Q κ)
          (isLogAdmissible (P κ)) (adv κ)) ∧
      ModuleLWE.Distinguisher.IsPPT (m := fun κ => 2 + (P κ).numAttrs) (d := fun _ => 1)
        (n := fun κ => (P κ).n) (q := fun κ => (P κ).q)
        (fun κ => unscaledCtHopReduction (P κ) (noiseSampler κ) (Q κ)
          (isLogAdmissible (P κ)) (adv κ)) := by
  let params0 : CPABEParams :=
    { n := 2, p := 3, q := 7, numAttrs := 2
      hn := by decide, hp := by decide, hq := by decide
      hp_gt_two := by decide, hp_lt_q := by decide, hU := by decide }
  let tree0 : AccessTree (Fin params0.numAttrs) :=
    .node 2 [.leaf ⟨0, by decide⟩, .leaf ⟨1, by decide⟩]
  let ch0 : Challenge params0.n params0.q params0.numAttrs :=
    { tree := tree0
      msg₀ := embedMsg (0 : Rp params0.n params0.p)
      msg₁ := embedMsg (1 : Rp params0.n params0.p) }
  let adv0 : AdaptiveAdversary params0 1 Unit :=
    { phase1 := fun _ => do
        let _ ← ProbOracleComp.query ((0 : Fin 1), (⟨0, by decide⟩ : Fin params0.numAttrs))
        return (ch0, ())
      phase2 := fun _ _ => pure true }
  have hvalid : isTreeValid params0 tree0 = true := by
    rw [isTreeValid_eq_true_iff]
    refine ⟨?_, ?_⟩
    · rw [AccessTree.isWellFormed_node]
      refine ⟨by decide, by decide, by decide, fun i => ?_⟩
      fin_cases i <;> exact AccessTree.isWellFormed_leaf _ _
    · rw [AccessTree.hasDistinctLeaves_node]
      simp [AccessTree.leafList_leaf]
  have hadm :
      isLogAdmissible params0 tree0
        (Function.update (fun _ : Fin 1 => (∅ : Finset (Fin params0.numAttrs))) 0
          (insert (⟨0, by decide⟩ : Fin params0.numAttrs) ∅)) = true := by
    rw [isLogAdmissible_eq_true_iff]
    intro id
    have hid : id = 0 := Subsingleton.elim id 0
    subst hid
    rw [Function.update_self, AccessTree.satisfies_node]
    rintro ⟨S, hcard, hsat⟩
    have h1mem : (⟨1, by decide⟩ : Fin 2) ∈ S := by
      have hsub : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      simp [hsub]
    have h1sat := hsat ⟨1, by decide⟩ h1mem
    simp [AccessTree.satisfies_leaf] at h1sat
  have hfair : (PMF.uniformOfFintype Bool).bind (fun bit => PMF.pure (true == bit)) =
      PMF.uniformOfFintype Bool := by
    have hmap : (PMF.uniformOfFintype Bool).bind (fun bit => PMF.pure (true == bit)) =
        (PMF.uniformOfFintype Bool).map (fun bit => true == bit) := rfl
    rw [hmap]
    exact PMF.uniformOfFintype_map_equiv
      (Equiv.ofBijective (fun bit => true == bit) (by decide))
  have hrun1 : ∀ (aAttr : Fin params0.numAttrs → Rq params0.n params0.q)
      (uVec skUVec : Fin 1 → Rq params0.n params0.q)
      (pk : PublicKey params0.n params0.q params0.numAttrs),
      ProbComp.eval (runWithKeyGen params0 (ProbComp.uniform (Fin params0.n → ZMod params0.q))
        aAttr uVec skUVec (fun _ => ∅) (adv0.phase1 pk)) =
        PMF.pure ((ch0, ()),
          Function.update (fun _ : Fin 1 => (∅ : Finset (Fin params0.numAttrs))) 0
            (insert (⟨0, by decide⟩ : Fin params0.numAttrs) ∅)) := by
    intro aAttr uVec skUVec pk
    simp only [runWithKeyGen, adv0, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.interpret_pure, OracleComp.sumHandler]
    change ProbComp.eval
      ((keyGenOracle params0 (ProbComp.uniform (Fin params0.n → ZMod params0.q))
        aAttr uVec skUVec ((0 : Fin 1), (⟨0, by decide⟩ : Fin params0.numAttrs)) (fun _ => ∅)) >>=
        fun x => pure ((ch0, ()), x.2)) = _
    simp only [keyGenOracle, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_const]
  refine ⟨fun _ => params0, fun _ => ProbComp.uniform (Fin params0.n → ZMod params0.q),
    fun _ => 1, fun _ => Unit, fun _ => adv0, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [ProbComp.eval_uniform] using
      decisionRLWE_of_uniform (fun _ => 1 + params0.numAttrs + 1) (fun _ => params0.n)
        (fun _ => params0.q)
  · simpa only [ProbComp.eval_uniform] using
      decisionRLWE_of_uniform (fun _ => 2 + params0.numAttrs) (fun _ => params0.n)
        (fun _ => params0.q)
  · refine Cslib.Probability.IsPPTOn.congr (Cslib.Probability.isPPTOn_uniform_bool _) fun x => ?_
    symm
    simp only [unscaledKeyHopReduction, keyHopReduction, playAfterSetup, ProbComp.eval_bind,
      ProbComp.eval_uniform, hrun1, PMF.pure_bind, ch0, hvalid, hadm, Bool.and_self, ite_true]
    simp only [adv0, runWithKeyGen_pure, ProbComp.eval_pure, PMF.pure_bind, hadm, ite_true,
      PMF.bind_const, hfair]
  · refine Cslib.Probability.IsPPTOn.congr (Cslib.Probability.isPPTOn_uniform_bool _) fun x => ?_
    symm
    simp only [unscaledCtHopReduction, ctHopReduction, ProbComp.eval_bind,
      ProbComp.eval_uniform, hrun1, PMF.pure_bind, ch0, hvalid, hadm, Bool.and_self, ite_true]
    simp only [adv0, runWithKeyGen_pure, ProbComp.eval_pure, PMF.pure_bind, hadm, ite_true,
      PMF.bind_const, hfair]

end Papers.arxiv_2401_14076
