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

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game.SecondPreimage
public import CslibFrontier.DataStructure.ApproximateMembership.Spec
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.GCD.Basic
public import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Image

/-!
# Core Definitions for TVPD-HORS (`arXiv:2409.10813`)

This module formalizes the cryptographic primitives, probabilistic data structures, security
experiments, and the proposed Time Valid Probabilistic Data Structure HORS (`TVPD-HORS`)
signature scheme from Kiarash Sedghighadikolaei and Attila A. Yavuz, *Fast and Post-Quantum
Authentication for Real-time Next Generation Networks with Bloom Filter* (`arXiv:2409.10813`).

## Main definitions

* `Papers.arxiv_2409_10813.OneTimeHashSignature`: Definition 1 (`def:sgn`, `main.tex:244-252`),
  reusing `Cslib.Crypto.Signature.Scheme` and `oneTimeEufCmaExperiment`.
* `Papers.arxiv_2409_10813.HorsParams`, `horsScheme`: Definition 2 (`def:hors`,
  `main.tex:257-266`), Hash to Obtain Random Subset (`HORS`).
* `Papers.arxiv_2409_10813.Pds`, `pdsInit`, `pdsInsert`, `pdsCheck`: Definition 3 (`def:pds`,
  `main.tex:270-279`), Probabilistic Data Structure (`PDS`).
* `Papers.arxiv_2409_10813.OhbfParams`, `OhbfBitVec`, `ohbfInit`, `ohbfInsert`, `ohbfInsertFin`,
  `ohbfCheck`: One-Hash Bloom Filter (`OHBF`) from Section III (`main.tex:364-367, 403-407`).
* `Papers.arxiv_2409_10813.rsrWinLiteral`, `rsrWin`, `strictRsrWin`, `collWin`, `sprExperiment`:
  Definition 4 (`def:hashrsrspr`, `main.tex:282-298`), `r`-subset-resilience and second-preimage
  resistance (reusing `Cslib.Crypto.secondPreimageExperiment`).
* `Papers.arxiv_2409_10813.ohbfCrExperiment`, `ohbfOwExperiment`, `ohbfRevealCrExperiment`,
  `ohbfRevealOwExperiment`: Definition 5 (`def:pdscrow`, `main.tex:302-321`) collision resistance
  and one-wayness of `OHBF`, together with the `k`-reveal variants required for `OEU-CMA`.
* `Papers.arxiv_2409_10813.TimeValidConfig`, `TvpdHorsParams`, `truncSplit`, `TvpdHorsSig`,
  `tvpdHorsKeyGen`, `tvpdHorsSign`, `tvpdHorsVerify`, `tvpdHorsScheme`: Algorithm 1 (`alg:bfhors`,
  `main.tex:355-401`) and Definition 6 (`def:onetimeeucma`, `main.tex:335-346`).

## Main results

* `Papers.arxiv_2409_10813.horsScheme_correct`: completeness of `HORS`.
* `Papers.arxiv_2409_10813.pdsCheck_pdsInsert_self`, `pdsCheck_pdsInsertAll_of_mem`,
  `pds_noFalseNegatives`: zero false negatives and monotonicity of `PDS`.
* `Papers.arxiv_2409_10813.ohbfCheck_ohbfInsert_self`, `ohbfCheck_insertFin_of_mem`,
  `ohbfCheck_insertFin_iff`: exact bit-level characterization of `OHBF` membership.
-/

public section

namespace Papers.arxiv_2409_10813

open Cslib Cslib.Crypto Cslib.BitString Cslib.Probability
open scoped NNReal

/-! ### Definition 1: One-time hash-based digital signature (`def:sgn`, `main.tex:244-252`) -/

/-- Definition 1 (`def:sgn`, `main.tex:244-252`): a one-time hash-based digital signature scheme
consists of key generation, signing, and verification, represented directly by the canonical
`Cslib.Crypto.Signature.Scheme` carrier. -/
public abbrev OneTimeHashSignature (PK SK M Sig : Type) :=
  Cslib.Crypto.Signature.Scheme PK SK M Sig

/-- Definition 6 (`def:onetimeeucma`, `main.tex:335-346`): the one-time existential unforgeability
under chosen-message attack (`OEU-CMA`) experiment, allowing at most one signing oracle query. -/
public abbrev oeuCmaExperiment {PK SK M Sig : Type} [Inhabited Sig] [DecidableEq M]
    (S : OneTimeHashSignature PK SK M Sig) (A : Signature.Forger PK M Sig) : Experiment :=
  S.oneTimeEufCmaExperiment A

/-- Evaluation law of `oeuCmaExperiment` expanding key generation, one-time signing oracle
execution, verification, and freshness checking. -/
theorem eval_oeuCmaExperiment {PK SK M Sig : Type} [Inhabited Sig] [DecidableEq M]
    (S : OneTimeHashSignature PK SK M Sig) (A : Signature.Forger PK M Sig) :
    ProbComp.eval (oeuCmaExperiment S A) =
      (ProbComp.eval S.keyGen).bind fun ⟨pk, sk⟩ =>
        (ProbComp.eval ((A pk).runLogWith ((Signer.ofSign S.sign).oneTime sk))).map
          fun ⟨⟨m, σ⟩, log⟩ => S.verify pk m σ && freshMessage m σ log :=
  eval_forgeExperiment_eq S.keyGen (Signer.ofSign S.sign).oneTime (fun pk _ => S.verify pk)
    freshMessage A

/-! ### Bit-level truncation and chunk splitting (`main.tex:262, 380-382, 395-397`) -/

/-- Truncate a bit-string digest to `k * logT` bits, split into `k` substrings of length `logT`,
and interpret each substring as an integer in `Fin (2 ^ logT)` (Algorithm 1 Steps 3–5,
`main.tex:380-382`, and Definition 2, `main.tex:262`). -/
def truncSplit (k logT : ℕ) (digest : List Bool) : Fin k → Fin (2 ^ logT) :=
  fun j =>
    let chunk := Cslib.BitString.listRow logT j.val (digest.take (k * logT))
    ⟨Cslib.BitString.binaryValue chunk, by
      have hlt := Cslib.BitString.binaryValue_lt_two_pow chunk
      simpa only [chunk, Cslib.BitString.length_listRow] using hlt⟩

/-- `truncSplit` depends only on the first `k * logT` bits of the digest. -/
theorem truncSplit_take (k logT : ℕ) (digest : List Bool) :
    truncSplit k logT (digest.take (k * logT)) = truncSplit k logT digest := by
  funext j
  simp only [truncSplit, List.take_take, Nat.min_self]

/-! ### Definition 2: HORS (`def:hors`, `main.tex:257-266`) -/

/-- System parameters `I_HORS = (t, k, l)` for `HORS` (Definition 2, `main.tex:260`). -/
@[ext]
structure HorsParams where
  /-- Number of secret key elements `t`. -/
  t : ℕ
  /-- Number of elements revealed per signature `k`. -/
  k : ℕ
  /-- Bit length `l` of each secret key string. -/
  l : ℕ
  /-- At least one secret key element exists. -/
  ht : 0 < t
  /-- At least one element is selected per signature. -/
  hk : 0 < k

/-- Private key type `{s_i}_{i=1}^t` of `HORS`: `t` strings of `l` bits each. -/
public abbrev HorsSecretKey (P : HorsParams) : Type :=
  Fin P.t → Cslib.BitString P.l

/-- Public key type `{v_i}_{i=1}^t` of `HORS`: `t` one-way function images. -/
public abbrev HorsPublicKey (P : HorsParams) (Digest : Type) : Type :=
  Fin P.t → Digest

/-- Signature type `{s_{i_j}}_{j=1}^k` of `HORS`: `k` strings of `l` bits each. -/
public abbrev HorsSig (P : HorsParams) : Type :=
  Fin P.k → Cslib.BitString P.l

/-- `HORS.Kg` (Definition 2, `main.tex:260`): sample `t` uniform `l`-bit strings `s_i` and set
`v_i = f(s_i)` for all `i`. -/
noncomputable def horsKeyGen (P : HorsParams) {Digest : Type}
    (f : Cslib.BitString P.l → Digest) :
    ProbComp (HorsPublicKey P Digest × HorsSecretKey P) := do
  let sk ← ProbComp.uniform (HorsSecretKey P)
  return (fun i => f (sk i), sk)

/-- `HORS.Sig` (Definition 2, `main.tex:262`): compute index tuple `i_1, ..., i_k` from `H(m)` and
output `{s_{i_j}}_{j=1}^k`. -/
def horsSign (P : HorsParams) {M : Type} (idxMap : M → Fin P.k → Fin P.t)
    (sk : HorsSecretKey P) (m : M) : HorsSig P :=
  fun j => sk (idxMap m j)

/-- `HORS.Ver` (Definition 2, `main.tex:264`): accept iff `v_{i_j} = f(σ_j)` for all `j`. -/
def horsVerify (P : HorsParams) {M Digest : Type} [DecidableEq Digest]
    (f : Cslib.BitString P.l → Digest) (idxMap : M → Fin P.k → Fin P.t)
    (pk : HorsPublicKey P Digest) (m : M) (σ : HorsSig P) : Bool :=
  decide (∀ j : Fin P.k, pk (idxMap m j) = f (σ j))

/-- The `HORS` signature scheme packaged as a `OneTimeHashSignature` (Definition 2,
`main.tex:257-266`). -/
noncomputable def horsScheme (P : HorsParams) {M Digest : Type} [DecidableEq Digest]
    (f : Cslib.BitString P.l → Digest) (idxMap : M → Fin P.k → Fin P.t) :
    OneTimeHashSignature (HorsPublicKey P Digest) (HorsSecretKey P) M (HorsSig P) where
  keyGen := horsKeyGen P f
  sign sk m := pure (horsSign P idxMap sk m)
  verify := horsVerify P f idxMap

/-- `HORS` completeness: every honest signature produced by `horsSign` under a supported key pair
from `horsKeyGen` is accepted by `horsVerify`. -/
theorem horsScheme_correct (P : HorsParams) {M Digest : Type} [DecidableEq Digest]
    (f : Cslib.BitString P.l → Digest) (idxMap : M → Fin P.k → Fin P.t) :
    (horsScheme P f idxMap).Correct := by
  intro keys hkeys m σ hσ
  simp only [horsScheme, horsKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys hσ
  obtain ⟨sk, -, rfl⟩ := hkeys
  subst hσ
  simp only [horsScheme, horsVerify, horsSign, decide_eq_true_eq, implies_true]

/-! ### Definition 3: Probabilistic Data Structure (`def:pds`, `main.tex:270-279`) -/

/-- Definition 3 (`def:pds`, `main.tex:270-279`): a Probabilistic Data Structure (`PDS`) for a
universe `U` with an `n`-bit vector and `k` index functions `f(h⃗, u)`. -/
@[ext]
structure Pds (U : Type*) where
  /-- Length `n` of the bit vector `bv`. -/
  n : ℕ
  /-- Number `k` of index positions per element. -/
  k : ℕ
  /-- Index map `u ↦ {i_j}_{j=1}^k` produced by the sampled hash functions `h⃗`. -/
  indices : U → Fin k → Fin n

/-- `PDS.Init` (`main.tex:273`): the all-zero `n`-bit vector. -/
def pdsInit {U : Type*} (D : Pds U) : Fin D.n → Bool :=
  Function.const (Fin D.n) false

/-- `PDS.Insert` (`main.tex:275`): set bit `i_j` to `true` for every `j : Fin D.k`. -/
def pdsInsert {U : Type*} (D : Pds U) (bv : Fin D.n → Bool) (u : U) : Fin D.n → Bool :=
  fun idx => bv idx || decide (∃ j : Fin D.k, D.indices u j = idx)

/-- Insert a finite list of elements into a `PDS` bit vector. -/
def pdsInsertAll {U : Type*} (D : Pds U) (S : List U) : Fin D.n → Bool :=
  S.foldl (pdsInsert D) (pdsInit D)

/-- `PDS.Check` (`main.tex:277`): return `true` iff every bit `bv[i_j]` is set. -/
def pdsCheck {U : Type*} (D : Pds U) (bv : Fin D.n → Bool) (u : U) : Bool :=
  decide (∀ j : Fin D.k, bv (D.indices u j) = true)

/-- Pointwise monotonicity of `pdsInsert` on the bit vector. -/
theorem pdsInsert_mono {U : Type*} (D : Pds U) (bv : Fin D.n → Bool) (u : U) (idx : Fin D.n)
    (h : bv idx = true) : pdsInsert D bv u idx = true := by
  simp only [pdsInsert, h, Bool.true_or]

/-- `pdsCheck` is monotone with respect to pointwise bit-vector implication. -/
theorem pdsCheck_mono {U : Type*} (D : Pds U) {bv₁ bv₂ : Fin D.n → Bool}
    (hle : ∀ idx, bv₁ idx = true → bv₂ idx = true) (u : U)
    (h : pdsCheck D bv₁ u = true) : pdsCheck D bv₂ u = true := by
  simp only [pdsCheck, decide_eq_true_eq] at h ⊢
  exact fun j => hle _ (h j)

/-- Zero false negatives for a single `PDS` insertion (`main.tex:275-277`). -/
theorem pdsCheck_pdsInsert_self {U : Type*} (D : Pds U) (bv : Fin D.n → Bool) (u : U) :
    pdsCheck D (pdsInsert D bv u) u = true := by
  simp only [pdsCheck, pdsInsert, decide_eq_true_eq, Bool.or_eq_true]
  exact fun j => Or.inr ⟨j, rfl⟩

/-- `pdsInsert` is commutative. -/
theorem pdsInsert_comm {U : Type*} (D : Pds U) (bv : Fin D.n → Bool) (u v : U) :
    pdsInsert D (pdsInsert D bv u) v = pdsInsert D (pdsInsert D bv v) u := by
  funext idx
  simp only [pdsInsert]
  cases bv idx <;> cases decide (∃ j, D.indices u j = idx) <;>
    cases decide (∃ j, D.indices v j = idx) <;> rfl

/-- `pdsInsert` is idempotent. -/
theorem pdsInsert_idem {U : Type*} (D : Pds U) (bv : Fin D.n → Bool) (u : U) :
    pdsInsert D (pdsInsert D bv u) u = pdsInsert D bv u := by
  funext idx
  simp only [pdsInsert]
  cases bv idx <;> cases decide (∃ j, D.indices u j = idx) <;> rfl

private theorem pdsInsert_foldl_mono {U : Type*} (D : Pds U) (S : List U) (bv : Fin D.n → Bool)
    (idx : Fin D.n) (h : bv idx = true) : S.foldl (pdsInsert D) bv idx = true := by
  induction S generalizing bv with
  | nil => exact h
  | cons x xs ih => exact ih (pdsInsert D bv x) (pdsInsert_mono D bv x idx h)

/-- Zero false negatives for batch `PDS` insertion (`pdsInsertAll`). -/
theorem pdsCheck_pdsInsertAll_of_mem {U : Type*} (D : Pds U) (S : List U) {u : U}
    (hu : u ∈ S) : pdsCheck D (pdsInsertAll D S) u = true := by
  suffices ∀ bv : Fin D.n → Bool, pdsCheck D (S.foldl (pdsInsert D) bv) u = true from
    this (pdsInit D)
  induction S with
  | nil => cases hu
  | cons x xs ih =>
    intro bv
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hu with rfl | hxs
    · exact pdsCheck_mono D (fun idx h => pdsInsert_foldl_mono D xs _ idx h) u
        (pdsCheck_pdsInsert_self D bv u)
    · exact ih hxs (pdsInsert D bv x)

/-- Execution transcript of a deterministic `PDS` over `Fin U` on insert/query operations
(matching `Cslib.DataStructure.ApproximateMembership`). -/
def pdsRunTranscript {U : ℕ} (D : Pds (Fin U)) :
    (Fin D.n → Bool) → List (Cslib.DataStructure.ApproximateMembership.Op U) →
      List (Cslib.DataStructure.ApproximateMembership.Label U)
  | _, [] => []
  | bv, .insert u :: rest =>
      ⟨.insert u, PUnit.unit⟩ :: pdsRunTranscript D (pdsInsert D bv u) rest
  | bv, .delete u :: rest =>
      ⟨.delete u, PUnit.unit⟩ :: pdsRunTranscript D bv rest
  | bv, .query u :: rest =>
      ⟨.query u, pdsCheck D bv u⟩ :: pdsRunTranscript D bv rest

private theorem pdsRunTranscript_noFalseNegatives_aux {U : ℕ} (D : Pds (Fin U))
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U))
    (S : Finset (Fin U)) (bv : Fin D.n → Bool)
    (hinv : ∀ x ∈ S, pdsCheck D bv x = true)
    (idx : ℕ) (hidx : idx < ops.length) (u : Fin U)
    (hop : ops[idx]? = some (.query u))
    (hmem : u ∈ Cslib.DataStructure.ApproximateMembership.activeSetFrom S (ops.take idx)) :
    (pdsRunTranscript D bv ops)[idx]? = some ⟨.query u, true⟩ := by
  induction ops generalizing S bv idx with
  | nil => simp at hidx
  | cons o rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
      subst hop
      simp only [List.take_zero, Cslib.DataStructure.ApproximateMembership.activeSetFrom_nil]
        at hmem
      simp only [pdsRunTranscript, List.getElem?_cons_zero, hinv u hmem]
    | succ m =>
      simp only [List.getElem?_cons_succ] at hop
      simp only [List.take_succ_cons, Cslib.DataStructure.ApproximateMembership.activeSetFrom_cons]
        at hmem
      have hm : m < rest.length := by simpa using hidx
      cases o with
      | insert v =>
        simp only [pdsRunTranscript, List.getElem?_cons_succ]
        refine ih (insert v S) (pdsInsert D bv v) ?_ m hm hop hmem
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact pdsCheck_pdsInsert_self D bv x
        · exact pdsCheck_mono D (pdsInsert_mono D bv v) x (hinv x hxS)
      | delete v =>
        simp only [pdsRunTranscript, List.getElem?_cons_succ]
        refine ih (S.erase v) bv ?_ m hm hop hmem
        intro x hx
        exact hinv x (Finset.mem_of_mem_erase hx)
      | query v =>
        simp only [pdsRunTranscript, List.getElem?_cons_succ]
        exact ih S bv hinv m hm hop hmem

/-- Every `PDS` satisfies the canonical `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives`
invariant on every operation sequence. -/
theorem pds_noFalseNegatives {U : ℕ} (D : Pds (Fin U))
    (ops : List (Cslib.DataStructure.ApproximateMembership.Op U)) :
    Cslib.DataStructure.ApproximateMembership.NoFalseNegatives ops
      (pdsRunTranscript D (pdsInit D) ops) := by
  intro idx hidx u hop hmem
  exact pdsRunTranscript_noFalseNegatives_aux D ops ∅ (pdsInit D)
    (fun _ hx => (Finset.notMem_empty _ hx).elim) idx hidx u hop hmem

/-! ### One-Hash Bloom Filter (`OHBF`, Section III, `main.tex:364-367, 403-407`) -/

/-- Parameters of a One-Hash Bloom Filter (`OHBF`): `p` partitions with positive, pairwise coprime
sizes `n_1, ..., n_p` (Algorithm 1 Step 2 and Section III, `main.tex:365, 406`). -/
@[ext]
structure OhbfParams where
  /-- Number of partitions `p`. -/
  p : ℕ
  /-- Size `n_j` (in bits) of the `j`-th partition. -/
  partSize : Fin p → ℕ
  /-- Every partition has positive length `n_j > 0`. -/
  partSize_pos : ∀ j : Fin p, 0 < partSize j
  /-- Partition sizes are pairwise coprime: `gcd(n_i, n_j) = 1` for `i ≠ j`. -/
  coprime : Pairwise (fun i j => Nat.Coprime (partSize i) (partSize j))

/-- Total bit length `∑_{j=1}^p n_j` of an `OHBF` (`main.tex:406, 582`). -/
def ohbfTotalBits (P : OhbfParams) : ℕ :=
  ∑ j : Fin P.p, P.partSize j

/-- Equation lemma for `ohbfTotalBits`. -/
theorem ohbfTotalBits_eq (P : OhbfParams) :
    ohbfTotalBits P = ∑ j : Fin P.p, P.partSize j := by rfl

/-- Partitioned bit-vector state `bv[.]` of an `OHBF` with partitions `P_1, ..., P_p` of sizes
`n_1, ..., n_p`. -/
public abbrev OhbfBitVec (P : OhbfParams) : Type :=
  ∀ j : Fin P.p, Fin (P.partSize j) → Bool

/-- Zeroed `OHBF` bit vector (`Algorithm 1 Step 2`, `main.tex:365`). -/
def ohbfInit (P : OhbfParams) : OhbfBitVec P :=
  fun _ _ => false

/-- Bitwise OR of two `OHBF` bit vectors. -/
def ohbfOr {P : OhbfParams} (bv₁ bv₂ : OhbfBitVec P) : OhbfBitVec P :=
  fun j idx => bv₁ j idx || bv₂ j idx

/-- Partition index `h(u) mod n_j` in the `j`-th partition (`main.tex:367, 399`). -/
def ohbfIndex (P : OhbfParams) {U : Type*} (h : U → ℕ) (u : U) (j : Fin P.p) :
    Fin (P.partSize j) :=
  ⟨h u % P.partSize j, Nat.mod_lt _ (P.partSize_pos j)⟩

/-- Insert a single element `u` into `bv` by setting bit `h(u) mod n_j` of every partition `j`
(`main.tex:367`). -/
def ohbfInsert {P : OhbfParams} {U : Type*} (h : U → ℕ) (bv : OhbfBitVec P) (u : U) :
    OhbfBitVec P :=
  fun j idx => bv j idx || decide (ohbfIndex P h u j = idx)

/-- Insert a family `f : Fin t → U` into a zeroed `OHBF` bit vector (`Algorithm 1 Step 4`,
`main.tex:367`). -/
def ohbfInsertFin (P : OhbfParams) {t : ℕ} {U : Type*} (h : U → ℕ) (f : Fin t → U) :
    OhbfBitVec P :=
  fun j idx => decide (∃ i : Fin t, ohbfIndex P h (f i) j = idx)

/-- Check whether every partition bit `h(u) mod n_j` is set in `bv` (`Algorithm 1 Step 7`,
`main.tex:399`). -/
def ohbfCheck {P : OhbfParams} {U : Type*} (h : U → ℕ) (bv : OhbfBitVec P) (u : U) : Bool :=
  decide (∀ j : Fin P.p, bv j (ohbfIndex P h u j) = true)

/-- Value of `ohbfIndex` modulo the `j`-th partition size. -/
theorem ohbfIndex_val (P : OhbfParams) {U : Type*} (h : U → ℕ) (u : U) (j : Fin P.p) :
    (ohbfIndex P h u j).val = h u % P.partSize j := by rfl

/-- Characterization of `ohbfCheck` in terms of partition bits. -/
theorem ohbfCheck_eq_true_iff {P : OhbfParams} {U : Type*} (h : U → ℕ) (bv : OhbfBitVec P)
    (u : U) :
    ohbfCheck h bv u = true ↔ ∀ j : Fin P.p, bv j (ohbfIndex P h u j) = true := by
  exact decide_eq_true_iff

/-- `ohbfCheck` depends on `h` only through its residues modulo each partition size. -/
theorem ohbfCheck_congr_mod {P : OhbfParams} {U : Type*} {h₁ h₂ : U → ℕ}
    (hmod : ∀ u (j : Fin P.p), h₁ u % P.partSize j = h₂ u % P.partSize j)
    (bv : OhbfBitVec P) (u : U) :
    ohbfCheck h₁ bv u = ohbfCheck h₂ bv u := by
  simp only [ohbfCheck, ohbfIndex]
  congr 1
  exact propext (forall_congr' fun j => by simp only [hmod u j])

/-- `ohbfCheck` agrees on two inputs (possibly of different types) whose hash residues match modulo
every partition size. -/
theorem ohbfCheck_congr_at {P : OhbfParams} {U V : Type*} {h₁ : U → ℕ} {h₂ : V → ℕ}
    (bv : OhbfBitVec P) (u : U) (v : V)
    (hmod : ∀ j : Fin P.p, h₁ u % P.partSize j = h₂ v % P.partSize j) :
    ohbfCheck h₁ bv u = ohbfCheck h₂ bv v := by
  simp only [ohbfCheck, ohbfIndex]
  congr 1
  exact propext (forall_congr' fun j => by simp only [hmod j])

/-- Bit-level characterization of `ohbfInsertFin`. -/
theorem ohbfInsertFin_apply (P : OhbfParams) {t : ℕ} {U : Type*} (h : U → ℕ)
    (f : Fin t → U) (j : Fin P.p) (idx : Fin (P.partSize j)) :
    ohbfInsertFin P h f j idx = decide (∃ i : Fin t, h (f i) % P.partSize j = idx.val) := by
  simp only [ohbfInsertFin, ohbfIndex, Fin.ext_iff]

/-- `ohbfInsertFin` depends on `h` only through its residues modulo each partition size. -/
theorem ohbfInsertFin_congr_mod (P : OhbfParams) {t : ℕ} {U : Type*} {h₁ h₂ : U → ℕ}
    (hmod : ∀ u (j : Fin P.p), h₁ u % P.partSize j = h₂ u % P.partSize j) (f : Fin t → U) :
    ohbfInsertFin P h₁ f = ohbfInsertFin P h₂ f := by
  funext j idx
  simp only [ohbfInsertFin, ohbfIndex]
  congr 1
  exact propext (exists_congr fun i => by simp only [hmod (f i) j])

/-- `ohbfOr` is commutative. -/
theorem ohbfOr_comm {P : OhbfParams} (bv₁ bv₂ : OhbfBitVec P) :
    ohbfOr bv₁ bv₂ = ohbfOr bv₂ bv₁ := by
  funext j idx
  simp only [ohbfOr, Bool.or_comm]

/-- `ohbfOr` is associative. -/
theorem ohbfOr_assoc {P : OhbfParams} (bv₁ bv₂ bv₃ : OhbfBitVec P) :
    ohbfOr (ohbfOr bv₁ bv₂) bv₃ = ohbfOr bv₁ (ohbfOr bv₂ bv₃) := by
  funext j idx
  simp only [ohbfOr, Bool.or_assoc]

/-- Inserting an element equals OR-ing with the singleton bit vector. -/
theorem ohbfInsert_eq_or {P : OhbfParams} {U : Type*} (h : U → ℕ) (bv : OhbfBitVec P) (u : U) :
    ohbfInsert h bv u = ohbfOr bv (ohbfInsert h (ohbfInit P) u) := by
  funext j idx
  simp only [ohbfInsert, ohbfOr, ohbfInit, Bool.false_or]

/-- `ohbfInsert` is commutative. -/
theorem ohbfInsert_comm {P : OhbfParams} {U : Type*} (h : U → ℕ) (bv : OhbfBitVec P) (u v : U) :
    ohbfInsert h (ohbfInsert h bv u) v = ohbfInsert h (ohbfInsert h bv v) u := by
  funext j idx
  simp only [ohbfInsert]
  cases bv j idx <;> cases decide (ohbfIndex P h u j = idx) <;>
    cases decide (ohbfIndex P h v j = idx) <;> rfl

/-- `ohbfInsert` is idempotent. -/
theorem ohbfInsert_idem {P : OhbfParams} {U : Type*} (h : U → ℕ) (bv : OhbfBitVec P) (u : U) :
    ohbfInsert h (ohbfInsert h bv u) u = ohbfInsert h bv u := by
  funext j idx
  simp only [ohbfInsert]
  cases bv j idx <;> cases decide (ohbfIndex P h u j = idx) <;> rfl

/-- Zero false negatives for single `OHBF` insertion. -/
theorem ohbfCheck_ohbfInsert_self {P : OhbfParams} {U : Type*} (h : U → ℕ) (bv : OhbfBitVec P)
    (u : U) : ohbfCheck h (ohbfInsert h bv u) u = true := by
  simp only [ohbfCheck, ohbfInsert, decide_eq_true_eq, Bool.or_eq_true]
  exact fun _ => Or.inr trivial

/-- `ohbfCheck` is monotone with respect to pointwise bit-vector implication. -/
theorem ohbfCheck_mono {P : OhbfParams} {U : Type*} (h : U → ℕ) {bv₁ bv₂ : OhbfBitVec P}
    (hle : ∀ j idx, bv₁ j idx = true → bv₂ j idx = true) (u : U)
    (hcheck : ohbfCheck h bv₁ u = true) : ohbfCheck h bv₂ u = true := by
  simp only [ohbfCheck, decide_eq_true_eq] at hcheck ⊢
  exact fun j => hle j _ (hcheck j)

/-- Exact characterization of `ohbfCheck` on an `ohbfInsertFin` bit vector. -/
theorem ohbfCheck_insertFin_iff (P : OhbfParams) {t : ℕ} {U : Type*} (h : U → ℕ)
    (f : Fin t → U) (u : U) :
    ohbfCheck h (ohbfInsertFin P h f) u = true ↔
      ∀ j : Fin P.p, ∃ i : Fin t, h (f i) % P.partSize j = h u % P.partSize j := by
  simp only [ohbfCheck, ohbfInsertFin, ohbfIndex, decide_eq_true_eq, Fin.mk.injEq]

/-- Zero false negatives for `ohbfInsertFin`: every inserted `f i` passes `ohbfCheck`. -/
theorem ohbfCheck_insertFin_of_mem (P : OhbfParams) {t : ℕ} {U : Type*} (h : U → ℕ)
    (f : Fin t → U) (i : Fin t) :
    ohbfCheck h (ohbfInsertFin P h f) (f i) = true :=
  (ohbfCheck_insertFin_iff P h f (f i)).2 fun _ => ⟨i, rfl⟩

/-- `ohbfInsertFin` equals folding `ohbfInsert` over `List.finRange t`. -/
theorem ohbfInsertFin_eq_foldl (P : OhbfParams) {t : ℕ} {U : Type*} (h : U → ℕ) (f : Fin t → U) :
    ohbfInsertFin P h f =
      (List.finRange t).foldl (fun bv i => ohbfInsert h bv (f i)) (ohbfInit P) := by
  have hfold : ∀ (L : List (Fin t)) (bv : OhbfBitVec P) (j : Fin P.p) (idx : Fin (P.partSize j)),
      L.foldl (fun acc i => ohbfInsert h acc (f i)) bv j idx =
        (bv j idx || decide (∃ i ∈ L, ohbfIndex P h (f i) j = idx)) := by
    intro L
    induction L with
    | nil =>
      intro bv j idx
      simp
    | cons a as ih =>
      intro bv j idx
      rw [List.foldl_cons, ih]
      simp only [ohbfInsert, List.mem_cons, exists_eq_or_imp]
      by_cases hbv : bv j idx = true
      · simp [hbv]
      · simp only [Bool.not_eq_true] at hbv
        by_cases ha : ohbfIndex P h (f a) j = idx
        · simp [hbv, ha]
        · simp [hbv, ha]
  funext j idx
  rw [hfold, ohbfInsertFin, ohbfInit, Bool.false_or]
  simp only [List.mem_finRange, true_and]

/-! ### Algorithm 1: `TVPD-HORS` (`alg:bfhors`, `main.tex:355-401`) -/

/-- Time-validity configuration `(highSecurity, T_0, T_Δ)` for `TVPD-HORS`
(Algorithm 1, `main.tex:364, 368, 378, 393`). -/
@[ext]
structure TimeValidConfig where
  /-- Whether high-security mode is active (disabling time-window checks). -/
  highSecurity : Bool
  /-- Epoch start time `T_0`. -/
  t0 : ℕ
  /-- Time-validity window width `T_Δ`. -/
  tDelta : ℕ

/-- Whether time `now` passes the `TVPD-HORS` time-validity check: high-security mode always
passes, and time-valid mode requires `now ∈ [T_0, T_0 + T_Δ]` (`main.tex:378, 393`). -/
def timeValid (cfg : TimeValidConfig) (now : ℕ) : Bool :=
  cfg.highSecurity || decide (cfg.t0 ≤ now ∧ now ≤ cfg.t0 + cfg.tDelta)

/-- Characterization of `timeValid`. -/
theorem timeValid_eq_true_iff (cfg : TimeValidConfig) (now : ℕ) :
    timeValid cfg now = true ↔
      cfg.highSecurity = true ∨ (cfg.t0 ≤ now ∧ now ≤ cfg.t0 + cfg.tDelta) := by
  simp only [timeValid, Bool.or_eq_true, decide_eq_true_eq]

/-- High-security mode always passes `timeValid`. -/
theorem timeValid_of_highSecurity {cfg : TimeValidConfig} (h : cfg.highSecurity = true)
    (now : ℕ) : timeValid cfg now = true := by
  simp only [timeValid, h, Bool.true_or]

/-- Time-valid mode rejects timestamps outside `[T_0, T_0 + T_Δ]` (`main.tex:393`). -/
theorem timeValid_eq_false_of_expired {cfg : TimeValidConfig} (h : cfg.highSecurity = false)
    {now : ℕ} (hout : ¬ (cfg.t0 ≤ now ∧ now ≤ cfg.t0 + cfg.tDelta)) :
    timeValid cfg now = false := by
  simp only [timeValid, h, Bool.false_or, decide_eq_false_iff_not]
  exact hout

/-- System-wide parameters `I_{TVPD-HORS} = (I_HORS, n, p, T_Δ)` of `TVPD-HORS`
(Algorithm 1 Step 1, `main.tex:364-368, 406`). -/
@[ext]
structure TvpdHorsParams where
  /-- Underlying `HORS` parameters `(t, k, l)`. -/
  hors : HorsParams
  /-- At least `k` slots exist (`k ≤ t`), needed for `k` pairwise-distinct indices. -/
  hk_le_t : hors.k ≤ hors.t
  /-- Underlying `OHBF` partition parameters. -/
  ohbf : OhbfParams
  /-- Minimum target bit-vector size `n` with `∑ n_i ≥ n` (`main.tex:406`). -/
  nMin : ℕ
  /-- Partition sizes cover at least `n` bits (`main.tex:406`). -/
  hnMin : nMin ≤ ohbfTotalBits ohbf
  /-- Time-validity configuration `(highSecurity, T_0, T_Δ)`. -/
  timeCfg : TimeValidConfig

/-- Private key `{s_i}_{i=1}^t` of `TVPD-HORS` (`main.tex:366, 369`). -/
public abbrev TvpdHorsSecretKey (P : TvpdHorsParams) : Type :=
  HorsSecretKey P.hors

/-- Public key `bv[.]` of `TVPD-HORS` (`main.tex:369`). -/
public abbrev TvpdHorsPublicKey (P : TvpdHorsParams) : Type :=
  OhbfBitVec P.ohbf

/-- Concrete signature `σ = ({s_{i_j}}_{j=1}^k, Ctr)` of `TVPD-HORS` (`main.tex:384, 392`). -/
@[ext]
structure TvpdHorsSig (P : TvpdHorsParams) where
  /-- Revealed secret elements `{s'_j}_{j=1}^k`. -/
  elems : Fin P.hors.k → Cslib.BitString P.hors.l
  /-- Weak-message mitigation counter `Ctr`. -/
  ctr : ℕ

/-- The index set `{i_1, ..., i_k} ⊆ Fin t` extracted from `idxMap (m, ctr)`. -/
def hashIndexSet {M : Type} {k t : ℕ} (idxMap : M × ℕ → Fin k → Fin t) (m : M) (ctr : ℕ) :
    Finset (Fin t) :=
  Finset.univ.image (idxMap (m, ctr))

/-- Equation lemma for `hashIndexSet`. -/
theorem hashIndexSet_eq_image {M : Type} {k t : ℕ} (idxMap : M × ℕ → Fin k → Fin t)
    (m : M) (ctr : ℕ) :
    hashIndexSet idxMap m ctr = Finset.univ.image (idxMap (m, ctr)) := by rfl

/-- Membership characterization for `hashIndexSet`. -/
theorem mem_hashIndexSet_iff {M : Type} {k t : ℕ} (idxMap : M × ℕ → Fin k → Fin t)
    (m : M) (ctr : ℕ) (i : Fin t) :
    i ∈ hashIndexSet idxMap m ctr ↔ ∃ j : Fin k, idxMap (m, ctr) j = i := by
  simp only [hashIndexSet, Finset.mem_image, Finset.mem_univ, true_and]

/-- Whether the `k` indices `idxMap (m, ctr)` are pairwise distinct (weak-message check,
Algorithm 1 Step 6 of `Sig` and Step 6 of `Ver`, `main.tex:383, 398`). -/
def hasDistinctIndices {M : Type} {k t : ℕ} (idxMap : M × ℕ → Fin k → Fin t) (m : M)
    (ctr : ℕ) : Bool :=
  decide (Function.Injective (idxMap (m, ctr)))

/-- `hasDistinctIndices` holds iff the index tuple is injective. -/
theorem hasDistinctIndices_eq_true_iff {M : Type} {k t : ℕ} (idxMap : M × ℕ → Fin k → Fin t)
    (m : M) (ctr : ℕ) :
    hasDistinctIndices idxMap m ctr = true ↔ Function.Injective (idxMap (m, ctr)) := by
  exact decide_eq_true_iff

/-- `TVPD-HORS.Kg` (Algorithm 1, `main.tex:362-370`): sample `t` uniform `l`-bit strings `s_i` and
insert `(s_i, i)` into the zeroed `OHBF` via `h`. -/
noncomputable def tvpdHorsKeyGen (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) :
    ProbComp (TvpdHorsPublicKey P × TvpdHorsSecretKey P) := do
  let sk ← ProbComp.uniform (TvpdHorsSecretKey P)
  return (ohbfInsertFin P.ohbf h (fun i => (sk i, i)), sk)

/-- Law of `tvpdHorsKeyGen`: uniform secret key paired with its `OHBF` bit vector. -/
theorem eval_tvpdHorsKeyGen (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) :
    ProbComp.eval (tvpdHorsKeyGen P h) =
      (PMF.uniformOfFintype (TvpdHorsSecretKey P)).map
        (fun sk => (ohbfInsertFin P.ohbf h (fun i => (sk i, i)), sk)) := by
  simp only [tvpdHorsKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rfl

/-- Characterization of the support of `tvpdHorsKeyGen`. -/
theorem mem_support_tvpdHorsKeyGen_iff (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (keys : TvpdHorsPublicKey P × TvpdHorsSecretKey P) :
    keys ∈ (ProbComp.eval (tvpdHorsKeyGen P h)).support ↔
      keys.1 = ohbfInsertFin P.ohbf h (fun i => (keys.2 i, i)) := by
  rw [eval_tvpdHorsKeyGen, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨sk, -, hsk⟩
    have h1 := congrArg Prod.fst hsk
    have h2 := congrArg Prod.snd hsk
    dsimp only at h1 h2
    rw [← h1, ← h2]
  · intro hpk
    refine ⟨keys.2, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact Prod.ext hpk.symm rfl

/-- Smallest counter `Ctr` yielding `k` pairwise-distinct indices for `m`, or `none` if no such
counter exists (Algorithm 1 Steps 2–6 of `TVPD-HORS.Sig`, `main.tex:378-384`). -/
noncomputable def tvpdHorsFindCtr {M : Type} {k t : ℕ}
    (idxMap : M × ℕ → Fin k → Fin t) (m : M) : Option ℕ :=
  @dite _ (∃ ctr : ℕ, Function.Injective (idxMap (m, ctr))) (Classical.dec _)
    (fun hex => some (Nat.find hex))
    (fun _ => none)

/-- If `tvpdHorsFindCtr` returns `some ctr`, then `idxMap (m, ctr)` is injective. -/
theorem injective_of_tvpdHorsFindCtr_eq_some {M : Type} {k t : ℕ}
    {idxMap : M × ℕ → Fin k → Fin t} {m : M} {ctr : ℕ}
    (hfind : tvpdHorsFindCtr idxMap m = some ctr) :
    Function.Injective (idxMap (m, ctr)) := by
  simp only [tvpdHorsFindCtr] at hfind
  split_ifs at hfind with hex
  · injection hfind with hctr
    subst hctr
    exact Nat.find_spec hex

/-- If there exists a counter with pairwise-distinct indices for `m`, then `tvpdHorsFindCtr` finds
the smallest such counter. -/
theorem tvpdHorsFindCtr_eq_some_of_exists {M : Type} {k t : ℕ}
    {idxMap : M × ℕ → Fin k → Fin t} {m : M}
    (hex : ∃ ctr : ℕ, Function.Injective (idxMap (m, ctr))) :
    ∃ ctr : ℕ, tvpdHorsFindCtr idxMap m = some ctr ∧ Function.Injective (idxMap (m, ctr)) := by
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  simp only [tvpdHorsFindCtr]
  split_ifs
  rfl

/-- If `idxMap (m, 0)` is already injective, then `tvpdHorsFindCtr` returns `some 0`. -/
theorem tvpdHorsFindCtr_eq_some_zero {M : Type} {k t : ℕ}
    {idxMap : M × ℕ → Fin k → Fin t} {m : M}
    (h0 : Function.Injective (idxMap (m, 0))) :
    tvpdHorsFindCtr idxMap m = some 0 := by
  have hex : ∃ ctr : ℕ, Function.Injective (idxMap (m, ctr)) := ⟨0, h0⟩
  have hfind : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)
  simp only [tvpdHorsFindCtr]
  split_ifs
  exact congrArg some hfind

/-- `TVPD-HORS.Sig` (Algorithm 1, `main.tex:375-385`): check time validity `tSign`, find the
smallest counter `Ctr` giving `k` pairwise-distinct indices, and return `({s_{i_j}}_{j=1}^k, Ctr)`
(or `none` if time-expired or no distinct-index counter exists). -/
noncomputable def tvpdHorsSign (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (sk : TvpdHorsSecretKey P) (m : M) : Option (TvpdHorsSig P) :=
  if timeValid P.timeCfg tSign then
    match tvpdHorsFindCtr idxMap m with
    | some ctr => some ⟨fun j => sk (idxMap (m, ctr) j), ctr⟩
    | none => none
  else
    none

/-- `TVPD-HORS.Ver` on a concrete signature `σ = ({s'_j}, Ctr)` (Algorithm 1,
`main.tex:390-400`): check time validity `tVer`, check pairwise distinctness of `{i_j}`, and check
`OHBF.Check(pk, (s'_j, i_j)) = true` for every `j`. -/
def tvpdHorsVerifySig (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tVer : ℕ)
    (pk : TvpdHorsPublicKey P) (m : M) (σ : TvpdHorsSig P) : Bool :=
  timeValid P.timeCfg tVer &&
    hasDistinctIndices idxMap m σ.ctr &&
    decide (∀ j : Fin P.hors.k, ohbfCheck h pk (σ.elems j, idxMap (m, σ.ctr) j) = true)

/-- Characterization of `tvpdHorsVerifySig` acceptance. -/
theorem tvpdHorsVerifySig_eq_true_iff (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tVer : ℕ)
    (pk : TvpdHorsPublicKey P) (m : M) (σ : TvpdHorsSig P) :
    tvpdHorsVerifySig P h idxMap tVer pk m σ = true ↔
      timeValid P.timeCfg tVer = true ∧
        Function.Injective (idxMap (m, σ.ctr)) ∧
        ∀ j : Fin P.hors.k, ohbfCheck h pk (σ.elems j, idxMap (m, σ.ctr) j) = true := by
  simp only [tvpdHorsVerifySig, Bool.and_eq_true, hasDistinctIndices_eq_true_iff,
    decide_eq_true_eq, and_assoc]

/-- `TVPD-HORS.Ver` lifted to `Option (TvpdHorsSig P)` (rejecting `none`). -/
def tvpdHorsVerify (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tVer : ℕ)
    (pk : TvpdHorsPublicKey P) (m : M) : Option (TvpdHorsSig P) → Bool
  | none => false
  | some σ => tvpdHorsVerifySig P h idxMap tVer pk m σ

/-- `tvpdHorsVerify` rejects `none`. -/
@[simp] theorem tvpdHorsVerify_none (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tVer : ℕ)
    (pk : TvpdHorsPublicKey P) (m : M) :
    tvpdHorsVerify P h idxMap tVer pk m none = false := by rfl

/-- `tvpdHorsVerify` delegates `some σ` to `tvpdHorsVerifySig`. -/
@[simp] theorem tvpdHorsVerify_some (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tVer : ℕ)
    (pk : TvpdHorsPublicKey P) (m : M) (σ : TvpdHorsSig P) :
    tvpdHorsVerify P h idxMap tVer pk m (some σ) =
      tvpdHorsVerifySig P h idxMap tVer pk m σ := by rfl

/-- The `TVPD-HORS` signature scheme packaged as a `OneTimeHashSignature`
(`Cslib.Crypto.Signature.Scheme`). -/
noncomputable def tvpdHorsScheme (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ) :
    OneTimeHashSignature (TvpdHorsPublicKey P) (TvpdHorsSecretKey P) M
      (Option (TvpdHorsSig P)) where
  keyGen := tvpdHorsKeyGen P h
  sign sk m := pure (tvpdHorsSign P idxMap tSign sk m)
  verify := tvpdHorsVerify P h idxMap tVer

/-- Key generator projection of `tvpdHorsScheme`. -/
@[simp] theorem tvpdHorsScheme_keyGen (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ) :
    (tvpdHorsScheme P h idxMap tSign tVer).keyGen = tvpdHorsKeyGen P h := by rfl

/-- Signing projection of `tvpdHorsScheme`. -/
@[simp] theorem tvpdHorsScheme_sign (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ)
    (sk : TvpdHorsSecretKey P) (m : M) :
    (tvpdHorsScheme P h idxMap tSign tVer).sign sk m =
      pure (tvpdHorsSign P idxMap tSign sk m) := by rfl

/-- Verification projection of `tvpdHorsScheme`. -/
@[simp] theorem tvpdHorsScheme_verify (P : TvpdHorsParams) {M : Type}
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ)
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign tVer : ℕ)
    (pk : TvpdHorsPublicKey P) (m : M) (σ : Option (TvpdHorsSig P)) :
    (tvpdHorsScheme P h idxMap tSign tVer).verify pk m σ =
      tvpdHorsVerify P h idxMap tVer pk m σ := by rfl

/-- Characterization of `tvpdHorsSign` returning `some σ`. -/
theorem tvpdHorsSign_eq_some_iff (P : TvpdHorsParams) {M : Type}
    (idxMap : M × ℕ → Fin P.hors.k → Fin P.hors.t) (tSign : ℕ)
    (sk : TvpdHorsSecretKey P) (m : M) (σ : TvpdHorsSig P) :
    tvpdHorsSign P idxMap tSign sk m = some σ ↔
      timeValid P.timeCfg tSign = true ∧
        tvpdHorsFindCtr idxMap m = some σ.ctr ∧
        σ.elems = fun j => sk (idxMap (m, σ.ctr) j) := by
  simp only [tvpdHorsSign]
  cases ht : timeValid P.timeCfg tSign
  · simp
  · cases hfind : tvpdHorsFindCtr idxMap m with
    | none => simp
    | some ctr =>
      simp only [↓reduceIte, Option.some.injEq, true_and]
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, he⟩
        exact TvpdHorsSig.ext he.symm rfl

/-- Bit-level specialization of `idxMap` from a hash function `H : M × ℕ → List Bool` via
`truncSplit` (Algorithm 1 Steps 2–5, `main.tex:379-382`), when `t = 2 ^ logT`. -/
def bitHashIdxMap {M : Type} (k logT : ℕ) (H : M × ℕ → List Bool) :
    M × ℕ → Fin k → Fin (2 ^ logT) :=
  fun x => truncSplit k logT (H x)

/-! ### Definition 4: `r`-Subset-Resilience and Second-Preimage Resistance (`main.tex:282-298`) -/

/-- Literal `r`-subset-resilience winning predicate from `main.tex:287` (without requiring
`M_{r+1} ∉ {M_1, ..., M_r}`). -/
def rsrWinLiteral {X : Type} {k t : ℕ} (r : ℕ) (idxMap : X → Fin k → Fin t)
    (inputs : Fin r → X) (target : X) : Bool :=
  decide (Finset.univ.image (idxMap target) ⊆
    Finset.univ.biUnion fun j : Fin r => Finset.univ.image (idxMap (inputs j)))

/-- Standard distinct-message `r`-subset-resilience (`RSR`) winning predicate (Reyzin–Reyzin;
Definition 4, `main.tex:282-289`, with the required distinctness `M_{r+1} ∉ {M_1, ..., M_r}`). -/
def rsrWin {X : Type} [DecidableEq X] {k t : ℕ} (r : ℕ) (idxMap : X → Fin k → Fin t)
    (inputs : Fin r → X) (target : X) : Bool :=
  decide ((∀ j : Fin r, target ≠ inputs j) ∧
    Finset.univ.image (idxMap target) ⊆
      Finset.univ.biUnion fun j : Fin r => Finset.univ.image (idxMap (inputs j)))

/-- Strict 1-subset-resilience winning predicate (`main.tex:658`): `x₁ ≠ x₂`, distinct index tuples
`idxMap x₂ ≠ idxMap x₁`, yet identical/contained index sets. -/
def strictRsrWin {X : Type} [DecidableEq X] {k t : ℕ} (idxMap : X → Fin k → Fin t)
    (x₁ x₂ : X) : Bool :=
  decide (x₂ ≠ x₁ ∧ idxMap x₂ ≠ idxMap x₁ ∧
    Finset.univ.image (idxMap x₂) ⊆ Finset.univ.image (idxMap x₁))

/-- Hash-tuple collision winning predicate (`main.tex:660`): distinct inputs `x₂ ≠ x₁` mapping to
the same truncated index tuple `idxMap x₂ = idxMap x₁`. -/
def collWin {X : Type} [DecidableEq X] {k t : ℕ} (idxMap : X → Fin k → Fin t)
    (x₁ x₂ : X) : Bool :=
  decide (x₂ ≠ x₁ ∧ idxMap x₂ = idxMap x₁)

/-- Literal `r`-subset-resilience experiment (without distinctness). -/
def rsrLiteralExperiment {X : Type} {k t : ℕ} (r : ℕ) (idxMap : X → Fin k → Fin t)
    (A : ProbComp ((Fin r → X) × X)) : Experiment := do
  let (inputs, target) ← A
  return rsrWinLiteral r idxMap inputs target

/-- Standard `r`-subset-resilience (`RSR`) experiment (Definition 4, `main.tex:286-289`, with
`target ≠ inputs j`). -/
def rsrExperiment {X : Type} [DecidableEq X] {k t : ℕ} (r : ℕ) (idxMap : X → Fin k → Fin t)
    (A : ProbComp ((Fin r → X) × X)) : Experiment := do
  let (inputs, target) ← A
  return rsrWin r idxMap inputs target

/-- Strict 1-subset-resilience experiment (`main.tex:658`). -/
def strictRsrExperiment {X : Type} [DecidableEq X] {k t : ℕ} (idxMap : X → Fin k → Fin t)
    (A : ProbComp (X × X)) : Experiment := do
  let (x₁, x₂) ← A
  return strictRsrWin idxMap x₁ x₂

/-- Truncated-hash collision experiment (`main.tex:660`). -/
def collExperiment {X : Type} [DecidableEq X] {k t : ℕ} (idxMap : X → Fin k → Fin t)
    (A : ProbComp (X × X)) : Experiment := do
  let (x₁, x₂) ← A
  return collWin idxMap x₁ x₂

/-- Second-preimage resistance (`SPR`) experiment (Definition 4, `main.tex:293-297`), directly
reusing `Cslib.Crypto.secondPreimageExperiment`. -/
public abbrev sprExperiment {X Digest : Type} [BEq X] [BEq Digest] (sample : ProbComp X)
    (H : X → Digest) (A : X → ProbComp X) : Experiment :=
  Cslib.Crypto.secondPreimageExperiment sample H A

/-- Evaluation law of `sprExperiment`. -/
theorem eval_sprExperiment {X Digest : Type} [BEq X] [BEq Digest] (sample : ProbComp X)
    (H : X → Digest) (A : X → ProbComp X) :
    ProbComp.eval (sprExperiment sample H A) =
      (ProbComp.eval sample).bind fun x =>
        (ProbComp.eval (A x)).bind fun x' =>
          PMF.pure (x' != x && H x' == H x) := by
  simp only [sprExperiment, Cslib.Crypto.secondPreimageExperiment, ProbComp.eval_bind,
    ProbComp.eval_pure]

/-! ### Definition 5: `OHBF` Collision Resistance & One-Wayness (`main.tex:302-321`) -/

/-- Non-adaptive `OHBF` adversary receiving the public bit vector `bv` and outputting a candidate
element `(s', i')` (Definition 5, `main.tex:307, 318`). -/
public abbrev OhbfAdversary (P : TvpdHorsParams) : Type :=
  TvpdHorsPublicKey P → ProbComp (Cslib.BitString P.hors.l × Fin P.hors.t)

/-- Definition 5 `CR` experiment for `OHBF` (`main.tex:306-309`): sample `t` random `l`-bit
strings `sk`, insert `{(sk i, i)}` into `bv`, run `A bv`, and accept iff `u = (s', i')` was NOT
inserted (`s' ≠ sk i'`) yet `ohbfCheck h bv u = true`. -/
noncomputable def ohbfCrExperiment (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) (A : OhbfAdversary P) : Experiment := do
  let (pk, sk) ← tvpdHorsKeyGen P h
  let (s', i') ← A pk
  return decide (s' ≠ sk i') && ohbfCheck h pk (s', i')

/-- Definition 5 `OW` experiment for `OHBF` (`main.tex:317-319`): sample `t` random `l`-bit
strings `sk`, insert `{(sk i, i)}` into `bv`, run `A bv`, and accept iff `u = (s', i')` WAS
inserted (`s' = sk i'`) and `ohbfCheck h bv u = true`. -/
noncomputable def ohbfOwExperiment (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) (A : OhbfAdversary P) : Experiment := do
  let (pk, sk) ← tvpdHorsKeyGen P h
  let (s', i') ← A pk
  return decide (s' = sk i') && ohbfCheck h pk (s', i')

/-- A 1-reveal `OHBF` adversary receives `pk = bv`, may query a one-time reveal oracle with a
subset of `k` indices `Fin k → Fin t` to receive the corresponding secret elements
`Fin k → BitString l`, and outputs an unrevealed candidate `(s', i')`. -/
public abbrev OhbfRevealAdversary (P : TvpdHorsParams) : Type :=
  TvpdHorsPublicKey P →
    ProbOracleComp (fun _ : Fin P.hors.k → Fin P.hors.t => Fin P.hors.k → Cslib.BitString P.hors.l)
      (Cslib.BitString P.hors.l × Fin P.hors.t)

/-- One-time `k`-subset reveal oracle for `OHBF`: answers at most the first query `idx` with
`fun j => sk (idx j)`. -/
def ohbfRevealSigner (P : TvpdHorsParams) :
    Signer (TvpdHorsSecretKey P) (Fin P.hors.k → Fin P.hors.t)
      (Fin P.hors.k → Cslib.BitString P.hors.l) :=
  (Signer.ofSign fun sk idx => pure (fun j => sk (idx j))).oneTime

/-- Whether index `i'` was not revealed by any query in the reveal log. -/
def isUnrevealedIndex {k t : ℕ} {α : Type} (i' : Fin t)
    (log : List ((Fin k → Fin t) × α)) : Bool :=
  decide (∀ entry ∈ log, ∀ j : Fin k, entry.1 j ≠ i')

/-- `k`-reveal `OHBF` collision-resistance (`CR_k`) experiment: the adversary sees `pk = bv`, may
make at most one `k`-subset reveal query, and wins by outputting an unrevealed `(s', i')` with
`s' ≠ sk i'` and `ohbfCheck h pk (s', i') = true`. -/
noncomputable def ohbfRevealCrExperiment (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) (A : OhbfRevealAdversary P) : Experiment := do
  let (pk, sk) ← tvpdHorsKeyGen P h
  let ((s', i'), log) ← (A pk).runLogWith (ohbfRevealSigner P sk)
  return isUnrevealedIndex i' log && decide (s' ≠ sk i') && ohbfCheck h pk (s', i')

/-- `k`-reveal `OHBF` one-wayness (`OW_k`) experiment: the adversary sees `pk = bv`, may make at
most one `k`-subset reveal query, and wins by outputting an unrevealed `(s', i')` with
`s' = sk i'` and `ohbfCheck h pk (s', i') = true`. -/
noncomputable def ohbfRevealOwExperiment (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) (A : OhbfRevealAdversary P) : Experiment := do
  let (pk, sk) ← tvpdHorsKeyGen P h
  let ((s', i'), log) ← (A pk).runLogWith (ohbfRevealSigner P sk)
  return isUnrevealedIndex i' log && decide (s' = sk i') && ohbfCheck h pk (s', i')

/-- Characterization of `rsrWinLiteral`. -/
theorem rsrWinLiteral_eq_true_iff {X : Type} {k t : ℕ} (r : ℕ) (idxMap : X → Fin k → Fin t)
    (inputs : Fin r → X) (target : X) :
    rsrWinLiteral r idxMap inputs target = true ↔
      Finset.univ.image (idxMap target) ⊆
        Finset.univ.biUnion fun j : Fin r => Finset.univ.image (idxMap (inputs j)) := by
  exact decide_eq_true_iff

/-- Characterization of standard `rsrWin`. -/
theorem rsrWin_eq_true_iff {X : Type} [DecidableEq X] {k t : ℕ} (r : ℕ)
    (idxMap : X → Fin k → Fin t) (inputs : Fin r → X) (target : X) :
    rsrWin r idxMap inputs target = true ↔
      (∀ j : Fin r, target ≠ inputs j) ∧
        Finset.univ.image (idxMap target) ⊆
          Finset.univ.biUnion fun j : Fin r => Finset.univ.image (idxMap (inputs j)) := by
  exact decide_eq_true_iff

/-- Characterization of `strictRsrWin`. -/
theorem strictRsrWin_eq_true_iff {X : Type} [DecidableEq X] {k t : ℕ}
    (idxMap : X → Fin k → Fin t) (x₁ x₂ : X) :
    strictRsrWin idxMap x₁ x₂ = true ↔
      x₂ ≠ x₁ ∧ idxMap x₂ ≠ idxMap x₁ ∧
        Finset.univ.image (idxMap x₂) ⊆ Finset.univ.image (idxMap x₁) := by
  exact decide_eq_true_iff

/-- Characterization of `collWin`. -/
theorem collWin_eq_true_iff {X : Type} [DecidableEq X] {k t : ℕ}
    (idxMap : X → Fin k → Fin t) (x₁ x₂ : X) :
    collWin idxMap x₁ x₂ = true ↔ x₂ ≠ x₁ ∧ idxMap x₂ = idxMap x₁ := by
  exact decide_eq_true_iff

/-- Characterization of `isUnrevealedIndex`. -/
theorem isUnrevealedIndex_eq_true_iff {k t : ℕ} {α : Type} (i' : Fin t)
    (log : List ((Fin k → Fin t) × α)) :
    isUnrevealedIndex i' log = true ↔ ∀ entry ∈ log, ∀ j : Fin k, entry.1 j ≠ i' := by
  exact decide_eq_true_iff

/-- Evaluation law of `rsrLiteralExperiment`. -/
theorem eval_rsrLiteralExperiment {X : Type} {k t : ℕ} (r : ℕ) (idxMap : X → Fin k → Fin t)
    (A : ProbComp ((Fin r → X) × X)) :
    ProbComp.eval (rsrLiteralExperiment r idxMap A) =
      (ProbComp.eval A).bind fun p => PMF.pure (rsrWinLiteral r idxMap p.1 p.2) := by
  simp only [rsrLiteralExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Evaluation law of `rsrExperiment`. -/
theorem eval_rsrExperiment {X : Type} [DecidableEq X] {k t : ℕ} (r : ℕ)
    (idxMap : X → Fin k → Fin t) (A : ProbComp ((Fin r → X) × X)) :
    ProbComp.eval (rsrExperiment r idxMap A) =
      (ProbComp.eval A).bind fun p => PMF.pure (rsrWin r idxMap p.1 p.2) := by
  simp only [rsrExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Evaluation law of `strictRsrExperiment`. -/
theorem eval_strictRsrExperiment {X : Type} [DecidableEq X] {k t : ℕ}
    (idxMap : X → Fin k → Fin t) (A : ProbComp (X × X)) :
    ProbComp.eval (strictRsrExperiment idxMap A) =
      (ProbComp.eval A).bind fun p => PMF.pure (strictRsrWin idxMap p.1 p.2) := by
  simp only [strictRsrExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Evaluation law of `collExperiment`. -/
theorem eval_collExperiment {X : Type} [DecidableEq X] {k t : ℕ}
    (idxMap : X → Fin k → Fin t) (A : ProbComp (X × X)) :
    ProbComp.eval (collExperiment idxMap A) =
      (ProbComp.eval A).bind fun p => PMF.pure (collWin idxMap p.1 p.2) := by
  simp only [collExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Evaluation law of `ohbfCrExperiment`. -/
theorem eval_ohbfCrExperiment (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) (A : OhbfAdversary P) :
    ProbComp.eval (ohbfCrExperiment P h A) =
      (ProbComp.eval (tvpdHorsKeyGen P h)).bind fun keys =>
        (ProbComp.eval (A keys.1)).bind fun cand =>
          PMF.pure (decide (cand.1 ≠ keys.2 cand.2) && ohbfCheck h keys.1 cand) := by
  simp only [ohbfCrExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Evaluation law of `ohbfOwExperiment`. -/
theorem eval_ohbfOwExperiment (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) (A : OhbfAdversary P) :
    ProbComp.eval (ohbfOwExperiment P h A) =
      (ProbComp.eval (tvpdHorsKeyGen P h)).bind fun keys =>
        (ProbComp.eval (A keys.1)).bind fun cand =>
          PMF.pure (decide (cand.1 = keys.2 cand.2) && ohbfCheck h keys.1 cand) := by
  simp only [ohbfOwExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- First query behavior of `ohbfRevealSigner`. -/
@[simp] theorem ohbfRevealSigner_nil (P : TvpdHorsParams) (sk : TvpdHorsSecretKey P)
    (idx : Fin P.hors.k → Fin P.hors.t) :
    ohbfRevealSigner P sk [] idx = some (pure fun j => sk (idx j)) := by rfl

/-- Subsequent query behavior of `ohbfRevealSigner` (refused after one query). -/
@[simp] theorem ohbfRevealSigner_cons (P : TvpdHorsParams) (sk : TvpdHorsSecretKey P)
    (entry : (Fin P.hors.k → Fin P.hors.t) × (Fin P.hors.k → Cslib.BitString P.hors.l))
    (rest : List ((Fin P.hors.k → Fin P.hors.t) × (Fin P.hors.k → Cslib.BitString P.hors.l)))
    (idx : Fin P.hors.k → Fin P.hors.t) :
    ohbfRevealSigner P sk (entry :: rest) idx = none := by rfl

/-- Evaluation law of `ohbfRevealCrExperiment`. -/
theorem eval_ohbfRevealCrExperiment (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) (A : OhbfRevealAdversary P) :
    ProbComp.eval (ohbfRevealCrExperiment P h A) =
      (ProbComp.eval (tvpdHorsKeyGen P h)).bind fun keys =>
        (ProbComp.eval ((A keys.1).runLogWith (ohbfRevealSigner P keys.2))).bind fun res =>
          PMF.pure (isUnrevealedIndex res.1.2 res.2 &&
            decide (res.1.1 ≠ keys.2 res.1.2) && ohbfCheck h keys.1 res.1) := by
  simp only [ohbfRevealCrExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Evaluation law of `ohbfRevealOwExperiment`. -/
theorem eval_ohbfRevealOwExperiment (P : TvpdHorsParams)
    (h : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ) (A : OhbfRevealAdversary P) :
    ProbComp.eval (ohbfRevealOwExperiment P h A) =
      (ProbComp.eval (tvpdHorsKeyGen P h)).bind fun keys =>
        (ProbComp.eval ((A keys.1).runLogWith (ohbfRevealSigner P keys.2))).bind fun res =>
          PMF.pure (isUnrevealedIndex res.1.2 res.2 &&
            decide (res.1.1 = keys.2 res.1.2) && ohbfCheck h keys.1 res.1) := by
  simp only [ohbfRevealOwExperiment, ProbComp.eval_bind, ProbComp.eval_pure]

/-- `ohbfCrExperiment` depends on `h` only through residues modulo each partition size. -/
theorem ohbfCrExperiment_congr_mod (P : TvpdHorsParams)
    {h₁ h₂ : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ}
    (hmod : ∀ u (j : Fin P.ohbf.p), h₁ u % P.ohbf.partSize j = h₂ u % P.ohbf.partSize j)
    (A : OhbfAdversary P) :
    ohbfCrExperiment P h₁ A = ohbfCrExperiment P h₂ A := by
  simp only [ohbfCrExperiment, tvpdHorsKeyGen, ohbfInsertFin_congr_mod P.ohbf hmod,
    ohbfCheck_congr_mod hmod]

/-- `ohbfOwExperiment` depends on `h` only through residues modulo each partition size. -/
theorem ohbfOwExperiment_congr_mod (P : TvpdHorsParams)
    {h₁ h₂ : Cslib.BitString P.hors.l × Fin P.hors.t → ℕ}
    (hmod : ∀ u (j : Fin P.ohbf.p), h₁ u % P.ohbf.partSize j = h₂ u % P.ohbf.partSize j)
    (A : OhbfAdversary P) :
    ohbfOwExperiment P h₁ A = ohbfOwExperiment P h₂ A := by
  simp only [ohbfOwExperiment, tvpdHorsKeyGen, ohbfInsertFin_congr_mod P.ohbf hmod,
    ohbfCheck_congr_mod hmod]

end Papers.arxiv_2409_10813
