module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Hao Chen, Chun-I Fan, Yi-Fan Tseng,
   "CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage", arXiv:2410.08120,
   https://arxiv.org/abs/2410.08120. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08120/README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import Mathlib.Data.Finset.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Unidirectional Key-Aggregate PRE Model, Security Notions, and Theorem 2.1

Formalization of Sections 2.3–2.7 of Chen, Fan, and Tseng,
*CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage* (`arXiv:2410.08120`,
`main.tex:188-295`):

* **Definition 2.3 (`main.tex:193-221`)**: `KAPREScheme` (the eight algorithms
  `Setup, KeyGen, ReKeyGen, Enc₂, Enc₁, ReEnc, Dec₂, Dec₁`) and `KAPREScheme.IsCorrect`.
* **Section 2.4 (`main.tex:222-234`)**: interactive stateful oracles
  `O_pk`, `O_sk`, `O_rk`, `O_re`, `O_1d` modeled over `Cslib.ProbOracleComp`.
* **Definition 2.4 (`main.tex:238-254`)**: `ind2PreCcaGame`, `ind2PreCcaAdvantage`, and
  `IsIND2PreCcaSecure` enforcing all four IND-2PRE-CCA rules (i)–(iv).
* **Definition 2.5 (`main.tex:258-274`)**: `ind1PreCcaGame`, `ind1PreCcaAdvantage`, and
  `IsIND1PreCcaSecure` enforcing the two IND-1PRE-CCA rules.
* **Definition 2.6 (`main.tex:278-288`)**: `mssPreGame`, `mssPreAdvantage`, and
  `IsMSSPreSecure` enforcing the MSS-PRE corruption restriction.
* **Theorem 2.1 (`main.tex:289-293`)**: `mssPre_reduces_to_ind1PreCca` and
  `isMSSPreSecure_of_isIND1PreCcaSecure`, showing that for every correct single-use unidirectional
  PRE scheme with at least two distinct messages, IND-1PRE-CCA security implies MSS-PRE security.

## Main definitions

* `Papers.arxiv_2410_08120.KAPREScheme`, `KAPREScheme.IsCorrect`
* `Papers.arxiv_2410_08120.MSSQuery`, `IND1Query`, `IND2Query`, `PREOracleState`
* `Papers.arxiv_2410_08120.mssPreGame`, `mssPreAdvantage`, `IsMSSPreSecure`
* `Papers.arxiv_2410_08120.ind1PreCcaGame`, `ind1PreCcaAdvantage`, `IsIND1PreCcaSecure`
* `Papers.arxiv_2410_08120.ind2PreCcaGame`, `ind2PreCcaAdvantage`, `IsIND2PreCcaSecure`
* `Papers.arxiv_2410_08120.mssToInd1Adversary`

## Main results

* `Papers.arxiv_2410_08120.mssPre_reduces_to_ind1PreCca`: quantitative Theorem 2.1 reduction
  `Adv_MSS(A) / 2 ≤ Adv_IND1(B)` using an independent self-test yielding conditional advantage
  `(p₀ - p₁)^2 / 2 ≥ 0` on every transcript.
* `Papers.arxiv_2410_08120.isMSSPreSecure_of_isIND1PreCcaSecure`: security implication
  corollaries of Theorem 2.1.
-/

public section

namespace Papers.arxiv_2410_08120

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-- A unidirectional, single-use, key-aggregate proxy re-encryption scheme
(Definition 2.3, `main.tex:193-221`) consisting of eight algorithms
`(Setup, KeyGen, ReKeyGen, Enc₂, Enc₁, ReEnc, Dec₂, Dec₁)` together with a key-pair validity
predicate `validKey` used in Master Secret Security (Definition 2.6, `main.tex:283`). -/
structure KAPREScheme where
  /-- Public system parameter space `par`. -/
  Param : Type
  /-- User index type `i`. -/
  UserIdx : Type
  /-- File-type index `ρ`. -/
  FileType : Type
  /-- Public key space. -/
  PK : Type
  /-- Secret key space. -/
  SK : Type
  /-- Re-encryption key space. -/
  RK : Type
  /-- Message space. -/
  Msg : Type
  /-- First-level ciphertext space `C'`. -/
  CT1 : Type
  /-- Second-level ciphertext space `C`. -/
  CT2 : Type
  /-- Decidable equality on user indices. -/
  [decEqUserIdx : DecidableEq UserIdx]
  /-- Decidable equality on file types. -/
  [decEqFileType : DecidableEq FileType]
  /-- Decidable equality on public keys. -/
  [decEqPK : DecidableEq PK]
  /-- Decidable equality on messages. -/
  [decEqMsg : DecidableEq Msg]
  /-- Decidable equality on first-level ciphertexts. -/
  [decEqCT1 : DecidableEq CT1]
  /-- Decidable equality on second-level ciphertexts. -/
  [decEqCT2 : DecidableEq CT2]
  /-- `Setup`: generates public parameters `par`. -/
  setup : ProbComp Param
  /-- `KeyGen(par, i)`: generates key pair `(pk_i, sk_i)` for user `i`. -/
  keyGen : Param → UserIdx → ProbComp (PK × SK)
  /-- `ReKeyGen(par, S, sk_i, pk_j)`: generates re-encryption key `rk_{i →_S j}`. -/
  reKeyGen : Param → Finset FileType → SK → PK → ProbComp RK
  /-- `Enc₂(par, pk_i, ρ, m)`: encrypts message `m` of type `ρ` into a second-level ciphertext. -/
  enc2 : Param → PK → FileType → Msg → ProbComp CT2
  /-- `Enc₁(par, pk_j, m)`: encrypts message `m` into a first-level ciphertext. -/
  enc1 : Param → PK → Msg → ProbComp CT1
  /-- `ReEnc(par, S, pk_i, rk, ρ, C)`: re-encrypts second-level `C` of type `ρ` if `ρ ∈ S`. -/
  reEnc : Param → Finset FileType → PK → RK → FileType → CT2 → Option CT1
  /-- `Dec₂(par, pk_i, sk_i, ρ, C)`: decrypts a second-level ciphertext `C` of type `ρ`. -/
  dec2 : Param → PK → SK → FileType → CT2 → Option Msg
  /-- `Dec₁(par, pk_j, sk_j, C')`: decrypts a first-level ciphertext `C'`. -/
  dec1 : Param → PK → SK → CT1 → Option Msg
  /-- Validity predicate characterizing valid secret keys for a public key `pk`. -/
  validKey : Param → PK → SK → Prop

namespace KAPREScheme

variable (Γ : KAPREScheme)

/-- `DecidableEq` on `Γ.UserIdx`. -/
instance instDecidableEqUserIdx : DecidableEq Γ.UserIdx := Γ.decEqUserIdx

/-- `DecidableEq` on `Γ.FileType`. -/
instance instDecidableEqFileType : DecidableEq Γ.FileType := Γ.decEqFileType

/-- `DecidableEq` on `Γ.PK`. -/
instance instDecidableEqPK : DecidableEq Γ.PK := Γ.decEqPK

/-- `DecidableEq` on `Γ.Msg`. -/
instance instDecidableEqMsg : DecidableEq Γ.Msg := Γ.decEqMsg

/-- `DecidableEq` on `Γ.CT1`. -/
instance instDecidableEqCT1 : DecidableEq Γ.CT1 := Γ.decEqCT1

/-- `DecidableEq` on `Γ.CT2`. -/
instance instDecidableEqCT2 : DecidableEq Γ.CT2 := Γ.decEqCT2

end KAPREScheme

/-- Correctness of a unidirectional, single-use key-aggregate proxy re-encryption scheme
(Definition 2.3, `main.tex:215-219`). -/
structure KAPREScheme.IsCorrect (Γ : KAPREScheme) : Prop where
  /-- Every key pair produced by `KeyGen` is valid. -/
  keyGen_valid : ∀ par ∈ (ProbComp.eval Γ.setup).support, ∀ i pk sk,
    (pk, sk) ∈ (ProbComp.eval (Γ.keyGen par i)).support → Γ.validKey par pk sk
  /-- First-level correctness: `Dec₁(sk, Enc₁(pk, m)) = m` for every valid key pair. -/
  dec1_enc1 : ∀ par ∈ (ProbComp.eval Γ.setup).support, ∀ pk sk,
    Γ.validKey par pk sk → ∀ m c1,
      c1 ∈ (ProbComp.eval (Γ.enc1 par pk m)).support → Γ.dec1 par pk sk c1 = some m
  /-- Second-level correctness: `Dec₂(sk, Enc₂(pk, ρ, m)) = m` for every valid key pair. -/
  dec2_enc2 : ∀ par ∈ (ProbComp.eval Γ.setup).support, ∀ pk sk,
    Γ.validKey par pk sk → ∀ ρ m c2,
      c2 ∈ (ProbComp.eval (Γ.enc2 par pk ρ m)).support → Γ.dec2 par pk sk ρ c2 = some m
  /-- Re-encryption correctness: `Dec₁(sk_j, ReEnc(S, rk, Enc₂(pk_i, ρ, m))) = m` for `ρ ∈ S`. -/
  dec1_reEnc_enc2 : ∀ par ∈ (ProbComp.eval Γ.setup).support, ∀ pk_i sk_i pk_j sk_j,
    Γ.validKey par pk_i sk_i → Γ.validKey par pk_j sk_j →
    ∀ (S : Finset Γ.FileType) (ρ : Γ.FileType), ρ ∈ S →
      ∀ rk ∈ (ProbComp.eval (Γ.reKeyGen par S sk_i pk_j)).support,
      ∀ m c2, c2 ∈ (ProbComp.eval (Γ.enc2 par pk_i ρ m)).support →
        ∃ c1, Γ.reEnc par S pk_i rk ρ c2 = some c1 ∧ Γ.dec1 par pk_j sk_j c1 = some m

/-! ### Interactive Oracle Specifications and Challenger State (Section 2.4) -/

/-- Queries available in the MSS-PRE game (`O_pk`, `O_sk`, `O_rk`, `main.tex:283`). -/
inductive MSSQuery (Γ : KAPREScheme) : Type where
  /-- Public key generation oracle `O_pk(i)`. -/
  | pk (i : Γ.UserIdx)
  /-- Secret key extraction oracle `O_sk(pk_i)`. -/
  | sk (pk : Γ.PK)
  /-- Re-encryption key generation oracle `O_rk(S, pk_i, pk_j)`. -/
  | rk (S : Finset Γ.FileType) (pk_i pk_j : Γ.PK)

/-- Oracle response specification for MSS-PRE. -/
abbrev mssSpec (Γ : KAPREScheme) : OracleSpec (MSSQuery Γ)
  | .pk _ => Γ.PK
  | .sk _ => Option Γ.SK
  | .rk _ _ _ => Option Γ.RK

/-- Queries available in the IND-1PRE-CCA game (`O_pk`, `O_sk`, `O_rk`, `O_1d`, `main.tex:266`). -/
inductive IND1Query (Γ : KAPREScheme) : Type where
  /-- Public key generation oracle `O_pk(i)`. -/
  | pk (i : Γ.UserIdx)
  /-- Secret key extraction oracle `O_sk(pk_i)`. -/
  | sk (pk : Γ.PK)
  /-- Re-encryption key generation oracle `O_rk(S, pk_i, pk_j)`. -/
  | rk (S : Finset Γ.FileType) (pk_i pk_j : Γ.PK)
  /-- First-level decryption oracle `O_1d(pk_j, C')`. -/
  | dec1 (pk : Γ.PK) (c1 : Γ.CT1)

/-- Oracle response specification for IND-1PRE-CCA. -/
abbrev ind1Spec (Γ : KAPREScheme) : OracleSpec (IND1Query Γ)
  | .pk _ => Γ.PK
  | .sk _ => Option Γ.SK
  | .rk _ _ _ => Option Γ.RK
  | .dec1 _ _ => Option Γ.Msg

/-- Queries available in the IND-2PRE-CCA game (`O_pk`, `O_sk`, `O_rk`, `O_re`, `O_1d`,
`main.tex:245`). -/
inductive IND2Query (Γ : KAPREScheme) : Type where
  /-- Public key generation oracle `O_pk(i)`. -/
  | pk (i : Γ.UserIdx)
  /-- Secret key extraction oracle `O_sk(pk_i)`. -/
  | sk (pk : Γ.PK)
  /-- Re-encryption key generation oracle `O_rk(S, pk_i, pk_j)`. -/
  | rk (S : Finset Γ.FileType) (pk_i pk_j : Γ.PK)
  /-- Re-encryption oracle `O_re(S, pk_i, pk_j, ρ, C)`. -/
  | reEnc (S : Finset Γ.FileType) (pk_i pk_j : Γ.PK) (ρ : Γ.FileType) (c2 : Γ.CT2)
  /-- First-level decryption oracle `O_1d(pk_j, C')`. -/
  | dec1 (pk : Γ.PK) (c1 : Γ.CT1)

/-- Oracle response specification for IND-2PRE-CCA. -/
abbrev ind2Spec (Γ : KAPREScheme) : OracleSpec (IND2Query Γ)
  | .pk _ => Γ.PK
  | .sk _ => Option Γ.SK
  | .rk _ _ _ => Option Γ.RK
  | .reEnc _ _ _ _ _ => Option Γ.CT1
  | .dec1 _ _ => Option Γ.Msg

/-- Stateful challenger bookkeeping shared across MSS-PRE, IND-1PRE-CCA, and IND-2PRE-CCA games:
stores generated key pairs, corrupted public keys, queried re-encryption key pairs, re-encrypted
challenge ciphertexts, exact query counts, challenge info, and rule-violation flag. -/
structure PREOracleState (Γ : KAPREScheme) : Type where
  /-- Key pairs `(pk, sk)` produced by `O_pk` in generation order. -/
  keys : List (Γ.PK × Γ.SK)
  /-- Public keys queried to `O_sk`. -/
  corrupted : List Γ.PK
  /-- Pairs `(pk_i, pk_j)` queried to `O_rk`. -/
  rkPairs : List (Γ.PK × Γ.PK)
  /-- Delegatee keys `pk_j` for which `O_re(·, pk*, pk_j, C*)` was called. -/
  reChallengeTargets : List Γ.PK
  /-- First-level ciphertexts `(pk_j, C'*)` produced by `O_re(·, pk*, pk_j, C*)`. -/
  reChallengeCts : List (Γ.PK × Γ.CT1)
  /-- Number of `O_pk` queries issued. -/
  qPk : ℕ
  /-- Number of `O_sk` queries issued. -/
  qSk : ℕ
  /-- Number of `O_rk` queries issued. -/
  qRk : ℕ
  /-- Number of `O_re` queries issued. -/
  qRe : ℕ
  /-- Number of `O_1d` queries issued. -/
  qDec1 : ℕ
  /-- Active challenge `(pk*, C'*)` (level 1) or `(pk*, C*)` (level 2), if in Phase 2. -/
  challenge : Option (Γ.PK × Sum Γ.CT1 Γ.CT2)
  /-- Records whether the adversary violated any game restriction. -/
  ruleViolated : Bool

namespace PREOracleState

variable {Γ : KAPREScheme}

/-- Initial empty challenger state. -/
@[expose, simps] def empty : PREOracleState Γ where
  keys := []
  corrupted := []
  rkPairs := []
  reChallengeTargets := []
  reChallengeCts := []
  qPk := 0
  qSk := 0
  qRk := 0
  qRe := 0
  qDec1 := 0
  challenge := none
  ruleViolated := false

/-- Look up the secret key associated with `pk` in the generated key table. -/
@[expose] def findSk (st : PREOracleState Γ) (pk : Γ.PK) : Option Γ.SK :=
  (st.keys.find? fun e => decide (e.1 = pk)).map Prod.snd

/-- Whether `pk` was generated by `O_pk`. -/
@[expose] def hasPk (st : PREOracleState Γ) (pk : Γ.PK) : Bool :=
  (st.findSk pk).isSome

/-- Whether `pk` has been corrupted via `O_sk`. -/
@[expose] def isCorrupted (st : PREOracleState Γ) (pk : Γ.PK) : Bool :=
  decide (pk ∈ st.corrupted)

/-- Looking up a secret key in the empty state yields `none`. -/
@[simp] theorem empty_findSk (pk : Γ.PK) : (empty (Γ := Γ)).findSk pk = none := rfl

/-- No public key is present in the empty state. -/
@[simp] theorem empty_hasPk (pk : Γ.PK) : (empty (Γ := Γ)).hasPk pk = false := rfl

/-- No public key is corrupted in the empty state. -/
@[simp] theorem empty_isCorrupted (pk : Γ.PK) : (empty (Γ := Γ)).isCorrupted pk = false := rfl

/-- Semantic characterization of `findSk` in terms of `List.find?` on `st.keys`. -/
theorem findSk_eq_find_map (st : PREOracleState Γ) (pk : Γ.PK) :
    st.findSk pk = (st.keys.find? fun e => decide (e.1 = pk)).map Prod.snd := rfl

/-- Semantic characterization of `hasPk` in terms of `findSk`. -/
theorem hasPk_eq_isSome_findSk (st : PREOracleState Γ) (pk : Γ.PK) :
    st.hasPk pk = (st.findSk pk).isSome := rfl

/-- Semantic characterization of `hasPk` directly in terms of `st.keys.find?`. -/
theorem hasPk_eq_isSome_find (st : PREOracleState Γ) (pk : Γ.PK) :
    st.hasPk pk = (st.keys.find? fun e => decide (e.1 = pk)).isSome := by
  simp [hasPk, findSk]

/-- Semantic characterization of `isCorrupted` as membership in `st.corrupted`. -/
theorem isCorrupted_eq_decide (st : PREOracleState Γ) (pk : Γ.PK) :
    st.isCorrupted pk = decide (pk ∈ st.corrupted) := rfl

end PREOracleState

/-- Handle an `O_pk(i)` query in the real challenger state. -/
@[expose] noncomputable def handlePk (Γ : KAPREScheme) (par : Γ.Param) (i : Γ.UserIdx)
    (st : PREOracleState Γ) : PMF (Γ.PK × PREOracleState Γ) :=
  (ProbComp.eval (Γ.keyGen par i)).map fun (pk, sk) =>
    (pk, { st with keys := st.keys ++ [(pk, sk)], qPk := st.qPk + 1 })

/-- Handle an `O_sk(pk)` query, enforcing rule (i), rule (ii), and rule (iii) when in Phase 2. -/
@[expose] noncomputable def handleSk (Γ : KAPREScheme) (pk : Γ.PK)
    (st : PREOracleState Γ) : PMF (Option Γ.SK × PREOracleState Γ) :=
  let bad := match st.challenge with
    | none => false
    | some (pkStar, Sum.inl _) => decide (pk = pkStar)
    | some (pkStar, Sum.inr _) =>
        decide (pk = pkStar) || decide ((pkStar, pk) ∈ st.rkPairs) ||
          decide (pk ∈ st.reChallengeTargets)
  let st' := { st with
    corrupted := pk :: st.corrupted
    qSk := st.qSk + 1
    ruleViolated := st.ruleViolated || bad }
  PMF.pure (if bad then none else st.findSk pk, st')

/-- Handle an `O_rk(S, pk_i, pk_j)` query, enforcing rule (ii) in IND-2PRE-CCA Phase 2. -/
@[expose] noncomputable def handleRk (Γ : KAPREScheme) (par : Γ.Param) (S : Finset Γ.FileType)
    (pk_i pk_j : Γ.PK) (st : PREOracleState Γ) : PMF (Option Γ.RK × PREOracleState Γ) :=
  let bad := match st.challenge with
    | some (pkStar, Sum.inr _) => decide (pk_i = pkStar) && st.isCorrupted pk_j
    | _ => false
  let st' := { st with
    rkPairs := (pk_i, pk_j) :: st.rkPairs
    qRk := st.qRk + 1
    ruleViolated := st.ruleViolated || bad }
  if bad then
    PMF.pure (none, st')
  else
    match st.findSk pk_i with
    | none => PMF.pure (none, st')
    | some sk_i =>
        if st.hasPk pk_j then
          (ProbComp.eval (Γ.reKeyGen par S sk_i pk_j)).map fun rk => (some rk, st')
        else
          PMF.pure (none, st')

/-- Handle an `O_re(S, pk_i, pk_j, ρ, C)` query, enforcing rules (iii) and (iv) in Phase 2. -/
@[expose] noncomputable def handleReEnc (Γ : KAPREScheme) (par : Γ.Param) (S : Finset Γ.FileType)
    (pk_i pk_j : Γ.PK) (ρ : Γ.FileType) (c2 : Γ.CT2)
    (st : PREOracleState Γ) : PMF (Option Γ.CT1 × PREOracleState Γ) :=
  let isChallengeReEnc := match st.challenge with
    | some (pkStar, Sum.inr cStar) => decide (pk_i = pkStar ∧ c2 = cStar)
    | _ => false
  let bad := isChallengeReEnc && st.isCorrupted pk_j
  let stBase := { st with
    reChallengeTargets :=
      if isChallengeReEnc then pk_j :: st.reChallengeTargets else st.reChallengeTargets
    qRe := st.qRe + 1
    ruleViolated := st.ruleViolated || bad }
  if bad then
    PMF.pure (none, stBase)
  else
    match st.findSk pk_i with
    | none => PMF.pure (none, stBase)
    | some sk_i =>
        if st.hasPk pk_j then
          (ProbComp.eval (Γ.reKeyGen par S sk_i pk_j)).map fun rk =>
            let res := Γ.reEnc par S pk_i rk ρ c2
            let st'' := match res with
              | some c1' =>
                  if isChallengeReEnc then
                    { stBase with reChallengeCts := (pk_j, c1') :: stBase.reChallengeCts }
                  else stBase
              | none => stBase
            (res, st'')
        else
          PMF.pure (none, stBase)

/-- Handle an `O_1d(pk, C')` query, enforcing the level-1 challenge restriction and rule (iv). -/
@[expose] noncomputable def handleDec1 (Γ : KAPREScheme) (par : Γ.Param) (pk : Γ.PK) (c1 : Γ.CT1)
    (st : PREOracleState Γ) : PMF (Option Γ.Msg × PREOracleState Γ) :=
  let bad := match st.challenge with
    | none => false
    | some (pkStar, Sum.inl c1Star) => decide (pk = pkStar ∧ c1 = c1Star)
    | some (_, Sum.inr _) => decide ((pk, c1) ∈ st.reChallengeCts)
  let st' := { st with
    qDec1 := st.qDec1 + 1
    ruleViolated := st.ruleViolated || bad }
  if bad then
    PMF.pure (none, st')
  else
    match st.findSk pk with
    | none => PMF.pure (none, st')
    | some sk => PMF.pure (Γ.dec1 par pk sk c1, st')

/-- Real MSS-PRE oracle handler (`O_pk`, `O_sk`, `O_rk`). -/
@[expose] noncomputable def mssOracle (Γ : KAPREScheme) (par : Γ.Param) :
    (q : MSSQuery Γ) → PREOracleState Γ → PMF (mssSpec Γ q × PREOracleState Γ)
  | .pk i => handlePk Γ par i
  | .sk pk => handleSk Γ pk
  | .rk S pk_i pk_j => handleRk Γ par S pk_i pk_j

/-- Real IND-1PRE-CCA oracle handler (`O_pk`, `O_sk`, `O_rk`, `O_1d`). -/
@[expose] noncomputable def ind1Oracle (Γ : KAPREScheme) (par : Γ.Param) :
    (q : IND1Query Γ) → PREOracleState Γ → PMF (ind1Spec Γ q × PREOracleState Γ)
  | .pk i => handlePk Γ par i
  | .sk pk => handleSk Γ pk
  | .rk S pk_i pk_j => handleRk Γ par S pk_i pk_j
  | .dec1 pk c1 => handleDec1 Γ par pk c1

/-- Real IND-2PRE-CCA oracle handler (`O_pk`, `O_sk`, `O_rk`, `O_re`, `O_1d`). -/
@[expose] noncomputable def ind2Oracle (Γ : KAPREScheme) (par : Γ.Param) :
    (q : IND2Query Γ) → PREOracleState Γ → PMF (ind2Spec Γ q × PREOracleState Γ)
  | .pk i => handlePk Γ par i
  | .sk pk => handleSk Γ pk
  | .rk S pk_i pk_j => handleRk Γ par S pk_i pk_j
  | .reEnc S pk_i pk_j ρ c2 => handleReEnc Γ par S pk_i pk_j ρ c2
  | .dec1 pk c1 => handleDec1 Γ par pk c1

/-- Evaluation of an `O_pk(i)` query in `mssOracle`. -/
theorem mssOracle_pk (Γ : KAPREScheme) (par : Γ.Param) (i : Γ.UserIdx) (st : PREOracleState Γ) :
    mssOracle Γ par (.pk i) st =
      (ProbComp.eval (Γ.keyGen par i)).map fun (pk, sk) =>
        (pk, { st with keys := st.keys ++ [(pk, sk)], qPk := st.qPk + 1 }) := rfl

/-- Evaluation of an `O_sk(pk)` query in `mssOracle` when `st.challenge = none`. -/
theorem mssOracle_sk_of_none (Γ : KAPREScheme) (par : Γ.Param) (pk : Γ.PK)
    (st : PREOracleState Γ) (hch : st.challenge = none) :
    mssOracle Γ par (.sk pk) st =
      PMF.pure (st.findSk pk,
        { st with corrupted := pk :: st.corrupted, qSk := st.qSk + 1 }) := by
  simp [mssOracle, handleSk, hch]

/-- Evaluation of an `O_rk(S, pk_i, pk_j)` query in `mssOracle` when `st.challenge = none`. -/
theorem mssOracle_rk_of_none (Γ : KAPREScheme) (par : Γ.Param) (S : Finset Γ.FileType)
    (pk_i pk_j : Γ.PK) (st : PREOracleState Γ) (hch : st.challenge = none) :
    mssOracle Γ par (.rk S pk_i pk_j) st =
      let st' := { st with rkPairs := (pk_i, pk_j) :: st.rkPairs, qRk := st.qRk + 1 }
      match st.findSk pk_i with
      | none => PMF.pure (none, st')
      | some sk_i =>
          if st.hasPk pk_j then
            (ProbComp.eval (Γ.reKeyGen par S sk_i pk_j)).map fun rk => (some rk, st')
          else
            PMF.pure (none, st') := by
  simp [mssOracle, handleRk, hch]

/-- Evaluation of an `O_pk(i)` query in `ind1Oracle`. -/
theorem ind1Oracle_pk (Γ : KAPREScheme) (par : Γ.Param) (i : Γ.UserIdx) (st : PREOracleState Γ) :
    ind1Oracle Γ par (.pk i) st =
      (ProbComp.eval (Γ.keyGen par i)).map fun (pk, sk) =>
        (pk, { st with keys := st.keys ++ [(pk, sk)], qPk := st.qPk + 1 }) := rfl

/-- Evaluation of an `O_1d(pk, c1)` query in `ind1Oracle` during Phase 2 (`challenge = inl`). -/
theorem ind1Oracle_dec1_of_inl (Γ : KAPREScheme) (par : Γ.Param) (pk pkStar : Γ.PK)
    (c1 c1Star : Γ.CT1) (st : PREOracleState Γ)
    (hch : st.challenge = some (pkStar, Sum.inl c1Star)) :
    ind1Oracle Γ par (.dec1 pk c1) st =
      let bad := decide (pk = pkStar ∧ c1 = c1Star)
      let st' := { st with qDec1 := st.qDec1 + 1, ruleViolated := st.ruleViolated || bad }
      if bad then PMF.pure (none, st')
      else match st.findSk pk with
        | none => PMF.pure (none, st')
        | some sk => PMF.pure (Γ.dec1 par pk sk c1, st') := by
  simp [ind1Oracle, handleDec1, hch]

/-- Evaluation of an `O_pk(i)` query in `ind2Oracle`. -/
theorem ind2Oracle_pk (Γ : KAPREScheme) (par : Γ.Param) (i : Γ.UserIdx) (st : PREOracleState Γ) :
    ind2Oracle Γ par (.pk i) st =
      (ProbComp.eval (Γ.keyGen par i)).map fun (pk, sk) =>
        (pk, { st with keys := st.keys ++ [(pk, sk)], qPk := st.qPk + 1 }) := rfl

/-- Evaluation of an `O_sk(pk)` query in `ind2Oracle` when `st.challenge = none`. -/
theorem ind2Oracle_sk_of_none (Γ : KAPREScheme) (par : Γ.Param) (pk : Γ.PK)
    (st : PREOracleState Γ) (hch : st.challenge = none) :
    ind2Oracle Γ par (.sk pk) st =
      PMF.pure (st.findSk pk,
        { st with corrupted := pk :: st.corrupted, qSk := st.qSk + 1 }) := by
  simp [ind2Oracle, handleSk, hch]

/-- Evaluation of an `O_re(S, pk_i, pk_j, ρ, c2)` query in `ind2Oracle` during Phase 2. -/
theorem ind2Oracle_reEnc_of_inr (Γ : KAPREScheme) (par : Γ.Param) (S : Finset Γ.FileType)
    (pk_i pk_j pkStar : Γ.PK) (ρ : Γ.FileType) (c2 cStar : Γ.CT2) (st : PREOracleState Γ)
    (hch : st.challenge = some (pkStar, Sum.inr cStar)) :
    ind2Oracle Γ par (.reEnc S pk_i pk_j ρ c2) st =
      let isCh := decide (pk_i = pkStar ∧ c2 = cStar)
      let bad := isCh && st.isCorrupted pk_j
      let stBase := { st with
        reChallengeTargets :=
          if isCh then pk_j :: st.reChallengeTargets else st.reChallengeTargets
        qRe := st.qRe + 1
        ruleViolated := st.ruleViolated || bad }
      if bad then PMF.pure (none, stBase)
      else match st.findSk pk_i with
        | none => PMF.pure (none, stBase)
        | some sk_i =>
            if st.hasPk pk_j then
              (ProbComp.eval (Γ.reKeyGen par S sk_i pk_j)).map fun rk =>
                let res := Γ.reEnc par S pk_i rk ρ c2
                let st'' := match res with
                  | some c1' =>
                      if isCh then
                        { stBase with reChallengeCts := (pk_j, c1') :: stBase.reChallengeCts }
                      else stBase
                  | none => stBase
                (res, st'')
            else PMF.pure (none, stBase) := by
  simp [ind2Oracle, handleReEnc, hch]

/-- Evaluation of an `O_1d(pk, c1)` query in `ind2Oracle` during Phase 2 (`challenge = inr`). -/
theorem ind2Oracle_dec1_of_inr (Γ : KAPREScheme) (par : Γ.Param) (pk pkStar : Γ.PK)
    (c1 : Γ.CT1) (cStar : Γ.CT2) (st : PREOracleState Γ)
    (hch : st.challenge = some (pkStar, Sum.inr cStar)) :
    ind2Oracle Γ par (.dec1 pk c1) st =
      let bad := decide ((pk, c1) ∈ st.reChallengeCts)
      let st' := { st with qDec1 := st.qDec1 + 1, ruleViolated := st.ruleViolated || bad }
      if bad then PMF.pure (none, st')
      else match st.findSk pk with
        | none => PMF.pure (none, st')
        | some sk => PMF.pure (Γ.dec1 par pk sk c1, st') := by
  simp [ind2Oracle, handleDec1, hch]

/-! ### Security Games (Definitions 2.4, 2.5, 2.6) -/

/-- An MSS-PRE adversary (Definition 2.6, `main.tex:278-288`): given `par`, interacts with
`(O_pk, O_sk, O_rk)` and outputs a target public key `pk*` and candidate secret key `sk*`. -/
abbrev MSSAdversary (Γ : KAPREScheme) : Type :=
  Γ.Param → ProbOracleComp (mssSpec Γ) (Γ.PK × Γ.SK)

/-- The MSS-PRE security game (Definition 2.6, `main.tex:283`): runs `Setup`, runs `A` against
`(O_pk, O_sk, O_rk)`, and outputs `true` iff `pk*` was generated by `O_pk`, never queried to
`O_sk`, and `Γ.validKey par pk* sk*`. -/
@[expose] noncomputable def mssPreGame (Γ : KAPREScheme) (A : MSSAdversary Γ) : Game := by
  classical
  exact (ProbComp.eval Γ.setup).bind fun par =>
    (ProbOracleComp.runWith (mssOracle Γ par) (A par) PREOracleState.empty).map
      fun ((pkStar, skStar), st) =>
        st.hasPk pkStar && !st.isCorrupted pkStar && decide (Γ.validKey par pkStar skStar)

/-- Advantage of an MSS-PRE adversary (Definition 2.6, `main.tex:283`). -/
@[expose] noncomputable def mssPreAdvantage (Γ : KAPREScheme) (A : MSSAdversary Γ) : ℝ≥0 :=
  Game.succProbability (mssPreGame Γ A)

/-- Evaluation of the MSS-PRE game win probability as an explicit `PMF` bind. -/
theorem mssPreGame_eval (Γ : KAPREScheme) (A : MSSAdversary Γ) :
    mssPreGame Γ A =
      (ProbComp.eval Γ.setup).bind fun par =>
        (ProbOracleComp.runWith (mssOracle Γ par) (A par) PREOracleState.empty).map
          fun ((pkStar, skStar), st) =>
            st.hasPk pkStar && !st.isCorrupted pkStar &&
              @decide (Γ.validKey par pkStar skStar) (Classical.propDecidable _) := rfl

/-- Real-valued coercion of `mssPreAdvantage`. -/
theorem mssPreAdvantage_coe (Γ : KAPREScheme) (A : MSSAdversary Γ) :
    (mssPreAdvantage Γ A : ℝ) = (mssPreGame Γ A true).toReal := rfl

/-- Query-count admissibility predicate for an MSS-PRE adversary. -/
@[expose] def MSSAdversary.WithinQueries {Γ : KAPREScheme} (qPk qSk qRk : ℕ)
    (A : MSSAdversary Γ) : Prop :=
  ∀ par ∈ (ProbComp.eval Γ.setup).support, ∀ res st,
    (res, st) ∈ (ProbOracleComp.runWith (mssOracle Γ par) (A par) PREOracleState.empty).support →
      st.qPk ≤ qPk ∧ st.qSk ≤ qSk ∧ st.qRk ≤ qRk

/-- Concrete `(qPk, qSk, qRk, ε)`-MSS-PRE security (Definition 2.6, `main.tex:287`). -/
@[expose] def IsMSSPreSecure (Γ : KAPREScheme) (qPk qSk qRk : ℕ) (ε : ℝ≥0) : Prop :=
  ∀ A : MSSAdversary Γ, A.WithinQueries qPk qSk qRk → mssPreAdvantage Γ A < ε

/-- A two-phase IND-1PRE-CCA adversary with internal state type `St`
(Definition 2.5, `main.tex:258-274`). -/
structure IND1Adversary (Γ : KAPREScheme) (St : Type) : Type where
  /-- Phase 1: queries `(O_pk, O_sk, O_rk, O_1d)` and outputs `(pk*, (m₀, m₁), st)`. -/
  phase1 : Γ.Param → ProbOracleComp (ind1Spec Γ) (Γ.PK × (Γ.Msg × Γ.Msg) × St)
  /-- Phase 2: given `(par, C'*, st)`, queries `(O_pk, O_sk, O_rk, O_1d)` and outputs `δ'`. -/
  phase2 : Γ.Param → Γ.CT1 → St → ProbOracleComp (ind1Spec Γ) Bool

/-- The IND-1PRE-CCA game (Definition 2.5, `main.tex:262-273`): outputs `true` iff `δ' = δ`
(if Phase 1 selects an ungenerated or already corrupted `pk*`, falls back to a fair coin). -/
@[expose] noncomputable def ind1PreCcaGame (Γ : KAPREScheme) {St : Type}
    (A : IND1Adversary Γ St) : Game :=
  (ProbComp.eval Γ.setup).bind fun par =>
    (ProbOracleComp.runWith (ind1Oracle Γ par) (A.phase1 par) PREOracleState.empty).bind
      fun ((pkStar, (m0, m1), advSt), st1) =>
        if st1.hasPk pkStar && !st1.isCorrupted pkStar then
          (PMF.uniformOfFintype Bool).bind fun δ =>
            (ProbComp.eval (Γ.enc1 par pkStar (if δ then m1 else m0))).bind fun cStar =>
              let st2Init := { st1 with challenge := some (pkStar, Sum.inl cStar) }
              (ProbOracleComp.runWith (ind1Oracle Γ par) (A.phase2 par cStar advSt) st2Init).map
                fun (δ', _) => decide (δ' = δ)
        else
          PMF.uniformOfFintype Bool

/-- IND-1PRE-CCA guessing advantage `|Pr[δ' = δ] - 1/2|` (Definition 2.5, `main.tex:262-271`). -/
@[expose] noncomputable def ind1PreCcaAdvantage (Γ : KAPREScheme) {St : Type}
    (A : IND1Adversary Γ St) : ℝ≥0 :=
  Game.guessingAdvantage (ind1PreCcaGame Γ A)

/-- Evaluation of `ind1PreCcaGame` as an explicit `PMF` bind. -/
theorem ind1PreCcaGame_eval (Γ : KAPREScheme) {St : Type} (A : IND1Adversary Γ St) :
    ind1PreCcaGame Γ A =
      (ProbComp.eval Γ.setup).bind fun par =>
        (ProbOracleComp.runWith (ind1Oracle Γ par) (A.phase1 par) PREOracleState.empty).bind
          fun ((pkStar, (m0, m1), advSt), st1) =>
            if st1.hasPk pkStar && !st1.isCorrupted pkStar then
              (PMF.uniformOfFintype Bool).bind fun δ =>
                (ProbComp.eval (Γ.enc1 par pkStar (if δ then m1 else m0))).bind fun cStar =>
                  let st2Init := { st1 with challenge := some (pkStar, Sum.inl cStar) }
                  (ProbOracleComp.runWith (ind1Oracle Γ par) (A.phase2 par cStar advSt)
                    st2Init).map fun (δ', _) => decide (δ' = δ)
            else
              PMF.uniformOfFintype Bool := rfl

/-- Characterization of `ind1PreCcaAdvantage` via `Game.guessingAdvantage`. -/
theorem ind1PreCcaAdvantage_eq (Γ : KAPREScheme) {St : Type} (A : IND1Adversary Γ St) :
    ind1PreCcaAdvantage Γ A = Game.guessingAdvantage (ind1PreCcaGame Γ A) := rfl

/-- Admissibility of an IND-1PRE-CCA adversary: respects query bounds `(qPk, qSk, qRk, qDec1)`,
chooses an uncorrupted generated `pk*`, and never issues forbidden `O_sk(pk*)` or
`O_1d(pk*, C'*)` queries on any execution path. -/
@[expose] def IND1Adversary.IsValid {Γ : KAPREScheme} {St : Type} (qPk qSk qRk qDec1 : ℕ)
    (A : IND1Adversary Γ St) : Prop :=
  ∀ par ∈ (ProbComp.eval Γ.setup).support, ∀ pkStar m0 m1 advSt st1,
    ((pkStar, (m0, m1), advSt), st1) ∈
      (ProbOracleComp.runWith (ind1Oracle Γ par) (A.phase1 par) PREOracleState.empty).support →
    st1.hasPk pkStar = true ∧ st1.isCorrupted pkStar = false ∧
    ∀ δ : Bool, ∀ cStar ∈ (ProbComp.eval (Γ.enc1 par pkStar (if δ then m1 else m0))).support,
      ∀ δ' st2,
        (δ', st2) ∈
          (ProbOracleComp.runWith (ind1Oracle Γ par) (A.phase2 par cStar advSt)
            { st1 with challenge := some (pkStar, Sum.inl cStar) }).support →
        st2.ruleViolated = false ∧
        st2.qPk ≤ qPk ∧ st2.qSk ≤ qSk ∧ st2.qRk ≤ qRk ∧ st2.qDec1 ≤ qDec1

/-- Concrete `(qPk, qSk, qRk, qDec1, ε)`-IND-1PRE-CCA security (Definition 2.5, `main.tex:273`). -/
@[expose] def IsIND1PreCcaSecure (Γ : KAPREScheme) (qPk qSk qRk qDec1 : ℕ) (ε : ℝ≥0) : Prop :=
  ∀ (St : Type) (A : IND1Adversary Γ St), A.IsValid qPk qSk qRk qDec1 →
    ind1PreCcaAdvantage Γ A < ε

/-- A two-phase IND-2PRE-CCA adversary with internal state type `St`
(Definition 2.4, `main.tex:238-254`). -/
structure IND2Adversary (Γ : KAPREScheme) (St : Type) : Type where
  /-- Phase 1: queries `(O_pk, O_sk, O_rk, O_re, O_1d)` and outputs `(pk*, ρ*, (m₀, m₁), st)`. -/
  phase1 : Γ.Param → ProbOracleComp (ind2Spec Γ) (Γ.PK × Γ.FileType × (Γ.Msg × Γ.Msg) × St)
  /-- Phase 2: given `(par, C*, st)`, queries `(O_pk, O_sk, O_rk, O_re, O_1d)` and outputs `δ'`. -/
  phase2 : Γ.Param → Γ.CT2 → St → ProbOracleComp (ind2Spec Γ) Bool

/-- Phase-1 validity check for IND-2PRE-CCA challenge key `pk*`: generated by `O_pk`, uncorrupted
(rule i), and no re-encryption key from `pk*` to any corrupted key was queried (rule ii). -/
@[expose] def PREOracleState.ind2ChallengeAllowed {Γ : KAPREScheme} (st : PREOracleState Γ)
    (pkStar : Γ.PK) : Bool :=
  st.hasPk pkStar && !st.isCorrupted pkStar &&
    !(st.corrupted.any fun pk_j => decide ((pkStar, pk_j) ∈ st.rkPairs))

/-- Semantic expansion of `ind2ChallengeAllowed`. -/
theorem PREOracleState.ind2ChallengeAllowed_eq {Γ : KAPREScheme} (st : PREOracleState Γ)
    (pkStar : Γ.PK) :
    st.ind2ChallengeAllowed pkStar =
      (st.hasPk pkStar && !st.isCorrupted pkStar &&
        !(st.corrupted.any fun pk_j => decide ((pkStar, pk_j) ∈ st.rkPairs))) := rfl

/-- The IND-2PRE-CCA game (Definition 2.4, `main.tex:242-252`): outputs `true` iff `δ' = δ`. -/
@[expose] noncomputable def ind2PreCcaGame (Γ : KAPREScheme) {St : Type}
    (A : IND2Adversary Γ St) : Game :=
  (ProbComp.eval Γ.setup).bind fun par =>
    (ProbOracleComp.runWith (ind2Oracle Γ par) (A.phase1 par) PREOracleState.empty).bind
      fun ((pkStar, ρStar, (m0, m1), advSt), st1) =>
        if st1.ind2ChallengeAllowed pkStar then
          (PMF.uniformOfFintype Bool).bind fun δ =>
            (ProbComp.eval (Γ.enc2 par pkStar ρStar (if δ then m1 else m0))).bind fun cStar =>
              let st2Init := { st1 with challenge := some (pkStar, Sum.inr cStar) }
              (ProbOracleComp.runWith (ind2Oracle Γ par) (A.phase2 par cStar advSt) st2Init).map
                fun (δ', _) => decide (δ' = δ)
        else
          PMF.uniformOfFintype Bool

/-- IND-2PRE-CCA guessing advantage `|Pr[δ' = δ] - 1/2|` (Definition 2.4, `main.tex:242-251`). -/
@[expose] noncomputable def ind2PreCcaAdvantage (Γ : KAPREScheme) {St : Type}
    (A : IND2Adversary Γ St) : ℝ≥0 :=
  Game.guessingAdvantage (ind2PreCcaGame Γ A)

/-- Evaluation of `ind2PreCcaGame` as an explicit `PMF` bind. -/
theorem ind2PreCcaGame_eval (Γ : KAPREScheme) {St : Type} (A : IND2Adversary Γ St) :
    ind2PreCcaGame Γ A =
      (ProbComp.eval Γ.setup).bind fun par =>
        (ProbOracleComp.runWith (ind2Oracle Γ par) (A.phase1 par) PREOracleState.empty).bind
          fun ((pkStar, ρStar, (m0, m1), advSt), st1) =>
            if st1.ind2ChallengeAllowed pkStar then
              (PMF.uniformOfFintype Bool).bind fun δ =>
                (ProbComp.eval (Γ.enc2 par pkStar ρStar (if δ then m1 else m0))).bind fun cStar =>
                  let st2Init := { st1 with challenge := some (pkStar, Sum.inr cStar) }
                  (ProbOracleComp.runWith (ind2Oracle Γ par) (A.phase2 par cStar advSt)
                    st2Init).map fun (δ', _) => decide (δ' = δ)
            else
              PMF.uniformOfFintype Bool := rfl

/-- Characterization of `ind2PreCcaAdvantage` via `Game.guessingAdvantage`. -/
theorem ind2PreCcaAdvantage_eq (Γ : KAPREScheme) {St : Type} (A : IND2Adversary Γ St) :
    ind2PreCcaAdvantage Γ A = Game.guessingAdvantage (ind2PreCcaGame Γ A) := rfl

/-- Admissibility of an IND-2PRE-CCA adversary: respects query bounds
`(qPk, qSk, qRk, qRe, qDec1)` and rules (i)–(iv) (`main.tex:252`) on every execution path. -/
@[expose] def IND2Adversary.IsValid {Γ : KAPREScheme} {St : Type} (qPk qSk qRk qRe qDec1 : ℕ)
    (A : IND2Adversary Γ St) : Prop :=
  ∀ par ∈ (ProbComp.eval Γ.setup).support, ∀ pkStar ρStar m0 m1 advSt st1,
    ((pkStar, ρStar, (m0, m1), advSt), st1) ∈
      (ProbOracleComp.runWith (ind2Oracle Γ par) (A.phase1 par) PREOracleState.empty).support →
    st1.ind2ChallengeAllowed pkStar = true ∧
    ∀ δ : Bool,
      ∀ cStar ∈ (ProbComp.eval (Γ.enc2 par pkStar ρStar (if δ then m1 else m0))).support,
      ∀ δ' st2,
        (δ', st2) ∈
          (ProbOracleComp.runWith (ind2Oracle Γ par) (A.phase2 par cStar advSt)
            { st1 with challenge := some (pkStar, Sum.inr cStar) }).support →
        st2.ruleViolated = false ∧
        st2.qPk ≤ qPk ∧ st2.qSk ≤ qSk ∧ st2.qRk ≤ qRk ∧ st2.qRe ≤ qRe ∧ st2.qDec1 ≤ qDec1

/-- Concrete `(qPk, qSk, qRk, qRe, qDec1, ε)`-IND-2PRE-CCA security
(Definition 2.4, `main.tex:252`). -/
@[expose] def IsIND2PreCcaSecure (Γ : KAPREScheme) (qPk qSk qRk qRe qDec1 : ℕ) (ε : ℝ≥0) : Prop :=
  ∀ (St : Type) (A : IND2Adversary Γ St), A.IsValid qPk qSk qRk qRe qDec1 →
    ind2PreCcaAdvantage Γ A < ε

/-! ### Theorem 2.1 (`\label{MSS}`, `main.tex:289-293`): IND-1PRE-CCA implies MSS-PRE -/

/-- Lift an MSS-PRE query into an IND-1PRE-CCA query. -/
@[expose] def liftMSSQuery {Γ : KAPREScheme} : MSSQuery Γ → IND1Query Γ
  | .pk i => .pk i
  | .sk pk => .sk pk
  | .rk S pk_i pk_j => .rk S pk_i pk_j

/-- Lift an MSS-PRE oracle program into an IND-1PRE-CCA oracle program without modifying any
queries or private randomness. -/
def liftMSSProgram {Γ : KAPREScheme} {α : Type} (prog : ProbOracleComp (mssSpec Γ) α) :
    ProbOracleComp (ind1Spec Γ) α :=
  OracleComp.substitute
    (fun q => match q with
      | Sum.inl n => ProbOracleComp.sample (ProbComp.unifFin n)
      | Sum.inr (MSSQuery.pk i) => ProbOracleComp.query (spec := ind1Spec Γ) (IND1Query.pk i)
      | Sum.inr (MSSQuery.sk pk) => ProbOracleComp.query (spec := ind1Spec Γ) (IND1Query.sk pk)
      | Sum.inr (MSSQuery.rk S pk_i pk_j) =>
          ProbOracleComp.query (spec := ind1Spec Γ) (IND1Query.rk S pk_i pk_j))
    prog

private theorem runWith_liftMSSProgram {Γ : KAPREScheme} {α : Type} (par : Γ.Param)
    (prog : ProbOracleComp (mssSpec Γ) α) (st : PREOracleState Γ) :
    ProbOracleComp.runWith (ind1Oracle Γ par) (liftMSSProgram prog) st =
      ProbOracleComp.runWith (mssOracle Γ par) prog st := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a =>
      change ProbOracleComp.runWith (ind1Oracle Γ par) (pure a) st =
        ProbOracleComp.runWith (mssOracle Γ par) (pure a) st
      simp only [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
      have hsub : liftMSSProgram (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) =
          ProbOracleComp.sample (ProbComp.unifFin n) >>= fun i => liftMSSProgram (cont i) := by
        simp only [liftMSSProgram, ProbOracleComp.sample_unifFin]
        exact OracleComp.substitute_bind _ _ _
      rw [hsub, ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
      congr 1; funext i
      exact ih i st
  | query_bind q cont ih =>
      cases q with
      | pk i =>
          have hsub : liftMSSProgram (ProbOracleComp.query (MSSQuery.pk i) >>= cont) =
              ProbOracleComp.query (spec := ind1Spec Γ) (IND1Query.pk i) >>=
                fun a => liftMSSProgram (cont a) :=
            OracleComp.substitute_bind _ _ _
          rw [hsub, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
          congr 1; funext p; exact ih p.1 p.2
      | sk pk =>
          have hsub : liftMSSProgram (ProbOracleComp.query (MSSQuery.sk pk) >>= cont) =
              ProbOracleComp.query (spec := ind1Spec Γ) (IND1Query.sk pk) >>=
                fun a => liftMSSProgram (cont a) :=
            OracleComp.substitute_bind _ _ _
          rw [hsub, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
          congr 1; funext p; exact ih p.1 p.2
      | rk S pk_i pk_j =>
          have hsub : liftMSSProgram (ProbOracleComp.query (MSSQuery.rk S pk_i pk_j) >>= cont) =
              ProbOracleComp.query (spec := ind1Spec Γ) (IND1Query.rk S pk_i pk_j) >>=
                fun a => liftMSSProgram (cont a) :=
            OracleComp.substitute_bind _ _ _
          rw [hsub, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_query]
          congr 1; funext p; exact ih p.1 p.2

/-- Phase-2 local self-test program for Theorem 2.1: tests candidate `sk*` on fresh
independent encryptions `c₀ ← Enc₁(pk*, m₀)` and `c₁ ← Enc₁(pk*, m₁)` to ensure nonnegative
conditional advantage `(p₀ - p₁)^2 / 2` even when `sk*` is invalid, and achieves conditional win
probability `1` whenever `sk*` is valid and `m₀ ≠ m₁`. -/
noncomputable def mssPhase2Local (Γ : KAPREScheme) (m0 m1 : Γ.Msg) (par : Γ.Param) (cStar : Γ.CT1)
    (pkStar : Γ.PK) (skStar : Γ.SK) : ProbComp Bool := do
  let c0 ← Γ.enc1 par pkStar m0
  let c1 ← Γ.enc1 par pkStar m1
  let x0 := decide (Γ.dec1 par pkStar skStar c0 = some m0)
  let x1 := decide (Γ.dec1 par pkStar skStar c1 = some m0)
  let y := decide (Γ.dec1 par pkStar skStar cStar = some m0)
  if x0 && !x1 then pure (!y)
  else if !x0 && x1 then pure y
  else $ᵗ Bool

/-- Reduction `B` for Theorem 2.1 (`\label{MSS}`, `main.tex:289-293`): transforms any MSS-PRE
adversary `A` into an IND-1PRE-CCA adversary using two distinct messages `m₀ ≠ m₁` and making zero
`O_1d` queries. -/
noncomputable def mssToInd1Adversary (Γ : KAPREScheme) (m0 m1 : Γ.Msg) (A : MSSAdversary Γ) :
    IND1Adversary Γ (Γ.PK × Γ.SK) where
  phase1 par := do
    let (pkStar, skStar) ← liftMSSProgram (A par)
    pure (pkStar, (m0, m1), (pkStar, skStar))
  phase2 par cStar st :=
    ProbOracleComp.sample (mssPhase2Local Γ m0 m1 par cStar st.1 st.2)

/-- Exact conditional win probability of the self-test `mssPhase2Local`: equals
`1/2 + (p₀ - p₁)^2 / 2` for every `(par, pkStar, skStar)`, where
`pᵢ = Pr[Dec₁(sk*, Enc₁(pk*, mᵢ)) = some m₀]`. -/
private theorem mssPhase2Local_winProb (Γ : KAPREScheme) (m0 m1 : Γ.Msg) (par : Γ.Param)
    (pkStar : Γ.PK) (skStar : Γ.SK) :
    let p0 : ℝ :=
      ((ProbComp.eval (Γ.enc1 par pkStar m0)).map
        (fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) true).toReal
    let p1 : ℝ :=
      ((ProbComp.eval (Γ.enc1 par pkStar m1)).map
        (fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) true).toReal
    (((PMF.uniformOfFintype Bool).bind fun δ =>
        (ProbComp.eval (Γ.enc1 par pkStar (if δ then m1 else m0))).bind fun cStar =>
          (ProbComp.eval (mssPhase2Local Γ m0 m1 par cStar pkStar skStar)).map
            fun δ' => decide (δ' = δ)) true).toReal =
      1 / 2 + (p0 - p1) ^ 2 / 2 := by
  intro p0 p1
  let μ0 : PMF Bool :=
    (ProbComp.eval (Γ.enc1 par pkStar m0)).map
      fun c => decide (Γ.dec1 par pkStar skStar c = some m0)
  let μ1 : PMF Bool :=
    (ProbComp.eval (Γ.enc1 par pkStar m1)).map
      fun c => decide (Γ.dec1 par pkStar skStar c = some m0)
  have hmap : ∀ (p : PMF Γ.CT1) (f : Bool → PMF Bool),
      p.bind (fun c => f (decide (Γ.dec1 par pkStar skStar c = some m0))) =
        (p.map fun c => decide (Γ.dec1 par pkStar skStar c = some m0)).bind f := by
    intro p f
    simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  have hstep :
      ((PMF.uniformOfFintype Bool).bind fun δ =>
        (ProbComp.eval (Γ.enc1 par pkStar (if δ then m1 else m0))).bind fun cStar =>
          (ProbComp.eval (mssPhase2Local Γ m0 m1 par cStar pkStar skStar)).map
            fun δ' => decide (δ' = δ)) =
      (PMF.uniformOfFintype Bool).bind fun δ =>
        (if δ then μ1 else μ0).bind fun y =>
          μ0.bind fun x0 =>
            μ1.bind fun x1 =>
              if x0 && !x1 then PMF.pure (decide ((!y) = δ))
              else if !x0 && x1 then PMF.pure (decide (y = δ))
              else (PMF.uniformOfFintype Bool).map fun δ' => decide (δ' = δ) := by
    congr 1; funext δ
    simp only [mssPhase2Local, ProbComp.eval_bind, PMF.map_bind]
    have hinner (cStar : Γ.CT1) :
        ((ProbComp.eval (Γ.enc1 par pkStar m0)).bind fun c0 =>
          (ProbComp.eval (Γ.enc1 par pkStar m1)).bind fun c1 =>
            (ProbComp.eval
              (if decide (Γ.dec1 par pkStar skStar c0 = some m0) &&
                  !decide (Γ.dec1 par pkStar skStar c1 = some m0) then
                pure (!decide (Γ.dec1 par pkStar skStar cStar = some m0))
              else if !decide (Γ.dec1 par pkStar skStar c0 = some m0) &&
                  decide (Γ.dec1 par pkStar skStar c1 = some m0) then
                pure (decide (Γ.dec1 par pkStar skStar cStar = some m0))
              else $ᵗ Bool)).map fun δ' => decide (δ' = δ)) =
        μ0.bind fun x0 => μ1.bind fun x1 =>
          if x0 && !x1 then
            PMF.pure (decide ((!decide (Γ.dec1 par pkStar skStar cStar = some m0)) = δ))
          else if !x0 && x1 then
            PMF.pure (decide (decide (Γ.dec1 par pkStar skStar cStar = some m0) = δ))
          else (PMF.uniformOfFintype Bool).map fun δ' => decide (δ' = δ) := by
      let body (x0 x1 : Bool) : PMF Bool :=
        (ProbComp.eval
          (if x0 && !x1 then
            pure (!decide (Γ.dec1 par pkStar skStar cStar = some m0))
          else if !x0 && x1 then
            pure (decide (Γ.dec1 par pkStar skStar cStar = some m0))
          else $ᵗ Bool)).map fun δ' => decide (δ' = δ)
      change ((ProbComp.eval (Γ.enc1 par pkStar m0)).bind fun c0 =>
        (ProbComp.eval (Γ.enc1 par pkStar m1)).bind fun c1 =>
          body (decide (Γ.dec1 par pkStar skStar c0 = some m0))
            (decide (Γ.dec1 par pkStar skStar c1 = some m0))) = _
      rw [hmap (ProbComp.eval (Γ.enc1 par pkStar m0))
        (fun x0 => (ProbComp.eval (Γ.enc1 par pkStar m1)).bind fun c1 =>
          body x0 (decide (Γ.dec1 par pkStar skStar c1 = some m0)))]
      congr 1; funext x0
      rw [hmap (ProbComp.eval (Γ.enc1 par pkStar m1)) (fun x1 => body x0 x1)]
      congr 1; funext x1
      dsimp only [body]
      split_ifs <;> simp only [ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map,
        Function.comp_def, PMF.pure_bind]
    simp_rw [hinner]
    let outer (y : Bool) : PMF Bool :=
      μ0.bind fun x0 => μ1.bind fun x1 =>
        if x0 && !x1 then PMF.pure (decide ((!y) = δ))
        else if !x0 && x1 then PMF.pure (decide (y = δ))
        else (PMF.uniformOfFintype Bool).map fun δ' => decide (δ' = δ)
    cases δ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hmap (ProbComp.eval (Γ.enc1 par pkStar m0)) outer
    · simp only [↓reduceIte]
      exact hmap (ProbComp.eval (Γ.enc1 par pkStar m1)) outer
  rw [hstep]
  have hcoin (δ : Bool) :
      ((PMF.uniformOfFintype Bool).map fun δ' => decide (δ' = δ)) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    cases δ <;> simp [PMF.uniformOfFintype_apply]
  have hcalc :
      (((PMF.uniformOfFintype Bool).bind fun δ =>
        (if δ then μ1 else μ0).bind fun y =>
          μ0.bind fun x0 =>
            μ1.bind fun x1 =>
              if x0 && !x1 then PMF.pure (decide ((!y) = δ))
              else if !x0 && x1 then PMF.pure (decide (y = δ))
              else (PMF.uniformOfFintype Bool).map fun δ' => decide (δ' = δ)) true) =
      (2 : ℝ≥0∞)⁻¹ *
        ((μ0 true * (μ0 true * μ1 false) + μ0 false * (μ0 false * μ1 true) +
          (μ0 true * (μ0 true * μ1 true + μ0 false * μ1 false) +
           μ0 false * (μ0 true * μ1 true + μ0 false * μ1 false)) * (2 : ℝ≥0∞)⁻¹) +
         (μ1 false * (μ0 true * μ1 false) + μ1 true * (μ0 false * μ1 true) +
          (μ1 true * (μ0 true * μ1 true + μ0 false * μ1 false) +
           μ1 false * (μ0 true * μ1 true + μ0 false * μ1 false)) * (2 : ℝ≥0∞)⁻¹)) := by
    simp only [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, Bool.and_true, Bool.and_false, Bool.not_true,
      Bool.not_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, PMF.pure_apply, hcoin,
      decide_true, decide_false, mul_zero, add_zero, zero_add, mul_one]
    ring
  rw [hcalc]
  have hne0t : μ0 true ≠ ⊤ := PMF.apply_ne_top μ0 true
  have hne0f : μ0 false ≠ ⊤ := PMF.apply_ne_top μ0 false
  have hne1t : μ1 true ≠ ⊤ := PMF.apply_ne_top μ1 true
  have hne1f : μ1 false ≠ ⊤ := PMF.apply_ne_top μ1 false
  have hf0 : (μ0 false).toReal = 1 - p0 := Cslib.Probability.PMF.toReal_false_eq_one_sub μ0
  have hf1 : (μ1 false).toReal = 1 - p1 := Cslib.Probability.PMF.toReal_false_eq_one_sub μ1
  have ht0 : (μ0 true).toReal = p0 := rfl
  have ht1 : (μ1 true).toReal = p1 := rfl
  generalize h0t_eq : μ0 true = e0t at hne0t ht0 ⊢
  generalize h0f_eq : μ0 false = e0f at hne0f hf0 ⊢
  generalize h1t_eq : μ1 true = e1t at hne1t ht1 ⊢
  generalize h1f_eq : μ1 false = e1f at hne1f hf1 ⊢
  lift e0t to ℝ≥0 using hne0t
  lift e0f to ℝ≥0 using hne0f
  lift e1t to ℝ≥0 using hne1t
  lift e1f to ℝ≥0 using hne1f
  have hhalf : (2 : ℝ≥0∞)⁻¹ = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]; rfl
  rw [hhalf]
  norm_cast
  simp only [ENNReal.coe_toReal] at ht0 ht1 hf0 hf1 ⊢
  push_cast
  rw [ht0, ht1, hf0, hf1]
  ring

/-- **Theorem 2.1 (`\label{MSS}`, `main.tex:289-293`) — Quantitative Reduction**:
For any correct single-use unidirectional key-aggregate PRE scheme `Γ` with two distinct messages
`m₀ ≠ m₁` and any MSS-PRE adversary `A`, `B = mssToInd1Adversary Γ m₀ m₁ A` achieves at least half
of `A`'s MSS-PRE advantage while making zero `O_1d` queries. -/
theorem mssPre_reduces_to_ind1PreCca (Γ : KAPREScheme) (hcorr : Γ.IsCorrect)
    {m0 m1 : Γ.Msg} (hm : m0 ≠ m1) (A : MSSAdversary Γ) :
    (mssPreAdvantage Γ A : ℝ) / 2 ≤ ind1PreCcaAdvantage Γ (mssToInd1Adversary Γ m0 m1 A) := by
  classical
  let B := mssToInd1Adversary Γ m0 m1 A
  have hge :
      1 / 2 + (mssPreAdvantage Γ A : ℝ) / 2 ≤
        (Game.succProbability (ind1PreCcaGame Γ B) : ℝ) := by
    have hphase1 (par : Γ.Param) :
        ProbOracleComp.runWith (ind1Oracle Γ par) (B.phase1 par) PREOracleState.empty =
          (ProbOracleComp.runWith (mssOracle Γ par) (A par) PREOracleState.empty).map
            fun ((pkStar, skStar), st) => ((pkStar, (m0, m1), (pkStar, skStar)), st) := by
      simp only [B, mssToInd1Adversary, ProbOracleComp.runWith_bind, runWith_liftMSSProgram,
        ProbOracleComp.runWith_pure, PMF.map, Function.comp_def]
    have hpt (par : Γ.Param) (hpar : par ∈ (ProbComp.eval Γ.setup).support)
        (pkStar : Γ.PK) (skStar : Γ.SK) (st1 : PREOracleState Γ) :
        (1 / 2 : ℝ≥0∞) +
          (if st1.hasPk pkStar && !st1.isCorrupted pkStar &&
              decide (Γ.validKey par pkStar skStar) then (1 / 2 : ℝ≥0∞) else 0) ≤
        (if st1.hasPk pkStar && !st1.isCorrupted pkStar then
          (PMF.uniformOfFintype Bool).bind fun δ =>
            (ProbComp.eval (Γ.enc1 par pkStar (if δ then m1 else m0))).bind fun cStar =>
              let st2Init := { st1 with challenge := some (pkStar, Sum.inl cStar) }
              (ProbOracleComp.runWith (ind1Oracle Γ par)
                (B.phase2 par cStar (pkStar, skStar)) st2Init).map
                  fun (δ', _) => decide (δ' = δ)
        else
          PMF.uniformOfFintype Bool) true := by
      by_cases hallow : (st1.hasPk pkStar && !st1.isCorrupted pkStar) = true
      · simp only [hallow, Bool.true_and, ↓reduceIte]
        have hrun :
            ((PMF.uniformOfFintype Bool).bind fun δ =>
              (ProbComp.eval (Γ.enc1 par pkStar (if δ then m1 else m0))).bind fun cStar =>
                (ProbOracleComp.runWith (ind1Oracle Γ par)
                  (B.phase2 par cStar (pkStar, skStar))
                  { st1 with challenge := some (pkStar, Sum.inl cStar) }).map
                    fun (δ', _) => decide (δ' = δ)) =
            (PMF.uniformOfFintype Bool).bind fun δ =>
              (ProbComp.eval (Γ.enc1 par pkStar (if δ then m1 else m0))).bind fun cStar =>
                (ProbComp.eval (mssPhase2Local Γ m0 m1 par cStar pkStar skStar)).map
                  fun δ' => decide (δ' = δ) := by
          congr 1; funext δ
          congr 1; funext cStar
          simp only [B, mssToInd1Adversary, ProbOracleComp.runWith_sample, PMF.map_comp]
          rfl
        rw [hrun]
        have hwin := mssPhase2Local_winProb Γ m0 m1 par pkStar skStar
        dsimp only at hwin
        rw [← ENNReal.toReal_le_toReal (by split_ifs <;> simp) (PMF.apply_ne_top _ true)]
        rw [hwin]
        by_cases hval : Γ.validKey par pkStar skStar
        · simp only [hval, decide_true, ↓reduceIte]
          have hp0 :
              ((ProbComp.eval (Γ.enc1 par pkStar m0)).map
                (fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) true).toReal = 1 := by
            have hmap1 :
                (ProbComp.eval (Γ.enc1 par pkStar m0)).map
                  (fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) = PMF.pure true := by
              rw [PMF.map]
              have hcongr :
                  (ProbComp.eval (Γ.enc1 par pkStar m0)).bind
                    (PMF.pure ∘ fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) =
                  (ProbComp.eval (Γ.enc1 par pkStar m0)).bind (fun _ => PMF.pure true) :=
                Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c hc => by
                  simp only [Function.comp_def, hcorr.dec1_enc1 par hpar pkStar skStar hval m0 c hc,
                    decide_true]
              rw [hcongr, PMF.bind_const]
            rw [hmap1, PMF.pure_apply_self, ENNReal.toReal_one]
          have hp1 :
              ((ProbComp.eval (Γ.enc1 par pkStar m1)).map
                (fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) true).toReal = 0 := by
            have hmap0 :
                (ProbComp.eval (Γ.enc1 par pkStar m1)).map
                  (fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) = PMF.pure false := by
              rw [PMF.map]
              have hcongr :
                  (ProbComp.eval (Γ.enc1 par pkStar m1)).bind
                    (PMF.pure ∘ fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) =
                  (ProbComp.eval (Γ.enc1 par pkStar m1)).bind (fun _ => PMF.pure false) :=
                Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c hc => by
                  simp only [Function.comp_def, hcorr.dec1_enc1 par hpar pkStar skStar hval m1 c hc]
                  have hne : (some m1 : Option Γ.Msg) ≠ some m0 := fun h =>
                    hm (Option.some.inj h).symm
                  rw [decide_eq_false hne]
              rw [hcongr, PMF.bind_const]
            rw [hmap0, PMF.pure_apply_of_ne _ _ (by decide), ENNReal.toReal_zero]
          rw [hp0, hp1]
          rw [ENNReal.toReal_add (by simp) (by simp)]
          simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
          norm_num
        · simp only [hval, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
            simp [one_div]
          rw [hhalf]
          have hsq : 0 ≤ (((ProbComp.eval (Γ.enc1 par pkStar m0)).map
              (fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) true).toReal -
            ((ProbComp.eval (Γ.enc1 par pkStar m1)).map
              (fun c => decide (Γ.dec1 par pkStar skStar c = some m0)) true).toReal) ^ 2 / 2 := by
            positivity
          linarith
      · simp only [Bool.not_eq_true] at hallow
        simp only [hallow, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero,
          PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, one_div, le_refl]
    have henn :
        (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * mssPreGame Γ A true ≤
          ind1PreCcaGame Γ B true := by
      simp only [ind1PreCcaGame, mssPreGame, hphase1, PMF.bind_map, Function.comp_def]
      rw [PMF.bind_apply, PMF.bind_apply]
      have h1 : (1 / 2 : ℝ≥0∞) = ∑' par, (ProbComp.eval Γ.setup) par * (1 / 2 : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      nth_rw 1 [h1]
      rw [← ENNReal.tsum_mul_left,
        ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
      refine CompleteLattice.summable.tsum_le_tsum (fun par => ?_) CompleteLattice.summable
      by_cases hpar : par ∈ (ProbComp.eval Γ.setup).support
      · rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞), mul_assoc, ← mul_add]
        refine mul_le_mul_right ?_ _
        rw [PMF.bind_apply, Cslib.Probability.PMF.map_apply_true]
        have h2 : (1 / 2 : ℝ≥0∞) =
            ∑' x, (ProbOracleComp.runWith (mssOracle Γ par) (A par) PREOracleState.empty) x *
              (1 / 2 : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        nth_rw 1 [h2]
        rw [← ENNReal.tsum_mul_left,
          ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
        refine CompleteLattice.summable.tsum_le_tsum (fun ((pkStar, skStar), st1) => ?_)
          CompleteLattice.summable
        rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞), mul_assoc, ← mul_add]
        refine mul_le_mul_right ?_ _
        simpa only [mul_ite, mul_one, mul_zero] using hpt par hpar pkStar skStar st1
      · simp only [PMF.mem_support_iff, not_not] at hpar
        simp [hpar]
    have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ true) henn
    have hfin1 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    have hfin2 : (1 / 2 : ℝ≥0∞) * mssPreGame Γ A true ≠ ⊤ :=
      ENNReal.mul_ne_top hfin1 (PMF.apply_ne_top _ true)
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul] at hreal
    have hhalf' : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp [one_div]
    rw [hhalf'] at hreal
    change 1 / 2 + (mssPreGame Γ A true).toReal / 2 ≤ (ind1PreCcaGame Γ B true).toReal
    linarith
  rw [ind1PreCcaAdvantage, Game.coe_guessingAdvantage]
  have hnonneg : 0 ≤ (Game.succProbability (ind1PreCcaGame Γ B) : ℝ) - 1 / 2 := by
    have h0 : (0 : ℝ) ≤ mssPreAdvantage Γ A := NNReal.coe_nonneg _
    linarith
  rw [abs_of_nonneg hnonneg]
  linarith

/-- If an MSS-PRE adversary satisfies query bounds `(qPk, qSk, qRk)` and always outputs a
generated uncorrupted target `pk*`, then `mssToInd1Adversary Γ m₀ m₁ A` is a valid IND-1PRE-CCA
adversary with query bounds `(qPk, qSk, qRk, 0)`. -/
theorem mssToInd1Adversary_isValid (Γ : KAPREScheme) (m0 m1 : Γ.Msg)
    {qPk qSk qRk : ℕ} (A : MSSAdversary Γ)
    (hq : A.WithinQueries qPk qSk qRk)
    (htarget : ∀ par ∈ (ProbComp.eval Γ.setup).support, ∀ pkStar skStar st,
      ((pkStar, skStar), st) ∈
        (ProbOracleComp.runWith (mssOracle Γ par) (A par) PREOracleState.empty).support →
      st.hasPk pkStar = true ∧ st.isCorrupted pkStar = false) :
    (mssToInd1Adversary Γ m0 m1 A).IsValid qPk qSk qRk 0 := by
  intro par hpar pkStar m0' m1' advSt st1 h1
  have hphase1 :
      ProbOracleComp.runWith (ind1Oracle Γ par) ((mssToInd1Adversary Γ m0 m1 A).phase1 par)
        PREOracleState.empty =
      (ProbOracleComp.runWith (mssOracle Γ par) (A par) PREOracleState.empty).map
        fun ((pkS, skS), st) => ((pkS, (m0, m1), (pkS, skS)), st) := by
    simp only [mssToInd1Adversary, ProbOracleComp.runWith_bind, runWith_liftMSSProgram,
      ProbOracleComp.runWith_pure, PMF.map, Function.comp_def]
  rw [hphase1] at h1
  obtain ⟨⟨⟨pkS, skS⟩, st⟩, hmem, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h1
  injection heq with hfst hst
  injection hfst with hpk hrest
  subst hpk; subst hst
  have hq' := hq par hpar (pkS, skS) st hmem
  have ht' := htarget par hpar pkS skS st hmem
  have hviol_zero : st.ruleViolated = false ∧ st.qDec1 = 0 ∧ st.challenge = none := by
    have hinv : ∀ s : PREOracleState Γ,
        (s.ruleViolated = false ∧ s.qDec1 = 0 ∧ s.challenge = none) →
        ∀ q a s', (a, s') ∈ (mssOracle Γ par q s).support →
          s'.ruleViolated = false ∧ s'.qDec1 = 0 ∧ s'.challenge = none := by
      intro s ⟨hvr, hqd, hch⟩ q a s' hstep
      cases q with
      | pk i =>
          dsimp only [mssOracle, handlePk] at hstep
          obtain ⟨⟨_, _⟩, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
          injection hEq with _ hs'
          subst hs'; exact ⟨hvr, hqd, hch⟩
      | sk pk =>
          dsimp only [mssOracle, handleSk] at hstep
          rw [hch] at hstep
          have hEq := (PMF.mem_support_pure_iff _ _).mp hstep
          injection hEq with _ hs'
          subst hs'
          exact ⟨by simpa only [Bool.or_false] using hvr, hqd, rfl⟩
      | rk S pk_i pk_j =>
          dsimp only [mssOracle, handleRk] at hstep
          rw [hch] at hstep
          simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hfind : s.findSk pk_i with
          | none =>
              rw [hfind] at hstep
              have hEq := (PMF.mem_support_pure_iff _ _).mp hstep
              injection hEq with _ hs'; subst hs'; exact ⟨hvr, hqd, rfl⟩
          | some sk_i =>
              rw [hfind] at hstep
              split_ifs at hstep with hpj
              · obtain ⟨_, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
                injection hEq with _ hs'; subst hs'; exact ⟨hvr, hqd, rfl⟩
              · have hEq := (PMF.mem_support_pure_iff _ _).mp hstep
                injection hEq with _ hs'; subst hs'; exact ⟨hvr, hqd, rfl⟩
    exact ProbOracleComp.runWith_invariant (mssOracle Γ par)
      (fun s => s.ruleViolated = false ∧ s.qDec1 = 0 ∧ s.challenge = none)
      (fun q s hs a s' hstep => hinv s hs q a s' hstep)
      (A par) PREOracleState.empty ⟨rfl, rfl, rfl⟩ (pkS, skS) st hmem
  refine ⟨ht'.1, ht'.2, fun δ cStar _ δ' st2 h2 => ?_⟩
  simp only [mssToInd1Adversary, ProbOracleComp.runWith_sample] at h2
  obtain ⟨_, _, hEq2⟩ := (PMF.mem_support_map_iff _ _ _).mp h2
  injection hEq2 with _ hst2
  subst hst2
  exact ⟨hviol_zero.1, hq'.1, hq'.2.1, hq'.2.2, by rw [hviol_zero.2.1]⟩

/-- **Theorem 2.1 (`\label{MSS}`, `main.tex:289-293`) — Security Implication**:
If a correct single-use unidirectional PRE scheme `Γ` with two distinct messages `m₀ ≠ m₁` is
`(qPk, qSk, qRk, 0, ε / 2)`-IND-1PRE-CCA secure, then no MSS-PRE adversary producing a generated
uncorrupted target within query bounds `(qPk, qSk, qRk)` achieves advantage `≥ ε`. -/
theorem isMSSPreSecure_of_isIND1PreCcaSecure (Γ : KAPREScheme) (hcorr : Γ.IsCorrect)
    {m0 m1 : Γ.Msg} (hm : m0 ≠ m1) {qPk qSk qRk : ℕ} {ε : ℝ≥0}
    (hind1 : IsIND1PreCcaSecure Γ qPk qSk qRk 0 (ε / 2))
    (A : MSSAdversary Γ) (hq : A.WithinQueries qPk qSk qRk)
    (htarget : ∀ par ∈ (ProbComp.eval Γ.setup).support, ∀ pkStar skStar st,
      ((pkStar, skStar), st) ∈
        (ProbOracleComp.runWith (mssOracle Γ par) (A par) PREOracleState.empty).support →
      st.hasPk pkStar = true ∧ st.isCorrupted pkStar = false) :
    mssPreAdvantage Γ A < ε := by
  have hvalid := mssToInd1Adversary_isValid Γ m0 m1 A hq htarget
  have hlt := hind1 (Γ.PK × Γ.SK) (mssToInd1Adversary Γ m0 m1 A) hvalid
  have hred := mssPre_reduces_to_ind1PreCca Γ hcorr hm A
  have hlt' : (ind1PreCcaAdvantage Γ (mssToInd1Adversary Γ m0 m1 A) : ℝ) < (ε : ℝ) / 2 := by
    exact_mod_cast hlt
  have hm_lt : (mssPreAdvantage Γ A : ℝ) < (ε : ℝ) := by linarith
  exact_mod_cast hm_lt

end Papers.arxiv_2410_08120
