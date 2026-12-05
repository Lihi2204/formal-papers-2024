module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Kumar, Harshdeep Singh, Indivar
   Gupta, Ashok Ji Gupta, "Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of
   Operation", arXiv:2408.04490 (v1), https://arxiv.org/abs/2408.04490. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Symmetric Encryption Security Games (IND-CPA, IND-CCA, LOR-CPA, LOR-CCA)

This module formalizes the game-based symmetric encryption security framework and standard
chosen-ciphertext attacks from Section 1.2 of Kumar, Singh, Gupta, and Gupta,
*Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation*
(`arXiv:2408.04490v1`), in Lean with standard Lean axioms.

## Main declarations
- `OracleProg`, `OracleProg.run`, `OracleProg.runWithState`, `OracleProg.queryCount`,
  `OracleProg.encQueries`, `OracleProg.decQueries`: finite-depth adaptive oracle query trees and
  their query-complexity measures.
- `SymmEncScheme`, `SymmEncScheme.Correct`: abstract symmetric encryption schemes and decryption
  correctness.
- `IndCpaAdversary`, `indCpaExp`, `indCpaAdv`: indistinguishability under chosen-plaintext attack.
- `IndCcaAdversary`, `indCcaExp`, `indCcaAdv`: indistinguishability under adaptive chosen-ciphertext
  attack with challenge-and-encryption output exclusion.
- `LorCpaAdversary`, `lorCpaExp`, `lorCpaAdv`, `LorCcaAdversary`, `lorCcaExp`, `lorCcaAdv`:
  left-or-right indistinguishability under chosen-plaintext and chosen-ciphertext attacks.
- `BlockCipher`, `xorBlockCipher`, `cbcMode`, `cbcScheme`, `cbcScheme_correct`, `cbcIndCcaAdv`,
  `cbcIndCca_adv_eq_one`: CBC mode over bit-vectors and the 1-decryption-query IND-CCA attack
  achieving advantage `1`.
- `ctrMode`, `ctrScheme`, `ctrScheme_correct`, `ctrIndCcaAdv`, `ctrIndCca_adv_eq_one`: CTR mode
  over bit-vectors and the 1-decryption-query IND-CCA attack achieving advantage `1`.

## Source correspondence
- `IndCpaAdversary`, `indCpaExp`, `indCpaAdv`: Algorithm `algo:ind-cpa` (`Exp^{ind-cpa-b}`).
- `IndCcaAdversary`, `indCcaExp`, `indCcaAdv`: Algorithm `algo:ind-cca` (`Exp^{ind-cca-b}`).
- `LorCpaAdversary`, `lorCpaExp`, `lorCpaAdv`, `LorCcaAdversary`, `lorCcaExp`, `lorCcaAdv`:
  Section 1.2 left-or-right experiments (`Exp^{lor-cpa-b}` and `Exp^{lor-cca-b}`).
- `cbcScheme`, `cbcIndCcaAdv`, `cbcIndCca_adv_eq_one`: Section 1.2 CBC 1-query IND-CCA attack.
- `ctrScheme`, `ctrIndCcaAdv`, `ctrIndCca_adv_eq_one`: Section 1.2 CTR 1-query IND-CCA attack.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04490

/-! ### Adaptive Oracle Programs -/

universe u v w

/-- A finite-depth adaptive oracle computation making queries in `Query`, receiving responses in
`Resp`, and terminating with a value in `Output`. -/
inductive OracleProg (Query : Type u) (Resp : Type v) (Output : Type w) :
    Type (max u v w) where
  /-- Terminate immediately with `out`. -/
  | pure : Output → OracleProg Query Resp Output
  /-- Issue oracle query `q` and continue adaptively with the oracle response. -/
  | query : Query → (Resp → OracleProg Query Resp Output) → OracleProg Query Resp Output

/-- Execute an adaptive oracle program against a stateless randomized oracle `O`. -/
noncomputable def OracleProg.run {Query Resp Output : Type*}
    (O : Query → PMF Resp) : OracleProg Query Resp Output → PMF Output
  | .pure out => PMF.pure out
  | .query q k => (O q).bind fun r ↦ (k r).run O

@[simp]
theorem OracleProg.run_pure {Query Resp Output : Type*}
    (O : Query → PMF Resp) (out : Output) :
    (OracleProg.pure out : OracleProg Query Resp Output).run O = PMF.pure out :=
  rfl

@[simp]
theorem OracleProg.run_query {Query Resp Output : Type*}
    (O : Query → PMF Resp) (q : Query) (k : Resp → OracleProg Query Resp Output) :
    (OracleProg.query q k).run O = (O q).bind fun r ↦ (k r).run O :=
  rfl

/-- Execute an adaptive oracle program against a stateful randomized oracle `O`, threading state
from an initial value `s` to the final state paired with the program output. -/
noncomputable def OracleProg.runWithState {Query Resp Output State : Type*}
    (O : State → Query → PMF (Resp × State)) :
    State → OracleProg Query Resp Output → PMF (Output × State)
  | s, .pure out => PMF.pure (out, s)
  | s, .query q k => (O s q).bind fun rs ↦ (k rs.1).runWithState O rs.2

@[simp]
theorem OracleProg.runWithState_pure {Query Resp Output State : Type*}
    (O : State → Query → PMF (Resp × State)) (s : State) (out : Output) :
    (OracleProg.pure out : OracleProg Query Resp Output).runWithState O s = PMF.pure (out, s) :=
  rfl

@[simp]
theorem OracleProg.runWithState_query {Query Resp Output State : Type*}
    (O : State → Query → PMF (Resp × State)) (s : State) (q : Query)
    (k : Resp → OracleProg Query Resp Output) :
    (OracleProg.query q k).runWithState O s =
      (O s q).bind fun rs ↦ (k rs.1).runWithState O rs.2 :=
  rfl

/-- Worst-case number of oracle queries made by `p` plus a continuation cost `cont` at leaves. -/
noncomputable def OracleProg.queryCountWith {Query Resp Output : Type*} (cont : Output → ℕ) :
    OracleProg Query Resp Output → ℕ
  | .pure out => cont out
  | .query _ k => 1 + ⨆ r, (k r).queryCountWith cont

@[simp]
theorem OracleProg.queryCountWith_pure {Query Resp Output : Type*}
    (cont : Output → ℕ) (out : Output) :
    (OracleProg.pure out : OracleProg Query Resp Output).queryCountWith cont = cont out :=
  rfl

@[simp]
theorem OracleProg.queryCountWith_query {Query Resp Output : Type*}
    (cont : Output → ℕ) (q : Query) (k : Resp → OracleProg Query Resp Output) :
    (OracleProg.query q k).queryCountWith cont = 1 + ⨆ r, (k r).queryCountWith cont :=
  rfl

/-- Worst-case number of oracle queries made by an adaptive oracle program. -/
noncomputable def OracleProg.queryCount {Query Resp Output : Type*}
    (p : OracleProg Query Resp Output) : ℕ :=
  p.queryCountWith fun _ ↦ 0

theorem OracleProg.queryCount_def {Query Resp Output : Type*}
    (p : OracleProg Query Resp Output) :
    p.queryCount = p.queryCountWith fun _ ↦ 0 :=
  rfl

@[simp]
theorem OracleProg.queryCount_pure {Query Resp Output : Type*} (out : Output) :
    (OracleProg.pure out : OracleProg Query Resp Output).queryCount = 0 :=
  rfl

@[simp]
theorem OracleProg.queryCount_query {Query Resp Output : Type*}
    (q : Query) (k : Resp → OracleProg Query Resp Output) :
    (OracleProg.query q k).queryCount = 1 + ⨆ r, (k r).queryCount :=
  rfl

/-- Worst-case number of left-branch (`Sum.inl`) queries made by `p` plus `cont` at leaves. -/
noncomputable def OracleProg.encQueriesWith {P C Resp Output : Type*} (cont : Output → ℕ) :
    OracleProg (P ⊕ C) Resp Output → ℕ
  | .pure out => cont out
  | .query (.inl _) k => 1 + ⨆ r, (k r).encQueriesWith cont
  | .query (.inr _) k => ⨆ r, (k r).encQueriesWith cont

@[simp]
theorem OracleProg.encQueriesWith_pure {P C Resp Output : Type*}
    (cont : Output → ℕ) (out : Output) :
    (OracleProg.pure out : OracleProg (P ⊕ C) Resp Output).encQueriesWith cont = cont out :=
  rfl

@[simp]
theorem OracleProg.encQueriesWith_inl {P C Resp Output : Type*}
    (cont : Output → ℕ) (m : P) (k : Resp → OracleProg (P ⊕ C) Resp Output) :
    (OracleProg.query (Sum.inl m) k).encQueriesWith cont =
      1 + ⨆ r, (k r).encQueriesWith cont :=
  rfl

@[simp]
theorem OracleProg.encQueriesWith_inr {P C Resp Output : Type*}
    (cont : Output → ℕ) (c : C) (k : Resp → OracleProg (P ⊕ C) Resp Output) :
    (OracleProg.query (Sum.inr c) k).encQueriesWith cont =
      ⨆ r, (k r).encQueriesWith cont :=
  rfl

/-- Worst-case number of encryption (`Sum.inl`) queries made by a two-oracle program. -/
noncomputable def OracleProg.encQueries {P C Resp Output : Type*}
    (p : OracleProg (P ⊕ C) Resp Output) : ℕ :=
  p.encQueriesWith fun _ ↦ 0

theorem OracleProg.encQueries_def {P C Resp Output : Type*}
    (p : OracleProg (P ⊕ C) Resp Output) :
    p.encQueries = p.encQueriesWith fun _ ↦ 0 :=
  rfl

@[simp]
theorem OracleProg.encQueries_pure {P C Resp Output : Type*} (out : Output) :
    (OracleProg.pure out : OracleProg (P ⊕ C) Resp Output).encQueries = 0 :=
  rfl

@[simp]
theorem OracleProg.encQueries_inl {P C Resp Output : Type*}
    (m : P) (k : Resp → OracleProg (P ⊕ C) Resp Output) :
    (OracleProg.query (Sum.inl m) k).encQueries = 1 + ⨆ r, (k r).encQueries :=
  rfl

@[simp]
theorem OracleProg.encQueries_inr {P C Resp Output : Type*}
    (c : C) (k : Resp → OracleProg (P ⊕ C) Resp Output) :
    (OracleProg.query (Sum.inr c) k).encQueries = ⨆ r, (k r).encQueries :=
  rfl

/-- Worst-case number of right-branch (`Sum.inr`) queries made by `p` plus `cont` at leaves. -/
noncomputable def OracleProg.decQueriesWith {P C Resp Output : Type*} (cont : Output → ℕ) :
    OracleProg (P ⊕ C) Resp Output → ℕ
  | .pure out => cont out
  | .query (.inl _) k => ⨆ r, (k r).decQueriesWith cont
  | .query (.inr _) k => 1 + ⨆ r, (k r).decQueriesWith cont

@[simp]
theorem OracleProg.decQueriesWith_pure {P C Resp Output : Type*}
    (cont : Output → ℕ) (out : Output) :
    (OracleProg.pure out : OracleProg (P ⊕ C) Resp Output).decQueriesWith cont = cont out :=
  rfl

@[simp]
theorem OracleProg.decQueriesWith_inl {P C Resp Output : Type*}
    (cont : Output → ℕ) (m : P) (k : Resp → OracleProg (P ⊕ C) Resp Output) :
    (OracleProg.query (Sum.inl m) k).decQueriesWith cont =
      ⨆ r, (k r).decQueriesWith cont :=
  rfl

@[simp]
theorem OracleProg.decQueriesWith_inr {P C Resp Output : Type*}
    (cont : Output → ℕ) (c : C) (k : Resp → OracleProg (P ⊕ C) Resp Output) :
    (OracleProg.query (Sum.inr c) k).decQueriesWith cont =
      1 + ⨆ r, (k r).decQueriesWith cont :=
  rfl

/-- Worst-case number of decryption (`Sum.inr`) queries made by a two-oracle program. -/
noncomputable def OracleProg.decQueries {P C Resp Output : Type*}
    (p : OracleProg (P ⊕ C) Resp Output) : ℕ :=
  p.decQueriesWith fun _ ↦ 0

theorem OracleProg.decQueries_def {P C Resp Output : Type*}
    (p : OracleProg (P ⊕ C) Resp Output) :
    p.decQueries = p.decQueriesWith fun _ ↦ 0 :=
  rfl

@[simp]
theorem OracleProg.decQueries_pure {P C Resp Output : Type*} (out : Output) :
    (OracleProg.pure out : OracleProg (P ⊕ C) Resp Output).decQueries = 0 :=
  rfl

@[simp]
theorem OracleProg.decQueries_inl {P C Resp Output : Type*}
    (m : P) (k : Resp → OracleProg (P ⊕ C) Resp Output) :
    (OracleProg.query (Sum.inl m) k).decQueries = ⨆ r, (k r).decQueries :=
  rfl

@[simp]
theorem OracleProg.decQueries_inr {P C Resp Output : Type*}
    (c : C) (k : Resp → OracleProg (P ⊕ C) Resp Output) :
    (OracleProg.query (Sum.inr c) k).decQueries = 1 + ⨆ r, (k r).decQueries :=
  rfl

/-! ### Symmetric Encryption Schemes -/

/-- A symmetric-key encryption scheme over key space `Key`, plaintext space `Plaintext`, and
ciphertext space `Ciphertext`. -/
@[ext]
structure SymmEncScheme (Key Plaintext Ciphertext : Type*) where
  /-- Key generation distribution. -/
  keygen : PMF Key
  /-- Randomized encryption algorithm mapping a key and plaintext to a ciphertext distribution. -/
  enc : Key → Plaintext → PMF Ciphertext
  /-- Deterministic decryption algorithm returning `none` on invalid ciphertexts. -/
  dec : Key → Ciphertext → Option Plaintext

/-- Correctness of a symmetric encryption scheme: every ciphertext in the support of `enc k m`
for a key `k` in the support of `keygen` decrypts back to `some m`. -/
def SymmEncScheme.Correct {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) : Prop :=
  ∀ k ∈ S.keygen.support, ∀ m c, c ∈ (S.enc k m).support → S.dec k c = some m

theorem SymmEncScheme.correct_def {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) :
    S.Correct ↔
      ∀ k ∈ S.keygen.support, ∀ m c, c ∈ (S.enc k m).support → S.dec k c = some m :=
  Iff.rfl

theorem SymmEncScheme.correct_iff {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) :
    S.Correct ↔
      ∀ k ∈ S.keygen.support, ∀ m c, c ∈ (S.enc k m).support → S.dec k c = some m :=
  Iff.rfl

/-! ### IND-CPA and IND-CCA Security Games -/

/-- A two-stage IND-CPA adversary with adaptive encryption-oracle access. Stage 1 outputs an
equal-length challenge plaintext pair `(x₀, x₁)` together with the Stage 2 distinguishing
continuation taking the challenge ciphertext. -/
@[ext]
structure IndCpaAdversary (Plaintext Ciphertext : Type*)
    (len : Plaintext → ℕ := fun _ ↦ 0) where
  /-- Stage 1 adaptive oracle computation returning the challenge pair and Stage 2 continuation. -/
  stage1 : OracleProg Plaintext Ciphertext
    ({p : Plaintext × Plaintext // len p.1 = len p.2} ×
      (Ciphertext → OracleProg Plaintext Ciphertext Bool))

/-- Worst-case number of encryption oracle queries made by an IND-CPA adversary across both
stages (excluding the challenge query). -/
noncomputable def IndCpaAdversary.encQueryBound {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : IndCpaAdversary Plaintext Ciphertext len) : ℕ :=
  A.stage1.queryCountWith fun x ↦ ⨆ cStar, (x.2 cStar).queryCount

theorem IndCpaAdversary.encQueryBound_def {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : IndCpaAdversary Plaintext Ciphertext len) :
    A.encQueryBound = A.stage1.queryCountWith fun x ↦ ⨆ cStar, (x.2 cStar).queryCount :=
  rfl

/-- The IND-CPA experiment `Exp^{ind-cpa-b}` for scheme `S`, length function `len`, challenge bit
`b`, and adversary `A`, returning the distribution over the adversary's output bit. -/
noncomputable def indCpaExp {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (b : Bool) (A : IndCpaAdversary Plaintext Ciphertext len) : PMF Bool :=
  S.keygen.bind fun k ↦
    (A.stage1.run (S.enc k)).bind fun ⟨challengePair, stage2⟩ ↦
      (S.enc k (if b then challengePair.1.2 else challengePair.1.1)).bind fun cStar ↦
        (stage2 cStar).run (S.enc k)

theorem indCpaExp_def {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (b : Bool) (A : IndCpaAdversary Plaintext Ciphertext len) :
    indCpaExp S len b A =
      S.keygen.bind fun k ↦
        (A.stage1.run (S.enc k)).bind fun ⟨challengePair, stage2⟩ ↦
          (S.enc k (if b then challengePair.1.2 else challengePair.1.1)).bind fun cStar ↦
            (stage2 cStar).run (S.enc k) :=
  rfl

/-- The IND-CPA distinguishing advantage of `A` against `S`. -/
noncomputable def indCpaAdv {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : IndCpaAdversary Plaintext Ciphertext len) : ℝ :=
  (indCpaExp S len true A true).toReal - (indCpaExp S len false A true).toReal

theorem indCpaAdv_def {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : IndCpaAdversary Plaintext Ciphertext len) :
    indCpaAdv S len A =
      (indCpaExp S len true A true).toReal - (indCpaExp S len false A true).toReal :=
  rfl

/-- A two-stage IND-CCA / IND-CCA2 adversary with adaptive access to both an encryption oracle
(`Sum.inl m`) and a decryption oracle (`Sum.inr c`). -/
@[ext]
structure IndCcaAdversary (Plaintext Ciphertext : Type*)
    (len : Plaintext → ℕ := fun _ ↦ 0) where
  /-- Stage 1 adaptive computation returning an equal-length challenge pair and Stage 2. -/
  stage1 : OracleProg
    (Plaintext ⊕ Ciphertext)
    (Ciphertext ⊕ Option Plaintext)
    ({p : Plaintext × Plaintext // len p.1 = len p.2} ×
      (Ciphertext → OracleProg (Plaintext ⊕ Ciphertext) (Ciphertext ⊕ Option Plaintext) Bool))

/-- Worst-case number of encryption oracle queries made by an IND-CCA adversary across both
stages (excluding the challenge query). -/
noncomputable def IndCcaAdversary.encQueryBound {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : IndCcaAdversary Plaintext Ciphertext len) : ℕ :=
  A.stage1.encQueriesWith fun x ↦ ⨆ cStar, (x.2 cStar).encQueries

theorem IndCcaAdversary.encQueryBound_def {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : IndCcaAdversary Plaintext Ciphertext len) :
    A.encQueryBound = A.stage1.encQueriesWith fun x ↦ ⨆ cStar, (x.2 cStar).encQueries :=
  rfl

/-- Worst-case number of decryption oracle queries made by an IND-CCA adversary across both
stages. -/
noncomputable def IndCcaAdversary.decQueryBound {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : IndCcaAdversary Plaintext Ciphertext len) : ℕ :=
  A.stage1.decQueriesWith fun x ↦ ⨆ cStar, (x.2 cStar).decQueries

theorem IndCcaAdversary.decQueryBound_def {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : IndCcaAdversary Plaintext Ciphertext len) :
    A.decQueryBound = A.stage1.decQueriesWith fun x ↦ ⨆ cStar, (x.2 cStar).decQueries :=
  rfl

/-- Stateful IND-CCA oracle recording every encryption-oracle output `c` in `encOutputs` and
returning `none` for decryption queries on elements of `encOutputs`. -/
noncomputable def ccaOracle {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (k : Key)
    (encOutputs : Finset Ciphertext) :
    Plaintext ⊕ Ciphertext → PMF ((Ciphertext ⊕ Option Plaintext) × Finset Ciphertext)
  | .inl m =>
    have : DecidableEq Ciphertext := Classical.typeDecidableEq Ciphertext
    (S.enc k m).map fun c ↦ (Sum.inl c, insert c encOutputs)
  | .inr c =>
    have : DecidableEq Ciphertext := Classical.typeDecidableEq Ciphertext
    if c ∈ encOutputs then
      PMF.pure (Sum.inr none, encOutputs)
    else
      PMF.pure (Sum.inr (S.dec k c), encOutputs)

@[simp]
theorem ccaOracle_inl {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (k : Key)
    (encOutputs : Finset Ciphertext) (m : Plaintext) :
    ccaOracle S k encOutputs (.inl m) =
      have : DecidableEq Ciphertext := Classical.typeDecidableEq Ciphertext
      (S.enc k m).map fun c ↦ (Sum.inl c, insert c encOutputs) :=
  rfl

@[simp]
theorem ccaOracle_inr {Key Plaintext Ciphertext : Type*} [DecidableEq Ciphertext]
    (S : SymmEncScheme Key Plaintext Ciphertext) (k : Key)
    (encOutputs : Finset Ciphertext) (c : Ciphertext) :
    ccaOracle S k encOutputs (.inr c) =
      if c ∈ encOutputs then
        PMF.pure (Sum.inr none, encOutputs)
      else
        PMF.pure (Sum.inr (S.dec k c), encOutputs) := by
  dsimp only [ccaOracle]
  split_ifs <;> rfl

/-- The IND-CCA / IND-CCA2 experiment `Exp^{ind-cca-b}` for scheme `S`, length function `len`,
challenge bit `b`, and adversary `A`. Tracks `encOutputs : Finset Ciphertext` (initialized with
`{cStar}` after challenge encryption together with any encryption-oracle outputs) so decryption
queries on elements of `encOutputs` return `none`. -/
noncomputable def indCcaExp {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (b : Bool) (A : IndCcaAdversary Plaintext Ciphertext len) : PMF Bool :=
  have : DecidableEq Ciphertext := Classical.typeDecidableEq Ciphertext
  S.keygen.bind fun k ↦
    (A.stage1.runWithState (ccaOracle S k) ∅).bind fun ⟨⟨challengePair, stage2⟩, encOutputs⟩ ↦
      (S.enc k (if b then challengePair.1.2 else challengePair.1.1)).bind fun cStar ↦
        ((stage2 cStar).runWithState (ccaOracle S k) (insert cStar encOutputs)).map Prod.fst

theorem indCcaExp_def {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (b : Bool) (A : IndCcaAdversary Plaintext Ciphertext len) :
    indCcaExp S len b A =
      have : DecidableEq Ciphertext := Classical.typeDecidableEq Ciphertext
      S.keygen.bind fun k ↦
        (A.stage1.runWithState (ccaOracle S k) ∅).bind
          fun ⟨⟨challengePair, stage2⟩, encOutputs⟩ ↦
            (S.enc k (if b then challengePair.1.2 else challengePair.1.1)).bind fun cStar ↦
              ((stage2 cStar).runWithState (ccaOracle S k) (insert cStar encOutputs)).map
                Prod.fst :=
  rfl

/-- The IND-CCA / IND-CCA2 distinguishing advantage of `A` against `S`. -/
noncomputable def indCcaAdv {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : IndCcaAdversary Plaintext Ciphertext len) : ℝ :=
  (indCcaExp S len true A true).toReal - (indCcaExp S len false A true).toReal

theorem indCcaAdv_def {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : IndCcaAdversary Plaintext Ciphertext len) :
    indCcaAdv S len A =
      (indCcaExp S len true A true).toReal - (indCcaExp S len false A true).toReal :=
  rfl

/-! ### LOR-CPA and LOR-CCA Security Games -/

/-- A Left-or-Right CPA adversary querying a left-or-right encryption oracle `LR(x₀, x₁, b)` on
equal-length plaintext pairs. -/
@[ext]
structure LorCpaAdversary (Plaintext Ciphertext : Type*)
    (len : Plaintext → ℕ := fun _ ↦ 0) where
  /-- Adaptive oracle computation outputting a guess bit. -/
  prog : OracleProg {p : Plaintext × Plaintext // len p.1 = len p.2} Ciphertext Bool

/-- Worst-case number of left-or-right encryption queries made by a LOR-CPA adversary. -/
noncomputable def LorCpaAdversary.encQueryBound {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : LorCpaAdversary Plaintext Ciphertext len) : ℕ :=
  A.prog.queryCount

theorem LorCpaAdversary.encQueryBound_def {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : LorCpaAdversary Plaintext Ciphertext len) :
    A.encQueryBound = A.prog.queryCount :=
  rfl

/-- The LOR-CPA experiment `Exp^{lor-cpa-b}` for scheme `S`, length function `len`, challenge bit
`b`, and adversary `A`. -/
noncomputable def lorCpaExp {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (b : Bool) (A : LorCpaAdversary Plaintext Ciphertext len) : PMF Bool :=
  S.keygen.bind fun k ↦
    A.prog.run fun p ↦ S.enc k (if b then p.1.2 else p.1.1)

theorem lorCpaExp_def {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (b : Bool) (A : LorCpaAdversary Plaintext Ciphertext len) :
    lorCpaExp S len b A =
      S.keygen.bind fun k ↦
        A.prog.run fun p ↦ S.enc k (if b then p.1.2 else p.1.1) :=
  rfl

/-- The LOR-CPA distinguishing advantage of `A` against `S`. -/
noncomputable def lorCpaAdv {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : LorCpaAdversary Plaintext Ciphertext len) : ℝ :=
  (lorCpaExp S len true A true).toReal - (lorCpaExp S len false A true).toReal

theorem lorCpaAdv_def {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : LorCpaAdversary Plaintext Ciphertext len) :
    lorCpaAdv S len A =
      (lorCpaExp S len true A true).toReal - (lorCpaExp S len false A true).toReal :=
  rfl

/-- A Left-or-Right CCA adversary with adaptive access to both a left-or-right encryption oracle
`LR(x₀, x₁, b)` (`Sum.inl p`) and a decryption oracle (`Sum.inr c`). -/
@[ext]
structure LorCcaAdversary (Plaintext Ciphertext : Type*)
    (len : Plaintext → ℕ := fun _ ↦ 0) where
  /-- Adaptive oracle computation outputting a guess bit. -/
  prog : OracleProg
    ({p : Plaintext × Plaintext // len p.1 = len p.2} ⊕ Ciphertext)
    (Ciphertext ⊕ Option Plaintext)
    Bool

/-- Worst-case number of left-or-right encryption queries made by a LOR-CCA adversary. -/
noncomputable def LorCcaAdversary.encQueryBound {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : LorCcaAdversary Plaintext Ciphertext len) : ℕ :=
  A.prog.encQueries

theorem LorCcaAdversary.encQueryBound_def {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : LorCcaAdversary Plaintext Ciphertext len) :
    A.encQueryBound = A.prog.encQueries :=
  rfl

/-- Worst-case number of decryption queries made by a LOR-CCA adversary. -/
noncomputable def LorCcaAdversary.decQueryBound {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : LorCcaAdversary Plaintext Ciphertext len) : ℕ :=
  A.prog.decQueries

theorem LorCcaAdversary.decQueryBound_def {Plaintext Ciphertext : Type*}
    {len : Plaintext → ℕ} (A : LorCcaAdversary Plaintext Ciphertext len) :
    A.decQueryBound = A.prog.decQueries :=
  rfl

/-- Stateful LOR-CCA oracle answering left-or-right encryption queries `LR(x₀, x₁, b)` while
recording all returned ciphertexts in `encOutputs` and returning `none` for decryption queries on
elements of `encOutputs`. -/
noncomputable def lorCcaOracle {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (k : Key) (b : Bool) (encOutputs : Finset Ciphertext) :
    ({p : Plaintext × Plaintext // len p.1 = len p.2} ⊕ Ciphertext) →
      PMF ((Ciphertext ⊕ Option Plaintext) × Finset Ciphertext)
  | .inl p =>
    have : DecidableEq Ciphertext := Classical.typeDecidableEq Ciphertext
    (S.enc k (if b then p.1.2 else p.1.1)).map fun c ↦
      (Sum.inl c, insert c encOutputs)
  | .inr c =>
    have : DecidableEq Ciphertext := Classical.typeDecidableEq Ciphertext
    if c ∈ encOutputs then
      PMF.pure (Sum.inr none, encOutputs)
    else
      PMF.pure (Sum.inr (S.dec k c), encOutputs)

@[simp]
theorem lorCcaOracle_inl {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (k : Key) (b : Bool) (encOutputs : Finset Ciphertext)
    (p : {p : Plaintext × Plaintext // len p.1 = len p.2}) :
    lorCcaOracle S len k b encOutputs (.inl p) =
      have : DecidableEq Ciphertext := Classical.typeDecidableEq Ciphertext
      (S.enc k (if b then p.1.2 else p.1.1)).map fun c ↦
        (Sum.inl c, insert c encOutputs) :=
  rfl

@[simp]
theorem lorCcaOracle_inr {Key Plaintext Ciphertext : Type*} [DecidableEq Ciphertext]
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (k : Key) (b : Bool) (encOutputs : Finset Ciphertext) (c : Ciphertext) :
    lorCcaOracle S len k b encOutputs (.inr c) =
      if c ∈ encOutputs then
        PMF.pure (Sum.inr none, encOutputs)
      else
        PMF.pure (Sum.inr (S.dec k c), encOutputs) := by
  dsimp only [lorCcaOracle]
  split_ifs <;> rfl

/-- The LOR-CCA experiment `Exp^{lor-cca-b}` for scheme `S`, length function `len`, challenge bit
`b`, and adversary `A`, excluding any ciphertext previously returned by the left-or-right
encryption oracle from decryption queries. -/
noncomputable def lorCcaExp {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (b : Bool) (A : LorCcaAdversary Plaintext Ciphertext len) : PMF Bool :=
  S.keygen.bind fun k ↦
    (A.prog.runWithState (lorCcaOracle S len k b) ∅).map Prod.fst

theorem lorCcaExp_def {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (b : Bool) (A : LorCcaAdversary Plaintext Ciphertext len) :
    lorCcaExp S len b A =
      S.keygen.bind fun k ↦
        (A.prog.runWithState (lorCcaOracle S len k b) ∅).map Prod.fst :=
  rfl

/-- The LOR-CCA distinguishing advantage of `A` against `S`. -/
noncomputable def lorCcaAdv {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : LorCcaAdversary Plaintext Ciphertext len) : ℝ :=
  (lorCcaExp S len true A true).toReal - (lorCcaExp S len false A true).toReal

theorem lorCcaAdv_def {Key Plaintext Ciphertext : Type*}
    (S : SymmEncScheme Key Plaintext Ciphertext) (len : Plaintext → ℕ)
    (A : LorCcaAdversary Plaintext Ciphertext len) :
    lorCcaAdv S len A =
      (lorCcaExp S len true A true).toReal - (lorCcaExp S len false A true).toReal :=
  rfl

/-! ### Block Ciphers, CBC Mode, and CTR Mode 1-Query IND-CCA Attacks -/

/-- A keyed permutation family (block cipher) with key space `Key` and block space `Block`. -/
@[ext]
structure BlockCipher (Key Block : Type*) where
  /-- Forward block permutation under key `k`. -/
  enc : Key → Block → Block
  /-- Inverse block permutation under key `k`. -/
  dec : Key → Block → Block
  /-- Left-inverse identity: decrypting an encrypted block recovers the input block. -/
  dec_enc : ∀ k x, dec k (enc k x) = x
  /-- Right-inverse identity: encrypting a decrypted block recovers the ciphertext block. -/
  enc_dec : ∀ k y, enc k (dec k y) = y

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 a

private lemma xor_cancel_right {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  ext i
  rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]

private lemma xor_cancel_mid {n : ℕ} (a b c : Fin n → ZMod 2) :
    (a + b) + (b + c) = a + c := by
  rw [← add_assoc, xor_cancel_right]

/-- The key-XOR block cipher over `n`-bit vectors `Fin n → ZMod 2`. -/
def xorBlockCipher (n : ℕ) : BlockCipher (Fin n → ZMod 2) (Fin n → ZMod 2) where
  enc k x := x + k
  dec k y := y + k
  dec_enc k x := by
    ext i
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [Pi.add_apply, Pi.add_apply, add_assoc, h2, add_zero]
  enc_dec k y := by
    ext i
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [Pi.add_apply, Pi.add_apply, add_assoc, h2, add_zero]

@[simp]
theorem xorBlockCipher_enc (n : ℕ) (k x : Fin n → ZMod 2) :
    (xorBlockCipher n).enc k x = x + k :=
  rfl

@[simp]
theorem xorBlockCipher_dec (n : ℕ) (k y : Fin n → ZMod 2) :
    (xorBlockCipher n).dec k y = y + k :=
  rfl

/-- The first standard basis vector `e₀ : Fin n → ZMod 2` for `n ≥ 1`, having `1` in coordinate
`0` and `0` elsewhere. -/
def basis0 (n : ℕ) (hn : n ≥ 1) : Fin n → ZMod 2 :=
  fun i ↦ if i = ⟨0, hn⟩ then 1 else 0

@[simp]
theorem basis0_self (n : ℕ) (hn : n ≥ 1) : basis0 n hn ⟨0, hn⟩ = 1 :=
  ite_eq_left rfl

@[simp]
theorem basis0_of_ne {n : ℕ} (hn : n ≥ 1) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    basis0 n hn i = 0 :=
  ite_eq_right hi

private lemma basis0_ne_zero (n : ℕ) (hn : n ≥ 1) : basis0 n hn ≠ 0 := by
  intro h
  have h0 := congr_fun h ⟨0, hn⟩
  rw [basis0_self, Pi.zero_apply] at h0
  exact one_ne_zero h0

private lemma add_basis0_ne_self {n : ℕ} (hn : n ≥ 1) (x : Fin n → ZMod 2) :
    x + basis0 n hn ≠ x := by
  intro h
  have h0 := congr_fun h ⟨0, hn⟩
  rw [Pi.add_apply, basis0_self] at h0
  have hne : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  exact hne (x ⟨0, hn⟩) h0

/-- Uniform probability distribution on `n`-bit vectors `Fin n → ZMod 2` for `n ≥ 1`. -/
noncomputable def uniformBlockPMF (n : ℕ) (hn : n ≥ 1) : PMF (Fin n → ZMod 2) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (Fin n → ZMod 2) : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : 2 ≤ Fintype.card (Fin n → ZMod 2) := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact pow_le_pow_right₀ (a := 2) (by omega) hn
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _))

@[simp]
theorem uniformBlockPMF_apply (n : ℕ) (hn : n ≥ 1) (x : Fin n → ZMod 2) :
    uniformBlockPMF n hn x = (Fintype.card (Fin n → ZMod 2) : ENNReal)⁻¹ :=
  rfl

/-- Single-block CBC encryption mode with random `IV ∈ Fin n → ZMod 2` and block cipher `E`.
Encrypts `m` as `(IV, E.enc k (m + IV))`. -/
noncomputable def cbcMode {Key : Type*} (keygen : PMF Key) (n : ℕ) (hn : n ≥ 1)
    (E : BlockCipher Key (Fin n → ZMod 2)) :
    SymmEncScheme Key (Fin n → ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  keygen := keygen
  enc k m := (uniformBlockPMF n hn).map fun iv ↦ (iv, E.enc k (m + iv))
  dec k c := some (E.dec k c.2 + c.1)

@[simp]
theorem cbcMode_keygen {Key : Type*} (keygen : PMF Key) (n : ℕ) (hn : n ≥ 1)
    (E : BlockCipher Key (Fin n → ZMod 2)) :
    (cbcMode keygen n hn E).keygen = keygen :=
  rfl

@[simp]
theorem cbcMode_enc {Key : Type*} (keygen : PMF Key) (n : ℕ) (hn : n ≥ 1)
    (E : BlockCipher Key (Fin n → ZMod 2)) (k : Key) (m : Fin n → ZMod 2) :
    (cbcMode keygen n hn E).enc k m =
      (uniformBlockPMF n hn).map fun iv ↦ (iv, E.enc k (m + iv)) :=
  rfl

@[simp]
theorem cbcMode_dec {Key : Type*} (keygen : PMF Key) (n : ℕ) (hn : n ≥ 1)
    (E : BlockCipher Key (Fin n → ZMod 2)) (k : Key)
    (c : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (cbcMode keygen n hn E).dec k c = some (E.dec k c.2 + c.1) :=
  rfl

/-- Correctness of `cbcMode` for any key distribution and any block cipher `E`. -/
theorem cbcMode_correct {Key : Type*} (keygen : PMF Key) (n : ℕ) (hn : n ≥ 1)
    (E : BlockCipher Key (Fin n → ZMod 2)) :
    (cbcMode keygen n hn E).Correct := by
  intro k _ m c hc
  rw [cbcMode_enc, PMF.mem_support_map_iff] at hc
  rcases hc with ⟨iv, _, rfl⟩
  simp only [cbcMode_dec, E.dec_enc, xor_cancel_right]

/-- Explicit 1-decryption-query IND-CCA adversary against `cbcMode` that chooses challenge
plaintexts `(0, basis0 n hn)` and flips bit `0` of the challenge `IV`. -/
def cbcModeIndCcaAdv (n : ℕ) (hn : n ≥ 1) :
    IndCcaAdversary (Fin n → ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) (fun _ ↦ n) where
  stage1 :=
    OracleProg.pure
      (⟨(0, basis0 n hn), rfl⟩, fun cStar ↦
        OracleProg.query (Sum.inr (cStar.1 + basis0 n hn, cStar.2)) fun resp ↦
          OracleProg.pure <|
            match resp with
            | .inl _ => false
            | .inr none => false
            | .inr (some m') => decide (m' + basis0 n hn = basis0 n hn))

private lemma cbcMode_indCcaExp_eq {Key : Type*} (keygen : PMF Key) (n : ℕ) (hn : n ≥ 1)
    (E : BlockCipher Key (Fin n → ZMod 2)) (b : Bool) :
    indCcaExp (cbcMode keygen n hn E) (fun _ ↦ n) b (cbcModeIndCcaAdv n hn) = PMF.pure b := by
  classical
  rw [indCcaExp_def]
  have hinner : ∀ (key : Key) (iv : Fin n → ZMod 2),
      let cStar := (iv, E.enc key ((if b then basis0 n hn else 0) + iv))
      ((OracleProg.query (Sum.inr (cStar.1 + basis0 n hn, cStar.2)) fun resp ↦
          OracleProg.pure (match resp with
            | .inl _ => false
            | .inr none => false
            | .inr (some m') => decide (m' + basis0 n hn = basis0 n hn))).runWithState
        (ccaOracle (cbcMode keygen n hn E) key) (insert cStar ∅)).map Prod.fst =
        PMF.pure b := by
    intro key iv cStar
    have hnotmem : (cStar.1 + basis0 n hn, cStar.2) ∉ (insert cStar ∅ :
        Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmem
      · exact add_basis0_ne_self hn iv (Prod.ext_iff.mp heq).1
      · exact Finset.notMem_empty _ hmem
    rw [OracleProg.runWithState_query, ccaOracle_inr, ite_eq_right hnotmem, PMF.pure_bind,
      OracleProg.runWithState_pure, PMF.pure_map]
    simp only [cbcMode_dec, cStar, E.dec_enc]
    rw [xor_cancel_mid, xor_cancel_right]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [decide_eq_false (basis0_ne_zero n hn).symm]
    · simp only [↓reduceIte]
      rfl
  simp only [cbcModeIndCcaAdv, OracleProg.runWithState_pure, PMF.pure_bind]
  refine (PMF.bind_const keygen (PMF.pure b)).symm ▸ ?_
  congr 1
  funext key
  rw [cbcMode_enc, PMF.bind_map]
  refine (PMF.bind_const (uniformBlockPMF n hn) (PMF.pure b)).symm ▸ ?_
  congr 1
  funext iv
  exact hinner key iv

/-- Goldwasser–Bellare 1-query IND-CCA attack against `cbcMode`: for any key distribution and any
block cipher over `Fin n → ZMod 2` (`n ≥ 1`), `cbcModeIndCcaAdv n hn` achieves advantage `1`. -/
theorem cbcMode_indCca_adv_eq_one {Key : Type*} (keygen : PMF Key) (n : ℕ) (hn : n ≥ 1)
    (E : BlockCipher Key (Fin n → ZMod 2)) :
    indCcaAdv (cbcMode keygen n hn E) (fun _ ↦ n) (cbcModeIndCcaAdv n hn) = 1 := by
  rw [indCcaAdv_def, cbcMode_indCcaExp_eq, cbcMode_indCcaExp_eq]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, Bool.true_eq_false,
    ENNReal.toReal_zero, sub_zero]

/-- Concrete CBC symmetric encryption scheme over `Fin n → ZMod 2` (`n ≥ 1`) instantiated with
`xorBlockCipher n`. -/
noncomputable def cbcScheme (n : ℕ) (hn : n ≥ 1) :
    SymmEncScheme (Fin n → ZMod 2) (Fin n → ZMod 2)
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  cbcMode (uniformBlockPMF n hn) n hn (xorBlockCipher n)

/-- Correctness of the concrete CBC scheme `cbcScheme n hn`. -/
theorem cbcScheme_correct (n : ℕ) (hn : n ≥ 1) : (cbcScheme n hn).Correct :=
  cbcMode_correct (uniformBlockPMF n hn) n hn (xorBlockCipher n)

/-- Explicit 1-decryption-query IND-CCA adversary against `cbcScheme n hn` flipping bit `0` of
the challenge `IV`. -/
def cbcIndCcaAdv (n : ℕ) (hn : n ≥ 1) :
    IndCcaAdversary (Fin n → ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) (fun _ ↦ n) :=
  cbcModeIndCcaAdv n hn

/-- `cbcIndCcaAdv n hn` makes `0` extra encryption queries. -/
theorem cbcIndCcaAdv_encQueryBound (n : ℕ) (hn : n ≥ 1) :
    (cbcIndCcaAdv n hn).encQueryBound = 0 := by
  simp only [cbcIndCcaAdv, cbcModeIndCcaAdv, IndCcaAdversary.encQueryBound,
    OracleProg.encQueriesWith_pure, OracleProg.encQueries_inr, OracleProg.encQueries_pure,
    ciSup_const]

/-- `cbcIndCcaAdv n hn` makes `1` decryption query. -/
theorem cbcIndCcaAdv_decQueryBound (n : ℕ) (hn : n ≥ 1) :
    (cbcIndCcaAdv n hn).decQueryBound = 1 := by
  simp only [cbcIndCcaAdv, cbcModeIndCcaAdv, IndCcaAdversary.decQueryBound,
    OracleProg.decQueriesWith_pure, OracleProg.decQueries_inr, OracleProg.decQueries_pure,
    ciSup_const, add_zero]

/-- The 1-decryption-query adversary `cbcIndCcaAdv n hn` achieves IND-CCA advantage `1` against
`cbcScheme n hn`. -/
theorem cbcIndCca_adv_eq_one (n : ℕ) (hn : n ≥ 1) :
    indCcaAdv (cbcScheme n hn) (fun _ ↦ n) (cbcIndCcaAdv n hn) = 1 :=
  cbcMode_indCca_adv_eq_one (uniformBlockPMF n hn) n hn (xorBlockCipher n)

/-- Single-block CTR encryption mode with random counter `ctr ∈ Fin n → ZMod 2` and keyed
function family `F : Key → (Fin n → ZMod 2) → (Fin l → ZMod 2)`. Encrypts `m` as
`(ctr, F k ctr + m)`. -/
noncomputable def ctrMode {Key : Type*} (keygen : PMF Key) (n l : ℕ) (hn : n ≥ 1)
    (F : Key → (Fin n → ZMod 2) → (Fin l → ZMod 2)) :
    SymmEncScheme Key (Fin l → ZMod 2) ((Fin n → ZMod 2) × (Fin l → ZMod 2)) where
  keygen := keygen
  enc k m := (uniformBlockPMF n hn).map fun ctr ↦ (ctr, F k ctr + m)
  dec k c := some (c.2 + F k c.1)

@[simp]
theorem ctrMode_keygen {Key : Type*} (keygen : PMF Key) (n l : ℕ) (hn : n ≥ 1)
    (F : Key → (Fin n → ZMod 2) → (Fin l → ZMod 2)) :
    (ctrMode keygen n l hn F).keygen = keygen :=
  rfl

@[simp]
theorem ctrMode_enc {Key : Type*} (keygen : PMF Key) (n l : ℕ) (hn : n ≥ 1)
    (F : Key → (Fin n → ZMod 2) → (Fin l → ZMod 2)) (k : Key) (m : Fin l → ZMod 2) :
    (ctrMode keygen n l hn F).enc k m =
      (uniformBlockPMF n hn).map fun ctr ↦ (ctr, F k ctr + m) :=
  rfl

@[simp]
theorem ctrMode_dec {Key : Type*} (keygen : PMF Key) (n l : ℕ) (hn : n ≥ 1)
    (F : Key → (Fin n → ZMod 2) → (Fin l → ZMod 2)) (k : Key)
    (c : (Fin n → ZMod 2) × (Fin l → ZMod 2)) :
    (ctrMode keygen n l hn F).dec k c = some (c.2 + F k c.1) :=
  rfl

/-- Correctness of `ctrMode` for any key distribution and any keyed function family `F`. -/
theorem ctrMode_correct {Key : Type*} (keygen : PMF Key) (n l : ℕ) (hn : n ≥ 1)
    (F : Key → (Fin n → ZMod 2) → (Fin l → ZMod 2)) :
    (ctrMode keygen n l hn F).Correct := by
  intro k _ m c hc
  rw [ctrMode_enc, PMF.mem_support_map_iff] at hc
  rcases hc with ⟨ctr, _, rfl⟩
  simp only [ctrMode_dec]
  rw [add_comm (F k ctr) m, xor_cancel_right]

/-- Explicit 1-decryption-query IND-CCA adversary against `ctrMode` that chooses challenge
plaintexts `(0, basis0 l hl)` and flips bit `0` of the ciphertext payload block `c₁`. -/
def ctrModeIndCcaAdv (n l : ℕ) (hl : l ≥ 1) :
    IndCcaAdversary (Fin l → ZMod 2) ((Fin n → ZMod 2) × (Fin l → ZMod 2)) (fun _ ↦ l) where
  stage1 :=
    OracleProg.pure
      (⟨(0, basis0 l hl), rfl⟩, fun cStar ↦
        OracleProg.query (Sum.inr (cStar.1, cStar.2 + basis0 l hl)) fun resp ↦
          OracleProg.pure <|
            match resp with
            | .inl _ => false
            | .inr none => false
            | .inr (some m') => decide (m' + basis0 l hl = basis0 l hl))

private lemma ctrMode_indCcaExp_eq {Key : Type*} (keygen : PMF Key) (n l : ℕ) (hn : n ≥ 1)
    (hl : l ≥ 1) (F : Key → (Fin n → ZMod 2) → (Fin l → ZMod 2)) (b : Bool) :
    indCcaExp (ctrMode keygen n l hn F) (fun _ ↦ l) b (ctrModeIndCcaAdv n l hl) =
      PMF.pure b := by
  classical
  rw [indCcaExp_def]
  have hinner : ∀ (key : Key) (ctr : Fin n → ZMod 2),
      let cStar := (ctr, F key ctr + (if b then basis0 l hl else 0))
      ((OracleProg.query (Sum.inr (cStar.1, cStar.2 + basis0 l hl)) fun resp ↦
          OracleProg.pure (match resp with
            | .inl _ => false
            | .inr none => false
            | .inr (some m') => decide (m' + basis0 l hl = basis0 l hl))).runWithState
        (ccaOracle (ctrMode keygen n l hn F) key) (insert cStar ∅)).map Prod.fst =
        PMF.pure b := by
    intro key ctr cStar
    have hnotmem : (cStar.1, cStar.2 + basis0 l hl) ∉ (insert cStar ∅ :
        Finset ((Fin n → ZMod 2) × (Fin l → ZMod 2))) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmem
      · exact add_basis0_ne_self hl (F key ctr + (if b then basis0 l hl else 0))
          (Prod.ext_iff.mp heq).2
      · exact Finset.notMem_empty _ hmem
    rw [OracleProg.runWithState_query, ccaOracle_inr, ite_eq_right hnotmem, PMF.pure_bind,
      OracleProg.runWithState_pure, PMF.pure_map]
    simp only [ctrMode_dec, cStar]
    have hdec : (F key ctr + (if b then basis0 l hl else 0) + basis0 l hl) + F key ctr =
        (if b then basis0 l hl else 0) + basis0 l hl := by
      rw [add_assoc (F key ctr), add_comm (F key ctr), xor_cancel_right]
    rw [hdec, xor_cancel_right]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [decide_eq_false (basis0_ne_zero l hl).symm]
    · simp only [↓reduceIte]
      rfl
  simp only [ctrModeIndCcaAdv, OracleProg.runWithState_pure, PMF.pure_bind]
  refine (PMF.bind_const keygen (PMF.pure b)).symm ▸ ?_
  congr 1
  funext key
  rw [ctrMode_enc, PMF.bind_map]
  refine (PMF.bind_const (uniformBlockPMF n hn) (PMF.pure b)).symm ▸ ?_
  congr 1
  funext ctr
  exact hinner key ctr

/-- Goldwasser–Bellare 1-query IND-CCA attack against `ctrMode`: for any key distribution and any
keyed function family `F : Key → (Fin n → ZMod 2) → (Fin l → ZMod 2)` (`n ≥ 1`, `l ≥ 1`),
`ctrModeIndCcaAdv n l hl` achieves advantage `1`. -/
theorem ctrMode_indCca_adv_eq_one {Key : Type*} (keygen : PMF Key) (n l : ℕ) (hn : n ≥ 1)
    (hl : l ≥ 1) (F : Key → (Fin n → ZMod 2) → (Fin l → ZMod 2)) :
    indCcaAdv (ctrMode keygen n l hn F) (fun _ ↦ l) (ctrModeIndCcaAdv n l hl) = 1 := by
  rw [indCcaAdv_def, ctrMode_indCcaExp_eq, ctrMode_indCcaExp_eq]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, Bool.true_eq_false,
    ENNReal.toReal_zero, sub_zero]

/-- Concrete CTR symmetric encryption scheme over `Fin n → ZMod 2` (`n ≥ 1`). -/
noncomputable def ctrScheme (n : ℕ) (hn : n ≥ 1) :
    SymmEncScheme (Fin n → ZMod 2) (Fin n → ZMod 2)
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  ctrMode (uniformBlockPMF n hn) n n hn (fun k ctr ↦ ctr + k)

/-- Correctness of the concrete CTR scheme `ctrScheme n hn`. -/
theorem ctrScheme_correct (n : ℕ) (hn : n ≥ 1) : (ctrScheme n hn).Correct :=
  ctrMode_correct (uniformBlockPMF n hn) n n hn (fun k ctr ↦ ctr + k)

/-- Explicit 1-decryption-query IND-CCA adversary against `ctrScheme n hn` flipping bit `0` of
ciphertext block `c₁`. -/
def ctrIndCcaAdv (n : ℕ) (hn : n ≥ 1) :
    IndCcaAdversary (Fin n → ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) (fun _ ↦ n) :=
  ctrModeIndCcaAdv n n hn

/-- `ctrIndCcaAdv n hn` makes `0` extra encryption queries. -/
theorem ctrIndCcaAdv_encQueryBound (n : ℕ) (hn : n ≥ 1) :
    (ctrIndCcaAdv n hn).encQueryBound = 0 := by
  simp only [ctrIndCcaAdv, ctrModeIndCcaAdv, IndCcaAdversary.encQueryBound,
    OracleProg.encQueriesWith_pure, OracleProg.encQueries_inr, OracleProg.encQueries_pure,
    ciSup_const]

/-- `ctrIndCcaAdv n hn` makes `1` decryption query. -/
theorem ctrIndCcaAdv_decQueryBound (n : ℕ) (hn : n ≥ 1) :
    (ctrIndCcaAdv n hn).decQueryBound = 1 := by
  simp only [ctrIndCcaAdv, ctrModeIndCcaAdv, IndCcaAdversary.decQueryBound,
    OracleProg.decQueriesWith_pure, OracleProg.decQueries_inr, OracleProg.decQueries_pure,
    ciSup_const, add_zero]

/-- The 1-decryption-query adversary `ctrIndCcaAdv n hn` achieves IND-CCA advantage `1` against
`ctrScheme n hn`. -/
theorem ctrIndCca_adv_eq_one (n : ℕ) (hn : n ≥ 1) :
    indCcaAdv (ctrScheme n hn) (fun _ ↦ n) (ctrIndCcaAdv n hn) = 1 :=
  ctrMode_indCca_adv_eq_one (uniformBlockPMF n hn) n n hn hn (fun k ctr ↦ ctr + k)

end Papers.arxiv_2408_04490
