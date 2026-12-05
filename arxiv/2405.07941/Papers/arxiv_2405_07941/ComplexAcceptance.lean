module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Dzianis Kanonik, Kateryna Kuznetsova, Oleksandr Domin, "Efficient and Universal
   Merkle Tree Inclusion Proofs via OR Aggregation", arXiv:2405.07941,
   https://arxiv.org/abs/2405.07941, DOI: https://doi.org/10.3390/cryptography8030028. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import Papers.arxiv_2405_07941.Defs
import Mathlib.Data.Finset.Basic

/-!
# Complex AND/OR Acceptance Functions & Zero-Knowledge Realization (`arXiv:2405.07941`, §4.2)

This module formalizes Section 4.2 (*"Extending the technique to new applications"*) of Kuznetsov
et al., *"Efficient and Universal Merkle Tree Inclusion Proofs via OR Aggregation"*
(`arXiv:2405.07941`), showing how nesting AND and OR proof aggregation yields arbitrary monotone
acceptance functions and genuine zero-knowledge protocols.

## Main definitions

* `formulaAccessStructure`: every `Cslib.Circuits.Boolean.PosFormula n` induces a monotone
  `Cslib.Crypto.Protocols.SecretSharing.AccessStructure (Fin n)`.
* `FormulaWitness`, `FormulaStatement`, `FormulaCommitment`, `FormulaResponse`,
  `FormulaRelation`, `formulaProtocol`, `formulaExtract`, `formulaSimulate`: recursive lifting
  of `Cslib.Crypto.Protocols.SigmaProtocol.andProof` and `orProof` to arbitrary nested AND/OR
  formulas `F : PosFormula n`.

## Main results

* `andTree_eval_iff`, `orTree_eval_iff`, `andTree_size_counts`, `orTree_size_counts`: exact
  semantics and gate/leaf counts of balanced depth-`d` AND and OR aggregation trees.
* `groupAAndOrGroupB_eval_iff`: exact characterization of the explicit Section 4.2 smart-contract
  acceptance function (*"all participants from group A OR at least one participant from group B"*).
* `evalFormulaVerify_monotone`, `formulaAccessStructure_authorized_iff`: monotonicity and access
  structure characterization of nested AND/OR acceptance functions.
* `formulaProtocol_complete`, `formulaProtocol_specialSoundness`, `formulaProtocol_specialHVZK`,
  `exists_formulaWitness_iff`: every nested AND/OR acceptance formula admits a zero-knowledge
  Sigma protocol satisfying Completeness, Special Soundness, and Special Honest-Verifier
  Zero-Knowledge.
* `schnorr_complex_acceptance_witness`: concrete non-degenerate cryptographic instantiation using
  Schnorr Sigma protocols over `ZMod 7` (`Cslib.Crypto.Protocols.SigmaProtocol.schnorr`) for both
  `orTree 2` (4-leaf OR tree) and `groupAAndOrGroupB 1 1`.
-/

public section

namespace Papers.arxiv_2405_07941

open Cslib.Circuits.Boolean Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing

/-! ### Balanced AND/OR trees, chains, and the Section 4.2 smart-contract example -/

/-- Exact semantics of the balanced depth-`d` AND-aggregation tree (`andTree d`): accepts iff
all `2 ^ d` leaf bits are `true`. -/
theorem andTree_eval_iff : ∀ {d : ℕ} {x : Cslib.BitString (2 ^ d)},
    (andTree d).eval x = true ↔ ∀ i : Fin (2 ^ d), x i = true
  | 0, x => by
    simp only [andTree_zero, PosFormula.eval_var]
    constructor
    · intro h ⟨i, hi⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact h
    · intro h
      exact h ⟨0, by decide⟩
  | d + 1, x => by
    simp only [andTree_succ, PosFormula.eval_and, Bool.and_eq_true, eval_mapFormula,
      andTree_eval_iff]
    constructor
    · rintro ⟨hl, hr⟩ ⟨i, hi⟩
      by_cases hlt : i < 2 ^ d
      · exact hl ⟨i, hlt⟩
      · have hsub : i - 2 ^ d < 2 ^ d := by rw [pow_succ, mul_two] at hi; omega
        have heq : (⟨2 ^ d + (i - 2 ^ d), by rw [pow_succ, mul_two]; omega⟩ :
            Fin (2 ^ (d + 1))) = ⟨i, hi⟩ := by
          ext; dsimp; omega
        simpa only [heq] using hr ⟨i - 2 ^ d, hsub⟩
    · intro h
      exact ⟨fun i => h _, fun i => h _⟩

/-- Exact semantics of the balanced depth-`d` OR-aggregation tree (`orTree d`): accepts iff at
least one of the `2 ^ d` leaf bits is `true`. -/
theorem orTree_eval_iff : ∀ {d : ℕ} {x : Cslib.BitString (2 ^ d)},
    (orTree d).eval x = true ↔ ∃ i : Fin (2 ^ d), x i = true
  | 0, x => by
    simp only [orTree_zero, PosFormula.eval_var]
    constructor
    · intro h
      exact ⟨⟨0, by decide⟩, h⟩
    · rintro ⟨⟨i, hi⟩, h⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact h
  | d + 1, x => by
    simp only [orTree_succ, PosFormula.eval_or, Bool.or_eq_true, eval_mapFormula, orTree_eval_iff]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨_, hi⟩
      · exact ⟨_, hi⟩
    · rintro ⟨⟨i, hi⟩, hx⟩
      by_cases hlt : i < 2 ^ d
      · left
        exact ⟨⟨i, hlt⟩, hx⟩
      · right
        have hsub : i - 2 ^ d < 2 ^ d := by rw [pow_succ, mul_two] at hi; omega
        refine ⟨⟨i - 2 ^ d, hsub⟩, ?_⟩
        have heq : (⟨2 ^ d + (i - 2 ^ d), by rw [pow_succ, mul_two]; omega⟩ :
            Fin (2 ^ (d + 1))) = ⟨i, hi⟩ := by
          ext; dsimp; omega
        rwa [heq]

/-- Leaf and gate counts of `andTree d`: `2 ^ d` leaves, `2 ^ d - 1` AND gates, `0` OR gates. -/
theorem andTree_size_counts : ∀ d : ℕ,
    (andTree d).leafSize = 2 ^ d ∧
      (andTree d).numAnd = 2 ^ d - 1 ∧
      (andTree d).numOr = 0
  | 0 => ⟨rfl, rfl, rfl⟩
  | d + 1 => by
    obtain ⟨hl, ha, ho⟩ := andTree_size_counts d
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩
    · simp only [andTree_succ, PosFormula.leafSize_and, leafSize_mapFormula, hl, pow_succ, mul_two]
    · simp only [andTree_succ, PosFormula.numAnd_and, numAnd_mapFormula, ha, pow_succ, mul_two]
      omega
    · simp only [andTree_succ, PosFormula.numOr_and, numOr_mapFormula, ho]

/-- Leaf and gate counts of `orTree d`: `2 ^ d` leaves, `0` AND gates, `2 ^ d - 1` OR gates. -/
theorem orTree_size_counts : ∀ d : ℕ,
    (orTree d).leafSize = 2 ^ d ∧
      (orTree d).numAnd = 0 ∧
      (orTree d).numOr = 2 ^ d - 1
  | 0 => ⟨rfl, rfl, rfl⟩
  | d + 1 => by
    obtain ⟨hl, ha, ho⟩ := orTree_size_counts d
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩
    · simp only [orTree_succ, PosFormula.leafSize_or, leafSize_mapFormula, hl, pow_succ, mul_two]
    · simp only [orTree_succ, PosFormula.numAnd_or, numAnd_mapFormula, ha]
    · simp only [orTree_succ, PosFormula.numOr_or, numOr_mapFormula, ho, pow_succ, mul_two]
      omega

/-- Exact semantics of `andChain m`: accepts iff all `m + 1` inputs are `true`. -/
theorem andChain_eval_iff : ∀ {m : ℕ} {x : Cslib.BitString (m + 1)},
    (andChain m).eval x = true ↔ ∀ i : Fin (m + 1), x i = true
  | 0, x => by
    simp only [andChain_zero, PosFormula.eval_var]
    constructor
    · intro h ⟨i, hi⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact h
    · intro h
      exact h ⟨0, by decide⟩
  | m + 1, x => by
    simp only [andChain_succ, PosFormula.eval_and, Bool.and_eq_true, eval_mapFormula,
      andChain_eval_iff, PosFormula.eval_var]
    constructor
    · rintro ⟨hinit, hlast⟩ i
      refine Fin.lastCases hlast hinit i
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last (m + 1))⟩

/-- Exact semantics of `orChain k`: accepts iff at least one of the `k + 1` inputs is `true`. -/
theorem orChain_eval_iff : ∀ {k : ℕ} {x : Cslib.BitString (k + 1)},
    (orChain k).eval x = true ↔ ∃ j : Fin (k + 1), x j = true
  | 0, x => by
    simp only [orChain_zero, PosFormula.eval_var]
    constructor
    · intro h
      exact ⟨⟨0, by decide⟩, h⟩
    · rintro ⟨⟨j, hj⟩, h⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact h
  | k + 1, x => by
    simp only [orChain_succ, PosFormula.eval_or, Bool.or_eq_true, eval_mapFormula, orChain_eval_iff,
      PosFormula.eval_var]
    constructor
    · rintro (⟨j, hj⟩ | hlast)
      · exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last (k + 1), hlast⟩
    · rintro ⟨j, hj⟩
      refine Fin.lastCases (fun h => Or.inr h) (fun i h => Or.inl ⟨i, h⟩) j hj

/-- **Section 4.2 smart-contract acceptance function**: `groupAAndOrGroupB m k`
accepts iff either **all** `m + 1` participants from group A verify OR **at least one** of the
`k + 1` participants from group B verifies. -/
theorem groupAAndOrGroupB_eval_iff (m k : ℕ) (x : Cslib.BitString ((m + 1) + (k + 1))) :
    (groupAAndOrGroupB m k).eval x = true ↔
      (∀ i : Fin (m + 1), x (Fin.castAdd (k + 1) i) = true) ∨
        (∃ j : Fin (k + 1), x (Fin.natAdd (m + 1) j) = true) := by
  rw [eval_groupAAndOrGroupB, Bool.or_eq_true, andChain_eval_iff, orChain_eval_iff]

/-! ### Monotonicity and induced monotone access structures -/

/-- Monotonicity of nested AND/OR proof-aggregation acceptance functions (Section 4.2):
replacing any constituent proof/hash pair with one that preserves acceptance never causes the
composed acceptance function to reject. -/
theorem evalFormulaVerify_monotone {Proof Digest : Type*} {n : ℕ} (F : PosFormula n)
    (V : Fin n → Proof → Digest → Bool)
    {proofs₁ proofs₂ : Fin n → Proof} {hashes₁ hashes₂ : Fin n → Digest}
    (hle : ∀ i : Fin n, V i (proofs₁ i) (hashes₁ i) ≤ V i (proofs₂ i) (hashes₂ i)) :
    evalFormulaVerify F V proofs₁ hashes₁ ≤ evalFormulaVerify F V proofs₂ hashes₂ :=
  F.monotone_eval hle

/-- Every positive AND/OR acceptance formula `F : PosFormula n` defines a monotone
`Cslib.Crypto.Protocols.SecretSharing.AccessStructure (Fin n)` whose authorized coalitions are
the participant subsets whose characteristic vector satisfies `F`. -/
@[expose] def formulaAccessStructure {n : ℕ} (F : PosFormula n) : AccessStructure (Fin n) where
  authorized s := F.eval (fun i => decide (i ∈ s)) = true
  mono s t hst hs := by
    have hle : (fun i : Fin n => decide (i ∈ s)) ≤ (fun i : Fin n => decide (i ∈ t)) := by
      intro i
      by_cases hi : i ∈ s
      · simp [hi, hst hi]
      · simp [hi]
    exact eq_true_of_true_le (hs ▸ F.monotone_eval hle)
where
  eq_true_of_true_le {b : Bool} (h : true ≤ b) : b = true := by
    cases b with
    | false => exact absurd h (by decide)
    | true => rfl

/-- Characterization of authorized coalitions in `formulaAccessStructure F`. -/
theorem formulaAccessStructure_authorized_iff {n : ℕ} (F : PosFormula n) (s : Finset (Fin n)) :
    (formulaAccessStructure F).authorized s ↔ F.eval (fun i => decide (i ∈ s)) = true :=
  Iff.rfl

/-! ### Cryptographic zero-knowledge realization via recursive Sigma-protocol composition -/

section SigmaComposition

universe u

variable {n : ℕ}

/-- Recursive witness type for a composed AND/OR Sigma protocol over `F : PosFormula n`:
AND nodes pair witnesses (`×`), OR nodes select one branch (`⊕`). -/
@[expose] def FormulaWitness (X : Fin n → Type u) : PosFormula n → Type u
  | .var i => X i
  | .and L R => FormulaWitness X L × FormulaWitness X R
  | .or L R => FormulaWitness X L ⊕ FormulaWitness X R

/-- Recursive statement type for a composed AND/OR Sigma protocol over `F : PosFormula n`. -/
@[expose] def FormulaStatement (Y : Fin n → Type u) : PosFormula n → Type u
  | .var i => Y i
  | .and L R => FormulaStatement Y L × FormulaStatement Y R
  | .or L R => FormulaStatement Y L × FormulaStatement Y R

/-- Recursive commitment type for a composed AND/OR Sigma protocol over `F : PosFormula n`. -/
@[expose] def FormulaCommitment (T : Fin n → Type u) : PosFormula n → Type u
  | .var i => T i
  | .and L R => FormulaCommitment T L × FormulaCommitment T R
  | .or L R => FormulaCommitment T L × FormulaCommitment T R

/-- Recursive response type for a composed AND/OR Sigma protocol over `F : PosFormula n`:
each OR gate splits the challenge `c` into `(c₀, c - c₀)`, storing `c₀` alongside both
sub-responses. -/
@[expose] def FormulaResponse (C : Type u) (Z : Fin n → Type u) : PosFormula n → Type u
  | .var i => Z i
  | .and L R => FormulaResponse C Z L × FormulaResponse C Z R
  | .or L R => C × FormulaResponse C Z L × FormulaResponse C Z R

/-- Recursive witness-statement relation for a composed AND/OR Sigma protocol over `F`. -/
@[expose] def FormulaRelation {X Y : Fin n → Type u} (R : ∀ i, X i → Y i → Prop) :
    ∀ F : PosFormula n, FormulaWitness X F → FormulaStatement Y F → Prop
  | .var i, w, y => R i w y
  | .and L R', w, y => FormulaRelation R L w.1 y.1 ∧ FormulaRelation R R' w.2 y.2
  | .or L R', w, y => SigmaProtocol.orRelation (FormulaRelation R L) (FormulaRelation R R') w y

/-- Populate a `FormulaStatement Y F` from a family of leaf statements `y : ∀ i, Y i`. -/
@[expose] def formulaStatementOf {Y : Fin n → Type u} (y : ∀ i, Y i) :
    ∀ F : PosFormula n, FormulaStatement Y F
  | .var i => y i
  | .and L R => (formulaStatementOf y L, formulaStatementOf y R)
  | .or L R => (formulaStatementOf y L, formulaStatementOf y R)

/-- Exact witness-existence characterization for `FormulaRelation`: a composed witness exists
for `formulaStatementOf y F` iff the monotone acceptance formula `F` evaluates to `true` on the
leaf-satisfiability vector `b`. -/
theorem exists_formulaWitness_iff {X Y : Fin n → Type u} {R : ∀ i, X i → Y i → Prop}
    {y : ∀ i, Y i} {b : Cslib.BitString n}
    (hb : ∀ i : Fin n, b i = true ↔ ∃ x : X i, R i x (y i)) :
    ∀ F : PosFormula n,
      (∃ w : FormulaWitness X F, FormulaRelation R F w (formulaStatementOf y F)) ↔
        F.eval b = true
  | .var i => (hb i).symm
  | .and L R' => by
    simp only [FormulaWitness, FormulaRelation, formulaStatementOf, PosFormula.eval_and,
      Bool.and_eq_true, ← exists_formulaWitness_iff hb L, ← exists_formulaWitness_iff hb R']
    exact ⟨fun ⟨w, h1, h2⟩ => ⟨⟨w.1, h1⟩, ⟨w.2, h2⟩⟩,
      fun ⟨⟨w1, h1⟩, ⟨w2, h2⟩⟩ => ⟨(w1, w2), h1, h2⟩⟩
  | .or L R' => by
    simp only [FormulaWitness, FormulaRelation, formulaStatementOf, PosFormula.eval_or,
      Bool.or_eq_true, ← exists_formulaWitness_iff hb L, ← exists_formulaWitness_iff hb R']
    constructor
    · rintro ⟨w, hw⟩
      cases w with
      | inl wl => exact Or.inl ⟨wl, hw⟩
      | inr wr => exact Or.inr ⟨wr, hw⟩
    · rintro (⟨wl, hwl⟩ | ⟨wr, hwr⟩)
      · exact ⟨Sum.inl wl, hwl⟩
      · exact ⟨Sum.inr wr, hwr⟩

/-- Recursive simulator for a composed AND/OR Sigma protocol over `F : PosFormula n`. -/
@[expose] noncomputable def formulaSimulate {Y T Z : Fin n → Type u} {C : Type u}
    [AddCommGroup C] [Fintype C]
    (sim : ∀ i, Y i → C → PMF (T i × Z i)) :
    ∀ F : PosFormula n,
      FormulaStatement Y F → C → PMF (FormulaCommitment T F × FormulaResponse C Z F)
  | .var i => sim i
  | .and L R => SigmaProtocol.andSimulate (formulaSimulate sim L) (formulaSimulate sim R)
  | .or L R => SigmaProtocol.orSimulate (formulaSimulate sim L) (formulaSimulate sim R)

/-- Recursive special-soundness extractor for a composed AND/OR Sigma protocol over `F`. -/
@[expose] def formulaExtract {W Y T Z : Fin n → Type u} {C : Type u}
    [AddCommGroup C] [DecidableEq C]
    (extract : ∀ i, Y i → T i → C → Z i → C → Z i → W i) :
    ∀ F : PosFormula n,
      FormulaStatement Y F → FormulaCommitment T F → C → FormulaResponse C Z F →
        C → FormulaResponse C Z F → FormulaWitness W F
  | .var i => extract i
  | .and L R => SigmaProtocol.andExtract (formulaExtract extract L) (formulaExtract extract R)
  | .or L R => SigmaProtocol.orExtract (formulaExtract extract L) (formulaExtract extract R)

/-- Recursive AND/OR composition of a family of Sigma protocols `P` along any positive Boolean
acceptance formula `F : PosFormula n`, built directly from `SigmaProtocol.andProof` and
`SigmaProtocol.orProof` (Section 4.2). -/
@[expose] noncomputable def formulaProtocol {X Y T Z : Fin n → Type u} {C : Type u}
    [AddCommGroup C] [Fintype C]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) C (Z i))
    (sim : ∀ i, Y i → C → PMF (T i × Z i)) :
    ∀ F : PosFormula n,
      SigmaProtocol (FormulaWitness X F) (FormulaStatement Y F) (FormulaCommitment T F) C
        (FormulaResponse C Z F)
  | .var i => P i
  | .and L R => (formulaProtocol P sim L).andProof (formulaProtocol P sim R)
  | .or L R =>
    SigmaProtocol.orProof (formulaProtocol P sim L) (formulaProtocol P sim R)
      (formulaSimulate sim L) (formulaSimulate sim R)

/-- **Special Honest-Verifier Zero-Knowledge of arbitrary nested AND/OR Sigma-protocol
aggregation**: if each leaf Sigma protocol `P i` is special HVZK for `R i`, then
`formulaProtocol P sim F` is special HVZK for `FormulaRelation R F`. -/
theorem formulaProtocol_specialHVZK {X Y T Z : Fin n → Type u} {C : Type u}
    [AddCommGroup C] [Fintype C]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) C (Z i)}
    {R : ∀ i, X i → Y i → Prop}
    {sim : ∀ i, Y i → C → PMF (T i × Z i)}
    (hzk : ∀ i, (P i).SpecialHVZK (R i) (sim i)) :
    ∀ F : PosFormula n,
      (formulaProtocol P sim F).SpecialHVZK (FormulaRelation R F) (formulaSimulate sim F)
  | .var i => hzk i
  | .and L R' =>
    SigmaProtocol.andProof_specialHVZK (formulaProtocol_specialHVZK hzk L)
      (formulaProtocol_specialHVZK hzk R')
  | .or L R' =>
    SigmaProtocol.orProof_specialHVZK (formulaProtocol_specialHVZK hzk L)
      (formulaProtocol_specialHVZK hzk R')

/-- **Completeness of arbitrary nested AND/OR Sigma-protocol aggregation**: if each leaf Sigma
protocol `P i` is complete and special HVZK for `R i`, then `formulaProtocol P sim F` is complete
for `FormulaRelation R F`. -/
theorem formulaProtocol_complete {X Y T Z : Fin n → Type u} {C : Type u}
    [AddCommGroup C] [Fintype C]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) C (Z i)}
    {R : ∀ i, X i → Y i → Prop}
    {sim : ∀ i, Y i → C → PMF (T i × Z i)}
    (hcomp : ∀ i, (P i).Complete (R i))
    (hzk : ∀ i, (P i).SpecialHVZK (R i) (sim i)) :
    ∀ F : PosFormula n,
      (formulaProtocol P sim F).Complete (FormulaRelation R F)
  | .var i => hcomp i
  | .and L R' =>
    SigmaProtocol.andProof_complete (formulaProtocol_complete hcomp hzk L)
      (formulaProtocol_complete hcomp hzk R')
  | .or L R' =>
    SigmaProtocol.orProof_complete (formulaProtocol_complete hcomp hzk L)
      (formulaProtocol_complete hcomp hzk R')
      (formulaProtocol_specialHVZK hzk L)
      (formulaProtocol_specialHVZK hzk R')

/-- **Special Soundness of arbitrary nested AND/OR Sigma-protocol aggregation**: if each leaf
Sigma protocol `P i` is special sound for `R' i` with extractor `extract i`, then
`formulaProtocol P sim F` is special sound for `FormulaRelation R' F` with extractor
`formulaExtract extract F`. -/
theorem formulaProtocol_specialSoundness {X W Y T Z : Fin n → Type u} {C : Type u}
    [AddCommGroup C] [Fintype C] [DecidableEq C]
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) C (Z i)}
    {sim : ∀ i, Y i → C → PMF (T i × Z i)}
    {R' : ∀ i, W i → Y i → Prop}
    {extract : ∀ i, Y i → T i → C → Z i → C → Z i → W i}
    (hsound : ∀ i, (P i).SpecialSoundness (R' i) (extract i)) :
    ∀ F : PosFormula n,
      (formulaProtocol P sim F).SpecialSoundness (FormulaRelation R' F)
        (formulaExtract extract F)
  | .var i => hsound i
  | .and L R'' =>
    SigmaProtocol.andProof_specialSoundness (formulaProtocol_specialSoundness hsound L)
      (formulaProtocol_specialSoundness hsound R'')
  | .or L R'' =>
    SigmaProtocol.orProofWith_specialSoundness (formulaProtocol_specialSoundness hsound L)
      (formulaProtocol_specialSoundness hsound R'')

/-- Number of constituent leaf commitments carried in a transcript of `formulaProtocol P sim F`.
This equals `F.leafSize` (`2 ^ d` for `orTree d`), reflecting the unavoidable linear size growth
of universal OR-composition. -/
@[expose] def formulaCommitmentSlots : PosFormula n → ℕ
  | .var _ => 1
  | .and L R => formulaCommitmentSlots L + formulaCommitmentSlots R
  | .or L R => formulaCommitmentSlots L + formulaCommitmentSlots R

/-- Number of split challenge shares stored in a response of `formulaProtocol P sim F`.
This equals `F.numOr` (`2 ^ d - 1` for `orTree d`). -/
@[expose] def formulaChallengeShareCount : PosFormula n → ℕ
  | .var _ => 0
  | .and L R => formulaChallengeShareCount L + formulaChallengeShareCount R
  | .or L R => formulaChallengeShareCount L + formulaChallengeShareCount R + 1

/-- The commitment slot count equals `F.leafSize` and the split challenge share count equals
`F.numOr`. -/
theorem formulaProtocol_transcript_counts : ∀ F : PosFormula n,
    formulaCommitmentSlots F = F.leafSize ∧ formulaChallengeShareCount F = F.numOr
  | .var _ => ⟨rfl, rfl⟩
  | .and L R => by
    obtain ⟨hl1, hl2⟩ := formulaProtocol_transcript_counts L
    obtain ⟨hr1, hr2⟩ := formulaProtocol_transcript_counts R
    simp only [formulaCommitmentSlots, formulaChallengeShareCount, PosFormula.leafSize_and,
      PosFormula.numOr_and, hl1, hl2, hr1, hr2, and_self]
  | .or L R => by
    obtain ⟨hl1, hl2⟩ := formulaProtocol_transcript_counts L
    obtain ⟨hr1, hr2⟩ := formulaProtocol_transcript_counts R
    simp only [formulaCommitmentSlots, formulaChallengeShareCount, PosFormula.leafSize_or,
      PosFormula.numOr_or, hl1, hl2, hr1, hr2, and_self]

/-- **Concrete cryptographic non-vacuity witness using Schnorr Sigma protocols over `ZMod 7`**:
instantiates `formulaProtocol` on `Cslib.Crypto.Protocols.SigmaProtocol.schnorr` for both the
4-leaf binary OR tree `orTree 2` and the Section 4.2 smart-contract acceptance formula
`groupAAndOrGroupB 1 1` (`(A₀ ∧ A₁) ∨ (B₀ ∨ B₁)`), proving Completeness, Special Soundness,
Special HVZK, and exact transcript counts unconditionally. -/
theorem schnorr_complex_acceptance_witness :
    let ι : ZMod 7 ↪ ZMod 7 := Function.Embedding.refl (ZMod 7)
    let g : ZMod 7 := 1
    let P : ∀ _ : Fin 4, SigmaProtocol (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) (ZMod 7) :=
      fun _ => SigmaProtocol.schnorr ι g
    let R : ∀ _ : Fin 4, ZMod 7 → ZMod 7 → Prop := fun _ α u => α • g = u
    let sim : ∀ _ : Fin 4, ZMod 7 → ZMod 7 → PMF (ZMod 7 × ZMod 7) :=
      fun _ => SigmaProtocol.linearSimulate
        (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7) g) id ι
    let ext : ∀ _ : Fin 4, ZMod 7 → ZMod 7 → ZMod 7 → ZMod 7 → ZMod 7 → ZMod 7 → ZMod 7 :=
      fun _ => SigmaProtocol.linearExtract ι
    (formulaProtocol P sim (orTree 2)).Complete (FormulaRelation R (orTree 2)) ∧
    (formulaProtocol P sim (orTree 2)).SpecialSoundness (FormulaRelation R (orTree 2))
      (formulaExtract ext (orTree 2)) ∧
    (formulaProtocol P sim (orTree 2)).SpecialHVZK (FormulaRelation R (orTree 2))
      (formulaSimulate sim (orTree 2)) ∧
    (formulaProtocol P sim (groupAAndOrGroupB 1 1)).Complete
      (FormulaRelation R (groupAAndOrGroupB 1 1)) ∧
    (formulaProtocol P sim (groupAAndOrGroupB 1 1)).SpecialSoundness
      (FormulaRelation R (groupAAndOrGroupB 1 1))
      (formulaExtract ext (groupAAndOrGroupB 1 1)) ∧
    (formulaProtocol P sim (groupAAndOrGroupB 1 1)).SpecialHVZK
      (FormulaRelation R (groupAAndOrGroupB 1 1))
      (formulaSimulate sim (groupAAndOrGroupB 1 1)) ∧
    formulaCommitmentSlots (orTree 2) = 4 ∧
    formulaChallengeShareCount (orTree 2) = 3 := by
  let hprime : Fact (Nat.Prime 7) := ⟨by decide⟩
  let ι : ZMod 7 ↪ ZMod 7 := Function.Embedding.refl (ZMod 7)
  let g : ZMod 7 := 1
  have hcomp : ∀ _ : Fin 4, (SigmaProtocol.schnorr ι g).Complete (fun α u => α • g = u) :=
    fun _ => SigmaProtocol.schnorr_complete
  have hzk : ∀ _ : Fin 4, (SigmaProtocol.schnorr ι g).SpecialHVZK (fun α u => α • g = u)
      (SigmaProtocol.linearSimulate
        (fun _ => LinearMap.toSpanSingleton (ZMod 7) (ZMod 7) g) id ι) :=
    fun _ => SigmaProtocol.schnorr_specialHVZK
  have hsound : ∀ _ : Fin 4, (SigmaProtocol.schnorr ι g).SpecialSoundness (fun α u => α • g = u)
      (SigmaProtocol.linearExtract ι) :=
    fun _ => @SigmaProtocol.schnorr_specialSoundness 7 _ (ZMod 7) (ZMod 7) _ _ _ ι g hprime
  refine ⟨formulaProtocol_complete hcomp hzk (orTree 2),
    formulaProtocol_specialSoundness hsound (orTree 2),
    formulaProtocol_specialHVZK hzk (orTree 2),
    formulaProtocol_complete hcomp hzk (groupAAndOrGroupB 1 1),
    formulaProtocol_specialSoundness hsound (groupAAndOrGroupB 1 1),
    formulaProtocol_specialHVZK hzk (groupAAndOrGroupB 1 1),
    by rw [(formulaProtocol_transcript_counts (orTree 2)).1, (orTree_size_counts 2).1]; decide,
    by rw [(formulaProtocol_transcript_counts (orTree 2)).2, (orTree_size_counts 2).2.2]; decide⟩

end SigmaComposition

end Papers.arxiv_2405_07941

end
