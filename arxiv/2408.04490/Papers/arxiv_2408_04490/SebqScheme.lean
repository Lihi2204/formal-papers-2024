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

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.Enumeration
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2408_04490.SecurityGames
public import Papers.arxiv_2408_04490.StringTransformations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Symmetric Encryption Scheme Based on Quasigroup (SEBQ)

Formalization of Section `\ref{sec:mobq}` of Kumar, Singh, Gupta, and Gupta,
*"Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation"*
(`arXiv:2408.04490v1`), in Lean with standard Lean axioms:

1. **Single-Block Step Maps (`sebqEncStep`, `sebqDecStep`)**: the intermediate encryption map
   $E_*(m, R) = (F_R(m), F_m^n(R))$ and decryption map $D_\backslash(c, S) = (G_S(c), G_c^n(S))$,
   together with single-block round-trip inversion (`sebqDecStep_sebqEncStep`,
   `sebqEncStep_sebqDecStep`) for `0 < n`.
2. **Chained Deterministic Encryption and Decryption (`sebqEncryptWithIV`, `sebqDecryptWithIV`)**:
   multi-block chained encryption and decryption over any additive abelian group `[AddCommGroup Q]`
   with initial vector `R : Fin n → Q`, including `Fin 1` specializations, initial-block formulas
   (`sebqEncryptWithIV_zero`, `sebqDecryptWithIV_zero`), bijectivity (`sebqEncryptWithIV_bijective`,
   `sebqDecryptWithIV_bijective`), and mutual inversion (`sebqDecryptWithIV_sebqEncryptWithIV`,
   `sebqEncryptWithIV_sebqDecryptWithIV`).
3. **2D Table Algorithms (`sebqEncColumn`, `sebqEncTable`, `sebqDecColumn`, `sebqDecTable`)**:
   column-by-column 2D state-table implementations of encryption and decryption and proofs
   (`sebqEncTable_eq_eTransform`, `sebqDecTable_eq_dTransform`) that both output blocks and final
   state vectors coincide with `eTransform` and `dTransform` for all `l, n` with `0 < n`.
4. **Probabilistic SEBQ Scheme and Key Space (`sebqScheme`)**: key generation `sebqKeygen`
   sampling uniformly from `SebqKey k = LatinSquare (Fin k → ZMod 2)`, randomized encryption
   `sebqEnc` sampling an `n`-block initial vector `R` uniformly at random, deterministic decryption
   `sebqDec`, decryption correctness `sebqScheme_correct`, key-space cardinality
   `sebqKeySpace_card` (`|SebqKey k| = L(2^k)`), a concrete non-associative $\mathbb{F}_2^2$
   quasigroup `sebqSampleQuasigroup2`, and concrete round-trip witnesses on
   `sebqSampleQuasigroup2` and `table1Quasigroup`.

## Main declarations

- `sebqEncStep`, `sebqEncStep_def`, `sebqEncStep_fst`, `sebqEncStep_snd`,
  `sebqDecStep`, `sebqDecStep_def`, `sebqDecStep_fst`, `sebqDecStep_snd`,
  `sebqDecStep_sebqEncStep`, `sebqEncStep_sebqDecStep`.
- `sebqEncryptWithIV`, `sebqEncryptWithIV_def`, `sebqDecryptWithIV`, `sebqDecryptWithIV_def`,
  `sebqEncryptWithIV_finOne_finOne`, `sebqDecryptWithIV_finOne_finOne`,
  `sebqEncryptWithIV_zero`, `sebqDecryptWithIV_zero`,
  `sebqEncryptWithIV_bijective`, `sebqDecryptWithIV_bijective`,
  `sebqDecryptWithIV_sebqEncryptWithIV`, `sebqEncryptWithIV_sebqDecryptWithIV`.
- `sebqEncRawColumn`, `sebqEncColumn`, `sebqEncColumn_def`, `sebqEncColumn_eq_sebqEncStep`,
  `sebqEncStateTable`, `sebqEncTable`, `sebqEncTable_def`, `sebqEncTable_eq_eTransform`.
- `sebqDecRawColumn`, `sebqDecColumn`, `sebqDecColumn_def`, `sebqDecColumn_eq_sebqDecStep`,
  `sebqDecStateTable`, `sebqDecTable`, `sebqDecTable_def`, `sebqDecTable_eq_dTransform`,
  `sebqDecTable_sebqEncTable`.
- `SebqKey`, `SebqPlaintext`, `SebqCiphertext`, `sebqKeygen`, `sebqKeygen_apply`,
  `mem_support_sebqKeygen`, `sebqEnc`, `sebqEnc_apply`, `mem_support_sebqEnc_iff`,
  `sebqDec`, `sebqDec_apply`, `sebqScheme`, `sebqScheme_correct`, `sebqKeySpace_card`,
  `sebqSampleQuasigroup2`, `sebqSampleQuasigroup2_not_associative`,
  `sebqSampleQuasigroup2_roundtrip`, `table1Quasigroup_roundtrip`.

## Source correspondence

Section `\label{sec:mobq}` (`interactnlmsample.tex`):
- Key Generation (`\label{sec:mobq}`, Subsection 3.1): `SebqKey`, `sebqKeygen`,
  `sebqKeySpace_card`.
- Eq. `\label{eq:encryptionmap}`: `sebqEncStep`, `sebqEncStep_def`, `sebqEncStep_fst`,
  `sebqEncStep_snd`.
- Section `\label{enc_sub}`: `sebqEncryptWithIV`, `sebqEncryptWithIV_finOne_finOne`,
  `sebqEncryptWithIV_zero`, `sebqEncryptWithIV_bijective`, `sebqEnc`, `sebqScheme`.
- Algorithm `\label{algo:encscheme}` (Algorithm 5): `sebqEncRawColumn`, `sebqEncColumn`,
  `sebqEncStateTable`, `sebqEncTable`, `sebqEncTable_eq_eTransform`.
- Section `\label{dec_sub}`: `sebqDecStep`, `sebqDecStep_def`, `sebqDecStep_fst`,
  `sebqDecStep_snd`, `sebqDecStep_sebqEncStep`, `sebqEncStep_sebqDecStep`,
  `sebqDecryptWithIV`, `sebqDecryptWithIV_finOne_finOne`, `sebqDecryptWithIV_zero`,
  `sebqDecryptWithIV_bijective`, `sebqDecryptWithIV_sebqEncryptWithIV`,
  `sebqEncryptWithIV_sebqDecryptWithIV`, `sebqDec`, `sebqScheme_correct`.
- Decryption algorithm (Algorithm 6, Section `\label{dec_sub}`): `sebqDecRawColumn`,
  `sebqDecColumn`, `sebqDecStateTable`, `sebqDecTable`, `sebqDecTable_eq_dTransform`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2408_04490

@[expose] public section

/-! ### Single-Block Step Maps -/

section StepMaps

/-- Single-block SEBQ encryption step `E_*(m, R) = (F_R(m), F_m^n(R))`, returning the ciphertext
block together with the updated `n`-block chaining state. -/
def sebqEncStep {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (m : Q) (R : Fin n → Q) : Q × (Fin n → Q) :=
  (eFold L R m, eVec L m R)

/-- Definitional unfolding of `sebqEncStep`. -/
lemma sebqEncStep_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (m : Q) (R : Fin n → Q) :
    sebqEncStep L m R = (eFold L R m, eVec L m R) :=
  rfl

/-- First coordinate (ciphertext block) of `sebqEncStep L m R`. -/
@[simp, grind =]
lemma sebqEncStep_fst {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (m : Q) (R : Fin n → Q) :
    (sebqEncStep L m R).1 = eFold L R m :=
  rfl

/-- Second coordinate (updated chaining state) of `sebqEncStep L m R`. -/
@[simp, grind =]
lemma sebqEncStep_snd {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (m : Q) (R : Fin n → Q) :
    (sebqEncStep L m R).2 = eVec L m R :=
  rfl

/-- Single-block SEBQ decryption step `D_\(c, S) = (G_S(c), G_c^n(S))`, returning the recovered
plaintext block together with the updated `n`-block chaining state. -/
noncomputable def sebqDecStep {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (c : Q) (S : Fin n → Q) : Q × (Fin n → Q) :=
  (dFold L S c, dVec L c S)

/-- Definitional unfolding of `sebqDecStep`. -/
lemma sebqDecStep_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (c : Q) (S : Fin n → Q) :
    sebqDecStep L c S = (dFold L S c, dVec L c S) :=
  rfl

/-- First coordinate (recovered plaintext block) of `sebqDecStep L c S`. -/
@[simp, grind =]
lemma sebqDecStep_fst {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (c : Q) (S : Fin n → Q) :
    (sebqDecStep L c S).1 = dFold L S c :=
  rfl

/-- Second coordinate (updated chaining state) of `sebqDecStep L c S`. -/
@[simp, grind =]
lemma sebqDecStep_snd {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (c : Q) (S : Fin n → Q) :
    (sebqDecStep L c S).2 = dVec L c S :=
  rfl

/-- Single-block decryption inverts single-block encryption on both the plaintext block and the
updated chaining state for every `0 < n`. -/
theorem sebqDecStep_sebqEncStep {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (hn : 0 < n) (m : Q) (R : Fin n → Q) :
    sebqDecStep L (sebqEncStep L m R).1 R = (m, (sebqEncStep L m R).2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sebqEncStep_def, sebqDecStep_def, dFold_eFold, dVec_eFold]

/-- Single-block encryption inverts single-block decryption on both the ciphertext block and the
updated chaining state for every `0 < n`. -/
theorem sebqEncStep_sebqDecStep {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (hn : 0 < n) (c : Q) (S : Fin n → Q) :
    sebqEncStep L (sebqDecStep L c S).1 S = (c, (sebqDecStep L c S).2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sebqDecStep_def, sebqEncStep_def, eFold_dFold, eVec_dFold]

end StepMaps

/-! ### Chained Deterministic Encryption and Decryption with IV -/

section ChainedWithIV

/-- Deterministic chained SEBQ encryption of an `l`-block plaintext `M` under quasigroup `L` and
`n`-block initial vector `R`. -/
def sebqEncryptWithIV {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (R : Fin n → Q) (M : Fin l → Q) : Fin l → Q :=
  eTransformText L R M

/-- Definitional unfolding of `sebqEncryptWithIV`. -/
lemma sebqEncryptWithIV_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (R : Fin n → Q) (M : Fin l → Q) :
    sebqEncryptWithIV L R M = eTransformText L R M :=
  rfl

/-- Deterministic chained SEBQ decryption of an `l`-block ciphertext `C` under quasigroup `L` and
`n`-block initial vector `S`. -/
noncomputable def sebqDecryptWithIV {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (S : Fin n → Q) (C : Fin l → Q) : Fin l → Q :=
  dTransformText L S C

/-- Definitional unfolding of `sebqDecryptWithIV`. -/
lemma sebqDecryptWithIV_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (S : Fin n → Q) (C : Fin l → Q) :
    sebqDecryptWithIV L S C = dTransformText L S C :=
  rfl

/-- First ciphertext block of `sebqEncryptWithIV L R M` for `0 < l` and `0 < n`. -/
theorem sebqEncryptWithIV_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hl : 0 < l) (hn : 0 < n) (R : Fin n → Q) (M : Fin l → Q) :
    sebqEncryptWithIV L R M ⟨0, hl⟩ = eFold L R (M ⟨0, hl⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sebqEncryptWithIV_def, eTransformText_apply, eTransform_succ]
  rfl

/-- First recovered plaintext block of `sebqDecryptWithIV L S C` for `0 < l` and `0 < n`. -/
theorem sebqDecryptWithIV_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hl : 0 < l) (hn : 0 < n) (S : Fin n → Q) (C : Fin l → Q) :
    sebqDecryptWithIV L S C ⟨0, hl⟩ = dFold L S (C ⟨0, hl⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sebqDecryptWithIV_def, dTransformText_apply, dTransform_succ]
  rfl

/-- Single-block (`l = 1`, `n = 1`) chained encryption evaluates to `L (R 0) (M 0)`. -/
@[simp]
theorem sebqEncryptWithIV_finOne_finOne {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    (R M : Fin 1 → Q) :
    sebqEncryptWithIV L R M 0 = L (R 0) (M 0) := by
  have h := sebqEncryptWithIV_zero L Nat.zero_lt_one Nat.zero_lt_one R M
  rw [eFold_succ, eFold_zero] at h
  exact h

/-- Single-block (`l = 1`, `n = 1`) chained decryption evaluates to `L.ldiv (S 0) (C 0)`. -/
@[simp]
theorem sebqDecryptWithIV_finOne_finOne {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    (S C : Fin 1 → Q) :
    sebqDecryptWithIV L S C 0 = L.ldiv (S 0) (C 0) := by
  have h := sebqDecryptWithIV_zero L Nat.zero_lt_one Nat.zero_lt_one S C
  rw [dFold_succ, dFold_zero] at h
  exact h

/-- For every `0 < n` and initial vector `R`, `sebqEncryptWithIV L R` is a bijection on
`Fin l → Q`. -/
theorem sebqEncryptWithIV_bijective {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (R : Fin n → Q) :
    Function.Bijective (sebqEncryptWithIV (l := l) L R) :=
  (eTransformTextPerm (l := l) L hn R).bijective

/-- For every `0 < n` and initial vector `S`, `sebqDecryptWithIV L S` is a bijection on
`Fin l → Q`. -/
theorem sebqDecryptWithIV_bijective {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (hn : 0 < n) (S : Fin n → Q) :
    Function.Bijective (sebqDecryptWithIV (l := l) L S) :=
  (dTransformTextPerm (l := l) L hn S).bijective

/-- Chained decryption with initial vector `R` is a left inverse to chained encryption with `R`
for all `0 < n`. -/
@[simp]
theorem sebqDecryptWithIV_sebqEncryptWithIV {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hn : 0 < n) (R : Fin n → Q) (M : Fin l → Q) :
    sebqDecryptWithIV L R (sebqEncryptWithIV L R M) = M :=
  dTransformText_eTransformText L hn R M

/-- Chained encryption with initial vector `S` is a left inverse to chained decryption with `S`
for all `0 < n`. -/
@[simp]
theorem sebqEncryptWithIV_sebqDecryptWithIV {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hn : 0 < n) (S : Fin n → Q) (C : Fin l → Q) :
    sebqEncryptWithIV L S (sebqDecryptWithIV L S C) = C :=
  eTransformText_dTransformText L hn S C

end ChainedWithIV

/-! ### 2D Table Encryption and Decryption Algorithms -/

section TableAlgorithms

/-- Auxiliary forward recurrence computing row `i` of an encryption column from `m` and
`prevCol`. -/
def sebqEncRawAux {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) : ℕ → Q
  | 0 => m
  | i + 1 =>
    if hi : i < n then
      L (prevCol ⟨i, hi⟩) (sebqEncRawAux L prevCol m i)
    else
      m

/-- Base case `i = 0` of `sebqEncRawAux`. -/
@[simp]
lemma sebqEncRawAux_zero {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) :
    sebqEncRawAux L prevCol m 0 = m :=
  rfl

/-- Step case `i + 1` of `sebqEncRawAux`. -/
lemma sebqEncRawAux_succ {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) (i : ℕ) :
    sebqEncRawAux L prevCol m (i + 1) =
      if hi : i < n then L (prevCol ⟨i, hi⟩) (sebqEncRawAux L prevCol m i) else m :=
  rfl

/-- Un-updated column `j` of the 2D encryption state array, setting entry `0` to `m` and
computing entry `i + 1` as `L (prevCol i) (raw i)`. -/
def sebqEncRawColumn {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) (i : Fin (n + 1)) : Q :=
  sebqEncRawAux L prevCol m i.val

/-- Definitional unfolding of `sebqEncRawColumn`. -/
lemma sebqEncRawColumn_def {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) (i : Fin (n + 1)) :
    sebqEncRawColumn L prevCol m i = sebqEncRawAux L prevCol m i.val :=
  rfl

/-- Row `0` of `sebqEncRawColumn` holds the plaintext block `m`. -/
@[simp]
lemma sebqEncRawColumn_zero {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) :
    sebqEncRawColumn L prevCol m 0 = m :=
  rfl

/-- Successor row `i.succ` of `sebqEncRawColumn` satisfies `k_{i+1,j} = k_{i+1,j-1} * k_{i,j}`. -/
@[simp]
lemma sebqEncRawColumn_succ {Q : Type*} (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) (i : Fin n) :
    sebqEncRawColumn L prevCol m i.succ =
      L (prevCol i) (sebqEncRawColumn L prevCol m i.castSucc) := by
  rw [sebqEncRawColumn, Fin.val_succ, sebqEncRawAux]
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

private lemma sebqEncRawColumn_succ_eq_eVecAux {Q : Type*} (L : LatinSquare Q) (k : ℕ)
    (prevCol : Fin (k + 1) → Q) (m : Q) (i : Fin (k + 1)) :
    sebqEncRawColumn L prevCol m i.succ = eVecAux L m prevCol i := by
  induction i using Fin.induction with
  | zero => rw [sebqEncRawColumn_succ, Fin.castSucc_zero, sebqEncRawColumn_zero, eVecAux_zero_idx]
  | succ j ih =>
    rw [sebqEncRawColumn_succ, Fin.castSucc_succ, ih, eVecAux_castSucc_succ]

/-- Single column update of the 2D encryption algorithm: computes `k_{1,j}, ..., k_{n,j}`,
records `c_j = k_{n,j}`, and updates `k_{n,j} ← k_{1,j} + ... + k_{n,j}`. -/
def sebqEncColumn {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) : Q × (Fin n → Q) :=
  let raw := sebqEncRawColumn L prevCol m
  (raw ⟨n, Nat.lt_succ_self n⟩, xorTail fun i : Fin n ↦ raw i.succ)

/-- Definitional unfolding of `sebqEncColumn`. -/
lemma sebqEncColumn_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (prevCol : Fin n → Q) (m : Q) :
    sebqEncColumn L prevCol m =
      let raw := sebqEncRawColumn L prevCol m
      (raw ⟨n, Nat.lt_succ_self n⟩, xorTail fun i : Fin n ↦ raw i.succ) :=
  rfl

/-- Each column of the 2D encryption algorithm agrees with `sebqEncStep L m prevCol` for `0 < n`. -/
theorem sebqEncColumn_eq_sebqEncStep {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (hn : 0 < n) (prevCol : Fin n → Q) (m : Q) :
    sebqEncColumn L prevCol m = sebqEncStep L m prevCol := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sebqEncColumn_def, sebqEncStep_def]
  have hvec : (fun i : Fin (k + 1) ↦ sebqEncRawColumn L prevCol m i.succ) =
      eVecAux L m prevCol :=
    funext (sebqEncRawColumn_succ_eq_eVecAux L k prevCol m)
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · change sebqEncRawColumn L prevCol m (Fin.last k).succ = eFold L prevCol m
    rw [sebqEncRawColumn_succ_eq_eVecAux L k prevCol m (Fin.last k), eVecAux_last]
  · change xorTail (fun j : Fin (k + 1) ↦ sebqEncRawColumn L prevCol m j.succ) i =
      eVec L m prevCol i
    rw [hvec, eVec_apply]

/-- Auxiliary column-by-column recurrence for the 2D encryption state array. -/
def sebqEncStateAux {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin l → Q) (R : Fin n → Q) : ℕ → Fin n → Q
  | 0 => R
  | j + 1 =>
    if hj : j < l then
      (sebqEncColumn L (sebqEncStateAux L M R j) (M ⟨j, hj⟩)).2
    else
      R

/-- Base case `j = 0` of `sebqEncStateAux`. -/
@[simp]
lemma sebqEncStateAux_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin l → Q) (R : Fin n → Q) :
    sebqEncStateAux L M R 0 = R :=
  rfl

/-- Step case `j + 1` of `sebqEncStateAux`. -/
lemma sebqEncStateAux_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin l → Q) (R : Fin n → Q) (j : ℕ) :
    sebqEncStateAux L M R (j + 1) =
      if hj : j < l then (sebqEncColumn L (sebqEncStateAux L M R j) (M ⟨j, hj⟩)).2 else R :=
  rfl

/-- Column-by-column 2D encryption state array `sebqEncStateTable L M R : Fin (l + 1) → Fin n → Q`
storing the updated state columns `j = 0, ..., l` starting from `R`. -/
def sebqEncStateTable {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin l → Q) (R : Fin n → Q) (j : Fin (l + 1)) : Fin n → Q :=
  sebqEncStateAux L M R j.val

/-- Definitional unfolding of `sebqEncStateTable`. -/
lemma sebqEncStateTable_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin l → Q) (R : Fin n → Q) (j : Fin (l + 1)) :
    sebqEncStateTable L M R j = sebqEncStateAux L M R j.val :=
  rfl

/-- Column `0` of `sebqEncStateTable` is the initial vector `R`. -/
@[simp]
lemma sebqEncStateTable_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin l → Q) (R : Fin n → Q) :
    sebqEncStateTable L M R 0 = R :=
  rfl

/-- Column `j.succ` of `sebqEncStateTable` is the updated state produced by `sebqEncColumn`. -/
@[simp]
lemma sebqEncStateTable_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin l → Q) (R : Fin n → Q) (j : Fin l) :
    sebqEncStateTable L M R j.succ =
      (sebqEncColumn L (sebqEncStateTable L M R j.castSucc) (M j)).2 := by
  rw [sebqEncStateTable, Fin.val_succ, sebqEncStateAux]
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

/-- Full 2D table encryption returning the `l` recorded ciphertext blocks `c_j` together with the
final `n`-block state column after processing all `l` columns. -/
def sebqEncTable {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin l → Q) (R : Fin n → Q) : (Fin l → Q) × (Fin n → Q) :=
  (fun j : Fin l ↦ (sebqEncColumn L (sebqEncStateTable L M R j.castSucc) (M j)).1,
   sebqEncStateTable L M R (Fin.last l))

/-- Definitional unfolding of `sebqEncTable`. -/
lemma sebqEncTable_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (M : Fin l → Q) (R : Fin n → Q) :
    sebqEncTable L M R =
      (fun j : Fin l ↦ (sebqEncColumn L (sebqEncStateTable L M R j.castSucc) (M j)).1,
       sebqEncStateTable L M R (Fin.last l)) :=
  rfl

private lemma sebqEncStateTable_succ_eq {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (M : Fin (l + 1) → Q) (R : Fin n → Q) (j : Fin (l + 1)) :
    sebqEncStateTable L M R j.succ =
      sebqEncStateTable L (Fin.tail M) (sebqEncColumn L R (M 0)).2 j := by
  induction j using Fin.induction with
  | zero => rw [sebqEncStateTable_succ, Fin.castSucc_zero, sebqEncStateTable_zero,
      sebqEncStateTable_zero]
  | succ k ih =>
    rw [sebqEncStateTable_succ, Fin.castSucc_succ, ih, sebqEncStateTable_succ]
    rfl

/-- Equivalence of the 2D table encryption algorithm and `eTransform`: both ciphertext blocks and
final state match `eTransform L M R` for all `l, n` with `0 < n`. -/
theorem sebqEncTable_eq_eTransform {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hn : 0 < n) (M : Fin l → Q) (R : Fin n → Q) :
    sebqEncTable L M R = eTransform L M R := by
  induction l generalizing R with
  | zero =>
    refine Prod.ext (funext fun i ↦ i.elim0) (funext fun i ↦ ?_)
    rw [sebqEncTable_def, eTransform_zero]
    change sebqEncStateTable L M R 0 i = R i
    rw [sebqEncStateTable_zero]
  | succ k ih =>
    rw [sebqEncTable_def, eTransform_succ]
    have hstep : sebqEncColumn L R (M 0) = (eFold L R (M 0), eVec L (M 0) R) := by
      rw [sebqEncColumn_eq_sebqEncStep L hn, sebqEncStep_def]
    have hfst0 : (sebqEncColumn L R (M 0)).1 = eFold L R (M 0) :=
      congrArg Prod.fst hstep
    have hsnd0 : (sebqEncColumn L R (M 0)).2 = eVec L (M 0) R :=
      congrArg Prod.snd hstep
    have ihk := ih (Fin.tail M) (eVec L (M 0) R)
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · induction i using Fin.induction with
      | zero =>
        change (sebqEncColumn L (sebqEncStateTable L M R 0) (M 0)).1 = eFold L R (M 0)
        rw [sebqEncStateTable_zero, hfst0]
      | succ j _ =>
        change (sebqEncColumn L (sebqEncStateTable L M R j.castSucc.succ) (M j.succ)).1 =
          (eTransform L (Fin.tail M) (eVec L (M 0) R)).1 j
        rw [sebqEncStateTable_succ_eq, hsnd0, ← ihk, sebqEncTable_def]
        rfl
    · change sebqEncStateTable L M R (Fin.last k).succ i =
        (eTransform L (Fin.tail M) (eVec L (M 0) R)).2 i
      rw [sebqEncStateTable_succ_eq, hsnd0, ← ihk, sebqEncTable_def]

/-- Auxiliary downward recurrence computing entry `m - d` of a decryption column from bottom
entry `c`. -/
noncomputable def sebqDecRawAux {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) : ℕ → Q
  | 0 => c
  | d + 1 =>
    if _h : d + 1 ≤ m then
      L.ldiv (prevCol ⟨m - d, by omega⟩) (sebqDecRawAux L prevCol c d)
    else
      c

/-- Base case `d = 0` of `sebqDecRawAux`. -/
@[simp]
lemma sebqDecRawAux_zero {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) :
    sebqDecRawAux L prevCol c 0 = c :=
  rfl

/-- Step case `d + 1` of `sebqDecRawAux`. -/
lemma sebqDecRawAux_succ {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) (d : ℕ) :
    sebqDecRawAux L prevCol c (d + 1) =
      if _h : d + 1 ≤ m then
        L.ldiv (prevCol ⟨m - d, by omega⟩) (sebqDecRawAux L prevCol c d)
      else c :=
  rfl

/-- Un-updated column `j` of the 2D decryption algorithm for `n = m + 1`, initializing
`k_{n,j} = c` and computing `k_{i-1,j} = k_{i,j-1} \ k_{i,j}` downward from `i = n` to `2`. -/
noncomputable def sebqDecRawColumn {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) (i : Fin (m + 1)) : Q :=
  sebqDecRawAux L prevCol c (m - i.val)

/-- Definitional unfolding of `sebqDecRawColumn`. -/
lemma sebqDecRawColumn_def {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) (i : Fin (m + 1)) :
    sebqDecRawColumn L prevCol c i = sebqDecRawAux L prevCol c (m - i.val) :=
  rfl

/-- Bottom entry `Fin.last m` (`k_{n,j}`) of `sebqDecRawColumn` is initialized to `c`. -/
@[simp]
lemma sebqDecRawColumn_last {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) :
    sebqDecRawColumn L prevCol c (Fin.last m) = c := by
  simp [sebqDecRawColumn]

/-- Downward recurrence `k_{i-1,j} = k_{i,j-1} \ k_{i,j}` for `sebqDecRawColumn`. -/
theorem sebqDecRawColumn_castSucc {Q : Type*} (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) (i : Fin m) :
    sebqDecRawColumn L prevCol c i.castSucc =
      L.ldiv (prevCol i.succ) (sebqDecRawColumn L prevCol c i.succ) := by
  have hsub : m - (i.castSucc : Fin (m + 1)).val = (m - i.succ.val) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hle : (m - i.succ.val) + 1 ≤ m := by
    simp only [Fin.val_succ]
    omega
  have hidx : (⟨m - (m - i.succ.val), by omega⟩ : Fin (m + 1)) = i.succ := by
    ext
    simp only [Fin.val_succ]
    omega
  rw [sebqDecRawColumn, hsub, sebqDecRawAux, dite_eq_left hle, hidx]
  rfl

private lemma sebqDecRawColumn_eq_gVecAux {Q : Type*} (L : LatinSquare Q) (m : ℕ)
    (prevCol : Fin (m + 1) → Q) (c : Q) :
    sebqDecRawColumn L prevCol c = gVecAux L c prevCol := by
  ext ⟨i, hi⟩
  have hd : ∀ d : ℕ, i + d = m →
      sebqDecRawColumn L prevCol c ⟨i, hi⟩ = gVecAux L c prevCol ⟨i, hi⟩ := by
    intro d
    induction d generalizing i with
    | zero =>
      intro h
      have him : (⟨i, hi⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [← h])
      rw [him, sebqDecRawColumn_last, gVecAux_last]
    | succ d ih =>
      intro h
      rcases m with _ | m'
      · omega
      · let j : Fin (m' + 1) := ⟨i, by omega⟩
        have hj1 : (⟨i, hi⟩ : Fin (m' + 2)) = j.castSucc := rfl
        have hj2 : j.succ = ⟨i + 1, by omega⟩ := rfl
        rw [hj1, sebqDecRawColumn_castSucc, gVecAux_castSucc, hj2,
          ih (i + 1) (by omega) (by omega)]
  exact hd (m - i) (by omega)

/-- Single column update of the 2D decryption algorithm: computes `k_{n,j} = c` and
`k_{i-1,j} = k_{i,j-1} \ k_{i,j}` for `i = n` down to `2`, recovers `m_j = k_{1,j-1} \ k_{1,j}`,
and updates `k_{n,j} ← k_{1,j} + ... + k_{n,j}`. -/
noncomputable def sebqDecColumn {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    {n : ℕ} → (Fin n → Q) → Q → Q × (Fin n → Q)
  | 0, _, c => (c, Fin.elim0)
  | _ + 1, prevCol, c =>
    let raw := sebqDecRawColumn L prevCol c
    (L.ldiv (prevCol 0) (raw 0), xorTail raw)

/-- Definitional unfolding of `sebqDecColumn` on `Fin (m + 1) → Q`. -/
lemma sebqDecColumn_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {m : ℕ}
    (prevCol : Fin (m + 1) → Q) (c : Q) :
    sebqDecColumn L prevCol c =
      let raw := sebqDecRawColumn L prevCol c
      (L.ldiv (prevCol 0) (raw 0), xorTail raw) :=
  rfl

/-- Each column of the 2D decryption algorithm agrees with `sebqDecStep L c prevCol` for `0 < n`. -/
theorem sebqDecColumn_eq_sebqDecStep {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {n : ℕ}
    (hn : 0 < n) (prevCol : Fin n → Q) (c : Q) :
    sebqDecColumn L prevCol c = sebqDecStep L c prevCol := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sebqDecColumn_def, sebqDecStep_def, sebqDecRawColumn_eq_gVecAux]
  dsimp only
  have h0 : L (prevCol 0) (dFold L prevCol c) = gVecAux L c prevCol 0 := by
    rw [← eVecAux_zero_idx L (dFold L prevCol c) prevCol, eVecAux_dFold]
  have hm : L.ldiv (prevCol 0) (gVecAux L c prevCol 0) = dFold L prevCol c :=
    L.ldiv_eq_iff.mpr h0
  rw [hm, dVec_def]

/-- Auxiliary column-by-column recurrence for the 2D decryption state array. -/
noncomputable def sebqDecStateAux {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin l → Q) (R : Fin n → Q) : ℕ → Fin n → Q
  | 0 => R
  | j + 1 =>
    if hj : j < l then
      (sebqDecColumn L (sebqDecStateAux L C R j) (C ⟨j, hj⟩)).2
    else
      R

/-- Base case `j = 0` of `sebqDecStateAux`. -/
@[simp]
lemma sebqDecStateAux_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin l → Q) (R : Fin n → Q) :
    sebqDecStateAux L C R 0 = R :=
  rfl

/-- Step case `j + 1` of `sebqDecStateAux`. -/
lemma sebqDecStateAux_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin l → Q) (R : Fin n → Q) (j : ℕ) :
    sebqDecStateAux L C R (j + 1) =
      if hj : j < l then (sebqDecColumn L (sebqDecStateAux L C R j) (C ⟨j, hj⟩)).2 else R :=
  rfl

/-- Column-by-column 2D decryption state array `sebqDecStateTable L C R : Fin (l + 1) → Fin n → Q`
storing the updated state columns `j = 0, ..., l` starting from `R`. -/
noncomputable def sebqDecStateTable {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin l → Q) (R : Fin n → Q) (j : Fin (l + 1)) : Fin n → Q :=
  sebqDecStateAux L C R j.val

/-- Definitional unfolding of `sebqDecStateTable`. -/
lemma sebqDecStateTable_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin l → Q) (R : Fin n → Q) (j : Fin (l + 1)) :
    sebqDecStateTable L C R j = sebqDecStateAux L C R j.val :=
  rfl

/-- Column `0` of `sebqDecStateTable` is the initial vector `R`. -/
@[simp]
lemma sebqDecStateTable_zero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin l → Q) (R : Fin n → Q) :
    sebqDecStateTable L C R 0 = R :=
  rfl

/-- Column `j.succ` of `sebqDecStateTable` is the updated state produced by `sebqDecColumn`. -/
@[simp]
lemma sebqDecStateTable_succ {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin l → Q) (R : Fin n → Q) (j : Fin l) :
    sebqDecStateTable L C R j.succ =
      (sebqDecColumn L (sebqDecStateTable L C R j.castSucc) (C j)).2 := by
  rw [sebqDecStateTable, Fin.val_succ, sebqDecStateAux]
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

/-- Full 2D table decryption returning the `l` recovered plaintext blocks `m_j` together with the
final `n`-block state column after processing all `l` columns. -/
noncomputable def sebqDecTable {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin l → Q) (R : Fin n → Q) : (Fin l → Q) × (Fin n → Q) :=
  (fun j : Fin l ↦ (sebqDecColumn L (sebqDecStateTable L C R j.castSucc) (C j)).1,
   sebqDecStateTable L C R (Fin.last l))

/-- Definitional unfolding of `sebqDecTable`. -/
lemma sebqDecTable_def {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) {l n : ℕ}
    (C : Fin l → Q) (R : Fin n → Q) :
    sebqDecTable L C R =
      (fun j : Fin l ↦ (sebqDecColumn L (sebqDecStateTable L C R j.castSucc) (C j)).1,
       sebqDecStateTable L C R (Fin.last l)) :=
  rfl

private lemma sebqDecStateTable_succ_eq {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (C : Fin (l + 1) → Q) (R : Fin n → Q) (j : Fin (l + 1)) :
    sebqDecStateTable L C R j.succ =
      sebqDecStateTable L (Fin.tail C) (sebqDecColumn L R (C 0)).2 j := by
  induction j using Fin.induction with
  | zero => rw [sebqDecStateTable_succ, Fin.castSucc_zero, sebqDecStateTable_zero,
      sebqDecStateTable_zero]
  | succ k ih =>
    rw [sebqDecStateTable_succ, Fin.castSucc_succ, ih, sebqDecStateTable_succ]
    rfl

/-- Equivalence of the 2D table decryption algorithm and `dTransform`: both plaintext blocks and
final state match `dTransform L C R` for all `l, n` with `0 < n`. -/
theorem sebqDecTable_eq_dTransform {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hn : 0 < n) (C : Fin l → Q) (R : Fin n → Q) :
    sebqDecTable L C R = dTransform L C R := by
  induction l generalizing R with
  | zero =>
    refine Prod.ext (funext fun i ↦ i.elim0) (funext fun i ↦ ?_)
    rw [sebqDecTable_def, dTransform_zero]
    change sebqDecStateTable L C R 0 i = R i
    rw [sebqDecStateTable_zero]
  | succ k ih =>
    rw [sebqDecTable_def, dTransform_succ]
    have hstep : sebqDecColumn L R (C 0) = (dFold L R (C 0), dVec L (C 0) R) := by
      rw [sebqDecColumn_eq_sebqDecStep L hn, sebqDecStep_def]
    have hfst0 : (sebqDecColumn L R (C 0)).1 = dFold L R (C 0) :=
      congrArg Prod.fst hstep
    have hsnd0 : (sebqDecColumn L R (C 0)).2 = dVec L (C 0) R :=
      congrArg Prod.snd hstep
    have ihk := ih (Fin.tail C) (dVec L (C 0) R)
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · induction i using Fin.induction with
      | zero =>
        change (sebqDecColumn L (sebqDecStateTable L C R 0) (C 0)).1 = dFold L R (C 0)
        rw [sebqDecStateTable_zero, hfst0]
      | succ j _ =>
        change (sebqDecColumn L (sebqDecStateTable L C R j.castSucc.succ) (C j.succ)).1 =
          (dTransform L (Fin.tail C) (dVec L (C 0) R)).1 j
        rw [sebqDecStateTable_succ_eq, hsnd0, ← ihk, sebqDecTable_def]
        rfl
    · change sebqDecStateTable L C R (Fin.last k).succ i =
        (dTransform L (Fin.tail C) (dVec L (C 0) R)).2 i
      rw [sebqDecStateTable_succ_eq, hsnd0, ← ihk, sebqDecTable_def]

/-- Round-trip inversion of the 2D table encryption and decryption algorithms for all `l, n` with
`0 < n`. -/
theorem sebqDecTable_sebqEncTable {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hn : 0 < n) (M : Fin l → Q) (R : Fin n → Q) :
    sebqDecTable L (sebqEncTable L M R).1 R = (M, (sebqEncTable L M R).2) := by
  rw [sebqEncTable_eq_eTransform L hn, sebqDecTable_eq_dTransform L hn]
  exact dTransform_eTransform L hn M R

end TableAlgorithms

/-! ### Probabilistic SEBQ Scheme, Correctness, and Key-Space Cardinality -/

section ProbabilisticScheme

/-- SEBQ key space for block bit-length `k`: Latin squares of order `2^k` over `Fin k → ZMod 2`. -/
abbrev SebqKey (k : ℕ) : Type :=
  LatinSquare (Fin k → ZMod 2)

/-- SEBQ plaintext space for `l` blocks of `k` bits each. -/
abbrev SebqPlaintext (k l : ℕ) : Type :=
  Fin l → (Fin k → ZMod 2)

/-- SEBQ ciphertext space consisting of an `n`-block initial vector `R` and `l`-block ciphertext
payload `C`. -/
abbrev SebqCiphertext (k l n : ℕ) : Type :=
  (Fin n → (Fin k → ZMod 2)) × (Fin l → (Fin k → ZMod 2))

/-- Fintype instance on `SebqKey k` derived from `LatinSquare.instFinite`. -/
noncomputable scoped instance instFintypeSebqKey (k : ℕ) : Fintype (SebqKey k) :=
  Fintype.ofFinite (SebqKey k)

/-- Nonemptiness of `SebqKey k` witnessed by the additive group Latin square on `Fin k → ZMod 2`. -/
scoped instance instNonemptySebqKey (k : ℕ) : Nonempty (SebqKey k) :=
  ⟨LatinSquare.add (Fin k → ZMod 2)⟩

open scoped Papers.arxiv_2408_04490

/-- SEBQ key-generation algorithm sampling a Latin square uniformly at random from `SebqKey k`. -/
noncomputable def sebqKeygen (k : ℕ) : PMF (SebqKey k) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (SebqKey k) : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- Definitional unfolding of `sebqKeygen`. -/
lemma sebqKeygen_def (k : ℕ) :
    sebqKeygen k =
      PMF.ofFintype (fun _ : SebqKey k ↦ (Fintype.card (SebqKey k) : ENNReal)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)) :=
  rfl

/-- Probability mass of any key `L : SebqKey k` under `sebqKeygen k`. -/
@[simp]
theorem sebqKeygen_apply (k : ℕ) (L : SebqKey k) :
    sebqKeygen k L = (Fintype.card (SebqKey k) : ENNReal)⁻¹ :=
  rfl

/-- Every key `L : SebqKey k` lies in the support of `sebqKeygen k`. -/
theorem mem_support_sebqKeygen (k : ℕ) (L : SebqKey k) :
    L ∈ (sebqKeygen k).support := by
  rw [sebqKeygen, PMF.mem_support_ofFintype_iff]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Probabilistic SEBQ encryption algorithm sampling an `n`-block initial vector `R` uniformly at
random and outputting `(R, sebqEncryptWithIV L R M)`. -/
noncomputable def sebqEnc (k l n : ℕ) (L : SebqKey k) (M : SebqPlaintext k l) :
    PMF (SebqCiphertext k l n) :=
  (PMF.ofFintype
    (fun _ : Fin n → (Fin k → ZMod 2) ↦
      (Fintype.card (Fin n → (Fin k → ZMod 2)) : ENNReal)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))).map fun R ↦
    (R, sebqEncryptWithIV L R M)

/-- Definitional unfolding of `sebqEnc`. -/
lemma sebqEnc_def (k l n : ℕ) (L : SebqKey k) (M : SebqPlaintext k l) :
    sebqEnc k l n L M =
      (PMF.ofFintype
        (fun _ : Fin n → (Fin k → ZMod 2) ↦
          (Fintype.card (Fin n → (Fin k → ZMod 2)) : ENNReal)⁻¹)
        (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel
            (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _))).map fun R ↦
        (R, sebqEncryptWithIV L R M) :=
  rfl

/-- Support characterization for `sebqEnc k l n L M`: a ciphertext `(R, C)` has nonzero probability
if and only if `C = sebqEncryptWithIV L R M`. -/
theorem mem_support_sebqEnc_iff (k l n : ℕ) (L : SebqKey k)
    (M : SebqPlaintext k l) (C : SebqCiphertext k l n) :
    C ∈ (sebqEnc k l n L M).support ↔ C.2 = sebqEncryptWithIV L C.1 M := by
  rw [sebqEnc, PMF.mem_support_map_iff]
  simp only [PMF.mem_support_ofFintype_iff, ne_eq, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top,
    not_false_eq_true, true_and]
  exact ⟨fun ⟨R, hR⟩ ↦ hR ▸ rfl, fun h ↦ ⟨C.1, Prod.ext rfl h.symm⟩⟩

/-- Exact probability mass of `C : SebqCiphertext k l n` under `sebqEnc k l n L M`. -/
@[simp]
theorem sebqEnc_apply (k l n : ℕ) (L : SebqKey k)
    (M : SebqPlaintext k l) (C : SebqCiphertext k l n) :
    sebqEnc k l n L M C =
      if C.2 = sebqEncryptWithIV L C.1 M then ((2 ^ (n * k) : ℕ) : ENNReal)⁻¹ else 0 := by
  split_ifs with h
  · rw [sebqEnc, PMF.map_apply]
    have hcard : Fintype.card (Fin n → (Fin k → ZMod 2)) = 2 ^ (n * k) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ZMod.card, ← pow_mul, mul_comm]
    rw [tsum_eq_single C.1]
    · have hC : C = (C.1, sebqEncryptWithIV L C.1 M) := Prod.ext rfl h
      rw [ite_eq_left hC, PMF.ofFintype_apply, hcard]
    · intro R hR
      have hne : C ≠ (R, sebqEncryptWithIV L R M) := fun heq ↦
        hR (Prod.ext_iff.mp heq).1.symm
      exact ite_eq_right hne
  · rw [PMF.apply_eq_zero_iff, mem_support_sebqEnc_iff]
    exact h

/-- Deterministic SEBQ decryption algorithm recovering `some (sebqDecryptWithIV L C.1 C.2)`. -/
noncomputable def sebqDec (k l n : ℕ) (L : SebqKey k) (C : SebqCiphertext k l n) :
    Option (SebqPlaintext k l) :=
  some (sebqDecryptWithIV L C.1 C.2)

/-- Definitional unfolding of `sebqDec`. -/
lemma sebqDec_def (k l n : ℕ) (L : SebqKey k) (C : SebqCiphertext k l n) :
    sebqDec k l n L C = some (sebqDecryptWithIV L C.1 C.2) :=
  rfl

/-- Evaluating `sebqDec k l n L C` returns `some (sebqDecryptWithIV L C.1 C.2)`. -/
@[simp]
theorem sebqDec_apply (k l n : ℕ) (L : SebqKey k) (C : SebqCiphertext k l n) :
    sebqDec k l n L C = some (sebqDecryptWithIV L C.1 C.2) :=
  rfl

/-- The probabilistic symmetric encryption scheme `SEBQ` with block size `k`, message block count
`l`, and chaining state length `n`. -/
noncomputable def sebqScheme (k l n : ℕ) :
    SymmEncScheme (SebqKey k) (SebqPlaintext k l) (SebqCiphertext k l n) where
  keygen := sebqKeygen k
  enc := sebqEnc k l n
  dec := sebqDec k l n

/-- Definitional unfolding of `sebqScheme`. -/
lemma sebqScheme_def (k l n : ℕ) :
    sebqScheme k l n = ⟨sebqKeygen k, sebqEnc k l n, sebqDec k l n⟩ :=
  rfl

/-- Key generation distribution of `sebqScheme k l n`. -/
@[simp]
theorem sebqScheme_keygen (k l n : ℕ) :
    (sebqScheme k l n).keygen = sebqKeygen k :=
  rfl

/-- Encryption algorithm of `sebqScheme k l n`. -/
@[simp]
theorem sebqScheme_enc (k l n : ℕ) (L : SebqKey k) (M : SebqPlaintext k l) :
    (sebqScheme k l n).enc L M = sebqEnc k l n L M :=
  rfl

/-- Decryption algorithm of `sebqScheme k l n`. -/
@[simp]
theorem sebqScheme_dec (k l n : ℕ) (L : SebqKey k) (C : SebqCiphertext k l n) :
    (sebqScheme k l n).dec L C = sebqDec k l n L C :=
  rfl

/-- Decryption correctness of `sebqScheme k l n` for every `k, l : ℕ` and every `0 < n`. -/
theorem sebqScheme_correct (k l n : ℕ) (hn : 0 < n) : (sebqScheme k l n).Correct := by
  rw [SymmEncScheme.correct_iff]
  intro L _ M C hC
  rw [sebqScheme_enc, mem_support_sebqEnc_iff] at hC
  rw [sebqScheme_dec, sebqDec_apply, hC, sebqDecryptWithIV_sebqEncryptWithIV L hn C.1 M]

/-- Cardinality of the SEBQ key space `SebqKey k` equals `LatinSquare.squareCount (Fin (2 ^ k))`. -/
theorem sebqKeySpace_card (k : ℕ) :
    Fintype.card (SebqKey k) = LatinSquare.squareCount (Fin (2 ^ k)) := by
  rw [← Nat.card_eq_fintype_card, ← LatinSquare.squareCount_def]
  have hcard : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  exact LatinSquare.squareCount_eq_of_equiv (Fintype.equivFinOfCardEq hcard)

/-- For `k = 1` (order `2`), the SEBQ key space has cardinality `2`. -/
theorem sebqKeySpace_card_one : Fintype.card (SebqKey 1) = 2 := by
  rw [sebqKeySpace_card]
  exact latinSquare_count_two

/-- For `k = 2` (order `4`), the SEBQ key space has cardinality `576`. -/
theorem sebqKeySpace_card_two : Fintype.card (SebqKey 2) = 576 := by
  rw [sebqKeySpace_card]
  exact latinSquare_count_four

end ProbabilisticScheme

/-! ### Concrete Non-Associative $\mathbb{F}_2^2$ and Order-5 Witnesses -/

section ConcreteWitnesses

/-- Concrete non-associative Latin square `sebqSampleQuasigroup2 : SebqKey 2` on
`Fin 2 → ZMod 2`, obtained by twisting vector addition on the left by
`Equiv.swap ![1, 0] ![1, 1]`. -/
def sebqSampleQuasigroup2 : SebqKey 2 where
  toFun x y := Equiv.swap ![1, 0] ![1, 1] x + y
  row_bijective x := (Equiv.addLeft (Equiv.swap ![1, 0] ![1, 1] x)).bijective
  col_bijective y :=
    (Equiv.addRight y).bijective.comp (Equiv.swap ![1, 0] ![1, 1]).bijective

/-- Definitional unfolding of `sebqSampleQuasigroup2`. -/
lemma sebqSampleQuasigroup2_def :
    sebqSampleQuasigroup2 =
      ⟨fun x y ↦ Equiv.swap ![1, 0] ![1, 1] x + y,
        sebqSampleQuasigroup2.row_bijective, sebqSampleQuasigroup2.col_bijective⟩ :=
  rfl

/-- Evaluating `sebqSampleQuasigroup2` at `(x, y)` returns `Equiv.swap ![1, 0] ![1, 1] x + y`. -/
@[simp, grind =]
lemma sebqSampleQuasigroup2_apply (x y : Fin 2 → ZMod 2) :
    sebqSampleQuasigroup2 x y = Equiv.swap ![1, 0] ![1, 1] x + y :=
  rfl

/-- Explicit left division in `sebqSampleQuasigroup2`:
`x \ z = Equiv.swap ![1, 0] ![1, 1] x + z`. -/
@[simp, grind =]
theorem sebqSampleQuasigroup2_ldiv (x z : Fin 2 → ZMod 2) :
    sebqSampleQuasigroup2.ldiv x z = Equiv.swap ![1, 0] ![1, 1] x + z := by
  rw [LatinSquare.ldiv_eq_iff, sebqSampleQuasigroup2_apply]
  ext i
  have h2 : ∀ u v : ZMod 2, u + (u + v) = v := by decide
  exact h2 _ (z i)

/-- `sebqSampleQuasigroup2` is non-associative on `Fin 2 → ZMod 2`. -/
theorem sebqSampleQuasigroup2_not_associative :
    ∃ a b c : Fin 2 → ZMod 2,
      sebqSampleQuasigroup2 (sebqSampleQuasigroup2 a b) c ≠
        sebqSampleQuasigroup2 a (sebqSampleQuasigroup2 b c) :=
  ⟨![1, 0], ![0, 1], ![0, 0], by decide⟩

/-- Universal chained round-trip decryption correctness on `sebqSampleQuasigroup2` for `0 < n`. -/
theorem sebqSampleQuasigroup2_roundtrip {l n : ℕ} (hn : 0 < n)
    (R : Fin n → (Fin 2 → ZMod 2)) (M : Fin l → (Fin 2 → ZMod 2)) :
    sebqDecryptWithIV sebqSampleQuasigroup2 R
      (sebqEncryptWithIV sebqSampleQuasigroup2 R M) = M :=
  sebqDecryptWithIV_sebqEncryptWithIV sebqSampleQuasigroup2 hn R M

/-- Explicit 2-block encryption and decryption witness on `sebqSampleQuasigroup2` over
`Fin 2 → ZMod 2`. -/
theorem sebqSampleQuasigroup2_concrete_example :
    let R : Fin 2 → (Fin 2 → ZMod 2) := ![![1, 0], ![0, 1]]
    let M : Fin 2 → (Fin 2 → ZMod 2) := ![![0, 1], ![1, 0]]
    let C : Fin 2 → (Fin 2 → ZMod 2) := ![![1, 1], ![0, 0]]
    sebqEncryptWithIV sebqSampleQuasigroup2 R M = C ∧
      sebqDecryptWithIV sebqSampleQuasigroup2 R C = M := by
  dsimp only
  simp only [sebqEncryptWithIV_def, sebqDecryptWithIV_def, eTransformText_def, dTransformText_def,
    eTransform_succ, eTransform_zero, dTransform_succ, dTransform_zero, eFold_succ, eFold_zero,
    dFold_succ, dFold_zero, eVec_def, dVec_def, eVecAux_zero_idx, gVecAux_one,
    gVecAux_succ_succ_zero, xorTail_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    sebqSampleQuasigroup2_apply, sebqSampleQuasigroup2_ldiv]
  constructor <;> decide

/-- Universal chained round-trip decryption correctness on `table1Quasigroup` over `Fin 5` for
`0 < n`. -/
theorem table1Quasigroup_roundtrip {l n : ℕ} (hn : 0 < n)
    (R : Fin n → Fin 5) (M : Fin l → Fin 5) :
    sebqDecryptWithIV table1Quasigroup R (sebqEncryptWithIV table1Quasigroup R M) = M :=
  sebqDecryptWithIV_sebqEncryptWithIV table1Quasigroup hn R M

/-- Explicit 2-block encryption and decryption witness on the non-associative order-`5`
quasigroup `table1Quasigroup` over `Fin 5`. -/
theorem table1Quasigroup_concrete_example :
    let R : Fin 2 → Fin 5 := ![1, 2]
    let M : Fin 2 → Fin 5 := ![2, 4]
    let C : Fin 2 → Fin 5 := ![1, 3]
    sebqEncryptWithIV table1Quasigroup R M = C ∧
      sebqDecryptWithIV table1Quasigroup R C = M := by
  dsimp only
  simp only [sebqEncryptWithIV_def, sebqDecryptWithIV_def, eTransformText_def, dTransformText_def,
    eTransform_succ, eTransform_zero, dTransform_succ, dTransform_zero, eFold_succ, eFold_zero,
    dFold_succ, dFold_zero, eVec_def, dVec_def, eVecAux_zero_idx, gVecAux_one,
    gVecAux_succ_succ_zero, xorTail_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.reduceAdd, Nat.reduceLT, ↓reduceIte,
    ← table1Parastrophe_eq_ldiv, table1Quasigroup_apply, table1Parastrophe_apply]
  constructor <;> decide

end ConcreteWitnesses

end

end Papers.arxiv_2408_04490
