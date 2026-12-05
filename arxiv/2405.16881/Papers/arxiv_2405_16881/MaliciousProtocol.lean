module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dektiarev, Nikolay Vereshchagin,
   "Half-duplex communication complexity with adversary can be less than the classical
   communication complexity", arXiv:2405.16881, https://arxiv.org/abs/2405.16881, DOI:
   https://doi.org/10.4213/sm10159e. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.HalfDuplexProtocol

/-!
# Five-Round Malicious Half-Duplex Protocol and Total Separation Functions `U`, `S`, and `M`

Construction and upper-bound analysis of the 5-round half-duplex protocol `\Pi` against a
malicious adversary and its induced total functions from Section 5.1 of Dektiarev and Vereshchagin
(`arXiv:2405.16881`):

1. **2--5-transcript quotient decoder**: `transcriptBitsToNat` and `decodeTranscript25`,
   collapsing the four silent-round periodic transcripts `0000`, `0101`, `1010`, `1111` to
   `0 : Fin 16` and preserving the remaining twelve 4-bit transcripts injectively.
2. **Input carriers of the final realization**: finite carriers `EtaArg` (`4`), `EtaMap` (`16`),
   `PsiMap` (`64`), `PhiMap` (`8`), `MaliciousAlice` (`144`), and `MaliciousBob` (`17`), with
   explicit `Fintype` equivalences and step-evaluation combinators.
3. **Protocol `\Pi` and total function `U`**: the 5-round half-duplex protocol `maliciousProtocol`
   with half-duplex Round 1 and classical Rounds 2--5, symbolic verification of
   `maliciousProtocol.ComputesMalicious (some ∘ maliciousU)` and `HasHalfDuplexComplexity` `≤ 5`,
   and an explicit depth-6 classical `CommTree` proving `HasClassicalComplexity` `≤ 6`.
4. **First realization (`10 × 9`)**: embeddings `firstRealizationAlice` and `firstRealizationBob`,
   matrix agreement with the `10 × 9` table, half-duplex complexity `≤ 5`, and an explicit depth-5
   classical `CommTree` proving `HasClassicalComplexity (some ∘ firstRealizationFun) 5`.
5. **Sub-functions `S` (`15 × 13`) and `M` (`29 × 15`)**: injective embeddings
   `maliciousSAlice`, `maliciousSBob`, `maliciousMAlice`, and `maliciousMBob`, entry-by-entry
   agreement with the explicit matrices of `S` and `M`, half-duplex complexity `≤ 5`, and
   classical complexity `≤ 6`.
6. **Errata witness**: `errata_horiz_S4_formula_discrepancy` exhibiting the periodic-transcript
   collapse (`0 ≠ 4`) under the `\bar a` typo in the general `S_{aba\bar b}` display versus `4`
   under the intended `\bar b` condition.

## Main declarations

- `transcriptBitsToNat`, `decodeTranscript25`, `decodeTranscript25_eq_zero_iff`,
  `decodeTranscript25_eq_iff_of_ne_left`, `decodeTranscript25_eq_iff_of_ne_right`.
- `EtaArg`, `etaArgOf`, `EtaMap`, `PsiMap`, `PhiMap`, `MaliciousAlice`, `MaliciousBob`.
- `maliciousProtocol`, `maliciousU`, `maliciousProtocol_depth`,
  `maliciousProtocol_computesMalicious`, `hasHalfDuplexComplexity_maliciousU`,
  `maliciousUCommTree`, `hasClassicalComplexity_maliciousU`.
- `firstRealizationFun`, `firstRealizationMatrix`, `firstRealizationFun_eq_matrix`,
  `hasHalfDuplexComplexity_firstRealizationFun`, `hasClassicalComplexity_firstRealizationFun`.
- `maliciousS`, `maliciousSMatrix`, `maliciousS_eq_matrix`, `hasHalfDuplexComplexity_maliciousS`,
  `hasClassicalComplexity_maliciousS`.
- `maliciousMAlice`, `maliciousMBob`, `maliciousM`, `maliciousMMatrix`, `maliciousM_eq_matrix`,
  `hasHalfDuplexComplexity_maliciousM`, `hasClassicalComplexity_maliciousM`.
- `errata_horiz_S4_formula_discrepancy`.

## Source correspondence

- `main-eng.tex`, `\label{th-main}` (upper-bound
  half, lines 1108--1126): `hasHalfDuplexComplexity_maliciousU`,
  `hasClassicalComplexity_maliciousU`, `hasHalfDuplexComplexity_maliciousM`,
  `hasClassicalComplexity_maliciousM`.
- `\label{ss-general}` (lines 1129--1208): `transcriptBitsToNat`, `decodeTranscript25`,
  `maliciousProtocol`.
- Section 5.1.2 (lines 1210--1312): `firstRealizationAlice`, `firstRealizationBob`,
  `firstRealizationFun`, `firstRealizationMatrix`, `firstRealizationCommTree`,
  `hasClassicalComplexity_firstRealizationFun`.
- Section 5.1.3 (lines 1313--1363): `EtaArg`, `EtaMap`, `PsiMap`, `PhiMap`, `MaliciousAlice`,
  `MaliciousBob`, `maliciousU`, `maliciousProtocol_computesMalicious`.
- Section 5.1.4, `\label{pic111}` (lines 1364--1418): `maliciousSAlice`, `maliciousSBob`,
  `maliciousS`, `maliciousSMatrix`, `maliciousS_eq_matrix`.
- Section 5.1.5--5.1.6, `\label{pic2a}` (lines 1419--1718):
  `maliciousMAlice`, `maliciousMBob`, `maliciousM`, `maliciousMMatrix`, `maliciousM_eq_matrix`.

## Formalization Notes

- At `main-eng.tex` line 1950, the general formula for horizontal
  fooling rectangles with `a = c` writes `S_{aba\bar b} = \{a\psi \mid \psi(a) = b,
  \psi(aa) = \bar a\} \times \{\mathtt{r}\}`, whereas the explicit list at lines 1983--1986 writes
  the intended condition `\psi(aa) = \bar b` (e.g., `S_4 = \{0\psi \mid \psi(0) = 1,
  \psi(00) = 0\} \times \{\mathtt{r}\}`). Under `\psi(aa) = \bar a`, when `a = 0` and `b = 1` the
  2--5-transcript on `(0\psi, \mathtt{r})` is `0101`, which `decodeTranscript25` maps to `0 ≠ 4`;
  this is witnessed by `errata_horiz_S4_formula_discrepancy`.
-/

public section

namespace Papers.arxiv_2405_16881

open CommunicationComplexity
open scoped Matrix

/-! ### 2--5-Transcript Binary Encoding and Quotient Decoder -/

/-- Binary value `8 * a + 4 * b + 2 * c + d` in `Fin 16` of a 4-bit 2--5-transcript
`(a, b, c, d)`. -/
@[expose] def transcriptBitsToNat (a b c d : Bool) : Fin 16 :=
  ⟨8 * a.toNat + 4 * b.toNat + 2 * c.toNat + d.toNat, by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

lemma transcriptBitsToNat_def (a b c d : Bool) :
    transcriptBitsToNat a b c d =
      ⟨8 * a.toNat + 4 * b.toNat + 2 * c.toNat + d.toNat,
        (transcriptBitsToNat a b c d).isLt⟩ := rfl

@[simp] lemma val_transcriptBitsToNat (a b c d : Bool) :
    (transcriptBitsToNat a b c d).val = 8 * a.toNat + 4 * b.toNat + 2 * c.toNat + d.toNat := rfl

@[simp] lemma transcriptBitsToNat_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Bool} :
    transcriptBitsToNat a₁ b₁ c₁ d₁ = transcriptBitsToNat a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  cases a₁ <;> cases a₂ <;> revert b₁ c₁ d₁ b₂ c₂ d₂ <;> decide

@[simp] lemma transcriptBitsToNat_eq_zero_iff {a b c d : Bool} :
    transcriptBitsToNat a b c d = 0 ↔ a = false ∧ b = false ∧ c = false ∧ d = false := by
  revert a b c d; decide

/-- Output decoder on 4-bit 2--5-transcripts identifying the four silent-round periodic sequences
`0000` (`0`), `0101` (`5`), `1010` (`10`), and `1111` (`15`) with `0 : Fin 16` and leaving the
other twelve transcripts unchanged. -/
@[expose] def decodeTranscript25 (a b c d : Bool) : Fin 16 :=
  if a = c ∧ b = d then 0 else transcriptBitsToNat a b c d

lemma decodeTranscript25_def (a b c d : Bool) :
    decodeTranscript25 a b c d = if a = c ∧ b = d then 0 else transcriptBitsToNat a b c d := rfl

@[simp] lemma decodeTranscript25_periodic (a b : Bool) :
    decodeTranscript25 a b a b = 0 := by
  revert a b; decide

@[simp] lemma decodeTranscript25_eq_zero_iff {a b c d : Bool} :
    decodeTranscript25 a b c d = 0 ↔ a = c ∧ b = d := by
  revert a b c d; decide

lemma decodeTranscript25_ne_zero_iff {a b c d : Bool} :
    decodeTranscript25 a b c d ≠ 0 ↔ ¬ (a = c ∧ b = d) :=
  decodeTranscript25_eq_zero_iff.not

lemma decodeTranscript25_of_not_periodic {a b c d : Bool} (h : ¬ (a = c ∧ b = d)) :
    decodeTranscript25 a b c d = transcriptBitsToNat a b c d := by
  simp only [decodeTranscript25_def, h, ↓reduceIte]

lemma decodeTranscript25_of_ne_left {a b c d : Bool} (h : a ≠ c) :
    decodeTranscript25 a b c d = transcriptBitsToNat a b c d :=
  decodeTranscript25_of_not_periodic fun hp ↦ h hp.1

lemma decodeTranscript25_of_ne_right {a b c d : Bool} (h : b ≠ d) :
    decodeTranscript25 a b c d = transcriptBitsToNat a b c d :=
  decodeTranscript25_of_not_periodic fun hp ↦ h hp.2

/-- Any non-periodic 2--5-transcript is uniquely determined by its `decodeTranscript25` value. -/
theorem decodeTranscript25_eq_iff_of_not_periodic {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Bool}
    (h : ¬ (a₁ = c₁ ∧ b₁ = d₁)) :
    decodeTranscript25 a₁ b₁ c₁ d₁ = decodeTranscript25 a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  constructor
  · intro heq
    have h₂ : ¬ (a₂ = c₂ ∧ b₂ = d₂) := by
      intro hp₂
      have hz₂ : decodeTranscript25 a₂ b₂ c₂ d₂ = 0 := decodeTranscript25_eq_zero_iff.mpr hp₂
      exact h (decodeTranscript25_eq_zero_iff.mp (heq.trans hz₂))
    rw [decodeTranscript25_of_not_periodic h, decodeTranscript25_of_not_periodic h₂,
      transcriptBitsToNat_inj] at heq
    exact heq
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- When `a₁ ≠ c₁`, `decodeTranscript25 a₁ b₁ c₁ d₁` uniquely determines all four bits. -/
theorem decodeTranscript25_eq_iff_of_ne_left {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Bool} (h : a₁ ≠ c₁) :
    decodeTranscript25 a₁ b₁ c₁ d₁ = decodeTranscript25 a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  decodeTranscript25_eq_iff_of_not_periodic fun hp ↦ h hp.1

/-- When `b₁ ≠ d₁`, `decodeTranscript25 a₁ b₁ c₁ d₁` uniquely determines all four bits. -/
theorem decodeTranscript25_eq_iff_of_ne_right {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Bool} (h : b₁ ≠ d₁) :
    decodeTranscript25 a₁ b₁ c₁ d₁ = decodeTranscript25 a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  decodeTranscript25_eq_iff_of_not_periodic fun hp ↦ h hp.2

/-! ### Finite Input Carriers of the Final Realization -/

/-- Domain `{001, 010, 101, 110}` of Alice's map `\eta`, indexing triples `(m, i, k)` with
`i ≠ k`. -/
inductive EtaArg where
  /-- Triple `001` (`m = false`, `i = false`, `k = true`). -/
  | b001
  /-- Triple `010` (`m = false`, `i = true`, `k = false`). -/
  | b010
  /-- Triple `101` (`m = true`, `i = false`, `k = true`). -/
  | b101
  /-- Triple `110` (`m = true`, `i = true`, `k = false`). -/
  | b110
  deriving DecidableEq, Repr

/-- Canonical `EtaArg` associated to Round-1 bit `m` and Round-2 bit `i` when Round-4 bit is `!i`.
-/
@[expose] def etaArgOf (m i : Bool) : EtaArg :=
  match m, i with
  | false, false => .b001
  | false, true => .b010
  | true, false => .b101
  | true, true => .b110

lemma etaArgOf_def (m i : Bool) : etaArgOf m i = match m, i with
  | false, false => .b001
  | false, true => .b010
  | true, false => .b101
  | true, true => .b110 := rfl

@[simp] lemma etaArgOf_false_false : etaArgOf false false = .b001 := rfl
@[simp] lemma etaArgOf_false_true : etaArgOf false true = .b010 := rfl
@[simp] lemma etaArgOf_true_false : etaArgOf true false = .b101 := rfl
@[simp] lemma etaArgOf_true_true : etaArgOf true true = .b110 := rfl

@[simp] lemma etaArgOf_inj {m₁ i₁ m₂ i₂ : Bool} :
    etaArgOf m₁ i₁ = etaArgOf m₂ i₂ ↔ m₁ = m₂ ∧ i₁ = i₂ := by
  revert m₁ i₁ m₂ i₂; decide

/-- Equivalence between `EtaArg` and `Bool × Bool` via `(m, i) ↦ etaArgOf m i`. -/
@[expose] def etaArgEquiv : EtaArg ≃ Bool × Bool where
  toFun
    | .b001 => (false, false)
    | .b010 => (false, true)
    | .b101 => (true, false)
    | .b110 => (true, true)
  invFun p := etaArgOf p.1 p.2
  left_inv u := by cases u <;> rfl
  right_inv := fun ⟨m, i⟩ ↦ by cases m <;> cases i <;> rfl

/-- Finite-type instance on `EtaArg` (`4` elements). -/
instance instFintypeEtaArg : Fintype EtaArg :=
  Fintype.ofEquiv (Bool × Bool) etaArgEquiv.symm

@[simp] theorem card_etaArg : Fintype.card EtaArg = 4 := by
  simp [Fintype.card_congr etaArgEquiv]

/-- Alice's Round-5 response table `\eta : \{001, 010, 101, 110\} \to \{0, 1\}` when receiving in
Round 1 (`16` tables). -/
@[ext] structure EtaMap where
  /-- Fifth-round bit `\eta(001)` sent when `(m, i, k) = (false, false, true)`. -/
  v001 : Bool
  /-- Fifth-round bit `\eta(010)` sent when `(m, i, k) = (false, true, false)`. -/
  v010 : Bool
  /-- Fifth-round bit `\eta(101)` sent when `(m, i, k) = (true, false, true)`. -/
  v101 : Bool
  /-- Fifth-round bit `\eta(110)` sent when `(m, i, k) = (true, true, false)`. -/
  v110 : Bool
  deriving DecidableEq, Repr

/-- Evaluate `η : EtaMap` at `u : EtaArg`. -/
@[expose] def EtaMap.eval (η : EtaMap) : EtaArg → Bool
  | .b001 => η.v001
  | .b010 => η.v010
  | .b101 => η.v101
  | .b110 => η.v110

lemma EtaMap.eval_def (η : EtaMap) (u : EtaArg) : η.eval u = match u with
  | .b001 => η.v001
  | .b010 => η.v010
  | .b101 => η.v101
  | .b110 => η.v110 := rfl

@[simp] lemma EtaMap.eval_b001 (η : EtaMap) : η.eval .b001 = η.v001 := rfl
@[simp] lemma EtaMap.eval_b010 (η : EtaMap) : η.eval .b010 = η.v010 := rfl
@[simp] lemma EtaMap.eval_b101 (η : EtaMap) : η.eval .b101 = η.v101 := rfl
@[simp] lemma EtaMap.eval_b110 (η : EtaMap) : η.eval .b110 = η.v110 := rfl

/-- Construct an `EtaMap` from a function `EtaArg → Bool`. -/
@[expose] def EtaMap.ofFun (f : EtaArg → Bool) : EtaMap :=
  ⟨f .b001, f .b010, f .b101, f .b110⟩

@[simp] lemma EtaMap.ofFun_v001 (f : EtaArg → Bool) : (EtaMap.ofFun f).v001 = f .b001 := rfl
@[simp] lemma EtaMap.ofFun_v010 (f : EtaArg → Bool) : (EtaMap.ofFun f).v010 = f .b010 := rfl
@[simp] lemma EtaMap.ofFun_v101 (f : EtaArg → Bool) : (EtaMap.ofFun f).v101 = f .b101 := rfl
@[simp] lemma EtaMap.ofFun_v110 (f : EtaArg → Bool) : (EtaMap.ofFun f).v110 = f .b110 := rfl

@[simp] lemma EtaMap.eval_ofFun (f : EtaArg → Bool) (u : EtaArg) :
    (EtaMap.ofFun f).eval u = f u := by
  cases u <;> rfl

/-- Equivalence between `EtaMap` and `(Bool × Bool) × (Bool × Bool)`. -/
@[expose] def etaMapEquiv : EtaMap ≃ (Bool × Bool) × (Bool × Bool) where
  toFun η := ((η.v001, η.v010), (η.v101, η.v110))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- Finite-type instance on `EtaMap` (`16` elements). -/
instance instFintypeEtaMap : Fintype EtaMap :=
  Fintype.ofEquiv ((Bool × Bool) × (Bool × Bool)) etaMapEquiv.symm

@[simp] theorem card_etaMap : Fintype.card EtaMap = 16 := by
  simp [Fintype.card_congr etaMapEquiv]

/-- Alice's Round-3 and Round-5 strategy table `\psi : \{0, 1, 00, 01, 10, 11\} \to \{0, 1\}` when
sending in Round 1 (`64` tables). -/
@[ext] structure PsiMap where
  /-- Third-round bit `\psi(0)` sent after receiving `false` in Round 2. -/
  s0 : Bool
  /-- Third-round bit `\psi(1)` sent after receiving `true` in Round 2. -/
  s1 : Bool
  /-- Fifth-round bit `\psi(00)` sent after receiving `(false, false)` in Rounds 2 and 4. -/
  p00 : Bool
  /-- Fifth-round bit `\psi(01)` sent after receiving `(false, true)` in Rounds 2 and 4. -/
  p01 : Bool
  /-- Fifth-round bit `\psi(10)` sent after receiving `(true, false)` in Rounds 2 and 4. -/
  p10 : Bool
  /-- Fifth-round bit `\psi(11)` sent after receiving `(true, true)` in Rounds 2 and 4. -/
  p11 : Bool
  deriving DecidableEq, Repr

/-- Evaluate `\psi(a)` for Alice's Round-3 response to Round-2 bit `a`. -/
@[expose] def PsiMap.step3 (ψ : PsiMap) (a : Bool) : Bool :=
  match a with
  | false => ψ.s0
  | true => ψ.s1

lemma PsiMap.step3_def (ψ : PsiMap) (a : Bool) :
    ψ.step3 a = match a with | false => ψ.s0 | true => ψ.s1 := rfl

@[simp] lemma PsiMap.step3_false (ψ : PsiMap) : ψ.step3 false = ψ.s0 := rfl
@[simp] lemma PsiMap.step3_true (ψ : PsiMap) : ψ.step3 true = ψ.s1 := rfl

/-- Evaluate `\psi(ac)` for Alice's Round-5 response to Round-2 bit `a` and Round-4 bit `c`. -/
@[expose] def PsiMap.step5 (ψ : PsiMap) (a c : Bool) : Bool :=
  match a, c with
  | false, false => ψ.p00
  | false, true => ψ.p01
  | true, false => ψ.p10
  | true, true => ψ.p11

lemma PsiMap.step5_def (ψ : PsiMap) (a c : Bool) : ψ.step5 a c = match a, c with
  | false, false => ψ.p00
  | false, true => ψ.p01
  | true, false => ψ.p10
  | true, true => ψ.p11 := rfl

@[simp] lemma PsiMap.step5_false_false (ψ : PsiMap) : ψ.step5 false false = ψ.p00 := rfl
@[simp] lemma PsiMap.step5_false_true (ψ : PsiMap) : ψ.step5 false true = ψ.p01 := rfl
@[simp] lemma PsiMap.step5_true_false (ψ : PsiMap) : ψ.step5 true false = ψ.p10 := rfl
@[simp] lemma PsiMap.step5_true_true (ψ : PsiMap) : ψ.step5 true true = ψ.p11 := rfl

/-- Construct a `PsiMap` from Round-3 and Round-5 response functions. -/
@[expose] def PsiMap.ofStep (f3 : Bool → Bool) (f5 : Bool → Bool → Bool) : PsiMap :=
  ⟨f3 false, f3 true, f5 false false, f5 false true, f5 true false, f5 true true⟩

@[simp] lemma PsiMap.ofStep_s0 (f3 : Bool → Bool) (f5 : Bool → Bool → Bool) :
    (PsiMap.ofStep f3 f5).s0 = f3 false := rfl
@[simp] lemma PsiMap.ofStep_s1 (f3 : Bool → Bool) (f5 : Bool → Bool → Bool) :
    (PsiMap.ofStep f3 f5).s1 = f3 true := rfl
@[simp] lemma PsiMap.ofStep_p00 (f3 : Bool → Bool) (f5 : Bool → Bool → Bool) :
    (PsiMap.ofStep f3 f5).p00 = f5 false false := rfl
@[simp] lemma PsiMap.ofStep_p01 (f3 : Bool → Bool) (f5 : Bool → Bool → Bool) :
    (PsiMap.ofStep f3 f5).p01 = f5 false true := rfl
@[simp] lemma PsiMap.ofStep_p10 (f3 : Bool → Bool) (f5 : Bool → Bool → Bool) :
    (PsiMap.ofStep f3 f5).p10 = f5 true false := rfl
@[simp] lemma PsiMap.ofStep_p11 (f3 : Bool → Bool) (f5 : Bool → Bool → Bool) :
    (PsiMap.ofStep f3 f5).p11 = f5 true true := rfl

@[simp] lemma PsiMap.step3_ofStep (f3 : Bool → Bool) (f5 : Bool → Bool → Bool) (a : Bool) :
    (PsiMap.ofStep f3 f5).step3 a = f3 a := by
  cases a <;> rfl

@[simp] lemma PsiMap.step5_ofStep (f3 : Bool → Bool) (f5 : Bool → Bool → Bool) (a c : Bool) :
    (PsiMap.ofStep f3 f5).step5 a c = f5 a c := by
  cases a <;> cases c <;> rfl

/-- Equivalence between `PsiMap` and `(Bool × Bool) × (Bool × Bool) × (Bool × Bool)`. -/
@[expose] def psiMapEquiv : PsiMap ≃ (Bool × Bool) × (Bool × Bool) × (Bool × Bool) where
  toFun ψ := ((ψ.s0, ψ.s1), (ψ.p00, ψ.p01), (ψ.p10, ψ.p11))
  invFun p := ⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2⟩
  left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- Finite-type instance on `PsiMap` (`64` elements). -/
instance instFintypePsiMap : Fintype PsiMap :=
  Fintype.ofEquiv ((Bool × Bool) × (Bool × Bool) × (Bool × Bool)) psiMapEquiv.symm

@[simp] theorem card_psiMap : Fintype.card PsiMap = 64 := by
  simp [Fintype.card_congr psiMapEquiv]

/-- Bob's Round-2 and Round-4 strategy table `\phi : \{\Lambda, 0, 1\} \to \{0, 1\}` when sending
in Round 1 (`8` tables). -/
@[ext] structure PhiMap where
  /-- Second-round bit `\phi(\Lambda)` sent by Bob. -/
  lam : Bool
  /-- Fourth-round bit `\phi(0)` sent by Bob after receiving `false` in Round 3. -/
  b0 : Bool
  /-- Fourth-round bit `\phi(1)` sent by Bob after receiving `true` in Round 3. -/
  b1 : Bool
  deriving DecidableEq, Repr

/-- Evaluate `\phi(b)` for Bob's Round-4 response to Round-3 bit `b`. -/
@[expose] def PhiMap.step4 (φ : PhiMap) (b : Bool) : Bool :=
  match b with
  | false => φ.b0
  | true => φ.b1

lemma PhiMap.step4_def (φ : PhiMap) (b : Bool) :
    φ.step4 b = match b with | false => φ.b0 | true => φ.b1 := rfl

@[simp] lemma PhiMap.step4_false (φ : PhiMap) : φ.step4 false = φ.b0 := rfl
@[simp] lemma PhiMap.step4_true (φ : PhiMap) : φ.step4 true = φ.b1 := rfl

/-- Construct a `PhiMap` from its Round-2 bit `lam` and Round-4 function `f4`. -/
@[expose] def PhiMap.ofStep (lam : Bool) (f4 : Bool → Bool) : PhiMap :=
  ⟨lam, f4 false, f4 true⟩

@[simp] lemma PhiMap.ofStep_lam (lam : Bool) (f4 : Bool → Bool) :
    (PhiMap.ofStep lam f4).lam = lam := rfl
@[simp] lemma PhiMap.ofStep_b0 (lam : Bool) (f4 : Bool → Bool) :
    (PhiMap.ofStep lam f4).b0 = f4 false := rfl
@[simp] lemma PhiMap.ofStep_b1 (lam : Bool) (f4 : Bool → Bool) :
    (PhiMap.ofStep lam f4).b1 = f4 true := rfl

@[simp] lemma PhiMap.step4_ofStep (lam : Bool) (f4 : Bool → Bool) (b : Bool) :
    (PhiMap.ofStep lam f4).step4 b = f4 b := by
  cases b <;> rfl

/-- Equivalence between `PhiMap` and `Bool × Bool × Bool`. -/
@[expose] def phiMapEquiv : PhiMap ≃ Bool × Bool × Bool where
  toFun φ := (φ.lam, φ.b0, φ.b1)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Finite-type instance on `PhiMap` (`8` elements). -/
instance instFintypePhiMap : Fintype PhiMap :=
  Fintype.ofEquiv (Bool × Bool × Bool) phiMapEquiv.symm

@[simp] theorem card_phiMap : Fintype.card PhiMap = 8 := by
  simp [Fintype.card_congr phiMapEquiv]

/-- Alice's `144`-element input domain `\{\mathtt{r}\eta\} \cup \{j\psi\}` in the final
realization of protocol `\Pi`. -/
inductive MaliciousAlice where
  /-- Input `\mathtt{r}\eta`: listen in Round 1 and answer non-periodic Round-5 queries via
  `η`. -/
  | recv (η : EtaMap)
  /-- Input `j\psi`: send `j` in Round 1 and answer Rounds 3 and 5 via `ψ`. -/
  | send (j : Bool) (ψ : PsiMap)
  deriving DecidableEq, Repr

/-- Equivalence between `MaliciousAlice` and `EtaMap ⊕ (Bool × PsiMap)`. -/
@[expose] def maliciousAliceEquiv : MaliciousAlice ≃ EtaMap ⊕ (Bool × PsiMap) where
  toFun
    | .recv η => .inl η
    | .send j ψ => .inr (j, ψ)
  invFun
    | .inl η => .recv η
    | .inr (j, ψ) => .send j ψ
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ <;> rfl

/-- Finite-type instance on `MaliciousAlice` (`144` elements). -/
instance instFintypeMaliciousAlice : Fintype MaliciousAlice :=
  Fintype.ofEquiv (EtaMap ⊕ (Bool × PsiMap)) maliciousAliceEquiv.symm

@[simp] theorem card_maliciousAlice : Fintype.card MaliciousAlice = 144 := by
  simp [Fintype.card_congr maliciousAliceEquiv]

/-- Bob's `17`-element input domain `\{\mathtt{r}\} \cup \{i\phi\}` in the final realization of
protocol `\Pi`. -/
inductive MaliciousBob where
  /-- Input `\mathtt{r}`: listen in Round 1 and echo the received bit in Rounds 2 and 4. -/
  | recv
  /-- Input `i\phi`: send `i` in Round 1 and answer Rounds 2 and 4 via `φ`. -/
  | send (i : Bool) (φ : PhiMap)
  deriving DecidableEq, Repr

/-- Equivalence between `MaliciousBob` and `Unit ⊕ (Bool × PhiMap)`. -/
@[expose] def maliciousBobEquiv : MaliciousBob ≃ Unit ⊕ (Bool × PhiMap) where
  toFun
    | .recv => .inl ()
    | .send i φ => .inr (i, φ)
  invFun
    | .inl () => .recv
    | .inr (i, φ) => .send i φ
  left_inv y := by cases y <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨_, _⟩ <;> rfl

/-- Finite-type instance on `MaliciousBob` (`17` elements). -/
instance instFintypeMaliciousBob : Fintype MaliciousBob :=
  Fintype.ofEquiv (Unit ⊕ (Bool × PhiMap)) maliciousBobEquiv.symm

@[simp] theorem card_maliciousBob : Fintype.card MaliciousBob = 17 := by
  simp [Fintype.card_congr maliciousBobEquiv]

/-! ### Five-Round Half-Duplex Protocol `\Pi` and Total Function `U` -/

private def eventBit : HalfDuplexEvent → Bool
  | .sent b | .received b => b

private def aliceRound1Action : MaliciousAlice → HalfDuplexAction
  | .recv _ => .receive
  | .send j _ => .send j

private def bobRound1Action : MaliciousBob → HalfDuplexAction
  | .recv => .receive
  | .send i _ => .send i

private def bobBit2 (m : Bool) : MaliciousBob → Bool
  | .recv => m
  | .send _ φ => φ.lam

private def aliceBit3 (m a : Bool) : MaliciousAlice → Bool
  | .recv _ => m
  | .send _ ψ => ψ.step3 a

private def bobBit4 (m b : Bool) : MaliciousBob → Bool
  | .recv => m
  | .send _ φ => φ.step4 b

private def aliceBit5 (m a c : Bool) : MaliciousAlice → Bool
  | .recv η => if a = c then m else η.eval (etaArgOf m a)
  | .send _ ψ => ψ.step5 a c

private def aliceRounds2to5 (m : Bool) : HalfDuplexTree MaliciousAlice (Fin 16) :=
  .node (fun _ ↦ .receive) fun e₂ ↦
    let a := eventBit e₂
    .node (fun x ↦ .send (aliceBit3 m a x)) fun e₃ ↦
      let b := eventBit e₃
      .node (fun _ ↦ .receive) fun e₄ ↦
        let c := eventBit e₄
        .node (fun x ↦ .send (aliceBit5 m a c x)) fun e₅ ↦
          .leaf (decodeTranscript25 a b c (eventBit e₅))

private def bobRounds2to5 (m : Bool) : HalfDuplexTree MaliciousBob (Fin 16) :=
  .node (fun y ↦ .send (bobBit2 m y)) fun e₂ ↦
    let a := eventBit e₂
    .node (fun _ ↦ .receive) fun e₃ ↦
      let b := eventBit e₃
      .node (fun y ↦ .send (bobBit4 m b y)) fun e₄ ↦
        let c := eventBit e₄
        .node (fun _ ↦ .receive) fun e₅ ↦
          .leaf (decodeTranscript25 a b c (eventBit e₅))

private lemma depth_aliceRounds2to5 (m : Bool) : (aliceRounds2to5 m).depth = 4 := rfl

private lemma depth_bobRounds2to5 (m : Bool) : (bobRounds2to5 m).depth = 4 := rfl

/-- The 5-round half-duplex protocol `\Pi` on `MaliciousAlice × MaliciousBob` with half-duplex
Round 1, classical Rounds 2--5 (`Bob → Alice → Bob → Alice`), and `decodeTranscript25` output. -/
def maliciousProtocol : HalfDuplexProtocol MaliciousAlice MaliciousBob (Fin 16) (Fin 16) where
  alice := .node aliceRound1Action fun e₁ ↦ aliceRounds2to5 (eventBit e₁)
  bob := .node bobRound1Action fun e₁ ↦ bobRounds2to5 (eventBit e₁)

/-- Protocol `\Pi` has worst-case depth `5`. -/
@[simp] theorem maliciousProtocol_depth : maliciousProtocol.depth = 5 := by rfl

/-- Total function `U : MaliciousAlice × MaliciousBob → Fin 16` computed by protocol `\Pi` against
every malicious adversary. -/
@[expose] def maliciousU : MaliciousAlice × MaliciousBob → Fin 16
  | (.recv _, .recv) => 0
  | (.recv η, .send i φ) =>
    decodeTranscript25 φ.lam i (φ.step4 i)
      (if φ.lam = φ.step4 i then i else η.eval (etaArgOf i φ.lam))
  | (.send j ψ, .recv) =>
    decodeTranscript25 j (ψ.step3 j) j (ψ.step5 j j)
  | (.send _ ψ, .send _ φ) =>
    decodeTranscript25 φ.lam (ψ.step3 φ.lam) (φ.step4 (ψ.step3 φ.lam))
      (ψ.step5 φ.lam (φ.step4 (ψ.step3 φ.lam)))

lemma maliciousU_def (p : MaliciousAlice × MaliciousBob) : maliciousU p = match p with
  | (.recv _, .recv) => 0
  | (.recv η, .send i φ) =>
    decodeTranscript25 φ.lam i (φ.step4 i)
      (if φ.lam = φ.step4 i then i else η.eval (etaArgOf i φ.lam))
  | (.send j ψ, .recv) =>
    decodeTranscript25 j (ψ.step3 j) j (ψ.step5 j j)
  | (.send _ ψ, .send _ φ) =>
    decodeTranscript25 φ.lam (ψ.step3 φ.lam) (φ.step4 (ψ.step3 φ.lam))
      (ψ.step5 φ.lam (φ.step4 (ψ.step3 φ.lam))) := rfl

@[simp] lemma maliciousU_recv_recv (η : EtaMap) :
    maliciousU (.recv η, .recv) = 0 := rfl

@[simp] lemma maliciousU_recv_send (η : EtaMap) (i : Bool) (φ : PhiMap) :
    maliciousU (.recv η, .send i φ) =
      decodeTranscript25 φ.lam i (φ.step4 i)
        (if φ.lam = φ.step4 i then i else η.eval (etaArgOf i φ.lam)) := rfl

@[simp] lemma maliciousU_send_recv (j : Bool) (ψ : PsiMap) :
    maliciousU (.send j ψ, .recv) = decodeTranscript25 j (ψ.step3 j) j (ψ.step5 j j) := rfl

@[simp] lemma maliciousU_send_send (j : Bool) (ψ : PsiMap) (i : Bool) (φ : PhiMap) :
    maliciousU (.send j ψ, .send i φ) =
      decodeTranscript25 φ.lam (ψ.step3 φ.lam) (φ.step4 (ψ.step3 φ.lam))
        (ψ.step5 φ.lam (φ.step4 (ψ.step3 φ.lam))) := rfl

lemma maliciousU_recv_send_of_eq (η : EtaMap) (i : Bool) (φ : PhiMap) (h : φ.lam = φ.step4 i) :
    maliciousU (.recv η, .send i φ) = 0 := by
  simp [h]

lemma maliciousU_recv_send_of_ne (η : EtaMap) (i : Bool) (φ : PhiMap) (h : φ.lam ≠ φ.step4 i) :
    maliciousU (.recv η, .send i φ) =
      transcriptBitsToNat φ.lam i (φ.step4 i) (η.eval (etaArgOf i φ.lam)) := by
  simp only [maliciousU_recv_send, h, ↓reduceIte, decodeTranscript25_of_ne_left h]

private lemma runHalfDuplexStepFrom_rounds2to5 (mA mB : Bool) (adv : ℕ → Bool × Bool)
    (x : MaliciousAlice) (y : MaliciousBob) :
    let a := bobBit2 mB y
    let b := aliceBit3 mA a x
    let c := bobBit4 mB b y
    let d := aliceBit5 mA a c x
    runHalfDuplexStepFrom (aliceRounds2to5 mA) (bobRounds2to5 mB) adv 1 x y =
      some (decodeTranscript25 a b c d, decodeTranscript25 a b c d, 5) := rfl

/-- Protocol `\Pi` computes the total function `maliciousU` against every malicious adversary. -/
theorem maliciousProtocol_computesMalicious :
    maliciousProtocol.ComputesMalicious (some ∘ maliciousU) := by
  intro x y z hz adv
  have hz' : maliciousU (x, y) = z := Option.some.inj hz
  subst hz'
  rw [HalfDuplexProtocol.runGlobal_eq_some_iff, HalfDuplexProtocol.runPair_def]
  cases x with
  | recv η =>
    cases y with
    | recv =>
      change (runHalfDuplexStepFrom (aliceRounds2to5 (adv 0).1) (bobRounds2to5 (adv 0).2)
        adv 1 (.recv η) .recv).map _ = some (0, 0)
      rw [runHalfDuplexStepFrom_rounds2to5]
      simp [bobBit2, aliceBit3, bobBit4, aliceBit5]
    | send i φ => rfl
  | send j ψ =>
    cases y with
    | recv => rfl
    | send i φ => rfl

/-- The total function `U` has malicious half-duplex communication complexity at most `5`. -/
theorem hasHalfDuplexComplexity_maliciousU :
    HasHalfDuplexComplexity (some ∘ maliciousU) 5 :=
  ⟨maliciousProtocol, maliciousProtocol_depth.le, maliciousProtocol_computesMalicious⟩

/-- Malicious half-duplex complexity bound `halfDuplexComplexity (some ∘ maliciousU) ≤ 5`. -/
theorem halfDuplexComplexity_maliciousU_le :
    halfDuplexComplexity (some ∘ maliciousU) ≤ 5 :=
  halfDuplexComplexity_le_of_exists hasHalfDuplexComplexity_maliciousU

/-! ### Reusable Classical Subtrees and Classical Upper Bound `≤ 6` for `U` -/

private def aliceTree2 {X Y Z : Type*} (f₁ : X → Bool) (f₂ : Bool → X → Bool)
    (out : Bool → Bool → Z) : CommTree X Y Z :=
  .alice f₁
    (.alice (f₂ false) (.leaf (out false false)) (.leaf (out false true)))
    (.alice (f₂ true) (.leaf (out true false)) (.leaf (out true true)))

private lemma aliceTree2_depth {X Y Z : Type*} (f₁ : X → Bool) (f₂ : Bool → X → Bool)
    (out : Bool → Bool → Z) : (aliceTree2 f₁ f₂ out : CommTree X Y Z).depth = 2 := rfl

private lemma aliceTree2_reachLabel {X Y Z : Type*} (f₁ : X → Bool) (f₂ : Bool → X → Bool)
    (out : Bool → Bool → Z) (x : X) (y : Y) :
    (aliceTree2 f₁ f₂ out).reachLabel x y = out (f₁ x) (f₂ (f₁ x) x) := by
  cases h₁ : f₁ x <;> cases h₂ : f₂ _ x <;> simp [aliceTree2, h₁, h₂]

private def aliceTree3 {X Y Z : Type*} (f₁ f₂ f₃ : X → Bool)
    (out : Bool → Bool → Bool → Z) : CommTree X Y Z :=
  .alice f₁ (aliceTree2 f₂ (fun _ ↦ f₃) (out false)) (aliceTree2 f₂ (fun _ ↦ f₃) (out true))

private lemma aliceTree3_depth {X Y Z : Type*} (f₁ f₂ f₃ : X → Bool)
    (out : Bool → Bool → Bool → Z) : (aliceTree3 f₁ f₂ f₃ out : CommTree X Y Z).depth = 3 := rfl

private lemma aliceTree3_reachLabel {X Y Z : Type*} (f₁ f₂ f₃ : X → Bool)
    (out : Bool → Bool → Bool → Z) (x : X) (y : Y) :
    (aliceTree3 f₁ f₂ f₃ out).reachLabel x y = out (f₁ x) (f₂ x) (f₃ x) := by
  cases h₁ : f₁ x <;> simp [aliceTree3, h₁, aliceTree2_reachLabel]

/-- Depth-3 Alice communication subtree computing `maliciousU (x, .recv)` once Bob's `.recv` input
is known. -/
private def aliceSubtreeRecv : CommTree MaliciousAlice MaliciousBob (Fin 16) :=
  aliceTree3
    (fun x ↦ match x with | .recv _ => false | .send j _ => j)
    (fun x ↦ match x with | .recv _ => false | .send j ψ => ψ.step3 j)
    (fun x ↦ match x with | .recv _ => false | .send j ψ => ψ.step5 j j)
    (fun j b d ↦ decodeTranscript25 j b j d)

private lemma aliceSubtreeRecv_depth : aliceSubtreeRecv.depth = 3 := rfl

private lemma aliceSubtreeRecv_reachLabel (x : MaliciousAlice) (y : MaliciousBob) :
    aliceSubtreeRecv.reachLabel x y = maliciousU (x, .recv) := by
  rw [aliceSubtreeRecv, aliceTree3_reachLabel]
  cases x <;> rfl

/-- Depth-2 Alice communication subtree computing `maliciousU (x, .send i φ)` once `(i, φ)` is
known. -/
private def aliceSubtreeSend (i : Bool) (φ : PhiMap) :
    CommTree MaliciousAlice MaliciousBob (Fin 16) :=
  aliceTree2
    (fun x ↦ match x with | .recv _ => i | .send _ ψ => ψ.step3 φ.lam)
    (fun b x ↦ match x with
      | .recv η => if φ.lam = φ.step4 b then i else η.eval (etaArgOf i φ.lam)
      | .send _ ψ => ψ.step5 φ.lam (φ.step4 b))
    (fun b d ↦ decodeTranscript25 φ.lam b (φ.step4 b) d)

private lemma aliceSubtreeSend_depth (i : Bool) (φ : PhiMap) :
    (aliceSubtreeSend i φ).depth = 2 := rfl

private lemma aliceSubtreeSend_reachLabel (i : Bool) (φ : PhiMap) (x : MaliciousAlice)
    (y : MaliciousBob) :
    (aliceSubtreeSend i φ).reachLabel x y = maliciousU (x, .send i φ) := by
  rw [aliceSubtreeSend, aliceTree2_reachLabel]
  cases x <;> rfl

/-- Constant Bob maps `⟨c, c, c⟩` produce identical columns in `maliciousU` for `i = false` and
`i = true`. -/
theorem maliciousU_send_const_phi (x : MaliciousAlice) (i c : Bool) :
    maliciousU (x, .send i ⟨c, c, c⟩) = maliciousU (x, .send (!i) ⟨c, c, c⟩) := by
  cases x with
  | recv η => cases i <;> cases c <;> rfl
  | send j ψ => rfl

private def bobCodeU : MaliciousBob → Bool × Bool × Bool × Bool
  | .recv => (false, false, false, false)
  | .send _ ⟨false, false, false⟩ => (true, true, true, false)
  | .send _ ⟨true, true, true⟩ => (true, true, true, true)
  | .send i φ => (φ.lam, φ.b0, φ.b1, i)

private def bobLeafSubtreeU (u₀ u₁ u₂ u₃ : Bool) :
    CommTree MaliciousAlice MaliciousBob (Fin 16) :=
  if u₀ && u₁ && u₂ then
    if u₃ then aliceSubtreeSend true ⟨true, true, true⟩
    else aliceSubtreeSend false ⟨false, false, false⟩
  else
    aliceSubtreeSend u₃ ⟨u₀, u₁, u₂⟩

private lemma bobLeafSubtreeU_depth (u₀ u₁ u₂ u₃ : Bool) :
    (bobLeafSubtreeU u₀ u₁ u₂ u₃).depth = 2 := by
  cases u₀ <;> cases u₁ <;> cases u₂ <;> cases u₃ <;> rfl

private def bobBit4NodeU (u₀ u₁ u₂ : Bool) : CommTree MaliciousAlice MaliciousBob (Fin 16) :=
  .bob (fun y ↦ (bobCodeU y).2.2.2)
    (bobLeafSubtreeU u₀ u₁ u₂ false)
    (bobLeafSubtreeU u₀ u₁ u₂ true)

private lemma bobBit4NodeU_depth (u₀ u₁ u₂ : Bool) :
    (bobBit4NodeU u₀ u₁ u₂).depth = 3 := by
  simp only [bobBit4NodeU, CommTree.depth_bob, bobLeafSubtreeU_depth]
  rfl

/-- Explicit depth-6 classical communication tree computing `maliciousU`: Bob sends `3` bits
`(000)` on `.recv` (followed by `3` Alice bits) and `4` bits identifying one of the `14` distinct
`.send` columns otherwise (followed by `2` Alice bits). -/
def maliciousUCommTree : CommTree MaliciousAlice MaliciousBob (Fin 16) :=
  .bob (fun y ↦ (bobCodeU y).1)
    (.bob (fun y ↦ (bobCodeU y).2.1)
      (.bob (fun y ↦ (bobCodeU y).2.2.1)
        aliceSubtreeRecv
        (bobBit4NodeU false false true))
      (.bob (fun y ↦ (bobCodeU y).2.2.1)
        (bobBit4NodeU false true false)
        (bobBit4NodeU false true true)))
    (.bob (fun y ↦ (bobCodeU y).2.1)
      (.bob (fun y ↦ (bobCodeU y).2.2.1)
        (bobBit4NodeU true false false)
        (bobBit4NodeU true false true))
      (.bob (fun y ↦ (bobCodeU y).2.2.1)
        (bobBit4NodeU true true false)
        (bobBit4NodeU true true true)))

/-- `maliciousUCommTree` has worst-case bit depth `6`. -/
@[simp] theorem maliciousUCommTree_depth : maliciousUCommTree.depth = 6 := by
  simp only [maliciousUCommTree, CommTree.depth_bob, aliceSubtreeRecv_depth, bobBit4NodeU_depth]
  rfl

/-- `maliciousUCommTree` computes the total function `maliciousU`. -/
theorem maliciousUCommTree_computes : maliciousUCommTree.Computes maliciousU := by
  rw [CommTree.computes_iff]
  intro x y
  rw [CommTree.runGlobal_eq]
  cases y with
  | recv => exact aliceSubtreeRecv_reachLabel x .recv
  | send i φ =>
    rcases φ with ⟨lam, b0, b1⟩
    cases lam <;> cases b0 <;> cases b1 <;> cases i
    · exact aliceSubtreeSend_reachLabel false ⟨false, false, false⟩ x _
    · exact (aliceSubtreeSend_reachLabel false ⟨false, false, false⟩ x _).trans
        (maliciousU_send_const_phi x false false)
    · exact aliceSubtreeSend_reachLabel false ⟨false, false, true⟩ x _
    · exact aliceSubtreeSend_reachLabel true ⟨false, false, true⟩ x _
    · exact aliceSubtreeSend_reachLabel false ⟨false, true, false⟩ x _
    · exact aliceSubtreeSend_reachLabel true ⟨false, true, false⟩ x _
    · exact aliceSubtreeSend_reachLabel false ⟨false, true, true⟩ x _
    · exact aliceSubtreeSend_reachLabel true ⟨false, true, true⟩ x _
    · exact aliceSubtreeSend_reachLabel false ⟨true, false, false⟩ x _
    · exact aliceSubtreeSend_reachLabel true ⟨true, false, false⟩ x _
    · exact aliceSubtreeSend_reachLabel false ⟨true, false, true⟩ x _
    · exact aliceSubtreeSend_reachLabel true ⟨true, false, true⟩ x _
    · exact aliceSubtreeSend_reachLabel false ⟨true, true, false⟩ x _
    · exact aliceSubtreeSend_reachLabel true ⟨true, true, false⟩ x _
    · exact (aliceSubtreeSend_reachLabel true ⟨true, true, true⟩ x _).trans
        (maliciousU_send_const_phi x true true)
    · exact aliceSubtreeSend_reachLabel true ⟨true, true, true⟩ x _

/-- The total function `U` has classical tree communication complexity at most `6`. -/
theorem hasClassicalComplexity_maliciousU :
    HasClassicalComplexity (some ∘ maliciousU) 6 :=
  ⟨maliciousUCommTree, maliciousUCommTree_depth.le,
    CommTree.computes_iff_computesPartial.mp maliciousUCommTree_computes⟩

/-- Classical complexity upper bound `classicalComplexity (some ∘ maliciousU) ≤ 6`. -/
theorem classicalComplexity_maliciousU_le :
    classicalComplexity (some ∘ maliciousU) ≤ 6 :=
  classicalComplexity_le_of_exists hasClassicalComplexity_maliciousU

/-! ### First Realization (`10 × 9` Matrix, Classical Complexity `≤ 5`) -/

/-- Embedding of Alice's `10` inputs (`\mathtt{r}0, \mathtt{r}1` and `j\psi_1\psi_2`) from the
first realization into `MaliciousAlice`. -/
@[expose] def firstRealizationAlice : Fin 10 → MaliciousAlice
  | 0 => .recv ⟨false, false, false, false⟩
  | 1 => .recv ⟨true, true, true, true⟩
  | 2 => .send false ⟨false, false, false, false, false, false⟩
  | 3 => .send false ⟨false, false, true, true, true, true⟩
  | 4 => .send false ⟨true, true, false, false, false, false⟩
  | 5 => .send false ⟨true, true, true, true, true, true⟩
  | 6 => .send true ⟨false, false, false, false, false, false⟩
  | 7 => .send true ⟨false, false, true, true, true, true⟩
  | 8 => .send true ⟨true, true, false, false, false, false⟩
  | 9 => .send true ⟨true, true, true, true, true, true⟩

/-- Embedding of Bob's `9` inputs (`\mathtt{r}` and `i\phi_1\phi_2`) from the first realization
into `MaliciousBob`. -/
@[expose] def firstRealizationBob : Fin 9 → MaliciousBob
  | 0 => .recv
  | 1 => .send false ⟨false, false, false⟩
  | 2 => .send false ⟨false, true, true⟩
  | 3 => .send false ⟨true, false, false⟩
  | 4 => .send false ⟨true, true, true⟩
  | 5 => .send true ⟨false, false, false⟩
  | 6 => .send true ⟨false, true, true⟩
  | 7 => .send true ⟨true, false, false⟩
  | 8 => .send true ⟨true, true, true⟩

/-- `firstRealizationAlice` is injective. -/
theorem firstRealizationAlice_injective : Function.Injective firstRealizationAlice := by
  decide

/-- `firstRealizationBob` is injective. -/
theorem firstRealizationBob_injective : Function.Injective firstRealizationBob := by
  decide

/-- Total `10 × 9` function computed by the first realization of protocol `\Pi`. -/
@[expose] def firstRealizationFun (p : Fin 10 × Fin 9) : Fin 16 :=
  maliciousU (firstRealizationAlice p.1, firstRealizationBob p.2)

lemma firstRealizationFun_def (p : Fin 10 × Fin 9) :
    firstRealizationFun p = maliciousU (firstRealizationAlice p.1, firstRealizationBob p.2) := rfl

@[simp] lemma firstRealizationFun_apply (x : Fin 10) (y : Fin 9) :
    firstRealizationFun (x, y) =
      maliciousU (firstRealizationAlice x, firstRealizationBob y) := rfl

/-- Explicit `10 × 9` value table of the first realization. -/
@[expose] def firstRealizationMatrix : Fin 10 → Fin 9 → Fin 16
  | 0 => ![0, 0, 2, 8, 0, 0, 6, 12, 0]
  | 1 => ![0, 0, 3, 9, 0, 0, 7, 13, 0]
  | 2 => ![0, 0, 2, 8, 0, 0, 2, 8, 0]
  | 3 => ![1, 1, 3, 9, 11, 1, 3, 9, 11]
  | 4 => ![4, 4, 6, 12, 14, 4, 6, 12, 14]
  | 5 => ![0, 0, 7, 13, 0, 0, 7, 13, 0]
  | 6 => ![0, 0, 2, 8, 0, 0, 2, 8, 0]
  | 7 => ![11, 1, 3, 9, 11, 1, 3, 9, 11]
  | 8 => ![14, 4, 6, 12, 14, 4, 6, 12, 14]
  | 9 => ![0, 0, 7, 13, 0, 0, 7, 13, 0]

/-- `firstRealizationFun` agrees entrywise with `firstRealizationMatrix`. -/
theorem firstRealizationFun_eq_matrix (x : Fin 10) (y : Fin 9) :
    firstRealizationFun (x, y) = firstRealizationMatrix x y := by
  have hall : ∀ i : Fin 10, ∀ j : Fin 9,
      firstRealizationFun (i, j) = firstRealizationMatrix i j := by decide
  exact hall x y

/-- The first realization function has malicious half-duplex complexity at most `5`. -/
theorem hasHalfDuplexComplexity_firstRealizationFun :
    HasHalfDuplexComplexity (some ∘ firstRealizationFun) 5 :=
  hasHalfDuplexComplexity_maliciousU.comp firstRealizationAlice firstRealizationBob

/-- Malicious half-duplex complexity upper bound for `firstRealizationFun`. -/
theorem halfDuplexComplexity_firstRealizationFun_le :
    halfDuplexComplexity (some ∘ firstRealizationFun) ≤ 5 :=
  halfDuplexComplexity_le_of_exists hasHalfDuplexComplexity_firstRealizationFun

private def bobCodeFirst : Fin 9 → Bool × Bool × Bool
  | 0 => (false, false, false)
  | 1 | 5 => (true, true, false)
  | 2 => (false, true, false)
  | 6 => (false, true, true)
  | 3 => (true, false, false)
  | 7 => (true, false, true)
  | 4 | 8 => (true, true, true)

/-- Explicit depth-5 classical communication tree for `firstRealizationFun`: Bob sends `2` bits if
`y = 0` (followed by `3` Alice bits) and `3` bits identifying one of the `6` distinct non-`0`
columns otherwise (followed by `2` Alice bits). -/
def firstRealizationCommTree : CommTree (Fin 10) (Fin 9) (Fin 16) :=
  let subRecv := aliceSubtreeRecv.restrict firstRealizationAlice firstRealizationBob
  let subSend (i φ₁ φ₂ : Bool) :=
    (aliceSubtreeSend i ⟨φ₁, φ₂, φ₂⟩).restrict firstRealizationAlice firstRealizationBob
  .bob (fun y ↦ (bobCodeFirst y).1)
    (.bob (fun y ↦ (bobCodeFirst y).2.1)
      subRecv
      (.bob (fun y ↦ (bobCodeFirst y).2.2)
        (subSend false false true)
        (subSend true false true)))
    (.bob (fun y ↦ (bobCodeFirst y).2.1)
      (.bob (fun y ↦ (bobCodeFirst y).2.2)
        (subSend false true false)
        (subSend true true false))
      (.bob (fun y ↦ (bobCodeFirst y).2.2)
        (subSend false false false)
        (subSend true true true)))

/-- `firstRealizationCommTree` has worst-case bit depth `5`. -/
@[simp] theorem firstRealizationCommTree_depth : firstRealizationCommTree.depth = 5 := by
  simp only [firstRealizationCommTree, CommTree.depth_bob, CommTree.depth_restrict,
    aliceSubtreeRecv_depth, aliceSubtreeSend_depth]
  rfl

/-- `firstRealizationCommTree` computes `firstRealizationFun`. -/
theorem firstRealizationCommTree_computes :
    firstRealizationCommTree.Computes firstRealizationFun := by
  rw [CommTree.computes_iff]
  have hall : ∀ x : Fin 10, ∀ y : Fin 9,
      firstRealizationCommTree.runGlobal x y = firstRealizationFun (x, y) := by decide
  exact hall

/-- The first realization function has classical communication complexity at most `5`. -/
theorem hasClassicalComplexity_firstRealizationFun :
    HasClassicalComplexity (some ∘ firstRealizationFun) 5 :=
  ⟨firstRealizationCommTree, firstRealizationCommTree_depth.le,
    CommTree.computes_iff_computesPartial.mp firstRealizationCommTree_computes⟩

/-- Classical complexity upper bound `classicalComplexity (some ∘ firstRealizationFun) ≤ 5`. -/
theorem classicalComplexity_firstRealizationFun_le :
    classicalComplexity (some ∘ firstRealizationFun) ≤ 5 :=
  classicalComplexity_le_of_exists hasClassicalComplexity_firstRealizationFun

/-! ### Sub-Function `S` (`15 × 13` Matrix) -/

/-- Embedding of Alice's `15` inputs (`3` of form `\mathtt{r}\eta`, `6` of form `0\psi`, and `6`
of form `1\psi`) defining the sub-function `S`. -/
@[expose] def maliciousSAlice : Fin 15 → MaliciousAlice
  | 0 => .recv ⟨false, true, true, false⟩
  | 1 => .recv ⟨true, false, true, true⟩
  | 2 => .recv ⟨false, false, false, true⟩
  | 3 => .send false ⟨true, true, true, true, true, true⟩
  | 4 => .send false ⟨true, true, true, false, false, false⟩
  | 5 => .send false ⟨true, true, false, false, false, false⟩
  | 6 => .send false ⟨true, false, false, false, true, true⟩
  | 7 => .send false ⟨false, false, true, true, true, false⟩
  | 8 => .send false ⟨false, false, false, false, false, false⟩
  | 9 => .send true ⟨true, true, true, true, true, true⟩
  | 10 => .send true ⟨true, true, true, false, false, false⟩
  | 11 => .send true ⟨true, true, false, false, false, false⟩
  | 12 => .send true ⟨true, false, false, false, true, true⟩
  | 13 => .send true ⟨false, false, true, true, true, false⟩
  | 14 => .send true ⟨false, false, false, false, false, false⟩

/-- Embedding of Bob's `13` inputs (`\mathtt{r}`, `6` of form `0\phi`, and `6` of form `1\phi`)
defining the sub-function `S`. -/
@[expose] def maliciousSBob : Fin 13 → MaliciousBob
  | 0 => .recv
  | 1 => .send false ⟨false, false, false⟩
  | 2 => .send false ⟨false, false, true⟩
  | 3 => .send false ⟨false, true, true⟩
  | 4 => .send false ⟨true, false, false⟩
  | 5 => .send false ⟨true, true, false⟩
  | 6 => .send false ⟨true, true, true⟩
  | 7 => .send true ⟨false, false, false⟩
  | 8 => .send true ⟨false, false, true⟩
  | 9 => .send true ⟨false, true, true⟩
  | 10 => .send true ⟨true, false, false⟩
  | 11 => .send true ⟨true, true, false⟩
  | 12 => .send true ⟨true, true, true⟩

/-- `maliciousSAlice` is injective. -/
theorem maliciousSAlice_injective : Function.Injective maliciousSAlice := by
  decide

/-- `maliciousSBob` is injective. -/
theorem maliciousSBob_injective : Function.Injective maliciousSBob := by
  decide

/-- Restricted `15 × 13` total sub-function `S` of `maliciousU`. -/
@[expose] def maliciousS (p : Fin 15 × Fin 13) : Fin 16 :=
  maliciousU (maliciousSAlice p.1, maliciousSBob p.2)

lemma maliciousS_def (p : Fin 15 × Fin 13) :
    maliciousS p = maliciousU (maliciousSAlice p.1, maliciousSBob p.2) := rfl

@[simp] lemma maliciousS_apply (x : Fin 15) (y : Fin 13) :
    maliciousS (x, y) = maliciousU (maliciousSAlice x, maliciousSBob y) := rfl

/-- Explicit `15 × 13` matrix of the sub-function `S`. -/
@[expose] def maliciousSMatrix : Fin 15 → Fin 13 → Fin 16
  | 0 => ![0, 0, 0, 2, 9, 0, 0, 0, 7, 7, 12, 12, 0]
  | 1 => ![0, 0, 0, 3, 8, 0, 0, 0, 7, 7, 13, 13, 0]
  | 2 => ![0, 0, 0, 2, 8, 0, 0, 0, 6, 6, 13, 13, 0]
  | 3 => ![0, 0, 7, 7, 13, 13, 0, 0, 7, 7, 13, 13, 0]
  | 4 => ![0, 0, 6, 6, 12, 12, 14, 0, 6, 6, 12, 12, 14]
  | 5 => ![4, 4, 6, 6, 12, 12, 14, 4, 6, 6, 12, 12, 14]
  | 6 => ![4, 4, 6, 6, 9, 11, 11, 4, 6, 6, 9, 11, 11]
  | 7 => ![1, 1, 1, 3, 9, 0, 0, 1, 1, 3, 9, 0, 0]
  | 8 => ![0, 0, 0, 2, 8, 0, 0, 0, 0, 2, 8, 0, 0]
  | 9 => ![0, 0, 7, 7, 13, 13, 0, 0, 7, 7, 13, 13, 0]
  | 10 => ![14, 0, 6, 6, 12, 12, 14, 0, 6, 6, 12, 12, 14]
  | 11 => ![14, 4, 6, 6, 12, 12, 14, 4, 6, 6, 12, 12, 14]
  | 12 => ![11, 4, 6, 6, 9, 11, 11, 4, 6, 6, 9, 11, 11]
  | 13 => ![0, 1, 1, 3, 9, 0, 0, 1, 1, 3, 9, 0, 0]
  | 14 => ![0, 0, 0, 2, 8, 0, 0, 0, 0, 2, 8, 0, 0]

/-- `maliciousS` agrees entrywise with `maliciousSMatrix`. -/
theorem maliciousS_eq_matrix (x : Fin 15) (y : Fin 13) :
    maliciousS (x, y) = maliciousSMatrix x y := by
  have hall : ∀ i : Fin 15, ∀ j : Fin 13, maliciousS (i, j) = maliciousSMatrix i j := by decide
  exact hall x y

/-- The sub-function `S` has malicious half-duplex complexity at most `5`. -/
theorem hasHalfDuplexComplexity_maliciousS :
    HasHalfDuplexComplexity (some ∘ maliciousS) 5 :=
  hasHalfDuplexComplexity_maliciousU.comp maliciousSAlice maliciousSBob

/-- Malicious half-duplex complexity bound `halfDuplexComplexity (some ∘ maliciousS) ≤ 5`. -/
theorem halfDuplexComplexity_maliciousS_le :
    halfDuplexComplexity (some ∘ maliciousS) ≤ 5 :=
  halfDuplexComplexity_le_of_exists hasHalfDuplexComplexity_maliciousS

/-- The sub-function `S` has classical communication complexity at most `6`. -/
theorem hasClassicalComplexity_maliciousS :
    HasClassicalComplexity (some ∘ maliciousS) 6 :=
  hasClassicalComplexity_maliciousU.comp maliciousSAlice maliciousSBob

/-- Classical complexity upper bound `classicalComplexity (some ∘ maliciousS) ≤ 6`. -/
theorem classicalComplexity_maliciousS_le :
    classicalComplexity (some ∘ maliciousS) ≤ 6 :=
  classicalComplexity_le_of_exists hasClassicalComplexity_maliciousS

/-! ### Sub-Function `M` (`29 × 15` Matrix) -/

/-- Embedding of Alice's `29` inputs (`6` of form `\mathtt{r}\eta`, `11` of form `0\psi`, and `12`
of form `1\psi`) defining the sub-function `M`. -/
@[expose] def maliciousMAlice (x : Fin 29) : MaliciousAlice :=
  match x.val with
  | 0 => .recv ⟨false, false, false, false⟩
  | 1 => .recv ⟨false, false, false, true⟩
  | 2 => .recv ⟨false, true, true, false⟩
  | 3 => .recv ⟨true, false, true, true⟩
  | 4 => .recv ⟨true, true, false, false⟩
  | 5 => .recv ⟨true, true, true, true⟩
  | 6 => .send false ⟨false, false, false, false, false, true⟩
  | 7 => .send false ⟨false, true, false, true, false, false⟩
  | 8 => .send false ⟨false, false, true, false, true, true⟩
  | 9 => .send false ⟨false, true, true, false, true, false⟩
  | 10 => .send false ⟨false, true, true, true, false, false⟩
  | 11 => .send false ⟨false, false, true, true, false, true⟩
  | 12 => .send false ⟨true, false, false, false, true, true⟩
  | 13 => .send false ⟨true, false, false, true, false, true⟩
  | 14 => .send false ⟨true, true, false, false, false, false⟩
  | 15 => .send false ⟨true, true, false, true, true, false⟩
  | 16 => .send false ⟨true, false, true, true, false, true⟩
  | 17 => .send true ⟨false, false, false, false, true, true⟩
  | 18 => .send true ⟨false, true, false, true, true, false⟩
  | 19 => .send true ⟨false, false, true, false, false, true⟩
  | 20 => .send true ⟨false, true, true, false, false, false⟩
  | 21 => .send true ⟨false, false, true, true, true, true⟩
  | 22 => .send true ⟨false, true, true, true, true, false⟩
  | 23 => .send true ⟨true, false, false, false, false, true⟩
  | 24 => .send true ⟨true, true, false, false, true, false⟩
  | 25 => .send true ⟨true, false, false, true, true, true⟩
  | 26 => .send true ⟨true, false, false, true, true, false⟩
  | 27 => .send true ⟨true, true, false, false, false, true⟩
  | _ => .send true ⟨true, true, false, true, false, false⟩

/-- Embedding of Bob's `15` inputs (`\mathtt{r}`, `7` of form `0\phi`, and `7` of form `1\phi`)
defining the sub-function `M`. -/
@[expose] def maliciousMBob : Fin 15 → MaliciousBob
  | 0 => .recv
  | 1 => .send false ⟨false, false, false⟩
  | 2 => .send false ⟨false, true, false⟩
  | 3 => .send false ⟨false, false, true⟩
  | 4 => .send false ⟨false, true, true⟩
  | 5 => .send false ⟨true, false, false⟩
  | 6 => .send false ⟨true, false, true⟩
  | 7 => .send false ⟨true, true, false⟩
  | 8 => .send true ⟨false, true, false⟩
  | 9 => .send true ⟨false, false, true⟩
  | 10 => .send true ⟨false, true, true⟩
  | 11 => .send true ⟨true, false, false⟩
  | 12 => .send true ⟨true, false, true⟩
  | 13 => .send true ⟨true, true, false⟩
  | 14 => .send true ⟨true, true, true⟩

@[simp] lemma maliciousMBob_zero : maliciousMBob 0 = .recv := rfl

/-- `maliciousMAlice` is injective. -/
theorem maliciousMAlice_injective : Function.Injective maliciousMAlice := by
  intro i j hij
  fin_cases i <;> revert hij j <;> decide

/-- `maliciousMBob` is injective. -/
theorem maliciousMBob_injective : Function.Injective maliciousMBob := by
  decide

/-- Every Bob input in `MaliciousBob` induces the exact same column of `maliciousU` as one of the
`15` inputs in `maliciousMBob`. -/
theorem exists_maliciousMBob_col_eq (y : MaliciousBob) :
    ∃ j : Fin 15, ∀ x : MaliciousAlice, maliciousU (x, y) = maliciousU (x, maliciousMBob j) := by
  cases y with
  | recv => exact ⟨0, fun _ ↦ rfl⟩
  | send i φ =>
    rcases φ with ⟨lam, b0, b1⟩
    cases lam <;> cases b0 <;> cases b1 <;> cases i
    · exact ⟨1, fun _ ↦ rfl⟩
    · exact ⟨1, fun x ↦ maliciousU_send_const_phi x true false⟩
    · exact ⟨3, fun _ ↦ rfl⟩
    · exact ⟨9, fun _ ↦ rfl⟩
    · exact ⟨2, fun _ ↦ rfl⟩
    · exact ⟨8, fun _ ↦ rfl⟩
    · exact ⟨4, fun _ ↦ rfl⟩
    · exact ⟨10, fun _ ↦ rfl⟩
    · exact ⟨5, fun _ ↦ rfl⟩
    · exact ⟨11, fun _ ↦ rfl⟩
    · exact ⟨6, fun _ ↦ rfl⟩
    · exact ⟨12, fun _ ↦ rfl⟩
    · exact ⟨7, fun _ ↦ rfl⟩
    · exact ⟨13, fun _ ↦ rfl⟩
    · exact ⟨14, fun x ↦ maliciousU_send_const_phi x false true⟩
    · exact ⟨14, fun _ ↦ rfl⟩

/-- Restricted `29 × 15` total sub-function `M` of `maliciousU`. -/
@[expose] def maliciousM (p : Fin 29 × Fin 15) : Fin 16 :=
  maliciousU (maliciousMAlice p.1, maliciousMBob p.2)

lemma maliciousM_def (p : Fin 29 × Fin 15) :
    maliciousM p = maliciousU (maliciousMAlice p.1, maliciousMBob p.2) := rfl

@[simp] lemma maliciousM_apply (x : Fin 29) (y : Fin 15) :
    maliciousM (x, y) = maliciousU (maliciousMAlice x, maliciousMBob y) := rfl

/-- Explicit `29 × 15` matrix of the sub-function `M`. -/
@[expose] def maliciousMMatrix (x : Fin 29) : Fin 15 → Fin 16 :=
  match x.val with
  | 0 => ![0, 0, 2, 0, 2, 8, 8, 0, 0, 6, 6, 12, 0, 12, 0]
  | 1 => ![0, 0, 2, 0, 2, 8, 8, 0, 0, 6, 6, 13, 0, 13, 0]
  | 2 => ![0, 0, 2, 0, 2, 9, 9, 0, 0, 7, 7, 12, 0, 12, 0]
  | 3 => ![0, 0, 3, 0, 3, 8, 8, 0, 0, 7, 7, 13, 0, 13, 0]
  | 4 => ![0, 0, 3, 0, 3, 9, 9, 0, 0, 6, 6, 12, 0, 12, 0]
  | 5 => ![0, 0, 3, 0, 3, 9, 9, 0, 0, 7, 7, 13, 0, 13, 0]
  | 6 => ![0, 0, 2, 0, 2, 8, 8, 11, 2, 0, 2, 8, 8, 11, 11]
  | 7 => ![0, 0, 3, 0, 3, 12, 14, 12, 3, 0, 3, 12, 14, 12, 14]
  | 8 => ![1, 1, 2, 1, 2, 9, 9, 11, 2, 1, 2, 9, 9, 11, 11]
  | 9 => ![1, 1, 2, 1, 2, 13, 14, 13, 2, 1, 2, 13, 14, 13, 14]
  | 10 => ![1, 1, 3, 1, 3, 12, 14, 12, 3, 1, 3, 12, 14, 12, 14]
  | 11 => ![1, 1, 3, 1, 3, 8, 8, 11, 3, 1, 3, 8, 8, 11, 11]
  | 12 => ![4, 4, 4, 6, 6, 9, 9, 11, 4, 6, 6, 9, 9, 11, 11]
  | 13 => ![4, 4, 4, 7, 7, 8, 8, 11, 4, 7, 7, 8, 8, 11, 11]
  | 14 => ![4, 4, 4, 6, 6, 12, 14, 12, 4, 6, 6, 12, 14, 12, 14]
  | 15 => ![4, 4, 4, 7, 7, 13, 14, 13, 4, 7, 7, 13, 14, 13, 14]
  | 16 => ![0, 0, 0, 7, 7, 8, 8, 11, 0, 7, 7, 8, 8, 11, 11]
  | 17 => ![11, 0, 2, 0, 2, 9, 9, 11, 2, 0, 2, 9, 9, 11, 11]
  | 18 => ![14, 0, 3, 0, 3, 13, 14, 13, 3, 0, 3, 13, 14, 13, 14]
  | 19 => ![11, 1, 2, 1, 2, 8, 8, 11, 2, 1, 2, 8, 8, 11, 11]
  | 20 => ![14, 1, 2, 1, 2, 12, 14, 12, 2, 1, 2, 12, 14, 12, 14]
  | 21 => ![11, 1, 3, 1, 3, 9, 9, 11, 3, 1, 3, 9, 9, 11, 11]
  | 22 => ![14, 1, 3, 1, 3, 13, 14, 13, 3, 1, 3, 13, 14, 13, 14]
  | 23 => ![11, 4, 4, 6, 6, 8, 8, 11, 4, 6, 6, 8, 8, 11, 11]
  | 24 => ![14, 4, 4, 6, 6, 13, 14, 13, 4, 6, 6, 13, 14, 13, 14]
  | 25 => ![11, 4, 4, 7, 7, 9, 9, 11, 4, 7, 7, 9, 9, 11, 11]
  | 26 => ![0, 4, 4, 7, 7, 9, 9, 0, 4, 7, 7, 9, 9, 0, 0]
  | 27 => ![0, 4, 4, 6, 6, 12, 0, 12, 4, 6, 6, 12, 0, 12, 0]
  | _ => ![14, 4, 4, 7, 7, 12, 14, 12, 4, 7, 7, 12, 14, 12, 14]

/-- `maliciousM` agrees entrywise with `maliciousMMatrix` across all `29 × 15` entries. -/
theorem maliciousM_eq_matrix (x : Fin 29) (y : Fin 15) :
    maliciousM (x, y) = maliciousMMatrix x y := by
  fin_cases x <;> revert y <;> decide

/-- The sub-function `M` has malicious half-duplex complexity at most `5`. -/
theorem hasHalfDuplexComplexity_maliciousM :
    HasHalfDuplexComplexity (some ∘ maliciousM) 5 :=
  hasHalfDuplexComplexity_maliciousU.comp maliciousMAlice maliciousMBob

/-- Malicious half-duplex complexity bound `halfDuplexComplexity (some ∘ maliciousM) ≤ 5`. -/
theorem halfDuplexComplexity_maliciousM_le :
    halfDuplexComplexity (some ∘ maliciousM) ≤ 5 :=
  halfDuplexComplexity_le_of_exists hasHalfDuplexComplexity_maliciousM

/-- The sub-function `M` has classical communication complexity at most `6`. -/
theorem hasClassicalComplexity_maliciousM :
    HasClassicalComplexity (some ∘ maliciousM) 6 :=
  hasClassicalComplexity_maliciousU.comp maliciousMAlice maliciousMBob

/-- Classical complexity upper bound `classicalComplexity (some ∘ maliciousM) ≤ 6`. -/
theorem classicalComplexity_maliciousM_le :
    classicalComplexity (some ∘ maliciousM) ≤ 6 :=
  classicalComplexity_le_of_exists hasClassicalComplexity_maliciousM

/-! ### Errata Counterexample Witness for `S_{aba\bar b}` -/

/-- Witness contrasting `\psi(00) = !false` versus `\psi(00) = !true` on `(0\psi, \mathtt{r})`
when `\psi(0) = true` (`a = false`, `b = true`, target value `4 = 0100`): setting
`ψ.step5 false false = !false` produces the periodic 2--5-transcript `0101` and thus evaluates
`maliciousU (.send false ψ, .recv)` to `0 ≠ 4`, whereas setting `ψ.step5 false false = !true`
produces `0100` and evaluates to `4`. -/
theorem errata_horiz_S4_formula_discrepancy :
    (∃ ψ : PsiMap, ψ.step3 false = true ∧ ψ.step5 false false = !false ∧
      maliciousU (.send false ψ, .recv) = 0 ∧ maliciousU (.send false ψ, .recv) ≠ 4) ∧
    (∀ ψ : PsiMap, ψ.step3 false = true → ψ.step5 false false = !true →
      maliciousU (.send false ψ, .recv) = 4) := by
  refine ⟨⟨⟨true, false, true, false, false, false⟩, rfl, rfl, rfl, by decide⟩, ?_⟩
  intro ψ h3 h5
  rw [maliciousU_send_recv, h3, h5]
  rfl

end Papers.arxiv_2405_16881
