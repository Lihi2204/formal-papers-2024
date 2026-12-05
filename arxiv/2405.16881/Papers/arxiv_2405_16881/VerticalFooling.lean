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

public import Papers.arxiv_2405_16881.MaliciousProtocol
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Vertical Fooling Rectangles, Cross-Fooling Structure, and Vertical Adjacency Graph

Formalization of the 29 vertical fooling rectangles, their constant cell values and pairwise
cross-fooling structure on `maliciousU` and `maliciousM`, and the exact equality of their vertical
adjacency graphs with the 29-vertex component-and-bridge model graph from Section 5.2.2 and the
Appendix of Dektiarev and Vereshchagin (`arXiv:2405.16881`), proved strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **29 vertical fooling rectangle indices (`VertRectIdx`)**: finite carrier of size `29` and
   constant target value `VertRectIdx.targetVal` (`0` on `r0, r5, r10, r15, s0`, else `i`).
2. **Vertical fooling rectangles on `U` and `M`**: product rectangles `vertRectU k` and pullbacks
   `vertRectM k`, explicit witnesses `vertWitnessM`, and `vertRectM_r0_eq_unreduced`.
3. **Constant values and pairwise cross-fooling**: symbolic proofs on `U` and `M` of constant cell
   values, non-monochromaticity across distinct rectangles, disjointness, and `IsCrossFoolingSet`.
4. **Vertical adjacency graph and model equality**: `vertAdjGraphU`, `vertAdjGraphM`, the 12-node
   component `vertCompGraph`, the 29-node model `vertModelGraph`, and `vertAdjGraphU =
   vertAdjGraphM = vertModelGraph`.

## Main declarations

- `VertRectIdx`, `card_vertRectIdx`, `VertRectIdx.targetVal`.
- `vertAliceSetU`, `vertBobSetU`, `vertRectU`, `vertAliceSetM`, `vertBobSetM`, `vertRectM`,
  `vertWitnessM`, `vertRectM_nonempty`, `vertRectU_nonempty`, `vertRectM_r0_eq_unreduced`.
- `maliciousU_eq_targetVal_of_mem_vertRectU`, `maliciousM_eq_targetVal_of_mem_vertRectM`,
  `maliciousU_eq_zero_of_mem_zero_vertRectU`, `maliciousM_eq_zero_of_mem_zero_vertRectM`,
  `not_mono_of_mem_vertRectU_ne`, `not_mono_of_mem_vertRectM_ne`, `pairwise_disjoint_vertRectU`,
  `isCrossFoolingSet_image_of_mem_vertRectU`, `isCrossFoolingSet_image_of_mem_vertRectM`.
- `VertCompNode`, `vertCompGraph`, `vertCompS0Neighbors`, `vertModelGraph`, `vertAdjGraphU`,
  `vertAdjGraphM`, `vertAdjGraphM_eq_vertModelGraph`, `vertAdjGraphU_eq_vertModelGraph`.
- `errata_R12_formula_discrepancy`, `errata_S6_eta_arg_discrepancy`,
  `errata_horiz_R0_star_on_M_discrepancy`.

## Source correspondence

- `main-eng.tex` (`arXiv:2405.16881`), Section 5.2.2
  (lines 2048--2179): `VertRectIdx`, `vertAliceSetU`, `vertBobSetU`, `vertRectU`, `vertRectM`,
  `vertRectM_r0_eq_unreduced`.
- `\label{l3}` and Appendix proof (lines 2170--2180, 2398--2459):
  `maliciousU_eq_targetVal_of_mem_vertRectU`, `maliciousU_eq_zero_of_mem_zero_vertRectU`,
  `maliciousM_eq_zero_of_mem_zero_vertRectM`, `not_mono_of_mem_vertRectU_ne`,
  `not_mono_of_mem_vertRectM_ne`.
- `\label{l4}`, and Appendix proof (lines 2469--2548):
  `VertCompNode`, `vertCompGraph`, `vertModelGraph`, `vertAdjGraphM_eq_vertModelGraph`,
  `vertAdjGraphU_eq_vertModelGraph`.

## Formalization Notes

- In `main-eng.tex` (`arXiv:2405.16881`), the general formulas
  `R_{ab\bar a d}` (line 1923) and `S_{ab\bar a d}` (line 1943) are exact, whereas the expanded
  list has display typos at lines 1979--1982 (`\psi(11)` written for `\psi(10)` in `R_{12},
  R_{13}`), lines 1989--1992 (`\eta(011), \eta(100)` written outside `{001, 010, 101, 110}`
  instead of `\eta(101), \eta(010)` in `S_6, S_7, S_8, S_9`), and line 1938 (`*\phi` written in
  the general `R_0` display versus `1\phi` at line 1958 and `\label{pic7}`). See
  `errata_R12_formula_discrepancy`, `errata_S6_eta_arg_discrepancy`, and
  `errata_horiz_R0_star_on_M_discrepancy`.
-/

public section

namespace Papers.arxiv_2405_16881

open CommunicationComplexity

/-! ### 29 Vertical Fooling Rectangle Indices and Target Values -/

/-- Index carrier of the `29` vertical fooling rectangles (`R_0 .. R_{15}` and
`S_0 .. S_4, S_6 .. S_9, S_{11} .. S_{14}`). -/
inductive VertRectIdx where
  /-- Reduced zero-value fooling rectangle `R_0 = R_{0000}`. -/ | r0
  /-- Fooling rectangle `R_1 = R_{0001}`. -/ | r1
  /-- Fooling rectangle `R_2 = R_{0010}`. -/ | r2
  /-- Fooling rectangle `R_3 = R_{0011}`. -/ | r3
  /-- Fooling rectangle `R_4 = R_{0100}`. -/ | r4
  /-- Added zero-value fooling rectangle `R_5 = R_{0101}`. -/ | r5
  /-- Fooling rectangle `R_6 = R_{0110}`. -/ | r6
  /-- Fooling rectangle `R_7 = R_{0111}`. -/ | r7
  /-- Fooling rectangle `R_8 = R_{1000}`. -/ | r8
  /-- Fooling rectangle `R_9 = R_{1001}`. -/ | r9
  /-- Added zero-value fooling rectangle `R_{10} = R_{1010}`. -/ | r10
  /-- Fooling rectangle `R_{11} = R_{1011}`. -/ | r11
  /-- Fooling rectangle `R_{12} = R_{1100}`. -/ | r12
  /-- Fooling rectangle `R_{13} = R_{1101}`. -/ | r13
  /-- Fooling rectangle `R_{14} = R_{1110}`. -/ | r14
  /-- Added zero-value fooling rectangle `R_{15} = R_{1111}`. -/ | r15
  /-- Added zero-value fooling rectangle `S_0`. -/ | s0
  /-- Fooling rectangle `S_1 = S_{0001}`. -/ | s1
  /-- Fooling rectangle `S_2 = S_{0010}`. -/ | s2
  /-- Fooling rectangle `S_3 = S_{0011}`. -/ | s3
  /-- Fooling rectangle `S_4 = S_{0100}`. -/ | s4
  /-- Fooling rectangle `S_6 = S_{0110}`. -/ | s6
  /-- Fooling rectangle `S_7 = S_{0111}`. -/ | s7
  /-- Fooling rectangle `S_8 = S_{1000}`. -/ | s8
  /-- Fooling rectangle `S_9 = S_{1001}`. -/ | s9
  /-- Fooling rectangle `S_{11} = S_{1011}`. -/ | s11
  /-- Fooling rectangle `S_{12} = S_{1100}`. -/ | s12
  /-- Fooling rectangle `S_{13} = S_{1101}`. -/ | s13
  /-- Fooling rectangle `S_{14} = S_{1110}`. -/ | s14
  deriving DecidableEq, Repr

/-- Explicit equivalence between `VertRectIdx` and `Fin 29`. -/
@[expose] def vertRectIdxEquiv : VertRectIdx ≃ Fin 29 where
  toFun
    | .r0 => 0 | .r1 => 1 | .r2 => 2 | .r3 => 3 | .r4 => 4 | .r5 => 5 | .r6 => 6 | .r7 => 7
    | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14
    | .r15 => 15 | .s0 => 16 | .s1 => 17 | .s2 => 18 | .s3 => 19 | .s4 => 20 | .s6 => 21
    | .s7 => 22 | .s8 => 23 | .s9 => 24 | .s11 => 25 | .s12 => 26 | .s13 => 27 | .s14 => 28
  invFun i := match i.val with
    | 0 => .r0 | 1 => .r1 | 2 => .r2 | 3 => .r3 | 4 => .r4 | 5 => .r5 | 6 => .r6 | 7 => .r7
    | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11 | 12 => .r12 | 13 => .r13 | 14 => .r14
    | 15 => .r15 | 16 => .s0 | 17 => .s1 | 18 => .s2 | 19 => .s3 | 20 => .s4 | 21 => .s6
    | 22 => .s7 | 23 => .s8 | 24 => .s9 | 25 => .s11 | 26 => .s12 | 27 => .s13 | _ => .s14
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite-type instance on `VertRectIdx` (`29` elements). -/
instance instFintypeVertRectIdx : Fintype VertRectIdx :=
  Fintype.ofEquiv (Fin 29) vertRectIdxEquiv.symm

/-- There are exactly `29` vertical fooling rectangle indices. -/
@[simp] theorem card_vertRectIdx : Fintype.card VertRectIdx = 29 := by
  simp [Fintype.card_congr vertRectIdxEquiv]

/-- Target output value in `Fin 16` taken by `maliciousU` on every cell of vertical fooling
rectangle `k`: `0` on `r0, r5, r10, r15, s0`, and `i` on `r_i, s_i` otherwise. -/
@[expose] def VertRectIdx.targetVal : VertRectIdx → Fin 16
  | .r0 | .r5 | .r10 | .r15 | .s0 => 0
  | .r1 | .s1 => 1 | .r2 | .s2 => 2 | .r3 | .s3 => 3 | .r4 | .s4 => 4
  | .r6 | .s6 => 6 | .r7 | .s7 => 7 | .r8 | .s8 => 8 | .r9 | .s9 => 9
  | .r11 | .s11 => 11 | .r12 | .s12 => 12 | .r13 | .s13 => 13 | .r14 | .s14 => 14

/-! ### 29 Vertical Fooling Rectangles on `U` and `M` -/

/-- Alice input set `\{*\psi \mid \psi(a) = b, \psi(aa) = b, \psi(\bar a) \ne \psi(\bar a\bar a)\}`
for the periodic zero-value rectangle `R_{abab}`. -/
@[expose] def vertRDiagAliceSetU (a b : Bool) : Set MaliciousAlice :=
  {x | match x with
    | .send _ ψ => ψ.step3 a = b ∧ ψ.step5 a a = b ∧ ψ.step3 (!a) ≠ ψ.step5 (!a) (!a)
    | .recv _ => False}

/-- Alice input set `\{\bar a\psi \mid \psi(a) = b, \psi(aa) = \bar b\}` for `R_{aba\bar b}`. -/
@[expose] def vertRSameAliceSetU (a b : Bool) : Set MaliciousAlice :=
  {x | match x with | .send j ψ => j = !a ∧ ψ.step3 a = b ∧ ψ.step5 a a = !b | .recv _ => False}

/-- Alice input set `\{*\psi \mid \psi(a) = b, \psi(a\bar a) = d\}` for `R_{ab\bar a d}`. -/
@[expose] def vertRDiffAliceSetU (a b d : Bool) : Set MaliciousAlice :=
  {x | match x with | .send _ ψ => ψ.step3 a = b ∧ ψ.step5 a (!a) = d | .recv _ => False}

/-- Alice input set `\{\mathtt{r}\eta \mid \eta\text{ arbitrary}\}` for `S_0`. -/
@[expose] def vertSZeroAliceSetU : Set MaliciousAlice :=
  {x | match x with | .recv _ => True | .send _ _ => False}

/-- Alice input set `\{a\psi \mid \psi(a) = b, \psi(aa) = \bar b\}` for `S_{aba\bar b}`. -/
@[expose] def vertSSameAliceSetU (a b : Bool) : Set MaliciousAlice :=
  {x | match x with | .send j ψ => j = a ∧ ψ.step3 a = b ∧ ψ.step5 a a = !b | .recv _ => False}

/-- Alice input set `\{\mathtt{r}\eta \mid \eta(ba\bar a) = d\}` for `S_{ab\bar a d}`. -/
@[expose] def vertSDiffAliceSetU (a b d : Bool) : Set MaliciousAlice :=
  {x | match x with | .recv η => η.eval (etaArgOf b a) = d | .send _ _ => False}

/-- Bob input set `\{\bar b\phi \mid \phi(\Lambda) = a, \phi(b) = a, \phi(\bar b) = \bar a\}` for
the periodic zero-value rectangle `R_{abab}`. -/
@[expose] def vertRDiagBobSetU (a b : Bool) : Set MaliciousBob :=
  {y | match y with
    | .send i φ => i = !b ∧ φ.lam = a ∧ φ.step4 b = a ∧ φ.step4 (!b) = !a | .recv => False}

/-- Bob input set `\{*\phi \mid \phi(\Lambda) = a, \phi(b) = a\}` for `R_{aba\bar b}`. -/
@[expose] def vertRSameBobSetU (a b : Bool) : Set MaliciousBob :=
  {y | match y with | .send _ φ => φ.lam = a ∧ φ.step4 b = a | .recv => False}

/-- Bob input set `\{\bar b\phi \mid \phi(\Lambda) = a, \phi(b) = \bar a\}` for `R_{ab\bar a d}`.
-/
@[expose] def vertRDiffBobSetU (a b : Bool) : Set MaliciousBob :=
  {y | match y with | .send i φ => i = !b ∧ φ.lam = a ∧ φ.step4 b = !a | .recv => False}

/-- Bob input set `\{i\phi \mid \phi(\Lambda) = \phi(i)\}` for `S_0`. -/
@[expose] def vertSZeroBobSetU : Set MaliciousBob :=
  {y | match y with | .send i φ => φ.lam = φ.step4 i | .recv => False}

/-- Bob input set `\{\mathtt{r}\}` for `S_{aba\bar b}`. -/
@[expose] def vertSSameBobSetU : Set MaliciousBob :=
  {y | match y with | .recv => True | .send _ _ => False}

/-- Bob input set `\{b\phi \mid \phi(\Lambda) = a, \phi(b) = \bar a\}` for `S_{ab\bar a d}`. -/
@[expose] def vertSDiffBobSetU (a b : Bool) : Set MaliciousBob :=
  {y | match y with | .send i φ => i = b ∧ φ.lam = a ∧ φ.step4 b = !a | .recv => False}

/-- First projection (Alice input set) of the 29 vertical fooling rectangles for `maliciousU`. -/
@[expose] def vertAliceSetU : VertRectIdx → Set MaliciousAlice
  | .r0 => vertRDiagAliceSetU false false | .r1 => vertRSameAliceSetU false false
  | .r2 => vertRDiffAliceSetU false false false | .r3 => vertRDiffAliceSetU false false true
  | .r4 => vertRSameAliceSetU false true | .r5 => vertRDiagAliceSetU false true
  | .r6 => vertRDiffAliceSetU false true false | .r7 => vertRDiffAliceSetU false true true
  | .r8 => vertRDiffAliceSetU true false false | .r9 => vertRDiffAliceSetU true false true
  | .r10 => vertRDiagAliceSetU true false | .r11 => vertRSameAliceSetU true false
  | .r12 => vertRDiffAliceSetU true true false | .r13 => vertRDiffAliceSetU true true true
  | .r14 => vertRSameAliceSetU true true | .r15 => vertRDiagAliceSetU true true
  | .s0 => vertSZeroAliceSetU | .s1 => vertSSameAliceSetU false false
  | .s2 => vertSDiffAliceSetU false false false | .s3 => vertSDiffAliceSetU false false true
  | .s4 => vertSSameAliceSetU false true | .s11 => vertSSameAliceSetU true false
  | .s6 => vertSDiffAliceSetU false true false | .s7 => vertSDiffAliceSetU false true true
  | .s8 => vertSDiffAliceSetU true false false | .s9 => vertSDiffAliceSetU true false true
  | .s12 => vertSDiffAliceSetU true true false | .s13 => vertSDiffAliceSetU true true true
  | .s14 => vertSSameAliceSetU true true

/-- Second projection (Bob input set) of the 29 vertical fooling rectangles for `maliciousU`. -/
@[expose] def vertBobSetU : VertRectIdx → Set MaliciousBob
  | .r0 => vertRDiagBobSetU false false | .r1 => vertRSameBobSetU false false
  | .r2 | .r3 => vertRDiffBobSetU false false
  | .r4 => vertRSameBobSetU false true | .r5 => vertRDiagBobSetU false true
  | .r6 | .r7 => vertRDiffBobSetU false true | .r8 | .r9 => vertRDiffBobSetU true false
  | .r10 => vertRDiagBobSetU true false | .r11 => vertRSameBobSetU true false
  | .r12 | .r13 => vertRDiffBobSetU true true | .r14 => vertRSameBobSetU true true
  | .r15 => vertRDiagBobSetU true true | .s0 => vertSZeroBobSetU
  | .s1 | .s4 | .s11 | .s14 => vertSSameBobSetU
  | .s2 | .s3 => vertSDiffBobSetU false false | .s6 | .s7 => vertSDiffBobSetU false true
  | .s8 | .s9 => vertSDiffBobSetU true false | .s12 | .s13 => vertSDiffBobSetU true true

/-- Decidability of membership in `vertAliceSetU k`. -/
instance instDecidableMemVertAliceSetU (k : VertRectIdx) (x : MaliciousAlice) :
    Decidable (x ∈ vertAliceSetU k) := by
  cases k <;> cases x <;> dsimp only [vertAliceSetU, vertRDiagAliceSetU, vertRSameAliceSetU,
    vertRDiffAliceSetU, vertSZeroAliceSetU, vertSSameAliceSetU, vertSDiffAliceSetU,
    Set.mem_ofPred] <;> infer_instance

/-- Decidability of membership in `vertBobSetU k`. -/
instance instDecidableMemVertBobSetU (k : VertRectIdx) (y : MaliciousBob) :
    Decidable (y ∈ vertBobSetU k) := by
  cases k <;> cases y <;> dsimp only [vertBobSetU, vertRDiagBobSetU, vertRSameBobSetU,
    vertRDiffBobSetU, vertSZeroBobSetU, vertSSameBobSetU, vertSDiffBobSetU,
    Set.mem_ofPred] <;> infer_instance

/-- Vertical fooling rectangle `k` on `MaliciousAlice × MaliciousBob` for `maliciousU`. -/
@[expose] def vertRectU (k : VertRectIdx) : Set (MaliciousAlice × MaliciousBob) :=
  vertAliceSetU k ×ˢ vertBobSetU k

@[simp] lemma mem_vertRectU {k : VertRectIdx} {p : MaliciousAlice × MaliciousBob} :
    p ∈ vertRectU k ↔ p.1 ∈ vertAliceSetU k ∧ p.2 ∈ vertBobSetU k := Iff.rfl

/-- Pullback of `vertAliceSetU k` to rows `Fin 29` of `maliciousM`. -/
@[expose] def vertAliceSetM (k : VertRectIdx) : Set (Fin 29) :=
  maliciousMAlice ⁻¹' vertAliceSetU k

@[simp] lemma mem_vertAliceSetM {k : VertRectIdx} {x : Fin 29} :
    x ∈ vertAliceSetM k ↔ maliciousMAlice x ∈ vertAliceSetU k := Iff.rfl

/-- Pullback of `vertBobSetU k` to columns `Fin 15` of `maliciousM`. -/
@[expose] def vertBobSetM (k : VertRectIdx) : Set (Fin 15) :=
  maliciousMBob ⁻¹' vertBobSetU k

@[simp] lemma mem_vertBobSetM {k : VertRectIdx} {y : Fin 15} :
    y ∈ vertBobSetM k ↔ maliciousMBob y ∈ vertBobSetU k := Iff.rfl

/-- Vertical fooling rectangle `k` on `Fin 29 × Fin 15` for `maliciousM`. -/
@[expose] def vertRectM (k : VertRectIdx) : Set (Fin 29 × Fin 15) :=
  vertAliceSetM k ×ˢ vertBobSetM k

@[simp] lemma mem_vertRectM {k : VertRectIdx} {p : Fin 29 × Fin 15} :
    p ∈ vertRectM k ↔ p.1 ∈ vertAliceSetM k ∧ p.2 ∈ vertBobSetM k := Iff.rfl

/-- Decidability of membership in `vertAliceSetM k`. -/
instance instDecidableMemVertAliceSetM (k : VertRectIdx) (x : Fin 29) :
    Decidable (x ∈ vertAliceSetM k) :=
  inferInstanceAs (Decidable (maliciousMAlice x ∈ vertAliceSetU k))

/-- Decidability of membership in `vertBobSetM k`. -/
instance instDecidableMemVertBobSetM (k : VertRectIdx) (y : Fin 15) :
    Decidable (y ∈ vertBobSetM k) :=
  inferInstanceAs (Decidable (maliciousMBob y ∈ vertBobSetU k))

/-- Decidability of membership in `vertRectM k`. -/
instance instDecidableMemVertRectM (k : VertRectIdx) (p : Fin 29 × Fin 15) :
    Decidable (p ∈ vertRectM k) :=
  inferInstanceAs (Decidable (p.1 ∈ vertAliceSetM k ∧ p.2 ∈ vertBobSetM k))

/-- Explicit witness cell in `Fin 29 × Fin 15` belonging to each vertical fooling rectangle
`vertRectM k`. -/
@[expose] def vertWitnessM : VertRectIdx → Fin 29 × Fin 15
  | .r0 => (6, 9) | .r1 => (19, 1) | .r2 => (6, 8) | .r3 => (7, 8) | .r4 => (23, 1)
  | .r5 => (16, 2) | .r6 => (12, 3) | .r7 => (13, 3) | .r8 => (6, 11) | .r9 => (8, 11)
  | .r10 => (26, 13) | .r11 => (6, 7) | .r12 => (7, 5) | .r13 => (9, 5) | .r14 => (7, 6)
  | .r15 => (27, 6) | .s0 => (0, 1) | .s1 => (8, 0) | .s2 => (0, 2) | .s3 => (3, 2)
  | .s4 => (12, 0) | .s6 => (0, 9) | .s7 => (2, 9) | .s8 => (0, 5) | .s9 => (2, 5)
  | .s11 => (17, 0) | .s12 => (0, 11) | .s13 => (1, 11) | .s14 => (18, 0)

/-- `vertWitnessM k` belongs to `vertRectM k` for all `29` indices `k`. -/
theorem vertWitnessM_mem_vertRectM (k : VertRectIdx) : vertWitnessM k ∈ vertRectM k := by
  fin_cases k <;> decide

/-- Every vertical fooling rectangle `vertRectM k` on `Fin 29 × Fin 15` is nonempty. -/
theorem vertRectM_nonempty (k : VertRectIdx) : (vertRectM k).Nonempty :=
  ⟨vertWitnessM k, vertWitnessM_mem_vertRectM k⟩

/-- Every Alice projection `vertAliceSetM k` on `Fin 29` is nonempty. -/
theorem vertAliceSetM_nonempty (k : VertRectIdx) : (vertAliceSetM k).Nonempty :=
  ⟨(vertWitnessM k).1, (vertWitnessM_mem_vertRectM k).1⟩

/-- Every Bob projection `vertBobSetM k` on `Fin 15` is nonempty. -/
theorem vertBobSetM_nonempty (k : VertRectIdx) : (vertBobSetM k).Nonempty :=
  ⟨(vertWitnessM k).2, (vertWitnessM_mem_vertRectM k).2⟩

/-- Every vertical fooling rectangle `vertRectU k` on `MaliciousAlice × MaliciousBob` is
nonempty. -/
theorem vertRectU_nonempty (k : VertRectIdx) : (vertRectU k).Nonempty :=
  ⟨(maliciousMAlice (vertWitnessM k).1, maliciousMBob (vertWitnessM k).2),
    vertWitnessM_mem_vertRectM k⟩

/-- Every Alice projection `vertAliceSetU k` on `MaliciousAlice` is nonempty. -/
theorem vertAliceSetU_nonempty (k : VertRectIdx) : (vertAliceSetU k).Nonempty :=
  ⟨maliciousMAlice (vertWitnessM k).1, (vertWitnessM_mem_vertRectM k).1⟩

/-- Every Bob projection `vertBobSetU k` on `MaliciousBob` is nonempty. -/
theorem vertBobSetU_nonempty (k : VertRectIdx) : (vertBobSetU k).Nonempty :=
  ⟨maliciousMBob (vertWitnessM k).2, (vertWitnessM_mem_vertRectM k).2⟩

/-- On the sub-function `M`, the reduced vertical rectangle `vertRectM .r0` coincides with the
unreduced horizontal rectangle `R_0` because every retained `j\psi` row of `M` satisfying
`\psi(0) = 0` and `\psi(00) = 0` already satisfies `\psi(1) \ne \psi(11)` and column `9` is the
unique `1\phi` column of `M` with `\phi(\Lambda) = 0` and `\phi(0) = 0`. -/
theorem vertRectM_r0_eq_unreduced :
    vertRectM .r0 =
      ({x : Fin 29 | match maliciousMAlice x with
          | .send _ ψ => ψ.step3 false = false ∧ ψ.step5 false false = false
          | .recv _ => False} ×ˢ
        {y : Fin 15 | match maliciousMBob y with
          | .send i φ => i = true ∧ φ.lam = false ∧ φ.step4 false = false
          | .recv => False}) := by
  have hA : ∀ x : Fin 29, x ∈ vertAliceSetM .r0 ↔
      (match maliciousMAlice x with
        | .send _ ψ => ψ.step3 false == false && ψ.step5 false false == false
        | .recv _ => false) = true := by decide
  have hB : ∀ y : Fin 15, y ∈ vertBobSetM .r0 ↔
      (match maliciousMBob y with
        | .send i φ => i == true && φ.lam == false && φ.step4 false == false
        | .recv => false) = true := by decide
  ext ⟨x, y⟩
  refine and_congr ((hA x).trans ?_) ((hB y).trans ?_)
  · cases h : maliciousMAlice x <;> simp [h]
  · cases h : maliciousMBob y <;> simp [h, and_assoc]

/-- Counterexample witnessing the `\psi(11) = 0` typo in the expanded display for `R_{12}`: taking
`ψ` with `ψ.step3 true = true`, `ψ.step5 true true = false`, and `ψ.step5 true false = true`
together with `(.send false ⟨true, false, false⟩) ∈ vertBobSetU .r12` produces output `13 ≠ 12`. -/
theorem errata_R12_formula_discrepancy :
    ∃ (ψ : PsiMap) (φ : PhiMap),
      ψ.step3 true = true ∧ ψ.step5 true true = false ∧
      MaliciousBob.send false φ ∈ vertBobSetU .r12 ∧
      maliciousU (.send false ψ, .send false φ) = 13 ∧
      maliciousU (.send false ψ, .send false φ) ≠ 12 :=
  ⟨⟨false, true, false, false, true, false⟩, ⟨true, false, false⟩, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, rfl, by decide⟩

/-- Witness that on `S_6 = S_{0110}`, the fifth-round output on `(.recv η, 1φ)` with `φ.lam = false`
and `φ.step4 true = true` queries `η` at `101` (`etaArgOf true false`, i.e., `bac` in the general
formula `S_{ab\bar a d}`), so flipping `η.eval .b101` from `false` to `true` changes `maliciousU`
from `6` to `7 ≠ 6`. -/
theorem errata_S6_eta_arg_discrepancy :
    ∃ (η₀ η₁ : EtaMap) (φ : PhiMap),
      MaliciousBob.send true φ ∈ vertBobSetU .s6 ∧
      η₀.eval .b001 = false ∧ η₀.eval .b010 = false ∧ η₀.eval .b110 = false ∧
      η₀.eval .b101 = false ∧
      η₁.eval .b001 = false ∧ η₁.eval .b010 = false ∧ η₁.eval .b110 = false ∧
      η₁.eval .b101 = true ∧
      maliciousU (.recv η₀, .send true φ) = 6 ∧
      maliciousU (.recv η₁, .send true φ) = 7 ∧
      maliciousU (.recv η₁, .send true φ) ≠ 6 :=
  ⟨⟨false, false, false, false⟩, ⟨false, false, true, false⟩, ⟨false, false, true⟩,
    ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Witness that on `M`, allowing arbitrary first bit `*\phi` in the `0000` rectangle instead of
restricting to `1\phi` would include cell `(6, 1)` outside `vertRectM .r0`, falsifying equality
between the reduced and unreduced `0000` rectangles on `M`. -/
theorem errata_horiz_R0_star_on_M_discrepancy :
    (match maliciousMAlice 6 with
      | .send _ ψ => ψ.step3 false = false ∧ ψ.step5 false false = false
      | .recv _ => False) ∧
    (match maliciousMBob 1 with
      | .send _ φ => φ.lam = false ∧ φ.step4 false = false
      | .recv => False) ∧
    ((6, 1) : Fin 29 × Fin 15) ∉ vertRectM .r0 :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by decide⟩

/-! ### Constant Cell Values and Pairwise Cross-Fooling on `U` and `M` -/

private inductive VertRectKind where
  | rDiag (a b : Bool) | rSame (a b : Bool) | rDiff (a b d : Bool)
  | sZero | sSame (a b : Bool) | sDiff (a b d : Bool)
  deriving DecidableEq

private def toVertRectKind : VertRectIdx → VertRectKind
  | .r0 => .rDiag false false | .r1 => .rSame false false
  | .r2 => .rDiff false false false | .r3 => .rDiff false false true
  | .r4 => .rSame false true | .r5 => .rDiag false true
  | .r6 => .rDiff false true false | .r7 => .rDiff false true true
  | .r8 => .rDiff true false false | .r9 => .rDiff true false true
  | .r10 => .rDiag true false | .r11 => .rSame true false
  | .r12 => .rDiff true true false | .r13 => .rDiff true true true
  | .r14 => .rSame true true | .r15 => .rDiag true true
  | .s0 => .sZero | .s1 => .sSame false false | .s4 => .sSame false true
  | .s2 => .sDiff false false false | .s3 => .sDiff false false true
  | .s6 => .sDiff false true false | .s7 => .sDiff false true true
  | .s8 => .sDiff true false false | .s9 => .sDiff true false true
  | .s11 => .sSame true false | .s14 => .sSame true true
  | .s12 => .sDiff true true false | .s13 => .sDiff true true true

private lemma toVertRectKind_injective : Function.Injective toVertRectKind := by
  intro u v huv; fin_cases u <;> revert huv v <;> decide

private def kindTargetVal : VertRectKind → Fin 16
  | .rDiag _ _ | .sZero => 0
  | .rSame a b | .sSame a b => transcriptBitsToNat a b a (!b)
  | .rDiff a b d | .sDiff a b d => transcriptBitsToNat a b (!a) d

private lemma targetVal_eq_kindTargetVal (k : VertRectIdx) :
    k.targetVal = kindTargetVal (toVertRectKind k) := by fin_cases k <;> decide

private def kindAliceSetU : VertRectKind → Set MaliciousAlice
  | .rDiag a b => vertRDiagAliceSetU a b | .rSame a b => vertRSameAliceSetU a b
  | .rDiff a b d => vertRDiffAliceSetU a b d | .sZero => vertSZeroAliceSetU
  | .sSame a b => vertSSameAliceSetU a b | .sDiff a b d => vertSDiffAliceSetU a b d

private def kindBobSetU : VertRectKind → Set MaliciousBob
  | .rDiag a b => vertRDiagBobSetU a b | .rSame a b => vertRSameBobSetU a b
  | .rDiff a b _ => vertRDiffBobSetU a b | .sZero => vertSZeroBobSetU
  | .sSame _ _ => vertSSameBobSetU | .sDiff a b _ => vertSDiffBobSetU a b

private lemma vertAliceSetU_eq_kind (k : VertRectIdx) :
    vertAliceSetU k = kindAliceSetU (toVertRectKind k) := by cases k <;> rfl

private lemma vertBobSetU_eq_kind (k : VertRectIdx) :
    vertBobSetU k = kindBobSetU (toVertRectKind k) := by cases k <;> rfl

private lemma maliciousU_rDiag {a b : Bool} {x : MaliciousAlice} {y : MaliciousBob}
    (hx : x ∈ vertRDiagAliceSetU a b) (hy : y ∈ vertRDiagBobSetU a b) :
    maliciousU (x, y) = 0 := by
  cases x with | recv _ => exact hx.elim | send j ψ =>
  cases y with | recv => exact hy.elim | send i φ =>
  rcases hx with ⟨h3, h5, _⟩; rcases hy with ⟨_, hlam, h4, _⟩
  rw [maliciousU_send_send, hlam, h3, h4, h5, decodeTranscript25_periodic]

private lemma maliciousU_rSame {a b : Bool} {x : MaliciousAlice} {y : MaliciousBob}
    (hx : x ∈ vertRSameAliceSetU a b) (hy : y ∈ vertRSameBobSetU a b) :
    maliciousU (x, y) = transcriptBitsToNat a b a (!b) := by
  cases x with | recv _ => exact hx.elim | send j ψ =>
  cases y with | recv => exact hy.elim | send i φ =>
  rcases hx with ⟨_, h3, h5⟩; rcases hy with ⟨hlam, h4⟩
  rw [maliciousU_send_send, hlam, h3, h4, h5, decodeTranscript25_of_ne_right (Bool.self_ne_not b)]

private lemma maliciousU_rDiff {a b d : Bool} {x : MaliciousAlice} {y : MaliciousBob}
    (hx : x ∈ vertRDiffAliceSetU a b d) (hy : y ∈ vertRDiffBobSetU a b) :
    maliciousU (x, y) = transcriptBitsToNat a b (!a) d := by
  cases x with | recv _ => exact hx.elim | send j ψ =>
  cases y with | recv => exact hy.elim | send i φ =>
  rcases hx with ⟨h3, h5⟩; rcases hy with ⟨_, hlam, h4⟩
  rw [maliciousU_send_send, hlam, h3, h4, h5, decodeTranscript25_of_ne_left (Bool.self_ne_not a)]

private lemma maliciousU_sZero {x : MaliciousAlice} {y : MaliciousBob}
    (hx : x ∈ vertSZeroAliceSetU) (hy : y ∈ vertSZeroBobSetU) :
    maliciousU (x, y) = 0 := by
  cases x with | send _ _ => exact hx.elim | recv η =>
  cases y with | recv => exact hy.elim | send i φ => exact maliciousU_recv_send_of_eq η i φ hy

private lemma maliciousU_sSame {a b : Bool} {x : MaliciousAlice} {y : MaliciousBob}
    (hx : x ∈ vertSSameAliceSetU a b) (hy : y ∈ vertSSameBobSetU) :
    maliciousU (x, y) = transcriptBitsToNat a b a (!b) := by
  cases x with | recv _ => exact hx.elim | send j ψ =>
  cases y with | send _ _ => exact hy.elim | recv =>
  rcases hx with ⟨rfl, h3, h5⟩
  rw [maliciousU_send_recv, h3, h5, decodeTranscript25_of_ne_right (Bool.self_ne_not b)]

private lemma maliciousU_sDiff {a b d : Bool} {x : MaliciousAlice} {y : MaliciousBob}
    (hx : x ∈ vertSDiffAliceSetU a b d) (hy : y ∈ vertSDiffBobSetU a b) :
    maliciousU (x, y) = transcriptBitsToNat a b (!a) d := by
  cases x with | send _ _ => exact hx.elim | recv η =>
  cases y with | recv => exact hy.elim | send i φ =>
  rcases hy with ⟨rfl, hlam, h4⟩
  have hne : φ.lam ≠ φ.step4 i := by rw [hlam, h4]; exact Bool.self_ne_not a
  rw [maliciousU_recv_send_of_ne η i φ hne, hlam, h4, hx]

/-- Every cell `p` in `vertRectU k` has `maliciousU` value equal to `k.targetVal`. -/
theorem maliciousU_eq_targetVal_of_mem_vertRectU (k : VertRectIdx)
    {p : MaliciousAlice × MaliciousBob} (hp : p ∈ vertRectU k) :
    maliciousU p = k.targetVal := by
  rcases p with ⟨x, y⟩
  have hx : x ∈ kindAliceSetU (toVertRectKind k) := by rw [← vertAliceSetU_eq_kind]; exact hp.1
  have hy : y ∈ kindBobSetU (toVertRectKind k) := by rw [← vertBobSetU_eq_kind]; exact hp.2
  rw [targetVal_eq_kindTargetVal]
  cases hk : toVertRectKind k <;> rw [hk] at hx hy
  · exact maliciousU_rDiag hx hy
  · exact maliciousU_rSame hx hy
  · exact maliciousU_rDiff hx hy
  · exact maliciousU_sZero hx hy
  · exact maliciousU_sSame hx hy
  · exact maliciousU_sDiff hx hy

/-- Every cell of the five zero-value vertical rectangles `r0, r5, r10, r15, s0` evaluates under
`maliciousU` to `0`. -/
theorem maliciousU_eq_zero_of_mem_zero_vertRectU {k : VertRectIdx}
    (hk : k ∈ ({.r0, .r5, .r10, .r15, .s0} : Set VertRectIdx))
    {p : MaliciousAlice × MaliciousBob} (hp : p ∈ vertRectU k) :
    maliciousU p = 0 := by
  rw [maliciousU_eq_targetVal_of_mem_vertRectU k hp]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every cell `p` in `vertRectM k` has `maliciousM` value equal to `k.targetVal`. -/
theorem maliciousM_eq_targetVal_of_mem_vertRectM (k : VertRectIdx)
    {p : Fin 29 × Fin 15} (hp : p ∈ vertRectM k) :
    maliciousM p = k.targetVal :=
  maliciousU_eq_targetVal_of_mem_vertRectU k hp

/-- Every cell of the five zero-value vertical rectangles `r0, r5, r10, r15, s0` on `M` evaluates
under `maliciousM` to `0`. -/
theorem maliciousM_eq_zero_of_mem_zero_vertRectM {k : VertRectIdx}
    (hk : k ∈ ({.r0, .r5, .r10, .r15, .s0} : Set VertRectIdx))
    {p : Fin 29 × Fin 15} (hp : p ∈ vertRectM k) :
    maliciousM p = 0 :=
  maliciousU_eq_zero_of_mem_zero_vertRectU hk hp

private lemma cross_rSame_sSame {a b : Bool} {x₁ : MaliciousAlice} {y₂ : MaliciousBob}
    (hx₁ : x₁ ∈ vertRSameAliceSetU a b) (hy₂ : y₂ ∈ vertSSameBobSetU) :
    maliciousU (x₁, y₂) ≠ transcriptBitsToNat a b a (!b) := by
  cases x₁ with | recv _ => exact hx₁.elim | send j ψ =>
  cases y₂ with | send _ _ => exact hy₂.elim | recv =>
  rcases hx₁ with ⟨rfl, _, _⟩; intro heq
  rw [maliciousU_send_recv, ← decodeTranscript25_of_ne_right (Bool.self_ne_not b)] at heq
  exact Bool.self_ne_not a
    ((decodeTranscript25_eq_iff_of_ne_right (Bool.self_ne_not b)).mp heq.symm).1

private lemma cross_rDiff_sDiff {a b d : Bool} {x₂ : MaliciousAlice} {y₁ : MaliciousBob}
    (hx₂ : x₂ ∈ vertSDiffAliceSetU a b d) (hy₁ : y₁ ∈ vertRDiffBobSetU a b) :
    maliciousU (x₂, y₁) ≠ transcriptBitsToNat a b (!a) d := by
  cases x₂ with | send _ _ => exact hx₂.elim | recv η =>
  cases y₁ with | recv => exact hy₁.elim | send i φ =>
  rcases hy₁ with ⟨rfl, hlam, _⟩; intro heq
  rw [maliciousU_recv_send, hlam, ← decodeTranscript25_of_ne_left (Bool.self_ne_not a)] at heq
  exact Bool.self_ne_not b
    ((decodeTranscript25_eq_iff_of_ne_left (Bool.self_ne_not a)).mp heq.symm).2.1

private lemma cross_rDiag_rDiag {a b a' b' : Bool} (hne : (a, b) ≠ (a', b'))
    {x₁ : MaliciousAlice} {y₂ : MaliciousBob}
    (hx₁ : x₁ ∈ vertRDiagAliceSetU a b) (hy₂ : y₂ ∈ vertRDiagBobSetU a' b') :
    maliciousU (x₁, y₂) ≠ 0 := by
  cases x₁ with | recv _ => exact hx₁.elim | send j ψ =>
  cases y₂ with | recv => exact hy₂.elim | send i φ' =>
  rcases hx₁ with ⟨h3, _, h35ne⟩; rcases hy₂ with ⟨_, hlam', _, h4not'⟩; intro hz
  rw [maliciousU_send_send, decodeTranscript25_eq_zero_iff] at hz
  rcases hz with ⟨hα, hβ⟩; rw [← hα] at hβ
  have hα_eq_a : φ'.lam = a := by
    by_contra hna
    have hnot : φ'.lam = !a := by revert hna; cases φ'.lam <;> cases a <;> decide
    exact h35ne (hnot ▸ hβ)
  have hβ_eq_b' : ψ.step3 φ'.lam = b' := by
    have h4β : φ'.step4 (ψ.step3 φ'.lam) = a' := hα.symm.trans hlam'
    by_contra hnb
    have hnot : ψ.step3 φ'.lam = !b' := by
      revert hnb; cases ψ.step3 φ'.lam <;> cases b' <;> decide
    rw [hnot, h4not'] at h4β; exact Bool.self_ne_not a' h4β.symm
  exact hne (Prod.ext (hα_eq_a.symm.trans hlam') (by rw [← h3, ← hα_eq_a, hβ_eq_b']))

private lemma cross_sZero_rDiag {a' b' : Bool} {x₁ : MaliciousAlice} {y₂ : MaliciousBob}
    (hx₁ : x₁ ∈ vertSZeroAliceSetU) (hy₂ : y₂ ∈ vertRDiagBobSetU a' b') :
    maliciousU (x₁, y₂) ≠ 0 := by
  cases x₁ with | send _ _ => exact hx₁.elim | recv η =>
  cases y₂ with | recv => exact hy₂.elim | send i φ' =>
  rcases hy₂ with ⟨rfl, hlam', _, h4not'⟩; intro hz
  rw [maliciousU_recv_send, decodeTranscript25_eq_zero_iff] at hz
  exact Bool.self_ne_not a' (hlam'.symm.trans (hz.1.trans h4not'))

private lemma transcriptBitsToNat_same_inj {a₁ b₁ a₂ b₂ : Bool} :
    transcriptBitsToNat a₁ b₁ a₁ (!b₁) = transcriptBitsToNat a₂ b₂ a₂ (!b₂) ↔
      a₁ = a₂ ∧ b₁ = b₂ := by revert a₁ b₁ a₂ b₂; decide

private lemma transcriptBitsToNat_diff_inj {a₁ b₁ d₁ a₂ b₂ d₂ : Bool} :
    transcriptBitsToNat a₁ b₁ (!a₁) d₁ = transcriptBitsToNat a₂ b₂ (!a₂) d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by revert a₁ b₁ d₁ a₂ b₂ d₂; decide

private lemma transcriptBitsToNat_same_ne_zero (a b : Bool) :
    transcriptBitsToNat a b a (!b) ≠ 0 := by revert a b; decide

private lemma transcriptBitsToNat_diff_ne_zero (a b d : Bool) :
    transcriptBitsToNat a b (!a) d ≠ 0 := by revert a b d; decide

private lemma transcriptBitsToNat_same_ne_diff (a₁ b₁ a₂ b₂ d₂ : Bool) :
    transcriptBitsToNat a₁ b₁ a₁ (!b₁) ≠ transcriptBitsToNat a₂ b₂ (!a₂) d₂ := by
  revert a₁ b₁ a₂ b₂ d₂; decide

/-- No two cells `u ∈ vertRectU k₁` and `v ∈ vertRectU k₂` from distinct vertical fooling
rectangles (`k₁ ≠ k₂`) can belong to a common `maliciousU`-monochromatic rectangle. -/
theorem not_mono_of_mem_vertRectU_ne {k₁ k₂ : VertRectIdx} (hne : k₁ ≠ k₂)
    {u v : MaliciousAlice × MaliciousBob} (hu : u ∈ vertRectU k₁) (hv : v ∈ vertRectU k₂) :
    ¬ (maliciousU u = maliciousU v ∧
      maliciousU (u.1, v.2) = maliciousU u ∧
      maliciousU (v.1, u.2) = maliciousU u) := by
  rintro ⟨huv, hu1v2, hv1u2⟩
  have hu_val := maliciousU_eq_targetVal_of_mem_vertRectU k₁ hu
  have hv_val := maliciousU_eq_targetVal_of_mem_vertRectU k₂ hv
  have hkind_ne : toVertRectKind k₁ ≠ toVertRectKind k₂ :=
    fun hk ↦ hne (toVertRectKind_injective hk)
  have htv : kindTargetVal (toVertRectKind k₁) = kindTargetVal (toVertRectKind k₂) := by
    rw [← targetVal_eq_kindTargetVal, ← targetVal_eq_kindTargetVal, ← hu_val, ← hv_val, huv]
  rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
  have hx₁ : x₁ ∈ kindAliceSetU (toVertRectKind k₁) := by rw [← vertAliceSetU_eq_kind]; exact hu.1
  have hy₁ : y₁ ∈ kindBobSetU (toVertRectKind k₁) := by rw [← vertBobSetU_eq_kind]; exact hu.2
  have hx₂ : x₂ ∈ kindAliceSetU (toVertRectKind k₂) := by rw [← vertAliceSetU_eq_kind]; exact hv.1
  have hy₂ : y₂ ∈ kindBobSetU (toVertRectKind k₂) := by rw [← vertBobSetU_eq_kind]; exact hv.2
  rw [targetVal_eq_kindTargetVal] at hu_val; rw [hu_val] at hu1v2 hv1u2
  cases hk₁ : toVertRectKind k₁ <;> cases hk₂ : toVertRectKind k₂ <;>
    rw [hk₁, hk₂] at hkind_ne htv <;> rw [hk₁] at hx₁ hy₁ hu1v2 hv1u2 <;> rw [hk₂] at hx₂ hy₂ <;>
    dsimp only [kindTargetVal] at htv <;> try first
    | exact absurd htv (transcriptBitsToNat_same_ne_zero _ _)
    | exact absurd htv.symm (transcriptBitsToNat_same_ne_zero _ _)
    | exact absurd htv (transcriptBitsToNat_diff_ne_zero _ _ _)
    | exact absurd htv.symm (transcriptBitsToNat_diff_ne_zero _ _ _)
    | exact absurd htv (transcriptBitsToNat_same_ne_diff _ _ _ _ _)
    | exact absurd htv.symm (transcriptBitsToNat_same_ne_diff _ _ _ _ _)
  · refine cross_rDiag_rDiag (fun hab ↦ hkind_ne ?_) hx₁ hy₂ hu1v2
    rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; rfl
  · exact cross_sZero_rDiag hx₂ hy₁ hv1u2
  · rcases transcriptBitsToNat_same_inj.mp htv with ⟨rfl, rfl⟩; exact hkind_ne rfl
  · rcases transcriptBitsToNat_same_inj.mp htv with ⟨rfl, rfl⟩
    exact cross_rSame_sSame hx₁ hy₂ hu1v2
  · rcases transcriptBitsToNat_diff_inj.mp htv with ⟨rfl, rfl, rfl⟩; exact hkind_ne rfl
  · rcases transcriptBitsToNat_diff_inj.mp htv with ⟨rfl, rfl, rfl⟩
    exact cross_rDiff_sDiff hx₂ hy₁ hv1u2
  · exact cross_sZero_rDiag hx₁ hy₂ hu1v2
  · exact hkind_ne rfl
  · rcases transcriptBitsToNat_same_inj.mp htv with ⟨rfl, rfl⟩
    exact cross_rSame_sSame hx₂ hy₁ hv1u2
  · rcases transcriptBitsToNat_same_inj.mp htv with ⟨rfl, rfl⟩; exact hkind_ne rfl
  · rcases transcriptBitsToNat_diff_inj.mp htv with ⟨rfl, rfl, rfl⟩
    exact cross_rDiff_sDiff hx₁ hy₂ hu1v2
  · rcases transcriptBitsToNat_diff_inj.mp htv with ⟨rfl, rfl, rfl⟩; exact hkind_ne rfl

/-- The `29` vertical fooling rectangles `vertRectU k` are pairwise disjoint. -/
theorem pairwise_disjoint_vertRectU :
    Pairwise fun k₁ k₂ ↦ Disjoint (vertRectU k₁) (vertRectU k₂) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]
  exact fun _ hp₁ hp₂ ↦ not_mono_of_mem_vertRectU_ne hne hp₁ hp₂ ⟨rfl, rfl, rfl⟩

/-- No two cells `u ∈ vertRectM k₁` and `v ∈ vertRectM k₂` from distinct vertical fooling
rectangles (`k₁ ≠ k₂`) can belong to a common `maliciousM`-monochromatic rectangle. -/
theorem not_mono_of_mem_vertRectM_ne {k₁ k₂ : VertRectIdx} (hne : k₁ ≠ k₂)
    {u v : Fin 29 × Fin 15} (hu : u ∈ vertRectM k₁) (hv : v ∈ vertRectM k₂) :
    ¬ (maliciousM u = maliciousM v ∧
      maliciousM (u.1, v.2) = maliciousM u ∧
      maliciousM (v.1, u.2) = maliciousM u) :=
  not_mono_of_mem_vertRectU_ne hne hu hv

/-- The `29` vertical fooling rectangles `vertRectM k` on `Fin 29 × Fin 15` are pairwise
disjoint. -/
theorem pairwise_disjoint_vertRectM :
    Pairwise fun k₁ k₂ ↦ Disjoint (vertRectM k₁) (vertRectM k₂) := by
  intro k₁ k₂ hne; rw [Set.disjoint_left]
  exact fun _ hp₁ hp₂ ↦ not_mono_of_mem_vertRectM_ne hne hp₁ hp₂ ⟨rfl, rfl, rfl⟩

/-- Selecting one representative cell `f k ∈ vertRectU k` for each index `k ∈ S` yields a finite
cross-fooling set for `maliciousU` of cardinality `S.card`. -/
theorem isCrossFoolingSet_image_of_mem_vertRectU (S : Finset VertRectIdx)
    (f : VertRectIdx → MaliciousAlice × MaliciousBob)
    (hf : ∀ k ∈ S, f k ∈ vertRectU k) :
    IsCrossFoolingSet maliciousU ((S.image f : Finset (MaliciousAlice × MaliciousBob)) :
        Set (MaliciousAlice × MaliciousBob)) ∧
      (S.image f).card = S.card := by
  have hinj : Set.InjOn f (S : Set VertRectIdx) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_vertRectU hne) (hf k₁ hk₁) (heq ▸ hf k₂ hk₂)
  refine ⟨isCrossFoolingSet_iff.mpr fun p₁ p₂ hp₁ hp₂ hne ↦ ?_, Finset.card_image_of_injOn hinj⟩
  rcases Finset.mem_image.mp hp₁ with ⟨k₁, hk₁, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨k₂, hk₂, rfl⟩
  exact not_mono_of_mem_vertRectU_ne (fun hk ↦ hne (congrArg f hk)) (hf k₁ hk₁) (hf k₂ hk₂)

/-- Selecting one representative cell `f k ∈ vertRectM k` for each index `k ∈ S` yields a finite
cross-fooling set for `maliciousM` of cardinality `S.card`. -/
theorem isCrossFoolingSet_image_of_mem_vertRectM (S : Finset VertRectIdx)
    (f : VertRectIdx → Fin 29 × Fin 15) (hf : ∀ k ∈ S, f k ∈ vertRectM k) :
    IsCrossFoolingSet maliciousM
        ((S.image f : Finset (Fin 29 × Fin 15)) : Set (Fin 29 × Fin 15)) ∧
      (S.image f).card = S.card := by
  have hinj : Set.InjOn f (S : Set VertRectIdx) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_vertRectM hne) (hf k₁ hk₁) (heq ▸ hf k₂ hk₂)
  refine ⟨isCrossFoolingSet_iff.mpr fun p₁ p₂ hp₁ hp₂ hne ↦ ?_, Finset.card_image_of_injOn hinj⟩
  rcases Finset.mem_image.mp hp₁ with ⟨k₁, hk₁, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨k₂, hk₂, rfl⟩
  exact not_mono_of_mem_vertRectM_ne (fun hk ↦ hne (congrArg f hk)) (hf k₁ hk₁) (hf k₂ hk₂)

/-! ### Vertical Adjacency Graph, 12-Vertex Component Graph, and Model Equality -/

/-- Vertical adjacency graph on `VertRectIdx` for `maliciousU`: two distinct vertical fooling
rectangles are adjacent when their Bob projections intersect. -/
def vertAdjGraphU : SimpleGraph VertRectIdx where
  Adj u v := u ≠ v ∧ (vertBobSetU u ∩ vertBobSetU v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] lemma vertAdjGraphU_adj {u v : VertRectIdx} :
    vertAdjGraphU.Adj u v ↔ u ≠ v ∧ (vertBobSetU u ∩ vertBobSetU v).Nonempty := Iff.rfl

/-- Vertical adjacency graph on `VertRectIdx` for `maliciousM`: two distinct vertical fooling
rectangles are adjacent when their `Fin 15` Bob projections intersect. -/
def vertAdjGraphM : SimpleGraph VertRectIdx where
  Adj u v := u ≠ v ∧ (vertBobSetM u ∩ vertBobSetM v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] lemma vertAdjGraphM_adj {u v : VertRectIdx} :
    vertAdjGraphM.Adj u v ↔ u ≠ v ∧ (vertBobSetM u ∩ vertBobSetM v).Nonempty := Iff.rfl

/-- Every edge of `vertAdjGraphM` is also an edge of `vertAdjGraphU`. -/
theorem vertAdjGraphM_le_vertAdjGraphU : vertAdjGraphM ≤ vertAdjGraphU :=
  fun _ _ ⟨hne, j, hj⟩ ↦ ⟨hne, maliciousMBob j, hj⟩

/-- Constant-`\phi` Bob inputs `(.send i ⟨c, c, c⟩)` have identical vertical-rectangle membership
for `i = false` and `i = true`. -/
theorem const_phi_mem_vertBobSetU_iff (k : VertRectIdx) (i c : Bool) :
    MaliciousBob.send i ⟨c, c, c⟩ ∈ vertBobSetU k ↔
      MaliciousBob.send (!i) ⟨c, c, c⟩ ∈ vertBobSetU k := by
  rw [vertBobSetU_eq_kind]
  cases toVertRectKind k with
  | rDiag a b => cases b <;> simp [kindBobSetU, vertRDiagBobSetU]
  | rSame a b => rfl
  | rDiff a b _ => cases b <;> simp [kindBobSetU, vertRDiffBobSetU]
  | sZero => cases i <;> simp [kindBobSetU, vertSZeroBobSetU]
  | sSame _ _ => rfl
  | sDiff a b _ => cases b <;> simp [kindBobSetU, vertSDiffBobSetU]

/-- Every Bob input `y : MaliciousBob` belongs to the exact same vertical fooling rectangles as one
of the `15` retained columns `maliciousMBob j` of `M`. -/
theorem exists_maliciousMBob_mem_vertBobSetM_iff (y : MaliciousBob) :
    ∃ j : Fin 15, ∀ k : VertRectIdx, y ∈ vertBobSetU k ↔ j ∈ vertBobSetM k := by
  cases y with
  | recv => exact ⟨0, fun _ ↦ Iff.rfl⟩
  | send i φ =>
    rcases φ with ⟨lam, b0, b1⟩
    cases lam <;> cases b0 <;> cases b1 <;> cases i
    · exact ⟨1, fun _ ↦ Iff.rfl⟩
    · exact ⟨1, fun k ↦ const_phi_mem_vertBobSetU_iff k true false⟩
    · exact ⟨3, fun _ ↦ Iff.rfl⟩
    · exact ⟨9, fun _ ↦ Iff.rfl⟩
    · exact ⟨2, fun _ ↦ Iff.rfl⟩
    · exact ⟨8, fun _ ↦ Iff.rfl⟩
    · exact ⟨4, fun _ ↦ Iff.rfl⟩
    · exact ⟨10, fun _ ↦ Iff.rfl⟩
    · exact ⟨5, fun _ ↦ Iff.rfl⟩
    · exact ⟨11, fun _ ↦ Iff.rfl⟩
    · exact ⟨6, fun _ ↦ Iff.rfl⟩
    · exact ⟨12, fun _ ↦ Iff.rfl⟩
    · exact ⟨7, fun _ ↦ Iff.rfl⟩
    · exact ⟨13, fun _ ↦ Iff.rfl⟩
    · exact ⟨14, fun k ↦ const_phi_mem_vertBobSetU_iff k false true⟩
    · exact ⟨14, fun _ ↦ Iff.rfl⟩

/-- The vertical adjacency graphs of `maliciousU` and `maliciousM` coincide. -/
theorem vertAdjGraphU_eq_vertAdjGraphM : vertAdjGraphU = vertAdjGraphM := by
  refine le_antisymm ?_ vertAdjGraphM_le_vertAdjGraphU
  intro u v ⟨hne, y, hyu, hyv⟩
  obtain ⟨j, hj⟩ := exists_maliciousMBob_mem_vertBobSetM_iff y
  exact ⟨hne, j, (hj u).mp hyu, (hj v).mp hyv⟩

/-- Vertex carrier of one `12`-vertex component (`a = 0` or `a = 1` up to `0 ↔ 1` swap) obtained
after removing `{s1, s4, s11, s14}` and `s0` from the vertical adjacency graph. -/
inductive VertCompNode where
  /-- Component node `R_0` (`R_{15}` in the swapped copy). -/ | r0
  /-- Component node `R_1` (`R_{14}` in the swapped copy). -/ | r1
  /-- Component node `R_2` (`R_{13}` in the swapped copy). -/ | r2
  /-- Component node `R_3` (`R_{12}` in the swapped copy). -/ | r3
  /-- Component node `S_2` (`S_{13}` in the swapped copy). -/ | s2
  /-- Component node `S_3` (`S_{12}` in the swapped copy). -/ | s3
  /-- Component node `R_4` (`R_{11}` in the swapped copy). -/ | r4
  /-- Component node `R_5` (`R_{10}` in the swapped copy). -/ | r5
  /-- Component node `R_6` (`R_9` in the swapped copy). -/ | r6
  /-- Component node `R_7` (`R_8` in the swapped copy). -/ | r7
  /-- Component node `S_6` (`S_9` in the swapped copy). -/ | s6
  /-- Component node `S_7` (`S_8` in the swapped copy). -/ | s7
  deriving DecidableEq, Repr

/-- Explicit equivalence between `VertCompNode` and `Fin 12`. -/
@[expose] def vertCompNodeEquiv : VertCompNode ≃ Fin 12 where
  toFun
    | .r0 => 0 | .r1 => 1 | .r2 => 2 | .r3 => 3 | .s2 => 4 | .s3 => 5
    | .r4 => 6 | .r5 => 7 | .r6 => 8 | .r7 => 9 | .s6 => 10 | .s7 => 11
  invFun i := match i.val with
    | 0 => .r0 | 1 => .r1 | 2 => .r2 | 3 => .r3 | 4 => .s2 | 5 => .s3
    | 6 => .r4 | 7 => .r5 | 8 => .r6 | 9 => .r7 | 10 => .s6 | _ => .s7
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite-type instance on `VertCompNode` (`12` elements). -/
instance instFintypeVertCompNode : Fintype VertCompNode :=
  Fintype.ofEquiv (Fin 12) vertCompNodeEquiv.symm

/-- Each vertical component carrier `VertCompNode` has `12` vertices. -/
@[simp] theorem card_vertCompNode : Fintype.card VertCompNode = 12 := by
  simp [Fintype.card_congr vertCompNodeEquiv]

/-- Upper half `{r0, r1, r2, r3, s2, s3}` (`b = 0`) of the `12`-vertex vertical component. -/
@[expose] def VertCompNode.inUpperPart : VertCompNode → Bool
  | .r0 | .r1 | .r2 | .r3 | .s2 | .s3 => true
  | .r4 | .r5 | .r6 | .r7 | .s6 | .s7 => false

/-- First excluded Round-1-`1` class `{r0, r2, r3, s6, s7}` in the `12`-vertex component. -/
@[expose] def VertCompNode.inFirstExcl : VertCompNode → Bool
  | .r0 | .r2 | .r3 | .s6 | .s7 => true | _ => false

/-- Second excluded Round-1-`0` class `{r5, r6, r7, s2, s3}` in the `12`-vertex component. -/
@[expose] def VertCompNode.inSecondExcl : VertCompNode → Bool
  | .r5 | .r6 | .r7 | .s2 | .s3 => true | _ => false

/-- The six intra-half edges `(r0, r1)`, `(r2, r3)`, `(s2, s3)`, `(r4, r5)`, `(r6, r7)`, and
`(s6, s7)` inside a `12`-vertex vertical component. -/
@[expose] def vertCompIntraAdj : VertCompNode → VertCompNode → Bool
  | .r0, .r1 | .r1, .r0 | .r2, .r3 | .r3, .r2 | .s2, .s3 | .s3, .s2
  | .r4, .r5 | .r5, .r4 | .r6, .r7 | .r7, .r6 | .s6, .s7 | .s7, .s6 => true
  | _, _ => false

/-- Cross-half pairs excluded from the complete bipartite graph between `{r0, r1, r2, r3, s2, s3}`
and `{r4, r5, r6, r7, s6, s7}`: `(r0, r4)`, `(r0, r5)`, `(r1, r5)`, and all pairs between
`{r0, r2, r3, s6, s7}` and `{r5, r6, r7, s2, s3}`. -/
@[expose] def vertCompCrossExcl (u v : VertCompNode) : Bool :=
  match u, v with
  | .r0, .r4 | .r4, .r0 | .r0, .r5 | .r5, .r0 | .r1, .r5 | .r5, .r1 => true
  | _, _ => (u.inFirstExcl && v.inSecondExcl) || (v.inFirstExcl && u.inSecondExcl)

/-- Boolean adjacency predicate of the `12`-vertex vertical component graph. -/
@[expose] def vertCompAdjBool (u v : VertCompNode) : Bool :=
  vertCompIntraAdj u v || ((u.inUpperPart != v.inUpperPart) && !vertCompCrossExcl u v)

private lemma vertCompAdjBool_symm : ∀ u v : VertCompNode,
    vertCompAdjBool u v = vertCompAdjBool v u := by decide

private lemma vertCompAdjBool_irrefl : ∀ u : VertCompNode,
    vertCompAdjBool u u = false := by decide

/-- Model `SimpleGraph` on the `12`-vertex vertical component `VertCompNode`. -/
def vertCompGraph : SimpleGraph VertCompNode where
  Adj u v := vertCompAdjBool u v = true
  symm := ⟨fun u v h ↦ (vertCompAdjBool_symm u v).symm.trans h⟩
  loopless := ⟨fun u h ↦ Bool.false_ne_true ((vertCompAdjBool_irrefl u).symm.trans h)⟩

@[simp] lemma vertCompGraph_adj {u v : VertCompNode} :
    vertCompGraph.Adj u v ↔ vertCompAdjBool u v = true := Iff.rfl

/-- Computable decidability of `vertCompGraph.Adj`. -/
instance instDecidableRelVertCompGraphAdj : DecidableRel vertCompGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (vertCompAdjBool u v = true))

/-- The `6`-element subset `{r1, r2, r3, r4, r6, r7}` of `VertCompNode` adjacent to `s0`. -/
@[expose] def vertCompS0Neighbors : Finset VertCompNode :=
  {.r1, .r2, .r3, .r4, .r6, .r7}

/-- `vertCompS0Neighbors` has cardinality `6`. -/
@[simp] theorem card_vertCompS0Neighbors : vertCompS0Neighbors.card = 6 := by decide

/-- Embedding of `VertCompNode` as the `a = false` (`0bcd`) component of `VertRectIdx`. -/
@[expose] def vertCompLeft : VertCompNode → VertRectIdx
  | .r0 => .r0 | .r1 => .r1 | .r2 => .r2 | .r3 => .r3 | .s2 => .s2 | .s3 => .s3
  | .r4 => .r4 | .r5 => .r5 | .r6 => .r6 | .r7 => .r7 | .s6 => .s6 | .s7 => .s7

/-- Embedding of `VertCompNode` as the `a = true` (`1bcd`) component of `VertRectIdx` via `0 ↔ 1`
complementation. -/
@[expose] def vertCompRight : VertCompNode → VertRectIdx
  | .r0 => .r15 | .r1 => .r14 | .r2 => .r13 | .r3 => .r12 | .s2 => .s13 | .s3 => .s12
  | .r4 => .r11 | .r5 => .r10 | .r6 => .r9 | .r7 => .r8 | .s6 => .s9 | .s7 => .s8

/-- `vertCompLeft` is injective. -/
theorem vertCompLeft_injective : Function.Injective vertCompLeft := by decide

/-- `vertCompRight` is injective. -/
theorem vertCompRight_injective : Function.Injective vertCompRight := by decide

/-- Involution on `MaliciousBob` swapping bits `false ↔ true` across Round 1, Round 2, and Round 4.
-/
@[expose] def swapMaliciousBob : MaliciousBob → MaliciousBob
  | .recv => .recv
  | .send i φ => .send (!i) ⟨!φ.lam, !φ.b1, !φ.b0⟩

/-- Swapping `0 ↔ 1` on `MaliciousBob` maps membership in the `a = false` component `vertCompLeft`
onto membership in the `a = true` component `vertCompRight`. -/
theorem swapMaliciousBob_mem_vertCompRight_iff (x : VertCompNode) (y : MaliciousBob) :
    swapMaliciousBob y ∈ vertBobSetU (vertCompRight x) ↔
      y ∈ vertBobSetU (vertCompLeft x) := by
  cases y with
  | recv => cases x <;> rfl
  | send i φ =>
    rcases φ with ⟨lam, b0, b1⟩
    revert x i lam b0 b1; decide

/-- Partition of `VertRectIdx` into the isolated `K_4` clique `{s1, s4, s11, s14}`, the bridge
vertex `s0`, the `a = false` `12`-vertex component, and the `a = true` `12`-vertex component. -/
inductive VertNodePart where
  /-- Member `(a, b)` of the isolated `K_4` component `{s1, s4, s11, s14}`. -/
  | clique4 (a b : Bool)
  /-- Central bridge vertex `s0`. -/ | centerS0
  /-- Vertex `x` in the `a = false` `12`-vertex component. -/ | left (x : VertCompNode)
  /-- Vertex `x` in the `a = true` `12`-vertex component (`0 ↔ 1` swap). -/
  | right (x : VertCompNode)
  deriving DecidableEq, Repr

/-- Structural classification map `VertRectIdx → VertNodePart`. -/
@[expose] def vertNodePart : VertRectIdx → VertNodePart
  | .s1 => .clique4 false false | .s4 => .clique4 false true
  | .s11 => .clique4 true false | .s14 => .clique4 true true | .s0 => .centerS0
  | .r0 => .left .r0 | .r1 => .left .r1 | .r2 => .left .r2 | .r3 => .left .r3
  | .s2 => .left .s2 | .s3 => .left .s3 | .r4 => .left .r4 | .r5 => .left .r5
  | .r6 => .left .r6 | .r7 => .left .r7 | .s6 => .left .s6 | .s7 => .left .s7
  | .r15 => .right .r0 | .r14 => .right .r1 | .r13 => .right .r2 | .r12 => .right .r3
  | .s13 => .right .s2 | .s12 => .right .s3 | .r11 => .right .r4 | .r10 => .right .r5
  | .r9 => .right .r6 | .r8 => .right .r7 | .s9 => .right .s6 | .s8 => .right .s7

/-- Boolean adjacency predicate of the `29`-vertex vertical model graph. -/
@[expose] def vertModelAdjBool (u v : VertRectIdx) : Bool :=
  match vertNodePart u, vertNodePart v with
  | .clique4 a₁ b₁, .clique4 a₂ b₂ => (a₁ != a₂) || (b₁ != b₂)
  | .centerS0, .left x | .left x, .centerS0 => decide (x ∈ vertCompS0Neighbors)
  | .centerS0, .right x | .right x, .centerS0 => decide (x ∈ vertCompS0Neighbors)
  | .left x, .left y => vertCompAdjBool x y
  | .right x, .right y => vertCompAdjBool x y
  | _, _ => false

private lemma vertModelAdjBool_symm (u v : VertRectIdx) :
    vertModelAdjBool u v = vertModelAdjBool v u := by
  fin_cases u <;> revert v <;> decide

private lemma vertModelAdjBool_irrefl : ∀ u : VertRectIdx,
    vertModelAdjBool u u = false := by decide

/-- Explicit `29`-vertex model `SimpleGraph` for the vertical adjacency graph: an isolated `K_4`
on `{s1, s4, s11, s14}` together with two disjoint copies of `vertCompGraph` connected through
`s0` along `vertCompS0Neighbors`. -/
def vertModelGraph : SimpleGraph VertRectIdx where
  Adj u v := vertModelAdjBool u v = true
  symm := ⟨fun u v h ↦ (vertModelAdjBool_symm u v).symm.trans h⟩
  loopless := ⟨fun u h ↦ Bool.false_ne_true ((vertModelAdjBool_irrefl u).symm.trans h)⟩

@[simp] lemma vertModelGraph_adj {u v : VertRectIdx} :
    vertModelGraph.Adj u v ↔ vertModelAdjBool u v = true := Iff.rfl

/-- Computable decidability of `vertModelGraph.Adj`. -/
instance instDecidableRelVertModelGraphAdj : DecidableRel vertModelGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (vertModelAdjBool u v = true))

/-- In `vertModelGraph`, `s0` is adjacent precisely to all `R_i` except `R_0, R_5, R_{10}, R_{15}`.
-/
theorem vertModelGraph_adj_s0_iff (v : VertRectIdx) :
    vertModelGraph.Adj .s0 v ↔
      v ∈ ({.r1, .r2, .r3, .r4, .r6, .r7, .r8, .r9, .r11, .r12, .r13, .r14} :
        Finset VertRectIdx) := by
  change vertModelAdjBool .s0 v = true ↔ _
  revert v; decide

/-- The vertical adjacency graph `vertAdjGraphM` of `maliciousM` equals `vertModelGraph`. -/
theorem vertAdjGraphM_eq_vertModelGraph : vertAdjGraphM = vertModelGraph := by
  ext u v
  change (u ≠ v ∧ ∃ j : Fin 15, j ∈ vertBobSetM u ∧ j ∈ vertBobSetM v) ↔
    vertModelAdjBool u v = true
  fin_cases u <;> revert v <;> decide

/-- The vertical adjacency graph `vertAdjGraphU` of `maliciousU` equals `vertModelGraph`. -/
theorem vertAdjGraphU_eq_vertModelGraph : vertAdjGraphU = vertModelGraph :=
  vertAdjGraphU_eq_vertAdjGraphM.trans vertAdjGraphM_eq_vertModelGraph

end Papers.arxiv_2405_16881
