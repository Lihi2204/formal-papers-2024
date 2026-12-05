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
public import PaperLib.Combinatorics.Domination.Basic

/-!
# Horizontal Fooling Rectangles, Adjacency Graph, and Row-Partition Lower Bound

Horizontal-partition lower-bound analysis from Section 5.2.1 and the Appendix of Dektiarev and
Vereshchagin (`arXiv:2405.16881`) for both the `144 × 17` protocol function `maliciousU` and its
`29 × 15` restricted matrix function `maliciousM`:

1. **Twenty-five horizontal fooling rectangles**: finite index type `HorizRectIdx` (`25`
   constructors `r0..r14` and `s1..s14` skipping `r5, r10, r15, s0, s5, s10, s15`), target output
   map `HorizRectIdx.targetVal`, explicit combinatorial rectangles `horizRectU` on
   `MaliciousAlice × MaliciousBob` and `horizRectM` on `Fin 29 × Fin 15`, and concrete
   nonemptiness witnesses `horizWitnessM`.
2. **Monochromaticity and pairwise cross-fooling**: symbolic verification on `maliciousU` (and
   pullback to `maliciousM`) that every cell of `R_i` or `S_i` evaluates to `i`, no two cells from
   distinct fooling rectangles lie in a monochromatic rectangle, all `25` fooling rectangles are
   pairwise disjoint, and any transversal of a subset `S : Finset HorizRectIdx` forms an
   `IsCrossFoolingSet` of cardinality `S.card`.
3. **Horizontal adjacency graph and structural decomposition**: `SimpleGraph HorizRectIdx`
   instances `horizAdjGraphU` and `horizAdjGraphM`, the explicit 6-part union graph
   `horizModelGraph`, and proof that `horizAdjGraphU = horizModelGraph` and
   `horizAdjGraphM = horizModelGraph`.
4. **Closed-neighborhood expansion (`9 ↦ 17`)**: component-split proof via
   `SimpleGraph.finsetClosedNeighborFinset` that every `9`-element (or `≥ 9`-element) set of
   horizontal fooling rectangles has at least `17` closed neighbors, together with sharpness
   witnesses of closed-neighborhood cardinality `17`.
5. **Horizontal partition cross-fooling**: for every partition (or cover) of Alice's inputs into
   two sets `A₀` and `A₁`, one half contains a finite `IsCrossFoolingSet` of size `> 2 ^ 4` for
   `maliciousU` (respectively `maliciousM`).

## Main declarations

- `HorizRectIdx`, `card_horizRectIdx`, `HorizRectIdx.targetVal`.
- `horizAliceSetU`, `horizBobSetU`, `horizRectU`, `horizAliceSetM`, `horizBobSetM`, `horizRectM`,
  `horizWitnessM`, `horizRectM_nonempty`, `horizRectU_nonempty`.
- `maliciousU_eq_targetVal_of_mem_horizRectU`, `maliciousM_eq_targetVal_of_mem_horizRectM`,
  `not_mono_cross_of_mem_horizRectU`, `not_mono_cross_of_mem_horizRectM`,
  `disjoint_horizRectU`, `disjoint_horizRectM`, `isCrossFoolingSet_image_horizRectU`,
  `isCrossFoolingSet_image_horizRectM`.
- `horizAdjGraphU`, `horizAdjGraphM`, `horizLeftTop`, `horizLeftBot`, `horizLeftComp`,
  `horizRightComp`, `horizModelGraph`, `horizAdjGraphU_eq_horizModelGraph`,
  `horizAdjGraphM_eq_horizModelGraph`, `horizAdjGraphU_eq_horizAdjGraphM`.
- `card_closedNeighbor_horizModelGraph_ge_seventeen`,
  `card_closedNeighbor_horizAdjGraphU_ge_seventeen`,
  `card_closedNeighbor_horizAdjGraphM_ge_seventeen`,
  `card_closedNeighbor_horizLeftTop_eq_seventeen`,
  `card_closedNeighbor_insert_r1_horizRightComp_eq_seventeen`.
- `horizontal_cover_crossFooling_maliciousU`, `horizontal_cover_crossFooling_maliciousM`,
  `horizontal_partition_crossFooling_maliciousU`, `horizontal_partition_crossFooling_maliciousM`.

## Source correspondence

- `main-eng.tex` (`arXiv:2405.16881`), Section 5.2.1,
  `\label{pic7}` (lines 1828--1997): `HorizRectIdx`, `HorizRectIdx.targetVal`, `horizAliceSetU`,
  `horizBobSetU`, `horizRectU`, `horizAliceSetM`, `horizBobSetM`, `horizRectM`.
- `\label{l1}` and Appendix proof (lines 2002--2012, 2216--2253):
  `maliciousU_eq_targetVal_of_mem_horizRectU`, `maliciousM_eq_targetVal_of_mem_horizRectM`,
  `not_mono_cross_of_mem_horizRectU`, `not_mono_cross_of_mem_horizRectM`, `disjoint_horizRectU`,
  `disjoint_horizRectM`.
- `\label{l2bis}` and `\label{pi-1}` (lines 2014--2019, 2258--2352): `horizAdjGraphU`,
  `horizAdjGraphM`, `horizModelGraph`, `horizAdjGraphU_eq_horizModelGraph`,
  `horizAdjGraphM_eq_horizModelGraph`.
- `\label{l2}` and Appendix proof (lines 2021--2024, 2355--2396):
  `card_closedNeighbor_horizModelGraph_ge_seventeen`,
  `card_closedNeighbor_horizAdjGraphU_ge_seventeen`,
  `card_closedNeighbor_horizAdjGraphM_ge_seventeen`.
- Horizontal partition corollary (lines 2026--2039):
  `horizontal_partition_crossFooling_maliciousU`, `horizontal_partition_crossFooling_maliciousM`.

## Formalization Notes

- At `main-eng.tex` lines 1989--1992 (`arXiv:2405.16881`), the
  explicit display writes `\eta(011)` for `S_6, S_7` and `\eta(100)` for `S_8, S_9`, whereas the
  domain of `\eta` defined at line 1327 is `\{001, 010, 101, 110\}` and the general formula at
  line 1943 writes `\eta(bac) = d` (giving `bac = 101` for `abc = 011` and `bac = 010` for
  `abc = 100`, matching `\label{pic7}`). `horizAliceSetU` uses `η.eval .b101` (`etaArgOf true
  false`) for `S_6, S_7` and `η.eval .b010` (`etaArgOf false true`) for `S_8, S_9`.
- At line 1950, the general formula for `S_{aba\bar b}` writes `\psi(aa) = \bar a`, whereas the
  explicit list at lines 1983--1986 writes `\psi(aa) = \bar b` (`S_4` uses `\psi(00) = 0`); see
  `errata_horiz_S4_formula_discrepancy` in `MaliciousProtocol.lean`.
- At line 1938, the general display for `R_0` writes `\{*\phi \mid \phi(\Lambda) = 0,
  \phi(0) = 0\}`, whereas the explicit definition at line 1958 and `\label{pic7}` restrict Bob's
  first bit to `1` (`\{1\phi \mid \phi(\Lambda) = 0, \phi(0) = 0\}`); `horizBobSetU .r0` follows
  line 1958 and `\label{pic7}`.
-/

public section

namespace Papers.arxiv_2405_16881

open CommunicationComplexity

/-! ### 1. Twenty-Five Horizontal Fooling Rectangle Indices -/

/-- Index type for the `25` horizontal fooling rectangles `R_0..R_{14}` and `S_1..S_{14}`
(omitting `R_5, R_{10}, R_{15}, S_0, S_5, S_{10}, S_{15}`). -/
inductive HorizRectIdx where
  /-- Fooling rectangle `R_0` (constant entry `0`). -/ | r0
  /-- Fooling rectangle `R_1` (constant entry `1`). -/ | r1
  /-- Fooling rectangle `R_2` (constant entry `2`). -/ | r2
  /-- Fooling rectangle `R_3` (constant entry `3`). -/ | r3
  /-- Fooling rectangle `R_4` (constant entry `4`). -/ | r4
  /-- Fooling rectangle `R_6` (constant entry `6`). -/ | r6
  /-- Fooling rectangle `R_7` (constant entry `7`). -/ | r7
  /-- Fooling rectangle `R_8` (constant entry `8`). -/ | r8
  /-- Fooling rectangle `R_9` (constant entry `9`). -/ | r9
  /-- Fooling rectangle `R_{11}` (constant entry `11`). -/ | r11
  /-- Fooling rectangle `R_{12}` (constant entry `12`). -/ | r12
  /-- Fooling rectangle `R_{13}` (constant entry `13`). -/ | r13
  /-- Fooling rectangle `R_{14}` (constant entry `14`). -/ | r14
  /-- Fooling rectangle `S_1` (constant entry `1`). -/ | s1
  /-- Fooling rectangle `S_2` (constant entry `2`). -/ | s2
  /-- Fooling rectangle `S_3` (constant entry `3`). -/ | s3
  /-- Fooling rectangle `S_4` (constant entry `4`). -/ | s4
  /-- Fooling rectangle `S_6` (constant entry `6`). -/ | s6
  /-- Fooling rectangle `S_7` (constant entry `7`). -/ | s7
  /-- Fooling rectangle `S_8` (constant entry `8`). -/ | s8
  /-- Fooling rectangle `S_9` (constant entry `9`). -/ | s9
  /-- Fooling rectangle `S_{11}` (constant entry `11`). -/ | s11
  /-- Fooling rectangle `S_{12}` (constant entry `12`). -/ | s12
  /-- Fooling rectangle `S_{13}` (constant entry `13`). -/ | s13
  /-- Fooling rectangle `S_{14}` (constant entry `14`). -/ | s14
  deriving DecidableEq, Repr

/-- Default inhabitant `r0` of `HorizRectIdx`. -/
instance instInhabitedHorizRectIdx : Inhabited HorizRectIdx := ⟨.r0⟩

/-- Explicit finite enumeration of all `25` horizontal fooling rectangle indices. -/
instance instFintypeHorizRectIdx : Fintype HorizRectIdx where
  elems := {
    .r0, .r1, .r2, .r3, .r4, .r6, .r7, .r8, .r9, .r11, .r12, .r13, .r14,
    .s1, .s2, .s3, .s4, .s6, .s7, .s8, .s9, .s11, .s12, .s13, .s14
  }
  complete k := by cases k <;> decide

/-- There are exactly `25` horizontal fooling rectangles. -/
@[simp] theorem card_horizRectIdx : Fintype.card HorizRectIdx = 25 := by decide

/-- Constant output value `i : Fin 16` taken on every cell of `R_i` or `S_i`. -/
@[expose] def HorizRectIdx.targetVal : HorizRectIdx → Fin 16
  | .r0 => 0
  | .r1 | .s1 => 1
  | .r2 | .s2 => 2
  | .r3 | .s3 => 3
  | .r4 | .s4 => 4
  | .r6 | .s6 => 6
  | .r7 | .s7 => 7
  | .r8 | .s8 => 8
  | .r9 | .s9 => 9
  | .r11 | .s11 => 11
  | .r12 | .s12 => 12
  | .r13 | .s13 => 13
  | .r14 | .s14 => 14

/-! ### 2. Horizontal Fooling Rectangles on `U` and `M` -/

/-- Alice row set (first projection) in `MaliciousAlice` of each horizontal fooling rectangle. -/
@[expose] def horizAliceSetU : HorizRectIdx → Set MaliciousAlice
  | .r0 => {x | ∃ j ψ, x = .send j ψ ∧ ψ.step3 false = false ∧ ψ.step5 false false = false}
  | .r1 => {x | ∃ ψ, x = .send true ψ ∧ ψ.step3 false = false ∧ ψ.step5 false false = true}
  | .r2 => {x | ∃ j ψ, x = .send j ψ ∧ ψ.step3 false = false ∧ ψ.step5 false true = false}
  | .r3 => {x | ∃ j ψ, x = .send j ψ ∧ ψ.step3 false = false ∧ ψ.step5 false true = true}
  | .r4 => {x | ∃ ψ, x = .send true ψ ∧ ψ.step3 false = true ∧ ψ.step5 false false = false}
  | .r6 => {x | ∃ j ψ, x = .send j ψ ∧ ψ.step3 false = true ∧ ψ.step5 false true = false}
  | .r7 => {x | ∃ j ψ, x = .send j ψ ∧ ψ.step3 false = true ∧ ψ.step5 false true = true}
  | .r8 => {x | ∃ j ψ, x = .send j ψ ∧ ψ.step3 true = false ∧ ψ.step5 true false = false}
  | .r9 => {x | ∃ j ψ, x = .send j ψ ∧ ψ.step3 true = false ∧ ψ.step5 true false = true}
  | .r11 => {x | ∃ ψ, x = .send false ψ ∧ ψ.step3 true = false ∧ ψ.step5 true true = true}
  | .r12 => {x | ∃ j ψ, x = .send j ψ ∧ ψ.step3 true = true ∧ ψ.step5 true false = false}
  | .r13 => {x | ∃ j ψ, x = .send j ψ ∧ ψ.step3 true = true ∧ ψ.step5 true false = true}
  | .r14 => {x | ∃ ψ, x = .send false ψ ∧ ψ.step3 true = true ∧ ψ.step5 true true = false}
  | .s1 => {x | ∃ ψ, x = .send false ψ ∧ ψ.step3 false = false ∧ ψ.step5 false false = true}
  | .s2 => {x | ∃ η, x = .recv η ∧ η.eval .b001 = false}
  | .s3 => {x | ∃ η, x = .recv η ∧ η.eval .b001 = true}
  | .s4 => {x | ∃ ψ, x = .send false ψ ∧ ψ.step3 false = true ∧ ψ.step5 false false = false}
  | .s6 => {x | ∃ η, x = .recv η ∧ η.eval .b101 = false}
  | .s7 => {x | ∃ η, x = .recv η ∧ η.eval .b101 = true}
  | .s8 => {x | ∃ η, x = .recv η ∧ η.eval .b010 = false}
  | .s9 => {x | ∃ η, x = .recv η ∧ η.eval .b010 = true}
  | .s11 => {x | ∃ ψ, x = .send true ψ ∧ ψ.step3 true = false ∧ ψ.step5 true true = true}
  | .s12 => {x | ∃ η, x = .recv η ∧ η.eval .b110 = false}
  | .s13 => {x | ∃ η, x = .recv η ∧ η.eval .b110 = true}
  | .s14 => {x | ∃ ψ, x = .send true ψ ∧ ψ.step3 true = true ∧ ψ.step5 true true = false}

/-- Bob column set (second projection) in `MaliciousBob` of each horizontal fooling rectangle. -/
@[expose] def horizBobSetU : HorizRectIdx → Set MaliciousBob
  | .r0 => {y | ∃ φ, y = .send true φ ∧ φ.lam = false ∧ φ.step4 false = false}
  | .r1 => {y | ∃ i φ, y = .send i φ ∧ φ.lam = false ∧ φ.step4 false = false}
  | .r2 | .r3 => {y | ∃ φ, y = .send true φ ∧ φ.lam = false ∧ φ.step4 false = true}
  | .r4 => {y | ∃ i φ, y = .send i φ ∧ φ.lam = false ∧ φ.step4 true = false}
  | .r6 | .r7 => {y | ∃ φ, y = .send false φ ∧ φ.lam = false ∧ φ.step4 true = true}
  | .r8 | .r9 => {y | ∃ φ, y = .send true φ ∧ φ.lam = true ∧ φ.step4 false = false}
  | .r11 => {y | ∃ i φ, y = .send i φ ∧ φ.lam = true ∧ φ.step4 false = true}
  | .r12 | .r13 => {y | ∃ φ, y = .send false φ ∧ φ.lam = true ∧ φ.step4 true = false}
  | .r14 => {y | ∃ i φ, y = .send i φ ∧ φ.lam = true ∧ φ.step4 true = true}
  | .s1 | .s4 | .s11 | .s14 => {.recv}
  | .s2 | .s3 => {y | ∃ φ, y = .send false φ ∧ φ.lam = false ∧ φ.step4 false = true}
  | .s6 | .s7 => {y | ∃ φ, y = .send true φ ∧ φ.lam = false ∧ φ.step4 true = true}
  | .s8 | .s9 => {y | ∃ φ, y = .send false φ ∧ φ.lam = true ∧ φ.step4 false = false}
  | .s12 | .s13 => {y | ∃ φ, y = .send true φ ∧ φ.lam = true ∧ φ.step4 true = false}

/-- Horizontal fooling rectangle `horizAliceSetU k ×ˢ horizBobSetU k` in the domain of `U`. -/
@[expose] def horizRectU (k : HorizRectIdx) : Set (MaliciousAlice × MaliciousBob) :=
  horizAliceSetU k ×ˢ horizBobSetU k

@[simp] lemma mem_horizRectU {k : HorizRectIdx} {p : MaliciousAlice × MaliciousBob} :
    p ∈ horizRectU k ↔ p.1 ∈ horizAliceSetU k ∧ p.2 ∈ horizBobSetU k := Iff.rfl

/-- Boolean membership test for `horizAliceSetU k`. -/
@[expose] def horizAliceCheck : HorizRectIdx → MaliciousAlice → Bool
  | .r0, .send _ ψ => !ψ.step3 false && !ψ.step5 false false
  | .r1, .send j ψ => j && !ψ.step3 false && ψ.step5 false false
  | .r2, .send _ ψ => !ψ.step3 false && !ψ.step5 false true
  | .r3, .send _ ψ => !ψ.step3 false && ψ.step5 false true
  | .r4, .send j ψ => j && ψ.step3 false && !ψ.step5 false false
  | .r6, .send _ ψ => ψ.step3 false && !ψ.step5 false true
  | .r7, .send _ ψ => ψ.step3 false && ψ.step5 false true
  | .r8, .send _ ψ => !ψ.step3 true && !ψ.step5 true false
  | .r9, .send _ ψ => !ψ.step3 true && ψ.step5 true false
  | .r11, .send j ψ => !j && !ψ.step3 true && ψ.step5 true true
  | .r12, .send _ ψ => ψ.step3 true && !ψ.step5 true false
  | .r13, .send _ ψ => ψ.step3 true && ψ.step5 true false
  | .r14, .send j ψ => !j && ψ.step3 true && !ψ.step5 true true
  | .s1, .send j ψ => !j && !ψ.step3 false && ψ.step5 false false
  | .s2, .recv η => !η.eval .b001
  | .s3, .recv η => η.eval .b001
  | .s4, .send j ψ => !j && ψ.step3 false && !ψ.step5 false false
  | .s6, .recv η => !η.eval .b101
  | .s7, .recv η => η.eval .b101
  | .s8, .recv η => !η.eval .b010
  | .s9, .recv η => η.eval .b010
  | .s11, .send j ψ => j && !ψ.step3 true && ψ.step5 true true
  | .s12, .recv η => !η.eval .b110
  | .s13, .recv η => η.eval .b110
  | .s14, .send j ψ => j && ψ.step3 true && !ψ.step5 true true
  | _, _ => false

lemma horizAliceCheck_eq_true_iff (k : HorizRectIdx) (x : MaliciousAlice) :
    horizAliceCheck k x = true ↔ x ∈ horizAliceSetU k := by
  cases x with
  | recv η => cases k <;> simp [horizAliceCheck, horizAliceSetU]
  | send j ψ => cases j <;> cases k <;> simp [horizAliceCheck, horizAliceSetU]

/-- Boolean membership test for `horizBobSetU k`. -/
@[expose] def horizBobCheck : HorizRectIdx → MaliciousBob → Bool
  | .r0, .send i φ => i && !φ.lam && !φ.step4 false
  | .r1, .send _ φ => !φ.lam && !φ.step4 false
  | .r2, .send i φ | .r3, .send i φ => i && !φ.lam && φ.step4 false
  | .r4, .send _ φ => !φ.lam && !φ.step4 true
  | .r6, .send i φ | .r7, .send i φ => !i && !φ.lam && φ.step4 true
  | .r8, .send i φ | .r9, .send i φ => i && φ.lam && !φ.step4 false
  | .r11, .send _ φ => φ.lam && φ.step4 false
  | .r12, .send i φ | .r13, .send i φ => !i && φ.lam && !φ.step4 true
  | .r14, .send _ φ => φ.lam && φ.step4 true
  | .s1, .recv | .s4, .recv | .s11, .recv | .s14, .recv => true
  | .s2, .send i φ | .s3, .send i φ => !i && !φ.lam && φ.step4 false
  | .s6, .send i φ | .s7, .send i φ => i && !φ.lam && φ.step4 true
  | .s8, .send i φ | .s9, .send i φ => !i && φ.lam && !φ.step4 false
  | .s12, .send i φ | .s13, .send i φ => i && φ.lam && !φ.step4 true
  | _, _ => false

lemma horizBobCheck_eq_true_iff (k : HorizRectIdx) (y : MaliciousBob) :
    horizBobCheck k y = true ↔ y ∈ horizBobSetU k := by
  cases y with
  | recv => cases k <;> simp [horizBobCheck, horizBobSetU]
  | send i φ => cases i <;> cases k <;> simp [horizBobCheck, horizBobSetU]

/-- Decidable membership in `horizAliceSetU k`. -/
instance instDecidableMemHorizAliceSetU (k : HorizRectIdx) (x : MaliciousAlice) :
    Decidable (x ∈ horizAliceSetU k) :=
  decidable_of_iff (horizAliceCheck k x = true) (horizAliceCheck_eq_true_iff k x)

/-- Decidable membership in `horizBobSetU k`. -/
instance instDecidableMemHorizBobSetU (k : HorizRectIdx) (y : MaliciousBob) :
    Decidable (y ∈ horizBobSetU k) :=
  decidable_of_iff (horizBobCheck k y = true) (horizBobCheck_eq_true_iff k y)

/-- Decidable membership in `horizRectU k`. -/
instance instDecidableMemHorizRectU (k : HorizRectIdx) (p : MaliciousAlice × MaliciousBob) :
    Decidable (p ∈ horizRectU k) :=
  decidable_of_iff (p.1 ∈ horizAliceSetU k ∧ p.2 ∈ horizBobSetU k) mem_horizRectU.symm

/-- Alice row set in `Fin 29` of each horizontal fooling rectangle for the sub-function `M`. -/
@[expose] def horizAliceSetM (k : HorizRectIdx) : Set (Fin 29) :=
  maliciousMAlice ⁻¹' horizAliceSetU k

/-- Bob column set in `Fin 15` of each horizontal fooling rectangle for the sub-function `M`. -/
@[expose] def horizBobSetM (k : HorizRectIdx) : Set (Fin 15) :=
  maliciousMBob ⁻¹' horizBobSetU k

/-- Horizontal fooling rectangle `horizAliceSetM k ×ˢ horizBobSetM k` in the `29 × 15` domain of
`M`. -/
@[expose] def horizRectM (k : HorizRectIdx) : Set (Fin 29 × Fin 15) :=
  horizAliceSetM k ×ˢ horizBobSetM k

@[simp] lemma mem_horizAliceSetM {k : HorizRectIdx} {x : Fin 29} :
    x ∈ horizAliceSetM k ↔ maliciousMAlice x ∈ horizAliceSetU k := Iff.rfl

@[simp] lemma mem_horizBobSetM {k : HorizRectIdx} {y : Fin 15} :
    y ∈ horizBobSetM k ↔ maliciousMBob y ∈ horizBobSetU k := Iff.rfl

@[simp] lemma mem_horizRectM {k : HorizRectIdx} {p : Fin 29 × Fin 15} :
    p ∈ horizRectM k ↔ p.1 ∈ horizAliceSetM k ∧ p.2 ∈ horizBobSetM k := Iff.rfl

/-- Decidable membership in `horizAliceSetM k`. -/
instance instDecidableMemHorizAliceSetM (k : HorizRectIdx) (x : Fin 29) :
    Decidable (x ∈ horizAliceSetM k) :=
  instDecidableMemHorizAliceSetU k (maliciousMAlice x)

/-- Decidable membership in `horizBobSetM k`. -/
instance instDecidableMemHorizBobSetM (k : HorizRectIdx) (y : Fin 15) :
    Decidable (y ∈ horizBobSetM k) :=
  instDecidableMemHorizBobSetU k (maliciousMBob y)

/-- Decidable membership in `horizRectM k`. -/
instance instDecidableMemHorizRectM (k : HorizRectIdx) (p : Fin 29 × Fin 15) :
    Decidable (p ∈ horizRectM k) :=
  decidable_of_iff (p.1 ∈ horizAliceSetM k ∧ p.2 ∈ horizBobSetM k) mem_horizRectM.symm

/-- Explicit representative cell in `Fin 29 × Fin 15` belonging to `horizRectM k` for each `k`. -/
@[expose] def horizWitnessM : HorizRectIdx → Fin 29 × Fin 15
  | .r0 => (6, 9) | .r1 => (19, 1) | .r2 => (6, 8) | .r3 => (7, 8) | .r4 => (23, 1)
  | .r6 => (12, 3) | .r7 => (13, 3) | .r8 => (6, 11) | .r9 => (8, 11) | .r11 => (6, 7)
  | .r12 => (7, 5) | .r13 => (9, 5) | .r14 => (7, 6) | .s1 => (8, 0) | .s2 => (0, 2)
  | .s3 => (3, 2) | .s4 => (12, 0) | .s6 => (0, 9) | .s7 => (2, 9) | .s8 => (0, 5)
  | .s9 => (2, 5) | .s11 => (17, 0) | .s12 => (0, 11) | .s13 => (1, 11) | .s14 => (18, 0)

/-- For every `k : HorizRectIdx`, `horizWitnessM k` lies in `horizRectM k`. -/
theorem horizWitnessM_mem (k : HorizRectIdx) : horizWitnessM k ∈ horizRectM k := by
  fin_cases k <;> decide

/-- Every horizontal fooling rectangle on `M` is nonempty. -/
theorem horizRectM_nonempty (k : HorizRectIdx) : (horizRectM k).Nonempty :=
  ⟨horizWitnessM k, horizWitnessM_mem k⟩

/-- Every horizontal fooling row set on `M` is nonempty. -/
theorem horizAliceSetM_nonempty (k : HorizRectIdx) : (horizAliceSetM k).Nonempty :=
  ⟨(horizWitnessM k).1, (horizWitnessM_mem k).1⟩

/-- Every horizontal fooling column set on `M` is nonempty. -/
theorem horizBobSetM_nonempty (k : HorizRectIdx) : (horizBobSetM k).Nonempty :=
  ⟨(horizWitnessM k).2, (horizWitnessM_mem k).2⟩

/-- Every horizontal fooling rectangle on `U` is nonempty. -/
theorem horizRectU_nonempty (k : HorizRectIdx) : (horizRectU k).Nonempty :=
  ⟨(maliciousMAlice (horizWitnessM k).1, maliciousMBob (horizWitnessM k).2),
    (horizWitnessM_mem k).1, (horizWitnessM_mem k).2⟩

/-- Every horizontal fooling row set on `U` is nonempty. -/
theorem horizAliceSetU_nonempty (k : HorizRectIdx) : (horizAliceSetU k).Nonempty :=
  ⟨maliciousMAlice (horizWitnessM k).1, (horizWitnessM_mem k).1⟩

/-- Every horizontal fooling column set on `U` is nonempty. -/
theorem horizBobSetU_nonempty (k : HorizRectIdx) : (horizBobSetU k).Nonempty :=
  ⟨maliciousMBob (horizWitnessM k).2, (horizWitnessM_mem k).2⟩

/-! ### 3. Constant Value and Pairwise Cross-Fooling of Fooling Rectangles -/

private lemma maliciousU_send_send_of_steps {j i a b c d : Bool} {ψ : PsiMap} {φ : PhiMap}
    (h3 : ψ.step3 a = b) (h5 : ψ.step5 a c = d) (hlam : φ.lam = a) (h4 : φ.step4 b = c) :
    maliciousU (.send j ψ, .send i φ) = decodeTranscript25 a b c d := by
  rw [maliciousU_send_send, hlam, h3, h4, h5]

private lemma maliciousU_send_recv_of_steps {a b d : Bool} {ψ : PsiMap}
    (h3 : ψ.step3 a = b) (h5 : ψ.step5 a a = d) :
    maliciousU (.send a ψ, .recv) = decodeTranscript25 a b a d := by
  rw [maliciousU_send_recv, h3, h5]

private lemma maliciousU_recv_send_of_steps {a b d : Bool} {η : EtaMap} {φ : PhiMap}
    (hη : η.eval (etaArgOf b a) = d) (hlam : φ.lam = a) (h4 : φ.step4 b = !a) :
    maliciousU (.recv η, .send b φ) = decodeTranscript25 a b (!a) d := by
  have hne : a ≠ !a := by cases a <;> decide
  simp only [maliciousU_recv_send, hlam, h4, hne, ↓reduceIte, hη]

/-- Every cell of the horizontal fooling rectangle `horizRectU k` evaluates under `maliciousU` to
`k.targetVal`. -/
theorem maliciousU_eq_targetVal_of_mem_horizRectU (k : HorizRectIdx)
    {p : MaliciousAlice × MaliciousBob} (hp : p ∈ horizRectU k) :
    maliciousU p = k.targetVal := by
  rcases p with ⟨x, y⟩; rcases hp with ⟨hx, hy⟩
  cases k with
  | r0 => rcases hx with ⟨_, _, rfl, h3, h5⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r1 => rcases hx with ⟨_, rfl, h3, h5⟩; rcases hy with ⟨_, _, rfl, hl, h4⟩
          exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r2 => rcases hx with ⟨_, _, rfl, h3, h5⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r3 => rcases hx with ⟨_, _, rfl, h3, h5⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r4 => rcases hx with ⟨_, rfl, h3, h5⟩; rcases hy with ⟨_, _, rfl, hl, h4⟩
          exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r6 => rcases hx with ⟨_, _, rfl, h3, h5⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r7 => rcases hx with ⟨_, _, rfl, h3, h5⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r8 => rcases hx with ⟨_, _, rfl, h3, h5⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r9 => rcases hx with ⟨_, _, rfl, h3, h5⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r11 => rcases hx with ⟨_, rfl, h3, h5⟩; rcases hy with ⟨_, _, rfl, hl, h4⟩
           exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r12 => rcases hx with ⟨_, _, rfl, h3, h5⟩; rcases hy with ⟨_, rfl, hl, h4⟩
           exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r13 => rcases hx with ⟨_, _, rfl, h3, h5⟩; rcases hy with ⟨_, rfl, hl, h4⟩
           exact maliciousU_send_send_of_steps h3 h5 hl h4
  | r14 => rcases hx with ⟨_, rfl, h3, h5⟩; rcases hy with ⟨_, _, rfl, hl, h4⟩
           exact maliciousU_send_send_of_steps h3 h5 hl h4
  | s1 => rcases hx with ⟨_, rfl, h3, h5⟩; rcases hy with rfl
          exact maliciousU_send_recv_of_steps h3 h5
  | s2 => rcases hx with ⟨_, rfl, hη⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_recv_send_of_steps hη hl h4
  | s3 => rcases hx with ⟨_, rfl, hη⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_recv_send_of_steps hη hl h4
  | s4 => rcases hx with ⟨_, rfl, h3, h5⟩; rcases hy with rfl
          exact maliciousU_send_recv_of_steps h3 h5
  | s6 => rcases hx with ⟨_, rfl, hη⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_recv_send_of_steps hη hl h4
  | s7 => rcases hx with ⟨_, rfl, hη⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_recv_send_of_steps hη hl h4
  | s8 => rcases hx with ⟨_, rfl, hη⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_recv_send_of_steps hη hl h4
  | s9 => rcases hx with ⟨_, rfl, hη⟩; rcases hy with ⟨_, rfl, hl, h4⟩
          exact maliciousU_recv_send_of_steps hη hl h4
  | s11 => rcases hx with ⟨_, rfl, h3, h5⟩; rcases hy with rfl
           exact maliciousU_send_recv_of_steps h3 h5
  | s12 => rcases hx with ⟨_, rfl, hη⟩; rcases hy with ⟨_, rfl, hl, h4⟩
           exact maliciousU_recv_send_of_steps hη hl h4
  | s13 => rcases hx with ⟨_, rfl, hη⟩; rcases hy with ⟨_, rfl, hl, h4⟩
           exact maliciousU_recv_send_of_steps hη hl h4
  | s14 => rcases hx with ⟨_, rfl, h3, h5⟩; rcases hy with rfl
           exact maliciousU_send_recv_of_steps h3 h5

/-- Every cell of the horizontal fooling rectangle `horizRectM k` evaluates under `maliciousM` to
`k.targetVal`. -/
theorem maliciousM_eq_targetVal_of_mem_horizRectM (k : HorizRectIdx) {p : Fin 29 × Fin 15}
    (hp : p ∈ horizRectM k) : maliciousM p = k.targetVal :=
  maliciousU_eq_targetVal_of_mem_horizRectU k ⟨hp.1, hp.2⟩

private lemma ne_cross_of_r_s_ac_ne {a b d : Bool} {u₂ : MaliciousBob} {v₁ : MaliciousAlice}
    (hu₂ : ∃ φ, u₂ = .send (!b) φ ∧ φ.lam = a ∧ φ.step4 b = !a)
    (hv₁ : ∃ η, v₁ = .recv η) :
    maliciousU (v₁, u₂) ≠ decodeTranscript25 a b (!a) d := by
  rcases hu₂ with ⟨φ, rfl, hlam, -⟩
  rcases hv₁ with ⟨η, rfl⟩
  intro heq
  rw [maliciousU_recv_send, hlam] at heq
  have hne : a ≠ !a := by cases a <;> decide
  have hb := ((decodeTranscript25_eq_iff_of_ne_left hne).mp heq.symm).2.1
  cases b <;> cases hb

private lemma ne_cross_of_r_s_ac_eq {a b : Bool} {u₁ : MaliciousAlice} {v₂ : MaliciousBob}
    (hu₁ : ∃ ψ, u₁ = .send (!a) ψ) (hv₂ : v₂ = .recv) :
    maliciousU (u₁, v₂) ≠ decodeTranscript25 a b a (!b) := by
  rcases hu₁ with ⟨ψ, rfl⟩
  subst hv₂
  intro heq
  rw [maliciousU_send_recv] at heq
  have hne : b ≠ !b := by cases b <;> decide
  have ha := ((decodeTranscript25_eq_iff_of_ne_right hne).mp heq.symm).1
  cases a <;> cases ha

private inductive HorizRPair : HorizRectIdx → HorizRectIdx → Prop
  | p1 : HorizRPair .r1 .s1 | p2 : HorizRPair .r2 .s2 | p3 : HorizRPair .r3 .s3
  | p4 : HorizRPair .r4 .s4 | p6 : HorizRPair .r6 .s6 | p7 : HorizRPair .r7 .s7
  | p8 : HorizRPair .r8 .s8 | p9 : HorizRPair .r9 .s9 | p11 : HorizRPair .r11 .s11
  | p12 : HorizRPair .r12 .s12 | p13 : HorizRPair .r13 .s13 | p14 : HorizRPair .r14 .s14

private def horizMate? : HorizRectIdx → Option HorizRectIdx
  | .r0 => none
  | .r1 => some .s1 | .s1 => some .r1 | .r2 => some .s2 | .s2 => some .r2
  | .r3 => some .s3 | .s3 => some .r3 | .r4 => some .s4 | .s4 => some .r4
  | .r6 => some .s6 | .s6 => some .r6 | .r7 => some .s7 | .s7 => some .r7
  | .r8 => some .s8 | .s8 => some .r8 | .r9 => some .s9 | .s9 => some .r9
  | .r11 => some .s11 | .s11 => some .r11 | .r12 => some .s12 | .s12 => some .r12
  | .r13 => some .s13 | .s13 => some .r13 | .r14 => some .s14 | .s14 => some .r14

private lemma horizMate?_eq_some_of_same_targetVal {k₁ k₂ : HorizRectIdx}
    (hne : k₁ ≠ k₂) (hval : k₁.targetVal = k₂.targetVal) :
    horizMate? k₁ = some k₂ := by
  fin_cases k₁ <;> revert k₂ hne hval <;> decide

private lemma horizRPair_or_symm_of_same_targetVal {k₁ k₂ : HorizRectIdx}
    (hne : k₁ ≠ k₂) (hval : k₁.targetVal = k₂.targetVal) :
    HorizRPair k₁ k₂ ∨ HorizRPair k₂ k₁ := by
  have hm := horizMate?_eq_some_of_same_targetVal hne hval
  cases k₁ with
  | r0 => nomatch hm
  | r1 => injection hm with h; subst h; exact Or.inl .p1
  | r2 => injection hm with h; subst h; exact Or.inl .p2
  | r3 => injection hm with h; subst h; exact Or.inl .p3
  | r4 => injection hm with h; subst h; exact Or.inl .p4
  | r6 => injection hm with h; subst h; exact Or.inl .p6
  | r7 => injection hm with h; subst h; exact Or.inl .p7
  | r8 => injection hm with h; subst h; exact Or.inl .p8
  | r9 => injection hm with h; subst h; exact Or.inl .p9
  | r11 => injection hm with h; subst h; exact Or.inl .p11
  | r12 => injection hm with h; subst h; exact Or.inl .p12
  | r13 => injection hm with h; subst h; exact Or.inl .p13
  | r14 => injection hm with h; subst h; exact Or.inl .p14
  | s1 => injection hm with h; subst h; exact Or.inr .p1
  | s2 => injection hm with h; subst h; exact Or.inr .p2
  | s3 => injection hm with h; subst h; exact Or.inr .p3
  | s4 => injection hm with h; subst h; exact Or.inr .p4
  | s6 => injection hm with h; subst h; exact Or.inr .p6
  | s7 => injection hm with h; subst h; exact Or.inr .p7
  | s8 => injection hm with h; subst h; exact Or.inr .p8
  | s9 => injection hm with h; subst h; exact Or.inr .p9
  | s11 => injection hm with h; subst h; exact Or.inr .p11
  | s12 => injection hm with h; subst h; exact Or.inr .p12
  | s13 => injection hm with h; subst h; exact Or.inr .p13
  | s14 => injection hm with h; subst h; exact Or.inr .p14

private lemma not_mono_cross_r_pair {k₁ k₂ : HorizRectIdx} {u v : MaliciousAlice × MaliciousBob}
    (hu : u ∈ horizRectU k₁) (hv : v ∈ horizRectU k₂) (hpair : HorizRPair k₁ k₂) :
    ¬ (maliciousU u = maliciousU v ∧ maliciousU (u.1, v.2) = maliciousU u ∧
        maliciousU (v.1, u.2) = maliciousU u) := by
  intro ⟨_, h12, h21⟩
  have huval := maliciousU_eq_targetVal_of_mem_horizRectU k₁ hu
  cases hpair with
  | p1 => rcases hu.1 with ⟨ψ, hx, _, _⟩
          exact ne_cross_of_r_s_ac_eq (a := false) (b := false) ⟨ψ, hx⟩ hv.2 (h12.trans huval)
  | p2 => rcases hv.1 with ⟨η, hvx, _⟩
          exact ne_cross_of_r_s_ac_ne (a := false) (b := false) (d := false) hu.2 ⟨η, hvx⟩
            (h21.trans huval)
  | p3 => rcases hv.1 with ⟨η, hvx, _⟩
          exact ne_cross_of_r_s_ac_ne (a := false) (b := false) (d := true) hu.2 ⟨η, hvx⟩
            (h21.trans huval)
  | p4 => rcases hu.1 with ⟨ψ, hx, _, _⟩
          exact ne_cross_of_r_s_ac_eq (a := false) (b := true) ⟨ψ, hx⟩ hv.2 (h12.trans huval)
  | p6 => rcases hv.1 with ⟨η, hvx, _⟩
          exact ne_cross_of_r_s_ac_ne (a := false) (b := true) (d := false) hu.2 ⟨η, hvx⟩
            (h21.trans huval)
  | p7 => rcases hv.1 with ⟨η, hvx, _⟩
          exact ne_cross_of_r_s_ac_ne (a := false) (b := true) (d := true) hu.2 ⟨η, hvx⟩
            (h21.trans huval)
  | p8 => rcases hv.1 with ⟨η, hvx, _⟩
          exact ne_cross_of_r_s_ac_ne (a := true) (b := false) (d := false) hu.2 ⟨η, hvx⟩
            (h21.trans huval)
  | p9 => rcases hv.1 with ⟨η, hvx, _⟩
          exact ne_cross_of_r_s_ac_ne (a := true) (b := false) (d := true) hu.2 ⟨η, hvx⟩
            (h21.trans huval)
  | p11 => rcases hu.1 with ⟨ψ, hx, _, _⟩
           exact ne_cross_of_r_s_ac_eq (a := true) (b := false) ⟨ψ, hx⟩ hv.2 (h12.trans huval)
  | p12 => rcases hv.1 with ⟨η, hvx, _⟩
           exact ne_cross_of_r_s_ac_ne (a := true) (b := true) (d := false) hu.2 ⟨η, hvx⟩
             (h21.trans huval)
  | p13 => rcases hv.1 with ⟨η, hvx, _⟩
           exact ne_cross_of_r_s_ac_ne (a := true) (b := true) (d := true) hu.2 ⟨η, hvx⟩
             (h21.trans huval)
  | p14 => rcases hu.1 with ⟨ψ, hx, _, _⟩
           exact ne_cross_of_r_s_ac_eq (a := true) (b := true) ⟨ψ, hx⟩ hv.2 (h12.trans huval)

/-- No two cells from distinct horizontal fooling rectangles on `U` can be covered by a single
`maliciousU`-monochromatic rectangle. -/
theorem not_mono_cross_of_mem_horizRectU {k₁ k₂ : HorizRectIdx} (hne : k₁ ≠ k₂)
    {u v : MaliciousAlice × MaliciousBob} (hu : u ∈ horizRectU k₁) (hv : v ∈ horizRectU k₂) :
    ¬ (maliciousU u = maliciousU v ∧ maliciousU (u.1, v.2) = maliciousU u ∧
        maliciousU (v.1, u.2) = maliciousU u) := by
  intro hmono
  have hval : k₁.targetVal = k₂.targetVal :=
    (maliciousU_eq_targetVal_of_mem_horizRectU k₁ hu).symm.trans
      (hmono.1.trans (maliciousU_eq_targetVal_of_mem_horizRectU k₂ hv))
  rcases horizRPair_or_symm_of_same_targetVal hne hval with hpair | hpair
  · exact not_mono_cross_r_pair hu hv hpair hmono
  · exact not_mono_cross_r_pair hv hu hpair
      ⟨hmono.1.symm, hmono.2.2.trans hmono.1, hmono.2.1.trans hmono.1⟩

/-- No two cells from distinct horizontal fooling rectangles on `M` can be covered by a single
`maliciousM`-monochromatic rectangle. -/
theorem not_mono_cross_of_mem_horizRectM {k₁ k₂ : HorizRectIdx} (hne : k₁ ≠ k₂)
    {u v : Fin 29 × Fin 15} (hu : u ∈ horizRectM k₁) (hv : v ∈ horizRectM k₂) :
    ¬ (maliciousM u = maliciousM v ∧ maliciousM (u.1, v.2) = maliciousM u ∧
        maliciousM (v.1, u.2) = maliciousM u) :=
  not_mono_cross_of_mem_horizRectU hne ⟨hu.1, hu.2⟩ ⟨hv.1, hv.2⟩

/-- Distinct horizontal fooling rectangles on `U` are pairwise disjoint. -/
theorem disjoint_horizRectU {k₁ k₂ : HorizRectIdx} (hne : k₁ ≠ k₂) :
    Disjoint (horizRectU k₁) (horizRectU k₂) :=
  Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    not_mono_cross_of_mem_horizRectU hne hp₁ hp₂ ⟨rfl, rfl, rfl⟩

/-- Distinct horizontal fooling rectangles on `M` are pairwise disjoint. -/
theorem disjoint_horizRectM {k₁ k₂ : HorizRectIdx} (hne : k₁ ≠ k₂) :
    Disjoint (horizRectM k₁) (horizRectM k₂) :=
  Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    not_mono_cross_of_mem_horizRectM hne hp₁ hp₂ ⟨rfl, rfl, rfl⟩

/-- Choosing one cell `g k ∈ horizRectU k` for each `k ∈ S` yields a cross-fooling finset
`S.image g` for `maliciousU` of cardinality `S.card`. -/
theorem isCrossFoolingSet_image_horizRectU {S : Finset HorizRectIdx}
    {g : HorizRectIdx → MaliciousAlice × MaliciousBob} (hg : ∀ k ∈ S, g k ∈ horizRectU k) :
    IsCrossFoolingSet maliciousU ((S.image g : Finset _) : Set _) ∧
      (S.image g).card = S.card := by
  have hinj : Set.InjOn g (S : Set HorizRectIdx) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_horizRectU hne) (hg k₁ hk₁) (heq ▸ hg k₂ hk₂)
  refine ⟨fun p₁ p₂ hp₁ hp₂ hne ↦ ?_, Finset.card_image_of_injOn hinj⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨k₁, hk₁, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨k₂, hk₂, rfl⟩
  exact not_mono_cross_of_mem_horizRectU (fun hk ↦ hne (congrArg g hk)) (hg k₁ hk₁) (hg k₂ hk₂)

/-- Choosing one cell `g k ∈ horizRectM k` for each `k ∈ S` yields a cross-fooling finset
`S.image g` for `maliciousM` of cardinality `S.card`. -/
theorem isCrossFoolingSet_image_horizRectM {S : Finset HorizRectIdx}
    {g : HorizRectIdx → Fin 29 × Fin 15} (hg : ∀ k ∈ S, g k ∈ horizRectM k) :
    IsCrossFoolingSet maliciousM ((S.image g : Finset _) : Set _) ∧
      (S.image g).card = S.card := by
  have hinj : Set.InjOn g (S : Set HorizRectIdx) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_horizRectM hne) (hg k₁ hk₁) (heq ▸ hg k₂ hk₂)
  refine ⟨fun p₁ p₂ hp₁ hp₂ hne ↦ ?_, Finset.card_image_of_injOn hinj⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨k₁, hk₁, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨k₂, hk₂, rfl⟩
  exact not_mono_cross_of_mem_horizRectM (fun hk ↦ hne (congrArg g hk)) (hg k₁ hk₁) (hg k₂ hk₂)

/-- `maliciousM` admits a global cross-fooling finset of cardinality `25`. -/
theorem exists_crossFoolingSet_card_twentyFive_maliciousM :
    ∃ F : Finset (Fin 29 × Fin 15),
      IsCrossFoolingSet maliciousM (F : Set (Fin 29 × Fin 15)) ∧ F.card = 25 := by
  obtain ⟨hF, hcard⟩ := isCrossFoolingSet_image_horizRectM (S := Finset.univ) (g := horizWitnessM)
    (fun k _ ↦ horizWitnessM_mem k)
  exact ⟨Finset.univ.image horizWitnessM, hF, by simpa using hcard⟩

/-- `maliciousU` admits a global cross-fooling finset of cardinality `25`. -/
theorem exists_crossFoolingSet_card_twentyFive_maliciousU :
    ∃ F : Finset (MaliciousAlice × MaliciousBob),
      IsCrossFoolingSet maliciousU (F : Set (MaliciousAlice × MaliciousBob)) ∧ F.card = 25 := by
  let g : HorizRectIdx → MaliciousAlice × MaliciousBob :=
    fun k ↦ (maliciousMAlice (horizWitnessM k).1, maliciousMBob (horizWitnessM k).2)
  obtain ⟨hF, hcard⟩ := isCrossFoolingSet_image_horizRectU (S := Finset.univ) (g := g)
    (fun k _ ↦ ⟨(horizWitnessM_mem k).1, (horizWitnessM_mem k).2⟩)
  exact ⟨Finset.univ.image g, hF, by simpa using hcard⟩

/-! ### 4. Horizontal Adjacency Graph and Structural Decomposition -/

/-- Graph of horizontally adjacent fooling rectangles on `U`: distinct rectangles `u` and `v` are
adjacent iff their Alice row projections `horizAliceSetU u` and `horizAliceSetU v` intersect. -/
def horizAdjGraphU : SimpleGraph HorizRectIdx where
  Adj u v := u ≠ v ∧ (horizAliceSetU u ∩ horizAliceSetU v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Graph of horizontally adjacent fooling rectangles on `M`: distinct rectangles `u` and `v` are
adjacent iff their row projections `horizAliceSetM u` and `horizAliceSetM v` in `Fin 29`
intersect. -/
def horizAdjGraphM : SimpleGraph HorizRectIdx where
  Adj u v := u ≠ v ∧ (horizAliceSetM u ∩ horizAliceSetM v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Top-left `9`-vertex oval `{R_0, R_1, R_2, R_3, R_4, R_6, R_7, S_1, S_4}` (`a = 0` `send`
rectangles). -/
@[expose] def horizLeftTop : Finset HorizRectIdx :=
  {.r0, .r1, .r2, .r3, .r4, .r6, .r7, .s1, .s4}

/-- Bottom-left `8`-vertex oval `{R_8, R_9, R_{11}, R_{12}, R_{13}, R_{14}, S_{11}, S_{14}}`
(`a = 1` `send` rectangles). -/
@[expose] def horizLeftBot : Finset HorizRectIdx :=
  {.r8, .r9, .r11, .r12, .r13, .r14, .s11, .s14}

/-- Left `17`-vertex connected component (`send` rectangles) of the horizontal adjacency graph. -/
@[expose] def horizLeftComp : Finset HorizRectIdx :=
  horizLeftTop ∪ horizLeftBot

/-- Right `8`-vertex connected component `{S_2, S_3, S_6, S_7, S_8, S_9, S_{12}, S_{13}}` (`recv`
rectangles) of the horizontal adjacency graph. -/
@[expose] def horizRightComp : Finset HorizRectIdx :=
  {.s2, .s3, .s6, .s7, .s8, .s9, .s12, .s13}

/-- Symmetric complete-bipartite edge relation between two vertex sets `A` and `B`. -/
@[expose] def horizSymBip (A B : Finset HorizRectIdx) (u v : HorizRectIdx) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- Decidability of `horizSymBip A B u v`. -/
instance instDecidableHorizSymBip (A B : Finset HorizRectIdx) (u v : HorizRectIdx) :
    Decidable (horizSymBip A B u v) :=
  inferInstanceAs (Decidable ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)))

private lemma horizSymBip_symm {A B : Finset HorizRectIdx} {u v : HorizRectIdx}
    (h : horizSymBip A B u v) : horizSymBip A B v u :=
  h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)

/-- The four `2`-element parts `{S_2, S_3}`, `{S_6, S_7}`, `{S_8, S_9}`, `{S_{12}, S_{13}}` of
the right-hand `4`-partite component. -/
@[expose] def horizRightPart : Fin 4 → Finset HorizRectIdx
  | 0 => {.s2, .s3}
  | 1 => {.s6, .s7}
  | 2 => {.s8, .s9}
  | 3 => {.s12, .s13}

/-- Explicit adjacency relation of the 6-union model graph on `HorizRectIdx`:
(1) complete 4-partite graph on `{S_2, S_3}`, `{S_6, S_7}`, `{S_8, S_9}`, `{S_{12}, S_{13}}`;
(2) complete bipartite graph between `{R_0, R_1, S_1}` and `{R_2, R_3}`;
(3) complete bipartite graph between `{R_4, S_4}` and `{R_6, R_7}`;
(4) complete bipartite graph between `{R_{11}, S_{11}}` and `{R_8, R_9}`;
(5) complete bipartite graph between `{R_{14}, S_{14}}` and `{R_{12}, R_{13}}`;
(6) complete bipartite graph between `horizLeftTop` and `horizLeftBot` minus the complete
bipartite graph between `{R_1, R_4, S_{11}, S_{14}}` and `{R_{11}, R_{14}, S_1, S_4}`. -/
@[expose] def horizModelAdj (u v : HorizRectIdx) : Prop :=
  (∃ i j : Fin 4, i ≠ j ∧ u ∈ horizRightPart i ∧ v ∈ horizRightPart j) ∨
  horizSymBip {.r0, .r1, .s1} {.r2, .r3} u v ∨
  horizSymBip {.r4, .s4} {.r6, .r7} u v ∨
  horizSymBip {.r11, .s11} {.r8, .r9} u v ∨
  horizSymBip {.r14, .s14} {.r12, .r13} u v ∨
  (horizSymBip horizLeftTop horizLeftBot u v ∧
    ¬ horizSymBip {.r1, .r4, .s11, .s14} {.r11, .r14, .s1, .s4} u v)

/-- Decidability of `horizModelAdj`. -/
instance instDecidableRelHorizModelAdj : DecidableRel horizModelAdj := fun u v ↦ by
  dsimp only [horizModelAdj]
  infer_instance

lemma horizModelAdj_symm {u v : HorizRectIdx} (h : horizModelAdj u v) :
    horizModelAdj v u := by
  rcases h with ⟨i, j, hij, hu, hv⟩ | h2 | h3 | h4 | h5 | ⟨h6, hex⟩
  · exact Or.inl ⟨j, i, hij.symm, hv, hu⟩
  · exact Or.inr (Or.inl (horizSymBip_symm h2))
  · exact Or.inr (Or.inr (Or.inl (horizSymBip_symm h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (horizSymBip_symm h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (horizSymBip_symm h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨horizSymBip_symm h6, fun h' ↦ hex (horizSymBip_symm h')⟩))))

lemma horizModelAdj_irrefl (u : HorizRectIdx) : ¬ horizModelAdj u u := by
  revert u; decide

/-- Explicit 6-union model `SimpleGraph HorizRectIdx` describing horizontal adjacency of the `25`
fooling rectangles. -/
@[expose] def horizModelGraph : SimpleGraph HorizRectIdx where
  Adj := horizModelAdj
  symm := ⟨fun _ _ ↦ horizModelAdj_symm⟩
  loopless := ⟨horizModelAdj_irrefl⟩

/-- Decidable adjacency on `horizModelGraph`. -/
instance instDecidableRelHorizModelGraphAdj : DecidableRel horizModelGraph.Adj :=
  instDecidableRelHorizModelAdj

/-- Every edge of `horizAdjGraphM` is an edge of `horizAdjGraphU`. -/
theorem horizAdjGraphM_le_horizAdjGraphU : horizAdjGraphM ≤ horizAdjGraphU :=
  fun _ _ ⟨hne, ⟨x, hxu, hxv⟩⟩ ↦ ⟨hne, ⟨maliciousMAlice x, hxu, hxv⟩⟩

private def horizEdgeRowM (u v : HorizRectIdx) : Fin 29 :=
  ((List.finRange 29).find? fun x ↦
    horizAliceCheck u (maliciousMAlice x) && horizAliceCheck v (maliciousMAlice x)).getD 0

private lemma horizModelGraph_adj_imp_edgeRowM (u v : HorizRectIdx)
    (h : horizModelGraph.Adj u v) :
    horizAliceCheck u (maliciousMAlice (horizEdgeRowM u v)) = true ∧
      horizAliceCheck v (maliciousMAlice (horizEdgeRowM u v)) = true := by
  fin_cases u <;> revert v h <;> decide

/-- Every edge of `horizModelGraph` is realized by a common row in `M`. -/
theorem horizModelGraph_le_horizAdjGraphM : horizModelGraph ≤ horizAdjGraphM := by
  intro u v huv
  obtain ⟨hu, hv⟩ := horizModelGraph_adj_imp_edgeRowM u v huv
  exact ⟨huv.ne, ⟨horizEdgeRowM u v,
    (horizAliceCheck_eq_true_iff _ _).mp hu, (horizAliceCheck_eq_true_iff _ _).mp hv⟩⟩

private def horizEtaSpec : HorizRectIdx → Option (EtaArg × Bool)
  | .s2 => some (.b001, false) | .s3 => some (.b001, true)
  | .s6 => some (.b101, false) | .s7 => some (.b101, true)
  | .s8 => some (.b010, false) | .s9 => some (.b010, true)
  | .s12 => some (.b110, false) | .s13 => some (.b110, true)
  | _ => none

private lemma mem_horizAliceSetU_recv_iff (k : HorizRectIdx) (η : EtaMap) :
    MaliciousAlice.recv η ∈ horizAliceSetU k ↔
      ∃ arg d, horizEtaSpec k = some (arg, d) ∧ η.eval arg = d := by
  cases k <;> simp [horizAliceSetU, horizEtaSpec]

private def horizSendSpec : HorizRectIdx → Option (Option Bool × Bool × Bool × Bool × Bool)
  | .r0 => some (none, false, false, false, false)
  | .r1 => some (some true, false, false, false, true)
  | .s1 => some (some false, false, false, false, true)
  | .r2 => some (none, false, false, true, false)
  | .r3 => some (none, false, false, true, true)
  | .r4 => some (some true, false, true, false, false)
  | .s4 => some (some false, false, true, false, false)
  | .r6 => some (none, false, true, true, false)
  | .r7 => some (none, false, true, true, true)
  | .r8 => some (none, true, false, false, false)
  | .r9 => some (none, true, false, false, true)
  | .r11 => some (some false, true, false, true, true)
  | .s11 => some (some true, true, false, true, true)
  | .r12 => some (none, true, true, false, false)
  | .r13 => some (none, true, true, false, true)
  | .r14 => some (some false, true, true, true, false)
  | .s14 => some (some true, true, true, true, false)
  | _ => none

private lemma mem_horizAliceSetU_send_iff (k : HorizRectIdx) (j : Bool) (ψ : PsiMap) :
    MaliciousAlice.send j ψ ∈ horizAliceSetU k ↔
      ∃ reqJ a b c d, horizSendSpec k = some (reqJ, a, b, c, d) ∧
        (∀ j₀, reqJ = some j₀ → j = j₀) ∧ ψ.step3 a = b ∧ ψ.step5 a c = d := by
  cases j <;> cases k <;> simp [horizAliceSetU, horizSendSpec]

private def horizSpecCompat (u v : HorizRectIdx) : Bool :=
  match horizEtaSpec u, horizEtaSpec v with
  | some (arg₁, d₁), some (arg₂, d₂) => !(arg₁ == arg₂) || (d₁ == d₂)
  | _, _ =>
    match horizSendSpec u, horizSendSpec v with
    | some (reqJ₁, a₁, b₁, c₁, d₁), some (reqJ₂, a₂, b₂, c₂, d₂) =>
      let jOk := match reqJ₁, reqJ₂ with
        | some j₁, some j₂ => j₁ == j₂
        | _, _ => true
      let bOk := !(a₁ == a₂) || (b₁ == b₂)
      let dOk := !(a₁ == a₂ && c₁ == c₂) || (d₁ == d₂)
      jOk && bOk && dOk
    | _, _ => false

private lemma horizSpecCompat_of_inter_nonempty {u v : HorizRectIdx}
    (h : (horizAliceSetU u ∩ horizAliceSetU v).Nonempty) :
    horizSpecCompat u v = true := by
  rcases h with ⟨x, hxu, hxv⟩
  cases x with
  | recv η =>
    obtain ⟨arg₁, d₁, hs₁, he₁⟩ := (mem_horizAliceSetU_recv_iff u η).mp hxu
    obtain ⟨arg₂, d₂, hs₂, he₂⟩ := (mem_horizAliceSetU_recv_iff v η).mp hxv
    simp only [horizSpecCompat, hs₁, hs₂, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq]
    by_cases harg : arg₁ = arg₂
    · exact Or.inr (he₁.symm.trans (harg ▸ he₂))
    · exact Or.inl harg
  | send j ψ =>
    have hnone₁ : horizEtaSpec u = none := by
      cases u <;> first | rfl | rcases hxu with ⟨_, ⟨⟩, _⟩
    obtain ⟨reqJ₁, a₁, b₁, c₁, d₁, hs₁, hj₁, h3₁, h5₁⟩ :=
      (mem_horizAliceSetU_send_iff u j ψ).mp hxu
    obtain ⟨reqJ₂, a₂, b₂, c₂, d₂, hs₂, hj₂, h3₂, h5₂⟩ :=
      (mem_horizAliceSetU_send_iff v j ψ).mp hxv
    simp only [horizSpecCompat, hnone₁, hs₁, hs₂, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases reqJ₁ with
      | none => rfl
      | some j₁ =>
        cases reqJ₂ with
        | none => rfl
        | some j₂ => exact beq_iff_eq.mpr ((hj₁ j₁ rfl).symm.trans (hj₂ j₂ rfl))
    · by_cases ha : a₁ = a₂
      · subst ha; simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq]
        exact h3₁.symm.trans h3₂
      · simp [ha]
    · by_cases ha : a₁ = a₂
      · subst ha
        by_cases hc : c₁ = c₂
        · subst hc
          simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq]
          exact h5₁.symm.trans h5₂
        · simp [hc]
      · simp [ha]

private lemma horizModelGraph_adj_of_specCompat {u v : HorizRectIdx} (hne : u ≠ v)
    (hc : horizSpecCompat u v = true) : horizModelGraph.Adj u v := by
  fin_cases u <;> revert v hne hc <;> decide

/-- Every edge of `horizAdjGraphU` belongs to `horizModelGraph`. -/
theorem horizAdjGraphU_le_horizModelGraph : horizAdjGraphU ≤ horizModelGraph :=
  fun _ _ ⟨hne, hinter⟩ ↦
    horizModelGraph_adj_of_specCompat hne (horizSpecCompat_of_inter_nonempty hinter)

/-- The horizontal adjacency graph of `maliciousU` coincides with the 6-union model graph
`horizModelGraph`. -/
theorem horizAdjGraphU_eq_horizModelGraph : horizAdjGraphU = horizModelGraph :=
  le_antisymm horizAdjGraphU_le_horizModelGraph
    (horizModelGraph_le_horizAdjGraphM.trans horizAdjGraphM_le_horizAdjGraphU)

/-- The horizontal adjacency graph of `maliciousM` coincides with the 6-union model graph
`horizModelGraph`. -/
theorem horizAdjGraphM_eq_horizModelGraph : horizAdjGraphM = horizModelGraph :=
  le_antisymm (horizAdjGraphM_le_horizAdjGraphU.trans horizAdjGraphU_le_horizModelGraph)
    horizModelGraph_le_horizAdjGraphM

/-- Restricting from `U` (`144` rows) to `M` (`29` rows) preserves the horizontal adjacency graph
of the `25` fooling rectangles verbatim. -/
theorem horizAdjGraphU_eq_horizAdjGraphM : horizAdjGraphU = horizAdjGraphM :=
  horizAdjGraphU_eq_horizModelGraph.trans horizAdjGraphM_eq_horizModelGraph.symm

/-! ### 5. Closed-Neighborhood Expansion (`9` Vertices Have `≥ 17` Neighbors) -/

private lemma horizModelGraph_adj_iff_specCompat {u w : HorizRectIdx} :
    horizModelGraph.Adj u w ↔ u ≠ w ∧ horizSpecCompat u w = true :=
  ⟨fun h ↦ ⟨h.ne, horizSpecCompat_of_inter_nonempty
    ((horizModelGraph_le_horizAdjGraphM.trans horizAdjGraphM_le_horizAdjGraphU) h).2⟩,
    fun ⟨hne, hc⟩ ↦ horizModelGraph_adj_of_specCompat hne hc⟩

private def horizModelClosedNhd (u : HorizRectIdx) : Finset HorizRectIdx :=
  Finset.univ.filter fun w ↦ w = u ∨ horizSpecCompat u w = true

private lemma closedNeighborFinset_horizModelGraph_eq (u : HorizRectIdx) :
    horizModelGraph.closedNeighborFinset u = horizModelClosedNhd u := by
  ext w
  simp only [SimpleGraph.mem_closedNeighborFinset, horizModelClosedNhd, Finset.mem_filter,
    Finset.mem_univ, true_and, horizModelGraph_adj_iff_specCompat]
  by_cases hwu : w = u
  · simp [hwu]
  · simp [hwu, Ne.symm hwu]

private lemma mem_horizModelClosedNhd_comm {u w : HorizRectIdx} :
    w ∈ horizModelClosedNhd u ↔ u ∈ horizModelClosedNhd w := by
  simp only [← closedNeighborFinset_horizModelGraph_eq, SimpleGraph.mem_closedNeighborFinset,
    eq_comm, SimpleGraph.adj_comm]

private def horizDegNineLeft : Finset HorizRectIdx := {.r1, .s1, .r4, .s4}

private lemma horizLeftComp_union_horizRightComp :
    horizLeftComp ∪ horizRightComp = Finset.univ := by
  ext u
  fin_cases u <;> decide

private lemma disjoint_horizLeftComp_horizRightComp :
    Disjoint horizLeftComp horizRightComp := by decide

private lemma card_horizLeftComp : horizLeftComp.card = 17 := by decide
private lemma card_horizRightComp : horizRightComp.card = 8 := by decide
private lemma card_horizDegNineLeft : horizDegNineLeft.card = 4 := by decide

private lemma horizModelClosedNhd_subset_left {u : HorizRectIdx} (hu : u ∈ horizLeftComp) :
    horizModelClosedNhd u ⊆ horizLeftComp := by
  fin_cases u <;> revert hu <;> decide

private lemma horizModelClosedNhd_subset_right {v : HorizRectIdx} (hv : v ∈ horizRightComp) :
    horizModelClosedNhd v ⊆ horizRightComp := by
  fin_cases v <;> revert hv <;> decide

private lemma nine_le_card_horizModelClosedNhd_left {u : HorizRectIdx} (hu : u ∈ horizLeftComp) :
    9 ≤ (horizModelClosedNhd u).card := by
  revert u hu; decide

private lemma ten_le_card_horizModelClosedNhd_left {u : HorizRectIdx} (hu : u ∈ horizLeftComp)
    (hnot : u ∉ horizDegNineLeft) : 10 ≤ (horizModelClosedNhd u).card := by
  revert u hu hnot; decide

private lemma card_horizModelClosedNhd_right {v : HorizRectIdx} (hv : v ∈ horizRightComp) :
    (horizModelClosedNhd v).card = 7 := by
  revert v hv; decide

private lemma sdiff_right_pair_card_zero {v₁ v₂ : HorizRectIdx} (h₁ : v₁ ∈ horizRightComp)
    (h₂ : v₂ ∈ horizRightComp) (hne : v₁ ≠ v₂) :
    (horizRightComp \ (horizModelClosedNhd v₁ ∪ horizModelClosedNhd v₂)).card = 0 := by
  fin_cases v₁ <;> revert v₂ h₁ h₂ hne <;> decide

private lemma horizRightComp_subset_union_of_ne {v₁ v₂ : HorizRectIdx} (h₁ : v₁ ∈ horizRightComp)
    (h₂ : v₂ ∈ horizRightComp) (hne : v₁ ≠ v₂) :
    horizRightComp ⊆ horizModelClosedNhd v₁ ∪ horizModelClosedNhd v₂ :=
  Finset.sdiff_eq_empty_iff_subset.mp
    (Finset.card_eq_zero.mp (sdiff_right_pair_card_zero h₁ h₂ hne))

/-- Every subset `A` of at least `9` vertices in `horizModelGraph` has closed neighborhood of
cardinality at least `17`. -/
theorem card_closedNeighbor_horizModelGraph_ge_seventeen_of_le {A : Finset HorizRectIdx}
    (hA : 9 ≤ A.card) : 17 ≤ (horizModelGraph.finsetClosedNeighborFinset A).card := by
  let AL := A ∩ horizLeftComp
  let AR := A ∩ horizRightComp
  have hpart : AL ∪ AR = A := by
    rw [← Finset.inter_union_distrib_left, horizLeftComp_union_horizRightComp, Finset.inter_univ]
  have hdisjA : Disjoint AL AR :=
    disjoint_horizLeftComp_horizRightComp.mono Finset.inter_subset_right Finset.inter_subset_right
  have hcardA : AL.card + AR.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisjA, hpart]
  have hAR_le : AR.card ≤ 8 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq card_horizRightComp
  have hAL_pos : 1 ≤ AL.card := by omega
  let NL := horizModelGraph.finsetClosedNeighborFinset AL
  let NR := horizModelGraph.finsetClosedNeighborFinset AR
  have hNL_eq : NL = AL.biUnion horizModelClosedNhd := by
    dsimp only [NL]
    rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    exact Finset.biUnion_congr rfl fun u _ ↦ closedNeighborFinset_horizModelGraph_eq u
  have hNR_eq : NR = AR.biUnion horizModelClosedNhd := by
    dsimp only [NR]
    rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    exact Finset.biUnion_congr rfl fun v _ ↦ closedNeighborFinset_horizModelGraph_eq v
  have hNL_sub : NL ⊆ horizLeftComp := by
    rw [hNL_eq]
    exact Finset.biUnion_subset.mpr fun u hu ↦
      horizModelClosedNhd_subset_left (Finset.mem_inter.mp hu).2
  have hNR_sub : NR ⊆ horizRightComp := by
    rw [hNR_eq]
    exact Finset.biUnion_subset.mpr fun v hv ↦
      horizModelClosedNhd_subset_right (Finset.mem_inter.mp hv).2
  have hN_union_sub : NL ∪ NR ⊆ horizModelGraph.finsetClosedNeighborFinset A := by
    rw [hNL_eq, hNR_eq, SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    refine Finset.union_subset ?_ ?_
    · exact Finset.biUnion_subset.mpr fun u hu ↦ by
        rw [← closedNeighborFinset_horizModelGraph_eq u]
        exact Finset.subset_biUnion_of_mem _ (Finset.mem_inter.mp hu).1
    · exact Finset.biUnion_subset.mpr fun v hv ↦ by
        rw [← closedNeighborFinset_horizModelGraph_eq v]
        exact Finset.subset_biUnion_of_mem _ (Finset.mem_inter.mp hv).1
  have hN_card : NL.card + NR.card ≤ (horizModelGraph.finsetClosedNeighborFinset A).card := by
    rw [← Finset.card_union_of_disjoint
      (disjoint_horizLeftComp_horizRightComp.mono hNL_sub hNR_sub)]
    exact Finset.card_le_card hN_union_sub
  rcases Nat.eq_zero_or_pos AR.card with hAR0 | hAR_pos
  · have hAL9 : 9 ≤ AL.card := by omega
    have hall_left : horizLeftComp ⊆ NL := by
      intro u hu
      by_contra hunot
      have hAL_sdiff : AL ⊆ horizLeftComp \ horizModelClosedNhd u := by
        intro w hw
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun hwu ↦ hunot ?_⟩
        rw [hNL_eq]
        exact Finset.mem_biUnion.mpr ⟨w, hw, mem_horizModelClosedNhd_comm.mp hwu⟩
      have hsdiff_card : (horizLeftComp \ horizModelClosedNhd u).card =
          horizLeftComp.card - (horizModelClosedNhd u).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (horizModelClosedNhd_subset_left hu)]
      have hle1 := Finset.card_le_card hAL_sdiff
      have hle2 := nine_le_card_horizModelClosedNhd_left hu
      rw [hsdiff_card, card_horizLeftComp] at hle1
      omega
    have h17 : 17 ≤ NL.card := card_horizLeftComp ▸ Finset.card_le_card hall_left
    omega
  · by_cases hAR1 : AR.card = 1
    · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hAR1
      have hv_mem : v ∈ AR := hv_eq ▸ Finset.mem_singleton_self v
      have hv_right : v ∈ horizRightComp := (Finset.mem_inter.mp hv_mem).2
      have hNR7 : 7 ≤ NR.card := by
        rw [← card_horizModelClosedNhd_right hv_right, hNR_eq]
        exact Finset.card_le_card (Finset.subset_biUnion_of_mem horizModelClosedNhd hv_mem)
      have hAL8 : 8 ≤ AL.card := by omega
      have hnot_sub : ¬ AL ⊆ horizDegNineLeft := fun hsub ↦ by
        have hc := (Finset.card_le_card hsub).trans_eq card_horizDegNineLeft
        omega
      obtain ⟨u, huAL, hunot⟩ := Finset.not_subset.mp hnot_sub
      have hNL10 : 10 ≤ NL.card := by
        refine (ten_le_card_horizModelClosedNhd_left (Finset.mem_inter.mp huAL).2 hunot).trans ?_
        rw [hNL_eq]
        exact Finset.card_le_card (Finset.subset_biUnion_of_mem horizModelClosedNhd huAL)
      omega
    · have hAR2 : 1 < AR.card := by omega
      obtain ⟨v₁, v₂, hv₁, hv₂, hne⟩ := Finset.one_lt_card_iff.mp hAR2
      have hright_sub : horizRightComp ⊆ NR := by
        refine (horizRightComp_subset_union_of_ne (Finset.mem_inter.mp hv₁).2
          (Finset.mem_inter.mp hv₂).2 hne).trans ?_
        rw [hNR_eq]
        exact Finset.union_subset (Finset.subset_biUnion_of_mem horizModelClosedNhd hv₁)
          (Finset.subset_biUnion_of_mem horizModelClosedNhd hv₂)
      have hNR8 : 8 ≤ NR.card := card_horizRightComp ▸ Finset.card_le_card hright_sub
      obtain ⟨u, huAL⟩ := Finset.card_pos.mp hAL_pos
      have hNL9 : 9 ≤ NL.card := by
        refine (nine_le_card_horizModelClosedNhd_left (Finset.mem_inter.mp huAL).2).trans ?_
        rw [hNL_eq]
        exact Finset.card_le_card (Finset.subset_biUnion_of_mem horizModelClosedNhd huAL)
      omega

/-- Every `9`-element set of vertices in `horizModelGraph` has at least `17` closed neighbors. -/
theorem card_closedNeighbor_horizModelGraph_ge_seventeen (A : Finset HorizRectIdx)
    (hA : A.card = 9) : 17 ≤ (horizModelGraph.finsetClosedNeighborFinset A).card :=
  card_closedNeighbor_horizModelGraph_ge_seventeen_of_le hA.symm.le

/-- Every `9`-element set of horizontal fooling rectangles for `U` has at least `17` closed
neighbors in `horizAdjGraphU`. -/
theorem card_closedNeighbor_horizAdjGraphU_ge_seventeen (A : Finset HorizRectIdx)
    (hA : A.card = 9) : 17 ≤ (horizAdjGraphU.finsetClosedNeighborFinset A).card := by
  rw [horizAdjGraphU_eq_horizModelGraph]
  exact card_closedNeighbor_horizModelGraph_ge_seventeen A hA

/-- Every `9`-element set of horizontal fooling rectangles for `M` has at least `17` closed
neighbors in `horizAdjGraphM`. -/
theorem card_closedNeighbor_horizAdjGraphM_ge_seventeen (A : Finset HorizRectIdx)
    (hA : A.card = 9) : 17 ≤ (horizAdjGraphM.finsetClosedNeighborFinset A).card := by
  rw [horizAdjGraphM_eq_horizModelGraph]
  exact card_closedNeighbor_horizModelGraph_ge_seventeen A hA

/-- Tightness witness 1 for horizontal closed-neighborhood expansion: the `9`-vertex top-left oval
`horizLeftTop` has closed neighborhood of cardinality `17`. -/
theorem card_closedNeighbor_horizLeftTop_eq_seventeen :
    horizLeftTop.card = 9 ∧
      (horizModelGraph.finsetClosedNeighborFinset horizLeftTop).card = 17 := by
  have hcard9 : horizLeftTop.card = 9 := by decide
  refine ⟨hcard9, le_antisymm ?_ (card_closedNeighbor_horizModelGraph_ge_seventeen _ hcard9)⟩
  have hsub : horizModelGraph.finsetClosedNeighborFinset horizLeftTop ⊆ horizLeftComp := by
    rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    exact Finset.biUnion_subset.mpr fun u hu ↦ by
      rw [closedNeighborFinset_horizModelGraph_eq]
      exact horizModelClosedNhd_subset_left (Finset.subset_union_left hu)
  exact (Finset.card_le_card hsub).trans_eq card_horizLeftComp

/-- Tightness witness 2 for horizontal closed-neighborhood expansion: `insert .r1 horizRightComp`
has cardinality `9` and closed neighborhood of cardinality `17`. -/
theorem card_closedNeighbor_insert_r1_horizRightComp_eq_seventeen :
    (insert HorizRectIdx.r1 horizRightComp).card = 9 ∧
      (horizModelGraph.finsetClosedNeighborFinset (insert .r1 horizRightComp)).card = 17 := by
  have hcard9 : (insert HorizRectIdx.r1 horizRightComp).card = 9 := by decide
  refine ⟨hcard9, le_antisymm ?_ (card_closedNeighbor_horizModelGraph_ge_seventeen _ hcard9)⟩
  have hsub : horizModelGraph.finsetClosedNeighborFinset (insert .r1 horizRightComp) ⊆
      horizModelClosedNhd .r1 ∪ horizRightComp := by
    rw [SimpleGraph.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    refine Finset.biUnion_subset.mpr fun u hu ↦ ?_
    rw [closedNeighborFinset_horizModelGraph_eq]
    rcases Finset.mem_insert.mp hu with rfl | hur
    · exact Finset.subset_union_left
    · exact (horizModelClosedNhd_subset_right hur).trans Finset.subset_union_right
  have hr1 : (horizModelClosedNhd .r1).card = 9 := by decide
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (by rw [hr1, card_horizRightComp]))

/-! ### 6. Horizontal Partition Cross-Fooling Corollary -/

private lemma exists_crossFooling_of_horiz_cover {α β : Type*} {f : α × β → Fin 16}
    {aliceSet : HorizRectIdx → Set α} {bobSet : HorizRectIdx → Set β}
    (halice : ∀ k, (aliceSet k).Nonempty) (hbob : ∀ k, (bobSet k).Nonempty)
    (hcross : ∀ {k₁ k₂ : HorizRectIdx}, k₁ ≠ k₂ → ∀ {u v : α × β},
      u ∈ aliceSet k₁ ×ˢ bobSet k₁ → v ∈ aliceSet k₂ ×ˢ bobSet k₂ →
      ¬ (f u = f v ∧ f (u.1, v.2) = f u ∧ f (v.1, u.2) = f u))
    (hadj : ∀ {v u : HorizRectIdx},
      horizModelGraph.Adj v u → (aliceSet v ∩ aliceSet u).Nonempty)
    (A₀ A₁ : Set α) (hU : A₀ ∪ A₁ = Set.univ) :
    (∃ F : Finset (α × β), (F : Set (α × β)) ⊆ A₀ ×ˢ Set.univ ∧
      IsCrossFoolingSet f (F : Set (α × β)) ∧ 2 ^ 4 < F.card) ∨
    (∃ F : Finset (α × β), (F : Set (α × β)) ⊆ A₁ ×ˢ Set.univ ∧
      IsCrossFoolingSet f (F : Set (α × β)) ∧ 2 ^ 4 < F.card) := by
  classical
  have hbuild : ∀ (A : Set α) (S : Finset HorizRectIdx),
      (∀ k ∈ S, (aliceSet k ∩ A).Nonempty) → 17 ≤ S.card →
      ∃ F : Finset (α × β), (F : Set (α × β)) ⊆ A ×ˢ Set.univ ∧
        IsCrossFoolingSet f (F : Set (α × β)) ∧ 2 ^ 4 < F.card := by
    intro A S hSA hS17
    let xChoice : HorizRectIdx → α := fun k ↦
      if hk : k ∈ S then (hSA k hk).some else (halice k).some
    let g : HorizRectIdx → α × β := fun k ↦ (xChoice k, (hbob k).some)
    have hg_rect : ∀ k ∈ S, g k ∈ aliceSet k ×ˢ bobSet k := by
      intro k hk
      refine ⟨?_, (hbob k).some_mem⟩
      simp only [g, xChoice, hk, ↓reduceDIte]
      exact (hSA k hk).some_mem.1
    have hg_A : ∀ k ∈ S, (g k).1 ∈ A := by
      intro k hk
      simp only [g, xChoice, hk, ↓reduceDIte]
      exact (hSA k hk).some_mem.2
    have hinj : Set.InjOn g (S : Set HorizRectIdx) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      by_contra hne
      exact hcross hne (hg_rect k₁ hk₁) (heq ▸ hg_rect k₂ hk₂) ⟨rfl, rfl, rfl⟩
    refine ⟨S.image g, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨k, hk, rfl⟩
      exact ⟨hg_A k hk, trivial⟩
    · intro p₁ p₂ hp₁ hp₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨k₂, hk₂, rfl⟩
      exact hcross (fun hk ↦ hne (congrArg g hk)) (hg_rect k₁ hk₁) (hg_rect k₂ hk₂)
    · rw [Finset.card_image_of_injOn hinj]
      omega
  let R₀ : Finset HorizRectIdx := Finset.univ.filter fun k ↦ (aliceSet k ∩ A₀).Nonempty
  by_cases hR₀ : 17 ≤ R₀.card
  · exact Or.inl (hbuild A₀ R₀ (fun k hk ↦ (Finset.mem_filter.mp hk).2) hR₀)
  · right
    let R₁ := Finset.univ \ R₀
    have hR₁_card : 9 ≤ R₁.card := by
      have hsdiff : R₁.card = (Finset.univ : Finset HorizRectIdx).card - R₀.card := by
        dsimp only [R₁]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ R₀)]
      rw [Finset.card_univ, card_horizRectIdx] at hsdiff
      omega
    have hsub_A₁ : ∀ k ∈ R₁, aliceSet k ⊆ A₁ := by
      intro k hk x hx
      have hnot : ¬ (aliceSet k ∩ A₀).Nonempty :=
        fun hne ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      have hx_univ : x ∈ A₀ ∪ A₁ := hU.symm ▸ Set.mem_univ x
      exact hx_univ.resolve_left fun hx₀ ↦ hnot ⟨x, hx, hx₀⟩
    let N₁ := horizModelGraph.finsetClosedNeighborFinset R₁
    have hN₁_card : 17 ≤ N₁.card :=
      card_closedNeighbor_horizModelGraph_ge_seventeen_of_le hR₁_card
    have hN₁_meet : ∀ u ∈ N₁, (aliceSet u ∩ A₁).Nonempty := by
      intro u hu
      rcases (horizModelGraph.mem_finsetClosedNeighborFinset R₁ u).mp hu with
          huR₁ | ⟨v, hvR₁, hadj_vu⟩
      · obtain ⟨x, hx⟩ := halice u
        exact ⟨x, hx, hsub_A₁ u huR₁ hx⟩
      · obtain ⟨x, hxv, hxu⟩ := hadj hadj_vu
        exact ⟨x, hxu, hsub_A₁ v hvR₁ hxv⟩
    exact hbuild A₁ N₁ hN₁_meet hN₁_card

/-- For any cover `A₀ ∪ A₁ = Set.univ` of `MaliciousAlice`, one of `A₀ ×ˢ Set.univ` or
`A₁ ×ˢ Set.univ` contains a finite cross-fooling set of cardinality `> 2 ^ 4` for `maliciousU`. -/
theorem horizontal_cover_crossFooling_maliciousU (A₀ A₁ : Set MaliciousAlice)
    (hU : A₀ ∪ A₁ = Set.univ) :
    (∃ F : Finset (MaliciousAlice × MaliciousBob),
      (F : Set (MaliciousAlice × MaliciousBob)) ⊆ A₀ ×ˢ Set.univ ∧
      IsCrossFoolingSet maliciousU (F : Set (MaliciousAlice × MaliciousBob)) ∧ 2 ^ 4 < F.card) ∨
    (∃ F : Finset (MaliciousAlice × MaliciousBob),
      (F : Set (MaliciousAlice × MaliciousBob)) ⊆ A₁ ×ˢ Set.univ ∧
      IsCrossFoolingSet maliciousU (F : Set (MaliciousAlice × MaliciousBob)) ∧ 2 ^ 4 < F.card) :=
  exists_crossFooling_of_horiz_cover horizAliceSetU_nonempty horizBobSetU_nonempty
    not_mono_cross_of_mem_horizRectU
    (fun h ↦ ((horizModelGraph_le_horizAdjGraphM.trans horizAdjGraphM_le_horizAdjGraphU) h).2)
    A₀ A₁ hU

/-- For any cover `A₀ ∪ A₁ = Set.univ` of `Fin 29`, one of `A₀ ×ˢ Set.univ` or `A₁ ×ˢ Set.univ`
contains a finite cross-fooling set of cardinality `> 2 ^ 4` for `maliciousM`. -/
theorem horizontal_cover_crossFooling_maliciousM (A₀ A₁ : Set (Fin 29))
    (hU : A₀ ∪ A₁ = Set.univ) :
    (∃ F : Finset (Fin 29 × Fin 15),
      (F : Set (Fin 29 × Fin 15)) ⊆ A₀ ×ˢ Set.univ ∧
      IsCrossFoolingSet maliciousM (F : Set (Fin 29 × Fin 15)) ∧ 2 ^ 4 < F.card) ∨
    (∃ F : Finset (Fin 29 × Fin 15),
      (F : Set (Fin 29 × Fin 15)) ⊆ A₁ ×ˢ Set.univ ∧
      IsCrossFoolingSet maliciousM (F : Set (Fin 29 × Fin 15)) ∧ 2 ^ 4 < F.card) :=
  exists_crossFooling_of_horiz_cover horizAliceSetM_nonempty horizBobSetM_nonempty
    not_mono_cross_of_mem_horizRectM (fun h ↦ (horizModelGraph_le_horizAdjGraphM h).2)
    A₀ A₁ hU

/-- Horizontal-partition cross-fooling bound for `maliciousU`: every disjoint partition
`A₀ ∪ A₁ = Set.univ` of Alice's `144` inputs places a cross-fooling finset of size `> 2 ^ 4` in
`A₀ ×ˢ Set.univ` or `A₁ ×ˢ Set.univ`. -/
theorem horizontal_partition_crossFooling_maliciousU :
    ∀ A₀ A₁ : Set MaliciousAlice, A₀ ∪ A₁ = Set.univ → Disjoint A₀ A₁ →
      (∃ F : Finset (MaliciousAlice × MaliciousBob),
        (F : Set (MaliciousAlice × MaliciousBob)) ⊆ A₀ ×ˢ Set.univ ∧
        IsCrossFoolingSet maliciousU (F : Set (MaliciousAlice × MaliciousBob)) ∧
        2 ^ 4 < F.card) ∨
      (∃ F : Finset (MaliciousAlice × MaliciousBob),
        (F : Set (MaliciousAlice × MaliciousBob)) ⊆ A₁ ×ˢ Set.univ ∧
        IsCrossFoolingSet maliciousU (F : Set (MaliciousAlice × MaliciousBob)) ∧
        2 ^ 4 < F.card) :=
  fun A₀ A₁ hU _ ↦ horizontal_cover_crossFooling_maliciousU A₀ A₁ hU

/-- Horizontal-partition cross-fooling bound for `maliciousM`: every disjoint partition
`A₀ ∪ A₁ = Set.univ` of Alice's `29` rows places a cross-fooling finset of size `> 2 ^ 4` in
`A₀ ×ˢ Set.univ` or `A₁ ×ˢ Set.univ`. -/
theorem horizontal_partition_crossFooling_maliciousM :
    ∀ A₀ A₁ : Set (Fin 29), A₀ ∪ A₁ = Set.univ → Disjoint A₀ A₁ →
      (∃ F : Finset (Fin 29 × Fin 15),
        (F : Set (Fin 29 × Fin 15)) ⊆ A₀ ×ˢ Set.univ ∧
        IsCrossFoolingSet maliciousM (F : Set (Fin 29 × Fin 15)) ∧ 2 ^ 4 < F.card) ∨
      (∃ F : Finset (Fin 29 × Fin 15),
        (F : Set (Fin 29 × Fin 15)) ⊆ A₁ ×ˢ Set.univ ∧
        IsCrossFoolingSet maliciousM (F : Set (Fin 29 × Fin 15)) ∧ 2 ^ 4 < F.card) :=
  fun A₀ A₁ hU _ ↦ horizontal_cover_crossFooling_maliciousM A₀ A₁ hU

end Papers.arxiv_2405_16881
