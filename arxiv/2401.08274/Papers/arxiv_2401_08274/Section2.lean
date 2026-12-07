module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hetman, "Steiner systems
   S(2,6,121/126), S(2,7,169) based on difference families", arXiv:2401.08274,
   https://arxiv.org/abs/2401.08274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.ProjectiveSteiner
public import PaperLib.Combinatorics.DifferenceFamily.Defs
public import PaperLib.Combinatorics.DifferenceFamily.Development
public import PaperLib.Combinatorics.DifferenceFamily.Mirroring
public import Papers.arxiv_2401_08274.Defs

/-!
# Difference Family Development, Mirroring Symmetry, Small Examples, and Section 2 Notes

Formalization of Sections 1 and 2 of Ivan Hetman, *"Steiner systems S(2,6,121/126), S(2,7,169)
based on difference families"* (`arXiv:2401.08274`, source dated 2025-04-09):

1. **BIBD development of difference families and short-orbit relative difference families**:
   general `(v, k, l)`-difference family development (`diffFamily_produces_bibd`),
   short-orbit `(v, k, k, 1)`-relative difference family development
   (`shortOrbit_diffFamily_produces_bibd`), and mirroring invariance/reduction to
   `2 ^ (v / (k * (k - 1)) - 1)` reduced masks (`mirroring_preserves_and_reduces`).
2. **Configuration / Steiner triple design isomorphism bridge**:
   `steinerTripleIsoOfConfigurationIso` and `configurationIsoOfSteinerTripleIso`.
3. **Section 2 formula discrepancies, counterexamples, and repairs**:
   - Short-orbit subgroup formula discrepancy (`main.tex` line 28): counterexamples
     `hetman15WrongShortBlock_card_ne` and `ex2WrongShortBlock_card_ne`, and the repaired
     subgroup theorem `zmodOrderSubgroup_shortOrbit_repair`.
   - Block mirroring formula discrepancy (`main.tex` line 32): collision counterexample
     `hetman15LiteralBadBlock_disproof`, and repaired reflection theorems
     `hetman15_mirrorBlock_eq` and `hetman15_corrected_mirror_preserves`.
4. **Worked `v = 15, k = 3` and `v = 13, k = 3` examples (`main.tex` line 32)**:
   - `(15, 3, 3, 1)`-relative difference families, `35`-block `STS(15)` developments, simultaneous
     mirroring equivalence, triple-difference non-equivalence
     (`hetman15_reducedMirrors_not_multiplierEquiv`), Pasch vs anti-Pasch separation
     (`not_isAntiPasch_hetman15_reducedMirrors_zero`,
     `isAntiPasch_hetman15_reducedMirrors_one`), and non-isomorphism of the two reduced
     mirrorings (`hetman15_reducedMirrors_not_steinerIso`,
     `hetman15_reducedMirrors_not_configIso`).
   - `(13, 3, 1)`-difference families, `26`-block `STS(13)` developments, and mirroring
     isomorphism via multiplier `2 : (ZMod 13)ˣ` (`hetman13_mirroring_multiplierEquiv`,
     `hetman13_mirroring_configIso`).

## Main declarations

- **General development and mirroring theorems**:
  `diffFamily_produces_bibd`, `shortOrbit_diffFamily_produces_bibd`,
  `mirroring_preserves_and_reduces`, `steinerTripleIsoOfConfigurationIso`,
  `configurationIsoOfSteinerTripleIso`.
- **Section 2 discrepancy #1 (short-orbit subgroup formula)**:
  `hetman15WrongShortBlock_card_ne`, `ex2WrongShortBlock_card_ne`,
  `zmodOrderSubgroup_shortOrbit_repair`.
- **Section 2 discrepancy #2 (block mirroring formula)**:
  `hetman15LiteralBadBlock_disproof`, `hetman15_mirrorBlock_eq`,
  `hetman15_corrected_mirror_preserves`.
- **Worked `v = 15, k = 3` relative difference families and Steiner triple systems**:
  `hetman15_isRelativeDifferenceFamily`, `hetman15_develops_steiner`,
  `hetman15_simultaneous_mirror_equiv`, `hetman15_reducedMirrors_not_multiplierEquiv`,
  `not_isAntiPasch_hetman15_reducedMirrors_zero`,
  `isAntiPasch_hetman15_reducedMirrors_one`,
  `hetman15_reducedMirrors_not_steinerIso`, `hetman15_reducedMirrors_not_configIso`.
- **Worked `v = 13, k = 3` difference families and mirroring isomorphism**:
  `hetman13_isDifferenceFamily`, `hetman13_develops_steiner`,
  `hetman13_mirroring_multiplierEquiv`, `hetman13_mirroring_configIso`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.08274`, source dated
2025-04-09):

- Section 1 ("Introduction", `main.tex` line 26):
  - "Every difference family produces balanced incomplete block design `BIBD(v,k,\lambda)`":
    `diffFamily_produces_bibd`, `shortOrbit_diffFamily_produces_bibd`.
- Section 2 ("Algorithm description", `main.tex` lines 28–32):
  - Mirroring symmetry and `2 ^ (v / (k * (k - 1)) - 1)` reduced count (`main.tex` line 32):
    `mirroring_preserves_and_reduces`.
  - Worked `v = 15, k = 3` construction, simultaneous mirroring equivalence, and non-isomorphism
    of the 2 reduced mirrorings (`main.tex` line 32): `hetman15_isRelativeDifferenceFamily`,
    `hetman15_develops_steiner`, `hetman15_simultaneous_mirror_equiv`,
    `hetman15_reducedMirrors_not_multiplierEquiv`,
    `not_isAntiPasch_hetman15_reducedMirrors_zero`,
    `isAntiPasch_hetman15_reducedMirrors_one`,
    `hetman15_reducedMirrors_not_steinerIso`, `hetman15_reducedMirrors_not_configIso`.
  - Worked `v = 13, k = 3` construction and mirroring isomorphism (`main.tex` line 32):
    `hetman13_isDifferenceFamily`, `hetman13_develops_steiner`,
    `hetman13_mirroring_multiplierEquiv`, `hetman13_mirroring_configIso`.

## Formalization Notes

Two formula discrepancies in Section 2 (`main.tex`, source dated
2025-04-09) are formalized with concrete counterexamples and repaired theorems:

1. **Short-orbit subgroup formula (`main.tex` line 28)**: the prose formula
   `(0, k, 2k, ..., v - k)` gives a subset of cardinality `v / k` rather than `k` whenever
   `v ≠ k^2` (`hetman15WrongShortBlock_card_ne` for `v = 15, k = 3`,
   `ex2WrongShortBlock_card_ne` for `v = 126, k = 6`). The intended subgroup of order `k`
   is `ZMod.zmodOrderSubgroup v k` with block `ZMod.zmodOrderFinset v k`
   (`zmodOrderSubgroup_shortOrbit_repair`).
2. **Block mirroring formula (`main.tex` line 32)**: the literal formula `bᵢ ↦ b₁ + (v - bᵢ)`
   at `b₁ = 0, v = 15` maps `(0, 7, 9)` to `{0, 7, 6}`, which collides with `{0, 11, 12}` on
   difference `1 : ZMod 15` (`hetman15LiteralBadBlock_disproof`). The intended involution
   `bᵢ ↦ (b₂ + v - bᵢ) mod v` (`Finset.mirrorBlock b₂`) recovers `{0, 7, 13}` and `{0, 11, 14}`
   (`hetman15_mirrorBlock_eq`) and preserves relative difference families
   (`hetman15_corrected_mirror_preserves`).
-/

public section

namespace Papers.arxiv_2401_08274

section Section1And2General

open Finset

/-- Every `(v, k, l)`-difference family `F : ι → Finset G` develops into a `(k, l)`-block design
`(G, Finset.DevelopedBlock F)` of cardinality `Fintype.card ι * v`. Moreover, when `l = 1` and
`2 ≤ k`, its set-family development `Finset.differenceFamilyDevelopment F` is a `(v, k, 1)`-BIBD
and a `Configuration.IsSteinerTwoDesign` with `Fintype.card ι * v` blocks (and satisfies `k < v`
when `ι` is nonempty). -/
theorem diffFamily_produces_bibd {G ι : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [Fintype ι] {v k l : ℕ} {F : ι → Finset G} (hF : IsDifferenceFamily v k l F) :
    Configuration.IsBlockDesign G (DevelopedBlock F) k l ∧
      Fintype.card (DevelopedBlock F) = Fintype.card ι * v ∧
      (l = 1 → 2 ≤ k →
        (differenceFamilyDevelopment F).IsBIBD v k 1 ∧
          Configuration.IsSteinerTwoDesign G (differenceFamilyDevelopment F) k ∧
          #(differenceFamilyDevelopment F) = Fintype.card ι * v ∧
          (Nonempty ι → k < v)) := by
  refine ⟨hF.isBlockDesign_developedBlock, ?_, ?_⟩
  · rw [card_developedBlock, hF.card_addGroup]
  · rintro rfl hk
    exact ⟨hF.isBIBD_differenceFamilyDevelopment hk,
      hF.isSteinerTwoDesign_differenceFamilyDevelopment hk,
      hF.card_differenceFamilyDevelopment hk,
      fun _ ↦ hF.lt_group_card hk⟩

/-- Every `(v, k, k, 1)`-relative difference family `F : ι → Finset G` relative to
`H : AddSubgroup G` with `2 ≤ k` develops via `Finset.subgroupDiffFamilyDevelopment H F` into a
`(v, k, 1)`-BIBD and `Configuration.IsSteinerTwoDesign` with `Fintype.card ι * v + v / k` blocks
(and satisfies `k < v` when `ι` is nonempty). -/
theorem shortOrbit_diffFamily_produces_bibd {G ι : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [Fintype ι] {v k : ℕ} {H : AddSubgroup G} {F : ι → Finset G}
    (hF : IsRelativeDifferenceFamily v k k 1 H F) (hk : 2 ≤ k) :
    (subgroupDiffFamilyDevelopment H F).IsBIBD v k 1 ∧
      Configuration.IsSteinerTwoDesign G (subgroupDiffFamilyDevelopment H F) k ∧
      #(subgroupDiffFamilyDevelopment H F) = Fintype.card ι * v + v / k ∧
      (Nonempty ι → k < v) := by
  refine ⟨hF.isBIBD_subgroupDiffFamilyDevelopment hk,
    hF.isSteinerTwoDesign_subgroupDiffFamilyDevelopment hk,
    hF.card_subgroupDiffFamilyDevelopment hk, fun _ ↦ ?_⟩
  have hcnt := hF.counting_eq
  have hmul : 2 ≤ Fintype.card ι * (k * (k - 1)) := by
    have hk1 : 1 ≤ k - 1 := by omega
    calc
      2 = 1 * (2 * 1) := rfl
      _ ≤ Fintype.card ι * (k * (k - 1)) :=
        Nat.mul_le_mul Fintype.card_pos (Nat.mul_le_mul hk hk1)
  omega

/-- Selective mirroring via `Finset.mirrorFamily` preserves difference families and relative
difference families, equates complementary masks `s` and `fun i ↦ !s i` up to multiplier
equivalence (and induced `Configuration.Iso`), reduces every mask to one fixing index `0` to
`false`, and yields `2 ^ (v / (k * (k - 1)) - 1)` reduced masks whenever `3 ≤ k` and `0 < t`. -/
theorem mirroring_preserves_and_reduces {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v k t : ℕ} (hk : 3 ≤ k) (ht : 0 < t)
    (c : Fin t → G) (s : Fin t → Bool) (F : Fin t → Finset G) :
    (IsDifferenceFamily v k 1 (mirrorFamily c s F) ↔ IsDifferenceFamily v k 1 F) ∧
      (∀ {H : AddSubgroup G},
        IsRelativeDifferenceFamily v k k 1 H (mirrorFamily c s F) ↔
          IsRelativeDifferenceFamily v k k 1 H F) ∧
      AreMultiplierEquiv (mirrorFamily c s F) (mirrorFamily c (fun i ↦ !s i) F) ∧
      Nonempty (Configuration.Iso G (differenceFamilyDevelopment (mirrorFamily c s F)) G
        (differenceFamilyDevelopment (mirrorFamily c (fun i ↦ !s i) F))) ∧
      (∃ s' : Fin t → Bool, s' ⟨0, ht⟩ = false ∧
        AreMultiplierEquiv (mirrorFamily c s F) (mirrorFamily c s' F)) ∧
      ((IsDifferenceFamily v k 1 F ∨
          ∃ H : AddSubgroup G, IsRelativeDifferenceFamily v k k 1 H F) →
        Fintype.card {m : Fin t → Bool // m ⟨0, ht⟩ = false} = 2 ^ (v / (k * (k - 1)) - 1)) := by
  refine ⟨isDifferenceFamily_mirrorFamily_iff c s F,
    fun {_} ↦ isRelativeDifferenceFamily_mirrorFamily_iff c s F,
    areMultiplierEquiv_mirrorFamily_not c s F,
    nonempty_iso_differenceFamilyDevelopment_mirrorFamily_not c s F,
    exists_areMultiplierEquiv_mirrorFamily_false_at c s F ⟨0, ht⟩, ?_⟩
  intro hfam
  have ht_eq : v / (k * (k - 1)) = t := by
    rcases hfam with hDF | ⟨H, hRDF⟩
    · simpa only [Fintype.card_fin] using hDF.div_mul_pred_eq_card (by omega)
    · simpa only [Fintype.card_fin] using hRDF.div_mul_pred_eq_card hk
  rw [ht_eq]
  exact card_reducedMirrorMasks_of_one_le ht

end Section1And2General

section DesignIsoBridge

/-- Every incidence isomorphism `Configuration.Iso X B₁ Y B₂` between finite block families
`B₁ : Finset (Finset X)` and `B₂ : Finset (Finset Y)` induces a `SteinerTriple.Iso B₁ B₂`. -/
@[expose]
def steinerTripleIsoOfConfigurationIso {X Y : Type*} {B₁ : Finset (Finset X)}
    {B₂ : Finset (Finset Y)} (e : Configuration.Iso X B₁ Y B₂) :
    SteinerTriple.Iso B₁ B₂ where
  toEquiv := e.pointEquiv
  map_mem_iff {B} := by
    constructor
    · intro hB'
      let α : B₁ := e.lineEquiv.symm ⟨B.map e.pointEquiv.toEmbedding, hB'⟩
      have hEq : α.1 = B := by
        ext x
        rw [← Finset.mem_blockSubtype_iff, ← e.mem_iff, Equiv.apply_symm_apply]
        change e.pointEquiv x ∈ B.map e.pointEquiv.toEmbedding ↔ x ∈ B
        rw [Finset.mem_map]
        exact ⟨fun ⟨a, ha, hae⟩ ↦ (e.pointEquiv.injective hae) ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
      exact hEq ▸ α.2
    · intro hB
      let γ : B₂ := e.lineEquiv ⟨B, hB⟩
      have hEq : B.map e.pointEquiv.toEmbedding = γ.1 := by
        ext y
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact e.mem_iff.mpr hx
        · intro hy
          refine ⟨e.pointEquiv.symm y, ?_, e.pointEquiv.apply_symm_apply y⟩
          have hmem : e.pointEquiv (e.pointEquiv.symm y) ∈ γ := by
            rw [Finset.mem_blockSubtype_iff, Equiv.apply_symm_apply]
            exact hy
          exact e.mem_iff.mp hmem
      exact hEq ▸ γ.2

/-- The underlying point bijection of `steinerTripleIsoOfConfigurationIso e` is
`e.pointEquiv`. -/
@[simp, grind =]
lemma steinerTripleIsoOfConfigurationIso_toEquiv {X Y : Type*} {B₁ : Finset (Finset X)}
    {B₂ : Finset (Finset Y)} (e : Configuration.Iso X B₁ Y B₂) :
    (steinerTripleIsoOfConfigurationIso e).toEquiv = e.pointEquiv := rfl

/-- Every `SteinerTriple.Iso B₁ B₂` induces an incidence isomorphism
`Configuration.Iso X B₁ Y B₂`. -/
@[expose]
def configurationIsoOfSteinerTripleIso {X Y : Type*} {B₁ : Finset (Finset X)}
    {B₂ : Finset (Finset Y)} (f : SteinerTriple.Iso B₁ B₂) :
    Configuration.Iso X B₁ Y B₂ where
  pointEquiv := f.toEquiv
  lineEquiv := f.blocksEquiv
  mem_iff' {p B} := by
    change f.toEquiv p ∈ (B.1.map f.toEquiv.toEmbedding) ↔ p ∈ B.1
    rw [Finset.mem_map]
    exact ⟨fun ⟨x, hx, hxp⟩ ↦ (f.toEquiv.injective hxp) ▸ hx, fun hp ↦ ⟨p, hp, rfl⟩⟩

/-- The underlying point bijection of `configurationIsoOfSteinerTripleIso f` is `f.toEquiv`. -/
@[simp, grind =]
lemma configurationIsoOfSteinerTripleIso_pointEquiv {X Y : Type*} {B₁ : Finset (Finset X)}
    {B₂ : Finset (Finset Y)} (f : SteinerTriple.Iso B₁ B₂) :
    (configurationIsoOfSteinerTripleIso f).pointEquiv = f.toEquiv := rfl

/-- The underlying block bijection of `configurationIsoOfSteinerTripleIso f` is `f.blocksEquiv`. -/
@[simp, grind =]
lemma configurationIsoOfSteinerTripleIso_lineEquiv {X Y : Type*} {B₁ : Finset (Finset X)}
    {B₂ : Finset (Finset Y)} (f : SteinerTriple.Iso B₁ B₂) :
    (configurationIsoOfSteinerTripleIso f).lineEquiv = f.blocksEquiv := rfl

end DesignIsoBridge

section Section2Concrete

open ZMod
open scoped Finset

section Discrepancy1ShortOrbit

/-- **Formula discrepancy #1 witness (`v = 15, k = 3`, `main.tex` line 28)**: the literal subset
`hetman15WrongShortBlock = {0, 3, 6, 9, 12}` from `(0, k, 2k, ..., v - k)` has cardinality `5 ≠ 3`,
is not a coset of `zmodOrderSubgroup 15 3`, and produces nonzero multiplicity on `3 : ZMod 15`,
whereas `hetman15ShortBlock = {0, 5, 10}` has cardinality `3` and lies in
`Finset.subgroupBlockCosets (zmodOrderSubgroup 15 3)`. -/
theorem hetman15WrongShortBlock_card_ne :
    #hetman15WrongShortBlock = 5 ∧
      #hetman15WrongShortBlock ≠ 3 ∧
      hetman15WrongShortBlock ∉ Finset.subgroupBlockCosets (zmodOrderSubgroup 15 3) ∧
      Finset.addDiffCount hetman15WrongShortBlock hetman15WrongShortBlock 3 ≠ 0 ∧
      hetman15ShortBlock = {0, 5, 10} ∧
      #hetman15ShortBlock = 3 ∧
      hetman15ShortBlock ∈ Finset.subgroupBlockCosets (zmodOrderSubgroup 15 3) ∧
      hetman15ShortBlock ∈
        Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3) hetman15Blocks := by
  have hcoset : hetman15ShortBlock ∈ Finset.subgroupBlockCosets (zmodOrderSubgroup 15 3) := by
    refine Finset.mem_subgroupBlockCosets_iff.mpr ⟨0, ?_⟩
    rw [subgroupCosetFinset_zmodOrderSubgroup (by decide) (by decide), hetman15ShortBlock_def]
    ext x; simp
  refine ⟨card_hetman15WrongShortBlock, ?_, ?_, ?_, hetman15ShortBlock_eq,
    card_hetman15ShortBlock, hcoset,
    Finset.mem_subgroupDiffFamilyDevelopment_iff.mpr (Or.inr hcoset)⟩
  · rw [card_hetman15WrongShortBlock]; decide
  · intro hmem
    rcases Finset.mem_subgroupBlockCosets_iff.mp hmem with ⟨g, hg⟩
    have hcard := congrArg Finset.card hg
    rw [Finset.card_subgroupCosetFinset, card_zmodOrderSubgroup (by decide) (by decide) (by decide),
      card_hetman15WrongShortBlock] at hcard
    omega
  · have hpos : 0 < Finset.addDiffCount hetman15WrongShortBlock hetman15WrongShortBlock 3 :=
      Finset.addDiffCount_pos_of_mem
        (by rw [hetman15WrongShortBlock_def]; decide : (3 : ZMod 15) ∈ hetman15WrongShortBlock)
        (by rw [hetman15WrongShortBlock_def]; decide : (0 : ZMod 15) ∈ hetman15WrongShortBlock)
        (by simp)
    omega

/-- **Formula discrepancy #1 witness (`v = 126, k = 6`, `main.tex` line 28)**: the literal subset
`ex2WrongShortBlock = {0, 6, 12, ..., 120}` from `(0, k, 2k, ..., v - k)` has cardinality `21 ≠ 6`
and is not a coset of `zmodOrderSubgroup 126 6`, whereas
`ex2ShortBlock = {0, 21, 42, 63, 84, 105}` has cardinality `6` and lies in
`Finset.subgroupBlockCosets (zmodOrderSubgroup 126 6)`. -/
theorem ex2WrongShortBlock_card_ne :
    #ex2WrongShortBlock = 21 ∧
      #ex2WrongShortBlock ≠ 6 ∧
      ex2WrongShortBlock ∉ Finset.subgroupBlockCosets (zmodOrderSubgroup 126 6) ∧
      ex2ShortBlock = {0, 21, 42, 63, 84, 105} ∧
      #ex2ShortBlock = 6 ∧
      ex2ShortBlock ∈ Finset.subgroupBlockCosets (zmodOrderSubgroup 126 6) := by
  refine ⟨card_ex2WrongShortBlock, ?_, ?_, ex2ShortBlock_eq, card_ex2ShortBlock, ?_⟩
  · rw [card_ex2WrongShortBlock]; decide
  · intro hmem
    rcases Finset.mem_subgroupBlockCosets_iff.mp hmem with ⟨g, hg⟩
    have hcard := congrArg Finset.card hg
    rw [Finset.card_subgroupCosetFinset, card_zmodOrderSubgroup (by decide) (by decide) (by decide),
      card_ex2WrongShortBlock] at hcard
    omega
  · refine Finset.mem_subgroupBlockCosets_iff.mpr ⟨0, ?_⟩
    rw [subgroupCosetFinset_zmodOrderSubgroup (by decide) (by decide), ex2ShortBlock_def]
    ext x; simp

/-- **Repaired short-orbit subgroup theorem (`main.tex` line 28)**: when `0 < v`, `0 < k`, and
`k ∣ v`, the cyclic short-orbit block `ZMod.zmodOrderFinset v k = {0, v/k, ..., v - v/k}` has
cardinality `k` and coincides elementwise with the order-`k` subgroup `ZMod.zmodOrderSubgroup v k`.
-/
theorem zmodOrderSubgroup_shortOrbit_repair {v k : ℕ} (hv : 0 < v) (hk0 : 0 < k) (hk : k ∣ v) :
    #(zmodOrderFinset v k) = k ∧
      ∀ x : ZMod v, x ∈ zmodOrderFinset v k ↔ x ∈ zmodOrderSubgroup v k :=
  ⟨card_zmodOrderFinset hv hk0 hk, fun _ ↦ mem_zmodOrderFinset_iff hv hk0 hk⟩

end Discrepancy1ShortOrbit

section Discrepancy2AndHetman15

private lemma hetman15Blocks_eq_vec :
    hetman15Blocks = ![({0, 7, 9} : Finset (ZMod 15)), {0, 11, 12}] := by
  funext i; fin_cases i
  · exact hetman15Blocks_zero
  · exact hetman15Blocks_one

/-- **Formula discrepancy #2 disproof (`main.tex` line 32)**: applying the literal formula
`bᵢ ↦ b₁ + (v - bᵢ)` (`b₁ = 0, v = 15`) to `(0, 7, 9)` produces
`hetman15LiteralBadBlock = {0, 7, 6} ≠ {0, 7, 13}`, and pairing it with `{0, 11, 12}` fails to
form a `(15, 3, 3, 1)`-relative difference family due to a difference collision at `1 : ZMod 15`
(multiplicity `2`). -/
theorem hetman15LiteralBadBlock_disproof :
    hetman15LiteralBadBlock ≠ {0, 7, 13} ∧
      (1 : ZMod 15) ∉ zmodOrderSubgroup 15 3 ∧
      (∑ i : Fin 2,
        Finset.addDiffCount (![hetman15LiteralBadBlock, {0, 11, 12}] i)
          (![hetman15LiteralBadBlock, {0, 11, 12}] i) 1) = 2 ∧
      ¬ Finset.IsRelativeDifferenceFamily 15 3 3 1 (zmodOrderSubgroup 15 3)
          ![hetman15LiteralBadBlock, {0, 11, 12}] := by
  refine ⟨by rw [hetman15LiteralBadBlock_def]; decide, ?_, ?_, ?_⟩
  · rw [mem_zmodOrderSubgroup_iff (by decide) (by decide) (by decide)]; decide
  · rw [hetman15LiteralBadBlock_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide
  · rw [hetman15LiteralBadBlock_def]; exact Finset.not_isRelativeDifferenceFamily_zmod_fifteen

/-- **Repaired block mirroring evaluation (`main.tex` line 32)**: reflecting about `b₂` via
`Finset.mirrorBlock b₂` maps `{0, 7, 9}` to `{0, 7, 13}` and `{0, 11, 12}` to `{0, 11, 14}` in
`ZMod 15`. -/
theorem hetman15_mirrorBlock_eq :
    Finset.mirrorBlock (7 : ZMod 15) {0, 7, 9} = {0, 7, 13} ∧
      Finset.mirrorBlock (11 : ZMod 15) {0, 11, 12} = {0, 11, 14} :=
  ⟨by decide, by decide⟩

/-- The `(15, 3, 3, 1)`-relative difference family property holds for `hetman15Blocks`, its
simultaneous mirror `hetman15MirroredBlocks`, and both reduced mirrorings
`hetman15ReducedMirrors m` (`m : Fin 2`) relative to `zmodOrderSubgroup 15 3` (`main.tex`
line 32). -/
theorem hetman15_isRelativeDifferenceFamily :
    Finset.IsRelativeDifferenceFamily 15 3 3 1 (zmodOrderSubgroup 15 3) hetman15Blocks ∧
      Finset.IsRelativeDifferenceFamily 15 3 3 1 (zmodOrderSubgroup 15 3) hetman15MirroredBlocks ∧
      ∀ m : Fin 2,
        Finset.IsRelativeDifferenceFamily 15 3 3 1 (zmodOrderSubgroup 15 3)
          (hetman15ReducedMirrors m) := by
  have hbase :
      Finset.IsRelativeDifferenceFamily 15 3 3 1 (zmodOrderSubgroup 15 3) hetman15Blocks := by
    rw [hetman15Blocks_eq_vec]; exact Finset.isRelativeDifferenceFamily_zmod_fifteen
  have h0 : ∀ B ∈ hetman15Lists, B.head? = some 0 ∧ 2 ≤ B.length := by
    rw [hetman15Lists_def]; decide
  have hlt : ∀ B ∈ hetman15Lists, ∀ x ∈ B, x < 15 := by rw [hetman15Lists_def]; decide
  refine ⟨hbase, ?_, fun m ↦ ?_⟩
  · rw [hetman15MirroredBlocks_def, hetman15MirroredLists_eq_mirrorNatFamily,
      isRelativeDifferenceFamily_mirrorNatFamily_iff (t := 2) rfl h0 hlt, ← hetman15Blocks_def]
    exact hbase
  · rw [hetman15ReducedMirrors_def, hetman15ReducedLists_eq_mirrorNatFamily m,
      isRelativeDifferenceFamily_mirrorNatFamily_iff (t := 2) rfl h0 hlt, ← hetman15Blocks_def]
    exact hbase

/-- **Repaired mirroring preservation (`main.tex` line 32)**: `Finset.mirrorBlock 7` preserves
internal difference counts of `{0, 7, 9}`, and selective mirroring `Finset.mirrorFamily ![7, 11] s`
preserves the `(15, 3, 3, 1)`-relative difference family property of `hetman15Blocks` for every
mask `s : Fin 2 → Bool`. -/
theorem hetman15_corrected_mirror_preserves (s : Fin 2 → Bool) :
    Finset.addDiffCount (Finset.mirrorBlock (7 : ZMod 15) {0, 7, 9})
        (Finset.mirrorBlock (7 : ZMod 15) {0, 7, 9}) =
      Finset.addDiffCount ({0, 7, 9} : Finset (ZMod 15)) {0, 7, 9} ∧
      Finset.IsRelativeDifferenceFamily 15 3 3 1 (zmodOrderSubgroup 15 3)
        (Finset.mirrorFamily ![7, 11] s hetman15Blocks) := by
  refine ⟨funext fun d ↦ Finset.addDiffCount_mirrorBlock 7 {0, 7, 9} d, ?_⟩
  exact (Finset.isRelativeDifferenceFamily_mirrorFamily_iff ![7, 11] s hetman15Blocks).mpr
    hetman15_isRelativeDifferenceFamily.1

/-- For every `m : Fin 2`, the short-orbit development of `hetman15ReducedMirrors m` relative to
`zmodOrderSubgroup 15 3` is a `(15, 3, 1)`-BIBD, a `Configuration.IsSteinerTwoDesign`, and a
`SteinerTriple` design of `35` blocks. -/
theorem hetman15_develops_steiner (m : Fin 2) :
    (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
      (hetman15ReducedMirrors m)).IsBIBD 15 3 1 ∧
      Configuration.IsSteinerTwoDesign (ZMod 15)
        (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
          (hetman15ReducedMirrors m)) 3 ∧
      #(Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
        (hetman15ReducedMirrors m)) = 35 ∧
      IsSteinerTriple
        (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
          (hetman15ReducedMirrors m)) := by
  have hF := hetman15_isRelativeDifferenceFamily.2.2 m
  have hbibd := hF.isBIBD_subgroupDiffFamilyDevelopment (by decide)
  exact ⟨hbibd, hF.isSteinerTwoDesign_subgroupDiffFamilyDevelopment (by decide),
    hF.card_subgroupDiffFamilyDevelopment (by decide), SteinerTriple.ofIsBIBD hbibd⟩

/-- Simultaneous mirroring of `hetman15Blocks` yields the multiplier-equivalent family
`hetman15MirroredBlocks` and isomorphic `35`-block short-orbit Steiner `2`-designs (`main.tex`
line 32). -/
theorem hetman15_simultaneous_mirror_equiv :
    Finset.AreMultiplierEquiv hetman15Blocks hetman15MirroredBlocks ∧
      Nonempty (Configuration.Iso (ZMod 15)
        (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3) hetman15Blocks)
        (ZMod 15)
        (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
          hetman15MirroredBlocks)) := by
  have hm : Finset.mirrorFamily ![7, 11] (fun _ ↦ true) hetman15Blocks =
      hetman15MirroredBlocks := by
    funext i
    fin_cases i
    · simpa [hetman15Blocks_zero, hetman15MirroredBlocks_zero] using hetman15_mirrorBlock_eq.1
    · simpa [hetman15Blocks_one, hetman15MirroredBlocks_one] using hetman15_mirrorBlock_eq.2
  have hequiv : Finset.AreMultiplierEquiv hetman15Blocks hetman15MirroredBlocks := by
    simpa [hm] using Finset.areMultiplierEquiv_mirrorFamily_all ![7, 11] hetman15Blocks
  exact ⟨hequiv, hequiv.nonempty_iso_zmodSubgroupDiffFamilyDevelopment⟩

/-- The two reduced mirrorings `hetman15ReducedMirrors 0` and `hetman15ReducedMirrors 1` in
`ZMod 15` are not multiplier equivalent, certified by their distinct triple-difference signatures
`[[3, 27], [3, 27]]` vs `[[3, 21], [3, 21]]` at `[(1, 1), (2, 2)]` (`main.tex` line 32). -/
theorem hetman15_reducedMirrors_not_multiplierEquiv :
    ¬ Finset.AreMultiplierEquiv (hetman15ReducedMirrors 0) (hetman15ReducedMirrors 1) := by
  have hs0 : listFamilyTripleSig 15 [(1, 1), (2, 2)] (hetman15ReducedLists 0) =
      [[3, 27], [3, 27]] := by
    simpa [hetman15ReducedLists_def] using Finset.not_areMultiplierEquiv_mirror_zmod_fifteen.1
  have hs1 : listFamilyTripleSig 15 [(1, 1), (2, 2)] (hetman15ReducedLists 1) =
      [[3, 21], [3, 21]] := by
    simpa [hetman15ReducedLists_def] using Finset.not_areMultiplierEquiv_mirror_zmod_fifteen.2.2.1
  have hne : listFamilyTripleSig 15 [(1, 1), (2, 2)] (hetman15ReducedLists 0) ≠
      listFamilyTripleSig 15 [(1, 1), (2, 2)] (hetman15ReducedLists 1) := by rw [hs0, hs1]; decide
  have hwf0 : ∀ B ∈ hetman15ReducedLists 0, B.Nodup ∧ ∀ x ∈ B, x < 15 := fun B hB ↦
    let hw := (hetman15ReducedLists_wf 0).2 B hB; ⟨hw.2.1, hw.2.2⟩
  have hwf1 : ∀ B ∈ hetman15ReducedLists 1, B.Nodup ∧ ∀ x ∈ B, x < 15 := fun B hB ↦
    let hw := (hetman15ReducedLists_wf 1).2 B hB; ⟨hw.2.1, hw.2.2⟩
  have hnot := not_areMultiplierEquiv_of_listFamilyTripleSig_ne (v := 15) (t := 2) (by decide)
    [(1, 1), (2, 2)] (hetman15ReducedLists_wf 0).1 (hetman15ReducedLists_wf 1).1 hwf0 hwf1 hne
  have heq0 : (fun i : Fin 2 ↦ listBlockToZMod 15 ((hetman15ReducedLists 0).getD i.1 [])) =
      hetman15ReducedMirrors 0 := by
    funext i; rw [hetman15ReducedMirrors_def, listFamilyToZMod_def]
  have heq1 : (fun i : Fin 2 ↦ listBlockToZMod 15 ((hetman15ReducedLists 1).getD i.1 [])) =
      hetman15ReducedMirrors 1 := by
    funext i; rw [hetman15ReducedMirrors_def, listFamilyToZMod_def]
  rwa [heq0, heq1] at hnot

/-- The `35`-block short-orbit `STS(15)` developed from `hetman15ReducedMirrors 0` contains the
Pasch configuration `{{0, 1, 4}, {0, 2, 8}, {1, 2, 5}, {4, 5, 8}}` and is therefore not anti-Pasch.
-/
theorem not_isAntiPasch_hetman15_reducedMirrors_zero :
    SteinerTriple.IsPaschConfig
        ({{0, 1, 4}, {0, 2, 8}, {1, 2, 5}, {4, 5, 8}} : Set (Finset (ZMod 15))) ∧
      ({{0, 1, 4}, {0, 2, 8}, {1, 2, 5}, {4, 5, 8}} : Set (Finset (ZMod 15))) ⊆
        (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
          (hetman15ReducedMirrors 0) : Set (Finset (ZMod 15))) ∧
      ¬ SteinerTriple.IsAntiPasch
          (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
            (hetman15ReducedMirrors 0)) := by
  have hpasch :
      SteinerTriple.IsPaschConfig
        ({{0, 1, 4}, {0, 2, 8}, {1, 2, 5}, {4, 5, 8}} : Set (Finset (ZMod 15))) := by
    have h125 : ({5, 1, 2} : Finset (ZMod 15)) = {1, 2, 5} := by decide
    have h458 : ({5, 4, 8} : Finset (ZMod 15)) = {4, 5, 8} := by decide
    exact SteinerTriple.isPaschConfig_iff_finset.mpr
      ⟨0, 1, 4, 2, 8, 5, by decide, by rw [h125, h458]⟩
  have hmem_img : ∀ (i : Fin 2) (g : ZMod 15) {B : Finset (ZMod 15)},
      (hetman15ReducedMirrors 0 i).image (· + g) = B →
      B ∈ Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
        (hetman15ReducedMirrors 0) := fun i g B hB ↦
    hB ▸ Finset.mem_subgroupDiffFamilyDevelopment_iff.mpr
      (Or.inl (Finset.mem_differenceFamilyDevelopment_iff.mpr ⟨i, g, rfl⟩))
  have hsub :
      ({{0, 1, 4}, {0, 2, 8}, {1, 2, 5}, {4, 5, 8}} : Set (Finset (ZMod 15))) ⊆
        (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
          (hetman15ReducedMirrors 0) : Set (Finset (ZMod 15))) := by
    rintro B (rfl | rfl | rfl | rfl)
    · exact hmem_img 1 4 (by rw [hetman15ReducedMirrors_zero, hetman15Blocks_one]; decide)
    · exact hmem_img 0 8 (by rw [hetman15ReducedMirrors_zero, hetman15Blocks_zero]; decide)
    · exact hmem_img 1 5 (by rw [hetman15ReducedMirrors_zero, hetman15Blocks_one]; decide)
    · exact hmem_img 1 8 (by rw [hetman15ReducedMirrors_zero, hetman15Blocks_one]; decide)
  exact ⟨hpasch, hsub, fun hanti ↦ hanti _ hpasch hsub⟩

private def hetman15Dev1Lists : List (List ℕ) :=
  ((List.range 15).map fun g ↦ [g, (7 + g) % 15, (9 + g) % 15]) ++
  ((List.range 15).map fun g ↦ [g, (11 + g) % 15, (14 + g) % 15]) ++
  ((List.range 5).map fun g ↦ [g, 5 + g, 10 + g])

private def hasPaschList (blocks : List (List ℕ)) : Bool :=
  blocks.any fun t₁ ↦
    t₁.any fun a ↦
      match t₁.erase a with
      | [x₁, x₂] =>
        blocks.any fun t₂ ↦
          decide (a ∈ t₂ ∧ t₂ ≠ t₁) &&
          match t₂.erase a with
          | [y₁, y₂] =>
            decide (x₁ ≠ y₁ ∧ x₁ ≠ y₂ ∧ x₂ ≠ y₁ ∧ x₂ ≠ y₂) &&
            ((blocks.any fun t₃ ↦ decide (x₁ ∈ t₃ ∧ y₁ ∈ t₃) &&
              blocks.any fun t₄ ↦ decide (x₂ ∈ t₄ ∧ y₂ ∈ t₄) &&
                t₃.any fun f ↦ decide (f ∈ t₄ ∧ f ∉ t₁ ∧ f ∉ t₂)) ||
             (blocks.any fun t₃ ↦ decide (x₁ ∈ t₃ ∧ y₂ ∈ t₃) &&
              blocks.any fun t₄ ↦ decide (x₂ ∈ t₄ ∧ y₁ ∈ t₄) &&
                t₃.any fun f ↦ decide (f ∈ t₄ ∧ f ∉ t₁ ∧ f ∉ t₂)))
          | _ => false
      | _ => false

private lemma hetman15Dev1Lists_wf :
    ∀ t ∈ hetman15Dev1Lists, t.length = 3 ∧ t.Nodup ∧ ∀ x ∈ t, x < 15 := by decide

private lemma hetman15Dev1Lists_false : hasPaschList hetman15Dev1Lists = false := by decide

private lemma listBlockToZMod_hetman15_shift (a b k : ℕ) :
    listBlockToZMod 15 [k, (a + k) % 15, (b + k) % 15] =
      ({0, (a : ZMod 15), (b : ZMod 15)} : Finset (ZMod 15)).image (· + (k : ZMod 15)) := by
  ext z
  simp only [mem_listBlockToZMod_iff, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl | rfl | rfl, rfl⟩
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨a, Or.inr (Or.inl rfl), by rw [ZMod.natCast_mod, Nat.cast_add]⟩
    · exact ⟨b, Or.inr (Or.inr rfl), by rw [ZMod.natCast_mod, Nat.cast_add]⟩
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩
    · exact ⟨k, Or.inl rfl, by simp⟩
    · exact ⟨(a + k) % 15, Or.inr (Or.inl rfl), by rw [ZMod.natCast_mod, Nat.cast_add]⟩
    · exact ⟨(b + k) % 15, Or.inr (Or.inr rfl), by rw [ZMod.natCast_mod, Nat.cast_add]⟩

private lemma exists_mem_hetman15Dev1Lists_of_mem_dev {B : Finset (ZMod 15)}
    (hB : B ∈ Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
      (hetman15ReducedMirrors 1)) :
    ∃ t ∈ hetman15Dev1Lists, listBlockToZMod 15 t = B := by
  rcases Finset.mem_subgroupDiffFamilyDevelopment_iff.mp hB with hF | hH
  · rcases Finset.mem_differenceFamilyDevelopment_iff.mp hF with ⟨i, g, rfl⟩
    have hg_lt : g.val < 15 := ZMod.val_lt g
    have hg_eq : (g.val : ZMod 15) = g := ZMod.natCast_zmod_val g
    fin_cases i
    · have hi0 : hetman15ReducedMirrors 1 0 = {0, 7, 9} := by
        rw [hetman15ReducedMirrors_def, hetman15ReducedLists_def,
          listFamilyToZMod_apply_of_lt _ _ (by decide)]
        ext x; simp [mem_listBlockToZMod_iff, eq_comm]
      refine ⟨[g.val, (7 + g.val) % 15, (9 + g.val) % 15],
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨g.val, List.mem_range.mpr hg_lt, rfl⟩)), ?_⟩
      simpa [hi0, hg_eq] using listBlockToZMod_hetman15_shift 7 9 g.val
    · have hi1 : hetman15ReducedMirrors 1 1 = {0, 11, 14} := by
        rw [hetman15ReducedMirrors_def, hetman15ReducedLists_def,
          listFamilyToZMod_apply_of_lt _ _ (by decide)]
        ext x; simp [mem_listBlockToZMod_iff, eq_comm]
      refine ⟨[g.val, (11 + g.val) % 15, (14 + g.val) % 15],
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨g.val, List.mem_range.mpr hg_lt, rfl⟩)), ?_⟩
      simpa [hi1, hg_eq] using listBlockToZMod_hetman15_shift 11 14 g.val
  · rcases Finset.mem_subgroupBlockCosets_iff.mp hH with ⟨g, rfl⟩
    rw [subgroupCosetFinset_zmodOrderSubgroup (by decide) (by decide), ← hetman15ShortBlock_def,
      hetman15ShortBlock_eq]
    have hfin : ∀ a : ZMod 15, ∃ r ∈ List.range 5,
        listBlockToZMod 15 [r, 5 + r, 10 + r] = ({0, 5, 10} : Finset (ZMod 15)).image (· + a) := by
      decide
    rcases hfin g with ⟨r, hr, hreq⟩
    exact ⟨[r, 5 + r, 10 + r], List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩), hreq⟩

private lemma erase_triple_eq_pair {t : List ℕ} {a b c : ℕ} (hlen : t.length = 3)
    (hnd : t.Nodup) (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c) :
    ∃ x₁ x₂ : ℕ, t.erase a = [x₁, x₂] ∧ ((x₁ = b ∧ x₂ = c) ∨ (x₁ = c ∧ x₂ = b)) := by
  have hlen2 : (t.erase a).length = 2 := by rw [List.length_erase_of_mem ha, hlen]
  rcases h_er : t.erase a with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, xs⟩⟩⟩
  · simp [h_er] at hlen2
  · simp [h_er] at hlen2
  · have hb_er : b ∈ [x₁, x₂] := h_er ▸ hnd.mem_erase_iff.mpr ⟨hba, hb⟩
    have hc_er : c ∈ [x₁, x₂] := h_er ▸ hnd.mem_erase_iff.mpr ⟨hca, hc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_er hc_er
    refine ⟨x₁, x₂, rfl, ?_⟩
    rcases hb_er with rfl | rfl <;> rcases hc_er with hc1 | hc2
    · exact False.elim (hbc hc1.symm)
    · exact Or.inl ⟨rfl, hc2.symm⟩
    · exact Or.inr ⟨hc1.symm, rfl⟩
    · exact False.elim (hbc hc2.symm)
  · simp [h_er] at hlen2

private lemma val_mem_list_of_mem_listBlockToZMod {t : List ℕ}
    (hlt : ∀ x ∈ t, x < 15) {z : ZMod 15} (hz : z ∈ listBlockToZMod 15 t) : z.val ∈ t := by
  rcases mem_listBlockToZMod_iff.mp hz with ⟨n, hn, rfl⟩
  rwa [ZMod.val_natCast_of_lt (hlt n hn)]

private lemma pasch_tri_mem {t : List ℕ} {B : Finset (ZMod 15)} {x y z : ZMod 15}
    (hlt : ∀ w ∈ t, w < 15) (hB : listBlockToZMod 15 t = B)
    (hS : (B : Set (ZMod 15)) = {x, y, z}) : x.val ∈ t ∧ y.val ∈ t ∧ z.val ∈ t :=
  ⟨val_mem_list_of_mem_listBlockToZMod hlt (hB ▸ Finset.mem_coe.mp (hS ▸ by simp)),
   val_mem_list_of_mem_listBlockToZMod hlt (hB ▸ Finset.mem_coe.mp (hS ▸ by simp)),
   val_mem_list_of_mem_listBlockToZMod hlt (hB ▸ Finset.mem_coe.mp (hS ▸ by simp))⟩

private lemma val_notMem_list_of_ne {t : List ℕ} {B : Finset (ZMod 15)} {a b c f : ZMod 15}
    (hB : listBlockToZMod 15 t = B) (hS : (B : Set (ZMod 15)) = {a, b, c})
    (hfa : a.val ≠ f.val) (hfb : b.val ≠ f.val) (hfc : c.val ≠ f.val) : f.val ∉ t := by
  intro hf
  have hfin : f ∈ B := by
    rw [← hB, mem_listBlockToZMod_iff]; exact ⟨f.val, hf, ZMod.natCast_zmod_val f⟩
  rw [← Finset.mem_coe, hS] at hfin
  rcases hfin with rfl | rfl | rfl
  · exact hfa rfl
  · exact hfb rfl
  · exact hfc rfl

private lemma paschPair_any_true {t₁ t₂ t₃ t₄ : List ℕ} {x₁ x₂ y₁ y₂ f : ℕ}
    (ht₃ : t₃ ∈ hetman15Dev1Lists) (ht₄ : t₄ ∈ hetman15Dev1Lists)
    (hx₁ : x₁ ∈ t₃) (hy₁ : y₁ ∈ t₃) (hx₂ : x₂ ∈ t₄) (hy₂ : y₂ ∈ t₄)
    (hf₃ : f ∈ t₃) (hf₄ : f ∈ t₄) (hf₁ : f ∉ t₁) (hf₂ : f ∉ t₂) :
    (hetman15Dev1Lists.any fun s₃ ↦ decide (x₁ ∈ s₃ ∧ y₁ ∈ s₃) &&
      hetman15Dev1Lists.any fun s₄ ↦ decide (x₂ ∈ s₄ ∧ y₂ ∈ s₄) &&
        s₃.any fun g ↦ decide (g ∈ s₄ ∧ g ∉ t₁ ∧ g ∉ t₂)) = true := by
  refine List.any_eq_true.mpr ⟨t₃, ht₃, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact ⟨⟨hx₁, hy₁⟩, t₄, ht₄, ⟨hx₂, hy₂⟩, f, hf₃, hf₄, hf₁, hf₂⟩

/-- The `35`-block short-orbit `STS(15)` developed from `hetman15ReducedMirrors 1` is anti-Pasch.
-/
theorem isAntiPasch_hetman15_reducedMirrors_one :
    SteinerTriple.IsAntiPasch
      (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
        (hetman15ReducedMirrors 1)) := by
  intro P hP hsub
  rcases SteinerTriple.isPaschConfig_iff.mp hP with
    ⟨a, b, c, d, e, f, hpw, B₁, B₂, B₃, B₄, h₁, h₂, h₃, h₄, rfl⟩
  obtain ⟨t₁, ht₁, hB₁⟩ := exists_mem_hetman15Dev1Lists_of_mem_dev (B := B₁) (hsub (by simp))
  obtain ⟨t₂, ht₂, hB₂⟩ := exists_mem_hetman15Dev1Lists_of_mem_dev (B := B₂) (hsub (by simp))
  obtain ⟨t₃, ht₃, hB₃⟩ := exists_mem_hetman15Dev1Lists_of_mem_dev (B := B₃) (hsub (by simp))
  obtain ⟨t₄, ht₄, hB₄⟩ := exists_mem_hetman15Dev1Lists_of_mem_dev (B := B₄) (hsub (by simp))
  have hw₁ := hetman15Dev1Lists_wf t₁ ht₁; have hw₂ := hetman15Dev1Lists_wf t₂ ht₂
  have hw₃ := hetman15Dev1Lists_wf t₃ ht₃; have hw₄ := hetman15Dev1Lists_wf t₄ ht₄
  have hpw_val : List.Pairwise (· ≠ ·) [a.val, b.val, c.val, d.val, e.val, f.val] := by
    simpa using (List.pairwise_map (f := ZMod.val)).mpr (hpw.imp (ZMod.val_injective 15).ne)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
    at hpw_val
  rcases hpw_val with ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
    ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩
  obtain ⟨ha_t₁, hb_t₁, hc_t₁⟩ := pasch_tri_mem hw₁.2.2 hB₁ h₁
  obtain ⟨ha_t₂, hd_t₂, he_t₂⟩ := pasch_tri_mem hw₂.2.2 hB₂ h₂
  obtain ⟨hf_t₃, hb_t₃, hd_t₃⟩ := pasch_tri_mem hw₃.2.2 hB₃ h₃
  obtain ⟨hf_t₄, hc_t₄, he_t₄⟩ := pasch_tri_mem hw₄.2.2 hB₄ h₄
  have ht₂_ne : t₂ ≠ t₁ := fun heq ↦
    val_notMem_list_of_ne hB₁ h₁ had hbd hcd (heq ▸ hd_t₂)
  have hf_not₁ : f.val ∉ t₁ := val_notMem_list_of_ne hB₁ h₁ haf hbf hcf
  have hf_not₂ : f.val ∉ t₂ := val_notMem_list_of_ne hB₂ h₂ haf hdf hef
  obtain ⟨x₁, x₂, hx_er, hx_cases⟩ :=
    erase_triple_eq_pair hw₁.1 hw₁.2.1 ha_t₁ hb_t₁ hc_t₁ hab.symm hac.symm hbc
  obtain ⟨y₁, y₂, hy_er, hy_cases⟩ :=
    erase_triple_eq_pair hw₂.1 hw₂.2.1 ha_t₂ hd_t₂ he_t₂ had.symm hae.symm hde
  have hxy_ne : x₁ ≠ y₁ ∧ x₁ ≠ y₂ ∧ x₂ ≠ y₁ ∧ x₂ ≠ y₂ := by
    rcases hx_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hbd, hbe, hcd, hce⟩
    · exact ⟨hbe, hbd, hce, hcd⟩
    · exact ⟨hcd, hce, hbd, hbe⟩
    · exact ⟨hce, hcd, hbe, hbd⟩
  have hcheck :
      ((hetman15Dev1Lists.any fun s₃ ↦ decide (x₁ ∈ s₃ ∧ y₁ ∈ s₃) &&
        hetman15Dev1Lists.any fun s₄ ↦ decide (x₂ ∈ s₄ ∧ y₂ ∈ s₄) &&
          s₃.any fun g ↦ decide (g ∈ s₄ ∧ g ∉ t₁ ∧ g ∉ t₂)) ||
       (hetman15Dev1Lists.any fun s₃ ↦ decide (x₁ ∈ s₃ ∧ y₂ ∈ s₃) &&
        hetman15Dev1Lists.any fun s₄ ↦ decide (x₂ ∈ s₄ ∧ y₁ ∈ s₄) &&
          s₃.any fun g ↦ decide (g ∈ s₄ ∧ g ∉ t₁ ∧ g ∉ t₂))) = true := by
    rcases hx_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Bool.or_eq_true_iff.mpr (Or.inl (paschPair_any_true ht₃ ht₄
        hb_t₃ hd_t₃ hc_t₄ he_t₄ hf_t₃ hf_t₄ hf_not₁ hf_not₂))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (paschPair_any_true ht₃ ht₄
        hb_t₃ hd_t₃ hc_t₄ he_t₄ hf_t₃ hf_t₄ hf_not₁ hf_not₂))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (paschPair_any_true ht₄ ht₃
        hc_t₄ he_t₄ hb_t₃ hd_t₃ hf_t₄ hf_t₃ hf_not₁ hf_not₂))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (paschPair_any_true ht₄ ht₃
        hc_t₄ he_t₄ hb_t₃ hd_t₃ hf_t₄ hf_t₃ hf_not₁ hf_not₂))
  have htrue : hasPaschList hetman15Dev1Lists = true := by
    refine List.any_eq_true.mpr ⟨t₁, ht₁, List.any_eq_true.mpr ⟨a.val, ha_t₁, ?_⟩⟩
    rw [hx_er]
    refine List.any_eq_true.mpr ⟨t₂, ht₂, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨ha_t₂, ht₂_ne⟩, ?_⟩
    rw [hy_er]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hxy_ne, hcheck⟩
  rw [hetman15Dev1Lists_false] at htrue
  cases htrue

/-- The two `35`-block short-orbit `STS(15)` designs developed from `hetman15ReducedMirrors 0` and
`hetman15ReducedMirrors 1` are not isomorphic as `SteinerTriple` designs (`main.tex` line 32). -/
theorem hetman15_reducedMirrors_not_steinerIso :
    IsEmpty (SteinerTriple.Iso
      (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
        (hetman15ReducedMirrors 0))
      (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
        (hetman15ReducedMirrors 1))) :=
  ⟨fun f ↦ not_isAntiPasch_hetman15_reducedMirrors_zero.2.2
    (f.isAntiPasch_iff.mpr isAntiPasch_hetman15_reducedMirrors_one)⟩

/-- The two `35`-block short-orbit `STS(15)` designs developed from `hetman15ReducedMirrors 0` and
`hetman15ReducedMirrors 1` are not isomorphic as incidence configurations (`main.tex` line 32). -/
theorem hetman15_reducedMirrors_not_configIso :
    IsEmpty (Configuration.Iso (ZMod 15)
      (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
        (hetman15ReducedMirrors 0))
      (ZMod 15)
      (Finset.subgroupDiffFamilyDevelopment (zmodOrderSubgroup 15 3)
        (hetman15ReducedMirrors 1))) :=
  ⟨fun e ↦ hetman15_reducedMirrors_not_steinerIso.false (steinerTripleIsoOfConfigurationIso e)⟩

end Discrepancy2AndHetman15

section Hetman13

private lemma hetman13CanonicalBlocks_eq_vec :
    hetman13CanonicalBlocks = ![({0, 1, 4} : Finset (ZMod 13)), {0, 2, 7}] := by
  funext i
  fin_cases i
  · exact hetman13CanonicalBlocks_zero
  · exact hetman13CanonicalBlocks_one

/-- `hetman13Blocks`, its reduced mirror `hetman13MirroredBlocks`, and `hetman13CanonicalBlocks`
are all `(13, 3, 1)`-difference families in `ZMod 13` (`main.tex` line 32). -/
theorem hetman13_isDifferenceFamily :
    Finset.IsDifferenceFamily 13 3 1 hetman13Blocks ∧
      Finset.IsDifferenceFamily 13 3 1 hetman13MirroredBlocks ∧
      Finset.IsDifferenceFamily 13 3 1 hetman13CanonicalBlocks := by
  have hcanon : Finset.IsDifferenceFamily 13 3 1 hetman13CanonicalBlocks := by
    rw [hetman13CanonicalBlocks_eq_vec]
    exact Finset.isDifferenceFamily_zmod_thirteen
  have hbase : Finset.IsDifferenceFamily 13 3 1 hetman13Blocks := by
    have h0' : ({0, 1, 4} : Finset (ZMod 13)).image (· + 9) = {0, 9, 10} := by decide
    have h1' : ({0, 2, 7} : Finset (ZMod 13)).image (· + 6) = {0, 6, 8} := by decide
    have heq : hetman13Blocks =
        fun i ↦ (hetman13CanonicalBlocks i).image (· + (![(9 : ZMod 13), 6] i)) := by
      funext i
      fin_cases i
      · simpa [hetman13Blocks_zero, hetman13CanonicalBlocks_zero] using h0'.symm
      · simpa [hetman13Blocks_one, hetman13CanonicalBlocks_one] using h1'.symm
    rw [heq]
    exact hcanon.image_add_right ![9, 6]
  have h0 : ∀ B ∈ hetman13BaseLists, B.head? = some 0 ∧ 2 ≤ B.length := by
    rw [hetman13BaseLists_def]; decide
  have hlt : ∀ B ∈ hetman13BaseLists, ∀ x ∈ B, x < 13 := by rw [hetman13BaseLists_def]; decide
  have hm : Finset.IsDifferenceFamily 13 3 1 hetman13MirroredBlocks := by
    rw [hetman13MirroredBlocks_def, hetman13MirroredLists_eq_mirrorNatFamily,
      isDifferenceFamily_mirrorNatFamily_iff (t := 2) rfl h0 hlt, ← hetman13Blocks_def]
    exact hbase
  exact ⟨hbase, hm, hcanon⟩

private lemma isDifferenceFamily_thirteen_develops_steiner {F : Fin 2 → Finset (ZMod 13)}
    (hF : Finset.IsDifferenceFamily 13 3 1 F) :
    (Finset.differenceFamilyDevelopment F).IsBIBD 13 3 1 ∧
      Configuration.IsSteinerTwoDesign (ZMod 13) (Finset.differenceFamilyDevelopment F) 3 ∧
      #(Finset.differenceFamilyDevelopment F) = 26 ∧
      IsSteinerTriple (Finset.differenceFamilyDevelopment F) :=
  have hbibd := hF.isBIBD_differenceFamilyDevelopment (by decide)
  ⟨hbibd, hF.isSteinerTwoDesign_differenceFamilyDevelopment (by decide),
    hF.card_differenceFamilyDevelopment (by decide), SteinerTriple.ofIsBIBD hbibd⟩

/-- The set-family developments of `hetman13Blocks`, `hetman13MirroredBlocks`, and
`hetman13CanonicalBlocks` are all `(13, 3, 1)`-BIBDs, `Configuration.IsSteinerTwoDesign`, and
`SteinerTriple` designs of `26` blocks (`main.tex` line 32). -/
theorem hetman13_develops_steiner :
    ((Finset.differenceFamilyDevelopment hetman13Blocks).IsBIBD 13 3 1 ∧
      Configuration.IsSteinerTwoDesign (ZMod 13)
        (Finset.differenceFamilyDevelopment hetman13Blocks) 3 ∧
      #(Finset.differenceFamilyDevelopment hetman13Blocks) = 26 ∧
      IsSteinerTriple (Finset.differenceFamilyDevelopment hetman13Blocks)) ∧
    ((Finset.differenceFamilyDevelopment hetman13MirroredBlocks).IsBIBD 13 3 1 ∧
      Configuration.IsSteinerTwoDesign (ZMod 13)
        (Finset.differenceFamilyDevelopment hetman13MirroredBlocks) 3 ∧
      #(Finset.differenceFamilyDevelopment hetman13MirroredBlocks) = 26 ∧
      IsSteinerTriple (Finset.differenceFamilyDevelopment hetman13MirroredBlocks)) ∧
    ((Finset.differenceFamilyDevelopment hetman13CanonicalBlocks).IsBIBD 13 3 1 ∧
      Configuration.IsSteinerTwoDesign (ZMod 13)
        (Finset.differenceFamilyDevelopment hetman13CanonicalBlocks) 3 ∧
      #(Finset.differenceFamilyDevelopment hetman13CanonicalBlocks) = 26 ∧
      IsSteinerTriple (Finset.differenceFamilyDevelopment hetman13CanonicalBlocks)) :=
  ⟨isDifferenceFamily_thirteen_develops_steiner hetman13_isDifferenceFamily.1,
    isDifferenceFamily_thirteen_develops_steiner hetman13_isDifferenceFamily.2.1,
    isDifferenceFamily_thirteen_develops_steiner hetman13_isDifferenceFamily.2.2⟩

/-- For `v = 13, k = 3`, the base difference family `hetman13Blocks` and its reduced mirror
`hetman13MirroredBlocks` are multiplier equivalent via the multiplier `u = 2 : (ZMod 13)ˣ`
(`main.tex` line 32). -/
theorem hetman13_mirroring_multiplierEquiv :
    Finset.AreMultiplierEquiv hetman13Blocks hetman13MirroredBlocks := by
  have h0 : ({0, 9, 10} : Finset (ZMod 13)).map
      (unitAddEquiv (unitOfCoprime 2 (by decide))).toEmbedding =
      ({0, 6, 11} : Finset (ZMod 13)).image (· + 7) := by decide
  have h1 : ({0, 6, 8} : Finset (ZMod 13)).map
      (unitAddEquiv (unitOfCoprime 2 (by decide))).toEmbedding =
      ({0, 9, 10} : Finset (ZMod 13)).image (· + 3) := by decide
  refine ⟨unitAddEquiv (unitOfCoprime 2 (by decide)), Equiv.swap 0 1, ![7, 3], fun i ↦ ?_⟩
  fin_cases i
  · simpa [hetman13Blocks_zero, hetman13MirroredBlocks_one] using h0
  · simpa [hetman13Blocks_one, hetman13MirroredBlocks_zero] using h1

/-- The `26`-block `STS(13)` designs developed from `hetman13Blocks` and `hetman13MirroredBlocks`
are isomorphic both as incidence configurations (`Configuration.Iso`) and as Steiner triple designs
(`SteinerTriple.Iso`) (`main.tex` line 32). -/
theorem hetman13_mirroring_configIso :
    Nonempty (Configuration.Iso (ZMod 13) (Finset.differenceFamilyDevelopment hetman13Blocks)
      (ZMod 13) (Finset.differenceFamilyDevelopment hetman13MirroredBlocks)) ∧
    Nonempty (SteinerTriple.Iso (Finset.differenceFamilyDevelopment hetman13Blocks)
      (Finset.differenceFamilyDevelopment hetman13MirroredBlocks)) := by
  have hcfg :
      Nonempty (Configuration.Iso (ZMod 13) (Finset.differenceFamilyDevelopment hetman13Blocks)
        (ZMod 13) (Finset.differenceFamilyDevelopment hetman13MirroredBlocks)) :=
    hetman13_mirroring_multiplierEquiv.nonempty_iso_differenceFamilyDevelopment
  exact ⟨hcfg, hcfg.elim fun e ↦ ⟨steinerTripleIsoOfConfigurationIso e⟩⟩

end Hetman13

end Section2Concrete

end Papers.arxiv_2401_08274
