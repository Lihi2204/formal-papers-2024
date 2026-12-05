module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesCIGadgetSound

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesBasic
import all Papers.arxiv_2408_02550.PredicatesCISlots
import all Papers.arxiv_2408_02550.PredicatesCIGadgetSound

/-!
# Slot Accessors and Premise Bit Decoders for `compileAEIP` (`Section 4.7` & `Section 5`)

Decoders, fiber-equivalence characterizations, cardinality bound helpers, and block random variable
accessors supporting `compileAEIP_sound` in `PredicatesCISound`.

## Main declarations

- **API bridges**: `cmiBit_eq`, `blkRV_eq_iff`, `supportCardRV_blkRV_eq`,
  `boundedCIInst_Holds_iff`, `compileAEIP_numVars`, `compileAEIP_numPremises`,
  `compileAEIP_premises`, `compileAEIP_conclusion`, `compileAEIP_bounds`.
- **Slot variable accessors**: `aeipR1`, `aeipR2`, `aeipR3`, `aeipB`, `aeipF`, `aeipZ`, `aeipUX`,
  `aeipUY`, `aeipG`, `aeipX1`, `aeipX2`, `aeipY1`, `aeipY2`, `aeipW`, `aeipV`, `aeipVb`.
- **Projection fiber equivalences & decoders**: `maskRV_eq_iff_proj_VFilter`,
  `maskRV_eq_iff_proj_VbFilter`, `W_eq_iff_proj_IsW`, `VVbF_eq_iff_proj_IsVVbF`,
  `proj_aeipEHas_eq_iff`, `proj_aeipEHas_11111`, `aeipPremBit_lt49`, `aeipPremBit_fixed`,
  `aeipPremBit_c0`, `aeipPremBit_c1`, `aeipPremBit_c2`, `aeipPremBit_c3`, `aeipPremBit_c4`,
  `aeipPremBit_c5`, `aeipPremBit_c6`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.7 (`Final construction`,
  `Enforcing the usage of a designated tile`) and Section 5.

## Formalization notes

- Uses the repaired vertical-seam predicate `inD21Quad` (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section APIBridges

lemma cmiBit_eq {nv : ℕ} (T : JointDiscreteTuple nv) (bit : ℕ → ℕ → Bool) :
    cmiBit T bit = condMutualInfoBits T.pmf (T.proj (boolSet nv (bit 0)))
      (T.proj (boolSet nv (bit 1))) (T.proj (boolSet nv (bit 2))) := by
  exact rfl

lemma blkRV_eq_iff {nv : ℕ} (T : JointDiscreteTuple nv) (b : Blk) (ω₁ ω₂ : Fin T.cardΩ) :
    blkRV T b ω₁ = blkRV T b ω₂ ↔
      T.proj (boolSet nv (blkMem b)) ω₁ = T.proj (boolSet nv (blkMem b)) ω₂ :=
  (blkRV_eq_iff_bit T b (blkMem b) (fun _ _ ↦ rfl) ω₁ ω₂).symm

lemma supportCardRV_blkRV_eq {nv : ℕ} (T : JointDiscreteTuple nv) (b : Blk) :
    supportCardRV T.pmf (blkRV T b) =
      supportCardRV T.pmf (compressFin (T.proj (boolSet nv (blkMem b)))) :=
  supportCardRV_eq_of_eq_iff T.pmf _ _ fun ω₁ ω₂ ↦
    (blkRV_eq_iff T b ω₁ ω₂).trans (compressFin_eq_iff _ ω₁ ω₂).symm

lemma boundedCIInst_Holds_iff (inst : BoundedCIInst) :
    inst.Holds ↔
      ∀ T : JointDiscreteTuple inst.numVars,
        (∀ j : Fin inst.numVars, T.supportCard j ≤ inst.bounds j) →
        (∀ i : Fin inst.numPremises,
          condMutualInfoBits T.pmf (T.proj (inst.premises i).A)
            (T.proj (inst.premises i).B) (T.proj (inst.premises i).C) = 0) →
        condMutualInfoBits T.pmf (T.proj inst.conclusion.A)
          (T.proj inst.conclusion.B) (T.proj inst.conclusion.C) = 0 := Iff.rfl

lemma compileAEIP_numVars (D : TilingSystem) (targetTile : Fin D.numTiles) (m n : ℕ)
    (isConst : Bool) (wX wY : ℕ) :
    (compileAEIP D targetTile m n isConst wX wY).numVars =
      aeipNumVars D.numTiles isConst wX wY := rfl

lemma compileAEIP_numPremises (D : TilingSystem) (targetTile : Fin D.numTiles) (m n : ℕ)
    (isConst : Bool) (wX wY : ℕ) :
    (compileAEIP D targetTile m n isConst wX wY).numPremises =
      aeipNumPrems D.numTiles := rfl

lemma compileAEIP_bounds (D : TilingSystem) (targetTile : Fin D.numTiles) (m n : ℕ)
    (isConst : Bool) (wX wY : ℕ) (j : Fin (aeipNumVars D.numTiles isConst wX wY)) :
    (compileAEIP D targetTile m n isConst wX wY).bounds j =
      aeipBoundAt D.numTiles m n isConst wX wY j.1 := rfl

lemma compileAEIP_premises (D : TilingSystem) (targetTile : Fin D.numTiles) (m n : ℕ)
    (isConst : Bool) (wX wY : ℕ) (i : Fin (aeipNumPrems D.numTiles)) :
    (compileAEIP D targetTile m n isConst wX wY).premises i =
      ⟨boolSet _ (aeipPremBit D isConst wX wY i.1 0),
       boolSet _ (aeipPremBit D isConst wX wY i.1 1),
       boolSet _ (aeipPremBit D isConst wX wY i.1 2)⟩ := by
  exact rfl

lemma compileAEIP_conclusion (D : TilingSystem) (targetTile : Fin D.numTiles) (m n : ℕ)
    (isConst : Bool) (wX wY : ℕ) :
    (compileAEIP D targetTile m n isConst wX wY).conclusion =
      ⟨boolSet _ (aeipConclBit D.numTiles targetTile.1 isConst wX wY 0),
       boolSet _ (aeipConclBit D.numTiles targetTile.1 isConst wX wY 1),
       boolSet _ (aeipConclBit D.numTiles targetTile.1 isConst wX wY 2)⟩ := by
  exact rfl

lemma blkMem_eq_dec (b : Blk) (j : ℕ) :
    blkMem b j = decide (b.1 ≤ j ∧ j < b.1 + b.2) := rfl

lemma aeipXW_eq (isConst : Bool) (wX : ℕ) :
    aeipXW isConst wX = if isConst then wX else 1 := rfl

lemma aeipYW_eq (isConst : Bool) (wY : ℕ) :
    aeipYW isConst wY = if isConst then wY else 1 := rfl

lemma aeipNumVars_eq (N : ℕ) (isConst : Bool) (wX wY : ℕ) :
    aeipNumVars N isConst wX wY =
      6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9 + 3 * (4 * N + 1) +
        (4 * N + 4) * unifKVars isConst 2 1 2 3 2 + 2 * (4 * N + 1) * flipVars isConst +
        4 * satBaseVars isConst 2 1 2 3 2 +
        (8 * (4 * N) * (4 * N) + 2) * satBaseVars isConst 3 3 2 5 3 +
        6 * N ^ 4 * satBaseVars isConst 105 114 17 47 7 := rfl

lemma unifRat2_p : unifRat2.p = 1 := by exact rfl
lemma unifRat2_q : unifRat2.q = 2 := by exact rfl
lemma unifRat3_p : unifRat3.p = 3 := by exact rfl
lemma unifRat3_q : unifRat3.q = 2 := by exact rfl
lemma unifRat4_p : unifRat4.p = 5 := by exact rfl
lemma unifRat4_q : unifRat4.q = 3 := by exact rfl
lemma unifRat105_p : unifRat105.p = 114 := by exact rfl
lemma unifRat105_q : unifRat105.q = 17 := by exact rfl
lemma unifRat106_p : unifRat106.p = 47 := by exact rfl
lemma unifRat106_q : unifRat106.q = 7 := by exact rfl

end APIBridges

section SlotAccessors

/-- Starting variable offset of the `Y₁, Y₂` coordinate block in `compileAEIP`. -/
@[expose] def aeipR1 (isConst : Bool) (wX : ℕ) : ℕ := 6 * aeipXW isConst wX
/-- Starting variable offset of the fixed binary/uniformity scalar block in `compileAEIP`. -/
@[expose] def aeipR2 (isConst : Bool) (wX wY : ℕ) : ℕ :=
  6 * aeipXW isConst wX + 6 * aeipYW isConst wY
/-- Starting variable offset of the `(W, V, Vb)` bit-vector block in `compileAEIP`. -/
@[expose] def aeipR3 (isConst : Bool) (wX wY : ℕ) : ℕ :=
  6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9

/-- Compressed random variable for the binary uniformity anchor `B` in `compileAEIP`. -/
noncomputable def aeipB {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR2 isConst wX wY, 1)

/-- Compressed random variable for the binary flip coin `F` in `compileAEIP`. -/
noncomputable def aeipF {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR2 isConst wX wY + 1, 1)

/-- Compressed random variable for the parity coin `Z` in `compileAEIP`. -/
noncomputable def aeipZ {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR2 isConst wX wY + 2, 1)

/-- Compressed random variable for the `X`-cycle auxiliary variable `UX` in `compileAEIP`. -/
noncomputable def aeipUX {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR2 isConst wX wY + 3, 1)

/-- Compressed random variable for the `Y`-cycle auxiliary variable `UY` in `compileAEIP`. -/
noncomputable def aeipUY {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR2 isConst wX wY + 4, 1)

/-- Compressed random variable for the shared flip helper `G` in `compileAEIP`. -/
noncomputable def aeipG {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR2 isConst wX wY + 5, 1)

/-- Compressed random variable for the first `X`-coordinate `X₁` in `compileAEIP`. -/
noncomputable def aeipX1 {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (0, aeipXW isConst wX)

/-- Compressed random variable for the second `X`-coordinate `X₂` in `compileAEIP`. -/
noncomputable def aeipX2 {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipXW isConst wX, aeipXW isConst wX)

/-- Compressed random variable for the first `Y`-coordinate `Y₁` in `compileAEIP`. -/
noncomputable def aeipY1 {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR1 isConst wX, aeipYW isConst wY)

/-- Compressed random variable for the second `Y`-coordinate `Y₂` in `compileAEIP`. -/
noncomputable def aeipY2 {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    Fin T.cardΩ → Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY)

/-- Compressed coordinate vector `W` (`Fin (4 * N + 1)`) in `compileAEIP`. -/
noncomputable def aeipW {nv : ℕ} (T : JointDiscreteTuple nv) (N : ℕ) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) (i : Fin (4 * N + 1)) :
    Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR3 isConst wX wY + 3 * i.1, 1) ω

/-- Compressed coordinate vector `V` (`Fin (4 * N + 1)`) in `compileAEIP`. -/
noncomputable def aeipV {nv : ℕ} (T : JointDiscreteTuple nv) (N : ℕ) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) (i : Fin (4 * N + 1)) :
    Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) ω

/-- Compressed negated coordinate vector `Vb` (`Fin (4 * N + 1)`) in `compileAEIP`. -/
noncomputable def aeipVb {nv : ℕ} (T : JointDiscreteTuple nv) (N : ℕ) (isConst : Bool)
    (wX wY : ℕ) (ω : Fin T.cardΩ) (i : Fin (4 * N + 1)) :
    Fin (Fintype.card (Fin T.cardΩ)) :=
  blkRV T (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) ω

lemma aeipB_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    aeipB T isConst wX wY = blkRV T (aeipR2 isConst wX wY, 1) := by unfold aeipB; rfl
lemma aeipF_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    aeipF T isConst wX wY = blkRV T (aeipR2 isConst wX wY + 1, 1) := by unfold aeipF; rfl
lemma aeipZ_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    aeipZ T isConst wX wY = blkRV T (aeipR2 isConst wX wY + 2, 1) := by unfold aeipZ; rfl
lemma aeipUX_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    aeipUX T isConst wX wY = blkRV T (aeipR2 isConst wX wY + 3, 1) := by unfold aeipUX; rfl
lemma aeipUY_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    aeipUY T isConst wX wY = blkRV T (aeipR2 isConst wX wY + 4, 1) := by unfold aeipUY; rfl
lemma aeipG_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    aeipG T isConst wX wY = blkRV T (aeipR2 isConst wX wY + 5, 1) := by unfold aeipG; rfl
lemma aeipX1_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX : ℕ) :
    aeipX1 T isConst wX = blkRV T (0, aeipXW isConst wX) := by unfold aeipX1; rfl
lemma aeipX2_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX : ℕ) :
    aeipX2 T isConst wX = blkRV T (aeipXW isConst wX, aeipXW isConst wX) := by
  unfold aeipX2; rfl
lemma aeipY1_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    aeipY1 T isConst wX wY = blkRV T (aeipR1 isConst wX, aeipYW isConst wY) := by
  unfold aeipY1; rfl
lemma aeipY2_eq {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool) (wX wY : ℕ) :
    aeipY2 T isConst wX wY =
      blkRV T (aeipR1 isConst wX + aeipYW isConst wY, aeipYW isConst wY) := by
  unfold aeipY2; rfl
lemma aeipW_eq {nv : ℕ} (T : JointDiscreteTuple nv) (N : ℕ) (isConst : Bool)
    (wX wY : ℕ) (i : Fin (4 * N + 1)) :
    (fun ω ↦ aeipW T N isConst wX wY ω i) =
      blkRV T (aeipR3 isConst wX wY + 3 * i.1, 1) := by unfold aeipW; rfl
lemma aeipV_eq {nv : ℕ} (T : JointDiscreteTuple nv) (N : ℕ) (isConst : Bool)
    (wX wY : ℕ) (i : Fin (4 * N + 1)) :
    (fun ω ↦ aeipV T N isConst wX wY ω i) =
      blkRV T (aeipR3 isConst wX wY + 3 * i.1 + 1, 1) := by unfold aeipV; rfl
lemma aeipVb_eq {nv : ℕ} (T : JointDiscreteTuple nv) (N : ℕ) (isConst : Bool)
    (wX wY : ℕ) (i : Fin (4 * N + 1)) :
    (fun ω ↦ aeipVb T N isConst wX wY ω i) =
      blkRV T (aeipR3 isConst wX wY + 3 * i.1 + 2, 1) := by unfold aeipVb; rfl

end SlotAccessors

section BlockEqIff

lemma maskRV_eq_iff_proj_VFilter {nv N : ℕ} (T : JointDiscreteTuple nv)
    (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (S : Finset (Fin (4 * N + 1))) (coordOk : ℕ → Bool)
    (hc : ∀ i : Fin (4 * N + 1), i ∈ S ↔ coordOk i.1 = true)
    (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (aeipVFilter N isConst wX wY coordOk)) ω₁ =
        T.proj (boolSet nv (aeipVFilter N isConst wX wY coordOk)) ω₂ ↔
      maskRV (aeipV T N isConst wX wY) S ω₁ = maskRV (aeipV T N isConst wX wY) S ω₂ := by
  let r3 := aeipR3 isConst wX wY
  constructor
  · intro heq; funext i
    by_cases hi : i ∈ S
    · have hi_lt : r3 + 3 * i.1 + 1 < nv := by have := i.2; dsimp only [r3]; omega
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]
      have hidx : (⟨r3 + 3 * i.1 + 1, hi_lt⟩ : Fin nv) ∈
          boolSet nv (aeipVFilter N isConst wX wY coordOk) := by
        refine (mem_boolSet _ _).2 ?_; rw [aeipVFilter_def]; dsimp only
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by dsimp [r3, aeipR3]; omega,
            by have := i.2; dsimp [r3, aeipR3]; omega,
            by dsimp [r3, aeipR3]; omega⟩, by
          rw [show (r3 + 3 * i.1 + 1 - (6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9)) / 3
            = i.1 by dsimp [r3, aeipR3]; omega]
          exact (hc i).1 hi⟩
      change blkRV T (r3 + 3 * i.1 + 1, 1) ω₁ = blkRV T (r3 + 3 * i.1 + 1, 1) ω₂
      rw [blkRV_eq_iff]; funext j; have hj := (mem_boolSet _ j.1).1 j.2
      rw [blkMem_eq_dec, decide_eq_true_eq] at hj; dsimp only at hj
      have hjf : j.1 = ⟨r3 + 3 * i.1 + 1, hi_lt⟩ := Fin.ext (by dsimp only; omega)
      exact congrFun heq ⟨j.1, by rw [hjf]; exact hidx⟩
    · simp [hi]
  · intro heq; funext j; have hj := (mem_boolSet _ j.1).1 j.2
    rw [aeipVFilter_def] at hj; dsimp only at hj; rw [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨⟨hge, hlt, hmod⟩, hok⟩ := hj
    have hlt_r3 : (j.1.1 - r3) / 3 < 4 * N + 1 := by dsimp [r3, aeipR3] at *; omega
    let i : Fin (4 * N + 1) := ⟨(j.1.1 - r3) / 3, hlt_r3⟩
    have hiS : i ∈ S := (hc i).2 (by simpa [i, r3, aeipR3] using hok)
    have hmi := congrFun heq i; simp only [maskRV_apply, hiS, ↓reduceIte, Option.some.injEq] at hmi
    have hEq : blkRV T (r3 + 3 * i.1 + 1, 1) ω₁ = blkRV T (r3 + 3 * i.1 + 1, 1) ω₂ := hmi
    rw [blkRV_eq_iff] at hEq
    have hjmem : j.1 ∈ boolSet nv (blkMem (r3 + 3 * i.1 + 1, 1)) := by
      refine (mem_boolSet _ _).2 ?_; rw [blkMem_eq_dec, decide_eq_true_eq]
      dsimp [i, r3, aeipR3] at *; omega
    exact congrFun hEq ⟨j.1, hjmem⟩

lemma maskRV_eq_iff_proj_VbFilter {nv N : ℕ} (T : JointDiscreteTuple nv)
    (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (S : Finset (Fin (4 * N + 1))) (coordOk : ℕ → Bool)
    (hc : ∀ i : Fin (4 * N + 1), i ∈ S ↔ coordOk i.1 = true)
    (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (aeipVbFilter N isConst wX wY coordOk)) ω₁ =
        T.proj (boolSet nv (aeipVbFilter N isConst wX wY coordOk)) ω₂ ↔
      maskRV (aeipVb T N isConst wX wY) S ω₁ = maskRV (aeipVb T N isConst wX wY) S ω₂ := by
  let r3 := aeipR3 isConst wX wY
  constructor
  · intro heq; funext i
    by_cases hi : i ∈ S
    · have hi_lt : r3 + 3 * i.1 + 2 < nv := by have := i.2; dsimp only [r3]; omega
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]
      have hidx : (⟨r3 + 3 * i.1 + 2, hi_lt⟩ : Fin nv) ∈
          boolSet nv (aeipVbFilter N isConst wX wY coordOk) := by
        refine (mem_boolSet _ _).2 ?_; rw [aeipVbFilter_def]; dsimp only
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by dsimp [r3, aeipR3]; omega,
            by have := i.2; dsimp [r3, aeipR3]; omega,
            by dsimp [r3, aeipR3]; omega⟩, by
          rw [show (r3 + 3 * i.1 + 2 - (6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9)) / 3
            = i.1 by dsimp [r3, aeipR3]; omega]
          exact (hc i).1 hi⟩
      change blkRV T (r3 + 3 * i.1 + 2, 1) ω₁ = blkRV T (r3 + 3 * i.1 + 2, 1) ω₂
      rw [blkRV_eq_iff]; funext j; have hj := (mem_boolSet _ j.1).1 j.2
      rw [blkMem_eq_dec, decide_eq_true_eq] at hj; dsimp only at hj
      have hjf : j.1 = ⟨r3 + 3 * i.1 + 2, hi_lt⟩ := Fin.ext (by dsimp only; omega)
      exact congrFun heq ⟨j.1, by rw [hjf]; exact hidx⟩
    · simp [hi]
  · intro heq; funext j; have hj := (mem_boolSet _ j.1).1 j.2
    rw [aeipVbFilter_def] at hj; dsimp only at hj; rw [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨⟨hge, hlt, hmod⟩, hok⟩ := hj
    have hlt_r3 : (j.1.1 - r3) / 3 < 4 * N + 1 := by dsimp [r3, aeipR3] at *; omega
    let i : Fin (4 * N + 1) := ⟨(j.1.1 - r3) / 3, hlt_r3⟩
    have hiS : i ∈ S := (hc i).2 (by simpa [i, r3, aeipR3] using hok)
    have hmi := congrFun heq i; simp only [maskRV_apply, hiS, ↓reduceIte, Option.some.injEq] at hmi
    have hEq : blkRV T (r3 + 3 * i.1 + 2, 1) ω₁ = blkRV T (r3 + 3 * i.1 + 2, 1) ω₂ := hmi
    rw [blkRV_eq_iff] at hEq
    have hjmem : j.1 ∈ boolSet nv (blkMem (r3 + 3 * i.1 + 2, 1)) := by
      refine (mem_boolSet _ _).2 ?_; rw [blkMem_eq_dec, decide_eq_true_eq]
      dsimp [i, r3, aeipR3] at *; omega
    exact congrFun hEq ⟨j.1, hjmem⟩

lemma W_eq_iff_proj_IsW {nv N : ℕ} (T : JointDiscreteTuple nv)
    (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsW N isConst wX wY)) ω₂ ↔
      aeipW T N isConst wX wY ω₁ = aeipW T N isConst wX wY ω₂ := by
  let r3 := aeipR3 isConst wX wY
  constructor
  · intro heq; funext i
    have hi_lt : r3 + 3 * i.1 < nv := by have := i.2; dsimp only [r3]; omega
    have hidx : (⟨r3 + 3 * i.1, hi_lt⟩ : Fin nv) ∈ boolSet nv (aeipIsW N isConst wX wY) := by
      refine (mem_boolSet _ _).2 ?_; rw [aeipIsW_def]; dsimp only; rw [decide_eq_true_eq]
      exact ⟨by dsimp [r3, aeipR3]; omega, by have := i.2; dsimp [r3, aeipR3]; omega,
        by dsimp [r3, aeipR3]; omega⟩
    change blkRV T (r3 + 3 * i.1, 1) ω₁ = blkRV T (r3 + 3 * i.1, 1) ω₂
    rw [blkRV_eq_iff]; funext j; have hj := (mem_boolSet _ j.1).1 j.2
    rw [blkMem_eq_dec, decide_eq_true_eq] at hj; dsimp only at hj
    have hjf : j.1 = ⟨r3 + 3 * i.1, hi_lt⟩ := Fin.ext (by dsimp only; omega)
    exact congrFun heq ⟨j.1, by rw [hjf]; exact hidx⟩
  · intro heq; funext j; have hj := (mem_boolSet _ j.1).1 j.2
    rw [aeipIsW_def] at hj; dsimp only at hj; rw [decide_eq_true_eq] at hj
    obtain ⟨hge, hlt, hmod⟩ := hj
    have hlt_r3 : (j.1.1 - r3) / 3 < 4 * N + 1 := by dsimp [r3, aeipR3] at *; omega
    let i : Fin (4 * N + 1) := ⟨(j.1.1 - r3) / 3, hlt_r3⟩
    have hwi : blkRV T (r3 + 3 * i.1, 1) ω₁ = blkRV T (r3 + 3 * i.1, 1) ω₂ := congrFun heq i
    rw [blkRV_eq_iff] at hwi
    have hjmem : j.1 ∈ boolSet nv (blkMem (r3 + 3 * i.1, 1)) := by
      refine (mem_boolSet _ _).2 ?_; rw [blkMem_eq_dec, decide_eq_true_eq]
      dsimp [i, r3, aeipR3] at *; omega
    exact congrFun hwi ⟨j.1, hjmem⟩

lemma VVbF_eq_iff_proj_IsVVbF {nv N : ℕ} (T : JointDiscreteTuple nv)
    (isConst : Bool) (wX wY : ℕ)
    (hreg4 : aeipR3 isConst wX wY + 3 * (4 * N + 1) ≤ nv)
    (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (aeipIsVVbF N isConst wX wY)) ω₁ =
        T.proj (boolSet nv (aeipIsVVbF N isConst wX wY)) ω₂ ↔
      (aeipV T N isConst wX wY ω₁, aeipVb T N isConst wX wY ω₁,
        aeipF T isConst wX wY ω₁) =
      (aeipV T N isConst wX wY ω₂, aeipVb T N isConst wX wY ω₂,
        aeipF T isConst wX wY ω₂) := by
  let r2 := aeipR2 isConst wX wY
  have h1 : boolSet nv (aeipIsVVbF N isConst wX wY) =
      boolSet nv (fun j ↦ blkMem (r2 + 1, 1) j ||
        aeipVFilter N isConst wX wY (fun _ ↦ true) j ||
        aeipVbFilter N isConst wX wY (fun _ ↦ true) j) := by
    refine boolSet_eq_of_forall fun j _ ↦ ?_; rw [Bool.eq_iff_iff]
    rw [aeipIsVVbF_def, aeipVFilter_def, aeipVbFilter_def, blkMem_eq_dec]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [r2, aeipR2]; simp only [and_true]; omega
  rw [h1, proj_union3_eq_iff, ← blkRV_eq_iff T (r2 + 1, 1),
    maskRV_eq_iff_proj_VFilter T isConst wX wY hreg4 Finset.univ (fun _ ↦ true)
      (fun _ ↦ by simp),
    maskRV_eq_iff_proj_VbFilter T isConst wX wY hreg4 Finset.univ (fun _ ↦ true)
      (fun _ ↦ by simp)]
  have hmV : ∀ a b, maskRV (aeipV T N isConst wX wY) Finset.univ a =
      maskRV (aeipV T N isConst wX wY) Finset.univ b ↔
      aeipV T N isConst wX wY a = aeipV T N isConst wX wY b := fun a b ↦ by
    constructor
    · intro h; funext i; have hi := congrFun h i
      simp only [maskRV_apply, Finset.mem_univ, ↓reduceIte, Option.some.injEq] at hi; exact hi
    · intro h; funext i; simp only [maskRV_apply, Finset.mem_univ, ↓reduceIte, h]
  have hmVb : ∀ a b, maskRV (aeipVb T N isConst wX wY) Finset.univ a =
      maskRV (aeipVb T N isConst wX wY) Finset.univ b ↔
      aeipVb T N isConst wX wY a = aeipVb T N isConst wX wY b := fun a b ↦ by
    constructor
    · intro h; funext i; have hi := congrFun h i
      simp only [maskRV_apply, Finset.mem_univ, ↓reduceIte, Option.some.injEq] at hi; exact hi
    · intro h; funext i; simp only [maskRV_apply, Finset.mem_univ, ↓reduceIte, h]
  rw [hmV, hmVb]; simp only [Prod.mk.injEq, aeipF_eq]; tauto

lemma proj_aeipEHas_eq_iff {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (wX wY : ℕ) (u1 u2 u3 u4 u5 : Bool) (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (aeipEHas isConst wX wY u1 u2 u3 u4 u5)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY u1 u2 u3 u4 u5)) ω₂ ↔
      (u1 = true → aeipX1 T isConst wX ω₁ = aeipX1 T isConst wX ω₂) ∧
      (u2 = true → aeipX2 T isConst wX ω₁ = aeipX2 T isConst wX ω₂) ∧
      (u3 = true → aeipY1 T isConst wX wY ω₁ = aeipY1 T isConst wX wY ω₂) ∧
      (u4 = true → aeipY2 T isConst wX wY ω₁ = aeipY2 T isConst wX wY ω₂) ∧
      (u5 = true → aeipZ T isConst wX wY ω₁ = aeipZ T isConst wX wY ω₂) := by
  let xW := aeipXW isConst wX; let yW := aeipYW isConst wY; let r1 := 6 * xW; let r2 := r1 + 6 * yW
  let p1 := fun j ↦ u1 && blkMem (0, xW) j; let p2 := fun j ↦ u2 && blkMem (xW, xW) j
  let p3 := fun j ↦ u3 && blkMem (r1, yW) j; let p4 := fun j ↦ u4 && blkMem (r1 + yW, yW) j
  let p5 := fun j ↦ u5 && blkMem (r2 + 2, 1) j
  have he : boolSet nv (aeipEHas isConst wX wY u1 u2 u3 u4 u5) =
      boolSet nv (fun j ↦ (p1 j || p2 j || p3 j || p4 j) || p5 j) :=
    boolSet_eq_of_forall fun _ _ ↦ by rw [aeipEHas_def]
  have hsub : ∀ (u : Bool) (b : Blk),
      (T.proj (boolSet nv (fun j ↦ u && blkMem b j)) ω₁ =
        T.proj (boolSet nv (fun j ↦ u && blkMem b j)) ω₂) ↔
      (u = true → blkRV T b ω₁ = blkRV T b ω₂) := fun u b ↦ by
    cases u
    · have hz : boolSet nv (fun j ↦ false && blkMem b j) = ∅ := by
        rw [← boolSet_false nv]; exact boolSet_eq_of_forall fun _ _ ↦ rfl
      rw [hz]; exact iff_of_true (Subsingleton.elim _ _) (fun h ↦ by cases h)
    · have ht : boolSet nv (fun j ↦ true && blkMem b j) = boolSet nv (blkMem b) :=
        boolSet_eq_of_forall fun _ _ ↦ by simp
      rw [ht, blkRV_eq_iff]; exact ⟨fun h _ ↦ h, fun h ↦ h rfl⟩
  rw [he, proj_union_eq_iff, proj_union4_eq_iff, hsub u1 _, hsub u2 _, hsub u3 _, hsub u4 _,
    hsub u5 _, aeipX1_eq, aeipX2_eq, aeipY1_eq, aeipY2_eq, aeipZ_eq]
  dsimp only [aeipR1, aeipR2, xW, yW, r1, r2]; tauto

lemma proj_aeipEHas_11111 {nv : ℕ} (T : JointDiscreteTuple nv) (isConst : Bool)
    (wX wY : ℕ) (ω₁ ω₂ : Fin T.cardΩ) :
    T.proj (boolSet nv (aeipEHas isConst wX wY true true true true true)) ω₁ =
        T.proj (boolSet nv (aeipEHas isConst wX wY true true true true true)) ω₂ ↔
      (aeipX1 T isConst wX ω₁, aeipX2 T isConst wX ω₁, aeipY1 T isConst wX wY ω₁,
       aeipY2 T isConst wX wY ω₁, aeipZ T isConst wX wY ω₁) =
      (aeipX1 T isConst wX ω₂, aeipX2 T isConst wX ω₂, aeipY1 T isConst wX wY ω₂,
       aeipY2 T isConst wX wY ω₂, aeipZ T isConst wX wY ω₂) := by
  rw [proj_aeipEHas_eq_iff]; simp only [true_implies, Prod.mk.injEq]

end BlockEqIff

section PremBitDecoders

lemma aeipPremBit_lt49 (D : TilingSystem) (isConst : Bool) (wX wY t s j : ℕ)
    (ht : t < 49) :
    aeipPremBit D isConst wX wY t s j = aeipPreambleBit isConst wX wY t s j := by
  rw [aeipPremBit_def]; dsimp only; rw [ite_eq_left ht]

lemma aeipPreambleBit_lt24 (isConst : Bool) (wX wY k t s j : ℕ) (hk : k < 4) (ht : t < 6) :
    let xW := aeipXW isConst wX; let yW := aeipYW isConst wY; let r1 := 6 * xW
    aeipPreambleBit isConst wX wY (6 * k + t) s j =
      if k = 0 then triplePredHas (0, xW) (2 * xW, xW) (3 * xW, xW) t s j
      else if k = 1 then triplePredHas (xW, xW) (4 * xW, xW) (5 * xW, xW) t s j
      else if k = 2 then triplePredHas (r1, yW) (r1 + 2 * yW, yW) (r1 + 3 * yW, yW) t s j
      else triplePredHas (r1 + yW, yW) (r1 + 4 * yW, yW) (r1 + 5 * yW, yW) t s j := by
  intro xW yW r1
  rw [aeipPreambleBit_def]; dsimp only [xW, yW, r1]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [ite_eq_left (by omega), ite_eq_left rfl, Nat.mul_zero, Nat.zero_add]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      show 6 * 1 + t - 6 = t by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      show 6 * 2 + t - 12 = t by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show 6 * 3 + t - 18 = t by omega]

lemma aeipPreambleBit_t24_36 (isConst : Bool) (wX wY t s j : ℕ) (h1 : 24 ≤ t) (h2 : t ≤ 36) :
    let xW := aeipXW isConst wX; let yW := aeipYW isConst wY
    let r1 := 6 * xW; let r2 := r1 + 6 * yW
    let blkX1 : Blk := (0, xW); let blkX2 : Blk := (xW, xW)
    let blkY1 : Blk := (r1, yW); let blkY2 : Blk := (r1 + yW, yW)
    let blkZ : Blk := (r2 + 2, 1); let blkUX : Blk := (r2 + 3, 1); let blkUY : Blk := (r2 + 4, 1)
    aeipPreambleBit isConst wX wY t s j =
      if t = 24 then if s = 0 then blkMem blkX1 j else if s = 1 then blkMem blkUX j else false
      else if t = 25 then if s = 0 then blkMem blkX2 j else if s = 1 then blkMem blkUX j else false
      else if t = 26 then
        if s < 2 then blkMem blkX1 j else blkMem blkX2 j || blkMem blkUX j
      else if t = 27 then
        if s < 2 then blkMem blkX2 j else blkMem blkX1 j || blkMem blkUX j
      else if t = 28 then
        if s < 2 then blkMem blkUX j else blkMem blkX1 j || blkMem blkX2 j
      else if t = 29 then if s = 0 then blkMem blkY1 j else if s = 1 then blkMem blkUY j else false
      else if t = 30 then if s = 0 then blkMem blkY2 j else if s = 1 then blkMem blkUY j else false
      else if t = 31 then
        if s < 2 then blkMem blkY1 j else blkMem blkY2 j || blkMem blkUY j
      else if t = 32 then
        if s < 2 then blkMem blkY2 j else blkMem blkY1 j || blkMem blkUY j
      else if t = 33 then
        if s < 2 then blkMem blkUY j else blkMem blkY1 j || blkMem blkY2 j
      else if t = 34 then
        if s = 0 then blkMem blkX1 j || blkMem blkX2 j || blkMem blkY1 j || blkMem blkY2 j
        else if s = 1 then blkMem blkZ j else false
      else if t = 35 then
        if s = 0 then blkMem blkX1 j || blkMem blkX2 j || blkMem blkZ j
        else if s = 1 then blkMem blkY1 j || blkMem blkY2 j else false
      else
        if s = 0 then blkMem blkY1 j || blkMem blkY2 j || blkMem blkZ j
        else if s = 1 then blkMem blkX1 j || blkMem blkX2 j else false := by
  intro xW yW r1 r2 blkX1 blkX2 blkY1 blkY2 blkZ blkUX blkUY
  rw [aeipPreambleBit_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  rcases (by omega : t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 ∨
      t = 31 ∨ t = 32 ∨ t = 33 ∨ t = 34 ∨ t = 35 ∨ t = 36) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte] <;> rfl

lemma aeipPreambleBit_t37 (isConst : Bool) (wX wY t s j : ℕ) (ht : t < 12) :
    let r2 := aeipR2 isConst wX wY
    aeipPreambleBit isConst wX wY (37 + t) s j =
      unifEqPredHas isConst 2 (r2 + 1, 1) (r2, 1) (r2 + 6) t s j := by
  intro r2
  rw [aeipPreambleBit_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [show 37 + t - 37 = t by omega]; rfl

lemma aeipPremBit_fixed (D : TilingSystem) (isConst : Bool) (wX wY t s j : ℕ)
    (h1 : 49 ≤ t) (h2 : t ≤ 53) :
    let N := D.numTiles; let r2 := aeipR2 isConst wX wY
    aeipPremBit D isConst wX wY t s j =
      if t = 49 then if s = 0 then aeipIsW N isConst wX wY j
        else if s = 1 then blkMem (r2 + 1, 1) j || blkMem (r2 + 5, 1) j else false
      else if t = 50 then if s < 2 then aeipIsW N isConst wX wY j
        else aeipEHas isConst wX wY true true true true true j
      else if t = 51 then if s = 0 then aeipIsVVbF N isConst wX wY j
        else if s = 1 then aeipEHas isConst wX wY true true true true true j
        else aeipIsW N isConst wX wY j
      else if t = 52 then if s < 2 then blkMem (r2 + 1, 1) j
        else aeipVFilter N isConst wX wY (fun _ ↦ true) j || aeipIsW N isConst wX wY j
      else if s < 2 then blkMem (r2 + 1, 1) j
        else aeipVbFilter N isConst wX wY (fun _ ↦ true) j || aeipIsW N isConst wX wY j := by
  intro N r2
  rw [aeipPremBit_def]; dsimp only; rw [ite_eq_right (by omega)]
  rcases (by omega : t = 49 ∨ t = 50 ∨ t = 51 ∨ t = 52 ∨ t = 53) with
    rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reduceEqDiff, ↓reduceIte] <;> rfl

lemma aeipPremBit_c0 (D : TilingSystem) (isConst : Bool) (wX wY idx sub s j : ℕ)
    (hidx : idx < 4 * D.numTiles + 1) (hsub : sub < 2) :
    let r2 := aeipR2 isConst wX wY; let r3 := aeipR3 isConst wX wY
    aeipPremBit D isConst wX wY (54 + (2 * idx + sub)) s j =
      if sub = 0 then
        if s < 2 then blkMem (r3 + 3 * idx + 1, 1) j || blkMem (r3 + 3 * idx + 2, 1) j
        else blkMem (r3 + 3 * idx, 1) j || blkMem (r2 + 1, 1) j
      else if s = 0 then blkMem (r3 + 3 * idx + 1, 1) j
      else if s = 1 then blkMem (r3 + 3 * idx + 2, 1) j else blkMem (r3 + 3 * idx, 1) j := by
  intro r2 r3
  rw [aeipPremBit_def]; dsimp only
  have ht0 : 54 + (2 * idx + sub) < 54 + 2 * (4 * D.numTiles + 1) := by omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht0]
  have hdiv : (54 + (2 * idx + sub) - 54) / 2 = idx := by omega
  have hmod : (54 + (2 * idx + sub) - 54) % 2 = sub := by omega
  rw [hdiv, hmod]
  by_cases hs : sub = 0
  · rw [ite_eq_left hs, ite_eq_left hs]; rfl
  · rw [ite_eq_right hs, ite_eq_right hs]; rfl

lemma aeipPremBit_c1 (D : TilingSystem) (isConst : Bool) (wX wY : ℕ) (neg : Bool)
    (i l : Fin (4 * D.numTiles)) (hil : i < l) (s j : ℕ) :
    let N := D.numTiles; let k := 4 * N; let r2 := aeipR2 isConst wX wY; let c1 := 54 + 2 * (k + 1)
    aeipPremBit D isConst wX wY (c1 + (if neg then k * k + (i.1 * k + l.1) else i.1 * k + l.1))
        s j =
      if s < 2 then blkMem (r2 + 1, 1) j
      else if neg then
        aeipVFilter N isConst wX wY (fun x ↦ decide (x = k)) j ||
        aeipVbFilter N isConst wX wY (fun x ↦ decide (x = i.1 ∨ x = l.1)) j ||
        aeipIsW N isConst wX wY j
      else
        aeipVFilter N isConst wX wY (fun x ↦ decide (x = i.1 ∨ x = l.1)) j ||
        aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k)) j ||
        aeipIsW N isConst wX wY j := by
  intro N k r2 c1
  have hk_pos : 0 < k := by have := i.2; omega
  have hij : i.1 * k + l.1 < k * k := by
    calc i.1 * k + l.1 < i.1 * k + k := Nat.add_lt_add_left l.2 _
      _ = (i.1 + 1) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k i.2
  rw [aeipPremBit_def]; dsimp only [c1, k, N]
  have hge1 : ¬ (54 + 2 * (4 * D.numTiles + 1) +
      if neg then 4 * D.numTiles * (4 * D.numTiles) + (i.1 * (4 * D.numTiles) + l.1)
      else i.1 * (4 * D.numTiles) + l.1) < 54 + 2 * (4 * D.numTiles + 1) := by omega
  have hlt2 : (54 + 2 * (4 * D.numTiles + 1) +
      if neg then 4 * D.numTiles * (4 * D.numTiles) + (i.1 * (4 * D.numTiles) + l.1)
      else i.1 * (4 * D.numTiles) + l.1) <
      54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) := by
    rw [show 2 * (4 * D.numTiles) * (4 * D.numTiles) =
      4 * D.numTiles * (4 * D.numTiles) + 4 * D.numTiles * (4 * D.numTiles) by ring]
    dsimp only [k, N] at hij
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right hge1, ite_eq_left hlt2]
  dsimp only [k, N] at hij
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hsub1 : (54 + 2 * (4 * D.numTiles + 1) + (i.1 * (4 * D.numTiles) + l.1)) -
        (54 + 2 * (4 * D.numTiles + 1)) = i.1 * (4 * D.numTiles) + l.1 :=
      Nat.add_sub_cancel_left _ _
    have hnot : ¬ (4 * D.numTiles * (4 * D.numTiles) ≤ i.1 * (4 * D.numTiles) + l.1) := by omega
    have hdiv : (i.1 * (4 * D.numTiles) + l.1) / (4 * D.numTiles) = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt l.2, Nat.add_zero]
    have hmod : (i.1 * (4 * D.numTiles) + l.1) % (4 * D.numTiles) = l.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l.2]
    rw [hsub1]
    simp only [hnot, ↓reduceIte]
    rw [hdiv, hmod, ite_eq_left (show i.1 < l.1 from hil)]; rfl
  · have hsub1 : (54 + 2 * (4 * D.numTiles + 1) +
        (4 * D.numTiles * (4 * D.numTiles) + (i.1 * (4 * D.numTiles) + l.1))) -
        (54 + 2 * (4 * D.numTiles + 1)) =
        4 * D.numTiles * (4 * D.numTiles) + (i.1 * (4 * D.numTiles) + l.1) :=
      Nat.add_sub_cancel_left _ _
    have hle : 4 * D.numTiles * (4 * D.numTiles) ≤
        4 * D.numTiles * (4 * D.numTiles) + (i.1 * (4 * D.numTiles) + l.1) :=
      Nat.le_add_right _ _
    have hdiv : (i.1 * (4 * D.numTiles) + l.1) / (4 * D.numTiles) = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt l.2, Nat.add_zero]
    have hmod : (i.1 * (4 * D.numTiles) + l.1) % (4 * D.numTiles) = l.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt l.2]
    rw [hsub1]
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hdiv, hmod, ite_eq_left (show i.1 < l.1 from hil)]; rfl

lemma aeipPremBit_c2 (D : TilingSystem) (isConst : Bool) (wX wY idx t s j : ℕ)
    (hidx : idx < 4 * D.numTiles + 4) (ht : t < unifKPrems 1 2 3 2) :
    let k := 4 * D.numTiles; let r2 := aeipR2 isConst wX wY
    let r4 := r2 + 9 + 3 * (k + 1); let pU2 := unifKPrems 1 2 3 2
    let c2 := 54 + 2 * (k + 1) + 2 * k * k
    let target : Blk := if idx = 0 then (r2 + 3, 1) else if idx = 1 then (r2 + 4, 1)
      else if idx = 2 then (r2 + 2, 1) else (r2 + 9 + 3 * (idx - 3), 1)
    aeipPremBit D isConst wX wY (c2 + idx * pU2 + t) s j =
      unifKPredHas isConst 2 1 2 3 2 (r2, 1) target
        (r4 + idx * unifKVars isConst 2 1 2 3 2) t s j := by
  intro k r2 r4 pU2 c2 target
  have hp : 0 < pU2 := unifKPrems_pos 1 2 3 2
  have hmul : idx * pU2 + pU2 ≤ (k + 4) * pU2 := by
    have := Nat.mul_le_mul_right pU2 hidx; rw [Nat.succ_mul] at this; exact this
  rw [aeipPremBit_def]; dsimp only [c2, k, pU2] at hmul ⊢
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hq : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      idx * unifKPrems 1 2 3 2 + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles))) /
      unifKPrems 1 2 3 2 = idx := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        idx * unifKPrems 1 2 3 2 + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles)) =
        t + idx * unifKPrems 1 2 3 2 by omega,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hr : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      idx * unifKPrems 1 2 3 2 + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles))) %
      unifKPrems 1 2 3 2 = t := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        idx * unifKPrems 1 2 3 2 + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles)) =
        t + idx * unifKPrems 1 2 3 2 by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [hq, hr]; rfl

lemma aeipPremBit_c3 (D : TilingSystem) (isConst : Bool) (wX wY idx t s j : ℕ)
    (hidx : idx < 2 * (4 * D.numTiles + 1)) (ht : t < flipPrems) :
    let k := 4 * D.numTiles; let r2 := aeipR2 isConst wX wY
    let r5 := r2 + 9 + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2
    let pU2 := unifKPrems 1 2 3 2
    let c3 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * pU2
    let target : Blk :=
      if idx % 2 = 0 then (r2 + 9 + 3 * (idx / 2) + 1, 1) else (r2 + 9 + 3 * (idx / 2) + 2, 1)
    aeipPremBit D isConst wX wY (c3 + idx * flipPrems + t) s j =
      flipPredHas isConst (r2, 1) (r2 + 1, 1) (r2 + 5, 1)
        target (r5 + idx * flipVars isConst) t s j := by
  intro k r2 r5 pU2 c3 target
  have hp : 0 < flipPrems := by rw [flipPrems_val]; omega
  have hmul : idx * flipPrems + flipPrems ≤ 2 * (k + 1) * flipPrems := by
    have := Nat.mul_le_mul_right flipPrems hidx; rw [Nat.succ_mul] at this; exact this
  rw [aeipPremBit_def]; dsimp only [c3, k, pU2] at hmul ⊢
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  have hq : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + idx * flipPrems + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2)) / flipPrems = idx := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + idx * flipPrems + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2) = t + idx * flipPrems by omega,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hr : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + idx * flipPrems + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2)) % flipPrems = t := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + idx * flipPrems + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2) = t + idx * flipPrems by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [hq, hr]; rfl

lemma aeipPremBit_c4 (D : TilingSystem) (isConst : Bool) (wX wY idx t s j : ℕ)
    (hidx : idx < 4) (ht : t < satBasePrems 1 2 3 2) :
    let N := D.numTiles; let k := 4 * N; let r2 := aeipR2 isConst wX wY
    let r6 := r2 + 9 + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2 +
      2 * (k + 1) * flipVars isConst
    let c4 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * unifKPrems 1 2 3 2 +
      2 * (k + 1) * flipPrems
    let eHas :=
      if idx = 0 then aeipEHas isConst wX wY true true true false true
      else if idx = 1 then aeipEHas isConst wX wY true true false true true
      else if idx = 2 then aeipEHas isConst wX wY true false true true true
      else aeipEHas isConst wX wY false true true true true
    aeipPremBit D isConst wX wY (c4 + idx * satBasePrems 1 2 3 2 + t) s j =
      satBasePredHas isConst 2 1 2 3 2 (r2, 1) (r2 + 1, 1) eHas
        (aeipVFilter N isConst wX wY (fun x ↦ decide (x = k))) (fun _ ↦ false)
        (r6 + idx * satBaseVars isConst 2 1 2 3 2) t s j := by
  intro N k r2 r6 c4 eHas
  let pS2 := satBasePrems 1 2 3 2
  have hp : 0 < pS2 := satBasePrems_pos 1 2 3 2
  have hmul : idx * pS2 + pS2 ≤ 4 * pS2 := by
    have := Nat.mul_le_mul_right pS2 hidx; rw [Nat.succ_mul] at this; exact this
  rw [aeipPremBit_def]; dsimp only [c4, k, N, pS2] at hmul ⊢
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]
  have hq : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      idx * satBasePrems 1 2 3 2 + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems)) /
      satBasePrems 1 2 3 2 = idx := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        idx * satBasePrems 1 2 3 2 + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems) =
        t + idx * satBasePrems 1 2 3 2 by omega,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hr : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      idx * satBasePrems 1 2 3 2 + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems)) %
      satBasePrems 1 2 3 2 = t := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        idx * satBasePrems 1 2 3 2 + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems) =
        t + idx * satBasePrems 1 2 3 2 by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [hq, hr]; rfl

lemma aeipPremBit_c5 (D : TilingSystem) (isConst : Bool) (wX wY idx t s j : ℕ)
    (hidx : idx < 8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) (ht : t < satBasePrems 3 2 5 3) :
    let N := D.numTiles; let k := 4 * N; let r2 := aeipR2 isConst wX wY
    let r7 := r2 + 9 + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2 +
      2 * (k + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2
    let c5 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * unifKPrems 1 2 3 2 +
      2 * (k + 1) * flipPrems + 4 * satBasePrems 1 2 3 2
    let off := r7 + idx * satBaseVars isConst 3 3 2 5 3
    aeipPremBit D isConst wX wY (c5 + idx * satBasePrems 3 2 5 3 + t) s j =
      (if idx < 8 * k * k then
        let isH := 4 * k * k ≤ idx; let idx' := if isH then idx - 4 * k * k else idx
        let j₁ := idx' / (4 * k); let j₂ := (idx' / 4) % k; let side := idx' % 4
        let active := if isH then !isHorizGroupPair (j₁ % 4) (j₂ % 4)
          else !isVertGroupPair (j₁ % 4) (j₂ % 4)
        if active then
          let c2Has := fun x : ℕ ↦ decide (x ≠ j₁ ∧ x ≠ j₂)
          let sHas := if side < 2 then fun _ ↦ false else aeipVFilter N isConst wX wY c2Has
          let sbHas := if side < 2 then aeipVbFilter N isConst wX wY c2Has else fun _ ↦ false
          let eHas :=
            if isH then
              if side % 2 = 0 then aeipEHas isConst wX wY true false true true true
              else aeipEHas isConst wX wY false true true true true
            else
              if side % 2 = 0 then aeipEHas isConst wX wY true true true false true
              else aeipEHas isConst wX wY true true false true true
          satBasePredHas isConst 3 3 2 5 3 (r2, 1) (r2 + 1, 1) eHas sHas sbHas off t s j
        else false
      else
        let neg := idx = 8 * k * k + 1
        let sHas := if neg then aeipVFilter N isConst wX wY (fun x ↦ decide (x = k))
          else fun _ ↦ false
        let sbHas := if neg then fun _ ↦ false
          else aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k))
        satBasePredHas isConst 3 3 2 5 3 (r2, 1) (r2 + 1, 1)
          (aeipEHas isConst wX wY true true true true false) sHas sbHas off t s j) := by
  intro N k r2 r7 c5 off
  let pS3 := satBasePrems 3 2 5 3
  have hp : 0 < pS3 := satBasePrems_pos 3 2 5 3
  have hmul : idx * pS3 + pS3 ≤ (8 * k * k + 2) * pS3 := by
    have := Nat.mul_le_mul_right pS3 hidx; rw [Nat.succ_mul] at this; exact this
  rw [aeipPremBit_def]; dsimp only [c5, k, N, pS3] at hmul ⊢
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hq : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2 + idx * satBasePrems 3 2 5 3 + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2)) / satBasePrems 3 2 5 3 = idx := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        4 * satBasePrems 1 2 3 2 + idx * satBasePrems 3 2 5 3 + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        4 * satBasePrems 1 2 3 2) = t + idx * satBasePrems 3 2 5 3 by omega,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hr : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2 + idx * satBasePrems 3 2 5 3 + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2)) % satBasePrems 3 2 5 3 = t := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        4 * satBasePrems 1 2 3 2 + idx * satBasePrems 3 2 5 3 + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        4 * satBasePrems 1 2 3 2) = t + idx * satBasePrems 3 2 5 3 by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [hq, hr]; rfl

lemma aeipPremBit_c6 (D : TilingSystem) (isConst : Bool) (wX wY idx t s j : ℕ)
    (ht : t < satBasePrems 114 17 47 7) :
    let N := D.numTiles; let k := 4 * N; let r2 := aeipR2 isConst wX wY
    let r8 := r2 + 9 + 3 * (k + 1) + (k + 4) * unifKVars isConst 2 1 2 3 2 +
      2 * (k + 1) * flipVars isConst + 4 * satBaseVars isConst 2 1 2 3 2 +
      (8 * k * k + 2) * satBaseVars isConst 3 3 2 5 3
    let c6 := 54 + 2 * (k + 1) + 2 * k * k + (k + 4) * unifKPrems 1 2 3 2 +
      2 * (k + 1) * flipPrems + 4 * satBasePrems 1 2 3 2 +
      (8 * k * k + 2) * satBasePrems 3 2 5 3
    let block := idx / (2 * N ^ 4); let rem := idx % (2 * N ^ 4)
    let q := rem / 2; let neg := rem % 2 = 1
    let t0 := q / N ^ 3; let t1 := (q / N ^ 2) % N; let t2 := (q / N) % N; let t3 := q % N
    let active : Bool :=
      if h0 : t0 < N then if h1 : t1 < N then if h2 : t2 < N then if h3 : t3 < N then
        if block = 0 then !inD11Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
        else if block = 1 then !inD12Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
        else !inD21Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
      else false else false else false else false
    aeipPremBit D isConst wX wY (c6 + idx * satBasePrems 114 17 47 7 + t) s j =
      (if active then
        let c4Has := fun x : ℕ ↦
          decide (x ≠ 4 * t0 ∧ x ≠ 4 * t1 + 1 ∧ x ≠ 4 * t2 + 2 ∧ x ≠ 4 * t3 + 3)
        let sHas := if neg then aeipVFilter N isConst wX wY c4Has else fun _ ↦ false
        let sbHas := if neg then fun _ ↦ false else aeipVbFilter N isConst wX wY c4Has
        let eHas :=
          if block = 0 then aeipEHas isConst wX wY true false true false true
          else if block = 1 then aeipEHas isConst wX wY true false false true true
          else aeipEHas isConst wX wY false true true false true
        satBasePredHas isConst 105 114 17 47 7 (r2, 1) (r2 + 1, 1) eHas sHas sbHas
          (r8 + idx * satBaseVars isConst 105 114 17 47 7) t s j
      else false) := by
  intro N k r2 r8 c6 block rem q neg t0 t1 t2 t3 active
  let pS105 := satBasePrems 114 17 47 7
  have hp : 0 < pS105 := satBasePrems_pos 114 17 47 7
  rw [aeipPremBit_def]; dsimp only [c6, k, N, pS105]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hq : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2 +
      (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBasePrems 3 2 5 3 +
      idx * satBasePrems 114 17 47 7 + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2 +
      (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBasePrems 3 2 5 3)) /
      satBasePrems 114 17 47 7 = idx := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        4 * satBasePrems 1 2 3 2 +
        (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBasePrems 3 2 5 3 +
        idx * satBasePrems 114 17 47 7 + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        4 * satBasePrems 1 2 3 2 +
        (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBasePrems 3 2 5 3) =
        t + idx * satBasePrems 114 17 47 7 by omega,
      Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hr : (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2 +
      (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBasePrems 3 2 5 3 +
      idx * satBasePrems 114 17 47 7 + t -
      (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
      (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
      4 * satBasePrems 1 2 3 2 +
      (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBasePrems 3 2 5 3)) %
      satBasePrems 114 17 47 7 = t := by
    rw [show 54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        4 * satBasePrems 1 2 3 2 +
        (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBasePrems 3 2 5 3 +
        idx * satBasePrems 114 17 47 7 + t -
        (54 + 2 * (4 * D.numTiles + 1) + 2 * (4 * D.numTiles) * (4 * D.numTiles) +
        (4 * D.numTiles + 4) * unifKPrems 1 2 3 2 + 2 * (4 * D.numTiles + 1) * flipPrems +
        4 * satBasePrems 1 2 3 2 +
        (8 * (4 * D.numTiles) * (4 * D.numTiles) + 2) * satBasePrems 3 2 5 3) =
        t + idx * satBasePrems 114 17 47 7 by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [hq, hr]; rfl

lemma aeipConclBit_lt2 (N tIdx : ℕ) (isConst : Bool) (wX wY s j : ℕ) (hs : s < 2) :
    aeipConclBit N tIdx isConst wX wY s j = blkMem (aeipR2 isConst wX wY + 1, 1) j := by
  rw [aeipConclBit_def]; dsimp only
  rw [ite_eq_left hs, blkMem_eq_dec, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  dsimp [aeipR2]; omega

lemma aeipConclBit_ge2 (N tIdx : ℕ) (isConst : Bool) (wX wY s j : ℕ) (hs : 2 ≤ s) :
    aeipConclBit N tIdx isConst wX wY s j =
      (aeipIsW N isConst wX wY j ||
       aeipVFilter N isConst wX wY (fun x ↦ decide (x = 4 * tIdx)) j ||
       aeipVbFilter N isConst wX wY (fun x ↦ decide (x ≠ 4 * tIdx)) j) := by
  rw [aeipConclBit_def]; dsimp only; rw [ite_eq_right (by omega)]

end PremBitDecoders

section CardinalityAndEnt

private lemma aeipXW_false (wX : ℕ) : aeipXW false wX = 1 := by
  rw [aeipXW_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
private lemma aeipXW_true (wX : ℕ) : aeipXW true wX = wX := by
  rw [aeipXW_eq]; simp only [↓reduceIte]
private lemma aeipYW_false (wY : ℕ) : aeipYW false wY = 1 := by
  rw [aeipYW_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
private lemma aeipYW_true (wY : ℕ) : aeipYW true wY = wY := by
  rw [aeipYW_eq]; simp only [↓reduceIte]

private lemma aeipBoundAt_r2_to_r4 (N m n : ℕ) (isConst : Bool) (wX wY j : ℕ)
    (h1 : aeipR2 isConst wX wY ≤ j) (h2 : j < aeipR3 isConst wX wY + 3 * (4 * N + 1)) :
    aeipBoundAt N m n isConst wX wY j = 2 := by
  rw [aeipBoundAt_def]; cases isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp [aeipR2, aeipR3] at h1 h2
    rw [aeipXW_false, aeipYW_false] at h1 h2 ⊢
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  · simp only [↓reduceIte]

lemma supportCardRV_blk1_le_two {nv N m n : ℕ} (T : JointDiscreteTuple nv)
    (isConst : Bool) (wX wY : ℕ)
    (hB : ∀ j : Fin nv, T.supportCard j ≤ aeipBoundAt N m n isConst wX wY j.1)
    {j : ℕ} (hj : j < nv)
    (h1 : aeipR2 isConst wX wY ≤ j) (h2 : j < aeipR3 isConst wX wY + 3 * (4 * N + 1)) :
    supportCardRV T.pmf (blkRV T (j, 1)) ≤ 2 := by
  rw [supportCardRV_blkRV_eq]
  refine (supportCardRV_blk_le_bound T
    (fun i ↦ aeipBoundAt N m n isConst wX wY i.1) hB j hj).trans ?_
  exact le_of_eq (aeipBoundAt_r2_to_r4 N m n isConst wX wY j h1 h2)

lemma supportCardRV_aeipX1_le {N m n : ℕ} (isConst : Bool) (wX wY : ℕ)
    (T : JointDiscreteTuple (aeipNumVars N isConst wX wY))
    (hB : ∀ j, T.supportCard j ≤ aeipBoundAt N m n isConst wX wY j.1) :
    supportCardRV T.pmf (aeipX1 T isConst wX) ≤ if isConst then 2 ^ wX else m := by
  rw [aeipX1_eq, supportCardRV_blkRV_eq]
  cases isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : 0 < aeipNumVars N false wX wY := by rw [aeipNumVars_eq]; omega
    refine (supportCardRV_blk_le_bound T _ hB 0 hlt).trans (le_of_eq ?_)
    rw [aeipBoundAt_def]; simp only [Bool.false_eq_true, ↓reduceIte, aeipXW_false]
    rw [ite_eq_left (by omega)]
  · simp only [↓reduceIte]
    refine supportCardRV_blk_le_two_pow T (b := (0, wX))
      (by rw [aeipNumVars_eq, aeipXW_true]; omega) fun j _ ↦ ?_
    refine (hB j).trans (le_of_eq ?_); rw [aeipBoundAt_def]; simp only [↓reduceIte]

lemma supportCardRV_aeipY1_le {N m n : ℕ} (isConst : Bool) (wX wY : ℕ)
    (T : JointDiscreteTuple (aeipNumVars N isConst wX wY))
    (hB : ∀ j, T.supportCard j ≤ aeipBoundAt N m n isConst wX wY j.1) :
    supportCardRV T.pmf (aeipY1 T isConst wX wY) ≤ if isConst then 2 ^ wY else n := by
  rw [aeipY1_eq, aeipR1, supportCardRV_blkRV_eq]
  cases isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : 6 * 1 < aeipNumVars N false wX wY := by
      rw [aeipNumVars_eq, aeipXW_false]; omega
    refine (supportCardRV_blk_le_bound T _ hB (6 * 1) hlt).trans (le_of_eq ?_)
    rw [aeipBoundAt_def]; simp only [Bool.false_eq_true, ↓reduceIte, aeipXW_false, aeipYW_false]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · simp only [↓reduceIte]
    refine supportCardRV_blk_le_two_pow T (b := (6 * wX, wY))
      (by rw [aeipNumVars_eq, aeipXW_true, aeipYW_true]; omega) fun j _ ↦ ?_
    refine (hB j).trans (le_of_eq ?_); rw [aeipBoundAt_def]; simp only [↓reduceIte]

lemma condEntropyBits_eq_zero_of_supportCardRV_le_one {Ω α β : Type*} [Fintype Ω]
    [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (h : supportCardRV p X ≤ 1) : condEntropyBits p X Y = 0 := by
  classical
  rw [supportCardRV_def] at h
  have hconst : ∀ ω₁ ∈ p.support, ∀ ω₂ ∈ p.support, X ω₁ = X ω₂ := by
    intro ω₁ h1 ω₂ h2
    refine Finset.card_le_one.1 h (X ω₁) ?_ (X ω₂) ?_
    · exact (@Finset.mem_image Ω α (Classical.decEq α) _ _ _).2
        ⟨ω₁, (@Finset.mem_filter Ω _ (fun ω ↦ Classical.propDecidable _) Finset.univ ω₁).2
          ⟨Finset.mem_univ _, (p.mem_support_iff ω₁).1 h1⟩, rfl⟩
    · exact (@Finset.mem_image Ω α (Classical.decEq α) _ _ _).2
        ⟨ω₂, (@Finset.mem_filter Ω _ (fun ω ↦ Classical.propDecidable _) Finset.univ ω₂).2
          ⟨Finset.mem_univ _, (p.mem_support_iff ω₂).1 h2⟩, rfl⟩
  obtain ⟨ω₀, hω₀⟩ := p.support_nonempty
  exact (condEntropyBits_eq_zero_iff_exists_fun p X Y).2
    ⟨fun _ ↦ X ω₀, fun ω hω ↦ hconst ω hω ω₀ hω₀⟩

end CardinalityAndEnt

end Papers.arxiv_2408_02550
