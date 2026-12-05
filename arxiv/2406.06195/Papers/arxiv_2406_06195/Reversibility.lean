module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov, Sh. B. Redjepov, J. B.
   Usmonov, "2D Moore CA with new boundary conditions and its reversibility", arXiv:2406.06195,
   https://arxiv.org/abs/2406.06195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2406_06195.BlockRank
public import Papers.arxiv_2406_06195.Dynamics
public import Papers.arxiv_2406_06195.RuleMatrices

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Reversibility, Rank Criteria, and Garden of Eden for 2D Moore Cellular Automata

This module formalizes Section 5 of Omirov–Redjepov–Usmonov (`arXiv:2406.06195`,
`Aritcle.tex`) under standard Lean axioms.

## Main declarations

* `IsReversible`, `IsGardenOfEden`: bijectivity of `mooreStep` and absence of preimages, with
  equivalences to invertibility, nonzero determinant, full rank, and surjectivity of `ruleMatrix`.
* `phiSubSeq`, `ruleMatrix_phiBC_eq_upperSuperBlockTridiag`, `rank_ruleMatrix_phiBC`,
  `isReversible_phiBC_iff_rank_schurElim`: rank reduction and reversibility criteria for
  `ruleMatrix m n phiBC w`.
* `blockB1_eq_reflexRightTridiag`, `blockA1_sub_one_eq_reflexRightTridiag`,
  `det_blockB1_of_se_zero`, `det_blockB1_of_sw_zero`, `det_blockB1_of_s_eq_add`,
  `det_blockB1_of_s_eq_add_of_eq`, `isUnit_blockB1_of_*`: explicit `blockB1` determinant
  specializations and invertibility criteria (including the repaired `f = e + g` formulas).
* `phi180SupSeq`, `ruleMatrix_phi180BC_eq_lowerSubBlockTridiag`, `rank_ruleMatrix_phi180BC`,
  `phi90SupSeq`, `phi90SubSeq`, `ruleMatrix_phi90BC_eq_lowerSubBlockTridiag`,
  `rank_ruleMatrix_phi90BC`, `rank_ruleMatrix_phi270BC_eq_phi90BC`: rank reduction and
  reversibility criteria for `phi180BC`, `phi90BC` (repaired), and `phi270BC`.
* `ex1Rule`, `mat3`, `ex1SchurSeq`, `rank_ex1`, `isReversible_ex1`, `no_gardenOfEden_ex1`:
  repaired `4 × 3` ternary field example, showing `blockD1` has `(2, 1)` entry `1`,
  `det(P_3) = 2 ≠ 0`, true rank `12`, and full reversibility with no Garden of Eden.
-/

public section

namespace Papers.arxiv_2406_06195

open scoped Matrix

/-! ### 1. Reversibility and Garden of Eden configurations -/

section ReversibilityAndGOE

/-- A 2D finite linear Moore CA `(m, n, bc, w)` is reversible if its global transition operator
`mooreStep m n bc w` is bijective. -/
def IsReversible {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig) (w : MooreRule R) :
    Prop :=
  Function.Bijective (mooreStep m n bc w)

/-- Definitional equality for `IsReversible`. -/
theorem isReversible_def {R : Type*} [Semiring R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) :
    IsReversible m n bc w = Function.Bijective (mooreStep m n bc w) := by rfl

/-- Characterization of `IsReversible` as bijectivity of `mooreStep`. -/
theorem isReversible_iff {R : Type*} [Semiring R] {m n : ℕ} {bc : BoundaryConfig}
    {w : MooreRule R} :
    IsReversible m n bc w ↔ Function.Bijective (mooreStep m n bc w) := Iff.rfl

/-- A configuration `C` is a Garden of Eden configuration if no configuration `C₀` maps to `C`
under `mooreStep m n bc w`. -/
def IsGardenOfEden {R : Type*} [Semiring R] {m n : ℕ} (bc : BoundaryConfig) (w : MooreRule R)
    (C : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ C₀ : Matrix (Fin m) (Fin n) R, mooreStep m n bc w C₀ ≠ C

/-- Definitional equality for `IsGardenOfEden`. -/
theorem isGardenOfEden_def {R : Type*} [Semiring R] {m n : ℕ} (bc : BoundaryConfig)
    (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) :
    IsGardenOfEden bc w C = ∀ C₀ : Matrix (Fin m) (Fin n) R, mooreStep m n bc w C₀ ≠ C := by rfl

/-- Characterization of `IsGardenOfEden`. -/
theorem isGardenOfEden_iff {R : Type*} [Semiring R] {m n : ℕ} {bc : BoundaryConfig}
    {w : MooreRule R} {C : Matrix (Fin m) (Fin n) R} :
    IsGardenOfEden bc w C ↔ ∀ C₀ : Matrix (Fin m) (Fin n) R, mooreStep m n bc w C₀ ≠ C := Iff.rfl

/-- A configuration is a Garden of Eden iff it lies outside the range of `mooreStep`. -/
theorem isGardenOfEden_iff_not_mem_range {R : Type*} [Semiring R] {m n : ℕ} (bc : BoundaryConfig)
    (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) :
    IsGardenOfEden bc w C ↔ C ∉ Set.range (mooreStep m n bc w) := by
  simp [isGardenOfEden_iff, Set.mem_range]

private theorem mooreStep_eq_conj_mulVec {R : Type*} [CommSemiring R] (m n : ℕ)
    (bc : BoundaryConfig) (w : MooreRule R) (C : Matrix (Fin m) (Fin n) R) :
    mooreStep m n bc w C =
      (configToVec R m n).symm ((ruleMatrix m n bc w).mulVec (configToVec R m n C)) := by
  rw [ruleMatrix_mulVec, LinearEquiv.symm_apply_apply]

/-- Over a commutative semiring, `IsReversible` is equivalent to bijectivity of
`(ruleMatrix m n bc w).mulVec`. -/
theorem isReversible_iff_bijective_mulVec {R : Type*} [CommSemiring R] (m n : ℕ)
    (bc : BoundaryConfig) (w : MooreRule R) :
    IsReversible m n bc w ↔ Function.Bijective (ruleMatrix m n bc w).mulVec := by
  constructor
  · intro h
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun v ↦ ?_⟩
    · have h1 : mooreStep m n bc w ((configToVec R m n).symm v₁) =
          mooreStep m n bc w ((configToVec R m n).symm v₂) := by
        apply (configToVec R m n).injective
        rw [← ruleMatrix_mulVec, ← ruleMatrix_mulVec, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, hv]
      have h2 := h.injective h1
      simpa only [LinearEquiv.apply_symm_apply] using congrArg (configToVec R m n) h2
    · obtain ⟨C, hC⟩ := h.surjective ((configToVec R m n).symm v)
      refine ⟨configToVec R m n C, ?_⟩
      rw [ruleMatrix_mulVec, hC, LinearEquiv.apply_symm_apply]
  · intro h
    have hfun : mooreStep m n bc w =
        fun C ↦ (configToVec R m n).symm ((ruleMatrix m n bc w).mulVec (configToVec R m n C)) := by
      ext C i j
      exact congrFun₂ (mooreStep_eq_conj_mulVec m n bc w C) i j
    rw [isReversible_iff, hfun]
    exact (configToVec R m n).symm.bijective.comp (h.comp (configToVec R m n).bijective)

private theorem surjective_mooreStep_iff_surjective_mulVec {R : Type*} [CommSemiring R]
    (m n : ℕ) (bc : BoundaryConfig) (w : MooreRule R) :
    Function.Surjective (mooreStep m n bc w) ↔
      Function.Surjective (ruleMatrix m n bc w).mulVec := by
  constructor
  · intro h v
    obtain ⟨C, hC⟩ := h ((configToVec R m n).symm v)
    refine ⟨configToVec R m n C, ?_⟩
    rw [ruleMatrix_mulVec, hC, LinearEquiv.apply_symm_apply]
  · intro h C
    obtain ⟨v, hv⟩ := h (configToVec R m n C)
    refine ⟨(configToVec R m n).symm v, ?_⟩
    rw [mooreStep_eq_conj_mulVec, LinearEquiv.apply_symm_apply, hv,
      LinearEquiv.symm_apply_apply]

/-- Over any commutative ring, `IsReversible m n bc w` holds iff `ruleMatrix m n bc w` is a
unit. -/
theorem isReversible_iff_isUnit {R : Type*} [CommRing R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) :
    IsReversible m n bc w ↔ IsUnit (ruleMatrix m n bc w) := by
  rw [isReversible_iff_bijective_mulVec]
  constructor
  · intro h
    exact Matrix.mulVec_surjective_iff_isUnit.mp h.surjective
  · rintro ⟨u, hu⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(u⁻¹ : _ˣ).val *ᵥ y, ?_⟩⟩
    · have h1 := congrArg ((u⁻¹ : _ˣ).val *ᵥ ·) hxy
      simpa only [Matrix.mulVec_mulVec, ← hu, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mulVec] using h1
    · rw [Matrix.mulVec_mulVec, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]

/-- Over any commutative ring, `IsReversible m n bc w` holds iff `(ruleMatrix m n bc w).det` is a
unit. -/
theorem isReversible_iff_isUnit_det {R : Type*} [CommRing R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) :
    IsReversible m n bc w ↔ IsUnit (ruleMatrix m n bc w).det :=
  (isReversible_iff_isUnit m n bc w).trans (Matrix.isUnit_iff_isUnit_det _)

/-- Over any field, `IsReversible m n bc w` holds iff `(ruleMatrix m n bc w).det ≠ 0`. -/
theorem isReversible_iff_det_ne_zero {K : Type*} [Field K] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule K) :
    IsReversible m n bc w ↔ (ruleMatrix m n bc w).det ≠ 0 :=
  (isReversible_iff_isUnit_det m n bc w).trans isUnit_iff_ne_zero

private lemma isUnit_iff_rank_eq_of_field {K : Type*} [Field K] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) :
    IsUnit A ↔ A.rank = N := by
  refine ⟨fun hA ↦ (Matrix.rank_of_isUnit A hA).trans (Fintype.card_fin N), fun hrank ↦ ?_⟩
  have hsurj : A.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hrank.trans (Fintype.card_fin N).symm)
  exact Matrix.mulVec_surjective_iff_isUnit.mp hsurj

/-- Over any field, `IsReversible m n bc w` holds iff `ruleMatrix m n bc w` has full rank `m * n`.
-/
theorem isReversible_iff_rank_eq {K : Type*} [Field K] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule K) :
    IsReversible m n bc w ↔ (ruleMatrix m n bc w).rank = m * n :=
  (isReversible_iff_isUnit m n bc w).trans (isUnit_iff_rank_eq_of_field _)

/-- Over any commutative ring, reversibility is equivalent to surjectivity of `mooreStep`. -/
theorem isReversible_iff_surjective {R : Type*} [CommRing R] (m n : ℕ) (bc : BoundaryConfig)
    (w : MooreRule R) :
    IsReversible m n bc w ↔ Function.Surjective (mooreStep m n bc w) := by
  rw [isReversible_iff_isUnit, surjective_mooreStep_iff_surjective_mulVec,
    Matrix.mulVec_surjective_iff_isUnit]

/-- Over any commutative ring, reversibility is equivalent to having no Garden of Eden
configurations. -/
theorem isReversible_iff_no_gardenOfEden {R : Type*} [CommRing R] (m n : ℕ)
    (bc : BoundaryConfig) (w : MooreRule R) :
    IsReversible m n bc w ↔ ¬ ∃ C : Matrix (Fin m) (Fin n) R, IsGardenOfEden bc w C := by
  rw [isReversible_iff_surjective]
  simp only [Function.Surjective, isGardenOfEden_iff, not_exists, not_forall, not_not]

end ReversibilityAndGOE

/-! ### 2. Rank reduction and reversibility for `T_R^φ` -/

section PhiReversibility

/-- Subdiagonal block sequence for `ruleMatrix m n phiBC w` indexed from the bottom block row
upwards: `0 ↦ blockD1 w n hn`, `k + 1 ↦ blockC1 w n hn`. -/
def phiSubSeq {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => blockD1 w n hn
  | _ + 1 => blockC1 w n hn

/-- Definitional equality for `phiSubSeq`. -/
theorem phiSubSeq_def {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    phiSubSeq w n hn = fun k ↦ match k with
      | 0 => blockD1 w n hn
      | _ + 1 => blockC1 w n hn := by
  ext k i j
  cases k <;> rfl

/-- Base term `phiSubSeq w n hn 0 = blockD1 w n hn`. -/
@[simp]
theorem phiSubSeq_zero {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    phiSubSeq w n hn 0 = blockD1 w n hn := by rfl

/-- Higher terms `phiSubSeq w n hn (k + 1) = blockC1 w n hn`. -/
@[simp]
theorem phiSubSeq_succ {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n)
    (k : ℕ) :
    phiSubSeq w n hn (k + 1) = blockC1 w n hn := by rfl

private lemma blockTridiagBlocks_eq_lowerSubBlock {R : Type*} [Zero R] {m n : ℕ} (hm : 2 ≤ m)
    (A₀ midSub : Matrix (Fin n) (Fin n) R) (B X : ℕ → Matrix (Fin n) (Fin n) R)
    (hB : ∀ k, 1 ≤ k → B k = B 1) (hX : ∀ k, k + 2 < m → X k = midSub) (bi bj : Fin m) :
    blockTridiagBlocks m n A₀ (B 0) midSub A₀ (B 1) (X (m - 2)) A₀ 0 0 bi bj =
      lowerSubBlock n (fun _ ↦ A₀) B X bi.1 bj.1 := by
  have hbi := bi.isLt; have hbj := bj.isLt; rw [lowerSubBlock_apply]
  by_cases hbi0 : bi.1 = 0
  · by_cases hbj0 : bj.1 = 0
    · rw [blockTridiagBlocks_zero_zero _ _ _ _ _ _ _ _ _ hbi0 hbj0,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    · by_cases hbj1 : bj.1 = 1
      · rw [blockTridiagBlocks_zero_one _ _ _ _ _ _ _ _ _ hbi0 hbj1,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, hbi0]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        by_cases hbjm : bj.1 + 1 = m
        · exact blockTridiagBlocks_zero_last _ _ _ _ _ _ _ _ _ (by omega) hbi0 hbjm
        · exact blockTridiagBlocks_top_zero _ _ _ _ _ _ _ _ _ hbi0 hbj0 hbj1 hbjm
  · by_cases hbim : bi.1 + 1 = m
    · by_cases hbjm : bj.1 + 1 = m
      · rw [blockTridiagBlocks_last_last _ _ _ _ _ _ _ _ _ (by omega) hbim hbjm,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
      · by_cases hbjm2 : bj.1 + 2 = m
        · rw [blockTridiagBlocks_last_prev _ _ _ _ _ _ _ _ _ (by omega) hbim hbjm2,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, show bj.1 = m - 2 by omega]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          by_cases hbj0 : bj.1 = 0
          · exact blockTridiagBlocks_last_zero _ _ _ _ _ _ _ _ _ (by omega) hbim hbj0
          · exact blockTridiagBlocks_bot_zero _ _ _ _ _ _ _ _ _ hbim hbjm hbjm2 hbj0
    · by_cases hsub : bj.1 + 1 = bi.1
      · rw [blockTridiagBlocks_mid_sub _ _ _ _ _ _ _ _ _ hbim hsub,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, hX bj.1 (by omega)]
      · by_cases hdiag : bj.1 = bi.1
        · rw [blockTridiagBlocks_mid_diag _ _ _ _ _ _ _ _ _ hbi0 hbim hdiag,
            ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
        · by_cases hsup : bi.1 + 1 = bj.1
          · rw [blockTridiagBlocks_mid_sup _ _ _ _ _ _ _ _ _ hbi0 hbim hsup,
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
              ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, hB bi.1 (Nat.pos_of_ne_zero hbi0)]
          · rw [blockTridiagBlocks_mid_zero _ _ _ _ _ _ _ _ _ hbi0 hbim hsub hdiag hsup,
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
              ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Identification of `ruleMatrix m n phiBC w` as an `upperSuperBlockTridiag` matrix (`2 ≤ m`,
`2 ≤ n`). -/
theorem ruleMatrix_phiBC_eq_upperSuperBlockTridiag {R : Type*} [CommSemiring R] {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (w : MooreRule R) :
    ruleMatrix m n phiBC w =
      upperSuperBlockTridiag m n (fun _ ↦ blockA1 w n hn) (phiSubSeq w n hn)
        (blockB1 w n hn) := by
  rw [ruleMatrix_phiBC hm hn w]
  ext k l
  obtain ⟨⟨bi, ri⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨bj, rj⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [blockTridiagCorner_apply_prod, upperSuperBlockTridiag_apply_finProdFinEquiv]
  have hbi := bi.isLt; have hbj := bj.isLt
  have hblk := blockTridiagBlocks_eq_lowerSubBlock hm (blockA1 w n hn) (blockB1 w n hn)
    (phiSubSeq w n hn) (fun _ ↦ blockB1 w n hn)
    (fun k hk ↦ by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl)
    (fun _ _ ↦ rfl) bi.rev bj.rev
  have hsym : blockTridiagBlocks m n (blockA1 w n hn) (blockB1 w n hn) (blockC1 w n hn)
      (blockA1 w n hn) (blockB1 w n hn) (blockD1 w n hn) (blockA1 w n hn) 0 0 bi bj =
      blockTridiagBlocks m n (blockA1 w n hn) (phiSubSeq w n hn 0) (blockB1 w n hn)
        (blockA1 w n hn) (phiSubSeq w n hn 1) (blockB1 w n hn) (blockA1 w n hn) 0 0
        bi.rev bj.rev := by
    rw [blockTridiagBlocks_def, blockTridiagBlocks_def, phiSubSeq_zero, phiSubSeq_succ]
    simp only [Fin.val_rev]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hlow : lowerSubBlock n (fun _ ↦ blockA1 w n hn) (phiSubSeq w n hn)
      (fun _ ↦ blockB1 w n hn) bi.rev.1 bj.rev.1 =
      upperSuperBlock m n (fun _ ↦ blockA1 w n hn) (phiSubSeq w n hn) (blockB1 w n hn) bi bj := by
    rw [lowerSubBlock_apply, upperSuperBlock_apply, Fin.val_rev, Fin.val_rev,
      show m - (bi.1 + 1) = m - 1 - bi.1 by omega, show m - (bj.1 + 1) = m - 1 - bj.1 by omega]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [hsym, hblk, hlow]

/-- **Theorem `\label{thmr}`**: when `blockB1 w n hn` is invertible, the rank of
`ruleMatrix m n phiBC w` reduces to `(m - 1) * n` plus the rank of the `(m - 1)`-th Schur
complement. -/
theorem rank_ruleMatrix_phiBC {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule K) (hB1 : IsUnit (blockB1 w n hn)) :
    (ruleMatrix m n phiBC w).rank =
      (m - 1) * n +
        (schurElimSeq (fun _ ↦ blockA1 w n hn) (phiSubSeq w n hn)
          (fun _ ↦ (blockB1 w n hn)⁻¹) (m - 1)).rank := by
  rw [ruleMatrix_phiBC_eq_upperSuperBlockTridiag hm hn w]
  exact rank_upperSuperBlockTridiag hm _ _ hB1

/-- Rank reduction for `ruleMatrix m n phiBC w` from full rank `(blockB1 w n hn).rank = n`. -/
theorem rank_ruleMatrix_phiBC_of_rank_eq {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (w : MooreRule K) (hB1 : (blockB1 w n hn).rank = n) :
    (ruleMatrix m n phiBC w).rank =
      (m - 1) * n +
        (schurElimSeq (fun _ ↦ blockA1 w n hn) (phiSubSeq w n hn)
          (fun _ ↦ (blockB1 w n hn)⁻¹) (m - 1)).rank :=
  rank_ruleMatrix_phiBC hm hn w ((isUnit_iff_rank_eq_of_field _).mpr hB1)

/-- Rank reduction for `ruleMatrix m n phiBC w` from `(blockB1 w n hn).det ≠ 0`. -/
theorem rank_ruleMatrix_phiBC_of_det_ne_zero {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (w : MooreRule K) (hB1 : (blockB1 w n hn).det ≠ 0) :
    (ruleMatrix m n phiBC w).rank =
      (m - 1) * n +
        (schurElimSeq (fun _ ↦ blockA1 w n hn) (phiSubSeq w n hn)
          (fun _ ↦ (blockB1 w n hn)⁻¹) (m - 1)).rank :=
  rank_ruleMatrix_phiBC hm hn w ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB1))

/-- Full-rank reversibility criterion for `phiBC` via the final Schur complement (`IsUnit B_1`). -/
theorem isReversible_phiBC_iff_rank_schurElim {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (w : MooreRule K) (hB1 : IsUnit (blockB1 w n hn)) :
    IsReversible m n phiBC w ↔
      (schurElimSeq (fun _ ↦ blockA1 w n hn) (phiSubSeq w n hn)
        (fun _ ↦ (blockB1 w n hn)⁻¹) (m - 1)).rank = n := by
  rw [isReversible_iff_rank_eq, ruleMatrix_phiBC_eq_upperSuperBlockTridiag hm hn w]
  exact rank_upperSuperBlockTridiag_eq_mul_iff hm _ _ hB1

/-- Invertibility criterion for `phiBC` via the final Schur complement (`IsUnit B_1`). -/
theorem isReversible_phiBC_iff_isUnit_schurElim {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (w : MooreRule K) (hB1 : IsUnit (blockB1 w n hn)) :
    IsReversible m n phiBC w ↔
      IsUnit (schurElimSeq (fun _ ↦ blockA1 w n hn) (phiSubSeq w n hn)
        (fun _ ↦ (blockB1 w n hn)⁻¹) (m - 1)) := by
  rw [isReversible_iff_isUnit, ruleMatrix_phiBC_eq_upperSuperBlockTridiag hm hn w]
  exact isUnit_upperSuperBlockTridiag_iff hm _ _ hB1

/-- Determinant criterion for `phiBC` via the final Schur complement (`IsUnit B_1`). -/
theorem isReversible_phiBC_iff_det_schurElim_ne_zero {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (w : MooreRule K) (hB1 : IsUnit (blockB1 w n hn)) :
    IsReversible m n phiBC w ↔
      (schurElimSeq (fun _ ↦ blockA1 w n hn) (phiSubSeq w n hn)
        (fun _ ↦ (blockB1 w n hn)⁻¹) (m - 1)).det ≠ 0 := by
  rw [isReversible_iff_det_ne_zero, ruleMatrix_phiBC_eq_upperSuperBlockTridiag hm hn w]
  exact det_upperSuperBlockTridiag_ne_zero_iff hm _ _ hB1

end PhiReversibility

/-! ### 3. Block `B_1` determinant and invertibility criteria -/

section BlockB1Criteria

/-- Bridge identifying `blockB1 w n hn` with `reflexRightTridiag w.sw w.s w.se n`. -/
theorem blockB1_eq_reflexRightTridiag {R : Type*} [Semiring R] (w : MooreRule R) {n : ℕ}
    (hn : 2 ≤ n) : blockB1 w n hn = reflexRightTridiag w.sw w.s w.se n := by
  rw [blockB1_def, lastIdx_def, penultIdx_def]; exact phiSupBlock_eq_reflexRightTridiag w hn

/-- Bridge identifying `blockA1 w n hn - 1` with `reflexRightTridiag w.w (-1) w.e n`. -/
theorem blockA1_sub_one_eq_reflexRightTridiag {R : Type*} [Ring R] (w : MooreRule R) {n : ℕ}
    (hn : 2 ≤ n) : blockA1 w n hn - 1 = reflexRightTridiag w.w (-1) w.e n := by
  rw [blockA1_def, lastIdx_def, penultIdx_def]
  exact sub_one_phiDiagBlock_eq_reflexRightTridiag w hn

/-- Case 1 for `blockB1`: when `w.se = 0` (`e = 0`), `(blockB1 w n hn).det = w.s ^ n`. -/
theorem det_blockB1_of_se_zero {R : Type*} [CommRing R] (w : MooreRule R) {n : ℕ} (hn : 2 ≤ n)
    (hse : w.se = 0) : (blockB1 w n hn).det = w.s ^ n := by
  rw [blockB1_eq_reflexRightTridiag w hn, hse, det_B1_of_e_zero]

/-- Case 2 for `blockB1`: when `w.sw = 0` (`g = 0`),
`(blockB1 w n hn).det = w.s ^ (n - 2) * (w.s ^ 2 - w.se ^ 2)`. -/
theorem det_blockB1_of_sw_zero {R : Type*} [CommRing R] (w : MooreRule R) {n : ℕ} (hn : 2 ≤ n)
    (hsw : w.sw = 0) : (blockB1 w n hn).det = w.s ^ (n - 2) * (w.s ^ 2 - w.se ^ 2) := by
  rw [blockB1_eq_reflexRightTridiag w hn, hsw, det_B1_of_g_zero w.se w.s hn]

/-- Repaired Case 3 for `blockB1`: when `w.s = w.se + w.sw` (`f = e + g`),
`(blockB1 w n hn).det = w.s * w.sw ^ (n - 1)` over any commutative ring. -/
theorem det_blockB1_of_s_eq_add {R : Type*} [CommRing R] (w : MooreRule R) {n : ℕ} (hn : 2 ≤ n)
    (hs : w.s = w.se + w.sw) : (blockB1 w n hn).det = w.s * w.sw ^ (n - 1) := by
  rw [blockB1_eq_reflexRightTridiag w hn]; exact det_B1_of_f_eq_add hs (by omega)

/-- Repaired Case 4 for `blockB1`: when `w.s = w.se + w.sw` and `w.se = w.sw` (`f = e + g`,
`e = g`), `(blockB1 w n hn).det = 2 * w.se ^ n` over any commutative ring. -/
theorem det_blockB1_of_s_eq_add_of_eq {R : Type*} [CommRing R] (w : MooreRule R) {n : ℕ}
    (hn : 2 ≤ n) (hs : w.s = w.se + w.sw) (heq : w.se = w.sw) :
    (blockB1 w n hn).det = 2 * w.se ^ n := by
  rw [blockB1_eq_reflexRightTridiag w hn]; exact det_B1_of_f_eq_add_of_eq hs heq (by omega)

/-- Invertibility of `blockB1` when `w.se = 0` and `w.s ≠ 0`. -/
theorem isUnit_blockB1_of_se_zero {K : Type*} [Field K] (w : MooreRule K) {n : ℕ} (hn : 2 ≤ n)
    (hse : w.se = 0) (hs : w.s ≠ 0) : IsUnit (blockB1 w n hn) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_blockB1_of_se_zero w hn hse, isUnit_iff_ne_zero]
  exact pow_ne_zero n hs

/-- Invertibility of `blockB1` when `w.sw = 0`, `w.s ≠ ±w.se`, and `w.s ≠ 0` when `3 ≤ n`. -/
theorem isUnit_blockB1_of_sw_zero {K : Type*} [Field K] (w : MooreRule K) {n : ℕ} (hn : 2 ≤ n)
    (hsw : w.sw = 0) (hs : 3 ≤ n → w.s ≠ 0) (hne₁ : w.s ≠ w.se) (hne₂ : w.s ≠ -w.se) :
    IsUnit (blockB1 w n hn) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_blockB1_of_sw_zero w hn hsw, isUnit_iff_ne_zero]
  have hpow : w.s ^ (n - 2) ≠ 0 := by
    by_cases h2 : n = 2
    · subst h2; simp
    · exact pow_ne_zero (n - 2) (hs (by omega))
  have hdiff : w.s ^ 2 - w.se ^ 2 ≠ 0 := by
    rw [show w.s ^ 2 - w.se ^ 2 = (w.s - w.se) * (w.s + w.se) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hne₁) fun hadd ↦ hne₂ (eq_neg_of_add_eq_zero_left hadd)
  exact mul_ne_zero hpow hdiff

/-- Invertibility of `blockB1` when `w.s = w.se + w.sw`, `w.s ≠ 0`, and `w.sw ≠ 0`. -/
theorem isUnit_blockB1_of_s_eq_add {K : Type*} [Field K] (w : MooreRule K) {n : ℕ} (hn : 2 ≤ n)
    (hs : w.s = w.se + w.sw) (hs0 : w.s ≠ 0) (hsw : w.sw ≠ 0) : IsUnit (blockB1 w n hn) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_blockB1_of_s_eq_add w hn hs, isUnit_iff_ne_zero]
  exact mul_ne_zero hs0 (pow_ne_zero (n - 1) hsw)

/-- Invertibility of `blockB1` when `w.s = w.se + w.sw`, `w.se = w.sw`, `(2 : K) ≠ 0`, and
`w.se ≠ 0`. -/
theorem isUnit_blockB1_of_s_eq_add_of_eq {K : Type*} [Field K] (w : MooreRule K) {n : ℕ}
    (hn : 2 ≤ n) (hs : w.s = w.se + w.sw) (heq : w.se = w.sw) (h2 : (2 : K) ≠ 0)
    (hse : w.se ≠ 0) : IsUnit (blockB1 w n hn) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_blockB1_of_s_eq_add_of_eq w hn hs heq, isUnit_iff_ne_zero]
  exact mul_ne_zero h2 (pow_ne_zero n hse)

end BlockB1Criteria

/-! ### 4. Rank reduction and reversibility for `T_R^{φ_{180°}}` (`Aritcle.tex:1217–1220`) -/

section Phi180Reversibility

/-- Superdiagonal block sequence for `ruleMatrix m n phi180BC w`: `0 ↦ blockD3 w n hn`,
`k + 1 ↦ blockB3 w n hn`. -/
def phi180SupSeq {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => blockD3 w n hn
  | _ + 1 => blockB3 w n hn

/-- Definitional equality for `phi180SupSeq`. -/
theorem phi180SupSeq_def {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    phi180SupSeq w n hn = fun k ↦ match k with
      | 0 => blockD3 w n hn
      | _ + 1 => blockB3 w n hn := by ext k i j; cases k <;> rfl

/-- Base term `phi180SupSeq w n hn 0 = blockD3 w n hn`. -/
@[simp] theorem phi180SupSeq_zero {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    phi180SupSeq w n hn 0 = blockD3 w n hn := by rfl

/-- Higher terms `phi180SupSeq w n hn (k + 1) = blockB3 w n hn`. -/
@[simp] theorem phi180SupSeq_succ {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n)
    (k : ℕ) : phi180SupSeq w n hn (k + 1) = blockB3 w n hn := by rfl

/-- Identification of `ruleMatrix m n phi180BC w` as a `lowerSubBlockTridiag` matrix (`2 ≤ m`,
`2 ≤ n`). -/
theorem ruleMatrix_phi180BC_eq_lowerSubBlockTridiag {R : Type*} [CommSemiring R] {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (w : MooreRule R) :
    ruleMatrix m n phi180BC w =
      lowerSubBlockTridiag m n (fun _ ↦ blockA3 w n hn) (phi180SupSeq w n hn)
        (fun _ ↦ blockC3 w n hn) := by
  rw [ruleMatrix_phi180BC hm hn w]
  ext k l
  obtain ⟨⟨bi, ri⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨bj, rj⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [blockTridiagCorner_apply_prod, lowerSubBlockTridiag_apply_finProdFinEquiv]
  have hblk := blockTridiagBlocks_eq_lowerSubBlock hm (blockA3 w n hn) (blockC3 w n hn)
    (phi180SupSeq w n hn) (fun _ ↦ blockC3 w n hn)
    (fun k hk ↦ by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl)
    (fun _ _ ↦ rfl) bi bj
  exact congrFun₂ hblk ri rj

/-- Rank reduction for `ruleMatrix m n phi180BC w` when `blockC3 w n hn` is invertible. -/
theorem rank_ruleMatrix_phi180BC {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule K) (hC3 : IsUnit (blockC3 w n hn)) :
    (ruleMatrix m n phi180BC w).rank =
      (m - 1) * n +
        (schurElimSeq (fun _ ↦ blockA3 w n hn) (phi180SupSeq w n hn)
          (fun _ ↦ (blockC3 w n hn)⁻¹) (m - 1)).rank := by
  rw [ruleMatrix_phi180BC_eq_lowerSubBlockTridiag hm hn w]
  exact rank_lowerSubBlockTridiag_const hm _ _ hC3

/-- Full-rank reversibility criterion for `phi180BC` via the final Schur complement (`IsUnit C_3`).
-/
theorem isReversible_phi180BC_iff_rank_schurElim {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (w : MooreRule K) (hC3 : IsUnit (blockC3 w n hn)) :
    IsReversible m n phi180BC w ↔
      (schurElimSeq (fun _ ↦ blockA3 w n hn) (phi180SupSeq w n hn)
        (fun _ ↦ (blockC3 w n hn)⁻¹) (m - 1)).rank = n := by
  rw [isReversible_iff_rank_eq, ruleMatrix_phi180BC_eq_lowerSubBlockTridiag hm hn w]
  exact rank_lowerSubBlockTridiag_eq_mul_iff hm _ _ _ (fun _ _ ↦ hC3)

end Phi180Reversibility

/-! ### 5. Repaired rank reduction and reversibility for `T_R^{φ_{90°}}` and `T_R^{φ_{270°}}` -/

section Phi90Reversibility

/-- Superdiagonal block sequence for `ruleMatrix m n phi90BC w`: `0 ↦ blockF2 w n hn`,
`k + 1 ↦ blockB2 w n hn`. -/
def phi90SupSeq {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => blockF2 w n hn
  | _ + 1 => blockB2 w n hn

/-- Definitional equality for `phi90SupSeq`. -/
theorem phi90SupSeq_def {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    phi90SupSeq w n hn = fun k ↦ match k with
      | 0 => blockF2 w n hn
      | _ + 1 => blockB2 w n hn := by ext k i j; cases k <;> rfl

/-- Base term `phi90SupSeq w n hn 0 = blockF2 w n hn`. -/
@[simp] theorem phi90SupSeq_zero {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    phi90SupSeq w n hn 0 = blockF2 w n hn := by rfl

/-- Higher terms `phi90SupSeq w n hn (k + 1) = blockB2 w n hn`. -/
@[simp] theorem phi90SupSeq_succ {R : Type*} [Semiring R] (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n)
    (k : ℕ) : phi90SupSeq w n hn (k + 1) = blockB2 w n hn := by rfl

/-- Varying subdiagonal block sequence for `ruleMatrix m n phi90BC w`: `blockD2 w n hn` at the
bottom subdiagonal position `k + 2 = m`, and `blockC2 w n hn` elsewhere. -/
def phi90SubSeq {R : Type*} [Semiring R] (m : ℕ) (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    ℕ → Matrix (Fin n) (Fin n) R :=
  fun k ↦ if k + 2 = m then blockD2 w n hn else blockC2 w n hn

/-- Definitional equality for `phi90SubSeq`. -/
theorem phi90SubSeq_def {R : Type*} [Semiring R] (m : ℕ) (w : MooreRule R) (n : ℕ) (hn : 2 ≤ n) :
    phi90SubSeq m w n hn = fun k ↦ if k + 2 = m then blockD2 w n hn else blockC2 w n hn := by rfl

/-- Evaluation of `phi90SubSeq` at step `k`. -/
@[simp] theorem phi90SubSeq_apply {R : Type*} [Semiring R] (m : ℕ) (w : MooreRule R) (n : ℕ)
    (hn : 2 ≤ n) (k : ℕ) :
    phi90SubSeq m w n hn k = if k + 2 = m then blockD2 w n hn else blockC2 w n hn := by rfl

/-- Identification of `ruleMatrix m n phi90BC w` as a varying-subdiagonal `lowerSubBlockTridiag`
matrix (`2 ≤ m`, `2 ≤ n`). -/
theorem ruleMatrix_phi90BC_eq_lowerSubBlockTridiag {R : Type*} [CommSemiring R] {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (w : MooreRule R) :
    ruleMatrix m n phi90BC w =
      lowerSubBlockTridiag m n (fun _ ↦ blockA2 w n hn) (phi90SupSeq w n hn)
        (phi90SubSeq m w n hn) := by
  rw [ruleMatrix_phi90BC hm hn w]
  ext k l
  obtain ⟨⟨bi, ri⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨bj, rj⟩, rfl⟩ := finProdFinEquiv.surjective l
  rw [blockTridiagCorner_apply_prod, lowerSubBlockTridiag_apply_finProdFinEquiv]
  have hblk := blockTridiagBlocks_eq_lowerSubBlock hm (blockA2 w n hn) (blockC2 w n hn)
    (phi90SupSeq w n hn) (phi90SubSeq m w n hn)
    (fun k hk ↦ by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl)
    (fun k hk ↦ by rw [phi90SubSeq_apply, ite_eq_right_iff.mpr fun h ↦ by omega]) bi bj
  rw [phi90SubSeq_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h] at hblk
  exact congrFun₂ hblk ri rj

private lemma isUnit_phi90SubSeq {K : Type*} [Field K] {m n : ℕ} (hn : 2 ≤ n) (w : MooreRule K)
    (hC2 : 3 ≤ m → IsUnit (blockC2 w n hn)) (hD2 : IsUnit (blockD2 w n hn)) :
    ∀ k, k + 1 < m → IsUnit (phi90SubSeq m w n hn k) := by
  intro k hk
  rw [phi90SubSeq_apply]
  by_cases hm2 : k + 2 = m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm2 h]
    exact hD2
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm2]
    exact hC2 (by omega)

/-- **Repaired rank reduction for `T_R^{φ_{90°}}`**: for `2 ≤ m`, `2 ≤ n`, invertible `blockD2`,
and invertible `blockC2` (needed when `3 ≤ m`), `(ruleMatrix m n phi90BC w).rank` equals
`(m - 1) * n` plus the rank of the varying-subdiagonal Schur complement `schurElimSeq`. -/
theorem rank_ruleMatrix_phi90BC {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule K) (hC2 : 3 ≤ m → IsUnit (blockC2 w n hn)) (hD2 : IsUnit (blockD2 w n hn)) :
    (ruleMatrix m n phi90BC w).rank =
      (m - 1) * n +
        (schurElimSeq (fun _ ↦ blockA2 w n hn) (phi90SupSeq w n hn)
          (fun k ↦ (phi90SubSeq m w n hn k)⁻¹) (m - 1)).rank := by
  rw [ruleMatrix_phi90BC_eq_lowerSubBlockTridiag hm hn w]
  exact rank_lowerSubBlockTridiag hm _ _ _ (isUnit_phi90SubSeq hn w hC2 hD2)

/-- Unconditional-`C_2` variant of `rank_ruleMatrix_phi90BC` matching the source hypothesis
statement (`IsUnit (blockC2 w n hn)` and `IsUnit (blockD2 w n hn)`). -/
theorem rank_ruleMatrix_phi90BC_of_isUnit {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (w : MooreRule K) (hC2 : IsUnit (blockC2 w n hn))
    (hD2 : IsUnit (blockD2 w n hn)) :
    (ruleMatrix m n phi90BC w).rank =
      (m - 1) * n +
        (schurElimSeq (fun _ ↦ blockA2 w n hn) (phi90SupSeq w n hn)
          (fun k ↦ (phi90SubSeq m w n hn k)⁻¹) (m - 1)).rank :=
  rank_ruleMatrix_phi90BC hm hn w (fun _ ↦ hC2) hD2

/-- Full-rank reversibility criterion for `phi90BC` via the repaired Schur complement. -/
theorem isReversible_phi90BC_iff_rank_schurElim {K : Type*} [Field K] {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (w : MooreRule K) (hC2 : 3 ≤ m → IsUnit (blockC2 w n hn))
    (hD2 : IsUnit (blockD2 w n hn)) :
    IsReversible m n phi90BC w ↔
      (schurElimSeq (fun _ ↦ blockA2 w n hn) (phi90SupSeq w n hn)
        (fun k ↦ (phi90SubSeq m w n hn k)⁻¹) (m - 1)).rank = n := by
  rw [isReversible_iff_rank_eq, ruleMatrix_phi90BC_eq_lowerSubBlockTridiag hm hn w]
  exact rank_lowerSubBlockTridiag_eq_mul_iff hm _ _ _ (isUnit_phi90SubSeq hn w hC2 hD2)

/-- Rank equality between `ruleMatrix m n phi270BC w` and `ruleMatrix m n phi90BC w.rot180` via
180° rotation conjugacy. -/
theorem rank_ruleMatrix_phi270BC_eq_phi90BC {R : Type*} [CommSemiring R] (m n : ℕ)
    (w : MooreRule R) :
    (ruleMatrix m n phi270BC w).rank = (ruleMatrix m n phi90BC w.rot180).rank := by
  let revEquiv : Fin (m * n) ≃ Fin (m * n) :=
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  rw [← ruleMatrix_phi270BC_eq_rot180_phi90BC]
  exact Matrix.rank_submatrix (ruleMatrix m n phi90BC w.rot180) revEquiv revEquiv

end Phi90Reversibility

/-! ### 6. Repaired `4 × 3` ternary field example -/

section Ex1

/-- Uniform local Moore rule `(1, 1, 1, 1, 1, 1, 1, 1)` over `ZMod 3` from Example `\label{ex1}`.
-/
def ex1Rule : MooreRule (ZMod 3) := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩

/-- Definitional equality for `ex1Rule`. -/
theorem ex1Rule_def : ex1Rule = ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ := by rfl

/-- Explicit `3 × 3` matrix constructor avoiding `!![...]` array syntax. -/
def mat3 {R : Type*} (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => a₀₀ | 0, 1 => a₀₁ | 0, 2 => a₀₂
    | 1, 0 => a₁₀ | 1, 1 => a₁₁ | 1, 2 => a₁₂
    | 2, 0 => a₂₀ | 2, 1 => a₂₁ | _, _ => a₂₂

/-- Definitional equality for `mat3`. -/
theorem mat3_def {R : Type*} (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    mat3 a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ =
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => a₀₀ | 0, 1 => a₀₁ | 0, 2 => a₀₂
        | 1, 0 => a₁₀ | 1, 1 => a₁₁ | 1, 2 => a₁₂
        | 2, 0 => a₂₀ | 2, 1 => a₂₁ | _, _ => a₂₂ := by rfl

/-- Entrywise evaluation of `mat3`. -/
@[simp]
theorem mat3_apply {R : Type*} (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) (i j : Fin 3) :
    mat3 a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ i j =
      match i.1, j.1 with
      | 0, 0 => a₀₀ | 0, 1 => a₀₁ | 0, 2 => a₀₂
      | 1, 0 => a₁₀ | 1, 1 => a₁₁ | 1, 2 => a₁₂
      | 2, 0 => a₂₀ | 2, 1 => a₂₁ | _, _ => a₂₂ := by rfl

/-- Explicit `3 × 3` matrix for `blockA1 ex1Rule 3`. -/
theorem blockA1_ex1 :
    blockA1 ex1Rule 3 (by decide) = mat3 0 1 0 1 0 1 0 2 0 := by
  ext i j
  simp only [blockA1_apply, ex1Rule_def, mat3_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `3 × 3` matrix for `blockB1 ex1Rule 3`. -/
theorem blockB1_ex1 :
    blockB1 ex1Rule 3 (by decide) = mat3 1 1 0 1 1 1 0 2 1 := by
  ext i j
  simp only [blockB1_apply, ex1Rule_def, mat3_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `3 × 3` matrix for `blockC1 ex1Rule 3`. -/
theorem blockC1_ex1 :
    blockC1 ex1Rule 3 (by decide) = mat3 1 1 0 1 1 1 0 2 1 := by
  ext i j
  simp only [blockC1_apply, ex1Rule_def, mat3_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Repaired `3 × 3` matrix for `blockD1 ex1Rule 3`: the `(2, 1)` entry is `1`, not `0`. -/
theorem blockD1_ex1 :
    blockD1 ex1Rule 3 (by decide) = mat3 2 0 0 2 2 2 0 1 2 := by
  ext i j
  simp only [blockD1_apply, ex1Rule_def, mat3_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Determinant of `blockB1 ex1Rule 3` in `ZMod 3` equals `1`. -/
theorem det_blockB1_ex1 : (blockB1 ex1Rule 3 (by decide)).det = 1 := by
  rw [blockB1_ex1, Matrix.det_fin_three]
  simp only [mat3_apply]
  decide

/-- Invertibility of `blockB1 ex1Rule 3` over `ZMod 3`. -/
theorem isUnit_blockB1_ex1 : IsUnit (blockB1 ex1Rule 3 (by decide)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_blockB1_ex1]
  exact isUnit_one

private theorem ex1_blockB1_inv :
    (blockB1 ex1Rule 3 (by decide))⁻¹ = mat3 2 2 1 2 1 2 2 1 0 := by
  let Binv : Matrix (Fin 3) (Fin 3) (ZMod 3) := mat3 2 2 1 2 1 2 2 1 0
  have hmul : blockB1 ex1Rule 3 (by decide) * Binv = 1 := by
    rw [blockB1_ex1]
    ext i j
    simp only [Binv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, mat3_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hdet : IsUnit (blockB1 ex1Rule 3 (by decide)).det := by
    rw [det_blockB1_ex1]
    exact isUnit_one
  calc
    (blockB1 ex1Rule 3 (by decide))⁻¹
      = (blockB1 ex1Rule 3 (by decide))⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (blockB1 ex1Rule 3 (by decide))⁻¹ * (blockB1 ex1Rule 3 (by decide) * Binv) := by rw [hmul]
    _ = ((blockB1 ex1Rule 3 (by decide))⁻¹ * blockB1 ex1Rule 3 (by decide)) * Binv :=
      (Matrix.mul_assoc _ _ _).symm
    _ = 1 * Binv := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = Binv := Matrix.one_mul Binv

/-- Schur elimination sequence `P_0, P_1, P_2, P_3` (`0`-indexed) for `ex1Rule`. -/
noncomputable def ex1SchurSeq (k : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  schurElimSeq (fun _ ↦ blockA1 ex1Rule 3 (by decide)) (phiSubSeq ex1Rule 3 (by decide))
    (fun _ ↦ (blockB1 ex1Rule 3 (by decide))⁻¹) k

/-- Definitional equality for `ex1SchurSeq`. -/
theorem ex1SchurSeq_def (k : ℕ) :
    ex1SchurSeq k =
      schurElimSeq (fun _ ↦ blockA1 ex1Rule 3 (by decide)) (phiSubSeq ex1Rule 3 (by decide))
        (fun _ ↦ (blockB1 ex1Rule 3 (by decide))⁻¹) k := by rfl

/-- `P 0` (`P_1` in 1-based notation) for `ex1Rule`. -/
theorem ex1SchurSeq_zero : ex1SchurSeq 0 = mat3 0 1 0 1 0 1 0 2 0 := by
  rw [ex1SchurSeq_def, schurElimSeq_zero, blockA1_ex1]

/-- Repaired `P 1` (`P_2` in 1-based notation) for `ex1Rule`. -/
theorem ex1SchurSeq_one : ex1SchurSeq 1 = mat3 1 0 2 2 2 2 1 1 0 := by
  rw [ex1SchurSeq_def, schurElimSeq_one, phiSubSeq_zero, blockD1_ex1, blockA1_ex1,
    ex1_blockB1_inv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, mat3_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Repaired `P 2` (`P_3` in 1-based notation) for `ex1Rule`. -/
theorem ex1SchurSeq_two : ex1SchurSeq 2 = mat3 2 0 2 0 0 0 0 0 0 := by
  rw [ex1SchurSeq_def, schurElimSeq_add_two, ← ex1SchurSeq_def, ← ex1SchurSeq_def,
    ex1SchurSeq_zero, ex1SchurSeq_one, phiSubSeq_succ, blockC1_ex1, blockA1_ex1,
    ex1_blockB1_inv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, mat3_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Repaired `P 3` (`P_4` in 1-based notation) for `ex1Rule`. -/
theorem ex1SchurSeq_three : ex1SchurSeq 3 = mat3 2 0 1 1 1 1 2 2 0 := by
  rw [ex1SchurSeq_def, schurElimSeq_add_two, ← ex1SchurSeq_def, ← ex1SchurSeq_def,
    ex1SchurSeq_one, ex1SchurSeq_two, phiSubSeq_succ, blockC1_ex1, blockA1_ex1,
    ex1_blockB1_inv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, mat3_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Determinant of the final Schur complement `ex1SchurSeq 3` equals `2 ≠ 0` in `ZMod 3`. -/
theorem det_ex1SchurSeq_three : (ex1SchurSeq 3).det = 2 := by
  rw [ex1SchurSeq_three, Matrix.det_fin_three]
  simp only [mat3_apply]
  decide

/-- The final Schur complement `ex1SchurSeq 3` has full rank `3`. -/
theorem rank_ex1SchurSeq_three : (ex1SchurSeq 3).rank = 3 := by
  have hdet : (ex1SchurSeq 3).det ≠ 0 :=
    det_ex1SchurSeq_three ▸ (by decide : (2 : ZMod 3) ≠ 0)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin 3)

/-- **Repaired Example `\label{ex1}`**: `(ruleMatrix 4 3 phiBC ex1Rule).rank = 12`, not `11`. -/
theorem rank_ex1 : (ruleMatrix 4 3 phiBC ex1Rule).rank = 12 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [rank_ruleMatrix_phiBC (by decide) (by decide) ex1Rule isUnit_blockB1_ex1,
    ← ex1SchurSeq_def 3, rank_ex1SchurSeq_three]

/-- The `4 × 3` ternary Moore CA `ex1Rule` under `phiBC` is reversible. -/
theorem isReversible_ex1 : IsReversible 4 3 phiBC ex1Rule := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (isReversible_iff_rank_eq 4 3 phiBC ex1Rule).mpr rank_ex1

/-- The `4 × 3` ternary Moore CA `ex1Rule` under `phiBC` has no Garden of Eden configurations. -/
theorem no_gardenOfEden_ex1 :
    ¬ ∃ C : Matrix (Fin 4) (Fin 3) (ZMod 3), IsGardenOfEden phiBC ex1Rule C :=
  (isReversible_iff_no_gardenOfEden 4 3 phiBC ex1Rule).mp isReversible_ex1

end Ex1

end Papers.arxiv_2406_06195
