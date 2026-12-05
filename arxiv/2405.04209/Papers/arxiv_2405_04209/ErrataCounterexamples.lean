module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abror Khudoyberdiyev, Doston Jumaniyozov,
   "Local derivations and automorphisms of nilpotent Lie algebras", arXiv:2405.04209,
   https://arxiv.org/abs/2405.04209. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.LocalMaps
public import PaperLib.Algebra.Lie.NilpotentGeneration
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2405_04209.CentralRange
public import Papers.arxiv_2405_04209.TwoStep

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2405.04209`

This module provides compiling, genuine-carrier counterexamples under standard Lean axioms for
the statement and proof-step discrepancies documented in `README.md#formalization-notes`
for `arXiv:2405.04209`:

1. **Missing non-vanishing hypothesis `D(n²) ≠ {0}` in Theorem 3.5 (TeX label `mainthm2`, line 720)
   and Theorem 4.3 (TeX label `mainthm4`, line 1050)**:
   On `FiliformFourLieAlg` over `ℚ` (`nilindex = 4`), the central derivation
   `filiformFourCentralDeriv` (`e₁ ↦ e₄`, `e₂, e₃, e₄ ↦ 0`) is non-zero (`D ≠ 0`) and satisfies
   `D(n²) = {0} ⊆ Z(n)`, so `D|_{n²} = 0` and `∇ = id` are global maps rather than proper local
   maps.
2. **Failure of `D² = 0` on `n²` and missing nilpotency hypothesis on `D` in Theorem 4.3
   (TeX label `mainthm4`, lines 1050, 1068, 1094–1095)**:
   On `SevenDimDerivSqCounterexample` over `ℚ` (`nilindex = 4`), `sevenDimDerivation` satisfies
   `D(n²) ⊆ Z(n)` and `D(n²) ≠ {0}`, yet `D²(e₃) = e₄ ≠ 0` and `exp(D)(e₃) ≠ e₃ + D(e₃)`.
   Moreover, on `FiliformFourLieAlg`, `filiformFourNonNilpDeriv` satisfies `D(n²) ⊆ Z(n)` and
   `D(e₃) = e₄ ≠ 0` while `D ^ q ≠ 0` for all `q : ℕ`.
3. **Characteristic `3` unit-square collapse in Theorem 4.1 (TeX label `mainthm3`, line 954)**:
   Over `ZMod 3` (`char = 3 ≠ 2`), every unit `ε : (ZMod 3)ˣ` satisfies `ε ^ 2 = 1`, so
   `twoStepGradingAut ε V hV h2` acts as the identity on `[L, L]`.
4. **Failure of `[w^{n-3}, w^2] = 0` at `n = 4` in Example 3.8 (TeX label `exam2`, line 793)**:
   For `n = 4` on `FiliformWittAlg ℚ 4`, `[w^1, w^2] = ⁅lowerCentralSeries ℚ _ _ 0,
   lowerCentralSeries ℚ _ _ 1⁆ ≠ ⊥`.
5. **Missing non-abelian hypothesis in Proposition 3.9 (TeX label `prop2gen`, line 830) and
   Corollary 4.6 (line 1152), and characteristic `2` obstruction in Corollary 4.6**:
   The `2`-dimensional abelian Lie algebra `AbelianTwoGenAlg` over `ℚ` is nilpotent (`nilindex = 2`)
   and `2`-generated, yet admits no proper local derivation or automorphism; over `ZMod 2`,
   `HeisenbergAlg (ZMod 2) 1` is non-abelian, `2`-generated (`nilindex = 3`), yet admits no proper
   local automorphism.
-/

public section

namespace Papers.arxiv_2405_04209

/-! ### 1. `4`-Dimensional Filiform Lie Algebra Counterexample (`mainthm2` / `mainthm4`) -/

/-- The `4`-dimensional filiform Lie algebra over `ℚ` with basis `e₁, e₂, e₃, e₄` (indexed by
`0, 1, 2, 3 : Fin 4`) and nonzero brackets `[e₁, e₂] = e₃` and `[e₁, e₃] = e₄`. -/
@[ext]
structure FiliformFourLieAlg where
  /-- Coordinate vector in `Fin 4 → ℚ`. -/
  coords : Fin 4 → ℚ

namespace FiliformFourLieAlg

instance instZero : Zero FiliformFourLieAlg := ⟨⟨0⟩⟩
instance instAdd : Add FiliformFourLieAlg := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg FiliformFourLieAlg := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance instSub : Sub FiliformFourLieAlg := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance instSMulNat : SMul ℕ FiliformFourLieAlg := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance instSMulInt : SMul ℤ FiliformFourLieAlg := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance instSMulRat : SMul ℚ FiliformFourLieAlg := ⟨fun c x ↦ ⟨c • x.coords⟩⟩

@[simp] theorem zero_coords (i : Fin 4) : (0 : FiliformFourLieAlg).coords i = 0 := rfl
@[simp] theorem add_coords (x y : FiliformFourLieAlg) (i : Fin 4) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem neg_coords (x : FiliformFourLieAlg) (i : Fin 4) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : FiliformFourLieAlg) (i : Fin 4) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (c : ℚ) (x : FiliformFourLieAlg) (i : Fin 4) :
    (c • x).coords i = c * x.coords i := rfl

instance instAddCommGroup : AddCommGroup FiliformFourLieAlg where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul n a := n • a
  nsmul_zero a := by ext i; exact zero_nsmul _
  nsmul_succ n a := by ext i; exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext i; exact zero_zsmul _
  zsmul_succ' n a := by ext i; exact congrFun (SubNegMonoid.zsmul_succ' n a.coords) i
  zsmul_neg' n a := by ext i; exact congrFun (SubNegMonoid.zsmul_neg' n a.coords) i
  neg_add_cancel a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

instance instModule : Module ℚ FiliformFourLieAlg where
  one_smul a := by ext i; simp
  mul_smul r s a := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r a b := by ext i; simp [mul_add]
  add_smul r s a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

instance instBracket : Bracket FiliformFourLieAlg FiliformFourLieAlg where
  bracket x y :=
    { coords
        | 0 => 0
        | 1 => 0
        | 2 => x.coords 0 * y.coords 1 - x.coords 1 * y.coords 0
        | 3 => x.coords 0 * y.coords 2 - x.coords 2 * y.coords 0 }

@[simp] theorem bracket_coords_zero (x y : FiliformFourLieAlg) : ⁅x, y⁆.coords 0 = 0 := rfl
@[simp] theorem bracket_coords_one (x y : FiliformFourLieAlg) : ⁅x, y⁆.coords 1 = 0 := rfl
@[simp] theorem bracket_coords_two (x y : FiliformFourLieAlg) :
    ⁅x, y⁆.coords 2 = x.coords 0 * y.coords 1 - x.coords 1 * y.coords 0 := rfl
@[simp] theorem bracket_coords_three (x y : FiliformFourLieAlg) :
    ⁅x, y⁆.coords 3 = x.coords 0 * y.coords 2 - x.coords 2 * y.coords 0 := rfl

instance instLieRing : LieRing FiliformFourLieAlg where
  add_lie x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> first | (simp; ring) | simp

instance instLieAlgebra : LieAlgebra ℚ FiliformFourLieAlg where
  lie_smul c x y := by ext i; fin_cases i <;> simp <;> ring

/-- Standard basis vectors `e₀, e₁, e₂, e₃` of `FiliformFourLieAlg`. -/
def basisVec (i : Fin 4) : FiliformFourLieAlg := ⟨Pi.single i 1⟩

@[simp]
theorem basisVec_coords (i j : Fin 4) :
    (basisVec i).coords j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

end FiliformFourLieAlg

open FiliformFourLieAlg in
/-- The `4`-dimensional filiform Lie algebra over `ℚ` has index of nilpotency `4`. -/
theorem nilindex_filiformFourLieAlg :
    LieAlgebra.nilindex ℚ FiliformFourLieAlg = 4 := by
  rw [LieAlgebra.nilindex_eq_iff (by omega)]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, -, y, hy, rfl⟩
      rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
      have hy01 : y.coords 0 = 0 ∧ y.coords 1 = 0 := by
        refine Submodule.span_induction ?_ ⟨rfl, rfl⟩ ?_ ?_ hy
        · rintro _ ⟨u, -, v, -, rfl⟩
          exact ⟨rfl, rfl⟩
        · intro a b _ _ ha hb
          exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        · intro c a _ ha
          exact ⟨by simp [ha.1], by simp [ha.2]⟩
      have hy2 : y.coords 2 = 0 := by
        refine Submodule.span_induction ?_ rfl ?_ ?_ hy
        · rintro _ ⟨u, -, v, hv, rfl⟩
          rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
            LieSubmodule.lieIdeal_oper_eq_linear_span'] at hv
          have hv01 : v.coords 0 = 0 ∧ v.coords 1 = 0 := by
            refine Submodule.span_induction ?_ ⟨rfl, rfl⟩ ?_ ?_ hv
            · rintro _ ⟨a, -, b, -, rfl⟩; exact ⟨rfl, rfl⟩
            · intro a b _ _ ha hb; exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
            · intro c a _ ha; exact ⟨by simp [ha.1], by simp [ha.2]⟩
          simp [hv01.1, hv01.2]
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro c a _ ha; simp [ha]
      rw [LieSubmodule.mem_bot]
      ext i
      fin_cases i <;> simp [hy01.1, hy01.2, hy2]
    · exact zero_mem _
    · intro a b _ _ ha hb; exact add_mem ha hb
    · intro c a _ ha; exact Submodule.smul_mem _ c ha
  · intro hbot
    have hmem : ⁅basisVec 0, ⁅basisVec 0, basisVec 1⁆⁆ ∈
        LieModule.lowerCentralSeries ℚ FiliformFourLieAlg FiliformFourLieAlg 2 := by
      rw [LieModule.lowerCentralSeries_succ]
      refine LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ?_
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have h3 : (⁅basisVec 0, ⁅basisVec 0, basisVec 1⁆⁆).coords 3 = 0 := by
      rw [hmem]
      rfl
    simp at h3

open FiliformFourLieAlg in
/-- A non-zero central derivation `D` on `FiliformFourLieAlg` sending `e₁ ↦ e₄` and
`e₂, e₃, e₄ ↦ 0`. -/
def filiformFourCentralDeriv :
    LieDerivation ℚ FiliformFourLieAlg FiliformFourLieAlg where
  toFun x :=
    { coords
        | 0 => 0
        | 1 => 0
        | 2 => 0
        | 3 => x.coords 0 }
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  leibniz' x y := by ext i; fin_cases i <;> simp

open FiliformFourLieAlg in
/-- `filiformFourCentralDeriv` is a non-trivial derivation (`D ≠ 0`). -/
theorem filiformFourCentralDeriv_ne_zero : filiformFourCentralDeriv ≠ 0 := by
  intro h0
  have h := DFunLike.congr_fun h0 (basisVec 0)
  have h3 : (filiformFourCentralDeriv (basisVec 0)).coords 3 = 0 := by
    rw [h]
    rfl
  simp [filiformFourCentralDeriv] at h3

open FiliformFourLieAlg in
/-- `filiformFourCentralDeriv` takes values in the center of `FiliformFourLieAlg`. -/
theorem filiformFourCentralDeriv_mem_center (x : FiliformFourLieAlg) :
    filiformFourCentralDeriv x ∈ LieAlgebra.center ℚ FiliformFourLieAlg := by
  intro y
  ext i
  fin_cases i <;> simp [filiformFourCentralDeriv]

open FiliformFourLieAlg in
/-- `filiformFourCentralDeriv` vanishes identically on `[n, n] = lowerCentralSeries ℚ n n 1`, so
`D(n²) = {0} ⊆ Z(n)` while `D ≠ 0`. -/
theorem filiformFourCentralDeriv_apply_of_mem_lowerCentralSeries_one
    {y : FiliformFourLieAlg}
    (hy : y ∈ LieModule.lowerCentralSeries ℚ FiliformFourLieAlg FiliformFourLieAlg 1) :
    filiformFourCentralDeriv y = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨a, -, b, -, rfl⟩
    ext i
    fin_cases i <;> simp [filiformFourCentralDeriv]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [map_smul, ha, smul_zero]

/-- On `FiliformFourLieAlg` with `filiformFourCentralDeriv`, restricting `D` to `[n, n]` yields
the zero map, which is a global derivation rather than a proper local derivation. -/
theorem not_isProperLocalDerivation_filiformFourTrunc :
    ¬ LieDerivation.IsProperLocalDerivation
      (0 : FiliformFourLieAlg →ₗ[ℚ] FiliformFourLieAlg) :=
  LieDerivation.not_isProperLocalDerivation_toLinearMap 0

/-- On `FiliformFourLieAlg` with `filiformFourCentralDeriv`, extending `exp(D)|_{[n, n]} = id`
by the identity on a complement yields `LinearMap.id`, which is a global automorphism rather
than a proper local automorphism. -/
theorem not_isProperLocalAutomorphism_filiformFourId :
    ¬ LieEquiv.IsProperLocalAutomorphism
      (LinearMap.id : FiliformFourLieAlg →ₗ[ℚ] FiliformFourLieAlg) :=
  LieEquiv.not_isProperLocalAutomorphism_toLinearMap LieEquiv.refl

/-! ### 2. `7`-Dimensional Counterexample to `D² = 0` on `n²` (`mainthm4` Proof) -/

/-- A `7`-dimensional nilpotent Lie algebra over `ℚ` with basis `e₁, ..., e₇` (indexed by
`0, ..., 6 : Fin 7`) and nonzero brackets `[e₁, e₂] = e₃`, `[e₁, e₃] = e₄`, `[e₁, e₅] = e₆`,
and `[e₁, e₇] = e₄`. -/
@[ext]
structure SevenDimDerivSqCounterexample where
  /-- Coordinate vector in `Fin 7 → ℚ`. -/
  coords : Fin 7 → ℚ

namespace SevenDimDerivSqCounterexample

instance instZero : Zero SevenDimDerivSqCounterexample := ⟨⟨0⟩⟩
instance instAdd : Add SevenDimDerivSqCounterexample := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg SevenDimDerivSqCounterexample := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance instSub : Sub SevenDimDerivSqCounterexample := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance instSMulNat : SMul ℕ SevenDimDerivSqCounterexample := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance instSMulInt : SMul ℤ SevenDimDerivSqCounterexample := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance instSMulRat : SMul ℚ SevenDimDerivSqCounterexample := ⟨fun c x ↦ ⟨c • x.coords⟩⟩

@[simp] theorem zero_coords (i : Fin 7) : (0 : SevenDimDerivSqCounterexample).coords i = 0 := rfl
@[simp] theorem add_coords (x y : SevenDimDerivSqCounterexample) (i : Fin 7) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem neg_coords (x : SevenDimDerivSqCounterexample) (i : Fin 7) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : SevenDimDerivSqCounterexample) (i : Fin 7) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (c : ℚ) (x : SevenDimDerivSqCounterexample) (i : Fin 7) :
    (c • x).coords i = c * x.coords i := rfl

instance instAddCommGroup : AddCommGroup SevenDimDerivSqCounterexample where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul n a := n • a
  nsmul_zero a := by ext i; exact zero_nsmul _
  nsmul_succ n a := by ext i; exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext i; exact zero_zsmul _
  zsmul_succ' n a := by ext i; exact congrFun (SubNegMonoid.zsmul_succ' n a.coords) i
  zsmul_neg' n a := by ext i; exact congrFun (SubNegMonoid.zsmul_neg' n a.coords) i
  neg_add_cancel a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

instance instModule : Module ℚ SevenDimDerivSqCounterexample where
  one_smul a := by ext i; simp
  mul_smul r s a := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r a b := by ext i; simp [mul_add]
  add_smul r s a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

instance instBracket :
    Bracket SevenDimDerivSqCounterexample SevenDimDerivSqCounterexample where
  bracket x y :=
    { coords i :=
        if i = 2 then x.coords 0 * y.coords 1 - x.coords 1 * y.coords 0
        else if i = 3 then (x.coords 0 * y.coords 2 - x.coords 2 * y.coords 0) +
          (x.coords 0 * y.coords 6 - x.coords 6 * y.coords 0)
        else if i = 5 then x.coords 0 * y.coords 4 - x.coords 4 * y.coords 0
        else 0 }

@[simp] theorem bracket_coords (x y : SevenDimDerivSqCounterexample) (i : Fin 7) :
    ⁅x, y⁆.coords i =
      if i = 2 then x.coords 0 * y.coords 1 - x.coords 1 * y.coords 0
      else if i = 3 then (x.coords 0 * y.coords 2 - x.coords 2 * y.coords 0) +
        (x.coords 0 * y.coords 6 - x.coords 6 * y.coords 0)
      else if i = 5 then x.coords 0 * y.coords 4 - x.coords 4 * y.coords 0
      else 0 := rfl

instance instLieRing : LieRing SevenDimDerivSqCounterexample where
  add_lie x y z := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | omega | (simp; ring) | simp
  lie_add x y z := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | omega | (simp; ring) | simp
  lie_self x := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | omega | (simp; ring) | simp
  leibniz_lie x y z := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | omega | (simp; ring) | simp

instance instLieAlgebra : LieAlgebra ℚ SevenDimDerivSqCounterexample where
  lie_smul c x y := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | omega | (simp; ring) | simp

/-- Standard basis vectors `e₁, ..., e₇` (indexed by `0, ..., 6 : Fin 7`). -/
def basisVec (i : Fin 7) : SevenDimDerivSqCounterexample := ⟨Pi.single i 1⟩

@[simp]
theorem basisVec_coords (i j : Fin 7) :
    (basisVec i).coords j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

end SevenDimDerivSqCounterexample

open SevenDimDerivSqCounterexample in
private lemma sevenDim_mem_lcs1_coords {y : SevenDimDerivSqCounterexample}
    (hy : y ∈ LieModule.lowerCentralSeries ℚ SevenDimDerivSqCounterexample
      SevenDimDerivSqCounterexample 1) :
    y.coords 0 = 0 ∧ y.coords 1 = 0 ∧ y.coords 4 = 0 ∧ y.coords 6 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  refine Submodule.span_induction ?_ ⟨by simp, by simp, by simp, by simp⟩ ?_ ?_ hy
  · rintro _ ⟨u, -, v, -, rfl⟩
    exact ⟨by simp, by simp, by simp, by simp⟩
  · intro a b _ _ ha hb
    exact ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
      by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
  · intro c a _ ha
    exact ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1], by simp [ha.2.2.2]⟩

open SevenDimDerivSqCounterexample in
private lemma sevenDim_mem_lcs2_coords {y : SevenDimDerivSqCounterexample}
    (hy : y ∈ LieModule.lowerCentralSeries ℚ SevenDimDerivSqCounterexample
      SevenDimDerivSqCounterexample 2) :
    y.coords 0 = 0 ∧ y.coords 1 = 0 ∧ y.coords 2 = 0 ∧ y.coords 4 = 0 ∧ y.coords 6 = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  refine Submodule.span_induction ?_ ⟨by simp, by simp, by simp, by simp, by simp⟩ ?_ ?_ hy
  · rintro _ ⟨u, -, v, hv, rfl⟩
    have hv' := sevenDim_mem_lcs1_coords hv
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    simp [hv'.1, hv'.2.1]
  · intro a b _ _ ha hb
    exact ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1],
      by simp [ha.2.2.2.1, hb.2.2.2.1], by simp [ha.2.2.2.2, hb.2.2.2.2]⟩
  · intro c a _ ha
    exact ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1],
      by simp [ha.2.2.2.1], by simp [ha.2.2.2.2]⟩

open SevenDimDerivSqCounterexample in
/-- `SevenDimDerivSqCounterexample` has index of nilpotency `4`. -/
theorem nilindex_sevenDimDerivSqCounterexample :
    LieAlgebra.nilindex ℚ SevenDimDerivSqCounterexample = 4 := by
  rw [LieAlgebra.nilindex_eq_iff (by omega)]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, -, y, hy, rfl⟩
      have hy' := sevenDim_mem_lcs2_coords hy
      rw [LieSubmodule.mem_bot]
      ext i
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;>
        first | omega | simp [hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2.1, hy'.2.2.2.2]
    · exact zero_mem _
    · intro a b _ _ ha hb; exact add_mem ha hb
    · intro c a _ ha; exact Submodule.smul_mem _ c ha
  · intro hbot
    have hmem : ⁅basisVec 0, ⁅basisVec 0, basisVec 1⁆⁆ ∈
        LieModule.lowerCentralSeries ℚ SevenDimDerivSqCounterexample
          SevenDimDerivSqCounterexample 2 := by
      rw [LieModule.lowerCentralSeries_succ]
      refine LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ?_
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rw [hbot, LieSubmodule.mem_bot] at hmem
    have h3 : (⁅basisVec 0, ⁅basisVec 0, basisVec 1⁆⁆).coords 3 = 0 := by
      rw [hmem]
      rfl
    simp at h3

open SevenDimDerivSqCounterexample in
/-- Nilpotent derivation `D` on `SevenDimDerivSqCounterexample` sending
`e₂ ↦ e₅ ↦ e₇ ↦ 0`, `e₃ ↦ e₆ ↦ e₄ ↦ 0`, and `e₁ ↦ 0`. -/
def sevenDimDerivation :
    LieDerivation ℚ SevenDimDerivSqCounterexample SevenDimDerivSqCounterexample where
  toFun x :=
    { coords i :=
        if i = 3 then x.coords 5
        else if i = 4 then x.coords 1
        else if i = 5 then x.coords 2
        else if i = 6 then x.coords 4
        else 0 }
  map_add' x y := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | omega | simp
  map_smul' c x := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | omega | simp
  leibniz' x y := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | omega | (simp; ring) | simp

open SevenDimDerivSqCounterexample in
/-- `sevenDimDerivation` is nilpotent of index `4` (`D ^ 4 = 0`). -/
theorem sevenDimDerivation_pow_four :
    (sevenDimDerivation : Module.End ℚ SevenDimDerivSqCounterexample) ^ 4 = 0 := by
  ext x i
  simp only [pow_succ', pow_zero, mul_apply_eq_comp, one_apply_eq_self, LinearMap.zero_apply]
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;>
    first | omega | simp [sevenDimDerivation]

open SevenDimDerivSqCounterexample in
/-- `sevenDimDerivation` maps `[n, n] = lowerCentralSeries ℚ n n 1` into `Z(n)`. -/
theorem sevenDimDerivation_mem_center_of_mem_lowerCentralSeries_one
    {y : SevenDimDerivSqCounterexample}
    (hy : y ∈ LieModule.lowerCentralSeries ℚ SevenDimDerivSqCounterexample
      SevenDimDerivSqCounterexample 1) :
    sevenDimDerivation y ∈ LieAlgebra.center ℚ SevenDimDerivSqCounterexample := by
  rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨a, -, b, -, rfl⟩ z
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;>
      first | omega | simp [sevenDimDerivation]
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

open SevenDimDerivSqCounterexample in
/-- On `e₃ = ⁅e₁, e₂⁆ ∈ n²`, `sevenDimDerivation` satisfies `D(e₃) = e₆ ≠ 0`, `D²(e₃) = e₄ ≠ 0`,
and `exp(D)(e₃) = e₃ + e₆ + (1 / 2) e₄ ≠ e₃ + D(e₃)`. -/
theorem sevenDimDerivation_sq_and_exp_on_basisVec_two :
    sevenDimDerivation (basisVec 2) = basisVec 5 ∧
      ((sevenDimDerivation : Module.End ℚ SevenDimDerivSqCounterexample) ^ 2) (basisVec 2) =
        basisVec 3 ∧
      LieDerivation.expNilpotent sevenDimDerivation 4 sevenDimDerivation_pow_four (basisVec 2) =
        basisVec 2 + basisVec 5 + (1 / 2 : ℚ) • basisVec 3 ∧
      LieDerivation.expNilpotent sevenDimDerivation 4 sevenDimDerivation_pow_four (basisVec 2) ≠
        basisVec 2 + sevenDimDerivation (basisVec 2) := by
  have hd1 : sevenDimDerivation (basisVec 2) = basisVec 5 := by
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;>
      first | omega | simp [sevenDimDerivation]
  have hd2 : ((sevenDimDerivation : Module.End ℚ SevenDimDerivSqCounterexample) ^ 2)
      (basisVec 2) = basisVec 3 := by
    simp only [pow_succ', pow_zero, mul_apply_eq_comp, one_apply_eq_self]
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;>
      first | omega | simp [sevenDimDerivation]
  have hd3 : ((sevenDimDerivation : Module.End ℚ SevenDimDerivSqCounterexample) ^ 3)
      (basisVec 2) = 0 := by
    simp only [pow_succ', pow_zero, mul_apply_eq_comp, one_apply_eq_self]
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;>
      first | omega | simp [sevenDimDerivation]
  have hexp : LieDerivation.expNilpotent sevenDimDerivation 4 sevenDimDerivation_pow_four
      (basisVec 2) = basisVec 2 + basisVec 5 + (1 / 2 : ℚ) • basisVec 3 := by
    rw [LieDerivation.expNilpotent_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, inv_one, pow_zero, one_apply_eq_self, one_smul, pow_one, hd2, hd3,
      smul_zero, add_zero, zero_add]
    change basisVec 2 + sevenDimDerivation (basisVec 2) +
      ((2 : ℕ).factorial : ℚ)⁻¹ • basisVec 3 = _
    rw [hd1]
    ext i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | omega | simp
  refine ⟨hd1, hd2, hexp, ?_⟩
  rw [hexp, hd1]
  intro heq
  have h2 : (basisVec 2 + basisVec 5 + (1 / 2 : ℚ) • basisVec 3).coords 3 =
      (basisVec 2 + basisVec 5).coords 3 := by
    rw [heq]
  simp at h2

/-! ### 3. Characteristic `3` Unit-Square Collapse (`mainthm3` Proof) -/

/-- Every unit `ε : (ZMod 3)ˣ` satisfies `ε ^ 2 = 1`, even though `ringChar (ZMod 3) = 3 ≠ 2`. -/
theorem zmod3_unit_sq_eq_one (ε : (ZMod 3)ˣ) : ε ^ 2 = 1 := by
  ext
  change (ε : ZMod 3) ^ 2 = 1
  have h0 : (ε : ZMod 3) ≠ 0 := ε.ne_zero
  generalize (ε : ZMod 3) = a at h0 ⊢
  fin_cases a
  · exact absurd rfl h0
  · decide
  · decide

/-- Over `ZMod 3`, every two-step grading automorphism `LieAlgebra.twoStepGradingAut ε V hV h2`
acts trivially on `[L, L]`. -/
theorem twoStepGradingAut_zmod3_apply_of_mem_lowerCentralSeries
    {L : Type*} [LieRing L] [LieAlgebra (ZMod 3) L]
    (ε : (ZMod 3)ˣ) {V : Submodule (ZMod 3) L}
    (hV : IsCompl V (LieModule.lowerCentralSeries (ZMod 3) L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries (ZMod 3) L L 2 = ⊥)
    {w : L} (hw : w ∈ LieModule.lowerCentralSeries (ZMod 3) L L 1) :
    LieAlgebra.twoStepGradingAut ε V hV h2 w = w := by
  rw [LieAlgebra.twoStepGradingAut_apply_of_mem_lowerCentralSeries ε hV h2 hw,
    ← Units.val_pow_eq_pow_val, zmod3_unit_sq_eq_one ε, Units.val_one, one_smul]

/-! ### 4. Non-Nilpotent Derivation with `D(n²) ⊆ Z(n)` and `D(n²) ≠ {0}` (`mainthm4`) -/

open FiliformFourLieAlg in
/-- A non-nilpotent derivation `D` on `FiliformFourLieAlg` sending `e₁ ↦ e₁`, `e₂ ↦ -e₂ + e₃`,
`e₃ ↦ e₄`, and `e₄ ↦ e₄`, satisfying `D(n²) ⊆ Z(n)` and `D(e₃) = e₄ ≠ 0`. -/
def filiformFourNonNilpDeriv :
    LieDerivation ℚ FiliformFourLieAlg FiliformFourLieAlg where
  toFun x :=
    { coords
        | 0 => x.coords 0
        | 1 => -x.coords 1
        | 2 => x.coords 1
        | 3 => x.coords 2 + x.coords 3 }
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_add]
  leibniz' x y := by ext i; fin_cases i <;> simp <;> ring

open FiliformFourLieAlg in
/-- `filiformFourNonNilpDeriv` maps `[n, n]` into `Z(n)` and satisfies `D(e₃) = e₄ ≠ 0`. -/
theorem filiformFourNonNilpDeriv_central_on_lcs1 :
    (∀ y ∈ LieModule.lowerCentralSeries ℚ FiliformFourLieAlg FiliformFourLieAlg 1,
      filiformFourNonNilpDeriv y ∈ LieAlgebra.center ℚ FiliformFourLieAlg) ∧
      filiformFourNonNilpDeriv (basisVec 2) = basisVec 3 := by
  refine ⟨fun y hy z ↦ ?_, ?_⟩
  · rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
    have hy01 : y.coords 0 = 0 ∧ y.coords 1 = 0 := by
      refine Submodule.span_induction ?_ ⟨rfl, rfl⟩ ?_ ?_ hy
      · rintro _ ⟨a, -, b, -, rfl⟩; exact ⟨rfl, rfl⟩
      · intro a b _ _ ha hb; exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      · intro c a _ ha; exact ⟨by simp [ha.1], by simp [ha.2]⟩
    ext i
    fin_cases i <;> simp [filiformFourNonNilpDeriv, hy01.1, hy01.2]
  · ext i
    fin_cases i <;> simp [filiformFourNonNilpDeriv]

open FiliformFourLieAlg in
/-- `filiformFourNonNilpDeriv` is not nilpotent: `(D ^ q)(e₄) = e₄ ≠ 0` for every `q : ℕ`. -/
theorem filiformFourNonNilpDeriv_pow_ne_zero (q : ℕ) :
    (filiformFourNonNilpDeriv : Module.End ℚ FiliformFourLieAlg) ^ q ≠ 0 := by
  have hfix : ((filiformFourNonNilpDeriv : Module.End ℚ FiliformFourLieAlg) ^ q)
      (basisVec 3) = basisVec 3 := by
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change filiformFourNonNilpDeriv
        (((filiformFourNonNilpDeriv : Module.End ℚ FiliformFourLieAlg) ^ q) (basisVec 3)) = _
      rw [ih]
      ext i
      fin_cases i <;> simp [filiformFourNonNilpDeriv]
  intro h0
  have h3 : (basisVec 3).coords 3 = (0 : FiliformFourLieAlg).coords 3 := by
    rw [← hfix, h0]; rfl
  simp at h3

/-! ### 5. Non-Vanishing of `[w^{n-3}, w^2]` at `n = 4` in Example 3.8 (`exam2`) -/

/-- For `n = 4`, the bracket `⁅lowerCentralSeries ℚ (FiliformWittAlg ℚ 4) _ (4 - 4),
lowerCentralSeries ℚ (FiliformWittAlg ℚ 4) _ 1⁆` is non-zero (`⁅e₁, e₃⁆ = 2 e₄ ≠ 0`),
refuting the paper's claim `[w^{n-3}, w^2] = 0` at `n = 4`. -/
theorem bracket_lowerCentralSeries_filiformWittAlg_four_ne_bot :
    ⁅LieModule.lowerCentralSeries ℚ (FiliformWittAlg ℚ 4) (FiliformWittAlg ℚ 4) (4 - 4),
      LieModule.lowerCentralSeries ℚ (FiliformWittAlg ℚ 4) (FiliformWittAlg ℚ 4) 1⁆ ≠ ⊥ := by
  let e0 : FiliformWittAlg ℚ 4 := FiliformWittAlg.basis ℚ ⟨0, by decide⟩
  let e1 : FiliformWittAlg ℚ 4 := FiliformWittAlg.basis ℚ ⟨1, by decide⟩
  let e2 : FiliformWittAlg ℚ 4 := FiliformWittAlg.basis ℚ ⟨2, by decide⟩
  have he2_eq : ⁅e0, e1⁆ = e2 := by
    dsimp only [e0, e1, e2]
    rw [FiliformWittAlg.bracket_basis_basis]
    simp
  have he2_mem : e2 ∈
      LieModule.lowerCentralSeries ℚ (FiliformWittAlg ℚ 4) (FiliformWittAlg ℚ 4) 1 := by
    rw [← he2_eq, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hbr_mem : ⁅e0, e2⁆ ∈
      ⁅LieModule.lowerCentralSeries ℚ (FiliformWittAlg ℚ 4) (FiliformWittAlg ℚ 4) (4 - 4),
        LieModule.lowerCentralSeries ℚ (FiliformWittAlg ℚ 4) (FiliformWittAlg ℚ 4) 1⁆ :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top e0) he2_mem
  intro hbot
  rw [hbot, LieSubmodule.mem_bot] at hbr_mem
  have h3 : (⁅e0, e2⁆).coords ⟨3, by decide⟩ = 0 := by rw [hbr_mem]; rfl
  dsimp only [e0, e2] at h3
  rw [FiliformWittAlg.bracket_basis_basis] at h3
  simp at h3

/-! ### 6. Abelian and Characteristic-`2` Counterexamples (`prop2gen` & Corollary 4.6) -/

/-- The `2`-dimensional abelian Lie algebra over `ℚ` with basis `e₁, e₂` (`0, 1 : Fin 2`). -/
@[ext]
structure AbelianTwoGenAlg where
  /-- Coordinate vector in `Fin 2 → ℚ`. -/
  coords : Fin 2 → ℚ

namespace AbelianTwoGenAlg

instance instZero : Zero AbelianTwoGenAlg := ⟨⟨0⟩⟩
instance instAdd : Add AbelianTwoGenAlg := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg AbelianTwoGenAlg := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance instSub : Sub AbelianTwoGenAlg := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance instSMulNat : SMul ℕ AbelianTwoGenAlg := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance instSMulInt : SMul ℤ AbelianTwoGenAlg := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance instSMulRat : SMul ℚ AbelianTwoGenAlg := ⟨fun c x ↦ ⟨c • x.coords⟩⟩

@[simp] theorem zero_coords (i : Fin 2) : (0 : AbelianTwoGenAlg).coords i = 0 := rfl
@[simp] theorem add_coords (x y : AbelianTwoGenAlg) (i : Fin 2) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem neg_coords (x : AbelianTwoGenAlg) (i : Fin 2) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : AbelianTwoGenAlg) (i : Fin 2) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (c : ℚ) (x : AbelianTwoGenAlg) (i : Fin 2) :
    (c • x).coords i = c * x.coords i := rfl

instance instAddCommGroup : AddCommGroup AbelianTwoGenAlg where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul n a := n • a
  nsmul_zero a := by ext i; exact zero_nsmul _
  nsmul_succ n a := by ext i; exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext i; exact zero_zsmul _
  zsmul_succ' n a := by ext i; exact congrFun (SubNegMonoid.zsmul_succ' n a.coords) i
  zsmul_neg' n a := by ext i; exact congrFun (SubNegMonoid.zsmul_neg' n a.coords) i
  neg_add_cancel a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

instance instModule : Module ℚ AbelianTwoGenAlg where
  one_smul a := by ext i; simp
  mul_smul r s a := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r a b := by ext i; simp [mul_add]
  add_smul r s a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

instance instBracket : Bracket AbelianTwoGenAlg AbelianTwoGenAlg := ⟨fun _ _ ↦ 0⟩

@[simp] theorem bracket_coords (x y : AbelianTwoGenAlg) (i : Fin 2) : ⁅x, y⁆.coords i = 0 := rfl

instance instLieRing : LieRing AbelianTwoGenAlg where
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

instance instLieAlgebra : LieAlgebra ℚ AbelianTwoGenAlg where
  lie_smul _ _ _ := by ext i; simp

instance instIsLieAbelian : IsLieAbelian AbelianTwoGenAlg := ⟨fun _ _ ↦ rfl⟩

instance instFiniteDimensional : FiniteDimensional ℚ AbelianTwoGenAlg :=
  LinearEquiv.finiteDimensional
    ({ toFun := AbelianTwoGenAlg.coords
       invFun := fun c ↦ ⟨c⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : AbelianTwoGenAlg ≃ₗ[ℚ] (Fin 2 → ℚ)).symm

/-- Standard basis vectors of `AbelianTwoGenAlg`. -/
def basisVec (i : Fin 2) : AbelianTwoGenAlg := ⟨Pi.single i 1⟩

end AbelianTwoGenAlg

/-- `AbelianTwoGenAlg` is nilpotent (`nilindex = 2`) and two-generated, yet admits neither a
proper local Lie derivation nor a proper local Lie automorphism. -/
theorem abelianTwoGenAlg_counterexample :
    LieRing.IsNilpotent AbelianTwoGenAlg ∧
      LieSubalgebra.lieSpan ℚ AbelianTwoGenAlg
        ({AbelianTwoGenAlg.basisVec 0, AbelianTwoGenAlg.basisVec 1} : Set AbelianTwoGenAlg) = ⊤ ∧
      (∀ Δ : AbelianTwoGenAlg →ₗ[ℚ] AbelianTwoGenAlg,
        ¬ LieDerivation.IsProperLocalDerivation Δ) ∧
      (∀ Φ : AbelianTwoGenAlg →ₗ[ℚ] AbelianTwoGenAlg,
        ¬ LieEquiv.IsProperLocalAutomorphism Φ) := by
  refine ⟨inferInstance, ?_,
    fun Δ ↦ LieDerivation.not_isProperLocalDerivation_of_isLieAbelian Δ,
    fun Φ ↦ LieEquiv.not_isProperLocalAutomorphism_of_isLieAbelian Φ⟩
  rw [eq_top_iff]
  intro x _
  let S := LieSubalgebra.lieSpan ℚ AbelianTwoGenAlg
    ({AbelianTwoGenAlg.basisVec 0, AbelianTwoGenAlg.basisVec 1} : Set AbelianTwoGenAlg)
  have hb0 : AbelianTwoGenAlg.basisVec 0 ∈ S :=
    LieSubalgebra.subset_lieSpan (by simp)
  have hb1 : AbelianTwoGenAlg.basisVec 1 ∈ S :=
    LieSubalgebra.subset_lieSpan (by simp)
  have hx_eq : x = x.coords 0 • AbelianTwoGenAlg.basisVec 0 +
      x.coords 1 • AbelianTwoGenAlg.basisVec 1 := by
    ext i
    fin_cases i <;> simp [AbelianTwoGenAlg.basisVec]
  rw [hx_eq]
  exact S.add_mem (S.smul_mem _ hb0) (S.smul_mem _ hb1)

/-- The `3`-dimensional Heisenberg Lie algebra over `ZMod 2` (`char = 2`) with basis
`e₀, e₁, e₂` and nonzero bracket `[e₁, e₂] = e₀`. -/
@[ext]
structure HeisenbergZMod2Alg where
  /-- Coordinate vector in `Fin 3 → ZMod 2`. -/
  coords : Fin 3 → ZMod 2

namespace HeisenbergZMod2Alg

instance instZero : Zero HeisenbergZMod2Alg := ⟨⟨0⟩⟩
instance instAdd : Add HeisenbergZMod2Alg := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance instNeg : Neg HeisenbergZMod2Alg := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance instSub : Sub HeisenbergZMod2Alg := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance instSMulNat : SMul ℕ HeisenbergZMod2Alg := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance instSMulInt : SMul ℤ HeisenbergZMod2Alg := ⟨fun n x ↦ ⟨n • x.coords⟩⟩
instance instSMulZMod2 : SMul (ZMod 2) HeisenbergZMod2Alg := ⟨fun c x ↦ ⟨c • x.coords⟩⟩

@[simp] theorem zero_coords (i : Fin 3) : (0 : HeisenbergZMod2Alg).coords i = 0 := rfl
@[simp] theorem add_coords (x y : HeisenbergZMod2Alg) (i : Fin 3) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem neg_coords (x : HeisenbergZMod2Alg) (i : Fin 3) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : HeisenbergZMod2Alg) (i : Fin 3) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (c : ZMod 2) (x : HeisenbergZMod2Alg) (i : Fin 3) :
    (c • x).coords i = c * x.coords i := rfl

instance instAddCommGroup : AddCommGroup HeisenbergZMod2Alg where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul n a := n • a
  nsmul_zero a := by ext i; exact zero_nsmul _
  nsmul_succ n a := by ext i; exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext i; exact zero_zsmul _
  zsmul_succ' n a := by ext i; exact congrFun (SubNegMonoid.zsmul_succ' n a.coords) i
  zsmul_neg' n a := by ext i; exact congrFun (SubNegMonoid.zsmul_neg' n a.coords) i
  neg_add_cancel a := by ext i; exact neg_add_cancel (a.coords i)
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

instance instModule : Module (ZMod 2) HeisenbergZMod2Alg where
  one_smul a := by ext i; simp
  mul_smul r s a := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r a b := by ext i; simp [mul_add]
  add_smul r s a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

instance instBracket : Bracket HeisenbergZMod2Alg HeisenbergZMod2Alg where
  bracket x y :=
    { coords
        | 0 => x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1
        | 1 => 0
        | 2 => 0 }

@[simp] theorem bracket_coords_zero (x y : HeisenbergZMod2Alg) :
    ⁅x, y⁆.coords 0 = x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1 := rfl
@[simp] theorem bracket_coords_one (x y : HeisenbergZMod2Alg) : ⁅x, y⁆.coords 1 = 0 := rfl
@[simp] theorem bracket_coords_two (x y : HeisenbergZMod2Alg) : ⁅x, y⁆.coords 2 = 0 := rfl

instance instLieRing : LieRing HeisenbergZMod2Alg where
  add_lie x y z := by ext i; fin_cases i <;> simp; ring
  lie_add x y z := by ext i; fin_cases i <;> simp; ring
  lie_self x := by ext i; fin_cases i <;> simp; ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp

instance instLieAlgebra : LieAlgebra (ZMod 2) HeisenbergZMod2Alg where
  lie_smul c x y := by ext i; fin_cases i <;> simp; ring

instance instFinite : Finite HeisenbergZMod2Alg :=
  Finite.of_equiv (Fin 3 → ZMod 2)
    { toFun := fun c ↦ ⟨c⟩
      invFun := HeisenbergZMod2Alg.coords
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Standard basis vectors `e₀, e₁, e₂` of `HeisenbergZMod2Alg`. -/
def basisVec (i : Fin 3) : HeisenbergZMod2Alg := ⟨Pi.single i 1⟩

@[simp] theorem basisVec_coords (i j : Fin 3) :
    (basisVec i).coords j = if j = i then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

end HeisenbergZMod2Alg

open HeisenbergZMod2Alg in
private lemma heisenbergZMod2_mem_lcs1_eq_zero_or_basis0 {w : HeisenbergZMod2Alg}
    (hw : w ∈ LieModule.lowerCentralSeries (ZMod 2)
      HeisenbergZMod2Alg HeisenbergZMod2Alg 1) :
    w = 0 ∨ w = basisVec 0 := by
  have hw12 : w.coords 1 = 0 ∧ w.coords 2 = 0 := by
    rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
    refine Submodule.span_induction ?_ ⟨rfl, rfl⟩ ?_ ?_ hw
    · rintro _ ⟨a, -, b, -, rfl⟩; exact ⟨rfl, rfl⟩
    · intro a b _ _ ha hb; exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
    · intro c a _ ha
      exact ⟨by simp [ha.1], by simp [ha.2]⟩
  have hc0 : w.coords 0 = 0 ∨ w.coords 0 = 1 := by
    obtain ⟨c, hc⟩ : ∃ c : ZMod 2, w.coords 0 = c := ⟨w.coords 0, rfl⟩
    fin_cases c
    · exact Or.inl hc
    · exact Or.inr hc
  rcases hc0 with h0 | h1
  · left
    ext i
    fin_cases i <;> simp [h0, hw12.1, hw12.2]
  · right
    ext i
    fin_cases i <;> simp [h1, hw12.1, hw12.2]

open HeisenbergZMod2Alg in
/-- Over `ZMod 2` (`char = 2`), the `3`-dimensional Heisenberg Lie algebra `HeisenbergZMod2Alg`
is non-abelian, nilpotent of index `3`, and two-generated by `e₁, e₂`, yet admits no proper local
Lie automorphism (every local Lie automorphism is a global Lie automorphism). -/
theorem heisenbergZMod2_two_gen_and_no_proper_local_automorphism :
    LieAlgebra.nilindex (ZMod 2) HeisenbergZMod2Alg = 3 ∧
      ¬ IsLieAbelian HeisenbergZMod2Alg ∧
      LieSubalgebra.lieSpan (ZMod 2) HeisenbergZMod2Alg
        ({basisVec 1, basisVec 2} : Set HeisenbergZMod2Alg) = ⊤ ∧
      ∀ Φ : HeisenbergZMod2Alg →ₗ[ZMod 2] HeisenbergZMod2Alg,
        ¬ LieEquiv.IsProperLocalAutomorphism Φ := by
  have hbr01 : ⁅basisVec 1, basisVec 2⁆ = basisVec 0 := by
    ext i; fin_cases i <;> simp
  have he0_ne : basisVec 0 ≠ 0 := by
    intro h0
    have hc : (basisVec 0).coords 0 = (0 : HeisenbergZMod2Alg).coords 0 := by rw [h0]
    simp at hc
  have hnil : LieAlgebra.nilindex (ZMod 2) HeisenbergZMod2Alg = 3 := by
    rw [LieAlgebra.nilindex_eq_three_iff]
    refine ⟨?_, ?_⟩
    · apply LieSubmodule.toSubmodule_injective
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
        LieSubmodule.bot_toSubmodule, Submodule.span_eq_bot]
      rintro _ ⟨x, -, w, hw, rfl⟩
      rcases heisenbergZMod2_mem_lcs1_eq_zero_or_basis0 hw with rfl | rfl
      · exact lie_zero x
      · ext i; fin_cases i <;> simp
    · intro hbot
      have hmem : basisVec 0 ∈
          LieModule.lowerCentralSeries (ZMod 2) HeisenbergZMod2Alg HeisenbergZMod2Alg 1 := by
        rw [← hbr01, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      rw [hbot, LieSubmodule.mem_bot] at hmem
      exact he0_ne hmem
  have hdecomp : ∀ x : HeisenbergZMod2Alg,
      x = x.coords 0 • basisVec 0 + x.coords 1 • basisVec 1 + x.coords 2 • basisVec 2 := by
    intro x; ext i; fin_cases i <;> simp
  have hnonab : ¬ IsLieAbelian HeisenbergZMod2Alg := by
    intro hab
    have h0 := hab.trivial (basisVec 1) (basisVec 2)
    rw [hbr01] at h0
    exact he0_ne h0
  have hgen : LieSubalgebra.lieSpan (ZMod 2) HeisenbergZMod2Alg
      ({basisVec 1, basisVec 2} : Set HeisenbergZMod2Alg) = ⊤ := by
    rw [eq_top_iff]; intro x _
    let S := LieSubalgebra.lieSpan (ZMod 2) HeisenbergZMod2Alg
      ({basisVec 1, basisVec 2} : Set HeisenbergZMod2Alg)
    have he1 : basisVec 1 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
    have he2 : basisVec 2 ∈ S := LieSubalgebra.subset_lieSpan (by simp)
    have he0 : basisVec 0 ∈ S := by
      rw [← hbr01]; exact S.lie_mem he1 he2
    rw [hdecomp x]
    exact S.add_mem (S.add_mem (S.smul_mem _ he0) (S.smul_mem _ he1)) (S.smul_mem _ he2)
  refine ⟨hnil, hnonab, hgen, ?_⟩
  intro Φ hΦ
  rw [LieEquiv.isProperLocalAutomorphism_iff] at hΦ
  rcases hΦ with ⟨hΦ_loc, hΦ_not_glob⟩
  have hΦ_bij : Function.Bijective Φ := hΦ_loc.injective.bijective_of_finite
  have he0_lcs1 : basisVec 0 ∈
      LieModule.lowerCentralSeries (ZMod 2) HeisenbergZMod2Alg HeisenbergZMod2Alg 1 := by
    rw [← hbr01, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hΦe0 : Φ (basisVec 0) = basisVec 0 := by
    rcases heisenbergZMod2_mem_lcs1_eq_zero_or_basis0
      (hΦ_loc.map_mem_lowerCentralSeries he0_lcs1) with h0 | h1
    · exact absurd (hΦ_loc.injective (h0.trans (map_zero Φ).symm)) he0_ne
    · exact h1
  have hc_right : ∀ u : HeisenbergZMod2Alg, ⁅u, basisVec 0⁆ = 0 := by
    intro u; ext i; fin_cases i <;> simp
  have hc_left : ∀ u : HeisenbergZMod2Alg, ⁅basisVec 0, u⁆ = 0 := by
    intro u; ext i; fin_cases i <;> simp
  have hΦ_bracket : ∀ x y : HeisenbergZMod2Alg,
      ⁅Φ x, Φ y⁆ = (x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1) •
        ⁅Φ (basisVec 1), Φ (basisVec 2)⁆ := by
    intro x y
    have hΦx : Φ x = x.coords 0 • basisVec 0 + x.coords 1 • Φ (basisVec 1) +
        x.coords 2 • Φ (basisVec 2) := by
      conv_lhs => rw [hdecomp x]
      simp only [map_add, map_smul, hΦe0]
    have hΦy : Φ y = y.coords 0 • basisVec 0 + y.coords 1 • Φ (basisVec 1) +
        y.coords 2 • Φ (basisVec 2) := by
      conv_lhs => rw [hdecomp y]
      simp only [map_add, map_smul, hΦe0]
    have hskew : ⁅Φ (basisVec 2), Φ (basisVec 1)⁆ = -⁅Φ (basisVec 1), Φ (basisVec 2)⁆ := by
      rw [← lie_skew]
    rw [hΦx, hΦy]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hc_left, hc_right, smul_zero,
      zero_add, add_zero, hskew]
    module
  have hbr_ne : ⁅Φ (basisVec 1), Φ (basisVec 2)⁆ ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hΦ_bij.2 (basisVec 1)
    obtain ⟨v, hv⟩ := hΦ_bij.2 (basisVec 2)
    have hbr := hΦ_bracket u v
    rw [hu, hv, hbr01, h0, smul_zero] at hbr
    exact he0_ne hbr
  have hbr_eq : ⁅Φ (basisVec 1), Φ (basisVec 2)⁆ = basisVec 0 := by
    have hmem : ⁅Φ (basisVec 1), Φ (basisVec 2)⁆ ∈
        LieModule.lowerCentralSeries (ZMod 2) HeisenbergZMod2Alg HeisenbergZMod2Alg 1 :=
      LieModule.lie_mem_lowerCentralSeries_succ (Φ (basisVec 1))
        (by rw [LieModule.lowerCentralSeries_zero]; exact LieSubmodule.mem_top _)
    rcases heisenbergZMod2_mem_lcs1_eq_zero_or_basis0 hmem with h0 | h1
    · exact absurd h0 hbr_ne
    · exact h1
  let eΦ : HeisenbergZMod2Alg ≃ₗ[ZMod 2] HeisenbergZMod2Alg :=
    LinearEquiv.ofBijective Φ hΦ_bij
  let φ : HeisenbergZMod2Alg ≃ₗ⁅ZMod 2⁆ HeisenbergZMod2Alg :=
    { eΦ with
      map_lie' := fun {x y} ↦ by
        change Φ ⁅x, y⁆ = ⁅Φ x, Φ y⁆
        rw [hΦ_bracket x y, hbr_eq]
        have hxy : ⁅x, y⁆ = (x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1) • basisVec 0 := by
          ext i; fin_cases i <;> simp
        rw [hxy, map_smul, hΦe0] }
  exact hΦ_not_glob ⟨φ, by ext x; rfl⟩

end Papers.arxiv_2405_04209

end
