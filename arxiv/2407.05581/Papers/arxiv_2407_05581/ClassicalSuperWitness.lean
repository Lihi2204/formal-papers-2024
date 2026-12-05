module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.ClassicalSuperBiderivations
public import Papers.arxiv_2407_05581.Sl21Superalgebra
import Mathlib.Data.Matrix.Basis

/-!
# Concrete Classical Simple Witness: `sl(2|1)` over `ℂ` (`arXiv:2407.05581` §4.6)

Proves simplicity (`IsSimpleLieSuperalgebra`) and complete reducibility of `sl(2|1)₁` as an
`sl(2|1)₀`-module (`ComplementedLattice`) for the `8`-dimensional complex Lie superalgebra
`Sl21` constructed in `Papers.arxiv_2407_05581.Sl21Superalgebra`, instantiates
`IsClassicalSimpleLieSuperalgebra`, and verifies joint non-vacuity of the Section 4.6 vanishing
theorems with nontrivial even center `ℂ Z`.

## Main declarations

- `Papers.arxiv_2407_05581.instIsSimpleLieSuperalgebraSl21`,
  `Papers.arxiv_2407_05581.instIsClassicalSimpleLieSuperalgebraSl21`: simplicity and classical
  simplicity instances for `sl(2|1)`.
- `Papers.arxiv_2407_05581.sl21_center_even_ne_bot`,
  `Papers.arxiv_2407_05581.sl21_symmetric_superBiderivation_eq_zero_via_main`,
  `Papers.arxiv_2407_05581.sl21_classicalSimple_witness`: joint non-vacuity witness with
  nontrivial even center and vanishing of all super-symmetric biderivations.

## Source correspondence

- Section 4.6 (`main.tex`, lines 797–801):
  concrete witness for `IsSimpleLieSuperalgebra`, `IsClassicalSimpleLieSuperalgebra`,
  `symmetric_superBiderivation_eq_zero`, and `symmetric_superBiderivation_classicalSimple_eq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti Superalgebra

open scoped Papers.arxiv_2407_05581

private lemma eq_zero_of_neg_eq_c {z : ℂ} (h : -z = z) : z = 0 :=
  (mul_eq_zero.mp (by linear_combination -h : (2 : ℂ) * z = 0)).resolve_left two_ne_zero

/-! ### Superbracket table on the `sl(2|1)` basis -/

private lemma eq_sum_even_of_mem_zero {x : Sl21} (hx : x ∈ sl21Grading 0) :
    ∃ a b c d : ℂ, x = a • sl21E + b • sl21F + c • sl21H + d • sl21Z := by
  obtain ⟨h01, h10⟩ := mem_gl21Grading_zero_iff.mp (mem_sl21Grading_iff.mp hx)
  refine ⟨x.toMatrix (.inl 0) (.inl 1), x.toMatrix (.inl 1) (.inl 0),
    (2⁻¹ : ℂ) * (x.toMatrix (.inl 0) (.inl 0) - x.toMatrix (.inl 1) (.inl 1)),
    (2⁻¹ : ℂ) * (x.toMatrix (.inl 0) (.inl 0) + x.toMatrix (.inl 1) (.inl 1)), ?_⟩
  conv_lhs => rw [sl21_eq_sum_coords x]
  simp [h01, h10]

private lemma eq_sum_odd_of_mem_one {x : Sl21} (hx : x ∈ sl21Grading 1) :
    ∃ a₀ a₁ b₀ b₁ : ℂ, x = a₀ • sl21U0 + a₁ • sl21U1 + b₀ • sl21V0 + b₁ • sl21V1 := by
  obtain ⟨h00, _⟩ := mem_gl21Grading_one_iff.mp (mem_sl21Grading_iff.mp hx)
  refine ⟨x.toMatrix (.inl 0) (.inr 0), x.toMatrix (.inl 1) (.inr 0),
    x.toMatrix (.inr 0) (.inl 0), x.toMatrix (.inr 0) (.inl 1), ?_⟩
  conv_lhs => rw [sl21_eq_sum_coords x]
  simp [h00]

private lemma sl21_bracket_eq {i j : ZMod 2} {x y z : Sl21}
    (hx : x ∈ sl21Grading i) (hy : y ∈ sl21Grading j)
    (h : supercommutator i j x.toMatrix y.toMatrix = z.toMatrix) :
    LieSuperalgebra.bracket sl21Grading x y = z :=
  Sl21.ext (by rw [toMatrix_sl21Bracket_of_mem hx hy, h])

private lemma bracket_sl21H_sl21E :
    LieSuperalgebra.bracket sl21Grading sl21H sl21E = (2 : ℂ) • sl21E :=
  sl21_bracket_eq sl21H_mem_zero sl21E_mem_zero <| Matrix.ext fun i j ↦ by
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [supercommutator_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; norm_num

private lemma bracket_sl21Z_even {x : Sl21} (hx : x ∈ sl21Grading 0) :
    LieSuperalgebra.bracket sl21Grading sl21Z x = 0 := by
  obtain ⟨h01, h10⟩ := mem_gl21Grading_zero_iff.mp (mem_sl21Grading_iff.mp hx)
  refine sl21_bracket_eq sl21Z_mem_zero hx <| Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [supercommutator_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      h01, h10]; ring

private lemma bracket_sl21Z_odd_basis :
    LieSuperalgebra.bracket sl21Grading sl21Z sl21U0 = -sl21U0 ∧
    LieSuperalgebra.bracket sl21Grading sl21Z sl21U1 = -sl21U1 ∧
    LieSuperalgebra.bracket sl21Grading sl21Z sl21V0 = sl21V0 ∧
    LieSuperalgebra.bracket sl21Grading sl21Z sl21V1 = sl21V1 := by
  refine ⟨sl21_bracket_eq sl21Z_mem_zero sl21U0_mem_one ?_,
    sl21_bracket_eq sl21Z_mem_zero sl21U1_mem_one ?_,
    sl21_bracket_eq sl21Z_mem_zero sl21V0_mem_one ?_,
    sl21_bracket_eq sl21Z_mem_zero sl21V1_mem_one ?_⟩ <;>
  · ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [supercommutator_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; norm_num

private lemma bracket_sl21_even_oddU :
    LieSuperalgebra.bracket sl21Grading sl21H sl21U0 = sl21U0 ∧
    LieSuperalgebra.bracket sl21Grading sl21H sl21U1 = -sl21U1 ∧
    LieSuperalgebra.bracket sl21Grading sl21E sl21U1 = sl21U0 ∧
    LieSuperalgebra.bracket sl21Grading sl21F sl21U0 = sl21U1 := by
  refine ⟨sl21_bracket_eq sl21H_mem_zero sl21U0_mem_one ?_,
    sl21_bracket_eq sl21H_mem_zero sl21U1_mem_one ?_,
    sl21_bracket_eq sl21E_mem_zero sl21U1_mem_one ?_,
    sl21_bracket_eq sl21F_mem_zero sl21U0_mem_one ?_⟩ <;>
  · ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [supercommutator_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma bracket_sl21_even_oddV :
    LieSuperalgebra.bracket sl21Grading sl21H sl21V0 = -sl21V0 ∧
    LieSuperalgebra.bracket sl21Grading sl21H sl21V1 = sl21V1 ∧
    LieSuperalgebra.bracket sl21Grading sl21E sl21V0 = -sl21V1 ∧
    LieSuperalgebra.bracket sl21Grading sl21F sl21V1 = -sl21V0 := by
  refine ⟨sl21_bracket_eq sl21H_mem_zero sl21V0_mem_one ?_,
    sl21_bracket_eq sl21H_mem_zero sl21V1_mem_one ?_,
    sl21_bracket_eq sl21E_mem_zero sl21V0_mem_one ?_,
    sl21_bracket_eq sl21F_mem_zero sl21V1_mem_one ?_⟩ <;>
  · ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [supercommutator_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma bracket_sl21_oddU_oddV :
    LieSuperalgebra.bracket sl21Grading sl21U0 sl21V1 = sl21E ∧
    LieSuperalgebra.bracket sl21Grading sl21U1 sl21V0 = sl21F ∧
    LieSuperalgebra.bracket sl21Grading sl21U0 sl21V0 = (2⁻¹ : ℂ) • (sl21H + sl21Z) ∧
    LieSuperalgebra.bracket sl21Grading sl21U1 sl21V1 = (2⁻¹ : ℂ) • (sl21Z - sl21H) := by
  refine ⟨sl21_bracket_eq sl21U0_mem_one sl21V1_mem_one ?_,
    sl21_bracket_eq sl21U1_mem_one sl21V0_mem_one ?_,
    sl21_bracket_eq sl21U0_mem_one sl21V0_mem_one ?_,
    sl21_bracket_eq sl21U1_mem_one sl21V1_mem_one ?_⟩
  · ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [supercommutator_one_one]
  · ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [supercommutator_one_one]
  · (ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [supercommutator_one_one]); norm_num
  · (ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [supercommutator_one_one]); norm_num

private lemma bracket_sl21Z_bracket_sl21Z {v : Sl21} (hv : v ∈ sl21Grading 1) :
    LieSuperalgebra.bracket sl21Grading sl21Z (LieSuperalgebra.bracket sl21Grading sl21Z v) = v
    := by
  obtain ⟨a₀, a₁, b₀, b₁, rfl⟩ := eq_sum_odd_of_mem_one hv
  simp only [map_add, map_smul, bracket_sl21Z_odd_basis.1, bracket_sl21Z_odd_basis.2.1,
    bracket_sl21Z_odd_basis.2.2.1, bracket_sl21Z_odd_basis.2.2.2, map_neg, smul_neg, neg_neg]

/-! ### Complete reducibility of `sl(2|1)₁` as an `sl(2|1)₀`-module -/

private def sl21Z₀ : ↥(sl21Grading 0) := ⟨sl21Z, sl21Z_mem_zero⟩
private def sl21H₀ : ↥(sl21Grading 0) := ⟨sl21H, sl21H_mem_zero⟩
private def sl21E₀ : ↥(sl21Grading 0) := ⟨sl21E, sl21E_mem_zero⟩
private def sl21F₀ : ↥(sl21Grading 0) := ⟨sl21F, sl21F_mem_zero⟩
private def sl21U0₁ : ↥(sl21Grading 1) := ⟨sl21U0, sl21U0_mem_one⟩
private def sl21U1₁ : ↥(sl21Grading 1) := ⟨sl21U1, sl21U1_mem_one⟩
private def sl21V0₁ : ↥(sl21Grading 1) := ⟨sl21V0, sl21V0_mem_one⟩
private def sl21V1₁ : ↥(sl21Grading 1) := ⟨sl21V1, sl21V1_mem_one⟩

private lemma sl21Z₀_mem_center : sl21Z₀ ∈ LieAlgebra.center ℂ ↥(sl21Grading 0) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro x
  rw [← lie_skew, neg_eq_zero]
  exact Subtype.ext <| by simp [coe_evenBracket, sl21Z₀, bracket_sl21Z_even x.2]

private lemma bracket_even_sl21Z₀ (x : ↥(sl21Grading 0)) : ⁅x, sl21Z₀⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule ℂ _ _ sl21Z₀).mp sl21Z₀_mem_center x

private def sl21OddU : LieSubmodule ℂ ↥(sl21Grading 0) ↥(sl21Grading 1) where
  carrier := {v : ↥(sl21Grading 1) | ⁅sl21Z₀, v⁆ = -v}
  zero_mem' := by simp
  add_mem' := fun ha hb ↦ by change ⁅sl21Z₀, _ + _⁆ = _; rw [lie_add, ha, hb, neg_add]
  smul_mem' := fun c _ ha ↦ by change ⁅sl21Z₀, c • _⁆ = _; rw [lie_smul, ha, smul_neg]
  lie_mem := fun {x v} hv ↦ by
    change ⁅sl21Z₀, ⁅x, v⁆⁆ = -⁅x, v⁆
    rw [leibniz_lie, show ⁅sl21Z₀, x⁆ = 0 by rw [← lie_skew, bracket_even_sl21Z₀, neg_zero],
      zero_lie, zero_add, hv, lie_neg]

private def sl21OddV : LieSubmodule ℂ ↥(sl21Grading 0) ↥(sl21Grading 1) where
  carrier := {v : ↥(sl21Grading 1) | ⁅sl21Z₀, v⁆ = v}
  zero_mem' := by simp
  add_mem' := fun ha hb ↦ by change ⁅sl21Z₀, _ + _⁆ = _; rw [lie_add, ha, hb]
  smul_mem' := fun c _ ha ↦ by change ⁅sl21Z₀, c • _⁆ = _; rw [lie_smul, ha]
  lie_mem := fun {x v} hv ↦ by
    change ⁅sl21Z₀, ⁅x, v⁆⁆ = ⁅x, v⁆
    rw [leibniz_lie, show ⁅sl21Z₀, x⁆ = 0 by rw [← lie_skew, bracket_even_sl21Z₀, neg_zero],
      zero_lie, zero_add, hv]

private lemma sl21U0_mem_oddU : sl21U0₁ ∈ sl21OddU :=
  Subtype.ext (by simp [sl21Z₀, sl21U0₁, bracket_sl21Z_odd_basis.1])
private lemma sl21U1_mem_oddU : sl21U1₁ ∈ sl21OddU :=
  Subtype.ext (by simp [sl21Z₀, sl21U1₁, bracket_sl21Z_odd_basis.2.1])
private lemma sl21V0_mem_oddV : sl21V0₁ ∈ sl21OddV :=
  Subtype.ext (by simp [sl21Z₀, sl21V0₁, bracket_sl21Z_odd_basis.2.2.1])
private lemma sl21V1_mem_oddV : sl21V1₁ ∈ sl21OddV :=
  Subtype.ext (by simp [sl21Z₀, sl21V1₁, bracket_sl21Z_odd_basis.2.2.2])

private lemma mem_sl21OddU_exists {v : ↥(sl21Grading 1)} (hv : v ∈ sl21OddU) :
    ∃ a₀ a₁ : ℂ, v = a₀ • sl21U0₁ + a₁ • sl21U1₁ := by
  obtain ⟨a₀, a₁, b₀, b₁, hveq⟩ := eq_sum_odd_of_mem_one v.2
  have hval : LieSuperalgebra.bracket sl21Grading sl21Z v.1 = -v.1 := congrArg Subtype.val hv
  rw [hveq] at hval
  simp only [map_add, map_smul, bracket_sl21Z_odd_basis.1, bracket_sl21Z_odd_basis.2.1,
    bracket_sl21Z_odd_basis.2.2.1, bracket_sl21Z_odd_basis.2.2.2, smul_neg, neg_add_rev] at hval
  have hmat := congrArg Sl21.toMatrix hval
  have e20 := congrFun (congrFun hmat (.inr 0)) (.inl 0)
  have e21 := congrFun (congrFun hmat (.inr 0)) (.inl 1)
  simp only [Sl21.toMatrix_add, Sl21.toMatrix_neg, Sl21.toMatrix_smul, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, sl21U0_toMatrix, sl21U1_toMatrix,
    sl21V0_toMatrix, sl21V1_toMatrix, Matrix.single_apply, Sum.inl.injEq, reduceCtorEq,
    Fin.isValue, and_self, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, and_false,
    neg_zero, Fin.reduceEq] at e20 e21
  refine ⟨a₀, a₁, Subtype.ext ?_⟩
  rw [eq_zero_of_neg_eq_c e20.symm, eq_zero_of_neg_eq_c e21.symm] at hveq
  simpa [sl21U0₁, sl21U1₁] using hveq

private lemma mem_sl21OddV_exists {v : ↥(sl21Grading 1)} (hv : v ∈ sl21OddV) :
    ∃ b₀ b₁ : ℂ, v = b₀ • sl21V0₁ + b₁ • sl21V1₁ := by
  obtain ⟨a₀, a₁, b₀, b₁, hveq⟩ := eq_sum_odd_of_mem_one v.2
  have hval : LieSuperalgebra.bracket sl21Grading sl21Z v.1 = v.1 := congrArg Subtype.val hv
  rw [hveq] at hval
  simp only [map_add, map_smul, bracket_sl21Z_odd_basis.1, bracket_sl21Z_odd_basis.2.1,
    bracket_sl21Z_odd_basis.2.2.1, bracket_sl21Z_odd_basis.2.2.2, smul_neg] at hval
  have hmat := congrArg Sl21.toMatrix hval
  have e02 := congrFun (congrFun hmat (.inl 0)) (.inr 0)
  have e12 := congrFun (congrFun hmat (.inl 1)) (.inr 0)
  simp only [Sl21.toMatrix_add, Sl21.toMatrix_neg, Sl21.toMatrix_smul, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, sl21U0_toMatrix, sl21U1_toMatrix,
    sl21V0_toMatrix, sl21V1_toMatrix, Matrix.single_apply, Sum.inl.injEq, reduceCtorEq,
    Fin.isValue, and_self, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, false_and,
    neg_zero, Fin.reduceEq] at e02 e12
  refine ⟨b₀, b₁, Subtype.ext ?_⟩
  rw [eq_zero_of_neg_eq_c e02, eq_zero_of_neg_eq_c e12] at hveq
  simpa [sl21V0₁, sl21V1₁] using hveq

private lemma sl21OddU_inf_sl21OddV : sl21OddU ⊓ sl21OddV = ⊥ := by
  rw [eq_bot_iff]; rintro v ⟨hu, hv⟩; rw [LieSubmodule.mem_bot]
  have h2 : -v = v := hu.symm.trans hv
  exact Subtype.ext (Sl21.ext (Matrix.ext fun i j ↦ eq_zero_of_neg_eq_c
    (congrFun (congrFun (congrArg Sl21.toMatrix (congrArg Subtype.val h2)) i) j)))

private lemma lieSubmodule_eq_sup_inf_oddU_oddV
    (N : LieSubmodule ℂ ↥(sl21Grading 0) ↥(sl21Grading 1)) :
    N = (N ⊓ sl21OddU) ⊔ (N ⊓ sl21OddV) := by
  apply le_antisymm _ (sup_le inf_le_left inf_le_left)
  intro x hx
  have hzz : ⁅sl21Z₀, ⁅sl21Z₀, x⁆⁆ = x := Subtype.ext (bracket_sl21Z_bracket_sl21Z x.2)
  let xU : ↥(sl21Grading 1) := (2⁻¹ : ℂ) • (x - ⁅sl21Z₀, x⁆)
  let xV : ↥(sl21Grading 1) := (2⁻¹ : ℂ) • (x + ⁅sl21Z₀, x⁆)
  have hxU_mem : xU ∈ N ⊓ sl21OddU := ⟨N.smul_mem _ (N.sub_mem hx (N.lie_mem hx)), by
    change ⁅sl21Z₀, xU⁆ = -xU; simp only [xU, lie_smul, lie_sub, hzz, ← smul_neg, neg_sub]⟩
  have hxV_mem : xV ∈ N ⊓ sl21OddV := ⟨N.smul_mem _ (N.add_mem hx (N.lie_mem hx)), by
    change ⁅sl21Z₀, xV⁆ = xV; simp only [xV, lie_smul, lie_add, hzz, add_comm]⟩
  have hsum : xU + xV = x := by
    simp only [xU, xV, ← smul_add, sub_add_add_cancel, ← two_smul ℂ x, smul_smul]; norm_num
  exact (LieSubmodule.mem_sup (N ⊓ sl21OddU) (N ⊓ sl21OddV) x).mpr
    ⟨xU, hxU_mem, xV, hxV_mem, hsum⟩

private lemma sl21OddU_sup_sl21OddV : sl21OddU ⊔ sl21OddV = ⊤ := by
  simpa using (lieSubmodule_eq_sup_inf_oddU_oddV ⊤).symm

private lemma eq_bot_or_eq_of_sl2_pair
    {M S : LieSubmodule ℂ ↥(sl21Grading 0) ↥(sl21Grading 1)} (hMS : M ≤ S)
    (e₀ e₁ : ↥(sl21Grading 1))
    (hspan : ∀ v ∈ S, ∃ a₀ a₁ : ℂ, v = a₀ • e₀ + a₁ • e₁)
    (hH0 : ⁅sl21H₀, e₀⁆ = e₀) (hH1 : ⁅sl21H₀, e₁⁆ = -e₁)
    (h01 : ∃ x : ↥(sl21Grading 0), ⁅x, e₀⁆ = e₁)
    (h10 : ∃ x : ↥(sl21Grading 0), ⁅x, e₁⁆ = e₀) :
    M = ⊥ ∨ M = S := by
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  right; apply le_antisymm hMS
  obtain ⟨v, hvM, hv0⟩ : ∃ v ∈ M, v ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hbot ((LieSubmodule.eq_bot_iff M).mpr hcon)
  obtain ⟨a₀, a₁, rfl⟩ := hspan v (hMS hvM)
  have hH : ⁅sl21H₀, a₀ • e₀ + a₁ • e₁⁆ = a₀ • e₀ - a₁ • e₁ := by
    rw [lie_add, lie_smul, lie_smul, hH0, hH1, smul_neg, sub_eq_add_neg]
  have h0M : a₀ • e₀ ∈ M := by
    have hsm : (2⁻¹ : ℂ) • ((a₀ • e₀ + a₁ • e₁) + ⁅sl21H₀, a₀ • e₀ + a₁ • e₁⁆) = a₀ • e₀ := by
      rw [hH]; module
    exact hsm ▸ M.smul_mem _ (M.add_mem hvM (M.lie_mem hvM))
  have h1M : a₁ • e₁ ∈ M := by
    have hsm : (2⁻¹ : ℂ) • ((a₀ • e₀ + a₁ • e₁) - ⁅sl21H₀, a₀ • e₀ + a₁ • e₁⁆) = a₁ • e₁ := by
      rw [hH]; module
    exact hsm ▸ M.smul_mem _ (M.sub_mem hvM (M.lie_mem hvM))
  have hgen : e₀ ∈ M ∧ e₁ ∈ M := by
    by_cases ha₀ : a₀ = 0
    · have ha₁ : a₁ ≠ 0 := fun h ↦ hv0 (by simp [ha₀, h])
      have he₁ : e₁ ∈ M := by simpa [smul_smul, inv_mul_cancel₀ ha₁] using M.smul_mem a₁⁻¹ h1M
      obtain ⟨x, hx⟩ := h10
      exact ⟨hx ▸ M.lie_mem he₁, he₁⟩
    · have he₀ : e₀ ∈ M := by simpa [smul_smul, inv_mul_cancel₀ ha₀] using M.smul_mem a₀⁻¹ h0M
      obtain ⟨x, hx⟩ := h01
      exact ⟨he₀, hx ▸ M.lie_mem he₀⟩
  intro w hw; obtain ⟨c₀, c₁, rfl⟩ := hspan w hw
  exact M.add_mem (M.smul_mem c₀ hgen.1) (M.smul_mem c₁ hgen.2)

private lemma eq_bot_or_eq_sl21OddU {M : LieSubmodule ℂ ↥(sl21Grading 0) ↥(sl21Grading 1)}
    (hM : M ≤ sl21OddU) : M = ⊥ ∨ M = sl21OddU :=
  eq_bot_or_eq_of_sl2_pair hM sl21U0₁ sl21U1₁ (fun _ ↦ mem_sl21OddU_exists)
    (Subtype.ext bracket_sl21_even_oddU.1) (Subtype.ext bracket_sl21_even_oddU.2.1)
    ⟨sl21F₀, Subtype.ext bracket_sl21_even_oddU.2.2.2⟩
    ⟨sl21E₀, Subtype.ext bracket_sl21_even_oddU.2.2.1⟩

private lemma eq_bot_or_eq_sl21OddV {M : LieSubmodule ℂ ↥(sl21Grading 0) ↥(sl21Grading 1)}
    (hM : M ≤ sl21OddV) : M = ⊥ ∨ M = sl21OddV :=
  eq_bot_or_eq_of_sl2_pair hM sl21V1₁ sl21V0₁
    (fun _ hv ↦ let ⟨b₀, b₁, h⟩ := mem_sl21OddV_exists hv; ⟨b₁, b₀, by rw [h, add_comm]⟩)
    (Subtype.ext bracket_sl21_even_oddV.2.1) (Subtype.ext bracket_sl21_even_oddV.1)
    ⟨-sl21F₀, Subtype.ext (by simp [sl21F₀, sl21V1₁, sl21V0₁, bracket_sl21_even_oddV.2.2.2])⟩
    ⟨-sl21E₀, Subtype.ext (by simp [sl21E₀, sl21V0₁, sl21V1₁, bracket_sl21_even_oddV.2.2.1])⟩

private lemma complementedLattice_sl21_odd :
    ComplementedLattice (LieSubmodule ℂ ↥(sl21Grading 0) ↥(sl21Grading 1)) := by
  rw [complementedLattice_iff]; intro N
  have hdecomp := lieSubmodule_eq_sup_inf_oddU_oddV N
  rcases eq_bot_or_eq_sl21OddU (inf_le_right : N ⊓ sl21OddU ≤ sl21OddU) with hU | hU <;>
    rcases eq_bot_or_eq_sl21OddV (inf_le_right : N ⊓ sl21OddV ≤ sl21OddV) with hV | hV
  · rw [hU, hV, bot_sup_eq] at hdecomp; rw [hdecomp]; exact ⟨⊤, isCompl_bot_top⟩
  · rw [hU, hV, bot_sup_eq] at hdecomp; rw [hdecomp]
    exact ⟨sl21OddU, ⟨disjoint_iff.mpr (inf_comm sl21OddV sl21OddU ▸ sl21OddU_inf_sl21OddV),
      codisjoint_iff.mpr (sup_comm sl21OddV sl21OddU ▸ sl21OddU_sup_sl21OddV)⟩⟩
  · rw [hU, hV, sup_bot_eq] at hdecomp; rw [hdecomp]
    exact ⟨sl21OddV, ⟨disjoint_iff.mpr sl21OddU_inf_sl21OddV,
      codisjoint_iff.mpr sl21OddU_sup_sl21OddV⟩⟩
  · rw [hU, hV, sl21OddU_sup_sl21OddV] at hdecomp; rw [hdecomp]; exact ⟨⊥, isCompl_top_bot⟩

/-! ### Simplicity, classical simplicity, and joint non-vacuity witness -/

private lemma sl21H_sl21Z_mem_of_comb {I : Submodule ℂ Sl21}
    (hHZ : (2⁻¹ : ℂ) • (sl21H + sl21Z) ∈ I) (hZH : (2⁻¹ : ℂ) • (sl21Z - sl21H) ∈ I) :
    sl21H ∈ I ∧ sl21Z ∈ I := by
  have hA : sl21H + sl21Z ∈ I := by simpa [smul_smul] using I.smul_mem (2 : ℂ) hHZ
  have hB : sl21Z - sl21H ∈ I := by simpa [smul_smul] using I.smul_mem (2 : ℂ) hZH
  refine ⟨?_, ?_⟩
  · have h : (2⁻¹ : ℂ) • ((sl21H + sl21Z) - (sl21Z - sl21H)) = sl21H := by module
    exact h ▸ I.smul_mem _ (I.sub_mem hA hB)
  · have h : (2⁻¹ : ℂ) • ((sl21H + sl21Z) + (sl21Z - sl21H)) = sl21Z := by module
    exact h ▸ I.smul_mem _ (I.add_mem hA hB)

instance instIsSimpleLieSuperalgebraSl21 : IsSimpleLieSuperalgebra ℂ sl21Grading where
  derivedSubmodule_ne_bot := by
    intro hbot
    have hmem : (2 : ℂ) • sl21E ∈ LieSuperalgebra.derivedSubmodule sl21Grading :=
      bracket_sl21H_sl21E ▸ LieSuperalgebra.bracket_mem_derivedSubmodule sl21Grading sl21H sl21E
    rw [hbot, Submodule.mem_bot] at hmem
    have e01 := congrFun (congrFun (congrArg Sl21.toMatrix hmem) (.inl 0)) (.inl 1)
    simp at e01
  eq_bot_or_eq_top := by
    intro I hI
    by_cases hIbot : I = ⊥
    · exact Or.inl hIbot
    right
    let I₁ : LieSubmodule ℂ ↥(sl21Grading 0) ↥(sl21Grading 1) :=
      { carrier := {v : ↥(sl21Grading 1) | v.1 ∈ I}
        zero_mem' := I.zero_mem, add_mem' := fun ha hb ↦ I.add_mem ha hb
        smul_mem' := fun c _ ha ↦ I.smul_mem c ha
        lie_mem := fun {x v} hv ↦ hI.bracket_mem_left x.1 hv }
    have hI₁_ne_bot : I₁ ≠ ⊥ := by
      intro hbot1
      have hI₁_zero : ∀ v ∈ sl21Grading 1, v ∈ I → v = 0 := fun v hv1 hvI ↦ by
        have hm : (⟨v, hv1⟩ : ↥(sl21Grading 1)) ∈ I₁ := hvI
        rw [hbot1, LieSubmodule.mem_bot] at hm; exact congrArg Subtype.val hm
      obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hIbot (eq_bot_iff.mpr fun y hy ↦ hcon y hy)
      have hx1 : proj sl21Grading 1 x = 0 :=
        hI₁_zero _ (proj_mem sl21Grading 1 x) (hI.isGradedSubmodule 1 x hxI)
      have hx0_mem : x ∈ sl21Grading 0 := by
        have hsum := proj_zero_add_proj_one sl21Grading x
        rw [hx1, add_zero] at hsum; exact hsum ▸ proj_mem sl21Grading 0 x
      obtain ⟨a, b, c, d, rfl⟩ := eq_sum_even_of_mem_zero hx0_mem
      have hU0 : LieSuperalgebra.bracket sl21Grading
          (a • sl21E + b • sl21F + c • sl21H + d • sl21Z) sl21U0 = 0 := hI₁_zero _ (by
        simpa only [zero_add] using LieSuperalgebra.bracket_mem_grading hx0_mem sl21U0_mem_one)
        (hI.bracket_mem_right hxI sl21U0)
      have hU1 : LieSuperalgebra.bracket sl21Grading
          (a • sl21E + b • sl21F + c • sl21H + d • sl21Z) sl21U1 = 0 := hI₁_zero _ (by
        simpa only [zero_add] using LieSuperalgebra.bracket_mem_grading hx0_mem sl21U1_mem_one)
        (hI.bracket_mem_right hxI sl21U1)
      have hU0m := congrArg Sl21.toMatrix hU0; have hU1m := congrArg Sl21.toMatrix hU1
      rw [toMatrix_sl21Bracket_of_mem hx0_mem sl21U0_mem_one] at hU0m
      rw [toMatrix_sl21Bracket_of_mem hx0_mem sl21U1_mem_one] at hU1m
      have e0 := congrFun (congrFun hU0m (.inl 0)) (.inr 0)
      have e1 := congrFun (congrFun hU0m (.inl 1)) (.inr 0)
      have e2 := congrFun (congrFun hU1m (.inl 0)) (.inr 0)
      have e3 := congrFun (congrFun hU1m (.inl 1)) (.inr 0)
      simp only [supercommutator_def, koszulSign_zero_left, one_smul, Matrix.sub_apply,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Sl21.toMatrix_add, Sl21.toMatrix_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        sl21E_toMatrix, sl21F_toMatrix, sl21H_toMatrix, sl21Z_toMatrix, sl21U0_toMatrix,
        sl21U1_toMatrix] at e0 e1 e2 e3
      norm_num at e0 e1 e2 e3
      have hb : b = 0 := e1; have ha : a = 0 := e2
      have hc : c = 0 := by linear_combination (2⁻¹ : ℂ) * (e0 - e3)
      have hd : d = 0 := by linear_combination -(2⁻¹ : ℂ) * (e0 + e3)
      exact hx0 (by simp [ha, hb, hc, hd])
    have hUV : sl21OddU ≤ I₁ ∨ sl21OddV ≤ I₁ := by
      have hdec := lieSubmodule_eq_sup_inf_oddU_oddV I₁
      by_cases hU0 : I₁ ⊓ sl21OddU = ⊥
      · rw [hU0, bot_sup_eq] at hdec
        rcases eq_bot_or_eq_sl21OddV (inf_le_right : I₁ ⊓ sl21OddV ≤ sl21OddV) with hV | hV
        · exfalso; apply hI₁_ne_bot; rw [hdec, hV]
        · exact Or.inr (hV ▸ inf_le_left)
      · exact Or.inl (((eq_bot_or_eq_sl21OddU
          (inf_le_right : I₁ ⊓ sl21OddU ≤ sl21OddU)).resolve_left hU0) ▸ inf_le_left)
    have hbasis : sl21E ∈ I ∧ sl21F ∈ I ∧ sl21H ∈ I ∧ sl21Z ∈ I ∧
        sl21U0 ∈ I ∧ sl21U1 ∈ I ∧ sl21V0 ∈ I ∧ sl21V1 ∈ I := by
      rcases hUV with hU | hV
      · have hu0 : sl21U0 ∈ I := hU sl21U0_mem_oddU; have hu1 : sl21U1 ∈ I := hU sl21U1_mem_oddU
        obtain ⟨hH, hZ⟩ := sl21H_sl21Z_mem_of_comb
          (bracket_sl21_oddU_oddV.2.2.1 ▸ hI.bracket_mem_right hu0 sl21V0)
          (bracket_sl21_oddU_oddV.2.2.2 ▸ hI.bracket_mem_right hu1 sl21V1)
        exact ⟨bracket_sl21_oddU_oddV.1 ▸ hI.bracket_mem_right hu0 sl21V1,
          bracket_sl21_oddU_oddV.2.1 ▸ hI.bracket_mem_right hu1 sl21V0, hH, hZ, hu0, hu1,
          bracket_sl21Z_odd_basis.2.2.1 ▸ hI.bracket_mem_right hZ sl21V0,
          bracket_sl21Z_odd_basis.2.2.2 ▸ hI.bracket_mem_right hZ sl21V1⟩
      · have hv0 : sl21V0 ∈ I := hV sl21V0_mem_oddV; have hv1 : sl21V1 ∈ I := hV sl21V1_mem_oddV
        obtain ⟨hH, hZ⟩ := sl21H_sl21Z_mem_of_comb
          (bracket_sl21_oddU_oddV.2.2.1 ▸ hI.bracket_mem_left sl21U0 hv0)
          (bracket_sl21_oddU_oddV.2.2.2 ▸ hI.bracket_mem_left sl21U1 hv1)
        have hu0 : sl21U0 ∈ I := by
          simpa [bracket_sl21Z_odd_basis.1] using I.neg_mem (hI.bracket_mem_right hZ sl21U0)
        have hu1 : sl21U1 ∈ I := by
          simpa [bracket_sl21Z_odd_basis.2.1] using I.neg_mem (hI.bracket_mem_right hZ sl21U1)
        exact ⟨bracket_sl21_oddU_oddV.1 ▸ hI.bracket_mem_left sl21U0 hv1,
          bracket_sl21_oddU_oddV.2.1 ▸ hI.bracket_mem_left sl21U1 hv0, hH, hZ, hu0, hu1, hv0, hv1⟩
    rw [eq_top_iff]; intro x _; rw [sl21_eq_sum_coords x]
    repeat' apply I.add_mem
    all_goals apply I.smul_mem; tauto

instance instIsClassicalSimpleLieSuperalgebraSl21 :
    IsClassicalSimpleLieSuperalgebra ℂ sl21Grading where
  complementedLattice_odd := complementedLattice_sl21_odd

/-- The even part of `sl(2|1)` has nontrivial center (spanned by `Z = diag(1, 1, 2)`). -/
theorem sl21_center_even_ne_bot : LieAlgebra.center ℂ ↥(sl21Grading 0) ≠ ⊥ := by
  intro hbot
  have hz : sl21Z₀ ∈ (⊥ : LieIdeal ℂ ↥(sl21Grading 0)) := hbot ▸ sl21Z₀_mem_center
  rw [LieSubmodule.mem_bot] at hz
  have e22 := congrFun (congrFun
    (congrArg Sl21.toMatrix (congrArg Subtype.val hz)) (.inr 0)) (.inr 0)
  simp [sl21Z₀] at e22

/-- Every super-symmetric biderivation on `sl(2|1)` vanishes, deduced via
`symmetric_superBiderivation_eq_zero`. -/
theorem sl21_symmetric_superBiderivation_eq_zero_via_main {d : ZMod 2}
    {δ : Sl21 →ₗ[ℂ] Sl21 →ₗ[ℂ] Sl21} (hδ : IsSymmetricSuperBiderivation sl21Grading d δ) :
    δ = 0 := by
  have _instRed : LieAlgebra.HasCentralRadical ℂ ↥(sl21Grading 0) :=
    hasCentralRadical_even_of_isClassicalSimple sl21Grading
  have hbot : LieModule.maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(sl21Grading 0) 1)
      ↥(sl21Grading 1) = ⊥ := maxTrivSubmodule_derivedSeries_even_odd_eq_bot sl21Grading
  have hcent : Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ
      (LieAlgebra.derivedSeries ℂ ↥(sl21Grading 0) 1) ↥(sl21Grading 1)) ≤ 1 := by
    rw [hbot, Module.finrank_zero_of_subsingleton]; exact zero_le_one
  exact symmetric_superBiderivation_eq_zero sl21Grading
    (derivedSubmodule_eq_top_of_isSimple sl21Grading) hcent hδ

/-- Joint non-vacuity witness on the `8`-dimensional complex classical simple Lie superalgebra
`sl(2|1)`: all structural properties hold simultaneously with a nontrivial even center, and
every super-symmetric biderivation on `sl(2|1)` vanishes. -/
theorem sl21_classicalSimple_witness :
    FiniteDimensional ℂ Sl21 ∧
      Module.finrank ℂ Sl21 = 8 ∧
      LieSuperalgebra.derivedSubmodule sl21Grading = ⊤ ∧
      LieAlgebra.HasCentralRadical ℂ ↥(sl21Grading 0) ∧
      LieAlgebra.center ℂ ↥(sl21Grading 0) ≠ ⊥ ∧
      LieModule.maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(sl21Grading 0) 1)
        ↥(sl21Grading 1) = ⊥ ∧
      (∀ (d : ZMod 2) (δ : Sl21 →ₗ[ℂ] Sl21 →ₗ[ℂ] Sl21),
        IsSymmetricSuperBiderivation sl21Grading d δ → δ = 0) :=
  ⟨instFiniteDimensionalSl21, finrank_sl21, derivedSubmodule_eq_top_of_isSimple sl21Grading,
    hasCentralRadical_even_of_isClassicalSimple sl21Grading, sl21_center_even_ne_bot,
    maxTrivSubmodule_derivedSeries_even_odd_eq_bot sl21Grading,
    fun _ _ hδ ↦ symmetric_superBiderivation_classicalSimple_eq_zero sl21Grading hδ⟩

end Papers.arxiv_2407_05581
