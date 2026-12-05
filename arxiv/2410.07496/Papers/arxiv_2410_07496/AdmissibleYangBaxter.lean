module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshui Ma, Feiyan Song, "Admissible
   Yang-Baxter equation for Nijenhuis perm algebras", arXiv:2410.07496,
   https://arxiv.org/abs/2410.07496, DOI: https://doi.org/10.5802/jolt.1436. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.PermAlgebra.YangBaxter
public import Papers.arxiv_2410_07496.NijenhuisPerm
public import Papers.arxiv_2410_07496.BialgebrasAndManinTriples

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Coboundary Nijenhuis Perm Bialgebras, Admissible PYBE, and `O`-Operators

Formalization of coboundary Nijenhuis perm bialgebras, the `S`-admissible perm Yang-Baxter
equation (`PYBE`), `tensorSharp` characterization, weak and full `O`-operators on Nijenhuis perm
algebras, semidirect product admissibility and `PYBE` theorems, and concrete non-vacuity
witnesses over `ℚ × ℚ` under standard Lean axioms.

## Main declarations

- **Coboundary Nijenhuis perm bialgebras**:
  `Papers.arxiv_2410_07496.IsCoboundaryNijenhuisPermBialgebra`,
  `Papers.arxiv_2410_07496.isBialgebra_coboundaryComul_perm_iff`,
  `Papers.arxiv_2410_07496.disprove_coboundary_eq_jp_literal`,
  `Papers.arxiv_2410_07496.disprove_coboundary_eq_hs_literal`,
  `Papers.arxiv_2410_07496.isNijenhuisCoalgOp_coboundaryComul_iff`,
  `Papers.arxiv_2410_07496.coAdmissible_snd_coboundaryComul_iff`,
  `Papers.arxiv_2410_07496.coAdmissible_fst_coboundaryComul_iff`,
  `Papers.arxiv_2410_07496.sq_sub_sq_eq_zero_of_rTensor_sub_lTensor`,
  `Papers.arxiv_2410_07496.sq_sub_sq_eq_zero_of_lTensor_sub_rTensor`,
  `Papers.arxiv_2410_07496.rTensor_sub_lTensor_iff_of_isSymmTensor`,
  `Papers.arxiv_2410_07496.isNijenhuisPermBialgebra_coboundaryComul_iff`.
- **`S`-admissible PYBE & `tensorSharp`**:
  `Papers.arxiv_2410_07496.IsAdmissiblePermYBESolution`,
  `Papers.arxiv_2410_07496.isNijenhuisPermBialgebra_coboundaryComul_of_symm`,
  `Papers.arxiv_2410_07496.IsAdmissiblePermYBESolution.isNijenhuisPermBialgebra_coboundaryComul`,
  `Papers.arxiv_2410_07496.IsNondegenerateTensor`,
  `Papers.arxiv_2410_07496.isAdmissiblePermYBESolution_iff_isOOperator_intertwine`,
  `Papers.arxiv_2410_07496.isAdmissiblePermYBESolution_iff_tensorSharp_eqs`.
- **`O`-operators & semidirect theorems**:
  `Papers.arxiv_2410_07496.IsWeakOOperator`,
  `Papers.arxiv_2410_07496.IsNijenhuisOOperator`,
  `Papers.arxiv_2410_07496.isAdmissiblePermYBESolution_iff_isWeakOOperator`,
  `Papers.arxiv_2410_07496.isAdmissiblePermYBESolution_iff_isNijenhuisOOperator`,
  `Papers.arxiv_2410_07496.isPermYBESolution_semidirect_perm_iff`,
  `Papers.arxiv_2410_07496.isNijenhuisPermAlg_and_isAdmissible_semidirect_iff`,
  `Papers.arxiv_2410_07496.isNijenhuisPermAlg_and_isAdmissible_semidirect_dual_iff`,
  `Papers.arxiv_2410_07496.isNijenhuisPermAlg_and_isAdmissible_semidirect_equivalences`,
  `Papers.arxiv_2410_07496.isAdmissiblePermYBESolution_semidirect_iff`,
  `Papers.arxiv_2410_07496.isNijenhuisPermAlg_and_isAdmissiblePermYBESolution_semidirect_iff`,
  `Papers.arxiv_2410_07496.isNijenhuisPermBialgebra_semidirect_of_isNijenhuisOOperator`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2410_07496.rightProj_admissible_pybe_witness`,
  `Papers.arxiv_2410_07496.rightProj_oOperator_nijenhuis_semidirect_witness`.

## Source correspondence (`NijPermBialgs.tex`, `arXiv:2410.07496`)

- `\label{de:bh}`, `\label{eq:ji}`-`\label{eq:hs}`,
  `\label{thm:ggg}`: `IsCoboundaryNijenhuisPermBialgebra`,
  `isBialgebra_coboundaryComul_perm_iff`, `disprove_coboundary_eq_jp_literal`,
  `disprove_coboundary_eq_hs_literal`, `isNijenhuisCoalgOp_coboundaryComul_iff`,
  `coAdmissible_snd_coboundaryComul_iff`, `coAdmissible_fst_coboundaryComul_iff`,
  `sq_sub_sq_eq_zero_of_rTensor_sub_lTensor`, `sq_sub_sq_eq_zero_of_lTensor_sub_rTensor`,
  `rTensor_sub_lTensor_iff_of_isSymmTensor`,
  `isNijenhuisPermBialgebra_coboundaryComul_iff`.
- `\label{cor:gm}`, `\label{thm:x}`:
  `IsAdmissiblePermYBESolution`, `isNijenhuisPermBialgebra_coboundaryComul_of_symm`,
  `IsAdmissiblePermYBESolution.isNijenhuisPermBialgebra_coboundaryComul`,
  `IsNondegenerateTensor`, `isAdmissiblePermYBESolution_iff_isOOperator_intertwine`,
  `isAdmissiblePermYBESolution_iff_tensorSharp_eqs`.
- `\label{de:hc}`, `\label{thm:hnv}`:
  `IsWeakOOperator`, `IsNijenhuisOOperator`,
  `isAdmissiblePermYBESolution_iff_isWeakOOperator`,
  `isAdmissiblePermYBESolution_iff_isNijenhuisOOperator`,
  `isPermYBESolution_semidirect_perm_iff`,
  `isNijenhuisPermAlg_and_isAdmissible_semidirect_iff`,
  `isNijenhuisPermAlg_and_isAdmissible_semidirect_dual_iff`,
  `isNijenhuisPermAlg_and_isAdmissible_semidirect_equivalences`,
  `isAdmissiblePermYBESolution_semidirect_iff`,
  `isNijenhuisPermAlg_and_isAdmissiblePermYBESolution_semidirect_iff`,
  `isNijenhuisPermBialgebra_semidirect_of_isNijenhuisOOperator`.

## Formalization Notes

1. `NijPermBialgs.tex:641-642`: the quoted condition from `[Hou]` includes
   `+ (\mathrm{id} \otimes R(yx))(r - \tau(r))` on the right-hand side instead of
   `+ (L(y) \otimes L(x))(r - \tau(r))` (which vanishes under `\label{eq:jd}`), and fails on
   `(ℚ × ℚ, rightProjPermMul ℚ)` with `r = (1, 0) ⊗ₜ (0, 1)` (`disprove_coboundary_eq_jp_literal`).
2. `NijPermBialgs.tex:647,652,654-655`: the quoted `T(r)` and `M(r)` terms
   contain index misprints relative to `permJTens`, `permTTens`, and `permMTens`, and fail on
   `(ℚ × ℚ, rightProjPermMul ℚ)` with `r = (1, 0) ⊗ₜ (0, 1)` (`disprove_coboundary_eq_hs_literal`).
-/

public section

namespace Papers.arxiv_2410_07496

open PermAlgebra
open scoped TensorProduct

/-! ### 1. Coboundary Nijenhuis Perm Bialgebras -/

section CoboundaryNijenhuisPermBialgebra

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-- A Nijenhuis perm bialgebra `(g, mul, Δ, N, S)` is *coboundary* if `Δ = coboundaryComul mul r`
for some `r : g ⊗[K] g`. -/
def IsCoboundaryNijenhuisPermBialgebra (mul : g →ₗ[K] g →ₗ[K] g) (Δ : g →ₗ[K] g ⊗[K] g)
    (N S : g →ₗ[K] g) : Prop :=
  IsNijenhuisPermBialgebra mul Δ N S ∧ ∃ r : g ⊗[K] g, Δ = coboundaryComul mul r

/-- Definitional unfolding of `IsCoboundaryNijenhuisPermBialgebra`. -/
theorem isCoboundaryNijenhuisPermBialgebra_def (mul : g →ₗ[K] g →ₗ[K] g)
    (Δ : g →ₗ[K] g ⊗[K] g) (N S : g →ₗ[K] g) :
    IsCoboundaryNijenhuisPermBialgebra mul Δ N S =
      (IsNijenhuisPermBialgebra mul Δ N S ∧ ∃ r : g ⊗[K] g, Δ = coboundaryComul mul r) := by
  rfl

/-- Equivalence characterization of `IsCoboundaryNijenhuisPermBialgebra`. -/
@[simp, grind =]
theorem isCoboundaryNijenhuisPermBialgebra_iff {mul : g →ₗ[K] g →ₗ[K] g}
    {Δ : g →ₗ[K] g ⊗[K] g} {N S : g →ₗ[K] g} :
    IsCoboundaryNijenhuisPermBialgebra mul Δ N S ↔
      IsNijenhuisPermBialgebra mul Δ N S ∧ ∃ r : g ⊗[K] g, Δ = coboundaryComul mul r := by
  rfl

theorem IsCoboundaryNijenhuisPermBialgebra.isNijenhuisPermBialgebra
    {mul : g →ₗ[K] g →ₗ[K] g} {Δ : g →ₗ[K] g ⊗[K] g} {N S : g →ₗ[K] g}
    (h : IsCoboundaryNijenhuisPermBialgebra mul Δ N S) :
    IsNijenhuisPermBialgebra mul Δ N S :=
  h.1

theorem IsCoboundaryNijenhuisPermBialgebra.exists_tensor
    {mul : g →ₗ[K] g →ₗ[K] g} {Δ : g →ₗ[K] g ⊗[K] g} {N S : g →ₗ[K] g}
    (h : IsCoboundaryNijenhuisPermBialgebra mul Δ N S) :
    ∃ r : g ⊗[K] g, Δ = coboundaryComul mul r :=
  h.2

/-- Bridge characterizing when `coboundaryComul mul r` makes `(g, mul)` a perm bialgebra. -/
theorem isBialgebra_coboundaryComul_perm_iff {mul : g →ₗ[K] g →ₗ[K] g}
    (hmul : LinearMap.IsPermMul mul) (r : g ⊗[K] g) :
    IsBialgebra mul (coboundaryComul mul r) ↔
      (∀ x y : g, ((leftMul mul (mul x y - mul y x)).rTensor g +
          (leftMul mul (mul x y - mul y x)).lTensor g)
            (r - (TensorProduct.comm K g g).toLinearMap r) = 0) ∧
      (∀ x y : g, ((leftMul mul (mul y x - mul x y)).lTensor g + TensorProduct.map
          (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x) +
          TensorProduct.map (leftMul mul y) (leftMul mul x))
            (r - (TensorProduct.comm K g g).toLinearMap r) = 0) ∧
      (∀ x y : g, TensorProduct.map (leftMul mul x) (leftMul mul y)
          (r - (TensorProduct.comm K g g).toLinearMap r) = 0) ∧
      (∀ x y : g, ((leftMul mul (mul y x - mul x y)).lTensor g +
          TensorProduct.map (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x))
            (r - (TensorProduct.comm K g g).toLinearMap r) = 0) ∧
      (∀ x : g, (leftMul mul x).rTensor (g ⊗[K] g) (permQTens mul r) +
          ((leftMul mul x - rightMul mul x).lTensor g).lTensor g (permYBETensor mul r) = 0) ∧
      (∀ x : g, (leftMul mul x).rTensor (g ⊗[K] g) (permJTens mul r) +
          ((leftMul mul x - rightMul mul x).rTensor g).lTensor g (permTTens mul r) +
          ((leftMul mul x - rightMul mul x).lTensor g).lTensor g (permMTens mul r) = 0) :=
  isBialgebra_coboundaryComul_iff hmul r

/-- Counterexample refuting the literal `+ (id ⊗ R(y * x))(r - τ(r))` coboundary term: on
`(ℚ × ℚ, rightProjPermMul ℚ)` with `r = (1, 0) ⊗ₜ (0, 1)` and `N = S = 0`,
`coboundaryComul m r` gives a Nijenhuis perm bialgebra while that variant fails at
`x = y = (1, 0)`. -/
theorem disprove_coboundary_eq_jp_literal :
    let m := rightProjPermMul ℚ
    let r : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)
    let x : ℚ × ℚ := (1, 0)
    let y : ℚ × ℚ := (1, 0)
    let anti := r - (TensorProduct.comm ℚ (ℚ × ℚ) (ℚ × ℚ)).toLinearMap r
    IsNijenhuisPermBialgebra m (coboundaryComul m r) 0 0 ∧
      (TensorProduct.map (rightMul m y) (leftMul m x) +
          TensorProduct.map (leftMul m y) (rightMul m x) +
          (leftMul m (m y x)).lTensor (ℚ × ℚ)) anti ≠
        (TensorProduct.map (rightMul m y) (rightMul m x) +
          (rightMul m (m y x)).lTensor (ℚ × ℚ) +
          (leftMul m (m x y)).lTensor (ℚ × ℚ)) anti := by
  intro m r x y anti
  have hBi : IsBialgebra m (coboundaryComul m r) :=
    (rightProj_coboundary_nonsymm_witness ℚ).2.2
  have hNP : IsNijenhuisPermAlg m (0 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) :=
    isNijenhuisPermAlg_iff.mpr ⟨isPermMul_rightProjPermMul ℚ, isNijenhuisOp_zero m⟩
  have hCo : IsNijenhuisPermCoalg (coboundaryComul m r) 0 :=
    isNijenhuisPermCoalg_iff.mpr ⟨hBi.isCoalgebra, isNijenhuisCoalgOp_zero _⟩
  have hAdm : IsAdmissible m (0 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) 0 :=
    isAdmissible_iff.mpr ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hCoAdm : IsCoAdmissible (coboundaryComul m r) 0 0 :=
    isCoAdmissible_iff.mpr ⟨LinearMap.ext fun _ ↦ by simp, LinearMap.ext fun _ ↦ by simp⟩
  refine ⟨isNijenhuisPermBialgebra_iff.mpr ⟨hBi, hNP, hCo, hAdm, hCoAdm⟩, fun hEq ↦ ?_⟩
  have hPair := congrArg (TensorProduct.dualDistrib ℚ (ℚ × ℚ) (ℚ × ℚ)
    (LinearMap.fst ℚ ℚ ℚ ⊗ₜ[ℚ] LinearMap.snd ℚ ℚ ℚ)) hEq
  have hmxy : m x y = (1, 0) := by ext <;> simp [m, x, y]
  simp only [anti, r, LinearMap.add_apply, map_add, map_sub, TensorProduct.map_tmul,
    LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
    hmxy, leftMul_apply, rightMul_apply, TensorProduct.dualDistrib_apply,
    m, rightProjPermMul_apply, x, y, mul_one, mul_zero, LinearMap.fst_apply,
    LinearMap.snd_apply] at hPair
  norm_num at hPair

/-- Counterexample refuting the unadjusted `Q`/`T`/`M` right-cocommutativity identity: on
`(ℚ × ℚ, rightProjPermMul ℚ)` with `r = (1, 0) ⊗ₜ (0, 1)` and `N = S = 0`,
`coboundaryComul m r` gives a Nijenhuis perm bialgebra while that form fails at
`x = (1, 0)`. -/
theorem disprove_coboundary_eq_hs_literal :
    let m := rightProjPermMul ℚ
    let r : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)
    let x : ℚ × ℚ := (1, 0)
    let qLit := leg13Mul12 m r r - leg13Mul32 m r r + leg23Mul12 m r r - leg12Mul23 m r r
    let tLit := leg12Mul23 m r r + leg13Mul32 m r r - leg13Mul12 m r r - leg32Mul12 m r r
    let mLit := ((leftMul m x).rTensor (ℚ × ℚ)).lTensor (ℚ × ℚ)
        (leg32Mul12 m r r - leg23Mul12 m r r) +
      ((rightMul m x).rTensor (ℚ × ℚ)).lTensor (ℚ × ℚ)
        (leg12Mul23 m r r - leg12Mul32 m r r)
    IsNijenhuisPermBialgebra m (coboundaryComul m r) 0 0 ∧
      ((leftMul m x - rightMul m x).lTensor (ℚ × ℚ)).lTensor (ℚ × ℚ) qLit ≠
        (leftMul m x).rTensor ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) tLit + mLit := by
  intro m r x qLit tLit mLit
  have hBi : IsBialgebra m (coboundaryComul m r) :=
    (rightProj_coboundary_nonsymm_witness ℚ).2.2
  have hNP : IsNijenhuisPermAlg m (0 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) :=
    isNijenhuisPermAlg_iff.mpr ⟨isPermMul_rightProjPermMul ℚ, isNijenhuisOp_zero m⟩
  have hCo : IsNijenhuisPermCoalg (coboundaryComul m r) 0 :=
    isNijenhuisPermCoalg_iff.mpr ⟨hBi.isCoalgebra, isNijenhuisCoalgOp_zero _⟩
  have hAdm : IsAdmissible m (0 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) 0 :=
    isAdmissible_iff.mpr ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  have hCoAdm : IsCoAdmissible (coboundaryComul m r) 0 0 :=
    isCoAdmissible_iff.mpr ⟨LinearMap.ext fun _ ↦ by simp, LinearMap.ext fun _ ↦ by simp⟩
  refine ⟨isNijenhuisPermBialgebra_iff.mpr ⟨hBi, hNP, hCo, hAdm, hCoAdm⟩, fun hEq ↦ ?_⟩
  have hPair := congrArg (TensorProduct.dualDistrib ℚ (ℚ × ℚ) ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))
    (LinearMap.fst ℚ ℚ ℚ ⊗ₜ[ℚ]
      TensorProduct.dualDistrib ℚ (ℚ × ℚ) (ℚ × ℚ)
        (LinearMap.snd ℚ ℚ ℚ ⊗ₜ[ℚ] LinearMap.snd ℚ ℚ ℚ))) hEq
  have hz : ((0 : ℚ), (0 : ℚ)) = 0 := rfl
  simp only [qLit, tLit, mLit, r, x, m, map_add, map_sub, LinearMap.lTensor_sub,
    LinearMap.sub_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, leg13Mul12_tmul,
    leg13Mul32_tmul, leg23Mul12_tmul, leg12Mul23_tmul, leg32Mul12_tmul, leg12Mul32_tmul,
    leftMul_apply, rightMul_apply, rightProjPermMul_apply, mul_one, mul_zero, hz,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.dualDistrib_apply,
    LinearMap.fst_apply, LinearMap.snd_apply] at hPair
  norm_num at hPair

private lemma coboundaryComul_add_tensor (m : g →ₗ[K] g →ₗ[K] g) (u v : g ⊗[K] g) (x : g) :
    coboundaryComul m (u + v) x = coboundaryComul m u x + coboundaryComul m v x := by
  simp only [coboundaryComul_apply, map_add]; abel

private lemma coboundary_nijenhuisCoalgOp_eq {m : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} (hAdm : IsAdmissible m N S) (r : g ⊗[K] g) (x : g) :
    (TensorProduct.map S S) (coboundaryComul m r x) +
        coboundaryComul m r (S (S x)) -
        S.rTensor g (coboundaryComul m r (S x)) -
        S.lTensor g (coboundaryComul m r (S x)) =
      (S ∘ₗ leftMul m x - S ∘ₗ rightMul m x -
          leftMul m (S x) + rightMul m (S x)).lTensor g
        ((S.rTensor g - N.lTensor g) r) +
      (leftMul m (S x) - S ∘ₗ leftMul m x).rTensor g
        ((N.rTensor g - S.lTensor g) r) := by
  have ⟨hSfh, hSh⟩ := isAdmissible_iff.mp hAdm
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    have h1 : S (m (S x) a) = S (m x (N a)) + m (S (S x)) a - m (S x) (N a) :=
      (sub_eq_zero.mp (hSh x a)).symm
    have h2 : S (m (S x) b) = S (m x (N b)) + m (S (S x)) b - m (S x) (N b) :=
      (sub_eq_zero.mp (hSh x b)).symm
    have h3 : S (m b (S x)) = S (m (N b) x) + m b (S (S x)) - m (N b) (S x) :=
      (sub_eq_zero.mp (hSfh b x)).symm
    simp only [coboundaryComul_tmul, map_add, map_sub, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, leftMul_apply, rightMul_apply, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_add]
    rw [h1, h2, h3]
    simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.tmul_add]
    abel
  | add u v hu hv =>
    simp only [coboundaryComul_add_tensor, map_add] at hu hv ⊢
    calc
      ((TensorProduct.map S S (coboundaryComul m u x) +
          TensorProduct.map S S (coboundaryComul m v x)) +
          (coboundaryComul m u (S (S x)) + coboundaryComul m v (S (S x))) -
          (S.rTensor g (coboundaryComul m u (S x)) +
            S.rTensor g (coboundaryComul m v (S x))) -
          (S.lTensor g (coboundaryComul m u (S x)) +
            S.lTensor g (coboundaryComul m v (S x))))
        = (TensorProduct.map S S (coboundaryComul m u x) +
            coboundaryComul m u (S (S x)) -
            S.rTensor g (coboundaryComul m u (S x)) -
            S.lTensor g (coboundaryComul m u (S x))) +
          (TensorProduct.map S S (coboundaryComul m v x) +
            coboundaryComul m v (S (S x)) -
            S.rTensor g (coboundaryComul m v (S x)) -
            S.lTensor g (coboundaryComul m v (S x))) := by abel
      _ = _ := by rw [hu, hv]; abel

/-- Under `S`-admissibility (`IsAdmissible mul N S`), `S` is a Nijenhuis coalgebra operator on
`(g, coboundaryComul mul r)` iff the tensor compatibility condition in `(S ⊗ id - id ⊗ N) r`
and `(N ⊗ id - id ⊗ S) r` holds for all `x : g`. -/
theorem isNijenhuisCoalgOp_coboundaryComul_iff {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} (hAdm : IsAdmissible mul N S) (r : g ⊗[K] g) :
    IsNijenhuisCoalgOp (coboundaryComul mul r) S ↔
      ∀ x : g,
        (S ∘ₗ leftMul mul x - S ∘ₗ rightMul mul x -
            leftMul mul (S x) + rightMul mul (S x)).lTensor g
          ((S.rTensor g - N.lTensor g) r) +
        (leftMul mul (S x) - S ∘ₗ leftMul mul x).rTensor g
          ((N.rTensor g - S.lTensor g) r) = 0 := by
  rw [isNijenhuisCoalgOp_iff]
  constructor
  · intro h x
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hx
    rw [← coboundary_nijenhuisCoalgOp_eq hAdm r x, hx]
    abel
  · intro h
    ext x
    simp only [LinearMap.add_apply, LinearMap.comp_apply]
    have hx := (coboundary_nijenhuisCoalgOp_eq hAdm r x).trans (h x)
    apply eq_of_sub_eq_zero
    rw [← hx]; abel

private lemma coboundary_coAdmissible_snd_eq {m : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} (hN : IsNijenhuisPermAlg m N) (hAdm : IsAdmissible m N S)
    (r : g ⊗[K] g) (x : g) :
    S.lTensor g (coboundaryComul m r (N x)) +
        (N ∘ₗ N).rTensor g (coboundaryComul m r x) -
        TensorProduct.map N S (coboundaryComul m r x) -
        N.rTensor g (coboundaryComul m r (N x)) =
      ((leftMul m (N x) + S ∘ₗ leftMul m x - S ∘ₗ rightMul m x -
            rightMul m (N x)).lTensor g +
          (leftMul m (N x) - N ∘ₗ leftMul m x).rTensor g)
        ((S.lTensor g - N.rTensor g) r) +
      (rightMul m x - leftMul m x).lTensor g
        (((S ∘ₗ S).lTensor g - (N ∘ₗ N).rTensor g) r) := by
  have ⟨hSfh, hSh⟩ := isAdmissible_iff.mp hAdm
  have hNOp := isNijenhuisOp_iff.mp hN.isNijenhuisOp
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    have h1 : S (m (N x) b) = m (N x) (S b) + S (m x (S b)) - m x (S (S b)) := by
      apply eq_of_sub_eq_zero
      rw [← hSfh x b]; abel
    have h2 : S (m b (N x)) = S (m (S b) x) + m (S b) (N x) - m (S (S b)) x := by
      apply eq_of_sub_eq_zero
      rw [← hSh b x]; abel
    have h3 : N (N (m x a)) = N (m (N x) a) + N (m x (N a)) - m (N x) (N a) := by
      apply eq_of_sub_eq_zero
      have h3' := sub_eq_zero.mpr (hNOp x a)
      rw [← h3']; abel
    simp only [coboundaryComul_tmul, map_add, map_sub, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, leftMul_apply, rightMul_apply, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_add]
    rw [h1, h2, h3]
    simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.tmul_add]
    abel
  | add u v hu hv =>
    simp only [coboundaryComul_add_tensor, map_add, LinearMap.add_apply] at hu hv ⊢
    calc
      ((S.lTensor g (coboundaryComul m u (N x)) +
            S.lTensor g (coboundaryComul m v (N x))) +
          ((N ∘ₗ N).rTensor g (coboundaryComul m u x) +
            (N ∘ₗ N).rTensor g (coboundaryComul m v x)) -
          (TensorProduct.map N S (coboundaryComul m u x) +
            TensorProduct.map N S (coboundaryComul m v x)) -
          (N.rTensor g (coboundaryComul m u (N x)) +
            N.rTensor g (coboundaryComul m v (N x))))
        = (S.lTensor g (coboundaryComul m u (N x)) +
            (N ∘ₗ N).rTensor g (coboundaryComul m u x) -
            TensorProduct.map N S (coboundaryComul m u x) -
            N.rTensor g (coboundaryComul m u (N x))) +
          (S.lTensor g (coboundaryComul m v (N x)) +
            (N ∘ₗ N).rTensor g (coboundaryComul m v x) -
            TensorProduct.map N S (coboundaryComul m v x) -
            N.rTensor g (coboundaryComul m v (N x))) := by abel
      _ = _ := by rw [hu, hv]; abel

/-- Under `IsNijenhuisPermAlg mul N` and `IsAdmissible mul N S`, the second coadmissibility
equation for `coboundaryComul mul r` holds iff the corresponding tensor identity in
`(S.lTensor g - N.rTensor g) r` and `((S ∘ₗ S).lTensor g - (N ∘ₗ N).rTensor g) r` holds. -/
theorem coAdmissible_snd_coboundaryComul_iff {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} (hN : IsNijenhuisPermAlg mul N) (hAdm : IsAdmissible mul N S)
    (r : g ⊗[K] g) :
    (S.lTensor g ∘ₗ coboundaryComul mul r ∘ₗ N + (N ∘ₗ N).rTensor g ∘ₗ coboundaryComul mul r -
        TensorProduct.map N S ∘ₗ coboundaryComul mul r -
        N.rTensor g ∘ₗ coboundaryComul mul r ∘ₗ N = 0) ↔
      ∀ x : g,
        ((leftMul mul (N x) + S ∘ₗ leftMul mul x - S ∘ₗ rightMul mul x -
              rightMul mul (N x)).lTensor g +
            (leftMul mul (N x) - N ∘ₗ leftMul mul x).rTensor g)
          ((S.lTensor g - N.rTensor g) r) +
        (rightMul mul x - leftMul mul x).lTensor g
          (((S ∘ₗ S).lTensor g - (N ∘ₗ N).rTensor g) r) = 0 := by
  constructor
  · intro h x
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply] at hx
    rw [← coboundary_coAdmissible_snd_eq hN hAdm r x, hx]
  · intro h
    ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply]
    exact (coboundary_coAdmissible_snd_eq hN hAdm r x).trans (h x)

private lemma coboundary_coAdmissible_fst_eq {m : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} (hN : IsNijenhuisPermAlg m N) (hAdm : IsAdmissible m N S)
    (r : g ⊗[K] g) (x : g) :
    S.rTensor g (coboundaryComul m r (N x)) +
        (N ∘ₗ N).lTensor g (coboundaryComul m r x) -
        TensorProduct.map S N (coboundaryComul m r x) -
        N.lTensor g (coboundaryComul m r (N x)) =
      ((leftMul m (N x) - rightMul m (N x) - N ∘ₗ leftMul m x +
            N ∘ₗ rightMul m x).lTensor g +
          (leftMul m (N x) + S ∘ₗ leftMul m x).rTensor g)
        ((S.rTensor g - N.lTensor g) r) +
      (leftMul m x).rTensor g
        (((N ∘ₗ N).lTensor g - (S ∘ₗ S).rTensor g) r) := by
  have ⟨hSfh, _⟩ := isAdmissible_iff.mp hAdm
  have hNOp := isNijenhuisOp_iff.mp hN.isNijenhuisOp
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    have h1 : S (m (N x) a) = m (N x) (S a) + S (m x (S a)) - m x (S (S a)) := by
      apply eq_of_sub_eq_zero
      rw [← hSfh x a]; abel
    have h2 : N (N (m x b)) = N (m (N x) b) + N (m x (N b)) - m (N x) (N b) := by
      apply eq_of_sub_eq_zero
      have h2' := sub_eq_zero.mpr (hNOp x b)
      rw [← h2']; abel
    have h3 : N (N (m b x)) = N (m (N b) x) + N (m b (N x)) - m (N b) (N x) := by
      apply eq_of_sub_eq_zero
      have h3' := sub_eq_zero.mpr (hNOp b x)
      rw [← h3']; abel
    simp only [coboundaryComul_tmul, map_add, map_sub, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, leftMul_apply, rightMul_apply, TensorProduct.add_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_add]
    rw [h1, h2, h3]
    simp only [TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.tmul_add]
    abel
  | add u v hu hv =>
    simp only [coboundaryComul_add_tensor, map_add, LinearMap.add_apply] at hu hv ⊢
    calc
      ((S.rTensor g (coboundaryComul m u (N x)) +
            S.rTensor g (coboundaryComul m v (N x))) +
          ((N ∘ₗ N).lTensor g (coboundaryComul m u x) +
            (N ∘ₗ N).lTensor g (coboundaryComul m v x)) -
          (TensorProduct.map S N (coboundaryComul m u x) +
            TensorProduct.map S N (coboundaryComul m v x)) -
          (N.lTensor g (coboundaryComul m u (N x)) +
            N.lTensor g (coboundaryComul m v (N x))))
        = (S.rTensor g (coboundaryComul m u (N x)) +
            (N ∘ₗ N).lTensor g (coboundaryComul m u x) -
            TensorProduct.map S N (coboundaryComul m u x) -
            N.lTensor g (coboundaryComul m u (N x))) +
          (S.rTensor g (coboundaryComul m v (N x)) +
            (N ∘ₗ N).lTensor g (coboundaryComul m v x) -
            TensorProduct.map S N (coboundaryComul m v x) -
            N.lTensor g (coboundaryComul m v (N x))) := by abel
      _ = _ := by rw [hu, hv]; abel

/-- Under `IsNijenhuisPermAlg mul N` and `IsAdmissible mul N S`, the first coadmissibility
equation for `coboundaryComul mul r` holds iff the corresponding tensor identity in
`(S.rTensor g - N.lTensor g) r` and `((N ∘ₗ N).lTensor g - (S ∘ₗ S).rTensor g) r` holds. -/
theorem coAdmissible_fst_coboundaryComul_iff {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} (hN : IsNijenhuisPermAlg mul N) (hAdm : IsAdmissible mul N S)
    (r : g ⊗[K] g) :
    (S.rTensor g ∘ₗ coboundaryComul mul r ∘ₗ N + (N ∘ₗ N).lTensor g ∘ₗ coboundaryComul mul r -
        TensorProduct.map S N ∘ₗ coboundaryComul mul r -
        N.lTensor g ∘ₗ coboundaryComul mul r ∘ₗ N = 0) ↔
      ∀ x : g,
        ((leftMul mul (N x) - rightMul mul (N x) - N ∘ₗ leftMul mul x +
              N ∘ₗ rightMul mul x).lTensor g +
            (leftMul mul (N x) + S ∘ₗ leftMul mul x).rTensor g)
          ((S.rTensor g - N.lTensor g) r) +
        (leftMul mul x).rTensor g
          (((N ∘ₗ N).lTensor g - (S ∘ₗ S).rTensor g) r) = 0 := by
  constructor
  · intro h x
    have hx := LinearMap.congr_fun h x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply] at hx
    rw [← coboundary_coAdmissible_fst_eq hN hAdm r x, hx]
  · intro h
    ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply]
    exact (coboundary_coAdmissible_fst_eq hN hAdm r x).trans (h x)

/-- If `(S.rTensor g - N.lTensor g) r = 0`, then `((N ∘ₗ N).lTensor g - (S ∘ₗ S).rTensor g) r = 0`.
-/
theorem sq_sub_sq_eq_zero_of_rTensor_sub_lTensor {N S : g →ₗ[K] g} {r : g ⊗[K] g}
    (h : (S.rTensor g - N.lTensor g) r = 0) :
    ((N ∘ₗ N).lTensor g - (S ∘ₗ S).rTensor g) r = 0 := by
  have h1 : S.rTensor g r = N.lTensor g r := sub_eq_zero.mp (by simpa using h)
  have hComm : ∀ z : g ⊗[K] g,
      N.lTensor g (S.rTensor g z) = S.rTensor g (N.lTensor g z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  have hNN : (N ∘ₗ N).lTensor g r = N.lTensor g (N.lTensor g r) := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply]
  have hSS : (S ∘ₗ S).rTensor g r = S.rTensor g (S.rTensor g r) := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply]
  simp only [LinearMap.sub_apply]
  rw [hNN, hSS, ← h1, hComm r, h1, sub_self]

/-- If `(N.rTensor g - S.lTensor g) r = 0`, then `((N ∘ₗ N).rTensor g - (S ∘ₗ S).lTensor g) r = 0`.
-/
theorem sq_sub_sq_eq_zero_of_lTensor_sub_rTensor {N S : g →ₗ[K] g} {r : g ⊗[K] g}
    (h : (N.rTensor g - S.lTensor g) r = 0) :
    ((N ∘ₗ N).rTensor g - (S ∘ₗ S).lTensor g) r = 0 :=
  neg_eq_zero.mp (by
    have h1 := sq_sub_sq_eq_zero_of_rTensor_sub_lTensor (N := S) (S := N) h
    simp only [LinearMap.sub_apply] at h1 ⊢
    rw [← h1]; abel)

/-- For symmetric `r`, `(S.rTensor g - N.lTensor g) r = 0` iff
`(N.rTensor g - S.lTensor g) r = 0`. -/
theorem rTensor_sub_lTensor_iff_of_isSymmTensor {N S : g →ₗ[K] g} {r : g ⊗[K] g}
    (hSymm : IsSymmTensor r) :
    (S.rTensor g - N.lTensor g) r = 0 ↔ (N.rTensor g - S.lTensor g) r = 0 := by
  have hComm : ∀ (f : g →ₗ[K] g) (z : g ⊗[K] g),
      (TensorProduct.comm K g g) (f.rTensor g z) =
        f.lTensor g ((TensorProduct.comm K g g) z) := by
    intro f z
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  have hCommL : ∀ (f : g →ₗ[K] g) (z : g ⊗[K] g),
      (TensorProduct.comm K g g) (f.lTensor g z) =
        f.rTensor g ((TensorProduct.comm K g g) z) := by
    intro f z
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  have hSym : TensorProduct.comm K g g r = r := isSymmTensor_iff.mp hSymm
  have hEq : TensorProduct.comm K g g ((S.rTensor g - N.lTensor g) r) =
      -((N.rTensor g - S.lTensor g) r) := by
    simp only [LinearMap.sub_apply, map_sub, hComm, hCommL, hSym]
    abel
  constructor
  · intro h0
    have h1 := congrArg (TensorProduct.comm K g g) h0
    rw [hEq, map_zero, neg_eq_zero] at h1
    exact h1
  · intro h0
    apply (TensorProduct.comm K g g).injective
    rw [hEq, h0, neg_zero, map_zero]

/-- Under `IsNijenhuisPermAlg mul N` and `IsAdmissible mul N S`,
`(g, mul, coboundaryComul mul r, N, S)` is a Nijenhuis perm bialgebra iff the six coboundary
perm bialgebra equations and the three tensor compatibility equations hold. -/
theorem isNijenhuisPermBialgebra_coboundaryComul_iff {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} (hN : IsNijenhuisPermAlg mul N) (hAdm : IsAdmissible mul N S)
    (r : g ⊗[K] g) :
    IsNijenhuisPermBialgebra mul (coboundaryComul mul r) N S ↔
      ((∀ x y : g, ((leftMul mul (mul x y - mul y x)).rTensor g +
          (leftMul mul (mul x y - mul y x)).lTensor g)
            (r - (TensorProduct.comm K g g).toLinearMap r) = 0) ∧
      (∀ x y : g, ((leftMul mul (mul y x - mul x y)).lTensor g + TensorProduct.map
          (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x) +
          TensorProduct.map (leftMul mul y) (leftMul mul x))
            (r - (TensorProduct.comm K g g).toLinearMap r) = 0) ∧
      (∀ x y : g, TensorProduct.map (leftMul mul x) (leftMul mul y)
          (r - (TensorProduct.comm K g g).toLinearMap r) = 0) ∧
      (∀ x y : g, ((leftMul mul (mul y x - mul x y)).lTensor g +
          TensorProduct.map (rightMul mul y - leftMul mul y) (leftMul mul x - rightMul mul x))
            (r - (TensorProduct.comm K g g).toLinearMap r) = 0) ∧
      (∀ x : g, (leftMul mul x).rTensor (g ⊗[K] g) (permQTens mul r) +
          ((leftMul mul x - rightMul mul x).lTensor g).lTensor g (permYBETensor mul r) = 0) ∧
      (∀ x : g, (leftMul mul x).rTensor (g ⊗[K] g) (permJTens mul r) +
          ((leftMul mul x - rightMul mul x).rTensor g).lTensor g (permTTens mul r) +
          ((leftMul mul x - rightMul mul x).lTensor g).lTensor g (permMTens mul r) = 0)) ∧
      (∀ x : g,
        (S ∘ₗ leftMul mul x - S ∘ₗ rightMul mul x -
            leftMul mul (S x) + rightMul mul (S x)).lTensor g
          ((S.rTensor g - N.lTensor g) r) +
        (leftMul mul (S x) - S ∘ₗ leftMul mul x).rTensor g
          ((N.rTensor g - S.lTensor g) r) = 0) ∧
      (∀ x : g,
        ((leftMul mul (N x) + S ∘ₗ leftMul mul x - S ∘ₗ rightMul mul x -
              rightMul mul (N x)).lTensor g +
            (leftMul mul (N x) - N ∘ₗ leftMul mul x).rTensor g)
          ((S.lTensor g - N.rTensor g) r) +
        (rightMul mul x - leftMul mul x).lTensor g
          (((S ∘ₗ S).lTensor g - (N ∘ₗ N).rTensor g) r) = 0) ∧
      (∀ x : g,
        ((leftMul mul (N x) - rightMul mul (N x) - N ∘ₗ leftMul mul x +
              N ∘ₗ rightMul mul x).lTensor g +
            (leftMul mul (N x) + S ∘ₗ leftMul mul x).rTensor g)
          ((S.rTensor g - N.lTensor g) r) +
        (leftMul mul x).rTensor g
          (((N ∘ₗ N).lTensor g - (S ∘ₗ S).rTensor g) r) = 0) := by
  rw [isNijenhuisPermBialgebra_iff, isNijenhuisPermCoalg_iff, isCoAdmissible_iff,
    isBialgebra_coboundaryComul_perm_iff hN.isPermMul r,
    isNijenhuisCoalgOp_coboundaryComul_iff hAdm r,
    coAdmissible_fst_coboundaryComul_iff hN hAdm r,
    coAdmissible_snd_coboundaryComul_iff hN hAdm r]
  constructor
  · rintro ⟨hBi, _, ⟨_, hCoOp⟩, _, hFst, hSnd⟩
    exact ⟨hBi, hCoOp, hSnd, hFst⟩
  · rintro ⟨hBi, hCoOp, hSnd, hFst⟩
    have hBi' : IsBialgebra mul (coboundaryComul mul r) :=
      (isBialgebra_coboundaryComul_perm_iff hN.isPermMul r).mpr hBi
    exact ⟨hBi, hN, ⟨hBi'.isCoalgebra, hCoOp⟩, hAdm, hFst, hSnd⟩

end CoboundaryNijenhuisPermBialgebra

/-! ### 2. `S`-Admissible PYBE and `tensorSharp` Characterization -/

section AdmissiblePYBE

variable {K g V : Type*} [Field K] [AddCommGroup g] [Module K g] [AddCommGroup V] [Module K V]

/-- A tensor `r : g ⊗[K] g` is a solution of the *`S`-admissible perm Yang-Baxter equation*
in `(g, mul, N)` if `IsPermYBESolution mul r` and `(S.rTensor g - N.lTensor g) r = 0`. -/
def IsAdmissiblePermYBESolution (mul : g →ₗ[K] g →ₗ[K] g) (N S : g →ₗ[K] g)
    (r : g ⊗[K] g) : Prop :=
  IsPermYBESolution mul r ∧ (S.rTensor g - N.lTensor g) r = 0

/-- Definitional unfolding of `IsAdmissiblePermYBESolution`. -/
theorem isAdmissiblePermYBESolution_def (mul : g →ₗ[K] g →ₗ[K] g) (N S : g →ₗ[K] g)
    (r : g ⊗[K] g) :
    IsAdmissiblePermYBESolution mul N S r =
      (IsPermYBESolution mul r ∧ (S.rTensor g - N.lTensor g) r = 0) := by
  rfl

/-- Equivalence characterization of `IsAdmissiblePermYBESolution`. -/
@[simp, grind =]
theorem isAdmissiblePermYBESolution_iff {mul : g →ₗ[K] g →ₗ[K] g} {N S : g →ₗ[K] g}
    {r : g ⊗[K] g} :
    IsAdmissiblePermYBESolution mul N S r ↔
      IsPermYBESolution mul r ∧ (S.rTensor g - N.lTensor g) r = 0 := by
  rfl

theorem IsAdmissiblePermYBESolution.isPermYBESolution {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} {r : g ⊗[K] g} (h : IsAdmissiblePermYBESolution mul N S r) :
    IsPermYBESolution mul r :=
  h.1

theorem IsAdmissiblePermYBESolution.admissible_eq {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} {r : g ⊗[K] g} (h : IsAdmissiblePermYBESolution mul N S r) :
    (S.rTensor g - N.lTensor g) r = 0 :=
  h.2

theorem isAdmissiblePermYBESolution_zero (mul : g →ₗ[K] g →ₗ[K] g) (N S : g →ₗ[K] g) :
    IsAdmissiblePermYBESolution mul N S (0 : g ⊗[K] g) :=
  ⟨isPermYBESolution_zero mul, by simp⟩

/-- For an `S`-admissible Nijenhuis perm algebra `(mul, N)` and symmetric `r` satisfying
`permYBETensor mul r = 0` and `(S.rTensor g - N.lTensor g) r = 0`, `coboundaryComul mul r`
produces a Nijenhuis perm bialgebra. -/
theorem isNijenhuisPermBialgebra_coboundaryComul_of_symm {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} {r : g ⊗[K] g} (hN : IsNijenhuisPermAlg mul N)
    (hAdm : IsAdmissible mul N S) (hSymm : IsSymmTensor r) (hP : permYBETensor mul r = 0)
    (hAdmR : (S.rTensor g - N.lTensor g) r = 0) :
    IsNijenhuisPermBialgebra mul (coboundaryComul mul r) N S := by
  have hSol : IsPermYBESolution mul r := isPermYBESolution_iff.mpr hP
  have hBi := hSol.isBialgebra_coboundaryComul hN.isPermMul hSymm
  have hNR : (N.rTensor g - S.lTensor g) r = 0 :=
    (rTensor_sub_lTensor_iff_of_isSymmTensor hSymm).mp hAdmR
  have hSL : (S.lTensor g - N.rTensor g) r = 0 := by
    rw [LinearMap.sub_apply] at hNR ⊢; rw [← neg_zero, ← hNR]; abel
  have hSq1 : ((N ∘ₗ N).lTensor g - (S ∘ₗ S).rTensor g) r = 0 :=
    sq_sub_sq_eq_zero_of_rTensor_sub_lTensor hAdmR
  have hSq2 : ((S ∘ₗ S).lTensor g - (N ∘ₗ N).rTensor g) r = 0 := by
    have h := sq_sub_sq_eq_zero_of_lTensor_sub_rTensor hNR
    rw [LinearMap.sub_apply] at h ⊢; rw [← neg_zero, ← h]; abel
  have hCoOp : IsNijenhuisCoalgOp (coboundaryComul mul r) S :=
    (isNijenhuisCoalgOp_coboundaryComul_iff hAdm r).mpr fun x ↦ by
      rw [hAdmR, hNR, map_zero, map_zero, add_zero]
  have hFst : S.rTensor g ∘ₗ coboundaryComul mul r ∘ₗ N +
      (N ∘ₗ N).lTensor g ∘ₗ coboundaryComul mul r -
      TensorProduct.map S N ∘ₗ coboundaryComul mul r -
      N.lTensor g ∘ₗ coboundaryComul mul r ∘ₗ N = 0 :=
    (coAdmissible_fst_coboundaryComul_iff hN hAdm r).mpr fun x ↦ by
      rw [hAdmR, hSq1, map_zero, map_zero, add_zero]
  have hSnd : S.lTensor g ∘ₗ coboundaryComul mul r ∘ₗ N +
      (N ∘ₗ N).rTensor g ∘ₗ coboundaryComul mul r -
      TensorProduct.map N S ∘ₗ coboundaryComul mul r -
      N.rTensor g ∘ₗ coboundaryComul mul r ∘ₗ N = 0 :=
    (coAdmissible_snd_coboundaryComul_iff hN hAdm r).mpr fun x ↦ by
      rw [hSL, hSq2, map_zero, map_zero, add_zero]
  exact isNijenhuisPermBialgebra_iff.mpr
    ⟨hBi, hN, isNijenhuisPermCoalg_iff.mpr ⟨hBi.isCoalgebra, hCoOp⟩, hAdm,
      isCoAdmissible_iff.mpr ⟨hFst, hSnd⟩⟩

/-- A symmetric solution of the `S`-admissible PYBE in an `S`-admissible Nijenhuis perm
algebra produces a quasitriangular Nijenhuis perm bialgebra. -/
theorem IsAdmissiblePermYBESolution.isNijenhuisPermBialgebra_coboundaryComul
    {mul : g →ₗ[K] g →ₗ[K] g} {N S : g →ₗ[K] g} {r : g ⊗[K] g}
    (hSol : IsAdmissiblePermYBESolution mul N S r) (hN : IsNijenhuisPermAlg mul N)
    (hAdm : IsAdmissible mul N S) (hSymm : IsSymmTensor r) :
    IsNijenhuisPermBialgebra mul (coboundaryComul mul r) N S :=
  isNijenhuisPermBialgebra_coboundaryComul_of_symm hN hAdm hSymm
    (isPermYBESolution_iff.mp hSol.isPermYBESolution) hSol.admissible_eq

/-- A symmetric `S`-admissible PYBE solution induces a coboundary Nijenhuis perm bialgebra. -/
theorem IsAdmissiblePermYBESolution.isCoboundaryNijenhuisPermBialgebra
    {mul : g →ₗ[K] g →ₗ[K] g} {N S : g →ₗ[K] g} {r : g ⊗[K] g}
    (hSol : IsAdmissiblePermYBESolution mul N S r) (hN : IsNijenhuisPermAlg mul N)
    (hAdm : IsAdmissible mul N S) (hSymm : IsSymmTensor r) :
    IsCoboundaryNijenhuisPermBialgebra mul (coboundaryComul mul r) N S :=
  ⟨hSol.isNijenhuisPermBialgebra_coboundaryComul hN hAdm hSymm, ⟨r, rfl⟩⟩

/-- A tensor `r : V ⊗[K] V` is *nondegenerate* if `tensorSharp r : Module.Dual K V →ₗ[K] V` is
bijective. -/
def IsNondegenerateTensor (r : V ⊗[K] V) : Prop :=
  Function.Bijective (tensorSharp r)

/-- Definitional unfolding of `IsNondegenerateTensor`. -/
theorem isNondegenerateTensor_def (r : V ⊗[K] V) :
    IsNondegenerateTensor r = Function.Bijective (tensorSharp r) := by
  rfl

/-- Equivalence characterization of `IsNondegenerateTensor`. -/
@[simp, grind =]
theorem isNondegenerateTensor_iff {r : V ⊗[K] V} :
    IsNondegenerateTensor r ↔ Function.Bijective (tensorSharp r) := by
  rfl

private lemma comp_tensorSharp (N : g →ₗ[K] g) (r : g ⊗[K] g) :
    N ∘ₗ tensorSharp r = tensorSharp (N.lTensor g r) := by
  ext ξ
  induction r using TensorProduct.inductionOn with
  | tmul a b => simp [LinearMap.comp_apply, tensorSharp_tmul, LinearMap.lTensor_tmul]
  | add u v hu hv =>
    simp only [tensorSharp_add, LinearMap.add_apply, map_add, LinearMap.comp_apply] at hu hv ⊢
    rw [hu, hv]

private lemma tensorSharp_comp_dualMap (S : g →ₗ[K] g) (r : g ⊗[K] g) :
    tensorSharp r ∘ₗ S.dualMap = tensorSharp (S.rTensor g r) := by
  ext ξ
  induction r using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.comp_apply, tensorSharp_tmul, LinearMap.dualMap_apply,
      LinearMap.rTensor_tmul]
  | add u v hu hv =>
    simp only [tensorSharp_add, LinearMap.add_apply, map_add, LinearMap.comp_apply] at hu hv ⊢
    rw [hu, hv]

private lemma tensorSharp_eq_zero_iff (r : g ⊗[K] g) : tensorSharp r = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_, fun h ↦ by rw [h, tensorSharp_zero]⟩
  rw [← apply_tensorSharp r ξ η, h, LinearMap.zero_apply, map_zero, map_zero]

private lemma intertwine_tensorSharp_iff (N S : g →ₗ[K] g) (r : g ⊗[K] g) :
    N ∘ₗ tensorSharp r = tensorSharp r ∘ₗ S.dualMap ↔ (S.rTensor g - N.lTensor g) r = 0 := by
  rw [comp_tensorSharp, tensorSharp_comp_dualMap]
  constructor
  · intro h
    refine (tensorSharp_eq_zero_iff _).mp ?_
    have hDiff : tensorSharp ((S.rTensor g - N.lTensor g) r) =
        tensorSharp (S.rTensor g r) - tensorSharp (N.lTensor g r) := by
      rw [LinearMap.sub_apply, sub_eq_add_neg, tensorSharp_add,
        ← neg_one_smul K (N.lTensor g r), tensorSharp_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [hDiff, h, sub_self]
  · intro h
    have hEq : S.rTensor g r = N.lTensor g r := sub_eq_zero.mp (by simpa using h)
    rw [hEq]

/-- A symmetric tensor `r` solves the `S`-admissible PYBE in `(g, mul, N)` iff `tensorSharp r`
is an `O`-operator for the coadjoint representation and satisfies
`N ∘ₗ tensorSharp r = tensorSharp r ∘ₗ S.dualMap`. -/
theorem isAdmissiblePermYBESolution_iff_isOOperator_intertwine {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} {r : g ⊗[K] g} (hSymm : IsSymmTensor r) :
    IsAdmissiblePermYBESolution mul N S r ↔
      IsOOperator mul (dualAction (rightMul mul - leftMul mul)) (dualAction (rightMul mul))
          (tensorSharp r) ∧
        N ∘ₗ tensorSharp r = tensorSharp r ∘ₗ S.dualMap := by
  rw [isAdmissiblePermYBESolution_iff, isPermYBESolution_iff_isOOperator hSymm,
    intertwine_tensorSharp_iff]

/-- Explicit equational characterization of a symmetric `S`-admissible PYBE solution via
`tensorSharp r` and `dualAction`. -/
theorem isAdmissiblePermYBESolution_iff_tensorSharp_eqs {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} {r : g ⊗[K] g} (hSymm : IsSymmTensor r) :
    IsAdmissiblePermYBESolution mul N S r ↔
      (∀ ξ η : Module.Dual K g,
        mul (tensorSharp r ξ) (tensorSharp r η) =
          tensorSharp r
            (dualAction (rightMul mul) (tensorSharp r ξ) η -
              dualAction (leftMul mul) (tensorSharp r ξ) η +
              dualAction (rightMul mul) (tensorSharp r η) ξ)) ∧
        N ∘ₗ tensorSharp r = tensorSharp r ∘ₗ S.dualMap := by
  rw [isAdmissiblePermYBESolution_iff_isOOperator_intertwine hSymm, isOOperator_iff]
  simp only [dualAction_sub]
  rfl

end AdmissiblePYBE

/-! ### 3. `O`-Operators on Nijenhuis Perm Algebras and Semidirect Theorems -/

section NijenhuisOOperators

variable {K g V : Type*} [Field K] [AddCommGroup g] [Module K g] [AddCommGroup V] [Module K V]

/-- A linear map `T : V →ₗ[K] g` is a *weak `O`-operator* associated to `(V, l, r)` and `α`
if `IsOOperator mul l r T` and `N ∘ₗ T = T ∘ₗ α`. -/
def IsWeakOOperator (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) (T : V →ₗ[K] g) : Prop :=
  IsOOperator mul l r T ∧ N ∘ₗ T = T ∘ₗ α

/-- Definitional unfolding of `IsWeakOOperator`. -/
theorem isWeakOOperator_def (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) (T : V →ₗ[K] g) :
    IsWeakOOperator mul N l r α T = (IsOOperator mul l r T ∧ N ∘ₗ T = T ∘ₗ α) := by
  rfl

/-- Equivalence characterization of `IsWeakOOperator`. -/
@[simp, grind =]
theorem isWeakOOperator_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} {T : V →ₗ[K] g} :
    IsWeakOOperator mul N l r α T ↔ IsOOperator mul l r T ∧ N ∘ₗ T = T ∘ₗ α := by
  rfl

theorem IsWeakOOperator.isOOperator {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} {T : V →ₗ[K] g}
    (h : IsWeakOOperator mul N l r α T) : IsOOperator mul l r T :=
  h.1

theorem IsWeakOOperator.intertwine {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} {T : V →ₗ[K] g}
    (h : IsWeakOOperator mul N l r α T) : N ∘ₗ T = T ∘ₗ α :=
  h.2

theorem isWeakOOperator_zero (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) :
    IsWeakOOperator mul N l r α (0 : V →ₗ[K] g) :=
  ⟨isOOperator_zero mul l r, by simp⟩

/-- A linear map `T : V →ₗ[K] g` is a *Nijenhuis `O`-operator* associated to `(V, l, r, α)`
if `(V, l, r, α)` is a Nijenhuis representation of `(g, mul, N)` and `T` is a weak
`O`-operator. -/
def IsNijenhuisOOperator (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) (T : V →ₗ[K] g) : Prop :=
  IsNijenhuisRep mul N l r α ∧ IsWeakOOperator mul N l r α T

/-- Definitional unfolding of `IsNijenhuisOOperator`. -/
theorem isNijenhuisOOperator_def (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) (T : V →ₗ[K] g) :
    IsNijenhuisOOperator mul N l r α T =
      (IsNijenhuisRep mul N l r α ∧ IsWeakOOperator mul N l r α T) := by
  rfl

/-- Equivalence characterization of `IsNijenhuisOOperator`. -/
@[simp, grind =]
theorem isNijenhuisOOperator_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} {T : V →ₗ[K] g} :
    IsNijenhuisOOperator mul N l r α T ↔
      IsNijenhuisRep mul N l r α ∧ IsWeakOOperator mul N l r α T := by
  rfl

theorem IsNijenhuisOOperator.isNijenhuisRep {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} {T : V →ₗ[K] g}
    (h : IsNijenhuisOOperator mul N l r α T) : IsNijenhuisRep mul N l r α :=
  h.1

theorem IsNijenhuisOOperator.isWeakOOperator {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} {T : V →ₗ[K] g}
    (h : IsNijenhuisOOperator mul N l r α T) : IsWeakOOperator mul N l r α T :=
  h.2

theorem IsNijenhuisOOperator.isOOperator {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} {T : V →ₗ[K] g}
    (h : IsNijenhuisOOperator mul N l r α T) : IsOOperator mul l r T :=
  h.2.1

theorem IsNijenhuisOOperator.intertwine {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} {T : V →ₗ[K] g}
    (h : IsNijenhuisOOperator mul N l r α T) : N ∘ₗ T = T ∘ₗ α :=
  h.2.2

/-- A symmetric `r` solves the `S`-admissible PYBE iff `tensorSharp r` is a weak
`O`-operator associated to the coadjoint actions and `S.dualMap`. -/
theorem isAdmissiblePermYBESolution_iff_isWeakOOperator {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} {r : g ⊗[K] g} (hSymm : IsSymmTensor r) :
    IsAdmissiblePermYBESolution mul N S r ↔
      IsWeakOOperator mul N (dualAction (rightMul mul - leftMul mul)) (dualAction (rightMul mul))
        S.dualMap (tensorSharp r) :=
  (isAdmissiblePermYBESolution_iff_isOOperator_intertwine hSymm).trans
    isWeakOOperator_iff.symm

/-- When `(mul, N)` is an `S`-admissible Nijenhuis perm algebra, a symmetric `r` solves the
`S`-admissible PYBE iff `tensorSharp r` is a Nijenhuis `O`-operator associated to
`(dualAction (rightMul mul - leftMul mul), dualAction (rightMul mul), S.dualMap)`. -/
theorem isAdmissiblePermYBESolution_iff_isNijenhuisOOperator {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} {r : g ⊗[K] g} (hN : IsNijenhuisPermAlg mul N)
    (hAdm : IsAdmissible mul N S) (hSymm : IsSymmTensor r) :
    IsAdmissiblePermYBESolution mul N S r ↔
      IsNijenhuisOOperator mul N (dualAction (rightMul mul - leftMul mul))
        (dualAction (rightMul mul)) S.dualMap (tensorSharp r) := by
  have hDual := (isNijenhuisRep_coadjoint_iff hN S).mp hAdm
  rw [isNijenhuisOOperator_iff, isAdmissiblePermYBESolution_iff_isWeakOOperator hSymm]
  exact ⟨fun h ↦ ⟨hDual, h⟩, fun h ↦ h.2⟩

/-- Over finite-dimensional `V`, `semidirectOOpTensor T + τ(semidirectOOpTensor T)` solves the
PYBE in `semidirectMul mul (dualAction (r - l)) (dualAction r)` iff `T` is an `O`-operator
for `(l, r)`. -/
theorem isPermYBESolution_semidirect_perm_iff [FiniteDimensional K V]
    {mul : g →ₗ[K] g →ₗ[K] g} {l r : g →ₗ[K] Module.End K V} {T : V →ₗ[K] g} :
    IsPermYBESolution (semidirectMul mul (dualAction (r - l)) (dualAction r))
        (semidirectOOpTensor T +
          TensorProduct.comm K (g × Module.Dual K V) (g × Module.Dual K V)
            (semidirectOOpTensor T)) ↔
      IsOOperator mul l r T :=
  isPermYBESolution_semidirect_iff_isOOperator

private lemma isAdmissible_semidirect_iff_eqs (m : g →ₗ[K] g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (N S : g →ₗ[K] g) (α β : V →ₗ[K] V) :
    IsAdmissible (semidirectMul m l r) (prodEnd N α) (prodEnd S β) ↔
      IsAdmissible m N S ∧
      IsAdmissibleOn m N l r β ∧
      (∀ (x : g) (u : V), β (l x (α u)) + l (S (S x)) u = l (S x) (α u) + β (l (S x) u)) ∧
      (∀ (x : g) (u : V), β (r x (α u)) + r (S (S x)) u = r (S x) (α u) + β (r (S x) u)) := by
  rw [isAdmissible_iff, isAdmissible_iff, isAdmissibleOn_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, ⟨fun x v ↦ ?_, fun x u ↦ ?_⟩,
      fun x v ↦ ?_, fun y u ↦ ?_⟩
    · simpa only [prodEnd_apply, semidirectMul_apply, Prod.fst_sub, Prod.fst_add,
        Prod.fst_zero] using congrArg Prod.fst (h1 (x, 0) (y, 0))
    · simpa only [prodEnd_apply, semidirectMul_apply, Prod.fst_sub, Prod.fst_add,
        Prod.fst_zero] using congrArg Prod.fst (h2 (x, 0) (y, 0))
    · simpa only [prodEnd_apply, semidirectMul_apply, map_zero, zero_add, add_zero,
        Prod.snd_sub, Prod.snd_add, Prod.snd_zero] using congrArg Prod.snd (h1 (x, 0) (0, v))
    · simpa only [prodEnd_apply, semidirectMul_apply, map_zero, zero_add, add_zero,
        Prod.snd_sub, Prod.snd_add, Prod.snd_zero] using congrArg Prod.snd (h2 (0, u) (x, 0))
    · have hp := congrArg Prod.snd (h2 (x, 0) (0, v))
      simp only [prodEnd_apply, semidirectMul_apply, map_zero, add_zero,
        Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at hp
      apply eq_of_sub_eq_zero; rw [← hp]; abel
    · have hp := congrArg Prod.snd (h1 (0, u) (y, 0))
      simp only [prodEnd_apply, semidirectMul_apply, map_zero, zero_add,
        Prod.snd_sub, Prod.snd_add, Prod.snd_zero] at hp
      apply eq_of_sub_eq_zero; rw [← hp]; abel
  · rintro ⟨⟨hSfh, hSh⟩, ⟨hFb, hFs⟩, hHjl, hHg⟩
    refine ⟨fun p q ↦ ?_, fun p q ↦ ?_⟩
    · ext
      · simp only [prodEnd_apply, semidirectMul_apply]
        exact hSfh p.1 q.1
      · simp only [prodEnd_apply, semidirectMul_apply, map_add, Prod.snd_sub, Prod.snd_add,
          Prod.snd_zero]
        have he1 := hFb p.1 q.2
        have he2 := sub_eq_zero.mpr (hHg q.1 p.2)
        have hsum : (β (l (N p.1) q.2) + l p.1 (β (β q.2)) - l (N p.1) (β q.2) -
            β (l p.1 (β q.2))) +
            (β (r q.1 (α p.2)) + r (S (S q.1)) p.2 - (r (S q.1) (α p.2) +
              β (r (S q.1) p.2))) = 0 := by rw [he1, he2, add_zero]
        rw [← hsum]; abel
    · ext
      · simp only [prodEnd_apply, semidirectMul_apply]
        exact hSh p.1 q.1
      · simp only [prodEnd_apply, semidirectMul_apply, map_add, Prod.snd_sub, Prod.snd_add,
          Prod.snd_zero]
        have he1 := hFs q.1 p.2
        have he2 := sub_eq_zero.mpr (hHjl p.1 q.2)
        have hsum : (β (r (N q.1) p.2) + r q.1 (β (β p.2)) - r (N q.1) (β p.2) -
            β (r q.1 (β p.2))) +
            (β (l p.1 (α q.2)) + l (S (S p.1)) q.2 - (l (S p.1) (α q.2) +
              β (l (S p.1) q.2))) = 0 := by rw [he1, he2, add_zero]
        rw [← hsum]; abel

/-- Semidirect product Nijenhuis and admissibility characterization on `g × V` in terms of
`IsNijenhuisRep`, `IsAdmissible`, `IsAdmissibleOn`, and the two cross equations. -/
theorem isNijenhuisPermAlg_and_isAdmissible_semidirect_iff {mul : g →ₗ[K] g →ₗ[K] g}
    {N : g →ₗ[K] g} (hN : IsNijenhuisPermAlg mul N) (l r : g →ₗ[K] Module.End K V)
    (S : g →ₗ[K] g) (α β : V →ₗ[K] V) :
    IsNijenhuisPermAlg (semidirectMul mul l r) (prodEnd N α) ∧
        IsAdmissible (semidirectMul mul l r) (prodEnd N α) (prodEnd S β) ↔
      IsNijenhuisRep mul N l r α ∧
        IsAdmissible mul N S ∧
        IsAdmissibleOn mul N l r β ∧
        (∀ (x : g) (u : V), β (l x (α u)) + l (S (S x)) u = l (S x) (α u) + β (l (S x) u)) ∧
        (∀ (x : g) (u : V), β (r x (α u)) + r (S (S x)) u = r (S x) (α u) + β (r (S x) u)) := by
  rw [isNijenhuisPermAlg_semidirect_iff hN l r α, isAdmissible_semidirect_iff_eqs]

/-- Dual semidirect product Nijenhuis and admissibility characterization on
`g × Module.Dual K V` in terms of `IsNijenhuisRep`, `IsAdmissible`, `IsAdmissibleOn`, and the
two cross equations. -/
theorem isNijenhuisPermAlg_and_isAdmissible_semidirect_dual_iff {mul : g →ₗ[K] g →ₗ[K] g}
    {N : g →ₗ[K] g} (hN : IsNijenhuisPermAlg mul N) {l r : g →ₗ[K] Module.End K V}
    (hRep : IsRep mul l r) (S : g →ₗ[K] g) (α β : V →ₗ[K] V) :
    IsNijenhuisPermAlg (semidirectMul mul (dualAction (r - l)) (dualAction r))
          (prodEnd N β.dualMap) ∧
        IsAdmissible (semidirectMul mul (dualAction (r - l)) (dualAction r))
          (prodEnd N β.dualMap) (prodEnd S α.dualMap) ↔
      IsNijenhuisRep mul N l r α ∧
        IsAdmissible mul N S ∧
        IsAdmissibleOn mul N l r β ∧
        (∀ (x : g) (u : V), β (l x (α u)) + l (S (S x)) u = l (S x) (α u) + β (l (S x) u)) ∧
        (∀ (x : g) (u : V), β (r x (α u)) + r (S (S x)) u = r (S x) (α u) + β (r (S x) u)) := by
  rw [isNijenhuisPermAlg_and_isAdmissible_semidirect_iff hN (dualAction (r - l)) (dualAction r)
    S β.dualMap α.dualMap]
  have hEval : Function.Injective (Module.Dual.eval K V) :=
    (Module.Free.chooseBasis K V).eval_injective
  have hDualNij : IsNijenhuisRep mul N (dualAction (r - l)) (dualAction r) β.dualMap ↔
      IsAdmissibleOn mul N l r β :=
    isNijenhuisRep_dual_iff mul N hRep β
  have hDualAdmOn : IsAdmissibleOn mul N (dualAction (r - l)) (dualAction r) α.dualMap ↔
      IsNijenhuisRep mul N l r α := by
    rw [isAdmissibleOn_iff, isNijenhuisRep_iff]
    have hL (x : g) (ξ : Module.Dual K V) (u : V) :
        (α.dualMap (dualAction (r - l) (N x) ξ) +
            dualAction (r - l) x (α.dualMap (α.dualMap ξ)) -
            dualAction (r - l) (N x) (α.dualMap ξ) -
            α.dualMap (dualAction (r - l) x (α.dualMap ξ))) u =
          ξ (r (N x) (α u) + α (α (r x u)) - (α (r (N x) u) + α (r x (α u)))) -
            ξ (l (N x) (α u) + α (α (l x u)) - (α (l (N x) u) + α (l x (α u)))) := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, dualAction_apply,
        LinearMap.dualMap_apply, map_add, map_sub]
      abel
    have hR (x : g) (ξ : Module.Dual K V) (u : V) :
        (α.dualMap (dualAction r (N x) ξ) + dualAction r x (α.dualMap (α.dualMap ξ)) -
            dualAction r (N x) (α.dualMap ξ) -
            α.dualMap (dualAction r x (α.dualMap ξ))) u =
          ξ (r (N x) (α u) + α (α (r x u)) - (α (r (N x) u) + α (r x (α u)))) := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, dualAction_apply,
        LinearMap.dualMap_apply, map_add, map_sub]
      abel
    constructor
    · rintro ⟨hDL, hDR⟩
      have hRR : ∀ (x : g) (u : V),
          r (N x) (α u) + α (α (r x u)) = α (r (N x) u) + α (r x (α u)) := fun x u ↦
        eq_of_sub_eq_zero <| hEval <| LinearMap.ext fun ξ ↦ by
          have heq := DFunLike.congr_fun (hDR x ξ) u
          simpa only [Module.Dual.eval_apply, map_zero, LinearMap.zero_apply] using
            (hR x ξ u).symm.trans heq
      have hLL : ∀ (x : g) (u : V),
          l (N x) (α u) + α (α (l x u)) = α (l (N x) u) + α (l x (α u)) := fun x u ↦
        eq_of_sub_eq_zero <| hEval <| LinearMap.ext fun ξ ↦ by
          have heq := DFunLike.congr_fun (hDL x ξ) u
          have hv := (hL x ξ u).symm.trans heq
          rw [sub_eq_zero.mpr (hRR x u), map_zero, zero_sub, LinearMap.zero_apply,
            neg_eq_zero] at hv
          simpa only [Module.Dual.eval_apply, map_zero, LinearMap.zero_apply] using hv
      exact ⟨hRep, hLL, hRR⟩
    · rintro ⟨_, hLL, hRR⟩
      refine ⟨fun x ξ ↦ LinearMap.ext fun u ↦ ?_, fun x ξ ↦ LinearMap.ext fun u ↦ ?_⟩
      · rw [LinearMap.zero_apply, hL x ξ u, sub_eq_zero.mpr (hRR x u),
          sub_eq_zero.mpr (hLL x u), map_zero, sub_self]
      · rw [LinearMap.zero_apply, hR x ξ u, sub_eq_zero.mpr (hRR x u), map_zero]
  have hDualCross :
      ((∀ (x : g) (ξ : Module.Dual K V),
          α.dualMap (dualAction (r - l) x (β.dualMap ξ)) + dualAction (r - l) (S (S x)) ξ =
            dualAction (r - l) (S x) (β.dualMap ξ) + α.dualMap (dualAction (r - l) (S x) ξ)) ∧
        (∀ (x : g) (ξ : Module.Dual K V),
          α.dualMap (dualAction r x (β.dualMap ξ)) + dualAction r (S (S x)) ξ =
            dualAction r (S x) (β.dualMap ξ) + α.dualMap (dualAction r (S x) ξ))) ↔
      ((∀ (x : g) (u : V), β (l x (α u)) + l (S (S x)) u = l (S x) (α u) + β (l (S x) u)) ∧
        (∀ (x : g) (u : V), β (r x (α u)) + r (S (S x)) u = r (S x) (α u) + β (r (S x) u))) := by
    have hL (x : g) (ξ : Module.Dual K V) (u : V) :
        (α.dualMap (dualAction (r - l) x (β.dualMap ξ)) + dualAction (r - l) (S (S x)) ξ -
            (dualAction (r - l) (S x) (β.dualMap ξ) +
              α.dualMap (dualAction (r - l) (S x) ξ))) u =
          ξ (β (r x (α u)) + r (S (S x)) u - (r (S x) (α u) + β (r (S x) u))) -
            ξ (β (l x (α u)) + l (S (S x)) u - (l (S x) (α u) + β (l (S x) u))) := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, dualAction_apply,
        LinearMap.dualMap_apply, map_add, map_sub]
      abel
    have hR (x : g) (ξ : Module.Dual K V) (u : V) :
        (α.dualMap (dualAction r x (β.dualMap ξ)) + dualAction r (S (S x)) ξ -
            (dualAction r (S x) (β.dualMap ξ) + α.dualMap (dualAction r (S x) ξ))) u =
          ξ (β (r x (α u)) + r (S (S x)) u - (r (S x) (α u) + β (r (S x) u))) := by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, dualAction_apply,
        LinearMap.dualMap_apply, map_add, map_sub]
      abel
    constructor
    · rintro ⟨hDL, hDR⟩
      have hHg : ∀ (x : g) (u : V),
          β (r x (α u)) + r (S (S x)) u = r (S x) (α u) + β (r (S x) u) := fun x u ↦
        eq_of_sub_eq_zero <| hEval <| LinearMap.ext fun ξ ↦ by
          have heq := DFunLike.congr_fun (sub_eq_zero.mpr (hDR x ξ)) u
          simpa only [Module.Dual.eval_apply, map_zero, LinearMap.zero_apply] using
            (hR x ξ u).symm.trans heq
      have hHjl : ∀ (x : g) (u : V),
          β (l x (α u)) + l (S (S x)) u = l (S x) (α u) + β (l (S x) u) := fun x u ↦
        eq_of_sub_eq_zero <| hEval <| LinearMap.ext fun ξ ↦ by
          have heq := DFunLike.congr_fun (sub_eq_zero.mpr (hDL x ξ)) u
          have hv := (hL x ξ u).symm.trans heq
          rw [sub_eq_zero.mpr (hHg x u), map_zero, zero_sub, LinearMap.zero_apply,
            neg_eq_zero] at hv
          simpa only [Module.Dual.eval_apply, map_zero, LinearMap.zero_apply] using hv
      exact ⟨hHjl, hHg⟩
    · rintro ⟨hHjl, hHg⟩
      refine ⟨fun x ξ ↦ eq_of_sub_eq_zero (LinearMap.ext fun u ↦ ?_),
        fun x ξ ↦ eq_of_sub_eq_zero (LinearMap.ext fun u ↦ ?_)⟩
      · rw [LinearMap.zero_apply, hL x ξ u, sub_eq_zero.mpr (hHg x u),
          sub_eq_zero.mpr (hHjl x u), map_zero, sub_self]
      · rw [LinearMap.zero_apply, hR x ξ u, sub_eq_zero.mpr (hHg x u), map_zero]
  rw [hDualNij, hDualAdmOn]
  constructor
  · rintro ⟨hBeta, hS, hAlpha, hC1, hC2⟩
    have ⟨hHjl, hHg⟩ := hDualCross.mp ⟨hC1, hC2⟩
    exact ⟨hAlpha, hS, hBeta, hHjl, hHg⟩
  · rintro ⟨hAlpha, hS, hBeta, hHjl, hHg⟩
    have ⟨hC1, hC2⟩ := hDualCross.mpr ⟨hHjl, hHg⟩
    exact ⟨hBeta, hS, hAlpha, hC1, hC2⟩

/-- Full three-way equivalence among semidirect product admissibility on `g × V`, dual
semidirect product admissibility on `g × Module.Dual K V`, and the component conditions. -/
theorem isNijenhuisPermAlg_and_isAdmissible_semidirect_equivalences {mul : g →ₗ[K] g →ₗ[K] g}
    {N : g →ₗ[K] g} (hN : IsNijenhuisPermAlg mul N) {l r : g →ₗ[K] Module.End K V}
    (hRep : IsRep mul l r) (S : g →ₗ[K] g) (α β : V →ₗ[K] V) :
    ((IsNijenhuisPermAlg (semidirectMul mul l r) (prodEnd N α) ∧
        IsAdmissible (semidirectMul mul l r) (prodEnd N α) (prodEnd S β)) ↔
      (IsNijenhuisPermAlg (semidirectMul mul (dualAction (r - l)) (dualAction r))
          (prodEnd N β.dualMap) ∧
        IsAdmissible (semidirectMul mul (dualAction (r - l)) (dualAction r))
          (prodEnd N β.dualMap) (prodEnd S α.dualMap))) ∧
    ((IsNijenhuisPermAlg (semidirectMul mul (dualAction (r - l)) (dualAction r))
          (prodEnd N β.dualMap) ∧
        IsAdmissible (semidirectMul mul (dualAction (r - l)) (dualAction r))
          (prodEnd N β.dualMap) (prodEnd S α.dualMap)) ↔
      (IsNijenhuisRep mul N l r α ∧
        IsAdmissible mul N S ∧
        IsAdmissibleOn mul N l r β ∧
        (∀ (x : g) (u : V), β (l x (α u)) + l (S (S x)) u = l (S x) (α u) + β (l (S x) u)) ∧
        (∀ (x : g) (u : V), β (r x (α u)) + r (S (S x)) u = r (S x) (α u) + β (r (S x) u)))) ∧
    ((IsNijenhuisPermAlg (semidirectMul mul l r) (prodEnd N α) ∧
        IsAdmissible (semidirectMul mul l r) (prodEnd N α) (prodEnd S β)) ↔
      (IsNijenhuisRep mul N l r α ∧
        IsAdmissible mul N S ∧
        IsAdmissibleOn mul N l r β ∧
        (∀ (x : g) (u : V), β (l x (α u)) + l (S (S x)) u = l (S x) (α u) + β (l (S x) u)) ∧
        (∀ (x : g) (u : V), β (r x (α u)) + r (S (S x)) u = r (S x) (α u) + β (r (S x) u)))) := by
  have h13 := isNijenhuisPermAlg_and_isAdmissible_semidirect_iff hN l r S α β
  have h23 := isNijenhuisPermAlg_and_isAdmissible_semidirect_dual_iff hN hRep S α β
  exact ⟨h13.trans h23.symm, h23, h13⟩

private lemma semidirect_admissible_tensor_eq_iff [FiniteDimensional K V]
    (N S : g →ₗ[K] g) (α β : V →ₗ[K] V) (T : V →ₗ[K] g) :
    (prodEnd S α.dualMap).rTensor (g × Module.Dual K V)
        (semidirectOOpTensor T +
          TensorProduct.comm K (g × Module.Dual K V) (g × Module.Dual K V)
            (semidirectOOpTensor T)) =
      (prodEnd N β.dualMap).lTensor (g × Module.Dual K V)
        (semidirectOOpTensor T +
          TensorProduct.comm K (g × Module.Dual K V) (g × Module.Dual K V)
            (semidirectOOpTensor T)) ↔
      N ∘ₗ T = T ∘ₗ α ∧ T ∘ₗ β = S ∘ₗ T := by
  let Dv := Module.Dual K V
  let X := g × Dv
  let fst := LinearMap.fst K g Dv
  let snd := LinearMap.snd K g Dv
  let inl := LinearMap.inl K g Dv
  let inr := LinearMap.inr K g Dv
  let σ : (Dv ⊗[K] g) →ₗ[K] X ⊗[K] X :=
    (LinearMap.id + (TensorProduct.comm K X X).toLinearMap) ∘ₗ TensorProduct.map inr inl
  let M1 : X ⊗[K] X →ₗ[K] X ⊗[K] X := (prodEnd S α.dualMap).rTensor X
  let M2 : X ⊗[K] X →ₗ[K] X ⊗[K] X := (prodEnd N β.dualMap).lTensor X
  let M (z : X ⊗[K] X) : X ⊗[K] X := M1 z - M2 z
  have M_add (u v : X ⊗[K] X) : M (u + v) = M u + M v := by
    simp only [M, map_add]; abel
  let π21 : X ⊗[K] X →ₗ[K] Dv ⊗[K] g := TensorProduct.map snd fst
  let π12 : X ⊗[K] X →ₗ[K] g ⊗[K] Dv := TensorProduct.map fst snd
  let emb21 : Dv ⊗[K] g →ₗ[K] X ⊗[K] X := TensorProduct.map inr inl
  let emb12 : g ⊗[K] Dv →ₗ[K] X ⊗[K] X := TensorProduct.map inl inr
  let e21 : Dv ⊗[K] g ≃ₗ[K] (V →ₗ[K] g) := dualTensorHomEquiv K V g
  let e12 : g ⊗[K] Dv ≃ₗ[K] (V →ₗ[K] g) :=
    (TensorProduct.comm K g Dv).trans (dualTensorHomEquiv K V g)
  have hMain : ∀ s : Dv ⊗[K] g,
      (let z := M (σ s)
       let U := dualTensorHom K V g s
       z = emb21 (π21 z) + emb12 (π12 z) ∧
       e21 (π21 z) = U ∘ₗ α - N ∘ₗ U ∧
       e12 (π12 z) = S ∘ₗ U - U ∘ₗ β) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul φ a =>
      refine ⟨?_, LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_⟩
      · simp only [M, M1, M2, σ, emb21, emb12, π21, π12, X, Dv, fst, snd, inl, inr,
          LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
          TensorProduct.map_tmul, LinearMap.coe_inr, LinearMap.coe_inl,
          LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_add, map_sub,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, prodEnd_apply, map_zero,
          LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.zero_tmul]
        abel
      · simp only [M, M1, M2, σ, π21, e21, X, Dv, fst, snd, inr, inl,
          LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
          TensorProduct.map_tmul, LinearMap.coe_inr, LinearMap.coe_inl,
          LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_add, map_sub,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, prodEnd_apply, map_zero,
          LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.zero_tmul,
          add_zero, dualTensorHomEquiv_tmul,
          dualTensorHom_apply, LinearMap.dualMap_apply, map_smul]
      · simp only [M, M1, M2, σ, π12, e12, X, Dv, fst, snd, inr, inl,
          LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
          TensorProduct.map_tmul, LinearMap.coe_inr, LinearMap.coe_inl,
          LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, map_add, map_sub,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, prodEnd_apply, map_zero,
          LinearMap.fst_apply, LinearMap.snd_apply, TensorProduct.zero_tmul,
          zero_add, LinearEquiv.trans_apply,
          dualTensorHomEquiv_tmul, dualTensorHom_apply, LinearMap.dualMap_apply, map_smul]
    | add u v hu hv =>
      rcases hu with ⟨hu1, hu2, hu3⟩
      rcases hv with ⟨hv1, hv2, hv3⟩
      have hsum : M (σ (u + v)) = M (σ u) + M (σ v) := by rw [map_add, M_add]
      refine ⟨?_, ?_, ?_⟩
      · rw [hsum]
        conv_lhs => rw [hu1, hv1]
        simp only [map_add]; abel
      · rw [hsum, map_add, map_add, hu2, hv2, map_add, LinearMap.comp_add, LinearMap.add_comp]
        abel
      · rw [hsum, map_add, map_add, hu3, hv3, map_add, LinearMap.comp_add, LinearMap.add_comp]
        abel
  let s := (dualTensorHomEquiv K V g).symm T
  have hσ : σ s = semidirectOOpTensor T + TensorProduct.comm K X X (semidirectOOpTensor T) := by
    simp only [σ, s, semidirectOOpTensor_def, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap, inr, inl, Dv]
  have hSpec := hMain s
  rw [dualTensorHom_dualTensorHomEquiv_symm T] at hSpec
  rw [← hσ, ← sub_eq_zero]
  change M (σ s) = 0 ↔ N ∘ₗ T = T ∘ₗ α ∧ T ∘ₗ β = S ∘ₗ T
  have hsnd_inl : snd ∘ₗ inl = 0 := LinearMap.ext fun _ ↦ by simp [snd, inl]
  have hsnd_inr : snd ∘ₗ inr = LinearMap.id := LinearMap.ext fun _ ↦ by simp [snd, inr]
  have hfst_inl : fst ∘ₗ inl = LinearMap.id := LinearMap.ext fun _ ↦ by simp [fst, inl]
  have hfst_inr : fst ∘ₗ inr = 0 := LinearMap.ext fun _ ↦ by simp [fst, inr]
  constructor
  · intro h0
    have h21 : π21 (M (σ s)) = 0 := by
      have hp := congrArg π21 h0
      have h_id (w) : π21 (emb21 w) = w := by
        simp only [π21, emb21, TensorProduct.map_map, hsnd_inr, hfst_inl, TensorProduct.map_id,
          LinearMap.id_apply]
      have h_zero (w) : π21 (emb12 w) = 0 := by
        simp only [π21, emb12, TensorProduct.map_map, hsnd_inl, TensorProduct.map_zero_left,
          LinearMap.zero_apply]
      rw [hSpec.1, map_add, h_id, h_zero, add_zero] at hp
      simpa only [map_zero] using hp
    have h12 : π12 (M (σ s)) = 0 := by
      have hp := congrArg π12 h0
      have h_zero (w) : π12 (emb21 w) = 0 := by
        simp only [π12, emb21, TensorProduct.map_map, hfst_inr, TensorProduct.map_zero_left,
          LinearMap.zero_apply]
      have h_id (w) : π12 (emb12 w) = w := by
        simp only [π12, emb12, TensorProduct.map_map, hfst_inl, hsnd_inr, TensorProduct.map_id,
          LinearMap.id_apply]
      rw [hSpec.1, map_add, h_zero, h_id, zero_add] at hp
      simpa only [map_zero] using hp
    have hA : T ∘ₗ α - N ∘ₗ T = 0 := by rw [← hSpec.2.1, h21, map_zero]
    have hB : S ∘ₗ T - T ∘ₗ β = 0 := by rw [← hSpec.2.2, h12, map_zero]
    exact ⟨(sub_eq_zero.mp hA).symm, (sub_eq_zero.mp hB).symm⟩
  · rintro ⟨hA, hB⟩
    have h21 : π21 (M (σ s)) = 0 := e21.injective <| by
      rw [hSpec.2.1, hA, sub_self, map_zero]
    have h12 : π12 (M (σ s)) = 0 := e12.injective <| by
      rw [hSpec.2.2, hB, sub_self, map_zero]
    rw [hSpec.1, h21, h12, map_zero, map_zero, add_zero]

private lemma sub_rTensor_lTensor_eq_zero_iff {g' : Type*} [AddCommGroup g'] [Module K g']
    (S N : g' →ₗ[K] g') (r : g' ⊗[K] g') :
    (S.rTensor g' - N.lTensor g') r = 0 ↔ S.rTensor g' r = N.lTensor g' r := by
  rw [LinearMap.sub_apply, sub_eq_zero]

/-- Over finite-dimensional `V`, `semidirectOOpTensor T + τ(semidirectOOpTensor T)` solves the
`(prodEnd S α.dualMap)`-admissible PYBE in the dual semidirect product with
`prodEnd N β.dualMap` iff `T` is a weak `O`-operator with `T ∘ₗ β = S ∘ₗ T`. -/
theorem isAdmissiblePermYBESolution_semidirect_iff [FiniteDimensional K V]
    (mul : g →ₗ[K] g →ₗ[K] g) (l r : g →ₗ[K] Module.End K V)
    (N S : g →ₗ[K] g) (α β : V →ₗ[K] V) (T : V →ₗ[K] g) :
    IsAdmissiblePermYBESolution (semidirectMul mul (dualAction (r - l)) (dualAction r))
        (prodEnd N β.dualMap) (prodEnd S α.dualMap)
        (semidirectOOpTensor T +
          TensorProduct.comm K (g × Module.Dual K V) (g × Module.Dual K V)
            (semidirectOOpTensor T)) ↔
      IsWeakOOperator mul N l r α T ∧ T ∘ₗ β = S ∘ₗ T := by
  rw [isAdmissiblePermYBESolution_iff, isPermYBESolution_semidirect_iff_isOOperator,
    sub_rTensor_lTensor_eq_zero_iff, semidirect_admissible_tensor_eq_iff, isWeakOOperator_iff]
  tauto

/-- Bundled Nijenhuis semidirect characterization: assuming `IsNijenhuisPermAlg mul N` and
dual `IsNijenhuisRep mul N (dualAction (r - l)) (dualAction r) β.dualMap`, the dual
semidirect product is a Nijenhuis perm algebra and `semidirectOOpTensor T` symmetrized solves
the `(prodEnd S α.dualMap)`-admissible PYBE iff `T` is a weak `O`-operator with
`T ∘ₗ β = S ∘ₗ T`. -/
theorem isNijenhuisPermAlg_and_isAdmissiblePermYBESolution_semidirect_iff [FiniteDimensional K V]
    {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g} (hN : IsNijenhuisPermAlg mul N)
    {l r : g →ₗ[K] Module.End K V} {β : V →ₗ[K] V}
    (hDualRep : IsNijenhuisRep mul N (dualAction (r - l)) (dualAction r) β.dualMap)
    (S : g →ₗ[K] g) (α : V →ₗ[K] V) (T : V →ₗ[K] g) :
    IsNijenhuisPermAlg (semidirectMul mul (dualAction (r - l)) (dualAction r))
          (prodEnd N β.dualMap) ∧
        IsAdmissiblePermYBESolution (semidirectMul mul (dualAction (r - l)) (dualAction r))
          (prodEnd N β.dualMap) (prodEnd S α.dualMap)
          (semidirectOOpTensor T +
            TensorProduct.comm K (g × Module.Dual K V) (g × Module.Dual K V)
              (semidirectOOpTensor T)) ↔
      IsWeakOOperator mul N l r α T ∧ T ∘ₗ β = S ∘ₗ T := by
  have hSemiNP : IsNijenhuisPermAlg
      (semidirectMul mul (dualAction (r - l)) (dualAction r)) (prodEnd N β.dualMap) :=
    (isNijenhuisPermAlg_semidirect_iff hN (dualAction (r - l)) (dualAction r) β.dualMap).mpr
      hDualRep
  rw [isAdmissiblePermYBESolution_semidirect_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSemiNP, h⟩⟩

/-- A Nijenhuis `O`-operator `T` satisfying `T ∘ₗ β = S ∘ₗ T` gives a symmetric
`(prodEnd S α.dualMap)`-admissible PYBE solution in the dual semidirect product; under
`IsAdmissible mul N S` and the two cross equations, it produces a Nijenhuis perm bialgebra.
-/
theorem isNijenhuisPermBialgebra_semidirect_of_isNijenhuisOOperator [FiniteDimensional K V]
    {mul : g →ₗ[K] g →ₗ[K] g} {N S : g →ₗ[K] g} (hN : IsNijenhuisPermAlg mul N)
    {l r : g →ₗ[K] Module.End K V} {α β : V →ₗ[K] V} {T : V →ₗ[K] g}
    (hDualRep : IsNijenhuisRep mul N (dualAction (r - l)) (dualAction r) β.dualMap)
    (hAdm : IsAdmissible mul N S)
    (hHjl : ∀ (x : g) (u : V), β (l x (α u)) + l (S (S x)) u = l (S x) (α u) + β (l (S x) u))
    (hHg : ∀ (x : g) (u : V), β (r x (α u)) + r (S (S x)) u = r (S x) (α u) + β (r (S x) u))
    (hO : IsNijenhuisOOperator mul N l r α T) (hTB : T ∘ₗ β = S ∘ₗ T) :
    let mD := semidirectMul mul (dualAction (r - l)) (dualAction r)
    let ND := prodEnd N β.dualMap
    let SD := prodEnd S α.dualMap
    let rD := semidirectOOpTensor T +
      TensorProduct.comm K (g × Module.Dual K V) (g × Module.Dual K V) (semidirectOOpTensor T)
    IsSymmTensor rD ∧
      IsAdmissiblePermYBESolution mD ND SD rD ∧
      IsNijenhuisPermBialgebra mD (coboundaryComul mD rD) ND SD := by
  intro mD ND SD rD
  have hSymm : IsSymmTensor rD := semidirectOOpTensor_add_comm_isSymmTensor T
  have hSol : IsAdmissiblePermYBESolution mD ND SD rD :=
    (isAdmissiblePermYBESolution_semidirect_iff mul l r N S α β T).mpr
      ⟨hO.isWeakOOperator, hTB⟩
  have hAdmOn : IsAdmissibleOn mul N l r β :=
    (isNijenhuisRep_dual_iff mul N hO.isNijenhuisRep.isRep β).mp hDualRep
  have ⟨hSemiNP, hSemiAdm⟩ :=
    (isNijenhuisPermAlg_and_isAdmissible_semidirect_dual_iff hN hO.isNijenhuisRep.isRep S α β).mpr
      ⟨hO.isNijenhuisRep, hAdm, hAdmOn, hHjl, hHg⟩
  exact ⟨hSymm, hSol, hSol.isNijenhuisPermBialgebra_coboundaryComul hSemiNP hSemiAdm hSymm⟩

end NijenhuisOOperators

/-! ### 4. Concrete Non-Vacuity Witnesses on `ℚ × ℚ` -/

section Witness

/-- Concrete non-vacuity witness on `(ℚ × ℚ, rightProjPermMul ℚ)` with nontrivial distinct
operators `N = upperTriEnd 1 1 1` and `S = upperTriEnd 1 2 1`, and symmetric tensor
`r = (0, 1) ⊗ₜ (0, 1)`: `r` is a nonzero symmetric solution of the `S`-admissible PYBE inducing
a nontrivial coboundary Nijenhuis perm bialgebra. -/
theorem rightProj_admissible_pybe_witness :
    let m := rightProjPermMul ℚ
    let N := upperTriEnd (1 : ℚ) 1 1
    let S := upperTriEnd (1 : ℚ) 2 1
    let r : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)
    m ≠ 0 ∧ N ≠ 0 ∧ N ≠ LinearMap.id ∧ S ≠ 0 ∧ S ≠ LinearMap.id ∧ N ≠ S ∧
      r ≠ 0 ∧ coboundaryComul m r ≠ 0 ∧ tensorSharp r ≠ 0 ∧
      IsSymmTensor r ∧ IsAdmissiblePermYBESolution m N S r ∧
      IsNijenhuisOOperator m N (dualAction (rightMul m - leftMul m))
        (dualAction (rightMul m)) S.dualMap (tensorSharp r) ∧
      IsCoboundaryNijenhuisPermBialgebra m (coboundaryComul m r) N S := by
  intro m N S r
  obtain ⟨hm, hN0, hNid, hS0, hSid, hNS, hNP, hAdm, _⟩ := rightProj_admissible_witness
  have hw := rightProj_coboundary_symm_witness ℚ
  have hSymm : IsSymmTensor r := hw.1
  have hSolBase : IsPermYBESolution m r := hw.2.1
  have hCoNe : coboundaryComul m r ≠ 0 := hw.2.2.2.1
  have hTNe : tensorSharp r ≠ 0 := hw.2.2.2.2.2
  have hrNe : r ≠ 0 := fun h ↦ hTNe (by rw [h, tensorSharp_zero])
  have hSN : (S.rTensor (ℚ × ℚ) - N.lTensor (ℚ × ℚ)) r = 0 := by
    have hS01 : S (0, 1) = (0, 1) := by ext <;> simp [S]
    have hN01 : N (0, 1) = (0, 1) := by ext <;> simp [N]
    simp only [r, LinearMap.sub_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      hS01, hN01, sub_self]
  have hAdmSol : IsAdmissiblePermYBESolution m N S r :=
    isAdmissiblePermYBESolution_iff.mpr ⟨hSolBase, hSN⟩
  have hNOp : IsNijenhuisOOperator m N (dualAction (rightMul m - leftMul m))
      (dualAction (rightMul m)) S.dualMap (tensorSharp r) :=
    (isAdmissiblePermYBESolution_iff_isNijenhuisOOperator hNP hAdm hSymm).mp hAdmSol
  have hCob := hAdmSol.isCoboundaryNijenhuisPermBialgebra hNP hAdm hSymm
  exact ⟨hm, hN0, hNid, hS0, hSid, hNS, hrNe, hCoNe, hTNe, hSymm, hAdmSol, hNOp, hCob⟩

/-- Concrete non-vacuity witness for semidirect `O`-operators on `(ℚ × ℚ, rightProjPermMul ℚ)`
with
`N = upperTriEnd 1 1 1`, `S = upperTriEnd 1 2 1`, and `O`-operator `T = upperTriEnd 0 1 0`:
produces a nonzero symmetric admissible PYBE solution and coboundary Nijenhuis perm bialgebra on
the semidirect product `(ℚ × ℚ) × Module.Dual ℚ (ℚ × ℚ)`. -/
theorem rightProj_oOperator_nijenhuis_semidirect_witness :
    let m := rightProjPermMul ℚ
    let N := upperTriEnd (1 : ℚ) 1 1
    let S := upperTriEnd (1 : ℚ) 2 1
    let T := upperTriEnd (0 : ℚ) 1 0
    let mD := semidirectMul m (dualAction (rightMul m - leftMul m)) (dualAction (rightMul m))
    let ND := prodEnd N S.dualMap
    let SD := prodEnd S N.dualMap
    let rD := semidirectOOpTensor T +
      TensorProduct.comm ℚ ((ℚ × ℚ) × Module.Dual ℚ (ℚ × ℚ))
        ((ℚ × ℚ) × Module.Dual ℚ (ℚ × ℚ)) (semidirectOOpTensor T)
    T ≠ 0 ∧ rD ≠ 0 ∧ IsNijenhuisOOperator m N (leftMul m) (rightMul m) N T ∧
      T ∘ₗ S = S ∘ₗ T ∧ IsSymmTensor rD ∧ IsAdmissiblePermYBESolution mD ND SD rD ∧
      IsNijenhuisPermBialgebra mD (coboundaryComul mD rD) ND SD := by
  intro m N S T mD ND SD rD
  obtain ⟨_, _, _, _, _, _, hNP, hAdm, hDualRep⟩ := rightProj_admissible_witness
  have hTNe : T ≠ 0 := fun h ↦ by
    have h1 := congrArg Prod.snd (LinearMap.congr_fun h (1, 0))
    simp [T] at h1
  have hO : IsOOperator m (leftMul m) (rightMul m) T := isOOperator_iff.mpr fun u v ↦ by
    ext <;> simp [T, m]
  have hNT : N ∘ₗ T = T ∘ₗ N := LinearMap.ext fun p ↦ by ext <;> simp [N, T]
  have hTS : T ∘ₗ S = S ∘ₗ T := LinearMap.ext fun p ↦ by ext <;> simp [S, T]
  have hRep : IsNijenhuisRep m N (leftMul m) (rightMul m) N :=
    isNijenhuisRep_adjoint hNP
  have hNijO : IsNijenhuisOOperator m N (leftMul m) (rightMul m) N T :=
    isNijenhuisOOperator_iff.mpr ⟨hRep, isWeakOOperator_iff.mpr ⟨hO, hNT⟩⟩
  have hHjl : ∀ x u : ℚ × ℚ,
      S (leftMul m x (N u)) + leftMul m (S (S x)) u =
        leftMul m (S x) (N u) + S (leftMul m (S x) u) := fun x u ↦ by
    ext <;> simp only [leftMul_apply, m, N, S, rightProjPermMul_apply, upperTriEnd_apply,
      Prod.fst_add, Prod.snd_add] <;> ring
  have hHg : ∀ x u : ℚ × ℚ,
      S (rightMul m x (N u)) + rightMul m (S (S x)) u =
        rightMul m (S x) (N u) + S (rightMul m (S x) u) := fun x u ↦ by
    ext <;> simp only [rightMul_apply, m, N, S, rightProjPermMul_apply, upperTriEnd_apply,
      Prod.fst_add, Prod.snd_add] <;> ring
  have ⟨hSymm, hSol, hBi⟩ :=
    isNijenhuisPermBialgebra_semidirect_of_isNijenhuisOOperator
      hNP hDualRep hAdm hHjl hHg hNijO hTS
  have hrNe : rD ≠ 0 := fun h ↦ hTNe <| by
    let π := TensorProduct.map (LinearMap.snd ℚ (ℚ × ℚ) (Module.Dual ℚ (ℚ × ℚ)))
      (LinearMap.fst ℚ (ℚ × ℚ) (Module.Dual ℚ (ℚ × ℚ)))
    have hp (w : Module.Dual ℚ (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) :
        π (TensorProduct.map (LinearMap.inr ℚ (ℚ × ℚ) _) (LinearMap.inl ℚ (ℚ × ℚ) _) w +
          TensorProduct.comm ℚ _ _
            (TensorProduct.map (LinearMap.inr ℚ (ℚ × ℚ) _)
              (LinearMap.inl ℚ (ℚ × ℚ) _) w)) = w := by
      induction w using TensorProduct.inductionOn with
      | tmul φ a => simp [π]
      | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [add_add_add_comm, hu, hv]
    simpa only [rD, semidirectOOpTensor_def, hp, map_zero, LinearMap.comp_apply,
      dualTensorHom_dualTensorHomEquiv_symm] using
      congrArg (dualTensorHom ℚ (ℚ × ℚ) (ℚ × ℚ) ∘ₗ π) h
  exact ⟨hTNe, hrNe, hNijO, hTS, hSymm, hSol, hBi⟩

end Witness

end Papers.arxiv_2410_07496

end
