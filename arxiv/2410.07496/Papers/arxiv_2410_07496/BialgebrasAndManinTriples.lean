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

public import PaperLib.Algebra.NonAssociative.PermAlgebra.Bialgebra
public import Papers.arxiv_2410_07496.NijenhuisPerm

import PaperLib.Algebra.NonAssociative.PermAlgebra.YangBaxter
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Nijenhuis Perm Bialgebras, Matched Pairs, and Manin Triples

Formalization of perm coalgebra duality, perm bialgebras, matched pairs of Nijenhuis perm
algebras, Nijenhuis Frobenius perm algebras, Manin triples, Nijenhuis perm coalgebras, and
Nijenhuis perm bialgebras over an arbitrary field `K` under standard Lean axioms.

## Main declarations

- **Coalgebra duality & bialgebras**: `Papers.arxiv_2410_07496.isCoalgebra_perm_iff`,
  `Papers.arxiv_2410_07496.isPermMul_dualMul_of_permCoalg`,
  `Papers.arxiv_2410_07496.isCoalgebra_dualComul_of_finiteDim`,
  `Papers.arxiv_2410_07496.isBialgebra_perm_iff`,
  `Papers.arxiv_2410_07496.disprove_eq_kk_plus_sign`.
- **Matched pairs**: `Papers.arxiv_2410_07496.isPermMul_bicrossedMul_perm_iff`,
  `Papers.arxiv_2410_07496.disprove_pro_gio_swap`,
  `Papers.arxiv_2410_07496.IsNijenhuisMatchedPair`,
  `Papers.arxiv_2410_07496.isNijenhuisOp_bicrossedMul_iff`,
  `Papers.arxiv_2410_07496.isNijenhuisPermAlg_bicrossedMul_iff`.
- **NF perm algebras & Manin triples**: `Papers.arxiv_2410_07496.IsNijenhuisFrobenius`,
  `Papers.arxiv_2410_07496.IsSkewSymmNijenhuisFrobenius`,
  `Papers.arxiv_2410_07496.IsBilinAdjoint`,
  `Papers.arxiv_2410_07496.IsSkewSymmNijenhuisFrobenius.isNijenhuisRepEquiv_coadjoint`,
  `Papers.arxiv_2410_07496.isNijenhuisFrobenius_of_isNijenhuisRepEquiv`,
  `Papers.arxiv_2410_07496.IsNFManinTriple`,
  `Papers.arxiv_2410_07496.IsNFManinTriple.isAdmissible_prodEnd`,
  `Papers.arxiv_2410_07496.exists_isNFManinTriple_iff_isNijenhuisMatchedPair`.
- **Nijenhuis coalgebras, bialgebras & equivalences**:
  `Papers.arxiv_2410_07496.IsNijenhuisCoalgOp`, `Papers.arxiv_2410_07496.IsNijenhuisPermCoalg`,
  `Papers.arxiv_2410_07496.isNijenhuisPermCoalg_iff_dualMul`,
  `Papers.arxiv_2410_07496.IsCoAdmissible`,
  `Papers.arxiv_2410_07496.isCoAdmissible_iff_isAdmissible_dual`,
  `Papers.arxiv_2410_07496.IsNijenhuisPermBialgebra`,
  `Papers.arxiv_2410_07496.isNijenhuisPermBialgebra_exNg_iff`,
  `Papers.arxiv_2410_07496.disprove_ex_ng_unrestricted`,
  `Papers.arxiv_2410_07496.ex_ng_bialgebra_witness`,
  `Papers.arxiv_2410_07496.isNijenhuisPermBialgebra_iff_isNijenhuisMatchedPair`,
  `Papers.arxiv_2410_07496.isNijenhuisPermBialgebra_iff_exists_isNFManinTriple`.

## Source correspondence (`NijPermBialgs.tex`, `arXiv:2410.07496`)

- `\label{eq:yds}`, `\label{eq:kk}`:
  `isCoalgebra_perm_iff`, `isPermMul_dualMul_of_permCoalg`,
  `isCoalgebra_dualComul_of_finiteDim`, `isBialgebra_perm_iff`, `disprove_eq_kk_plus_sign`.
- `\label{pro:gio}`, `\label{thm:gp}`: `isPermMul_bicrossedMul_perm_iff`,
  `disprove_pro_gio_swap`, `IsNijenhuisMatchedPair`, `isNijenhuisOp_bicrossedMul_iff`,
  `isNijenhuisPermAlg_bicrossedMul_iff`.
- `\label{rmk:kj}`, `\label{thm:hu}`:
  `isInvariantBilin_swap_of_isSkewSymmBilin`, `IsNijenhuisFrobenius`,
  `IsSkewSymmNijenhuisFrobenius`, `IsBilinAdjoint`,
  `IsSkewSymmNijenhuisFrobenius.isNijenhuisRepEquiv_coadjoint`,
  `isNijenhuisFrobenius_of_isNijenhuisRepEquiv`, `IsNFManinTriple`,
  `IsNFManinTriple.isAdmissible_prodEnd`, `IsNFManinTriple.isAdmissible_left`,
  `IsNFManinTriple.isAdmissible_right`, `exists_isNFManinTriple_iff_isNijenhuisMatchedPair`.
- `\label{eq:gd}`,
  `\label{thm:pog}`: `IsNijenhuisCoalgOp`, `IsNijenhuisPermCoalg`,
  `isNijenhuisPermCoalg_iff_dualMul`, `IsCoAdmissible`, `isCoAdmissible_iff_isAdmissible_dual`,
  `IsNijenhuisPermBialgebra`, `exNgN`, `exNgS`, `exNgComul`, `isNijenhuisPermBialgebra_exNg_iff`,
  `disprove_ex_ng_unrestricted`, `ex_ng_bialgebra_witness`,
  `isBialgebra_iff_isMatchedPair_coadjoint`,
  `isNijenhuisPermBialgebra_iff_isNijenhuisMatchedPair`,
  `isNijenhuisPermBialgebra_iff_exists_isNFManinTriple`.

## Formalization Notes

1. `NijPermBialgs.tex:418`: middle term `+ \tau(\id \otimes L(x))\Delta(y)`
   fails on `(ℚ × ℚ, rightProjPermMul ℚ)` (`disprove_eq_kk_plus_sign`); sharp sign is `-`.
2. `NijPermBialgs.tex:436`: last term `y_2(y_1 r_\gg(x)) +
   \ell_\gg(\ell_\hh(y_1)(x))(y_2)` fails when `\hh` is noncommutative (`disprove_pro_gio_swap`);
   sharp term is `(y_1 r_\gg(x))y_2`.
3. `NijPermBialgs.tex:571-604`: claimed for arbitrary `k_1, k_2, k_3, k_4`,
   whereas `S`-admissibility holds iff `(k_1 - k_3) * k_4 = 0`
   (`isNijenhuisPermBialgebra_exNg_iff`, `disprove_ex_ng_unrestricted`).
-/

public section

namespace Papers.arxiv_2410_07496

open PermAlgebra
open scoped TensorProduct

/-! ### 1. Perm Coalgebras, Duality, and Perm Bialgebras -/

section CoalgebraAndBialgebra

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-- Characterization of a perm coalgebra `(g, Δ)` over a field `K`. -/
theorem isCoalgebra_perm_iff (Δ : g →ₗ[K] g ⊗[K] g) :
    IsCoalgebra Δ ↔
      ((TensorProduct.assoc K g g g).toLinearMap ∘ₗ Δ.rTensor g ∘ₗ Δ = Δ.lTensor g ∘ₗ Δ) ∧
        ((TensorProduct.comm K g g).toLinearMap.lTensor g ∘ₗ (Δ.lTensor g ∘ₗ Δ) =
          Δ.lTensor g ∘ₗ Δ) :=
  isCoalgebra_iff

/-- Dual of a perm coalgebra `(g, Δ)` is a perm algebra `(Module.Dual K g, dualMul Δ)`, with
multiplication pairing `dualMul Δ ξ η x = TensorProduct.dualDistrib K g g (ξ ⊗ₜ η) (Δ x)`. -/
theorem isPermMul_dualMul_of_permCoalg {Δ : g →ₗ[K] g ⊗[K] g} (h : IsCoalgebra Δ) :
    LinearMap.IsPermMul (dualMul Δ) ∧
      ∀ (ξ η : Module.Dual K g) (x : g),
        dualMul Δ ξ η x = TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η) (Δ x) :=
  ⟨isPermMul_dualMul_of_isCoalgebra h, fun ξ η x ↦ dualMul_apply Δ ξ η x⟩

/-- Over a finite-dimensional vector space `g`, the dual comultiplication `dualComul mul` of a
perm multiplication `mul` is a perm coalgebra with pairing
`TensorProduct.dualDistrib K g g (dualComul mul ξ) (x ⊗ₜ y) = ξ (mul x y)`. -/
theorem isCoalgebra_dualComul_of_finiteDim [FiniteDimensional K g] {mul : g →ₗ[K] g →ₗ[K] g}
    (h : LinearMap.IsPermMul mul) :
    IsCoalgebra (dualComul mul) ∧
      ∀ (ξ : Module.Dual K g) (x y : g),
        TensorProduct.dualDistrib K g g (dualComul mul ξ) (x ⊗ₜ[K] y) = ξ (mul x y) :=
  ⟨isCoalgebra_dualComul_iff.mpr h, fun ξ x y ↦ dualDistrib_dualComul mul ξ x y⟩

/-- Over a finite-dimensional vector space `g`, `dualComul mul` is a perm coalgebra iff `mul`
is a perm multiplication. -/
theorem isCoalgebra_dualComul_perm_iff [FiniteDimensional K g] {mul : g →ₗ[K] g →ₗ[K] g} :
    IsCoalgebra (dualComul mul) ↔ LinearMap.IsPermMul mul :=
  isCoalgebra_dualComul_iff

/-- Full equational characterization of a perm bialgebra `(g, mul, Δ)` over a field `K`,
with the corrected `-` sign on the middle term of the second compatibility family. -/
theorem isBialgebra_perm_iff (mul : g →ₗ[K] g →ₗ[K] g) (Δ : g →ₗ[K] g ⊗[K] g) :
    IsBialgebra mul Δ ↔
      LinearMap.IsPermMul mul ∧ IsCoalgebra Δ ∧
        (∀ x y : g,
          Δ (mul x y) - (TensorProduct.comm K g g).toLinearMap (Δ (mul x y)) =
            Δ (mul y x) - (TensorProduct.comm K g g).toLinearMap (Δ (mul y x))) ∧
        (∀ x y : g,
          Δ (mul x y) - (TensorProduct.comm K g g).toLinearMap (Δ (mul x y)) =
            (rightMul mul y).rTensor g (Δ x) -
              (TensorProduct.comm K g g).toLinearMap ((rightMul mul y).lTensor g (Δ x)) +
              (rightMul mul x).lTensor g (Δ y) -
              (TensorProduct.comm K g g).toLinearMap ((rightMul mul x).rTensor g (Δ y))) ∧
        (∀ x y : g,
          Δ (mul x y) = (leftMul mul x).rTensor g (Δ y) + (rightMul mul y).lTensor g (Δ x) -
            (leftMul mul y).lTensor g (Δ x)) ∧
        (∀ x y : g,
          Δ (mul x y) = (leftMul mul x).rTensor g (Δ y) -
            (TensorProduct.comm K g g).toLinearMap ((leftMul mul x).lTensor g (Δ y)) +
            (rightMul mul y).lTensor g (Δ x)) ∧
        (∀ x y : g,
          Δ (mul x y) = (rightMul mul y).rTensor g (Δ x) +
            (rightMul mul x).lTensor g (Δ y) - (leftMul mul x).lTensor g (Δ y) -
            (TensorProduct.comm K g g).toLinearMap ((rightMul mul x).rTensor g (Δ y)) +
            (TensorProduct.comm K g g).toLinearMap ((leftMul mul x).rTensor g (Δ y))) := by
  rw [isBialgebra_iff, isBialgebraCompat1_iff, isBialgebraCompat2_iff]
  have hEq (x y : g) :
      (rightMul mul y).rTensor g (Δ x) + (rightMul mul x - leftMul mul x).lTensor g (Δ y) -
          (TensorProduct.comm K g g).toLinearMap
            ((rightMul mul x - leftMul mul x).rTensor g (Δ y)) =
        (rightMul mul y).rTensor g (Δ x) + (rightMul mul x).lTensor g (Δ y) -
          (leftMul mul x).lTensor g (Δ y) -
          (TensorProduct.comm K g g).toLinearMap ((rightMul mul x).rTensor g (Δ y)) +
          (TensorProduct.comm K g g).toLinearMap ((leftMul mul x).rTensor g (Δ y)) := by
    simp only [LinearMap.lTensor_sub, LinearMap.rTensor_sub, LinearMap.sub_apply, map_sub]
    abel
  constructor
  · rintro ⟨hm, hc, ⟨h1a, h1b⟩, ⟨h2a, h2b, h2c⟩⟩
    exact ⟨hm, hc, h1a, h1b, h2a, h2b, fun x y ↦ (h2c x y).trans (hEq x y)⟩
  · rintro ⟨hm, hc, h1a, h1b, h2a, h2b, h2c⟩
    exact ⟨hm, hc, ⟨h1a, h1b⟩, ⟨h2a, h2b, fun x y ↦ (h2c x y).trans (hEq x y).symm⟩⟩

/-- Counterexample refuting the positive sign `+ τ ((id ⊗ L(x)) Δ(y))` in the second perm
bialgebra compatibility identity: on `(ℚ × ℚ, rightProjPermMul ℚ)` there exists a perm
bialgebra comultiplication `Δ` for which the positive-sign variant evaluates to `3 • (e₁ ⊗ e₁)`
rather than `e₁ ⊗ e₁` at `x = y = (1, 0)`. -/
theorem disprove_eq_kk_plus_sign :
    let m := rightProjPermMul ℚ
    ∃ Δ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ),
      IsBialgebra m Δ ∧
        Δ (m (1, 0) (1, 0)) ≠
          (leftMul m (1, 0)).rTensor (ℚ × ℚ) (Δ (1, 0)) +
            (TensorProduct.comm ℚ (ℚ × ℚ) (ℚ × ℚ)).toLinearMap
              ((leftMul m (1, 0)).lTensor (ℚ × ℚ) (Δ (1, 0))) +
            (rightMul m (1, 0)).lTensor (ℚ × ℚ) (Δ (1, 0)) := by
  intro m
  let r : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) := ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)
  let Δ := coboundaryComul m r
  have hSymm : IsSymmTensor r := by simp [isSymmTensor_iff, r]
  have hSol : IsPermYBESolution m r := by
    rw [isPermYBESolution_iff, permYBETensor_def]
    simp only [r, leg13Mul12_tmul, leg13Mul23_tmul, leg23Mul12_tmul, leg12Mul23_tmul, m,
      rightProjPermMul_apply, mul_one]
    abel
  have hBi : IsBialgebra m Δ :=
    hSol.isBialgebra_coboundaryComul (isPermMul_rightProjPermMul ℚ) hSymm
  have hΔ1 : Δ (1, 0) = r := by
    simp only [Δ, r, coboundaryComul_tmul, m, rightProjPermMul_apply, mul_one,
      add_sub_cancel_right]
  refine ⟨Δ, hBi, fun hEq ↦ ?_⟩
  have hPair := congrArg (TensorProduct.dualDistrib ℚ (ℚ × ℚ) (ℚ × ℚ)
    (LinearMap.fst ℚ ℚ ℚ ⊗ₜ[ℚ] LinearMap.fst ℚ ℚ ℚ)) hEq
  have hm1 : m (1, 0) (1, 0) = ((1, 0) : ℚ × ℚ) := by ext <;> simp [m]
  rw [hm1, hΔ1] at hPair
  simp only [r, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, leftMul_apply,
    rightMul_apply, hm1, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
    TensorProduct.dualDistrib_apply, LinearMap.fst_apply, mul_one] at hPair
  norm_num at hPair

end CoalgebraAndBialgebra

/-! ### 2. Matched Pairs of Nijenhuis Perm Algebras and Bicrossed Products -/

section MatchedPairs

/-- Counterexample refuting the swapped term `y₂ * (y₁ r_g(x))` in the last matched-pair
identity over any field `K`: for the matched pair from `rightProj_bialgebra_witness K` swapped
so the noncommutative algebra `K × K` sits in the second factor, `IsMatchedPair` holds while
the swapped identity fails at `x = LinearMap.snd K K K` and `y₁ = y₂ = (1, 0)`. -/
theorem disprove_pro_gio_swap (K : Type*) [Field K] :
    let mA := rightProjPermMul K
    let Δ := rightProjComul K
    let e := LinearEquiv.refl K (Module.Dual K (K × K))
    let mB := dualMulOn e Δ
    let lA := coadjointLeftOn e mA
    let rA := coadjointRightOn e mA
    let lB := evalCoadjointLeftOn e mB
    let rB := evalCoadjointRightOn e mB
    let x : Module.Dual K (K × K) := LinearMap.snd K K K
    let y₁ : K × K := (1, 0)
    let y₂ : K × K := (1, 0)
    IsMatchedPair mB mA lB rB lA rA ∧
      mA y₂ (rB x y₁) + lB (lA y₁ x) y₂ ≠ mA y₁ (rB x y₂) + rB (lA y₂ x) y₁ := by
  intro mA Δ e mB lA rA lB rB x y₁ y₂
  have hMP : IsMatchedPair mB mA lB rB lA rA :=
    (rightProj_bialgebra_witness K).2.2.2.symm
  have hmB (ξ : Module.Dual K (K × K)) : mB ξ x = (ξ (0, 1)) • LinearMap.fst K K K := by
    apply LinearMap.ext; intro z
    change e (mB ξ x) z = (ξ (0, 1) • LinearMap.fst K K K) z
    rw [apply_dualMulOn, rightProjComul_apply, map_smul, TensorProduct.dualDistrib_apply]
    simp only [e, LinearEquiv.refl_apply, x, LinearMap.snd_apply, mul_one,
      LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul]
    ring
  have hrBx : rB x y₁ = ((0, 1) : K × K) := by
    apply (Module.evalEquiv K (K × K)).injective
    apply LinearMap.ext; intro ξ
    change e ξ (rB x y₁) = e ξ (0, 1)
    rw [apply_evalCoadjointRightOn, hmB]
    simp [e, y₁]
  have hlAy : lA y₁ x = x := by
    apply LinearMap.ext; intro z
    change e (lA y₁ x) z = x z
    rw [apply_coadjointLeftOn]
    simp only [e, LinearEquiv.refl_apply, mA, rightProjPermMul_apply, y₁, x,
      LinearMap.snd_apply, mul_one, zero_mul, sub_zero]
  have hlBx : lB x y₁ = 0 := by
    apply (Module.evalEquiv K (K × K)).injective
    apply LinearMap.ext; intro ξ
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, map_zero, LinearMap.zero_apply]
    change e ξ (lB x y₁) = 0
    rw [apply_evalCoadjointLeftOn, apply_dualMulOn, apply_dualMulOn]
    simp only [Δ, rightProjComul_apply, map_smul, TensorProduct.dualDistrib_apply, e,
      LinearEquiv.refl_apply, mul_comm, sub_self]
  refine ⟨hMP, fun hEq ↦ ?_⟩
  have hrhs : y₂ = y₁ := rfl
  rw [hrhs, hlAy, hlBx, hrBx] at hEq
  have hsnd := congrArg Prod.snd hEq
  simp only [mA, y₁, rightProjPermMul_apply, mul_zero, Prod.snd_add, add_zero, zero_add] at hsnd
  exact zero_ne_one hsnd

variable {K g h : Type*} [Field K] [AddCommGroup g] [Module K g] [AddCommGroup h] [Module K h]

/-- Bridge characterizing when `bicrossedMul mulA mulB lA rA lB rB` is a perm multiplication
over a field `K`. -/
theorem isPermMul_bicrossedMul_perm_iff (mulA : g →ₗ[K] g →ₗ[K] g) (mulB : h →ₗ[K] h →ₗ[K] h)
    (lA rA : g →ₗ[K] Module.End K h) (lB rB : h →ₗ[K] Module.End K g) :
    LinearMap.IsPermMul (bicrossedMul mulA mulB lA rA lB rB) ↔
      IsMatchedPair mulA mulB lA rA lB rB :=
  isPermMul_bicrossedMul_iff mulA mulB lA rA lB rB

/-- A hexatuple `(mulA, mulB, NA, NB, lA, rA, lB, rB)` is a *matched pair of Nijenhuis perm
algebras* if `(mulA, NA)` and `(mulB, NB)` are Nijenhuis perm algebras, `(mulA, mulB, lA, rA,
lB, rB)` is a matched pair of perm algebras, and `(lA, rA, NB)` and `(lB, rB, NA)` are
Nijenhuis representations. -/
def IsNijenhuisMatchedPair (mulA : g →ₗ[K] g →ₗ[K] g) (mulB : h →ₗ[K] h →ₗ[K] h)
    (NA : g →ₗ[K] g) (NB : h →ₗ[K] h)
    (lA rA : g →ₗ[K] Module.End K h) (lB rB : h →ₗ[K] Module.End K g) : Prop :=
  IsNijenhuisPermAlg mulA NA ∧ IsNijenhuisPermAlg mulB NB ∧
    IsMatchedPair mulA mulB lA rA lB rB ∧
    IsNijenhuisRep mulA NA lA rA NB ∧ IsNijenhuisRep mulB NB lB rB NA

/-- Definitional unfolding of `IsNijenhuisMatchedPair`. -/
theorem isNijenhuisMatchedPair_def (mulA : g →ₗ[K] g →ₗ[K] g) (mulB : h →ₗ[K] h →ₗ[K] h)
    (NA : g →ₗ[K] g) (NB : h →ₗ[K] h)
    (lA rA : g →ₗ[K] Module.End K h) (lB rB : h →ₗ[K] Module.End K g) :
    IsNijenhuisMatchedPair mulA mulB NA NB lA rA lB rB =
      (IsNijenhuisPermAlg mulA NA ∧ IsNijenhuisPermAlg mulB NB ∧
        IsMatchedPair mulA mulB lA rA lB rB ∧
        IsNijenhuisRep mulA NA lA rA NB ∧ IsNijenhuisRep mulB NB lB rB NA) := by rfl

/-- Equivalence characterization of `IsNijenhuisMatchedPair`. -/
@[simp, grind =]
theorem isNijenhuisMatchedPair_iff {mulA : g →ₗ[K] g →ₗ[K] g} {mulB : h →ₗ[K] h →ₗ[K] h}
    {NA : g →ₗ[K] g} {NB : h →ₗ[K] h}
    {lA rA : g →ₗ[K] Module.End K h} {lB rB : h →ₗ[K] Module.End K g} :
    IsNijenhuisMatchedPair mulA mulB NA NB lA rA lB rB ↔
      IsNijenhuisPermAlg mulA NA ∧ IsNijenhuisPermAlg mulB NB ∧
        IsMatchedPair mulA mulB lA rA lB rB ∧
        IsNijenhuisRep mulA NA lA rA NB ∧ IsNijenhuisRep mulB NB lB rB NA := by rfl

section
variable {mulA : g →ₗ[K] g →ₗ[K] g} {mulB : h →ₗ[K] h →ₗ[K] h}
  {NA : g →ₗ[K] g} {NB : h →ₗ[K] h}
  {lA rA : g →ₗ[K] Module.End K h} {lB rB : h →ₗ[K] Module.End K g}

theorem IsNijenhuisMatchedPair.isNijenhuisPermAlg_left
    (hm : IsNijenhuisMatchedPair mulA mulB NA NB lA rA lB rB) : IsNijenhuisPermAlg mulA NA := hm.1
theorem IsNijenhuisMatchedPair.isNijenhuisPermAlg_right
    (hm : IsNijenhuisMatchedPair mulA mulB NA NB lA rA lB rB) : IsNijenhuisPermAlg mulB NB := hm.2.1
theorem IsNijenhuisMatchedPair.isMatchedPair
    (hm : IsNijenhuisMatchedPair mulA mulB NA NB lA rA lB rB) :
    IsMatchedPair mulA mulB lA rA lB rB := hm.2.2.1
theorem IsNijenhuisMatchedPair.isNijenhuisRep_left
    (hm : IsNijenhuisMatchedPair mulA mulB NA NB lA rA lB rB) :
    IsNijenhuisRep mulA NA lA rA NB := hm.2.2.2.1
theorem IsNijenhuisMatchedPair.isNijenhuisRep_right
    (hm : IsNijenhuisMatchedPair mulA mulB NA NB lA rA lB rB) :
    IsNijenhuisRep mulB NB lB rB NA := hm.2.2.2.2
theorem IsNijenhuisMatchedPair.symm
    (hm : IsNijenhuisMatchedPair mulA mulB NA NB lA rA lB rB) :
    IsNijenhuisMatchedPair mulB mulA NB NA lB rB lA rA :=
  ⟨hm.2.1, hm.1, hm.2.2.1.symm, hm.2.2.2.2, hm.2.2.2.1⟩

end

/-- Characterization of when `prodEnd NA NB` is a Nijenhuis operator for
`bicrossedMul mulA mulB lA rA lB rB`. -/
theorem isNijenhuisOp_bicrossedMul_iff (mulA : g →ₗ[K] g →ₗ[K] g) (mulB : h →ₗ[K] h →ₗ[K] h)
    (NA : g →ₗ[K] g) (NB : h →ₗ[K] h)
    (lA rA : g →ₗ[K] Module.End K h) (lB rB : h →ₗ[K] Module.End K g) :
    IsNijenhuisOp (bicrossedMul mulA mulB lA rA lB rB) (prodEnd NA NB) ↔
      IsNijenhuisOp mulA NA ∧ IsNijenhuisOp mulB NB ∧
        (∀ x : g, ∀ v : h, lA (NA x) (NB v) + NB (NB (lA x v)) =
          NB (lA (NA x) v) + NB (lA x (NB v))) ∧
        (∀ x : g, ∀ v : h, rA (NA x) (NB v) + NB (NB (rA x v)) =
          NB (rA (NA x) v) + NB (rA x (NB v))) ∧
        (∀ y : h, ∀ u : g, lB (NB y) (NA u) + NA (NA (lB y u)) =
          NA (lB (NB y) u) + NA (lB y (NA u))) ∧
        (∀ y : h, ∀ u : g, rB (NB y) (NA u) + NA (NA (rB y u)) =
          NA (rB (NB y) u) + NA (rB y (NA u))) := by
  simp only [isNijenhuisOp_iff]
  constructor
  · intro hN
    refine ⟨fun x₁ x₂ ↦ ?_, fun y₁ y₂ ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_, fun y u ↦ ?_,
        fun y u ↦ ?_⟩
    · simpa only [prodEnd_apply, bicrossedMul_apply, map_zero, LinearMap.zero_apply,
        add_zero, Prod.fst_add] using congrArg Prod.fst (hN (x₁, 0) (x₂, 0))
    · simpa only [prodEnd_apply, bicrossedMul_apply, map_zero, LinearMap.zero_apply,
        add_zero, Prod.snd_add] using congrArg Prod.snd (hN (0, y₁) (0, y₂))
    · simpa only [prodEnd_apply, bicrossedMul_apply, map_zero, LinearMap.zero_apply,
        zero_add, add_zero, Prod.snd_add] using congrArg Prod.snd (hN (x, 0) (0, v))
    · simpa only [prodEnd_apply, bicrossedMul_apply, map_zero, LinearMap.zero_apply,
        zero_add, Prod.snd_add, add_comm] using congrArg Prod.snd (hN (0, v) (x, 0))
    · simpa only [prodEnd_apply, bicrossedMul_apply, map_zero, LinearMap.zero_apply,
        zero_add, add_zero, Prod.fst_add] using congrArg Prod.fst (hN (0, y) (u, 0))
    · simpa only [prodEnd_apply, bicrossedMul_apply, map_zero, LinearMap.zero_apply,
        zero_add, Prod.fst_add, add_comm] using congrArg Prod.fst (hN (u, 0) (0, y))
  · rintro ⟨hNA, hNB, hlA, hrA, hlB, hrB⟩ p q
    ext
    · simp only [prodEnd_apply, bicrossedMul_apply, map_add, Prod.fst_add]
      have h123 := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hNA p.1 q.1) (hlB p.2 q.1)) (hrB q.2 p.1)
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr h123]; abel
    · simp only [prodEnd_apply, bicrossedMul_apply, map_add, Prod.snd_add]
      have h123 := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hNB p.2 q.2) (hlA p.1 q.2)) (hrA q.1 p.2)
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr h123]; abel

/-- **Bicrossed product characterization of Nijenhuis matched pairs**:
`(bicrossedMul mulA mulB lA rA lB rB, prodEnd NA NB)` is a Nijenhuis perm algebra iff
`(mulA, mulB, NA, NB, lA, rA, lB, rB)` is a matched pair of Nijenhuis perm algebras. -/
theorem isNijenhuisPermAlg_bicrossedMul_iff (mulA : g →ₗ[K] g →ₗ[K] g) (mulB : h →ₗ[K] h →ₗ[K] h)
    (NA : g →ₗ[K] g) (NB : h →ₗ[K] h)
    (lA rA : g →ₗ[K] Module.End K h) (lB rB : h →ₗ[K] Module.End K g) :
    IsNijenhuisPermAlg (bicrossedMul mulA mulB lA rA lB rB) (prodEnd NA NB) ↔
      IsNijenhuisMatchedPair mulA mulB NA NB lA rA lB rB := by
  rw [isNijenhuisPermAlg_iff, isPermMul_bicrossedMul_iff, isNijenhuisOp_bicrossedMul_iff,
    isNijenhuisMatchedPair_iff, isNijenhuisPermAlg_iff, isNijenhuisPermAlg_iff,
    isNijenhuisRep_iff, isNijenhuisRep_iff]
  constructor
  · rintro ⟨hMP, hNA, hNB, hlA, hrA, hlB, hrB⟩
    have ⟨hmA, hmB, hRepA, hRepB, _⟩ := isMatchedPair_iff.mp hMP
    exact ⟨⟨hmA, hNA⟩, ⟨hmB, hNB⟩, hMP, ⟨hRepA, hlA, hrA⟩, ⟨hRepB, hlB, hrB⟩⟩
  · rintro ⟨⟨_, hNA⟩, ⟨_, hNB⟩, hMP, ⟨_, hlA, hrA⟩, ⟨_, hlB, hrB⟩⟩
    exact ⟨hMP, hNA, hNB, hlA, hrA, hlB, hrB⟩

/-- Conditional formulation on an existing matched pair of Nijenhuis perm algebras. -/
theorem isNijenhuisPermAlg_bicrossedMul_iff_of_matchedPair
    {mulA : g →ₗ[K] g →ₗ[K] g} {mulB : h →ₗ[K] h →ₗ[K] h}
    {NA : g →ₗ[K] g} {NB : h →ₗ[K] h}
    {lA rA : g →ₗ[K] Module.End K h} {lB rB : h →ₗ[K] Module.End K g}
    (hNA : IsNijenhuisPermAlg mulA NA) (hNB : IsNijenhuisPermAlg mulB NB)
    (hMP : IsMatchedPair mulA mulB lA rA lB rB) :
    IsNijenhuisPermAlg (bicrossedMul mulA mulB lA rA lB rB) (prodEnd NA NB) ↔
      IsNijenhuisRep mulA NA lA rA NB ∧ IsNijenhuisRep mulB NB lB rB NA := by
  rw [isNijenhuisPermAlg_bicrossedMul_iff, isNijenhuisMatchedPair_iff]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hNA, hNB, hMP, h.1, h.2⟩⟩

end MatchedPairs

/-! ### 3. Nijenhuis Frobenius Perm Algebras and Manin Triples -/

section FrobeniusAndManinTriple

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-- Skew-symmetry plus invariance of `B` yields `B (mul x y) z = B x (mul z y)`. -/
theorem isInvariantBilin_swap_of_isSkewSymmBilin {mul : g →ₗ[K] g →ₗ[K] g}
    {B : g →ₗ[K] g →ₗ[K] K} (hInv : IsInvariantBilin mul B) (hSkew : IsSkewSymmBilin B)
    (x y z : g) : B (mul x y) z = B x (mul z y) :=
  hInv.apply_swap_eq_of_isSkewSymmBilin hSkew x y z

/-- A triple `(mul, N, B)` is a *Nijenhuis Frobenius (NF) perm algebra* if `(mul, N)` is a
Nijenhuis perm algebra and `(mul, B)` is a Frobenius perm algebra. -/
def IsNijenhuisFrobenius (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (B : g →ₗ[K] g →ₗ[K] K) : Prop :=
  IsNijenhuisPermAlg mul N ∧ IsFrobenius mul B

/-- Definitional unfolding of `IsNijenhuisFrobenius`. -/
theorem isNijenhuisFrobenius_def (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (B : g →ₗ[K] g →ₗ[K] K) :
    IsNijenhuisFrobenius mul N B = (IsNijenhuisPermAlg mul N ∧ IsFrobenius mul B) := by rfl

/-- Equivalence characterization of `IsNijenhuisFrobenius`. -/
@[simp, grind =]
theorem isNijenhuisFrobenius_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {B : g →ₗ[K] g →ₗ[K] K} :
    IsNijenhuisFrobenius mul N B ↔ IsNijenhuisPermAlg mul N ∧ IsFrobenius mul B := by rfl

section
variable {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g} {B : g →ₗ[K] g →ₗ[K] K}

theorem IsNijenhuisFrobenius.isNijenhuisPermAlg (h : IsNijenhuisFrobenius mul N B) :
    IsNijenhuisPermAlg mul N := h.1
theorem IsNijenhuisFrobenius.isFrobenius (h : IsNijenhuisFrobenius mul N B) :
    IsFrobenius mul B := h.2
theorem IsNijenhuisFrobenius.isPermMul (h : IsNijenhuisFrobenius mul N B) :
    LinearMap.IsPermMul mul := h.1.isPermMul
theorem IsNijenhuisFrobenius.isNijenhuisOp (h : IsNijenhuisFrobenius mul N B) :
    IsNijenhuisOp mul N := h.1.isNijenhuisOp
theorem IsNijenhuisFrobenius.nondegenerate (h : IsNijenhuisFrobenius mul N B) :
    B.Nondegenerate := h.2.nondegenerate
theorem IsNijenhuisFrobenius.isInvariantBilin (h : IsNijenhuisFrobenius mul N B) :
    IsInvariantBilin mul B := h.2.isInvariantBilin

end

/-- A triple `(mul, N, B)` is a *skew-symmetric Nijenhuis Frobenius (NF) perm algebra* if it is
an NF perm algebra and `B` is skew-symmetric. -/
def IsSkewSymmNijenhuisFrobenius (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (B : g →ₗ[K] g →ₗ[K] K) : Prop :=
  IsNijenhuisFrobenius mul N B ∧ IsSkewSymmBilin B

/-- Definitional unfolding of `IsSkewSymmNijenhuisFrobenius`. -/
theorem isSkewSymmNijenhuisFrobenius_def (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (B : g →ₗ[K] g →ₗ[K] K) :
    IsSkewSymmNijenhuisFrobenius mul N B =
      (IsNijenhuisFrobenius mul N B ∧ IsSkewSymmBilin B) := by rfl

/-- Equivalence characterization of `IsSkewSymmNijenhuisFrobenius`. -/
@[simp, grind =]
theorem isSkewSymmNijenhuisFrobenius_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {B : g →ₗ[K] g →ₗ[K] K} :
    IsSkewSymmNijenhuisFrobenius mul N B ↔
      IsNijenhuisFrobenius mul N B ∧ IsSkewSymmBilin B := by rfl

section
variable {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g} {B : g →ₗ[K] g →ₗ[K] K}

theorem IsSkewSymmNijenhuisFrobenius.isNijenhuisFrobenius
    (h : IsSkewSymmNijenhuisFrobenius mul N B) : IsNijenhuisFrobenius mul N B := h.1
theorem IsSkewSymmNijenhuisFrobenius.isSkewSymmBilin
    (h : IsSkewSymmNijenhuisFrobenius mul N B) : IsSkewSymmBilin B := h.2
theorem IsSkewSymmNijenhuisFrobenius.isSkewSymmFrobenius
    (h : IsSkewSymmNijenhuisFrobenius mul N B) : IsSkewSymmFrobenius mul B :=
  isSkewSymmFrobenius_iff.mpr ⟨h.1.2, h.2⟩

end

/-- An endomorphism `Nhat : g →ₗ[K] g` is the *adjoint* of `N` with respect to a bilinear form
`B` if `B (N x) y = B x (Nhat y)` for all `x, y : g`. -/
def IsBilinAdjoint (B : g →ₗ[K] g →ₗ[K] K) (N Nhat : g →ₗ[K] g) : Prop :=
  ∀ x y : g, B (N x) y = B x (Nhat y)

/-- Definitional unfolding of `IsBilinAdjoint`. -/
theorem isBilinAdjoint_def (B : g →ₗ[K] g →ₗ[K] K) (N Nhat : g →ₗ[K] g) :
    IsBilinAdjoint B N Nhat = (∀ x y : g, B (N x) y = B x (Nhat y)) := by rfl

/-- Equivalence characterization of `IsBilinAdjoint`. -/
@[simp, grind =]
theorem isBilinAdjoint_iff {B : g →ₗ[K] g →ₗ[K] K} {N Nhat : g →ₗ[K] g} :
    IsBilinAdjoint B N Nhat ↔ ∀ x y : g, B (N x) y = B x (Nhat y) := by rfl

/-- Uniqueness of the bilinear adjoint with respect to a nondegenerate bilinear form `B`. -/
theorem IsBilinAdjoint.eq_of_separatingRight {B : g →ₗ[K] g →ₗ[K] K}
    (hSepR : B.SeparatingRight) {N M₁ M₂ : g →ₗ[K] g}
    (h₁ : IsBilinAdjoint B N M₁) (h₂ : IsBilinAdjoint B N M₂) : M₁ = M₂ := by
  ext y
  refine sub_eq_zero.mp (hSepR (M₁ y - M₂ y) fun x ↦ ?_)
  rw [map_sub, ← h₁ x y, ← h₂ x y, sub_self]

/-- **Skew-symmetric NF admissibility**: for any skew-symmetric NF perm algebra `(mul, N, B)`
with `B`-adjoint `Nhat`, `Nhat` is admissible to `(mul, N)` (without finiteness hypotheses). -/
theorem IsSkewSymmNijenhuisFrobenius.isAdmissible_of_isBilinAdjoint
    {mul : g →ₗ[K] g →ₗ[K] g} {N Nhat : g →ₗ[K] g} {B : g →ₗ[K] g →ₗ[K] K}
    (hNF : IsSkewSymmNijenhuisFrobenius mul N B) (hAdj : IsBilinAdjoint B N Nhat) :
    IsAdmissible mul N Nhat := by
  have hInv := isInvariantBilin_iff.mp hNF.isNijenhuisFrobenius.isInvariantBilin
  have hSkew := hNF.isSkewSymmBilin
  have hSwap := hNF.isNijenhuisFrobenius.isInvariantBilin.apply_swap_eq_of_isSkewSymmBilin hSkew
  have hSepR := hNF.isNijenhuisFrobenius.nondegenerate.2
  have hN := isNijenhuisOp_iff.mp hNF.isNijenhuisFrobenius.isNijenhuisOp
  have hAdj2 (u v : g) : B (N (N u)) v = B u (Nhat (Nhat v)) := by rw [hAdj, hAdj]
  have hSh (x y : g) :
      Nhat (mul x (N y)) + mul (Nhat (Nhat x)) y - mul (Nhat x) (N y) -
        Nhat (mul (Nhat x) y) = 0 := hSepR _ fun z ↦ by
    have h0 : B (mul (N z) (N y) + N (N (mul z y)) - N (mul (N z) y) - N (mul z (N y))) x = 0 := by
      rw [← sub_add_eq_sub_sub, sub_eq_zero.mpr (hN z y), map_zero, LinearMap.zero_apply]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h0
    have ht1 : B (mul (N z) (N y)) x = B z (Nhat (mul x (N y))) := by rw [hSwap, hAdj]
    have ht2 : B (N (N (mul z y))) x = B z (mul (Nhat (Nhat x)) y) := by rw [hAdj2, hSwap]
    have ht3 : B (N (mul (N z) y)) x = B z (Nhat (mul (Nhat x) y)) := by rw [hAdj, hSwap, hAdj]
    have ht4 : B (N (mul z (N y))) x = B z (mul (Nhat x) (N y)) := by rw [hAdj, hSwap]
    simp only [map_add, map_sub]
    rw [← ht1, ← ht2, ← ht3, ← ht4, ← h0]; abel
  have hSfh (x y : g) :
      Nhat (mul (N x) y) + mul x (Nhat (Nhat y)) - mul (N x) (Nhat y) -
        Nhat (mul x (Nhat y)) = 0 := hSepR _ fun z ↦ by
    have h0 : B (mul (N x) (N z) + N (N (mul x z)) - N (mul (N x) z) - N (mul x (N z))) y = 0 := by
      rw [← sub_add_eq_sub_sub, sub_eq_zero.mpr (hN x z), map_zero, LinearMap.zero_apply]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h0
    have ht1 : B (mul (N x) (N z)) y = B z (Nhat (mul y (N x)) - Nhat (mul (N x) y)) := by
      rw [hInv, hAdj, hAdj, ← map_sub]
    have ht2 : B (N (N (mul x z))) y = B z (mul (Nhat (Nhat y)) x - mul x (Nhat (Nhat y))) := by
      rw [hAdj2, hInv, ← map_sub]
    have ht3 : B (N (mul (N x) z)) y = B z (mul (Nhat y) (N x) - mul (N x) (Nhat y)) := by
      rw [hAdj, hInv, ← map_sub]
    have ht4 : B (N (mul x (N z))) y = B z (Nhat (mul (Nhat y) x) - Nhat (mul x (Nhat y))) := by
      rw [hAdj, hInv, hAdj, hAdj, ← map_sub]
    have hSh0 : B z (Nhat (mul y (N x)) + mul (Nhat (Nhat y)) x - mul (Nhat y) (N x) -
        Nhat (mul (Nhat y) x)) = 0 := by rw [hSh y x, map_zero]
    have hComb :
        B z (Nhat (mul (N x) y) + mul x (Nhat (Nhat y)) - mul (N x) (Nhat y) -
            Nhat (mul x (Nhat y))) =
          B z (Nhat (mul y (N x)) + mul (Nhat (Nhat y)) x - mul (Nhat y) (N x) -
              Nhat (mul (Nhat y) x)) -
            (B (mul (N x) (N z)) y + B (N (N (mul x z))) y - B (N (mul (N x) z)) y -
              B (N (mul x (N z))) y) := by
      rw [ht1, ht2, ht3, ht4]
      simp only [map_add, map_sub]
      abel
    rw [hComb, hSh0, h0, sub_zero]
  exact isAdmissible_iff.mpr ⟨hSfh, hSh⟩

/-- Forward direction of the adjoint/coadjoint representation equivalence on a skew-symmetric
NF perm algebra `(mul, N, B)` along a linear equivalence `e : g ≃ₗ[K] Module.Dual K g`
representing `B`. -/
theorem IsSkewSymmNijenhuisFrobenius.isNijenhuisRepEquiv_coadjoint
    {mul : g →ₗ[K] g →ₗ[K] g} {N Nhat : g →ₗ[K] g} {B : g →ₗ[K] g →ₗ[K] K}
    (hNF : IsSkewSymmNijenhuisFrobenius mul N B) (hAdj : IsBilinAdjoint B N Nhat)
    (e : g ≃ₗ[K] Module.Dual K g) (he : ∀ x y : g, e x y = B x y) :
    IsNijenhuisRepEquiv (leftMul mul) (rightMul mul) N
      (dualAction (rightMul mul - leftMul mul)) (dualAction (rightMul mul))
      Nhat.dualMap e := by
  rw [isNijenhuisRepEquiv_iff]
  refine ⟨?_, fun u ↦ LinearMap.ext fun v ↦ ?_⟩
  · have hEq := hNF.isSkewSymmFrobenius.isRepEquiv_adjoint_coadjoint e he
    rw [← dualAction_sub] at hEq
    exact hEq
  · simp only [LinearMap.dualMap_apply, he]
    exact hAdj u v

/-- Forward direction (representation part): `(dualAction (rightMul mul - leftMul mul),
dualAction (rightMul mul), Nhat.dualMap)` is a Nijenhuis representation of `(mul, N)`. -/
theorem IsSkewSymmNijenhuisFrobenius.isNijenhuisRep_coadjoint
    {mul : g →ₗ[K] g →ₗ[K] g} {N Nhat : g →ₗ[K] g} {B : g →ₗ[K] g →ₗ[K] K}
    (hNF : IsSkewSymmNijenhuisFrobenius mul N B) (hAdj : IsBilinAdjoint B N Nhat) :
    IsNijenhuisRep mul N (dualAction (rightMul mul - leftMul mul))
      (dualAction (rightMul mul)) Nhat.dualMap :=
  (isNijenhuisRep_coadjoint_iff hNF.isNijenhuisFrobenius.isNijenhuisPermAlg Nhat).mp
    (hNF.isAdmissible_of_isBilinAdjoint hAdj)

/-- Forward direction (admissibility part): `Nhat` is admissible to `(mul, N)`. -/
theorem IsSkewSymmNijenhuisFrobenius.isAdmissible_coadjoint
    {mul : g →ₗ[K] g →ₗ[K] g} {N Nhat : g →ₗ[K] g} {B : g →ₗ[K] g →ₗ[K] K}
    (hNF : IsSkewSymmNijenhuisFrobenius mul N B) (hAdj : IsBilinAdjoint B N Nhat) :
    IsAdmissible mul N Nhat :=
  hNF.isAdmissible_of_isBilinAdjoint hAdj

/-- Over a finite-dimensional vector space `g`, a skew-symmetric NF perm algebra `(mul, N, B)`
automatically yields an equivalence `e : g ≃ₗ[K] Module.Dual K g` representing `B` and
intertwining the adjoint and coadjoint Nijenhuis representations. -/
theorem IsSkewSymmNijenhuisFrobenius.exists_isNijenhuisRepEquiv_coadjoint
    [FiniteDimensional K g] {mul : g →ₗ[K] g →ₗ[K] g} {N Nhat : g →ₗ[K] g}
    {B : g →ₗ[K] g →ₗ[K] K} (hNF : IsSkewSymmNijenhuisFrobenius mul N B)
    (hAdj : IsBilinAdjoint B N Nhat) :
    ∃ e : g ≃ₗ[K] Module.Dual K g,
      (∀ x y : g, e x y = B x y) ∧
        IsNijenhuisRepEquiv (leftMul mul) (rightMul mul) N
          (dualAction (rightMul mul - leftMul mul)) (dualAction (rightMul mul))
          Nhat.dualMap e := by
  have hInj : Function.Injective B := fun x y hxy ↦
    sub_eq_zero.mp (hNF.isNijenhuisFrobenius.nondegenerate.1 (x - y) fun z ↦ by
      rw [map_sub, LinearMap.sub_apply, DFunLike.congr_fun hxy z, sub_self])
  let e : g ≃ₗ[K] Module.Dual K g :=
    B.linearEquivOfInjective hInj (Subspace.dual_finrank_eq (K := K) (V := g)).symm
  have he : ∀ x y : g, e x y = B x y := fun _ _ ↦ rfl
  exact ⟨e, he, hNF.isNijenhuisRepEquiv_coadjoint hAdj e he⟩

/-- Explicit bilinear-form construction for the converse of the NF representation equivalence:
an equivalence `e` between the adjoint Nijenhuis representation and the coadjoint Nijenhuis
representation with `S.dualMap` equips `(mul, N)` with the NF structure `e.toLinearMap`
for which `S` is the bilinear adjoint (valid over any field `K` and arbitrary dimension). -/
theorem isNijenhuisFrobenius_of_isNijenhuisRepEquiv {mul : g →ₗ[K] g →ₗ[K] g} {N S : g →ₗ[K] g}
    (hNP : IsNijenhuisPermAlg mul N) {e : g ≃ₗ[K] Module.Dual K g}
    (hEq : IsNijenhuisRepEquiv (leftMul mul) (rightMul mul) N
      (dualAction (rightMul mul - leftMul mul)) (dualAction (rightMul mul)) S.dualMap e) :
    IsNijenhuisFrobenius mul N e.toLinearMap ∧ IsBilinAdjoint e.toLinearMap N S := by
  have hSepL : e.toLinearMap.SeparatingLeft := fun x hx ↦
    e.injective (LinearMap.ext fun y ↦ by
      simpa only [LinearEquiv.coe_coe, map_zero, LinearMap.zero_apply] using hx y)
  have hSepR : e.toLinearMap.SeparatingRight := fun y hy ↦
    (Module.Free.chooseBasis K g).eval_injective <| LinearMap.ext fun ξ ↦ by
      obtain ⟨x, rfl⟩ := e.surjective ξ
      simpa only [Module.Dual.eval_apply, LinearEquiv.coe_coe, map_zero,
        LinearMap.zero_apply] using hy x
  have hInv : IsInvariantBilin mul e.toLinearMap := isInvariantBilin_iff.mpr fun x y z ↦ by
    have hL := LinearMap.congr_fun (hEq.map_l x y) z
    simpa only [LinearEquiv.coe_coe, leftMul_apply, dualAction_apply, LinearMap.sub_apply,
      rightMul_apply, map_sub] using hL
  have hAdj : IsBilinAdjoint e.toLinearMap N S := fun x y ↦ by
    have hA := LinearMap.congr_fun (hEq.map_alpha x) y
    simpa only [LinearEquiv.coe_coe, LinearMap.dualMap_apply] using hA
  exact ⟨isNijenhuisFrobenius_iff.mpr
    ⟨hNP, isFrobenius_iff.mpr ⟨hNP.isPermMul, ⟨hSepL, hSepR⟩, hInv⟩⟩, hAdj⟩

/-- Existential converse of the NF representation equivalence without finiteness assumptions:
if the adjoint Nijenhuis representation is equivalent to the coadjoint representation with
`S.dualMap`, then there exists a nondegenerate invariant bilinear form `B` making `(mul, N, B)`
an NF perm algebra with adjoint `S`. -/
theorem exists_isNijenhuisFrobenius_of_isNijenhuisRepEquiv {mul : g →ₗ[K] g →ₗ[K] g}
    {N S : g →ₗ[K] g} (hNP : IsNijenhuisPermAlg mul N) {e : g ≃ₗ[K] Module.Dual K g}
    (hEq : IsNijenhuisRepEquiv (leftMul mul) (rightMul mul) N
      (dualAction (rightMul mul - leftMul mul)) (dualAction (rightMul mul)) S.dualMap e) :
    ∃ B : g →ₗ[K] g →ₗ[K] K, IsNijenhuisFrobenius mul N B ∧ IsBilinAdjoint B N S :=
  ⟨e.toLinearMap, isNijenhuisFrobenius_of_isNijenhuisRepEquiv hNP hEq⟩

theorem dualMulOn_refl (Δ : g →ₗ[K] g ⊗[K] g) :
    dualMulOn (LinearEquiv.refl K (Module.Dual K g)) Δ = dualMul Δ := by
  ext ξ η x
  change LinearEquiv.refl K (Module.Dual K g)
    (dualMulOn (LinearEquiv.refl K (Module.Dual K g)) Δ ξ η) x = dualMul Δ ξ η x
  rw [apply_dualMulOn, dualMul_apply, LinearEquiv.refl_apply, LinearEquiv.refl_apply]

theorem coadjointLeftOn_refl (mul : g →ₗ[K] g →ₗ[K] g) :
    coadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mul =
      dualAction (rightMul mul - leftMul mul) := by
  ext x ξ y
  change LinearEquiv.refl K (Module.Dual K g)
    (coadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mul x ξ) y =
    dualAction (rightMul mul - leftMul mul) x ξ y
  rw [apply_coadjointLeftOn]
  simp only [LinearEquiv.refl_apply, dualAction_apply, LinearMap.sub_apply, map_sub,
    rightMul_apply, leftMul_apply]

theorem coadjointRightOn_refl (mul : g →ₗ[K] g →ₗ[K] g) :
    coadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mul =
      dualAction (rightMul mul) := by
  ext x ξ y
  change LinearEquiv.refl K (Module.Dual K g)
    (coadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mul x ξ) y =
    dualAction (rightMul mul) x ξ y
  rw [apply_coadjointRightOn]
  simp only [LinearEquiv.refl_apply, dualAction_apply, rightMul_apply]

/-- Bridge relating standard Manin triples on `g × Module.Dual K g` to matched pairs with the
coadjoint actions. -/
theorem isManinTriple_coadjoint_iff [FiniteDimensional K g] (mulA : g →ₗ[K] g →ₗ[K] g)
    (mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g) :
    (∃ mulD, IsManinTriple mulA mulB (LinearEquiv.refl K (Module.Dual K g)) mulD) ↔
      IsMatchedPair mulA mulB
        (coadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mulA)
        (coadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mulA)
        (evalCoadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mulB)
        (evalCoadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mulB) :=
  exists_isManinTriple_iff_isMatchedPair mulA mulB (LinearEquiv.refl K (Module.Dual K g))

/-- A *Manin triple of an NF perm algebra* associated to `(g, mulA, NA)` and
`(Module.Dual K g, mulB, S.dualMap)` consists of a standard Manin triple `mulD` on
`g × Module.Dual K g` together with an NF perm algebra structure on `(mulD, prodEnd NA
S.dualMap)` for the standard skew-symmetric Manin pairing. -/
def IsNFManinTriple (mulA : g →ₗ[K] g →ₗ[K] g)
    (mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g)
    (NA S : g →ₗ[K] g)
    (mulD : (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g)) :
    Prop :=
  IsManinTriple mulA mulB (LinearEquiv.refl K (Module.Dual K g)) mulD ∧
    IsNijenhuisFrobenius mulD (prodEnd NA S.dualMap)
      (bicrossedManinPairing (LinearEquiv.refl K (Module.Dual K g)))

/-- Definitional unfolding of `IsNFManinTriple`. -/
theorem isNFManinTriple_def (mulA : g →ₗ[K] g →ₗ[K] g)
    (mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g)
    (NA S : g →ₗ[K] g)
    (mulD : (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g)) :
    IsNFManinTriple mulA mulB NA S mulD =
      (IsManinTriple mulA mulB (LinearEquiv.refl K (Module.Dual K g)) mulD ∧
        IsNijenhuisFrobenius mulD (prodEnd NA S.dualMap)
          (bicrossedManinPairing (LinearEquiv.refl K (Module.Dual K g)))) := by rfl

/-- Equivalence characterization of `IsNFManinTriple`. -/
@[simp, grind =]
theorem isNFManinTriple_iff {mulA : g →ₗ[K] g →ₗ[K] g}
    {mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g}
    {NA S : g →ₗ[K] g}
    {mulD : (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g)} :
    IsNFManinTriple mulA mulB NA S mulD ↔
      IsManinTriple mulA mulB (LinearEquiv.refl K (Module.Dual K g)) mulD ∧
        IsNijenhuisFrobenius mulD (prodEnd NA S.dualMap)
          (bicrossedManinPairing (LinearEquiv.refl K (Module.Dual K g))) := by rfl

section
variable {mulA : g →ₗ[K] g →ₗ[K] g}
  {mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g}
  {NA S : g →ₗ[K] g}
  {mulD : (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g)}

theorem IsNFManinTriple.isManinTriple (h : IsNFManinTriple mulA mulB NA S mulD) :
    IsManinTriple mulA mulB (LinearEquiv.refl K (Module.Dual K g)) mulD := h.1
theorem IsNFManinTriple.isNijenhuisFrobenius (h : IsNFManinTriple mulA mulB NA S mulD) :
    IsNijenhuisFrobenius mulD (prodEnd NA S.dualMap)
      (bicrossedManinPairing (LinearEquiv.refl K (Module.Dual K g))) := h.2
theorem IsNFManinTriple.isSkewSymmNijenhuisFrobenius
    (h : IsNFManinTriple mulA mulB NA S mulD) :
    IsSkewSymmNijenhuisFrobenius mulD (prodEnd NA S.dualMap)
      (bicrossedManinPairing (LinearEquiv.refl K (Module.Dual K g))) :=
  ⟨h.2, bicrossedManinPairing_isSkewSymmBilin (LinearEquiv.refl K (Module.Dual K g))⟩

/-- Restricting an NF Manin triple to the first summand `g` recovers a Nijenhuis perm
algebra `(mulA, NA)`. -/
theorem IsNFManinTriple.isNijenhuisPermAlg_left (h : IsNFManinTriple mulA mulB NA S mulD) :
    IsNijenhuisPermAlg mulA NA := by
  have hRes := (isManinTriple_iff.mp h.1).1
  have hm := h.2.isPermMul
  have hN := isNijenhuisOp_iff.mp h.2.isNijenhuisOp
  refine isNijenhuisPermAlg_iff.mpr
    ⟨LinearMap.isPermMul_iff.mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
      isNijenhuisOp_iff.mpr fun x y ↦ ?_⟩
  · simpa only [hRes] using congrArg Prod.fst (hm.mul_assoc (x, 0) (y, 0) (z, 0))
  · simpa only [hRes] using congrArg Prod.fst (hm.mul_right_comm (x, 0) (y, 0) (z, 0))
  · simpa only [prodEnd_apply, map_zero, hRes, Prod.fst_add] using
      congrArg Prod.fst (hN (x, 0) (y, 0))

/-- Restricting an NF Manin triple to the second summand `Module.Dual K g` recovers a Nijenhuis
perm algebra `(mulB, S.dualMap)`. -/
theorem IsNFManinTriple.isNijenhuisPermAlg_right (h : IsNFManinTriple mulA mulB NA S mulD) :
    IsNijenhuisPermAlg mulB S.dualMap := by
  have hRes := (isManinTriple_iff.mp h.1).2.1
  have hm := h.2.isPermMul
  have hN := isNijenhuisOp_iff.mp h.2.isNijenhuisOp
  refine isNijenhuisPermAlg_iff.mpr
    ⟨LinearMap.isPermMul_iff.mpr ⟨fun ξ η ζ ↦ ?_, fun ξ η ζ ↦ ?_⟩,
      isNijenhuisOp_iff.mpr fun ξ η ↦ ?_⟩
  · simpa only [hRes] using congrArg Prod.snd (hm.mul_assoc (0, ξ) (0, η) (0, ζ))
  · simpa only [hRes] using congrArg Prod.snd (hm.mul_right_comm (0, ξ) (0, η) (0, ζ))
  · simpa only [prodEnd_apply, map_zero, hRes, Prod.snd_add] using
      congrArg Prod.snd (hN (0, ξ) (0, η))

end

/-- The adjoint of `prodEnd NA S.dualMap` with respect to the standard skew-symmetric Manin
pairing is `prodEnd S NA.dualMap`. -/
theorem isBilinAdjoint_bicrossedManinPairing (NA S : g →ₗ[K] g) :
    IsBilinAdjoint (bicrossedManinPairing (LinearEquiv.refl K (Module.Dual K g)))
      (prodEnd NA S.dualMap) (prodEnd S NA.dualMap) := fun p q ↦ by
  simp only [bicrossedManinPairing_apply, prodEnd_apply, LinearEquiv.refl_apply,
    LinearMap.dualMap_apply]

/-- Uniqueness of the adjoint of `prodEnd NA S.dualMap` in an NF Manin triple. -/
theorem IsNFManinTriple.isBilinAdjoint_unique {mulA : g →ₗ[K] g →ₗ[K] g}
    {mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g}
    {NA S : g →ₗ[K] g}
    {mulD : (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g)}
    (h : IsNFManinTriple mulA mulB NA S mulD)
    {M : (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g)}
    (hM : IsBilinAdjoint (bicrossedManinPairing (LinearEquiv.refl K (Module.Dual K g)))
      (prodEnd NA S.dualMap) M) :
    M = prodEnd S NA.dualMap :=
  hM.eq_of_separatingRight h.2.nondegenerate.2 (isBilinAdjoint_bicrossedManinPairing NA S)

/-- In any NF Manin triple, `prodEnd S NA.dualMap` is admissible to `(mulD, prodEnd NA
S.dualMap)`. -/
theorem IsNFManinTriple.isAdmissible_prodEnd {mulA : g →ₗ[K] g →ₗ[K] g}
    {mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g}
    {NA S : g →ₗ[K] g}
    {mulD : (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g)}
    (h : IsNFManinTriple mulA mulB NA S mulD) :
    IsAdmissible mulD (prodEnd NA S.dualMap) (prodEnd S NA.dualMap) :=
  h.isSkewSymmNijenhuisFrobenius.isAdmissible_of_isBilinAdjoint
    (isBilinAdjoint_bicrossedManinPairing NA S)

/-- In any NF Manin triple, `S` is admissible to `(mulA, NA)`. -/
theorem IsNFManinTriple.isAdmissible_left {mulA : g →ₗ[K] g →ₗ[K] g}
    {mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g}
    {NA S : g →ₗ[K] g}
    {mulD : (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g)}
    (h : IsNFManinTriple mulA mulB NA S mulD) :
    IsAdmissible mulA NA S := by
  have hRes := (isManinTriple_iff.mp h.1).1
  have ⟨h1, h2⟩ := isAdmissible_iff.mp h.isAdmissible_prodEnd
  refine isAdmissible_iff.mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [prodEnd_apply, map_zero, hRes, Prod.fst_sub, Prod.fst_add, Prod.fst_zero] using
      congrArg Prod.fst (h1 (x, 0) (y, 0))
  · simpa only [prodEnd_apply, map_zero, hRes, Prod.fst_sub, Prod.fst_add, Prod.fst_zero] using
      congrArg Prod.fst (h2 (x, 0) (y, 0))

/-- In any NF Manin triple, `NA.dualMap` is admissible to `(mulB, S.dualMap)`. -/
theorem IsNFManinTriple.isAdmissible_right {mulA : g →ₗ[K] g →ₗ[K] g}
    {mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g}
    {NA S : g →ₗ[K] g}
    {mulD : (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g) →ₗ[K] (g × Module.Dual K g)}
    (h : IsNFManinTriple mulA mulB NA S mulD) :
    IsAdmissible mulB S.dualMap NA.dualMap := by
  have hRes := (isManinTriple_iff.mp h.1).2.1
  have ⟨h1, h2⟩ := isAdmissible_iff.mp h.isAdmissible_prodEnd
  refine isAdmissible_iff.mpr ⟨fun ξ η ↦ ?_, fun ξ η ↦ ?_⟩
  · simpa only [prodEnd_apply, map_zero, hRes, Prod.snd_sub, Prod.snd_add, Prod.snd_zero] using
      congrArg Prod.snd (h1 (0, ξ) (0, η))
  · simpa only [prodEnd_apply, map_zero, hRes, Prod.snd_sub, Prod.snd_add, Prod.snd_zero] using
      congrArg Prod.snd (h2 (0, ξ) (0, η))

/-- **NF Manin triple ↔ Nijenhuis matched pair**: over a finite-dimensional space `g`, there
exists an NF Manin triple associated to `(mulA, NA)` and `(mulB, S.dualMap)` iff they form a
matched pair of Nijenhuis perm algebras under the coadjoint actions. -/
theorem exists_isNFManinTriple_iff_isNijenhuisMatchedPair [FiniteDimensional K g]
    (mulA : g →ₗ[K] g →ₗ[K] g)
    (mulB : Module.Dual K g →ₗ[K] Module.Dual K g →ₗ[K] Module.Dual K g)
    (NA S : g →ₗ[K] g) :
    (∃ mulD, IsNFManinTriple mulA mulB NA S mulD) ↔
      IsNijenhuisMatchedPair mulA mulB NA S.dualMap
        (coadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mulA)
        (coadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mulA)
        (evalCoadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mulB)
        (evalCoadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mulB) := by
  let e := LinearEquiv.refl K (Module.Dual K g)
  constructor
  · rintro ⟨mulD, hMT, hNF⟩
    have hEq := hMT.eq_bicrossedMul
    have hNP := hNF.isNijenhuisPermAlg
    rw [hEq] at hNP
    exact (isNijenhuisPermAlg_bicrossedMul_iff mulA mulB NA S.dualMap
      (coadjointLeftOn e mulA) (coadjointRightOn e mulA)
      (evalCoadjointLeftOn e mulB) (evalCoadjointRightOn e mulB)).mp hNP
  · intro hNMP
    refine ⟨bicrossedMul mulA mulB (coadjointLeftOn e mulA) (coadjointRightOn e mulA)
      (evalCoadjointLeftOn e mulB) (evalCoadjointRightOn e mulB),
      isNFManinTriple_iff.mpr ⟨(isManinTriple_bicrossedMul_iff mulA mulB e).mpr hNMP.isMatchedPair,
        isNijenhuisFrobenius_iff.mpr ⟨(isNijenhuisPermAlg_bicrossedMul_iff mulA mulB NA S.dualMap
          (coadjointLeftOn e mulA) (coadjointRightOn e mulA)
          (evalCoadjointLeftOn e mulB) (evalCoadjointRightOn e mulB)).mpr hNMP,
          isFrobenius_iff.mpr ⟨(isPermMul_bicrossedMul_iff _ _ _ _ _ _).mpr hNMP.isMatchedPair,
            bicrossedManinPairing_nondegenerate e,
            bicrossedManinPairing_coadjoint_isInvariantBilin e mulA mulB⟩⟩⟩⟩

end FrobeniusAndManinTriple

/-! ### 4. Nijenhuis Perm Coalgebras, Bialgebras, and Equivalences -/

section NijenhuisCoalgebraAndBialgebra

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-- A linear map `S : g →ₗ[K] g` is a *Nijenhuis coalgebra operator* for `Δ : g →ₗ[K] g ⊗[K] g`
if `(S ⊗ S) ∘ Δ + Δ ∘ S² = (S ⊗ id) ∘ Δ ∘ S + (id ⊗ S) ∘ Δ ∘ S`. -/
def IsNijenhuisCoalgOp (Δ : g →ₗ[K] g ⊗[K] g) (S : g →ₗ[K] g) : Prop :=
  (TensorProduct.map S S) ∘ₗ Δ + Δ ∘ₗ (S ∘ₗ S) =
    (S.rTensor g) ∘ₗ Δ ∘ₗ S + (S.lTensor g) ∘ₗ Δ ∘ₗ S

/-- Definitional unfolding of `IsNijenhuisCoalgOp`. -/
theorem isNijenhuisCoalgOp_def (Δ : g →ₗ[K] g ⊗[K] g) (S : g →ₗ[K] g) :
    IsNijenhuisCoalgOp Δ S =
      ((TensorProduct.map S S) ∘ₗ Δ + Δ ∘ₗ (S ∘ₗ S) =
        (S.rTensor g) ∘ₗ Δ ∘ₗ S + (S.lTensor g) ∘ₗ Δ ∘ₗ S) := by rfl

/-- Equivalence characterization of `IsNijenhuisCoalgOp`. -/
@[simp, grind =]
theorem isNijenhuisCoalgOp_iff {Δ : g →ₗ[K] g ⊗[K] g} {S : g →ₗ[K] g} :
    IsNijenhuisCoalgOp Δ S ↔
      (TensorProduct.map S S) ∘ₗ Δ + Δ ∘ₗ (S ∘ₗ S) =
        (S.rTensor g) ∘ₗ Δ ∘ₗ S + (S.lTensor g) ∘ₗ Δ ∘ₗ S := by rfl

theorem isNijenhuisCoalgOp_zero (Δ : g →ₗ[K] g ⊗[K] g) :
    IsNijenhuisCoalgOp Δ (0 : g →ₗ[K] g) := by
  rw [isNijenhuisCoalgOp_iff]; ext x; simp

theorem isNijenhuisCoalgOp_id (Δ : g →ₗ[K] g ⊗[K] g) :
    IsNijenhuisCoalgOp Δ (LinearMap.id : g →ₗ[K] g) := by
  rw [isNijenhuisCoalgOp_iff]; ext x; simp

/-- A pair `(Δ, S)` is a *Nijenhuis perm coalgebra* if `Δ` is a perm coalgebra comultiplication
and `S` is a Nijenhuis coalgebra operator on `(g, Δ)`. -/
def IsNijenhuisPermCoalg (Δ : g →ₗ[K] g ⊗[K] g) (S : g →ₗ[K] g) : Prop :=
  IsCoalgebra Δ ∧ IsNijenhuisCoalgOp Δ S

/-- Definitional unfolding of `IsNijenhuisPermCoalg`. -/
theorem isNijenhuisPermCoalg_def (Δ : g →ₗ[K] g ⊗[K] g) (S : g →ₗ[K] g) :
    IsNijenhuisPermCoalg Δ S = (IsCoalgebra Δ ∧ IsNijenhuisCoalgOp Δ S) := by rfl

/-- Equivalence characterization of `IsNijenhuisPermCoalg`. -/
@[simp, grind =]
theorem isNijenhuisPermCoalg_iff {Δ : g →ₗ[K] g ⊗[K] g} {S : g →ₗ[K] g} :
    IsNijenhuisPermCoalg Δ S ↔ IsCoalgebra Δ ∧ IsNijenhuisCoalgOp Δ S := by rfl

theorem IsNijenhuisPermCoalg.isCoalgebra {Δ : g →ₗ[K] g ⊗[K] g} {S : g →ₗ[K] g}
    (h : IsNijenhuisPermCoalg Δ S) : IsCoalgebra Δ := h.1

theorem IsNijenhuisPermCoalg.isNijenhuisCoalgOp {Δ : g →ₗ[K] g ⊗[K] g} {S : g →ₗ[K] g}
    (h : IsNijenhuisPermCoalg Δ S) : IsNijenhuisCoalgOp Δ S := h.2

private lemma dualDistrib_map_tmul {A B C D : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] C) (h : B →ₗ[K] D) (ξ : Module.Dual K C) (η : Module.Dual K D)
    (z : A ⊗[K] B) :
    TensorProduct.dualDistrib K C D (ξ ⊗ₜ[K] η) (TensorProduct.map f h z) =
      TensorProduct.dualDistrib K A B (f.dualMap ξ ⊗ₜ[K] h.dualMap η) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp only [map_add, hu, hv]

private lemma dualDistrib_rTensor_tmul (f : Module.End K g) (ξ η : Module.Dual K g)
    (z : g ⊗[K] g) :
    TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η) (f.rTensor g z) =
      TensorProduct.dualDistrib K g g (f.dualMap ξ ⊗ₜ[K] η) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp only [map_add, hu, hv]

private lemma dualDistrib_lTensor_tmul (f : Module.End K g) (ξ η : Module.Dual K g)
    (z : g ⊗[K] g) :
    TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η) (f.lTensor g z) =
      TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] f.dualMap η) z := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hu hv => simp only [map_add, hu, hv]

/-- Duality for Nijenhuis coalgebra operators: `S` is a Nijenhuis coalgebra operator on `(g, Δ)`
iff `S.dualMap` is a Nijenhuis operator on `(Module.Dual K g, dualMul Δ)`. -/
theorem isNijenhuisCoalgOp_iff_dualMul {Δ : g →ₗ[K] g ⊗[K] g} {S : g →ₗ[K] g} :
    IsNijenhuisCoalgOp Δ S ↔ IsNijenhuisOp (dualMul Δ) S.dualMap := by
  rw [isNijenhuisCoalgOp_iff, isNijenhuisOp_iff]
  constructor
  · intro h ξ η
    ext x
    have hx := congrArg (TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η)) (LinearMap.congr_fun h x)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, dualDistrib_map_tmul,
      dualDistrib_rTensor_tmul, dualDistrib_lTensor_tmul] at hx
    simpa only [LinearMap.add_apply, LinearMap.dualMap_apply, dualMul_apply] using hx
  · intro h
    ext x
    refine tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_
    have hx := LinearMap.congr_fun (h ξ η) x
    simp only [LinearMap.add_apply, LinearMap.dualMap_apply, dualMul_apply] at hx
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, map_add, dualDistrib_map_tmul,
      dualDistrib_rTensor_tmul, dualDistrib_lTensor_tmul] using hx

/-- Duality for Nijenhuis perm coalgebras: `(Δ, S)` is a Nijenhuis perm coalgebra iff
`(dualMul Δ, S.dualMap)` is a Nijenhuis perm algebra. -/
theorem isNijenhuisPermCoalg_iff_dualMul {Δ : g →ₗ[K] g ⊗[K] g} {S : g →ₗ[K] g} :
    IsNijenhuisPermCoalg Δ S ↔ IsNijenhuisPermAlg (dualMul Δ) S.dualMap := by
  rw [isNijenhuisPermCoalg_iff, isNijenhuisPermAlg_iff, isCoalgebra_iff_isPermMul_dualMul,
    isNijenhuisCoalgOp_iff_dualMul]

/-- Over a finite-dimensional space `g`, `(dualComul mul, S.dualMap)` is a Nijenhuis perm
coalgebra iff `(mul, S)` is a Nijenhuis perm algebra. -/
theorem isNijenhuisPermCoalg_dualComul_iff [FiniteDimensional K g] {mul : g →ₗ[K] g →ₗ[K] g}
    {S : g →ₗ[K] g} :
    IsNijenhuisPermCoalg (dualComul mul) S.dualMap ↔ IsNijenhuisPermAlg mul S := by
  rw [isNijenhuisPermCoalg_iff, isCoalgebra_dualComul_iff, isNijenhuisCoalgOp_iff_dualMul,
    isNijenhuisPermAlg_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [isNijenhuisOp_iff, isNijenhuisOp_iff]
  constructor
  · intro h x y
    apply (Module.evalEquiv K g).injective
    have he := h (Module.evalEquiv K g x) (Module.evalEquiv K g y)
    have hEval (z : g) : S.dualMap.dualMap (Module.evalEquiv K g z) =
        Module.evalEquiv K g (S z) := by
      ext ξ; simp
    simpa only [hEval, dualMul_dualComul, ← map_add] using he
  · intro h ξ η
    obtain ⟨x, rfl⟩ := (Module.evalEquiv K g).surjective ξ
    obtain ⟨y, rfl⟩ := (Module.evalEquiv K g).surjective η
    have hEval (z : g) : S.dualMap.dualMap (Module.evalEquiv K g z) =
        Module.evalEquiv K g (S z) := by
      ext ζ; simp
    simpa only [hEval, dualMul_dualComul, ← map_add] using congrArg (Module.evalEquiv K g) (h x y)

/-- Dual admissibility (coadmissibility) condition on `(Δ, S, N)` expressing that `N.dualMap`
is admissible to `(dualMul Δ, S.dualMap)`. -/
def IsCoAdmissible (Δ : g →ₗ[K] g ⊗[K] g) (S N : g →ₗ[K] g) : Prop :=
  ((S.rTensor g) ∘ₗ Δ ∘ₗ N + ((N ∘ₗ N).lTensor g) ∘ₗ Δ -
      (TensorProduct.map S N) ∘ₗ Δ - (N.lTensor g) ∘ₗ Δ ∘ₗ N = 0) ∧
    ((S.lTensor g) ∘ₗ Δ ∘ₗ N + ((N ∘ₗ N).rTensor g) ∘ₗ Δ -
      (TensorProduct.map N S) ∘ₗ Δ - (N.rTensor g) ∘ₗ Δ ∘ₗ N = 0)

/-- Definitional unfolding of `IsCoAdmissible`. -/
theorem isCoAdmissible_def (Δ : g →ₗ[K] g ⊗[K] g) (S N : g →ₗ[K] g) :
    IsCoAdmissible Δ S N =
      (((S.rTensor g) ∘ₗ Δ ∘ₗ N + ((N ∘ₗ N).lTensor g) ∘ₗ Δ -
          (TensorProduct.map S N) ∘ₗ Δ - (N.lTensor g) ∘ₗ Δ ∘ₗ N = 0) ∧
        ((S.lTensor g) ∘ₗ Δ ∘ₗ N + ((N ∘ₗ N).rTensor g) ∘ₗ Δ -
          (TensorProduct.map N S) ∘ₗ Δ - (N.rTensor g) ∘ₗ Δ ∘ₗ N = 0)) := by rfl

/-- Equivalence characterization of `IsCoAdmissible`. -/
@[simp, grind =]
theorem isCoAdmissible_iff {Δ : g →ₗ[K] g ⊗[K] g} {S N : g →ₗ[K] g} :
    IsCoAdmissible Δ S N ↔
      ((S.rTensor g) ∘ₗ Δ ∘ₗ N + ((N ∘ₗ N).lTensor g) ∘ₗ Δ -
          (TensorProduct.map S N) ∘ₗ Δ - (N.lTensor g) ∘ₗ Δ ∘ₗ N = 0) ∧
        ((S.lTensor g) ∘ₗ Δ ∘ₗ N + ((N ∘ₗ N).rTensor g) ∘ₗ Δ -
          (TensorProduct.map N S) ∘ₗ Δ - (N.rTensor g) ∘ₗ Δ ∘ₗ N = 0) := by rfl

/-- Duality between `IsCoAdmissible Δ S N` and `IsAdmissible (dualMul Δ) S.dualMap N.dualMap`.
-/
theorem isCoAdmissible_iff_isAdmissible_dual {Δ : g →ₗ[K] g ⊗[K] g} {S N : g →ₗ[K] g} :
    IsCoAdmissible Δ S N ↔ IsAdmissible (dualMul Δ) S.dualMap N.dualMap := by
  rw [isCoAdmissible_iff, isAdmissible_iff]
  have hL (ξ η : Module.Dual K g) (x : g) :
      (N.dualMap (dualMul Δ (S.dualMap ξ) η) + dualMul Δ ξ (N.dualMap (N.dualMap η)) -
          dualMul Δ (S.dualMap ξ) (N.dualMap η) - N.dualMap (dualMul Δ ξ (N.dualMap η))) x =
        TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η)
          (((S.rTensor g) ∘ₗ Δ ∘ₗ N + ((N ∘ₗ N).lTensor g) ∘ₗ Δ -
            (TensorProduct.map S N) ∘ₗ Δ - (N.lTensor g) ∘ₗ Δ ∘ₗ N) x) := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.dualMap_apply, dualMul_apply, map_sub, map_add, dualDistrib_rTensor_tmul,
      dualDistrib_lTensor_tmul, dualDistrib_map_tmul]
    rfl
  have hR (ξ η : Module.Dual K g) (x : g) :
      (N.dualMap (dualMul Δ ξ (S.dualMap η)) + dualMul Δ (N.dualMap (N.dualMap ξ)) η -
          dualMul Δ (N.dualMap ξ) (S.dualMap η) - N.dualMap (dualMul Δ (N.dualMap ξ) η)) x =
        TensorProduct.dualDistrib K g g (ξ ⊗ₜ[K] η)
          (((S.lTensor g) ∘ₗ Δ ∘ₗ N + ((N ∘ₗ N).rTensor g) ∘ₗ Δ -
            (TensorProduct.map N S) ∘ₗ Δ - (N.rTensor g) ∘ₗ Δ ∘ₗ N) x) := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.dualMap_apply, dualMul_apply, map_sub, map_add, dualDistrib_rTensor_tmul,
      dualDistrib_lTensor_tmul, dualDistrib_map_tmul]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ξ η ↦ LinearMap.ext fun x ↦ ?_, fun ξ η ↦ LinearMap.ext fun x ↦ ?_⟩
    · rw [hL ξ η x, h1]; simp
    · rw [hR ξ η x, h2]; simp
  · rintro ⟨h1, h2⟩
    refine ⟨LinearMap.ext fun x ↦ tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_,
        LinearMap.ext fun x ↦ tensor_eq_of_dualDistrib_eq fun ξ η ↦ ?_⟩
    · simpa only [map_zero, LinearMap.zero_apply] using
        (hL ξ η x).symm.trans (LinearMap.congr_fun (h1 ξ η) x)
    · simpa only [map_zero, LinearMap.zero_apply] using
        (hR ξ η x).symm.trans (LinearMap.congr_fun (h2 ξ η) x)

/-- A *Nijenhuis perm bialgebra* is a tuple `(mul, Δ, N, S)` where `(mul, Δ)` is a perm
bialgebra, `(mul, N)` is a Nijenhuis perm algebra, `(Δ, S)` is a Nijenhuis perm coalgebra,
`S` is admissible to `(mul, N)`, and `(Δ, S, N)` is coadmissible. -/
def IsNijenhuisPermBialgebra (mul : g →ₗ[K] g →ₗ[K] g) (Δ : g →ₗ[K] g ⊗[K] g)
    (N S : g →ₗ[K] g) : Prop :=
  IsBialgebra mul Δ ∧ IsNijenhuisPermAlg mul N ∧ IsNijenhuisPermCoalg Δ S ∧
    IsAdmissible mul N S ∧ IsCoAdmissible Δ S N

/-- Definitional unfolding of `IsNijenhuisPermBialgebra`. -/
theorem isNijenhuisPermBialgebra_def (mul : g →ₗ[K] g →ₗ[K] g) (Δ : g →ₗ[K] g ⊗[K] g)
    (N S : g →ₗ[K] g) :
    IsNijenhuisPermBialgebra mul Δ N S =
      (IsBialgebra mul Δ ∧ IsNijenhuisPermAlg mul N ∧ IsNijenhuisPermCoalg Δ S ∧
        IsAdmissible mul N S ∧ IsCoAdmissible Δ S N) := by rfl

/-- Equivalence characterization of `IsNijenhuisPermBialgebra`. -/
@[simp, grind =]
theorem isNijenhuisPermBialgebra_iff {mul : g →ₗ[K] g →ₗ[K] g} {Δ : g →ₗ[K] g ⊗[K] g}
    {N S : g →ₗ[K] g} :
    IsNijenhuisPermBialgebra mul Δ N S ↔
      IsBialgebra mul Δ ∧ IsNijenhuisPermAlg mul N ∧ IsNijenhuisPermCoalg Δ S ∧
        IsAdmissible mul N S ∧ IsCoAdmissible Δ S N := by rfl

section
variable {mul : g →ₗ[K] g →ₗ[K] g} {Δ : g →ₗ[K] g ⊗[K] g} {N S : g →ₗ[K] g}

theorem IsNijenhuisPermBialgebra.isBialgebra (h : IsNijenhuisPermBialgebra mul Δ N S) :
    IsBialgebra mul Δ := h.1

theorem IsNijenhuisPermBialgebra.isNijenhuisPermAlg (h : IsNijenhuisPermBialgebra mul Δ N S) :
    IsNijenhuisPermAlg mul N := h.2.1

theorem IsNijenhuisPermBialgebra.isNijenhuisPermCoalg (h : IsNijenhuisPermBialgebra mul Δ N S) :
    IsNijenhuisPermCoalg Δ S := h.2.2.1

theorem IsNijenhuisPermBialgebra.isAdmissible (h : IsNijenhuisPermBialgebra mul Δ N S) :
    IsAdmissible mul N S := h.2.2.2.1

theorem IsNijenhuisPermBialgebra.isCoAdmissible (h : IsNijenhuisPermBialgebra mul Δ N S) :
    IsCoAdmissible Δ S N := h.2.2.2.2

end

end NijenhuisCoalgebraAndBialgebra

/-! ### 5. Parametric 2D Example and Full Equivalence Theorems -/

section ParametricExample

/-- Parametric Nijenhuis operator `(x₁, x₂) ↦ (k₁ * x₁, k₂ * x₁ + k₃ * x₂)` on `K × K`. -/
def exNgN {K : Type*} [Field K] (k₁ k₂ k₃ : K) : (K × K) →ₗ[K] (K × K) :=
  upperTriEnd k₁ k₂ k₃

/-- Definitional unfolding of `exNgN`. -/
theorem exNgN_def {K : Type*} [Field K] (k₁ k₂ k₃ : K) :
    exNgN k₁ k₂ k₃ = upperTriEnd k₁ k₂ k₃ := by rfl

/-- Evaluation formula for `exNgN`. -/
@[simp, grind =]
theorem exNgN_apply {K : Type*} [Field K] (k₁ k₂ k₃ : K) (p : K × K) :
    exNgN k₁ k₂ k₃ p = (k₁ * p.1, k₂ * p.1 + k₃ * p.2) := by
  simp only [exNgN_def, upperTriEnd_apply]

/-- Parametric coalgebra operator `(x₁, x₂) ↦ (k₃ * x₁, k₄ * x₁ + k₃ * x₂)` on `K × K`. -/
def exNgS {K : Type*} [Field K] (k₃ k₄ : K) : (K × K) →ₗ[K] (K × K) :=
  upperTriEnd k₃ k₄ k₃

/-- Definitional unfolding of `exNgS`. -/
theorem exNgS_def {K : Type*} [Field K] (k₃ k₄ : K) :
    exNgS k₃ k₄ = upperTriEnd k₃ k₄ k₃ := by rfl

/-- Evaluation formula for `exNgS`. -/
@[simp, grind =]
theorem exNgS_apply {K : Type*} [Field K] (k₃ k₄ : K) (p : K × K) :
    exNgS k₃ k₄ p = (k₃ * p.1, k₄ * p.1 + k₃ * p.2) := by
  simp only [exNgS_def, upperTriEnd_apply]

/-- Comultiplication `(x₁, x₂) ↦ (-x₁) • ((0, 1) ⊗ₜ (0, 1))` on `K × K`. -/
def exNgComul (K : Type*) [Field K] : (K × K) →ₗ[K] (K × K) ⊗[K] (K × K) :=
  -rightProjComul K

/-- Definitional unfolding of `exNgComul`. -/
theorem exNgComul_def (K : Type*) [Field K] : exNgComul K = -rightProjComul K := by rfl

/-- Evaluation formula for `exNgComul`. -/
@[simp, grind =]
theorem exNgComul_apply (K : Type*) [Field K] (x : K × K) :
    exNgComul K x = (-x.1) • (((0, 1) : K × K) ⊗ₜ[K] ((0, 1) : K × K)) := by
  rw [exNgComul_def, LinearMap.neg_apply, ← map_neg, rightProjComul_apply, Prod.fst_neg]

/-- For arbitrary `k₁, k₂, k₃ : K`, `(rightProjPermMul K, exNgN k₁ k₂ k₃)` is a Nijenhuis perm
algebra. -/
theorem isNijenhuisPermAlg_exNgN {K : Type*} [Field K] (k₁ k₂ k₃ : K) :
    IsNijenhuisPermAlg (rightProjPermMul K) (exNgN k₁ k₂ k₃) :=
  isNijenhuisPermAlg_rightProjPermMul_upperTriEnd k₁ k₂ k₃

/-- For arbitrary `k₃, k₄ : K`, `(exNgComul K, exNgS k₃ k₄)` is a Nijenhuis perm coalgebra. -/
theorem isNijenhuisPermCoalg_exNgComul {K : Type*} [Field K] (k₃ k₄ : K) :
    IsNijenhuisPermCoalg (exNgComul K) (exNgS k₃ k₄) := by
  have hCo : IsCoalgebra (exNgComul K) := by
    rw [isCoalgebra_iff]
    refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩ <;> simp
  have hOp : IsNijenhuisCoalgOp (exNgComul K) (exNgS k₃ k₄) := by
    rw [isNijenhuisCoalgOp_iff]
    apply LinearMap.ext; intro x
    have hS2 : exNgS k₃ k₄ ((0 : K), (1 : K)) = k₃ • ((0 : K), (1 : K)) := by ext <;> simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, exNgComul_apply, map_smul,
      TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hS2,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, exNgS_apply]
    rw [← add_smul, ← add_smul]
    congr 1; ring
  exact ⟨hCo, hOp⟩

/-- `(rightProjPermMul K, exNgComul K)` is a perm bialgebra over any field `K`. -/
theorem isBialgebra_exNg (K : Type*) [Field K] :
    IsBialgebra (rightProjPermMul K) (exNgComul K) := by
  have hBi := (rightProj_bialgebra_witness K).2.2.1
  have h1 := isBialgebraCompat1_iff.mp hBi.compat1
  have h2 := isBialgebraCompat2_iff.mp hBi.compat2
  refine isBialgebra_iff.mpr ⟨isPermMul_rightProjPermMul K,
    (isNijenhuisPermCoalg_exNgComul (K := K) 0 0).isCoalgebra,
    isBialgebraCompat1_iff.mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
    isBialgebraCompat2_iff.mpr ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hEq := congrArg Neg.neg (h1.1 x y)
    simp only [exNgComul_def, LinearMap.neg_apply, map_neg] at hEq ⊢
    rw [← sub_eq_zero] at hEq ⊢; rw [← hEq]; abel
  · have hEq := congrArg Neg.neg (h1.2 x y)
    simp only [exNgComul_def, LinearMap.neg_apply, map_neg] at hEq ⊢
    rw [← sub_eq_zero] at hEq ⊢; rw [← hEq]; abel
  · have hEq := congrArg Neg.neg (h2.1 x y)
    simp only [exNgComul_def, LinearMap.neg_apply, map_neg] at hEq ⊢; rw [hEq]; abel
  · have hEq := congrArg Neg.neg (h2.2.1 x y)
    simp only [exNgComul_def, LinearMap.neg_apply, map_neg] at hEq ⊢; rw [hEq]; abel
  · have hEq := congrArg Neg.neg (h2.2.2 x y)
    simp only [exNgComul_def, LinearMap.neg_apply, map_neg] at hEq ⊢; rw [hEq]; abel

/-- For arbitrary parameters `k₁, k₂, k₃, k₄ : K`, `IsCoAdmissible (exNgComul K) (exNgS k₃ k₄)
(exNgN k₁ k₂ k₃)` holds. -/
theorem isCoAdmissible_exNg {K : Type*} [Field K] (k₁ k₂ k₃ k₄ : K) :
    IsCoAdmissible (exNgComul K) (exNgS k₃ k₄) (exNgN k₁ k₂ k₃) := by
  rw [isCoAdmissible_iff]
  have hN2 : exNgN k₁ k₂ k₃ ((0 : K), (1 : K)) = k₃ • ((0 : K), (1 : K)) := by ext <;> simp
  have hS2 : exNgS k₃ k₄ ((0 : K), (1 : K)) = k₃ • ((0 : K), (1 : K)) := by ext <;> simp
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩ <;>
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, exNgComul_apply, map_smul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.map_tmul, hN2, hS2, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul, exNgN_apply]
    rw [← add_smul, ← sub_smul, ← sub_smul]
    convert zero_smul K _ using 2
    ring

/-- Sharp admissibility condition in the 2D parametric example: `exNgS k₃ k₄` is admissible
to `(rightProjPermMul K, exNgN k₁ k₂ k₃)` iff `(k₁ - k₃) * k₄ = 0`. -/
theorem isAdmissible_exNg_iff {K : Type*} [Field K] (k₁ k₂ k₃ k₄ : K) :
    IsAdmissible (rightProjPermMul K) (exNgN k₁ k₂ k₃) (exNgS k₃ k₄) ↔
      (k₁ - k₃) * k₄ = 0 := by
  rw [isAdmissible_iff]
  constructor
  · intro ⟨h1, _⟩
    have h0 := congrArg Prod.snd (h1 (1, 0) (1, 0))
    simp only [exNgN_apply, exNgS_apply, rightProjPermMul_apply, Prod.snd_sub, Prod.snd_add,
      Prod.snd_zero, mul_one, mul_zero, add_zero] at h0
    rw [← h0]; ring
  · intro hk
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext
    · simp only [exNgN_apply, exNgS_apply, rightProjPermMul_apply, Prod.fst_sub, Prod.fst_add,
        Prod.fst_zero]
      ring
    · simp only [exNgN_apply, exNgS_apply, rightProjPermMul_apply, Prod.snd_sub, Prod.snd_add,
        Prod.snd_zero]
      calc
        k₄ * (k₁ * x.1 * y.1) + k₃ * ((k₂ * x.1 + k₃ * x.2) * y.1) + x.2 * (k₃ * (k₃ * y.1)) -
            (k₂ * x.1 + k₃ * x.2) * (k₃ * y.1) -
            (k₄ * (x.1 * (k₃ * y.1)) + k₃ * (x.2 * (k₃ * y.1)))
          = (k₁ - k₃) * k₄ * x.1 * y.1 := by ring
        _ = 0 := by rw [hk, zero_mul, zero_mul]
    · simp only [exNgN_apply, exNgS_apply, rightProjPermMul_apply, Prod.fst_sub, Prod.fst_add,
        Prod.fst_zero]
      ring
    · simp only [exNgN_apply, exNgS_apply, rightProjPermMul_apply, Prod.snd_sub, Prod.snd_add,
        Prod.snd_zero]
      ring

/-- Sharp characterization of the 2D parametric example as a Nijenhuis perm bialgebra: it is a
Nijenhuis perm bialgebra iff `(k₁ - k₃) * k₄ = 0`. -/
theorem isNijenhuisPermBialgebra_exNg_iff {K : Type*} [Field K] (k₁ k₂ k₃ k₄ : K) :
    IsNijenhuisPermBialgebra (rightProjPermMul K) (exNgComul K)
        (exNgN k₁ k₂ k₃) (exNgS k₃ k₄) ↔ (k₁ - k₃) * k₄ = 0 := by
  rw [isNijenhuisPermBialgebra_iff, isAdmissible_exNg_iff]
  exact ⟨fun h ↦ h.2.2.2.1, fun hk ↦
    ⟨isBialgebra_exNg K, isNijenhuisPermAlg_exNgN k₁ k₂ k₃,
      isNijenhuisPermCoalg_exNgComul k₃ k₄, hk, isCoAdmissible_exNg k₁ k₂ k₃ k₄⟩⟩

/-- Counterexample refuting the unrestricted parameter claim in the 2D parametric example over
any field `K`: taking `k₁ = 1, k₂ = 0, k₃ = 0, k₄ = 1` satisfies all perm algebra, perm
coalgebra, bialgebra, and coadmissibility axioms, yet fails admissibility and therefore fails
to be a Nijenhuis perm bialgebra. -/
theorem disprove_ex_ng_unrestricted (K : Type*) [Field K] :
    IsBialgebra (rightProjPermMul K) (exNgComul K) ∧
      IsNijenhuisPermAlg (rightProjPermMul K) (exNgN (1 : K) 0 0) ∧
      IsNijenhuisPermCoalg (exNgComul K) (exNgS (0 : K) 1) ∧
      IsCoAdmissible (exNgComul K) (exNgS (0 : K) 1) (exNgN (1 : K) 0 0) ∧
      ¬ IsNijenhuisPermBialgebra (rightProjPermMul K) (exNgComul K)
        (exNgN (1 : K) 0 0) (exNgS (0 : K) 1) := by
  refine ⟨isBialgebra_exNg K, isNijenhuisPermAlg_exNgN 1 0 0, isNijenhuisPermCoalg_exNgComul 0 1,
    isCoAdmissible_exNg 1 0 0 1, fun h ↦ ?_⟩
  have hk := (isNijenhuisPermBialgebra_exNg_iff (1 : K) 0 0 1).mp h
  norm_num at hk

/-- Concrete non-vacuity witness for `IsNijenhuisPermBialgebra` over `ℚ × ℚ` with nontrivial
distinct operators `N ≠ S` (`k₁ = k₃ = 2`, `k₂ = 1`, `k₄ = 3`). -/
theorem ex_ng_bialgebra_witness :
    let m := rightProjPermMul ℚ
    let Δ := exNgComul ℚ
    let N := exNgN (2 : ℚ) 1 2
    let S := exNgS (2 : ℚ) 3
    m ≠ 0 ∧ Δ ≠ 0 ∧ N ≠ 0 ∧ N ≠ LinearMap.id ∧ S ≠ 0 ∧ S ≠ LinearMap.id ∧ N ≠ S ∧
      IsNijenhuisPermBialgebra m Δ N S := by
  intro m Δ N S
  have hm : m ≠ 0 := fun h ↦ by
    have h1 := congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (1, 0)) (1, 0))
    simp [m] at h1
  have hΔ : Δ ≠ 0 := fun h ↦ by
    have h1 := congrArg (TensorProduct.dualDistrib ℚ (ℚ × ℚ) (ℚ × ℚ)
      (LinearMap.snd ℚ ℚ ℚ ⊗ₜ[ℚ] LinearMap.snd ℚ ℚ ℚ)) (LinearMap.congr_fun h (1, 0))
    simp [Δ] at h1
  have hN0 : N ≠ 0 := fun h ↦ by
    have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); simp [N] at h1
  have hNid : N ≠ LinearMap.id := fun h ↦ by
    have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); simp [N] at h1
  have hS0 : S ≠ 0 := fun h ↦ by
    have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); simp [S] at h1
  have hSid : S ≠ LinearMap.id := fun h ↦ by
    have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); simp [S] at h1
  have hNS : N ≠ S := fun h ↦ by
    have h1 := congrArg Prod.snd (LinearMap.congr_fun h (1, 0)); simp [N, S] at h1
  exact ⟨hm, hΔ, hN0, hNid, hS0, hSid, hNS,
    (isNijenhuisPermBialgebra_exNg_iff (2 : ℚ) 1 2 3).mpr (by ring)⟩

end ParametricExample

section FullEquivalences

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g] [FiniteDimensional K g]

/-- **Perm bialgebra ↔ matched pair**: over finite-dimensional `g`, `(mul, Δ)` is a perm
bialgebra iff `(mul, dualMul Δ)` with the coadjoint actions forms a matched pair of perm
algebras. -/
theorem isBialgebra_iff_isMatchedPair_coadjoint (mul : g →ₗ[K] g →ₗ[K] g)
    (Δ : g →ₗ[K] g ⊗[K] g) :
    IsBialgebra mul Δ ↔
      IsMatchedPair mul (dualMul Δ)
        (coadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mul)
        (coadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mul)
        (evalCoadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) (dualMul Δ))
        (evalCoadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) (dualMul Δ)) := by
  simpa only [dualMulOn_refl] using
    isBialgebra_iff_isMatchedPair (LinearEquiv.refl K (Module.Dual K g)) mul Δ

private theorem isNijenhuisRepEquiv_coadjointOn {B W : Type*}
    [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]
    (φ : W ≃ₗ[K] Module.Dual K B) (mulB : B →ₗ[K] B →ₗ[K] B)
    (M : W →ₗ[K] W) (M' : Module.Dual K B →ₗ[K] Module.Dual K B)
    (hM : ∀ w : W, φ (M w) = M' (φ w)) :
    IsNijenhuisRepEquiv (coadjointLeftOn φ mulB) (coadjointRightOn φ mulB) M
      (dualAction (rightMul mulB - leftMul mulB)) (dualAction (rightMul mulB)) M' φ := by
  rw [isNijenhuisRepEquiv_iff, isRepEquiv_iff]
  refine ⟨fun b w ↦ ⟨LinearMap.ext fun b' ↦ ?_, LinearMap.ext fun b' ↦ ?_⟩, hM⟩
  · simp only [dualAction_apply, LinearMap.sub_apply, map_sub, rightMul_apply, leftMul_apply]
    exact apply_coadjointLeftOn φ mulB b w b'
  · simp only [dualAction_apply, rightMul_apply]
    exact apply_coadjointRightOn φ mulB b w b'

/-- **Nijenhuis perm bialgebra ↔ Nijenhuis matched pair**: over finite-dimensional `g`,
`(mul, Δ, N, S)` is a Nijenhuis perm bialgebra iff `(mul, dualMul Δ, N, S.dualMap)` with the
coadjoint actions forms a matched pair of Nijenhuis perm algebras. -/
theorem isNijenhuisPermBialgebra_iff_isNijenhuisMatchedPair
    (mul : g →ₗ[K] g →ₗ[K] g) (Δ : g →ₗ[K] g ⊗[K] g) (N S : g →ₗ[K] g) :
    IsNijenhuisPermBialgebra mul Δ N S ↔
      IsNijenhuisMatchedPair mul (dualMul Δ) N S.dualMap
        (coadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mul)
        (coadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mul)
        (evalCoadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) (dualMul Δ))
        (evalCoadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) (dualMul Δ)) := by
  let e := LinearEquiv.refl K (Module.Dual K g)
  have hRep1 (hNP : IsNijenhuisPermAlg mul N) :
      IsAdmissible mul N S ↔
        IsNijenhuisRep mul N (coadjointLeftOn e mul) (coadjointRightOn e mul) S.dualMap := by
    simpa only [e, coadjointLeftOn_refl, coadjointRightOn_refl] using
      isNijenhuisRep_coadjoint_iff hNP S
  have hRep2 (hCo : IsNijenhuisPermCoalg Δ S) :
      IsCoAdmissible Δ S N ↔
        IsNijenhuisRep (dualMul Δ) S.dualMap
          (evalCoadjointLeftOn e (dualMul Δ))
          (evalCoadjointRightOn e (dualMul Δ)) N := by
    rw [isCoAdmissible_iff_isAdmissible_dual]
    have hNP : IsNijenhuisPermAlg (dualMul Δ) S.dualMap :=
      isNijenhuisPermCoalg_iff_dualMul.mp hCo
    rw [isNijenhuisRep_coadjoint_iff hNP N.dualMap]
    have hEq := isNijenhuisRepEquiv_coadjointOn (evalEquivOfDual e) (dualMul Δ)
      N N.dualMap.dualMap fun w ↦ by
        ext ξ
        simp only [evalEquivOfDual_apply, e, LinearEquiv.refl_apply, LinearMap.dualMap_apply]
    have hL : evalCoadjointLeftOn e (dualMul Δ) =
        coadjointLeftOn (evalEquivOfDual e) (dualMul Δ) := by
      rw [evalCoadjointLeftOn_def, evalDualActionOn_def, evalDualActionOn_def, coadjointLeftOn_def]
    have hR : evalCoadjointRightOn e (dualMul Δ) =
        coadjointRightOn (evalEquivOfDual e) (dualMul Δ) := by
      rw [evalCoadjointRightOn_def, evalDualActionOn_def, coadjointRightOn_def]
    rw [hL, hR]
    exact (hEq.isNijenhuisRep_iff (dualMul Δ) S.dualMap).symm
  rw [isNijenhuisPermBialgebra_iff, isNijenhuisMatchedPair_iff]
  constructor
  · rintro ⟨hBi, hNP, hCo, hAdm, hCoAdm⟩
    exact ⟨hNP, isNijenhuisPermCoalg_iff_dualMul.mp hCo,
      (isBialgebra_iff_isMatchedPair_coadjoint mul Δ).mp hBi,
      (hRep1 hNP).mp hAdm, (hRep2 hCo).mp hCoAdm⟩
  · rintro ⟨hNP, hNPD, hMP, hR1, hR2⟩
    have hCo : IsNijenhuisPermCoalg Δ S := isNijenhuisPermCoalg_iff_dualMul.mpr hNPD
    exact ⟨(isBialgebra_iff_isMatchedPair_coadjoint mul Δ).mpr hMP,
      hNP, hCo, (hRep1 hNP).mpr hR1, (hRep2 hCo).mpr hR2⟩

/-- **Nijenhuis perm bialgebra ↔ NF Manin triple**: over finite-dimensional `g`, `(mul, Δ, N,
S)` is a Nijenhuis perm bialgebra iff there exists an NF Manin triple associated to `(mul, N)`
and `(dualMul Δ, S.dualMap)`. -/
theorem isNijenhuisPermBialgebra_iff_exists_isNFManinTriple
    (mul : g →ₗ[K] g →ₗ[K] g) (Δ : g →ₗ[K] g ⊗[K] g) (N S : g →ₗ[K] g) :
    IsNijenhuisPermBialgebra mul Δ N S ↔
      ∃ mulD, IsNFManinTriple mul (dualMul Δ) N S mulD :=
  (isNijenhuisPermBialgebra_iff_isNijenhuisMatchedPair mul Δ N S).trans
    (exists_isNFManinTriple_iff_isNijenhuisMatchedPair mul (dualMul Δ) N S).symm

/-- Triple equivalence among Nijenhuis matched pairs under coadjoint actions, NF Manin triples,
and Nijenhuis perm bialgebras over a finite-dimensional vector space `g`. -/
theorem isNijenhuisPermBialgebra_equivalences
    (mul : g →ₗ[K] g →ₗ[K] g) (Δ : g →ₗ[K] g ⊗[K] g) (N S : g →ₗ[K] g) :
    (IsNijenhuisMatchedPair mul (dualMul Δ) N S.dualMap
        (coadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mul)
        (coadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mul)
        (evalCoadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) (dualMul Δ))
        (evalCoadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) (dualMul Δ)) ↔
      ∃ mulD, IsNFManinTriple mul (dualMul Δ) N S mulD) ∧
    ((∃ mulD, IsNFManinTriple mul (dualMul Δ) N S mulD) ↔
      IsNijenhuisPermBialgebra mul Δ N S) ∧
    (IsNijenhuisPermBialgebra mul Δ N S ↔
      IsNijenhuisMatchedPair mul (dualMul Δ) N S.dualMap
        (coadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) mul)
        (coadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) mul)
        (evalCoadjointLeftOn (LinearEquiv.refl K (Module.Dual K g)) (dualMul Δ))
        (evalCoadjointRightOn (LinearEquiv.refl K (Module.Dual K g)) (dualMul Δ))) :=
  ⟨(exists_isNFManinTriple_iff_isNijenhuisMatchedPair mul (dualMul Δ) N S).symm,
    (isNijenhuisPermBialgebra_iff_exists_isNFManinTriple mul Δ N S).symm,
    isNijenhuisPermBialgebra_iff_isNijenhuisMatchedPair mul Δ N S⟩

end FullEquivalences

end Papers.arxiv_2410_07496

end
