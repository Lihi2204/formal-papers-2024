module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import Papers.arxiv_2411_11663.SpinModule

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Spin Weights, Highest-Weight Vectors, and Exterior-Power Grading

This module builds the `𝔨`-highest-weight vectors `v_λ ∈ S = ⋀ 𝔭⁺` indexed by Young diagrams
`λ ∈ BoxDiagram k (n - k)`, computes the explicit bivector/annihilation-creation formulas for
`α(E_{rs}, 0)` and `α(0, E_{pq})`, establishes the `𝔨`-stability of each exterior power
`⋀^d 𝔭⁺`, and verifies the joint highest-weight conditions on `v_λ`.

## Main declarations

- `Papers.arxiv_2411_11663.spinRowWeight`,
  `Papers.arxiv_2411_11663.spinColWeight`,
  `Papers.arxiv_2411_11663.rightJustifiedCells`,
  `Papers.arxiv_2411_11663.isotropyPlusBasisW`,
  `Papers.arxiv_2411_11663.spinHighestWeightVector`,
  `Papers.arxiv_2411_11663.spinExteriorPower`,
  `Papers.arxiv_2411_11663.spinComponent`.
- `Papers.arxiv_2411_11663.lie_leviEquivProd_single_left_self_spinHighestWeightVector`,
  `Papers.arxiv_2411_11663.lie_leviEquivProd_single_right_self_spinHighestWeightVector`,
  `Papers.arxiv_2411_11663.lie_leviEquivProd_single_left_spinHighestWeightVector_eq_zero_of_lt`,
  `Papers.arxiv_2411_11663.lie_leviEquivProd_single_right_spinHighestWeightVector_eq_zero_of_lt`,
  `Papers.arxiv_2411_11663.lie_one_left_mem_exteriorPower`,
  `Papers.arxiv_2411_11663.lie_one_right_mem_exteriorPower`.

## Source correspondence

- `arXiv:2411.11663v1`, Section 2 (`\label{s:prelims}`, lines 677–695: highest-weight vectors
  `v_λ`, exterior grading, and bivector action formulas for the Grassmannian spin module).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11663

open Matrix Module CliffordAlgebra
open scoped DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Shifted `𝔤𝔩ₖ`-highest weight `r ↦ λ_r - (n - k) / 2` attached to `λ ∈ BoxDiagram k (n - k)`. -/
noncomputable def spinRowWeight (n k : ℕ) (lam : YoungDiagram.BoxDiagram k (n - k))
    (r : Fin k) : ℂ :=
  (lam.1.rowLen r : ℂ) - ((n - k : ℕ) : ℂ) / 2

@[simp, grind =] theorem spinRowWeight_apply (n k : ℕ) (lam : YoungDiagram.BoxDiagram k (n - k))
    (r : Fin k) :
    spinRowWeight n k lam r = (lam.1.rowLen r : ℂ) - ((n - k : ℕ) : ℂ) / 2 := (rfl)

/-- Shifted `𝔤𝔩ₙ₋ₖ`-highest weight `p ↦ k / 2 - (λᵀ)_{n - k - 1 - p}` attached to
`λ ∈ BoxDiagram k (n - k)`. -/
noncomputable def spinColWeight (n k : ℕ) (lam : YoungDiagram.BoxDiagram k (n - k))
    (p : Fin (n - k)) : ℂ :=
  (k : ℂ) / 2 - (lam.1.colLen (n - k - 1 - (p : ℕ)) : ℂ)

@[simp, grind =] theorem spinColWeight_apply (n k : ℕ) (lam : YoungDiagram.BoxDiagram k (n - k))
    (p : Fin (n - k)) :
    spinColWeight n k lam p = (k : ℂ) / 2 - (lam.1.colLen (n - k - 1 - (p : ℕ)) : ℂ) := (rfl)

/-- Right-justified cell set `{(r, p) | n - k - λ_r ≤ p}` of `λ` inside `Fin k × Fin (n - k)`. -/
def rightJustifiedCells {k m : ℕ} (lam : YoungDiagram.BoxDiagram k m) :
    Finset (Lex (Fin k × Fin m)) :=
  Finset.univ.filter fun x ↦ m - lam.1.rowLen (ofLex x).1 ≤ ((ofLex x).2 : ℕ)

@[simp, grind =] theorem mem_rightJustifiedCells_iff {k m : ℕ}
    {lam : YoungDiagram.BoxDiagram k m} {r : Fin k} {p : Fin m} :
    toLex (r, p) ∈ rightJustifiedCells lam ↔ m - lam.1.rowLen r ≤ (p : ℕ) := by
  simp [rightJustifiedCells]

theorem card_filter_fst_rightJustifiedCells {k m : ℕ}
    (lam : YoungDiagram.BoxDiagram k m) (r : Fin k) :
    (Finset.univ.filter fun p : Fin m ↦ toLex (r, p) ∈ rightJustifiedCells lam).card =
      lam.1.rowLen r := by
  have hrow : lam.1.rowLen r ≤ m := lam.rowLen_le r
  have hbij : Finset.card
      (Finset.univ.filter fun p : Fin m ↦ toLex (r, p) ∈ rightJustifiedCells lam) =
      (Finset.Ico (m - lam.1.rowLen r) m).card := by
    refine Finset.card_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rightJustifiedCells_iff] at hp
      exact Finset.mem_Ico.mpr ⟨hp, p.isLt⟩
    · intro p₁ _ p₂ _ h; exact Fin.ext h
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ⟨⟨j, hj.2⟩, by simp [mem_rightJustifiedCells_iff]; omega, rfl⟩
  rw [hbij, Nat.card_Ico]; omega

theorem card_filter_snd_rightJustifiedCells {k m : ℕ}
    (lam : YoungDiagram.BoxDiagram k m) (p : Fin m) :
    (Finset.univ.filter fun r : Fin k ↦ toLex (r, p) ∈ rightJustifiedCells lam).card =
      lam.1.colLen (m - 1 - (p : ℕ)) := by
  have hcol : lam.1.colLen (m - 1 - (p : ℕ)) ≤ k := lam.colLen_le _
  have hiff (r : Fin k) :
      toLex (r, p) ∈ rightJustifiedCells lam ↔ (r : ℕ) < lam.1.colLen (m - 1 - (p : ℕ)) := by
    rw [mem_rightJustifiedCells_iff, ← lam.1.mem_iff_lt_colLen, lam.1.mem_iff_lt_rowLen]
    have hp := p.isLt
    have hrow : lam.1.rowLen r ≤ m := lam.rowLen_le r
    omega
  have hbij : Finset.card
      (Finset.univ.filter fun r : Fin k ↦ toLex (r, p) ∈ rightJustifiedCells lam) =
      (Finset.range (lam.1.colLen (m - 1 - (p : ℕ)))).card := by
    refine Finset.card_bij (fun r _ ↦ (r : ℕ)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at hr
      exact Finset.mem_range.mpr hr
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨⟨i, lt_of_lt_of_le hi hcol⟩, by simp [hiff, hi], rfl⟩
  rw [hbij, Finset.card_range]

/-- Cardinality of `rightJustifiedCells lam` equals `|λ|`. -/
@[simp, grind =] theorem card_rightJustifiedCells {k m : ℕ}
    (lam : YoungDiagram.BoxDiagram k m) :
    (rightJustifiedCells lam).card = lam.1.card := by
  have hsum : (rightJustifiedCells lam).card = ∑ r : Fin k, lam.1.rowLen r := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Lex (Fin k × Fin m) ↦ (ofLex x).1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← card_filter_fst_rightJustifiedCells lam r]
    refine Finset.card_bij (fun x _ ↦ (ofLex x).2) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hxr : toLex (r, (ofLex x).2) = x := by rw [← hx.2]; exact toLex_ofLex x
      rw [hxr]; exact hx.1
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact toLex_inj.mp (Prod.ext (hx₁.2.trans hx₂.2.symm) h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨toLex (r, p), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
  have hyoung : lam.1.card = ∑ r : Fin k, lam.1.rowLen r := by
    have h1 := YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam.1.rowLen i) k]
    exact h1
  exact hsum.trans hyoung.symm

/-- Standard matrix-unit basis of `(grassmannPolarization hk).W`, matching `isotropyPlusBasis`. -/
noncomputable def isotropyPlusBasisW {n k : ℕ} (hk : k ≤ n) :
    Module.Basis (Lex (Fin k × Fin (n - k))) ℂ (grassmannPolarization hk).W :=
  (isotropyPlusBasis hk).map (isotropyPlusEquivW hk)

@[simp, grind =] theorem coe_isotropyPlusBasisW_apply {n k : ℕ} (hk : k ≤ n)
    (x : Lex (Fin k × Fin (n - k))) :
    ((isotropyPlusBasisW hk x : (grassmannPolarization hk).W) : isotropySubspace n k) =
      (isotropyPlusUnit hk (ofLex x)).1 := by
  simp [isotropyPlusBasisW]

/-- Explicit joint `𝔨`-highest-weight basis vector `v_λ ∈ S` attached to
`λ ∈ BoxDiagram k (n - k)`. -/
noncomputable def spinHighestWeightVector {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) : SpinModule hk :=
  (spinModuleEquivExterior hk).symm
    ((isotropyPlusBasisW hk).ExteriorAlgebra (rightJustifiedCells lam))

/-- `spinHighestWeightVector hk lam` is nonzero. -/
theorem spinHighestWeightVector_ne_zero {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    spinHighestWeightVector hk lam ≠ 0 := by
  intro h
  have h' := congrArg (spinModuleEquivExterior hk) h
  rw [spinHighestWeightVector, LinearEquiv.apply_symm_apply, map_zero] at h'
  exact Module.Basis.ne_zero _ (rightJustifiedCells lam) h'

private theorem exteriorAlgebra_basis_mem_exteriorPower {M : Type*} [AddCommGroup M] [Module ℂ M]
    {I : Type*} [LinearOrder I] (b : Module.Basis I ℂ M) (s : Finset I) :
    b.ExteriorAlgebra s ∈ ⋀[ℂ]^s.card M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, ExteriorAlgebra.exteriorPower, pow_zero]
    have h0 : b.ExteriorAlgebra ∅ = algebraMap ℂ (ExteriorAlgebra ℂ M) 1 := by
      simp [Module.Basis.ExteriorAlgebra]
    rw [h0]; exact Submodule.mem_one.mpr ⟨1, rfl⟩
  | insert i s hi ih =>
    have hmul := TauCeti.ExteriorAlgebra.ι_mul_basis b i s
    rw [ite_eq_right hi] at hmul
    have heq : b.ExteriorAlgebra (insert i s) =
        (TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s))⁻¹ •
          (ExteriorAlgebra.ι ℂ (b i) * b.ExteriorAlgebra s) := by
      rw [hmul, smul_smul, inv_mul_cancel, one_smul]
    rw [Finset.card_insert_of_notMem hi, heq]
    refine Submodule.smul_mem _ _ ?_
    rw [ExteriorAlgebra.exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ (b i)) ih

/-- Pairing `isotropyMinusUnit hk (ofLex y)` under `grassmannPolarization` equals
`2 • (isotropyPlusBasisW hk).coord y`. -/
theorem pairingEquiv_isotropyMinusUnit {n k : ℕ} (hk : k ≤ n)
    (y : Lex (Fin k × Fin (n - k))) :
    (grassmannPolarization hk).pairingEquiv
        (isotropyMinusEquivW' hk (isotropyMinusUnit hk (ofLex y))) =
      (2 : ℂ) • (isotropyPlusBasisW hk).coord y := by
  refine (isotropyPlusBasisW hk).ext fun x ↦ ?_
  rw [TauCeti.SpinPolarizationData.pairingEquiv_apply, polar_isotropyQuadraticForm,
    LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, coe_isotropyPlusBasisW_apply, coe_isotropyMinusEquivW',
    isotropyBilinForm_plusUnit_minusUnit]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : ofLex x ≠ ofLex y := fun h ↦ hxy (toLex_inj.mp h)
    rw [ite_eq_right hne, ite_eq_right hxy, mul_zero]

private theorem spinAction_plus_mul_minus_basis {n k : ℕ} (hk : k ≤ n)
    (x y : Lex (Fin k × Fin (n - k))) (s : Finset (Lex (Fin k × Fin (n - k)))) :
    (1 / 2 : ℂ) • TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk)
        (ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (ofLex x)).1 *
          ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (ofLex y)).1)
        ((isotropyPlusBasisW hk).ExteriorAlgebra s) =
      ExteriorAlgebra.ι ℂ (isotropyPlusBasisW hk x) *
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (grassmannPolarization hk).W))
          ((isotropyPlusBasisW hk).coord y) ((isotropyPlusBasisW hk).ExteriorAlgebra s) := by
  have hx : ((isotropyPlusBasisW hk x : (grassmannPolarization hk).W) : isotropySubspace n k) =
      (isotropyPlusUnit hk (ofLex x)).1 := coe_isotropyPlusBasisW_apply hk x
  have hy : ((isotropyMinusEquivW' hk (isotropyMinusUnit hk (ofLex y)) :
      (grassmannPolarization hk).W') : isotropySubspace n k) =
      (isotropyMinusUnit hk (ofLex y)).1 := coe_isotropyMinusEquivW' hk _
  rw [← hx, ← hy, map_mul, mul_apply_eq_comp, TauCeti.spinAction_ι_contract,
    pairingEquiv_isotropyMinusUnit, map_smul, TauCeti.spinAction_ι_wedge,
    LinearMap.smul_apply, mul_smul_comm, smul_smul]
  norm_num

private theorem spinAction_plus_mul_minus_mem_exteriorPower {n k : ℕ} (hk : k ≤ n)
    (u : (grassmannPolarization hk).W) (v : (grassmannPolarization hk).W')
    {d : ℕ} {w : ExteriorAlgebra ℂ (grassmannPolarization hk).W}
    (hw : w ∈ ⋀[ℂ]^d (grassmannPolarization hk).W) :
    TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk)
        (ι (isotropyQuadraticForm n k) u.1 * ι (isotropyQuadraticForm n k) v.1) w ∈
      ⋀[ℂ]^d (grassmannPolarization hk).W := by
  rw [map_mul, mul_apply_eq_comp, TauCeti.spinAction_ι_contract, TauCeti.spinAction_ι_wedge]
  rcases d with _ | d
  · rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ hw, mul_zero]
    exact Submodule.zero_mem _
  · have hc := TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower
      ((grassmannPolarization hk).pairingEquiv v) hw
    rw [ExteriorAlgebra.exteriorPower, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ u) hc

private theorem isotropyBracket_single_left_plus {n k : ℕ} (hk : k ≤ n)
    (r₁ r₂ r : Fin k) (p : Fin (n - k)) :
    isotropyBracket (leviEquivProd hk (Matrix.single r₁ r₂ 1, 0))
        (isotropyPlusUnit hk (r, p)).1 =
      if r₂ = r then (isotropyPlusUnit hk (r₁, p)).1 else 0 := by
  apply Subtype.ext
  rw [coe_isotropyBracket, coe_leviEquivProd_single_left, coe_isotropyPlusUnit,
    Matrix.lie_single_single]
  by_cases h : r₂ = r
  · subst h; simp [rightBlockIndex_ne_castLE]
  · simp [h, Fin.castLE_inj, rightBlockIndex_ne_castLE]

private theorem isotropyBracket_single_left_minus {n k : ℕ} (hk : k ≤ n)
    (r₁ r₂ r : Fin k) (p : Fin (n - k)) :
    isotropyBracket (leviEquivProd hk (Matrix.single r₁ r₂ 1, 0))
        (isotropyMinusUnit hk (r, p)).1 =
      if r = r₁ then -(isotropyMinusUnit hk (r₂, p)).1 else 0 := by
  apply Subtype.ext
  rw [coe_isotropyBracket, coe_leviEquivProd_single_left, coe_isotropyMinusUnit,
    Matrix.lie_single_single]
  by_cases h : r = r₁
  · subst h; simp [castLE_ne_rightBlockIndex]
  · simp [h, Fin.castLE_inj, castLE_ne_rightBlockIndex]

private theorem isotropyBracket_single_right_plus {n k : ℕ} (hk : k ≤ n)
    (p₁ p₂ q : Fin (n - k)) (r : Fin k) :
    isotropyBracket (leviEquivProd hk (0, Matrix.single p₁ p₂ 1))
        (isotropyPlusUnit hk (r, q)).1 =
      if q = p₁ then -(isotropyPlusUnit hk (r, p₂)).1 else 0 := by
  apply Subtype.ext
  rw [coe_isotropyBracket, coe_leviEquivProd_single_right, coe_isotropyPlusUnit,
    Matrix.lie_single_single]
  by_cases h : q = p₁
  · subst h; simp [rightBlockIndex_ne_castLE]
  · simp [h, (rightBlockIndex_injective hk).eq_iff, rightBlockIndex_ne_castLE]

private theorem isotropyBracket_single_right_minus {n k : ℕ} (hk : k ≤ n)
    (p₁ p₂ q : Fin (n - k)) (r : Fin k) :
    isotropyBracket (leviEquivProd hk (0, Matrix.single p₁ p₂ 1))
        (isotropyMinusUnit hk (r, q)).1 =
      if p₂ = q then (isotropyMinusUnit hk (r, p₁)).1 else 0 := by
  apply Subtype.ext
  rw [coe_isotropyBracket, coe_leviEquivProd_single_right, coe_isotropyMinusUnit,
    Matrix.lie_single_single]
  by_cases h : p₂ = q
  · subst h; simp [castLE_ne_rightBlockIndex]
  · simp [h, (rightBlockIndex_injective hk).eq_iff, castLE_ne_rightBlockIndex]

private theorem alphaLie_single_left_eq_bivector {n k : ℕ} (hk : k ≤ n) (r₁ r₂ : Fin k) :
    alphaLie n k (leviEquivProd hk (Matrix.single r₁ r₂ 1, 0)) =
      (1 / 2 : ℂ) • ∑ p : Fin (n - k),
        bivector (isotropyQuadraticForm n k)
          (isotropyPlusUnit hk (r₁, p)).1 (isotropyMinusUnit hk (r₂, p)).1 := by
  let Q := isotropyQuadraticForm n k
  let rhs : quadraticLieSubalgebra Q :=
    ⟨(1 / 2 : ℂ) • ∑ p : Fin (n - k),
        bivector Q (isotropyPlusUnit hk (r₁, p)).1 (isotropyMinusUnit hk (r₂, p)).1,
      Submodule.smul_mem _ _ <|
        Submodule.sum_mem _ fun _ _ ↦ bivector_mem_quadraticLieSubalgebra Q _ _⟩
  have hext : (⟨alphaLie n k (leviEquivProd hk (Matrix.single r₁ r₂ 1, 0)),
      alphaLie_mem_quadraticLieSubalgebra n k _⟩ : quadraticLieSubalgebra Q) = rhs := by
    apply quadraticLieSubalgebra_ext Q (nondegenerate_isotropyQuadraticForm n k)
    intro Y
    obtain ⟨⟨⟨Xp, Ym⟩, z⟩, hY⟩ := (grassmannPolarization hk).decompositionEquiv.surjective Y
    have hz : z = 0 := grassmannPolarization_line_eq_zero hk z
    subst hz
    rw [← hY, TauCeti.SpinPolarizationData.decompositionEquiv_apply, ZeroMemClass.coe_zero,
      add_zero]
    let Xp0 : isotropyPlus n k := (isotropyPlusEquivW hk).symm Xp
    let Ym0 : isotropyMinus n k := (isotropyMinusEquivW' hk).symm Ym
    have hXp_val : (Xp : isotropySubspace n k) = Xp0.1 := (coe_isotropyPlusEquivW_symm hk Xp).symm
    have hYm_val : (Ym : isotropySubspace n k) = Ym0.1 := (coe_isotropyMinusEquivW'_symm hk Ym).symm
    rw [hXp_val, hYm_val]
    conv_lhs => rw [eq_sum_isotropyPlusUnit hk Xp0, eq_sum_isotropyMinusUnit hk Ym0]
    conv_rhs => rw [eq_sum_isotropyPlusUnit hk Xp0, eq_sum_isotropyMinusUnit hk Ym0]
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, map_add, lie_add,
      lie_sum, lie_smul]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ congrArg (_ • ·) ?_
      rcases ofLex x with ⟨r, q⟩
      rw [alphaLie_lie_ι, isotropyBracket_single_left_plus]
      change _ = ⁅(1 / 2 : ℂ) • ∑ p : Fin (n - k), bivector Q _ _, ι Q _⁆
      rw [smul_lie, sum_lie]
      have hterm (p : Fin (n - k)) :
          ⁅bivector Q (isotropyPlusUnit hk (r₁, p)).1 (isotropyMinusUnit hk (r₂, p)).1,
            ι Q (isotropyPlusUnit hk (r, q)).1⁆ =
          if p = q ∧ r₂ = r then (2 : ℂ) • ι Q (isotropyPlusUnit hk (r₁, q)).1 else 0 := by
        rw [bivector_lie_ι, polar_isotropyQuadraticForm, polar_isotropyQuadraticForm,
          isotropyBilinForm_comm n k (isotropyMinusUnit hk (r₂, p)).1,
          isotropyBilinForm_plusUnit_minusUnit]
        have hpp : isotropyBilinForm n k (isotropyPlusUnit hk (r₁, p)).1
            (isotropyPlusUnit hk (r, q)).1 = 0 := by
          have hpol := (grassmannPolarization hk).polar_W_eq_zero
            (isotropyPlusEquivW hk (isotropyPlusUnit hk (r₁, p)))
            (isotropyPlusEquivW hk (isotropyPlusUnit hk (r, q)))
          rw [coe_isotropyPlusEquivW, coe_isotropyPlusEquivW,
            polar_isotropyQuadraticForm] at hpol
          linear_combination hpol / 2
        rw [hpp, mul_zero, zero_smul, sub_zero, map_smul]
        by_cases hpq : p = q <;> by_cases hrr : r₂ = r
        · subst hpq; subst hrr; simp
        · simp [hpq, hrr, Ne.symm hrr]
        · have hne : (r, q) ≠ (r₂, p) := fun h ↦ hpq (Prod.mk.inj h).2.symm
          rw [ite_eq_right hne, mul_zero, zero_smul, ite_eq_right (by tauto)]
        · have hne : (r, q) ≠ (r₂, p) := fun h ↦ hpq (Prod.mk.inj h).2.symm
          rw [ite_eq_right hne, mul_zero, zero_smul, ite_eq_right (by tauto)]
      simp_rw [hterm]
      rw [Finset.sum_eq_single q]
      · by_cases hrr : r₂ = r
        · subst hrr; simp [smul_smul]; rfl
        · simp [hrr]
      · intro p _ hpq; simp [hpq]
      · exact fun h ↦ absurd (Finset.mem_univ q) h
    · refine Finset.sum_congr rfl fun x _ ↦ congrArg (_ • ·) ?_
      change ⁅alphaLie n k _, ι Q (isotropyMinusUnit hk (ofLex x)).1⁆ =
        ⁅(1 / 2 : ℂ) • ∑ p : Fin (n - k), bivector Q _ _,
          ι Q (isotropyMinusUnit hk (ofLex x)).1⁆
      rcases ofLex x with ⟨r, q⟩
      rw [alphaLie_lie_ι, isotropyBracket_single_left_minus, smul_lie, sum_lie]
      have hterm (p : Fin (n - k)) :
          ⁅bivector Q (isotropyPlusUnit hk (r₁, p)).1 (isotropyMinusUnit hk (r₂, p)).1,
            ι Q (isotropyMinusUnit hk (r, q)).1⁆ =
          if p = q ∧ r = r₁ then -(2 : ℂ) • ι Q (isotropyMinusUnit hk (r₂, q)).1 else 0 := by
        rw [bivector_lie_ι, polar_isotropyQuadraticForm, polar_isotropyQuadraticForm,
          isotropyBilinForm_plusUnit_minusUnit]
        have hmm : isotropyBilinForm n k (isotropyMinusUnit hk (r₂, p)).1
            (isotropyMinusUnit hk (r, q)).1 = 0 := by
          have hpol := (grassmannPolarization hk).polar_W'_eq_zero
            (isotropyMinusEquivW' hk (isotropyMinusUnit hk (r₂, p)))
            (isotropyMinusEquivW' hk (isotropyMinusUnit hk (r, q)))
          rw [coe_isotropyMinusEquivW', coe_isotropyMinusEquivW',
            polar_isotropyQuadraticForm] at hpol
          linear_combination hpol / 2
        rw [hmm, mul_zero, zero_smul, zero_sub, map_neg, map_smul, neg_smul]
        by_cases hpq : p = q <;> by_cases hrr : r = r₁
        · subst hpq; subst hrr; simp
        · simp [hpq, hrr, Ne.symm hrr]
        · have hne : (r₁, p) ≠ (r, q) := fun h ↦ hpq (Prod.mk.inj h).2
          rw [ite_eq_right hne, mul_zero, zero_smul, neg_zero, ite_eq_right (by tauto)]
        · have hne : (r₁, p) ≠ (r, q) := fun h ↦ hpq (Prod.mk.inj h).2
          rw [ite_eq_right hne, mul_zero, zero_smul, neg_zero, ite_eq_right (by tauto)]
      simp_rw [hterm]
      rw [Finset.sum_eq_single q]
      · by_cases hrr : r = r₁
        · subst hrr; simp [smul_smul]; rfl
        · simp [hrr]
      · intro p _ hpq; simp [hpq]
      · exact fun h ↦ absurd (Finset.mem_univ q) h
  exact congrArg Subtype.val hext

private theorem alphaLie_single_right_eq_bivector {n k : ℕ} (hk : k ≤ n) (p₁ p₂ : Fin (n - k)) :
    alphaLie n k (leviEquivProd hk (0, Matrix.single p₁ p₂ 1)) =
      -(1 / 2 : ℂ) • ∑ r : Fin k,
        bivector (isotropyQuadraticForm n k)
          (isotropyPlusUnit hk (r, p₂)).1 (isotropyMinusUnit hk (r, p₁)).1 := by
  let Q := isotropyQuadraticForm n k
  let rhs : quadraticLieSubalgebra Q :=
    ⟨-(1 / 2 : ℂ) • ∑ r : Fin k,
        bivector Q (isotropyPlusUnit hk (r, p₂)).1 (isotropyMinusUnit hk (r, p₁)).1,
      Submodule.smul_mem _ _ <|
        Submodule.sum_mem _ fun _ _ ↦ bivector_mem_quadraticLieSubalgebra Q _ _⟩
  have hext : (⟨alphaLie n k (leviEquivProd hk (0, Matrix.single p₁ p₂ 1)),
      alphaLie_mem_quadraticLieSubalgebra n k _⟩ : quadraticLieSubalgebra Q) = rhs := by
    apply quadraticLieSubalgebra_ext Q (nondegenerate_isotropyQuadraticForm n k)
    intro Y
    obtain ⟨⟨⟨Xp, Ym⟩, z⟩, hY⟩ := (grassmannPolarization hk).decompositionEquiv.surjective Y
    have hz : z = 0 := grassmannPolarization_line_eq_zero hk z
    subst hz
    rw [← hY, TauCeti.SpinPolarizationData.decompositionEquiv_apply, ZeroMemClass.coe_zero,
      add_zero]
    let Xp0 : isotropyPlus n k := (isotropyPlusEquivW hk).symm Xp
    let Ym0 : isotropyMinus n k := (isotropyMinusEquivW' hk).symm Ym
    have hXp_val : (Xp : isotropySubspace n k) = Xp0.1 := (coe_isotropyPlusEquivW_symm hk Xp).symm
    have hYm_val : (Ym : isotropySubspace n k) = Ym0.1 := (coe_isotropyMinusEquivW'_symm hk Ym).symm
    rw [hXp_val, hYm_val]
    conv_lhs => rw [eq_sum_isotropyPlusUnit hk Xp0, eq_sum_isotropyMinusUnit hk Ym0]
    conv_rhs => rw [eq_sum_isotropyPlusUnit hk Xp0, eq_sum_isotropyMinusUnit hk Ym0]
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, map_add, lie_add,
      lie_sum, lie_smul]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ congrArg (_ • ·) ?_
      rcases ofLex x with ⟨s, q⟩
      rw [alphaLie_lie_ι, isotropyBracket_single_right_plus]
      change _ = ⁅-(1 / 2 : ℂ) • ∑ r : Fin k, bivector Q _ _, ι Q _⁆
      rw [smul_lie, sum_lie]
      have hterm (r : Fin k) :
          ⁅bivector Q (isotropyPlusUnit hk (r, p₂)).1 (isotropyMinusUnit hk (r, p₁)).1,
            ι Q (isotropyPlusUnit hk (s, q)).1⁆ =
          if r = s ∧ q = p₁ then (2 : ℂ) • ι Q (isotropyPlusUnit hk (s, p₂)).1 else 0 := by
        rw [bivector_lie_ι, polar_isotropyQuadraticForm, polar_isotropyQuadraticForm,
          isotropyBilinForm_comm n k (isotropyMinusUnit hk (r, p₁)).1,
          isotropyBilinForm_plusUnit_minusUnit]
        have hpp : isotropyBilinForm n k (isotropyPlusUnit hk (r, p₂)).1
            (isotropyPlusUnit hk (s, q)).1 = 0 := by
          have hpol := (grassmannPolarization hk).polar_W_eq_zero
            (isotropyPlusEquivW hk (isotropyPlusUnit hk (r, p₂)))
            (isotropyPlusEquivW hk (isotropyPlusUnit hk (s, q)))
          rw [coe_isotropyPlusEquivW, coe_isotropyPlusEquivW,
            polar_isotropyQuadraticForm] at hpol
          linear_combination hpol / 2
        rw [hpp, mul_zero, zero_smul, sub_zero, map_smul]
        by_cases hrs : r = s <;> by_cases hqp : q = p₁
        · subst hrs; subst hqp; simp
        · simp [hrs, hqp]
        · have hne : (s, q) ≠ (r, p₁) := fun h ↦ hrs (Prod.mk.inj h).1.symm
          simp [hrs, hne]
        · have hne : (s, q) ≠ (r, p₁) := fun h ↦ hrs (Prod.mk.inj h).1.symm
          simp [hrs, hqp, hne]
      simp_rw [hterm]
      rw [Finset.sum_eq_single s]
      · by_cases hqp : q = p₁
        · subst hqp; simp [smul_smul]; rfl
        · simp [hqp]
      · intro r _ hrs; simp [hrs]
      · exact fun h ↦ absurd (Finset.mem_univ s) h
    · refine Finset.sum_congr rfl fun x _ ↦ congrArg (_ • ·) ?_
      change ⁅alphaLie n k _, ι Q (isotropyMinusUnit hk (ofLex x)).1⁆ =
        ⁅-(1 / 2 : ℂ) • ∑ r : Fin k, bivector Q _ _, ι Q (isotropyMinusUnit hk (ofLex x)).1⁆
      rcases ofLex x with ⟨s, q⟩
      rw [alphaLie_lie_ι, isotropyBracket_single_right_minus, smul_lie, sum_lie]
      have hterm (r : Fin k) :
          ⁅bivector Q (isotropyPlusUnit hk (r, p₂)).1 (isotropyMinusUnit hk (r, p₁)).1,
            ι Q (isotropyMinusUnit hk (s, q)).1⁆ =
          if r = s ∧ p₂ = q then -(2 : ℂ) • ι Q (isotropyMinusUnit hk (s, p₁)).1 else 0 := by
        rw [bivector_lie_ι, polar_isotropyQuadraticForm, polar_isotropyQuadraticForm,
          isotropyBilinForm_plusUnit_minusUnit]
        have hmm : isotropyBilinForm n k (isotropyMinusUnit hk (r, p₁)).1
            (isotropyMinusUnit hk (s, q)).1 = 0 := by
          have hpol := (grassmannPolarization hk).polar_W'_eq_zero
            (isotropyMinusEquivW' hk (isotropyMinusUnit hk (r, p₁)))
            (isotropyMinusEquivW' hk (isotropyMinusUnit hk (s, q)))
          rw [coe_isotropyMinusEquivW', coe_isotropyMinusEquivW',
            polar_isotropyQuadraticForm] at hpol
          linear_combination hpol / 2
        rw [hmm, mul_zero, zero_smul, zero_sub, map_neg, map_smul, neg_smul]
        by_cases hrs : r = s <;> by_cases hpq : p₂ = q
        · subst hrs; subst hpq; simp
        · simp [hrs, hpq]
        · have hne : (r, p₂) ≠ (s, q) := fun h ↦ hrs (Prod.mk.inj h).1
          simp [hrs, hne]
        · have hne : (r, p₂) ≠ (s, q) := fun h ↦ hrs (Prod.mk.inj h).1
          simp [hrs, hpq, hne]
      simp_rw [hterm]
      rw [Finset.sum_eq_single s]
      · by_cases hpq : p₂ = q
        · subst hpq; simp [smul_smul]; rfl
        · simp [hpq]
      · intro r _ hrs; simp [hrs]
      · exact fun h ↦ absurd (Finset.mem_univ s) h
  exact congrArg Subtype.val hext

private theorem alphaLie_single_left_eq_mul {n k : ℕ} (hk : k ≤ n) (r₁ r₂ : Fin k) :
    alphaLie n k (leviEquivProd hk (Matrix.single r₁ r₂ 1, 0)) =
      (1 / 2 : ℂ) • ∑ p : Fin (n - k),
        ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (r₁, p)).1 *
          ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (r₂, p)).1 -
      (if r₁ = r₂ then ((n - k : ℕ) : ℂ) / 2 else 0) • 1 := by
  rw [alphaLie_single_left_eq_bivector]
  have hbiv (p : Fin (n - k)) :
      bivector (isotropyQuadraticForm n k)
          (isotropyPlusUnit hk (r₁, p)).1 (isotropyMinusUnit hk (r₂, p)).1 =
        ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (r₁, p)).1 *
          ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (r₂, p)).1 -
          (if r₁ = r₂ then (1 : ℂ) else 0) • 1 := by
    rw [ι_mul_ι_eq_bivector_add, polar_isotropyQuadraticForm,
      isotropyBilinForm_plusUnit_minusUnit]
    by_cases h : r₁ = r₂
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [h]
  simp_rw [hbiv, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, smul_add,
    smul_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  by_cases h : r₁ = r₂
  · subst h; simp only [ite_true, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; congr 1; ring
  · simp [h]

private theorem alphaLie_single_right_eq_mul {n k : ℕ} (hk : k ≤ n) (p₁ p₂ : Fin (n - k)) :
    alphaLie n k (leviEquivProd hk (0, Matrix.single p₁ p₂ 1)) =
      -(1 / 2 : ℂ) • ∑ r : Fin k,
        ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (r, p₂)).1 *
          ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (r, p₁)).1 +
      (if p₁ = p₂ then (k : ℂ) / 2 else 0) • 1 := by
  rw [alphaLie_single_right_eq_bivector]
  have hbiv (r : Fin k) :
      bivector (isotropyQuadraticForm n k)
          (isotropyPlusUnit hk (r, p₂)).1 (isotropyMinusUnit hk (r, p₁)).1 =
        ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (r, p₂)).1 *
          ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (r, p₁)).1 -
          (if p₁ = p₂ then (1 : ℂ) else 0) • 1 := by
    rw [ι_mul_ι_eq_bivector_add, polar_isotropyQuadraticForm,
      isotropyBilinForm_plusUnit_minusUnit]
    by_cases h : p₁ = p₂
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · have hne : (r, p₂) ≠ (r, p₁) := fun heq ↦ h (Prod.mk.inj heq).2.symm
      rw [ite_eq_right hne, ite_eq_right h, mul_zero, map_zero, smul_zero, add_zero, zero_smul,
        sub_zero]
  simp_rw [hbiv, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, smul_add,
    smul_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [neg_smul]
  congr 1
  · rw [← neg_smul, neg_neg]
    by_cases h : p₁ = p₂
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, nsmul_eq_mul, one_smul, Algebra.smul_def,
        Algebra.smul_def, mul_one, mul_one, ← map_natCast (algebraMap ℂ _), ← map_mul]
      exact congrArg (algebraMap ℂ _) (by ring)
    · rw [ite_eq_right h, ite_eq_right h, nsmul_eq_mul, zero_smul, mul_zero, smul_zero]

private theorem leviEquivProd_fst_eq_sum {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin k) (Fin k) ℂ) :
    leviEquivProd hk (A, 0) =
      ∑ r₁ : Fin k, ∑ r₂ : Fin k, A r₁ r₂ • leviEquivProd hk (Matrix.single r₁ r₂ 1, 0) := by
  have hA : A = ∑ r₁ : Fin k, ∑ r₂ : Fin k, A r₁ r₂ • Matrix.single r₁ r₂ (1 : ℂ) := by
    ext i j
    rw [Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j] <;> simp +contextual
    · intro r₁ _ hr₁; exact Finset.sum_eq_zero fun r₂ _ ↦ by simp [hr₁]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hp : (A, (0 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)) =
      ∑ r₁ : Fin k, ∑ r₂ : Fin k,
        A r₁ r₂ • (Matrix.single r₁ r₂ (1 : ℂ), (0 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)) := by
    apply Prod.ext
    · simpa [Prod.fst_sum, Prod.smul_fst] using hA
    · simp [Prod.snd_sum]
  conv_lhs => rw [hp]
  rw [map_sum]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ map_smul _ _ _

private theorem leviEquivProd_snd_eq_sum {n k : ℕ} (hk : k ≤ n)
    (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) :
    leviEquivProd hk (0, D) =
      ∑ p₁ : Fin (n - k), ∑ p₂ : Fin (n - k),
        D p₁ p₂ • leviEquivProd hk (0, Matrix.single p₁ p₂ 1) := by
  have hD : D = ∑ p₁ : Fin (n - k), ∑ p₂ : Fin (n - k),
      D p₁ p₂ • Matrix.single p₁ p₂ (1 : ℂ) := by
    ext i j
    rw [Matrix.sum_apply]
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j] <;> simp +contextual
    · intro p₁ _ hp₁; exact Finset.sum_eq_zero fun p₂ _ ↦ by simp [hp₁]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hp : ((0 : Matrix (Fin k) (Fin k) ℂ), D) =
      ∑ p₁ : Fin (n - k), ∑ p₂ : Fin (n - k),
        D p₁ p₂ • ((0 : Matrix (Fin k) (Fin k) ℂ), Matrix.single p₁ p₂ (1 : ℂ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum, Prod.smul_snd] using hD
  conv_lhs => rw [hp]
  rw [map_sum]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun p₂ _ ↦ map_smul _ _ _

private theorem spinModuleEquivExterior_single_left {n k : ℕ} (hk : k ≤ n)
    (r₁ r₂ : Fin k) (m : SpinModule hk) :
    spinModuleEquivExterior hk ⁅leviEquivProd hk (Matrix.single r₁ r₂ 1, 0), m⁆ =
      (1 / 2 : ℂ) • ∑ p : Fin (n - k),
        TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk)
          (ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (r₁, p)).1 *
            ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (r₂, p)).1)
          (spinModuleEquivExterior hk m) -
      (if r₁ = r₂ then ((n - k : ℕ) : ℂ) / 2 else 0) • spinModuleEquivExterior hk m := by
  rw [lie_spinModule_def, spinModuleEquivExterior_cliffordEquivEndSpin_apply,
    alphaLie_single_left_eq_mul, map_sub, map_smul, map_sum, map_smul, map_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    one_apply_eq_self]

private theorem spinModuleEquivExterior_single_right {n k : ℕ} (hk : k ≤ n)
    (p₁ p₂ : Fin (n - k)) (m : SpinModule hk) :
    spinModuleEquivExterior hk ⁅leviEquivProd hk (0, Matrix.single p₁ p₂ 1), m⁆ =
      -(∑ r : Fin k, (1 / 2 : ℂ) •
        TauCeti.spinAction (isotropyQuadraticForm n k) (grassmannPolarization hk)
          (ι (isotropyQuadraticForm n k) (isotropyPlusUnit hk (r, p₂)).1 *
            ι (isotropyQuadraticForm n k) (isotropyMinusUnit hk (r, p₁)).1)
          (spinModuleEquivExterior hk m)) +
      (if p₁ = p₂ then (k : ℂ) / 2 else 0) • spinModuleEquivExterior hk m := by
  rw [lie_spinModule_def, spinModuleEquivExterior_cliffordEquivEndSpin_apply,
    alphaLie_single_right_eq_mul, map_add, neg_smul, map_neg, map_smul, map_sum, map_smul,
    map_one, LinearMap.add_apply, LinearMap.neg_apply]
  refine congrArg (· + _) (congrArg Neg.neg ?_)
  rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]

private theorem lie_single_left_mem_exteriorPower {n k : ℕ} (hk : k ≤ n) (d : ℕ)
    (r₁ r₂ : Fin k) {m : SpinModule hk}
    (hm : spinModuleEquivExterior hk m ∈ ⋀[ℂ]^d (grassmannPolarization hk).W) :
    spinModuleEquivExterior hk ⁅leviEquivProd hk (Matrix.single r₁ r₂ 1, 0), m⁆ ∈
      ⋀[ℂ]^d (grassmannPolarization hk).W := by
  rw [spinModuleEquivExterior_single_left]
  refine sub_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ ↦ ?_))
    (Submodule.smul_mem _ _ hm)
  rw [← coe_isotropyPlusEquivW hk (isotropyPlusUnit hk (r₁, p)),
    ← coe_isotropyMinusEquivW' hk (isotropyMinusUnit hk (r₂, p))]
  exact spinAction_plus_mul_minus_mem_exteriorPower hk _ _ hm

private theorem lie_single_right_mem_exteriorPower {n k : ℕ} (hk : k ≤ n) (d : ℕ)
    (p₁ p₂ : Fin (n - k)) {m : SpinModule hk}
    (hm : spinModuleEquivExterior hk m ∈ ⋀[ℂ]^d (grassmannPolarization hk).W) :
    spinModuleEquivExterior hk ⁅leviEquivProd hk (0, Matrix.single p₁ p₂ 1), m⁆ ∈
      ⋀[ℂ]^d (grassmannPolarization hk).W := by
  rw [spinModuleEquivExterior_single_right]
  refine add_mem (neg_mem (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ hm)
  rw [← coe_isotropyPlusEquivW hk (isotropyPlusUnit hk (r, p₂)),
    ← coe_isotropyMinusEquivW' hk (isotropyMinusUnit hk (r, p₁))]
  exact spinAction_plus_mul_minus_mem_exteriorPower hk _ _ hm

private theorem lie_leviEquivProd_mem_exteriorPower {n k : ℕ} (hk : k ≤ n) (d : ℕ)
    (X : leviSubalgebra n k) {m : SpinModule hk}
    (hm : spinModuleEquivExterior hk m ∈ ⋀[ℂ]^d (grassmannPolarization hk).W) :
    spinModuleEquivExterior hk ⁅X, m⁆ ∈ ⋀[ℂ]^d (grassmannPolarization hk).W := by
  obtain ⟨⟨A, D⟩, rfl⟩ := (leviEquivProd hk).surjective X
  have hsplit : (A, D) = (A, 0) + (0, D) := by simp
  change spinModuleEquivExterior hk ⁅(leviEquivProd hk : _) (A, D), m⁆ ∈ _
  rw [hsplit, map_add, add_lie, map_add]
  refine add_mem ?_ ?_
  · rw [leviEquivProd_fst_eq_sum]
    simp_rw [sum_lie, smul_lie, map_sum, map_smul]
    exact Submodule.sum_mem _ fun r₁ _ ↦ Submodule.sum_mem _ fun r₂ _ ↦
      Submodule.smul_mem _ _ (lie_single_left_mem_exteriorPower hk d r₁ r₂ hm)
  · rw [leviEquivProd_snd_eq_sum]
    simp_rw [sum_lie, smul_lie, map_sum, map_smul]
    exact Submodule.sum_mem _ fun p₁ _ ↦ Submodule.sum_mem _ fun p₂ _ ↦
      Submodule.smul_mem _ _ (lie_single_right_mem_exteriorPower hk d p₁ p₂ hm)

/-- The `d`-th exterior power `⋀^d 𝔭⁺` inside `SpinModule hk` as a `𝔨`-submodule. -/
noncomputable def spinExteriorPower {n k : ℕ} (hk : k ≤ n) (d : ℕ) :
    LieSubmodule ℂ (leviSubalgebra n k) (SpinModule hk) where
  toSubmodule :=
    (⋀[ℂ]^d (grassmannPolarization hk).W).comap (spinModuleEquivExterior hk).toLinearMap
  lie_mem {_ _} hm := lie_leviEquivProd_mem_exteriorPower hk d _ hm

@[simp, grind =] theorem mem_spinExteriorPower_iff {n k : ℕ} {hk : k ≤ n} {d : ℕ}
    {s : SpinModule hk} :
    s ∈ spinExteriorPower hk d ↔
      spinModuleEquivExterior hk s ∈ ⋀[ℂ]^d (grassmannPolarization hk).W := Iff.rfl

/-- `spinHighestWeightVector hk lam` lies in the `|λ|`-th exterior power `⋀^|λ| 𝔭⁺`. -/
theorem spinHighestWeightVector_mem_exteriorPower {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    spinHighestWeightVector hk lam ∈ spinExteriorPower hk lam.1.card := by
  have hmem := exteriorAlgebra_basis_mem_exteriorPower
    (M := (grassmannPolarization hk).W) (isotropyPlusBasisW hk) (rightJustifiedCells lam)
  rw [card_rightJustifiedCells] at hmem
  rw [mem_spinExteriorPower_iff, spinHighestWeightVector, LinearEquiv.apply_symm_apply]
  exact hmem

private theorem lie_single_left_basis {n k : ℕ} (hk : k ≤ n) (r₁ r₂ : Fin k)
    (s : Finset (Lex (Fin k × Fin (n - k)))) :
    spinModuleEquivExterior hk
        ⁅leviEquivProd hk (Matrix.single r₁ r₂ 1, 0),
          (spinModuleEquivExterior hk).symm ((isotropyPlusBasisW hk).ExteriorAlgebra s)⁆ =
      (∑ p : Fin (n - k),
        ExteriorAlgebra.ι ℂ (isotropyPlusBasisW hk (toLex (r₁, p))) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (grassmannPolarization hk).W))
            ((isotropyPlusBasisW hk).coord (toLex (r₂, p)))
            ((isotropyPlusBasisW hk).ExteriorAlgebra s)) -
      (if r₁ = r₂ then ((n - k : ℕ) : ℂ) / 2 else 0) •
        (isotropyPlusBasisW hk).ExteriorAlgebra s := by
  rw [spinModuleEquivExterior_single_left, LinearEquiv.apply_symm_apply, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 := spinAction_plus_mul_minus_basis hk (toLex (r₁, p)) (toLex (r₂, p)) s
  simpa using h1

private theorem lie_single_right_basis {n k : ℕ} (hk : k ≤ n) (p₁ p₂ : Fin (n - k))
    (s : Finset (Lex (Fin k × Fin (n - k)))) :
    spinModuleEquivExterior hk
        ⁅leviEquivProd hk (0, Matrix.single p₁ p₂ 1),
          (spinModuleEquivExterior hk).symm ((isotropyPlusBasisW hk).ExteriorAlgebra s)⁆ =
      -(∑ r : Fin k,
        ExteriorAlgebra.ι ℂ (isotropyPlusBasisW hk (toLex (r, p₂))) *
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (grassmannPolarization hk).W))
            ((isotropyPlusBasisW hk).coord (toLex (r, p₁)))
            ((isotropyPlusBasisW hk).ExteriorAlgebra s)) +
      (if p₁ = p₂ then (k : ℂ) / 2 else 0) •
        (isotropyPlusBasisW hk).ExteriorAlgebra s := by
  rw [spinModuleEquivExterior_single_right, LinearEquiv.apply_symm_apply]
  refine congrArg (· + _) (congrArg Neg.neg ?_)
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 := spinAction_plus_mul_minus_basis hk (toLex (r, p₂)) (toLex (r, p₁)) s
  simpa using h1

/-- Diagonal `𝔤𝔩ₖ`-weight action on `spinHighestWeightVector`. -/
@[grind =] theorem lie_leviEquivProd_single_left_self_spinHighestWeightVector {n k : ℕ}
    (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k) :
    ⁅leviEquivProd hk (Matrix.single r r 1, 0), spinHighestWeightVector hk lam⁆ =
      spinRowWeight n k lam r • spinHighestWeightVector hk lam := by
  apply (spinModuleEquivExterior hk).injective
  rw [map_smul, spinHighestWeightVector, lie_single_left_basis, LinearEquiv.apply_symm_apply]
  simp_rw [TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis, ite_true]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_filter_fst_rightJustifiedCells, ← Nat.cast_smul_eq_nsmul ℂ, ← sub_smul,
    spinRowWeight_apply]

/-- Diagonal `𝔤𝔩ₙ₋ₖ`-weight action on `spinHighestWeightVector`. -/
@[grind =] theorem lie_leviEquivProd_single_right_self_spinHighestWeightVector {n k : ℕ}
    (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) (p : Fin (n - k)) :
    ⁅leviEquivProd hk (0, Matrix.single p p 1), spinHighestWeightVector hk lam⁆ =
      spinColWeight n k lam p • spinHighestWeightVector hk lam := by
  apply (spinModuleEquivExterior hk).injective
  rw [map_smul, spinHighestWeightVector, lie_single_right_basis, LinearEquiv.apply_symm_apply]
  simp_rw [TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis, ite_true]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_filter_snd_rightJustifiedCells, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, ← add_smul,
    spinColWeight_apply]
  congr 1; ring

/-- Upper-triangular `𝔤𝔩ₖ`-raising operators annihilate `spinHighestWeightVector`. -/
@[grind =] theorem lie_leviEquivProd_single_left_spinHighestWeightVector_eq_zero_of_lt
    {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) {r₁ r₂ : Fin k}
    (hr : r₁ < r₂) :
    ⁅leviEquivProd hk (Matrix.single r₁ r₂ 1, 0), spinHighestWeightVector hk lam⁆ = 0 := by
  apply (spinModuleEquivExterior hk).injective
  rw [map_zero, spinHighestWeightVector, lie_single_left_basis, ite_eq_right hr.ne, zero_smul,
    sub_zero]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs with hp
  · have hp1 : toLex (r₁, p) ∈ rightJustifiedCells lam := by
      rw [mem_rightJustifiedCells_iff] at hp ⊢
      have hle := lam.1.rowLen_anti r₁ r₂ hr.le; omega
    have hne : toLex (r₁, p) ≠ toLex (r₂, p) := fun h ↦ hr.ne (Prod.mk.inj (toLex_inj.mp h)).1
    rw [mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis,
      ite_eq_left (Finset.mem_erase.mpr ⟨hne, hp1⟩), smul_zero]
  · rw [mul_zero]

/-- Upper-triangular `𝔤𝔩ₙ₋ₖ`-raising operators annihilate `spinHighestWeightVector`. -/
@[grind =] theorem lie_leviEquivProd_single_right_spinHighestWeightVector_eq_zero_of_lt
    {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) {p₁ p₂ : Fin (n - k)}
    (hp : p₁ < p₂) :
    ⁅leviEquivProd hk (0, Matrix.single p₁ p₂ 1), spinHighestWeightVector hk lam⁆ = 0 := by
  apply (spinModuleEquivExterior hk).injective
  rw [map_zero, spinHighestWeightVector, lie_single_right_basis, ite_eq_right hp.ne, zero_smul,
    add_zero, neg_eq_zero]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [TauCeti.ExteriorAlgebra.contractLeft_coord_basis]
  split_ifs with hr
  · have hr2 : toLex (r, p₂) ∈ rightJustifiedCells lam := by
      rw [mem_rightJustifiedCells_iff] at hr ⊢; omega
    have hne : toLex (r, p₂) ≠ toLex (r, p₁) := fun h ↦ hp.ne.symm (Prod.mk.inj (toLex_inj.mp h)).2
    rw [mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis,
      ite_eq_left (Finset.mem_erase.mpr ⟨hne, hr2⟩), smul_zero]
  · rw [mul_zero]

/-- The cyclic `𝔨`-submodule `E_λ = U(𝔨) · v_λ ⊆ S` generated by `spinHighestWeightVector`. -/
noncomputable def spinComponent {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    LieSubmodule ℂ (leviSubalgebra n k) (SpinModule hk) :=
  LieSubmodule.lieSpan ℂ (leviSubalgebra n k) {spinHighestWeightVector hk lam}

/-- Unfolds `spinComponent`. -/
theorem spinComponent_def {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    spinComponent hk lam =
      LieSubmodule.lieSpan ℂ (leviSubalgebra n k) {spinHighestWeightVector hk lam} := (rfl)

/-- `spinHighestWeightVector hk lam` belongs to `spinComponent hk lam`. -/
theorem spinHighestWeightVector_mem_spinComponent {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    spinHighestWeightVector hk lam ∈ spinComponent hk lam :=
  LieSubmodule.mem_lieSpan.mpr fun _ hN ↦ hN (Set.mem_singleton _)

/-- `spinComponent hk lam` is contained in the `|λ|`-th exterior power `⋀^|λ| 𝔭⁺`. -/
theorem spinComponent_le_exteriorPower {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    spinComponent hk lam ≤ spinExteriorPower hk lam.1.card :=
  LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
    (spinHighestWeightVector_mem_exteriorPower hk lam))

private theorem exteriorPower_le_span_basis_card {M : Type*} [AddCommGroup M] [Module ℂ M]
    {I : Type*} [LinearOrder I] (b : Module.Basis I ℂ M) :
    ∀ d : ℕ, ⋀[ℂ]^d M ≤
      Submodule.span ℂ {x | ∃ s : Finset I, s.card = d ∧ x = b.ExteriorAlgebra s}
  | 0 => by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]
    refine Submodule.one_le.mpr ?_
    have h0 : b.ExteriorAlgebra ∅ = (1 : ExteriorAlgebra ℂ M) := by
      simp [Module.Basis.ExteriorAlgebra]
    rw [← h0]
    exact Submodule.subset_span ⟨∅, Finset.card_empty, rfl⟩
  | d + 1 => by
    classical
    rw [ExteriorAlgebra.exteriorPower, pow_succ', Submodule.mul_le]
    rintro _ ⟨v, rfl⟩ x hx
    have hx' : x ∈ ⋀[ℂ]^d M := hx
    refine Submodule.span_induction ?_ (by simp)
      (fun u₁ u₂ _ _ ih₁ ih₂ ↦ by rw [mul_add]; exact add_mem ih₁ ih₂)
      (fun c u _ ih ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih)
      (exteriorPower_le_span_basis_card b d hx')
    rintro _ ⟨s, rfl, rfl⟩
    rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, smul_mul_assoc, TauCeti.ExteriorAlgebra.ι_mul_basis]
    split_ifs with hi
    · simp
    · exact Submodule.smul_mem _ _
        (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨insert i s, Finset.card_insert_of_notMem hi, rfl⟩))

/-- Central `𝔤𝔩ₖ`-action `⁅(I_k, 0), m⁆ = (d - k(n - k)/2) • m` on `⋀^d 𝔭⁺`. -/
theorem lie_one_left_mem_exteriorPower {n k : ℕ} (hk : k ≤ n) (d : ℕ)
    {m : SpinModule hk} (hm : m ∈ spinExteriorPower hk d) :
    ⁅leviEquivProd hk (1, 0), m⁆ = ((d : ℂ) - (k : ℂ) * ((n - k : ℕ) : ℂ) / 2) • m := by
  have hmap : leviEquivProd hk (1, 0) =
      ∑ r : Fin k, leviEquivProd hk (Matrix.single r r (1 : ℂ), 0) := by
    have hp : ((1 : Matrix (Fin k) (Fin k) ℂ),
        (0 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)) =
        ∑ r : Fin k, (Matrix.single r r (1 : ℂ), (0 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        ext i j
        rw [Matrix.sum_apply]
        simp_rw [Matrix.single_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single i] <;> simp +contextual
      · simp [Prod.snd_sum]
    rw [hp, map_sum]
  have hbasis (s : Finset (Lex (Fin k × Fin (n - k)))) :
      ⁅leviEquivProd hk (1, 0),
          (spinModuleEquivExterior hk).symm ((isotropyPlusBasisW hk).ExteriorAlgebra s)⁆ =
        ((s.card : ℂ) - (k : ℂ) * ((n - k : ℕ) : ℂ) / 2) •
          (spinModuleEquivExterior hk).symm ((isotropyPlusBasisW hk).ExteriorAlgebra s) := by
    apply (spinModuleEquivExterior hk).injective
    rw [hmap, sum_lie, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    simp_rw [lie_single_left_basis, TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis,
      ite_true, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, ← sub_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_assoc]
    congr 1
    rw [← Nat.cast_sum]; congr 1
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Lex (Fin k × Fin (n - k)) ↦ (ofLex x).1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.card_bij (fun p _ ↦ toLex (r, p)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨hp, rfl⟩
    · intro p₁ _ p₂ _ h; exact (Prod.mk.inj (toLex_inj.mp h)).2
    · intro x hx
      simp only [Finset.mem_filter] at hx
      refine ⟨(ofLex x).2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxr : toLex (r, (ofLex x).2) = x := by rw [← hx.2]; exact toLex_ofLex x
        rw [hxr]; exact hx.1
      · rw [← hx.2]; exact toLex_ofLex x
  rw [mem_spinExteriorPower_iff] at hm
  have hm' := exteriorPower_le_span_basis_card (isotropyPlusBasisW hk) d hm
  suffices h : ∀ x ∈ Submodule.span ℂ
      {x | ∃ s : Finset (Lex (Fin k × Fin (n - k))),
        s.card = d ∧ x = (isotropyPlusBasisW hk).ExteriorAlgebra s},
      ⁅leviEquivProd hk (1, 0), (spinModuleEquivExterior hk).symm x⁆ =
        ((d : ℂ) - (k : ℂ) * ((n - k : ℕ) : ℂ) / 2) • (spinModuleEquivExterior hk).symm x by
    simpa using h (spinModuleEquivExterior hk m) hm'
  intro x hx
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ ihu ihv ↦ by rw [map_add, lie_add, ihu, ihv, smul_add])
    (fun c u _ ih ↦ by rw [map_smul, lie_smul, ih, smul_comm]) hx
  rintro _ ⟨s, rfl, rfl⟩
  exact hbasis s

/-- Central `𝔤𝔩ₙ₋ₖ`-action `⁅(0, I_{n-k}), m⁆ = (-d + (n - k)k/2) • m` on `⋀^d 𝔭⁺`. -/
theorem lie_one_right_mem_exteriorPower {n k : ℕ} (hk : k ≤ n) (d : ℕ)
    {m : SpinModule hk} (hm : m ∈ spinExteriorPower hk d) :
    ⁅leviEquivProd hk (0, 1), m⁆ = (-(d : ℂ) + ((n - k : ℕ) : ℂ) * (k : ℂ) / 2) • m := by
  have hmap : leviEquivProd hk (0, 1) =
      ∑ p : Fin (n - k), leviEquivProd hk (0, Matrix.single p p (1 : ℂ)) := by
    have hp : ((0 : Matrix (Fin k) (Fin k) ℂ),
        (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)) =
        ∑ p : Fin (n - k), ((0 : Matrix (Fin k) (Fin k) ℂ), Matrix.single p p (1 : ℂ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · rw [Prod.snd_sum]
        ext i j
        rw [Matrix.sum_apply]
        simp_rw [Matrix.single_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [hp, map_sum]
  have hbasis (s : Finset (Lex (Fin k × Fin (n - k)))) :
      ⁅leviEquivProd hk (0, 1),
          (spinModuleEquivExterior hk).symm ((isotropyPlusBasisW hk).ExteriorAlgebra s)⁆ =
        (-(s.card : ℂ) + ((n - k : ℕ) : ℂ) * (k : ℂ) / 2) •
          (spinModuleEquivExterior hk).symm ((isotropyPlusBasisW hk).ExteriorAlgebra s) := by
    apply (spinModuleEquivExterior hk).injective
    rw [hmap, sum_lie, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    simp_rw [lie_single_right_basis, TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis,
      ite_true, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, ← add_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
    congr 2
    rw [← Nat.cast_sum]; congr 1
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Lex (Fin k × Fin (n - k)) ↦ (ofLex x).2)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine Finset.card_bij (fun r _ ↦ toLex (r, p)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_filter.mpr ⟨hr, rfl⟩
    · intro r₁ _ r₂ _ h; exact (Prod.mk.inj (toLex_inj.mp h)).1
    · intro x hx
      simp only [Finset.mem_filter] at hx
      refine ⟨(ofLex x).1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxp : toLex ((ofLex x).1, p) = x := by rw [← hx.2]; exact toLex_ofLex x
        rw [hxp]; exact hx.1
      · rw [← hx.2]; exact toLex_ofLex x
  rw [mem_spinExteriorPower_iff] at hm
  have hm' := exteriorPower_le_span_basis_card (isotropyPlusBasisW hk) d hm
  suffices h : ∀ x ∈ Submodule.span ℂ
      {x | ∃ s : Finset (Lex (Fin k × Fin (n - k))),
        s.card = d ∧ x = (isotropyPlusBasisW hk).ExteriorAlgebra s},
      ⁅leviEquivProd hk (0, 1), (spinModuleEquivExterior hk).symm x⁆ =
        (-(d : ℂ) + ((n - k : ℕ) : ℂ) * (k : ℂ) / 2) • (spinModuleEquivExterior hk).symm x by
    simpa using h (spinModuleEquivExterior hk m) hm'
  intro x hx
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ ihu ihv ↦ by rw [map_add, lie_add, ihu, ihv, smul_add])
    (fun c u _ ih ↦ by rw [map_smul, lie_smul, ih, smul_comm]) hx
  rintro _ ⟨s, rfl, rfl⟩
  exact hbasis s

end Papers.arxiv_2411_11663
