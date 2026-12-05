module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David G. Costanzo, Mark L. Lewis, Stefano
   Schmidt, Eyob Tsegaye, Gabe Udell, "Characterizing finite groups whose enhanced power graphs
   have universal vertices", arXiv:2402.06157, https://arxiv.org/abs/2402.06157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.PCriterion
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases

/-!
# Concrete Matrix Model $\widetilde{\mathrm{GL}}_2(3)$ and Structural Invariants

This module constructs the canonical concrete matrix model `TildeGL2Three` of the non-split
group $\widetilde{\mathrm{GL}}_2(3)$ of order $48$ inside $\mathrm{SL}(2, \mathbb{F}_9)$ over
$\mathbb{F}_9 = \mathbb{F}_3[i]/(i^2 + 1)$, establishes its cardinality, solvability, trivial
$2'$-core, non-$2$- and non-$3$-nilpotency, Sylow $2$-subgroup isomorphism types ($Q_{16}$ and
$Q_8$), central alignment $Z(P) = Z(G)$, and the commutator/quotient correspondence with
$\mathrm{GL}(2, 3)$ used for isoclinism and extension recognition.

## Main declarations

- `tildeGL2ThreeSubgroup`, `tildeGL2ThreeSubgroup_def`, `mem_tildeGL2ThreeSubgroup_iff`,
  `TildeGL2Three`, `tildeGL2ThreeEquivGL2Three`: matrix model of $\widetilde{\mathrm{GL}}_2(3)$
  and its $48$-element bijection with $\mathrm{GL}(2, 3)$.
- `natCard_tildeGL2Three`, `natCard_sl2_three`, `natCard_gl2_three`: group orders $48$, $24$, $48$.
- `isSolvable_tildeGL2Three`, `isSolvable_sl2_three`, `piCore_two_compl_tildeGL2Three`,
  `piCore_two_compl_sl2_three`, `not_isPNilpotent_two_tildeGL2Three`,
  `not_isPNilpotent_two_sl2_three`, `not_isPNilpotent_three_tildeGL2Three`: solvability, trivial
  $2'$-cores, and failure of $2$- and $3$-nilpotency.
- `sylow_two_tildeGL2Three_mulEquiv`, `sylow_two_sl2_three_mulEquiv`,
  `map_center_sylow_two_tildeGL2Three`, `map_center_sylow_two_sl2_three`: Sylow $2$-subgroups
  and center alignment.
- `slX0`, `slY0`, `slT0`, `slQ0`, `slToTilde`, `tildeU1`, `glNegOne`, `glU1`,
  `toQuotCenterGL`, `commutator_tildeGL2Three_eq`, `commutator_gl2_three_eq`,
  `commutator_tilde_eq_toGL`: shared structural API for isoclinism and extension recognition.

## Source correspondence

- `main.tex` (Section 2, lines 116, 169).

## Formalization Notes

None.
-/

public section

open scoped MatrixGroups commutatorElement

namespace Papers.arxiv_2402_06157

/-! ### 1. Matrix model `TildeGL2Three` over $\mathbb{F}_9$ and order computation -/

private abbrev F9 := QuadraticAlgebra (ZMod 3) (-1) 0

private lemma omega_sq : (QuadraticAlgebra.omega : F9) ^ 2 = -1 := by
  ext <;> simp [QuadraticAlgebra.omega_pow_two_eq_add]

private lemma zmod3_unit_eq (u : (ZMod 3)ˣ) : u = 1 ∨ u = -1 := by
  revert u; decide

private lemma zmod3_sq_eq_one_iff (x : ZMod 3) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  revert x; decide

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private lemma det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; rfl

private lemma adjugate_re_im_zero {A : Matrix (Fin 2) (Fin 2) F9}
    (h : ∀ i j, (A i j).im = 0) (i j : Fin 2) :
    (Matrix.adjugate A i j).im = 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, h]

private lemma adjugate_re_zero {A : Matrix (Fin 2) (Fin 2) F9}
    (h : ∀ i j, (A i j).re = 0) (i j : Fin 2) :
    (Matrix.adjugate A i j).re = 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, h]

/-- The subgroup $\widetilde{\mathrm{GL}}_2(3) \le \mathrm{SL}(2, \mathbb{F}_9)$ consisting of
determinant-one $2 \times 2$ matrices over $\mathbb{F}_9 = \mathbb{F}_3[i]/(i^2 + 1)$ whose entries
are either all in $\mathbb{F}_3$ or all in $i \mathbb{F}_3$. -/
@[expose]
def tildeGL2ThreeSubgroup :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0)) where
  carrier := {A | (∀ i j, (A i j).im = 0) ∨ (∀ i j, (A i j).re = 0)}
  one_mem' := Or.inl fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  mul_mem' {A B} hA hB := by
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact Or.inl fun i j ↦ by
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    · exact Or.inr fun i j ↦ by
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    · exact Or.inr fun i j ↦ by
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    · exact Or.inl fun i j ↦ by
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  inv_mem' {A} hA := by
    rcases hA with hA | hA
    · exact Or.inl (adjugate_re_im_zero hA)
    · exact Or.inr (adjugate_re_zero hA)

/-- Definitional unfolding of `tildeGL2ThreeSubgroup`. -/
theorem tildeGL2ThreeSubgroup_def :
    (tildeGL2ThreeSubgroup : Set (SL(2, QuadraticAlgebra (ZMod 3) (-1) 0))) =
      {A | (∀ i j, (A i j).im = 0) ∨ (∀ i j, (A i j).re = 0)} :=
  rfl

/-- Membership criterion for `tildeGL2ThreeSubgroup`. -/
@[simp, grind =]
theorem mem_tildeGL2ThreeSubgroup_iff {A : SL(2, QuadraticAlgebra (ZMod 3) (-1) 0)} :
    A ∈ tildeGL2ThreeSubgroup ↔ (∀ i j, (A i j).im = 0) ∨ (∀ i j, (A i j).re = 0) :=
  Iff.rfl

/-- The canonical matrix model of $\widetilde{\mathrm{GL}}_2(3)$ as the subgroup
`↥tildeGL2ThreeSubgroup` of $\mathrm{SL}(2, \mathbb{F}_9)$. -/
@[expose]
def TildeGL2Three : Type := ↥tildeGL2ThreeSubgroup

/-- `Group` instance on `TildeGL2Three`. -/
instance instGroupTildeGL2Three : Group TildeGL2Three :=
  inferInstanceAs (Group ↥tildeGL2ThreeSubgroup)
/-- `DecidableEq` instance on `TildeGL2Three`. -/
instance instDecidableEqTildeGL2Three : DecidableEq TildeGL2Three :=
  inferInstanceAs (DecidableEq ↥tildeGL2ThreeSubgroup)

private noncomputable def toGL2 (A : TildeGL2Three) : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    if h : ∀ i j, (A.1 i j).im = 0 then Matrix.of fun i j ↦ (A.1 i j).re
    else Matrix.of fun i j ↦ (A.1 i j).im
  have hdet : M.det = 1 ∨ M.det = -1 := by
    have hA : (A.1 : Matrix (Fin 2) (Fin 2) F9).det = 1 := A.1.det_coe
    by_cases him : ∀ i j, (A.1 i j).im = 0
    · left
      have hM : M = Matrix.of fun i j ↦ (A.1 i j).re := by dsimp [M]; split_ifs; rfl
      have hre : (A.1 : Matrix (Fin 2) (Fin 2) F9) = (algebraMap (ZMod 3) F9).mapMatrix M := by
        ext i j <;> simp [hM, him]
      have h1 : algebraMap (ZMod 3) F9 M.det = (1 : F9) := by rw [RingHom.map_det, ← hre, hA]
      exact QuadraticAlgebra.algebraMap_injective (h1.trans (map_one _).symm)
    · right
      have hre : ∀ i j, (A.1 i j).re = 0 := (mem_tildeGL2ThreeSubgroup_iff.mp A.2).resolve_left him
      have hM : M = Matrix.of fun i j ↦ (A.1 i j).im := by dsimp [M]; split_ifs; rfl
      have him_eq : (A.1 : Matrix (Fin 2) (Fin 2) F9) =
          (QuadraticAlgebra.omega : F9) • (algebraMap (ZMod 3) F9).mapMatrix M := by
        ext i j <;> simp [hre, hM]
      have hdet_eq : (1 : F9) = - algebraMap (ZMod 3) F9 M.det := by
        calc (1 : F9) = (A.1 : Matrix (Fin 2) (Fin 2) F9).det := hA.symm
          _ = (QuadraticAlgebra.omega : F9) ^ 2 *
              ((algebraMap (ZMod 3) F9).mapMatrix M).det := by
            rw [him_eq, Matrix.det_smul, Fintype.card_fin]
          _ = - algebraMap (ZMod 3) F9 M.det := by rw [omega_sq, RingHom.map_det, neg_one_mul]
      have h1 : algebraMap (ZMod 3) F9 M.det = algebraMap (ZMod 3) F9 (-1) := by
        rw [map_neg (algebraMap (ZMod 3) F9), map_one (algebraMap (ZMod 3) F9),
          ← neg_eq_iff_eq_neg.mp hdet_eq.symm]
      exact QuadraticAlgebra.algebraMap_injective h1
  let d : ZMod 3 := M.det
  have hd_sq : d * d = 1 := by rcases hdet with h | h <;> simp [d, h]
  { val := M
    inv := d • Matrix.adjugate M
    val_inv := by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hd_sq, one_smul]
    inv_val := by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hd_sq, one_smul] }

private lemma toGL2_pos (A : TildeGL2Three) (him : ∀ a b, (A.1 a b).im = 0) :
    (toGL2 A).1 = Matrix.of fun a b ↦ (A.1 a b).re := by
  simp only [toGL2, dite_eq_left_of_eq_true (eq_true him)]

private lemma toGL2_neg (A : TildeGL2Three) (him : ¬ ∀ a b, (A.1 a b).im = 0) :
    (toGL2 A).1 = Matrix.of fun a b ↦ (A.1 a b).im := by
  simp only [toGL2, dite_eq_right_of_eq_false (eq_false him)]

private lemma toGL2_coe_im_zero (A : TildeGL2Three) (him : ∀ i j, (A.1 i j).im = 0) :
    A.1.1 = (algebraMap (ZMod 3) F9).mapMatrix (toGL2 A).1 := by
  rw [toGL2_pos A him]
  ext i j <;> simp [him]

private lemma toGL2_coe_re_zero (A : TildeGL2Three) (him : ¬ ∀ i j, (A.1 i j).im = 0) :
    A.1.1 = (QuadraticAlgebra.omega : F9) • (algebraMap (ZMod 3) F9).mapMatrix (toGL2 A).1 := by
  have hre : ∀ i j, (A.1 i j).re = 0 := (mem_tildeGL2ThreeSubgroup_iff.mp A.2).resolve_left him
  rw [toGL2_neg A him]
  ext i j <;> simp [hre]

private lemma det_toGL2 (A : TildeGL2Three) :
    (toGL2 A).det = 1 ↔ ∀ i j, (A.1 i j).im = 0 := by
  have h10 : (1 : ZMod 3) ≠ -1 := by decide
  constructor
  · intro h
    by_contra him
    have hdet_eq : (1 : F9) = - algebraMap (ZMod 3) F9 (toGL2 A).1.det := by
      calc (1 : F9) = A.1.1.det := A.1.det_coe.symm
        _ = (QuadraticAlgebra.omega : F9) ^ 2 *
            ((algebraMap (ZMod 3) F9).mapMatrix (toGL2 A).1).det := by
          rw [toGL2_coe_re_zero A him, Matrix.det_smul, Fintype.card_fin]
        _ = - algebraMap (ZMod 3) F9 (toGL2 A).1.det := by
          rw [omega_sq, RingHom.map_det, neg_one_mul]
    have hdetM : (toGL2 A).1.det = -1 := QuadraticAlgebra.algebraMap_injective (by
      rw [map_neg (algebraMap (ZMod 3) F9), map_one (algebraMap (ZMod 3) F9)]
      exact (neg_eq_iff_eq_neg.mpr hdet_eq).symm)
    have hval : (toGL2 A).1.det = 1 := congrArg Units.val h
    exact h10 (hval.symm.trans hdetM)
  · intro him
    ext
    have h1 : algebraMap (ZMod 3) F9 (toGL2 A).1.det = (1 : F9) := by
      rw [RingHom.map_det, ← toGL2_coe_im_zero A him, A.1.det_coe]
    exact QuadraticAlgebra.algebraMap_injective (h1.trans (map_one _).symm)

private def ofGL2Mat (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    Matrix (Fin 2) (Fin 2) F9 :=
  if g.det = 1 then (algebraMap (ZMod 3) F9).mapMatrix g.1
  else (QuadraticAlgebra.omega : F9) • (algebraMap (ZMod 3) F9).mapMatrix g.1

private def ofGL2 (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) : TildeGL2Three :=
  ⟨⟨ofGL2Mat g, by
    by_cases hg : g.det = 1
    · simp only [ofGL2Mat, hg, ↓reduceIte]
      rw [← RingHom.map_det, show g.1.det = 1 from congrArg Units.val hg, map_one]
    · have hneg : g.1.det = -1 := by
        rcases zmod3_unit_eq g.det with h | h
        · exact absurd h hg
        · exact congrArg Units.val h
      simp only [ofGL2Mat, hg, ↓reduceIte]
      rw [Matrix.det_smul, Fintype.card_fin, omega_sq, ← RingHom.map_det, hneg, map_neg, map_one,
        neg_one_mul, neg_neg]⟩, by
    by_cases hg : g.det = 1
    · left; intro i j; simp [ofGL2Mat, hg]
    · right; intro i j; simp [ofGL2Mat, hg]⟩

private lemma ofGL2_pos (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (hg : g.det = 1) :
    (ofGL2 g).1.1 = (algebraMap (ZMod 3) F9).mapMatrix g.1 := by
  change ofGL2Mat g = (algebraMap (ZMod 3) F9).mapMatrix g.1
  simp only [ofGL2Mat, hg, ↓reduceIte]

private lemma ofGL2_neg (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (hg : g.det ≠ 1) :
    (ofGL2 g).1.1 = (QuadraticAlgebra.omega : F9) • (algebraMap (ZMod 3) F9).mapMatrix g.1 := by
  change ofGL2Mat g = (QuadraticAlgebra.omega : F9) • (algebraMap (ZMod 3) F9).mapMatrix g.1
  simp only [ofGL2Mat, hg, ↓reduceIte]

/-- Explicit $48$-element bijection between `TildeGL2Three` and $\mathrm{GL}(2, 3)$. -/
noncomputable def tildeGL2ThreeEquivGL2Three :
    TildeGL2Three ≃ Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) where
  toFun := toGL2
  invFun := ofGL2
  left_inv A := by
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    by_cases him : ∀ a b, (A.1 a b).im = 0
    · have hdet : (toGL2 A).det = 1 := (det_toGL2 A).mpr him
      rw [ofGL2_pos _ hdet, toGL2_pos _ him]
      refine QuadraticAlgebra.ext ?_ ?_
      · simp
      · simpa using (him i j).symm
    · have hdet : (toGL2 A).det ≠ 1 := fun h ↦ him ((det_toGL2 A).mp h)
      have hre : ∀ a b, (A.1 a b).re = 0 := (mem_tildeGL2ThreeSubgroup_iff.mp A.2).resolve_left him
      rw [ofGL2_neg _ hdet, toGL2_neg _ him]
      refine QuadraticAlgebra.ext ?_ ?_
      · simpa using (hre i j).symm
      · simp
  right_inv g := by
    ext i j
    by_cases hg : g.det = 1
    · have him : ∀ a b, ((ofGL2 g).1 a b).im = 0 := fun a b ↦ by
        rw [show ((ofGL2 g).1 a b).im = ((ofGL2 g).1.1 a b).im from rfl, ofGL2_pos g hg]
        simp
      rw [toGL2_pos _ him]
      change ((ofGL2 g).1.1 i j).re = g.1 i j
      rw [ofGL2_pos g hg]
      simp
    · have hneg : g.1.det = -1 := by
        rcases zmod3_unit_eq g.det with h | h
        · exact absurd h hg
        · exact congrArg Units.val h
      have hnot_im : ¬ ∀ a b, ((ofGL2 g).1 a b).im = 0 := by
        intro him
        have hzero : (g.1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 0 := by
          ext a b
          have h0 : ((ofGL2 g).1.1 a b).im = 0 := him a b
          rw [ofGL2_neg g hg] at h0
          simpa using h0
        have hd : g.1.det = 0 := by rw [hzero, Matrix.det_zero]
        rw [hneg] at hd
        exact absurd hd (by decide)
      rw [toGL2_neg _ hnot_im]
      change ((ofGL2 g).1.1 i j).im = g.1 i j
      rw [ofGL2_neg g hg]
      simp

/-- `Fintype` instance on `TildeGL2Three`. -/
noncomputable instance instFintypeTildeGL2Three : Fintype TildeGL2Three :=
  Fintype.ofEquiv (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) tildeGL2ThreeEquivGL2Three.symm

/-- Exact cardinality of $\mathrm{SL}(2, 3)$: $|\mathrm{SL}(2, 3)| = 24$. -/
theorem natCard_sl2_three : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  rw [Matrix.SpecialLinearGroup.natCard_fin_two (ZMod 3), Nat.card_zmod]
  decide

/-- Exact cardinality of $\mathrm{GL}(2, 3)$: $|\mathrm{GL}(2, 3)| = 48$. -/
theorem natCard_gl2_three : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 := by
  rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
  decide

/-- Exact cardinality of $\widetilde{\mathrm{GL}}_2(3)$: $|\widetilde{\mathrm{GL}}_2(3)| = 48$. -/
theorem natCard_tildeGL2Three : Nat.card TildeGL2Three = 48 := by
  rw [Nat.card_congr tildeGL2ThreeEquivGL2Three, natCard_gl2_three]

/-! ### 2. Explicit generators, solvability, $2'$-cores, and Sylow $2$-subgroups -/

/-- Standard order-$4$ generator $X_0 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ of
$O_2(\mathrm{SL}(2, 3)) \cong Q_8$. -/
def slX0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨mat2 0 (-1) 1 0, by rw [det_mat2]; decide⟩

/-- Standard order-$4$ generator $Y_0 = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ of
$O_2(\mathrm{SL}(2, 3)) \cong Q_8$. -/
def slY0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨mat2 1 1 1 (-1), by rw [det_mat2]; decide⟩

/-- Standard unipotent order-$3$ element $T_0 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{SL}(2, 3)$. -/
def slT0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) :=
  ⟨mat2 1 1 0 1, by rw [det_mat2]; decide⟩

/-- Matrix entry representation of `slT0`. -/
theorem slT0_val : (slT0 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 1; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `slX0 ^ 4 = 1`. -/
theorem slX0_pow_four : slX0 ^ 4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `slX0 ^ 2 ≠ 1`. -/
theorem slX0_sq_ne_one : slX0 ^ 2 ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : SL(2, ZMod 3) ↦ M 0 0) h
  revert h00; decide

private lemma slY0_sq_eq : slY0 ^ 2 = slX0 ^ 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma slY0_conj_slX0 : slY0 * slX0 * slY0⁻¹ = slX0⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma orderOf_slX0 : orderOf slX0 = 4 := by
  have hdvd : orderOf slX0 ∣ 4 := orderOf_dvd_of_pow_eq_one slX0_pow_four
  have h1 : orderOf slX0 ≠ 1 := fun h ↦ slX0_sq_ne_one (by rw [orderOf_eq_one_iff.mp h]; decide)
  have h2 : orderOf slX0 ≠ 2 := fun h ↦ by
    have hpow : slX0 ^ 2 = slX0 ^ orderOf slX0 := congrArg (slX0 ^ ·) h.symm
    rw [pow_orderOf_eq_one] at hpow
    exact slX0_sq_ne_one hpow
  have hle : orderOf slX0 ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hord : orderOf slX0 <;> simp_all

private lemma slY0_notMem_zpowers_slX0 : slY0 ∉ Subgroup.zpowers slX0 := by
  intro hmem
  have hcomm : slY0 * slX0 = slX0 * slY0 :=
    (Subgroup.mem_zpowers_iff.mp hmem).elim fun k hk ↦ by
      rw [← hk]; exact (Commute.zpow_self slX0 k).eq
  have hsq : slX0 ^ 2 = 1 := by
    have hinv := slY0_conj_slX0
    rw [hcomm, mul_inv_cancel_right] at hinv
    calc slX0 ^ 2 = slX0 * slX0 := sq slX0
      _ = slX0 * slX0⁻¹ := by conv_lhs => rhs; rw [hinv]
      _ = 1 := mul_inv_cancel slX0
  exact slX0_sq_ne_one hsq

/-- `slT0 ^ 3 = 1`. -/
theorem slT0_pow_three : slT0 ^ 3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `orderOf slT0 = 3`. -/
theorem orderOf_slT0 : orderOf slT0 = 3 := by
  have hne : slT0 ≠ 1 := fun h ↦ by
    have h01 := congrArg (fun M : SL(2, ZMod 3) ↦ M 0 1) h
    revert h01; decide
  exact orderOf_eq_prime slT0_pow_three hne

private lemma slT0_conj_slX0 : slT0 * slX0 * slT0⁻¹ = slY0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma slT0_conj_slY0 : slT0 * slY0 * slT0⁻¹ = slX0 * slY0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma sl_commutator_elem_eq :
    ⁅slT0, slY0⁆ = slX0 ∧ ⁅slT0, slX0⁆ * slX0 = slY0 := by
  constructor
  · rw [commutatorElement_def, slT0_conj_slY0, mul_inv_cancel_right]
  · rw [commutatorElement_def, slT0_conj_slX0, inv_mul_cancel_right]

private noncomputable def mulEquivRangeOfInjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective (f.codRestrict f.range fun a ↦ ⟨a, rfl⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

/-- Canonical embedding $\mathrm{SL}(2, 3) \hookrightarrow \widetilde{\mathrm{GL}}_2(3)$ as the
index-$2$ subgroup of matrices with entries in $\mathbb{F}_3$. -/
def slToTilde : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) →* TildeGL2Three :=
  (Matrix.SpecialLinearGroup.map (algebraMap (ZMod 3) F9)).codRestrict tildeGL2ThreeSubgroup
    fun g ↦ Or.inl fun i j ↦ by simp

/-- The embedding `slToTilde` is injective. -/
theorem slToTilde_injective : Function.Injective slToTilde := by
  intro x y h
  ext i j
  have hij : algebraMap (ZMod 3) F9 (x i j) = algebraMap (ZMod 3) F9 (y i j) :=
    congrArg (fun z : TildeGL2Three ↦ z.1 i j) h
  exact QuadraticAlgebra.algebraMap_injective hij

private lemma tilde_coe_mul (A B : TildeGL2Three) : (A * B).1 = A.1 * B.1 := rfl
private lemma tilde_coe_one : (1 : TildeGL2Three).1 = 1 := rfl

private lemma tilde_ext {A B : TildeGL2Three} (h : ∀ i j, A.1.1 i j = B.1.1 i j) : A = B :=
  Subtype.ext (Subtype.ext (Matrix.ext h))

/-- Element $U_1 = i \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix} \in
\widetilde{\mathrm{GL}}_2(3) \setminus \mathrm{SL}(2, 3)$ of order $4$. -/
def tildeU1 : TildeGL2Three :=
  ⟨⟨(QuadraticAlgebra.omega : F9) •
      (algebraMap (ZMod 3) F9).mapMatrix (mat2 (1 : ZMod 3) 0 0 (-1)), by
    rw [Matrix.det_smul, Fintype.card_fin, omega_sq, ← RingHom.map_det, det_mat2,
      show (1 : ZMod 3) * (-1) - 0 * 0 = -1 by decide, map_neg, map_one]; ring⟩,
    Or.inr fun i j ↦ by simp⟩

private def tildeC : TildeGL2Three :=
  ⟨⟨(QuadraticAlgebra.omega : F9) •
      (algebraMap (ZMod 3) F9).mapMatrix (mat2 (1 : ZMod 3) 1 (-1) 1), by
    rw [Matrix.det_smul, Fintype.card_fin, omega_sq, ← RingHom.map_det, det_mat2,
      show (1 : ZMod 3) * 1 - 1 * (-1) = -1 by decide, map_neg, map_one]; ring⟩,
    Or.inr fun i j ↦ by simp⟩

/-- `tildeU1` conjugates `slToTilde slT0` to its inverse. -/
theorem tildeU1_conj_T0 :
    tildeU1 * slToTilde slT0 * tildeU1⁻¹ = (slToTilde slT0)⁻¹ := by
  rw [← map_inv, mul_inv_eq_iff_eq_mul]
  refine tilde_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext (by decide) (by decide)

/-- `tildeU1 ^ 2 = slToTilde (slX0 ^ 2)`. -/
theorem tildeU1_sq_eq_slX0_sq : tildeU1 ^ 2 = slToTilde (slX0 ^ 2) := by
  rw [sq, map_pow, sq]
  refine tilde_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext (by decide) (by decide)

/-- `tildeU1` lies outside the image of `slToTilde`. -/
theorem tildeU1_notMem_slToTilde_range : tildeU1 ∉ slToTilde.range := by
  rintro ⟨s, hs⟩
  have h00 := congrArg (fun z : TildeGL2Three ↦ (z.1.1 0 0).im) hs
  have hs0 : ((slToTilde s).1.1 0 0).im = 0 := by
    change ((algebraMap (ZMod 3) F9) (s 0 0)).im = 0; simp
  have hu0 : (tildeU1.1.1 0 0).im = 1 := by decide
  rw [hs0, hu0] at h00
  exact absurd h00 (by decide)

private lemma tildeC_sq : tildeC ^ 2 = (slToTilde slX0)⁻¹ := by
  rw [← map_inv, sq]; refine tilde_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext (by decide) (by decide)

private lemma tildeC_pow_eight : tildeC ^ 8 = 1 := by
  calc tildeC ^ 8 = (tildeC ^ 2) ^ 4 := by group
    _ = (slToTilde (slX0 ^ 4))⁻¹ := by rw [tildeC_sq, inv_pow, ← map_pow]
    _ = 1 := by rw [slX0_pow_four, map_one, inv_one]

private lemma orderOf_tildeC : orderOf tildeC = 8 := by
  have h4 : tildeC ^ 4 ≠ 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, tildeC_sq, inv_pow, ne_eq, inv_eq_one,
      ← map_pow, ← map_one slToTilde, slToTilde_injective.eq_iff]
    exact slX0_sq_ne_one
  have hdvd : orderOf tildeC ∣ 8 := orderOf_dvd_of_pow_eq_one tildeC_pow_eight
  have hle : orderOf tildeC ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  have h1 : orderOf tildeC ≠ 1 := fun h ↦ h4 (by rw [orderOf_eq_one_iff.mp h, one_pow])
  have h2 : orderOf tildeC ≠ 2 := fun h ↦ h4 (by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← h, pow_orderOf_eq_one, one_pow])
  have h4' : orderOf tildeC ≠ 4 := fun h ↦ h4 (h ▸ pow_orderOf_eq_one tildeC)
  interval_cases hord : orderOf tildeC <;> simp_all

private lemma tildeU1_conj_tildeC : tildeU1 * tildeC * tildeU1⁻¹ = tildeC⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul]; refine tilde_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext (by decide) (by decide)

private lemma tildeU1_sq_eq_tildeC_pow_four : tildeU1 ^ 2 = tildeC ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, tildeC_sq, inv_pow, ← map_pow, ← map_inv,
    show (slX0 ^ 2)⁻¹ = slX0 ^ 2 by ext i j; fin_cases i <;> fin_cases j <;> decide,
    tildeU1_sq_eq_slX0_sq]

private lemma tildeU1_notMem_zpowers_tildeC : tildeU1 ∉ Subgroup.zpowers tildeC := by
  intro hmem
  have hcomm : tildeU1 * tildeC = tildeC * tildeU1 :=
    (Subgroup.mem_zpowers_iff.mp hmem).elim fun k hk ↦ by
      rw [← hk]; exact (Commute.zpow_self tildeC k).eq
  have hinv := tildeU1_conj_tildeC
  rw [hcomm, mul_inv_cancel_right] at hinv
  have h2 : tildeC ^ 2 = 1 := by
    calc tildeC ^ 2 = tildeC * tildeC := sq _
      _ = tildeC * tildeC⁻¹ := by conv_lhs => rhs; exact hinv
      _ = 1 := mul_inv_cancel _
  have h4 : tildeC ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, one_pow]
  have hdvd : orderOf tildeC ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  rw [orderOf_tildeC] at hdvd; exact absurd hdvd (by decide)

/-- The normal Sylow $2$-subgroup $O_2(\mathrm{SL}(2, 3)) = \langle X_0, Y_0 \rangle \cong Q_8$
of $\mathrm{SL}(2, 3)$. -/
def slQ0 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  Subgroup.closure {slX0, slY0}

/-- `slX0 ^ 2 ∈ slQ0`. -/
theorem slX0_sq_mem_slQ0 : slX0 ^ 2 ∈ slQ0 :=
  slQ0.pow_mem (Subgroup.subset_closure (by simp)) 2

/-- `slQ0` is isomorphic to `QuaternionGroup 2` ($Q_8$). -/
theorem slQ0_mulEquiv_q8 : Nonempty (QuaternionGroup 2 ≃* slQ0) := by
  have hpow : slX0 ^ (2 * 2) = 1 := slX0_pow_four
  let φ := QuaternionGroup.liftHom hpow slY0_sq_eq slY0_conj_slX0
  have hinj : Function.Injective φ :=
    QuaternionGroup.liftHom_injective orderOf_slX0 slY0_sq_eq slY0_conj_slX0
      slY0_notMem_zpowers_slX0
  have hrange : φ.range = slQ0 := QuaternionGroup.range_liftHom hpow slY0_sq_eq slY0_conj_slX0
  exact ⟨(mulEquivRangeOfInjective φ hinj).trans (MulEquiv.subgroupCongr hrange)⟩

/-- Exact cardinality of `slQ0`: $|Q_8| = 8$. -/
theorem natCard_slQ0 : Nat.card slQ0 = 8 := by
  obtain ⟨e⟩ := slQ0_mulEquiv_q8
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]

/-- `slQ0` and `Subgroup.zpowers slT0` are disjoint. -/
theorem slQ0_disjoint_zpowers_slT0 : Disjoint slQ0 (Subgroup.zpowers slT0) :=
  Subgroup.disjoint_of_coprime_natCard
    (by rw [natCard_slQ0, Nat.card_zpowers, orderOf_slT0]; decide)

/-- $\mathrm{SL}(2, 3)$ is the join of `slQ0` and $\langle T_0 \rangle$. -/
theorem sl2_three_eq_slQ0_sup_zpowers_slT0 :
    slQ0 ⊔ Subgroup.zpowers slT0 = ⊤ := by
  have hprod : Nat.card ↥(slQ0 ⊔ Subgroup.zpowers slT0) = 24 := by
    have hinj := Subgroup.mul_injective_of_disjoint slQ0_disjoint_zpowers_slT0
    have hf : Function.Injective
        (fun p : slQ0 × Subgroup.zpowers slT0 ↦
          (⟨(p.1 : SL(2, ZMod 3)) * p.2,
            Subgroup.mul_mem_sup p.1.2 p.2.2⟩ : ↥(slQ0 ⊔ Subgroup.zpowers slT0))) :=
      fun a b h ↦ hinj (congrArg Subtype.val h)
    have hge : 24 ≤ Nat.card ↥(slQ0 ⊔ Subgroup.zpowers slT0) := by
      have hc := Nat.card_le_card_of_injective _ hf
      rw [Nat.card_prod, natCard_slQ0, Nat.card_zpowers, orderOf_slT0] at hc
      exact hc
    have hdvd24 : Nat.card ↥(slQ0 ⊔ Subgroup.zpowers slT0) ∣ 24 := by
      rw [← natCard_sl2_three]
      exact Subgroup.card_subgroup_dvd_card _
    exact le_antisymm (Nat.le_of_dvd (by decide) hdvd24) hge
  exact Subgroup.eq_top_of_card_eq _ (hprod.trans natCard_sl2_three.symm)

/-- `slQ0` is normal in $\mathrm{SL}(2, 3)$. -/
theorem slQ0_normal : slQ0.Normal := by
  have hsub1 : slQ0 ≤ slQ0.comap (MulAut.conj slT0).toMonoidHom := by
    rw [slQ0, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · change slT0 * slX0 * slT0⁻¹ ∈ slQ0
      rw [slT0_conj_slX0]
      exact Subgroup.subset_closure (by simp)
    · change slT0 * slY0 * slT0⁻¹ ∈ slQ0
      rw [slT0_conj_slY0]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
  have hsub2 : slQ0 ≤ slQ0.comap (MulAut.conj slT0⁻¹).toMonoidHom := by
    rw [slQ0, Subgroup.closure_le]
    have hx_inv : slT0⁻¹ * slX0 * slT0⁻¹⁻¹ = slX0 * slY0 := by
      rw [inv_inv]; ext i j; fin_cases i <;> fin_cases j <;> decide
    have hy_inv : slT0⁻¹ * slY0 * slT0⁻¹⁻¹ = slX0 := by
      rw [inv_inv]; ext i j; fin_cases i <;> fin_cases j <;> decide
    rintro x (rfl | rfl)
    · change slT0⁻¹ * slX0 * slT0⁻¹⁻¹ ∈ slQ0
      rw [hx_inv]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))
    · change slT0⁻¹ * slY0 * slT0⁻¹⁻¹ ∈ slQ0
      rw [hy_inv]
      exact Subgroup.subset_closure (by simp)
  have hT0_norm : slT0 ∈ Subgroup.normalizer (slQ0 : Set (SL(2, ZMod 3))) := by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    refine ⟨fun hg ↦ hsub1 hg, fun hg ↦ ?_⟩
    have h1 : slT0⁻¹ * (slT0 * g * slT0⁻¹) * slT0⁻¹⁻¹ ∈ slQ0 := hsub2 hg
    have hfix : slT0⁻¹ * (slT0 * g * slT0⁻¹) * slT0⁻¹⁻¹ = g := by rw [inv_inv]; group
    exact hfix ▸ h1
  have hle : slQ0 ⊔ Subgroup.zpowers slT0 ≤ Subgroup.normalizer (slQ0 : Set (SL(2, ZMod 3))) :=
    sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hT0_norm)
  exact Subgroup.normalizer_eq_top_iff.mp
    (top_le_iff.mp (sl2_three_eq_slQ0_sup_zpowers_slT0 ▸ hle))

/-- $\mathrm{SL}(2, 3)$ is solvable. -/
theorem isSolvable_sl2_three :
    Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  have : slQ0.Normal := slQ0_normal
  have h2 : IsPGroup 2 slQ0 := IsPGroup.of_card (n := 3) (by rw [natCard_slQ0]; decide)
  have : Group.IsNilpotent slQ0 := h2.isNilpotent
  have hQ_solv : Group.IsSolvable slQ0 := inferInstance
  have hquot_card : Nat.card (SL(2, ZMod 3) ⧸ slQ0) = 3 := by
    rw [← Subgroup.index_eq_card]
    have hmul := slQ0.card_mul_index
    rw [natCard_slQ0, natCard_sl2_three] at hmul
    omega
  have : IsCyclic (SL(2, ZMod 3) ⧸ slQ0) :=
    @isCyclic_of_prime_card _ _ 3 ⟨Nat.prime_three⟩ hquot_card
  exact (Group.isSolvable_iff_subgroup_quotient slQ0).mpr ⟨hQ_solv, inferInstance⟩

/-- $\widetilde{\mathrm{GL}}_2(3)$ is solvable. -/
theorem isSolvable_tildeGL2Three : Group.IsSolvable TildeGL2Three := by
  have hcardS : Nat.card slToTilde.range = 24 := by
    rw [← Nat.card_congr (mulEquivRangeOfInjective slToTilde slToTilde_injective).toEquiv,
      natCard_sl2_three]
  have hidx : slToTilde.range.index = 2 := by
    have hmul := slToTilde.range.card_mul_index
    rw [hcardS, natCard_tildeGL2Three] at hmul; omega
  have : slToTilde.range.Normal := Subgroup.normal_of_index_eq_two hidx
  have hS_solv : Group.IsSolvable slToTilde.range := by
    let _ : Group.IsSolvable (SL(2, ZMod 3)) := isSolvable_sl2_three
    exact Group.isSolvable_of_surjective (f := slToTilde.rangeRestrict)
      (MonoidHom.rangeRestrict_surjective slToTilde)
  have hQ_card : Nat.card (TildeGL2Three ⧸ slToTilde.range) = 2 := by
    rwa [← Subgroup.index_eq_card]
  have : IsCyclic (TildeGL2Three ⧸ slToTilde.range) :=
    @isCyclic_of_prime_card _ _ 2 ⟨Nat.prime_two⟩ hQ_card
  exact (Group.isSolvable_iff_subgroup_quotient slToTilde.range).mpr ⟨hS_solv, inferInstance⟩

/-- `Group.IsSolvable` instance on `TildeGL2Three`. -/
instance instIsSolvableTildeGL2Three : Group.IsSolvable TildeGL2Three := isSolvable_tildeGL2Three

private lemma scalar_of_commute_elementary {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R)
    (h1 : A * mat2 (1 : R) 1 0 1 = mat2 (1 : R) 1 0 1 * A)
    (h2 : A * mat2 (1 : R) 0 1 1 = mat2 (1 : R) 0 1 1 * A) :
    A 1 0 = 0 ∧ A 0 1 = 0 ∧ A 0 0 = A 1 1 := by
  have h10 : (A * mat2 (1 : R) 1 0 1) 1 1 = (mat2 (1 : R) 1 0 1 * A) 1 1 :=
    congrFun (congrFun h1 1) 1
  have h01 : (A * mat2 (1 : R) 1 0 1) 0 1 = (mat2 (1 : R) 1 0 1 * A) 0 1 :=
    congrFun (congrFun h1 0) 1
  have h00 : (A * mat2 (1 : R) 0 1 1) 0 0 = (mat2 (1 : R) 0 1 1 * A) 0 0 :=
    congrFun (congrFun h2 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2, Matrix.of_apply] at h10 h01 h00
  have hc : A 1 0 = 0 := by linear_combination h10
  have hb : A 0 1 = 0 := by linear_combination h00
  have had : A 0 0 = A 1 1 := by rw [hb] at h01; linear_combination h01
  exact ⟨hc, hb, had⟩

private lemma mem_center_sl2_three_iff (A : SL(2, ZMod 3)) :
    A ∈ Subgroup.center (SL(2, ZMod 3)) ↔ A = 1 ∨ A = slX0 ^ 2 := by
  have hneg1 : slX0 ^ 2 = ⟨mat2 (-1 : ZMod 3) 0 0 (-1), by rw [det_mat2]; decide⟩ := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  constructor
  · intro hA
    have h1 : A * slT0 = slT0 * A := (Subgroup.mem_center_iff.mp hA slT0).symm
    let slT0' : SL(2, ZMod 3) := ⟨mat2 1 0 1 1, by rw [det_mat2]; decide⟩
    have h2 : A * slT0' = slT0' * A := (Subgroup.mem_center_iff.mp hA slT0').symm
    obtain ⟨hc, hb, had⟩ := scalar_of_commute_elementary A.1
      (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    have hdet := A.det_coe
    rw [Matrix.det_fin_two, had, hb, hc, mul_zero, sub_zero, ← pow_two] at hdet
    rcases (zmod3_sq_eq_one_iff (A 1 1)).mp hdet with h0 | h0
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, had, hb, hc]
    · right; rw [hneg1]; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, had, hb, hc, mat2]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff, hneg1]
      intro g
      apply Subtype.ext; ext i j
      change (g.1 * mat2 (-1 : ZMod 3) 0 0 (-1)) i j =
        (mat2 (-1 : ZMod 3) 0 0 (-1) * g.1) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2]

/-- Membership characterization for $Z(\widetilde{\mathrm{GL}}_2(3))$. -/
theorem mem_center_tildeGL2Three_iff (A : TildeGL2Three) :
    A ∈ Subgroup.center TildeGL2Three ↔ A = 1 ∨ A = slToTilde (slX0 ^ 2) := by
  have hneg1 : (slToTilde (slX0 ^ 2)).1.1 = mat2 (-1 : F9) 0 0 (-1) := by
    ext i j <;> fin_cases i <;> fin_cases j <;> decide
  constructor
  · intro hA
    let t1 : TildeGL2Three := slToTilde slT0
    let t2 : TildeGL2Three := slToTilde ⟨mat2 1 0 1 1, by rw [det_mat2]; decide⟩
    have ht1 : t1.1.1 = mat2 (1 : F9) 1 0 1 := by ext i j <;> fin_cases i <;> fin_cases j <;> decide
    have ht2 : t2.1.1 = mat2 (1 : F9) 0 1 1 := by ext i j <;> fin_cases i <;> fin_cases j <;> decide
    have h1m : A.1.1 * mat2 (1 : F9) 1 0 1 = mat2 (1 : F9) 1 0 1 * A.1.1 := by
      simpa [tilde_coe_mul, ht1] using congrArg (fun z : TildeGL2Three ↦ z.1.1)
        (Subgroup.mem_center_iff.mp hA t1).symm
    have h2m : A.1.1 * mat2 (1 : F9) 0 1 1 = mat2 (1 : F9) 0 1 1 * A.1.1 := by
      simpa [tilde_coe_mul, ht2] using congrArg (fun z : TildeGL2Three ↦ z.1.1)
        (Subgroup.mem_center_iff.mp hA t2).symm
    obtain ⟨hc, hb, had⟩ := scalar_of_commute_elementary A.1.1 h1m h2m
    have hdet : A.1 0 0 ^ 2 = 1 := by
      have hd := A.1.det_coe
      rwa [Matrix.det_fin_two, ← had, hb, hc, mul_zero, sub_zero, ← pow_two] at hd
    rcases mem_tildeGL2ThreeSubgroup_iff.mp A.2 with him | hre
    · have hsq : (A.1 0 0).re ^ 2 = 1 := by
        simpa [sq, him 0 0, QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re hdet
      rcases (zmod3_sq_eq_one_iff _).mp hsq with h0 | h0
      · left; refine tilde_ext fun i j ↦ ?_
        rw [tilde_coe_one, Matrix.SpecialLinearGroup.coe_one]
        fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext ?_ ?_ <;>
          simp [← had, hb, hc, h0, him 0 0, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      · right; refine tilde_ext fun i j ↦ ?_
        rw [hneg1]; fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext ?_ ?_ <;>
          simp [← had, hb, hc, mat2, h0, him 0 0, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · exfalso
      have hsq : -((A.1 0 0).im ^ 2) = 1 := by
        simpa [sq, hre 0 0, QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re hdet
      have hbad : (A.1 0 0).im ^ 2 = -1 := by simpa using congrArg Neg.neg hsq
      have hne : ∀ x : ZMod 3, x ^ 2 ≠ -1 := by decide
      exact absurd hbad (hne _)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]; intro g; refine tilde_ext fun i j ↦ ?_
      change (g.1.1 * (slToTilde (slX0 ^ 2)).1.1) i j = ((slToTilde (slX0 ^ 2)).1.1 * g.1.1) i j
      rw [hneg1]; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mat2]

private lemma slQ0_centralizer_le :
    Subgroup.centralizer (slQ0 : Set (SL(2, ZMod 3))) ≤ slQ0 := by
  intro A hA
  have hx : A * slX0 = slX0 * A := (hA slX0 (Subgroup.subset_closure (by simp))).symm
  have hy : A * slY0 = slY0 * A := (hA slY0 (Subgroup.subset_closure (by simp))).symm
  have hx10 : (A.1 * slX0.1) 1 0 = (slX0.1 * A.1) 1 0 :=
    congrFun (congrFun (congrArg Subtype.val hx) 1) 0
  have hx00 : (A.1 * slX0.1) 0 0 = (slX0.1 * A.1) 0 0 :=
    congrFun (congrFun (congrArg Subtype.val hx) 0) 0
  have hy00 : (A.1 * slY0.1) 0 0 = (slY0.1 * A.1) 0 0 :=
    congrFun (congrFun (congrArg Subtype.val hy) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, slX0, slY0, mat2, Matrix.of_apply]
    at hx10 hx00 hy00
  have hbc : A 0 1 = -A 1 0 := by linear_combination hx00
  have had : A 1 1 = A 0 0 := by linear_combination hx10
  have hb0 : A 0 1 = 0 := by
    have h2 : (2 : ZMod 3) * A 0 1 = 0 := by linear_combination hy00 + hbc
    have hu : IsUnit (2 : ZMod 3) := by decide
    exact hu.mul_right_eq_zero.mp h2
  have hc0 : A 1 0 = 0 := by
    have : -A 1 0 = 0 := hbc ▸ hb0
    exact neg_eq_zero.mp this
  have hdet := A.det_coe
  rw [Matrix.det_fin_two, had, hb0, hc0, mul_zero, sub_zero, ← pow_two] at hdet
  rcases (zmod3_sq_eq_one_iff (A 0 0)).mp hdet with h1 | hm1
  · have hA1 : A = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1, had, hb0, hc0]
    exact hA1 ▸ slQ0.one_mem
  · have hAm1 : A = slX0 ^ 2 := by
      have hsq : slX0 ^ 2 = ⟨mat2 (-1 : ZMod 3) 0 0 (-1), by rw [det_mat2]; decide⟩ := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [hsq]; ext i j; fin_cases i <;> fin_cases j <;> simp [hm1, had, hb0, hc0, mat2]
    exact hAm1 ▸ slX0_sq_mem_slQ0

/-- In $\mathrm{SL}(2, 3)$, the $2'$-core $O_{2'}(\mathrm{SL}(2, 3))$ is trivial. -/
theorem piCore_two_compl_sl2_three :
    Subgroup.piCore ({2}ᶜ : Set ℕ) (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = ⊥ := by
  let O := Subgroup.piCore ({2}ᶜ : Set ℕ) (SL(2, ZMod 3))
  have hO_pi : IsPiGroup ({2}ᶜ : Set ℕ) O := Subgroup.isPiGroup_piCore _ _
  have hQ_pi : IsPiGroup ({2} : Set ℕ) slQ0 :=
    isPiGroup_singleton_iff_isPGroup.mpr (IsPGroup.of_card (n := 3) (by rw [natCard_slQ0]; decide))
  have hdisj : Disjoint O slQ0 :=
    IsPiGroup.disjoint_of_disjoint (Set.disjoint_compl_left_iff_subset.mpr fun _ h ↦ h) hO_pi hQ_pi
  have : slQ0.Normal := slQ0_normal
  have hcomm := Subgroup.commute_of_normal_of_disjoint O slQ0 inferInstance inferInstance hdisj
  have hle : O ≤ Subgroup.centralizer (slQ0 : Set (SL(2, ZMod 3))) := fun x hx y hy ↦
    (hcomm x y hx hy).eq.symm
  exact eq_bot_iff.mpr fun x hx ↦ Subgroup.disjoint_def.mp hdisj hx (slQ0_centralizer_le (hle hx))

/-- In $\widetilde{\mathrm{GL}}_2(3)$, the $2'$-core $O_{2'}(\widetilde{\mathrm{GL}}_2(3))$ is
trivial. -/
theorem piCore_two_compl_tildeGL2Three :
    Subgroup.piCore ({2}ᶜ : Set ℕ) TildeGL2Three = ⊥ := by
  let O := Subgroup.piCore ({2}ᶜ : Set ℕ) TildeGL2Three
  let eS := mulEquivRangeOfInjective slToTilde slToTilde_injective
  have hcardS : Nat.card slToTilde.range = 24 := by
    rw [← Nat.card_congr eS.toEquiv, natCard_sl2_three]
  have hidx : slToTilde.range.index = 2 := by
    have hmul := slToTilde.range.card_mul_index
    rw [hcardS, natCard_tildeGL2Three] at hmul
    omega
  have : slToTilde.range.Normal := Subgroup.normal_of_index_eq_two hidx
  have hQ_card : Nat.card (TildeGL2Three ⧸ slToTilde.range) = 2 := by
    rwa [← Subgroup.index_eq_card]
  have hQ_pi : IsPiGroup ({2} : Set ℕ) (TildeGL2Three ⧸ slToTilde.range) :=
    isPiGroup_singleton_iff_isPGroup.mpr (IsPGroup.of_card (n := 1) (by rw [hQ_card, pow_one]))
  have hbot : O.map (QuotientGroup.mk' slToTilde.range) = ⊥ := by
    have hsub : Subsingleton ↥(O.map (QuotientGroup.mk' slToTilde.range)) :=
      IsPiGroup.subsingleton_of_disjoint disjoint_compl_left
        ((Subgroup.isPiGroup_piCore _ _).map _) (hQ_pi.to_subgroup _)
    exact eq_bot_iff.mpr fun x hx ↦
      Subgroup.mem_bot.mpr (congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 1))
  have hO_le : O ≤ slToTilde.range := by
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
  let incl : O.subgroupOf slToTilde.range →* O :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hincl : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : O ↦ (z : TildeGL2Three)) h))
  have hO_sub_pi : IsPiGroup ({2}ᶜ : Set ℕ) (O.subgroupOf slToTilde.range) :=
    (Subgroup.isPiGroup_piCore _ _).of_injective incl hincl
  have : (O.subgroupOf slToTilde.range).Normal := Subgroup.normal_subgroupOf
  let O_sl : Subgroup (SL(2, ZMod 3)) := (O.subgroupOf slToTilde.range).map eS.symm.toMonoidHom
  have : O_sl.Normal := Subgroup.Normal.map inferInstance eS.symm.toMonoidHom eS.symm.surjective
  have hle_core : O_sl ≤ Subgroup.piCore ({2}ᶜ : Set ℕ) (SL(2, ZMod 3)) :=
    Subgroup.le_piCore_of_isPiGroup (hO_sub_pi.map eS.symm.toMonoidHom)
  rw [piCore_two_compl_sl2_three, le_bot_iff] at hle_core
  refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
  obtain ⟨y, hy⟩ := hO_le hx
  have hx_range : x ∈ slToTilde.range := ⟨y, hy⟩
  have hx_sub : (⟨x, hx_range⟩ : slToTilde.range) ∈ O.subgroupOf slToTilde.range := hx
  have hx_mem : eS.symm ⟨x, hx_range⟩ ∈ O_sl :=
    Subgroup.mem_map_of_mem eS.symm.toMonoidHom hx_sub
  rw [hle_core, Subgroup.mem_bot] at hx_mem
  have heq : (⟨x, hx_range⟩ : slToTilde.range) = 1 :=
    eS.symm.injective (hx_mem.trans (map_one _).symm)
  exact congrArg Subtype.val heq

private lemma not_isPNilpotent_two_of_piCore_eq_bot {G : Type*} [Group G] [Finite G]
    (hcore : Subgroup.piCore ({2}ᶜ : Set ℕ) G = ⊥) (h3 : 3 ∣ Nat.card G) :
    ¬ Group.IsPNilpotent 2 G := by
  intro h
  have hpQ := Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp h
  have hp := hpQ.of_equiv
    ((QuotientGroup.quotientMulEquivOfEq hcore).trans QuotientGroup.quotientBot)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
  have hdvd : 3 ∣ 2 ^ k := hk ▸ h3
  exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd) (by decide)

/-- $\mathrm{SL}(2, 3)$ is not $2$-nilpotent. -/
theorem not_isPNilpotent_two_sl2_three :
    ¬ Group.IsPNilpotent 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  not_isPNilpotent_two_of_piCore_eq_bot piCore_two_compl_sl2_three
    (by rw [natCard_sl2_three]; decide)

/-- $\widetilde{\mathrm{GL}}_2(3)$ is not $2$-nilpotent. -/
theorem not_isPNilpotent_two_tildeGL2Three :
    ¬ Group.IsPNilpotent 2 TildeGL2Three :=
  not_isPNilpotent_two_of_piCore_eq_bot piCore_two_compl_tildeGL2Three
    (by rw [natCard_tildeGL2Three]; decide)

private def tildeP0 : Subgroup TildeGL2Three :=
  Subgroup.closure {tildeC, tildeU1}

private lemma tildeP0_mulEquiv_q16 : Nonempty (QuaternionGroup 4 ≃* tildeP0) := by
  have hpow : tildeC ^ (2 * 4) = 1 := tildeC_pow_eight
  let φ := QuaternionGroup.liftHom hpow tildeU1_sq_eq_tildeC_pow_four tildeU1_conj_tildeC
  have hinj : Function.Injective φ :=
    QuaternionGroup.liftHom_injective orderOf_tildeC tildeU1_sq_eq_tildeC_pow_four
      tildeU1_conj_tildeC tildeU1_notMem_zpowers_tildeC
  have hrange : φ.range = tildeP0 :=
    QuaternionGroup.range_liftHom hpow tildeU1_sq_eq_tildeC_pow_four tildeU1_conj_tildeC
  exact ⟨(mulEquivRangeOfInjective φ hinj).trans (MulEquiv.subgroupCongr hrange)⟩

private lemma natCard_tildeP0 : Nat.card tildeP0 = 16 := by
  obtain ⟨e⟩ := tildeP0_mulEquiv_q16
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]

private lemma factorization_tildeGL2Three_two :
    (Nat.card TildeGL2Three).factorization 2 = 4 := by
  rw [natCard_tildeGL2Three, show (48 : ℕ) = 2 ^ 4 * 3 from rfl,
    Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp

private lemma factorization_sl2_three_two :
    (Nat.card (SL(2, ZMod 3))).factorization 2 = 3 := by
  rw [natCard_sl2_three, show (24 : ℕ) = 2 ^ 3 * 3 from rfl,
    Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide)]
  simp

/-- Every Sylow $2$-subgroup of $\widetilde{\mathrm{GL}}_2(3)$ is isomorphic to $Q_{16}$
(`QuaternionGroup 4`). -/
theorem sylow_two_tildeGL2Three_mulEquiv (P : Sylow 2 TildeGL2Three) :
    Nonempty (P ≃* QuaternionGroup 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P0 : Sylow 2 TildeGL2Three :=
    Sylow.ofCard tildeP0 (by rw [natCard_tildeP0, factorization_tildeGL2Three_two]; decide)
  obtain ⟨e0⟩ := tildeP0_mulEquiv_q16
  exact ⟨(Sylow.equiv P P0).trans e0.symm⟩

/-- Every Sylow $2$-subgroup of $\mathrm{SL}(2, 3)$ is isomorphic to $Q_8$
(`QuaternionGroup 2`). -/
theorem sylow_two_sl2_three_mulEquiv
    (P : Sylow 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) :
    Nonempty (P ≃* QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P0 : Sylow 2 (SL(2, ZMod 3)) :=
    Sylow.ofCard slQ0 (by rw [natCard_slQ0, factorization_sl2_three_two]; decide)
  obtain ⟨e0⟩ := slQ0_mulEquiv_q8
  exact ⟨(Sylow.equiv P P0).trans e0.symm⟩

private lemma natCard_eq_two_of_mem_iff {G : Type*} [Group G]
    (H : Subgroup G) {z₀ : G} (hz₀ : z₀ ≠ 1) (hmem : ∀ x, x ∈ H ↔ x = 1 ∨ x = z₀) :
    Nat.card H = 2 := by
  classical
  let e : Bool ≃ H :=
    { toFun := fun b ↦ if b then ⟨z₀, (hmem z₀).mpr (Or.inr rfl)⟩ else ⟨1, H.one_mem⟩
      invFun := fun z ↦ decide (z.1 = z₀)
      left_inv := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          exact hz₀.symm
        · simp
      right_inv := fun ⟨z, hz⟩ ↦ by
        rcases (hmem z).mp hz with rfl | rfl
        · simp only [decide_eq_false hz₀.symm, Bool.false_eq_true, ↓reduceIte]
        · simp }
  rw [← Nat.card_congr e]; simp

private lemma map_center_sylow_two_eq {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (hcardZ : Nat.card (Subgroup.center G) = 2) {n : ℕ} (hn : 2 ≤ n)
    (eP : P ≃* QuaternionGroup n) :
    (Subgroup.center P).map (P : Subgroup G).subtype = Subgroup.center G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZ_two : IsPGroup 2 (Subgroup.center G) :=
    IsPGroup.of_card (n := 1) (by rw [hcardZ, pow_one])
  have hZ_le_P : Subgroup.center G ≤ (P : Subgroup G) := hZ_two.le_sylow_of_normal P
  have hZ_le_map : Subgroup.center G ≤ (Subgroup.center P).map (P : Subgroup G).subtype := by
    intro z hz
    refine Subgroup.mem_map.mpr ⟨⟨z, hZ_le_P hz⟩, ?_, rfl⟩
    rw [Subgroup.mem_center_iff]
    exact fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp hz y.1)
  have hcard_map : Nat.card ↥((Subgroup.center P).map (P : Subgroup G).subtype) = 2 := by
    rw [Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective,
      Nat.card_congr (Subgroup.centerCongr eP).toEquiv, QuaternionGroup.natCard_center hn]
  exact (Subgroup.eq_of_le_of_card_ge hZ_le_map (by rw [hcardZ, hcard_map])).symm

/-- For any Sylow $2$-subgroup $P$ of $\widetilde{\mathrm{GL}}_2(3)$,
$Z(P) = Z(\widetilde{\mathrm{GL}}_2(3))$. -/
theorem map_center_sylow_two_tildeGL2Three (P : Sylow 2 TildeGL2Three) :
    (Subgroup.center P).map (P : Subgroup TildeGL2Three).subtype =
      Subgroup.center TildeGL2Three := by
  have hne : slToTilde (slX0 ^ 2) ≠ 1 := fun h ↦
    slX0_sq_ne_one (slToTilde_injective (h.trans (map_one _).symm))
  have hcardZ := natCard_eq_two_of_mem_iff (Subgroup.center TildeGL2Three) hne
    mem_center_tildeGL2Three_iff
  obtain ⟨eP⟩ := sylow_two_tildeGL2Three_mulEquiv P
  exact map_center_sylow_two_eq P hcardZ (by decide) eP

/-- For any Sylow $2$-subgroup $P$ of $\mathrm{SL}(2, 3)$, $Z(P) = Z(\mathrm{SL}(2, 3))$. -/
theorem map_center_sylow_two_sl2_three
    (P : Sylow 2 (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) :
    (Subgroup.center P).map (P : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))).subtype =
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  have hcardZ := natCard_eq_two_of_mem_iff (Subgroup.center (SL(2, ZMod 3))) slX0_sq_ne_one
    mem_center_sl2_three_iff
  obtain ⟨eP⟩ := sylow_two_sl2_three_mulEquiv P
  exact map_center_sylow_two_eq P hcardZ (by decide) eP

private def IsOrthogonalShape (A : Matrix (Fin 2) (Fin 2) F9) : Prop :=
  (A 0 0 = A 1 1 ∧ A 0 1 = -A 1 0) ∨ (A 0 0 = -A 1 1 ∧ A 0 1 = A 1 0)

private lemma isOrthogonalShape_one : IsOrthogonalShape (1 : Matrix (Fin 2) (Fin 2) F9) :=
  Or.inl ⟨rfl, by simp⟩

private lemma isOrthogonalShape_mul {A B : Matrix (Fin 2) (Fin 2) F9}
    (hA : IsOrthogonalShape A) (hB : IsOrthogonalShape B) : IsOrthogonalShape (A * B) := by
  have h00 : (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hA with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hB with ⟨he, hf⟩ | ⟨he, hf⟩
  · left; rw [h00, h11, h01, h10, ha, hb, he, hf]; constructor <;> ring
  · right; rw [h00, h11, h01, h10, ha, hb, he, hf]; constructor <;> ring
  · right; rw [h00, h11, h01, h10, ha, hb, he, hf]; constructor <;> ring
  · left; rw [h00, h11, h01, h10, ha, hb, he, hf]; constructor <;> ring

private lemma isOrthogonalShape_inv {A : SL(2, F9)}
    (hA : IsOrthogonalShape A.1) : IsOrthogonalShape (A⁻¹).1 := by
  have hinv : (A⁻¹).1 = Matrix.adjugate A.1 := rfl
  rw [hinv]
  rcases hA with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left; simp [Matrix.adjugate_fin_two, ha, hb]
  · right; simp [Matrix.adjugate_fin_two, ha, hb]

/-- $\widetilde{\mathrm{GL}}_2(3)$ is not $3$-nilpotent. -/
theorem not_isPNilpotent_three_tildeGL2Three :
    ¬ Group.IsPNilpotent 3 TildeGL2Three := by
  intro h3
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hHall := (Group.isPNilpotent_iff_isHallPiSubgroup_piCore Nat.prime_three).mp h3
  let O := Subgroup.piCore ({3}ᶜ : Set ℕ) TildeGL2Three
  have hO_pi2 : IsPGroup 2 O := by
    rw [← isPiGroup_singleton_iff_isPGroup, isPiGroup_iff_prime_dvd_card]
    intro p hp hdvd
    have hp48 : p ∣ 48 := hdvd.trans (natCard_tildeGL2Three ▸ Subgroup.card_subgroup_dvd_card O)
    have hnot3 : p ≠ 3 := fun hp3 ↦ by
      subst hp3
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := O) 3 hdvd
      exact (hHall.isPiGroup.mem_of_prime_dvd_orderOf (g := x) Nat.prime_three (by rw [hx])) rfl
    have hle : p ≤ 48 := Nat.le_of_dvd (by decide) hp48
    revert hp hp48 hnot3
    interval_cases p <;> decide
  let P0 : Sylow 2 TildeGL2Three :=
    Sylow.ofCard tildeP0 (by rw [natCard_tildeP0, factorization_tildeGL2Three_two]; decide)
  have hO_le_P0 : O ≤ tildeP0 := hO_pi2.le_sylow_of_normal P0
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp ((Group.isPNilpotent_iff_isPGroup_quotient_piCore).mp h3)
  have hmul : Nat.card O * 3 ^ m = 48 := by
    rw [← hm, ← Subgroup.index_eq_card, O.card_mul_index, natCard_tildeGL2Three]
  have hO_card : Nat.card O = 16 := Nat.dvd_antisymm
    (natCard_tildeP0 ▸ Subgroup.card_dvd_of_le hO_le_P0)
    ((Nat.Coprime.pow_right m (by decide : Nat.Coprime 16 3)).dvd_of_dvd_mul_right ⟨3, by omega⟩)
  have hP0_norm : tildeP0.Normal :=
    (Subgroup.eq_of_le_of_card_ge hO_le_P0 (by rw [hO_card, natCard_tildeP0])) ▸ inferInstance
  have hconj := hP0_norm.conj_mem tildeC (Subgroup.subset_closure (by simp)) (slToTilde slT0)
  have hshape : ∀ g ∈ tildeP0, IsOrthogonalShape g.1.1 := fun g hg ↦
    Subgroup.closure_induction (p := fun g _ ↦ IsOrthogonalShape g.1.1)
      (by rintro x (rfl | rfl) <;> [left; right] <;> constructor <;> simp [tildeC, tildeU1, mat2])
      isOrthogonalShape_one (fun _ _ _ _ ha hb ↦ isOrthogonalShape_mul ha hb)
      (fun _ _ ha ↦ isOrthogonalShape_inv ha) hg
  have h00_im : ((slToTilde slT0 * tildeC * (slToTilde slT0)⁻¹).1.1 0 0).im = 0 := by decide
  have h11_im : ((slToTilde slT0 * tildeC * (slToTilde slT0)⁻¹).1.1 1 1).im = -1 := by decide
  rcases hshape _ hconj with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact absurd (congrArg QuadraticAlgebra.im heq) (by rw [h00_im, h11_im]; decide)
  · exact absurd (congrArg QuadraticAlgebra.im heq)
      (by rw [h00_im, QuadraticAlgebra.im_neg, h11_im]; decide)

/-! ### 3. $\mathrm{GL}(2, 3)$ Structural API and Commutator/Quotient Bridge -/

/-- The central involution $-I \in \mathrm{GL}(2, 3)$. -/
def glNegOne : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  Matrix.SpecialLinearGroup.toGL (slX0 ^ 2)

private lemma glNegOne_coe :
    (glNegOne : Matrix (Fin 2) (Fin 2) (ZMod 3)) = mat2 (-1 : ZMod 3) 0 0 (-1) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Matrix entry representation of `glNegOne`. -/
theorem glNegOne_val : (glNegOne : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![-1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `glNegOne ≠ 1`. -/
theorem glNegOne_ne_one : glNegOne ≠ 1 := fun h ↦ by
  have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ↦ g.1 0 0) h
  revert h00; decide

/-- `glNegOne = Matrix.SpecialLinearGroup.toGL (slX0 ^ 2)`. -/
theorem glNegOne_eq_toGL : glNegOne = Matrix.SpecialLinearGroup.toGL (slX0 ^ 2) := by rfl

/-- Reflection element $\mathrm{diag}(1, -1) \in \mathrm{GL}(2, 3)$ of determinant $-1$. -/
def glU1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  ⟨mat2 (1 : ZMod 3) 0 0 (-1), mat2 (1 : ZMod 3) 0 0 (-1),
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

/-- Matrix entry representation of `glU1`. -/
theorem glU1_val : (glU1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `glU1 ^ 2 = 1`. -/
theorem glU1_sq : glU1 ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `glU1.det = -1`. -/
theorem glU1_det : glU1.det = -1 := by
  ext; rw [Matrix.GeneralLinearGroup.val_det_apply]; decide

private lemma eq_one_or_glNegOne_of_scalar (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (h10 : g.1 1 0 = 0) (h01 : g.1 0 1 = 0) (h00 : g.1 0 0 = g.1 1 1) :
    g = 1 ∨ g = glNegOne := by
  have hdet : g.1 0 0 ^ 2 = (g.det : ZMod 3) := by
    have hv : (g.det : ZMod 3) = g.1.det := Matrix.GeneralLinearGroup.val_det_apply g
    rw [hv, Matrix.det_fin_two, ← h00, h01, h10, mul_zero, sub_zero, sq]
  have hnz : g.1 0 0 ^ 2 ≠ 0 := by rw [hdet]; exact g.det.isUnit.ne_zero
  have hsq : ∀ x : ZMod 3, x ^ 2 ≠ 0 → x = 1 ∨ x = -1 := by decide
  rcases hsq _ hnz with h | h
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h, ← h00, h01, h10]
  · right; rw [Units.ext_iff]; ext i j; rw [glNegOne_coe]
    fin_cases i <;> fin_cases j <;> simp [h, ← h00, h01, h10, mat2]

/-- Membership characterization for $Z(\mathrm{GL}(2, 3))$. -/
theorem mem_center_gl2_three_iff (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    g ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) ↔
      g = 1 ∨ g = glNegOne := by
  constructor
  · intro hg
    let t1 := Matrix.SpecialLinearGroup.toGL slT0
    let t2 := Matrix.SpecialLinearGroup.toGL ⟨mat2 (1 : ZMod 3) 0 1 1, by rw [det_mat2]; decide⟩
    obtain ⟨hc, hb, had⟩ := scalar_of_commute_elementary g.1
      (congrArg Units.val (Subgroup.mem_center_iff.mp hg t1).symm)
      (congrArg Units.val (Subgroup.mem_center_iff.mp hg t2).symm)
    exact eq_one_or_glNegOne_of_scalar g hc hb had
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]; intro h; apply Units.ext; ext i j
      change (h.1 * glNegOne.1) i j = (glNegOne.1 * h.1) i j
      rw [glNegOne_coe]; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mat2]

/-- Any scalar matrix in $\mathrm{GL}(2, 3)$ lies in $Z(\mathrm{GL}(2, 3))$. -/
theorem mem_center_gl2_three_of_scalar (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (h10 : g.1 1 0 = 0) (h01 : g.1 0 1 = 0) (h00 : g.1 0 0 = g.1 1 1) :
    g ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
  (mem_center_gl2_three_iff g).mpr (eq_one_or_glNegOne_of_scalar g h10 h01 h00)

/-- The centralizer of `slQ0` in $\mathrm{GL}(2, 3)$ equals $Z(\mathrm{GL}(2, 3))$. -/
theorem centralizer_slQ0_gl2_three (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hcomm : ∀ q ∈ slQ0,
      g * Matrix.SpecialLinearGroup.toGL q = Matrix.SpecialLinearGroup.toGL q * g) :
    g ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) := by
  have hx := congrArg Units.val (hcomm slX0 (Subgroup.subset_closure (by simp)))
  have hy := congrArg Units.val (hcomm slY0 (Subgroup.subset_closure (by simp)))
  have hx10 : (g.1 * slX0.1) 1 0 = (slX0.1 * g.1) 1 0 := congrFun (congrFun hx 1) 0
  have hx00 : (g.1 * slX0.1) 0 0 = (slX0.1 * g.1) 0 0 := congrFun (congrFun hx 0) 0
  have hy00 : (g.1 * slY0.1) 0 0 = (slY0.1 * g.1) 0 0 := congrFun (congrFun hy 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, slX0, slY0, mat2, Matrix.of_apply]
    at hx10 hx00 hy00
  have hbc : g.1 0 1 = -g.1 1 0 := by linear_combination hx00
  have had : g.1 1 1 = g.1 0 0 := by linear_combination hx10
  have hb0 : g.1 0 1 = 0 :=
    (by decide : IsUnit (2 : ZMod 3)).mul_right_eq_zero.mp (by linear_combination hy00 + hbc)
  exact mem_center_gl2_three_of_scalar g (neg_eq_zero.mp (hbc ▸ hb0)) hb0 had.symm

/-- `slQ0` mapped into $\mathrm{GL}(2, 3)$ is normal in $\mathrm{GL}(2, 3)$. -/
theorem slQ0GL_normal : (slQ0.map Matrix.SpecialLinearGroup.toGL).Normal := by
  let K : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :=
    slQ0.map Matrix.SpecialLinearGroup.toGL
  have hsl : Matrix.SpecialLinearGroup.toGL.range ≤
      Subgroup.normalizer (K : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) := by
    rintro _ ⟨s, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨s * q * s⁻¹, slQ0_normal.conj_mem q hq s, by simp [map_mul, map_inv]⟩
    · intro h
      obtain ⟨q, hq, hqe⟩ := Subgroup.mem_map.mp h
      refine ⟨s⁻¹ * q * s, by simpa using slQ0_normal.conj_mem q hq s⁻¹, ?_⟩
      rw [map_mul, map_mul, map_inv, hqe]; group
  have hconj_glU1 : ∀ x ∈ K, glU1 * x * glU1⁻¹ ∈ K := by
    rintro _ ⟨q, hq, rfl⟩
    refine Subgroup.closure_induction (p := fun z _ ↦
      glU1 * Matrix.SpecialLinearGroup.toGL z * glU1⁻¹ ∈ K) ?_ ?_ ?_ ?_ hq
    · rintro z (rfl | rfl)
      · rw [show glU1 * Matrix.SpecialLinearGroup.toGL slX0 * glU1⁻¹ =
            Matrix.SpecialLinearGroup.toGL slX0⁻¹ by
          ext i j; fin_cases i <;> fin_cases j <;> decide]
        exact Subgroup.mem_map_of_mem _ (slQ0.inv_mem (Subgroup.subset_closure (by simp)))
      · rw [show glU1 * Matrix.SpecialLinearGroup.toGL slY0 * glU1⁻¹ =
            Matrix.SpecialLinearGroup.toGL (slX0 * slY0)⁻¹ by
          ext i j; fin_cases i <;> fin_cases j <;> decide]
        exact Subgroup.mem_map_of_mem _ (slQ0.inv_mem (slQ0.mul_mem
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))))
    · simp
    · intro a b _ _ ha hb
      rw [map_mul, show glU1 * (Matrix.SpecialLinearGroup.toGL a *
          Matrix.SpecialLinearGroup.toGL b) * glU1⁻¹ =
        (glU1 * Matrix.SpecialLinearGroup.toGL a * glU1⁻¹) *
          (glU1 * Matrix.SpecialLinearGroup.toGL b * glU1⁻¹) by group]
      exact K.mul_mem ha hb
    · intro a _ ha
      rw [map_inv, show glU1 * (Matrix.SpecialLinearGroup.toGL a)⁻¹ * glU1⁻¹ =
        (glU1 * Matrix.SpecialLinearGroup.toGL a * glU1⁻¹)⁻¹ by group]
      exact K.inv_mem ha
  have hglU1_inv : glU1⁻¹ = glU1 := inv_eq_of_mul_eq_one_right (sq glU1 ▸ glU1_sq)
  have hglU1_norm : glU1 ∈
      Subgroup.normalizer (K : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨hconj_glU1 x, fun hx ↦ ?_⟩
    have hx' := hconj_glU1 _ hx
    rwa [hglU1_inv, show glU1 * (glU1 * x * glU1) * glU1 = x by
      rw [← mul_assoc, ← mul_assoc, ← sq glU1, glU1_sq, one_mul, mul_assoc, ← sq glU1,
        glU1_sq, mul_one]] at hx'
  refine Subgroup.normalizer_eq_top_iff.mp (eq_top_iff.mpr fun g _ ↦ ?_)
  rcases zmod3_unit_eq g.det with hg1 | hg1
  · exact hsl (by
      rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker]; exact hg1)
  · have hdet1 : (glU1 * g).det = 1 := by rw [map_mul, glU1_det, hg1]; decide
    have hmem : glU1 * g ∈
        Subgroup.normalizer (K : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) :=
      hsl (by
        rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker]; exact hdet1)
    have hprod :=
      (Subgroup.normalizer (K : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))).mul_mem
        hglU1_norm hmem
    rwa [← mul_assoc, ← sq glU1, glU1_sq, one_mul] at hprod

private lemma toGL2_inv_coe_im_zero (A : TildeGL2Three) (him : ∀ i j, (A.1 i j).im = 0) :
    (A⁻¹).1.1 = (algebraMap (ZMod 3) F9).mapMatrix ((toGL2 A)⁻¹).1 := by
  have hd : (toGL2 A).1.det = 1 := congrArg Units.val ((det_toGL2 A).mpr him)
  have hinv_GL : ((toGL2 A)⁻¹).1 = Matrix.adjugate (toGL2 A).1 := by
    change (toGL2 A).1.det • Matrix.adjugate (toGL2 A).1 = Matrix.adjugate (toGL2 A).1
    rw [hd, one_smul]
  rw [show (A⁻¹).1.1 = Matrix.adjugate A.1.1 from rfl, hinv_GL, toGL2_coe_im_zero A him]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

private lemma toGL2_inv_coe_re_zero (A : TildeGL2Three) (him : ¬ ∀ i j, (A.1 i j).im = 0) :
    (A⁻¹).1.1 = (-QuadraticAlgebra.omega : F9) •
      (algebraMap (ZMod 3) F9).mapMatrix ((toGL2 A)⁻¹).1 := by
  have hneg : (toGL2 A).1.det = -1 := by
    rcases zmod3_unit_eq (toGL2 A).det with h | h
    · exact absurd h fun hd ↦ him ((det_toGL2 A).mp hd)
    · exact congrArg Units.val h
  have hinv_GL : ((toGL2 A)⁻¹).1 = - Matrix.adjugate (toGL2 A).1 := by
    change (toGL2 A).1.det • Matrix.adjugate (toGL2 A).1 = - Matrix.adjugate (toGL2 A).1
    rw [hneg, neg_one_smul]
  rw [show (A⁻¹).1.1 = Matrix.adjugate A.1.1 from rfl, hinv_GL, toGL2_coe_re_zero A him]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

private lemma toGL2_one : toGL2 (1 : TildeGL2Three) = 1 := by
  ext i j
  rw [toGL2_pos 1 (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)]
  fin_cases i <;> fin_cases j <;> decide

private lemma toGL2_neg_of_omega_mul {A B : TildeGL2Three}
    (hAB : (A * B).1.1 = (QuadraticAlgebra.omega : F9) •
      (algebraMap (ZMod 3) F9).mapMatrix (toGL2 A * toGL2 B).1) :
    toGL2 (A * B) = toGL2 A * toGL2 B := by
  have him : ¬ ∀ i j, ((A * B).1 i j).im = 0 := by
    intro h
    have hzero : (toGL2 A * toGL2 B).1 = 0 := by
      ext i j
      have hi : ((A * B).1.1 i j).im = 0 := h i j
      rw [hAB, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply] at hi
      simpa using hi
    have hd : (toGL2 A * toGL2 B).1.det = 0 := by rw [hzero, Matrix.det_zero]
    rw [← Matrix.GeneralLinearGroup.val_det_apply (toGL2 A * toGL2 B)] at hd
    exact (toGL2 A * toGL2 B).det.isUnit.ne_zero hd
  ext i j; rw [toGL2_neg _ him]
  change ((A * B).1.1 i j).im = (toGL2 A * toGL2 B).1 i j
  rw [hAB, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply]; simp

private lemma toGL2_pos_of_map (A : TildeGL2Three) (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hA : A.1.1 = (algebraMap (ZMod 3) F9).mapMatrix g.1) : toGL2 A = g := by
  have him : ∀ i j, (A.1 i j).im = 0 := fun i j ↦ by
    rw [show (A.1 i j).im = (A.1.1 i j).im from rfl, hA]; simp
  ext i j; rw [toGL2_pos _ him]
  change (A.1.1 i j).re = g.1 i j; rw [hA]; simp

private lemma toGL2_mul_eq_or (A B : TildeGL2Three) :
    toGL2 (A * B) = toGL2 A * toGL2 B ∨ toGL2 (A * B) = glNegOne * (toGL2 A * toGL2 B) := by
  by_cases hA : ∀ i j, (A.1 i j).im = 0 <;> by_cases hB : ∀ i j, (B.1 i j).im = 0
  · refine Or.inl (toGL2_pos_of_map (A * B) (toGL2 A * toGL2 B) ?_)
    rw [tilde_coe_mul, Matrix.SpecialLinearGroup.coe_mul, toGL2_coe_im_zero A hA,
      toGL2_coe_im_zero B hB, Matrix.GeneralLinearGroup.coe_mul, RingHom.map_mul]
  · refine Or.inl (toGL2_neg_of_omega_mul ?_)
    rw [tilde_coe_mul, Matrix.SpecialLinearGroup.coe_mul, toGL2_coe_im_zero A hA,
      toGL2_coe_re_zero B hB, Matrix.mul_smul, Matrix.GeneralLinearGroup.coe_mul, RingHom.map_mul]
  · refine Or.inl (toGL2_neg_of_omega_mul ?_)
    rw [tilde_coe_mul, Matrix.SpecialLinearGroup.coe_mul, toGL2_coe_re_zero A hA,
      toGL2_coe_im_zero B hB, Matrix.smul_mul, Matrix.GeneralLinearGroup.coe_mul, RingHom.map_mul]
  · refine Or.inr (toGL2_pos_of_map (A * B) (glNegOne * (toGL2 A * toGL2 B)) ?_)
    rw [tilde_coe_mul, Matrix.SpecialLinearGroup.coe_mul, toGL2_coe_re_zero A hA,
      toGL2_coe_re_zero B hB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, omega_sq,
      neg_one_smul, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      glNegOne_coe, RingHom.map_mul, RingHom.map_mul]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mat2]

private lemma commutator_tilde_eq_map (g₁ g₂ : TildeGL2Three) :
    ⁅g₁, g₂⁆.1.1 = (algebraMap (ZMod 3) F9).mapMatrix (⁅toGL2 g₁, toGL2 g₂⁆).1 := by
  let s : TildeGL2Three → F9 := fun A ↦
    if ∀ i j, (A.1 i j).im = 0 then 1 else QuadraticAlgebra.omega
  let t : TildeGL2Three → F9 := fun A ↦
    if ∀ i j, (A.1 i j).im = 0 then 1 else -QuadraticAlgebra.omega
  have hst (A : TildeGL2Three) : s A * t A = 1 := by
    by_cases h : ∀ i j, (A.1 i j).im = 0
    · simp [s, t, h]
    · simp only [s, t, h, ↓reduceIte, mul_neg, ← sq, omega_sq, neg_neg]
  have hA (A : TildeGL2Three) :
      A.1.1 = s A • (algebraMap (ZMod 3) F9).mapMatrix (toGL2 A).1 := by
    dsimp only [s]; split_ifs with h
    · rw [one_smul]; exact toGL2_coe_im_zero A h
    · exact toGL2_coe_re_zero A h
  have hAi (A : TildeGL2Three) :
      (A⁻¹).1.1 = t A • (algebraMap (ZMod 3) F9).mapMatrix ((toGL2 A)⁻¹).1 := by
    dsimp only [t]; split_ifs with h
    · rw [one_smul]; exact toGL2_inv_coe_im_zero A h
    · exact toGL2_inv_coe_re_zero A h
  calc ⁅g₁, g₂⁆.1.1
      = g₁.1.1 * g₂.1.1 * (g₁⁻¹).1.1 * (g₂⁻¹).1.1 := rfl
    _ = (s g₁ * s g₂ * t g₁ * t g₂) •
          (algebraMap (ZMod 3) F9).mapMatrix (⁅toGL2 g₁, toGL2 g₂⁆).1 := by
        rw [hA g₁, hA g₂, hAi g₁, hAi g₂]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, commutatorElement_def,
          Matrix.GeneralLinearGroup.coe_mul, RingHom.map_mul]
        congr 1; ring
    _ = (algebraMap (ZMod 3) F9).mapMatrix (⁅toGL2 g₁, toGL2 g₂⁆).1 := by
        rw [show s g₁ * s g₂ * t g₁ * t g₂ = (s g₁ * t g₁) * (s g₂ * t g₂) by ring,
          hst g₁, hst g₂, mul_one, one_smul]

private lemma sl2_three_range_le_commutator {G : Type*} [Group G]
    (f : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) →* G)
    (hT : f slT0 ∈ _root_.commutator G) : f.range ≤ _root_.commutator G := by
  rw [MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap, ← sl2_three_eq_slQ0_sup_zpowers_slT0,
    sup_le_iff]
  refine ⟨?_, Subgroup.zpowers_le.mpr hT⟩
  rw [slQ0, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · change f slX0 ∈ _root_.commutator G
    rw [← sl_commutator_elem_eq.1, map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · change f slY0 ∈ _root_.commutator G
    rw [← sl_commutator_elem_eq.2, map_mul, map_commutatorElement, ← sl_commutator_elem_eq.1,
      map_commutatorElement]
    exact Subgroup.mul_mem _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- The derived subgroup of $\widetilde{\mathrm{GL}}_2(3)$ equals the image of `slToTilde`. -/
theorem commutator_tildeGL2Three_eq :
    _root_.commutator TildeGL2Three = slToTilde.range := by
  have hcardS : Nat.card slToTilde.range = 24 := by
    rw [← Nat.card_congr (mulEquivRangeOfInjective slToTilde slToTilde_injective).toEquiv,
      natCard_sl2_three]
  have hidx : slToTilde.range.index = 2 := by
    have hmul := slToTilde.range.card_mul_index; rw [hcardS, natCard_tildeGL2Three] at hmul; omega
  have : slToTilde.range.Normal := Subgroup.normal_of_index_eq_two hidx
  have hQ_cyc : IsCyclic (TildeGL2Three ⧸ slToTilde.range) :=
    @isCyclic_of_prime_card _ _ 2 ⟨Nat.prime_two⟩ (by rwa [← Subgroup.index_eq_card])
  have hQ_comm := hQ_cyc.isMulCommutative
  refine le_antisymm ?_ (sl2_three_range_le_commutator slToTilde ?_)
  · rw [_root_.commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change ⁅x, y⁆ ∈ slToTilde.range
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' slToTilde.range ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_def,
      mul_comm' (QuotientGroup.mk' slToTilde.range x) (QuotientGroup.mk' slToTilde.range y),
      mul_inv_cancel_right, mul_inv_cancel]
  · have hT : ⁅tildeU1, slToTilde slT0⁆ = slToTilde slT0 := by
      refine tilde_ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext (by decide) (by decide)
    rw [← hT]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The derived subgroup of $\mathrm{GL}(2, 3)$ equals the image of
`Matrix.SpecialLinearGroup.toGL`. -/
theorem commutator_gl2_three_eq :
    _root_.commutator (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) =
      Matrix.SpecialLinearGroup.toGL.range := by
  refine le_antisymm ?_ (sl2_three_range_le_commutator Matrix.SpecialLinearGroup.toGL ?_)
  · rw [_root_.commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change ⁅x, y⁆ ∈ Matrix.SpecialLinearGroup.toGL.range
    rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker,
      map_commutatorElement, commutatorElement_def,
      mul_comm (Matrix.GeneralLinearGroup.det x), mul_inv_cancel_right, mul_inv_cancel]
  · have hT : ⁅glU1, Matrix.SpecialLinearGroup.toGL slT0⁆ =
        Matrix.SpecialLinearGroup.toGL slT0 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [← hT]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Conjugation by `glU1` on `slQ0` inside $\mathrm{GL}(2, 3)$ matches conjugation by `tildeU1`
inside `TildeGL2Three`. -/
theorem glU1_conj_slQ0_eq_tildeU1_conj (q q' : slQ0)
    (hq : Matrix.SpecialLinearGroup.toGL q'.1 =
      glU1 * Matrix.SpecialLinearGroup.toGL q.1 * glU1⁻¹) :
    slToTilde q'.1 = tildeU1 * slToTilde q.1 * tildeU1⁻¹ := by
  have hmain : ∀ x ∈ slQ0, ∃ y ∈ slQ0,
      Matrix.SpecialLinearGroup.toGL y = glU1 * Matrix.SpecialLinearGroup.toGL x * glU1⁻¹ ∧
        slToTilde y = tildeU1 * slToTilde x * tildeU1⁻¹ := by
    intro x hx
    refine Subgroup.closure_induction (p := fun z _ ↦ ∃ y ∈ slQ0,
      Matrix.SpecialLinearGroup.toGL y = glU1 * Matrix.SpecialLinearGroup.toGL z * glU1⁻¹ ∧
        slToTilde y = tildeU1 * slToTilde z * tildeU1⁻¹) ?_ ?_ ?_ ?_ hx
    · rintro z (rfl | rfl)
      · refine ⟨slX0⁻¹, slQ0.inv_mem (Subgroup.subset_closure (by simp)),
          by ext i j; fin_cases i <;> fin_cases j <;> decide, ?_⟩
        rw [map_inv]
        refine eq_mul_inv_iff_mul_eq.mpr (tilde_ext fun i j ↦ ?_)
        fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext (by decide) (by decide)
      · refine ⟨(slX0 * slY0)⁻¹, slQ0.inv_mem (slQ0.mul_mem
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))),
          by ext i j; fin_cases i <;> fin_cases j <;> decide, ?_⟩
        rw [map_inv]
        refine eq_mul_inv_iff_mul_eq.mpr (tilde_ext fun i j ↦ ?_)
        fin_cases i <;> fin_cases j <;> refine QuadraticAlgebra.ext (by decide) (by decide)
    · exact ⟨1, slQ0.one_mem, by simp, by simp⟩
    · rintro a b _ _ ⟨ya, hya, hga, hta⟩ ⟨yb, hyb, hgb, htb⟩
      refine ⟨ya * yb, slQ0.mul_mem hya hyb, ?_, ?_⟩
      · rw [map_mul, map_mul, hga, hgb]; group
      · rw [map_mul, map_mul, hta, htb]; group
    · rintro a _ ⟨ya, hya, hga, hta⟩
      refine ⟨ya⁻¹, slQ0.inv_mem hya, ?_, ?_⟩
      · rw [map_inv, hga, mul_inv_rev, mul_inv_rev, inv_inv, map_inv, mul_assoc]
      · rw [map_inv, hta, mul_inv_rev, mul_inv_rev, inv_inv, map_inv, mul_assoc]
  obtain ⟨y, _, hy_gl, hy_tilde⟩ := hmain q.1 q.2
  have hqy : q'.1 = y := Matrix.SpecialLinearGroup.toGL_injective (hq.trans hy_gl.symm)
  rw [hqy, hy_tilde]

/-- Canonical quotient homomorphism from `TildeGL2Three` onto
$\mathrm{GL}(2, 3) / Z(\mathrm{GL}(2, 3))$. -/
noncomputable def toQuotCenterGL :
    TildeGL2Three →* (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))) where
  toFun A := QuotientGroup.mk' (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (toGL2 A)
  map_one' := by
    change QuotientGroup.mk' _ (toGL2 1) = 1
    rw [toGL2_one, map_one]
  map_mul' A B := by
    rcases toGL2_mul_eq_or A B with h | h
    · rw [h, map_mul]
    · rw [h, map_mul, map_mul]
      have hneg : QuotientGroup.mk' (Subgroup.center (GL (Fin 2) (ZMod 3))) glNegOne = 1 :=
        (QuotientGroup.eq_one_iff glNegOne).mpr ((mem_center_gl2_three_iff _).mpr (Or.inr rfl))
      rw [hneg, one_mul]

/-- `toQuotCenterGL` is surjective. -/
theorem toQuotCenterGL_surjective : Function.Surjective toQuotCenterGL := fun q ↦ by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨A, rfl⟩ := tildeGL2ThreeEquivGL2Three.surjective g
  exact ⟨A, rfl⟩

/-- The kernel of `toQuotCenterGL` is $Z(\widetilde{\mathrm{GL}}_2(3))$. -/
theorem ker_toQuotCenterGL : toQuotCenterGL.ker = Subgroup.center TildeGL2Three := by
  have hneg2 : toGL2 (slToTilde (slX0 ^ 2)) = glNegOne := by
    ext i j
    rw [toGL2_pos _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide), glNegOne_coe]
    fin_cases i <;> fin_cases j <;> decide
  ext A
  rw [MonoidHom.mem_ker]
  change (QuotientGroup.mk (toGL2 A) : GL (Fin 2) (ZMod 3) ⧸ Subgroup.center _) = 1 ↔
    A ∈ Subgroup.center TildeGL2Three
  rw [QuotientGroup.eq_one_iff, mem_center_gl2_three_iff, mem_center_tildeGL2Three_iff]
  constructor
  · intro h
    have hdet : (toGL2 A).det = 1 := by
      rcases h with h1 | hneg
      · rw [h1, map_one]
      · rw [hneg]; exact Matrix.SpecialLinearGroup.coeToGL_det _
    have him : ∀ i j, (A.1 i j).im = 0 := (det_toGL2 A).mp hdet
    rcases h with h1 | hneg
    · left; exact tildeGL2ThreeEquivGL2Three.injective (h1.trans toGL2_one.symm)
    · right; exact tildeGL2ThreeEquivGL2Three.injective (hneg.trans hneg2.symm)
  · rintro (rfl | rfl)
    · exact Or.inl toGL2_one
    · exact Or.inr hneg2

/-- Commutator compatibility between `TildeGL2Three` and $\mathrm{GL}(2, 3)$ across
`toQuotCenterGL`. -/
theorem commutator_tilde_eq_toGL (g₁ g₂ : TildeGL2Three)
    (h₁ h₂ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hm₁ : toQuotCenterGL g₁ = QuotientGroup.mk h₁)
    (hm₂ : toQuotCenterGL g₂ = QuotientGroup.mk h₂) :
    ∀ s : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
      slToTilde s = ⁅g₁, g₂⁆ → Matrix.SpecialLinearGroup.toGL s = ⁅h₁, h₂⁆ := by
  let ZH := Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
  have hc₁ : (toGL2 g₁)⁻¹ * h₁ ∈ ZH := QuotientGroup.eq.mp hm₁
  have hc₂ : (toGL2 g₂)⁻¹ * h₂ ∈ ZH := QuotientGroup.eq.mp hm₂
  set c₁ := (toGL2 g₁)⁻¹ * h₁
  set c₂ := (toGL2 g₂)⁻¹ * h₂
  have hh₁ : h₁ = toGL2 g₁ * c₁ := (mul_inv_cancel_left (toGL2 g₁) h₁).symm
  have hh₂ : h₂ = toGL2 g₂ * c₂ := (mul_inv_cancel_left (toGL2 g₂) h₂).symm
  have hcomm_gl : ⁅h₁, h₂⁆ = ⁅toGL2 g₁, toGL2 g₂⁆ := by
    rw [hh₁, hh₂]
    have hc₁' : ∀ w, w * c₁ = c₁ * w := fun w ↦ Subgroup.mem_center_iff.mp hc₁ w
    have hc₂' : ∀ w, w * c₂ = c₂ * w := fun w ↦ Subgroup.mem_center_iff.mp hc₂ w
    simp only [commutatorElement_def, mul_inv_rev]
    calc toGL2 g₁ * c₁ * (toGL2 g₂ * c₂) * (c₁⁻¹ * (toGL2 g₁)⁻¹) * (c₂⁻¹ * (toGL2 g₂)⁻¹)
        = toGL2 g₁ * (c₁ * toGL2 g₂) * (c₂ * c₁⁻¹) * (toGL2 g₁)⁻¹ * (c₂⁻¹ * (toGL2 g₂)⁻¹) := by
          simp only [mul_assoc]
      _ = toGL2 g₁ * (toGL2 g₂ * c₁) * (c₁⁻¹ * c₂) * (toGL2 g₁)⁻¹ * (c₂⁻¹ * (toGL2 g₂)⁻¹) := by
          rw [← hc₁' (toGL2 g₂), hc₂' c₁⁻¹]
      _ = toGL2 g₁ * toGL2 g₂ * (c₁ * c₁⁻¹) * (c₂ * (toGL2 g₁)⁻¹) * c₂⁻¹ * (toGL2 g₂)⁻¹ := by
          simp only [mul_assoc]
      _ = toGL2 g₁ * toGL2 g₂ * ((toGL2 g₁)⁻¹ * c₂) * c₂⁻¹ * (toGL2 g₂)⁻¹ := by
          rw [mul_inv_cancel, mul_one, hc₂' (toGL2 g₁)⁻¹]
      _ = toGL2 g₁ * toGL2 g₂ * (toGL2 g₁)⁻¹ * (toGL2 g₂)⁻¹ := by
          simp only [mul_assoc, mul_inv_cancel_left]
  intro s hs
  rw [hcomm_gl]
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  have hmap : (algebraMap (ZMod 3) F9) (s.1 i j) =
      (algebraMap (ZMod 3) F9) ((⁅toGL2 g₁, toGL2 g₂⁆).1 i j) := by
    change (slToTilde s).1.1 i j = (algebraMap (ZMod 3) F9).mapMatrix (⁅toGL2 g₁, toGL2 g₂⁆).1 i j
    rw [hs, commutator_tilde_eq_map]
  exact QuadraticAlgebra.algebraMap_injective hmap

end Papers.arxiv_2402_06157
end
