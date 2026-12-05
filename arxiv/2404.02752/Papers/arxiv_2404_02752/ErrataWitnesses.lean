module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiu Sun, Qianwen Zhu, "Non-abelian
   extensions of relative Rota-Baxter Lie algebras and Wells type exact sequences",
   arXiv:2404.02752, https://arxiv.org/abs/2404.02752. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02752.WellsAutomorphisms
public import Papers.arxiv_2404_02752.DerivationInducibility
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Joint Non-Vacuity Witnesses and Compiled Errata Counterexamples

This module provides joint non-vacuity witnesses on non-abelian and abelian extensions of the
`2 × 2` upper-triangular relative Rota–Baxter Lie algebra `upperTriangularOp ℚ`, together with
compiling counterexamples under `[Field k]` for each of the six errata in `arXiv:2404.02752`
(`Ws.tex`) under standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2404_02752.adjointSplitCocycle`,
  `Papers.arxiv_2404_02752.nonAbelianWitnessExt`,
  `Papers.arxiv_2404_02752.upperTriangularScaleEquiv`,
  `Papers.arxiv_2404_02752.nonAbelianWitness_joint`: non-abelian joint non-vacuity witness.
* `Papers.arxiv_2404_02752.abWitnessRep`, `Papers.arxiv_2404_02752.abWitnessExt`,
  `Papers.arxiv_2404_02752.abWitness_joint`: non-split abelian extension witness with
  nontrivial `derSub` and nonzero `derivWellsMap`.
* `Papers.arxiv_2404_02752.erratum1_deltaM_sign_witness`,
  `Papers.arxiv_2404_02752.erratum1_partialOp_typo_witness`: Erratum 1 (`Ws.tex:468,471`).
* `Papers.arxiv_2404_02752.erratum2a_char2_omega_witness`,
  `Papers.arxiv_2404_02752.erratum2b_rhoB_not_der_witness`,
  `Papers.arxiv_2404_02752.erratum2c_mu_not_cocycle_witness`: Erratum 2 (`Ws.tex:494-518,569`).
* `Papers.arxiv_2404_02752.erratum3_abelian_sigma_witness`: Erratum 3 (`Ws.tex:550-558,819-824`).
* `Papers.arxiv_2404_02752.erratum4a_autSub_witness`,
  `Papers.arxiv_2404_02752.erratum4b_derSub_witness`: Erratum 4 (`Ws.tex:843-846,1404-1405`).
* `Papers.arxiv_2404_02752.erratum5_inc3_witness`: Erratum 5 (`Ws.tex:1025-1026`).
* `Papers.arxiv_2404_02752.erratum6_wells_diff_witness`: Erratum 6 (`Ws.tex:1181-1189`).

## Source correspondence

In `Ws.tex`:
* `Ws.tex:468,471`: `erratum1_deltaM_sign_witness`, `erratum1_partialOp_typo_witness`.
* `Ws.tex:494-518,569`: `erratum2a_char2_omega_witness`, `erratum2b_rhoB_not_der_witness`,
  `erratum2c_mu_not_cocycle_witness`.
* `Ws.tex:550-558` (`Rk1`) and `Ws.tex:819-824` (Thm `[35]`): `erratum3_abelian_sigma_witness`.
* `Ws.tex:843-846` (`Aut_B(E)`) and `Ws.tex:1404-1405` (`Der_B(E)`): `erratum4a_autSub_witness`,
  `erratum4b_derSub_witness`.
* `Ws.tex:1025-1026` (`Inc3`): `erratum5_inc3_witness`.
* `Ws.tex:1181-1189` (`W1`): `erratum6_wells_diff_witness`.
-/

public section

namespace Papers.arxiv_2404_02752

open LieAlgebra.RelRotaBaxter LieAlgebra.RelRotaBaxter.Cohomology

section MatrixUnitHelpers

private def utMat (a b c : ℚ) : TauCeti.upperTriangular ℚ (Fin 2) :=
  ⟨Matrix.of ![![a, b], ![0, c]],
    TauCeti.mem_upperTriangular_iff.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma utMat_00 (a b c : ℚ) : (utMat a b c).1 0 0 = a := rfl
private lemma utMat_01 (a b c : ℚ) : (utMat a b c).1 0 1 = b := rfl
private lemma utMat_10 (a b c : ℚ) : (utMat a b c).1 1 0 = 0 := rfl
private lemma utMat_11 (a b c : ℚ) : (utMat a b c).1 1 1 = c := rfl

private def utE00 : TauCeti.upperTriangular ℚ (Fin 2) := utMat 1 0 0
private def utE01 : TauCeti.upperTriangular ℚ (Fin 2) := utMat 0 1 0
private def utE11 : TauCeti.upperTriangular ℚ (Fin 2) := utMat 0 0 1

private lemma ut_add_entry (x y : TauCeti.upperTriangular ℚ (Fin 2)) (i j : Fin 2) :
    (x + y).1 i j = x.1 i j + y.1 i j := rfl

private lemma ut_sub_entry (x y : TauCeti.upperTriangular ℚ (Fin 2)) (i j : Fin 2) :
    (x - y).1 i j = x.1 i j - y.1 i j := rfl

private lemma ut_entry_10 (x : TauCeti.upperTriangular ℚ (Fin 2)) : x.1 1 0 = 0 :=
  TauCeti.mem_upperTriangular_iff.mp x.2 1 0 (by decide)

private lemma ut_bracket_00 (x y : TauCeti.upperTriangular ℚ (Fin 2)) :
    ⁅x, y⁆.1 0 0 = 0 := by
  change (x.1 * y.1 - y.1 * x.1) 0 0 = 0
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    ut_entry_10 x, ut_entry_10 y]
  ring

private lemma ut_bracket_11 (x y : TauCeti.upperTriangular ℚ (Fin 2)) :
    ⁅x, y⁆.1 1 1 = 0 := by
  change (x.1 * y.1 - y.1 * x.1) 1 1 = 0
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    ut_entry_10 x, ut_entry_10 y]
  ring

private lemma ut_bracket_01 (x y : TauCeti.upperTriangular ℚ (Fin 2)) :
    ⁅x, y⁆.1 0 1 =
      x.1 0 0 * y.1 0 1 + x.1 0 1 * y.1 1 1 - (y.1 0 0 * x.1 0 1 + y.1 0 1 * x.1 1 1) := by
  change (x.1 * y.1 - y.1 * x.1) 0 1 = _
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma ut_bracket_e00_e01 : ⁅utE00, utE01⁆ = utE01 := by
  refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  change (utE00.1 * utE01.1 - utE01.1 * utE00.1) i j = utE01.1 i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, utE00, utE01, utMat_00, utMat_01, utMat_10, utMat_11]

private lemma ut_bracket_e01_e11 : ⁅utE01, utE11⁆ = utE01 := by
  refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  change (utE01.1 * utE11.1 - utE11.1 * utE01.1) i j = utE01.1 i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, utE01, utE11, utMat_00, utMat_01, utMat_10, utMat_11]

private lemma ut_bracket_e00_e11 : ⁅utE00, utE11⁆ = 0 := by
  refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  change (utE00.1 * utE11.1 - utE11.1 * utE00.1) i j = 0
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, utE00, utE11, utMat_00, utMat_01, utMat_10, utMat_11]

private lemma ut_bracket_e00_v (v : Fin 2 → ℚ) : ⁅utE00, v⁆ = ![v 0, 0] := by
  ext i
  change Matrix.mulVec utE00.1 v i = ![v 0, 0] i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, utE00, utMat_00, utMat_01, utMat_10,
      utMat_11]

private lemma ut_bracket_e01_v (v : Fin 2 → ℚ) : ⁅utE01, v⁆ = ![v 1, 0] := by
  ext i
  change Matrix.mulVec utE01.1 v i = ![v 1, 0] i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, utE01, utMat_00, utMat_01, utMat_10,
      utMat_11]

private lemma trivialPUnit_eq_zero {R L : Type*} [CommRing R]
    (m : TrivialLieModule R L PUnit.{1}) : m = 0 :=
  (TrivialLieModule.equiv R L PUnit.{1}).injective rfl

end MatrixUnitHelpers

section NonAbelianJointWitness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Borel Lie algebra `TauCeti.upperTriangular ℚ (Fin 2)` is non-abelian. -/
theorem upperTriangular_not_isLieAbelian :
    ¬ IsLieAbelian (TauCeti.upperTriangular ℚ (Fin 2)) := by
  intro h
  have hz : ⁅upperTriangularOp ℚ ![1, 0], upperTriangularOp ℚ ![0, 1]⁆ = 0 :=
    trivial_lie_zero _ _ _ _
  exact upperTriangularOp_bracket_ne_zero ℚ hz

/-- The split non-abelian `2`-cocycle on `upperTriangularOp ℚ` carrying its adjoint
representation `(ad, toEnd, v ↦ a ↦ -⁅a, v⁆)`. -/
def adjointSplitCocycle :
    NonAbelianTwoCocycle (upperTriangularOp ℚ) (upperTriangularOp ℚ) where
  omega := 0
  varpi := 0
  chi := 0
  mu := (Rep.adjoint (upperTriangularOp ℚ)).mu
  rhoB := (Rep.adjoint (upperTriangularOp ℚ)).rhoB.toLinearMap
  rhoM := (Rep.adjoint (upperTriangularOp ℚ)).rhoM.toLinearMap
  omega_self' _ := rfl
  l2' x y a := by
    simp only [Rep.adjoint_rhoB, LieHom.coe_toLinearMap, LieAlgebra.ad_apply,
      LinearMap.zero_apply, zero_lie]
    rw [leibniz_lie x y a]; abel
  l3' _ _ _ := by simp
  l4' _ _ _ := by simp
  l5' x y m := by
    simp only [Rep.adjoint_rhoM, LieHom.coe_toLinearMap, LieModule.toEnd_apply_apply,
      LinearMap.zero_apply, zero_lie, add_zero]
    rw [leibniz_lie x y m]; abel
  l6' x a v := by
    simp only [Rep.adjoint_mu_apply, Rep.adjoint_rhoM, Rep.adjoint_rhoB, LieHom.coe_toLinearMap,
      LieModule.toEnd_apply_apply, LieAlgebra.ad_apply, LinearMap.zero_apply, lie_zero, add_zero,
      lie_neg]
    rw [leibniz_lie x a v]; abel
  l7' x a m := by
    simp only [Rep.adjoint_rhoM, Rep.adjoint_rhoB, LieHom.coe_toLinearMap,
      LieModule.toEnd_apply_apply, LieAlgebra.ad_apply]
    rw [leibniz_lie x a m]; abel
  l8' v m := by
    have h := (Rep.adjoint (upperTriangularOp ℚ)).rhoB_op v m
    simpa [LieAlgebra.ad_apply, LieModule.toEnd_apply_apply] using h
  l9' _ _ := by simp
  rhoB_der' x a b := by
    simp only [Rep.adjoint_rhoB, LieHom.coe_toLinearMap, LieAlgebra.ad_apply]
    exact leibniz_lie x a b
  mu_cocycle' v a b := by
    simp only [Rep.adjoint_mu_apply, lie_neg]
    rw [leibniz_lie a b v]; abel

@[simp] theorem adjointSplitCocycle_omega : adjointSplitCocycle.omega = 0 := by rfl
@[simp] theorem adjointSplitCocycle_varpi : adjointSplitCocycle.varpi = 0 := by rfl
@[simp] theorem adjointSplitCocycle_chi : adjointSplitCocycle.chi = 0 := by rfl

@[simp] theorem adjointSplitCocycle_mu (v : Fin 2 → ℚ)
    (a : TauCeti.upperTriangular ℚ (Fin 2)) :
    adjointSplitCocycle.mu v a = -⁅a, v⁆ := by
  exact Rep.adjoint_mu_apply (upperTriangularOp ℚ) v a

@[simp] theorem adjointSplitCocycle_rhoB
    (x a : TauCeti.upperTriangular ℚ (Fin 2)) :
    adjointSplitCocycle.rhoB x a = ⁅x, a⁆ := by
  change (Rep.adjoint (upperTriangularOp ℚ)).rhoB x a = ⁅x, a⁆
  rw [Rep.adjoint_rhoB]; rfl

@[simp] theorem adjointSplitCocycle_rhoM
    (x : TauCeti.upperTriangular ℚ (Fin 2)) (m : Fin 2 → ℚ) :
    adjointSplitCocycle.rhoM x m = ⁅x, m⁆ := by
  change (Rep.adjoint (upperTriangularOp ℚ)).rhoM x m = ⁅x, m⁆
  rw [Rep.adjoint_rhoM]; rfl

/-- The action component `adjointSplitCocycle.rhoB` is nonzero. -/
theorem adjointSplitCocycle_rhoB_ne_zero : adjointSplitCocycle.rhoB ≠ 0 := by
  intro h
  have h0 := congrArg (fun f ↦ f (upperTriangularOp ℚ ![1, 0]) (upperTriangularOp ℚ ![0, 1])) h
  rw [adjointSplitCocycle_rhoB] at h0
  exact upperTriangularOp_bracket_ne_zero ℚ h0

/-- Non-abelian extension of `upperTriangularOp ℚ` by itself associated to
`adjointSplitCocycle`. -/
@[expose] def nonAbelianWitnessExt :
    NonAbelianExtension (upperTriangularOp ℚ) (upperTriangularOp ℚ) :=
  ofNonAbelianTwoCocycle adjointSplitCocycle

/-- Canonical linear section of `nonAbelianWitnessExt`. -/
def nonAbelianWitnessSec : ExtensionSection nonAbelianWitnessExt :=
  canonicalSection adjointSplitCocycle

/-- Scaling automorphism `([[a₀₀, a₀₁], [0, a₁₁]], (v₀, v₁)) ↦ ([[a₀₀, 2 a₀₁], [0, a₁₁]],
(2 v₀, v₁))` of `upperTriangularOp ℚ`, induced by conjugation with `diag(2, 1)`. -/
def upperTriangularScaleEquiv :
    Equiv (upperTriangularOp ℚ) (upperTriangularOp ℚ) where
  toLieEquiv :=
    { toFun := fun a ↦ utMat (a.1 0 0) (2 * a.1 0 1) (a.1 1 1)
      invFun := fun a ↦ utMat (a.1 0 0) (2⁻¹ * a.1 0 1) (a.1 1 1)
      left_inv := fun a ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rfl
        · simp [utMat_01]
        · exact (ut_entry_10 a).symm
        · rfl
      right_inv := fun a ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rfl
        · simp [utMat_01]
        · exact (ut_entry_10 a).symm
        · rfl
      map_add' := fun a b ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [utMat_00, utMat_01, utMat_10, utMat_11, ut_add_entry, mul_add]
      map_smul' := fun r a ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [utMat_00, utMat_01, utMat_10, utMat_11, mul_left_comm]
      map_lie' := fun {a b} ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · rw [utMat_00, ut_bracket_00, ut_bracket_00]
        · rw [utMat_01, ut_bracket_01, ut_bracket_01, utMat_00, utMat_01, utMat_11,
            utMat_00, utMat_01, utMat_11]
          ring
        · rw [utMat_10, ut_entry_10]
        · rw [utMat_11, ut_bracket_11, ut_bracket_11] }
  toLinearEquiv :=
    { toFun := fun v ↦ ![2 * v 0, v 1]
      invFun := fun v ↦ ![2⁻¹ * v 0, v 1]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp; ring }
  map_op' := fun v ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
    change (upperTriangularOp ℚ ![2 * v 0, v 1]).1 i j =
      (utMat ((upperTriangularOp ℚ v).1 0 0) (2 * (upperTriangularOp ℚ v).1 0 1)
        ((upperTriangularOp ℚ v).1 1 1)).1 i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_upperTriangularOp, utMat_00, utMat_01, utMat_10, utMat_11]
  map_lie_mod' := fun a v ↦ by
    ext i
    change (![2 * (Matrix.mulVec a.1 v 0), Matrix.mulVec a.1 v 1] : Fin 2 → ℚ) i =
      Matrix.mulVec (utMat (a.1 0 0) (2 * a.1 0 1) (a.1 1 1)).1 ![2 * v 0, v 1] i
    have ha10 : a.1 1 0 = 0 := ut_entry_10 a
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, utMat_00, utMat_01, utMat_10, utMat_11,
        ha10]; ring

@[simp]
theorem upperTriangularScaleEquiv_toLieEquiv_apply
    (a : TauCeti.upperTriangular ℚ (Fin 2)) (i j : Fin 2) :
    (upperTriangularScaleEquiv.toLieEquiv a).1 i j =
      if i = 0 ∧ j = 1 then 2 * a.1 0 1 else a.1 i j := by
  change (utMat (a.1 0 0) (2 * a.1 0 1) (a.1 1 1)).1 i j = _
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rfl
  · rfl
  · simp [utMat_10, ut_entry_10 a]
  · rfl

@[simp]
theorem upperTriangularScaleEquiv_toLieEquiv_symm_apply
    (a : TauCeti.upperTriangular ℚ (Fin 2)) (i j : Fin 2) :
    (upperTriangularScaleEquiv.toLieEquiv.symm a).1 i j =
      if i = 0 ∧ j = 1 then 2⁻¹ * a.1 0 1 else a.1 i j := by
  change (utMat (a.1 0 0) (2⁻¹ * a.1 0 1) (a.1 1 1)).1 i j = _
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rfl
  · rfl
  · simp [utMat_10, ut_entry_10 a]
  · rfl

@[simp]
theorem upperTriangularScaleEquiv_toLinearEquiv_apply (v : Fin 2 → ℚ) :
    upperTriangularScaleEquiv.toLinearEquiv v = ![2 * v 0, v 1] := by
  rfl

private lemma scale_utE01 : upperTriangularScaleEquiv.toLieEquiv utE01 = (2 : ℚ) • utE01 := by
  refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  rw [upperTriangularScaleEquiv_toLieEquiv_apply]
  fin_cases i <;> fin_cases j <;> simp [utE01, utMat_00, utMat_01, utMat_10, utMat_11]

private lemma scale_symm_utE01 :
    upperTriangularScaleEquiv.toLieEquiv.symm utE01 = (2⁻¹ : ℚ) • utE01 := by
  refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  rw [upperTriangularScaleEquiv_toLieEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [utE01, utMat_00, utMat_01, utMat_10, utMat_11]

private lemma scale_symm_utE11 : upperTriangularScaleEquiv.toLieEquiv.symm utE11 = utE11 := by
  refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  rw [upperTriangularScaleEquiv_toLieEquiv_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [utE11, utMat_00, utMat_01, utMat_10, utMat_11]

/-- `upperTriangularScaleEquiv` is a non-identity automorphism. -/
theorem upperTriangularScaleEquiv_ne_one : upperTriangularScaleEquiv ≠ 1 := by
  intro h
  have hv := congrArg (fun e : Equiv (upperTriangularOp ℚ) (upperTriangularOp ℚ) ↦
    e.toLinearEquiv ![1, 0] 0) h
  norm_num at hv

private def nonAbelianWitnessAutRaw :
    Equiv nonAbelianWitnessExt.op nonAbelianWitnessExt.op where
  toLieEquiv :=
    { toFun := fun u ↦
        ⟨upperTriangularScaleEquiv.toLieEquiv u.fst, upperTriangularScaleEquiv.toLieEquiv u.snd⟩
      invFun := fun u ↦
        ⟨upperTriangularScaleEquiv.toLieEquiv.symm u.fst,
         upperTriangularScaleEquiv.toLieEquiv.symm u.snd⟩
      left_inv := fun _ ↦ TwistedAlg.ext (LieEquiv.symm_apply_apply _ _)
        (LieEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ TwistedAlg.ext (LieEquiv.apply_symm_apply _ _)
        (LieEquiv.apply_symm_apply _ _)
      map_add' := fun _ _ ↦ TwistedAlg.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ TwistedAlg.ext (map_smul _ _ _) (map_smul _ _ _)
      map_lie' := fun {u v} ↦ by
        let u' : TwistedAlg adjointSplitCocycle := u
        let v' : TwistedAlg adjointSplitCocycle := v
        refine TwistedAlg.ext (LieEquiv.map_lie _ _ _) ?_
        let a₁ : TwistedAlg adjointSplitCocycle :=
          ⟨upperTriangularScaleEquiv.toLieEquiv u'.fst,
           upperTriangularScaleEquiv.toLieEquiv u'.snd⟩
        let a₂ : TwistedAlg adjointSplitCocycle :=
          ⟨upperTriangularScaleEquiv.toLieEquiv v'.fst,
           upperTriangularScaleEquiv.toLieEquiv v'.snd⟩
        change upperTriangularScaleEquiv.toLieEquiv ⁅u', v'⁆.snd = ⁅a₁, a₂⁆.snd
        rw [TwistedAlg.lie_snd, TwistedAlg.lie_snd]
        simp only [adjointSplitCocycle_omega, adjointSplitCocycle_rhoB, LinearMap.zero_apply,
          zero_add, map_add, map_sub, LieEquiv.map_lie]
        rfl }
  toLinearEquiv :=
    { toFun := fun w ↦
        ⟨upperTriangularScaleEquiv.toLinearEquiv w.fst,
         upperTriangularScaleEquiv.toLinearEquiv w.snd⟩
      invFun := fun w ↦
        ⟨upperTriangularScaleEquiv.toLinearEquiv.symm w.fst,
         upperTriangularScaleEquiv.toLinearEquiv.symm w.snd⟩
      left_inv := fun _ ↦ TwistedMod.ext (LinearEquiv.symm_apply_apply _ _)
        (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ TwistedMod.ext (LinearEquiv.apply_symm_apply _ _)
        (LinearEquiv.apply_symm_apply _ _)
      map_add' := fun _ _ ↦ TwistedMod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ TwistedMod.ext (map_smul _ _ _) (map_smul _ _ _) }
  map_op' := fun w ↦ by
    let w' : TwistedMod adjointSplitCocycle := w
    change twistedOp adjointSplitCocycle
        ⟨upperTriangularScaleEquiv.toLinearEquiv w'.fst,
         upperTriangularScaleEquiv.toLinearEquiv w'.snd⟩ =
      ⟨upperTriangularScaleEquiv.toLieEquiv (twistedOp adjointSplitCocycle w').fst,
       upperTriangularScaleEquiv.toLieEquiv (twistedOp adjointSplitCocycle w').snd⟩
    refine TwistedAlg.ext ?_ ?_
    · rw [twistedOp_fst, twistedOp_fst]
      exact upperTriangularScaleEquiv.map_op w'.fst
    · rw [twistedOp_snd, twistedOp_snd]
      simp only [adjointSplitCocycle_chi, LinearMap.zero_apply, add_zero]
      exact upperTriangularScaleEquiv.map_op w'.snd
  map_lie_mod' := fun u w ↦ by
    let u' : TwistedAlg adjointSplitCocycle := u
    let w' : TwistedMod adjointSplitCocycle := w
    refine TwistedMod.ext ?_ ?_
    · change upperTriangularScaleEquiv.toLinearEquiv ⁅u', w'⁆.fst =
        ⁅({ fst := upperTriangularScaleEquiv.toLieEquiv u'.fst,
            snd := upperTriangularScaleEquiv.toLieEquiv u'.snd } :
              TwistedAlg adjointSplitCocycle),
         ({ fst := upperTriangularScaleEquiv.toLinearEquiv w'.fst,
            snd := upperTriangularScaleEquiv.toLinearEquiv w'.snd } :
              TwistedMod adjointSplitCocycle)⁆.fst
      rw [TwistedMod.lie_fst, TwistedMod.lie_fst]
      exact upperTriangularScaleEquiv.map_lie_mod u'.fst w'.fst
    · change upperTriangularScaleEquiv.toLinearEquiv ⁅u', w'⁆.snd =
        ⁅({ fst := upperTriangularScaleEquiv.toLieEquiv u'.fst,
            snd := upperTriangularScaleEquiv.toLieEquiv u'.snd } :
              TwistedAlg adjointSplitCocycle),
         ({ fst := upperTriangularScaleEquiv.toLinearEquiv w'.fst,
            snd := upperTriangularScaleEquiv.toLinearEquiv w'.snd } :
              TwistedMod adjointSplitCocycle)⁆.snd
      rw [TwistedMod.lie_snd, TwistedMod.lie_snd]
      simp only [adjointSplitCocycle_rhoM, adjointSplitCocycle_mu, adjointSplitCocycle_varpi,
        LinearMap.zero_apply, add_zero, sub_neg_eq_add, map_add,
        upperTriangularScaleEquiv.map_lie_mod]

/-- Nontrivial automorphism in `autSub nonAbelianWitnessExt` inducing the diagonal pair
`(upperTriangularScaleEquiv, upperTriangularScaleEquiv)`. -/
def nonAbelianWitnessAut : autSub nonAbelianWitnessExt :=
  ⟨nonAbelianWitnessAutRaw, (mem_autSub_iff nonAbelianWitnessExt _).mpr
    ⟨fun a ↦ ⟨upperTriangularScaleEquiv.toLieEquiv a,
       TwistedAlg.ext (map_zero _) rfl⟩,
     fun b ↦ ⟨upperTriangularScaleEquiv.toLieEquiv.symm b,
       TwistedAlg.ext (map_zero _) (LieEquiv.apply_symm_apply _ _)⟩,
     fun m ↦ ⟨upperTriangularScaleEquiv.toLinearEquiv m,
       TwistedMod.ext (map_zero _) rfl⟩,
     fun n ↦ ⟨upperTriangularScaleEquiv.toLinearEquiv.symm n,
       TwistedMod.ext (map_zero _) (LinearEquiv.apply_symm_apply _ _)⟩⟩⟩

/-- Joint non-vacuity witness on the non-abelian extension `nonAbelianWitnessExt`:
`upperTriangularOp ℚ` has non-vanishing brackets, `B` is non-abelian, `adjointSplitCocycle`
has nonzero `rhoB`, `nonAbelianWitnessAut` is nontrivial and induces `(β, β)`, and
`wellsMap` maps both `1` and `(β, β)` to `nonAbelianWitnessExt.extensionClass`. -/
theorem nonAbelianWitness_joint :
    ⁅upperTriangularOp ℚ ![1, 0], upperTriangularOp ℚ ![0, 1]⁆ ≠ 0 ∧
      ¬ IsLieAbelian (TauCeti.upperTriangular ℚ (Fin 2)) ∧
      adjointSplitCocycle.rhoB ≠ 0 ∧
      (nonAbelianWitnessAut :
        Equiv nonAbelianWitnessExt.op nonAbelianWitnessExt.op) ≠ 1 ∧
      autInduceHom nonAbelianWitnessExt nonAbelianWitnessAut =
        (upperTriangularScaleEquiv, upperTriangularScaleEquiv) ∧
      wellsMap nonAbelianWitnessExt 1 = nonAbelianWitnessExt.extensionClass ∧
      wellsMap nonAbelianWitnessExt
        (upperTriangularScaleEquiv, upperTriangularScaleEquiv) =
          nonAbelianWitnessExt.extensionClass := by
  have hind : autInduceHom nonAbelianWitnessExt nonAbelianWitnessAut =
      (upperTriangularScaleEquiv, upperTriangularScaleEquiv) := by
    refine Prod.ext
      (LieAlgebra.RelRotaBaxter.Equiv.ext (LieEquiv.ext fun x ↦ ?_) (LinearEquiv.ext fun v ↦ ?_))
      (LieAlgebra.RelRotaBaxter.Equiv.ext
        (LieEquiv.ext fun a ↦ nonAbelianWitnessExt.inclA_injective ?_)
        (LinearEquiv.ext fun m ↦ nonAbelianWitnessExt.inclV_injective ?_))
    · rw [← nonAbelianWitnessSec.projA_secA x, autInduceHom_fst_toLieEquiv_projA]
      rfl
    · rw [← nonAbelianWitnessSec.projV_secV v, autInduceHom_fst_toLinearEquiv_projV]
      rfl
    · rw [autInduceHom_snd_toLieEquiv]
      exact TwistedAlg.ext (map_zero _) rfl
    · rw [autInduceHom_snd_toLinearEquiv]
      exact TwistedMod.ext (map_zero _) rfl
  have hne : (nonAbelianWitnessAut :
      Equiv nonAbelianWitnessExt.op nonAbelianWitnessExt.op) ≠ 1 := by
    intro h
    have h1 : nonAbelianWitnessAut = 1 := Subtype.ext h
    rw [h1, map_one] at hind
    exact upperTriangularScaleEquiv_ne_one (congrArg Prod.fst hind).symm
  have hw : wellsMap nonAbelianWitnessExt
      (upperTriangularScaleEquiv, upperTriangularScaleEquiv) =
      nonAbelianWitnessExt.extensionClass :=
    (wells_exact_wellsMap_eq_extensionClass nonAbelianWitnessExt _).mp
      ⟨nonAbelianWitnessAut, hind⟩
  exact ⟨upperTriangularOp_bracket_ne_zero ℚ, upperTriangular_not_isLieAbelian,
    adjointSplitCocycle_rhoB_ne_zero, hne, hind, wellsMap_one nonAbelianWitnessExt, hw⟩

end NonAbelianJointWitness

section AbelianJointWitness

attribute [local instance 100] LieRing.ofAssociativeRing

local instance instIsLieAbelianRatAb : IsLieAbelian ℚ :=
  isMulCommutative_iff_isLieAbelian.mp inferInstance

/-- Nontrivial representation of `upperTriangularOp ℚ` on `S = (0 : ℚ →ₗ[ℚ] ℚ)` given by
`rhoB x b = x 0 0 * b`, `rhoM x m = (x 0 0 + x 1 1) * m`, and `mu v b = v 1 * b`. -/
def abWitnessRep : Rep (upperTriangularOp ℚ) (0 : ℚ →ₗ[ℚ] ℚ) where
  rhoB :=
    { toFun := fun x ↦ x.1 0 0 • LinearMap.id
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc]
      map_lie' := fun {x y} ↦ LinearMap.ext fun b ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.id_apply, smul_eq_mul]
        rw [ut_bracket_00 x y, zero_mul]
        ring }
  rhoM :=
    { toFun := fun x ↦ (x.1 0 0 + x.1 1 1) • LinearMap.id
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
      map_lie' := fun {x y} ↦ LinearMap.ext fun m ↦ by
        simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.id_apply, smul_eq_mul]
        rw [ut_bracket_00 x y, ut_bracket_11 x y, add_zero, zero_mul]
        ring }
  mu :=
    { toFun := fun v ↦ v 1 • LinearMap.id
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc] }
  mu_lie' x v b := by
    change Matrix.mulVec x.1 v 1 * b = (x.1 0 0 + x.1 1 1) * (v 1 * b) - v 1 * (x.1 0 0 * b)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ut_entry_10 x]
    ring
  rhoB_op' _ _ := by simp

@[simp]
theorem abWitnessRep_rhoB (x : TauCeti.upperTriangular ℚ (Fin 2)) (b : ℚ) :
    abWitnessRep.rhoB x b = x.1 0 0 * b := by rfl

@[simp]
theorem abWitnessRep_rhoM (x : TauCeti.upperTriangular ℚ (Fin 2)) (m : ℚ) :
    abWitnessRep.rhoM x m = (x.1 0 0 + x.1 1 1) * m := by rfl

@[simp]
theorem abWitnessRep_mu (v : Fin 2 → ℚ) (b : ℚ) : abWitnessRep.mu v b = v 1 * b := by rfl

private lemma twoCochain_zero_apply {R A B : Type*} [CommRing R] [LieRing A] [LieAlgebra R A]
    [AddCommGroup B] [Module R B] (x y : A) :
    (0 : _root_.LieModule.Cohomology.twoCochain R A B) x y = 0 :=
  rfl

private lemma twoCocycleDerivAction_zero_id_id {R A V B M : Type*} [CommRing R]
    [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
    [LieModule R A V] [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]
    {T : V →ₗ[R] A} {S : M →ₗ[R] B} [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (p : CompatibleDerivPair rep)
    (hpA : p.dA = 0) (hpB : p.dB = LinearMap.id) (hpM : p.dM = LinearMap.id)
  (f : twoCocycle rep) : twoCocycleDerivAction rep p f = f := by
  refine Subtype.ext ?_
  rw [coe_twoCocycleDerivAction]
  refine Prod.ext
    (Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_))
    (Prod.ext (LinearMap.ext fun x ↦ LinearMap.ext fun v ↦ ?_) (LinearMap.ext fun v ↦ ?_))
  · change (cochainTwoDerivAction p f.1).1 x y = f.1.1 x y
    rw [cochainTwoDerivAction_fst, hpA, hpB]
    simp
  · change (cochainTwoDerivAction p f.1).2.1 x v = f.1.2.1 x v
    rw [cochainTwoDerivAction_snd_fst, hpA, hpM]
    simp
  · change (cochainTwoDerivAction p f.1).2.2 v = f.1.2.2 v
    rw [cochainTwoDerivAction_snd_snd, hpA, hpB]
    simp

private def abWitnessTwoCochain :
    TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ ℚ :=
  (0, 0, LinearMap.proj 1)

private lemma abWitnessTwoCochain_isTwoCocycle :
    IsTwoCocycle abWitnessRep abWitnessTwoCochain := by
  refine (isTwoCocycle_def abWitnessRep abWitnessTwoCochain).mpr
    ⟨fun _ _ _ ↦ by simp [abWitnessTwoCochain, twoCochain_zero_apply],
     fun _ _ _ ↦ by simp [abWitnessTwoCochain, twoCochain_zero_apply],
     fun v₁ v₂ ↦ ?_⟩
  change (upperTriangularOp ℚ v₁).1 0 0 * v₂ 1 - (upperTriangularOp ℚ v₂).1 0 0 * v₁ 1 - 0 -
      (Matrix.mulVec (upperTriangularOp ℚ v₁).1 v₂ 1 -
        Matrix.mulVec (upperTriangularOp ℚ v₂).1 v₁ 1) + 0 - 0 = 0
  simp [Matrix.mulVec, dotProduct]
  ring

/-- Non-coboundary `2`-cocycle `(0, 0, v ↦ v 1)` in `twoCocycle abWitnessRep`. -/
def abWitnessCocycle : twoCocycle abWitnessRep :=
  ⟨abWitnessTwoCochain, (mem_twoCocycle_iff abWitnessRep).mpr abWitnessTwoCochain_isTwoCocycle⟩

/-- `abWitnessCocycle` represents a nonzero class in `secondCohomology abWitnessRep`. -/
theorem abWitnessCocycle_mk_ne_zero :
    secondCohomologyMk abWitnessRep abWitnessCocycle ≠ 0 := by
  intro h
  obtain ⟨φ, hφ⟩ := (secondCohomologyMk_eq_zero_iff abWitnessRep).mp h
  have h1 := congrArg (fun g : twoCocycle abWitnessRep ↦
    (g : TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ ℚ).1 utE00 utE11) hφ
  rw [coe_d12Cocycle, d12_fst_apply] at h1
  have hf1 : (abWitnessCocycle :
      TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ ℚ).1 utE00 utE11 = 0 := rfl
  rw [ut_bracket_e00_e11, hf1, map_zero, sub_zero, abWitnessRep_rhoB, abWitnessRep_rhoB,
    show utE00.1 0 0 = 1 from rfl, show utE11.1 0 0 = 0 from rfl,
    one_mul, zero_mul, sub_zero] at h1
  have h2 := congrArg (fun g : twoCocycle abWitnessRep ↦
    (g : TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ ℚ).2.2
      (![0, 1] : Fin 2 → ℚ)) hφ
  rw [coe_d12Cocycle, d12_snd_snd_apply] at h2
  have htop : upperTriangularOp ℚ ![0, 1] = utE11 := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [coe_upperTriangularOp, utE11, utMat_00, utMat_01, utMat_10, utMat_11]
  have hf2 : (abWitnessCocycle :
      TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ ℚ).2.2
      (![0, 1] : Fin 2 → ℚ) = 1 := rfl
  rw [htop, h1, neg_zero, zero_add, LinearMap.zero_apply, hf2] at h2
  exact zero_ne_one h2

/-- Non-split abelian extension of `upperTriangularOp ℚ` by `0 : ℚ →ₗ[ℚ] ℚ` defined by
`abWitnessCocycle`. -/
@[expose] def abWitnessExt : NonAbelianExtension (upperTriangularOp ℚ) (0 : ℚ →ₗ[ℚ] ℚ) :=
  ofNonAbelianTwoCocycle (NonAbelianTwoCocycle.ofTwoCocycle abWitnessRep abWitnessCocycle)

/-- Canonical linear section of `abWitnessExt`. -/
def abWitnessSec : ExtensionSection abWitnessExt :=
  canonicalSection _

private def abWitnessDerivA : LieAlgebra.RelRotaBaxter.Derivation (upperTriangularOp ℚ) where
  toLieDerivation :=
    { toLinearMap := LieAlgebra.ad ℚ (TauCeti.upperTriangular ℚ (Fin 2)) utE00
      leibniz' := fun x y ↦ by
        simp only [LieAlgebra.ad_apply]
        rw [leibniz_lie utE00 x y, ← lie_skew ⁅utE00, x⁆ y, add_comm, sub_eq_add_neg] }
  toLinearMap := LieModule.toEnd ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) utE00
  map_op' := fun v ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
    change (upperTriangularOp ℚ ⁅utE00, v⁆).1 i j =
      (utE00.1 * (upperTriangularOp ℚ v).1 - (upperTriangularOp ℚ v).1 * utE00.1) i j
    rw [ut_bracket_e00_v]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, utE00, utMat_00, utMat_01, utMat_10, utMat_11]
  map_lie_mod' := fun x v ↦ by
    change ⁅utE00, ⁅x, v⁆⁆ = ⁅x, ⁅utE00, v⁆⁆ + ⁅⁅utE00, x⁆, v⁆
    rw [leibniz_lie utE00 x v, add_comm]

private def abWitnessDerivRaw :
    LieAlgebra.RelRotaBaxter.Derivation abWitnessExt.op where
  toLieDerivation :=
    { toLinearMap :=
        { toFun := fun u ↦ ⟨abWitnessDerivA.toLieDerivation u.fst, 0⟩
          map_add' := fun _ _ ↦ TwistedAlg.ext (map_add _ _ _) (add_zero _).symm
          map_smul' := fun _ _ ↦ TwistedAlg.ext (map_smul _ _ _) (smul_zero _).symm }
      leibniz' := fun u₁ u₂ ↦ by
        let c := NonAbelianTwoCocycle.ofTwoCocycle abWitnessRep abWitnessCocycle
        let u₁' : TwistedAlg c := u₁
        let u₂' : TwistedAlg c := u₂
        refine TwistedAlg.ext (abWitnessDerivA.toLieDerivation.leibniz' _ _) ?_
        change (0 : ℚ) =
          (⁅u₁', (⟨abWitnessDerivA.toLieDerivation u₂'.fst, 0⟩ : TwistedAlg c)⁆ -
            ⁅u₂', (⟨abWitnessDerivA.toLieDerivation u₁'.fst, 0⟩ : TwistedAlg c)⁆).snd
        rw [TwistedAlg.sub_snd, TwistedAlg.lie_snd, TwistedAlg.lie_snd]
        simp [c, abWitnessCocycle, abWitnessTwoCochain, twoCochain_zero_apply, abWitnessDerivA,
          trivial_lie_zero]
        ring }
  toLinearMap :=
    { toFun := fun w ↦ ⟨abWitnessDerivA.toLinearMap w.fst, 0⟩
      map_add' := fun _ _ ↦ TwistedMod.ext (map_add _ _ _) (add_zero _).symm
      map_smul' := fun _ _ ↦ TwistedMod.ext (map_smul _ _ _) (smul_zero _).symm }
  map_op' := fun w ↦ by
    let c := NonAbelianTwoCocycle.ofTwoCocycle abWitnessRep abWitnessCocycle
    let w' : TwistedMod c := w
    change twistedOp c ⟨abWitnessDerivA.toLinearMap w'.fst, 0⟩ =
      ⟨abWitnessDerivA.toLieDerivation (twistedOp c w').fst, 0⟩
    refine TwistedAlg.ext ?_ ?_
    · rw [twistedOp_fst, twistedOp_fst]
      exact abWitnessDerivA.map_op w'.fst
    · rw [twistedOp_snd, LinearMap.zero_apply, zero_add]
      dsimp only [c]
      rw [NonAbelianTwoCocycle.ofTwoCocycle_chi]
      change ⁅utE00, w'.fst⁆ 1 = 0
      rw [ut_bracket_e00_v]
      rfl
  map_lie_mod' := fun u w ↦ by
    let c := NonAbelianTwoCocycle.ofTwoCocycle abWitnessRep abWitnessCocycle
    let u' : TwistedAlg c := u
    let w' : TwistedMod c := w
    change (⟨abWitnessDerivA.toLinearMap ⁅u', w'⁆.fst, 0⟩ : TwistedMod c) =
      ⁅u', (⟨abWitnessDerivA.toLinearMap w'.fst, 0⟩ : TwistedMod c)⁆ +
        ⁅(⟨abWitnessDerivA.toLieDerivation u'.fst, 0⟩ : TwistedAlg c), w'⁆
    refine TwistedMod.ext ?_ ?_
    · rw [TwistedMod.add_fst, TwistedMod.lie_fst, TwistedMod.lie_fst, TwistedMod.lie_fst]
      exact abWitnessDerivA.map_lie_mod u'.fst w'.fst
    · rw [TwistedMod.add_snd, TwistedMod.lie_snd, TwistedMod.lie_snd]
      simp only [c, NonAbelianTwoCocycle.ofTwoCocycle_rhoM, NonAbelianTwoCocycle.ofTwoCocycle_mu,
        NonAbelianTwoCocycle.ofTwoCocycle_varpi, LieHom.coe_toLinearMap, map_zero, sub_zero,
        zero_sub, trivial_lie_zero, add_zero, abWitnessCocycle, abWitnessTwoCochain,
        LinearMap.zero_apply]
      change (0 : ℚ) =
        -(abWitnessRep.mu ⁅utE00, w'.fst⁆ u'.snd) + abWitnessRep.rhoM ⁅utE00, u'.fst⁆ w'.snd
      rw [ut_bracket_e00_v, abWitnessRep_mu, abWitnessRep_rhoM, ut_bracket_00, ut_bracket_11]
      simp

/-- Nontrivial derivation in `derSub abWitnessExt` projecting to `(ad E₀₀, E₀₀ • ·)` and
vanishing on `(B, M)`. -/
def abWitnessDerivE : derSub abWitnessExt :=
  ⟨abWitnessDerivRaw, (mem_derSub_iff abWitnessExt _).mpr
    ⟨fun _ ↦ ⟨0, TwistedAlg.ext (map_zero _) rfl⟩,
     fun _ ↦ ⟨0, TwistedMod.ext (map_zero _) rfl⟩⟩⟩

/-- Compatible derivation pair `(0, id, id)` on `(cocycleOfSection abWitnessExt abWitnessSec).toRep`
acting non-trivially under `derivWellsMap`. -/
def abWitnessDerivPair :
    CompatibleDerivPair (cocycleOfSection abWitnessExt abWitnessSec).toRep where
  dA := 0
  dB := LinearMap.id
  dM := LinearMap.id
  bd1' _ _ := by simp
  bd2' _ _ := by simp
  bd3' _ _ := by simp
  bd4' _ := by simp

/-- Joint non-vacuity witness on the non-split abelian extension `abWitnessExt`:
`abWitnessRep ≠ Rep.zero`, `abWitnessDerivE ≠ 0`, `derInduceHom` is nonzero on `abWitnessDerivE`,
and `derivWellsMap` is nonzero on `abWitnessDerivPair` (so `abWitnessDerivPair` is not
inducible). -/
theorem abWitness_joint :
    abWitnessRep ≠ Rep.zero (upperTriangularOp ℚ) (0 : ℚ →ₗ[ℚ] ℚ) ∧
      abWitnessDerivE ≠ 0 ∧
      derInduceHom abWitnessExt abWitnessSec abWitnessDerivE ≠ 0 ∧
      derivWellsMap abWitnessExt abWitnessSec abWitnessDerivPair ≠ 0 ∧
      ¬ IsDerivInducible abWitnessExt abWitnessSec abWitnessDerivPair := by
  have hrep : abWitnessRep ≠ Rep.zero (upperTriangularOp ℚ) (0 : ℚ →ₗ[ℚ] ℚ) := by
    intro h
    have h1 := congrArg (fun r : Rep (upperTriangularOp ℚ) (0 : ℚ →ₗ[ℚ] ℚ) ↦ r.mu ![0, 1] 1) h
    simp only [abWitnessRep_mu, mul_one, Rep.zero_mu, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  have hind : derInduceHom abWitnessExt abWitnessSec abWitnessDerivE ≠ 0 := by
    intro h
    have h2 := congrArg
      (fun p : CompatibleDerivPair (cocycleOfSection abWitnessExt abWitnessSec).toRep ↦
        p.dA.toLieDerivation utE01) h
    rw [derInduceHom_dA_toLieDerivation_apply] at h2
    have hv2 : abWitnessExt.projA (abWitnessDerivE.1.toLieDerivation
        (abWitnessSec.secA utE01)) = ⁅utE00, utE01⁆ := by
      change abWitnessDerivA.toLieDerivation (abWitnessExt.projA (abWitnessSec.secA utE01)) =
        ⁅utE00, utE01⁆
      rw [abWitnessSec.projA_secA utE01]
      rfl
    rw [hv2, ut_bracket_e00_e01] at h2
    have h01 := congrArg (fun x : TauCeti.upperTriangular ℚ (Fin 2) ↦ x.1 0 1) h2
    simp [utE01, utMat_01] at h01
  have hde : abWitnessDerivE ≠ 0 := fun h ↦ hind (by rw [h, map_zero])
  have hw : derivWellsMap abWitnessExt abWitnessSec abWitnessDerivPair ≠ 0 := by
    intro hz
    rw [derivWellsMap_apply,
      twoCocycleDerivAction_zero_id_id _ abWitnessDerivPair rfl rfl rfl] at hz
    obtain ⟨φ, hφ⟩ := (secondCohomologyMk_eq_zero_iff _).mp hz
    have hc : cocycleOfSection abWitnessExt abWitnessSec =
        NonAbelianTwoCocycle.ofTwoCocycle abWitnessRep abWitnessCocycle :=
      cocycleOfSection_ofNonAbelianTwoCocycle _
    have hr : (cocycleOfSection abWitnessExt abWitnessSec).toRep = abWitnessRep := by
      rw [hc]
      exact Rep.ext (LieHom.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
        (LieHom.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
        (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
    have hrB : ∀ x b, (cocycleOfSection abWitnessExt abWitnessSec).toRep.rhoB x b =
        abWitnessRep.rhoB x b := fun x b ↦ by rw [hr]
    have h1 := congrArg (fun g : twoCocycle (cocycleOfSection abWitnessExt abWitnessSec).toRep ↦
      (g : TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ ℚ).1 utE00 utE11)
        hφ
    rw [coe_d12Cocycle, d12_fst_apply, hrB, hrB] at h1
    have hf1 : ((cocycleOfSection abWitnessExt abWitnessSec).toTwoCocycle :
        TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ ℚ).1
          utE00 utE11 = 0 := by
      rw [NonAbelianTwoCocycle.coe_toTwoCocycle, NonAbelianTwoCocycle.toTwoCochain_fst, hc,
        NonAbelianTwoCocycle.ofTwoCocycle_omega]
      rfl
    rw [hf1, ut_bracket_e00_e11, map_zero, sub_zero, abWitnessRep_rhoB, abWitnessRep_rhoB,
      show utE00.1 0 0 = 1 from rfl, show utE11.1 0 0 = 0 from rfl,
      one_mul, zero_mul, sub_zero] at h1
    have h2 := congrArg (fun g : twoCocycle (cocycleOfSection abWitnessExt abWitnessSec).toRep ↦
      (g : TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ ℚ).2.2
        (![0, 1] : Fin 2 → ℚ)) hφ
    rw [coe_d12Cocycle, d12_snd_snd_apply] at h2
    have htop : upperTriangularOp ℚ ![0, 1] = utE11 := Subtype.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [coe_upperTriangularOp, utE11, utMat_00, utMat_01, utMat_10, utMat_11]
    have hf2 : ((cocycleOfSection abWitnessExt abWitnessSec).toTwoCocycle :
        TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ ℚ).2.2
          (![0, 1] : Fin 2 → ℚ) = 1 := by
      rw [NonAbelianTwoCocycle.coe_toTwoCocycle, NonAbelianTwoCocycle.toTwoCochain_snd_snd, hc,
        NonAbelianTwoCocycle.ofTwoCocycle_chi]
      rfl
    rw [htop, h1, neg_zero, zero_add, LinearMap.zero_apply, hf2] at h2
    exact zero_ne_one h2
  have hni : ¬ IsDerivInducible abWitnessExt abWitnessSec abWitnessDerivPair := by
    rw [isDerivInducible_iff_wells_eq_zero]
    exact hw
  exact ⟨hrep, hde, hind, hw, hni⟩

end AbelianJointWitness

section Erratum1Witness

/-- Over `ℚ`, `f := d12 rep (0, v ↦ ![v 0])` belongs to `twoCocycle rep` (satisfying
`IsTwoCocycle rep f` and `d rep 2 _ = 0`), while the sign-flipped expression
`- f.2.1 x ⁅y, v⁆ + f.2.1 y ⁅x, v⁆` is nonzero (`![2] ≠ 0`). -/
theorem erratum1_deltaM_sign_witness :
    let rep : Rep (upperTriangularOp ℚ) (0 : (Fin 1 → ℚ) →ₗ[ℚ] ℚ) :=
      Rep.zero (upperTriangularOp ℚ) (0 : (Fin 1 → ℚ) →ₗ[ℚ] ℚ)
    let φ : OneCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) ℚ (Fin 1 → ℚ) :=
      (0, { toFun := fun v ↦ ![v 0]
            map_add' := fun _ _ ↦ by ext i; fin_cases i; rfl
            map_smul' := fun _ _ ↦ by ext i; fin_cases i; rfl })
    let f := d12 rep φ
    IsTwoCocycle rep f ∧
      d rep 2 ((cochainTwoEquiv ℚ _ _ _ _).symm f) = 0 ∧
      ∃ (x y : TauCeti.upperTriangular ℚ (Fin 2)) (v : Fin 2 → ℚ),
        -f.2.1 ⁅x, y⁆ v + rep.mu v (f.1 x y) + rep.rhoM x (f.2.1 y v) -
          rep.rhoM y (f.2.1 x v) - f.2.1 x ⁅y, v⁆ + f.2.1 y ⁅x, v⁆ ≠ 0 := by
  intro rep φ f
  have hmem : f ∈ twoCocycle rep := d12_mem_twoCocycle rep φ
  have hcoc : IsTwoCocycle rep f := (mem_twoCocycle_iff rep).mp hmem
  have hdd : d rep 2 ((cochainTwoEquiv ℚ _ _ _ _).symm f) = 0 :=
    (isTwoCocycle_iff_d_two_eq_zero rep f).mp hcoc
  refine ⟨hcoc, hdd, utE00, utE01, ![0, 1], fun h ↦ ?_⟩
  have hf1 : f.2.1 ⁅utE00, utE01⁆ ![0, 1] = -![1] := by
    rw [ut_bracket_e00_e01]
    simp only [f, d12_snd_fst_apply, rep, Rep.zero_mu, Rep.zero_rhoM, LinearMap.zero_apply,
      neg_zero, zero_add]
    rw [ut_bracket_e01_v]
    ext i; fin_cases i; simp [φ]
  have hf2 : f.2.1 utE00 ⁅utE01, (![0, 1] : Fin 2 → ℚ)⁆ = -![1] := by
    simp only [f, d12_snd_fst_apply, rep, Rep.zero_mu, Rep.zero_rhoM, LinearMap.zero_apply,
      neg_zero, zero_add]
    rw [ut_bracket_e01_v, ut_bracket_e00_v]
    ext i; fin_cases i; simp [φ]
  have hf3 : f.2.1 utE01 ⁅utE00, (![0, 1] : Fin 2 → ℚ)⁆ = 0 := by
    have hbr : ⁅utE00, (![0, 1] : Fin 2 → ℚ)⁆ = 0 := by
      rw [ut_bracket_e00_v]
      ext i
      fin_cases i <;> rfl
    rw [hbr, map_zero]
  rw [hf1, hf2, hf3] at h
  simp only [rep, Rep.zero_mu, Rep.zero_rhoM, LinearMap.zero_apply, add_zero] at h
  have h0 := congrArg (fun w : Fin 1 → ℚ ↦ w 0) h
  norm_num at h0

section Erratum1b

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On `upperTriangularOp ℚ`, the Lie action bracket on `V` is non-vanishing, and replacing
`⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆` with `rep.rhoB (T v₁) v₂ - rep.rhoB (T v₂) v₁` (for
`B = (Fin 2 → ℚ)` with `LieRing.ofAssociativeRing` and `rep = Rep.zero`) annihilates
`θ = LinearMap.id` while `¬ IsTwoCocycle rep (0, 0, LinearMap.id)`. -/
theorem erratum1_partialOp_typo_witness :
    let S : ℚ →ₗ[ℚ] (Fin 2 → ℚ) := 0
    let rep := Rep.zero (upperTriangularOp ℚ) S
    let f : TwoCochain ℚ (TauCeti.upperTriangular ℚ (Fin 2)) (Fin 2 → ℚ) (Fin 2 → ℚ) ℚ :=
      (0, 0, LinearMap.id)
    (⁅upperTriangularOp ℚ ![1, 0], (![0, 1] : Fin 2 → ℚ)⁆ -
      ⁅upperTriangularOp ℚ ![0, 1], (![1, 0] : Fin 2 → ℚ)⁆ ≠ 0) ∧
    (∀ v₁ v₂ : Fin 2 → ℚ,
      rep.rhoB (upperTriangularOp ℚ v₁) (f.2.2 v₂) -
        rep.rhoB (upperTriangularOp ℚ v₂) (f.2.2 v₁) -
        S (rep.mu v₁ (f.2.2 v₂) - rep.mu v₂ (f.2.2 v₁)) -
        f.2.2 (rep.rhoB (upperTriangularOp ℚ v₁) v₂ - rep.rhoB (upperTriangularOp ℚ v₂) v₁) +
        f.1 (upperTriangularOp ℚ v₁) (upperTriangularOp ℚ v₂) -
        S (f.2.1 (upperTriangularOp ℚ v₁) v₂ - f.2.1 (upperTriangularOp ℚ v₂) v₁) = 0) ∧
    ¬ IsTwoCocycle rep f := by
  intro S rep f
  have hbr : (⁅upperTriangularOp ℚ ![1, 0], (![0, 1] : Fin 2 → ℚ)⁆ -
      ⁅upperTriangularOp ℚ ![0, 1], (![1, 0] : Fin 2 → ℚ)⁆) 0 = 1 := by
    change Matrix.mulVec (upperTriangularOp ℚ ![1, 0]).1 ![0, 1] 0 -
      Matrix.mulVec (upperTriangularOp ℚ ![0, 1]).1 ![1, 0] 0 = 1
    simp [Matrix.mulVec, dotProduct]
  refine ⟨fun h ↦ by
      have h0 := congrArg (fun v : Fin 2 → ℚ ↦ v 0) h
      change _ = (0 : ℚ) at h0
      linarith,
    fun v₁ v₂ ↦ by simp [rep, f, twoCochain_zero_apply], fun hcoc ↦ ?_⟩
  have h3 := ((isTwoCocycle_def rep f).mp hcoc).2.2 ![1, 0] ![0, 1]
  simp only [rep, Rep.zero_rhoB, Rep.zero_mu, zero_apply, LinearMap.zero_apply, S,
    map_zero, sub_self, zero_sub, f, LinearMap.id_coe, id_eq, twoCochain_zero_apply, add_zero,
    sub_zero] at h3
  have h0 := congrArg (fun v : Fin 2 → ℚ ↦ v 0) h3
  rw [Pi.neg_apply, hbr] at h0
  norm_num at h0

end Erratum1b

end Erratum1Witness

section Erratum2Witness

attribute [local instance 100] LieRing.ofAssociativeRing

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- `ZMod 2` carries a genuine `Field` instance. -/
theorem erratum2a_field_zmod2 : Nonempty (Field (ZMod 2)) := ⟨inferInstance⟩

/-- Over `ZMod 2`, `ω = LinearMap.mul (ZMod 2) (ZMod 2)` satisfies skew-symmetry
`ω x y + ω y x = 0` and all cocycle equations not involving `ω x x = 0`, yet `ω 1 1 ≠ 0` and
`⁅(⟨1, 0⟩ : RawTwistedAlg ω 0), ⟨1, 0⟩⁆ ≠ 0`, failing `LieRing` and `IsNonAbelianTwoCocycle`. -/
theorem erratum2a_char2_omega_witness :
    let T : ZMod 2 →ₗ[ZMod 2] ZMod 2 := 0
    let S : ZMod 2 →ₗ[ZMod 2] ZMod 2 := 0
    let ω : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2 := LinearMap.mul (ZMod 2) (ZMod 2)
    let ϖ : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2 := 0
    let χ : ZMod 2 →ₗ[ZMod 2] ZMod 2 := 0
    let μ : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2 := 0
    let ρB : ZMod 2 →ₗ[ZMod 2] Module.End (ZMod 2) (ZMod 2) := 0
    let ρM : ZMod 2 →ₗ[ZMod 2] Module.End (ZMod 2) (ZMod 2) := 0
    (∀ x y : ZMod 2, ω x y + ω y x = 0) ∧
    (∀ (x y a : ZMod 2), ρB x (ρB y a) - ρB y (ρB x a) - ρB ⁅x, y⁆ a = ⁅ω x y, a⁆) ∧
    (∀ x y z : ZMod 2,
      ρB x (ω y z) + ρB y (ω z x) + ρB z (ω x y) = ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y) ∧
    (∀ (x y v : ZMod 2),
      ϖ x ⁅y, v⁆ - ϖ y ⁅x, v⁆ - ϖ ⁅x, y⁆ v = ρM y (ϖ x v) - ρM x (ϖ y v) - μ v (ω x y)) ∧
    (∀ (x y m : ZMod 2), ρM x (ρM y m) - ρM y (ρM x m) = ρM ⁅x, y⁆ m + ⁅ω x y, m⁆) ∧
    (∀ (x a v : ZMod 2), ρM x (μ v a) - μ ⁅x, v⁆ a + ⁅a, ϖ x v⁆ = μ v (ρB x a)) ∧
    (∀ (x a m : ZMod 2), ρM x ⁅a, m⁆ - ⁅a, ρM x m⁆ = ⁅ρB x a, m⁆) ∧
    (∀ (v m : ZMod 2),
      ρB (T v) (S m) + ⁅χ v, S m⁆ = S (ρM (T v) m + ⁅χ v, m⁆ + μ v (S m))) ∧
    (∀ v₁ v₂ : ZMod 2,
      ρB (T v₁) (χ v₂) - ρB (T v₂) (χ v₁) + ⁅χ v₁, χ v₂⁆ + ω (T v₁) (T v₂) =
        S (ϖ (T v₁) v₂ - ϖ (T v₂) v₁) + χ (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
          S (μ v₁ (χ v₂) - μ v₂ (χ v₁))) ∧
    ω 1 1 ≠ 0 ∧
    ⁅(⟨1, 0⟩ : RawTwistedAlg ω ρB), (⟨1, 0⟩ : RawTwistedAlg ω ρB)⁆ ≠ 0 ∧
    ¬ IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM := by
  intro T S ω ϖ χ μ ρB ρM
  have hab : ∀ a b : ZMod 2, ⁅a, b⁆ = 0 := fun a b ↦ by
    change a * b - b * a = 0; ring
  refine ⟨fun x y ↦ ?_, fun x y a ↦ ?_, fun x y z ↦ ?_, fun x y v ↦ ?_, fun x y m ↦ ?_,
    fun x a v ↦ ?_, fun x a m ↦ ?_, fun v m ↦ ?_, fun v₁ v₂ ↦ ?_, ?_, ?_, ?_⟩
  · change x * y + y * x = 0; decide +revert
  · simp [ρB, hab]
  · simp [ρB, hab]
  · simp [ϖ, ρM, μ]
  · simp [ρM, hab]
  · simp [ρM, μ, ϖ, hab]
  · simp [ρM, ρB, hab]
  · simp [ρB, χ, S]
  · simp [ρB, χ, ω, T, S, ϖ, μ]
  · decide
  · intro h
    have hs := congrArg RawTwistedAlg.snd h
    simp [ω] at hs
  · intro h
    have hs := ((isNonAbelianTwoCocycle_def T S ω ϖ χ μ ρB ρM).mp h).1 1
    simp [ω] at hs

/-- Over `ℚ` with non-abelian `B = upperTriangular ℚ (Fin 2)`, `ρB x = x • LinearMap.id`
satisfies the nine non-abelian cocycle equations without derivation compatibility, yet
`ρB 1 ∉ Der(B)` and `RawTwistedAlg` fails the Jacobi identity. -/
theorem erratum2b_rhoB_not_der_witness :
    let B := TauCeti.upperTriangular ℚ (Fin 2)
    let V := TrivialLieModule ℚ ℚ PUnit.{1}
    let M := TrivialLieModule ℚ B PUnit.{1}
    let T : V →ₗ[ℚ] ℚ := 0
    let S : M →ₗ[ℚ] B := 0
    let ω : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] B := 0
    let ϖ : ℚ →ₗ[ℚ] V →ₗ[ℚ] M := 0
    let χ : V →ₗ[ℚ] B := 0
    let μ : V →ₗ[ℚ] B →ₗ[ℚ] M := 0
    let ρB : ℚ →ₗ[ℚ] Module.End ℚ B :=
      { toFun := fun x ↦ x • LinearMap.id
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_smul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_smul] }
    let ρM : ℚ →ₗ[ℚ] Module.End ℚ M := 0
    (∀ x : ℚ, ω x x = 0) ∧
    (∀ (x y : ℚ) (a : B), ρB x (ρB y a) - ρB y (ρB x a) - ρB ⁅x, y⁆ a = ⁅ω x y, a⁆) ∧
    (∀ x y z : ℚ,
      ρB x (ω y z) + ρB y (ω z x) + ρB z (ω x y) = ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y) ∧
    (∀ (x y : ℚ) (v : V),
      ϖ x ⁅y, v⁆ - ϖ y ⁅x, v⁆ - ϖ ⁅x, y⁆ v = ρM y (ϖ x v) - ρM x (ϖ y v) - μ v (ω x y)) ∧
    (∀ (x y : ℚ) (m : M), ρM x (ρM y m) - ρM y (ρM x m) = ρM ⁅x, y⁆ m + ⁅ω x y, m⁆) ∧
    (∀ (x : ℚ) (a : B) (v : V), ρM x (μ v a) - μ ⁅x, v⁆ a + ⁅a, ϖ x v⁆ = μ v (ρB x a)) ∧
    (∀ (x : ℚ) (a : B) (m : M), ρM x ⁅a, m⁆ - ⁅a, ρM x m⁆ = ⁅ρB x a, m⁆) ∧
    (∀ (v : V) (m : M),
      ρB (T v) (S m) + ⁅χ v, S m⁆ = S (ρM (T v) m + ⁅χ v, m⁆ + μ v (S m))) ∧
    (∀ v₁ v₂ : V,
      ρB (T v₁) (χ v₂) - ρB (T v₂) (χ v₁) + ⁅χ v₁, χ v₂⁆ + ω (T v₁) (T v₂) =
        S (ϖ (T v₁) v₂ - ϖ (T v₂) v₁) + χ (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
          S (μ v₁ (χ v₂) - μ v₂ (χ v₁))) ∧
    (¬ ∀ (x : ℚ) (a b : B), ρB x ⁅a, b⁆ = ⁅ρB x a, b⁆ + ⁅a, ρB x b⁆) ∧
    (¬ ∀ u v w : RawTwistedAlg ω ρB, ⁅u, ⁅v, w⁆⁆ = ⁅⁅u, v⁆, w⁆ + ⁅v, ⁅u, w⁆⁆) ∧
    ¬ IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM := by
  intro B V M T S ω ϖ χ μ ρB ρM
  have hab : ∀ x y : ℚ, ⁅x, y⁆ = 0 := fun x y ↦ by change x * y - y * x = 0; ring
  have hnotder : ¬ ∀ (x : ℚ) (a b : B), ρB x ⁅a, b⁆ = ⁅ρB x a, b⁆ + ⁅a, ρB x b⁆ := by
    intro h
    have h1 := h 1 utE01 utE11
    dsimp only [B, ρB, LinearMap.coe_mk, AddHom.coe_mk] at h1
    simp only [one_smul, LinearMap.id_apply] at h1
    rw [ut_bracket_e01_e11] at h1
    have h01 := congrArg (fun z : TauCeti.upperTriangular ℚ (Fin 2) ↦ z.1 0 1) h1
    rw [ut_add_entry, utE01, utMat_01] at h01
    linarith
  refine ⟨fun _ ↦ rfl, fun x y a ↦ ?_, fun _ _ _ ↦ by simp [ω], fun _ _ _ ↦ by simp [ϖ, ρM, μ],
    fun _ _ _ ↦ trivialPUnit_eq_zero _, fun _ _ _ ↦ by simp [ρM, μ, ϖ],
    fun _ _ _ ↦ trivialPUnit_eq_zero _, fun _ _ ↦ by simp [T, S, ρB, χ],
    fun _ _ ↦ by simp [T, S, ρB, χ, ω, ϖ, μ], hnotder, fun hjac ↦ ?_, fun hcoc ↦ ?_⟩
  · simp [ρB, hab, ω, mul_comm, ← mul_smul]
  · have hj := congrArg RawTwistedAlg.snd (hjac ⟨1, 0⟩ ⟨0, utE01⟩ ⟨0, utE11⟩)
    dsimp only [B] at hj
    simp only [RawTwistedAlg.lie_fst, RawTwistedAlg.lie_snd, RawTwistedAlg.add_snd, ω,
      LinearMap.zero_apply, zero_lie, zero_add, add_zero, sub_zero, ρB, LinearMap.coe_mk,
      AddHom.coe_mk, one_smul, zero_smul, LinearMap.id_apply, hab 1 0] at hj
    rw [ut_bracket_e01_e11] at hj
    have h01 := congrArg (fun z : TauCeti.upperTriangular ℚ (Fin 2) ↦ z.1 0 1) hj
    rw [ut_add_entry, utE01, utMat_01] at h01
    linarith
  · exact hnotder ((isNonAbelianTwoCocycle_def T S ω ϖ χ μ ρB ρM).mp hcoc).2.2.2.2.2.2.2.2.2.1

/-- Over `ℚ` with `B = upperTriangular ℚ (Fin 2)` and trivial `B`-module
`M = TrivialLieModule ℚ B ℚ`, `μ v a = v * a 0 1` satisfies the nine non-abelian cocycle
equations without `1`-cocycle compatibility, yet `μ 1 ∉ Z¹(B, M)` and `RawTwistedMod` fails
the Lie-module Jacobi identity. -/
theorem erratum2c_mu_not_cocycle_witness :
    let B := TauCeti.upperTriangular ℚ (Fin 2)
    let V := TrivialLieModule ℚ PUnit.{1} ℚ
    let M := TrivialLieModule ℚ B ℚ
    let T : V →ₗ[ℚ] PUnit.{1} := 0
    let S : M →ₗ[ℚ] B := 0
    let ω : PUnit.{1} →ₗ[ℚ] PUnit.{1} →ₗ[ℚ] B := 0
    let ϖ : PUnit.{1} →ₗ[ℚ] V →ₗ[ℚ] M := 0
    let χ : V →ₗ[ℚ] B := 0
    let μ : V →ₗ[ℚ] B →ₗ[ℚ] M :=
      { toFun := fun v ↦
          { toFun := fun a ↦
              (TrivialLieModule.equiv ℚ B ℚ).symm
                (TrivialLieModule.equiv ℚ PUnit.{1} ℚ v * a.1 0 1)
            map_add' := fun _ _ ↦ by
              apply (TrivialLieModule.equiv ℚ B ℚ).injective
              simp [map_add, mul_add]
            map_smul' := fun _ _ ↦ by
              apply (TrivialLieModule.equiv ℚ B ℚ).injective
              simp [map_smul]; ring }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          apply (TrivialLieModule.equiv ℚ B ℚ).injective
          simp [map_add, add_mul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          apply (TrivialLieModule.equiv ℚ B ℚ).injective
          simp [map_smul, mul_assoc] }
    let ρB : PUnit.{1} →ₗ[ℚ] Module.End ℚ B := 0
    let ρM : PUnit.{1} →ₗ[ℚ] Module.End ℚ M := 0
    (∀ x : PUnit.{1}, ω x x = 0) ∧
    (∀ (x y : PUnit.{1}) (a : B), ρB x (ρB y a) - ρB y (ρB x a) - ρB ⁅x, y⁆ a = ⁅ω x y, a⁆) ∧
    (∀ x y z : PUnit.{1},
      ρB x (ω y z) + ρB y (ω z x) + ρB z (ω x y) = ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y) ∧
    (∀ (x y : PUnit.{1}) (v : V),
      ϖ x ⁅y, v⁆ - ϖ y ⁅x, v⁆ - ϖ ⁅x, y⁆ v = ρM y (ϖ x v) - ρM x (ϖ y v) - μ v (ω x y)) ∧
    (∀ (x y : PUnit.{1}) (m : M), ρM x (ρM y m) - ρM y (ρM x m) = ρM ⁅x, y⁆ m + ⁅ω x y, m⁆) ∧
    (∀ (x : PUnit.{1}) (a : B) (v : V), ρM x (μ v a) - μ ⁅x, v⁆ a + ⁅a, ϖ x v⁆ = μ v (ρB x a)) ∧
    (∀ (x : PUnit.{1}) (a : B) (m : M), ρM x ⁅a, m⁆ - ⁅a, ρM x m⁆ = ⁅ρB x a, m⁆) ∧
    (∀ (v : V) (m : M),
      ρB (T v) (S m) + ⁅χ v, S m⁆ = S (ρM (T v) m + ⁅χ v, m⁆ + μ v (S m))) ∧
    (∀ v₁ v₂ : V,
      ρB (T v₁) (χ v₂) - ρB (T v₂) (χ v₁) + ⁅χ v₁, χ v₂⁆ + ω (T v₁) (T v₂) =
        S (ϖ (T v₁) v₂ - ϖ (T v₂) v₁) + χ (⁅T v₁, v₂⁆ - ⁅T v₂, v₁⁆) +
          S (μ v₁ (χ v₂) - μ v₂ (χ v₁))) ∧
    (¬ ∀ (v : V) (a b : B), μ v ⁅a, b⁆ = ⁅a, μ v b⁆ - ⁅b, μ v a⁆) ∧
    (¬ ∀ (u v : RawTwistedAlg ω ρB) (z : RawTwistedMod ϖ μ ρM),
      ⁅u, ⁅v, z⁆⁆ = ⁅⁅u, v⁆, z⁆ + ⁅v, ⁅u, z⁆⁆) ∧
    ¬ IsNonAbelianTwoCocycle T S ω ϖ χ μ ρB ρM := by
  intro B V M T S ω ϖ χ μ ρB ρM
  let v1 : V := (TrivialLieModule.equiv ℚ PUnit.{1} ℚ).symm 1
  have hnotz1 : ¬ ∀ (v : V) (a b : B), μ v ⁅a, b⁆ = ⁅a, μ v b⁆ - ⁅b, μ v a⁆ := by
    intro h
    have h1 := congrArg (TrivialLieModule.equiv ℚ B ℚ) (h v1 utE00 utE01)
    dsimp only [B, μ, v1, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [ut_bracket_e00_e01] at h1
    simp only [LinearEquiv.apply_symm_apply, one_mul, trivial_lie_zero, sub_self, map_zero,
      utE01, utMat_01] at h1
    exact one_ne_zero h1
  refine ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp [ρB, ω], fun _ _ _ ↦ by simp [ω],
    fun _ _ _ ↦ by simp [ϖ, ρM, ω], fun _ _ _ ↦ by simp [ρM, ω, trivial_lie_zero],
    fun _ _ _ ↦ by simp [ρM, μ, ϖ, ρB, trivial_lie_zero],
    fun _ _ _ ↦ by simp [ρM, ρB, trivial_lie_zero], fun _ _ ↦ by simp [T, S, ρB, χ],
    fun _ _ ↦ by simp [T, S, ρB, χ, ω, ϖ, μ], hnotz1, fun hmod ↦ ?_, fun hcoc ↦ ?_⟩
  · have hm := congrArg (fun z : RawTwistedMod ϖ μ ρM ↦ TrivialLieModule.equiv ℚ B ℚ z.snd)
      (hmod ⟨0, utE00⟩ ⟨0, utE01⟩ ⟨v1, 0⟩)
    dsimp only [B] at hm
    simp only [RawTwistedMod.lie_fst, RawTwistedMod.lie_snd, RawTwistedAlg.lie_fst,
      RawTwistedAlg.lie_snd, RawTwistedMod.add_snd, ω, ρB, ϖ, ρM, LinearMap.zero_apply,
      add_zero, sub_zero, zero_add, trivial_lie_zero, map_zero, μ, v1,
      LinearMap.coe_mk, AddHom.coe_mk, zero_sub, map_neg] at hm
    rw [ut_bracket_e00_e01] at hm
    simp only [LinearEquiv.apply_symm_apply, utE01, utMat_01, one_mul] at hm
    norm_num at hm
  · exact hnotz1 ((isNonAbelianTwoCocycle_def T S ω ϖ χ μ ρB ρM).mp hcoc).2.2.2.2.2.2.2.2.2.2

end Erratum2Witness

section Erratum3Witness

attribute [local instance 100] LieRing.ofAssociativeRing

local instance instIsLieAbelianRatE3 : IsLieAbelian ℚ :=
  isMulCommutative_iff_isLieAbelian.mp inferInstance

private lemma toRep_ofTwoCocycle {R A V B M : Type*} [CommRing R]
    [LieRing A] [LieAlgebra R A] [AddCommGroup V] [Module R V] [LieRingModule A V]
    [LieModule R A V] [LieRing B] [LieAlgebra R B] [AddCommGroup M] [Module R M]
    [LieRingModule B M] [IsLieAbelian B] [LieModule.IsTrivial B M]
    {T : V →ₗ[R] A} {S : M →ₗ[R] B} [LieModule.IsRelRotaBaxterOp T]
    (rep : Rep T S) (f : twoCocycle rep) :
    (NonAbelianTwoCocycle.ofTwoCocycle rep f).toRep = rep :=
  Rep.ext (LieHom.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
    (LieHom.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)
    (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)

/-- For the abelian target `B = ℚ`, `M = ℚ`, `S = 0` over `A = ℚ`, `V = ℚ`, `T = 0`, two
non-abelian `2`-cocycles have distinct underlying representations `rep₁ ≠ rep₂`, represent
distinct classes in `NonAbelianSecondCohomology T S`, lie in distinct `Rep` fibers under
`extAbEquivSigma`, and `c₂` does not come from `secondCohomology (Rep.zero T S)`. -/
theorem erratum3_abelian_sigma_witness :
    let T : ℚ →ₗ[ℚ] ℚ := 0
    let S : ℚ →ₗ[ℚ] ℚ := 0
    let rep₁ : Rep T S := Rep.zero T S
    let rep₂ : Rep T S :=
      { rhoB :=
          { toFun := fun x ↦ x • LinearMap.id
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
            map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc]
            map_lie' := fun {x y} ↦ LinearMap.ext fun b ↦ by
              simp [Ring.lie_def, mul_apply_eq_comp]
              ring }
        rhoM := 0
        mu := 0
        mu_lie' := fun _ _ _ ↦ by simp
        rhoB_op' := fun _ _ ↦ by simp [T, S] }
    let c₁ : NonAbelianTwoCocycle T S := NonAbelianTwoCocycle.ofTwoCocycle rep₁ 0
    let c₂ : NonAbelianTwoCocycle T S := NonAbelianTwoCocycle.ofTwoCocycle rep₂ 0
    rep₁ ≠ rep₂ ∧
    c₁.toRep ≠ c₂.toRep ∧
    nonAbelianSecondCohomologyMk c₁ ≠ nonAbelianSecondCohomologyMk c₂ ∧
    (extAbEquivSigma (extNabMk (ofNonAbelianTwoCocycle c₁))).1 ≠
      (extAbEquivSigma (extNabMk (ofNonAbelianTwoCocycle c₂))).1 ∧
    ∀ f : twoCocycle rep₁,
      nonAbelianSecondCohomologyMk (NonAbelianTwoCocycle.ofTwoCocycle rep₁ f) ≠
        nonAbelianSecondCohomologyMk c₂ := by
  intro T S rep₁ rep₂ c₁ c₂
  have hrep : rep₁ ≠ rep₂ := by
    intro h
    have h1 := congrArg (fun r : Rep T S ↦ r.rhoB 1 1) h
    simp [rep₁, rep₂] at h1
  have hcreps : c₁.toRep ≠ c₂.toRep := by
    intro h
    rw [toRep_ofTwoCocycle rep₁ 0, toRep_ofTwoCocycle rep₂ 0] at h
    exact hrep h
  have hmk : nonAbelianSecondCohomologyMk c₁ ≠ nonAbelianSecondCohomologyMk c₂ := by
    intro h
    have h1 := congrArg (fun q ↦ (nonAbelianSecondCohomologyEquivSigma q).1) h
    rw [nonAbelianSecondCohomologyEquivSigma_mk, nonAbelianSecondCohomologyEquivSigma_mk] at h1
    exact hcreps h1
  have hsig :
      (extAbEquivSigma (extNabMk (ofNonAbelianTwoCocycle c₁))).1 ≠
        (extAbEquivSigma (extNabMk (ofNonAbelianTwoCocycle c₂))).1 := by
    intro h
    rw [extAbEquivSigma_mk_fst, extAbEquivSigma_mk_fst,
      extensionRep_eq_toRep (ofNonAbelianTwoCocycle c₁) (canonicalSection c₁),
      extensionRep_eq_toRep (ofNonAbelianTwoCocycle c₂) (canonicalSection c₂),
      cocycleOfSection_ofNonAbelianTwoCocycle, cocycleOfSection_ofNonAbelianTwoCocycle] at h
    exact hcreps h
  refine ⟨hrep, hcreps, hmk, hsig, fun f hf ↦ ?_⟩
  have h1 := congrArg (fun q ↦ (nonAbelianSecondCohomologyEquivSigma q).1) hf
  rw [nonAbelianSecondCohomologyEquivSigma_mk, nonAbelianSecondCohomologyEquivSigma_mk] at h1
  dsimp only at h1
  rw [toRep_ofTwoCocycle rep₁ f, toRep_ofTwoCocycle rep₂ 0] at h1
  exact hrep h1

end Erratum3Witness

section Erratum4Witness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Split extension over `ℚ` with `A = B = PUnit`, `V = M = (ℕ → ℚ)`, and `T = S = 0`. -/
@[expose] def erratum4aExt :
    NonAbelianExtension
      (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})
      (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1}) :=
  ofNonAbelianTwoCocycle
    (NonAbelianTwoCocycle.zero
      (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})
      (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1}))

private def erratum4aShiftFwd (v m : ℕ → ℚ) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (fun n ↦ v (n + 1), fun n ↦ match n with | 0 => v 0 | n + 1 => m n)

private def erratum4aShiftInv (v m : ℕ → ℚ) : (ℕ → ℚ) × (ℕ → ℚ) :=
  (fun n ↦ match n with | 0 => m 0 | n + 1 => v n, fun n ↦ m (n + 1))

private lemma trivialNat_ext {u v : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ)}
    (h : ∀ n, TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) u n =
      TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) v n) : u = v :=
  (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).injective (funext h)

private def erratum4aAutMod :
    TwistedMod (NonAbelianTwoCocycle.zero
        (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})
        (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})) ≃ₗ[ℚ]
      TwistedMod (NonAbelianTwoCocycle.zero
        (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})
        (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})) where
  toFun w :=
    ⟨(TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).symm
        (erratum4aShiftFwd (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.fst)
          (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.snd)).1,
     (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).symm
        (erratum4aShiftFwd (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.fst)
          (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.snd)).2⟩
  invFun w :=
    ⟨(TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).symm
        (erratum4aShiftInv (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.fst)
          (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.snd)).1,
     (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).symm
        (erratum4aShiftInv (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.fst)
          (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.snd)).2⟩
  left_inv _ := TwistedMod.ext (trivialNat_ext fun n ↦ by cases n <;> rfl)
    (trivialNat_ext fun _ ↦ rfl)
  right_inv _ := TwistedMod.ext (trivialNat_ext fun _ ↦ rfl)
    (trivialNat_ext fun n ↦ by cases n <;> rfl)
  map_add' _ _ := TwistedMod.ext
    (trivialNat_ext fun _ ↦ by simp [erratum4aShiftFwd])
    (trivialNat_ext fun n ↦ by cases n <;> simp [erratum4aShiftFwd])
  map_smul' _ _ := TwistedMod.ext
    (trivialNat_ext fun _ ↦ by simp [erratum4aShiftFwd])
    (trivialNat_ext fun n ↦ by cases n <;> simp [erratum4aShiftFwd])

private lemma erratum4a_bracket_zero
    (u : TwistedAlg (NonAbelianTwoCocycle.zero
      (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})
      (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})))
    (w : TwistedMod (NonAbelianTwoCocycle.zero
      (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})
      (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1}))) :
    ⁅u, w⁆ = 0 := by
  refine TwistedMod.ext (trivial_lie_zero _ _ _ _) ?_
  rw [TwistedMod.lie_snd]
  simp [trivial_lie_zero]

/-- Linear/Lie automorphism `γ` of `erratum4aExt.op` acting as the identity on `A ⊕ B`, shifting
`M` rightward by `1` (`M 0 ↦ M 1 ↦ ...`, `V 0 ↦ M 0`), and shifting `V` leftward (`V (n+1) ↦ V n`).
-/
def erratum4aAut : Equiv erratum4aExt.op erratum4aExt.op where
  toLieEquiv := LieEquiv.refl
  toLinearEquiv := erratum4aAutMod
  map_op' := fun _ ↦ TwistedAlg.ext rfl rfl
  map_lie_mod' := fun u w ↦ by
    let u' : TwistedAlg (NonAbelianTwoCocycle.zero
        (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})
        (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})) := u
    let w' : TwistedMod (NonAbelianTwoCocycle.zero
        (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})
        (0 : TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ) →ₗ[ℚ] PUnit.{1})) := w
    change erratum4aAutMod ⁅u', w'⁆ = ⁅u', erratum4aAutMod w'⁆
    rw [erratum4a_bracket_zero u' w', erratum4a_bracket_zero u' _, map_zero]

/-- Over `ℚ` with `A = B = PUnit` and `V = M = (ℕ → ℚ)`, the shift automorphism `erratum4aAut`
preserves `B` and `M` forward (`γ₁(B) ⊆ B`, `γ₂(M) ⊆ M`), yet `γ₂(M) ⊊ M`, so `γ ∉ autSub E`
and `γ⁻¹` fails forward invariance. -/
theorem erratum4a_autSub_witness :
    let M := TrivialLieModule ℚ PUnit.{1} (ℕ → ℚ)
    let E := erratum4aExt
    let γ : Equiv E.op E.op := erratum4aAut
    (∀ a : PUnit.{1}, ∃ b : PUnit.{1}, γ.toLieEquiv (E.inclA a) = E.inclA b) ∧
    (∀ m : M, ∃ m' : M, γ.toLinearEquiv (E.inclV m) = E.inclV m') ∧
    (¬ ∃ m' : M, γ.toLinearEquiv (E.inclV m') =
      E.inclV ((TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).symm fun _ ↦ 1)) ∧
    γ ∉ autSub E ∧
    ¬ ∀ m : M, ∃ m' : M, γ⁻¹.toLinearEquiv (E.inclV m) = E.inclV m' := by
  intro M E γ
  have hfwdA : ∀ a : PUnit.{1}, ∃ b : PUnit.{1}, γ.toLieEquiv (E.inclA a) = E.inclA b :=
    fun a ↦ ⟨a, TwistedAlg.ext rfl rfl⟩
  have hfwdV : ∀ m : M, ∃ m' : M, γ.toLinearEquiv (E.inclV m) = E.inclV m' := by
    intro m
    refine ⟨(TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).symm
      (fun n ↦ match n with | 0 => 0 | n + 1 => TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) m n),
      ?_⟩
    change erratum4aAutMod ⟨0, m⟩ = ⟨0, _⟩
    exact TwistedMod.ext
      (trivialNat_ext fun _ ↦ by simp [erratum4aAutMod, erratum4aShiftFwd])
      (trivialNat_ext fun n ↦ by cases n <;> simp [erratum4aAutMod, erratum4aShiftFwd])
  have hns : ¬ ∃ m' : M, γ.toLinearEquiv (E.inclV m') =
      E.inclV ((TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).symm fun _ ↦ 1) := by
    rintro ⟨m', hm'⟩
    have h0 := congrArg
      (fun w : E.EMod ↦ TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.snd 0) hm'
    exact zero_ne_one h0
  have hnotmem : γ ∉ autSub E := fun h ↦ hns (((mem_autSub_iff E γ).mp h).2.2.2 _)
  have hinv : ¬ ∀ m : M, ∃ m' : M, γ⁻¹.toLinearEquiv (E.inclV m) = E.inclV m' := by
    intro h
    obtain ⟨m', hm'⟩ := h ((TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).symm fun _ ↦ 1)
    rw [LieAlgebra.RelRotaBaxter.Equiv.inv_toLinearEquiv] at hm'
    change erratum4aAutMod.symm
        ⟨0, (TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ)).symm fun _ ↦ 1⟩ =
      ⟨0, m'⟩ at hm'
    have h0 := congrArg
      (fun w : TwistedMod (NonAbelianTwoCocycle.zero
          (0 : M →ₗ[ℚ] PUnit.{1}) (0 : M →ₗ[ℚ] PUnit.{1})) ↦
        TrivialLieModule.equiv ℚ PUnit.{1} (ℕ → ℚ) w.fst 0) hm'
    simp only [erratum4aAutMod, erratum4aShiftInv, LinearEquiv.coe_symm_mk,
      LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at h0
    exact one_ne_zero h0
  exact ⟨hfwdA, hfwdV, hns, hnotmem, hinv⟩

/-- Over `ℚ` with `A = B = PUnit` and `V = M = ℚ`, the zero derivation belongs to `derSub E`,
yet its image on `M` is `{0} ⊊ M` (not surjective onto `M`). -/
theorem erratum4b_derSub_witness :
    let V := TrivialLieModule ℚ PUnit.{1} ℚ
    let M := TrivialLieModule ℚ PUnit.{1} ℚ
    let T : V →ₗ[ℚ] PUnit.{1} := 0
    let S : M →ₗ[ℚ] PUnit.{1} := 0
    let E := ofNonAbelianTwoCocycle (NonAbelianTwoCocycle.zero T S)
    (0 : LieAlgebra.RelRotaBaxter.Derivation E.op) ∈ derSub E ∧
    ¬ ∃ m' : M,
      (0 : LieAlgebra.RelRotaBaxter.Derivation E.op).toLinearMap
          (E.inclV m') = E.inclV ((TrivialLieModule.equiv ℚ PUnit.{1} ℚ).symm 1) := by
  intro V M T S E
  refine ⟨(derSub E).zero_mem, ?_⟩
  rintro ⟨m', hm'⟩
  have h1 : (0 : E.EMod) = E.inclV ((TrivialLieModule.equiv ℚ PUnit.{1} ℚ).symm 1) := hm'
  change (0 : TwistedMod (NonAbelianTwoCocycle.zero T S)) =
    ⟨0, (TrivialLieModule.equiv ℚ PUnit.{1} ℚ).symm 1⟩ at h1
  have h0 := congrArg
    (fun w : TwistedMod (NonAbelianTwoCocycle.zero T S) ↦
      TrivialLieModule.equiv ℚ PUnit.{1} ℚ w.snd) h1
  change (0 : ℚ) = 1 at h0
  exact zero_ne_one h0

end Erratum4Witness

section Erratum5Witness

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma prod_rat_lie_zero (u v : ℚ × ℚ) : ⁅u, v⁆ = 0 :=
  Prod.ext (by change u.1 * v.1 - v.1 * u.1 = 0; ring)
    (by change u.2 * v.2 - v.2 * u.2 = 0; ring)

/-- Omitting `β₁⁻¹` in `ρ_{B,(α,β)}(x)(a) = β₁(ρ_B(α₁⁻¹ x) a)` violates the `rhoB` action defect
identity for `A = B = ℚ × ℚ`, `ρB (x₁, x₂) (a₁, a₂) = (x₁ * a₁, x₂ * a₂)`, `α = 1`, and
`β₁ (a₁, a₂) = (a₂, a₁)`, whereas `c.act α β` satisfies `IsNonAbelianTwoCocycle`. -/
theorem erratum5_inc3_witness :
    let V := TrivialLieModule ℚ (ℚ × ℚ) PUnit.{1}
    let M := TrivialLieModule ℚ (ℚ × ℚ) PUnit.{1}
    let T : V →ₗ[ℚ] (ℚ × ℚ) := 0
    let S : M →ₗ[ℚ] (ℚ × ℚ) := 0
    let rhoB0 : (ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ) :=
      { toFun := fun x ↦
          { toFun := fun a ↦ (x.1 * a.1, x.2 * a.2)
            map_add' := fun _ _ ↦ Prod.ext (mul_add _ _ _) (mul_add _ _ _)
            map_smul' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp; ring) }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (add_mul _ _ _) (add_mul _ _ _)
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (by simp; ring) (by simp; ring) }
    let c : NonAbelianTwoCocycle T S :=
      { omega := 0, varpi := 0, chi := 0, mu := 0, rhoB := rhoB0, rhoM := 0
        omega_self' := fun _ ↦ rfl
        l2' := fun x y a ↦ by
          simp only [rhoB0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
            prod_rat_lie_zero, Prod.fst_zero, Prod.snd_zero, zero_mul]
          exact Prod.ext (by simp; ring) (by simp; ring)
        l3' := fun _ _ _ ↦ by simp
        l4' := fun _ _ _ ↦ (TrivialLieModule.equiv ℚ (ℚ × ℚ) PUnit.{1}).injective rfl
        l5' := fun _ _ _ ↦ (TrivialLieModule.equiv ℚ (ℚ × ℚ) PUnit.{1}).injective rfl
        l6' := fun _ _ _ ↦ (TrivialLieModule.equiv ℚ (ℚ × ℚ) PUnit.{1}).injective rfl
        l7' := fun _ _ _ ↦ (TrivialLieModule.equiv ℚ (ℚ × ℚ) PUnit.{1}).injective rfl
        l8' := fun _ _ ↦ by simp [T, S, rhoB0]
        l9' := fun _ _ ↦ by simp [T, S, rhoB0]
        rhoB_der' := fun _ _ _ ↦ by simp [prod_rat_lie_zero]
        mu_cocycle' := fun _ _ _ ↦ (TrivialLieModule.equiv ℚ (ℚ × ℚ) PUnit.{1}).injective rfl }
    let α : Equiv T T := 1
    let β : Equiv S S :=
      { toLieEquiv :=
          { toFun := fun a ↦ (a.2, a.1)
            invFun := fun a ↦ (a.2, a.1)
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            map_lie' := fun {u v} ↦ Prod.ext
              (by change u.2 * v.2 - v.2 * u.2 = u.2 * v.2 - v.2 * u.2; rfl)
              (by change u.1 * v.1 - v.1 * u.1 = u.1 * v.1 - v.1 * u.1; rfl) }
        toLinearEquiv := LinearEquiv.refl ℚ M
        map_op' := fun _ ↦ by simp [S, Prod.mk_zero_zero]
        map_lie_mod' := fun _ _ ↦ (TrivialLieModule.equiv ℚ (ℚ × ℚ) PUnit.{1}).injective rfl }
    let rhoBUnpatched : (ℚ × ℚ) →ₗ[ℚ] Module.End ℚ (ℚ × ℚ) :=
      { toFun := fun x ↦ β.toLieEquiv.toLinearEquiv.toLinearMap.comp (c.rhoB (α.toLieEquiv.symm x))
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
    IsNonAbelianTwoCocycle T S (c.act α β).omega (c.act α β).varpi (c.act α β).chi
      (c.act α β).mu (c.act α β).rhoB (c.act α β).rhoM ∧
    ¬ IsNonAbelianTwoCocycle T S (c.act α β).omega (c.act α β).varpi (c.act α β).chi
      (c.act α β).mu rhoBUnpatched (c.act α β).rhoM := by
  intro V M T S rhoB0 c α β rhoBUnpatched
  refine ⟨(c.act α β).toIsNonAbelianTwoCocycle, fun h ↦ ?_⟩
  have hl2 := ((isNonAbelianTwoCocycle_def T S _ _ _ _ rhoBUnpatched _).mp h).2.1
    (1, 0) (0, 1) (1, 0)
  have h0 := congrArg Prod.fst hl2
  simp only [NonAbelianTwoCocycle.act_omega, LinearMap.zero_apply, map_zero, prod_rat_lie_zero,
    rhoBUnpatched, c, α, β, rhoB0] at h0
  norm_num at h0

end Erratum5Witness

section Erratum6Witness

/-- On `upperTriangularOp ℚ` with `c = adjointSplitCocycle`, `α = 1`, and
`β = upperTriangularScaleEquiv`, the componentwise difference `(c.act α β) - c` violates
`IsNonAbelianTwoCocycle` (its `rhoB` action defect fails at `E₀₀, E₀₁, E₁₁`). -/
theorem erratum6_wells_diff_witness :
    let T := upperTriangularOp ℚ
    let c := adjointSplitCocycle
    let α : Equiv T T := 1
    let β : Equiv T T := upperTriangularScaleEquiv
    ¬ IsNonAbelianTwoCocycle T T
      ((c.act α β).omega - c.omega)
      ((c.act α β).varpi - c.varpi)
      ((c.act α β).chi - c.chi)
      ((c.act α β).mu - c.mu)
      ((c.act α β).rhoB - c.rhoB)
      ((c.act α β).rhoM - c.rhoM) := by
  intro T c α β h
  have hl2 := ((isNonAbelianTwoCocycle_def T T _ _ _ _ ((c.act α β).rhoB - c.rhoB) _).mp h).2.1
    utE00 utE01 utE11
  have h1 : ((c.act α β).rhoB - c.rhoB) utE01 utE11 = utE01 := by
    simp only [LinearMap.sub_apply, NonAbelianTwoCocycle.act_rhoB, α, Equiv.one_toLieEquiv,
      LieEquiv.refl_symm, LieEquiv.refl_apply, c, adjointSplitCocycle_rhoB, β,
      scale_symm_utE11, ut_bracket_e01_e11, scale_utE01, two_smul, add_sub_cancel_right]
  have h2 : ((c.act α β).rhoB - c.rhoB) utE00 utE01 = 0 := by
    simp only [LinearMap.sub_apply, NonAbelianTwoCocycle.act_rhoB, α, Equiv.one_toLieEquiv,
      LieEquiv.refl_symm, LieEquiv.refl_apply, c, adjointSplitCocycle_rhoB, β,
      scale_symm_utE01, ut_bracket_e00_e01, map_smul, scale_utE01, smul_smul]
    norm_num
  have h3 : ((c.act α β).rhoB - c.rhoB) utE00 utE11 = 0 := by
    simp only [LinearMap.sub_apply, NonAbelianTwoCocycle.act_rhoB, α, Equiv.one_toLieEquiv,
      LieEquiv.refl_symm, LieEquiv.refl_apply, c, adjointSplitCocycle_rhoB, β,
      scale_symm_utE11, ut_bracket_e00_e11, map_zero, sub_self]
  rw [h1, h3, ut_bracket_e00_e01, h1, h2] at hl2
  simp only [c, adjointSplitCocycle_omega, NonAbelianTwoCocycle.act_omega, LinearMap.sub_apply,
    LinearMap.zero_apply, map_zero, sub_self, zero_lie, sub_zero, zero_sub] at hl2
  have h01 := congrArg (fun z : TauCeti.upperTriangular ℚ (Fin 2) ↦ z.1 0 1) hl2
  simp [utE01, utMat_01] at h01

end Erratum6Witness

end Papers.arxiv_2404_02752
