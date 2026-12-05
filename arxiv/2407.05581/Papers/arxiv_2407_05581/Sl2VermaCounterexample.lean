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

public import Papers.arxiv_2407_05581.Sl2Biderivations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Infinite-Dimensional Verma Counterexample for `sl₂(ℂ)` (`arXiv:2407.05581` §2)

Constructs an explicit nonzero symmetric biderivation on the infinite-dimensional irreducible
Verma module `M(-2)` (`Polynomial ℂ`) over `sl₂(ℂ)` (`LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`),
proving that the finite-dimensionality hypothesis on `V` is essential in Lemma 2.3 of Shiyuan
Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`, lines 251–253).

## Main declarations

- `Papers.arxiv_2407_05581.sl2_verma_negTwo_isIrreducible_symmetricBiderivation_ne_zero`:
  counterexample on the Verma module `M(-2)` (`Polynomial ℂ`) showing that infinite-dimensional
  irreducible `sl (Fin 2) ℂ`-modules admit nonzero symmetric biderivations.

## Source correspondence

- Section 2 (`main.tex`, lines 251–253):
  sharpness counterexample to unamended Lemma 2.3 omitting finite-dimensionality.

## Formalization notes

Lemma 2.3 (, lines 251–253) omits both the word "symmetric" and the
finite-dimensionality hypothesis on the irreducible `sl₂(ℂ)`-module `V`. Even symmetric
biderivations into an infinite-dimensional irreducible `sl₂(ℂ)`-module can be nonzero, as
witnessed by `sl2_verma_negTwo_isIrreducible_symmetricBiderivation_ne_zero` on `M(-2)`.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti

/-! ### Infinite-dimensional irreducible Verma counterexample -/

section VermaCounterexample

private abbrev Sl2V := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

private noncomputable def sl2VE : Sl2V := TauCeti.slFinTwoBasis ℂ 0
private noncomputable def sl2VF : Sl2V := TauCeti.slFinTwoBasis ℂ 1
private noncomputable def sl2VH : Sl2V := TauCeti.slFinTwoBasis ℂ 2

private theorem bracket_sl2VE_sl2VF : ⁅sl2VE, sl2VF⁆ = sl2VH :=
  TauCeti.lie_slFinTwoBasis_zero_one ℂ

private theorem bracket_sl2VH_sl2VE : ⁅sl2VH, sl2VE⁆ = (2 : ℂ) • sl2VE :=
  TauCeti.lie_slFinTwoBasis_two_zero ℂ

private theorem bracket_sl2VH_sl2VF : ⁅sl2VH, sl2VF⁆ = -((2 : ℂ) • sl2VF) :=
  TauCeti.lie_slFinTwoBasis_two_one ℂ

private theorem bracket_sl2VF_sl2VE : ⁅sl2VF, sl2VE⁆ = -sl2VH := by
  rw [← lie_skew, bracket_sl2VE_sl2VF]

private theorem bracket_sl2VF_sl2VH : ⁅sl2VF, sl2VH⁆ = (2 : ℂ) • sl2VF := by
  rw [← lie_skew, bracket_sl2VH_sl2VF, neg_neg]

private theorem bracket_sl2VE_sl2VH : ⁅sl2VE, sl2VH⁆ = -((2 : ℂ) • sl2VE) := by
  rw [← lie_skew, bracket_sl2VH_sl2VE]

private noncomputable def vermaE : Module.End ℂ (Polynomial ℂ) where
  toFun p := -(Polynomial.X * Polynomial.derivative (Polynomial.derivative p) +
    (2 : ℂ) • Polynomial.derivative p)
  map_add' _ _ := by simp only [map_add, mul_add, smul_add]; abel
  map_smul' c _ := by
    simp only [map_smul, Algebra.mul_smul_comm, smul_comm c (2 : ℂ), smul_add, smul_neg,
      RingHom.id_apply]

private noncomputable def vermaF : Module.End ℂ (Polynomial ℂ) where
  toFun p := Polynomial.X * p
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp only [Algebra.mul_smul_comm, RingHom.id_apply]

private noncomputable def vermaH : Module.End ℂ (Polynomial ℂ) where
  toFun p := -((2 : ℂ) • p + (2 : ℂ) • (Polynomial.X * Polynomial.derivative p))
  map_add' _ _ := by simp only [map_add, mul_add, smul_add]; abel
  map_smul' c _ := by
    simp only [map_smul, Algebra.mul_smul_comm, smul_comm c (2 : ℂ), smul_add, smul_neg,
      RingHom.id_apply]

private lemma two_smul_poly (p : Polynomial ℂ) : (2 : ℂ) • p = (2 : Polynomial ℂ) * p := by
  rw [Polynomial.smul_eq_C_mul, map_ofNat]

private lemma vermaE_comp_vermaF : vermaE.comp vermaF = vermaF.comp vermaE + vermaH := by
  rw [← sub_eq_iff_eq_add']; ext p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, vermaE, vermaF, vermaH, LinearMap.coe_mk,
    AddHom.coe_mk, two_smul_poly, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
    map_add]
  ring_nf

private lemma vermaH_comp_vermaE :
    vermaH.comp vermaE = vermaE.comp vermaH + (2 : ℂ) • vermaE := by
  rw [← sub_eq_iff_eq_add']; ext p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, vermaH, vermaE,
    LinearMap.coe_mk, AddHom.coe_mk, two_smul_poly, map_neg, map_add, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.derivative_ofNat, zero_mul, zero_add, one_mul]
  ring_nf

private lemma vermaH_comp_vermaF :
    vermaH.comp vermaF = vermaF.comp vermaH - (2 : ℂ) • vermaF := by
  rw [eq_sub_iff_add_eq]; ext p
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, vermaH, vermaF,
    LinearMap.coe_mk, AddHom.coe_mk, two_smul_poly, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul]
  ring_nf

private lemma sl2_bracket_eq (x y : Sl2V) :
    ⁅x, y⁆ = (2 * ((TauCeti.slFinTwoBasis ℂ).repr x 2 * (TauCeti.slFinTwoBasis ℂ).repr y 0 -
        (TauCeti.slFinTwoBasis ℂ).repr x 0 * (TauCeti.slFinTwoBasis ℂ).repr y 2)) • sl2VE +
      (2 * ((TauCeti.slFinTwoBasis ℂ).repr x 1 * (TauCeti.slFinTwoBasis ℂ).repr y 2 -
        (TauCeti.slFinTwoBasis ℂ).repr x 2 * (TauCeti.slFinTwoBasis ℂ).repr y 1)) • sl2VF +
      ((TauCeti.slFinTwoBasis ℂ).repr x 0 * (TauCeti.slFinTwoBasis ℂ).repr y 1 -
        (TauCeti.slFinTwoBasis ℂ).repr x 1 * (TauCeti.slFinTwoBasis ℂ).repr y 0) • sl2VH := by
  have hdec (u : Sl2V) : u = (TauCeti.slFinTwoBasis ℂ).repr u 0 • sl2VE +
      (TauCeti.slFinTwoBasis ℂ).repr u 1 • sl2VF + (TauCeti.slFinTwoBasis ℂ).repr u 2 • sl2VH := by
    conv_lhs => rw [← (TauCeti.slFinTwoBasis ℂ).sum_repr u, Fin.sum_univ_three]
    rfl
  conv_lhs => rw [hdec x, hdec y]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, bracket_sl2VE_sl2VF,
    bracket_sl2VF_sl2VE, bracket_sl2VH_sl2VE, bracket_sl2VE_sl2VH, bracket_sl2VH_sl2VF,
    bracket_sl2VF_sl2VH]
  module

private noncomputable def vermaAct : Sl2V →ₗ[ℂ] Module.End ℂ (Polynomial ℂ) where
  toFun x := (TauCeti.slFinTwoBasis ℂ).repr x 0 • vermaE +
    (TauCeti.slFinTwoBasis ℂ).repr x 1 • vermaF + (TauCeti.slFinTwoBasis ℂ).repr x 2 • vermaH
  map_add' _ _ := by simp only [map_add, Finsupp.add_apply, add_smul]; abel
  map_smul' _ _ := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul, smul_add, RingHom.id_apply]

private lemma vermaAct_sl2VE : vermaAct sl2VE = vermaE := by
  simp only [vermaAct, LinearMap.coe_mk, AddHom.coe_mk, sl2VE, Module.Basis.repr_self,
    Finsupp.single_apply]; norm_num

private lemma vermaAct_sl2VF : vermaAct sl2VF = vermaF := by
  simp only [vermaAct, LinearMap.coe_mk, AddHom.coe_mk, sl2VF, Module.Basis.repr_self,
    Finsupp.single_apply]; norm_num

private lemma vermaAct_sl2VH : vermaAct sl2VH = vermaH := by
  simp only [vermaAct, LinearMap.coe_mk, AddHom.coe_mk, sl2VH, Module.Basis.repr_self,
    Finsupp.single_apply]; norm_num

private lemma vermaAct_lie (x y : Sl2V) :
    vermaAct ⁅x, y⁆ = (vermaAct x).comp (vermaAct y) - (vermaAct y).comp (vermaAct x) := by
  rw [sl2_bracket_eq x y, map_add, map_add, map_smul, map_smul, map_smul,
    vermaAct_sl2VE, vermaAct_sl2VF, vermaAct_sl2VH]
  simp only [vermaAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.smul_comp, LinearMap.comp_smul, vermaE_comp_vermaF, vermaH_comp_vermaE,
    vermaH_comp_vermaF]
  module

private lemma vermaSubmodule_eq_top (S : Submodule ℂ (Polynomial ℂ))
    (hE : ∀ p ∈ S, vermaE p ∈ S) (hF : ∀ p ∈ S, vermaF p ∈ S)
    (hne : ∃ p ∈ S, p ≠ 0) : S = ⊤ := by
  have hone : (1 : Polynomial ℂ) ∈ S := by
    suffices ∀ n : ℕ, ∀ p : Polynomial ℂ, p ∈ S → p ≠ 0 → p.natDegree ≤ n →
        (1 : Polynomial ℂ) ∈ S by
      obtain ⟨p, hpS, hp0⟩ := hne; exact this p.natDegree p hpS hp0 le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hpS hp0 hdeg
      by_cases hdeg0 : p.natDegree = 0
      · have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : p.coeff 0 ≠ 0 := fun h0 ↦ hp0 (by rw [hpC, h0, map_zero])
        have hsmul : (p.coeff 0)⁻¹ • Polynomial.C (p.coeff 0) = (1 : Polynomial ℂ) := by
          rw [Polynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one]
        rw [← hpC] at hsmul; rw [← hsmul]; exact S.smul_mem _ hpS
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hdeg0
        have hcoeff : (vermaE p).coeff k = -((k + 1 : ℂ) * (k + 2 : ℂ) * p.coeff (k + 1)) := by
          simp only [vermaE, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.coeff_neg,
            Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_derivative]
          cases k with
          | zero => simp only [Polynomial.coeff_X_mul_zero, Nat.cast_zero, zero_add]; ring
          | succ m =>
            simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
        have hEp0 : vermaE p ≠ 0 := fun h0 ↦ by
          have hc0 : (vermaE p).coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
          rw [hcoeff] at hc0
          have hlead : p.coeff (k + 1) ≠ 0 := by
            rw [← Nat.succ_eq_add_one, ← hk, Polynomial.coeff_natDegree]
            exact Polynomial.leadingCoeff_ne_zero.mpr hp0
          exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero k)
            (by exact_mod_cast Nat.succ_ne_zero (k + 1))) hlead)) hc0
        have hEdeg : (vermaE p).natDegree < p.natDegree := by
          change (-(Polynomial.X * Polynomial.derivative (Polynomial.derivative p) +
            (2 : ℂ) • Polynomial.derivative p)).natDegree < p.natDegree
          rw [Polynomial.natDegree_neg]
          have h1 : (Polynomial.X * Polynomial.derivative (Polynomial.derivative p)).natDegree ≤
              k := by
            cases k with
            | zero =>
              have hd1 : (Polynomial.derivative p).natDegree = 0 := by
                have := Polynomial.natDegree_derivative_le p; omega
              rw [Polynomial.eq_C_of_natDegree_eq_zero hd1, Polynomial.derivative_C, mul_zero,
                Polynomial.natDegree_zero]
            | succ m =>
              have := Polynomial.natDegree_derivative_le p
              have := Polynomial.natDegree_derivative_le (Polynomial.derivative p)
              have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X)
                (q := Polynomial.derivative (Polynomial.derivative p))
              rw [Polynomial.natDegree_X] at hmul; omega
          have h2 : ((2 : ℂ) • Polynomial.derivative p).natDegree ≤ k := by
            have := Polynomial.natDegree_smul_le (2 : ℂ) (Polynomial.derivative p)
            have := Polynomial.natDegree_derivative_le p; omega
          have := Polynomial.natDegree_add_le
            (Polynomial.X * Polynomial.derivative (Polynomial.derivative p))
            ((2 : ℂ) • Polynomial.derivative p)
          omega
        exact ih (vermaE p).natDegree (lt_of_lt_of_le hEdeg hdeg)
          (vermaE p) (hE p hpS) hEp0 le_rfl
  have hpow (k : ℕ) : Polynomial.X ^ k ∈ S := by
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ']; exact hF _ ih
  rw [eq_top_iff]; intro q _; rw [Polynomial.as_sum_support_C_mul_X_pow q]
  exact S.sum_mem fun i _ ↦ by rw [← Polynomial.smul_eq_C_mul]; exact S.smul_mem _ (hpow i)

private noncomputable def vermaDelta : Sl2V →ₗ[ℂ] Sl2V →ₗ[ℂ] Polynomial ℂ :=
  let r := (TauCeti.slFinTwoBasis ℂ).repr
  LinearMap.mk₂ ℂ
    (fun x y ↦ (r x 0 * r y 1 + r x 1 * r y 0 - 4 * (r x 2 * r y 2)) • (1 : Polynomial ℂ) +
      (2 * (r x 1 * r y 2 + r x 2 * r y 1)) • Polynomial.X +
      (-(1 / 2 : ℂ) * (r x 1 * r y 1)) • Polynomial.X ^ 2)
    (fun _ _ _ ↦ by simp only [map_add, Finsupp.add_apply]; module)
    (fun _ _ _ ↦ by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; module)
    (fun _ _ _ ↦ by simp only [map_add, Finsupp.add_apply]; module)
    (fun _ _ _ ↦ by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; module)

private lemma vermaDelta_symm (x y : Sl2V) : vermaDelta x y = vermaDelta y x := by
  let r := (TauCeti.slFinTwoBasis ℂ).repr
  simp only [vermaDelta, LinearMap.mk₂_apply]
  rw [show r x 0 * r y 1 + r x 1 * r y 0 - 4 * (r x 2 * r y 2) =
      r y 0 * r x 1 + r y 1 * r x 0 - 4 * (r y 2 * r x 2) by ring,
    show 2 * (r x 1 * r y 2 + r x 2 * r y 1) = 2 * (r y 1 * r x 2 + r y 2 * r x 1) by ring,
    show -(1 / 2 : ℂ) * (r x 1 * r y 1) = -(1 / 2 : ℂ) * (r y 1 * r x 1) by ring]

private lemma vermaDelta_sl2VE_sl2VF : vermaDelta sl2VE sl2VF = 1 := by
  simp only [vermaDelta, LinearMap.mk₂_apply, sl2VE, sl2VF, Module.Basis.repr_self,
    Finsupp.single_apply]; norm_num

private lemma two_smul_vermaDelta (x y : Sl2V) :
    let r := (TauCeti.slFinTwoBasis ℂ).repr
    (2 : ℂ) • vermaDelta x y =
      (2 * (r x 0 * r y 1 + r x 1 * r y 0 - 4 * (r x 2 * r y 2))) • (1 : Polynomial ℂ) +
        (4 * (r x 1 * r y 2 + r x 2 * r y 1)) • Polynomial.X +
        (-(r x 1 * r y 1)) • Polynomial.X ^ 2 := by
  let r := (TauCeti.slFinTwoBasis ℂ).repr
  simp only [vermaDelta, LinearMap.mk₂_apply, smul_add, smul_smul]
  rw [show (2 : ℂ) * (2 * (r x 1 * r y 2 + r x 2 * r y 1)) =
      4 * (r x 1 * r y 2 + r x 2 * r y 1) by ring,
    show (2 : ℂ) * (-(1 / 2 : ℂ) * (r x 1 * r y 1)) = -(r x 1 * r y 1) by ring]

private lemma vermaDelta_left (x y z : Sl2V) :
    vermaDelta ⁅x, y⁆ z = vermaAct x (vermaDelta y z) - vermaAct y (vermaDelta x z) := by
  refine (smul_right_inj (two_ne_zero (α := ℂ))).mp ?_
  have hE1 : vermaE 1 = 0 := by simp [vermaE]
  have hEX : vermaE Polynomial.X = -2 := by
    simp only [vermaE, LinearMap.coe_mk, AddHom.coe_mk, two_smul_poly, Polynomial.derivative_X,
      Polynomial.derivative_one, mul_zero, zero_add, mul_one]
  have hEX2 : vermaE (Polynomial.X ^ 2) = -((6 : ℂ) • Polynomial.X) := by
    simp only [vermaE, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.smul_eq_C_mul,
      map_ofNat, Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, Polynomial.derivative_X,
      mul_one, zero_add]; ring
  have hH1 : vermaH 1 = -2 := by
    simp only [vermaH, LinearMap.coe_mk, AddHom.coe_mk, two_smul_poly, Polynomial.derivative_one,
      mul_zero, add_zero, mul_one]
  have hHX : vermaH Polynomial.X = -((4 : ℂ) • Polynomial.X) := by
    simp only [vermaH, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.smul_eq_C_mul,
      map_ofNat, Polynomial.derivative_X, mul_one]; ring
  have hHX2 : vermaH (Polynomial.X ^ 2) = -((6 : ℂ) • Polynomial.X ^ 2) := by
    simp only [vermaH, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.smul_eq_C_mul,
      map_ofNat, Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hbr : (TauCeti.slFinTwoBasis ℂ).repr ⁅x, y⁆ 0 =
        2 * ((TauCeti.slFinTwoBasis ℂ).repr x 2 * (TauCeti.slFinTwoBasis ℂ).repr y 0 -
          (TauCeti.slFinTwoBasis ℂ).repr x 0 * (TauCeti.slFinTwoBasis ℂ).repr y 2) ∧
      (TauCeti.slFinTwoBasis ℂ).repr ⁅x, y⁆ 1 =
        2 * ((TauCeti.slFinTwoBasis ℂ).repr x 1 * (TauCeti.slFinTwoBasis ℂ).repr y 2 -
          (TauCeti.slFinTwoBasis ℂ).repr x 2 * (TauCeti.slFinTwoBasis ℂ).repr y 1) ∧
      (TauCeti.slFinTwoBasis ℂ).repr ⁅x, y⁆ 2 =
        (TauCeti.slFinTwoBasis ℂ).repr x 0 * (TauCeti.slFinTwoBasis ℂ).repr y 1 -
          (TauCeti.slFinTwoBasis ℂ).repr x 1 * (TauCeti.slFinTwoBasis ℂ).repr y 0 := by
    rw [sl2_bracket_eq x y]
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, sl2VE, sl2VF,
      sl2VH, Module.Basis.repr_self, Finsupp.single_apply]
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  rw [smul_sub, ← LinearMap.map_smul (vermaAct x), ← LinearMap.map_smul (vermaAct y),
    two_smul_vermaDelta, two_smul_vermaDelta, two_smul_vermaDelta]
  simp only [vermaAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, hbr.1, hbr.2.1, hbr.2.2, hE1, hEX, hEX2, hH1, hHX, hHX2]
  simp only [vermaF, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.smul_eq_C_mul, map_neg, map_add,
    map_sub, map_mul, map_ofNat]
  ring

/-- Counterexample showing that the finite-dimensionality hypothesis on the target module is
necessary even for symmetric biderivations: there exists an (infinite-dimensional) irreducible
`sl₂(ℂ)`-module `V` (realized by the Verma module `M(-2)` on `Polynomial ℂ`) and a nonzero
symmetric biderivation `δ : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ →ₗ[ℂ] V`. -/
theorem sl2_verma_negTwo_isIrreducible_symmetricBiderivation_ne_zero :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V)
      (_ : LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V)
      (δ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ]
        LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ[ℂ] V),
      LieModule.IsIrreducible ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V ∧
        ¬ FiniteDimensional ℂ V ∧ IsSymmetricBiderivation δ ∧ δ ≠ 0 := by
  let _instLieRing : LieRingModule Sl2V (Polynomial ℂ) :=
    { bracket := fun x p ↦ vermaAct x p
      add_lie := fun x y p ↦ by simp only [map_add, LinearMap.add_apply]
      lie_add := fun x p q ↦ by simp only [map_add]
      leibniz_lie := fun x y p ↦ by
        change vermaAct x (vermaAct y p) = vermaAct ⁅x, y⁆ p + vermaAct y (vermaAct x p)
        rw [vermaAct_lie]; simp only [LinearMap.sub_apply, LinearMap.comp_apply]; abel }
  let _instLieMod : LieModule ℂ Sl2V (Polynomial ℂ) :=
    { smul_lie := fun c x p ↦ by
        change vermaAct (c • x) p = c • vermaAct x p; simp only [map_smul, LinearMap.smul_apply]
      lie_smul := fun c x p ↦ by
        change vermaAct x (c • p) = c • vermaAct x p; simp only [map_smul] }
  have _instNontriv : Nontrivial (Polynomial ℂ) := inferInstance
  have hirr : LieModule.IsIrreducible ℂ Sl2V (Polynomial ℂ) := by
    refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
    have hne : ∃ p ∈ N.toSubmodule, p ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hN ((LieSubmodule.eq_bot_iff N).mpr hcon)
    have htop : N.toSubmodule = ⊤ := by
      refine vermaSubmodule_eq_top N.toSubmodule (fun p hp ↦ ?_) (fun p hp ↦ ?_) hne
      · rw [← vermaAct_sl2VE]; exact N.lie_mem hp
      · rw [← vermaAct_sl2VF]; exact N.lie_mem hp
    exact LieSubmodule.toSubmodule_injective htop
  have hδ : IsSymmetricBiderivation vermaDelta :=
    isSymmetricBiderivation_of_left_of_symm vermaDelta_left vermaDelta_symm
  have hne : vermaDelta ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun h0 sl2VE) sl2VF
    rwa [vermaDelta_sl2VE_sl2VF, LinearMap.zero_apply, LinearMap.zero_apply] at h1)
  have hnotfd : ¬ FiniteDimensional ℂ (Polynomial ℂ) :=
    fun _ ↦ hne (symmetric_biderivation_sl2_eq_zero_of_isIrreducible hδ)
  exact ⟨Polynomial ℂ, inferInstance, inferInstance, _instLieRing, _instLieMod, vermaDelta,
    hirr, hnotfd, hδ, hne⟩

end VermaCounterexample

end Papers.arxiv_2407_05581
