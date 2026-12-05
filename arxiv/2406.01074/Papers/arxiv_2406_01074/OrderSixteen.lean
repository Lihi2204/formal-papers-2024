module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Seiichi Kamada,
   Jin Kosaka and Hirotake Kurihara, "Classification of generalized Alexander quandles",
   arXiv:2406.01074v1 (2024-06-03), https://arxiv.org/abs/2406.01074v1. Original paper copyright
   (c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2406_01074.MainTheorem

/-!
# Order-16 Generalized Alexander Quandles and Power Quandles

This module formalizes Section 5.2 (`n = 16`, lines 440–610, including Remark 5.1 on
`Q^{(n)}`) of Higashitani, Kamada, Kosaka, and Kurihara, *Classification of generalized Alexander
quandles* (`arXiv:2406.01074v1`).

## Main declarations

* `Papers.arxiv_2406_01074.q8I`, `Papers.arxiv_2406_01074.q8J`, `Papers.arxiv_2406_01074.q8K`,
  `Papers.arxiv_2406_01074.q8NegOne`, `Papers.arxiv_2406_01074.negQ8`,
  `Papers.arxiv_2406_01074.natCard_quaternionGroup_two`,
  `Papers.arxiv_2406_01074.subgroup_closure_negQ8_eq_top`: generators and algebraic identities of
  the quaternion group `QuaternionGroup 2` (`Q₈`).
* `Papers.arxiv_2406_01074.sigmaQ8`, `Papers.arxiv_2406_01074.G16Direct`,
  `Papers.arxiv_2406_01074.G16Semidirect`, `Papers.arxiv_2406_01074.natCard_g16Direct`,
  `Papers.arxiv_2406_01074.natCard_g16Semidirect`,
  `Papers.arxiv_2406_01074.isEmpty_g16Direct_mulEquiv_g16Semidirect`: the non-isomorphic order-16
  groups `Q₈ × ℤ/2ℤ` and `Q₈ ⋊_σ ℤ/2ℤ`.
* `Papers.arxiv_2406_01074.psiQ8`, `Papers.arxiv_2406_01074.orderOf_psiQ8`,
  `Papers.arxiv_2406_01074.psi1Direct`, `Papers.arxiv_2406_01074.orderOf_psi1Direct`,
  `Papers.arxiv_2406_01074.psi1Semidirect`, `Papers.arxiv_2406_01074.orderOf_psi1Semidirect`,
  `Papers.arxiv_2406_01074.innerOrbitSubgroup_psi1Direct`,
  `Papers.arxiv_2406_01074.innerOrbitSubgroup_psi1Semidirect`,
  `Papers.arxiv_2406_01074.hasP1_psi1Direct`, `Papers.arxiv_2406_01074.hasP1_psi1Semidirect`,
  `Papers.arxiv_2406_01074.not_hasP2_psi1Direct`,
  `Papers.arxiv_2406_01074.not_hasP2_psi1Semidirect`, `Papers.arxiv_2406_01074.q1_equiv_q1'`:
  automorphisms of order `3`, inner orbit subgroups, property `(P1)`, failure of `(P2)`, and
  quandle isomorphism `Q₁ ≃◃ Q₁'`.
* `Papers.arxiv_2406_01074.tauDirect`, `Papers.arxiv_2406_01074.tauSemidirect`,
  `Papers.arxiv_2406_01074.psi2Direct`, `Papers.arxiv_2406_01074.psi2Semidirect`,
  `Papers.arxiv_2406_01074.orderOf_psi2Direct`, `Papers.arxiv_2406_01074.orderOf_psi2Semidirect`,
  `Papers.arxiv_2406_01074.innerOrbitSubgroup_psi2Direct`,
  `Papers.arxiv_2406_01074.innerOrbitSubgroup_psi2Semidirect`,
  `Papers.arxiv_2406_01074.not_hasP2_psi2Direct`,
  `Papers.arxiv_2406_01074.not_hasP2_psi2Semidirect`, `Papers.arxiv_2406_01074.q2_equiv_q2'`,
  `Papers.arxiv_2406_01074.isEmpty_q1_equiv_q2`: automorphisms of order `6`, failure of `(P2)`,
  quandle isomorphism `Q₂ ≃◃ Q₂'`, and non-isomorphism `Q₁ ≇ Q₂`.
* `Papers.arxiv_2406_01074.PowerQuandle`, `Papers.arxiv_2406_01074.PowerQuandle.equiv`,
  `Papers.arxiv_2406_01074.PowerQuandle.instQuandle`, `Papers.arxiv_2406_01074.PowerQuandle.act_eq`,
  `Papers.arxiv_2406_01074.PowerQuandle.invAct_eq`,
  `Papers.arxiv_2406_01074.PowerQuandle.mapEquiv`,
  `Papers.arxiv_2406_01074.powerQuandle_equiv_of_equiv`,
  `Papers.arxiv_2406_01074.powerQuandleJoyceCosetBotEquiv`,
  `Papers.arxiv_2406_01074.powerTwo_q2_equiv_q1`,
  `Papers.arxiv_2406_01074.powerTwo_q2'_equiv_q1'`: the `n`-th power quandle `Q^{(n)}`, its
  realization on generalized Alexander quandles, and the realizations `Q₂^{(2)} ≃◃ Q₁` and
  `Q₂'^{(2)} ≃◃ Q₁'`.

## Source correspondence

`main.tex` (Section 5.2, lines 440–610):
- Lines 447–470: `Papers.arxiv_2406_01074.q8I`, `Papers.arxiv_2406_01074.q8J`,
  `Papers.arxiv_2406_01074.q8K`, `Papers.arxiv_2406_01074.q8NegOne`,
  `Papers.arxiv_2406_01074.negQ8`, `Papers.arxiv_2406_01074.sigmaQ8`,
  `Papers.arxiv_2406_01074.G16Direct`, `Papers.arxiv_2406_01074.G16Semidirect`,
  `Papers.arxiv_2406_01074.isEmpty_g16Direct_mulEquiv_g16Semidirect`.
- Lines 470–558: `Papers.arxiv_2406_01074.psiQ8`, `Papers.arxiv_2406_01074.psi1Direct`,
  `Papers.arxiv_2406_01074.psi1Semidirect`,
  `Papers.arxiv_2406_01074.innerOrbitSubgroup_psi1Direct`,
  `Papers.arxiv_2406_01074.innerOrbitSubgroup_psi1Semidirect`,
  `Papers.arxiv_2406_01074.hasP1_psi1Direct`, `Papers.arxiv_2406_01074.hasP1_psi1Semidirect`,
  `Papers.arxiv_2406_01074.not_hasP2_psi1Direct`,
  `Papers.arxiv_2406_01074.not_hasP2_psi1Semidirect`, `Papers.arxiv_2406_01074.q1_equiv_q1'`.
- Lines 559–601: `Papers.arxiv_2406_01074.tauDirect`, `Papers.arxiv_2406_01074.tauSemidirect`,
  `Papers.arxiv_2406_01074.psi2Direct`, `Papers.arxiv_2406_01074.psi2Semidirect`,
  `Papers.arxiv_2406_01074.innerOrbitSubgroup_psi2Direct`,
  `Papers.arxiv_2406_01074.innerOrbitSubgroup_psi2Semidirect`,
  `Papers.arxiv_2406_01074.not_hasP2_psi2Direct`,
  `Papers.arxiv_2406_01074.not_hasP2_psi2Semidirect`, `Papers.arxiv_2406_01074.q2_equiv_q2'`,
  `Papers.arxiv_2406_01074.isEmpty_q1_equiv_q2`.
- Remark 5.1 (lines 603–610): `Papers.arxiv_2406_01074.PowerQuandle`,
  `Papers.arxiv_2406_01074.PowerQuandle.mapEquiv`,
  `Papers.arxiv_2406_01074.powerQuandle_equiv_of_equiv`,
  `Papers.arxiv_2406_01074.powerQuandleJoyceCosetBotEquiv`,
  `Papers.arxiv_2406_01074.powerTwo_q2_equiv_q1`,
  `Papers.arxiv_2406_01074.powerTwo_q2'_equiv_q1'`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01074

open Quandle
open scoped Quandles

/-! ### Quaternion Group `Q₈` -/

section QuaternionEight

/-- Distinguished quaternion generator `i` in `QuaternionGroup 2`. -/
def q8I : QuaternionGroup 2 := .a 1

/-- Distinguished quaternion generator `j` in `QuaternionGroup 2`. -/
def q8J : QuaternionGroup 2 := .xa 0

/-- Distinguished quaternion generator `k` in `QuaternionGroup 2`. -/
def q8K : QuaternionGroup 2 := .xa 3

/-- Unique non-identity central element `-1` in `QuaternionGroup 2`. -/
def q8NegOne : QuaternionGroup 2 := .a 2

/-- Negation map `x ↦ -1 * x` on `QuaternionGroup 2`. -/
def negQ8 (x : QuaternionGroup 2) : QuaternionGroup 2 := q8NegOne * x

/-- Definitional unfolding of `Quandle.q8I`. -/
theorem q8I_def : q8I = (.a 1 : QuaternionGroup 2) := rfl

/-- Definitional unfolding of `Quandle.q8J`. -/
theorem q8J_def : q8J = (.xa 0 : QuaternionGroup 2) := rfl

/-- Definitional unfolding of `Quandle.q8K`. -/
theorem q8K_def : q8K = (.xa 3 : QuaternionGroup 2) := rfl

/-- Definitional unfolding of `Quandle.q8NegOne`. -/
theorem q8NegOne_def : q8NegOne = (.a 2 : QuaternionGroup 2) := rfl

/-- Definitional unfolding of `Quandle.negQ8`. -/
theorem negQ8_def (x : QuaternionGroup 2) : negQ8 x = q8NegOne * x := rfl

/-- Cardinality of `QuaternionGroup 2` is `8`. -/
theorem natCard_quaternionGroup_two : Nat.card (QuaternionGroup 2) = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

/-- Quaternion relation `i * j = k`. -/
@[simp] theorem q8I_mul_q8J : q8I * q8J = q8K := by rw [q8I_def, q8J_def, q8K_def]; decide

/-- Quaternion relation `j * k = i`. -/
@[simp] theorem q8J_mul_q8K : q8J * q8K = q8I := by rw [q8J_def, q8K_def, q8I_def]; decide

/-- Quaternion relation `k * i = j`. -/
@[simp] theorem q8K_mul_q8I : q8K * q8I = q8J := by rw [q8K_def, q8I_def, q8J_def]; decide

/-- Quaternion relation `j * i = -k`. -/
@[simp] theorem q8J_mul_q8I : q8J * q8I = negQ8 q8K := by
  rw [q8J_def, q8I_def, negQ8_def, q8NegOne_def, q8K_def]; decide

/-- Quaternion relation `k * j = -i`. -/
@[simp] theorem q8K_mul_q8J : q8K * q8J = negQ8 q8I := by
  rw [q8K_def, q8J_def, negQ8_def, q8NegOne_def, q8I_def]; decide

/-- Quaternion relation `i * k = -j`. -/
@[simp] theorem q8I_mul_q8K : q8I * q8K = negQ8 q8J := by
  rw [q8I_def, q8K_def, negQ8_def, q8NegOne_def, q8J_def]; decide

/-- Quaternion relation `i ^ 2 = -1`. -/
@[simp] theorem q8I_sq : q8I ^ 2 = q8NegOne := by rw [q8I_def, q8NegOne_def]; decide

/-- Quaternion relation `j ^ 2 = -1`. -/
@[simp] theorem q8J_sq : q8J ^ 2 = q8NegOne := by rw [q8J_def, q8NegOne_def]; decide

/-- Quaternion relation `k ^ 2 = -1`. -/
@[simp] theorem q8K_sq : q8K ^ 2 = q8NegOne := by rw [q8K_def, q8NegOne_def]; decide

/-- Quaternion relation `i * j * k = -1`. -/
theorem q8I_mul_q8J_mul_q8K : q8I * q8J * q8K = q8NegOne := by
  rw [q8I_mul_q8J, ← sq, q8K_sq]

/-- Central involution relation `(-1) ^ 2 = 1` in `QuaternionGroup 2`. -/
@[simp] theorem q8NegOne_sq : q8NegOne ^ 2 = 1 := by rw [q8NegOne_def]; decide

/-- Inversion of `-1` in `QuaternionGroup 2`. -/
@[simp] theorem q8NegOne_inv : q8NegOne⁻¹ = q8NegOne := by rw [q8NegOne_def]; decide

/-- Centrality of `q8NegOne` in `QuaternionGroup 2`. -/
theorem q8NegOne_mul_comm (x : QuaternionGroup 2) : q8NegOne * x = x * q8NegOne := by
  rw [q8NegOne_def]; rcases x with c | c <;> fin_cases c <;> decide

/-- `negQ8` is an involution on `QuaternionGroup 2`. -/
@[simp] theorem negQ8_negQ8 (x : QuaternionGroup 2) : negQ8 (negQ8 x) = x := by
  rw [negQ8_def, negQ8_def, ← mul_assoc, ← sq, q8NegOne_sq, one_mul]

/-- `negQ8 1 = q8NegOne`. -/
@[simp] theorem negQ8_one : negQ8 1 = q8NegOne := by rw [negQ8_def, mul_one]

/-- Inverse of `q8I` is `negQ8 q8I`. -/
@[simp] theorem q8I_inv : q8I⁻¹ = negQ8 q8I := by
  rw [q8I_def, negQ8_def, q8NegOne_def]; decide

/-- Inverse of `q8J` is `negQ8 q8J`. -/
@[simp] theorem q8J_inv : q8J⁻¹ = negQ8 q8J := by
  rw [q8J_def, negQ8_def, q8NegOne_def]; decide

/-- Inverse of `q8K` is `negQ8 q8K`. -/
@[simp] theorem q8K_inv : q8K⁻¹ = negQ8 q8K := by
  rw [q8K_def, negQ8_def, q8NegOne_def]; decide

/-- `QuaternionGroup 2` is generated by `-i` and `-j`. -/
theorem subgroup_closure_negQ8_eq_top : Subgroup.closure {negQ8 q8I, negQ8 q8J} = ⊤ := by
  let S : Subgroup (QuaternionGroup 2) := Subgroup.closure {negQ8 q8I, negQ8 q8J}
  have hni : negQ8 q8I ∈ S := Subgroup.subset_closure (by simp)
  have hnj : negQ8 q8J ∈ S := Subgroup.subset_closure (by simp)
  have hneg1 : q8NegOne ∈ S := by
    have hsq : negQ8 q8I * negQ8 q8I = q8NegOne := by
      rw [negQ8_def, q8I_def, q8NegOne_def]; decide
    simpa only [hsq] using S.mul_mem hni hni
  have hi : q8I ∈ S := by rw [← negQ8_negQ8 q8I, negQ8_def]; exact S.mul_mem hneg1 hni
  have hj : q8J ∈ S := by rw [← negQ8_negQ8 q8J, negQ8_def]; exact S.mul_mem hneg1 hnj
  have hk : q8K ∈ S := by simpa only [q8I_mul_q8J] using S.mul_mem hi hj
  have hnk : negQ8 q8K ∈ S := S.mul_mem hneg1 hk
  refine eq_top_iff.mpr fun x _ ↦ ?_
  rcases x with c | c <;> fin_cases c
  · exact S.one_mem
  · exact hi
  · exact hneg1
  · convert hni; rw [negQ8_def, q8NegOne_def, q8I_def]; decide
  · exact hj
  · convert hnk; rw [negQ8_def, q8NegOne_def, q8K_def]; decide
  · convert hnj; rw [negQ8_def, q8NegOne_def, q8J_def]; decide
  · exact hk

end QuaternionEight

/-! ### Order-16 Groups `G16Direct` and `G16Semidirect` -/

section GroupsOfOrder16

/-- Action `σ : ℤ/2ℤ →* Aut(Q₈)` sending `0 ↦ 1` and `1 ↦ conj(i)`. -/
def sigmaQ8 : Multiplicative (ZMod 2) →* MulAut (QuaternionGroup 2) where
  toFun i := if i = 1 then 1 else MulAut.conj q8I
  map_one' := by simp
  map_mul' i j := by
    ext x; rcases i with i; rcases j with j
    fin_cases i <;> fin_cases j <;> rcases x with c | c <;> fin_cases c <;>
      simp only [q8I_def] <;> decide

/-- Evaluation of `Quandle.sigmaQ8` at `Multiplicative.ofAdd 0`. -/
theorem sigmaQ8_ofAdd_zero : sigmaQ8 (Multiplicative.ofAdd 0) = 1 := by
  change (if (1 : Multiplicative (ZMod 2)) = 1 then 1 else MulAut.conj q8I) = 1; simp

/-- Evaluation of `Quandle.sigmaQ8` at `Multiplicative.ofAdd 1`. -/
@[simp] theorem sigmaQ8_ofAdd_one : sigmaQ8 (Multiplicative.ofAdd 1) = MulAut.conj q8I := by
  change (if (Multiplicative.ofAdd (1 : ZMod 2)) = 1 then 1 else MulAut.conj q8I) = _
  simp [show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide]

/-- Action of `sigmaQ8 (Multiplicative.ofAdd 1)` on `q8I`. -/
theorem sigmaQ8_ofAdd_one_q8I : sigmaQ8 (Multiplicative.ofAdd 1) q8I = q8I := by
  rw [sigmaQ8_ofAdd_one, MulAut.conj_apply, q8I_def]; decide

/-- Action of `sigmaQ8 (Multiplicative.ofAdd 1)` on `q8J`. -/
theorem sigmaQ8_ofAdd_one_q8J : sigmaQ8 (Multiplicative.ofAdd 1) q8J = negQ8 q8J := by
  rw [sigmaQ8_ofAdd_one, MulAut.conj_apply, q8I_def, q8J_def, negQ8_def, q8NegOne_def]; decide

/-- Action of `sigmaQ8 (Multiplicative.ofAdd 1)` on `q8K`. -/
theorem sigmaQ8_ofAdd_one_q8K : sigmaQ8 (Multiplicative.ofAdd 1) q8K = negQ8 q8K := by
  rw [sigmaQ8_ofAdd_one, MulAut.conj_apply, q8I_def, q8K_def, negQ8_def, q8NegOne_def]; decide

/-- Every element `sigmaQ8 i` fixes `q8NegOne`. -/
@[simp] theorem sigmaQ8_q8NegOne (i : Multiplicative (ZMod 2)) :
    sigmaQ8 i q8NegOne = q8NegOne := by
  rcases i with i; fin_cases i
  · change sigmaQ8 (Multiplicative.ofAdd 0) q8NegOne = q8NegOne
    rw [sigmaQ8_ofAdd_zero, MulAut.one_apply]
  · change sigmaQ8 (Multiplicative.ofAdd 1) q8NegOne = q8NegOne
    rw [sigmaQ8_ofAdd_one, MulAut.conj_apply, ← q8NegOne_mul_comm, mul_inv_cancel_right]

/-- Direct product group `Q₈ × ℤ/2ℤ` of order `16`. -/
abbrev G16Direct : Type := QuaternionGroup 2 × Multiplicative (ZMod 2)

/-- Semidirect product group `Q₈ ⋊_σ ℤ/2ℤ` of order `16`. -/
abbrev G16Semidirect : Type := QuaternionGroup 2 ⋊[sigmaQ8] Multiplicative (ZMod 2)

/-- Cardinality of `Quandle.G16Direct` is `16`. -/
theorem natCard_g16Direct : Nat.card G16Direct = 16 := by
  rw [Nat.card_prod, natCard_quaternionGroup_two, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- Cardinality of `Quandle.G16Semidirect` is `16`. -/
theorem natCard_g16Semidirect : Nat.card G16Semidirect = 16 := by
  rw [SemidirectProduct.card, natCard_quaternionGroup_two, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- The groups `Quandle.G16Direct` and `Quandle.G16Semidirect` are non-isomorphic: every element
of the center of `G16Direct` satisfies `z ^ 2 = 1`, whereas `⟨q8I, Multiplicative.ofAdd 1⟩` is a
central element of order `4` in `G16Semidirect`. -/
theorem isEmpty_g16Direct_mulEquiv_g16Semidirect :
    IsEmpty (G16Direct ≃* G16Semidirect) := by
  refine ⟨fun e ↦ ?_⟩
  let z₀ : G16Semidirect := ⟨q8I, Multiplicative.ofAdd 1⟩
  have hz₀_center : z₀ ∈ Subgroup.center G16Semidirect := by
    rw [Subgroup.mem_center_iff]
    rintro ⟨b, j⟩
    refine SemidirectProduct.ext ?_ (mul_comm j _)
    rcases j with j; fin_cases j
    · change b * sigmaQ8 (Multiplicative.ofAdd 0) q8I =
        q8I * sigmaQ8 (Multiplicative.ofAdd 1) b
      rw [sigmaQ8_ofAdd_zero, sigmaQ8_ofAdd_one, MulAut.one_apply, MulAut.conj_apply]
      rcases b with c | c <;> fin_cases c <;> simp only [q8I_def] <;> decide
    · change b * sigmaQ8 (Multiplicative.ofAdd 1) q8I =
        q8I * sigmaQ8 (Multiplicative.ofAdd 1) b
      rw [sigmaQ8_ofAdd_one_q8I, sigmaQ8_ofAdd_one, MulAut.conj_apply]
      rcases b with c | c <;> fin_cases c <;> simp only [q8I_def] <;> decide
  have hz₀_sq_ne : z₀ ^ 2 ≠ 1 := fun h ↦ by
    have hleft : (z₀ ^ 2).left = 1 := congrArg SemidirectProduct.left h
    change q8I * sigmaQ8 (Multiplicative.ofAdd 1) q8I = 1 at hleft
    rw [sigmaQ8_ofAdd_one_q8I, q8I_def] at hleft
    exact absurd hleft (by decide)
  have hdirect_center : ∀ z ∈ Subgroup.center G16Direct, z ^ 2 = 1 := by
    rintro ⟨a, i⟩ hz
    rw [Subgroup.mem_center_iff] at hz
    have hi_comm : a * q8I = q8I * a := (congrArg Prod.fst (hz (q8I, 1))).symm
    have hj_comm : a * q8J = q8J * a := (congrArg Prod.fst (hz (q8J, 1))).symm
    have ha_sq : a ^ 2 = 1 := by
      rcases a with c | c <;> fin_cases c
      · decide
      · exact absurd hj_comm (by simp only [q8J_def]; decide)
      · decide
      · exact absurd hj_comm (by simp only [q8J_def]; decide)
      · exact absurd hi_comm (by simp only [q8I_def]; decide)
      · exact absurd hi_comm (by simp only [q8I_def]; decide)
      · exact absurd hi_comm (by simp only [q8I_def]; decide)
      · exact absurd hi_comm (by simp only [q8I_def]; decide)
    have hi_sq : i ^ 2 = 1 := by rcases i with i; fin_cases i <;> decide
    exact Prod.ext ha_sq hi_sq
  have he_center : e.symm z₀ ∈ Subgroup.center G16Direct := by
    rw [Subgroup.mem_center_iff]
    intro g; apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact (Subgroup.mem_center_iff.mp hz₀_center) (e g)
  have hz₀_sq : z₀ ^ 2 = 1 := by
    calc z₀ ^ 2 = e (e.symm z₀) ^ 2 := by rw [e.apply_symm_apply]
      _ = e ((e.symm z₀) ^ 2) := (map_pow e _ 2).symm
      _ = 1 := by rw [hdirect_center _ he_center, map_one]
  exact hz₀_sq_ne hz₀_sq

end GroupsOfOrder16

/-! ### Order-3 Automorphisms and Isomorphism `Q₁ ≃◃ Q₁'` -/

section Order3Quandles

private lemma q8NegOne_pow_sq (k : ℕ) : q8NegOne ^ k * q8NegOne ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, q8NegOne_sq, one_pow]

private lemma q8NegOne_pow_mul (i₁ i₂ : Multiplicative (ZMod 2)) :
    q8NegOne ^ (i₁ * i₂).toAdd.val = q8NegOne ^ i₁.toAdd.val * q8NegOne ^ i₂.toAdd.val := by
  rcases i₁ with i₁; rcases i₂ with i₂
  fin_cases i₁ <;> fin_cases i₂ <;> rw [q8NegOne_def] <;> decide

private lemma q8NegOne_pow_mul_comm (k : ℕ) (a : QuaternionGroup 2) :
    q8NegOne ^ k * a = a * q8NegOne ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, q8NegOne_mul_comm, ← mul_assoc, ih, mul_assoc]

/-- Order-3 automorphism `ψ` of `QuaternionGroup 2` cyclically permuting `i ↦ j ↦ k ↦ i`. -/
def psiQ8 : MulAut (QuaternionGroup 2) where
  toFun
    | .a 0 => .a 0 | .a 1 => .xa 0 | .a 2 => .a 2 | .a 3 => .xa 2
    | .xa 0 => .xa 3 | .xa 1 => .a 3 | .xa 2 => .xa 1 | .xa 3 => .a 1
  invFun
    | .a 0 => .a 0 | .a 1 => .xa 3 | .a 2 => .a 2 | .a 3 => .xa 1
    | .xa 0 => .a 1 | .xa 1 => .xa 2 | .xa 2 => .a 3 | .xa 3 => .xa 0
  left_inv x := by rcases x with c | c <;> fin_cases c <;> rfl
  right_inv x := by rcases x with c | c <;> fin_cases c <;> rfl
  map_mul' x y := by
    rcases x with c | c <;> rcases y with d | d <;> fin_cases c <;> fin_cases d <;> decide

/-- `psiQ8` sends `q8I` to `q8J`. -/
@[simp] theorem psiQ8_q8I : psiQ8 q8I = q8J := rfl

/-- `psiQ8` sends `q8J` to `q8K`. -/
@[simp] theorem psiQ8_q8J : psiQ8 q8J = q8K := rfl

/-- `psiQ8` sends `q8K` to `q8I`. -/
@[simp] theorem psiQ8_q8K : psiQ8 q8K = q8I := rfl

/-- `psiQ8` fixes `q8NegOne`. -/
@[simp] theorem psiQ8_q8NegOne : psiQ8 q8NegOne = q8NegOne := rfl

/-- `psiQ8` commutes with `negQ8`. -/
@[simp] theorem psiQ8_negQ8 (x : QuaternionGroup 2) : psiQ8 (negQ8 x) = negQ8 (psiQ8 x) := by
  rw [negQ8_def, map_mul, psiQ8_q8NegOne, negQ8_def]

/-- The automorphism `Quandle.psiQ8` has order `3`. -/
theorem orderOf_psiQ8 : orderOf psiQ8 = 3 := by
  have hpow : psiQ8 ^ 3 = 1 := MulEquiv.ext fun x ↦ by rcases x with c | c <;> fin_cases c <;> rfl
  have hne : psiQ8 ≠ 1 := fun h ↦ by
    have hq : psiQ8 q8I = q8I := DFunLike.congr_fun h q8I
    rw [psiQ8_q8I, q8I_def, q8J_def] at hq
    exact absurd hq (by decide)
  exact orderOf_eq_prime hpow hne

private lemma not_exists_gaqOp_q8_eq_negOne :
    ¬ ∃ a : QuaternionGroup 2, a * psiQ8 a⁻¹ = q8NegOne := by
  rintro ⟨a, ha⟩
  rcases a with c | c <;> fin_cases c <;>
    exact absurd ha (by simp only [psiQ8, q8NegOne_def]; decide)

/-- Automorphism `ψ₁` of `G16Direct` acting by `(a, i) ↦ (psiQ8 a, i)`. -/
def psi1Direct : MulAut G16Direct where
  toFun x := (psiQ8 x.1, x.2)
  invFun x := (psiQ8.symm x.1, x.2)
  left_inv x := Prod.ext (psiQ8.symm_apply_apply x.1) rfl
  right_inv x := Prod.ext (psiQ8.apply_symm_apply x.1) rfl
  map_mul' x y := Prod.ext (map_mul psiQ8 x.1 y.1) rfl

/-- Evaluation of `Quandle.psi1Direct`. -/
@[simp] theorem psi1Direct_apply (a : QuaternionGroup 2) (i : Multiplicative (ZMod 2)) :
    psi1Direct (a, i) = (psiQ8 a, i) := rfl

/-- Evaluation of `(Quandle.psi1Direct).symm`. -/
@[simp] theorem psi1Direct_symm_apply (a : QuaternionGroup 2) (i : Multiplicative (ZMod 2)) :
    psi1Direct.symm (a, i) = (psiQ8.symm a, i) := rfl

/-- The automorphism `Quandle.psi1Direct` has order `3`. -/
theorem orderOf_psi1Direct : orderOf psi1Direct = 3 := by
  have hpow : psi1Direct ^ 3 = 1 := by
    ext x
    · change (psiQ8 ^ 3) x.1 = x.1
      have hq3 : psiQ8 ^ 3 = 1 := by rw [← orderOf_psiQ8, pow_orderOf_eq_one]
      rw [hq3, MulAut.one_apply]
    · rfl
  have hne : psi1Direct ≠ 1 := fun h ↦ by
    have hq : (psi1Direct (q8I, 1)).1 = q8I := congrArg Prod.fst (DFunLike.congr_fun h (q8I, 1))
    rw [psi1Direct_apply, psiQ8_q8I, q8I_def, q8J_def] at hq
    exact absurd hq (by decide)
  exact orderOf_eq_prime hpow hne

/-- Automorphism `ψ₁'` of `G16Semidirect` sending
`(a, i) ↦ (psiQ8 (a * i^i) * i^{-i}, i)`. -/
def psi1Semidirect : MulAut G16Semidirect where
  toFun x := ⟨psiQ8 (x.left * q8I ^ x.right.toAdd.val) * (q8I ^ x.right.toAdd.val)⁻¹, x.right⟩
  invFun x :=
    ⟨psiQ8.symm (x.left * q8I ^ x.right.toAdd.val) * (q8I ^ x.right.toAdd.val)⁻¹, x.right⟩
  left_inv x := SemidirectProduct.ext (by
    dsimp only; rw [inv_mul_cancel_right, psiQ8.symm_apply_apply, mul_inv_cancel_right]) rfl
  right_inv x := SemidirectProduct.ext (by
    dsimp only; rw [inv_mul_cancel_right, psiQ8.apply_symm_apply, mul_inv_cancel_right]) rfl
  map_mul' x y := by
    rcases x with ⟨a₁, i₁⟩; rcases y with ⟨a₂, i₂⟩
    refine SemidirectProduct.ext ?_ rfl
    rcases i₁ with i₁; rcases i₂ with i₂
    have hJII : q8J * q8I⁻¹ * q8I⁻¹ = q8J⁻¹ := by
      rw [q8I_inv, q8J_inv, negQ8_def, q8NegOne_def, q8I_def, q8J_def]; decide
    fin_cases i₁ <;> fin_cases i₂
    · change psiQ8 ((a₁ * sigmaQ8 (Multiplicative.ofAdd 0) a₂) * q8I ^ 0) * (q8I ^ 0)⁻¹ =
        psiQ8 (a₁ * q8I ^ 0) * (q8I ^ 0)⁻¹ *
          sigmaQ8 (Multiplicative.ofAdd 0) (psiQ8 (a₂ * q8I ^ 0) * (q8I ^ 0)⁻¹)
      simp only [pow_zero, mul_one, inv_one, sigmaQ8_ofAdd_zero, MulAut.one_apply, map_mul]
    · change psiQ8 ((a₁ * sigmaQ8 (Multiplicative.ofAdd 0) a₂) * q8I ^ 1) * (q8I ^ 1)⁻¹ =
        psiQ8 (a₁ * q8I ^ 0) * (q8I ^ 0)⁻¹ *
          sigmaQ8 (Multiplicative.ofAdd 0) (psiQ8 (a₂ * q8I ^ 1) * (q8I ^ 1)⁻¹)
      simp only [pow_zero, pow_one, mul_one, inv_one, sigmaQ8_ofAdd_zero, MulAut.one_apply,
        map_mul, mul_assoc]
    · change psiQ8 ((a₁ * sigmaQ8 (Multiplicative.ofAdd 1) a₂) * q8I ^ 1) * (q8I ^ 1)⁻¹ =
        psiQ8 (a₁ * q8I ^ 1) * (q8I ^ 1)⁻¹ *
          sigmaQ8 (Multiplicative.ofAdd 1) (psiQ8 (a₂ * q8I ^ 0) * (q8I ^ 0)⁻¹)
      simp only [pow_zero, pow_one, mul_one, inv_one, sigmaQ8_ofAdd_one, MulAut.conj_apply,
        map_mul, map_inv, psiQ8_q8I]
      group
    · change psiQ8 ((a₁ * sigmaQ8 (Multiplicative.ofAdd 1) a₂) * q8I ^ 0) * (q8I ^ 0)⁻¹ =
        psiQ8 (a₁ * q8I ^ 1) * (q8I ^ 1)⁻¹ *
          sigmaQ8 (Multiplicative.ofAdd 1) (psiQ8 (a₂ * q8I ^ 1) * (q8I ^ 1)⁻¹)
      simp only [pow_zero, pow_one, mul_one, inv_one, sigmaQ8_ofAdd_one, MulAut.conj_apply,
        map_mul, map_inv, psiQ8_q8I]
      calc psiQ8 a₁ * (q8J * psiQ8 a₂ * q8J⁻¹)
          = psiQ8 a₁ * q8J * psiQ8 a₂ * q8J⁻¹ := by group
        _ = psiQ8 a₁ * q8J * psiQ8 a₂ * (q8J * q8I⁻¹ * q8I⁻¹) := by rw [hJII]
        _ = psiQ8 a₁ * q8J * q8I⁻¹ *
              (q8I * psiQ8 a₂ * q8I⁻¹ * (q8I * q8J * q8I⁻¹) * (q8I * q8I * q8I⁻¹)⁻¹) := by group

/-- Evaluation of `Quandle.psi1Semidirect` at `Multiplicative.ofAdd 0`. -/
theorem psi1Semidirect_ofAdd_zero (a : QuaternionGroup 2) :
    psi1Semidirect ⟨a, Multiplicative.ofAdd 0⟩ = ⟨psiQ8 a, Multiplicative.ofAdd 0⟩ := by
  refine SemidirectProduct.ext ?_ rfl
  change psiQ8 (a * q8I ^ 0) * (q8I ^ 0)⁻¹ = psiQ8 a
  simp only [pow_zero, mul_one, inv_one]

/-- Evaluation of `Quandle.psi1Semidirect` at `Multiplicative.ofAdd 1`. -/
theorem psi1Semidirect_ofAdd_one (a : QuaternionGroup 2) :
    psi1Semidirect ⟨a, Multiplicative.ofAdd 1⟩ = ⟨psiQ8 a * q8K, Multiplicative.ofAdd 1⟩ := by
  refine SemidirectProduct.ext ?_ rfl
  change psiQ8 (a * q8I ^ 1) * (q8I ^ 1)⁻¹ = psiQ8 a * q8K
  have hjk : q8J * q8I⁻¹ = q8K := by
    rw [q8I_inv, negQ8_def, q8NegOne_def, q8I_def, q8J_def, q8K_def]; decide
  rw [pow_one, map_mul, psiQ8_q8I, mul_assoc, hjk]

/-- Evaluation of `Quandle.psi1Semidirect` on `SemidirectProduct.inl a`. -/
@[simp] theorem psi1Semidirect_inl (a : QuaternionGroup 2) :
    psi1Semidirect (SemidirectProduct.inl a) = SemidirectProduct.inl (psiQ8 a) :=
  psi1Semidirect_ofAdd_zero a

/-- The automorphism `Quandle.psi1Semidirect` has order `3`. -/
theorem orderOf_psi1Semidirect : orderOf psi1Semidirect = 3 := by
  have hpow : psi1Semidirect ^ 3 = 1 := by
    ext x
    · rcases x with ⟨a, i⟩
      have hq3 : ∀ b : QuaternionGroup 2, psiQ8 (psiQ8 (psiQ8 b)) = b := fun b ↦ by
        have h : psiQ8 ^ 3 = 1 := by rw [← orderOf_psiQ8, pow_orderOf_eq_one]
        simpa only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply] using
          DFunLike.congr_fun h b
      change psiQ8 (psiQ8 (psiQ8 (a * q8I ^ i.toAdd.val) * (q8I ^ i.toAdd.val)⁻¹ *
          q8I ^ i.toAdd.val) * (q8I ^ i.toAdd.val)⁻¹ * q8I ^ i.toAdd.val) *
          (q8I ^ i.toAdd.val)⁻¹ = a
      rw [inv_mul_cancel_right, inv_mul_cancel_right, hq3, mul_inv_cancel_right]
    · rfl
  have hne : psi1Semidirect ≠ 1 := fun h ↦ by
    have hq : (psi1Semidirect (SemidirectProduct.inl q8I)).left = q8I :=
      congrArg SemidirectProduct.left (DFunLike.congr_fun h (SemidirectProduct.inl q8I))
    rw [psi1Semidirect_inl, SemidirectProduct.left_inl, psiQ8_q8I, q8I_def, q8J_def] at hq
    exact absurd hq (by decide)
  exact orderOf_eq_prime hpow hne

private lemma gaqOp_direct_q8J_q8K (ψ : MulAut G16Direct) (hone : ∀ a, ψ (a, 1) = (psiQ8 a, 1)) :
    gaqOp ψ 1 (q8J, 1) = (negQ8 q8I, 1) ∧ gaqOp ψ 1 (q8K, 1) = (negQ8 q8J, 1) := by
  refine ⟨?_, ?_⟩ <;> rw [gaqOp_one_left, Prod.inv_mk, inv_one, hone]
  · ext
    · simp only [Prod.fst_mul, q8J_inv, psiQ8_negQ8, psiQ8_q8J]
      rw [negQ8_def, q8NegOne_def, q8J_def, q8K_def, q8I_def]; decide
    · simp
  · ext
    · simp only [Prod.fst_mul, q8K_inv, psiQ8_negQ8, psiQ8_q8K]
      rw [negQ8_def, q8NegOne_def, q8K_def, q8I_def, q8J_def]; decide
    · simp

private lemma comap_snd_le_of_mem_q8J_q8K (ψ : MulAut G16Direct)
    (hone : ∀ a, ψ (a, 1) = (psiQ8 a, 1)) (H : Subgroup G16Direct)
    (hj : gaqOp ψ 1 (q8J, 1) ∈ H) (hk : gaqOp ψ 1 (q8K, 1) ∈ H) :
    (⊥ : Subgroup (Multiplicative (ZMod 2))).comap (MonoidHom.snd _ _) ≤ H := by
  obtain ⟨hvJ, hvK⟩ := gaqOp_direct_q8J_q8K ψ hone
  rw [hvJ] at hj; rw [hvK] at hk
  rintro ⟨a, i⟩ hi
  change i = 1 at hi; subst hi
  have hle : (⊤ : Subgroup (QuaternionGroup 2)) ≤ H.comap (MonoidHom.inl _ _) := by
    rw [← subgroup_closure_negQ8_eq_top, Subgroup.closure_le]
    rintro b (rfl | rfl) <;> assumption
  exact hle (Subgroup.mem_top a)

private lemma innerOrbitSubgroup_direct_eq (ψ : MulAut G16Direct)
    (hsnd : ∀ a i, (ψ (a, i)).2 = i) (hone : ∀ a, ψ (a, 1) = (psiQ8 a, 1)) :
    innerOrbitSubgroup ψ =
      (⊥ : Subgroup (Multiplicative (ZMod 2))).comap (MonoidHom.snd _ _) := by
  refine le_antisymm ?_ (comap_snd_le_of_mem_q8J_q8K ψ hone _
    (gaqOp_one_left_mem_innerOrbitSubgroup ψ (q8J, 1))
    (gaqOp_one_left_mem_innerOrbitSubgroup ψ (q8K, 1)))
  rw [innerOrbitSubgroup_eq_closure, Subgroup.closure_le]
  rintro _ ⟨⟨a, i⟩, rfl⟩
  change (gaqOp ψ 1 (a, i)).2 = 1
  rw [gaqOp_one_left, Prod.snd_mul, map_inv, Prod.snd_inv, hsnd, mul_inv_cancel]

private lemma innerOrbitSubgroupSq_direct_eq (ψ : MulAut G16Direct)
    (hsnd : ∀ a i, (ψ (a, i)).2 = i) (hone : ∀ a, ψ (a, 1) = (psiQ8 a, 1)) :
    innerOrbitSubgroupSq ψ = innerOrbitSubgroup ψ := by
  have hP := innerOrbitSubgroup_direct_eq ψ hsnd hone
  refine le_antisymm (innerOrbitSubgroupSq_le ψ) ?_
  rw [hP]
  exact comap_snd_le_of_mem_q8J_q8K ψ hone _
    (gaqOp_one_left_mem_innerOrbitSubgroupSq ψ (by rw [hP]; rfl))
    (gaqOp_one_left_mem_innerOrbitSubgroupSq ψ (by rw [hP]; rfl))

private lemma not_hasP2_direct (ψ : MulAut G16Direct)
    (hsnd : ∀ a i, (ψ (a, i)).2 = i) (hone : ∀ a, ψ (a, 1) = (psiQ8 a, 1)) :
    ¬ HasP2 ψ := by
  intro hP2
  have hP := innerOrbitSubgroup_direct_eq ψ hsnd hone
  have hsq := innerOrbitSubgroupSq_direct_eq ψ hsnd hone
  have hmem : (q8NegOne, (1 : Multiplicative (ZMod 2))) ∈
      (innerOrbitSubgroupSq ψ : Set G16Direct) := by rw [SetLike.mem_coe, hsq, hP]; rfl
  rw [hasP2_def] at hP2; rw [hP2] at hmem
  obtain ⟨⟨a, i⟩, hp, hgaq⟩ := hmem
  have hi : i = 1 := by rw [hP] at hp; exact hp
  subst hi
  have hleft : q8NegOne = a * psiQ8 a⁻¹ := by
    have hfst := congrArg Prod.fst hgaq
    rw [gaqOp_one_left, Prod.inv_mk, inv_one, hone] at hfst
    exact hfst
  exact not_exists_gaqOp_q8_eq_negOne ⟨a, hleft.symm⟩

private lemma gaqOp_semidirect_q8J_q8K (ψ : MulAut G16Semidirect)
    (hinl : ∀ a, ψ (SemidirectProduct.inl a) = SemidirectProduct.inl (psiQ8 a)) :
    gaqOp ψ 1 (SemidirectProduct.inl q8J) = SemidirectProduct.inl (negQ8 q8I) ∧
      gaqOp ψ 1 (SemidirectProduct.inl q8K) = SemidirectProduct.inl (negQ8 q8J) := by
  refine ⟨?_, ?_⟩
  · rw [gaqOp_one_left, ← map_inv, hinl, ← map_mul]; congr 1
  · rw [gaqOp_one_left, ← map_inv, hinl, ← map_mul]; congr 1

private lemma inl_range_le_of_mem_q8J_q8K (ψ : MulAut G16Semidirect)
    (hinl : ∀ a, ψ (SemidirectProduct.inl a) = SemidirectProduct.inl (psiQ8 a))
    (H : Subgroup G16Semidirect)
    (hj : gaqOp ψ 1 (SemidirectProduct.inl q8J) ∈ H)
    (hk : gaqOp ψ 1 (SemidirectProduct.inl q8K) ∈ H) :
    (SemidirectProduct.inl : QuaternionGroup 2 →* G16Semidirect).range ≤ H := by
  obtain ⟨hvJ, hvK⟩ := gaqOp_semidirect_q8J_q8K ψ hinl
  rw [hvJ] at hj; rw [hvK] at hk
  rintro _ ⟨a, rfl⟩
  have hle : (⊤ : Subgroup (QuaternionGroup 2)) ≤ H.comap SemidirectProduct.inl := by
    rw [← subgroup_closure_negQ8_eq_top, Subgroup.closure_le]
    rintro b (rfl | rfl) <;> assumption
  exact hle (Subgroup.mem_top a)

private lemma innerOrbitSubgroup_semidirect_eq (ψ : MulAut G16Semidirect)
    (hright : ∀ x, (ψ x).right = x.right)
    (hinl : ∀ a, ψ (SemidirectProduct.inl a) = SemidirectProduct.inl (psiQ8 a)) :
    innerOrbitSubgroup ψ = SemidirectProduct.inl.range := by
  refine le_antisymm ?_ (inl_range_le_of_mem_q8J_q8K ψ hinl _
    (gaqOp_one_left_mem_innerOrbitSubgroup ψ (SemidirectProduct.inl q8J))
    (gaqOp_one_left_mem_innerOrbitSubgroup ψ (SemidirectProduct.inl q8K)))
  rw [innerOrbitSubgroup_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  refine ⟨(gaqOp ψ 1 x).left, SemidirectProduct.ext rfl ?_⟩
  rw [SemidirectProduct.right_inl, gaqOp_one_left, SemidirectProduct.mul_right,
    map_inv, SemidirectProduct.inv_right, hright x, mul_inv_cancel]

private lemma innerOrbitSubgroupSq_semidirect_eq (ψ : MulAut G16Semidirect)
    (hright : ∀ x, (ψ x).right = x.right)
    (hinl : ∀ a, ψ (SemidirectProduct.inl a) = SemidirectProduct.inl (psiQ8 a)) :
    innerOrbitSubgroupSq ψ = innerOrbitSubgroup ψ := by
  have hP := innerOrbitSubgroup_semidirect_eq ψ hright hinl
  refine le_antisymm (innerOrbitSubgroupSq_le ψ) ?_
  rw [hP]
  exact inl_range_le_of_mem_q8J_q8K ψ hinl _
    (gaqOp_one_left_mem_innerOrbitSubgroupSq ψ (by rw [hP]; exact ⟨q8J, rfl⟩))
    (gaqOp_one_left_mem_innerOrbitSubgroupSq ψ (by rw [hP]; exact ⟨q8K, rfl⟩))

private lemma not_hasP2_semidirect (ψ : MulAut G16Semidirect)
    (hright : ∀ x, (ψ x).right = x.right)
    (hinl : ∀ a, ψ (SemidirectProduct.inl a) = SemidirectProduct.inl (psiQ8 a)) :
    ¬ HasP2 ψ := by
  intro hP2
  have hP := innerOrbitSubgroup_semidirect_eq ψ hright hinl
  have hsq := innerOrbitSubgroupSq_semidirect_eq ψ hright hinl
  have hmem : (SemidirectProduct.inl q8NegOne : G16Semidirect) ∈
      (innerOrbitSubgroupSq ψ : Set G16Semidirect) := by
    rw [SetLike.mem_coe, hsq, hP]; exact ⟨q8NegOne, rfl⟩
  rw [hasP2_def] at hP2; rw [hP2] at hmem
  obtain ⟨p, hp, hgaq⟩ := hmem
  rw [hP] at hp
  obtain ⟨a, rfl⟩ := hp
  have hleft : q8NegOne = a * psiQ8 a⁻¹ := by
    have hfst := congrArg SemidirectProduct.left hgaq
    rw [SemidirectProduct.left_inl, gaqOp_one_left, ← map_inv, hinl, ← map_mul,
      SemidirectProduct.left_inl] at hfst
    exact hfst
  exact not_exists_gaqOp_q8_eq_negOne ⟨a, hleft.symm⟩

/-- Inner orbit subgroup `P(Q₁)` of `JoyceCoset ⊥ psi1Direct` is `Q₈ × {1}`. -/
theorem innerOrbitSubgroup_psi1Direct :
    innerOrbitSubgroup psi1Direct =
      (⊥ : Subgroup (Multiplicative (ZMod 2))).comap (MonoidHom.snd _ _) :=
  innerOrbitSubgroup_direct_eq psi1Direct (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- Inner orbit subgroup `P(Q₁')` of `JoyceCoset ⊥ psi1Semidirect` is `inl.range`. -/
theorem innerOrbitSubgroup_psi1Semidirect :
    innerOrbitSubgroup psi1Semidirect = SemidirectProduct.inl.range :=
  innerOrbitSubgroup_semidirect_eq psi1Semidirect (fun _ ↦ rfl) psi1Semidirect_inl

/-- `JoyceCoset (⊥ : Subgroup G16Direct) psi1Direct` satisfies property `(P1)`. -/
theorem hasP1_psi1Direct : HasP1 psi1Direct := by
  rw [hasP1_def, innerOrbitSubgroupSq_direct_eq psi1Direct (fun _ _ ↦ rfl) (fun _ ↦ rfl)]
  exact innerOrbitSubgroup_normal psi1Direct

/-- `JoyceCoset (⊥ : Subgroup G16Semidirect) psi1Semidirect` satisfies property `(P1)`. -/
theorem hasP1_psi1Semidirect : HasP1 psi1Semidirect := by
  rw [hasP1_def, innerOrbitSubgroupSq_semidirect_eq psi1Semidirect (fun _ ↦ rfl) psi1Semidirect_inl]
  exact innerOrbitSubgroup_normal psi1Semidirect

/-- `JoyceCoset (⊥ : Subgroup G16Direct) psi1Direct` does not satisfy property `(P2)`. -/
theorem not_hasP2_psi1Direct : ¬ HasP2 psi1Direct :=
  not_hasP2_direct psi1Direct (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- `JoyceCoset (⊥ : Subgroup G16Semidirect) psi1Semidirect` does not satisfy property `(P2)`. -/
theorem not_hasP2_psi1Semidirect : ¬ HasP2 psi1Semidirect :=
  not_hasP2_semidirect psi1Semidirect (fun _ ↦ rfl) psi1Semidirect_inl

private lemma isComplement_direct_pair (P : Subgroup G16Direct)
    (hP : P = (⊥ : Subgroup (Multiplicative (ZMod 2))).comap (MonoidHom.snd _ _)) :
    Subgroup.IsComplement
      ({(1, Multiplicative.ofAdd 0), (1, Multiplicative.ofAdd 1)} : Set G16Direct) P := by
  rw [Subgroup.isComplement_iff_existsUnique_inv_mul_mem, hP]
  rintro ⟨b, j⟩
  rcases j with j; fin_cases j
  · refine ⟨⟨(1, Multiplicative.ofAdd 0), Or.inl rfl⟩, ?_, ?_⟩
    · change ((1, Multiplicative.ofAdd (0 : ZMod 2))⁻¹ * (b, Multiplicative.ofAdd 0)).2 = 1
      simp
    · rintro ⟨s, hs⟩ hmem
      rcases hs with rfl | rfl
      · rfl
      · change ((1, Multiplicative.ofAdd (1 : ZMod 2))⁻¹ * (b, Multiplicative.ofAdd 0)).2 = 1
          at hmem
        simp only [Prod.snd_mul, Prod.snd_inv] at hmem
        exact absurd hmem (by decide)
  · refine ⟨⟨(1, Multiplicative.ofAdd 1), Or.inr rfl⟩, ?_, ?_⟩
    · change ((1, Multiplicative.ofAdd (1 : ZMod 2))⁻¹ * (b, Multiplicative.ofAdd 1)).2 = 1
      simp
    · rintro ⟨s, hs⟩ hmem
      rcases hs with rfl | rfl
      · change ((1, Multiplicative.ofAdd (0 : ZMod 2))⁻¹ * (b, Multiplicative.ofAdd 1)).2 = 1
          at hmem
        simp only [Prod.snd_mul, Prod.snd_inv] at hmem
        exact absurd hmem (by decide)
      · rfl

private lemma isComplement_semidirect_pair (P : Subgroup G16Semidirect)
    (hP : P = SemidirectProduct.inl.range) (a₀ : QuaternionGroup 2) :
    Subgroup.IsComplement
      ({⟨1, Multiplicative.ofAdd 0⟩, ⟨a₀, Multiplicative.ofAdd 1⟩} : Set G16Semidirect) P := by
  rw [Subgroup.isComplement_iff_existsUnique_inv_mul_mem, hP]
  rintro ⟨b, j⟩
  rcases j with j; fin_cases j
  · refine ⟨⟨⟨1, Multiplicative.ofAdd 0⟩, Or.inl rfl⟩,
      ⟨b, SemidirectProduct.ext (by simp) (by simp; rfl)⟩, ?_⟩
    rintro ⟨s, hs⟩ ⟨w, hw⟩
    rcases hs with rfl | rfl
    · rfl
    · have hr := congrArg SemidirectProduct.right hw
      simp only [SemidirectProduct.right_inl, SemidirectProduct.mul_right,
        SemidirectProduct.inv_right] at hr
      exact absurd hr (by decide)
  · have hmem : (⟨a₀, Multiplicative.ofAdd 1⟩ : G16Semidirect)⁻¹ * ⟨b, Multiplicative.ofAdd 1⟩ ∈
        SemidirectProduct.inl.range := by
      refine ⟨_, SemidirectProduct.ext rfl ?_⟩
      rw [SemidirectProduct.right_inl, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
        inv_mul_cancel]
    refine ⟨⟨⟨a₀, Multiplicative.ofAdd 1⟩, Or.inr rfl⟩, hmem, ?_⟩
    rintro ⟨s, hs⟩ ⟨w, hw⟩
    rcases hs with rfl | rfl
    · have hr := congrArg SemidirectProduct.right hw
      simp only [SemidirectProduct.right_inl, SemidirectProduct.mul_right,
        SemidirectProduct.inv_right] at hr
      exact absurd hr (by decide)
    · rfl

private lemma equiv_direct_semidirect (ψ : MulAut G16Direct) (ψ' : MulAut G16Semidirect)
    (hsnd : ∀ a i, (ψ (a, i)).2 = i) (hone : ∀ a, ψ (a, 1) = (psiQ8 a, 1))
    (hright : ∀ x, (ψ' x).right = x.right)
    (hinl : ∀ a, ψ' (SemidirectProduct.inl a) = SemidirectProduct.inl (psiQ8 a))
    (a₀ b : QuaternionGroup 2)
    (hb : gaqOp ψ 1 (1, Multiplicative.ofAdd 1) = (b, 1))
    (hb' : gaqOp ψ' 1 ⟨a₀, Multiplicative.ofAdd 1⟩ = SemidirectProduct.inl b) :
    Nonempty
      (JoyceCoset (⊥ : Subgroup G16Direct) ψ ≃◃
        JoyceCoset (⊥ : Subgroup G16Semidirect) ψ') := by
  have hP := innerOrbitSubgroup_direct_eq ψ hsnd hone
  have hP' := innerOrbitSubgroup_semidirect_eq ψ' hright hinl
  let a₁ : G16Direct := (1, Multiplicative.ofAdd 0)
  let a₂ : G16Direct := (1, Multiplicative.ofAdd 1)
  let a₁' : G16Semidirect := ⟨1, Multiplicative.ofAdd 0⟩
  let a₂' : G16Semidirect := ⟨a₀, Multiplicative.ofAdd 1⟩
  let A : Set G16Direct := {a₁, a₂}
  let A' : Set G16Semidirect := {a₁', a₂'}
  have hA := isComplement_direct_pair (innerOrbitSubgroup ψ) hP
  have hA' := isComplement_semidirect_pair (innerOrbitSubgroup ψ') hP' a₀
  let h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ' :=
    { toFun := fun p ↦ ⟨SemidirectProduct.inl p.1.1,
        (SetLike.ext_iff.mp hP' _).mpr ⟨p.1.1, rfl⟩⟩
      invFun := fun p' ↦ ⟨(p'.1.left, 1), (SetLike.ext_iff.mp hP _).mpr rfl⟩
      left_inv := fun p ↦ Subtype.ext <| by
        have hp2 : p.1.2 = 1 := (SetLike.ext_iff.mp hP p.1).mp p.2
        exact Prod.ext rfl hp2.symm
      right_inv := fun p' ↦ Subtype.ext <| by
        obtain ⟨u, hu⟩ := (SetLike.ext_iff.mp hP' p'.1).mp p'.2
        have hp'2 : p'.1.right = 1 := by rw [← hu, SemidirectProduct.right_inl]
        exact SemidirectProduct.ext rfl hp'2.symm
      map_mul' := fun p q ↦ Subtype.ext (map_mul SemidirectProduct.inl p.1.1 q.1.1) }
  have hcomm : ∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p) := fun p ↦ by
    apply Subtype.ext
    have hp2 : p.1.2 = 1 := (SetLike.ext_iff.mp hP p.1).mp p.2
    have hp_eq : p.1 = (p.1.1, 1) := Prod.ext rfl hp2
    change SemidirectProduct.inl (ψ p.1).1 = ψ' (SemidirectProduct.inl p.1.1)
    rw [hp_eq, hone, hinl]
  let kFun : G16Direct → G16Semidirect := fun x ↦ if x.2 = 1 then a₁' else a₂'
  let kInv : G16Semidirect → G16Direct := fun y ↦ if y.right = 1 then a₁ else a₂
  have hkFun_mem : ∀ x, kFun x ∈ A' := fun x ↦ by
    dsimp only [kFun]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hkInv_mem : ∀ y, kInv y ∈ A := fun y ↦ by
    dsimp only [kInv]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have ha₁_snd : a₁.2 = 1 := rfl
  have ha₂_snd : a₂.2 ≠ 1 := by decide
  have ha₁'_right : a₁'.right = 1 := rfl
  have ha₂'_right : a₂'.right = Multiplicative.ofAdd 1 := rfl
  have hof1_ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  let k : A ≃ A' :=
    { toFun := fun x ↦ ⟨kFun x.1, hkFun_mem x.1⟩
      invFun := fun y ↦ ⟨kInv y.1, hkInv_mem y.1⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        rcases hv with rfl | rfl <;> dsimp only [kFun, kInv]
        · simp [ha₁_snd, ha₁'_right]
        · simp [ha₂_snd, ha₂'_right, hof1_ne]
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| by
        rcases hv with rfl | rfl <;> dsimp only [kFun, kInv]
        · simp [ha₁'_right, ha₁_snd]
        · simp [ha₂'_right, hof1_ne, ha₂_snd] }
  refine (joyceCosetBot_equiv_iff ψ ψ').mpr ⟨h, hcomm, A, A', hA, hA', k, fun ⟨v, hv⟩ ↦ ?_⟩
  rcases hv with rfl | rfl
  · change SemidirectProduct.inl (gaqOp ψ 1 a₁).1 = gaqOp ψ' 1 (kFun a₁)
    have hka : kFun a₁ = a₁' := by simp [kFun, ha₁_snd]
    have h1_dir : a₁ = (1 : G16Direct) := rfl
    have h1_semi : a₁' = (1 : G16Semidirect) := rfl
    rw [hka, h1_dir, h1_semi, gaqOp_self, gaqOp_self, Prod.fst_one, map_one]
  · change SemidirectProduct.inl (gaqOp ψ 1 a₂).1 = gaqOp ψ' 1 (kFun a₂)
    have hka : kFun a₂ = a₂' := by simp [kFun, ha₂_snd]
    rw [hka, hb, hb']

/-- The generalized Alexander quandles `Q₁ = Q(G16Direct, psi1Direct)` and
`Q₁' = Q(G16Semidirect, psi1Semidirect)` are isomorphic. -/
theorem q1_equiv_q1' :
    Nonempty
      (JoyceCoset (⊥ : Subgroup G16Direct) psi1Direct ≃◃
        JoyceCoset (⊥ : Subgroup G16Semidirect) psi1Semidirect) := by
  have hinv1 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
  refine equiv_direct_semidirect psi1Direct psi1Semidirect (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) psi1Semidirect_inl (negQ8 q8I) 1 ?_ ?_
  · rw [gaqOp_one_left, Prod.inv_mk, inv_one, hinv1, psi1Direct_apply, map_one psiQ8,
      Prod.mk_mul_mk, mul_one]
    exact Prod.ext rfl (by decide)
  · rw [gaqOp_one_left]
    have hinv : (⟨negQ8 q8I, Multiplicative.ofAdd 1⟩ : G16Semidirect)⁻¹ =
        ⟨q8I, Multiplicative.ofAdd 1⟩ := by
      refine SemidirectProduct.ext ?_ hinv1
      change sigmaQ8 (Multiplicative.ofAdd 1)⁻¹ (negQ8 q8I)⁻¹ = q8I
      rw [hinv1, sigmaQ8_ofAdd_one, MulAut.conj_apply, negQ8_def, q8NegOne_def, q8I_def]; decide
    rw [hinv, psi1Semidirect_ofAdd_one, psiQ8_q8I, q8J_mul_q8K]
    refine SemidirectProduct.ext ?_ (by decide)
    change negQ8 q8I * sigmaQ8 (Multiplicative.ofAdd 1) q8I = 1
    rw [sigmaQ8_ofAdd_one_q8I, negQ8_def, q8NegOne_def, q8I_def]; decide

end Order3Quandles

/-! ### Order-6 Automorphisms, `Q₂ ≃◃ Q₂'`, and `Q₁ ≇ Q₂` -/

section Order6Quandles

/-- Involution `τ` on `G16Direct` sending `(a, i) ↦ ((-1)^i * a, i)`. -/
def tauDirect : MulAut G16Direct where
  toFun x := (q8NegOne ^ x.2.toAdd.val * x.1, x.2)
  invFun x := (q8NegOne ^ x.2.toAdd.val * x.1, x.2)
  left_inv x := Prod.ext (by
    dsimp only; rw [← mul_assoc, q8NegOne_pow_sq, one_mul]) rfl
  right_inv x := Prod.ext (by
    dsimp only; rw [← mul_assoc, q8NegOne_pow_sq, one_mul]) rfl
  map_mul' x y := Prod.ext (by
    change q8NegOne ^ (x.2 * y.2).toAdd.val * (x.1 * y.1) =
      q8NegOne ^ x.2.toAdd.val * x.1 * (q8NegOne ^ y.2.toAdd.val * y.1)
    rw [q8NegOne_pow_mul, mul_assoc (q8NegOne ^ x.2.toAdd.val),
      ← mul_assoc (q8NegOne ^ y.2.toAdd.val), q8NegOne_pow_mul_comm y.2.toAdd.val x.1,
      mul_assoc x.1, ← mul_assoc]) rfl

/-- Evaluation of `Quandle.tauDirect`. -/
@[simp] theorem tauDirect_apply (a : QuaternionGroup 2) (i : Multiplicative (ZMod 2)) :
    tauDirect (a, i) = (q8NegOne ^ i.toAdd.val * a, i) := rfl

/-- Involution `τ'` on `G16Semidirect` sending `⟨a, i⟩ ↦ ⟨(-1)^i * a, i⟩`. -/
def tauSemidirect : MulAut G16Semidirect where
  toFun x := ⟨q8NegOne ^ x.right.toAdd.val * x.left, x.right⟩
  invFun x := ⟨q8NegOne ^ x.right.toAdd.val * x.left, x.right⟩
  left_inv x := SemidirectProduct.ext (by
    dsimp only; rw [← mul_assoc, q8NegOne_pow_sq, one_mul]) rfl
  right_inv x := SemidirectProduct.ext (by
    dsimp only; rw [← mul_assoc, q8NegOne_pow_sq, one_mul]) rfl
  map_mul' x y := SemidirectProduct.ext (by
    change q8NegOne ^ (x.right * y.right).toAdd.val * (x.left * sigmaQ8 x.right y.left) =
      q8NegOne ^ x.right.toAdd.val * x.left *
        sigmaQ8 x.right (q8NegOne ^ y.right.toAdd.val * y.left)
    rw [q8NegOne_pow_mul, map_mul, map_pow, sigmaQ8_q8NegOne,
      mul_assoc (q8NegOne ^ x.right.toAdd.val), ← mul_assoc (q8NegOne ^ y.right.toAdd.val),
      q8NegOne_pow_mul_comm y.right.toAdd.val x.left, mul_assoc x.left, ← mul_assoc]) rfl

/-- Evaluation of `Quandle.tauSemidirect`. -/
theorem tauSemidirect_apply (a : QuaternionGroup 2) (i : Multiplicative (ZMod 2)) :
    tauSemidirect ⟨a, i⟩ = ⟨q8NegOne ^ i.toAdd.val * a, i⟩ := rfl

/-- Automorphism `ψ₂ = τ ∘ ψ₁` of `G16Direct`. -/
def psi2Direct : MulAut G16Direct := tauDirect * psi1Direct

/-- Automorphism `ψ₂' = τ' ∘ ψ₁'` of `G16Semidirect`. -/
def psi2Semidirect : MulAut G16Semidirect := tauSemidirect * psi1Semidirect

/-- Evaluation of `Quandle.psi2Direct`. -/
@[simp] theorem psi2Direct_apply (a : QuaternionGroup 2) (i : Multiplicative (ZMod 2)) :
    psi2Direct (a, i) = (q8NegOne ^ i.toAdd.val * psiQ8 a, i) := rfl

/-- Evaluation of `Quandle.psi2Semidirect` on `SemidirectProduct.inl a`. -/
@[simp] theorem psi2Semidirect_inl (a : QuaternionGroup 2) :
    psi2Semidirect (SemidirectProduct.inl a) = SemidirectProduct.inl (psiQ8 a) := by
  change tauSemidirect (psi1Semidirect ⟨a, Multiplicative.ofAdd 0⟩) = _
  have hz : (Multiplicative.ofAdd (0 : ZMod 2)).toAdd.val = 0 := rfl
  rw [psi1Semidirect_ofAdd_zero, tauSemidirect_apply, hz, pow_zero, one_mul]
  rfl

private lemma tauDirect_comm_psi1Direct : Commute tauDirect psi1Direct := by
  ext x
  · change q8NegOne ^ x.2.toAdd.val * psiQ8 x.1 = psiQ8 (q8NegOne ^ x.2.toAdd.val * x.1)
    rw [map_mul, map_pow, psiQ8_q8NegOne]
  · rfl

private lemma tauSemidirect_comm_psi1Semidirect : Commute tauSemidirect psi1Semidirect := by
  ext x
  · rcases x with ⟨a, i⟩
    change q8NegOne ^ i.toAdd.val *
        (psiQ8 (a * q8I ^ i.toAdd.val) * (q8I ^ i.toAdd.val)⁻¹) =
      psiQ8 ((q8NegOne ^ i.toAdd.val * a) * q8I ^ i.toAdd.val) * (q8I ^ i.toAdd.val)⁻¹
    conv_rhs => rw [mul_assoc (q8NegOne ^ i.toAdd.val), map_mul, map_pow, psiQ8_q8NegOne, mul_assoc]
  · rfl

private lemma tauDirect_sq : tauDirect ^ 2 = 1 := by
  ext x
  · change q8NegOne ^ x.2.toAdd.val * (q8NegOne ^ x.2.toAdd.val * x.1) = x.1
    rw [← mul_assoc, q8NegOne_pow_sq, one_mul]
  · rfl

private lemma tauSemidirect_sq : tauSemidirect ^ 2 = 1 := by
  ext x
  · change q8NegOne ^ x.right.toAdd.val * (q8NegOne ^ x.right.toAdd.val * x.left) = x.left
    rw [← mul_assoc, q8NegOne_pow_sq, one_mul]
  · rfl

/-- `psi2Direct ^ 2 = psi1Direct ^ 2`. -/
theorem psi2Direct_sq : psi2Direct ^ 2 = psi1Direct ^ 2 := by
  rw [psi2Direct, tauDirect_comm_psi1Direct.mul_pow, tauDirect_sq, one_mul]

/-- `psi2Semidirect ^ 2 = psi1Semidirect ^ 2`. -/
theorem psi2Semidirect_sq : psi2Semidirect ^ 2 = psi1Semidirect ^ 2 := by
  rw [psi2Semidirect, tauSemidirect_comm_psi1Semidirect.mul_pow, tauSemidirect_sq, one_mul]

private lemma orderOf_eq_six_of_pow {M : Type*} [Monoid M] {x : M}
    (hx6 : x ^ 6 = 1) (hx2 : x ^ 2 ≠ 1) (hx3 : x ^ 3 ≠ 1) : orderOf x = 6 := by
  have hdvd : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one hx6
  have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hdvd (by decide)
  by_contra hne
  have hle3 : orderOf x ≤ 3 := by
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · omega
      · omega
      · omega
    nlinarith
  have hcases : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · exact hx2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  · exact hx2 (h2 ▸ pow_orderOf_eq_one x)
  · exact hx3 (h3 ▸ pow_orderOf_eq_one x)

/-- The automorphism `Quandle.psi2Direct` has order `6`. -/
theorem orderOf_psi2Direct : orderOf psi2Direct = 6 := by
  have hp3 : psi1Direct ^ 3 = 1 := by rw [← orderOf_psi1Direct, pow_orderOf_eq_one]
  have hx6 : psi2Direct ^ 6 = 1 := by
    calc psi2Direct ^ 6 = (psi2Direct ^ 2) ^ 3 := by rw [← pow_mul]
      _ = (psi1Direct ^ 2) ^ 3 := by rw [psi2Direct_sq]
      _ = (psi1Direct ^ 3) ^ 2 := by rw [← pow_mul, mul_comm 2 3, pow_mul]
      _ = 1 := by rw [hp3, one_pow]
  have hx2 : psi2Direct ^ 2 ≠ 1 := fun h ↦ by
    have hq := congrArg Prod.fst (DFunLike.congr_fun h (q8I, 1))
    rw [psi2Direct_sq, sq, MulAut.mul_apply, psi1Direct_apply, psi1Direct_apply,
      psiQ8_q8I, psiQ8_q8J, MulAut.one_apply, q8K_def, q8I_def] at hq
    exact absurd hq (by decide)
  have hx3 : psi2Direct ^ 3 ≠ 1 := by
    have h3 : psi2Direct ^ 3 = tauDirect := by
      calc psi2Direct ^ 3 = tauDirect ^ 3 * psi1Direct ^ 3 := tauDirect_comm_psi1Direct.mul_pow 3
        _ = tauDirect ^ (2 + 1) * 1 := by rw [hp3]
        _ = tauDirect := by rw [mul_one, pow_succ, tauDirect_sq, one_mul]
    rw [h3]
    intro h
    have hq := congrArg Prod.fst (DFunLike.congr_fun h (1, Multiplicative.ofAdd 1))
    have hv1 : (Multiplicative.ofAdd (1 : ZMod 2)).toAdd.val = 1 := rfl
    rw [tauDirect_apply, hv1, pow_one, mul_one, MulAut.one_apply, q8NegOne_def] at hq
    exact absurd hq (by decide)
  exact orderOf_eq_six_of_pow hx6 hx2 hx3

/-- The automorphism `Quandle.psi2Semidirect` has order `6`. -/
theorem orderOf_psi2Semidirect : orderOf psi2Semidirect = 6 := by
  have hp3 : psi1Semidirect ^ 3 = 1 := by rw [← orderOf_psi1Semidirect, pow_orderOf_eq_one]
  have hx6 : psi2Semidirect ^ 6 = 1 := by
    calc psi2Semidirect ^ 6 = (psi2Semidirect ^ 2) ^ 3 := by rw [← pow_mul]
      _ = (psi1Semidirect ^ 2) ^ 3 := by rw [psi2Semidirect_sq]
      _ = (psi1Semidirect ^ 3) ^ 2 := by rw [← pow_mul, mul_comm 2 3, pow_mul]
      _ = 1 := by rw [hp3, one_pow]
  have hx2 : psi2Semidirect ^ 2 ≠ 1 := fun h ↦ by
    have hq := congrArg SemidirectProduct.left
      (DFunLike.congr_fun h (SemidirectProduct.inl q8I))
    rw [psi2Semidirect_sq, sq, MulAut.mul_apply, psi1Semidirect_inl, psi1Semidirect_inl,
      psiQ8_q8I, psiQ8_q8J, MulAut.one_apply, SemidirectProduct.left_inl,
      SemidirectProduct.left_inl, q8K_def, q8I_def] at hq
    exact absurd hq (by decide)
  have hx3 : psi2Semidirect ^ 3 ≠ 1 := by
    have h3 : psi2Semidirect ^ 3 = tauSemidirect := by
      calc psi2Semidirect ^ 3 = tauSemidirect ^ 3 * psi1Semidirect ^ 3 :=
            tauSemidirect_comm_psi1Semidirect.mul_pow 3
        _ = tauSemidirect ^ (2 + 1) * 1 := by rw [hp3]
        _ = tauSemidirect := by rw [mul_one, pow_succ, tauSemidirect_sq, one_mul]
    rw [h3]
    intro h
    have hq := congrArg SemidirectProduct.left
      (DFunLike.congr_fun h ⟨1, Multiplicative.ofAdd 1⟩)
    have hv1 : (Multiplicative.ofAdd (1 : ZMod 2)).toAdd.val = 1 := rfl
    rw [tauSemidirect_apply, hv1, pow_one, mul_one, MulAut.one_apply, q8NegOne_def] at hq
    exact absurd hq (by decide)
  exact orderOf_eq_six_of_pow hx6 hx2 hx3

private lemma psi2Direct_one (a : QuaternionGroup 2) : psi2Direct (a, 1) = (psiQ8 a, 1) := by
  rw [psi2Direct_apply]
  have hz : (1 : Multiplicative (ZMod 2)).toAdd.val = 0 := rfl
  rw [hz, pow_zero, one_mul]

/-- Inner orbit subgroup `P(Q₂)` of `JoyceCoset ⊥ psi2Direct` is `Q₈ × {1}`. -/
theorem innerOrbitSubgroup_psi2Direct :
    innerOrbitSubgroup psi2Direct =
      (⊥ : Subgroup (Multiplicative (ZMod 2))).comap (MonoidHom.snd _ _) :=
  innerOrbitSubgroup_direct_eq psi2Direct (fun _ _ ↦ rfl) psi2Direct_one

/-- Inner orbit subgroup `P(Q₂')` of `JoyceCoset ⊥ psi2Semidirect` is `inl.range`. -/
theorem innerOrbitSubgroup_psi2Semidirect :
    innerOrbitSubgroup psi2Semidirect = SemidirectProduct.inl.range :=
  innerOrbitSubgroup_semidirect_eq psi2Semidirect
    (fun x ↦ by change (tauSemidirect (psi1Semidirect x)).right = x.right; rfl) psi2Semidirect_inl

/-- `JoyceCoset (⊥ : Subgroup G16Direct) psi2Direct` does not satisfy property `(P2)`. -/
theorem not_hasP2_psi2Direct : ¬ HasP2 psi2Direct :=
  not_hasP2_direct psi2Direct (fun _ _ ↦ rfl) psi2Direct_one

/-- `JoyceCoset (⊥ : Subgroup G16Semidirect) psi2Semidirect` does not satisfy property `(P2)`. -/
theorem not_hasP2_psi2Semidirect : ¬ HasP2 psi2Semidirect :=
  not_hasP2_semidirect psi2Semidirect
    (fun x ↦ by change (tauSemidirect (psi1Semidirect x)).right = x.right; rfl) psi2Semidirect_inl

/-- The generalized Alexander quandles `Q₂ = Q(G16Direct, psi2Direct)` and
`Q₂' = Q(G16Semidirect, psi2Semidirect)` are isomorphic. -/
theorem q2_equiv_q2' :
    Nonempty
      (JoyceCoset (⊥ : Subgroup G16Direct) psi2Direct ≃◃
        JoyceCoset (⊥ : Subgroup G16Semidirect) psi2Semidirect) := by
  have hinv1 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
  have hv1 : (Multiplicative.ofAdd (1 : ZMod 2)).toAdd.val = 1 := rfl
  refine equiv_direct_semidirect psi2Direct psi2Semidirect (fun _ _ ↦ rfl)
    psi2Direct_one (fun x ↦ by change (tauSemidirect (psi1Semidirect x)).right = x.right; rfl)
    psi2Semidirect_inl q8I q8NegOne ?_ ?_
  · rw [gaqOp_one_left, Prod.inv_mk, inv_one, hinv1, psi2Direct_apply, hv1, pow_one,
      map_one psiQ8, mul_one, Prod.mk_mul_mk, one_mul]
    exact Prod.ext rfl (by decide)
  · rw [gaqOp_one_left]
    have hinv : (⟨q8I, Multiplicative.ofAdd 1⟩ : G16Semidirect)⁻¹ =
        ⟨negQ8 q8I, Multiplicative.ofAdd 1⟩ := by
      refine SemidirectProduct.ext ?_ hinv1
      change sigmaQ8 (Multiplicative.ofAdd 1)⁻¹ q8I⁻¹ = negQ8 q8I
      rw [hinv1, sigmaQ8_ofAdd_one, MulAut.conj_apply, q8I_inv, negQ8_def, q8NegOne_def,
        q8I_def]; decide
    have hpsi2 : psi2Semidirect ⟨negQ8 q8I, Multiplicative.ofAdd 1⟩ =
        ⟨q8I, Multiplicative.ofAdd 1⟩ := by
      change tauSemidirect (psi1Semidirect ⟨negQ8 q8I, Multiplicative.ofAdd 1⟩) = _
      rw [psi1Semidirect_ofAdd_one, tauSemidirect_apply, hv1, pow_one]
      refine SemidirectProduct.ext ?_ rfl
      rw [psiQ8_negQ8, psiQ8_q8I, negQ8_def, q8NegOne_def, q8J_def, q8K_def, q8I_def]; decide
    rw [hinv, hpsi2]
    refine SemidirectProduct.ext ?_ (by decide)
    change q8I * sigmaQ8 (Multiplicative.ofAdd 1) q8I = q8NegOne
    rw [sigmaQ8_ofAdd_one_q8I, ← sq, q8I_sq]

private lemma psiQ8_fix_eq (a : QuaternionGroup 2) (h : psiQ8 a = a) : a = 1 ∨ a = q8NegOne := by
  rcases a with c | c <;> fin_cases c
  · exact Or.inl rfl
  · exact absurd h (by simp only [psiQ8]; decide)
  · exact Or.inr rfl
  · exact absurd h (by simp only [psiQ8]; decide)
  · exact absurd h (by simp only [psiQ8]; decide)
  · exact absurd h (by simp only [psiQ8]; decide)
  · exact absurd h (by simp only [psiQ8]; decide)
  · exact absurd h (by simp only [psiQ8]; decide)

/-- Cardinality of `fixSubgroup psi1Direct` is `4`. -/
theorem natCard_fixSubgroup_psi1Direct : Nat.card (fixSubgroup psi1Direct) = 4 := by
  have h1neg : (1 : QuaternionGroup 2) ≠ q8NegOne := by rw [q8NegOne_def]; decide
  have h1of : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
  let e : fixSubgroup psi1Direct ≃ Bool × Bool :=
    { toFun := fun p ↦ (decide (p.1.1 = q8NegOne), decide (p.1.2 = Multiplicative.ofAdd 1))
      invFun := fun b ↦ ⟨(if b.1 then q8NegOne else 1,
          if b.2 then Multiplicative.ofAdd 1 else 1), by
        rw [mem_fixSubgroup_iff, psi1Direct_apply]; cases b.1 <;> simp⟩
      left_inv := fun ⟨⟨a, i⟩, hp⟩ ↦ Subtype.ext <| by
        rw [mem_fixSubgroup_iff, psi1Direct_apply] at hp
        have hi : i = 1 ∨ i = Multiplicative.ofAdd 1 := by
          rcases i with i; fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases psiQ8_fix_eq a (congrArg Prod.fst hp) with rfl | rfl <;>
          rcases hi with rfl | rfl <;> simp [h1neg, h1of]
      right_inv := fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> simp [h1neg, h1of] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]

/-- Cardinality of `fixSubgroup psi2Direct` is `2`. -/
theorem natCard_fixSubgroup_psi2Direct : Nat.card (fixSubgroup psi2Direct) = 2 := by
  have h1neg : (1 : QuaternionGroup 2) ≠ q8NegOne := by rw [q8NegOne_def]; decide
  let e : fixSubgroup psi2Direct ≃ Bool :=
    { toFun := fun p ↦ decide (p.1.1 = q8NegOne)
      invFun := fun b ↦ ⟨(if b then q8NegOne else 1, 1), by
        rw [mem_fixSubgroup_iff, psi2Direct_one]; cases b <;> simp⟩
      left_inv := fun ⟨⟨a, i⟩, hp⟩ ↦ Subtype.ext <| by
        rw [mem_fixSubgroup_iff, psi2Direct_apply] at hp
        have hi : i = 1 := by
          rcases i with i; fin_cases i
          · rfl
          · have hfst := congrArg Prod.fst hp
            have hv1 : (Multiplicative.ofAdd (1 : ZMod 2)).toAdd.val = 1 := rfl
            change q8NegOne ^ (Multiplicative.ofAdd (1 : ZMod 2)).toAdd.val * psiQ8 a = a at hfst
            rw [hv1, pow_one] at hfst
            rcases a with c | c <;> fin_cases c <;>
              exact absurd hfst (by simp only [psiQ8, q8NegOne_def]; decide)
        subst hi
        have hfst := congrArg Prod.fst hp
        have hv0 : (1 : Multiplicative (ZMod 2)).toAdd.val = 0 := rfl
        change q8NegOne ^ (1 : Multiplicative (ZMod 2)).toAdd.val * psiQ8 a = a at hfst
        rw [hv0, pow_zero, one_mul] at hfst
        rcases psiQ8_fix_eq a hfst with rfl | rfl <;> simp [h1neg]
      right_inv := fun b ↦ by cases b <;> simp [h1neg] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The quandles `Q₁ = Q(G16Direct, psi1Direct)` and `Q₂ = Q(G16Direct, psi2Direct)` are
non-isomorphic because their fixed-point subgroups have different cardinalities (`4 ≠ 2`). -/
theorem isEmpty_q1_equiv_q2 :
    IsEmpty
      (JoyceCoset (⊥ : Subgroup G16Direct) psi1Direct ≃◃
        JoyceCoset (⊥ : Subgroup G16Direct) psi2Direct) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨f', hf'⟩ := joyceCosetBot_exists_equiv_one ⟨f⟩
  let eFix : fixSubgroup psi1Direct ≃ fixSubgroup psi2Direct :=
    { toFun := fun g ↦ ⟨equivUnderlying f' g.1,
        (equivUnderlying_mem_fixSubgroup_iff f' hf' g.1).mp g.2⟩
      invFun := fun g' ↦ ⟨(equivUnderlying f').symm g'.1, by
        rw [equivUnderlying_mem_fixSubgroup_iff f' hf', (equivUnderlying f').apply_symm_apply]
        exact g'.2⟩
      left_inv := fun g ↦ Subtype.ext ((equivUnderlying f').symm_apply_apply g.1)
      right_inv := fun g' ↦ Subtype.ext ((equivUnderlying f').apply_symm_apply g'.1) }
  have hcard : Nat.card (fixSubgroup psi1Direct) = Nat.card (fixSubgroup psi2Direct) :=
    Nat.card_congr eFix
  rw [natCard_fixSubgroup_psi1Direct, natCard_fixSubgroup_psi2Direct] at hcard
  exact absurd hcard (by decide)

end Order6Quandles

/-! ### Power Quandles `Q^{(n)}` and Realizations `Q₂^{(2)} ≃◃ Q₁`, `Q₂'^{(2)} ≃◃ Q₁'` -/

section PowerQuandles

/-- The `n`-th power quandle `Q^{(n)}` on a quandle `Q`, with left action
`x ◃^{(n)} y = (Rack.innerAut x ^ n) y`. -/
@[ext]
structure PowerQuandle (Q : Type*) (n : ℕ) where
  /-- Wraps an element of `Q` into `Quandle.PowerQuandle Q n`. -/
  ofVal ::
  /-- Extracts the underlying element of `Q`. -/
  val : Q

namespace PowerQuandle

section Carrier

variable {Q : Type*} {n : ℕ}

/-- Extracting `.val` after `Quandle.PowerQuandle.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : Q) : (ofVal x : PowerQuandle Q n).val = x := rfl

/-- Wrapping `x.val` via `Quandle.PowerQuandle.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : PowerQuandle Q n) : ofVal x.val = x := rfl

variable (Q n) in
/-- Canonical bijection between `Quandle.PowerQuandle Q n` and `Q`. -/
def equiv : PowerQuandle Q n ≃ Q := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.PowerQuandle.equiv Q n`. -/
@[simp, grind =] theorem equiv_apply (x : PowerQuandle Q n) : equiv Q n x = x.val := rfl

/-- Evaluation of `(Quandle.PowerQuandle.equiv Q n).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : Q) : (equiv Q n).symm x = ofVal x := rfl

/-- `Quandle.PowerQuandle Q n` is nonempty whenever `Q` is nonempty. -/
instance instNonempty [h : Nonempty Q] : Nonempty (PowerQuandle Q n) := h.map ofVal

/-- `Quandle.PowerQuandle Q n` is inhabited whenever `Q` is inhabited. -/
instance instInhabited [Inhabited Q] : Inhabited (PowerQuandle Q n) := ⟨ofVal default⟩

/-- `Quandle.PowerQuandle Q n` is finite whenever `Q` is finite. -/
instance instFinite [Finite Q] : Finite (PowerQuandle Q n) :=
  Finite.of_equiv Q (equiv Q n).symm

/-- `Quandle.PowerQuandle Q n` carries a canonical `Fintype` structure whenever `Q` does. -/
instance instFintype [Fintype Q] : Fintype (PowerQuandle Q n) :=
  Fintype.ofEquiv Q (equiv Q n).symm

/-- `Quandle.PowerQuandle Q n` inherits decidable equality from `Q`. -/
instance instDecidableEq [DecidableEq Q] : DecidableEq (PowerQuandle Q n) :=
  (equiv Q n).decidableEq

end Carrier

section QuandleStructure

variable {Q Q' : Type*} [Quandle Q] [Quandle Q']

/-- Canonical quandle structure on `Quandle.PowerQuandle Q n` with
`x ◃ y = ofVal ((Rack.innerAut x.val ^ n) y.val)`. -/
instance instQuandle {n : ℕ} : Quandle (PowerQuandle Q n) where
  act x y := ofVal ((Rack.innerAut x.val ^ n) y.val)
  invAct x y := ofVal (((Rack.innerAut x.val)⁻¹ ^ n) y.val)
  self_distrib {x y z} := PowerQuandle.ext <| by
    dsimp only
    let α : Q ≃◃ Q := Rack.innerAut x.val ^ n
    have hpow : α * (Rack.innerAut y.val ^ n) * α⁻¹ = Rack.innerAut (α y.val) ^ n := by
      rw [← conj_pow, Rack.conj_innerAut]
    have hmul : α * (Rack.innerAut y.val ^ n) = (Rack.innerAut (α y.val) ^ n) * α := by
      calc α * (Rack.innerAut y.val ^ n) = α * (Rack.innerAut y.val ^ n) * α⁻¹ * α := by group
        _ = (Rack.innerAut (α y.val) ^ n) * α := by rw [hpow]
    exact DFunLike.congr_fun hmul z.val
  left_inv x y := PowerQuandle.ext <| by
    dsimp only
    have hmul : ((Rack.innerAut x.val)⁻¹ ^ n) * (Rack.innerAut x.val ^ n) = 1 := by
      rw [inv_pow, inv_mul_cancel]
    exact DFunLike.congr_fun hmul y.val
  right_inv x y := PowerQuandle.ext <| by
    dsimp only
    have hmul : (Rack.innerAut x.val ^ n) * ((Rack.innerAut x.val)⁻¹ ^ n) = 1 := by
      rw [inv_pow, mul_inv_cancel]
    exact DFunLike.congr_fun hmul y.val
  fix {x} := PowerQuandle.ext <| by
    rcases x with ⟨x₀⟩
    dsimp only
    induction n with
    | zero => rfl
    | succ k ih => rw [pow_succ', ShelfEquiv.mul_apply, ih, Rack.innerAut_apply, Quandle.fix]

/-- Forward quandle operation on `Quandle.PowerQuandle Q n`. -/
@[simp, grind =] theorem act_eq {n : ℕ} (x y : PowerQuandle Q n) :
    x ◃ y = ofVal ((Rack.innerAut x.val ^ n) y.val) := rfl

/-- Inverse quandle operation on `Quandle.PowerQuandle Q n`. -/
@[simp, grind =] theorem invAct_eq {n : ℕ} (x y : PowerQuandle Q n) :
    x ◃⁻¹ y = ofVal (((Rack.innerAut x.val)⁻¹ ^ n) y.val) := rfl

/-- A quandle isomorphism `e : Q ≃◃ Q'` induces an isomorphism
`PowerQuandle Q n ≃◃ PowerQuandle Q' n`. -/
def mapEquiv (n : ℕ) (e : Q ≃◃ Q') : PowerQuandle Q n ≃◃ PowerQuandle Q' n where
  toFun x := ofVal (e x.val)
  invFun y := ofVal (e.symm y.val)
  left_inv x := PowerQuandle.ext (e.symm_apply_apply x.val)
  right_inv y := PowerQuandle.ext (e.apply_symm_apply y.val)
  map_act' {x y} := PowerQuandle.ext <| by
    rcases x with ⟨x₀⟩; rcases y with ⟨y₀⟩
    simp only [act_eq, val_ofVal]
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', ShelfEquiv.mul_apply, pow_succ', ShelfEquiv.mul_apply,
        Rack.innerAut_apply, Rack.innerAut_apply, e.map_act, ih]

/-- Evaluation of `Quandle.PowerQuandle.mapEquiv n e`. -/
@[simp, grind =] theorem mapEquiv_apply (n : ℕ) (e : Q ≃◃ Q') (x : PowerQuandle Q n) :
    mapEquiv n e x = ofVal (e x.val) := rfl

/-- Evaluation of `(Quandle.PowerQuandle.mapEquiv n e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (n : ℕ) (e : Q ≃◃ Q') (y : PowerQuandle Q' n) :
    (mapEquiv n e).symm y = ofVal (e.symm y.val) := rfl

end QuandleStructure

end PowerQuandle

/-- If two quandles `Q` and `Q'` are isomorphic, then so are `PowerQuandle Q n` and
`PowerQuandle Q' n`. -/
theorem powerQuandle_equiv_of_equiv {Q Q' : Type*} [Quandle Q] [Quandle Q'] (n : ℕ)
    (h : Nonempty (Q ≃◃ Q')) : Nonempty (PowerQuandle Q n ≃◃ PowerQuandle Q' n) :=
  h.map (PowerQuandle.mapEquiv n)

private lemma innerAut_pow_joyceCosetBot {G : Type*} [Group G] (ψ : MulAut G) (n : ℕ)
    (a b : G) :
    (Rack.innerAut (JoyceCoset.mk (⊥ : Subgroup G) ψ a) ^ n)
        (JoyceCoset.mk (⊥ : Subgroup G) ψ b) =
      JoyceCoset.mk (⊥ : Subgroup G) ψ (a * (ψ ^ n) (a⁻¹ * b)) := by
  induction n with
  | zero =>
    rw [pow_zero, ShelfEquiv.one_apply, pow_zero, MulAut.one_apply, mul_inv_cancel_left]
  | succ k ih =>
    rw [pow_succ', ShelfEquiv.mul_apply, ih, Rack.innerAut_apply, JoyceCoset.mk_act_mk,
      inv_mul_cancel_left, pow_succ', MulAut.mul_apply]

/-- Canonical quandle isomorphism identifying the `n`-th power quandle of
`JoyceCoset (⊥ : Subgroup G) ψ` with `JoyceCoset (⊥ : Subgroup G) (ψ ^ n)`. -/
def powerQuandleJoyceCosetBotEquiv {G : Type*} [Group G] (ψ : MulAut G) (n : ℕ) :
    PowerQuandle (JoyceCoset (⊥ : Subgroup G) ψ) n ≃◃ JoyceCoset (⊥ : Subgroup G) (ψ ^ n) where
  toFun x := ⟨x.val.coset⟩
  invFun y := PowerQuandle.ofVal ⟨y.coset⟩
  left_inv x := PowerQuandle.ext (JoyceCoset.ext rfl)
  right_inv y := JoyceCoset.ext rfl
  map_act' {u v} := by
    obtain ⟨x⟩ := u; obtain ⟨y⟩ := v
    induction x using JoyceCoset.ind with | h a =>
    induction y using JoyceCoset.ind with | h b =>
    change JoyceCoset.ofCoset
        ((Rack.innerAut (JoyceCoset.mk (⊥ : Subgroup G) ψ a) ^ n)
          (JoyceCoset.mk (⊥ : Subgroup G) ψ b)).coset =
      JoyceCoset.mk (⊥ : Subgroup G) (ψ ^ n) a ◃ JoyceCoset.mk (⊥ : Subgroup G) (ψ ^ n) b
    rw [innerAut_pow_joyceCosetBot, JoyceCoset.mk_act_mk]; rfl

/-- Evaluation of `Quandle.powerQuandleJoyceCosetBotEquiv ψ n` on wrapped cosets. -/
@[simp, grind =] theorem powerQuandleJoyceCosetBotEquiv_apply {G : Type*} [Group G]
    (ψ : MulAut G) (n : ℕ) (g : G) :
    powerQuandleJoyceCosetBotEquiv ψ n
        (PowerQuandle.ofVal (JoyceCoset.mk (⊥ : Subgroup G) ψ g)) =
      JoyceCoset.mk (⊥ : Subgroup G) (ψ ^ n) g :=
  rfl

/-- Evaluation of `(Quandle.powerQuandleJoyceCosetBotEquiv ψ n).symm` on cosets. -/
@[simp, grind =] theorem powerQuandleJoyceCosetBotEquiv_symm_apply {G : Type*} [Group G]
    (ψ : MulAut G) (n : ℕ) (g : G) :
    (powerQuandleJoyceCosetBotEquiv ψ n).symm (JoyceCoset.mk (⊥ : Subgroup G) (ψ ^ n) g) =
      PowerQuandle.ofVal (JoyceCoset.mk (⊥ : Subgroup G) ψ g) :=
  rfl

private def alphaQ8 : MulAut (QuaternionGroup 2) where
  toFun | .a c => .a (-c) | .xa c => .xa (1 - c)
  invFun | .a c => .a (-c) | .xa c => .xa (1 - c)
  left_inv x := by rcases x with c | c <;> fin_cases c <;> decide
  right_inv x := by rcases x with c | c <;> fin_cases c <;> decide
  map_mul' x y := by
    rcases x with c | c <;> rcases y with d | d <;> fin_cases c <;> fin_cases d <;> decide

private lemma alphaQ8_symm_eq : alphaQ8.symm = alphaQ8 :=
  MulEquiv.ext fun x ↦ by rcases x with c | c <;> fin_cases c <;> rfl

private lemma alphaQ8_conj_psiQ8_sq (x : QuaternionGroup 2) :
    alphaQ8 (psiQ8 (psiQ8 (alphaQ8 x))) = psiQ8 x := by
  rcases x with c | c <;> fin_cases c <;> simp only [alphaQ8, psiQ8] <;> decide

private lemma alphaQ8_comm_sigmaQ8 (i : Multiplicative (ZMod 2)) (a : QuaternionGroup 2) :
    alphaQ8 (sigmaQ8 i a) = sigmaQ8 i (alphaQ8 a) := by
  rcases i with i; fin_cases i
  · change alphaQ8 (sigmaQ8 (Multiplicative.ofAdd 0) a) =
      sigmaQ8 (Multiplicative.ofAdd 0) (alphaQ8 a)
    rw [sigmaQ8_ofAdd_zero, MulAut.one_apply, MulAut.one_apply]
  · change alphaQ8 (sigmaQ8 (Multiplicative.ofAdd 1) a) =
      sigmaQ8 (Multiplicative.ofAdd 1) (alphaQ8 a)
    rw [sigmaQ8_ofAdd_one, MulAut.conj_apply, MulAut.conj_apply]
    rcases a with c | c <;> fin_cases c <;> simp only [alphaQ8, q8I_def] <;> decide

private def alphaDirect : MulAut G16Direct where
  toFun x := (alphaQ8 x.1, x.2)
  invFun x := (alphaQ8.symm x.1, x.2)
  left_inv x := Prod.ext (alphaQ8.symm_apply_apply x.1) rfl
  right_inv x := Prod.ext (alphaQ8.apply_symm_apply x.1) rfl
  map_mul' x y := Prod.ext (map_mul alphaQ8 x.1 y.1) rfl

private def alphaSemidirect : MulAut G16Semidirect where
  toFun x := ⟨alphaQ8 x.left, x.right⟩
  invFun x := ⟨alphaQ8.symm x.left, x.right⟩
  left_inv x := SemidirectProduct.ext (alphaQ8.symm_apply_apply x.left) rfl
  right_inv x := SemidirectProduct.ext (alphaQ8.apply_symm_apply x.left) rfl
  map_mul' x y := SemidirectProduct.ext (by
    change alphaQ8 (x.left * sigmaQ8 x.right y.left) =
      alphaQ8 x.left * sigmaQ8 x.right (alphaQ8 y.left)
    rw [map_mul, alphaQ8_comm_sigmaQ8]) rfl

/-- The second power quandle `Q₂^{(2)}` is isomorphic to `Q₁`. -/
theorem powerTwo_q2_equiv_q1 :
    Nonempty
      (PowerQuandle (JoyceCoset (⊥ : Subgroup G16Direct) psi2Direct) 2 ≃◃
        JoyceCoset (⊥ : Subgroup G16Direct) psi1Direct) := by
  have hconj : IsConj (psi2Direct ^ 2) psi1Direct := by
    rw [psi2Direct_sq, isConj_iff]
    refine ⟨alphaDirect, ?_⟩
    have hinv : alphaDirect⁻¹ = alphaDirect :=
      MulEquiv.ext fun x ↦ Prod.ext (congrArg (fun f : MulAut (QuaternionGroup 2) ↦ f x.1)
        alphaQ8_symm_eq) rfl
    ext x
    · change alphaQ8 ((psi1Direct ^ 2) (alphaDirect⁻¹ x)).1 = (psi1Direct x).1
      rw [hinv]
      exact alphaQ8_conj_psiQ8_sq x.1
    · rfl
  obtain ⟨e⟩ := joyceCosetBot_equiv_of_isConj hconj
  exact ⟨(powerQuandleJoyceCosetBotEquiv psi2Direct 2).trans e⟩

/-- The second power quandle `Q₂'^{(2)}` is isomorphic to `Q₁'`. -/
theorem powerTwo_q2'_equiv_q1' :
    Nonempty
      (PowerQuandle (JoyceCoset (⊥ : Subgroup G16Semidirect) psi2Semidirect) 2 ≃◃
        JoyceCoset (⊥ : Subgroup G16Semidirect) psi1Semidirect) := by
  have hconj : IsConj (psi2Semidirect ^ 2) psi1Semidirect := by
    rw [psi2Semidirect_sq, isConj_iff]
    refine ⟨alphaSemidirect, ?_⟩
    have hinv : alphaSemidirect⁻¹ = alphaSemidirect :=
      MulEquiv.ext fun x ↦ SemidirectProduct.ext
        (congrArg (fun f : MulAut (QuaternionGroup 2) ↦ f x.left) alphaQ8_symm_eq) rfl
    ext x
    · change alphaQ8 ((psi1Semidirect ^ 2) (alphaSemidirect⁻¹ x)).left = (psi1Semidirect x).left
      rw [hinv]
      rcases x with ⟨a, i⟩; rcases i with i; fin_cases i
      · change alphaQ8 (psi1Semidirect (psi1Semidirect ⟨alphaQ8 a, Multiplicative.ofAdd 0⟩)).left
          = (psi1Semidirect ⟨a, Multiplicative.ofAdd 0⟩).left
        simp only [psi1Semidirect_ofAdd_zero]
        exact alphaQ8_conj_psiQ8_sq a
      · change alphaQ8 (psi1Semidirect (psi1Semidirect ⟨alphaQ8 a, Multiplicative.ofAdd 1⟩)).left
          = (psi1Semidirect ⟨a, Multiplicative.ofAdd 1⟩).left
        simp only [psi1Semidirect_ofAdd_one, map_mul]
        have h1 : alphaQ8 (psiQ8 (psiQ8 (alphaQ8 a))) = psiQ8 a := alphaQ8_conj_psiQ8_sq a
        have h2 : alphaQ8 (psiQ8 q8K) * alphaQ8 q8K = q8K := by
          rw [psiQ8_q8K]
          simp only [alphaQ8, q8I_def, q8K_def]; decide
        rw [mul_assoc, h1, h2]
    · rfl
  obtain ⟨e⟩ := joyceCosetBot_equiv_of_isConj hconj
  exact ⟨(powerQuandleJoyceCosetBotEquiv psi2Semidirect 2).trans e⟩

end PowerQuandles

end Papers.arxiv_2406_01074

end
