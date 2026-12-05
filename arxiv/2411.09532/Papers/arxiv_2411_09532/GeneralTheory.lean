module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Jean Lerbet, Bouzid Mosbahi,
   "Quasi-Centroids and Quasi-Derivations of low-dimensional Zinbiel algebras",
   arXiv:2411.09532, https://arxiv.org/abs/2411.09532. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09532.Defs

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# General Theory of Quasi-Centroids and Quasi-Derivations of Zinbiel Algebras

Formalization of Sections 2 and 3 of Basdouri, Lerbet, and Mosbahi (`arXiv:2411.09532`),
including sound results, repairs of minor discrepancies, and standard-axiom refutations of
irreparably false general claims under all standing hypotheses.

## Main results

- `symmetrizedAlgebra_comm_assoc`: commutativity and associativity of the symmetrized product
  `p * q + q * p` (`main.tex` L167–168).
- `zinbielDer_lie_bracket`: `Der(Z)` is closed under commutator and forms a Lie algebra
  (`main.tex` Proposition L198).
- `prop_L255_counterexample`, `mem_zinbielDer_tfae`: counterexample to the literal unquantified
  statement and sharp equivalence repair for `main.tex` Proposition L255.
- `lem_L320_leftMul_not_der_disproof`, `lem_L320_rightMul_not_der_disproof`,
  `lem_L320_proof_identities_disproof`: refutations of `main.tex` Lemma L320 and its proof
  identities on a 3D nilpotent complex Zinbiel algebra.
- `prop_L391_centralizer_not_ideal_disproof`, `zinbielCenter_isZinbielIdeal`: refutation of
  `main.tex` Proposition L391 on a 5D nilpotent complex Zinbiel algebra, plus the valid `C(Z)`
  ideal case.
- `lem_L403_counterexample`, `zinbielCenter_eq_inf_centralizer`, `zinbielCenter_directSum_repair`:
  counterexample to `main.tex` Lemma L403 on `Z₂¹ ⊕ Z₂¹`, intersection identity, and sharp
  direct-sum repair `C(Z) = (C(Z) ⊓ U) ⊔ (C(Z) ⊓ V)`.
- `lem_L411_part1_disproof`, `lem_L411_part2_disproof`, `lem_L411_part3a_disproof`,
  `lem_L411_part3b_disproof`, `lem_L411_part4_disproof`, `zinbielCenter_invariant_quasiCentroid`:
  refutations of all four parts of `main.tex` Lemma L411 plus `QΓ(Z)`-invariance of `C(Z)`.
- `zinbielCentralDeriv_le_quasiCentroid_inf_quasiDer`, `prop_L426_part1_disproof`,
  `prop_L426_part2_disproof`, `prop_L426_part3_disproof`: true inclusion `C_d(Z) ≤ QΓ(Z) ⊓
  QDer(Z)` and refutations of all three parts of `main.tex` Proposition L426.

## Source correspondence

- `main.tex` (`arXiv:2411.09532`), Sections 2–3 (L167–445).
-/

public section

namespace Papers.arxiv_2411_09532

attribute [local instance 100] LieRing.ofAssociativeRing

section SectionTwo

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The symmetrized algebra `(Z, p ≺ q + q ≺ p)` is commutative and associative
(`main.tex` L167–168). -/
theorem symmetrizedAlgebra_comm_assoc (Z : ZinbielAlgebra R A)
    (p q r : symmetrizedAlgebra Z) :
    p * q = q * p ∧ (p * q) * r = p * (q * r) :=
  ⟨mul_comm p q, mul_assoc p q r⟩

/-- The commutator `[d₁, d₂]` of two derivations of `Z` is again a derivation of `Z`
(`main.tex` Proposition L198, first step). -/
theorem zinbielDer_bracket_mem (Z : ZinbielAlgebra R A) {d₁ d₂ : Module.End R (algRing Z)}
    (h₁ : d₁ ∈ zinbielDer Z) (h₂ : d₂ ∈ zinbielDer Z) :
    ⁅d₁, d₂⁆ ∈ zinbielDer Z := by
  rw [mem_zinbielDer_iff] at h₁ h₂ ⊢
  intro p q
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp]
  rw [h₂ p q, map_add, h₁ (d₂ p) q, h₁ p (d₂ q)]
  rw [h₁ p q, map_add, h₂ (d₁ p) q, h₂ p (d₁ q)]
  simp only [sub_mul, mul_sub]
  abel

/-- `Der(Z)` is closed under the commutator bracket `[d₁, d₂] = d₁ ∘ d₂ - d₂ ∘ d₁`, which
satisfies antisymmetry and the Jacobi identity (`main.tex` Proposition L198). -/
theorem zinbielDer_lie_bracket (Z : ZinbielAlgebra R A) (d₁ d₂ d₃ : zinbielDer Z) :
    ⁅(d₁ : Module.End R (algRing Z)), (d₂ : Module.End R (algRing Z))⁆ ∈ zinbielDer Z ∧
      (⁅d₁, d₂⁆ : Module.End R (algRing Z)) = d₁.1 * d₂.1 - d₂.1 * d₁.1 ∧
      ⁅d₁, d₂⁆ = -⁅d₂, d₁⁆ ∧
      ⁅d₁, ⁅d₂, d₃⁆⁆ + ⁅d₂, ⁅d₃, d₁⁆⁆ + ⁅d₃, ⁅d₁, d₂⁆⁆ = 0 :=
  ⟨zinbielDer_bracket_mem Z d₁.2 d₂.2, Ring.lie_def d₁.1 d₂.1, (lie_skew d₁ d₂).symm,
    lie_jacobi d₁ d₂ d₃⟩

/-- Counterexample showing the literal unquantified statement of `main.tex` Proposition L255 fails
on `z2One ℂ` (witnessed by `LinearMap.id`), while `z2One ℂ` satisfies all standing hypotheses. -/
theorem prop_L255_counterexample :
    Nontrivial (algRing (z2One ℂ)) ∧
      NonAssocAlgebra.IsNonZeroMul (algRing (z2One ℂ)) ∧
        IsZinbielNilpotent (z2One ℂ) ∧
          ¬ (∀ d : Module.End ℂ (algRing (z2One ℂ)),
            d ∈ zinbielDer (z2One ℂ) ∧
              (∀ p : algRing (z2One ℂ), ⁅d, leftMul (z2One ℂ) p⁆ = leftMul (z2One ℂ) (d p)) ∧
              (∀ p : algRing (z2One ℂ),
                ⁅d, rightMul (z2One ℂ) p⁆ = rightMul (z2One ℂ) (d p))) := by
  refine ⟨(LinearMap.toBilinAlg (z2One ℂ).prec).symm.toEquiv.nontrivial, ?_,
    (isZinbielNilpotent_iff _).mpr ⟨3, by omega, zinbielPower_z2One_three ℂ⟩, ?_⟩
  · refine ⟨structBasis (z2One ℂ) 0, structBasis (z2One ℂ) 0, fun h ↦ ?_⟩
    have h1 : ((structBasis (z2One ℂ) 0 * structBasis (z2One ℂ) 0).val) 1 = (0 : ℂ) := by
      simp [h]
    simp [Fin.sum_univ_two] at h1
  · intro hall
    have hid := (hall LinearMap.id).1
    rw [mem_zinbielDer_iff] at hid
    have h00 := congrArg (fun x : algRing (z2One ℂ) ↦ x.val 1)
      (hid (structBasis (z2One ℂ) 0) (structBasis (z2One ℂ) 0))
    simp [Fin.sum_univ_two] at h00

/-- Sharp TFAE repair of `main.tex` Proposition L255 over any commutative ring `R`: for
`d ∈ End_R(Z)`, `d ∈ Der(Z)` iff `[d, L_p] = L_{d(p)}` for all `p`, iff `[d, R_p] = R_{d(p)}`
for all `p`. -/
theorem mem_zinbielDer_tfae (Z : ZinbielAlgebra R A) (d : Module.End R (algRing Z)) :
    List.TFAE
      [ d ∈ zinbielDer Z,
        ∀ p : algRing Z, ⁅d, leftMul Z p⁆ = leftMul Z (d p),
        ∀ p : algRing Z, ⁅d, rightMul Z p⁆ = rightMul Z (d p) ] := by
  tfae_have 1 ↔ 2 := by
    rw [mem_zinbielDer_iff]
    constructor
    · intro hd p
      refine LinearMap.ext fun q ↦ ?_
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, leftMul_apply]
      rw [hd p q]
      exact add_sub_cancel_right (d p * q) (p * d q)
    · intro hL p q
      have hpq := DFunLike.congr_fun (hL p) q
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
        leftMul_apply] at hpq
      exact sub_eq_iff_eq_add.mp hpq
  tfae_have 1 ↔ 3 := by
    rw [mem_zinbielDer_iff]
    constructor
    · intro hd p
      refine LinearMap.ext fun q ↦ ?_
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, rightMul_apply]
      rw [hd q p]
      exact add_sub_cancel_left (d q * p) (q * d p)
    · intro hR p q
      have hqp := DFunLike.congr_fun (hR q) p
      simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
        rightMul_apply] at hqp
      rw [add_comm]
      exact sub_eq_iff_eq_add.mp hqp
  tfae_finish

private noncomputable def z3SevenStruct (i j k : Fin 3) : ℂ :=
  if i = 0 ∧ j = 0 ∧ k = 1 then 1
  else if i = 0 ∧ j = 1 ∧ k = 2 then (1 / 2 : ℂ)
  else if i = 1 ∧ j = 0 ∧ k = 2 then 1
  else 0

private theorem isZinbielOp_z3SevenStruct : IsZinbielOp (structBil z3SevenStruct) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases p <;>
    simp [z3SevenStruct]; norm_num

private noncomputable def z3SevenC : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  structZinbiel z3SevenStruct isZinbielOp_z3SevenStruct

private theorem z3SevenC_prec_apply (x y : Fin 3 → ℂ) :
    z3SevenC.prec x y = structBil z3SevenStruct x y := by
  rw [z3SevenC, structZinbiel_prec]

private theorem z3SevenC_nontrivial : Nontrivial (algRing z3SevenC) :=
  (LinearMap.toBilinAlg z3SevenC.prec).symm.toEquiv.nontrivial

private theorem z3SevenC_isNonZeroMul : NonAssocAlgebra.IsNonZeroMul (algRing z3SevenC) := by
  refine ⟨structBasis z3SevenC 0, structBasis z3SevenC 0, fun h ↦ ?_⟩
  have h1 : ((structBasis z3SevenC 0 * structBasis z3SevenC 0).val) 1 = (0 : ℂ) := by
    simp [h]
  simp [z3SevenC_prec_apply, z3SevenStruct, Fin.sum_univ_three] at h1

private theorem z3SevenC_isZinbielNilpotent : IsZinbielNilpotent z3SevenC := by
  rw [isZinbielNilpotent_iff]
  refine ⟨4, by omega, ?_⟩
  rw [zinbielPower_succ_of_pos z3SevenC (by omega : 1 ≤ 3),
    zinbielPower_succ_of_pos z3SevenC (by omega : 1 ≤ 2),
    zinbielPower_succ_of_pos z3SevenC (by omega : 1 ≤ 1), zinbielPower_one]
  rw [eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro a _ w hw
  have hw0 : w.val 0 = 0 ∧ w.val 1 = 0 := by
    refine Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0 ∧ u.val 1 = 0)
      ?_ ⟨rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hw
    rintro _ ⟨x, _, y, hy, rfl⟩
    have hy0 : y.val 0 = 0 := by
      refine Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0) ?_ rfl
        (fun u v _ _ hu hv ↦ by simp [hu, hv])
        (fun r u _ hu ↦ by simp [hu]) hy
      rintro _ ⟨u, _, v, _, rfl⟩
      simp [z3SevenC_prec_apply, z3SevenStruct]
    constructor <;>
      simp [z3SevenC_prec_apply, z3SevenStruct, Fin.sum_univ_three, hy0]
  rw [Submodule.mem_bot]
  ext k
  fin_cases k <;>
    simp [z3SevenC_prec_apply, z3SevenStruct, Fin.sum_univ_three, hw0.1, hw0.2]

/-- Disproof of `main.tex` Lemma L320 (`L_p ∈ Der(Z)`): even on a nontrivial, non-zero-mul,
nilpotent 3D complex Zinbiel algebra, `L_p` fails to be a derivation in general. -/
theorem lem_L320_leftMul_not_der_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ p : algRing Z, leftMul Z p ∈ zinbielDer Z) := by
  intro h
  have hd := h z3SevenC z3SevenC_nontrivial z3SevenC_isNonZeroMul z3SevenC_isZinbielNilpotent
    (structBasis z3SevenC 0)
  rw [mem_zinbielDer_iff] at hd
  have h2 := congrArg (fun x : algRing z3SevenC ↦ x.val 2)
    (hd (structBasis z3SevenC 0) (structBasis z3SevenC 0))
  simp [z3SevenC_prec_apply, z3SevenStruct, Fin.sum_univ_three] at h2

/-- Disproof of `main.tex` Lemma L320 (`R_p ∈ Der(Z)`): even on a nontrivial, non-zero-mul,
nilpotent 3D complex Zinbiel algebra, `R_p` fails to be a derivation in general. -/
theorem lem_L320_rightMul_not_der_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ p : algRing Z, rightMul Z p ∈ zinbielDer Z) := by
  intro h
  have hd := h z3SevenC z3SevenC_nontrivial z3SevenC_isNonZeroMul z3SevenC_isZinbielNilpotent
    (structBasis z3SevenC 0)
  rw [mem_zinbielDer_iff] at hd
  have h2 := congrArg (fun x : algRing z3SevenC ↦ x.val 2)
    (hd (structBasis z3SevenC 0) (structBasis z3SevenC 0))
  simp [z3SevenC_prec_apply, z3SevenStruct, Fin.sum_univ_three] at h2

/-- Disproof of both multiplicative identities in the proof of `main.tex` Lemma L320
(`L_{p*q} = L_p L_q` and `R_{p*q} = R_q R_p`) on a nontrivial, non-zero-mul, nilpotent 3D
complex Zinbiel algebra. -/
theorem lem_L320_proof_identities_disproof :
    (¬ ∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ p q : algRing Z, leftMul Z (p * q) = leftMul Z p * leftMul Z q) ∧
    (¬ ∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ p q : algRing Z, rightMul Z (p * q) = rightMul Z q * rightMul Z p) := by
  constructor
  · intro h
    have h00 := DFunLike.congr_fun
      (h z3SevenC z3SevenC_nontrivial z3SevenC_isNonZeroMul z3SevenC_isZinbielNilpotent
        (structBasis z3SevenC 0) (structBasis z3SevenC 0))
      (structBasis z3SevenC 0)
    have h2 := congrArg (fun x : algRing z3SevenC ↦ x.val 2) h00
    simp [_root_.mul_apply_eq_comp, z3SevenC_prec_apply, z3SevenStruct, Fin.sum_univ_three] at h2
  · intro h
    have h00 := DFunLike.congr_fun
      (h z3SevenC z3SevenC_nontrivial z3SevenC_isNonZeroMul z3SevenC_isZinbielNilpotent
        (structBasis z3SevenC 0) (structBasis z3SevenC 0))
      (structBasis z3SevenC 0)
    have h2 := congrArg (fun x : algRing z3SevenC ↦ x.val 2) h00
    simp [_root_.mul_apply_eq_comp, z3SevenC_prec_apply, z3SevenStruct, Fin.sum_univ_three] at h2

end SectionTwo

section IdealIncl

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Canonical `R`-linear inclusion of the restricted Zinbiel algebra on an ideal `I` back into
`algRing Z`. -/
def idealIncl (Z : ZinbielAlgebra R A) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) : algRing (idealZinbiel Z hI) →ₗ[R] algRing Z :=
  I.subtype.comp (LinearMap.ofBilinAlg (idealZinbiel Z hI).prec).toLinearMap

theorem idealIncl_def (Z : ZinbielAlgebra R A) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) :
    idealIncl Z hI = I.subtype.comp (LinearMap.ofBilinAlg (idealZinbiel Z hI).prec).toLinearMap :=
  (rfl)

@[simp]
theorem idealIncl_apply (Z : ZinbielAlgebra R A) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) (x : algRing (idealZinbiel Z hI)) :
    idealIncl Z hI x = x.val.1 := (rfl)

theorem idealIncl_mul (Z : ZinbielAlgebra R A) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) (x y : algRing (idealZinbiel Z hI)) :
    idealIncl Z hI (x * y) = idealIncl Z hI x * idealIncl Z hI y :=
  idealZinbiel_mul_val Z hI x y

theorem idealIncl_injective (Z : ZinbielAlgebra R A) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) : Function.Injective (idealIncl Z hI) := by
  intro x y hxy
  exact LinearMap.BilinAlg.ext (Subtype.ext hxy)

theorem idealIncl_mem (Z : ZinbielAlgebra R A) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) (x : algRing (idealZinbiel Z hI)) :
    idealIncl Z hI x ∈ I := x.val.2

end IdealIncl

section SectionThree

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private noncomputable def cent5Struct (i j k : Fin 5) : ℂ :=
  if i = 1 ∧ j = 2 ∧ k = 3 then 1
  else if i = 2 ∧ j = 1 ∧ k = 3 then -1
  else if i = 0 ∧ j = 3 ∧ k = 4 then 1
  else 0

private theorem isZinbielOp_cent5Struct : IsZinbielOp (structBil cent5Struct) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  have hL : ∀ t : Fin 5, cent5Struct i j t * cent5Struct t k p = 0 := by
    intro t
    fin_cases t <;> simp [cent5Struct]
  have hR : ∀ t : Fin 5, cent5Struct i t p * (cent5Struct j k t + cent5Struct k j t) = 0 := by
    intro t
    fin_cases t
    · simp [cent5Struct]
    · simp [cent5Struct]
    · simp [cent5Struct]
    · fin_cases j <;> fin_cases k <;> simp [cent5Struct]
    · simp [cent5Struct]
  simp only [hL, hR, Finset.sum_const_zero]

private noncomputable def cent5C : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  structZinbiel cent5Struct isZinbielOp_cent5Struct

private theorem cent5C_prec_apply (x y : Fin 5 → ℂ) :
    cent5C.prec x y = structBil cent5Struct x y := by
  rw [cent5C, structZinbiel_prec]

private theorem cent5C_nontrivial : Nontrivial (algRing cent5C) :=
  (LinearMap.toBilinAlg cent5C.prec).symm.toEquiv.nontrivial

private theorem cent5C_isNonZeroMul : NonAssocAlgebra.IsNonZeroMul (algRing cent5C) := by
  refine ⟨structBasis cent5C 1, structBasis cent5C 2, fun h ↦ ?_⟩
  have h1 : ((structBasis cent5C 1 * structBasis cent5C 2).val) 3 = (0 : ℂ) := by
    simp [h]
  simp [cent5C_prec_apply, cent5Struct, Fin.sum_univ_succ] at h1

private theorem cent5C_isZinbielNilpotent : IsZinbielNilpotent cent5C := by
  rw [isZinbielNilpotent_iff]
  refine ⟨4, by omega, ?_⟩
  rw [zinbielPower_succ_of_pos cent5C (by omega : 1 ≤ 3),
    zinbielPower_succ_of_pos cent5C (by omega : 1 ≤ 2),
    zinbielPower_succ_of_pos cent5C (by omega : 1 ≤ 1), zinbielPower_one]
  rw [eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro a _ w hw
  have hw0 : w.val 0 = 0 ∧ w.val 1 = 0 ∧ w.val 2 = 0 ∧ w.val 3 = 0 := by
    refine Submodule.span_induction
      (p := fun u _ ↦ u.val 0 = 0 ∧ u.val 1 = 0 ∧ u.val 2 = 0 ∧ u.val 3 = 0)
      ?_ ⟨rfl, rfl, rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
        by simp [hu.2.2.1, hv.2.2.1], by simp [hu.2.2.2, hv.2.2.2]⟩)
      (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2.1],
        by simp [hu.2.2.2]⟩) hw
    rintro _ ⟨x, _, y, hy, rfl⟩
    have hy0 : y.val 0 = 0 ∧ y.val 1 = 0 ∧ y.val 2 = 0 := by
      refine Submodule.span_induction
        (p := fun u _ ↦ u.val 0 = 0 ∧ u.val 1 = 0 ∧ u.val 2 = 0)
        ?_ ⟨rfl, rfl, rfl⟩
        (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
          by simp [hu.2.2, hv.2.2]⟩)
        (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2]⟩) hy
      rintro _ ⟨u, _, v, _, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [cent5C_prec_apply, cent5Struct]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [cent5C_prec_apply, cent5Struct, Fin.sum_univ_succ, hy0.2.1, hy0.2.2]
  rw [Submodule.mem_bot]
  ext k
  fin_cases k <;>
    simp [cent5C_prec_apply, cent5Struct, Fin.sum_univ_succ, hw0.2.1, hw0.2.2.1, hw0.2.2.2]

/-- Disproof of `main.tex` Proposition L391 (and Remark L354): even on a nontrivial, non-zero-mul,
nilpotent 5D complex Zinbiel algebra, the centralizer `C_Z(I)` of a nonzero two-sided ideal `I`
need not be an ideal of `Z`. -/
theorem prop_L391_centralizer_not_ideal_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 5 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ I : Submodule ℂ (algRing Z), I ≠ ⊥ → IsZinbielIdeal Z I →
        IsZinbielIdeal Z (zinbielCentralizer Z (I : Set (algRing Z)))) := by
  intro hall
  let e0 := structBasis cent5C 0
  let e1 := structBasis cent5C 1
  let e2 := structBasis cent5C 2
  let e4 := structBasis cent5C 4
  let I : Submodule ℂ (algRing cent5C) := Submodule.span ℂ {e0, e4}
  have hI_coords : ∀ x ∈ I, x.val 1 = 0 ∧ x.val 2 = 0 ∧ x.val 3 = 0 := by
    intro x hx
    refine Submodule.span_induction
      (p := fun u _ ↦ u.val 1 = 0 ∧ u.val 2 = 0 ∧ u.val 3 = 0)
      ?_ ⟨rfl, rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
        by simp [hu.2.2, hv.2.2]⟩)
      (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2]⟩) hx
    intro u hu
    rcases hu with rfl | rfl <;> simp [e0, e4]
  have hI_e4 : ∀ z : algRing cent5C,
      z.val 0 = 0 → z.val 1 = 0 → z.val 2 = 0 → z.val 3 = 0 → z ∈ I := by
    intro z h0 h1 h2 h3
    have hz : z = z.val 4 • e4 := by
      ext k
      fin_cases k <;> simp [e4, h0, h1, h2, h3]
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hI_ideal : IsZinbielIdeal cent5C I := by
    refine ⟨fun a x hx ↦ hI_e4 (a * x) ?_ ?_ ?_ ?_, fun x hx a ↦ hI_e4 (x * a) ?_ ?_ ?_ ?_⟩
    all_goals
      have hxc := hI_coords x hx
      simp [cent5C_prec_apply, cent5Struct, Fin.sum_univ_succ, hxc.1, hxc.2.1]
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have he0I : e0 ∈ I := Submodule.subset_span (Set.mem_insert _ _)
    rw [hbot, Submodule.mem_bot] at he0I
    have h0 := congrArg (fun x : algRing cent5C ↦ x.val 0) he0I
    simp [e0] at h0
  have he1_mem : e1 ∈ zinbielCentralizer cent5C (I : Set (algRing cent5C)) := by
    rw [mem_zinbielCentralizer_iff]
    intro w hw
    have hwc := hI_coords w hw
    constructor <;> ext k <;> fin_cases k <;>
      simp [e1, cent5C_prec_apply, cent5Struct, Fin.sum_univ_succ, hwc.1, hwc.2.1, hwc.2.2]
  have hC_ideal := hall cent5C cent5C_nontrivial cent5C_isNonZeroMul cent5C_isZinbielNilpotent
    I hI_ne hI_ideal
  have he12 := hC_ideal.2 e1 he1_mem e2
  rw [mem_zinbielCentralizer_iff] at he12
  have he0I : e0 ∈ I := Submodule.subset_span (Set.mem_insert _ _)
  have hbad := (he12 e0 he0I).2
  have h4 := congrArg (fun x : algRing cent5C ↦ x.val 4) hbad
  simp [e0, e1, e2, cent5C_prec_apply, cent5Struct, Fin.sum_univ_succ] at h4

/-- Sound special case of `main.tex` Proposition L391: the annihilator (center) `C(Z)` is always
a two-sided ideal of `Z`. -/
theorem zinbielCenter_isZinbielIdeal (Z : ZinbielAlgebra R A) :
    IsZinbielIdeal Z (zinbielCenter Z) := by
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · rw [NonAssocAlgebra.mem_annihilator_iff] at hx
    rw [(hx a).2]
    exact Submodule.zero_mem _
  · rw [NonAssocAlgebra.mem_annihilator_iff] at hx
    rw [(hx a).1]
    exact Submodule.zero_mem _

private noncomputable def z2OneSumStruct (i j k : Fin 4) : ℂ :=
  if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 2 ∧ k = 3) then 1 else 0

private theorem isZinbielOp_z2OneSumStruct : IsZinbielOp (structBil z2OneSumStruct) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  have hL : ∀ t : Fin 4, z2OneSumStruct i j t * z2OneSumStruct t k p = 0 := by
    intro t
    fin_cases t <;> simp [z2OneSumStruct]
  have hR : ∀ t : Fin 4,
      z2OneSumStruct i t p * (z2OneSumStruct j k t + z2OneSumStruct k j t) = 0 := by
    intro t
    fin_cases t <;> simp [z2OneSumStruct]
  simp only [hL, hR, Finset.sum_const_zero]

private noncomputable def z2OneSumC : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  structZinbiel z2OneSumStruct isZinbielOp_z2OneSumStruct

private theorem z2OneSumC_prec_apply (x y : Fin 4 → ℂ) :
    z2OneSumC.prec x y = structBil z2OneSumStruct x y := by
  rw [z2OneSumC, structZinbiel_prec]

private theorem z2OneSumC_nontrivial : Nontrivial (algRing z2OneSumC) :=
  (LinearMap.toBilinAlg z2OneSumC.prec).symm.toEquiv.nontrivial

private theorem z2OneSumC_isNonZeroMul : NonAssocAlgebra.IsNonZeroMul (algRing z2OneSumC) := by
  refine ⟨structBasis z2OneSumC 0, structBasis z2OneSumC 0, fun h ↦ ?_⟩
  have h1 : ((structBasis z2OneSumC 0 * structBasis z2OneSumC 0).val) 1 = (0 : ℂ) := by
    simp [h]
  simp [z2OneSumC_prec_apply, z2OneSumStruct, Fin.sum_univ_four] at h1

private theorem z2OneSumC_isZinbielNilpotent : IsZinbielNilpotent z2OneSumC := by
  rw [isZinbielNilpotent_iff]
  refine ⟨3, by omega, ?_⟩
  rw [zinbielPower_succ_of_pos z2OneSumC (by omega : 1 ≤ 2),
    zinbielPower_succ_of_pos z2OneSumC (by omega : 1 ≤ 1), zinbielPower_one]
  rw [eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro a _ w hw
  have hw0 : w.val 0 = 0 ∧ w.val 2 = 0 := by
    refine Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0 ∧ u.val 2 = 0) ?_ ⟨rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hw
    rintro _ ⟨u, _, v, _, rfl⟩
    constructor <;> simp [z2OneSumC_prec_apply, z2OneSumStruct]
  rw [Submodule.mem_bot]
  ext k
  fin_cases k <;>
    simp [z2OneSumC_prec_apply, z2OneSumStruct, Fin.sum_univ_four, hw0.1, hw0.2]

/-- Counterexample to the literal statement of `main.tex` Lemma L403 on `z2One ℂ ⊕ z2One ℂ`:
for complementary nonzero ideals `U` and `V`, `C_Z(U)` and `C_Z(V)` are not disjoint and
`C(Z) ≠ C_Z(U) ⊔ C_Z(V)`. -/
theorem lem_L403_counterexample :
    ∃ Z : ZinbielAlgebra ℂ (Fin 4 → ℂ),
      Nontrivial (algRing Z) ∧
      NonAssocAlgebra.IsNonZeroMul (algRing Z) ∧
      IsZinbielNilpotent Z ∧
      ∃ U V : Submodule ℂ (algRing Z),
        IsZinbielIdeal Z U ∧ IsZinbielIdeal Z V ∧ U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V ∧
        ¬ Disjoint (zinbielCentralizer Z (U : Set (algRing Z)))
          (zinbielCentralizer Z (V : Set (algRing Z))) ∧
        zinbielCenter Z ≠ zinbielCentralizer Z (U : Set (algRing Z)) ⊔
          zinbielCentralizer Z (V : Set (algRing Z)) := by
  let e0 := structBasis z2OneSumC 0
  let e1 := structBasis z2OneSumC 1
  let e2 := structBasis z2OneSumC 2
  let e3 := structBasis z2OneSumC 3
  let U : Submodule ℂ (algRing z2OneSumC) := Submodule.span ℂ {e0, e1}
  let V : Submodule ℂ (algRing z2OneSumC) := Submodule.span ℂ {e2, e3}
  have hU_coords : ∀ x ∈ U, x.val 2 = 0 ∧ x.val 3 = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun u _ ↦ u.val 2 = 0 ∧ u.val 3 = 0)
      ?_ ⟨rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hx
    intro u hu
    rcases hu with rfl | rfl <;> simp [e0, e1]
  have hV_coords : ∀ x ∈ V, x.val 0 = 0 ∧ x.val 1 = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0 ∧ u.val 1 = 0)
      ?_ ⟨rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hx
    intro u hu
    rcases hu with rfl | rfl <;> simp [e2, e3]
  have hU_mem : ∀ z : algRing z2OneSumC, z.val 2 = 0 → z.val 3 = 0 → z ∈ U := by
    intro z h2 h3
    have hz : z = z.val 0 • e0 + z.val 1 • e1 := by
      ext k; fin_cases k <;> simp [e0, e1, h2, h3]
    rw [hz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hV_mem : ∀ z : algRing z2OneSumC, z.val 0 = 0 → z.val 1 = 0 → z ∈ V := by
    intro z h0 h1
    have hz : z = z.val 2 • e2 + z.val 3 • e3 := by
      ext k; fin_cases k <;> simp [e2, e3, h0, h1]
    rw [hz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hU_ideal : IsZinbielIdeal z2OneSumC U := by
    refine ⟨fun a x hx ↦ hU_mem (a * x) ?_ ?_, fun x hx a ↦ hU_mem (x * a) ?_ ?_⟩
    all_goals
      have hxc := hU_coords x hx
      simp [z2OneSumC_prec_apply, z2OneSumStruct, Fin.sum_univ_four, hxc.1]
  have hV_ideal : IsZinbielIdeal z2OneSumC V := by
    refine ⟨fun a x hx ↦ hV_mem (a * x) ?_ ?_, fun x hx a ↦ hV_mem (x * a) ?_ ?_⟩
    all_goals
      have hxc := hV_coords x hx
      simp [z2OneSumC_prec_apply, z2OneSumStruct, Fin.sum_univ_four, hxc.1]
  have hU_ne : U ≠ ⊥ := by
    intro hbot
    have he0U : e0 ∈ U := Submodule.subset_span (Set.mem_insert _ _)
    rw [hbot, Submodule.mem_bot] at he0U
    have h0 := congrArg (fun x : algRing z2OneSumC ↦ x.val 0) he0U
    simp [e0] at h0
  have hV_ne : V ≠ ⊥ := by
    intro hbot
    have he2V : e2 ∈ V := Submodule.subset_span (Set.mem_insert _ _)
    rw [hbot, Submodule.mem_bot] at he2V
    have h2 := congrArg (fun x : algRing z2OneSumC ↦ x.val 2) he2V
    simp [e2] at h2
  have hcomp : IsCompl U V := by
    rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr fun x hxU hxV ↦ ?_, codisjoint_iff.mpr ?_⟩
    · have hUc := hU_coords x hxU
      have hVc := hV_coords x hxV
      ext k; fin_cases k <;> simp [hUc.1, hUc.2, hVc.1, hVc.2]
    · rw [eq_top_iff]
      intro x _
      have hx : x = (x.val 0 • e0 + x.val 1 • e1) + (x.val 2 • e2 + x.val 3 • e3) := by
        ext k; fin_cases k <;> simp [e0, e1, e2, e3]
      rw [hx]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hU_mem _ (by simp [e0, e1])
        (by simp [e0, e1]))) (Submodule.mem_sup_right (hV_mem _ (by simp [e2, e3])
        (by simp [e2, e3])))
  refine ⟨z2OneSumC, z2OneSumC_nontrivial, z2OneSumC_isNonZeroMul, z2OneSumC_isZinbielNilpotent,
    U, V, hU_ideal, hV_ideal, hU_ne, hV_ne, hcomp, ?_, ?_⟩
  · intro hdisj
    have he1_U : e1 ∈ zinbielCentralizer z2OneSumC (U : Set (algRing z2OneSumC)) := by
      rw [mem_zinbielCentralizer_iff]
      intro w _
      constructor <;> ext k <;> fin_cases k <;>
        simp [e1, z2OneSumC_prec_apply, z2OneSumStruct, Fin.sum_univ_four]
    have he1_V : e1 ∈ zinbielCentralizer z2OneSumC (V : Set (algRing z2OneSumC)) := by
      rw [mem_zinbielCentralizer_iff]
      intro w _
      constructor <;> ext k <;> fin_cases k <;>
        simp [e1, z2OneSumC_prec_apply, z2OneSumStruct, Fin.sum_univ_four]
    have he1_0 := Submodule.disjoint_def.mp hdisj e1 he1_U he1_V
    have h1 := congrArg (fun x : algRing z2OneSumC ↦ x.val 1) he1_0
    simp [e1] at h1
  · intro heq
    have he0_V : e0 ∈ zinbielCentralizer z2OneSumC (V : Set (algRing z2OneSumC)) := by
      rw [mem_zinbielCentralizer_iff]
      intro w hw
      have hwc := hV_coords w hw
      constructor <;> ext k <;> fin_cases k <;>
        simp [e0, z2OneSumC_prec_apply, z2OneSumStruct, Fin.sum_univ_four, hwc.1]
    have he0_sup : e0 ∈ zinbielCentralizer z2OneSumC (U : Set (algRing z2OneSumC)) ⊔
        zinbielCentralizer z2OneSumC (V : Set (algRing z2OneSumC)) :=
      Submodule.mem_sup_right he0_V
    rw [← heq, NonAssocAlgebra.mem_annihilator_iff] at he0_sup
    have h1 := congrArg (fun x : algRing z2OneSumC ↦ x.val 1) (he0_sup e0).1
    simp [e0, z2OneSumC_prec_apply, z2OneSumStruct, Fin.sum_univ_four] at h1

/-- Whenever `U ⊔ V = ⊤`, `C(Z) = C_Z(U) ⊓ C_Z(V)` (`main.tex` Lemma L403, intersection form). -/
theorem zinbielCenter_eq_inf_centralizer (Z : ZinbielAlgebra R A)
    {U V : Submodule R (algRing Z)} (hUV : U ⊔ V = ⊤) :
    zinbielCenter Z =
      zinbielCentralizer Z (U : Set (algRing Z)) ⊓
        zinbielCentralizer Z (V : Set (algRing Z)) := by
  ext p
  simp only [NonAssocAlgebra.mem_annihilator_iff, Submodule.mem_inf, mem_zinbielCentralizer_iff,
    SetLike.mem_coe]
  constructor
  · intro hp
    exact ⟨fun u _ ↦ hp u, fun v _ ↦ hp v⟩
  · rintro ⟨hpU, hpV⟩ w
    have hw : w ∈ U ⊔ V := hUV.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    obtain ⟨hu1, hu2⟩ := hpU u hu
    obtain ⟨hv1, hv2⟩ := hpV v hv
    exact ⟨by rw [mul_add, hu1, hv1, add_zero], by rw [add_mul, hu2, hv2, add_zero]⟩

/-- Sharp direct-sum repair of `main.tex` Lemma L403: if `Z = U ⊕ V` is a direct sum of two
ideals, then `C(Z) = (C(Z) ⊓ U) ⊕ (C(Z) ⊓ V)`, and `C(Z) ⊓ U` (resp. `C(Z) ⊓ V`) is the
canonical image of `C(U)` (resp. `C(V)`). -/
theorem zinbielCenter_directSum_repair (Z : ZinbielAlgebra R A)
    {U V : Submodule R (algRing Z)} (hU : IsZinbielIdeal Z U) (hV : IsZinbielIdeal Z V)
    (hcomp : IsCompl U V) :
    Disjoint (zinbielCenter Z ⊓ U) (zinbielCenter Z ⊓ V) ∧
      zinbielCenter Z = (zinbielCenter Z ⊓ U) ⊔ (zinbielCenter Z ⊓ V) ∧
      zinbielCenter Z ⊓ U = (zinbielCenter (idealZinbiel Z hU)).map (idealIncl Z hU) ∧
      zinbielCenter Z ⊓ V = (zinbielCenter (idealZinbiel Z hV)).map (idealIncl Z hV) := by
  have hUV : Disjoint U V := hcomp.disjoint
  have hVU : Disjoint V U := hUV.symm
  have htop : U ⊔ V = ⊤ := hcomp.codisjoint.eq_top
  have h_half : ∀ (X Y : Submodule R (algRing Z)), IsZinbielIdeal Z X → IsZinbielIdeal Z Y →
      Disjoint X Y → X ⊔ Y = ⊤ → ∀ (p : algRing Z), p ∈ zinbielCenter Z →
        ∀ x ∈ X, ∀ y ∈ Y, p = x + y → x ∈ zinbielCenter Z := by
    intro X Y hX hY hXY hXYtop p hp x hx y hy hp_eq
    rw [NonAssocAlgebra.mem_annihilator_iff] at hp ⊢
    intro w
    have hw : w ∈ X ⊔ Y := hXYtop.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hw with ⟨wx, hwx, wy, hwy, rfl⟩
    have hxy_zero : x * wy = 0 :=
      (Submodule.disjoint_def.mp hXY) (x * wy) (hX.2 x hx wy) (hY.1 x wy hwy)
    have hyx_zero : wy * x = 0 :=
      (Submodule.disjoint_def.mp hXY) (wy * x) (hX.1 wy x hx) (hY.2 wy hwy x)
    have hywx_zero : y * wx = 0 :=
      (Submodule.disjoint_def.mp hXY) (y * wx) (hX.1 y wx hwx) (hY.2 y hy wx)
    have hwx_y_zero : wx * y = 0 :=
      (Submodule.disjoint_def.mp hXY) (wx * y) (hX.2 wx hwx y) (hY.1 wx y hy)
    have hpx := hp wx
    rw [hp_eq, add_mul, mul_add] at hpx
    rw [hywx_zero, add_zero] at hpx
    rw [hwx_y_zero, add_zero] at hpx
    exact ⟨by rw [mul_add, hpx.1, hxy_zero, add_zero],
      by rw [add_mul, hpx.2, hyx_zero, add_zero]⟩
  have h_center_ideal : ∀ (X Y : Submodule R (algRing Z)) (hX : IsZinbielIdeal Z X)
      (hY : IsZinbielIdeal Z Y), Disjoint X Y → X ⊔ Y = ⊤ →
      zinbielCenter Z ⊓ X = (zinbielCenter (idealZinbiel Z hX)).map (idealIncl Z hX) := by
    intro X Y hX hY hXY hXYtop
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_map, NonAssocAlgebra.mem_annihilator_iff]
    constructor
    · rintro ⟨hxC, hxX⟩
      let x' : algRing (idealZinbiel Z hX) :=
        LinearMap.toBilinAlg (idealZinbiel Z hX).prec ⟨x, hxX⟩
      refine ⟨x', fun y ↦ ?_, rfl⟩
      have hxy := hxC (idealIncl Z hX y)
      refine ⟨idealIncl_injective Z hX ?_, idealIncl_injective Z hX ?_⟩
      · simpa [idealIncl_mul, LinearMap.toBilinAlg_val, x'] using hxy.1
      · simpa [idealIncl_mul, LinearMap.toBilinAlg_val, x'] using hxy.2
    · rintro ⟨x', hx', rfl⟩
      refine ⟨fun w ↦ ?_, idealIncl_mem Z hX x'⟩
      have hw : w ∈ X ⊔ Y := hXYtop.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
      let u' : algRing (idealZinbiel Z hX) :=
        LinearMap.toBilinAlg (idealZinbiel Z hX).prec ⟨u, hu⟩
      have hx'u := hx' u'
      have hxu : idealIncl Z hX x' * u = 0 := by
        have h1 := congrArg (idealIncl Z hX) hx'u.1
        simpa [idealIncl_mul, LinearMap.toBilinAlg_val, u'] using h1
      have hux : u * idealIncl Z hX x' = 0 := by
        have h2 := congrArg (idealIncl Z hX) hx'u.2
        simpa [idealIncl_mul, LinearMap.toBilinAlg_val, u'] using h2
      have hxv : idealIncl Z hX x' * v = 0 :=
        (Submodule.disjoint_def.mp hXY) (idealIncl Z hX x' * v)
          (hX.2 _ (idealIncl_mem Z hX x') v) (hY.1 _ v hv)
      have hvx : v * idealIncl Z hX x' = 0 :=
        (Submodule.disjoint_def.mp hXY) (v * idealIncl Z hX x')
          (hX.1 v _ (idealIncl_mem Z hX x')) (hY.2 v hv _)
      exact ⟨by rw [mul_add, hxu, hxv, add_zero], by rw [add_mul, hux, hvx, add_zero]⟩
  refine ⟨(hUV.mono inf_le_right inf_le_right), le_antisymm ?_ (sup_le inf_le_left inf_le_left),
    h_center_ideal U V hU hV hUV htop,
    h_center_ideal V U hV hU hVU ((sup_comm (a := V) (b := U)).trans htop)⟩
  intro p hp
  have hp_uv : p ∈ U ⊔ V := htop.symm ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hp_uv with ⟨u, hu, v, hv, hp_eq⟩
  have huC : u ∈ zinbielCenter Z := h_half U V hU hV hUV htop p hp u hu v hv hp_eq.symm
  have hvC : v ∈ zinbielCenter Z :=
    h_half V U hV hU hVU ((sup_comm (a := V) (b := U)).trans htop) p hp v hv u hu
      (by rw [add_comm, hp_eq])
  rw [← hp_eq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨huC, hu⟩)
    (Submodule.mem_sup_right ⟨hvC, hv⟩)

private noncomputable def z3ThreeStruct (i j k : Fin 3) : ℂ :=
  if (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 1 ∧ k = 2) then 1 else 0

private theorem isZinbielOp_z3ThreeStruct : IsZinbielOp (structBil z3ThreeStruct) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  have hL : ∀ t : Fin 3, z3ThreeStruct i j t * z3ThreeStruct t k p = 0 := by
    intro t
    fin_cases t <;> simp [z3ThreeStruct]
  have hR : ∀ t : Fin 3,
      z3ThreeStruct i t p * (z3ThreeStruct j k t + z3ThreeStruct k j t) = 0 := by
    intro t
    fin_cases t <;> simp [z3ThreeStruct]
  simp only [hL, hR, Finset.sum_const_zero]

private noncomputable def z3ThreeC : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  structZinbiel z3ThreeStruct isZinbielOp_z3ThreeStruct

private theorem z3ThreeC_prec_apply (x y : Fin 3 → ℂ) :
    z3ThreeC.prec x y = structBil z3ThreeStruct x y := by
  rw [z3ThreeC, structZinbiel_prec]

private theorem z3ThreeC_nontrivial : Nontrivial (algRing z3ThreeC) :=
  (LinearMap.toBilinAlg z3ThreeC.prec).symm.toEquiv.nontrivial

private theorem z3ThreeC_isNonZeroMul : NonAssocAlgebra.IsNonZeroMul (algRing z3ThreeC) := by
  refine ⟨structBasis z3ThreeC 0, structBasis z3ThreeC 0, fun h ↦ ?_⟩
  have h1 : ((structBasis z3ThreeC 0 * structBasis z3ThreeC 0).val) 2 = (0 : ℂ) := by
    simp [h]
  simp [z3ThreeC_prec_apply, z3ThreeStruct, Fin.sum_univ_three] at h1

private theorem z3ThreeC_isZinbielNilpotent : IsZinbielNilpotent z3ThreeC := by
  rw [isZinbielNilpotent_iff]
  refine ⟨3, by omega, ?_⟩
  rw [zinbielPower_succ_of_pos z3ThreeC (by omega : 1 ≤ 2),
    zinbielPower_succ_of_pos z3ThreeC (by omega : 1 ≤ 1), zinbielPower_one]
  rw [eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro a _ w hw
  have hw0 : w.val 0 = 0 ∧ w.val 1 = 0 := by
    refine Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0 ∧ u.val 1 = 0) ?_ ⟨rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hw
    rintro _ ⟨u, _, v, _, rfl⟩
    constructor <;> simp [z3ThreeC_prec_apply, z3ThreeStruct]
  rw [Submodule.mem_bot]
  ext k
  fin_cases k <;>
    simp [z3ThreeC_prec_apply, z3ThreeStruct, Fin.sum_univ_three, hw0.1, hw0.2]

private noncomputable def z3ThreeDiag0 : Module.End ℂ (algRing z3ThreeC) :=
  (endMatrixEquiv z3ThreeC).symm (Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]])

private noncomputable def z3ThreeSwap : Module.End ℂ (algRing z3ThreeC) :=
  (endMatrixEquiv z3ThreeC).symm (Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]])

private noncomputable def z3ThreeSkew : Module.End ℂ (algRing z3ThreeC) :=
  (endMatrixEquiv z3ThreeC).symm (Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]])

private theorem z3ThreeDiag0_mem_QGamma : z3ThreeDiag0 ∈ zinbielQuasiCentroid z3ThreeC := by
  rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
    PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
  intro x y
  ext k
  fin_cases k <;>
    simp [z3ThreeDiag0, endMatrixEquiv_symm_apply, z3ThreeC_prec_apply, z3ThreeStruct,
      Fin.sum_univ_three]

private theorem z3ThreeSwap_mem_QGamma : z3ThreeSwap ∈ zinbielQuasiCentroid z3ThreeC := by
  rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
    PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
  intro x y
  ext k
  fin_cases k <;>
    simp [z3ThreeSwap, endMatrixEquiv_symm_apply, z3ThreeC_prec_apply, z3ThreeStruct,
      Fin.sum_univ_three]
  ring

private theorem z3ThreeSkew_mem_QDer : z3ThreeSkew ∈ zinbielQuasiDer z3ThreeC := by
  rw [mem_zinbielQuasiDer_iff, isQuasiDeriv_iff]
  refine ⟨0, fun p q ↦ ?_⟩
  ext k
  fin_cases k <;>
    simp [z3ThreeSkew, endMatrixEquiv_symm_apply, z3ThreeC_prec_apply, z3ThreeStruct,
      Fin.sum_univ_three]

/-- Disproof of `main.tex` Lemma L411(1): `QΓ(Z) · QDer(Z) ⊆ QDer(Z)` fails even on a nontrivial,
non-zero-mul, nilpotent 3D complex Zinbiel algebra. -/
theorem lem_L411_part1_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ φ ∈ zinbielQuasiCentroid Z, ∀ d ∈ zinbielQuasiDer Z,
        φ * d ∈ zinbielQuasiDer Z) := by
  intro hall
  have hmem := hall z3ThreeC z3ThreeC_nontrivial z3ThreeC_isNonZeroMul z3ThreeC_isZinbielNilpotent
    z3ThreeDiag0 z3ThreeDiag0_mem_QGamma LinearMap.id (id_mem_zinbielQuasiDer z3ThreeC)
  rw [mem_zinbielQuasiDer_iff, isQuasiDeriv_iff] at hmem
  rcases hmem with ⟨d', hd'⟩
  have h00 := hd' (structBasis z3ThreeC 0) (structBasis z3ThreeC 0)
  have h11 := hd' (structBasis z3ThreeC 1) (structBasis z3ThreeC 1)
  have heq : structBasis z3ThreeC 0 * structBasis z3ThreeC 0 =
      structBasis z3ThreeC 1 * structBasis z3ThreeC 1 := by
    ext k; fin_cases k <;> simp [z3ThreeC_prec_apply, z3ThreeStruct, Fin.sum_univ_three]
  rw [← heq] at h11
  have h2 := congrArg (fun x : algRing z3ThreeC ↦ x.val 2) (h00.trans h11.symm)
  simp [z3ThreeDiag0, endMatrixEquiv_symm_apply, z3ThreeC_prec_apply, z3ThreeStruct,
    Fin.sum_univ_three] at h2

/-- Disproof of `main.tex` Lemma L411(2): `[QΓ(Z), QDer(Z)] ⊆ QDer(Z)` fails even on a
nontrivial, non-zero-mul, nilpotent 3D complex Zinbiel algebra. -/
theorem lem_L411_part2_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ φ ∈ zinbielQuasiCentroid Z, ∀ d ∈ zinbielQuasiDer Z,
        ⁅φ, d⁆ ∈ zinbielQuasiDer Z) := by
  intro hall
  have hmem := hall z3ThreeC z3ThreeC_nontrivial z3ThreeC_isNonZeroMul z3ThreeC_isZinbielNilpotent
    z3ThreeDiag0 z3ThreeDiag0_mem_QGamma z3ThreeSkew z3ThreeSkew_mem_QDer
  rw [mem_zinbielQuasiDer_iff, isQuasiDeriv_iff] at hmem
  rcases hmem with ⟨d', hd'⟩
  have h01 := hd' (structBasis z3ThreeC 0) (structBasis z3ThreeC 1)
  have hmul0 : structBasis z3ThreeC 0 * structBasis z3ThreeC 1 = 0 := by
    ext k; fin_cases k <;> simp [z3ThreeC_prec_apply, z3ThreeStruct, Fin.sum_univ_three]
  rw [hmul0, d'.map_zero] at h01
  have h2 := congrArg (fun x : algRing z3ThreeC ↦ x.val 2) h01
  simp [Ring.lie_def, _root_.mul_apply_eq_comp, z3ThreeDiag0, z3ThreeSkew,
    endMatrixEquiv_symm_apply, z3ThreeC_prec_apply, z3ThreeStruct, Fin.sum_univ_three] at h2

/-- Disproof of `main.tex` Lemma L411(3) (first claim): `[QΓ(Z), QΓ(Z)](Z) ⊆ C(Z)` fails even on
a nontrivial, non-zero-mul, nilpotent 3D complex Zinbiel algebra. -/
theorem lem_L411_part3a_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ φ₁ ∈ zinbielQuasiCentroid Z, ∀ φ₂ ∈ zinbielQuasiCentroid Z,
        ∀ x : algRing Z, ⁅φ₁, φ₂⁆ x ∈ zinbielCenter Z) := by
  intro hall
  have hmem := hall z3ThreeC z3ThreeC_nontrivial z3ThreeC_isNonZeroMul z3ThreeC_isZinbielNilpotent
    z3ThreeDiag0 z3ThreeDiag0_mem_QGamma z3ThreeSwap z3ThreeSwap_mem_QGamma (structBasis z3ThreeC 1)
  rw [NonAssocAlgebra.mem_annihilator_iff] at hmem
  have h2 := congrArg (fun x : algRing z3ThreeC ↦ x.val 2) (hmem (structBasis z3ThreeC 0)).1
  simp [Ring.lie_def, _root_.mul_apply_eq_comp, z3ThreeDiag0, z3ThreeSwap,
    endMatrixEquiv_symm_apply, z3ThreeC_prec_apply, z3ThreeStruct, Fin.sum_univ_three] at h2

private theorem z2One_standing :
    Nontrivial (algRing (z2One ℂ)) ∧
      NonAssocAlgebra.IsNonZeroMul (algRing (z2One ℂ)) ∧
      IsZinbielNilpotent (z2One ℂ) := by
  refine ⟨(LinearMap.toBilinAlg (z2One ℂ).prec).symm.toEquiv.nontrivial, ?_,
    (isZinbielNilpotent_iff _).mpr ⟨3, by omega, zinbielPower_z2One_three ℂ⟩⟩
  refine ⟨structBasis (z2One ℂ) 0, structBasis (z2One ℂ) 0, fun h ↦ ?_⟩
  have h1 : ((structBasis (z2One ℂ) 0 * structBasis (z2One ℂ) 0).val) 1 = (0 : ℂ) := by
    simp [h]
  simp [Fin.sum_univ_two] at h1

/-- Disproof of `main.tex` Lemma L411(3) (second claim): `[QΓ(Z), QΓ(Z)](Z^1) = 0` fails already
on the 2D nilpotent complex Zinbiel algebra `z2One ℂ`. -/
theorem lem_L411_part3b_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 2 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ φ₁ ∈ zinbielQuasiCentroid Z, ∀ φ₂ ∈ zinbielQuasiCentroid Z,
        ∀ x ∈ zinbielPower Z 1, ⁅φ₁, φ₂⁆ x = 0) := by
  intro hall
  let φ₁ : Module.End ℂ (algRing (z2One ℂ)) :=
    (endMatrixEquiv (z2One ℂ)).symm (Matrix.of ![![1, 0], ![0, 0]])
  let φ₂ : Module.End ℂ (algRing (z2One ℂ)) :=
    (endMatrixEquiv (z2One ℂ)).symm (Matrix.of ![![0, 0], ![1, 0]])
  have hφ₁ : φ₁ ∈ zinbielQuasiCentroid (z2One ℂ) := by
    rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
      PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
    intro x y
    ext k; fin_cases k <;> simp [φ₁, endMatrixEquiv_symm_apply, Fin.sum_univ_two]
  have hφ₂ : φ₂ ∈ zinbielQuasiCentroid (z2One ℂ) := by
    rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
      PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
    intro x y
    ext k; fin_cases k <;> simp [φ₂, endMatrixEquiv_symm_apply, Fin.sum_univ_two]
  have hx1 : structBasis (z2One ℂ) 0 ∈ zinbielPower (z2One ℂ) 1 := by
    rw [zinbielPower_one]
    exact Submodule.mem_top
  obtain ⟨hnt, hnz, hnil⟩ := z2One_standing
  have hz := hall (z2One ℂ) hnt hnz hnil φ₁ hφ₁ φ₂ hφ₂ (structBasis (z2One ℂ) 0) hx1
  have h1 := congrArg (fun x : algRing (z2One ℂ) ↦ x.val 1) hz
  simp [Ring.lie_def, _root_.mul_apply_eq_comp, φ₁, φ₂, endMatrixEquiv_symm_apply,
    Fin.sum_univ_two] at h1

/-- Disproof of `main.tex` Lemma L411(4): `C_Z(I)` need not be invariant under `QΓ(Z)` even when
`I` is a nonzero two-sided ideal of a nontrivial, non-zero-mul, nilpotent 3D complex Zinbiel
algebra. -/
theorem lem_L411_part4_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ I : Submodule ℂ (algRing Z), I ≠ ⊥ → IsZinbielIdeal Z I →
        ∀ φ ∈ zinbielQuasiCentroid Z,
          ∀ x ∈ zinbielCentralizer Z (I : Set (algRing Z)),
            φ x ∈ zinbielCentralizer Z (I : Set (algRing Z))) := by
  intro hall
  let e0 := structBasis z3ThreeC 0
  let e1 := structBasis z3ThreeC 1
  let e2 := structBasis z3ThreeC 2
  let I : Submodule ℂ (algRing z3ThreeC) := Submodule.span ℂ {e1, e2}
  have hI_coords : ∀ x ∈ I, x.val 0 = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0) ?_ rfl
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun r u _ hu ↦ by simp [hu]) hx
    intro u hu
    rcases hu with rfl | rfl <;> simp [e1, e2]
  have hI_e2 : ∀ z : algRing z3ThreeC, z.val 0 = 0 → z.val 1 = 0 → z ∈ I := by
    intro z h0 h1
    have hz : z = z.val 2 • e2 := by
      ext k; fin_cases k <;> simp [e2, h0, h1]
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hI_ideal : IsZinbielIdeal z3ThreeC I := by
    refine ⟨fun a x hx ↦ hI_e2 (a * x) ?_ ?_, fun x hx a ↦ hI_e2 (x * a) ?_ ?_⟩
    all_goals
      simp [z3ThreeC_prec_apply, z3ThreeStruct]
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have he1I : e1 ∈ I := Submodule.subset_span (Set.mem_insert _ _)
    rw [hbot, Submodule.mem_bot] at he1I
    have h1 := congrArg (fun x : algRing z3ThreeC ↦ x.val 1) he1I
    simp [e1] at h1
  have he0_cent : e0 ∈ zinbielCentralizer z3ThreeC (I : Set (algRing z3ThreeC)) := by
    rw [mem_zinbielCentralizer_iff]
    intro w hw
    have hw0 := hI_coords w hw
    constructor <;> ext k <;> fin_cases k <;>
      simp [e0, z3ThreeC_prec_apply, z3ThreeStruct, Fin.sum_univ_three, hw0]
  have hphi := hall z3ThreeC z3ThreeC_nontrivial z3ThreeC_isNonZeroMul z3ThreeC_isZinbielNilpotent
    I hI_ne hI_ideal z3ThreeSwap z3ThreeSwap_mem_QGamma e0 he0_cent
  rw [mem_zinbielCentralizer_iff] at hphi
  have he1I : e1 ∈ I := Submodule.subset_span (Set.mem_insert _ _)
  have h2 := congrArg (fun x : algRing z3ThreeC ↦ x.val 2) (hphi e1 he1I).1
  simp [e0, e1, z3ThreeSwap, endMatrixEquiv_symm_apply, z3ThreeC_prec_apply, z3ThreeStruct,
    Fin.sum_univ_three] at h2

/-- Sound special case of `main.tex` Lemma L411(4): the annihilator (center) `C(Z)` is always
invariant under `QΓ(Z)`. -/
theorem zinbielCenter_invariant_quasiCentroid (Z : ZinbielAlgebra R A)
    {φ : Module.End R (algRing Z)} (hφ : φ ∈ zinbielQuasiCentroid Z)
    {p : algRing Z} (hp : p ∈ zinbielCenter Z) :
    φ p ∈ zinbielCenter Z := by
  rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
    PaperLib.NonAssocRing.isQuasiCentroidMap_iff] at hφ
  rw [NonAssocAlgebra.mem_annihilator_iff] at hp ⊢
  intro q
  exact ⟨by rw [hφ p q, (hp (φ q)).1], by rw [← hφ q p, (hp (φ q)).2]⟩

/-- True inclusion half of `main.tex` Proposition L426(1): `C_d(Z) ≤ QΓ(Z) ⊓ QDer(Z)`. -/
theorem zinbielCentralDeriv_le_quasiCentroid_inf_quasiDer (Z : ZinbielAlgebra R A) :
    zinbielCentralDeriv Z ≤ zinbielQuasiCentroid Z ⊓ (zinbielQuasiDer Z).toSubmodule := by
  intro φ hφ
  rw [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff] at hφ
  refine ⟨?_, ?_⟩
  · change φ ∈ zinbielQuasiCentroid Z
    rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
      PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
    intro p q
    rw [(hφ p q).1, (hφ p q).2]
  · change φ ∈ zinbielQuasiDer Z
    rw [mem_zinbielQuasiDer_iff, isQuasiDeriv_iff]
    refine ⟨0, fun p q ↦ ?_⟩
    simp only [(hφ p q).1, (hφ p q).2, add_zero, LinearMap.zero_apply]

/-- Disproof of `main.tex` Proposition L426(1): `C_d(Z) = QΓ(Z) ∩ QDer(Z)` fails even on `z2One ℂ`
(since `id ∈ QΓ(Z) ∩ QDer(Z)` while `id ∉ C_d(Z)`). -/
theorem prop_L426_part1_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 2 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      zinbielCentralDeriv Z = zinbielQuasiCentroid Z ⊓ (zinbielQuasiDer Z).toSubmodule) := by
  intro hall
  obtain ⟨hnt, hnz, hnil⟩ := z2One_standing
  have heq := hall (z2One ℂ) hnt hnz hnil
  have hid_mem : (LinearMap.id : Module.End ℂ (algRing (z2One ℂ))) ∈
      zinbielQuasiCentroid (z2One ℂ) ⊓ (zinbielQuasiDer (z2One ℂ)).toSubmodule :=
    ⟨PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff.mpr
        PaperLib.NonAssocRing.isQuasiCentroidMap_id,
      id_mem_zinbielQuasiDer (z2One ℂ)⟩
  rw [← heq, mem_zinbielCentralDeriv_iff, isCentralDeriv_iff] at hid_mem
  have h1 := congrArg (fun x : algRing (z2One ℂ) ↦ x.val 1)
    (hid_mem (structBasis (z2One ℂ) 0) (structBasis (z2One ℂ) 0)).1
  simp [Fin.sum_univ_two] at h1

/-- Disproof of `main.tex` Proposition L426(2): for `d ∈ QDer(Z)` and `φ ∈ QΓ(Z)`, `d * φ ∈ QΓ(Z)`
is not equivalent to `φ * d ∈ C_d(Z)`, even on `z2One ℂ` (take `d = φ = id`). -/
theorem prop_L426_part2_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 2 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ d ∈ zinbielQuasiDer Z, ∀ φ ∈ zinbielQuasiCentroid Z,
        (d * φ ∈ zinbielQuasiCentroid Z ↔ φ * d ∈ zinbielCentralDeriv Z)) := by
  intro hall
  obtain ⟨hnt, hnz, hnil⟩ := z2One_standing
  have hiff := hall (z2One ℂ) hnt hnz hnil
    LinearMap.id (id_mem_zinbielQuasiDer (z2One ℂ))
    LinearMap.id
      (PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff.mpr
        PaperLib.NonAssocRing.isQuasiCentroidMap_id)
  have hid_id : (LinearMap.id * LinearMap.id : Module.End ℂ (algRing (z2One ℂ))) = LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  have hid_mem : (LinearMap.id * LinearMap.id : Module.End ℂ (algRing (z2One ℂ))) ∈
      zinbielQuasiCentroid (z2One ℂ) := by
    rw [hid_id]
    exact PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff.mpr
      PaperLib.NonAssocRing.isQuasiCentroidMap_id
  have hcd := hiff.mp hid_mem
  rw [hid_id, mem_zinbielCentralDeriv_iff, isCentralDeriv_iff] at hcd
  have h1 := congrArg (fun x : algRing (z2One ℂ) ↦ x.val 1)
    (hcd (structBasis (z2One ℂ) 0) (structBasis (z2One ℂ) 0)).1
  simp [Fin.sum_univ_two] at h1

/-- Disproof of `main.tex` Proposition L426(3): for `d ∈ QDer(Z)` and `φ ∈ QΓ(Z)`,
`d * φ ∈ QDer(Z)` is not equivalent to `[d, φ] ∈ C_d(Z)`, even on a nontrivial, non-zero-mul,
nilpotent 3D complex Zinbiel algebra. -/
theorem prop_L426_part3_disproof :
    ¬ (∀ Z : ZinbielAlgebra ℂ (Fin 3 → ℂ),
      Nontrivial (algRing Z) →
      NonAssocAlgebra.IsNonZeroMul (algRing Z) →
      IsZinbielNilpotent Z →
      ∀ d ∈ zinbielQuasiDer Z, ∀ φ ∈ zinbielQuasiCentroid Z,
        (d * φ ∈ zinbielQuasiDer Z ↔ ⁅d, φ⁆ ∈ zinbielCentralDeriv Z)) := by
  intro hall
  have hiff := hall z3ThreeC z3ThreeC_nontrivial z3ThreeC_isNonZeroMul z3ThreeC_isZinbielNilpotent
    LinearMap.id (id_mem_zinbielQuasiDer z3ThreeC) z3ThreeSwap z3ThreeSwap_mem_QGamma
  have hcomm_mem : ⁅(LinearMap.id : Module.End ℂ (algRing z3ThreeC)), z3ThreeSwap⁆ ∈
      zinbielCentralDeriv z3ThreeC := by
    have h0 : ⁅(LinearMap.id : Module.End ℂ (algRing z3ThreeC)), z3ThreeSwap⁆ = 0 := by
      ext x
      simp [Ring.lie_def, _root_.mul_apply_eq_comp]
    rw [h0]
    exact Submodule.zero_mem _
  have hid_mul : (LinearMap.id * z3ThreeSwap : Module.End ℂ (algRing z3ThreeC)) = z3ThreeSwap :=
    LinearMap.ext fun _ ↦ rfl
  have hqder := hiff.mpr hcomm_mem
  rw [hid_mul, mem_zinbielQuasiDer_iff, isQuasiDeriv_iff] at hqder
  rcases hqder with ⟨d', hd'⟩
  have h01 := hd' (structBasis z3ThreeC 0) (structBasis z3ThreeC 1)
  have hmul0 : structBasis z3ThreeC 0 * structBasis z3ThreeC 1 = 0 := by
    ext k; fin_cases k <;> simp [z3ThreeC_prec_apply, z3ThreeStruct, Fin.sum_univ_three]
  rw [hmul0, d'.map_zero] at h01
  have h2 := congrArg (fun x : algRing z3ThreeC ↦ x.val 2) h01
  simp [z3ThreeSwap, endMatrixEquiv_symm_apply, z3ThreeC_prec_apply, z3ThreeStruct,
    Fin.sum_univ_three] at h2

end SectionThree

end Papers.arxiv_2411_09532
