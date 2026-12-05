module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2405_11314.OdeMultiIndex

/-!
# Explicit Formulae for ODE Multi-Indices: Product `⋆_2` and Adjoint `D̄`

This module formalizes the foundational Section 3.1–3.2 constructions of Y.
Bruned and Y. Hou, *Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314`,
`Explicit_formulae_coproduct_Main.tex`, lines 2580–2808), setting
up the dual grafting product `⋆_2` and the derivation adjoint `D̄`:

1. **Forest monomial sums, tensor pairing, and product `⋆_2`
   (`\eqref{definition_star_2}`, `\eqref{convention}`, `\eqref{dual_Delta}`)**:
   `forestSum` maps a forest `f : Populated →₀ ℕ` to its multi-index product
   `\sum_\beta f(\beta) \cdot \beta`; `tensorPair` lifts `forestPair` and `pair` to a symmetric
   `R`-bilinear pairing on `MvPolynomial Populated R ⊗[R] MvPolynomial ℕ R`; and `starTwo`
   formalizes `\tilde{\prod}_{i=1}^n z^{\beta_i} \star_2 q = (\prod_{i=1}^n z^{\beta_i}) D^n q`
   with the empty-forest and unit conventions (`starTwoPair`).
2. **Adjoint `D̄` of the derivation `D` (`\label{bar_D}`, `\eqref{definition_adjoint}`)**:
   `odeDerivAdj` is defined division-free over any `CommSemiring R`, satisfies exact duality
   `pair (odeDeriv R p) q = pair p (odeDerivAdj R q)` and its iterated form
   `pair ((odeDeriv R)^[n] p) q = pair p ((odeDerivAdj R)^[n] q)` over any `CommSemiring R`,
   matches the differential-quotient formula
   `\bar{D} z^{\hat{\beta}} = \sum_{k > 0} k \frac{\hat{\beta}(k-1)+1}{\hat{\beta}(k)} z_{k-1}`
   `\partial_{z_k} z^{\hat{\beta}}` over characteristic-zero fields
   (`odeDerivAdj_monomial_eq_sum_pderiv`), preserves `odeNorm`, raises `fertility` by `1` per
   application, and is illustrated on `z_0 z_1^2 z_2` (`odeDerivAdj_exBarD`).

## Main declarations

In `Papers.arxiv_2405_11314.Ode`:

- `forestSum`, `odeNorm_forestSum`, `fertility_forestSum`, `symFactor_forestSum`
- `tensorPair`, `tensorPair_comm`, `starTwo`, `starTwo_zero`, `pair_starTwo_monomial`,
  `starTwoPair`, `starTwoPair_one`, `starTwoPair_populated`
- `odeDerivAdj`, `odeDerivAdj_monomial`, `odeDerivAdj_eq_sum_elementaryShiftAdjoint`,
  `pair_odeDeriv_eq_pair_odeDerivAdj`, `pair_iterate_odeDeriv`,
  `odeDerivAdj_monomial_eq_sum_pderiv`, `odeNorm_of_mem_support_odeDerivAdj`,
  `fertility_of_mem_support_odeDerivAdj`, `odeDerivAdj_exBarD`

## Source correspondence

- `Explicit_formulae_coproduct_Main.tex`:
  - `\eqref{definition_star_2}`, `\eqref{convention}`, `\eqref{dual_Delta}`:
    `Ode.forestSum`, `Ode.tensorPair`, `Ode.starTwo`, `Ode.starTwo_zero`, `Ode.starTwoPair`.
  - `\label{bar_D}` (`\eqref{definition_adjoint}`):
    `Ode.odeDerivAdj`, `Ode.pair_odeDeriv_eq_pair_odeDerivAdj`, `Ode.pair_iterate_odeDeriv`,
    `Ode.odeDerivAdj_monomial_eq_sum_pderiv`, `Ode.odeDerivAdj_exBarD`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_11314.Ode

open scoped TensorProduct

/-! ### 1. Forest Monomial Product, Tensor Pairing, and `⋆_2` -/

section ForestSumAndStarTwo

/-- Monomial exponent sum `\sum_\beta f(\beta) \cdot \beta` obtained by flattening a forest
`f : Populated →₀ ℕ` into an ODE multi-index. -/
noncomputable def forestSum (f : Populated →₀ ℕ) : ℕ →₀ ℕ :=
  f.sum fun β r ↦ r • β.1

/-- Definitional expansion of `forestSum`. -/
theorem forestSum_def (f : Populated →₀ ℕ) :
    forestSum f = f.sum fun β r ↦ r • β.1 := rfl

@[simp, grind =]
theorem forestSum_zero : forestSum 0 = 0 :=
  Finsupp.sum_zero_index

@[simp, grind =]
theorem forestSum_single (β : Populated) (r : ℕ) :
    forestSum (Finsupp.single β r) = r • β.1 :=
  Finsupp.sum_single_index (zero_smul _ _)

@[simp, grind =]
theorem forestSum_add (f g : Populated →₀ ℕ) :
    forestSum (f + g) = forestSum f + forestSum g :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

@[simp, grind =]
theorem forestSum_ofTuple {n : ℕ} (g : Fin n → Populated) :
    forestSum (ofTuple g) = ∑ i : Fin n, (g i).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ofTuple_succ, forestSum_add, forestSum_single, one_smul, ih, Fin.sum_univ_succ]

/-- The norm of `forestSum f` equals `forestNorm f`. -/
@[simp, grind =]
theorem odeNorm_forestSum (f : Populated →₀ ℕ) :
    odeNorm (forestSum f) = forestNorm f := by
  rw [forestSum_def, forestNorm_def, Finsupp.sum, Finsupp.sum, odeNorm_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  generalize f β = r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul, odeNorm_add, ih]
    simp [odeNorm_def, add_mul]

/-- The fertility of `forestSum f` equals `forestLength f`. -/
@[simp, grind =]
theorem fertility_forestSum (f : Populated →₀ ℕ) :
    fertility (forestSum f) = (forestLength f : ℤ) := by
  rw [forestSum_def, forestLength_def, Finsupp.degree_apply, Finsupp.sum,
    fertility_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  generalize f β = r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul, fertility_add, ih, (isPopulated_iff β.1).mp β.2]
    push_cast
    ring

/-- The symmetry factor of `forestSum f` satisfies
`forestSym f = forestExtSym f * symFactor (forestSum f)`. -/
theorem forestSym_eq_forestExtSym_mul_symFactor_forestSum (f : Populated →₀ ℕ) :
    forestSym f = forestExtSym f * symFactor (forestSum f) :=
  forestSym_eq_forestExtSym_mul_symFactor f

/-- Product of symmetry factors across `forestSum f`:
`symFactor (forestSum f) = f.prod fun β r ↦ (symFactor β.1) ^ r`. -/
theorem symFactor_forestSum (f : Populated →₀ ℕ) :
    symFactor (forestSum f) = f.prod fun β r ↦ (symFactor β.1) ^ r := by
  apply Nat.eq_of_mul_eq_mul_left (forestExtSym_pos f)
  rw [← forestSym_eq_forestExtSym_mul_symFactor_forestSum, forestSym_eq_forestExtSym_mul_prod]

/-- Bilinear pairing on `(MvPolynomial Populated R) ⊗[R] (MvPolynomial ℕ R)` induced by
`forestPair` on the left factor and `pair` on the right factor. -/
noncomputable def tensorPair {R : Type*} [CommSemiring R] :
    (MvPolynomial Populated R ⊗[R] MvPolynomial ℕ R) →ₗ[R]
      (MvPolynomial Populated R ⊗[R] MvPolynomial ℕ R) →ₗ[R] R :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun P₁ q₁ ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun P₂ q₂ ↦ forestPair P₁ P₂ * pair q₁ q₂)
      (fun P₂ P₂' q₂ ↦ by simp [map_add, add_mul])
      (fun r P₂ q₂ ↦ by simp [map_smul, mul_assoc])
      (fun P₂ q₂ q₂' ↦ by simp [map_add, mul_add])
      (fun r P₂ q₂ ↦ by simp [map_smul, mul_left_comm]))
    (fun P₁ P₁' q₁ ↦ by
      apply TensorProduct.ext'
      intro P₂ q₂
      simp [map_add, add_mul])
    (fun r P₁ q₁ ↦ by
      apply TensorProduct.ext'
      intro P₂ q₂
      simp [map_smul, mul_assoc])
    (fun P₁ q₁ q₁' ↦ by
      apply TensorProduct.ext'
      intro P₂ q₂
      simp [map_add, mul_add])
    (fun r P₁ q₁ ↦ by
      apply TensorProduct.ext'
      intro P₂ q₂
      simp [map_smul, mul_left_comm])

@[simp, grind =]
theorem tensorPair_tmul {R : Type*} [CommSemiring R]
    (P₁ P₂ : MvPolynomial Populated R) (q₁ q₂ : MvPolynomial ℕ R) :
    tensorPair (P₁ ⊗ₜ[R] q₁) (P₂ ⊗ₜ[R] q₂) = forestPair P₁ P₂ * pair q₁ q₂ := by
  rw [tensorPair, TensorProduct.lift.tmul, LinearMap.mk₂_apply, TensorProduct.lift.tmul,
    LinearMap.mk₂_apply]

/-- Symmetry of `tensorPair`. -/
theorem tensorPair_comm {R : Type*} [CommSemiring R]
    (x y : MvPolynomial Populated R ⊗[R] MvPolynomial ℕ R) :
    tensorPair x y = tensorPair y x := by
  induction x using TensorProduct.inductionOn with
  | tmul P₁ q₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul P₂ q₂ =>
      rw [tensorPair_tmul, tensorPair_tmul, forestPair_comm, pair_comm]
    | add y₁ y₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Forest grafting product `⋆_2` (`\eqref{definition_star_2}`):
`starTwo f q = z^{\mathrm{forestSum}(f)} D^{|f|} q`. -/
noncomputable def starTwo {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ)
    (q : MvPolynomial ℕ R) : MvPolynomial ℕ R :=
  MvPolynomial.monomial (forestSum f) 1 * (odeDeriv R)^[forestLength f] q

/-- Definitional expansion of `starTwo`. -/
theorem starTwo_def {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ)
    (q : MvPolynomial ℕ R) :
    starTwo f q = MvPolynomial.monomial (forestSum f) 1 * (odeDeriv R)^[forestLength f] q := rfl

/-- First empty-multi-index convention (`\eqref{convention}`): `z^0 ⋆_2 q = q`. -/
@[simp, grind =]
theorem starTwo_zero {R : Type*} [CommSemiring R] (q : MvPolynomial ℕ R) :
    starTwo 0 q = q := by
  rw [starTwo_def, forestSum_zero, forestLength_zero, Function.iterate_zero_apply,
    MvPolynomial.monomial_zero', map_one, one_mul]

/-- Pairing of `starTwo f q` against a monomial `z^\beta` factors via cut-shift when
`forestSum f ≤ β` and vanishes otherwise. -/
theorem pair_starTwo_monomial {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ)
    (q : MvPolynomial ℕ R) (β : ℕ →₀ ℕ) :
    pair (starTwo f q) (MvPolynomial.monomial β 1) =
      if forestSum f ≤ β then
        (symFactor (forestSum f) : R) *
          pair ((odeDeriv R)^[forestLength f] q) (MvPolynomial.monomial (β - forestSum f) 1)
      else 0 := by
  rw [starTwo_def, pair_monomial_mul_monomial, one_mul]

/-- The extended `⋆_2` pairing incorporating the second convention of `\eqref{convention}`
(`f ⋆_2 z^0 = f`): evaluates to `forestPair (forestBasis f) (forestBasis (single β 1))` when
`q = 1` (primitive right unit) and to `pair (starTwo f q) (monomial β.1 1)` when `q` is a
populated monomial `monomial βbar 1`. -/
noncomputable def starTwoPair {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ)
    (q : MvPolynomial ℕ R) (β : Populated) : R :=
  pair (starTwo f q) (MvPolynomial.monomial β.1 1) +
    MvPolynomial.constantCoeff q * forestPair (forestBasis f) (forestBasis (Finsupp.single β 1))

/-- Definitional expansion of `starTwoPair`. -/
theorem starTwoPair_def {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ)
    (q : MvPolynomial ℕ R) (β : Populated) :
    starTwoPair f q β =
      pair (starTwo f q) (MvPolynomial.monomial β.1 1) +
        MvPolynomial.constantCoeff q *
          forestPair (forestBasis f) (forestBasis (Finsupp.single β 1)) := rfl

/-- When `q = 1` (the empty multi-index `z^0`), `starTwoPair f 1 β` reduces to the second
convention `\langle f, z^\beta \rangle` for nonempty forests and `0` for `f = 0`. -/
theorem starTwoPair_one {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ) (β : Populated) :
    starTwoPair f 1 β =
      forestPair (forestBasis f : MvPolynomial Populated R) (forestBasis (Finsupp.single β 1)) := by
  have hc1 : MvPolynomial.constantCoeff (1 : MvPolynomial ℕ R) = 1 := map_one _
  rw [starTwoPair_def, hc1, one_mul]
  suffices h : pair (starTwo f (1 : MvPolynomial ℕ R)) (MvPolynomial.monomial β.1 1) = 0 by
    rw [h, zero_add]
  by_cases hf : f = 0
  · subst hf
    rw [starTwo_zero, pair_one_left, MvPolynomial.constantCoeff_monomial, ite_eq_right]
    exact β.2.ne_zero
  · have hlen : 0 < forestLength f := by
      by_contra h0
      have hlen0 : forestLength f = 0 := Nat.eq_zero_of_not_pos h0
      rw [forestLength_def, Finsupp.degree_eq_zero_iff] at hlen0
      exact hf hlen0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
    rw [starTwo_def, hm, Function.iterate_succ_apply,
      Derivation.map_one_eq_zero (odeDeriv R)]
    have hzero : ∀ k : ℕ, (odeDeriv R)^[k] (0 : MvPolynomial ℕ R) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [hzero, mul_zero, map_zero, LinearMap.zero_apply]

/-- When `q = monomial βbar.1 1` is populated, `starTwoPair f q β` equals
`pair (starTwo f (monomial βbar.1 1)) (monomial β.1 1)`. -/
theorem starTwoPair_populated {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ)
    (βbar β : Populated) :
    starTwoPair f (MvPolynomial.monomial βbar.1 (1 : R)) β =
      pair (starTwo f (MvPolynomial.monomial βbar.1 (1 : R)))
        (MvPolynomial.monomial β.1 (1 : R)) := by
  rw [starTwoPair_def, MvPolynomial.constantCoeff_monomial, ite_eq_right βbar.2.ne_zero,
    zero_mul, add_zero]

end ForestSumAndStarTwo

/-! ### 2. Adjoint `D̄` of the Derivation `D` -/

section AdjointDeriv

/-- Division-free adjoint `D̄` of `odeDeriv R` on `MvPolynomial ℕ R`, acting on `monomial β b`
by summing `elementaryShiftAdjoint ((m + 1 : ℕ) : R) m (m + 1)` over all positive coordinates
`m + 1 ∈ β.support`. -/
noncomputable def odeDerivAdj (R : Type*) [CommSemiring R] :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R :=
  Finsupp.lsum R (fun β : ℕ →₀ ℕ ↦
    LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
      (∑ k ∈ β.support.filter (0 < ·),
        MvPolynomial.elementaryShiftAdjoint (k : R) (k - 1) k (MvPolynomial.monomial β 1))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Definitional expansion of `odeDerivAdj`. -/
theorem odeDerivAdj_def (R : Type*) [CommSemiring R] :
    odeDerivAdj R =
      Finsupp.lsum R (fun β : ℕ →₀ ℕ ↦
        LinearMap.smulRight (LinearMap.id : R →ₗ[R] R)
          (∑ k ∈ β.support.filter (0 < ·),
            MvPolynomial.elementaryShiftAdjoint (k : R) (k - 1) k (MvPolynomial.monomial β 1))) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl

/-- Action of `odeDerivAdj R` on a basis monomial `MvPolynomial.monomial β b`. -/
theorem odeDerivAdj_monomial (R : Type*) [CommSemiring R] (β : ℕ →₀ ℕ) (b : R) :
    odeDerivAdj R (MvPolynomial.monomial β b) =
      ∑ k ∈ β.support.filter (0 < ·),
        MvPolynomial.elementaryShiftAdjoint (k : R) (k - 1) k (MvPolynomial.monomial β b) := by
  rw [odeDerivAdj_def, LinearMap.comp_apply]
  change (Finsupp.lsum R _) (Finsupp.single β b) = _
  rw [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbm : MvPolynomial.monomial β b = b • MvPolynomial.monomial β (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hbm, map_smul]

@[simp, grind =]
theorem odeDerivAdj_C (R : Type*) [CommSemiring R] (b : R) :
    odeDerivAdj R (MvPolynomial.C b) = 0 := by
  rw [← MvPolynomial.monomial_zero', odeDerivAdj_monomial]
  simp

@[simp, grind =]
theorem odeDerivAdj_one (R : Type*) [CommSemiring R] :
    odeDerivAdj R (1 : MvPolynomial ℕ R) = 0 := by
  rw [← MvPolynomial.C_1, odeDerivAdj_C]

/-- Explicit finite-sum expansion of `odeDerivAdj R q` whenever every positive variable `k` of
`q` has `k - 1 ∈ s`. -/
theorem odeDerivAdj_eq_sum_elementaryShiftAdjoint {R : Type*} [CommSemiring R]
    {q : MvPolynomial ℕ R} {s : Finset ℕ}
    (hs : ∀ k ∈ q.vars, 0 < k → k - 1 ∈ s) :
    odeDerivAdj R q =
      ∑ m ∈ s, MvPolynomial.elementaryShiftAdjoint ((m + 1 : ℕ) : R) m (m + 1) q := by
  conv_lhs => rw [q.as_sum, map_sum]
  conv_rhs => rw [q.as_sum, Finset.sum_congr rfl (fun m _ ↦ map_sum _ _ _), Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [odeDerivAdj_monomial]
  have hsub : (β.support.filter (0 < ·)).image (· - 1) ⊆ s := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hkβ, hkpos⟩ := Finset.mem_filter.mp hk
    exact hs k (MvPolynomial.support_subset_vars_of_mem_support hβ hkβ) hkpos
  have hbij :
      (∑ k ∈ β.support.filter (0 < ·),
        MvPolynomial.elementaryShiftAdjoint (k : R) (k - 1) k
          (MvPolynomial.monomial β (q.coeff β))) =
      ∑ m ∈ (β.support.filter (0 < ·)).image (· - 1),
        MvPolynomial.elementaryShiftAdjoint ((m + 1 : ℕ) : R) m (m + 1)
          (MvPolynomial.monomial β (q.coeff β)) := by
    classical
    rw [Finset.sum_image (g := fun k ↦ k - 1) (f := fun m ↦
        MvPolynomial.elementaryShiftAdjoint ((m + 1 : ℕ) : R) m (m + 1)
          (MvPolynomial.monomial β (q.coeff β)))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkpos : 0 < k := (Finset.mem_filter.mp hk).2
      have hsucc : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
      rw [hsucc]
    · intro k₁ hk₁ k₂ hk₂ h
      dsimp only at h
      have h1 : 0 < k₁ := (Finset.mem_filter.mp hk₁).2
      have h2 : 0 < k₂ := (Finset.mem_filter.mp hk₂).2
      omega
  rw [hbij]
  refine Finset.sum_subset hsub fun m _ hm ↦ ?_
  have h0 : ¬ 0 < β (m + 1) := by
    intro hpos
    apply hm
    refine Finset.mem_image.mpr ⟨m + 1, Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hpos.ne', Nat.succ_pos m⟩, Nat.add_sub_cancel m 1⟩
  rw [MvPolynomial.elementaryShiftAdjoint_monomial, ite_eq_right h0]

private lemma pair_elementaryShift_eq {R : Type*} [CommSemiring R] (m : ℕ)
    (p q : MvPolynomial ℕ R) :
    pair (MvPolynomial.elementaryShift m (m + 1) p) q =
      pair p (MvPolynomial.elementaryShiftAdjoint ((m + 1 : ℕ) : R) m (m + 1) q) := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂, ← LinearMap.add_apply, ← map_add]
  | monomial α a =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, ih₁, ih₂, map_add, map_add]
    | monomial β b =>
      rw [MvPolynomial.elementaryShift_monomial, MvPolynomial.elementaryShiftAdjoint_monomial]
      by_cases hL : 0 < α m ∧ α - Finsupp.single m 1 + Finsupp.single (m + 1) 1 = β
      · rcases hL with ⟨hαm, hβeq⟩
        have hle_m : Finsupp.single m 1 ≤ α := Finsupp.single_le_iff.mpr hαm
        have hβm1 : 0 < β (m + 1) := by rw [← hβeq]; simp
        have hαeq : α = β - Finsupp.single (m + 1) 1 + Finsupp.single m 1 := by
          rw [← hβeq, add_tsub_cancel_right, tsub_add_cancel_of_le hle_m]
        rw [ite_eq_left hαm, ite_eq_left hβm1, pair_monomial, pair_monomial,
          ite_eq_left hβeq, ite_eq_left hαeq]
        have hsym : symFactor β = (m + 1) * symFactor α := by
          have hsum : β + Finsupp.single m 1 = α + Finsupp.single (m + 1) 1 := by
            rw [← hβeq, add_right_comm, tsub_add_cancel_of_le hle_m]
          have hsf := congrArg symFactor hsum
          rw [symFactor_add_single, symFactor_add_single, Nat.factorial_succ] at hsf
          apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m)
          linarith
        have hcoeff : ((β - Finsupp.single (m + 1) 1 + Finsupp.single m 1 : ℕ →₀ ℕ) m) = α m := by
          rw [← hαeq]
        rw [hcoeff, hβeq, hsym, Nat.cast_mul]
        ring
      · have hR : ¬(0 < β (m + 1) ∧ α = β - Finsupp.single (m + 1) 1 + Finsupp.single m 1) := by
          rintro ⟨hβm1, rfl⟩
          have hle : Finsupp.single (m + 1) 1 ≤ β := Finsupp.single_le_iff.mpr hβm1
          refine hL ⟨by simp, ?_⟩
          rw [add_tsub_cancel_right, tsub_add_cancel_of_le hle]
        have lhs0 : pair (if 0 < α m then
              MvPolynomial.monomial (α - Finsupp.single m 1 + Finsupp.single (m + 1) 1)
                ((α m : R) * a)
            else 0) (MvPolynomial.monomial β b) = 0 := by
          by_cases hαm : 0 < α m
          · have hne : α - Finsupp.single m 1 + Finsupp.single (m + 1) 1 ≠ β :=
              fun h ↦ hL ⟨hαm, h⟩
            rw [ite_eq_left hαm, pair_monomial, ite_eq_right hne]
          · rw [ite_eq_right hαm, map_zero, LinearMap.zero_apply]
        have rhs0 : pair (MvPolynomial.monomial α a)
            (if 0 < β (m + 1) then
              MvPolynomial.monomial (β - Finsupp.single (m + 1) 1 + Finsupp.single m 1)
                ((((β - Finsupp.single (m + 1) 1 + Finsupp.single m 1 : ℕ →₀ ℕ) m : ℕ) : R) *
                  ((m + 1 : ℕ) : R) * b)
            else 0) = 0 := by
          by_cases hβm1 : 0 < β (m + 1)
          · have hne : α ≠ β - Finsupp.single (m + 1) 1 + Finsupp.single m 1 :=
              fun h ↦ hR ⟨hβm1, h⟩
            rw [ite_eq_left hβm1, pair_monomial, ite_eq_right hne]
          · rw [ite_eq_right hβm1, map_zero]
        rw [lhs0, rhs0]

/-- Exact adjointness between `odeDeriv R` and `odeDerivAdj R` with respect to `pair` over any
commutative semiring `R`: `\langle D p, q \rangle = \langle p, \bar{D} q \rangle`. -/
theorem pair_odeDeriv_eq_pair_odeDerivAdj {R : Type*} [CommSemiring R]
    (p q : MvPolynomial ℕ R) :
    pair (odeDeriv R p) q = pair p (odeDerivAdj R q) := by
  let s : Finset ℕ := p.vars ∪ q.vars.image (· - 1)
  have hp : p.vars ⊆ s := Finset.subset_union_left
  have hq : ∀ k ∈ q.vars, 0 < k → k - 1 ∈ s := fun k hk _ ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
  rw [odeDeriv_eq_sum_elementaryShift hp, odeDerivAdj_eq_sum_elementaryShiftAdjoint hq,
    map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ pair_elementaryShift_eq m p q

/-- Iterated adjointness between `(odeDeriv R)^[n]` and `(odeDerivAdj R)^[n]` with respect to
`pair` over any commutative semiring `R`:
`\langle D^n p, q \rangle = \langle p, \bar{D}^n q \rangle`. -/
theorem pair_iterate_odeDeriv {R : Type*} [CommSemiring R] (n : ℕ)
    (p q : MvPolynomial ℕ R) :
    pair ((odeDeriv R)^[n] p) q = pair p ((odeDerivAdj R)^[n] q) := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      pair_odeDeriv_eq_pair_odeDerivAdj, ih]

/-- Explicit differential-quotient formula for `odeDerivAdj 𝕜` on a monic monomial over any
characteristic-zero field `𝕜` (`\label{bar_D}`, `\eqref{definition_adjoint}`):
`\bar{D} z^\beta = \sum_{k > 0} k \frac{\beta(k-1)+1}{\beta(k)} z_{k-1} \partial_{z_k} z^\beta`. -/
theorem odeDerivAdj_monomial_eq_sum_pderiv {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (β : ℕ →₀ ℕ) :
    odeDerivAdj 𝕜 (MvPolynomial.monomial β 1) =
      ∑ k ∈ β.support.filter (0 < ·),
        ((k : 𝕜) * (((β (k - 1) + 1 : ℕ) : 𝕜) / (β k : 𝕜))) •
          (MvPolynomial.X (k - 1) * MvPolynomial.pderiv k (MvPolynomial.monomial β 1)) := by
  rw [odeDerivAdj_monomial]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hkβ, hkpos⟩ := Finset.mem_filter.mp hk
  have hβk : 0 < β k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hkβ)
  have hne : k - 1 ≠ k := by omega
  rw [MvPolynomial.elementaryShiftAdjoint_monomial_eq_div_X_mul_pderiv (k : 𝕜) (k - 1) k hβk 1,
    ite_eq_right hne]
  congr 1
  ring

/-- `odeDeriv R` preserves `odeNorm` on monomial supports. -/
theorem odeNorm_of_mem_support_odeDeriv {R : Type*} [CommSemiring R] {β γ : ℕ →₀ ℕ} {a : R}
    (hγ : γ ∈ (odeDeriv R (MvPolynomial.monomial β a)).support) :
    odeNorm γ = odeNorm β := by
  rw [odeDeriv_monomial_eq_sum_elementaryShift] at hγ
  obtain ⟨k, hk, hγk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  have hkpos : 0 < β k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  rw [MvPolynomial.elementaryShift_monomial, ite_eq_left hkpos] at hγk
  have hEq : γ = β - Finsupp.single k 1 + Finsupp.single (k + 1) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγk)
  have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.mpr hkpos
  have hsplit : odeNorm β = odeNorm (β - Finsupp.single k 1) + 1 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle, odeNorm_add, odeNorm_single]
  rw [hEq, odeNorm_add, odeNorm_single, hsplit]

/-- `(odeDeriv R)^[n]` preserves `odeNorm` on monomial supports. -/
theorem odeNorm_of_mem_support_iterate_odeDeriv {R : Type*} [CommSemiring R] (n : ℕ)
    {β γ : ℕ →₀ ℕ} {a : R}
    (hγ : γ ∈ ((odeDeriv R)^[n] (MvPolynomial.monomial β a)).support) :
    odeNorm γ = odeNorm β := by
  induction n generalizing γ with
  | zero =>
    rw [Function.iterate_zero_apply] at hγ
    have hEq : γ = β := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
    rw [hEq]
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hγ
    set p := (odeDeriv R)^[n] (MvPolynomial.monomial β a)
    have hsum : odeDeriv R p =
        ∑ δ ∈ p.support, odeDeriv R (MvPolynomial.monomial δ (p.coeff δ)) := by
      conv_lhs => rw [p.as_sum, map_sum]
    rw [hsum] at hγ
    obtain ⟨δ, hδ, hγδ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
    rw [odeNorm_of_mem_support_odeDeriv hγδ, ih hδ]

/-- `odeDerivAdj R` preserves `odeNorm` on monomial supports. -/
theorem odeNorm_of_mem_support_odeDerivAdj {R : Type*} [CommSemiring R] {β γ : ℕ →₀ ℕ} {b : R}
    (hγ : γ ∈ (odeDerivAdj R (MvPolynomial.monomial β b)).support) :
    odeNorm γ = odeNorm β := by
  rw [odeDerivAdj_monomial] at hγ
  obtain ⟨k, hk, hγk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  obtain ⟨hkβ, _⟩ := Finset.mem_filter.mp hk
  have hkpos : 0 < β k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hkβ)
  rw [MvPolynomial.elementaryShiftAdjoint_monomial, ite_eq_left hkpos] at hγk
  have hEq : γ = β - Finsupp.single k 1 + Finsupp.single (k - 1) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγk)
  have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.mpr hkpos
  have hsplit : odeNorm β = odeNorm (β - Finsupp.single k 1) + 1 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle, odeNorm_add, odeNorm_single]
  rw [hEq, odeNorm_add, odeNorm_single, hsplit]

/-- `(odeDerivAdj R)^[n]` preserves `odeNorm` on monomial supports. -/
theorem odeNorm_of_mem_support_iterate_odeDerivAdj {R : Type*} [CommSemiring R] (n : ℕ)
    {β γ : ℕ →₀ ℕ} {b : R}
    (hγ : γ ∈ ((odeDerivAdj R)^[n] (MvPolynomial.monomial β b)).support) :
    odeNorm γ = odeNorm β := by
  induction n generalizing γ with
  | zero =>
    rw [Function.iterate_zero_apply] at hγ
    have hEq : γ = β := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
    rw [hEq]
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hγ
    set p := (odeDerivAdj R)^[n] (MvPolynomial.monomial β b)
    have hsum : odeDerivAdj R p =
        ∑ δ ∈ p.support, odeDerivAdj R (MvPolynomial.monomial δ (p.coeff δ)) := by
      conv_lhs => rw [p.as_sum, map_sum]
    rw [hsum] at hγ
    obtain ⟨δ, hδ, hγδ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
    rw [odeNorm_of_mem_support_odeDerivAdj hγδ, ih hδ]

/-- Every monomial appearing in `odeDerivAdj R (monomial β b)` has fertility `fertility β + 1`. -/
theorem fertility_of_mem_support_odeDerivAdj {R : Type*} [CommSemiring R] {β γ : ℕ →₀ ℕ} {b : R}
    (hγ : γ ∈ (odeDerivAdj R (MvPolynomial.monomial β b)).support) :
    fertility γ = fertility β + 1 := by
  rw [odeDerivAdj_monomial] at hγ
  obtain ⟨k, hk, hγk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  obtain ⟨hkβ, hkgt⟩ := Finset.mem_filter.mp hk
  have hkpos : 0 < β k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hkβ)
  rw [MvPolynomial.elementaryShiftAdjoint_monomial, ite_eq_left hkpos] at hγk
  have hEq : γ = β - Finsupp.single k 1 + Finsupp.single (k - 1) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγk)
  have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.mpr hkpos
  have hsplit : fertility β = fertility (β - Finsupp.single k 1) + (1 - (k : ℤ)) := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle, fertility_add, fertility_single]
    simp
  have hksub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hkgt
  rw [hEq, fertility_add, fertility_single, hksub, hsplit]
  push_cast
  ring

/-- Every monomial appearing in `(odeDerivAdj R)^[n] (monomial β b)` has fertility
`fertility β + n`. -/
theorem fertility_of_mem_support_iterate_odeDerivAdj {R : Type*} [CommSemiring R] (n : ℕ)
    {β γ : ℕ →₀ ℕ} {b : R}
    (hγ : γ ∈ ((odeDerivAdj R)^[n] (MvPolynomial.monomial β b)).support) :
    fertility γ = fertility β + (n : ℤ) := by
  induction n generalizing γ with
  | zero =>
    rw [Function.iterate_zero_apply] at hγ
    have hEq : γ = β := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
    simp [hEq]
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hγ
    set p := (odeDerivAdj R)^[n] (MvPolynomial.monomial β b)
    have hsum : odeDerivAdj R p =
        ∑ δ ∈ p.support, odeDerivAdj R (MvPolynomial.monomial δ (p.coeff δ)) := by
      conv_lhs => rw [p.as_sum, map_sum]
    rw [hsum] at hγ
    obtain ⟨δ, hδ, hγδ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
    rw [fertility_of_mem_support_odeDerivAdj hγδ, ih hδ]
    push_cast
    ring

/-- Example computation for `odeDerivAdj` (`z_0 z_1^2 z_2`):
`\bar{D}(z_0 z_1^2 z_2) = 2 z_0^2 z_1 z_2 + 6 z_0 z_1^3`, with both pairings giving `4` and `6`. -/
theorem odeDerivAdj_exBarD {R : Type*} [CommSemiring R] :
    let βhat : ℕ →₀ ℕ := Finsupp.single 0 1 + 2 • Finsupp.single 1 1 + Finsupp.single 2 1
    let βbar₁ : ℕ →₀ ℕ := 2 • Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    let βbar₂ : ℕ →₀ ℕ := Finsupp.single 0 1 + 3 • Finsupp.single 1 1
    odeDerivAdj R (MvPolynomial.monomial βhat 1) =
        MvPolynomial.monomial βbar₁ 2 + MvPolynomial.monomial βbar₂ 6 ∧
      pair (MvPolynomial.monomial βbar₁ (1 : R)) (odeDerivAdj R (MvPolynomial.monomial βhat 1)) =
        4 ∧
      pair (MvPolynomial.monomial βbar₂ (1 : R)) (odeDerivAdj R (MvPolynomial.monomial βhat 1)) =
        6 ∧
      pair (odeDeriv R (MvPolynomial.monomial βbar₁ (1 : R))) (MvPolynomial.monomial βhat 1) =
        4 ∧
      pair (odeDeriv R (MvPolynomial.monomial βbar₂ (1 : R))) (MvPolynomial.monomial βhat 1) =
        6 := by
  intro βhat βbar₁ βbar₂
  have hsupp : βhat.support.filter (0 < ·) = {1, 2} := by
    ext k
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_insert,
      Finset.mem_singleton, βhat]
    constructor
    · rintro ⟨hk, hpos⟩
      by_cases h1 : k = 1
      · exact Or.inl h1
      · by_cases h2 : k = 2
        · exact Or.inr h2
        · exfalso
          apply hk
          simp [Finsupp.smul_single, hpos.ne', h1, h2]
    · rintro (rfl | rfl) <;> simp [Finsupp.smul_single]
  have hbar : odeDerivAdj R (MvPolynomial.monomial βhat 1) =
      MvPolynomial.monomial βbar₁ 2 + MvPolynomial.monomial βbar₂ 6 := by
    rw [odeDerivAdj_monomial, hsupp, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    rw [MvPolynomial.elementaryShiftAdjoint_monomial, MvPolynomial.elementaryShiftAdjoint_monomial]
    have h1pos : 0 < βhat 1 := by simp [βhat, Finsupp.smul_single]
    have h2pos : 0 < βhat 2 := by simp [βhat, Finsupp.smul_single]
    rw [ite_eq_left h1pos, ite_eq_left h2pos]
    have heq₁ : βhat - Finsupp.single 1 1 + Finsupp.single 0 1 = βbar₁ := by
      ext k
      rcases k with _ | _ | _ | k <;> simp [βhat, βbar₁, Finsupp.smul_single]
    have heq₂ : βhat - Finsupp.single 2 1 + Finsupp.single 1 1 = βbar₂ := by
      ext k
      rcases k with _ | _ | _ | k <;> simp [βhat, βbar₂, Finsupp.smul_single]
    have h0 : βbar₁ 0 = 2 := by simp [βbar₁, Finsupp.smul_single]
    have h1 : βbar₂ 1 = 3 := by simp [βbar₂, Finsupp.smul_single]
    simp only [Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl, heq₁, heq₂, h0, h1]
    norm_num
  have hne : βbar₁ ≠ βbar₂ := by
    intro h
    have hc := congrArg (fun γ : ℕ →₀ ℕ ↦ γ 2) h
    simp [βbar₁, βbar₂, Finsupp.smul_single] at hc
  have hp1 : pair (MvPolynomial.monomial βbar₁ (1 : R))
      (odeDerivAdj R (MvPolynomial.monomial βhat 1)) = 4 := by
    rw [hbar, map_add, pair_monomial, pair_monomial, ite_eq_left rfl, ite_eq_right hne, add_zero]
    have hs : symFactor βbar₁ = 2 := by
      simp [βbar₁, symFactor_add, Finsupp.smul_single]
    rw [hs]
    norm_num
  have hp2 : pair (MvPolynomial.monomial βbar₂ (1 : R))
      (odeDerivAdj R (MvPolynomial.monomial βhat 1)) = 6 := by
    rw [hbar, map_add, pair_monomial, pair_monomial, ite_eq_right hne.symm, ite_eq_left rfl,
      zero_add]
    have hs : symFactor βbar₂ = 1 := by
      simp [βbar₂, symFactor_add, Finsupp.smul_single]
    rw [hs]
    norm_num
  refine ⟨hbar, hp1, hp2, ?_, ?_⟩
  · rw [pair_odeDeriv_eq_pair_odeDerivAdj, hp1]
  · rw [pair_odeDeriv_eq_pair_odeDerivAdj, hp2]

end AdjointDeriv

end Papers.arxiv_2405_11314.Ode
