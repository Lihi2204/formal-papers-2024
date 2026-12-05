module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonas Schulze, Jens Saak,
"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences", arXiv:2406.13477 (v1), https://arxiv.org/abs/2406.13477.
Original paper copyright (c) 2024 Jonas Schulze, Jens Saak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.CommutingSplitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# Splitting Schemes, Algorithm 1, and Permutation Invariance (`arXiv:2406.13477v1`, §2)

Formalization of Section 2 of Jonas Schulze and Jens Saak,
*"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences"* (`arXiv:2406.13477v1`):

1. **Section 2 Intro**: consistency characterization `(∀ b x, A x = b → M x = N x + b) ↔ M - N = A`,
   fixed-point equivalence, stationary `Matrix I I ℂ` convergence via `spectralRadius < 1`, and
   equivalence of the nonstationary first and second normal forms.
2. **Section 2.1**: commuting splitting condition, error recursion, Proposition 2.1 (residual
   recursion), Corollaries 2.2–2.3, and Algorithm 1 (`cssAlgInc`, `cssAlgRes`) equivalence with
   the nonstationary normal-form iteration and partial-sum reconstruction.
3. **Section 2.2**: fully commuting splitting schemes and Proposition 2.4 (permutation invariance
   without inverting `A`, plus multi-step error product formula).

## Main declarations

- `Papers.arxiv_2406_13477.stationary_consistent_iff`,
  `Papers.arxiv_2406_13477.forall_consistent_iff_sub_eq`,
  `Papers.arxiv_2406_13477.forall_splittingStep_fixed_iff_sub_eq`,
  `Papers.arxiv_2406_13477.nonstationary_normalForm_iff`,
  `Papers.arxiv_2406_13477.nonstationaryIter_first_normalForm`,
  `Papers.arxiv_2406_13477.nonstationaryIter_second_normalForm`,
  `Papers.arxiv_2406_13477.stationary_splitting_tendsto_of_spectralRadius_lt_one`,
  `Papers.arxiv_2406_13477.stationary_splitting_tendsto_iff_spectralRadius_lt_one`
- `Papers.arxiv_2406_13477.nonstationaryIter_error_succ`,
  `Papers.arxiv_2406_13477.prop_2_1_residual_recursion`,
  `Papers.arxiv_2406_13477.cor_2_2_residual_from_increment`,
  `Papers.arxiv_2406_13477.cor_2_3_increment_from_increment`,
  `Papers.arxiv_2406_13477.cor_2_3_increment_from_increment_succ`,
  `Papers.arxiv_2406_13477.cssAlgInc`, `Papers.arxiv_2406_13477.cssAlgRes`,
  `Papers.arxiv_2406_13477.cssAlgInc_eq_nonstationary`,
  `Papers.arxiv_2406_13477.cssAlgRes_eq_nonstationary`,
  `Papers.arxiv_2406_13477.cssAlgRes_eq_cssAlgInc`
- `Papers.arxiv_2406_13477.prop_2_4_permutation_invariance`,
  `Papers.arxiv_2406_13477.prop_2_4_error_product`

## Source correspondence

- `content.tex`:
  - Section 2 (`\label{sec:splitting schemes}`, lines 99–143): consistency & fixed points,
    stationary `spectralRadius < 1`, normal forms `\label{eq:normalform}`–`\label{eq:normalform:2}`.
  - Section 2.1 (lines 144–275): `\label{eq:commute}`,
    Proposition 2.1, Corollary 2.2, Corollary 2.3, Algorithm 1.
  - Section 2.2 (lines 276–312): `\label{eq:fully commuting}`, Proposition 2.4.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

namespace LinearMap

abbrev IsOperatorSplitting {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (A M N : V →ₗ[R] V) : Prop :=
  PaperLib.Module.End.IsOperatorSplitting A M N

abbrev IsCommutingSplitting {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (A M N : V →ₗ[R] V) : Prop :=
  PaperLib.Module.End.IsCommutingSplitting A M N

abbrev IsFullyCommutingSplitting {R V ι : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (A : V →ₗ[R] V) (M N : ι → (V →ₗ[R] V)) : Prop :=
  PaperLib.Module.End.IsFullyCommutingSplitting A M N

end LinearMap

namespace Papers.arxiv_2406_13477

open Module.End PaperLib.Module.End

/-! ### Section 2 Intro: Consistency, Stationary Spectral Convergence, and Normal Forms -/

section Section2Intro

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- For a unit `M` and `A = M - N`, fixed points of `M x_next = N x + b` and of `splittingStep`
coincide with solutions of `A x = b`. -/
theorem stationary_consistent_iff {A M N : Module.End R V} (h : A.IsOperatorSplitting M N)
    (b x : V) : (M x = N x + b ↔ A x = b) ∧ (splittingStep M N h.isUnit b x = x ↔ A x = b) := by
  refine ⟨?_, splittingStep_eq_self_iff h b x⟩
  rw [← eq_splittingStep_iff M N h.isUnit b x x, eq_comm, splittingStep_eq_self_iff h b x]

/-- Consistency of `M x = N x + b` for `A x = b` is equivalent to `M - N = A`. -/
theorem forall_consistent_iff_sub_eq (A M N : Module.End R V) :
    (∀ b x : V, A x = b → M x = N x + b) ↔ M - N = A := by
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ ?_, fun h b x hAx ↦ ?_⟩
  · have hx := h (A x) x rfl
    change M x - N x = A x
    exact sub_eq_of_eq_add' hx
  · rw [← hAx, ← h, LinearMap.sub_apply]; abel

/-- For any unit `M`, consistency of `splittingStep M N hM` for `A x = b` is equivalent to
`M - N = A`. -/
theorem forall_splittingStep_fixed_iff_sub_eq (A M N : Module.End R V) (hM : IsUnit M) :
    (∀ b x : V, A x = b → splittingStep M N hM b x = x) ↔ M - N = A := by
  rw [← forall_consistent_iff_sub_eq A M N]
  refine ⟨fun h b x hx ↦ ?_, fun h b x hx ↦ ?_⟩
  · exact (eq_splittingStep_iff M N hM b x x).mp (h b x hx).symm
  · exact ((eq_splittingStep_iff M N hM b x x).mpr (h b x hx)).symm

/-- Equivalence of the first normal form `\eqref{eq:normalform:1}` and the second normal form
`\eqref{eq:normalform:2}` for an operator splitting sequence `(M k, N k)` of `A`. -/
theorem nonstationary_normalForm_iff {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hsplit : ∀ k, A.IsOperatorSplitting (M k) (N k)) (b xCurr xNext : V) (k : ℕ) :
    M k xNext = N k xCurr + b ↔
      xNext = xCurr - (↑(hsplit k).isUnit.unit⁻¹ : Module.End R V) (A xCurr - b) := by
  rw [← eq_splittingStep_iff (M k) (N k) (hsplit k).isUnit b xCurr xNext,
    splittingStep_eq_sub_inv_apply (hsplit k)]

/-- The nonstationary sequence satisfies the first normal form `\eqref{eq:normalform:1}`. -/
theorem nonstationaryIter_first_normalForm (M N : ℕ → Module.End R V) (hM : ∀ k, IsUnit (M k))
    (b x₀ : V) (k : ℕ) :
    M k (nonstationaryIter M N hM b x₀ (k + 1)) =
      N k (nonstationaryIter M N hM b x₀ k) + b := by
  rw [nonstationaryIter_succ, apply_splittingStep]

/-- The nonstationary sequence satisfies the second normal form `\eqref{eq:normalform:2}`. -/
theorem nonstationaryIter_second_normalForm {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hsplit : ∀ k, A.IsOperatorSplitting (M k) (N k)) (b x₀ : V) (k : ℕ) :
    nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ (k + 1) =
      nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k -
        (↑(hsplit k).isUnit.unit⁻¹ : Module.End R V)
          (A (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k) - b) := by
  rw [nonstationaryIter_succ, splittingStep_eq_sub_inv_apply (hsplit k)]

end Section2Intro

section StationaryMatrix

open Filter
open scoped Matrix

/-- Stationary convergence of `A.IsMatrixSplitting M N` on `Matrix I I ℂ` when
`spectralRadius ℂ (Matrix.splittingIterMatrix M N) < 1` (Section 2, line 110). -/
theorem stationary_splitting_tendsto_of_spectralRadius_lt_one {I : Type*} [Fintype I]
    [DecidableEq I] {A M N : Matrix I I ℂ} (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A)
    (hrho : spectralRadius ℂ (Matrix.splittingIterMatrix M N) < 1) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (Matrix.splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  (Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one hsplit hA).mpr hrho b x₀

/-- Full equivalence between global stationary iterate convergence on `Matrix I I ℂ` and
`spectralRadius ℂ (Matrix.splittingIterMatrix M N) < 1`. -/
theorem stationary_splitting_tendsto_iff_spectralRadius_lt_one {I : Type*} [Fintype I]
    [DecidableEq I] {A M N : Matrix I I ℂ} (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) :
    (∀ b x₀ : I → ℂ,
      Tendsto (fun k : ℕ ↦ (Matrix.splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ (Matrix.splittingIterMatrix M N) < 1 :=
  Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one hsplit hA

end StationaryMatrix

/-! ### Section 2.1: Commuting Splitting Schemes, Proposition 2.1, Corollaries 2.2–2.3, Alg. 1 -/

section CommutingAndAlg1

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- Error recursion `\eqref{eq:adi:error-recursion}` (`e^{k+1} = G_k e^k` and
`M_k e^{k+1} = N_k e^k`) where `e^k = x^k - x^*` and `A x^* = b`. -/
theorem nonstationaryIter_error_succ {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hsplit : ∀ k, A.IsOperatorSplitting (M k) (N k)) {b xStar : V} (hx : A xStar = b)
    (x₀ : V) (k : ℕ) :
    let x := nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀
    x (k + 1) - xStar = splittingIterOp (M k) (N k) (hsplit k).isUnit (x k - xStar) ∧
      M k (x (k + 1) - xStar) = N k (x k - xStar) := by
  dsimp only
  have h1 : nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ (k + 1) - xStar =
      splittingIterOp (M k) (N k) (hsplit k).isUnit
        (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k - xStar) := by
    rw [nonstationaryIter_succ, splittingStep_sub_eq_splittingIterOp_sub (hsplit k) hx]
  refine ⟨h1, ?_⟩
  rw [h1, ← mul_apply_eq_comp, mul_splittingIterOp]

/-- **Proposition 2.1**: for a commuting nonstationary
splitting `A = M_k - N_k`, the residual satisfies `r^{k+1} = G_k r^k` and
`M_k r^{k+1} = N_k r^k`. -/
theorem prop_2_1_residual_recursion {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hcomm : ∀ k, A.IsCommutingSplitting (M k) (N k)) (b x₀ : V) (k : ℕ) :
    let x := nonstationaryIter M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀
    let r := fun j ↦ opResidual A b (x j)
    r (k + 1) = splittingIterOp (M k) (N k) (hcomm k).isOperatorSplitting.isUnit (r k) ∧
      M k (r (k + 1)) = N k (r k) :=
  ⟨opResidual_nonstationaryIter_succ hcomm b x₀ k,
    apply_opResidual_nonstationaryIter_succ hcomm b x₀ k⟩

/-- **Corollary 2.2**: `r^{k+1} = -N_k v^k` for `v^k = -M_k⁻¹ r^k`. -/
theorem cor_2_2_residual_from_increment {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hsplit : ∀ k, A.IsOperatorSplitting (M k) (N k)) (b x₀ : V) (k : ℕ) :
    let x := nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀
    let r := fun j ↦ opResidual A b (x j)
    let v := fun j ↦ splittingIncrement (M j) (hsplit j).isUnit (r j)
    r (k + 1) = -N k (v k) :=
  opResidual_nonstationaryIter_succ_eq_neg_apply_increment hsplit b x₀ k

/-- **Corollary 2.3**: `M_k v^k = N_{k-1} v^{k-1}` for `1 ≤ k`. -/
theorem cor_2_3_increment_from_increment {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hsplit : ∀ k, A.IsOperatorSplitting (M k) (N k)) (b x₀ : V) {k : ℕ} (hk : 1 ≤ k) :
    let x := nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀
    let r := fun j ↦ opResidual A b (x j)
    let v := fun j ↦ splittingIncrement (M j) (hsplit j).isUnit (r j)
    M k (v k) = N (k - 1) (v (k - 1)) :=
  apply_splittingIncrement_of_one_le hsplit b x₀ hk

/-- **Corollary 2.3 (`k + 1` form)**: `M_{k+1} v^{k+1} = N_k v^k` for all `k : ℕ`. -/
theorem cor_2_3_increment_from_increment_succ {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hsplit : ∀ k, A.IsOperatorSplitting (M k) (N k)) (b x₀ : V) (k : ℕ) :
    let x := nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀
    let r := fun j ↦ opResidual A b (x j)
    let v := fun j ↦ splittingIncrement (M j) (hsplit j).isUnit (r j)
    M (k + 1) (v (k + 1)) = N k (v k) :=
  apply_splittingIncrement_succ hsplit b x₀ k

/-- Algorithm 1 (`\label{alg:css}`, primary variant `r^{k+1} = -N_k v^k`) producing `(r^k, v^k)`.
-/
noncomputable def cssAlgInc (A : Module.End R V) (M N : ℕ → Module.End R V)
    (hM : ∀ k, IsUnit (M k)) (b x₀ : V) : ℕ → V × V
  | 0 => let r₀ := opResidual A b x₀; (r₀, splittingIncrement (M 0) (hM 0) r₀)
  | k + 1 =>
    let rNext := -N k (cssAlgInc A M N hM b x₀ k).2
    (rNext, splittingIncrement (M (k + 1)) (hM (k + 1)) rNext)

/-- Algorithm 1 (`\label{alg:css}`, alternative variant `r^{k+1} = M_k⁻¹ N_k r^k`) producing
`(r^k, v^k)`. -/
noncomputable def cssAlgRes (A : Module.End R V) (M N : ℕ → Module.End R V)
    (hM : ∀ k, IsUnit (M k)) (b x₀ : V) : ℕ → V × V
  | 0 => let r₀ := opResidual A b x₀; (r₀, splittingIncrement (M 0) (hM 0) r₀)
  | k + 1 =>
    let rNext := splittingIterOp (M k) (N k) (hM k) (cssAlgRes A M N hM b x₀ k).1
    (rNext, splittingIncrement (M (k + 1)) (hM (k + 1)) rNext)

@[simp, grind =] theorem cssAlgInc_zero (A : Module.End R V) (M N : ℕ → Module.End R V)
    (hM : ∀ k, IsUnit (M k)) (b x₀ : V) :
    cssAlgInc A M N hM b x₀ 0 =
      (opResidual A b x₀, splittingIncrement (M 0) (hM 0) (opResidual A b x₀)) := rfl

@[simp, grind =] theorem cssAlgInc_succ (A : Module.End R V) (M N : ℕ → Module.End R V)
    (hM : ∀ k, IsUnit (M k)) (b x₀ : V) (k : ℕ) :
    cssAlgInc A M N hM b x₀ (k + 1) =
      let rNext := -N k (cssAlgInc A M N hM b x₀ k).2
      (rNext, splittingIncrement (M (k + 1)) (hM (k + 1)) rNext) := rfl

@[simp, grind =] theorem cssAlgRes_zero (A : Module.End R V) (M N : ℕ → Module.End R V)
    (hM : ∀ k, IsUnit (M k)) (b x₀ : V) :
    cssAlgRes A M N hM b x₀ 0 =
      (opResidual A b x₀, splittingIncrement (M 0) (hM 0) (opResidual A b x₀)) := rfl

@[simp, grind =] theorem cssAlgRes_succ (A : Module.End R V) (M N : ℕ → Module.End R V)
    (hM : ∀ k, IsUnit (M k)) (b x₀ : V) (k : ℕ) :
    cssAlgRes A M N hM b x₀ (k + 1) =
      let rNext := splittingIterOp (M k) (N k) (hM k) (cssAlgRes A M N hM b x₀ k).1
      (rNext, splittingIncrement (M (k + 1)) (hM (k + 1)) rNext) := rfl

private theorem cssAlgInc_fst_eq {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hsplit : ∀ k, A.IsOperatorSplitting (M k) (N k)) (b x₀ : V) (k : ℕ) :
    (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ k).1 =
      opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cssAlgInc_succ]
    dsimp only
    rw [show (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ k).2 =
      splittingIncrement (M k) (hsplit k).isUnit
        (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ k).1 by
      cases k <;> rfl]
    rw [ih, ← opResidual_nonstationaryIter_succ_eq_neg_apply_increment hsplit]

/-- **Algorithm 1 Equivalence (primary `-N_k v^k` variant)**: for every `k`, Algorithm 1 produces
the exact residual `r^k = A x^k - b`, increment `v^k = x^{k+1} - x^k`, and partial-sum iterate
`x^0 + ∑_{j < k} v^j = x^k` as `\eqref{eq:normalform}`. -/
theorem cssAlgInc_eq_nonstationary {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hsplit : ∀ k, A.IsOperatorSplitting (M k) (N k)) (b x₀ : V) (k : ℕ) :
    let st := cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀
    let x := nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀
    (st k).1 = opResidual A b (x k) ∧ (st k).2 = x (k + 1) - x k ∧
      x₀ + ∑ j ∈ Finset.range k, (st j).2 = x k := by
  dsimp only
  have h1 : ∀ j, (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).1 =
      opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ j) :=
    cssAlgInc_fst_eq hsplit b x₀
  have h2 : ∀ j, (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).2 =
      nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ (j + 1) -
        nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ j := by
    intro j
    have hv : (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).2 =
        splittingIncrement (M j) (hsplit j).isUnit
          (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).1 := by
      cases j <;> rfl
    rw [hv, h1 j, nonstationaryIter_succ_eq_add_increment hsplit, add_sub_cancel_left]
  refine ⟨h1 k, h2 k, ?_⟩
  have hsum : ∑ j ∈ Finset.range k,
      (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).2 =
      ∑ j ∈ Finset.range k, splittingIncrement (M j) (hsplit j).isUnit
        (opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv : (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).2 =
        splittingIncrement (M j) (hsplit j).isUnit
          (cssAlgInc A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).1 := by
      cases j <;> rfl
    rw [hv, h1 j]
  rw [hsum, ← nonstationaryIter_eq_add_sum_increment hsplit]

private theorem cssAlgRes_fst_eq {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hcomm : ∀ k, A.IsCommutingSplitting (M k) (N k)) (b x₀ : V) (k : ℕ) :
    (cssAlgRes A M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀ k).1 =
      opResidual A b
        (nonstationaryIter M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cssAlgRes_succ]
    dsimp only
    rw [ih, ← opResidual_nonstationaryIter_succ hcomm]

/-- **Algorithm 1 Equivalence (alternative `M_k⁻¹ N_k r^k` variant)**: under commuting splittings,
`cssAlgRes` produces the exact same residual, increment, and partial-sum iterate as
`\eqref{eq:normalform}`. -/
theorem cssAlgRes_eq_nonstationary {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hcomm : ∀ k, A.IsCommutingSplitting (M k) (N k)) (b x₀ : V) (k : ℕ) :
    let st := cssAlgRes A M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀
    let x := nonstationaryIter M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀
    (st k).1 = opResidual A b (x k) ∧ (st k).2 = x (k + 1) - x k ∧
      x₀ + ∑ j ∈ Finset.range k, (st j).2 = x k := by
  dsimp only
  have h1 := cssAlgRes_fst_eq hcomm b x₀
  have hsplit : ∀ j, A.IsOperatorSplitting (M j) (N j) := fun j ↦ (hcomm j).isOperatorSplitting
  have h2 : ∀ j, (cssAlgRes A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).2 =
      nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ (j + 1) -
        nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ j := by
    intro j
    have hv : (cssAlgRes A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).2 =
        splittingIncrement (M j) (hsplit j).isUnit
          (cssAlgRes A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).1 := by
      cases j <;> rfl
    rw [hv, h1 j, nonstationaryIter_succ_eq_add_increment hsplit, add_sub_cancel_left]
  refine ⟨h1 k, h2 k, ?_⟩
  have hsum : ∑ j ∈ Finset.range k,
      (cssAlgRes A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).2 =
      ∑ j ∈ Finset.range k, splittingIncrement (M j) (hsplit j).isUnit
        (opResidual A b (nonstationaryIter M N (fun j ↦ (hsplit j).isUnit) b x₀ j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv : (cssAlgRes A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).2 =
        splittingIncrement (M j) (hsplit j).isUnit
          (cssAlgRes A M N (fun j ↦ (hsplit j).isUnit) b x₀ j).1 := by
      cases j <;> rfl
    rw [hv, h1 j]
  rw [hsum, ← nonstationaryIter_eq_add_sum_increment hsplit]

/-- Under commuting splittings, both Algorithm 1 residual update variants produce identical state
pairs `(r^k, v^k)` for every `k : ℕ`. -/
theorem cssAlgRes_eq_cssAlgInc {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hcomm : ∀ k, A.IsCommutingSplitting (M k) (N k)) (b x₀ : V) (k : ℕ) :
    cssAlgRes A M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀ k =
      cssAlgInc A M N (fun j ↦ (hcomm j).isOperatorSplitting.isUnit) b x₀ k := by
  have hR := cssAlgRes_eq_nonstationary hcomm b x₀ k
  have hI := cssAlgInc_eq_nonstationary (fun j ↦ (hcomm j).isOperatorSplitting) b x₀ k
  exact Prod.ext (hR.1.trans hI.1.symm) (hR.2.1.trans hI.2.1.symm)

end CommutingAndAlg1

/-! ### Section 2.2: Fully Commuting Splitting Schemes & Proposition 2.4 -/

section FullyCommuting

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- **Proposition 2.4**: for a fully commuting splitting
`\eqref{eq:fully commuting}` (without assuming `A` is invertible), permuting steps `0, …, k` by
any `σ : Equiv.Perm (Fin (k + 1))` leaves both `x^{k+1}` and `r^{k+1}` invariant. -/
theorem prop_2_4_permutation_invariance {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hfc : A.IsFullyCommutingSplitting M N) (b x₀ : V) (k : ℕ)
    (σ : Equiv.Perm (Fin (k + 1))) :
    nonstationaryIter (fun m ↦ if hm : m < k + 1 then M (σ ⟨m, hm⟩) else M m)
        (fun m ↦ if hm : m < k + 1 then N (σ ⟨m, hm⟩) else N m)
        (fun m ↦ by split_ifs <;> exact hfc.isUnit _) b x₀ (k + 1) =
      nonstationaryIter M N hfc.isUnit b x₀ (k + 1) ∧
    opResidual A b (nonstationaryIter (fun m ↦ if hm : m < k + 1 then M (σ ⟨m, hm⟩) else M m)
        (fun m ↦ if hm : m < k + 1 then N (σ ⟨m, hm⟩) else N m)
        (fun m ↦ by split_ifs <;> exact hfc.isUnit _) b x₀ (k + 1)) =
      opResidual A b (nonstationaryIter M N hfc.isUnit b x₀ (k + 1)) :=
  ⟨hfc.nonstationaryIter_perm_fin b x₀ k σ, hfc.opResidual_nonstationaryIter_perm_fin b x₀ k σ⟩

/-- Multi-step error product formula `e^{k+1} = G_k G_{k-1} ⋯ G_0 e^0` and permutation
invariance of the error operator product when `A x^* = b`. -/
theorem prop_2_4_error_product {A : Module.End R V} {M N : ℕ → Module.End R V}
    (hfc : A.IsFullyCommutingSplitting M N) {b xStar : V} (hx : A xStar = b) (x₀ : V) (k : ℕ)
    {sched : List ℕ} (hperm : sched.Perm (List.range (k + 1)).reverse) :
    nonstationaryIter M N hfc.isUnit b x₀ (k + 1) - xStar =
      (sched.map (fun j ↦ splittingIterOp (M j) (N j) (hfc.isUnit j))).prod (x₀ - xStar) := by
  rw [nonstationaryIter_sub_eq_prod_sub hfc.isOperatorSplitting hx x₀ (k + 1),
    hfc.prod_splittingIterOp_perm hperm]

end FullyCommuting

end Papers.arxiv_2406_13477
