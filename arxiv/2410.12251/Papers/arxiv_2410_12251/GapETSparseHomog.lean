module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.ETSparseHomog
public import Papers.arxiv_2410_12251.GapETSparseNonHomog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# NP-hardness of Homogeneous $\mathrm{Gap\text{-}ETsparse}$ (Theorem 2(2) & Corollary 1.1(2))

This module formalizes the homogeneous case of Theorem 2 and Corollary 1.1 (`Gap_ETSparse.tex`
§4.2, §4.3.2):

- Unsatisfiable gap lower bound (`etHom_unsat_gap`, Lemmas 4.2, 4.5, 4.6).
- Polynomial-time gap reduction (`etHomGapReduction`, `computableInPolyTime_etHomGapReduction`),
  **Theorem 2(2)** (`theorem_gapETsparse_npHard_homog`), **Corollary 1.1(2)**
  (`corollary_sparseOrbitComplexity_approx_npHard_homog`), and unconditional witness
  (`witness_gapETsparse`).
-/

public section

namespace Papers.arxiv_2410_12251

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM MvPolynomial

/-! ### Homogeneous $\mathrm{Gap\text{-}ETsparse}$ (Theorem 2(2) & Corollary 1.1(2)) -/

section HomogeneousGap

variable {F : Type*} [Field F]

/-- **Unsatisfiable gap lower bound for homogeneous polynomials (Lemmas 4.2, 4.5, 4.6)**:
when `ψ` is unsatisfiable and `d₁, d₂, d₃, d₄, d₅` satisfy the homogeneous gap inequalities, every
invertible affine transform of `etHomPoly` has sparsity at least `(d₅ + 1) ^ 3`. -/
theorem etHom_unsat_gap {isChar2 : Bool} {d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ψ.WellFormed 1) (hunsat : ¬ ψ.Satisfiable)
    (hchar : if isChar2 then (2 : F) = 0 else (2 : F) ≠ 0)
    (hd5 : max 1 ψ.clauses.length ≤ d₅)
    (hg5 : GoodBinomDeg F d₅)
    {A : Matrix (Fin (2 * ψ.numVars + 2)) (Fin (2 * ψ.numVars + 2)) F} (hA : IsUnit A.det)
    (b : Fin (2 * ψ.numVars + 2) → F) :
    let p := ringChar F
    let d₄ := roundToGoodDeg p (ψ.clauses.length * (d₅ + 1) ^ 2 + 1)
    let d₃ := roundToGoodDeg p ((d₄ + 1) ^ 2)
    let D := (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)
    let piv := etHomPivotDegs p (d₃ + 2) D
    (d₅ + 1) ^ 3 ≤ polySparsity (affineSubst A b
      (etHomPoly isChar2 piv.1 piv.2 d₃ d₄ d₅ ψ hψ.2.2.1)) := by
  classical
  dsimp only
  set p := ringChar F
  set d₄ := roundToGoodDeg p (ψ.clauses.length * (d₅ + 1) ^ 2 + 1)
  set d₃ := roundToGoodDeg p ((d₄ + 1) ^ 2)
  set D := (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)
  set piv := etHomPivotDegs p (d₃ + 2) D
  have hm : 1 ≤ ψ.clauses.length := hψ.2.1
  have hd5_ge1 : 1 ≤ d₅ := le_trans (le_max_left _ _) hd5
  have hd4_ge : ψ.clauses.length * (d₅ + 1) ^ 2 + 1 ≤ d₄ := le_roundToGoodDeg p _
  have hd3_ge : (d₄ + 1) ^ 2 ≤ d₃ := le_roundToGoodDeg p _
  have hd4_le : d₄ ≤ d₃ := by nlinarith
  have hd5_le : ψ.clauses.length ≠ 0 → 3 * d₅ ≤ d₃ := by
    intro _
    have h1 : (d₅ + 1) ^ 2 ≤ ψ.clauses.length * (d₅ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm
    have h2 : 3 * d₅ ≤ (d₅ + 1) ^ 2 := by nlinarith
    omega
  have hg3 : GoodBinomDeg F d₃ := goodBinomDeg_roundToGoodDeg F _
  have hcube_le_d3 : (d₅ + 1) ^ 3 ≤ d₃ + 1 := by
    have h1 : (d₅ + 1) ^ 2 ≤ d₄ + 1 := by
      have : (d₅ + 1) ^ 2 ≤ ψ.clauses.length * (d₅ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm
      omega
    have h2 : (d₅ + 1) ^ 3 ≤ (d₅ + 1) ^ 2 * (d₅ + 1) ^ 2 := by
      calc (d₅ + 1) ^ 3 ≤ (d₅ + 1) * (d₅ + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
        _ = (d₅ + 1) ^ 2 * (d₅ + 1) ^ 2 := by ring
    have h3 : (d₅ + 1) ^ 2 * (d₅ + 1) ^ 2 ≤ (d₄ + 1) ^ 2 := by
      rw [sq (d₄ + 1)]; exact Nat.mul_le_mul h1 h1
    omega
  -- Reduce affine substitution to linear substitution via Observation 2.1.
  have hhom := etHomPoly_isHomogeneous (R := F) isChar2 (d₁ := piv.1) (d₂ := piv.2)
    hψ.2.2.1 hd4_le hd5_le
  refine le_trans ?_ (polySparsity_linearSubst_le_affineSubst_of_isHomogeneous hhom A b)
  -- Case 1: `A(x₀)` or `A(y₀)` has sparsity `≥ 2`.
  by_cases hxy0_nt : 2 ≤ polySparsity (linearSubst A (X (homIdxX0 ψ.numVars))) ∨
      2 ≤ polySparsity (linearSubst A (X (homIdxY0 ψ.numVars)))
  · have hbig := etHom_x0_y0_fixed_or_large_sparsity (isChar2 := isChar2) hψ.2.2.1 hd4_le hd5_le
      (homPivotBound_etHomPivotDegs F (d₃ + 2) D) hA hxy0_nt
    exact hcube_le_d3.trans (by dsimp only [piv]; exact le_trans (by omega) hbig)
  -- Otherwise `A(x₀) = C c₀ * X v₀` and `A(y₀) = C c₁ * X v₁` with `v₀ ≠ v₁`.
  rw [not_or] at hxy0_nt
  have hli := linearIndependent_linearSubst_X hA
  have hℓx0_sp1 : polySparsity (linearSubst A (X (homIdxX0 ψ.numVars))) = 1 := by
    have h1 : 1 ≤ polySparsity (linearSubst A (X (homIdxX0 ψ.numVars))) := by
      rw [polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (hli.ne_zero (homIdxX0 ψ.numVars)))
    omega
  have hℓy0_sp1 : polySparsity (linearSubst A (X (homIdxY0 ψ.numVars))) = 1 := by
    have h1 : 1 ≤ polySparsity (linearSubst A (X (homIdxY0 ψ.numVars))) := by
      rw [polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (hli.ne_zero (homIdxY0 ψ.numVars)))
    omega
  obtain ⟨v₀, c₀, hc₀, hx0⟩ :=
    (isLinearForm_linearSubst_X A (homIdxX0 ψ.numVars)).eq_C_mul_X_of_polySparsity_eq_one hℓx0_sp1
  obtain ⟨v₁, c₁, hc₁, hy0⟩ :=
    (isLinearForm_linearSubst_X A (homIdxY0 ψ.numVars)).eq_C_mul_X_of_polySparsity_eq_one hℓy0_sp1
  have hv01 : v₀ ≠ v₁ := by
    intro heq; subst heq
    have hdep : c₁ • linearSubst A (X (homIdxX0 ψ.numVars)) +
        (-c₀) • linearSubst A (X (homIdxY0 ψ.numVars)) = 0 := by
      rw [hx0, hy0]; simp only [Algebra.smul_def, algebraMap_eq, map_neg]; ring
    have hzero := (Fintype.linearIndependent_iff.1 hli)
      (fun j => if j = homIdxX0 ψ.numVars then c₁ else if j = homIdxY0 ψ.numVars then -c₀ else 0)
      (by
        rw [← Finset.sum_subset
          (Finset.subset_univ ({homIdxX0 ψ.numVars, homIdxY0 ψ.numVars} : Finset _))]
        · rw [Finset.sum_pair (homIdxX0_ne_homIdxY0 ψ.numVars)]
          simpa [homIdxX0_ne_homIdxY0, (homIdxX0_ne_homIdxY0 ψ.numVars).symm] using hdep
        · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2]) (homIdxX0 ψ.numVars)
    simp [hc₁] at hzero
  have hsum := etHom_sparsity_sum_of_x0_y0_fixed (isChar2 := isChar2) (d₁ := piv.1) (d₂ := piv.2)
    hψ.2.2.1 hd4_le hd5_le hv01 hc₀ hc₁ hx0 hy0
  have hstrip : ∀ (e₀ e₁ : ℕ) (g : MvPolynomial (Fin (2 * ψ.numVars + 2)) F),
      polySparsity (linearSubst A (X (homIdxX0 ψ.numVars) ^ e₀ * X (homIdxY0 ψ.numVars) ^ e₁ * g)) =
        polySparsity (linearSubst A g) := by
    intro e₀ e₁ g
    rw [map_mul, map_mul, map_pow, map_pow, hx0, hy0, mul_pow, mul_pow, ← map_pow, ← map_pow,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
      MvPolynomial.monomial_mul_monomial]
    exact polySparsity_monomial_mul _ (mul_ne_zero (pow_ne_zero e₀ hc₀) (pow_ne_zero e₁ hc₁)) _
  -- Case 2: Some `A(x_j)` has sparsity `≥ 2`.
  by_cases hxi_nt : ∃ j : Fin ψ.numVars,
      2 ≤ polySparsity (linearSubst A (X (homIdxX ψ.numVars j)))
  · obtain ⟨j, hj⟩ := hxi_nt
    have hq1_ge : d₃ + 1 ≤
        polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ j)) := by
      rw [etHomQ1_eq, hstrip, map_pow]
      exact polySparsity_linearForm_ge_two_pow (isLinearForm_linearSubst_X A _)
        ((isLinearForm_linearSubst_X A _).polySparsity_eq_card_vars ▸ hj) hg3
    have hle_sum := Finset.single_le_sum
      (f := fun i : Fin ψ.numVars =>
        polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ i)) +
        polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₄ i)) +
        polySparsity (linearSubst A
          (etHomQ3 isChar2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₄ i)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hsum]; omega
  push Not at hxi_nt
  -- Case 3: Some `A(y_j + x_j)` or `A(if isChar2 then y_j else y_j - x_j)` has sparsity `≥ 3`.
  by_cases h3_exists : ∃ j : Fin ψ.numVars,
      3 ≤ polySparsity (linearSubst A (X (homIdxY ψ.numVars j) + X (homIdxX ψ.numVars j))) ∨
      3 ≤ polySparsity (linearSubst A (if isChar2 then X (homIdxY ψ.numVars j)
        else X (homIdxY ψ.numVars j) - X (homIdxX ψ.numVars j)))
  · obtain ⟨j, hj⟩ := h3_exists
    have hx_ge : (d₅ + 1) ^ 2 ≤ (ψ.clauses.length * (d₅ + 1) ^ 2 + 1) + 1 := by
      have : (d₅ + 1) ^ 2 ≤ ψ.clauses.length * (d₅ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm
      omega
    have hqj_ge : (d₅ + 1) ^ 3 ≤
        polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ j)) +
        polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₄ j)) +
        polySparsity (linearSubst A
          (etHomQ3 isChar2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₄ j)) := by
      rcases hj with h2 | h3
      · have hlin : IsLinearForm
            (linearSubst A (X (homIdxY ψ.numVars j) + X (homIdxX ψ.numVars j))) := by
          rw [map_add]
          exact (isLinearForm_iff_isHomogeneous _).2
            (((isLinearForm_iff_isHomogeneous _).1 (isLinearForm_linearSubst_X A _)).add
              ((isLinearForm_iff_isHomogeneous _).1 (isLinearForm_linearSubst_X A _)))
        have hq2 : (d₅ + 1) ^ 3 ≤ polySparsity
            (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₄ j)) := by
          rw [etHomQ2_eq, hstrip, map_pow]
          have := polySparsity_pow_ge_cube_of_three hlin 0 (by simpa using h2) hd5_ge1 hx_ge
          simpa using this
        omega
      · have hlin : IsLinearForm (linearSubst A (if isChar2 then X (homIdxY ψ.numVars j)
            else X (homIdxY ψ.numVars j) - X (homIdxX ψ.numVars j))) := by
          cases isChar2
          · simp only [Bool.false_eq_true, ↓reduceIte, map_sub]
            exact (isLinearForm_iff_isHomogeneous _).2
              (((isLinearForm_iff_isHomogeneous _).1 (isLinearForm_linearSubst_X A _)).sub
                ((isLinearForm_iff_isHomogeneous _).1 (isLinearForm_linearSubst_X A _)))
          · simp only [↓reduceIte]; exact isLinearForm_linearSubst_X A _
        have hq3 : (d₅ + 1) ^ 3 ≤ polySparsity
            (linearSubst A (etHomQ3 isChar2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₄ j)) := by
          rw [etHomQ3_eq, hstrip, map_pow]
          have := polySparsity_pow_ge_cube_of_three hlin 0 (by simpa using h3) hd5_ge1 hx_ge
          simpa using this
        omega
    have hle_sum := Finset.single_le_sum
      (f := fun i : Fin ψ.numVars =>
        polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ i)) +
        polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₄ i)) +
        polySparsity (linearSubst A
          (etHomQ3 isChar2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₄ i)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hsum]; omega
  -- Case 4: Extract `(v i, w i, α i, β i, γ i)` and evaluate an unsatisfied clause `R_k`.
  push Not at h3_exists
  have hex : ∀ i : Fin ψ.numVars,
      ∃ t : (Fin (2 * ψ.numVars + 2) × Fin (2 * ψ.numVars + 2)) × (F × F × F),
      t.2.1 ≠ 0 ∧ t.2.2.1 ≠ 0 ∧
      linearSubst A (X (homIdxX ψ.numVars i)) = C t.2.1 * X t.1.1 ∧
      linearSubst A (X (homIdxY ψ.numVars i)) =
        C t.2.2.1 * X t.1.2 + C t.2.2.2 * (C t.2.1 * X t.1.1) := by
    intro i
    have hx_le1 := hxi_nt i
    have hx_sp1 : polySparsity (linearSubst A (X (homIdxX ψ.numVars i))) = 1 := by
      have h1 : 1 ≤ polySparsity (linearSubst A (X (homIdxX ψ.numVars i))) := by
        rw [polySparsity_eq_card_support]
        exact Finset.card_pos.2
          (MvPolynomial.support_nonempty.2 (hli.ne_zero (homIdxX ψ.numVars i)))
      omega
    obtain ⟨vi, αi, hαi, hx_eq⟩ :=
      (isLinearForm_linearSubst_X A (homIdxX ψ.numVars i)).eq_C_mul_X_of_polySparsity_eq_one hx_sp1
    have hli_pair : ∀ a₁ a₂ : F,
        a₁ • linearSubst A (X (homIdxX ψ.numVars i)) +
          a₂ • linearSubst A (X (homIdxY ψ.numVars i)) = 0 → a₁ = 0 ∧ a₂ = 0 := by
      intro a₁ a₂ hcomb
      have hfn := Fintype.linearIndependent_iff.1 hli
        (fun j => if j = homIdxX ψ.numVars i then a₁ else if j = homIdxY ψ.numVars i then a₂ else 0)
        (by
          rw [← Finset.sum_subset
            (Finset.subset_univ ({homIdxX ψ.numVars i, homIdxY ψ.numVars i} : Finset _))]
          · rw [Finset.sum_pair (homIdxY_ne_homIdxX ψ.numVars i i).symm]
            simpa [homIdxY_ne_homIdxX, (homIdxY_ne_homIdxX ψ.numVars i i).symm] using hcomb
          · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [hj.1, hj.2])
      exact ⟨by simpa using hfn (homIdxX ψ.numVars i),
        by simpa [(homIdxY_ne_homIdxX ψ.numVars i i)] using hfn (homIdxY ψ.numVars i)⟩
    have h2le : polySparsity (linearSubst A (X (homIdxY ψ.numVars i)) +
        linearSubst A (X (homIdxX ψ.numVars i)) + C (0 : F)) ≤ 2 := by
      have h := (h3_exists i).1
      rw [map_add] at h; simp only [map_zero, add_zero]; omega
    have h3le : polySparsity ((if isChar2 then linearSubst A (X (homIdxY ψ.numVars i))
        else linearSubst A (X (homIdxY ψ.numVars i)) - linearSubst A (X (homIdxX ψ.numVars i))) +
        C (0 : F)) ≤ 2 := by
      have h := (h3_exists i).2
      simp only [map_zero, add_zero]
      cases h2 : isChar2
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, map_sub] at h ⊢; omega
      · simp only [h2, ↓reduceIte] at h ⊢; omega
    obtain ⟨_, wi, βi, γi, hβi, _, hy_eq⟩ := linearForm_two_var_structure hchar
      (isLinearForm_linearSubst_X A _) (isLinearForm_linearSubst_X A _) hli_pair hαi hx_eq
      0 h2le h3le
    exact ⟨((vi, wi), (αi, βi, γi)), hαi, hβi, hx_eq, hy_eq⟩
  choose t ht using hex
  let v : Fin ψ.numVars → Fin (2 * ψ.numVars + 2) := fun i => (t i).1.1
  let w : Fin ψ.numVars → Fin (2 * ψ.numVars + 2) := fun i => (t i).1.2
  let α : Fin ψ.numVars → F := fun i => (t i).2.1
  let β : Fin ψ.numVars → F := fun i => (t i).2.2.1
  let γ : Fin ψ.numVars → F := fun i => (t i).2.2.2
  let u : Fin ψ.numVars → Bool := fun i =>
    if isChar2 then decide (γ i = 0) else decide (γ i = -1)
  have hdist := pairwise_distinct_of_linearSubst_homTriangular hA (v₀ := v₀) (v₁ := v₁)
    (v := v) (w := w)
    (by rw [hx0, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (by rw [hy0, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (fun i => by
      rw [(ht i).2.2.1, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    (fun i => by
      rw [(ht i).2.2.2, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w]))) ?_
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [v]))))
  obtain ⟨hvw_ne, hv_inj, hw_inj⟩ := hdist
  have hnot_eval : ¬ ψ.eval u := fun hev => hunsat ⟨u, hev⟩
  rw [Norm3CNF.eval_iff] at hnot_eval
  push Not at hnot_eval
  obtain ⟨c, hc_mem, hc_unsat⟩ := hnot_eval
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc_mem
  have hwf : (ψ.clauses[k]'hk).WellFormed ψ.numVars := hψ.2.2.1 _ (List.getElem_mem hk)
  let j₁ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l1.1, lt_trans hwf.1 (lt_trans hwf.2.1 hwf.2.2)⟩
  let j₂ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l2.1, lt_trans hwf.2.1 hwf.2.2⟩
  let j₃ : Fin ψ.numVars := ⟨(ψ.clauses[k]'hk).l3.1, hwf.2.2⟩
  have hu1 : u j₁ = (ψ.clauses[k]'hk).l1.2 := by
    by_contra hne; exact hc_unsat (Or.inl ⟨j₁.2, hne⟩)
  have hu2 : u j₂ = (ψ.clauses[k]'hk).l2.2 := by
    by_contra hne; exact hc_unsat (Or.inr (Or.inl ⟨j₂.2, hne⟩))
  have hu3 : u j₃ = (ψ.clauses[k]'hk).l3.2 := by
    by_contra hne; exact hc_unsat (Or.inr (Or.inr ⟨j₃.2, hne⟩))
  have hlit_sp : ∀ (j : Fin ψ.numVars) (a : Bool), u j = a →
      polySparsity (linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j a ^ d₅)) = d₅ + 1 ∧
      (linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j a ^ d₅)).vars ⊆ {w j, v j} := by
    intro j a hua
    have hact : linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j a) =
        C (β j) * X (w j) +
          C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
            else (if a then -1 else 1))) * α j) * X (v j) := by
      have hAx := (ht j).2.2.1; have hAy := (ht j).2.2.2
      rw [etHomLitForm_eq]
      dsimp only [v, w, α, β, γ]
      cases h2 : isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_mul, hAx, hAy]
        have ha_eq : (if a = true then (-1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) else 1) =
            C (if a = true then (-1 : F) else 1) := by cases a <;> simp
        rw [ha_eq, MvPolynomial.algHom_C, algebraMap_eq]; ring
      · simp only [↓reduceIte, map_add, map_mul, hAx, hAy]
        have ha_eq : (if a = true then (1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) else 0) =
            C (if a = true then (1 : F) else 0) := by cases a <;> simp
        rw [ha_eq, MvPolynomial.algHom_C, algebraMap_eq]; ring
    have hγ_ne : (γ j + (if isChar2 then (if a then (1 : F) else 0)
        else (if a then -1 else 1))) * α j ≠ 0 := by
      refine mul_ne_zero ?_ (ht j).1
      cases h2 : isChar2
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar ⊢
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hne : γ j ≠ -1 := of_decide_eq_false (by simpa [u, h2] using hua)
          intro h0; exact hne (eq_neg_of_add_eq_zero_left h0)
        · simp only [↓reduceIte]
          have heq : γ j = -1 := of_decide_eq_true (by simpa [u, h2] using hua)
          rw [heq]; have : (-1 : F) + -1 = -(2 : F) := by ring
          rw [this]; exact neg_ne_zero.2 hchar
      · simp only [↓reduceIte]
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          exact of_decide_eq_false (by simpa [u, h2] using hua)
        · simp only [↓reduceIte]
          have heq : γ j = 0 := of_decide_eq_true (by simpa [u, h2] using hua)
          rw [heq, zero_add]; exact one_ne_zero
    rw [map_pow, hact]
    have hne_wv : w j ≠ v j := (hvw_ne j j).symm
    have hβj : β j ≠ 0 := (ht j).2.1
    refine ⟨?_, ?_⟩
    · have hℓ : IsLinearForm (C (β j) * X (w j) +
          C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
            else (if a then -1 else 1))) * α j) * X (v j)) := by
        have : C (β j) * X (w j) +
            C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
              else (if a then -1 else 1))) * α j) * X (v j) =
            ∑ z ∈ ({w j, v j} : Finset _), C (if z = w j then β j else
              (γ j + (if isChar2 then (if a then (1 : F) else 0)
                else (if a then -1 else 1))) * α j) * X z := by
          rw [Finset.sum_pair hne_wv]; simp [hne_wv.symm]
        rw [this]; exact isLinearForm_sum_C_mul_X _ _
      have hsp2 : polySparsity (C (β j) * X (w j) +
          C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
            else (if a then -1 else 1))) * α j) * X (v j)) = 2 := by
        have hdisj : Disjoint (C (β j) * X (w j) : MvPolynomial (Fin (2 * ψ.numVars + 2)) F).support
            (C ((γ j + (if isChar2 then (if a then (1 : F) else 0)
              else (if a then -1 else 1))) * α j) * X (v j)).support := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            MvPolynomial.C_mul_monomial, mul_one, mul_one, MvPolynomial.support_monomial,
            MvPolynomial.support_monomial]
          simp only [hβj, hγ_ne, ↓reduceIte, Finset.disjoint_singleton]
          intro h
          have := congrArg (fun f : Fin (2 * ψ.numVars + 2) →₀ ℕ => f (w j)) h
          simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_wv] at this
        rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
          polySparsity_monomial_of_ne_zero _ hβj, polySparsity_monomial_of_ne_zero _ hγ_ne]
      exact polySparsity_linearForm_two_pow hℓ (hℓ.polySparsity_eq_card_vars ▸ hsp2) hg5
    · intro z hz
      have hsub := (MvPolynomial.vars_pow _ _).trans (MvPolynomial.vars_add_subset _ _) hz
      rcases Finset.mem_union.1 hsub with h1 | h2
      · have := MvPolynomial.vars_mul _ _ h1
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this; simp [this]
      · have := MvPolynomial.vars_mul _ _ h2
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this; simp [this]
  have hj12 : j₁ ≠ j₂ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; have := hwf.1; omega
  have hj13 : j₁ ≠ j₃ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₁, j₃] at this
    have := hwf.1; have := hwf.2.1; omega
  have hj23 : j₂ ≠ j₃ := fun h => by
    have := congrArg Fin.val h; dsimp only [j₂, j₃] at this; have := hwf.2.1; omega
  have h1 := hlit_sp j₁ _ hu1; have h2 := hlit_sp j₂ _ hu2; have h3 := hlit_sp j₃ _ hu3
  have hdisj12 : Disjoint
      (linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₅)).vars
      (linearSubst A
        (etHomLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₅)).vars := by
    refine Disjoint.mono h1.2 h2.2 ?_
    simp [Finset.disjoint_iff_ne, hvw_ne, (hvw_ne _ _).symm, hw_inj.ne hj12, hv_inj.ne hj12]
  have hdisj12_3 : Disjoint
      (linearSubst A (etHomLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k]'hk).l1.2 ^ d₅) *
        linearSubst A
          (etHomLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k]'hk).l2.2 ^ d₅)).vars
      (linearSubst A
        (etHomLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k]'hk).l3.2 ^ d₅)).vars := by
    refine Disjoint.mono
      ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union h1.2 h2.2)) h3.2 ?_
    simp [Finset.disjoint_iff_ne, hvw_ne, (hvw_ne _ _).symm,
      hw_inj.ne hj13, hv_inj.ne hj13, hw_inj.ne hj23, hv_inj.ne hj23]
  have hRk_sp : polySparsity (linearSubst A
      (etHomR isChar2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₅ k (ψ.clauses[k]'hk) hwf)) =
      (d₅ + 1) ^ 3 := by
    rw [etHomR_eq, hstrip, map_mul, map_mul, polySparsity_mul_of_disjoint_vars hdisj12_3,
      polySparsity_mul_of_disjoint_vars hdisj12, h1.1, h2.1, h3.1]; ring
  have hle_single := Finset.single_le_sum
    (f := fun l : Fin ψ.clauses.length =>
      polySparsity (linearSubst A
        (etHomR isChar2 ψ.numVars ψ.clauses.length piv.1 piv.2 d₃ d₅ l.1 (ψ.clauses[l.1]'l.2)
          (hψ.2.2.1 _ (List.getElem_mem l.2)))))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin ψ.clauses.length))
  rw [hsum]; have := hRk_sp.ge.trans hle_single; omega

private def etHomGapBase (p K : ℕ) (φ : CNF ℕ) :
    (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) :=
  let ψ := normalize3CNF 1 φ
  let n := ψ.numVars
  let m := ψ.clauses.length
  let C := max 1 p
  let d₅ := roundToGoodDeg p ((16 * C * (n + m + 1)) ^ K)
  let d₄ := roundToGoodDeg p (m * (d₅ + 1) ^ 2 + 1)
  let d₃ := roundToGoodDeg p ((d₄ + 1) ^ 2)
  let s₀ := etTargetS n m d₄ d₅
  (((d₃, d₄), (d₅, s₀)), ψ)

private def etHomGapWithPiv (p : ℕ) (t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) :
    (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) :=
  let D := (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)
  (etHomPivotDegs p (t.1.1.1 + 2) D, t)

private def etHomGapFromPiv (isChar2 : Bool)
    (u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF)) :
    SparsePoly ℤ × ℕ :=
  (etHomSparsePoly isChar2 u.1.1 u.1.2 u.2.1.1.1 u.2.1.1.2 u.2.1.2.1 u.2.2, u.2.1.2.2)

/-- Polynomial-time gap reduction for `HomogeneousGapETsparse` with exponent `K`. -/
def etHomGapReduction (p K : ℕ) (φ : CNF ℕ) : SparsePoly ℤ × ℕ :=
  etHomGapFromPiv (decide (p = 2)) (etHomGapWithPiv p (etHomGapBase p K φ))

private theorem computableInPolyTime_etHomGapBase (p K : ℕ) :
    ComputableInPolyTime (etHomGapBase p K) encCNF
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF) := by
  unfold etHomGapBase
  simp only [etTargetS_eq]
  have hψ : ComputableInPolyTime (normalize3CNF 1) encCNF encNorm3CNF :=
    computableInPolyTime_normalize3CNF 1
  have hn : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).numVars) encCNF encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun φ => (normalize3CNF 1 φ).clauses.length) encCNF encUnary := by
    fun_prop
  have hbase : ComputableInPolyTime
      (fun φ =>
        (16 * max 1 p *
          ((normalize3CNF 1 φ).numVars + (normalize3CNF 1 φ).clauses.length + 1)) ^ K)
      encCNF encUnary :=
    (ComputableInPolyTime.unary_pow K).comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (16 * max 1 p))
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hn hm) (ComputableInPolyTime.const 1)))
  have hd5 : ComputableInPolyTime
      (fun φ => roundToGoodDeg p
        ((16 * max 1 p *
          ((normalize3CNF 1 φ).numVars + (normalize3CNF 1 φ).clauses.length + 1)) ^ K))
      encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp hbase
  have hsq5 : ComputableInPolyTime
      (fun φ => (roundToGoodDeg p
        ((16 * max 1 p *
          ((normalize3CNF 1 φ).numVars + (normalize3CNF 1 φ).clauses.length + 1)) ^ K) + 1) ^ 2)
      encCNF encUnary :=
    (ComputableInPolyTime.unary_pow 2).comp
      (ComputableInPolyTime.unary_add' hd5 (ComputableInPolyTime.const 1))
  have hd4 : ComputableInPolyTime
      (fun φ =>
        let ψ := normalize3CNF 1 φ
        let d₅ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
        roundToGoodDeg p (ψ.clauses.length * (d₅ + 1) ^ 2 + 1)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hm hsq5)
        (ComputableInPolyTime.const 1))
  have hd3 : ComputableInPolyTime
      (fun φ =>
        let ψ := normalize3CNF 1 φ
        let d₅ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
        let d₄ := roundToGoodDeg p (ψ.clauses.length * (d₅ + 1) ^ 2 + 1)
        roundToGoodDeg p ((d₄ + 1) ^ 2)) encCNF encUnary :=
    (computableInPolyTime_roundToGoodDeg p).comp
      ((ComputableInPolyTime.unary_pow 2).comp
        (ComputableInPolyTime.unary_add' hd4 (ComputableInPolyTime.const 1)))
  have hs0 : ComputableInPolyTime
      (fun φ =>
        let ψ := normalize3CNF 1 φ
        let d₅ := roundToGoodDeg p ((16 * max 1 p * (ψ.numVars + ψ.clauses.length + 1)) ^ K)
        let d₄ := roundToGoodDeg p (ψ.clauses.length * (d₅ + 1) ^ 2 + 1)
        1 + ψ.numVars * (d₄ + 3) + ψ.clauses.length * (d₅ + 1) ^ 2) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.unary_mul' hn
          (ComputableInPolyTime.unary_add' hd4 (ComputableInPolyTime.const 3))))
      (ComputableInPolyTime.unary_mul' hm hsq5)
  have h34 : ComputableInPolyTime _ encCNF (encPair encUnary encUnary) :=
    ComputableInPolyTime.pair hd3 hd4
  have h5s : ComputableInPolyTime _ encCNF (encPair encUnary encUnary) :=
    ComputableInPolyTime.pair hd5 hs0
  have hall : ComputableInPolyTime _ encCNF
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    ComputableInPolyTime.pair h34 h5s
  exact ComputableInPolyTime.pair hall hψ

private theorem computableInPolyTime_etHomGapWithPiv (p : ℕ) :
    ComputableInPolyTime (etHomGapWithPiv p)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF))
          := by
  let encIn := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF
  have h1 : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t.1)
      encIn (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    ComputableInPolyTime.fst _ _
  have hd3 : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t.1.1.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp h1)
  have hn : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t.2.numVars)
      encIn encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t.2.clauses.length)
      encIn encUnary := by fun_prop
  have hD : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)) encIn encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn) hm)
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_add' hd3 (ComputableInPolyTime.const 1))
  have harg : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        (t.1.1.1 + 2, (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)))
      encIn (encPair encUnary encUnary) :=
    ComputableInPolyTime.pair
      (ComputableInPolyTime.unary_add' hd3 (ComputableInPolyTime.const 2)) hD
  have hid : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF => t) encIn encIn := by fun_prop
  have hres : ComputableInPolyTime
      (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
        (((fun x : ℕ × ℕ => etHomPivotDegs p x.1 x.2) ∘
          (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
            (t.1.1.1 + 2, (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)))) t,
          t))
      encIn (encPair (encPair encUnary encUnary) encIn) :=
    ComputableInPolyTime.pair
      ((computableInPolyTime_etHomPivotDegs p).comp harg) hid
  have heq : (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
      (((fun x : ℕ × ℕ => etHomPivotDegs p x.1 x.2) ∘
        (fun t : ((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF =>
          (t.1.1.1 + 2, (3 * t.2.numVars + t.2.clauses.length + 1) * (t.1.1.1 + 1)))) t,
        t)) = etHomGapWithPiv p := by
    funext t
    simp only [etHomGapWithPiv, Function.comp_apply]
  exact heq ▸ hres

private theorem computableInPolyTime_etHomGapFromPiv (isChar2 : Bool) :
    ComputableInPolyTime (etHomGapFromPiv isChar2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF))
      (encPolyNatUnary ℤ encIntBin) := by
  unfold etHomGapFromPiv
  let encBase :=
    encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encNorm3CNF
  let encU := encPair (encPair encUnary encUnary) encBase
  have hpiv : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.1)
      encU (encPair encUnary encUnary) := ComputableInPolyTime.fst _ _
  have hbase : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2)
      encU encBase := ComputableInPolyTime.snd _ _
  have h1 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1)
      encU (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.fst _ _).comp hbase
  have h34 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1.1)
      encU (encPair encUnary encUnary) :=
    (ComputableInPolyTime.fst _ _).comp h1
  have h5s : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1.2)
      encU (encPair encUnary encUnary) :=
    (ComputableInPolyTime.snd _ _).comp h1
  have hd5 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1.2.1)
      encU encUnary := (ComputableInPolyTime.fst _ _).comp h5s
  have hs0 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.1.2.2)
      encU encUnary := (ComputableInPolyTime.snd _ _).comp h5s
  have hψ : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => u.2.2)
      encU encNorm3CNF := (ComputableInPolyTime.snd _ _).comp hbase
  have h1234 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => (u.1, u.2.1.1))
      encU (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) :=
    ComputableInPolyTime.pair hpiv h34
  have h12345 : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) => ((u.1, u.2.1.1), u.2.1.2.1))
      encU (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary) :=
    ComputableInPolyTime.pair h1234 hd5
  have hpoly : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × Norm3CNF) =>
        etHomSparsePoly isChar2 u.1.1 u.1.2 u.2.1.1.1 u.2.1.1.2 u.2.1.2.1 u.2.2)
      encU (encSparsePolyUnary ℤ encIntBin) :=
    (computableInPolyTime_etHomSparsePoly isChar2).comp (ComputableInPolyTime.pair h12345 hψ)
  exact ComputableInPolyTime.pair hpoly (ComputableInPolyTime.unary_to_binary.comp hs0)

@[fun_prop]
theorem computableInPolyTime_etHomGapReduction (p K : ℕ) :
    ComputableInPolyTime (etHomGapReduction p K) encCNF (encPolyNatUnary ℤ encIntBin) :=
  (computableInPolyTime_etHomGapFromPiv (decide (p = 2))).comp
    ((computableInPolyTime_etHomGapWithPiv p).comp (computableInPolyTime_etHomGapBase p K))

end HomogeneousGap

/-- Properties of `etHomGapReduction` for any field `F` and `ε ∈ (0, 1/3)`. -/
private theorem etHomGapReduction_spec (F : Type*) [Field F] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3) {K : ℕ}
    (hK2 : 2 ≤ K) (hKε : (3 : ℝ) ≤ (3 * K : ℕ) * ε) (φ : CNF ℕ) :
    let x := etHomGapReduction (ringChar F) K φ
    x.1.IsCanonicalSparseRep F (Int.cast : ℤ → F) ∧
    (∃ d, (x.1.toMvPolynomial (Int.cast : ℤ → F)).IsHomogeneous d) ∧
    2 ≤ polySparsity (x.1.toMvPolynomial (Int.cast : ℤ → F)) ∧
    1 ≤ x.2 ∧
    (φ ∈ EUThreeSAT → x ∈ (HomogeneousGapETsparse F (Int.cast : ℤ → F) ε).yes) ∧
    (φ ∉ EUThreeSAT → x ∈ (HomogeneousGapETsparse F (Int.cast : ℤ → F) ε).no) := by
  dsimp only [etHomGapReduction, etHomGapFromPiv, etHomGapWithPiv, etHomGapBase]
  set p := ringChar F
  set ψ := normalize3CNF 1 φ
  have hwf : ψ.WellFormed 1 := normalize3CNF_wellFormed 1 φ
  set n := ψ.numVars
  set m := ψ.clauses.length
  set C := max 1 p
  set d₅ := roundToGoodDeg p ((16 * C * (n + m + 1)) ^ K)
  set d₄ := roundToGoodDeg p (m * (d₅ + 1) ^ 2 + 1)
  set d₃ := roundToGoodDeg p ((d₄ + 1) ^ 2)
  set D := (3 * n + m + 1) * (d₃ + 1)
  set piv := etHomPivotDegs p (d₃ + 2) D
  have hd5_ge : (16 * C * (n + m + 1)) ^ K ≤ d₅ := le_roundToGoodDeg p _
  have hd4_ge : m * (d₅ + 1) ^ 2 + 1 ≤ d₄ := le_roundToGoodDeg p _
  have hd3_ge : (d₄ + 1) ^ 2 ≤ d₃ := le_roundToGoodDeg p _
  have hd4_le : d₄ ≤ d₃ := by nlinarith
  have hd5_le : m ≠ 0 → 3 * d₅ ≤ d₃ := by
    intro hm0
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have h1 : (d₅ + 1) ^ 2 ≤ m * (d₅ + 1) ^ 2 := Nat.le_mul_of_pos_left _ hm1
    have hsq : d₅ ≤ d₅ ^ 2 := Nat.le_self_pow (by decide) d₅
    have h2 : 3 * d₅ ≤ (d₅ + 1) ^ 2 := by nlinarith
    omega
  have hd4_ub : d₄ ≤ C * (m * (d₅ + 1) ^ 2 + 2) :=
    roundToGoodDeg_le_max_mul p (m * (d₅ + 1) ^ 2 + 1)
  have hg4 : GoodBinomDeg F d₄ := goodBinomDeg_roundToGoodDeg F _
  have hg5 : GoodBinomDeg F d₅ := goodBinomDeg_roundToGoodDeg F _
  have hchar : if decide (p = 2) then (2 : F) = 0 else (2 : F) ≠ 0 := by
    by_cases hp2 : p = 2
    · simp only [hp2, decide_true, ↓reduceIte]
      have hcp : CharP F 2 := hp2 ▸ ringChar.charP F
      exact CharP.cast_eq_zero F 2
    · simp only [hp2, decide_false, Bool.false_eq_true, ↓reduceIte]
      intro h2
      have hdvd : p ∣ 2 := (ringChar.spec F 2).1 (by simpa using h2)
      rcases CharP.char_is_prime_or_zero F p with hp | hp0
      · exact hp2 ((Nat.dvd_prime Nat.prime_two).1 hdvd |>.resolve_left hp.ne_one)
      · rw [hp0] at hdvd; norm_num at hdvd
  have hsp_bds := etHomPoly_sparsity_bounds (F := F) (isChar2 := decide (p = 2)) (d₁ := piv.1)
    (d₂ := piv.2) (d₃ := d₃) hwf hg4 hg5
  have hs_lo : (d₅ + 1) ^ 3 ≤
      polySparsity (etHomPoly (R := F) (decide (p = 2)) piv.1 piv.2 d₃ d₄ d₅ ψ hwf.2.2.1) := by
    cases h2 : decide (p = 2)
    · rw [hsp_bds.1 h2]
      have hm1 : 1 ≤ ψ.clauses.length := hwf.2.1
      have : (d₅ + 1) ^ 3 ≤ ψ.clauses.length * (d₅ + 1) ^ 3 := Nat.le_mul_of_pos_left _ hm1
      omega
    · have := (hsp_bds.2 h2).1; omega
  have hs_hi : polySparsity (etHomPoly (R := F) (decide (p = 2)) piv.1 piv.2 d₃ d₄ d₅ ψ hwf.2.2.1) ≤
      1 + n * (2 * d₄ + 3) + m * (d₅ + 1) ^ 3 := by
    cases h2 : decide (p = 2)
    · rw [hsp_bds.1 h2]
    · have h2le := (hsp_bds.2 h2).2
      have hnd : ψ.numVars * (d₄ + 3) ≤ ψ.numVars * (2 * d₄ + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [n, m]; omega
  have hgap := gap_sparsity_bound hε0 hε3 hK2 hKε (le_max_left 1 p) hwf.1 hwf.2.1 hd5_ge hd4_ub
    rfl hs_lo hs_hi
  have heval := toMvPolynomial_etHomSparsePoly (R := F) (decide (p = 2)) piv.1 piv.2 d₃ d₄ d₅
    ψ hwf.2.2.1
  have hhom : ∃ d, (etHomPoly (R := F) (decide (p = 2)) piv.1 piv.2 d₃ d₄ d₅ ψ
      hwf.2.2.1).IsHomogeneous d :=
    ⟨_, etHomPoly_isHomogeneous (decide (p = 2)) hwf.2.2.1 hd4_le hd5_le⟩
  have hd5_max : max 1 m ≤ d₅ := by
    have h1C : 1 ≤ C := le_max_left 1 p
    have hB_pos : 1 ≤ 16 * C * (n + m + 1) := by
      have : 1 ≤ n + m + 1 := by omega
      exact Nat.mul_pos (by omega) this
    have hB : 16 * C * (n + m + 1) ≤ d₅ := by
      calc 16 * C * (n + m + 1) = (16 * C * (n + m + 1)) ^ 1 := (pow_one _).symm
        _ ≤ (16 * C * (n + m + 1)) ^ K := Nat.pow_le_pow_right hB_pos (by omega)
        _ ≤ d₅ := hd5_ge
    have hm_le : m ≤ 16 * C * (n + m + 1) := by
      calc m ≤ n + m + 1 := by omega
        _ = 1 * (n + m + 1) := (one_mul _).symm
        _ ≤ (16 * C) * (n + m + 1) := Nat.mul_le_mul_right _ (by omega)
    exact max_le (hB_pos.trans hB) (hm_le.trans hB)
  refine ⟨isCanonicalSparseRep_etHomSparsePoly hwf.2.2.1 hg4 hg5,
    heval ▸ hhom, heval ▸ hgap.2.2.1, hgap.2.2.2, ?_, ?_⟩
  · intro hsat
    rw [mem_HomogeneousGapETsparse_yes_iff, mem_GapETsparse_yes_iff, heval]
    refine ⟨?_, hhom⟩
    have hsat' : ψ.Satisfiable := (normalize3CNF_satisfiable_iff 1 φ).2 hsat
    obtain ⟨u, hu⟩ := hsat'
    have hle : sparseOrbitComplexity
        (etHomPoly (R := F) (decide (p = 2)) piv.1 piv.2 d₃ d₄ d₅ ψ hwf.2.2.1) ≤
        etTargetS n m d₄ d₅ := by
      rw [sparseOrbitComplexity_le_iff]
      refine ⟨etHomFwdMatrix (decide (p = 2)) u, 0, ?_, ?_⟩
      · change IsUnit (etHomFwdMatrix (F := F) (decide (p = 2)) u).det
        rw [etHomFwdMatrix_det]; exact isUnit_one
      · rw [affineSubst_zero_eq_linearSubst]
        exact etHom_fwd_sparsity_le hwf.2.2.1 hchar hd4_le hd5_le hg4 hg5 hu
    exact_mod_cast hle
  · intro hno
    rw [mem_HomogeneousGapETsparse_no_iff, mem_GapETsparse_no_iff, heval]
    have hunsat : ¬ ψ.Satisfiable := fun h => hno ((normalize3CNF_satisfiable_iff 1 φ).1 h)
    have hge_nat : (d₅ + 1) ^ 3 ≤
        sparseOrbitComplexity
          (etHomPoly (R := F) (decide (p = 2)) piv.1 piv.2 d₃ d₄ d₅ ψ hwf.2.2.1) := by
      rw [le_sparseOrbitComplexity_iff]
      intro A b hA
      exact etHom_unsat_gap hwf hunsat hchar hd5_max hg5 hA b
    exact ⟨⟨hgap.1.trans (by exact_mod_cast hge_nat), hgap.2.1⟩, hhom⟩

/-- **Theorem 2(2) (`Results.tex:37-41`, `Theorem: gap ETSparse NP-hard`)**: for every field `F`
and every constant `ε ∈ (0, 1/3)`, the homogeneous promise problem
`HomogeneousGapETsparse F Int.cast ε` is NP-hard. -/
theorem theorem_gapETsparse_npHard_homog (F : Type*) [Field F] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3) :
    PromiseProblem.NPHard (encPolyNatUnary ℤ encIntBin)
      (HomogeneousGapETsparse F (Int.cast : ℤ → F) ε) := by
  obtain ⟨K, hK2, hKε⟩ := exists_gapExponent hε0
  refine promiseNPHard_of_EUThreeSAT ⟨etHomGapReduction (ringChar F) K,
    computableInPolyTime_etHomGapReduction (ringChar F) K, ?_, ?_⟩
  · intro φ hφ; exact (etHomGapReduction_spec F hε0 hε3 hK2 hKε φ).2.2.2.2.1 hφ
  · intro φ hφ; exact (etHomGapReduction_spec F hε0 hε3 hK2 hKε φ).2.2.2.2.2 hφ

/-- **Corollary 1.1(2) (`Results.tex:46-49`)**: for every field `F` and every `ε ∈ (0, 1/3)`,
even a polynomial-time `s^(1/3 - ε)`-approximation algorithm for `sparseOrbitComplexity` restricted
to homogeneous sparse polynomials implies `P = NP`. -/
theorem corollary_sparseOrbitComplexity_approx_npHard_homog (F : Type*) [Field F] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < (1 : ℝ) / 3)
    (alg : SparsePoly ℤ → ℕ)
    (halg_pt : ComputableInPolyTime alg encIntSparsePolyUnary encNat)
    (halg_approx : ∀ p : SparsePoly ℤ,
      (∃ d, (p.toMvPolynomial (Int.cast : ℤ → F)).IsHomogeneous d) →
      (sparseOrbitComplexity (p.toMvPolynomial (Int.cast : ℤ → F)) : ℝ) ≤ (alg p : ℝ) ∧
      (alg p : ℝ) ≤
        ((polySparsity (p.toMvPolynomial (Int.cast : ℤ → F)) : ℝ) ^ ((1 : ℝ) / 3 - ε)) *
          (sparseOrbitComplexity (p.toMvPolynomial (Int.cast : ℤ → F)) : ℝ)) :
    ∀ (α : Type) (enc : α ↪ List Bool), P enc = NP enc := by
  classical
  let ε' : ℝ := ε / 2
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'3 : ε' < (1 : ℝ) / 3 := by dsimp only [ε']; linarith
  obtain ⟨K, hK2, hKε'⟩ := exists_gapExponent hε'0
  let opt' : SparsePoly ℤ → ℕ := fun p =>
    if ∃ d, (p.toMvPolynomial (Int.cast : ℤ → F)).IsHomogeneous d then
      sparseOrbitComplexity (p.toMvPolynomial (Int.cast : ℤ → F))
    else alg p
  have halg_approx' : IsMinApprox opt'
      (fun p => (polySparsity (p.toMvPolynomial (Int.cast : ℤ → F)) : ℝ) ^ ((1 : ℝ) / 3 - ε))
      alg := by
    rw [isMinApprox_iff]
    intro p
    dsimp only [opt']
    split_ifs with hhom
    · exact halg_approx p hhom
    · refine ⟨le_rfl, ?_⟩
      by_cases hp0 : polySparsity (p.toMvPolynomial (Int.cast : ℤ → F)) = 0
      · have hhom0 : (p.toMvPolynomial (Int.cast : ℤ → F)).IsHomogeneous 0 := by
          have hpz : p.toMvPolynomial (Int.cast : ℤ → F) = 0 := by
            by_contra hne
            have := polySparsity_pos_iff.2 hne
            omega
          rw [hpz]; exact MvPolynomial.isHomogeneous_zero _ F 0
        exact absurd ⟨0, hhom0⟩ hhom
      · have hge1 : (1 : ℝ) ≤ (polySparsity (p.toMvPolynomial (Int.cast : ℤ → F)) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hp0
        have hr1 : (1 : ℝ) ≤
            (polySparsity (p.toMvPolynomial (Int.cast : ℤ → F)) : ℝ) ^ ((1 : ℝ) / 3 - ε) :=
          Real.one_le_rpow hge1 (by linarith)
        nlinarith [Nat.cast_nonneg (α := ℝ) (alg p)]
  refine P_eq_NP_of_isMinApprox_of_canonicalGapReduction (Int.cast : ℤ → F) opt'
    (ε' := ε') (by dsimp only [ε']; linarith) hε3
    (etHomGapReduction (ringChar F) K)
    (computableInPolyTime_etHomGapReduction (ringChar F) K)
    (fun φ => (etHomGapReduction_spec F hε'0 hε'3 hK2 hKε' φ).1)
    (fun φ => (etHomGapReduction_spec F hε'0 hε'3 hK2 hKε' φ).2.2.1)
    (fun φ => (etHomGapReduction_spec F hε'0 hε'3 hK2 hKε' φ).2.2.2.1)
    (fun φ hφ => by
      have hsp := etHomGapReduction_spec F hε'0 hε'3 hK2 hKε' φ
      have hy := hsp.2.2.2.2.1 hφ
      rw [mem_HomogeneousGapETsparse_yes_iff, mem_GapETsparse_yes_iff] at hy
      dsimp only [opt']; simp only [hsp.2.1, ↓reduceIte]
      exact_mod_cast hy.1)
    (fun φ hφ => by
      have hsp := etHomGapReduction_spec F hε'0 hε'3 hK2 hKε' φ
      have hn := hsp.2.2.2.2.2 hφ
      rw [mem_HomogeneousGapETsparse_no_iff, mem_GapETsparse_no_iff] at hn
      dsimp only [opt']; simp only [hsp.2.1, ↓reduceIte]
      exact hn.1.1)
    alg halg_pt halg_approx'

/-- Unconditional non-degenerate witness for Theorems 2(1) and 2(2): for `ε = 1/6` over `ℚ` and
`ZMod 2`, both `GapETsparse` and `HomogeneousGapETsparse` have genuine yes- and no-instances
produced by the gap reductions. -/
theorem witness_gapETsparse :
    (∃ K, etAffGapReduction (ringChar ℚ) K [[(0, true), (1, true), (2, true)]] ∈
        (GapETsparse ℚ (Int.cast : ℤ → ℚ) ((1 : ℝ) / 6)).yes ∧
      etAffGapReduction (ringChar ℚ) K [[(0, true)]] ∈
        (GapETsparse ℚ (Int.cast : ℤ → ℚ) ((1 : ℝ) / 6)).no) ∧
    (∃ K, etHomGapReduction (ringChar (ZMod 2)) K [[(0, true), (1, true), (2, true)]] ∈
        (HomogeneousGapETsparse (ZMod 2) (Int.cast : ℤ → ZMod 2) ((1 : ℝ) / 6)).yes ∧
      etHomGapReduction (ringChar (ZMod 2)) K [[(0, true)]] ∈
        (HomogeneousGapETsparse (ZMod 2) (Int.cast : ℤ → ZMod 2) ((1 : ℝ) / 6)).no) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsat : ([[(0, true), (1, true), (2, true)]] : CNF ℕ) ∈ EUThreeSAT := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases List.mem_singleton.1 hc with rfl
      rw [Clause.isExactThreeDistinct_iff]
      exact ⟨(0, true), (1, true), (2, true), rfl, by decide, by decide, by decide⟩
    · refine ⟨fun _ => true, ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc; rcases List.mem_singleton.1 hc with rfl
      rw [Clause.eval_eq_true_iff]; exact ⟨(0, true), by simp, rfl⟩
  have hunsat : ([[(0, true)]] : CNF ℕ) ∉ EUThreeSAT := by
    intro h
    have hc := h.1 [(0, true)] (by simp)
    rw [Clause.isExactThreeDistinct_iff] at hc
    rcases hc with ⟨a, b, d, heq, _⟩; cases heq
  obtain ⟨K, hK2, hKε⟩ := exists_gapExponent (show (0 : ℝ) < (1 : ℝ) / 6 by norm_num)
  refine ⟨⟨K, (etAffGapReduction_spec ℚ (by norm_num) (by norm_num) hK2 hKε _).2.2.2.1 hsat,
      (etAffGapReduction_spec ℚ (by norm_num) (by norm_num) hK2 hKε _).2.2.2.2 hunsat⟩,
    ⟨K, (etHomGapReduction_spec (ZMod 2) (by norm_num) (by norm_num) hK2 hKε _).2.2.2.2.1 hsat,
      (etHomGapReduction_spec (ZMod 2) (by norm_num) (by norm_num) hK2 hKε _).2.2.2.2.2 hunsat⟩⟩

end Papers.arxiv_2410_12251
