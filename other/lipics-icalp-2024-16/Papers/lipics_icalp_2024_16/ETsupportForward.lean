module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_16.ETsupport

import Mathlib.Tactic.Ring

/-!
# Forward Completeness for `etSuppPoly` (Proposition 49)

This module proves the forward direction (Proposition 49) of the Section 5 reduction from
`lipics-icalp-2024-16`:

* Invertible linear transform `supForwardMatrix F σ n u` fixing `z_t, x_i` and shifting
  `y_i ↦ y_i + (if u i then 0 else 1) * x_i`.
* `etSuppPoly_forward`: if `u` satisfies `ψ`, then
  `polySupport (linearSubst (supForwardMatrix F σ ψ.numVars u).1 (etSuppPoly F σ ψ)) ≤ σ`.
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib Cslib.Complexity MvPolynomial

/-! ### Forward Completeness (Proposition 49) -/

section Forward

/-- Invertible linear map `A_u` for Proposition 49:
`z_t ↦ z_t`, `x_i ↦ x_i`, and `y_i ↦ y_i + (if u i then 0 else 1) * x_i`. -/
@[expose] noncomputable def supForwardMatrix (F : Type*) [Field F] (σ n : ℕ) (u : ℕ → Bool) :
    Matrix.GeneralLinearGroup (Fin (supNumVars σ n)) F :=
  let N : Matrix (Fin (supNumVars σ n)) (Fin (supNumVars σ n)) F :=
    fun r c ↦
      if (σ - 5) + n ≤ r.1 ∧ r.1 - n = c.1 ∧ (σ - 5) ≤ c.1 ∧ c.1 < (σ - 5) + n ∧
          u (c.1 - (σ - 5)) = false
      then 1 else 0
  have hNN : N * N = 0 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only [N]
    split_ifs with h1 h2
    · exfalso; omega
    · simp
    · simp
    · simp
  let M : Matrix (Fin (supNumVars σ n)) (Fin (supNumVars σ n)) F := 1 + N
  let Minv : Matrix (Fin (supNumVars σ n)) (Fin (supNumVars σ n)) F := 1 - N
  have h12 : M * Minv = 1 := by
    calc (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
      _ = 1 := by simp [hNN]
  have h21 : Minv * M = 1 := by
    calc (1 - N) * (1 + N) = 1 - N * N := by noncomm_ring
      _ = 1 := by simp [hNN]
  ⟨M, Minv, h12, h21⟩

/-- Matrix entries of `supForwardMatrix F σ n u`. -/
private theorem supForwardMatrix_apply (F : Type*) [Field F] (σ n : ℕ) (u : ℕ → Bool)
    (r c : Fin (supNumVars σ n)) :
    (supForwardMatrix F σ n u).1 r c =
      (if r = c then (1 : F) else 0) +
      (if (σ - 5) + n ≤ r.1 ∧ r.1 - n = c.1 ∧ (σ - 5) ≤ c.1 ∧ c.1 < (σ - 5) + n ∧
          u (c.1 - (σ - 5)) = false then 1 else 0) := by
  unfold supForwardMatrix
  change (1 : Matrix (Fin (supNumVars σ n)) (Fin (supNumVars σ n)) F) r c + _ = _
  rw [Matrix.one_apply]

/-- Action of `supForwardMatrix F σ n u` on `supVarZ`, `supVarX`, `supVarY`, and `supVarZX`. -/
theorem linearSubst_supForwardMatrix_var (F : Type*) [Field F] (σ n : ℕ) (u : ℕ → Bool) :
    (∀ t : Fin (σ - 5),
      linearSubst (supForwardMatrix F σ n u).1 (X (supVarZ σ n t)) = X (supVarZ σ n t)) ∧
    (∀ i : Fin n,
      linearSubst (supForwardMatrix F σ n u).1 (X (supVarX σ n i)) = X (supVarX σ n i)) ∧
    (∀ i : Fin n,
      linearSubst (supForwardMatrix F σ n u).1 (X (supVarY σ n i)) =
        X (supVarY σ n i) + C (if u i.1 then (0 : F) else 1) * X (supVarX σ n i)) ∧
    (∀ j : Fin ((σ - 5) + n),
      linearSubst (supForwardMatrix F σ n u).1 (X (supVarZX σ n j)) = X (supVarZX σ n j)) := by
  have hzero_if : ∀ {P : Prop} [Decidable P], ¬ P → (if P then (1 : F) else 0) = 0 :=
    fun h ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp h
  have hzx : ∀ r : Fin (supNumVars σ n), r.1 < (σ - 5) + n →
      linearSubst (supForwardMatrix F σ n u).1 (X r) = X r := by
    intro r hr
    simp_rw [linearSubst, aeval_X, supForwardMatrix_apply]
    rw [Finset.sum_eq_single r]
    · have hnot : ¬ ((σ - 5) + n ≤ r.1 ∧ r.1 - n = r.1 ∧ (σ - 5) ≤ r.1 ∧
          r.1 < (σ - 5) + n ∧ u (r.1 - (σ - 5)) = false) := by omega
      rw [hzero_if hnot]; simp
    · intro c _ hcr
      have hne : r ≠ c := hcr.symm
      have hnot : ¬ ((σ - 5) + n ≤ r.1 ∧ r.1 - n = c.1 ∧ (σ - 5) ≤ c.1 ∧
          c.1 < (σ - 5) + n ∧ u (c.1 - (σ - 5)) = false) := by omega
      rw [hzero_if hnot]; simp [hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  refine ⟨fun t ↦ hzx _ (by simp only [supVarZ_val]; omega),
    fun i ↦ hzx _ (by simp only [supVarX_val]; omega),
    ?_, fun j ↦ hzx _ (by simp only [supVarZX_val]; omega)⟩
  intro i
  simp_rw [linearSubst, aeval_X, supForwardMatrix_apply]
  by_cases hui : u i.1 = false
  · have hne : supVarX σ n i ≠ supVarY σ n i := supVarX_ne_supVarY i i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (supVarY σ n i)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (supVarX σ n i)⟩)]
    have hself : (if supVarY σ n i = supVarY σ n i then (1 : F) else 0) +
        (if (σ - 5) + n ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 - n = (supVarY σ n i).1 ∧
          (σ - 5) ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 < (σ - 5) + n ∧
          u ((supVarY σ n i).1 - (σ - 5)) = false then 1 else 0) = 1 := by
      have hnot : ¬ ((σ - 5) + n ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 - n = (supVarY σ n i).1 ∧
          (σ - 5) ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 < (σ - 5) + n ∧
          u ((supVarY σ n i).1 - (σ - 5)) = false) := by simp only [supVarY_val]; omega
      rw [hzero_if hnot]; simp
    have hxi : (if supVarY σ n i = supVarX σ n i then (1 : F) else 0) +
        (if (σ - 5) + n ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 - n = (supVarX σ n i).1 ∧
          (σ - 5) ≤ (supVarX σ n i).1 ∧ (supVarX σ n i).1 < (σ - 5) + n ∧
          u ((supVarX σ n i).1 - (σ - 5)) = false then 1 else 0) = 1 := by
      have hcond : (σ - 5) + n ≤ (supVarY σ n i).1 ∧
          (supVarY σ n i).1 - n = (supVarX σ n i).1 ∧
          (σ - 5) ≤ (supVarX σ n i).1 ∧ (supVarX σ n i).1 < (σ - 5) + n ∧
          u ((supVarX σ n i).1 - (σ - 5)) = false := by
        refine ⟨by simp only [supVarY_val]; omega, by simp only [supVarY_val, supVarX_val]; omega,
          by simp only [supVarX_val]; omega, by simp only [supVarX_val]; omega, ?_⟩
        simpa [supVarX_val, Nat.add_sub_cancel_left] using hui
      have h0 : (if supVarY σ n i = supVarX σ n i then (1 : F) else 0) = 0 := by simp [hne.symm]
      have h1 : (if (σ - 5) + n ≤ (supVarY σ n i).1 ∧
          (supVarY σ n i).1 - n = (supVarX σ n i).1 ∧
          (σ - 5) ≤ (supVarX σ n i).1 ∧ (supVarX σ n i).1 < (σ - 5) + n ∧
          u ((supVarX σ n i).1 - (σ - 5)) = false then (1 : F) else 0) = 1 :=
        ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn
      rw [h0, h1, zero_add]
    have hrest : ∑ c ∈ (Finset.univ.erase (supVarY σ n i)).erase (supVarX σ n i),
        C ((if supVarY σ n i = c then (1 : F) else 0) +
          (if (σ - 5) + n ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 - n = c.1 ∧
            (σ - 5) ≤ c.1 ∧ c.1 < (σ - 5) + n ∧ u (c.1 - (σ - 5)) = false
          then 1 else 0)) * X c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hcx : c ≠ supVarX σ n i := (Finset.mem_erase.mp hc).1
      have hcy : c ≠ supVarY σ n i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hnot : ¬ ((σ - 5) + n ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 - n = c.1 ∧
          (σ - 5) ≤ c.1 ∧ c.1 < (σ - 5) + n ∧ u (c.1 - (σ - 5)) = false) := by
        intro ⟨_, hsub, _, _, _⟩
        exact hcx (Fin.ext (by simp only [supVarY_val, supVarX_val] at *; omega))
      rw [hzero_if hnot]; simp [hcy.symm]
    rw [hself, hxi, hrest, map_one, one_mul, one_mul, add_zero]
    simp only [hui, Bool.false_eq_true, ↓reduceIte, map_one, one_mul]
  · have hut : u i.1 = true := Bool.eq_true_of_not_eq_false hui
    simp only [hut, ↓reduceIte, map_zero, zero_mul, add_zero]
    rw [Finset.sum_eq_single (supVarY σ n i)]
    · have hnot : ¬ ((σ - 5) + n ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 - n = (supVarY σ n i).1 ∧
          (σ - 5) ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 < (σ - 5) + n ∧
          u ((supVarY σ n i).1 - (σ - 5)) = false) := by simp only [supVarY_val]; omega
      rw [hzero_if hnot]; simp
    · intro c _ hcy
      have hnot : ¬ ((σ - 5) + n ≤ (supVarY σ n i).1 ∧ (supVarY σ n i).1 - n = c.1 ∧
          (σ - 5) ≤ c.1 ∧ c.1 < (σ - 5) + n ∧ u (c.1 - (σ - 5)) = false) := by
        intro ⟨_, hsub, _, hlt, hu_f⟩
        have hce : c.1 - (σ - 5) = i.1 := by simp only [supVarY_val] at *; omega
        rw [hce, hut] at hu_f
        cases hu_f
      rw [hzero_if hnot]; simp [hcy.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Proposition 49 (Forward Direction): if `u` satisfies `ψ`, then
`linearSubst (supForwardMatrix F σ ψ.numVars u).1 (etSuppPoly F σ ψ)` has polynomial support at
most `σ`. -/
theorem etSuppPoly_forward (F : Type*) [Field F] {σ : ℕ} {ψ : Normalized3CNF}
    (hσ : 6 ≤ σ) (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F)
    (hwf : ψ.WellFormed 3) {u : ℕ → Bool} (hu : ψ.eval u = true) :
    polySupport (linearSubst (supForwardMatrix F σ ψ.numVars u).1 (etSuppPoly F σ ψ)) ≤ σ := by
  rw [polySupport_linearSubst_etSuppPoly_eq F hσ hchar]
  refine Finset.sup_le fun idx hidx ↦ ?_
  rw [Finset.mem_range] at hidx
  rw [etSuppTerm_spec]
  obtain ⟨hzA, hxA, hyA, hzxA⟩ := linearSubst_supForwardMatrix_var F σ ψ.numVars u
  split_ifs with h1 h2
  · have hc_mem : ψ.clauses.getD idx ⟨(0, false), (0, false), (0, false)⟩ ∈ ψ.clauses := by
      rw [list_getD_eq_getElem _ _ _ h1]
      exact List.getElem_mem h1
    have hc_wf := hwf.2.2.2.1 _ hc_mem
    have hc_eval : (ψ.clauses.getD idx ⟨(0, false), (0, false), (0, false)⟩).eval u = true := by
      rw [Normalized3CNF.eval_spec, List.all_eq_true] at hu
      exact hu _ hc_mem
    set c := ψ.clauses.getD idx ⟨(0, false), (0, false), (0, false)⟩
    have hn0 : ψ.numVars ≠ 0 := by have := hwf.2.1; omega
    let j1 : Fin ψ.numVars := ⟨c.l1.1, hc_wf.1⟩
    let j2 : Fin ψ.numVars := ⟨c.l2.1, hc_wf.2.1⟩
    let j3 : Fin ψ.numVars := ⟨c.l3.1, hc_wf.2.2.1⟩
    have hlit : ∀ (l : ℕ × Bool) (hlt : l.1 < ψ.numVars),
        let j : Fin ψ.numVars := ⟨l.1, hlt⟩
        let lf := (X (supVarY σ ψ.numVars j) -
          C (if l.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j) : MvPolynomial _ F)
        (linearSubst (supForwardMatrix F σ ψ.numVars u).1 lf).vars ⊆
          (if u l.1 == l.2 then {supVarY σ ψ.numVars j}
          else {supVarY σ ψ.numVars j, supVarX σ ψ.numVars j}) := by
      intro l hlt j lf
      dsimp only [lf]
      rw [map_sub, map_mul, show linearSubst (supForwardMatrix F σ ψ.numVars u).1
          (C (if l.2 then (0 : F) else 1)) = C (if l.2 then (0 : F) else 1) from
          by simp [linearSubst],
        hyA, hxA]
      by_cases hsat : (u l.1 == l.2) = true
      · simp only [hsat, ↓reduceIte]
        have heq_coef : (if u l.1 then (0 : F) else 1) = (if l.2 then (0 : F) else 1) := by
          rcases b : l.2 with _ | _ <;> rcases ub : u l.1 with _ | _ <;> simp_all
        have hlin_eq : X (supVarY σ ψ.numVars j) + C (if u j.1 then (0 : F) else 1) *
            X (supVarX σ ψ.numVars j) -
            C (if l.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j) =
            X (supVarY σ ψ.numVars j) := by
          change X (supVarY σ ψ.numVars j) + C (if u l.1 then (0 : F) else 1) * _ - _ = _
          rw [heq_coef]; ring
        rw [hlin_eq]
        exact vars_X.subset
      · simp only [Bool.eq_false_iff.mpr hsat, Bool.false_eq_true, ↓reduceIte]
        rw [sub_eq_add_neg]
        refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
        · refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
          · exact vars_X.subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
          · refine (vars_mul _ _).trans (Finset.union_subset (by rw [vars_C]; simp) ?_)
            exact vars_X.subset.trans (by simp [Finset.subset_iff])
        · refine (vars_neg _).subset.trans ((vars_mul _ _).trans (Finset.union_subset ?_ ?_))
          · rw [vars_C]; simp
          · exact vars_X.subset.trans (by simp [Finset.subset_iff])
    have hsat_disj : (u c.l1.1 == c.l1.2) = true ∨ (u c.l2.1 == c.l2.2) = true ∨
        (u c.l3.1 == c.l3.2) = true := by
      rw [Clause3.eval_spec] at hc_eval
      cases h1' : (u c.l1.1 == c.l1.2) <;> cases h2' : (u c.l2.1 == c.l2.2) <;>
        cases h3' : (u c.l3.1 == c.l3.2) <;> simp_all
    refine (polySupport_le_vars_card _).trans ?_
    have hcl_eq : supClausePoly F σ ψ idx c =
        ((X (supVarY σ ψ.numVars j1) -
            C (if c.l1.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j1)) *
          (X (supVarY σ ψ.numVars j2) -
            C (if c.l2.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j2)) *
          (X (supVarY σ ψ.numVars j3) -
            C (if c.l3.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j3))) ^ 2 *
          (∏ t : Fin (σ - 5), X (supVarZ σ ψ.numVars t)) ^ supExp (ringChar F) σ idx := by
      rw [supClausePoly_spec]
      simp only [hn0, ↓reduceDIte]
      have hj1' : (⟨min c.l1.1 (ψ.numVars - 1), by omega⟩ : Fin ψ.numVars) = j1 :=
        Fin.ext (Nat.min_eq_left (by omega))
      have hj2' : (⟨min c.l2.1 (ψ.numVars - 1), by omega⟩ : Fin ψ.numVars) = j2 :=
        Fin.ext (Nat.min_eq_left (by omega))
      have hj3' : (⟨min c.l3.1 (ψ.numVars - 1), by omega⟩ : Fin ψ.numVars) = j3 :=
        Fin.ext (Nat.min_eq_left (by omega))
      rw [hj1', hj2', hj3']
    rw [hcl_eq, map_mul, map_pow, map_mul, map_mul, map_pow, map_prod]
    have hz_id : (∏ t : Fin (σ - 5),
        linearSubst (supForwardMatrix F σ ψ.numVars u).1 (X (supVarZ σ ψ.numVars t))) =
        ∏ t : Fin (σ - 5), X (supVarZ σ ψ.numVars t) :=
      Finset.prod_congr rfl fun t _ ↦ hzA t
    rw [hz_id]
    refine (Finset.card_le_card (vars_mul _ _)).trans ((Finset.card_union_le _ _).trans ?_)
    have hz_card : ((∏ t : Fin (σ - 5),
        (X (supVarZ σ ψ.numVars t) : MvPolynomial _ F)) ^ supExp (ringChar F) σ idx).vars.card ≤
        σ - 5 := by
      refine (Finset.card_le_card (vars_pow _ _)).trans ?_
      have hz_sub : (∏ t : Fin (σ - 5),
          (X (supVarZ σ ψ.numVars t) : MvPolynomial _ F)).vars ⊆
          Finset.univ.image (supVarZ σ ψ.numVars) := by
        intro v hv
        have : ∀ S : Finset (Fin (σ - 5)),
            (∏ t ∈ S, (X (supVarZ σ ψ.numVars t) : MvPolynomial _ F)).vars ⊆
            S.image (supVarZ σ ψ.numVars) := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.image_insert]
            refine (vars_mul _ _).trans
              (Finset.union_subset ?_ (ih.trans (Finset.subset_insert _ _)))
            exact vars_X.subset.trans (by simp)
        exact this Finset.univ hv
      exact (Finset.card_le_card hz_sub).trans (Finset.card_image_le.trans (by simp))
    have hfac_card : (((linearSubst (supForwardMatrix F σ ψ.numVars u).1
          (X (supVarY σ ψ.numVars j1) -
            C (if c.l1.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j1)) *
        linearSubst (supForwardMatrix F σ ψ.numVars u).1
          (X (supVarY σ ψ.numVars j2) -
            C (if c.l2.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j2)) *
        linearSubst (supForwardMatrix F σ ψ.numVars u).1
          (X (supVarY σ ψ.numVars j3) -
            C (if c.l3.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars j3))) ^ 2)).vars.card ≤
        5 := by
      dsimp only [j1, j2, j3]
      refine (Finset.card_le_card (vars_pow _ _)).trans ?_
      refine (Finset.card_le_card (vars_mul _ _)).trans ((Finset.card_union_le _ _).trans ?_)
      refine Nat.le_trans (Nat.add_le_add_right
        ((Finset.card_le_card (vars_mul _ _)).trans (Finset.card_union_le _ _)) _) ?_
      have hcard_if : ∀ (b : Bool) (x y : Fin (supNumVars σ ψ.numVars)),
          (if b = true then ({x} : Finset _) else {x, y}).card ≤ if b then 1 else 2 :=
            fun b x y ↦ by cases b <;> [simpa using Finset.card_le_two; simp]
      have hcard_lit : ∀ (l : ℕ × Bool) (hlt : l.1 < ψ.numVars),
          (linearSubst (supForwardMatrix F σ ψ.numVars u).1
            (X (supVarY σ ψ.numVars ⟨l.1, hlt⟩) -
              C (if l.2 then (0 : F) else 1) * X (supVarX σ ψ.numVars ⟨l.1, hlt⟩))).vars.card ≤
            if u l.1 == l.2 then 1 else 2 := fun l hlt ↦
        (Finset.card_le_card (hlit l hlt)).trans (hcard_if _ _ _)
      have hle2 : ∀ b : Bool, (if b = true then 1 else 2) ≤ 2 := fun b ↦ by cases b <;> decide
      have hle1 : ∀ b : Bool, b = true → (if b = true then 1 else 2) = 1 :=
        fun b hb ↦ by simp [hb]
      have h1' := hcard_lit c.l1 hc_wf.1
      have h2' := hcard_lit c.l2 hc_wf.2.1
      have h3' := hcard_lit c.l3 hc_wf.2.2.1
      rcases hsat_disj with hs | hs | hs
      · have := h1'.trans_eq (hle1 _ hs)
        have := h2'.trans (hle2 _); have := h3'.trans (hle2 _); omega
      · have := h2'.trans_eq (hle1 _ hs)
        have := h1'.trans (hle2 _); have := h3'.trans (hle2 _); omega
      · have := h3'.trans_eq (hle1 _ hs)
        have := h1'.trans (hle2 _); have := h2'.trans (hle2 _); omega
    omega
  · have hmem : (supPList σ ψ.numVars).getD (idx - ψ.clauses.length) [] ∈ supPList σ ψ.numVars := by
      have hlt : idx - ψ.clauses.length < (supPList σ ψ.numVars).length := by omega
      rw [list_getD_eq_getElem _ _ _ hlt]; exact List.getElem_mem hlt
    obtain ⟨hlen, _, _⟩ := (mem_kSubsets _ _ _).mp hmem
    have hfix : linearSubst (supForwardMatrix F σ ψ.numVars u).1
        (supPPoly F σ ψ.numVars idx ((supPList σ ψ.numVars).getD (idx - ψ.clauses.length) [])) =
        supPPoly F σ ψ.numVars idx ((supPList σ ψ.numVars).getD (idx - ψ.clauses.length) []) := by
      rw [supPPoly_spec, map_pow]; congr 1
      have hl : ∀ l' : List ℕ, linearSubst (supForwardMatrix F σ ψ.numVars u).1
          (l'.map fun j ↦
            if h : j < (σ - 5) + ψ.numVars then X (supVarZX σ ψ.numVars ⟨j, h⟩)
            else (1 : MvPolynomial _ F)).prod =
          (l'.map fun j ↦
            if h : j < (σ - 5) + ψ.numVars then X (supVarZX σ ψ.numVars ⟨j, h⟩)
            else (1 : MvPolynomial _ F)).prod := fun l' ↦ by
        induction l' with
        | nil => simp
        | cons a tl ih =>
          rw [List.map_cons, List.prod_cons, map_mul, ih]; congr 1
          split_ifs <;> [exact hzxA _; simp]
      exact hl _
    rw [hfix]
    refine (polySupport_pow_le_vars_card _ _).trans ?_
    have hcard_l : ∀ (l' : List ℕ), ((l'.map fun j ↦
        if h : j < (σ - 5) + ψ.numVars then X (supVarZX σ ψ.numVars ⟨j, h⟩)
        else (1 : MvPolynomial (Fin (supNumVars σ ψ.numVars)) F)).prod).vars.card ≤
          l'.length := fun l' ↦ by
      induction l' with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons]
        refine (Finset.card_le_card (vars_mul _ _)).trans ((Finset.card_union_le _ _).trans ?_)
        split_ifs with ha
        · have : (X (supVarZX σ ψ.numVars ⟨a, ha⟩) : MvPolynomial _ F).vars.card ≤ 1 := by
            rw [vars_X]; simp
          omega
        · simp only [vars_one, Finset.card_empty, zero_add]; omega
    exact (hcard_l _).trans (by omega)
  · have hmem : (supQList σ ψ.numVars).getD
        (idx - (ψ.clauses.length + (supPList σ ψ.numVars).length)) [] ∈ supQList σ ψ.numVars := by
      have hlt : idx - (ψ.clauses.length + (supPList σ ψ.numVars).length) <
          (supQList σ ψ.numVars).length := by omega
      rw [list_getD_eq_getElem _ _ _ hlt]; exact List.getElem_mem hlt
    obtain ⟨hlen, _, _⟩ := (mem_kSubsets _ _ _).mp hmem
    rw [supQPoly_spec, map_pow]
    refine (polySupport_pow_le_vars_card _ _).trans ?_
    have hcard_l : ∀ (l' : List ℕ), (linearSubst (supForwardMatrix F σ ψ.numVars u).1
        ((l'.map fun i ↦
          if h : i < ψ.numVars then X (supVarX σ ψ.numVars ⟨i, h⟩) * X (supVarY σ ψ.numVars ⟨i, h⟩)
          else (1 : MvPolynomial _ F)).prod)).vars.card ≤ 2 * l'.length := fun l' ↦ by
      induction l' with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, Nat.mul_succ]
        refine (Finset.card_le_card (vars_mul _ _)).trans ((Finset.card_union_le _ _).trans ?_)
        split_ifs with ha
        · have h2 : (linearSubst (supForwardMatrix F σ ψ.numVars u).1
              (X (supVarX σ ψ.numVars ⟨a, ha⟩) * X (supVarY σ ψ.numVars ⟨a, ha⟩))).vars.card ≤
                2 := by
            rw [map_mul, hxA, hyA]
            refine (Finset.card_le_card (vars_mul _ _)).trans ?_
            have hx_sub : (X (supVarX σ ψ.numVars ⟨a, ha⟩) : MvPolynomial _ F).vars ⊆
                {supVarX σ ψ.numVars ⟨a, ha⟩, supVarY σ ψ.numVars ⟨a, ha⟩} :=
              vars_X.subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
            have hy_sub : (X (supVarY σ ψ.numVars ⟨a, ha⟩) +
                C (if u a then (0 : F) else 1) * X (supVarX σ ψ.numVars ⟨a, ha⟩) :
                MvPolynomial _ F).vars ⊆
                {supVarX σ ψ.numVars ⟨a, ha⟩, supVarY σ ψ.numVars ⟨a, ha⟩} := by
              refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
              · exact vars_X.subset.trans (by simp [Finset.subset_iff])
              · refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
                · rw [vars_C]; exact Finset.empty_subset _
                · exact vars_X.subset.trans
                    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
            exact (Finset.card_le_card (Finset.union_subset hx_sub hy_sub)).trans Finset.card_le_two
          omega
        · simp only [map_one, vars_one, Finset.card_empty, zero_add]; omega
    split_ifs with he hz
    · have h2q : 2 * qPairCount σ = σ := by
        have := two_mul_qPairCount (σ := σ); simpa [he] using this
      exact (hcard_l _).trans (by omega)
    · have h2q : 1 + 2 * qPairCount σ = σ := by
        have := two_mul_qPairCount (σ := σ); simp only [he, ↓reduceIte] at this; omega
      rw [map_mul, hzA]
      refine (Finset.card_le_card (vars_mul _ _)).trans ((Finset.card_union_le _ _).trans ?_)
      have hz1 : (X (supVarZ σ ψ.numVars ⟨0, hz⟩) : MvPolynomial _ F).vars.card ≤ 1 := by
        rw [vars_X]; simp
      have htl := hcard_l ((supQList σ ψ.numVars).getD
        (idx - (ψ.clauses.length + (supPList σ ψ.numVars).length)) [])
      omega
    · exact False.elim (by
        have hm : σ % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ he (Nat.even_iff.mpr h)
        omega)

end Forward

end Papers.lipics_icalp_2024_16
