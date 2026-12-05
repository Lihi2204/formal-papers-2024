module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G V Sumukha Bharadwaj, S Raja, "Randomized
   Black-Box PIT for Small Depth +-Regular Non-commutative Circuits", arXiv:2411.06569,
   https://arxiv.org/abs/2411.06569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06569.StepOneBlockBijection

import Mathlib.Algebra.BigOperators.Fin

/-!
# Step 1: Structured part `f̂`, spurious part `F`, and Claims `f-hat-form` & `f-hat-spurious`

This module formalizes Section 3.1 (`main.tex:613-645, 731-738`) of `arXiv:2411.06569`:

1. **Claim `f-hat-spurious`** (`main.tex:640-644`): exact decomposition `f' = f̂ + F` of the
   Step-1 substitution automaton output into its Case-1 structured part (`stepOneStructuredPart`)
   and Case-2 spurious part (`stepOneSpuriousPart`) (`claim_f_hat_spurious`).
2. Support disjointness of `f̂` and `F` for `s ≥ 3` (`stepOne_structured_spurious_disjoint`),
   yielding `f̂ ≠ 0 → f' ≠ 0` (`stepOne_output_ne_zero_of_structured_ne_zero`) and the backward
   direction `f = 0 → f' = 0` (`stepOne_output_zero`).
3. **Claim `f-hat-form`** (`main.tex:627-634`): for any `f = ∑ i, ∏ j, Q_{i,j}` with homogeneous
   factors of degree `D₁`, the structured part equals `∑ i, ∏ j, Q̂_{i,j}` (`claim_f_hat_form`).
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra Finset

/-! ### Part 1: Structured/spurious decomposition (`Claim f-hat-spurious`, `main.tex:640-644`) -/

/-- The Case-1 (structured) contribution of `stepOneAutomaton` on a word `l` (`main.tex:614`). -/
noncomputable def stepOneCaseOneWord (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (D₁ D₂ : ℕ) (l : List (Fin n)) : StepOneAlg K n s :=
  ∑ ρ : Fin l.length → StepOneKind,
    if stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩ ∧
        IsCaseOnePath D₁ D₂ (List.ofFn ρ) then
      stepOnePathMonomial K hs ⟨0, by omega⟩ l (List.ofFn ρ)
    else 0

/-- The Case-2 (spurious) contribution of `stepOneAutomaton` on a word `l` (`main.tex:614`). -/
noncomputable def stepOneCaseTwoWord (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (D₁ D₂ : ℕ) (l : List (Fin n)) : StepOneAlg K n s :=
  ∑ ρ : Fin l.length → StepOneKind,
    if stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩ ∧
        IsCaseTwoPath D₁ D₂ (List.ofFn ρ) then
      stepOnePathMonomial K hs ⟨0, by omega⟩ l (List.ofFn ρ)
    else 0

/-- Explicit path-sum formula for `stepOneCaseTwoWord`. -/
theorem stepOneCaseTwoWord_eq (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (D₁ D₂ : ℕ) (l : List (Fin n)) :
    stepOneCaseTwoWord K hs D₁ D₂ l =
      ∑ ρ : Fin l.length → StepOneKind,
        if stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩ ∧
            IsCaseTwoPath D₁ D₂ (List.ofFn ρ) then
          stepOnePathMonomial K hs ⟨0, by omega⟩ l (List.ofFn ρ)
        else 0 := by
  rw [stepOneCaseTwoWord]

/-- The structured polynomial `f̂` obtained from `f : FreeAlgebra K (Fin n)` (`main.tex:621`). -/
noncomputable def stepOneStructuredPart (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (D₁ D₂ : ℕ) (f : FreeAlgebra K (Fin n)) : StepOneAlg K n s :=
  ∑ w ∈ wordSupport f,
    (MvPolynomial.C (FreeAlgebra.coeff w f) : StepOneCoeff K n s) •
      stepOneCaseOneWord K hs D₁ D₂ w.toList

/-- The spurious polynomial `F` obtained from `f : FreeAlgebra K (Fin n)` (`main.tex:621`). -/
noncomputable def stepOneSpuriousPart (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (D₁ D₂ : ℕ) (f : FreeAlgebra K (Fin n)) : StepOneAlg K n s :=
  ∑ w ∈ wordSupport f,
    (MvPolynomial.C (FreeAlgebra.coeff w f) : StepOneCoeff K n s) •
      stepOneCaseTwoWord K hs D₁ D₂ w.toList

/-- Explicit word-support expansion of `stepOneSpuriousPart`. -/
theorem stepOneSpuriousPart_eq (K : Type*) [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (D₁ D₂ : ℕ) (f : FreeAlgebra K (Fin n)) :
    stepOneSpuriousPart K hs D₁ D₂ f =
      ∑ w ∈ wordSupport f,
        (MvPolynomial.C (FreeAlgebra.coeff w f) : StepOneCoeff K n s) •
          stepOneCaseTwoWord K hs D₁ D₂ w.toList := by
  rw [stepOneSpuriousPart]

/-- **Claim `f-hat-spurious`** (`main.tex:640-644`): for any non-commutative polynomial `f`,
the output `f'` of the Step-1 substitution automaton splits exactly as `f' = f̂ + F`. -/
theorem claim_f_hat_spurious {K : Type*} [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s)
    (D₁ D₂ : ℕ) (f : FreeAlgebra K (Fin n)) :
    (stepOneAutomaton K n s hs).output f =
      stepOneStructuredPart K hs D₁ D₂ f + stepOneSpuriousPart K hs D₁ D₂ f := by
  classical
  have hword : ∀ w : FreeMonoid (Fin n),
      (stepOneAutomaton K n s hs).output (FreeMonoid.lift (FreeAlgebra.ι K) w) =
        stepOneCaseOneWord K hs D₁ D₂ w.toList + stepOneCaseTwoWord K hs D₁ D₂ w.toList := by
    intro w
    rw [SubstitutionNFA.output_eq_sum, stepOneAutomaton_accept, stepOneAutomaton_start,
      Finset.sum_singleton, SubstitutionNFA.evalPoly_monomial]
    have he := stepOneAutomaton_evalWord (K := K) hs w.toList ⟨0, by omega⟩ ⟨s - 1, by omega⟩
    rw [FreeMonoid.ofList_toList] at he
    rw [he, stepOneCaseOneWord, stepOneCaseTwoWord, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases hrun : stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩
    · by_cases hc1 : IsCaseOnePath D₁ D₂ (List.ofFn ρ)
      · simp [hrun, hc1, isCaseTwoPath_iff]
      · simp [hrun, hc1, isCaseTwoPath_iff]
    · simp [hrun]
  conv_lhs => rw [freeAlgebra_eq_sum_monomials f]
  have hlin : ∀ (t : Finset (FreeMonoid (Fin n))) (c : FreeMonoid (Fin n) → K),
      (stepOneAutomaton K n s hs).output
        (∑ w ∈ t, c w • FreeMonoid.lift (FreeAlgebra.ι K) w) =
      ∑ w ∈ t, (MvPolynomial.C (c w) : StepOneCoeff K n s) •
        (stepOneAutomaton K n s hs).output (FreeMonoid.lift (FreeAlgebra.ι K) w) := by
    intro t c
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, SubstitutionNFA.output_add, SubstitutionNFA.output_smul, ih,
        Finset.sum_insert ha, ← algebraMap_smul (StepOneCoeff K n s)]
      rfl
  rw [hlin, stepOneStructuredPart, stepOneSpuriousPart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hword w, smul_add]

/-- **Backward direction of `fhat-spurious-non-zero`** (`main.tex:738`): `f = 0 → f' = 0`. -/
theorem stepOne_output_zero {K : Type*} [CommSemiring K] {n s : ℕ} (hs : 2 ≤ s) :
    (stepOneAutomaton K n s hs).output (0 : FreeAlgebra K (Fin n)) = 0 :=
  SubstitutionNFA.output_zero _

/-- **Support disjointness of `f̂` and `F`** (`main.tex:734-737`): for any homogeneous polynomial
`f` of degree `D₁ * D₂` (`D₁ > 0`, `s ≥ 3`), the structured part `f̂` and spurious part `F` have
completely disjoint `ξ`-word supports. -/
theorem stepOne_structured_spurious_disjoint {K : Type*} [CommSemiring K] {n s D₁ D₂ : ℕ}
    (hs : 3 ≤ s) (hD₁ : 0 < D₁) {f : FreeAlgebra K (Fin n)}
    (hf : f.IsHomogeneous (D₁ * D₂)) (w : FreeMonoid (Fin s))
    (h1 : FreeAlgebra.coeff w (stepOneStructuredPart K (Nat.le_of_succ_le hs) D₁ D₂ f) ≠ 0) :
    FreeAlgebra.coeff w (stepOneSpuriousPart K (Nat.le_of_succ_le hs) D₁ D₂ f) = 0 := by
  classical
  have hs2 : 2 ≤ s := Nat.le_of_succ_le hs
  rw [stepOneStructuredPart, map_sum] at h1
  obtain ⟨u₁, hu₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [map_smul, smul_eq_mul] at hne₁
  have hcw₁ := right_ne_zero_of_mul hne₁
  rw [stepOneCaseOneWord, map_sum] at hcw₁
  obtain ⟨ρ₁, _, hρ₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcw₁
  have hρ₁_cond : stepOneRunState hs2 ⟨0, by omega⟩ (List.ofFn ρ₁) =
      some ⟨s - 1, by omega⟩ ∧ IsCaseOnePath D₁ D₂ (List.ofFn ρ₁) := by
    by_contra hc; simp [hc] at hρ₁
  simp only [hρ₁_cond, and_self, ↓reduceIte, stepOnePathMonomial_eq, map_smul,
    FreeAlgebra.coeff_lift_ι, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero] at hρ₁
  have hw₁ : stepOnePathXi hs2 ⟨0, by omega⟩ (List.ofFn ρ₁) = w := by
    by_contra hne; simp [hne] at hρ₁
  rw [stepOneSpuriousPart, map_sum]
  refine Finset.sum_eq_zero fun u₂ hu₂ => ?_
  rw [map_smul, smul_eq_mul]
  have hlen₂ : u₂.toList.length = D₁ * D₂ := hf u₂ (mem_wordSupport.mp hu₂)
  have hzero₂ : FreeAlgebra.coeff w (stepOneCaseTwoWord K hs2 D₁ D₂ u₂.toList) = 0 := by
    rw [stepOneCaseTwoWord, map_sum]
    refine Finset.sum_eq_zero fun ρ₂ _ => ?_
    by_cases hcond₂ : stepOneRunState hs2 ⟨0, by omega⟩ (List.ofFn ρ₂) =
        some ⟨s - 1, by omega⟩ ∧ IsCaseTwoPath D₁ D₂ (List.ofFn ρ₂)
    · simp only [hcond₂, and_self, ↓reduceIte, stepOnePathMonomial_eq, map_smul,
        FreeAlgebra.coeff_lift_ι, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      have hne_xi : stepOnePathXi hs2 ⟨0, by omega⟩ (List.ofFn ρ₂) ≠ w := by
        rw [← hw₁]
        exact Ne.symm (caseOne_xi_ne_caseTwo_xi hs hD₁ (List.ofFn ρ₁) (List.ofFn ρ₂)
          (by simp [hlen₂]) hρ₁_cond.1 hcond₂.1 hρ₁_cond.2 hcond₂.2)
      simp [hne_xi]
    · simp [hcond₂]
  rw [hzero₂, mul_zero]

/-- If `f̂ ≠ 0` (for homogeneous `f` of degree `D₁ * D₂`, `D₁ > 0`, `s ≥ 3`), then the Step-1
output `f' = f̂ + F` is nonzero (`main.tex:734-737`). -/
theorem stepOne_output_ne_zero_of_structured_ne_zero {K : Type*} [CommSemiring K]
    {n s D₁ D₂ : ℕ} (hs : 3 ≤ s) (hD₁ : 0 < D₁) {f : FreeAlgebra K (Fin n)}
    (hf : f.IsHomogeneous (D₁ * D₂))
    (hhat : stepOneStructuredPart K (Nat.le_of_succ_le hs) D₁ D₂ f ≠ 0) :
    (stepOneAutomaton K n s (Nat.le_of_succ_le hs)).output f ≠ 0 := by
  intro h0
  obtain ⟨w, hw⟩ := FreeAlgebra.exists_coeff_ne_zero hhat
  have hsp0 := stepOne_structured_spurious_disjoint hs hD₁ hf w hw
  have hc := congrArg (FreeAlgebra.coeff w)
    ((claim_f_hat_spurious (Nat.le_of_succ_le hs) D₁ D₂ f).symm.trans h0)
  rw [map_add, map_zero, hsp0, add_zero] at hc
  exact hw hc

/-! ### Part 2: Multi-block factorization and Claim `f-hat-form` (`main.tex:627-634`) -/

/-- For a product of `D₂` words each of length `D₁` (`D₁ > 0, D₂ > 0`), the Case-1 path sum
factors as the product of the single-block sums. -/
private theorem stepOneCaseOneWord_concat {K : Type*} [CommSemiring K] {n s D₁ D₂ : ℕ}
    (hs : 2 ≤ s) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (ws : Fin D₂ → FreeMonoid (Fin n)) (hlen : ∀ j, (ws j).toList.length = D₁) :
    stepOneCaseOneWord K hs D₁ D₂ ((List.ofFn ws).prod).toList =
      (List.ofFn fun j : Fin D₂ =>
        ∑ I ∈ ((Finset.univ : Finset (Fin D₁)).powersetCard (s - 1)).attach,
          subsetCommMonomial K I.1 (Finset.mem_powersetCard.mp I.2).2 (ws j).toList (hlen j) •
            FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s))
              (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2)).prod := by
  classical
  have hsplit_reset_head :
      ∀ (b t : List StepOneKind),
        b ≠ [] → (∀ k ∈ b.dropLast, k.isReset = false) →
        (∃ hne : b ≠ [], (b.getLast hne).isReset = true) →
        splitByReset (b ++ t) = b :: splitByReset t := by
    intro b t hne hinit ⟨_, hlast⟩
    induction b with
    | nil => exact (hne rfl).elim
    | cons k ks ihb =>
      cases ks with
      | nil =>
        simp only [List.getLast_singleton] at hlast
        rw [List.singleton_append, splitByReset_cons]
        simp [hlast]
      | cons k2 ks2 =>
        have hk_f : k.isReset = false := hinit k (by simp)
        rw [List.cons_append, splitByReset_cons]
        simp only [hk_f, Bool.false_eq_true, ↓reduceIte]
        rw [ihb (by simp) (fun x hx => hinit x (by
          rw [List.dropLast_cons_of_ne_nil (by simp)]
          exact List.mem_cons_of_mem k hx))
          (by simp) (by rwa [List.getLast_cons (by simp)] at hlast)]
  have hhead_block_props : ∀ (l x : List StepOneKind) (xs : List (List StepOneKind)),
      splitByReset l = x :: xs →
      (∀ k ∈ x.dropLast, k.isReset = false) ∧
      (xs ≠ [] → ∃ hx : x ≠ [], (x.getLast hx).isReset = true) := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons k ks ihk =>
      intro x xs h
      rw [splitByReset_cons] at h
      by_cases hkr : k.isReset = true
      · simp only [hkr, ↓reduceIte] at h
        injection h with h1 _; subst h1
        exact ⟨by simp, fun _ => ⟨by simp, by simpa using hkr⟩⟩
      · simp only [hkr, Bool.false_eq_true, ↓reduceIte] at h
        cases hsk : splitByReset ks with
        | nil =>
          rw [hsk] at h; injection h with h1 h2; subst h1; subst h2
          exact ⟨by simp, fun hne => (hne rfl).elim⟩
        | cons y ys =>
          rw [hsk] at h; injection h with h1 h2; subst h1; subst h2
          have hy_ne : y ≠ [] := splitByReset_ne_nil (hsk ▸ List.mem_cons_self)
          obtain ⟨hinit_y, hlast_y⟩ := ihk y ys hsk
          refine ⟨fun a ha => ?_, fun hys => ?_⟩
          · rw [List.dropLast_cons_of_ne_nil hy_ne] at ha
            rcases List.mem_cons.mp ha with rfl | hm
            · exact Bool.eq_false_iff.mpr hkr
            · exact hinit_y a hm
          · obtain ⟨_, hl⟩ := hlast_y hys
            exact ⟨by simp, by rwa [List.getLast_cons hy_ne]⟩
  have hmain : ∀ (m : ℕ) (hm : 0 < m) (f : Fin m → FreeMonoid (Fin n))
      (hf : ∀ j, (f j).toList.length = D₁),
      stepOneCaseOneWord K hs D₁ m ((List.ofFn f).prod).toList =
        (List.ofFn fun j : Fin m =>
          ∑ I ∈ ((Finset.univ : Finset (Fin D₁)).powersetCard (s - 1)).attach,
            subsetCommMonomial K I.1 (Finset.mem_powersetCard.mp I.2).2 (f j).toList (hf j) •
              FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s))
                (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2)).prod := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ f hf
      cases m with
      | zero =>
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
        have hf0 : (f 0).toList.length = D₁ := hf 0
        rw [stepOneCaseOneWord, ← singleBlock_sum_eq_subset_sum hs (f 0).toList hf0 true]
        let eC := Equiv.arrowCongr (finCongr hf0) (Equiv.refl StepOneKind)
        refine Fintype.sum_equiv eC _ _ fun ρ => ?_
        have hlist_eq : List.ofFn ρ = List.ofFn (eC ρ) :=
          List.ext_getElem (by simp [hf0]) fun i h1 _ => by simp [eC]
        rw [← hlist_eq]
        have hno_iff : IsCaseOnePath D₁ 1 (List.ofFn ρ) ∧
            stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩ ↔
            (∀ t : Fin (f 0).toList.length, (ρ t).isReset = false) ∧
            stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩ := by
          constructor
          · rintro ⟨hc1, hrun⟩
            refine ⟨?_, hrun⟩
            rw [isCaseOnePath_iff] at hc1
            have hlen1 : (splitByReset (List.ofFn ρ)).length = 1 := by
              have := congrArg List.length hc1; simpa using this
            intro t
            by_contra htr
            have htr_t : (ρ t).isReset = true := Bool.eq_true_of_not_eq_false htr
            by_cases hlast : t.1 + 1 = (f 0).toList.length
            · have hne : List.ofFn ρ ≠ [] := by simp [hf0]; omega
              have hsp_r : List.ofFn ρ = (List.ofFn ρ).dropLast ++ [ρ t] := by
                have hl : (List.ofFn ρ).getLast hne = ρ t := by
                  rw [List.getLast_eq_getElem]; simp only [List.length_ofFn, List.getElem_ofFn]
                  congr 1; ext; dsimp; omega
                rw [← hl]; exact (List.dropLast_append_getLast hne).symm
              rw [hsp_r, stepOneRunState_append] at hrun
              cases hm : stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ).dropLast with
              | none => simp [hm] at hrun
              | some p =>
                rw [hm] at hrun; simp only [stepOneRunState_cons, stepOneRunState_nil] at hrun
                cases hkt : ρ t with
                | stay => simp [hkt] at htr_t
                | advance => simp [hkt] at htr_t
                | resetPenult =>
                  rw [hkt] at hrun; simp only [stepOneNext_resetPenult] at hrun
                  split_ifs at hrun
                  injection hrun with h; have := congrArg Fin.val h; dsimp at this; omega
                | resetLast =>
                  rw [hkt] at hrun; simp only [stepOneNext_resetLast] at hrun
                  split_ifs at hrun
                  injection hrun with h; have := congrArg Fin.val h; dsimp at this; omega
            · have hge2 : ∀ (l : List StepOneKind) (i : ℕ) (hi : i + 1 < l.length),
                  l[i].isReset = true → 2 ≤ (splitByReset l).length := by
                intro l
                induction l with
                | nil => intro _ hi; simp at hi
                | cons k ks ihk =>
                  intro i hi hki
                  rw [splitByReset_cons]
                  cases i with
                  | zero =>
                    simp only [List.getElem_cons_zero] at hki
                    simp only [hki, ↓reduceIte, List.length_cons]
                    have hks_ne : ks ≠ [] := fun h0 => by subst h0; simp at hi
                    have hsp_ne : splitByReset ks ≠ [] := fun h0 => by
                      have := flatten_splitByReset ks; rw [h0] at this
                      exact hks_ne (by simpa using this.symm)
                    have := List.length_pos_of_ne_nil hsp_ne; omega
                  | succ j =>
                    simp only [List.getElem_cons_succ] at hki
                    have h2 := ihk j (by simp at hi; omega) hki
                    split_ifs
                    · simp; omega
                    · cases hsp' : splitByReset ks with
                      | nil => rw [hsp'] at h2; simp at h2
                      | cons _ _ => rw [hsp'] at h2; simp at h2 ⊢; omega
              have h2 := hge2 (List.ofFn ρ) t.1 (by simp; omega) (by simpa using htr_t)
              omega
          · rintro ⟨hno, hrun⟩
            refine ⟨?_, hrun⟩
            have hsp_single : ∀ (l : List StepOneKind), l ≠ [] →
                (∀ k ∈ l, k.isReset = false) → splitByReset l = [l] := by
              intro l
              induction l with
              | nil => intro h; exact (h rfl).elim
              | cons k ks ihk =>
                intro _ hno'
                have hk := hno' k (by simp)
                rw [splitByReset_cons]
                simp only [hk, Bool.false_eq_true, ↓reduceIte]
                cases ks with
                | nil => simp
                | cons _ _ => rw [ihk (by simp) (fun x hx => hno' x (List.mem_cons_of_mem k hx))]
            rw [isCaseOnePath_iff, hsp_single (List.ofFn ρ) (by simp [hf0]; omega)
              (fun k hk => by rw [List.mem_ofFn] at hk; obtain ⟨t, rfl⟩ := hk; exact hno t)]
            simp [hf0]
        have hiff :
            (stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩ ∧
              IsCaseOnePath D₁ 1 (List.ofFn ρ)) ↔
            ((∀ t : Fin D₁, t.1 + 1 < D₁ → (eC ρ t).isReset = false) ∧
             ((∀ t : Fin D₁, (eC ρ t).isReset = false) ∧
              stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩)) := by
          constructor
          · rintro ⟨hrun, hc1⟩
            have hno := (hno_iff.mp ⟨hc1, hrun⟩).1
            exact ⟨fun t _ => hno _, fun t => hno _, hrun⟩
          · rintro ⟨_, hno, hrun⟩
            have hno' : ∀ t : Fin (f 0).toList.length, (ρ t).isReset = false := by
              intro t
              have h := hno (finCongr hf0 t)
              have heq : eC ρ (finCongr hf0 t) = ρ t := by simp [eC]
              rwa [heq] at h
            exact ⟨hrun, (hno_iff.mpr ⟨hno', hrun⟩).1⟩
        simp only [↓reduceIte]
        exact if_congr hiff rfl rfl
      | succ m' =>
        conv_lhs => rw [List.ofFn_succ, List.prod_cons, FreeMonoid.toList_mul]
        conv_rhs => rw [List.ofFn_succ, List.prod_cons]
        rw [← singleBlock_sum_eq_subset_sum hs (f 0).toList (hf 0) false,
          ← ih (Nat.zero_lt_succ m') (fun j => f j.succ) (fun j => hf j.succ)]
        rw [stepOneCaseOneWord, stepOneCaseOneWord, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        let tail := ((List.ofFn fun j : Fin (m' + 1) => f j.succ).prod).toList
        have hlen_head : (f 0).toList.length = D₁ := hf 0
        have hlen_all : ((f 0).toList ++ tail).length = D₁ + tail.length := by
          rw [List.length_append, hlen_head]
        let eApp : (Fin ((f 0).toList ++ tail).length → StepOneKind) ≃
            ((Fin D₁ → StepOneKind) × (Fin tail.length → StepOneKind)) :=
          { toFun := fun ρ =>
              (fun t => ρ ⟨t.1, by omega⟩, fun u => ρ ⟨D₁ + u.1, by omega⟩)
            invFun := fun ⟨ρ₁, ρ₂⟩ i =>
              if h : i.1 < D₁ then ρ₁ ⟨i.1, h⟩ else ρ₂ ⟨i.1 - D₁, by omega⟩
            left_inv := fun ρ => by
              funext i
              by_cases h : i.1 < D₁
              · simp [h]
              · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
            right_inv := fun ⟨ρ₁, ρ₂⟩ => by
              ext t
              · simp [t.2]
              · have hnot : ¬ (D₁ + t.1 < D₁) := by omega
                simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega }
        refine Fintype.sum_equiv eApp _ _ fun ρ => ?_
        set ρ₁ := (eApp ρ).1
        set ρ₂ := (eApp ρ).2
        have hlist_app : List.ofFn ρ = List.ofFn ρ₁ ++ List.ofFn ρ₂ := by
          refine List.ext_getElem (by simp [hlen_all]) fun i h1 _ => ?_
          simp only [List.length_ofFn] at h1
          rw [List.getElem_ofFn]
          by_cases hi : i < D₁
          · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]; rfl
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, List.getElem_ofFn, ρ₂, eApp]
            congr 1; ext; dsimp; omega
        have hiff :
            (stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩ ∧
              IsCaseOnePath D₁ (m' + 1 + 1) (List.ofFn ρ)) ↔
            (((∀ t : Fin D₁, t.1 + 1 < D₁ → (ρ₁ t).isReset = false) ∧
              (∃ _ : 0 < D₁, (ρ₁ ⟨D₁ - 1, by omega⟩).isReset = true) ∧
              stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ₁) = some ⟨0, by omega⟩) ∧
             (stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ₂) = some ⟨s - 1, by omega⟩ ∧
              IsCaseOnePath D₁ (m' + 1) (List.ofFn ρ₂))) := by
          constructor
          · rintro ⟨hrun, hc1⟩
            rw [isCaseOnePath_iff] at hc1
            cases hsp : splitByReset (List.ofFn ρ) with
            | nil =>
              have := congrArg List.length hc1; rw [hsp] at this; simp at this
            | cons b bs =>
              have hb_len : b.length = D₁ := by
                have := congrArg List.head? hc1
                rw [hsp, List.map_cons, List.replicate_succ] at this
                simpa using this
              have hflat := flatten_splitByReset (List.ofFn ρ)
              rw [hsp, List.flatten_cons, hlist_app] at hflat
              have hb_eq : b = List.ofFn ρ₁ := by
                have htake := congrArg (List.take D₁) hflat
                rw [List.take_left' hb_len, List.take_left' (by simp)] at htake
                exact htake
              have hne_bs : bs ≠ [] := by
                have := congrArg List.length hc1; rw [hsp] at this; simp at this
                intro h0; subst h0; simp at this
              obtain ⟨hinit_b, hlast_b⟩ := hhead_block_props (List.ofFn ρ) b bs hsp
              obtain ⟨hb_ne, hlast_r_b⟩ := hlast_b hne_bs
              have hsp_bs : bs = splitByReset (List.ofFn ρ₂) := by
                have hsp2 := hsplit_reset_head b (List.ofFn ρ₂) hb_ne hinit_b ⟨hb_ne, hlast_r_b⟩
                rw [hb_eq, ← hlist_app, hsp, hb_eq] at hsp2
                exact (List.cons.inj hsp2).2
              subst hb_eq; subst hsp_bs
              have hnr_init : ∀ t : Fin D₁, t.1 + 1 < D₁ → (ρ₁ t).isReset = false := fun t ht =>
                hinit_b (ρ₁ t) (List.mem_iff_getElem.mpr ⟨t.1, by simp; omega, by simp⟩)
              have hlast_r : (ρ₁ ⟨D₁ - 1, by omega⟩).isReset = true := by
                rw [List.getLast_eq_getElem] at hlast_r_b
                simpa using hlast_r_b
              rw [hlist_app, stepOneRunState_append] at hrun
              cases hmid : stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ₁) with
              | none => simp [hmid] at hrun
              | some q =>
                rw [hmid] at hrun
                have hq0 : q = ⟨0, by omega⟩ := by
                  have hsp1 :
                      List.ofFn ρ₁ = (List.ofFn ρ₁).dropLast ++ [ρ₁ ⟨D₁ - 1, by omega⟩] := by
                    have hl : (List.ofFn ρ₁).getLast hb_ne = ρ₁ ⟨D₁ - 1, by omega⟩ := by
                      rw [List.getLast_eq_getElem]; simp
                    rw [← hl]; exact (List.dropLast_append_getLast hb_ne).symm
                  rw [hsp1, stepOneRunState_append] at hmid
                  cases hp : stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ₁).dropLast with
                  | none => simp [hp] at hmid
                  | some p =>
                    rw [hp] at hmid; simp only [stepOneRunState_cons, stepOneRunState_nil] at hmid
                    cases hkl : ρ₁ ⟨D₁ - 1, by omega⟩ with
                    | stay => simp [hkl] at hlast_r
                    | advance => simp [hkl] at hlast_r
                    | resetPenult =>
                      rw [hkl] at hmid; simp only [stepOneNext_resetPenult] at hmid
                      split_ifs at hmid
                      injection hmid with h; exact h.symm
                    | resetLast =>
                      rw [hkl] at hmid; simp only [stepOneNext_resetLast] at hmid
                      split_ifs at hmid
                      injection hmid with h; exact h.symm
                subst hq0
                refine ⟨⟨hnr_init, ⟨hD₁, hlast_r⟩, rfl⟩, ⟨hrun, ?_⟩⟩
                rw [isCaseOnePath_iff]
                rw [hsp, List.map_cons, List.replicate_succ] at hc1
                exact (List.cons.inj hc1).2
          · rintro ⟨⟨hnr1, ⟨_, hlast1⟩, hrun1⟩, ⟨hrun2, hc1_2⟩⟩
            have hrun_all : stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) =
                some ⟨s - 1, by omega⟩ := by
              rw [hlist_app, stepOneRunState_append, hrun1]; exact hrun2
            have hsp_all : splitByReset (List.ofFn ρ) =
                List.ofFn ρ₁ :: splitByReset (List.ofFn ρ₂) := by
              rw [hlist_app]
              refine hsplit_reset_head (List.ofFn ρ₁) (List.ofFn ρ₂) (by simp; omega) ?_
                ⟨by simp; omega, by rw [List.getLast_eq_getElem]; simpa using hlast1⟩
              intro k hk
              rw [List.mem_iff_getElem] at hk
              obtain ⟨i, hi, rfl⟩ := hk
              simp only [List.length_dropLast, List.length_ofFn] at hi
              simp only [List.getElem_dropLast, List.getElem_ofFn]
              exact hnr1 ⟨i, by omega⟩ (by dsimp; omega)
            refine ⟨hrun_all, ?_⟩
            rw [isCaseOnePath_iff] at hc1_2 ⊢
            rw [hsp_all, List.map_cons, List.length_ofFn, hc1_2]
            rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hcond : stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ) = some ⟨s - 1, by omega⟩ ∧
            IsCaseOnePath D₁ (m' + 1 + 1) (List.ofFn ρ)
        · have hcond' := hiff.mp hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
            ite_eq_left_of_eq_true _ _ (eq_true hcond'.1),
            ite_eq_left_of_eq_true _ _ (eq_true hcond'.2), hlist_app]
          exact stepOnePathMonomial_append hs ⟨0, by omega⟩ ⟨0, by omega⟩ (f 0).toList tail
            (List.ofFn ρ₁) (List.ofFn ρ₂) (by simp [hlen_head]) hcond'.1.2.2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          by_cases h1 : (∀ t : Fin D₁, t.1 + 1 < D₁ → (ρ₁ t).isReset = false) ∧
              (∃ _ : 0 < D₁, (ρ₁ ⟨D₁ - 1, by omega⟩).isReset = true) ∧
              stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ₁) = some ⟨0, by omega⟩
          · have h2 :
                ¬ (stepOneRunState hs ⟨0, by omega⟩ (List.ofFn ρ₂) = some ⟨s - 1, by omega⟩ ∧
                  IsCaseOnePath D₁ (m' + 1) (List.ofFn ρ₂)) := fun h => hcond (hiff.mpr ⟨h1, h⟩)
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
              ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
  exact hmain D₂ hD₂ ws hlen

/-- **Claim `f-hat-form`** (`main.tex:627-634`): for any sum of products
`f = ∑ i : Fin t, ∏ j : Fin D₂, Q i j` where every `Q i j` is homogeneous of degree `D₁`
(`D₁ > 0`, `D₂ > 0`), the Case-1 structured part `f̂` of the Step-1 substitution automaton equals
`∑ i : Fin t, ∏ j : Fin D₂, Q̂_{i,j}` where `Q̂_{i,j} = ∑_{|I| = s - 1} Q_{i,j,I} · ξ_I`. -/
theorem claim_f_hat_form {K : Type*} [CommSemiring K] {n s t D₁ D₂ : ℕ}
    (hs : 2 ≤ s) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (Q : Fin t → Fin D₂ → FreeAlgebra K (Fin n))
    (hhom : ∀ i j, (Q i j).IsHomogeneous D₁) :
    stepOneStructuredPart K hs D₁ D₂ (∑ i : Fin t, (List.ofFn fun j => Q i j).prod) =
      ∑ i : Fin t, (List.ofFn fun j => stepOneFactorHat (s := s) (D₁ := D₁) K (Q i j)).prod := by
  classical
  have hlin_add : ∀ g₁ g₂ : FreeAlgebra K (Fin n),
      stepOneStructuredPart K hs D₁ D₂ (g₁ + g₂) =
        stepOneStructuredPart K hs D₁ D₂ g₁ + stepOneStructuredPart K hs D₁ D₂ g₂ := by
    intro g₁ g₂
    have hsup : wordSupport (g₁ + g₂) ⊆ wordSupport g₁ ∪ wordSupport g₂ := by
      intro w hw
      rw [mem_wordSupport, map_add] at hw
      rw [Finset.mem_union, mem_wordSupport, mem_wordSupport]
      by_contra h; push Not at h; exact hw (by rw [h.1, h.2, add_zero])
    have hexpand : ∀ (u : Finset (FreeMonoid (Fin n))) (g : FreeAlgebra K (Fin n)),
        wordSupport g ⊆ u →
        stepOneStructuredPart K hs D₁ D₂ g =
          ∑ w ∈ u, (MvPolynomial.C (FreeAlgebra.coeff w g) : StepOneCoeff K n s) •
            stepOneCaseOneWord K hs D₁ D₂ w.toList := by
      intro u g hsub
      rw [stepOneStructuredPart]
      refine Finset.sum_subset hsub fun w _ hw => ?_
      rw [mem_wordSupport, not_not] at hw; simp [hw]
    rw [hexpand (wordSupport g₁ ∪ wordSupport g₂) (g₁ + g₂) hsup,
      hexpand (wordSupport g₁ ∪ wordSupport g₂) g₁ Finset.subset_union_left,
      hexpand (wordSupport g₁ ∪ wordSupport g₂) g₂ Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_add, map_add, add_smul]
  have hlin_zero : stepOneStructuredPart K hs D₁ D₂ (0 : FreeAlgebra K (Fin n)) = 0 := by
    have hempty : wordSupport (0 : FreeAlgebra K (Fin n)) = ∅ := by
      ext w; simp [mem_wordSupport]
    rw [stepOneStructuredPart, hempty, Finset.sum_empty]
  have hlin_sum : ∀ {ι : Type} (u : Finset ι) (f : ι → FreeAlgebra K (Fin n)),
      stepOneStructuredPart K hs D₁ D₂ (∑ i ∈ u, f i) =
        ∑ i ∈ u, stepOneStructuredPart K hs D₁ D₂ (f i) := by
    intro ι u f
    induction u using Finset.induction_on with
    | empty => simpa using hlin_zero
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, hlin_add, ih, Finset.sum_insert ha]
  rw [hlin_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlin_smul : ∀ (c : K) (g : FreeAlgebra K (Fin n)),
      stepOneStructuredPart K hs D₁ D₂ (c • g) =
        (MvPolynomial.C c : StepOneCoeff K n s) • stepOneStructuredPart K hs D₁ D₂ g := by
    intro c g
    have hsup : wordSupport (c • g) ⊆ wordSupport g := by
      intro w hw
      rw [mem_wordSupport, map_smul, smul_eq_mul] at hw
      exact mem_wordSupport.mpr (right_ne_zero_of_mul hw)
    rw [stepOneStructuredPart, stepOneStructuredPart, Finset.smul_sum]
    rw [Finset.sum_subset hsup fun w _ hw => by
      rw [mem_wordSupport, not_not] at hw; simp [hw]]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, smul_eq_mul, map_mul, smul_smul]
  have hword_single : ∀ (w : FreeMonoid (Fin n)),
      stepOneStructuredPart K hs D₁ D₂ (FreeMonoid.lift (FreeAlgebra.ι K) w) =
        stepOneCaseOneWord K hs D₁ D₂ w.toList := by
    intro w
    have hsup :
        wordSupport (FreeMonoid.lift (FreeAlgebra.ι K) w : FreeAlgebra K (Fin n)) ⊆ {w} := by
      intro u hu
      rw [mem_wordSupport, FreeAlgebra.coeff_lift_ι, Finsupp.single_apply] at hu
      rw [Finset.mem_singleton]
      by_contra hne; simp [Ne.symm hne] at hu
    rw [stepOneStructuredPart, Finset.sum_subset hsup fun u _ hu => by
      rw [mem_wordSupport, not_not] at hu; simp [hu], Finset.sum_singleton]
    simp [FreeAlgebra.coeff_lift_ι]
  have hprod_expand : ∀ (m : ℕ) (P : Fin m → FreeAlgebra K (Fin n)),
      (List.ofFn P).prod =
        ∑ ws ∈ Fintype.piFinset (fun j : Fin m => wordSupport (P j)),
          (∏ j : Fin m, FreeAlgebra.coeff (ws j) (P j)) •
            (FreeMonoid.lift (FreeAlgebra.ι K) (List.ofFn ws).prod : FreeAlgebra K (Fin n)) := by
    intro m
    induction m with
    | zero =>
      intro P
      have hpi : Fintype.piFinset (fun j : Fin 0 => wordSupport (P j)) = {Fin.elim0} := by
        ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
      rw [hpi, Finset.sum_singleton]; simp
    | succ m ih =>
      intro P
      rw [List.ofFn_succ, List.prod_cons]
      conv_lhs => rw [freeAlgebra_eq_sum_monomials (P 0), ih (fun j => P j.succ)]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2)
        (fun p hp => by
          rw [Finset.mem_product] at hp; rw [Fintype.mem_piFinset]
          intro j; cases j using Fin.cases
          · simpa using hp.1
          · simpa using (Fintype.mem_piFinset.mp hp.2) _)
        (fun _ _ _ _ h => by
          ext1
          · simpa using congrFun h 0
          · funext j; simpa using congrFun h j.succ)
        (fun ws hws => by
          rw [Fintype.mem_piFinset] at hws
          refine ⟨(ws 0, fun j => ws j.succ), Finset.mem_product.mpr ⟨hws 0,
            Fintype.mem_piFinset.mpr fun j => hws j.succ⟩, ?_⟩
          funext j; cases j using Fin.cases <;> simp)
        (fun p _ => by
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
            List.prod_cons])
  have hhat_expand : ∀ (m : ℕ) (P : Fin m → FreeAlgebra K (Fin n))
      (hP : ∀ j, (P j).IsHomogeneous D₁),
      (List.ofFn fun j => stepOneFactorHat (s := s) (D₁ := D₁) K (P j)).prod =
        ∑ ws ∈ (Fintype.piFinset (fun j : Fin m => wordSupport (P j))).attach,
          (MvPolynomial.C (∏ j : Fin m, FreeAlgebra.coeff (ws.1 j) (P j)) : StepOneCoeff K n s) •
            (List.ofFn fun j : Fin m =>
              ∑ I ∈ ((Finset.univ : Finset (Fin D₁)).powersetCard (s - 1)).attach,
                subsetCommMonomial K I.1 (Finset.mem_powersetCard.mp I.2).2 (ws.1 j).toList
                  (hP j (ws.1 j) (mem_wordSupport.mp ((Fintype.mem_piFinset.mp ws.2) j))) •
                  FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s))
                    (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2)).prod := by
    intro m
    induction m with
    | zero =>
      intro P _
      have hmem : Fin.elim0 ∈ Fintype.piFinset (fun j : Fin 0 => wordSupport (P j)) :=
        Fintype.mem_piFinset.mpr fun j => j.elim0
      rw [Finset.sum_eq_single_of_mem ⟨Fin.elim0, hmem⟩ (Finset.mem_attach _ _)]
      · simp
      · intro ⟨f, hf⟩ _ hne
        exact (hne (Subtype.ext (funext fun j => j.elim0))).elim
    | succ m ih =>
      intro P hP
      have hsingle : ∀ (g : FreeAlgebra K (Fin n)) (hg : g.IsHomogeneous D₁),
          stepOneFactorHat (s := s) (D₁ := D₁) K g =
            ∑ w ∈ (wordSupport g).attach,
              (MvPolynomial.C (FreeAlgebra.coeff w.1 g) : StepOneCoeff K n s) •
                ∑ I ∈ ((Finset.univ : Finset (Fin D₁)).powersetCard (s - 1)).attach,
                  subsetCommMonomial K I.1 (Finset.mem_powersetCard.mp I.2).2 w.1.toList
                    (hg w.1 (mem_wordSupport.mp w.2)) •
                    FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff K n s))
                      (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2) := by
        intro g hg
        rw [stepOneFactorHat_eq]
        simp_rw [polySubsetComm_eq, Finset.sum_smul]
        rw [Finset.sum_comm, ← Finset.sum_attach (wordSupport g)]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        have hlen_w : w.1.toList.length = D₁ := hg w.1 (mem_wordSupport.mp w.2)
        simp only [hlen_w, ↓reduceDIte, smul_smul]
      rw [List.ofFn_succ, List.prod_cons, hsingle (P 0) (hP 0),
        ih (fun j => P j.succ) (fun j => hP j.succ), Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← map_mul]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ =>
          ⟨Fin.cons p.1.1 p.2.1, Fintype.mem_piFinset.mpr fun j => by
            cases j using Fin.cases
            · simp [p.1.2]
            · simpa using (Fintype.mem_piFinset.mp p.2.2) _⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => by
          have hfn := congrArg Subtype.val h
          ext1
          · exact Subtype.ext (by simpa using congrFun hfn 0)
          · exact Subtype.ext (funext fun j => by simpa using congrFun hfn j.succ))
        (fun ws _ => by
          have hws := Fintype.mem_piFinset.mp ws.2
          refine ⟨(⟨ws.1 0, hws 0⟩, ⟨fun j => ws.1 j.succ,
              Fintype.mem_piFinset.mpr fun j => hws j.succ⟩),
            Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
          apply Subtype.ext
          funext j; cases j using Fin.cases <;> simp)
        (fun p _ => by
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ,
            List.prod_cons])
  rw [hprod_expand D₂ (Q i), hhat_expand D₂ (Q i) (hhom i), hlin_sum,
    ← Finset.sum_attach (Fintype.piFinset fun j : Fin D₂ => wordSupport (Q i j))]
  refine Finset.sum_congr rfl fun ws _ => ?_
  rw [hlin_smul, hword_single]
  congr 1
  exact stepOneCaseOneWord_concat hs hD₁ hD₂ ws.1 fun j =>
    hhom i j (ws.1 j) (mem_wordSupport.mp ((Fintype.mem_piFinset.mp ws.2) j))

end Papers.arxiv_2411_06569
