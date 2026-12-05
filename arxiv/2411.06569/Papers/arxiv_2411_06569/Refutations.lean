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

public import Papers.arxiv_2411_06569.CommutatorRefutation
public import Papers.arxiv_2411_06569.ModPAutomaton
public import Papers.arxiv_2411_06569.StepTwoAutomaton

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Case-2 refutations of Lemma `lem-modp-counting` and joint non-vacuity witnesses

This module provides two independent, unconditional, `sorry`-free disproofs under standard Lean
axioms of **Lemma `lem-modp-counting`** (`main.tex:876-880`, Appendix D `main.tex:1430-1509`) of
`arXiv:2411.06569`, together with unconditional non-degenerate witnesses showing that all standing
hypotheses of the formalized theorems and refutations are jointly satisfiable on intended-domain
objects:

1. **Disproof A (`refute_lemma_modp_counting_from_step1`)**: On `commutatorCircuit K 4 0`
   (`s = 17`, `D₁ = 16 = s - 1`, `D₂ = 2`), the Step-1 output `f' = f̂ + F = F` is nonzero, yet
   under EVERY scalar specialization `σ : CommVar 2 17 → K`, every monomial in `f̃ = σ(f')`
   consists of a single `ξ`-pattern (`N = 1`). Consequently, for EVERY support-preserving
   coefficient modification `f̃'`, `(stepTwoAutomaton K 17 _).output f̃' = 0` identically.
2. **Disproof B (`refute_lemma_modp_counting_case2_automaton`)**: Even when `f̂₁ ≠ 0`,
   `f̂₃^{(c)} ≠ 0`, `D₁ ≥ s`, `D₂ ≥ s + 3`, and every bad monomial has `N = D₂` (Appendix D Case 2,
   `main.tex:1474-1507`), the explicit cancelling triple `(m₀, -2 · m₁, +m₂)` with block-length
   counts `D₂`, `D₂ - 2`, `D₂ - 4` is scaled by the Case-2 modulo-`p` counting automaton to
   `D₂ · 1 + (D₂ - 2) · (-2) + (D₂ - 4) · 1 = 0` for EVERY prime `p` and EVERY field `K`.
3. **Joint non-vacuity witnesses (`standing_hypotheses_nonvacuous`)**: Concrete positive depth-5
   `+`-regular circuit `positiveDepth5Circuit ℚ` with `f ≠ 0`, `f̂ ≠ 0`, and `f' ≠ 0`, plus
   non-degenerate intended-domain instances of `product_sparsification`, `com_conversion`, and
   `prop_modp_automaton`.
-/

public section

namespace Papers.arxiv_2411_06569

open FreeAlgebra Finset

/-! ### Part 1: Refutations of Lemma `lem-modp-counting` (`main.tex:876-880`, Appendix D) -/

/-- Specialize the commutative variables `Y ⊔ Z` of a Step-1 polynomial `f' ∈ K[Y ⊔ Z]⟨ξ⟩` via
scalars `σ : CommVar n s → K`, obtaining `f̃ ∈ K⟨ξ⟩` (`main.tex:744-747`). -/
noncomputable def specializeStepOne {K : Type*} [CommSemiring K] {n s : ℕ}
    (σ : CommVar n s → K) (f' : StepOneAlg K n s) : FreeAlgebra K (Fin s) :=
  ∑ w ∈ wordSupport f',
    MvPolynomial.eval σ (FreeAlgebra.coeff w f') • FreeMonoid.lift (FreeAlgebra.ι K) w

/-- Coefficient extraction for `specializeStepOne`. -/
theorem coeff_specializeStepOne {K : Type*} [CommSemiring K] {n s : ℕ}
    (σ : CommVar n s → K) (f' : StepOneAlg K n s) (w : FreeMonoid (Fin s)) :
    FreeAlgebra.coeff w (specializeStepOne σ f') =
      MvPolynomial.eval σ (FreeAlgebra.coeff w f') := by
  classical
  rw [specializeStepOne, map_sum]
  have hterm : ∀ u ∈ wordSupport f',
      FreeAlgebra.coeff w (MvPolynomial.eval σ (FreeAlgebra.coeff u f') •
        FreeMonoid.lift (FreeAlgebra.ι K) u) =
      if u = w then MvPolynomial.eval σ (FreeAlgebra.coeff u f') else 0 := by
    intro u _
    rw [map_smul, FreeAlgebra.coeff_lift_ι, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hw
  · rfl
  · rw [mem_wordSupport, not_not] at hw; rw [hw, map_zero]

private def modpCounterRho : Fin 32 → StepOneKind :=
  fun t => if t.1 < 16 then .advance else .stay

private def modpCounterXiWord : FreeMonoid (Fin 17) :=
  stepOnePathXi (by omega) ⟨0, by omega⟩ (List.ofFn modpCounterRho)

private def modpCounterSigma (K : Type*) [CommSemiring K] : CommVar 2 17 → K
  | Sum.inl a => if a.1 = 0 then 1 else 0
  | Sum.inr (_, a) => if a.1 = 1 then 1 else 0

private def modpCounterTargetWord : FreeMonoid (Fin 2) :=
  (FreeMonoid.of 1) ^ 16 * (FreeMonoid.of 0) ^ 16

private theorem modpCounter_run_prefix (m : ℕ) (hm : m ≤ 32) :
    stepOneRunState (by omega) (⟨0, by omega⟩ : Fin 17)
      (List.ofFn fun t : Fin m => modpCounterRho ⟨t.1, by omega⟩) = some ⟨min m 16, by omega⟩ ∧
    (stepOnePathXi (by omega) (⟨0, by omega⟩ : Fin 17)
      (List.ofFn fun t : Fin m => modpCounterRho ⟨t.1, by omega⟩)).toList =
      List.ofFn (fun t : Fin m => (⟨min t.1 16, by omega⟩ : Fin 17)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hr, hx⟩ := ih (by omega)
    have hsp : (List.ofFn fun t : Fin (m + 1) => modpCounterRho ⟨t.1, by omega⟩) =
        (List.ofFn fun t : Fin m => modpCounterRho ⟨t.1, by omega⟩) ++
          [modpCounterRho ⟨m, hm⟩] := by
      refine List.ext_getElem (by simp) fun i h1 _ => ?_
      simp only [List.length_ofFn] at h1; rw [List.getElem_ofFn]
      by_cases hi : i < m
      · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      · have him : i = m := by omega
        subst him
        rw [List.getElem_append_right (by simp)]; simp
    have hsp_xi : (List.ofFn fun t : Fin (m + 1) => (⟨min t.1 16, by omega⟩ : Fin 17)) =
        (List.ofFn fun t : Fin m => (⟨min t.1 16, by omega⟩ : Fin 17)) ++
          [⟨min m 16, by omega⟩] := by
      refine List.ext_getElem (by simp) fun i h1 _ => ?_
      simp only [List.length_ofFn] at h1; rw [List.getElem_ofFn]
      by_cases hi : i < m
      · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      · have him : i = m := by omega
        subst him
        rw [List.getElem_append_right (by simp)]; simp
    rw [hsp, stepOneRunState_append, hr, stepOnePathXi_append _ _ _ _ _ hr,
      FreeMonoid.toList_mul, hx, hsp_xi]
    by_cases hm16 : m < 16
    · have hlt17 : min m 16 + 1 < 17 := by omega
      constructor
      · simp only [stepOneRunState_cons, stepOneRunState_nil, modpCounterRho, hm16, ↓reduceIte,
          stepOneNext_advance, hlt17, ↓reduceDIte, Option.some.injEq]
        ext; dsimp; omega
      · simp only [stepOnePathXi_cons, stepOnePathXi_nil, modpCounterRho, hm16, ↓reduceIte,
          stepOneNext_advance, hlt17, ↓reduceDIte, mul_one, FreeMonoid.toList_of]
    · constructor
      · simp only [stepOneRunState_cons, stepOneRunState_nil, modpCounterRho, hm16, ↓reduceIte,
          stepOneNext_stay, Option.some.injEq]
        ext; dsimp; omega
      · simp only [stepOnePathXi_cons, stepOnePathXi_nil, modpCounterRho, hm16, ↓reduceIte,
          stepOneNext_stay, mul_one, FreeMonoid.toList_of]

private theorem modpCounter_path_unique (ρ : Fin 32 → StepOneKind)
    (hrun : stepOneRunState (by omega) (⟨0, by omega⟩ : Fin 17) (List.ofFn ρ) =
      some ⟨16, by omega⟩)
    (hxi : stepOnePathXi (by omega) ⟨0, by omega⟩ (List.ofFn ρ) = modpCounterXiWord) :
    ρ = modpCounterRho := by
  have hρ₀_list : modpCounterXiWord.toList =
      List.ofFn (fun t : Fin 32 => (⟨min t.1 16, by omega⟩ : Fin 17)) :=
    (modpCounter_run_prefix 32 le_rfl).2
  have hstate_next : ∀ (l : List StepOneKind) (p q : Fin 17),
      stepOneRunState (by omega) p l = some q →
      ∃ (hlen : (stepOnePathXi (by omega) p l).toList.length = l.length),
      ∀ (i : ℕ) (hi : i < l.length),
        let p_i := (stepOnePathXi (by omega) p l).toList[i]'(by omega)
        let p_next := if h' : i + 1 < l.length then
          (stepOnePathXi (by omega) p l).toList[i + 1]'(by omega) else q
        stepOneNext (by omega) p_i l[i] = some p_next := by
    intro l
    induction l with
    | nil =>
      intro p q hr; simp only [stepOneRunState_nil, Option.some.injEq] at hr
      exact ⟨by simp, fun _ hi => by simp at hi⟩
    | cons k ks ih =>
      intro p q hr
      simp only [stepOneRunState_cons] at hr
      cases hst : stepOneNext (by omega) p k with
      | none => simp [hst] at hr
      | some p' =>
        rw [hst] at hr
        obtain ⟨hlen, hstep⟩ := ih p' q hr
        have hxi_c : (stepOnePathXi (by omega) p (k :: ks)).toList =
            p :: (stepOnePathXi (by omega) p' ks).toList := by
          simp [hst, FreeMonoid.toList_mul]
        refine ⟨by rw [hxi_c, List.length_cons, hlen, List.length_cons], fun i hi => ?_⟩
        cases i with
        | zero =>
          simp only [hxi_c, List.getElem_cons_zero, List.length_cons]
          cases ks with
          | nil =>
            simp only [stepOneRunState_nil, Option.some.injEq] at hr; subst hr
            simpa using hst
          | cons k2 ks2 =>
            simp only [stepOneRunState_cons] at hr
            cases hst2 : stepOneNext (by omega) p' k2 with
            | none => simp [hst2] at hr
            | some p'' =>
              have hxi2 : (stepOnePathXi (by omega) p' (k2 :: ks2)).toList =
                  p' :: (stepOnePathXi (by omega) p'' ks2).toList := by
                simp [hst2, FreeMonoid.toList_mul]
              simp only [Nat.zero_add, List.getElem_cons_succ, hxi2, List.getElem_cons_zero]
              exact hst
        | succ j =>
          have hj := hstep j (by simp at hi; omega)
          simp only [hxi_c, List.getElem_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
          exact hj
  obtain ⟨_, hst_all⟩ := hstate_next (List.ofFn ρ) ⟨0, by omega⟩ ⟨16, by omega⟩ hrun
  funext t
  have ht := hst_all t.1 (by simp)
  simp only [hxi, hρ₀_list, List.length_ofFn, List.getElem_ofFn] at ht
  by_cases ht16 : t.1 < 16
  · have hnext : t.1 + 1 < 32 := by omega
    simp only [hnext, ↓reduceDIte, modpCounterRho, ht16, ↓reduceIte] at ht ⊢
    cases hrt : ρ t with
    | stay =>
      rw [hrt] at ht; simp only [stepOneNext_stay, Option.some.injEq] at ht
      have := congrArg Fin.val ht; dsimp at this; omega
    | advance => rfl
    | resetPenult =>
      rw [hrt] at ht; simp only [stepOneNext_resetPenult] at ht; split_ifs at ht
      injection ht with h; have := congrArg Fin.val h; dsimp at this; omega
    | resetLast =>
      rw [hrt] at ht; simp only [stepOneNext_resetLast] at ht; split_ifs at ht
      injection ht with h; have := congrArg Fin.val h; dsimp at this; omega
  · simp only [modpCounterRho, ht16, ↓reduceIte]
    have hm_next : (if h' : t.1 + 1 < 32 then
        (⟨min (t.1 + 1) 16, by omega⟩ : Fin 17) else ⟨16, by omega⟩) = ⟨16, by omega⟩ := by
      split_ifs
      · ext; dsimp; omega
      · rfl
    rw [hm_next] at ht
    cases hrt : ρ t with
    | stay => rfl
    | advance =>
      rw [hrt] at ht; simp only [stepOneNext_advance] at ht
      have hnot : ¬ (min t.1 16 + 1 < 17) := by omega
      simp [hnot] at ht
    | resetPenult =>
      rw [hrt] at ht; simp only [stepOneNext_resetPenult] at ht
      have hnot : min t.1 16 ≠ 15 := by omega
      simp [hnot] at ht
    | resetLast =>
      rw [hrt] at ht; simp only [stepOneNext_resetLast] at ht; split_ifs at ht
      injection ht with h; have := congrArg Fin.val h; dsimp at this; omega

private theorem modpCounter_comm_eval (K : Type*) [Field K] (l : List (Fin 2))
    (hlen : l.length = 32) :
    MvPolynomial.eval (modpCounterSigma K)
      (stepOnePathComm K (by omega) (⟨0, by omega⟩ : Fin 17) l (List.ofFn modpCounterRho)) =
      if l = modpCounterTargetWord.toList then 1 else 0 := by
  have hpow_l : ∀ (c : Fin 2) (t : ℕ), ((FreeMonoid.of c) ^ t).toList = List.replicate t c := by
    intro c t; induction t with | zero => simp | succ t ih =>
      rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl
  have hgen : ∀ (m : ℕ) (hm : m ≤ 32),
      MvPolynomial.eval (modpCounterSigma K)
        (stepOnePathComm K (by omega) (⟨0, by omega⟩ : Fin 17) (l.take m)
          (List.ofFn fun t : Fin m => modpCounterRho ⟨t.1, by omega⟩)) =
      if ∀ (i : ℕ) (hi : i < m), l[i]'(by omega) = if i < 16 then 1 else 0 then 1 else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hrun_m := (modpCounter_run_prefix m (by omega)).1
      have htake : l.take (m + 1) = l.take m ++ [l[m]'(by omega)] :=
        List.take_add_one.trans (by rw [List.getElem?_eq_getElem (by omega)]; rfl)
      have hsp : (List.ofFn fun t : Fin (m + 1) => modpCounterRho ⟨t.1, by omega⟩) =
          (List.ofFn fun t : Fin m => modpCounterRho ⟨t.1, by omega⟩) ++
            [modpCounterRho ⟨m, hm⟩] := by
        refine List.ext_getElem (by simp) fun i h1 _ => ?_
        simp only [List.length_ofFn] at h1; rw [List.getElem_ofFn]
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
        · have him : i = m := by omega
          subst him
          rw [List.getElem_append_right (by simp)]; simp
      rw [htake, hsp, stepOnePathComm_append _ _ _ _ _ _ _ (by simp; omega) hrun_m, map_mul,
        ih (by omega)]
      have hlast_w : MvPolynomial.eval (modpCounterSigma K) (stepOnePathComm K (by omega)
          (⟨min m 16, by omega⟩ : Fin 17) [l[m]'(by omega)] [modpCounterRho ⟨m, hm⟩]) =
          if l[m]'(by omega) = (if m < 16 then 1 else 0) then 1 else 0 := by
        by_cases hm16 : m < 16
        · have hlt17 : min m 16 + 1 < 17 := by omega
          have hlt16 : min m 16 < 16 := by omega
          simp only [stepOnePathComm_cons_cons, stepOnePathComm_nil_left, modpCounterRho, hm16,
            ↓reduceIte, stepOneNext_advance, hlt17, ↓reduceDIte, stepOneCommWeight_advance, hlt16,
            mul_one, MvPolynomial.eval_X, modpCounterSigma]
          generalize l[m]'(by omega) = ha
          fin_cases ha <;> simp
        · simp only [stepOnePathComm_cons_cons, stepOnePathComm_nil_left, modpCounterRho, hm16,
            ↓reduceIte, stepOneNext_stay, stepOneCommWeight_stay, mul_one, MvPolynomial.eval_X,
            modpCounterSigma]
          generalize l[m]'(by omega) = ha
          fin_cases ha <;> simp
      rw [hlast_w]
      by_cases h1 : ∀ (i : ℕ) (hi : i < m), l[i]'(by omega) = if i < 16 then 1 else 0
      · by_cases h2 : l[m]'(by omega) = if m < 16 then 1 else 0
        · have hall : ∀ (i : ℕ) (hi : i < m + 1),
              l[i]'(by omega) = if i < 16 then 1 else 0 := by
            intro i hi; by_cases him : i < m
            · exact h1 i him
            · have hie : i = m := by omega
              subst hie
              exact h2
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
            ite_eq_left_of_eq_true _ _ (eq_true hall), mul_one]
        · have hnot :
              ¬ ∀ (i : ℕ) (hi : i < m + 1), l[i]'(by omega) = if i < 16 then 1 else 0 :=
            fun hall => h2 (hall m (Nat.lt_succ_self m))
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
      · have hnot :
            ¬ ∀ (i : ℕ) (hi : i < m + 1), l[i]'(by omega) = if i < 16 then 1 else 0 :=
          fun hall => h1 (fun i hi => hall i (by omega))
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
  have h32 := hgen 32 le_rfl
  rw [List.take_of_length_le (le_of_eq hlen)] at h32
  have hofFn : (List.ofFn fun t : Fin 32 => modpCounterRho ⟨t.1, by omega⟩) =
      List.ofFn modpCounterRho := rfl
  rw [hofFn] at h32
  rw [h32]
  refine if_congr ⟨fun hall => ?_, fun heq i hi => ?_⟩ rfl rfl
  · refine List.ext_getElem (by simp [modpCounterTargetWord, FreeMonoid.toList_mul, hpow_l, hlen])
      fun i hi1 _ => ?_
    rw [hall i (by omega)]
    simp only [modpCounterTargetWord, FreeMonoid.toList_mul, hpow_l]
    by_cases hi16 : i < 16
    · rw [List.getElem_append_left (by simp [hi16]), List.getElem_replicate]; simp [hi16]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]; simp [hi16]
  · subst heq
    simp only [modpCounterTargetWord, FreeMonoid.toList_mul, hpow_l]
    by_cases hi16 : i < 16
    · rw [List.getElem_append_left (by simp [hi16]), List.getElem_replicate]; simp [hi16]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]; simp [hi16]

private theorem modpCounter_stepOne_ne_zero (K : Type*) [Field K] :
    (stepOneAutomaton K 2 17 (by omega)).output (commutatorCircuit K 4 0).polynomial ≠ 0 := by
  classical
  intro h0
  have hc := congrArg (fun g : StepOneAlg K 2 17 =>
    MvPolynomial.eval (modpCounterSigma K) (FreeAlgebra.coeff modpCounterXiWord g)) h0
  rw [map_zero, map_zero] at hc
  have hf_hom : (commutatorCircuit K 4 0).polynomial.IsHomogeneous 32 :=
    (commutatorCircuit K 4 0).isHomogeneous_polynomial
  have hrun_ρ₀ : stepOneRunState (by omega) (⟨0, by omega⟩ : Fin 17)
      (List.ofFn modpCounterRho) = some ⟨16, by omega⟩ := (modpCounter_run_prefix 32 le_rfl).1
  have hpow_l : ∀ (c : Fin 2) (t : ℕ), ((FreeMonoid.of c) ^ t).toList = List.replicate t c := by
    intro c t; induction t with | zero => simp | succ t ih =>
      rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl
  have heval_f' : MvPolynomial.eval (modpCounterSigma K) (FreeAlgebra.coeff modpCounterXiWord
      ((stepOneAutomaton K 2 17 (by omega)).output (commutatorCircuit K 4 0).polynomial)) =
      FreeAlgebra.coeff modpCounterTargetWord (commutatorCircuit K 4 0).polynomial := by
    conv_lhs => rw [freeAlgebra_eq_sum_monomials (commutatorCircuit K 4 0).polynomial]
    have hlin : ∀ (u : Finset (FreeMonoid (Fin 2))) (c : FreeMonoid (Fin 2) → K),
        (stepOneAutomaton K 2 17 (by omega)).output
          (∑ w ∈ u, c w • FreeMonoid.lift (FreeAlgebra.ι K) w) =
        ∑ w ∈ u, (MvPolynomial.C (c w) : StepOneCoeff K 2 17) •
          (stepOneAutomaton K 2 17 (by omega)).output (FreeMonoid.lift (FreeAlgebra.ι K) w) := by
      intro u c
      induction u using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, SubstitutionNFA.output_add, SubstitutionNFA.output_smul, ih,
          Finset.sum_insert ha, ← algebraMap_smul (StepOneCoeff K 2 17)]
        rfl
    rw [hlin, map_sum, map_sum]
    have hterm_w : ∀ w ∈ wordSupport (commutatorCircuit K 4 0).polynomial,
        MvPolynomial.eval (modpCounterSigma K) (FreeAlgebra.coeff modpCounterXiWord
          ((MvPolynomial.C (FreeAlgebra.coeff w (commutatorCircuit K 4 0).polynomial) :
            StepOneCoeff K 2 17) •
            (stepOneAutomaton K 2 17 (by omega)).output (FreeMonoid.lift (FreeAlgebra.ι K) w))) =
        if w = modpCounterTargetWord then
          FreeAlgebra.coeff w (commutatorCircuit K 4 0).polynomial
        else 0 := by
      intro w hw
      have hlen : w.toList.length = 32 := hf_hom w (mem_wordSupport.mp hw)
      rw [map_smul, smul_eq_mul, map_mul, MvPolynomial.eval_C, SubstitutionNFA.output_eq_sum,
        stepOneAutomaton_accept, stepOneAutomaton_start, Finset.sum_singleton,
        SubstitutionNFA.evalPoly_monomial]
      have he := stepOneAutomaton_evalWord (K := K) (n := 2) (s := 17) (by omega)
        w.toList ⟨0, by omega⟩ ⟨16, by omega⟩
      rw [FreeMonoid.ofList_toList] at he
      rw [he, map_sum, map_sum]
      let e32 : (Fin w.toList.length → StepOneKind) ≃ (Fin 32 → StepOneKind) :=
        Equiv.arrowCongr (finCongr hlen) (Equiv.refl StepOneKind)
      rw [Fintype.sum_equiv e32 _ (fun ρ =>
        MvPolynomial.eval (modpCounterSigma K) (FreeAlgebra.coeff modpCounterXiWord
          (if stepOneRunState (by omega) (⟨0, by omega⟩ : Fin 17) (List.ofFn ρ) =
              some (⟨16, by omega⟩ : Fin 17) then
            stepOnePathMonomial K (by omega) (⟨0, by omega⟩ : Fin 17) w.toList (List.ofFn ρ)
          else 0)))
        (fun ρ => by
          have hle : List.ofFn ρ = List.ofFn (e32 ρ) :=
            List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i hi1 hi2 => by
              simp only [List.getElem_ofFn, e32, Equiv.arrowCongr_apply, finCongr_symm]
              rfl
          rw [hle])]
      rw [Fintype.sum_eq_single modpCounterRho]
      · have hxi_eq :
            stepOnePathXi (by omega) (⟨0, by omega⟩ : Fin 17) (List.ofFn modpCounterRho) =
              modpCounterXiWord := rfl
        simp only [hrun_ρ₀, ↓reduceIte, stepOnePathMonomial_eq, map_smul,
          FreeAlgebra.coeff_lift_ι, hxi_eq, Finsupp.single_eq_same, smul_eq_mul, mul_one,
          modpCounter_comm_eval K w.toList hlen]
        have hiff : w.toList = modpCounterTargetWord.toList ↔ w = modpCounterTargetWord :=
          ⟨fun h => by
            rw [← FreeMonoid.ofList_toList w, ← FreeMonoid.ofList_toList modpCounterTargetWord, h],
           fun h => congrArg FreeMonoid.toList h⟩
        rw [if_congr hiff rfl rfl]
        split_ifs <;> simp only [mul_one, mul_zero]
      · intro ρ hne
        by_cases hr : stepOneRunState (by omega) (⟨0, by omega⟩ : Fin 17) (List.ofFn ρ) =
            some ⟨16, by omega⟩
        · simp only [hr, ↓reduceIte, stepOnePathMonomial_eq, map_smul, FreeAlgebra.coeff_lift_ι,
            smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
          have hne_xi :
              stepOnePathXi (by omega) ⟨0, by omega⟩ (List.ofFn ρ) ≠ modpCounterXiWord :=
            fun h => hne (modpCounter_path_unique ρ hr h)
          simp only [hne_xi, ↓reduceIte, map_zero]
        · simp only [hr, ↓reduceIte, map_zero]
    rw [Finset.sum_congr rfl hterm_w, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [mem_wordSupport, not_not] at hmem; exact hmem.symm
  have hcoeff1 :
      FreeAlgebra.coeff modpCounterTargetWord (commutatorCircuit K 4 0).polynomial = 1 := by
    rw [commutatorCircuit_polynomial, map_sub]
    simp only [show (2 : ℕ) ^ 4 = 16 from rfl, show (2 : ℕ) ^ 0 = 1 from rfl]
    have hA_hom : ((FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ 16).IsHomogeneous 16 := by
      intro u hu; rw [coeff_sum_var_pow] at hu; by_contra h; simp [h] at hu
    have hlen16 : ((FreeMonoid.of (1 : Fin 2)) ^ 16).toList.length = 16 := by
      rw [hpow_l, List.length_replicate]
    have h1 : FreeAlgebra.coeff modpCounterTargetWord
        ((FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ 16 *
          (FreeAlgebra.ι K (0 : Fin 2) ^ 16) ^ 1) = 1 := by
      rw [pow_one, modpCounterTargetWord,
        FreeAlgebra.coeff_mul_mul_of_isHomogeneous _ _ _ (by rw [hlen16]; exact hA_hom),
        coeff_sum_var_pow, coeff_var_pow, hlen16]; simp
    have h2 : FreeAlgebra.coeff modpCounterTargetWord
        ((FreeAlgebra.ι K (0 : Fin 2) ^ 16) ^ 1 *
          (FreeAlgebra.ι K (0 : Fin 2) + FreeAlgebra.ι K 1) ^ 16) = 0 := by
      rw [pow_one, FreeAlgebra.coeff_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [coeff_var_pow]
      by_cases heq :
          FreeMonoid.ofList (modpCounterTargetWord.toList.take i) = (FreeMonoid.of (0 : Fin 2)) ^ 16
      · have hlen_i : min i modpCounterTargetWord.toList.length = 16 := by
          have := congrArg (fun z : FreeMonoid (Fin 2) => z.toList.length) heq
          simpa [hpow_l] using this
        have hhead := congrArg (fun z : FreeMonoid (Fin 2) => z.toList[0]?) heq
        have hi0 : 0 < i := by omega
        have hwt0 : modpCounterTargetWord.toList[0]? = some 1 := by
          simp [modpCounterTargetWord, FreeMonoid.toList_mul, hpow_l, List.replicate_succ]
        have hlhs :
            (FreeMonoid.ofList (modpCounterTargetWord.toList.take i)).toList[0]? = some 1 := by
          simp [hi0, hwt0]
        have hrhs : ((FreeMonoid.of (0 : Fin 2)) ^ 16).toList[0]? = some 0 := by
          simp [hpow_l, List.replicate_succ]
        rw [hlhs, hrhs] at hhead; simp at hhead
      · simp [heq]
    rw [h1, h2, sub_zero]
  rw [heval_f', hcoeff1] at hc
  exact one_ne_zero hc

/-- **Disproof A of Lemma `lem-modp-counting`** (`main.tex:876-880`):
Take `commutatorCircuit K 4 0` (`s = 17`, `D₁ = 16 = s - 1`, `D₂ = 2`) over ANY field `K`.
1. `f ≠ 0`, `f̂ = 0`, AND the Step-1 output `f' = f̂ + F = F` is **nonzero**.
2. For EVERY scalar specialization `σ : CommVar 2 17 → K`, letting `f̃ = specializeStepOne σ f'`:
   for EVERY support-preserving coefficient modification `f̃' : FreeAlgebra K (Fin 17)`
   (`wordSupport f̃' ⊆ wordSupport f̃`, `main.tex:872, 879`), Step 2 annihilates `f̃'` identically:
   `(stepTwoAutomaton K 17 _).output f̃' = 0`. -/
theorem refute_lemma_modp_counting_from_step1 (K : Type*) [Field K] :
    let C := commutatorCircuit K 4 0
    let f' := (stepOneAutomaton K 2 17 (by omega)).output C.polynomial
    C.circuit.totalNodeCount = 17 ∧
    C.polynomial ≠ 0 ∧
    stepOneStructuredPart K (s := 17) (by omega) 16 2 C.polynomial = 0 ∧
    f' ≠ 0 ∧
    ∀ (σ : CommVar 2 17 → K) (fTilde' : FreeAlgebra K (Fin 17)),
      wordSupport fTilde' ⊆ wordSupport (specializeStepOne σ f') →
      (stepTwoAutomaton K 17 (by omega)).output fTilde' = 0 := by
  classical
  dsimp only
  have hgen := refute_lemma_gen_proj_general (K := K) 4 0
  have htot : (commutatorCircuit K 4 0).circuit.totalNodeCount = 17 := hgen.2.2.1
  have hf_ne : (commutatorCircuit K 4 0).polynomial ≠ 0 := hgen.2.2.2.1
  have hfhat0 : stepOneStructuredPart K (s := 17) (by omega) 16 2
      (commutatorCircuit K 4 0).polynomial = 0 := by
    have hcast : ∀ {s₁ s₂ : ℕ} (_ : s₁ = s₂) (h1 : 2 ≤ s₁) (h2 : 2 ≤ s₂)
        (f : FreeAlgebra K (Fin 2)),
        stepOneStructuredPart K (s := s₁) h1 16 2 f = 0 →
        stepOneStructuredPart K (s := s₂) h2 16 2 f = 0 := by
      rintro _ _ rfl _ _ _ hx; exact hx
    exact hcast htot _ _ _ hgen.2.2.2.2
  have hf'_ne := modpCounter_stepOne_ne_zero K
  refine ⟨htot, hf_ne, hfhat0, hf'_ne, ?_⟩
  intro σ fTilde' hsub
  have hsingle_pat : ∀ w ∈ wordSupport fTilde', ∃ pat : XiPattern 17, w = pat.toWord := by
    intro w hw
    have hw' := hsub hw
    rw [mem_wordSupport, coeff_specializeStepOne] at hw'
    have hcoeff_ne : FreeAlgebra.coeff w
        ((stepOneAutomaton K 2 17 (by omega)).output (commutatorCircuit K 4 0).polynomial) ≠ 0 :=
      fun h0 => hw' (by rw [h0, map_zero])
    rw [claim_f_hat_spurious (by omega) 16 2, hfhat0, zero_add, stepOneSpuriousPart_eq,
      map_sum] at hcoeff_ne
    obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    rw [map_smul, smul_eq_mul] at hu_ne
    have hcw := right_ne_zero_of_mul hu_ne
    rw [stepOneCaseTwoWord_eq, map_sum] at hcw
    obtain ⟨ρ, _, hρ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcw
    have hcond : stepOneRunState (by omega) (⟨0, by omega⟩ : Fin 17) (List.ofFn ρ) =
        some ⟨16, by omega⟩ ∧ IsCaseTwoPath 16 2 (List.ofFn ρ) := by
      by_contra hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc), map_zero] at hρ_ne
      exact hρ_ne rfl
    simp only [hcond, and_self, ↓reduceIte, stepOnePathMonomial_eq, map_smul,
      FreeAlgebra.coeff_lift_ι, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero] at hρ_ne
    have hxi_eq : stepOnePathXi (by omega) ⟨0, by omega⟩ (List.ofFn ρ) = w := by
      by_contra hne
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hρ_ne
      exact hρ_ne rfl
    have hlen_u : u.toList.length = 32 :=
      (commutatorCircuit K 4 0).isHomogeneous_polynomial u (mem_wordSupport.mp hu)
    obtain ⟨pats, hpos, hxi_pats, hmap_pats⟩ :=
      splitByReset_xiPatterns (by omega) (List.ofFn ρ) hcond.1
    have hsum_len : (pats.map fun p => ∑ r : Fin 17, p.exp r).sum = 32 := by
      rw [hmap_pats, ← List.length_flatten, flatten_splitByReset, List.length_ofFn, hlen_u]
    have hge16 : ∀ p ∈ pats, 16 ≤ ∑ r : Fin 17, p.exp r := fun p _ => by
      have := p.sub_one_le_totalExp; rw [XiPattern.totalExp_eq] at this; exact this
    have hlen_le2 : pats.length ≤ 2 := by
      have hlb : 16 * pats.length ≤ (pats.map fun p => ∑ r : Fin 17, p.exp r).sum := by
        clear hsum_len hxi_pats hmap_pats hpos
        induction pats with
        | nil => simp
        | cons a t iht =>
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
          have ha := hge16 a (by simp)
          have ht := iht (fun p hp => hge16 p (List.mem_cons_of_mem a hp))
          omega
      omega
    have hlen1 : pats.length = 1 := by
      by_contra hne1
      have hlen2 : pats.length = 2 := by omega
      cases pats with
      | nil => simp at hlen2
      | cons p1 rest =>
        cases rest with
        | nil => simp at hlen2
        | cons p2 rest2 =>
          cases rest2 with
          | cons _ _ => simp at hlen2
          | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero] at hsum_len
            have h1 := hge16 p1 (by simp)
            have h2 := hge16 p2 (by simp)
            have heq1 : (∑ r : Fin 17, p1.exp r) = 16 := by omega
            have heq2 : (∑ r : Fin 17, p2.exp r) = 16 := by omega
            have hc1 : IsCaseOnePath 16 2 (List.ofFn ρ) := by
              rw [isCaseOnePath_iff, ← hmap_pats]; simp [heq1, heq2]
            exact (isCaseTwoPath_iff 16 2 _).mp hcond.2 hc1
    cases pats with
    | nil => simp at hlen1
    | cons p rest =>
      have hr_nil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
      subst hr_nil
      exact ⟨p, by rw [← hxi_eq, hxi_pats]; simp⟩
  conv_lhs => rw [freeAlgebra_eq_sum_monomials fTilde']
  have hlin : ∀ (u : Finset (FreeMonoid (Fin 17))) (c : FreeMonoid (Fin 17) → K),
      (stepTwoAutomaton K 17 (by omega)).output
        (∑ w ∈ u, c w • FreeMonoid.lift (FreeAlgebra.ι K) w) =
      ∑ w ∈ u, c w • (stepTwoAutomaton K 17 (by omega)).output
        (FreeMonoid.lift (FreeAlgebra.ι K) w) := by
    intro u c
    induction u using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, SubstitutionNFA.output_add, SubstitutionNFA.output_smul, ih,
        Finset.sum_insert ha]
  rw [hlin]
  refine Finset.sum_eq_zero fun w hw => ?_
  obtain ⟨pat, rfl⟩ := hsingle_pat w hw
  have hout := stepTwoAutomaton_output_xiPatterns (K := K) (s := 17) (D₂ := 1) (by omega)
    (fun _ => pat)
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hout
  rw [hout]
  have hsum0 : ∑ J ∈ ((Finset.univ : Finset (Fin 1)).powersetCard (17 - 1)).attach,
      chiMonomial K J.1 (Finset.mem_powersetCard.mp J.2).2 •
        liftZetaAlg
          (sparsifyProd (fun _ => FreeMonoid.lift (FreeAlgebra.ι K) pat.toWord) J.1) = 0 := by
    refine Finset.sum_eq_zero fun J _ => ?_
    have hc := (Finset.mem_powersetCard.mp J.2).2
    have hle : #J.1 ≤ 1 := (Finset.card_le_univ _).trans (by simp)
    omega
  rw [hsum0, smul_zero]

/-- **Existential negation of Lemma `lem-modp-counting`** (`main.tex:876-880`):
over EVERY field `K`, there exists a depth-5 `+`-regular circuit `C` (`s = 17, D₁ = 16 = s - 1,
D₂ = 2`) with `C.polynomial ≠ 0` and nonzero Step-1 output `f' ≠ 0`, such that there exists NO
scalar specialization `σ` and NO support-preserving coefficient modification `f̃'` surviving Step 2
(`¬ ∃ σ f̃', wordSupport f̃' ⊆ wordSupport (specializeStepOne σ f') ∧ stepTwo.output f̃' ≠ 0`). -/
theorem refute_lemma_modp_counting (K : Type*) [Field K] :
    ∃ (C : PlusRegularCircuit.Rooted K 2 2 1 (2 * 16)),
      C.circuit.plusDepth = 3 ∧
      C.circuit.altDepth = 5 ∧
      C.circuit.totalNodeCount = 17 ∧
      C.circuit.totalNodeCount - 1 ≤ 16 ∧
      C.polynomial ≠ 0 ∧
      (stepOneAutomaton K 2 17 (by omega)).output C.polynomial ≠ 0 ∧
      ¬ (∃ (σ : CommVar 2 17 → K) (fTilde' : FreeAlgebra K (Fin 17)),
        wordSupport fTilde' ⊆
          wordSupport (specializeStepOne σ
            ((stepOneAutomaton K 2 17 (by omega)).output C.polynomial)) ∧
        (stepTwoAutomaton K 17 (by omega)).output fTilde' ≠ 0) := by
  obtain ⟨hpd, had, _, _⟩ := commutatorCircuit_counts K 4 0
  obtain ⟨htot, hf_ne, _, hf'_ne, hann⟩ := refute_lemma_modp_counting_from_step1 K
  refine ⟨commutatorCircuit K 4 0, hpd, had, htot, by omega, hf_ne, hf'_ne, ?_⟩
  rintro ⟨σ, fTilde', hsub, hne⟩
  exact hne (hann σ fTilde' hsub)

/-- Exact scalar multiplier applied by the Case-2 modulo-`p` counting automaton (`RemainderNFA`,
Appendix D `main.tex:1487-1496`) to a concatenation of `XiPattern`s: counts the number of
`ξ`-patterns whose total exponent is congruent to `D₁` modulo `p`. -/
def modpCaseTwoScale {s : ℕ} (D₁ p : ℕ) (pats : List (XiPattern s)) : ℕ :=
  (pats.filter fun pat => pat.totalExp % p == D₁ % p).length

/-- **Disproof B of Lemma `lem-modp-counting`** (Appendix D Case 2, `main.tex:1474-1507`):
For EVERY field `K`, EVERY `s ≥ 3`, `D₁ ≥ s`, `D₂ ≥ s + 3`, there exist explicit polynomials
`f̂₁` (1 good `D₂`-block monomial `m₀ = p₀^{D₂}` of uniform block length `D₁`) and
`F₁` (2 bad `D₂`-block monomials `m₁, m₂` with `N = D₂` blocks each, where `m₁` has 2 blocks of
length `D₁ ± 1` and `m₂` has 4 blocks of length `D₁ ± 1`), such that:
1. `f̂₁ ≠ 0`, `F₁ ≠ 0`, and `m₀, m₁, m₂` are pairwise distinct;
2. Under Step 2 (`J = {0, ..., s - 2}`, leaving the last 4 blocks commutative) and Step 3,
   all three monomials `m₀, m₁, m₂` produce the EXACT SAME commutative monomial
   (`p₋^{(c)} p₊^{(c)} = (p₀^{(c)})^2`), with initial contributions `1 + (-2) + 1 = 0`
   (so `f̂₃^{(c)} + F₃^{(c)} = 0` on this target monomial);
3. For **EVERY** prime `p` (`p.Prime`), the Case-2 modulo-`p` counting automaton (`RemainderNFA`)
   scales `m₀, m₁, m₂` by `D₂`, `D₂ - 2`, `D₂ - 4`, whose weighted sum is
   `(D₂ : K) * 1 + (D₂ - 2 : K) * (-2) + (D₂ - 4 : K) * 1 = 0`.
Thus the Case-2 automaton fails to break the cancellation for every prime `p`. -/
theorem refute_lemma_modp_counting_case2_automaton (K : Type*) [Field K] {s D₁ D₂ : ℕ}
    (hs : 3 ≤ s) (hD₁ : s ≤ D₁) (hD₂ : s + 3 ≤ D₂) :
    let p₀ : XiPattern s :=
      ⟨fun r => if r.1 = 0 then 2 else if r.1 + 1 < s then 1 else D₁ - s,
       fun r hr => by split_ifs <;> omega⟩
    let pMinus : XiPattern s :=
      ⟨fun r => if r.1 = 0 then 1 else if r.1 + 1 < s then 1 else D₁ - s,
       fun r hr => by split_ifs <;> omega⟩
    let pPlus : XiPattern s :=
      ⟨fun r => if r.1 = 0 then 3 else if r.1 + 1 < s then 1 else D₁ - s,
       fun r hr => by split_ifs <;> omega⟩
    let pats₀ : List (XiPattern s) := List.replicate D₂ p₀
    let pats₁ : List (XiPattern s) := List.replicate (D₂ - 2) p₀ ++ [pMinus, pPlus]
    let pats₂ : List (XiPattern s) :=
      List.replicate (D₂ - 4) p₀ ++ [pMinus, pPlus, pMinus, pPlus]
    pats₀.length = D₂ ∧ pats₁.length = D₂ ∧ pats₂.length = D₂ ∧
    p₀.totalExp = D₁ ∧ pMinus.totalExp = D₁ - 1 ∧ pPlus.totalExp = D₁ + 1 ∧
    (pats₀.map XiPattern.toWord).prod ≠ (pats₁.map XiPattern.toWord).prod ∧
    (pats₀.map XiPattern.toWord).prod ≠ (pats₂.map XiPattern.toWord).prod ∧
    (pats₁.map XiPattern.toWord).prod ≠ (pats₂.map XiPattern.toWord).prod ∧
    abelianize (FreeMonoid.lift (FreeAlgebra.ι K) pMinus.toWord : FreeAlgebra K (Fin s)) *
      abelianize (FreeMonoid.lift (FreeAlgebra.ι K) pPlus.toWord : FreeAlgebra K (Fin s)) =
      abelianize (FreeMonoid.lift (FreeAlgebra.ι K) p₀.toWord : FreeAlgebra K (Fin s)) ^ 2 ∧
    ((1 : K) + (-2 : K) + 1 = 0) ∧
    (∀ p : ℕ, p.Prime →
      modpCaseTwoScale D₁ p pats₀ = D₂ ∧
      modpCaseTwoScale D₁ p pats₁ = D₂ - 2 ∧
      modpCaseTwoScale D₁ p pats₂ = D₂ - 4 ∧
      (modpCaseTwoScale D₁ p pats₀ : K) * 1 +
        (modpCaseTwoScale D₁ p pats₁ : K) * (-2 : K) +
        (modpCaseTwoScale D₁ p pats₂ : K) * 1 = 0) := by
  dsimp only
  let p₀ : XiPattern s :=
    ⟨fun r => if r.1 = 0 then 2 else if r.1 + 1 < s then 1 else D₁ - s,
     fun r hr => by split_ifs <;> omega⟩
  let pMinus : XiPattern s :=
    ⟨fun r => if r.1 = 0 then 1 else if r.1 + 1 < s then 1 else D₁ - s,
     fun r hr => by split_ifs <;> omega⟩
  let pPlus : XiPattern s :=
    ⟨fun r => if r.1 = 0 then 3 else if r.1 + 1 < s then 1 else D₁ - s,
     fun r hr => by split_ifs <;> omega⟩
  have hsum_pat : ∀ (a : ℕ),
      (∑ r : Fin s, if r.1 = 0 then a else if r.1 + 1 < s then 1 else D₁ - s) =
        a + (s - 2) + (D₁ - s) := by
    intro a
    have hsplit : ∑ r : Fin s, (if r.1 = 0 then a else if r.1 + 1 < s then 1 else D₁ - s) =
        (∑ r ∈ Finset.univ.filter fun r : Fin s => r.1 = 0, a) +
        (∑ r ∈ Finset.univ.filter fun r : Fin s => r.1 ≠ 0 ∧ r.1 + 1 < s, 1) +
        (∑ r ∈ Finset.univ.filter fun r : Fin s => r.1 = s - 1, (D₁ - s)) := by
      have h1 : ∀ r : Fin s,
          (if r.1 = 0 then a else if r.1 + 1 < s then 1 else D₁ - s) =
          (if r.1 = 0 then a else 0) +
          (if r.1 ≠ 0 ∧ r.1 + 1 < s then 1 else 0) +
          (if r.1 = s - 1 then D₁ - s else 0) := by
        intro r
        by_cases h0 : r.1 = 0
        · have hns : (0 : ℕ) ≠ s - 1 := by omega
          simp [h0, hns]
        · by_cases hlt : r.1 + 1 < s
          · have hns : r.1 ≠ s - 1 := by omega
            simp [h0, hlt, hns]
          · have hs1 : r.1 = s - 1 := by omega
            have hns0 : s - 1 ≠ 0 := by omega
            have hnotlt : ¬ (s - 1 + 1 < s) := by omega
            simp [hs1, hns0, hnotlt]
      rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hsplit]
    have hc0 : #(Finset.univ.filter fun r : Fin s => r.1 = 0) = 1 := by
      have : (Finset.univ.filter fun r : Fin s => r.1 = 0) = {⟨0, by omega⟩} := by
        ext r; simp [Fin.ext_iff]
      rw [this, Finset.card_singleton]
    have hcs : #(Finset.univ.filter fun r : Fin s => r.1 = s - 1) = 1 := by
      have : (Finset.univ.filter fun r : Fin s => r.1 = s - 1) = {⟨s - 1, by omega⟩} := by
        ext r; simp [Fin.ext_iff]
      rw [this, Finset.card_singleton]
    have hcmid : #(Finset.univ.filter fun r : Fin s => r.1 ≠ 0 ∧ r.1 + 1 < s) = s - 2 := by
      have hbi : (Finset.univ.filter fun r : Fin s => r.1 ≠ 0 ∧ r.1 + 1 < s) =
          Finset.image (fun t : Fin (s - 2) => (⟨t.1 + 1, by omega⟩ : Fin s)) Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨h0, hlt⟩ => ⟨⟨r.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨t, ht⟩ => by subst ht; dsimp; omega⟩
      have hinj_mid : Function.Injective
          (fun t : Fin (s - 2) => (⟨t.1 + 1, by omega⟩ : Fin s)) := fun _ _ h => by
        ext; have := congrArg Fin.val h; dsimp at this; omega
      rw [hbi, Finset.card_image_of_injective _ hinj_mid, Finset.card_univ, Fintype.card_fin]
    simp [hc0, hcs, hcmid]
  have hp0_tot : p₀.totalExp = D₁ := by rw [XiPattern.totalExp_eq, hsum_pat]; omega
  have hpm_tot : pMinus.totalExp = D₁ - 1 := by rw [XiPattern.totalExp_eq, hsum_pat]; omega
  have hpp_tot : pPlus.totalExp = D₁ + 1 := by rw [XiPattern.totalExp_eq, hsum_pat]; omega
  have hp_ne_0p : p₀ ≠ pPlus := fun h => by
    have := congrArg (fun p : XiPattern s => p.exp ⟨0, by omega⟩) h; simp [p₀, pPlus] at this
  have hp_ne_0m : p₀ ≠ pMinus := fun h => by
    have := congrArg (fun p : XiPattern s => p.exp ⟨0, by omega⟩) h; simp [p₀, pMinus] at this
  have h01 : ((List.replicate D₂ p₀).map XiPattern.toWord).prod ≠
      ((List.replicate (D₂ - 2) p₀ ++ [pMinus, pPlus]).map XiPattern.toWord).prod := by
    intro h
    have hlist := xiPatterns_prod_injective hs _ _ h
    have hget := congrArg (fun l : List (XiPattern s) => l[D₂ - 1]?) hlist
    have h1 : (List.replicate D₂ p₀)[D₂ - 1]? = some p₀ := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
    have h2 : (List.replicate (D₂ - 2) p₀ ++ [pMinus, pPlus])[D₂ - 1]? = some pPlus := by
      rw [List.getElem?_append_right (by simp; omega)]
      have : D₂ - 1 - (List.replicate (D₂ - 2) p₀).length = 1 := by simp; omega
      rw [this]; rfl
    rw [h1, h2] at hget
    exact hp_ne_0p (Option.some.inj hget)
  have h02 : ((List.replicate D₂ p₀).map XiPattern.toWord).prod ≠
      ((List.replicate (D₂ - 4) p₀ ++ [pMinus, pPlus, pMinus, pPlus]).map
        XiPattern.toWord).prod := by
    intro h
    have hlist := xiPatterns_prod_injective hs _ _ h
    have hget := congrArg (fun l : List (XiPattern s) => l[D₂ - 1]?) hlist
    have h1 : (List.replicate D₂ p₀)[D₂ - 1]? = some p₀ := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]
    have h2 :
        (List.replicate (D₂ - 4) p₀ ++ [pMinus, pPlus, pMinus, pPlus])[D₂ - 1]? = some pPlus := by
      rw [List.getElem?_append_right (by simp; omega)]
      have : D₂ - 1 - (List.replicate (D₂ - 4) p₀).length = 3 := by simp; omega
      rw [this]; rfl
    rw [h1, h2] at hget
    exact hp_ne_0p (Option.some.inj hget)
  have h12 : ((List.replicate (D₂ - 2) p₀ ++ [pMinus, pPlus]).map XiPattern.toWord).prod ≠
      ((List.replicate (D₂ - 4) p₀ ++ [pMinus, pPlus, pMinus, pPlus]).map
        XiPattern.toWord).prod := by
    intro h
    have hlist := xiPatterns_prod_injective hs _ _ h
    have hget := congrArg (fun l : List (XiPattern s) => l[D₂ - 4]?) hlist
    have h1 : (List.replicate (D₂ - 2) p₀ ++ [pMinus, pPlus])[D₂ - 4]? = some p₀ := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
        List.getElem_replicate]
    have h2 :
        (List.replicate (D₂ - 4) p₀ ++ [pMinus, pPlus, pMinus, pPlus])[D₂ - 4]? = some pMinus := by
      rw [List.getElem?_append_right (by simp)]
      have : D₂ - 4 - (List.replicate (D₂ - 4) p₀).length = 0 := by simp
      rw [this]; rfl
    rw [h1, h2] at hget
    exact hp_ne_0m (Option.some.inj hget)
  have hcomm_collapse :
      abelianize (FreeMonoid.lift (FreeAlgebra.ι K) pMinus.toWord : FreeAlgebra K (Fin s)) *
      abelianize (FreeMonoid.lift (FreeAlgebra.ι K) pPlus.toWord : FreeAlgebra K (Fin s)) =
      abelianize (FreeMonoid.lift (FreeAlgebra.ι K) p₀.toWord : FreeAlgebra K (Fin s)) ^ 2 := by
    rw [abelianize_monomial, abelianize_monomial, abelianize_monomial, sq,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : K)) ?_
    ext r
    simp only [Finsupp.add_apply, XiPattern.toWord_eq, wordDegree_orderedWord]
    dsimp [p₀, pMinus, pPlus]
    split_ifs <;> omega
  refine ⟨by simp, by simp; omega, by simp; omega, hp0_tot, hpm_tot, hpp_tot,
    h01, h02, h12, hcomm_collapse, by ring, ?_⟩
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  have hmod_m : (D₁ - 1) % p ≠ D₁ % p := by
    intro heq
    have hdvd : p ∣ D₁ - (D₁ - 1) := (Nat.modEq_iff_dvd' (by omega)).mp heq
    have h1 : D₁ - (D₁ - 1) = 1 := by omega
    rw [h1] at hdvd
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  have hmod_p : (D₁ + 1) % p ≠ D₁ % p := by
    intro heq
    have hdvd : p ∣ (D₁ + 1) - D₁ := (Nat.modEq_iff_dvd' (by omega)).mp heq.symm
    have h1 : (D₁ + 1) - D₁ = 1 := by omega
    rw [h1] at hdvd
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  have hsc0 : modpCaseTwoScale D₁ p (List.replicate D₂ p₀) = D₂ := by
    simp [modpCaseTwoScale, hp0_tot]
  have hsc1 : modpCaseTwoScale D₁ p (List.replicate (D₂ - 2) p₀ ++ [pMinus, pPlus]) = D₂ - 2 := by
    simp [modpCaseTwoScale, List.filter_append, hp0_tot, hpm_tot, hpp_tot, hmod_m, hmod_p]
  have hsc2 : modpCaseTwoScale D₁ p
      (List.replicate (D₂ - 4) p₀ ++ [pMinus, pPlus, pMinus, pPlus]) = D₂ - 4 := by
    simp [modpCaseTwoScale, List.filter_append, hp0_tot, hpm_tot, hpp_tot, hmod_m, hmod_p]
  refine ⟨hsc0, hsc1, hsc2, ?_⟩
  rw [hsc0, hsc1, hsc2]
  have hc2 : ((D₂ - 2 : ℕ) : K) = (D₂ : K) - 2 := Nat.cast_sub (by omega)
  have hc4 : ((D₂ - 4 : ℕ) : K) = (D₂ : K) - 4 := Nat.cast_sub (by omega)
  rw [hc2, hc4]
  ring

/-! ### Part 2: Joint non-vacuity witnesses on intended-domain objects -/

/-- **Joint non-vacuity witness** on intended-domain objects over `ℚ`:
1. `positiveDepth5Circuit ℚ` is a depth-5 `+`-regular circuit (`s = 19, D₁ = 32 ≥ s - 1, D₂ = 2`)
   computing a nonzero polynomial with nonzero Step-1 structured part `f̂ ≠ 0` and nonzero Step-1
   output `f' ≠ 0`.
2. Non-degenerate witnesses for `product_sparsification` and `com_conversion`.
3. Non-degenerate witness for `prop_modp_automaton`. -/
theorem standing_hypotheses_nonvacuous :
    (let C := positiveDepth5Circuit ℚ
     C.circuit.plusDepth = 3 ∧ C.circuit.altDepth = 5 ∧ C.circuit.totalNodeCount = 19 ∧
     C.polynomial ≠ 0 ∧
     stepOneStructuredPart ℚ (s := 19) (by omega) 32 2 C.polynomial ≠ 0 ∧
     (stepOneAutomaton ℚ 2 19 (by omega)).output C.polynomial ≠ 0) ∧
    (∃ (Q : Fin 2 → Fin 2 → FreeAlgebra ℚ (Fin 3)),
      (∀ i j, IsOrderedPowerSum (Q i j)) ∧
      (∀ i j, (Q i j).IsHomogeneous 1) ∧
      (∑ i : Fin 2, (List.ofFn fun j => Q i j).prod) ≠ 0 ∧
      (stepThreeAutomaton ℚ 2 3 (by omega) (by omega)).output
        (∑ i : Fin 2, (List.ofFn fun j => Q i j).prod) ≠ 0) ∧
    (∃ (p : ℕ) (hp : 0 < p), (p : ℝ) ≤ 4.4 * Real.log (10 : ℕ) ∧
      (modLengthDFA Bool p hp).eval [true, false, true] ≠
      (modLengthDFA Bool p hp).eval [true, false, true, false, true]) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    obtain ⟨hpd, had, _, htot⟩ := positiveDepth5Circuit_counts ℚ
    have hpoly : (positiveDepth5Circuit ℚ).polynomial =
        (FreeAlgebra.ι ℚ (0 : Fin 2) + FreeAlgebra.ι ℚ 1) ^ 32 *
          FreeAlgebra.ι ℚ (0 : Fin 2) ^ 32 :=
      positiveDepth5Circuit_polynomial
    have hne : (positiveDepth5Circuit ℚ).polynomial ≠ 0 := by
      intro h0; rw [hpoly] at h0
      let w : FreeMonoid (Fin 2) := (FreeMonoid.of 1) ^ 32 * (FreeMonoid.of 0) ^ 32
      have hA_hom : ((FreeAlgebra.ι ℚ (0 : Fin 2) + FreeAlgebra.ι ℚ 1) ^ 32).IsHomogeneous 32 :=
        fun u hu => by rw [coeff_sum_var_pow] at hu; by_contra h; simp [h] at hu
      have hlen : ((FreeMonoid.of (1 : Fin 2)) ^ 32).toList.length = 32 := by
        have hp : ∀ t, ((FreeMonoid.of (1 : Fin 2)) ^ t).toList.length = t := by
          intro t; induction t with | zero => simp | succ t ih =>
            rw [pow_succ', FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of, ih]
            simp; omega
        exact hp 32
      have hc := congrArg (FreeAlgebra.coeff w) h0
      rw [map_zero, FreeAlgebra.coeff_mul_mul_of_isHomogeneous _ _ _ (by rw [hlen]; exact hA_hom),
        coeff_sum_var_pow, coeff_var_pow, hlen] at hc
      simp at hc
    have hhat_ne : stepOneStructuredPart ℚ (s := 19) (by omega) 32 2
        (positiveDepth5Circuit ℚ).polynomial ≠ 0 := by
      let Q : Fin 1 → Fin 2 → FreeAlgebra ℚ (Fin 2) := fun _ j =>
        if j.1 = 0 then (FreeAlgebra.ι ℚ (0 : Fin 2) + FreeAlgebra.ι ℚ 1) ^ 32
        else FreeAlgebra.ι ℚ (0 : Fin 2) ^ 32
      have hQ_hom : ∀ i j, (Q i j).IsHomogeneous 32 := by
        intro _ j; dsimp [Q]; split_ifs
        · exact fun u hu => by rw [coeff_sum_var_pow] at hu; by_contra h; simp [h] at hu
        · exact fun u hu => by
            rw [coeff_var_pow] at hu
            have hu_eq : u = (FreeMonoid.of 0) ^ 32 := by by_contra h; simp [h] at hu
            subst hu_eq
            have hp : ∀ t, ((FreeMonoid.of (0 : Fin 2)) ^ t).toList.length = t := by
              intro t; induction t with | zero => simp | succ t ih =>
                rw [pow_succ', FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of, ih]
                simp; omega
            exact hp 32
      have hpoly_q : (positiveDepth5Circuit ℚ).polynomial =
          ∑ i : Fin 1, (List.ofFn fun j : Fin 2 => Q i j).prod := by
        rw [hpoly]; simp [List.ofFn_succ, Q]
      rw [hpoly_q, claim_f_hat_form (by omega) (by omega) (by omega) Q hQ_hom]
      intro h0
      let Ξ : StepOneAlg ℚ 2 19 :=
        ∑ I ∈ ((Finset.univ : Finset (Fin 32)).powersetCard 18).attach,
          FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff ℚ 2 19))
            (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2)
      let cA : StepOneCoeff ℚ 2 19 :=
        (∏ r : Fin 18,
          (MvPolynomial.X (Sum.inr (r, (0 : Fin 2))) + MvPolynomial.X (Sum.inr (r, 1)))) *
          (MvPolynomial.X (Sum.inl (0 : Fin 2)) + MvPolynomial.X (Sum.inl 1)) ^ (32 - 18)
      let cB : StepOneCoeff ℚ 2 19 :=
        (∏ r : Fin 18, MvPolynomial.X (Sum.inr (r, (0 : Fin 2)))) *
          (MvPolynomial.X (Sum.inl (0 : Fin 2))) ^ (32 - 18)
      have hhat0 : stepOneFactorHat (s := 19) (D₁ := 32) ℚ (Q 0 0) = cA • Ξ := by
        rw [stepOneFactorHat_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [Q, Fin.val_zero, ↓reduceIte]
        rw [polySubsetComm_sum_var_pow I.1 (Finset.mem_powersetCard.mp I.2).2]
      have hhat1 : stepOneFactorHat (s := 19) (D₁ := 32) ℚ (Q 0 1) = cB • Ξ := by
        rw [stepOneFactorHat_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [Q, Fin.val_one, one_ne_zero, ↓reduceIte]
        rw [polySubsetComm_var_pow I.1 (Finset.mem_powersetCard.mp I.2).2]
      simp only [Fin.sum_univ_one, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, Fin.succ_zero_eq_one, hhat0, hhat1, smul_mul_smul_comm] at h0
      let I₀ : Finset (Fin 32) := Finset.univ.filter fun t : Fin 32 => t.1 < 18
      have hI₀_card : #I₀ = 18 := by
        have hbi :
            I₀ = Finset.image (fun t : Fin 18 => (⟨t.1, by omega⟩ : Fin 32)) Finset.univ := by
          ext t; simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨t.1, h⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.2⟩
        have hinj_I0 : Function.Injective (fun t : Fin 18 => (⟨t.1, by omega⟩ : Fin 32)) :=
          fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 32 → ℕ) h)
        rw [hbi, Finset.card_image_of_injective _ hinj_I0, Finset.card_univ, Fintype.card_fin]
      let w₀ : FreeMonoid (Fin 19) := xiWordOfSubset I₀ hI₀_card
      have hc := congrArg (fun g : StepOneAlg ℚ 2 19 =>
        MvPolynomial.eval (fun _ => (1 : ℚ)) (FreeAlgebra.coeff (w₀ * w₀) g)) h0
      rw [map_zero, map_zero, map_smul, smul_eq_mul, map_mul, map_mul] at hc
      have hcA1 : MvPolynomial.eval (fun _ => (1 : ℚ)) cA = 2 ^ 32 := by
        simp [cA, map_mul, map_prod, map_pow, map_add]; norm_num
      have hcB1 : MvPolynomial.eval (fun _ => (1 : ℚ)) cB = 1 := by
        simp [cB, map_mul, map_prod, map_pow]
      have hΞ_ge :
          (1 : ℚ) ≤ MvPolynomial.eval (fun _ => (1 : ℚ)) (FreeAlgebra.coeff (w₀ * w₀) (Ξ * Ξ)) := by
        classical
        have hexp : Ξ * Ξ =
            ∑ I ∈ ((Finset.univ : Finset (Fin 32)).powersetCard 18).attach,
              ∑ J ∈ ((Finset.univ : Finset (Fin 32)).powersetCard 18).attach,
                FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff ℚ 2 19))
                  (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2 *
                    xiWordOfSubset J.1 (Finset.mem_powersetCard.mp J.2).2) := by
          dsimp only [Ξ]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]
          simp only [← map_mul]
        rw [hexp, map_sum, map_sum]
        have hnonneg : ∀ I ∈ ((Finset.univ : Finset (Fin 32)).powersetCard 18).attach,
            (0 : ℚ) ≤ MvPolynomial.eval (fun _ => (1 : ℚ))
              (FreeAlgebra.coeff (w₀ * w₀)
                (∑ J ∈ ((Finset.univ : Finset (Fin 32)).powersetCard 18).attach,
                  FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff ℚ 2 19))
                    (xiWordOfSubset I.1 (Finset.mem_powersetCard.mp I.2).2 *
                      xiWordOfSubset J.1 (Finset.mem_powersetCard.mp J.2).2))) := by
          intro I _
          rw [map_sum, map_sum]
          refine Finset.sum_nonneg fun J _ => ?_
          rw [FreeAlgebra.coeff_lift_ι, Finsupp.single_apply]
          split_ifs <;> simp
        let I₀mem : {x // x ∈ (Finset.univ : Finset (Fin 32)).powersetCard 18} :=
          ⟨I₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀_card⟩⟩
        have h1 := Finset.single_le_sum hnonneg (Finset.mem_attach _ I₀mem)
        refine le_trans ?_ h1
        rw [map_sum, map_sum]
        have hnonneg2 : ∀ J ∈ ((Finset.univ : Finset (Fin 32)).powersetCard 18).attach,
            (0 : ℚ) ≤ MvPolynomial.eval (fun _ => (1 : ℚ))
              (FreeAlgebra.coeff (w₀ * w₀)
                (FreeMonoid.lift (FreeAlgebra.ι (StepOneCoeff ℚ 2 19))
                  (xiWordOfSubset I₀mem.1 (Finset.mem_powersetCard.mp I₀mem.2).2 *
                    xiWordOfSubset J.1 (Finset.mem_powersetCard.mp J.2).2))) := by
          intro J _; rw [FreeAlgebra.coeff_lift_ι, Finsupp.single_apply]; split_ifs <;> simp
        have h2 := Finset.single_le_sum hnonneg2 (Finset.mem_attach _ I₀mem)
        refine le_trans ?_ h2
        rw [FreeAlgebra.coeff_lift_ι, Finsupp.single_eq_same, map_one]
      rw [hcA1, hcB1] at hc
      linarith
    have hhom32 : (positiveDepth5Circuit ℚ).polynomial.IsHomogeneous (32 * 2) :=
      (positiveDepth5Circuit ℚ).isHomogeneous_polynomial
    have hout_ne := stepOne_output_ne_zero_of_structured_ne_zero (D₁ := 32) (D₂ := 2) (by omega)
      (by omega) hhom32 hhat_ne
    exact ⟨hpd, had, htot, hne, hhat_ne, hout_ne⟩
  · let Q : Fin 2 → Fin 2 → FreeAlgebra ℚ (Fin 3) := fun i j =>
      if i.1 = 0 then
        if j.1 = 0 then FreeAlgebra.ι ℚ 0 else FreeAlgebra.ι ℚ 1
      else
        if j.1 = 0 then -FreeAlgebra.ι ℚ 1 else FreeAlgebra.ι ℚ 0
    have hord : ∀ i j, IsOrderedPowerSum (Q i j) := by
      intro i j; dsimp [Q]; split_ifs
      · exact isOrderedPowerSum_ι 0
      · exact isOrderedPowerSum_ι 1
      · simpa using (isOrderedPowerSum_ι (R := ℚ) (s := 3) 1).smul (-1 : ℚ)
      · exact isOrderedPowerSum_ι 0
    have hhom : ∀ i j, (Q i j).IsHomogeneous 1 := by
      intro i j; dsimp [Q]; split_ifs
      · exact isHomogeneous_ι 0
      · exact isHomogeneous_ι 1
      · simpa using (isHomogeneous_ι (R := ℚ) (0 + 1 : Fin 3)).smul (-1 : ℚ)
      · exact isHomogeneous_ι 0
    have hne : (∑ i : Fin 2, (List.ofFn fun j => Q i j).prod) ≠ 0 := by
      intro h0
      have hc := congrArg (FreeAlgebra.coeff (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1)) h0
      simp only [Fin.sum_univ_two, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, Q, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.succ_zero_eq_one,
        neg_mul, map_add, map_neg, map_zero] at hc
      have h1 : FreeAlgebra.coeff (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1)
          (FreeAlgebra.ι ℚ (0 : Fin 3) * FreeAlgebra.ι ℚ 1) = 1 := by
        have hlift : FreeAlgebra.ι ℚ (0 : Fin 3) * FreeAlgebra.ι ℚ 1 =
            FreeMonoid.lift (FreeAlgebra.ι ℚ) (FreeMonoid.of 0 * FreeMonoid.of 1) := by
          simp
        rw [hlift, FreeAlgebra.coeff_lift_ι, Finsupp.single_eq_same]
      have h2 : FreeAlgebra.coeff (FreeMonoid.of (0 : Fin 3) * FreeMonoid.of 1)
          (FreeAlgebra.ι ℚ (1 : Fin 3) * FreeAlgebra.ι ℚ 0) = 0 := by
        have hlift : FreeAlgebra.ι ℚ (1 : Fin 3) * FreeAlgebra.ι ℚ 0 =
            FreeMonoid.lift (FreeAlgebra.ι ℚ) (FreeMonoid.of 1 * FreeMonoid.of 0) := by
          simp
        rw [hlift, FreeAlgebra.coeff_lift_ι, Finsupp.single_eq_of_ne]
        intro h; have := congrArg (fun z : FreeMonoid (Fin 3) => z.toList[0]?) h; simp at this
      rw [h1, h2] at hc; norm_num at hc
    have hcom := (com_conversion_sum_prod (K := ℚ) (by omega) (by omega) (fun _ => (1 : ℚ))
      Q hord).mp (by simpa using hne)
    exact ⟨Q, hord, hhom, hne, by simpa using hcom⟩
  · exact prop_modp_automaton (n := 10) (by omega) [true, false, true]
      [true, false, true, false, true] (by decide) (by decide) (by decide)

end Papers.arxiv_2411_06569
