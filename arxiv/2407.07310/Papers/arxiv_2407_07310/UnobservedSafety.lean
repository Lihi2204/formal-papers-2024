module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Optimal Sensor and Actuator Selection for Factored Markov Decision Processes:
   Complexity, Approximability and Algorithms", arXiv:2407.07310 (v3),
   https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2407_07310.UnobservedSlackBounds

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Trajectory Safety for Unobserved Coordinates Under Optimal Policies

Proves `unobserved_safe_always_of_policyReturn_eq`: when an unobserved coordinate `S₁` has strict
gamble risk (`γ * W < δ * R₁`) and a policy attains the safe optimal return
`∑ s₂, b₀₂(s₂) * optValue P₂ rSafe s₂`, the unobserved coordinate stays in `Safe` at every epoch
`t : ℕ` for `arXiv:2407.07310v3`.

## Main declarations

* `Papers.arxiv_2407_07310.unobserved_safe_always_of_policyReturn_eq`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1 and Appendix C.1):
  trajectory invariance $s_t \notin \{C, D\}$ ($t > 0$) on unmeasured coordinates in
  `Lemma \ref{lma1}` (ii) and `Proposition \ref{prop:1}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

private lemma pmf_map_eq_bind_us {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind (fun a ↦ PMF.pure (f a)) := rfl

private lemma tendsto_finset_sum_us {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma nonpos_of_le_sub_mul {a c p : ℝ} (hc : 0 < c) (h : a ≤ a - c * p) : p ≤ 0 := by
  have hmul : c * p ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hmul hc

private lemma eq_of_triple_sum_penalty_nonpos
    {S₂ O A : Type*} [Fintype S₂] [Fintype O] [Fintype A]
    (b₂ : PMF S₂) (Z₂ : S₂ → PMF O)
    (pen : O → A → ℝ) (hpen_nonneg : ∀ o a, 0 ≤ pen o a)
    (hnonpos : (∑ s₂' : S₂, (b₂ s₂').toReal * ∑ o' : O, (Z₂ s₂' o').toReal *
      ∑ a' : A, pen o' a') ≤ 0)
    (s₂ : S₂) (o : O) (a : A)
    (hs₂ : s₂ ∈ b₂.support) (ho : o ∈ (Z₂ s₂).support)
    (hpos_a : 0 < pen o a) : False := by
  have hb₂_pos : 0 < (b₂ s₂).toReal := ENNReal.toReal_pos hs₂ (PMF.apply_ne_top b₂ s₂)
  have hz₂_pos : 0 < (Z₂ s₂ o).toReal := ENNReal.toReal_pos ho (PMF.apply_ne_top (Z₂ s₂) o)
  have hpos_term : 0 < (b₂ s₂).toReal * ((Z₂ s₂ o).toReal * pen o a) :=
    mul_pos hb₂_pos (mul_pos hz₂_pos hpos_a)
  let sumA : O → ℝ := fun o' ↦ ∑ a' : A, pen o' a'
  let sumO : S₂ → ℝ := fun s₂' ↦ ∑ o' : O, (Z₂ s₂' o').toReal * sumA o'
  have hsumA_nonneg : ∀ o' : O, 0 ≤ sumA o' := fun o' ↦
    Finset.sum_nonneg fun a' _ ↦ hpen_nonneg o' a'
  have hsumO_nonneg : ∀ s₂' : S₂, 0 ≤ sumO s₂' := fun s₂' ↦
    Finset.sum_nonneg fun o' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hsumA_nonneg o')
  have ha_le : pen o a ≤ sumA o :=
    Finset.single_le_sum (f := pen o) (fun a' _ ↦ hpen_nonneg o a') (Finset.mem_univ a)
  have ho_le : (Z₂ s₂ o).toReal * pen o a ≤ sumO s₂ := by
    refine le_trans (mul_le_mul_of_nonneg_left ha_le ENNReal.toReal_nonneg) ?_
    exact Finset.single_le_sum (f := fun o' ↦ (Z₂ s₂ o').toReal * sumA o')
      (fun o' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hsumA_nonneg o')) (Finset.mem_univ o)
  have hs₂_le : (b₂ s₂).toReal * ((Z₂ s₂ o).toReal * pen o a) ≤
      ∑ s₂' : S₂, (b₂ s₂').toReal * sumO s₂' := by
    refine le_trans (mul_le_mul_of_nonneg_left ho_le ENNReal.toReal_nonneg) ?_
    exact Finset.single_le_sum (f := fun s₂' ↦ (b₂ s₂').toReal * sumO s₂')
      (fun s₂' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hsumO_nonneg s₂')) (Finset.mem_univ s₂)
  change (∑ s₂' : S₂, (b₂ s₂').toReal * sumO s₂') ≤ 0 at hnonpos
  exact absurd (hpos_term.trans_le (hs₂_le.trans hnonpos)) (lt_irrefl _)

private lemma unobserved_first_step_safe_act
    {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Nonempty A₂] [Finite O]
    (b₀₁ : PMF S₁) (b₂ : PMF S₂)
    (P₁ : S₁ → A₁ → PMF S₁) (P₂ : S₂ → A₂ → PMF S₂)
    (r : S₁ × S₂ → A₁ × A₂ → ℝ) (rSafe : S₂ → A₂ → ℝ)
    (Z₂ : S₂ → PMF O) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (a₀ : A₁) (Safe Good Bad : S₁ → Prop)
    (hrHistSafe : ∀ s₁ s₁' s₂ a₂, Safe s₁ → Safe s₁' →
      r (s₁, s₂) (a₀, a₂) = r (s₁', s₂) (a₀, a₂))
    (hrSafe : ∀ s₁ s₂ a₂, Safe s₁ → r (s₁, s₂) (a₀, a₂) = rSafe s₂ a₂)
    (hGoodClosed : ∀ s₁ a₁ s₁', Good s₁ → s₁' ∈ (P₁ s₁ a₁).support → Good s₁')
    (hBadClosed : ∀ s₁ a₁ s₁', Bad s₁ → s₁' ∈ (P₁ s₁ a₁).support → Bad s₁')
    {R₁ W δ : ℝ} (hR₁ : 0 ≤ R₁) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hstrict : γ * W < δ * R₁)
    (hrGood : ∀ s₁ s₂ a₁ a₂, Good s₁ → r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + (R₁ + W))
    (hrBad : ∀ s₁ s₂ a₁ a₂, Bad s₁ → r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁)
    (hSafe₀ : ∀ s₁, s₁ ∈ b₀₁.support → Safe s₁)
    (hStaySafe : b₀₁.bind (fun s₁ ↦ P₁ s₁ a₀) = b₀₁)
    (hGamble : ∀ a₁ ≠ a₀,
      ∃ goodSet badSet : Finset S₁,
        Disjoint goodSet badSet ∧
        (∀ s₁ ∈ b₀₁.support, s₁ ∈ goodSet ∨ s₁ ∈ badSet) ∧
        (∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal = 1 / 2) ∧
        (∑ s₁ ∈ badSet, (b₀₁ s₁).toReal = 1 / 2) ∧
        (∀ s₁ ∈ goodSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Good s₁') ∧
          ∀ s₂ a₂, r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + R₁) ∧
        (∀ s₁ ∈ badSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Bad s₁') ∧
          ∀ s₂ a₂, r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁))
    (π' : RandHistoryPolicy (A₁ × A₂) O)
    (hopt' : policyReturn (prodPMF b₀₁ b₂)
      (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)) r (fun s ↦ Z₂ s.2) γ π' =
      ∑ s₂ : S₂, (b₂ s₂).toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂)
    (s₂ : S₂) (o : O) (a : A₁ × A₂)
    (hs₂ : s₂ ∈ b₂.support) (ho : o ∈ (Z₂ s₂).support) (ha : a ∈ (π' 0 (initObs o)).support) :
    a.1 = a₀ := by
  classical
  let instFintypeO : Fintype O := Fintype.ofFinite O
  have hslack_bnd := evalPolicyReturn_le_of_unobserved_with_slack b₀₁ b₂ P₁ P₂ r r rSafe Z₂
    hγ₀.le hγ₁ a₀ Safe Good Bad hrHistSafe hrSafe hGoodClosed hBadClosed hR₁ hW hδ hstrict.le
    hrGood hrBad hSafe₀ hStaySafe hGamble π'
  rw [evalPolicyReturn_self, hopt'] at hslack_bnd
  have hcoef : (0 : ℝ) < (1 / 2 : ℝ) * (δ * R₁ - γ * W) :=
    mul_pos (by norm_num) (sub_pos.mpr hstrict)
  have hslack_nonpos := nonpos_of_le_sub_mul hcoef hslack_bnd
  by_contra ha1
  refine eq_of_triple_sum_penalty_nonpos b₂ Z₂
    (fun o' (a' : A₁ × A₂) ↦ if a'.1 = a₀ then 0 else (π' 0 (initObs o') a').toReal)
    (fun o' a' ↦ by
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg)
    hslack_nonpos s₂ o a hs₂ ho ?_
  simp only [ha1, ↓reduceIte]
  exact ENNReal.toReal_pos ha (PMF.apply_ne_top (π' 0 (initObs o)) a)

private lemma unobserved_policyReturn_eq_decomp
    {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Fintype O]
    (b₀₁ : PMF S₁) (b₂ : PMF S₂)
    (P₁ : S₁ → A₁ → PMF S₁) (P₂ : S₂ → A₂ → PMF S₂)
    (r : S₁ × S₂ → A₁ × A₂ → ℝ) (rSafe : S₂ → A₂ → ℝ)
    (Z₂ : S₂ → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (a₀ : A₁) (Safe : S₁ → Prop)
    (hrSafe : ∀ s₁ s₂ a₂, Safe s₁ → r (s₁, s₂) (a₀, a₂) = rSafe s₂ a₂)
    (hSafe₀ : ∀ s₁, s₁ ∈ b₀₁.support → Safe s₁)
    (hStaySafe : b₀₁.bind (fun s₁ ↦ P₁ s₁ a₀) = b₀₁)
    (s₁_rep : S₁) (hs₁_rep : s₁_rep ∈ b₀₁.support)
    (π' : RandHistoryPolicy (A₁ × A₂) O)
    (hact0 : ∀ (s₂ : S₂) (o : O) (a : A₁ × A₂),
      s₂ ∈ b₂.support → o ∈ (Z₂ s₂).support → a ∈ (π' 0 (initObs o)).support → a.1 = a₀) :
    policyReturn (prodPMF b₀₁ b₂)
        (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)) r (fun s ↦ Z₂ s.2) γ π' =
      ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
        ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
          (rSafe s₂ a.2 + γ *
            policyReturn (prodPMF b₀₁ (P₂ s₂ a.2))
              (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)) r (fun s ↦ Z₂ s.2) γ
              (tailPolicy o a (r (s₁_rep, s₂) a) π')) := by
  let P : S₁ × S₂ → A₁ × A₂ → PMF (S₁ × S₂) := fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)
  let Z : S₁ × S₂ → PMF O := fun s ↦ Z₂ s.2
  have htend_l :=
    (truncatedReturn_tendsto_policyReturn (prodPMF b₀₁ b₂) P r Z hγ₀ hγ₁ π').comp
      (tendsto_add_atTop_nat 1)
  dsimp only [Function.comp_def] at htend_l
  have htend_r :
      Tendsto (fun n : ℕ ↦
        ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
          ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
            (rSafe s₂ a.2 + γ *
              truncatedReturn (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z γ
                (tailPolicy o a (r (s₁_rep, s₂) a) π') n))
        atTop
        (𝓝 (∑ s₂ : S₂, (b₂ s₂).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
          ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
            (rSafe s₂ a.2 + γ *
              policyReturn (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z γ
                (tailPolicy o a (r (s₁_rep, s₂) a) π')))) := by
    refine tendsto_finset_sum_us Finset.univ fun s₂ _ ↦ ?_
    refine Tendsto.const_mul _ (tendsto_finset_sum_us Finset.univ fun o _ ↦ ?_)
    refine Tendsto.const_mul _ (tendsto_finset_sum_us Finset.univ fun a _ ↦ ?_)
    refine Tendsto.const_mul _ (Tendsto.const_add _ (Tendsto.const_mul _ ?_))
    exact truncatedReturn_tendsto_policyReturn (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z hγ₀ hγ₁ _
  have hstep_n : ∀ n : ℕ,
      truncatedReturn (prodPMF b₀₁ b₂) P r Z γ π' (n + 1) =
        ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
          ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
            (rSafe s₂ a.2 + γ *
              truncatedReturn (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z γ
                (tailPolicy o a (r (s₁_rep, s₂) a) π') n) := by
    intro n
    rw [truncatedReturn_succ]
    dsimp only [Z]
    rw [prodPMF_sum_toReal b₀₁ b₂ fun s₁ s₂ ↦ ∑ o : O, (Z₂ s₂ o).toReal *
      ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
        (r (s₁, s₂) a + γ * truncatedReturn (P (s₁, s₂) a) P r Z γ
          (tailPolicy o a (r (s₁, s₂) a) π') n)]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    by_cases hs₂ : s₂ ∈ b₂.support
    · refine congrArg ((b₂ s₂).toReal * ·) ?_
      rw [sum_swap_coord_obs_act_dep (fun s₁ ↦ (b₀₁ s₁).toReal) (fun o ↦ (Z₂ s₂ o).toReal)
        (fun o a ↦ (π' 0 (initObs o) a).toReal)
        (fun s₁ o a ↦ r (s₁, s₂) a + γ * truncatedReturn (P (s₁, s₂) a) P r Z γ
          (tailPolicy o a (r (s₁, s₂) a) π') n)]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      by_cases ho : o ∈ (Z₂ s₂).support
      · refine congrArg ((Z₂ s₂ o).toReal * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
        by_cases ha : a ∈ (π' 0 (initObs o)).support
        · refine congrArg ((π' 0 (initObs o) a).toReal * ·) ?_
          have ha1 : a.1 = a₀ := hact0 s₂ o a hs₂ ho ha
          have hpt : ∀ s₁ : S₁,
              (b₀₁ s₁).toReal *
                (r (s₁, s₂) a + γ * truncatedReturn (P (s₁, s₂) a) P r Z γ
                  (tailPolicy o a (r (s₁, s₂) a) π') n) =
              (b₀₁ s₁).toReal *
                (rSafe s₂ a.2 + γ * truncatedReturn (P (s₁, s₂) a) P r Z γ
                  (tailPolicy o a (r (s₁_rep, s₂) a) π') n) := by
            intro s₁
            by_cases hs₁ : s₁ ∈ b₀₁.support
            · have hsafe1 : Safe s₁ := hSafe₀ s₁ hs₁
              have hsafe_rep : Safe s₁_rep := hSafe₀ s₁_rep hs₁_rep
              have ha_eq : a = (a₀, a.2) := Prod.ext ha1 rfl
              rw [ha_eq, hrSafe s₁ s₂ a.2 hsafe1, ← hrSafe s₁_rep s₂ a.2 hsafe_rep]
            · have hb0 : b₀₁ s₁ = 0 := by simpa [PMF.mem_support_iff] using hs₁
              simp [hb0]
          have hbind :
              b₀₁.bind (fun s₁ ↦ P (s₁, s₂) a) = prodPMF b₀₁ (P₂ s₂ a.2) := by
            simp only [P, ha1]
            exact bind_prodPMF_const_right b₀₁ (fun s₁ ↦ P₁ s₁ a₀) (P₂ s₂ a.2) hStaySafe
          rw [Finset.sum_congr rfl fun s₁ _ ↦ hpt s₁]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            PMF.sum_toReal_eq_one, one_mul, mul_left_comm, ← Finset.mul_sum]
          rw [← truncatedReturn_bind, hbind]
        · have hp0 : π' 0 (initObs o) a = 0 := by simpa [PMF.mem_support_iff] using ha
          simp [hp0]
      · have hz0 : Z₂ s₂ o = 0 := by simpa [PMF.mem_support_iff] using ho
        simp [hz0]
    · have hb0 : b₂ s₂ = 0 := by simpa [PMF.mem_support_iff] using hs₂
      simp [hb0]
  simp_rw [hstep_n] at htend_l
  exact tendsto_nhds_unique htend_l htend_r

private lemma unobserved_tail_optimal
    {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Nonempty A₂] [Fintype O]
    (b₀₁ : PMF S₁) (b₂ : PMF S₂)
    (P₁ : S₁ → A₁ → PMF S₁) (P₂ : S₂ → A₂ → PMF S₂)
    (r : S₁ × S₂ → A₁ × A₂ → ℝ) (rSafe : S₂ → A₂ → ℝ)
    (Z₂ : S₂ → PMF O) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (a₀ : A₁) (Safe Good Bad : S₁ → Prop)
    (hrHistSafe : ∀ s₁ s₁' s₂ a₂, Safe s₁ → Safe s₁' →
      r (s₁, s₂) (a₀, a₂) = r (s₁', s₂) (a₀, a₂))
    (hrSafe : ∀ s₁ s₂ a₂, Safe s₁ → r (s₁, s₂) (a₀, a₂) = rSafe s₂ a₂)
    (hGoodClosed : ∀ s₁ a₁ s₁', Good s₁ → s₁' ∈ (P₁ s₁ a₁).support → Good s₁')
    (hBadClosed : ∀ s₁ a₁ s₁', Bad s₁ → s₁' ∈ (P₁ s₁ a₁).support → Bad s₁')
    {R₁ W δ : ℝ} (hR₁ : 0 ≤ R₁) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hbal : γ * W ≤ δ * R₁)
    (hrGood : ∀ s₁ s₂ a₁ a₂, Good s₁ → r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + (R₁ + W))
    (hrBad : ∀ s₁ s₂ a₁ a₂, Bad s₁ → r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁)
    (hSafe₀ : ∀ s₁, s₁ ∈ b₀₁.support → Safe s₁)
    (hStaySafe : b₀₁.bind (fun s₁ ↦ P₁ s₁ a₀) = b₀₁)
    (hGamble : ∀ a₁ ≠ a₀,
      ∃ goodSet badSet : Finset S₁,
        Disjoint goodSet badSet ∧
        (∀ s₁ ∈ b₀₁.support, s₁ ∈ goodSet ∨ s₁ ∈ badSet) ∧
        (∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal = 1 / 2) ∧
        (∑ s₁ ∈ badSet, (b₀₁ s₁).toReal = 1 / 2) ∧
        (∀ s₁ ∈ goodSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Good s₁') ∧
          ∀ s₂ a₂, r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + R₁) ∧
        (∀ s₁ ∈ badSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Bad s₁') ∧
          ∀ s₂ a₂, r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁))
    (s₁_rep : S₁)
    (π' : RandHistoryPolicy (A₁ × A₂) O)
    (hdecomp :
      policyReturn (prodPMF b₀₁ b₂)
          (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)) r (fun s ↦ Z₂ s.2) γ π' =
        ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
          ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
            (rSafe s₂ a.2 + γ *
              policyReturn (prodPMF b₀₁ (P₂ s₂ a.2))
                (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)) r (fun s ↦ Z₂ s.2) γ
                (tailPolicy o a (r (s₁_rep, s₂) a) π')))
    (hopt' : policyReturn (prodPMF b₀₁ b₂)
      (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)) r (fun s ↦ Z₂ s.2) γ π' =
      ∑ s₂ : S₂, (b₂ s₂).toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂)
    (s₂ : S₂) (o : O) (a : A₁ × A₂)
    (hs₂ : s₂ ∈ b₂.support) (ho : o ∈ (Z₂ s₂).support) (ha : a ∈ (π' 0 (initObs o)).support) :
    policyReturn (prodPMF b₀₁ (P₂ s₂ a.2))
        (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)) r (fun s ↦ Z₂ s.2) γ
        (tailPolicy o a (r (s₁_rep, s₂) a) π') =
      ∑ s₂' : S₂, (P₂ s₂ a.2 s₂').toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂' := by
  let P : S₁ × S₂ → A₁ × A₂ → PMF (S₁ × S₂) := fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)
  let Z : S₁ × S₂ → PMF O := fun s ↦ Z₂ s.2
  set tail := tailPolicy o a (r (s₁_rep, s₂) a) π'
  have hupper_tail : ∀ (s₂' : S₂) (o' : O) (a' : A₁ × A₂),
      policyReturn (prodPMF b₀₁ (P₂ s₂' a'.2)) P r Z γ
        (tailPolicy o' a' (r (s₁_rep, s₂') a') π') ≤
      ∑ s₂'' : S₂, (P₂ s₂' a'.2 s₂'').toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂'' := by
    intro s₂' o' a'
    rw [← evalPolicyReturn_self]
    exact evalPolicyReturn_le_of_unobserved b₀₁ (P₂ s₂' a'.2) P₁ P₂ r r rSafe Z₂
      hγ₀.le hγ₁ a₀ Safe Good Bad hrHistSafe hrSafe hGoodClosed hBadClosed hR₁ hW hδ
      hbal hrGood hrBad hSafe₀ hStaySafe hGamble _
  have ha_le : ∀ (s₂' : S₂) (o' : O) (a' : A₁ × A₂),
      rSafe s₂' a'.2 + γ *
        policyReturn (prodPMF b₀₁ (P₂ s₂' a'.2)) P r Z γ
          (tailPolicy o' a' (r (s₁_rep, s₂') a') π') ≤
      optValue P₂ rSafe hγ₀.le hγ₁ s₂' := by
    intro s₂' o' a'
    have h1 := hupper_tail s₂' o' a'
    have hbell : bellmanActionVal P₂ rSafe γ (optValue P₂ rSafe hγ₀.le hγ₁) s₂' a'.2 ≤
        optValue P₂ rSafe hγ₀.le hγ₁ s₂' :=
      (bellmanActionVal_le_optBellmanOp _ _ _ _ _ _).trans_eq (by rw [optBellmanOp_optValue])
    rw [bellmanActionVal_def] at hbell
    nlinarith [hγ₀]
  have ho_le : ∀ (s₂' : S₂) (o' : O),
      (∑ a' : A₁ × A₂, (π' 0 (initObs o') a').toReal *
        (rSafe s₂' a'.2 + γ *
          policyReturn (prodPMF b₀₁ (P₂ s₂' a'.2)) P r Z γ
            (tailPolicy o' a' (r (s₁_rep, s₂') a') π'))) ≤
      optValue P₂ rSafe hγ₀.le hγ₁ s₂' := by
    intro s₂' o'
    calc
      ∑ a' : A₁ × A₂, (π' 0 (initObs o') a').toReal *
          (rSafe s₂' a'.2 + γ *
            policyReturn (prodPMF b₀₁ (P₂ s₂' a'.2)) P r Z γ
              (tailPolicy o' a' (r (s₁_rep, s₂') a') π'))
        ≤ ∑ a' : A₁ × A₂, (π' 0 (initObs o') a').toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂' :=
          Finset.sum_le_sum fun a' _ ↦
            mul_le_mul_of_nonneg_left (ha_le s₂' o' a') ENNReal.toReal_nonneg
      _ = optValue P₂ rSafe hγ₀.le hγ₁ s₂' := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hs₂_le : ∀ s₂' : S₂,
      (∑ o' : O, (Z₂ s₂' o').toReal *
        ∑ a' : A₁ × A₂, (π' 0 (initObs o') a').toReal *
          (rSafe s₂' a'.2 + γ *
            policyReturn (prodPMF b₀₁ (P₂ s₂' a'.2)) P r Z γ
              (tailPolicy o' a' (r (s₁_rep, s₂') a') π'))) ≤
      optValue P₂ rSafe hγ₀.le hγ₁ s₂' := by
    intro s₂'
    calc
      ∑ o' : O, (Z₂ s₂' o').toReal *
          ∑ a' : A₁ × A₂, (π' 0 (initObs o') a').toReal *
            (rSafe s₂' a'.2 + γ *
              policyReturn (prodPMF b₀₁ (P₂ s₂' a'.2)) P r Z γ
                (tailPolicy o' a' (r (s₁_rep, s₂') a') π'))
        ≤ ∑ o' : O, (Z₂ s₂' o').toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂' :=
          Finset.sum_le_sum fun o' _ ↦
            mul_le_mul_of_nonneg_left (ho_le s₂' o') ENNReal.toReal_nonneg
      _ = optValue P₂ rSafe hγ₀.le hγ₁ s₂' := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hterm_eq :
      (b₂ s₂).toReal * ((Z₂ s₂ o).toReal * ((π' 0 (initObs o) a).toReal *
        (rSafe s₂ a.2 + γ * policyReturn (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z γ tail))) =
      (b₂ s₂).toReal * ((Z₂ s₂ o).toReal * ((π' 0 (initObs o) a).toReal *
        optValue P₂ rSafe hγ₀.le hγ₁ s₂)) := by
    by_contra hne
    have hlt :
        (b₂ s₂).toReal * ((Z₂ s₂ o).toReal * ((π' 0 (initObs o) a).toReal *
          (rSafe s₂ a.2 + γ * policyReturn (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z γ tail))) <
        (b₂ s₂).toReal * ((Z₂ s₂ o).toReal * ((π' 0 (initObs o) a).toReal *
          optValue P₂ rSafe hγ₀.le hγ₁ s₂)) :=
      lt_of_le_of_ne (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ha_le s₂ o a) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) hne
    have ho_lt :
        (∑ a' : A₁ × A₂, (π' 0 (initObs o) a').toReal *
          (rSafe s₂ a'.2 + γ * policyReturn (prodPMF b₀₁ (P₂ s₂ a'.2)) P r Z γ
            (tailPolicy o a' (r (s₁_rep, s₂) a') π'))) <
        optValue P₂ rSafe hγ₀.le hγ₁ s₂ := by
      have hsum_lt :
          (∑ a' : A₁ × A₂, (π' 0 (initObs o) a').toReal *
            (rSafe s₂ a'.2 + γ * policyReturn (prodPMF b₀₁ (P₂ s₂ a'.2)) P r Z γ
              (tailPolicy o a' (r (s₁_rep, s₂) a') π'))) <
          ∑ a' : A₁ × A₂, (π' 0 (initObs o) a').toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂ :=
        Finset.sum_lt_sum (fun a' _ ↦
          mul_le_mul_of_nonneg_left (ha_le s₂ o a') ENNReal.toReal_nonneg)
          ⟨a, Finset.mem_univ a, lt_of_mul_lt_mul_left
            (lt_of_mul_lt_mul_left hlt ENNReal.toReal_nonneg) ENNReal.toReal_nonneg⟩
      rwa [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] at hsum_lt
    have hs₂_lt :
        (∑ o' : O, (Z₂ s₂ o').toReal *
          ∑ a' : A₁ × A₂, (π' 0 (initObs o') a').toReal *
            (rSafe s₂ a'.2 + γ * policyReturn (prodPMF b₀₁ (P₂ s₂ a'.2)) P r Z γ
              (tailPolicy o' a' (r (s₁_rep, s₂) a') π'))) <
        optValue P₂ rSafe hγ₀.le hγ₁ s₂ := by
      have hsum_lt :
          (∑ o' : O, (Z₂ s₂ o').toReal *
            ∑ a' : A₁ × A₂, (π' 0 (initObs o') a').toReal *
              (rSafe s₂ a'.2 + γ * policyReturn (prodPMF b₀₁ (P₂ s₂ a'.2)) P r Z γ
                (tailPolicy o' a' (r (s₁_rep, s₂) a') π'))) <
          ∑ o' : O, (Z₂ s₂ o').toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂ :=
        Finset.sum_lt_sum (fun o' _ ↦
          mul_le_mul_of_nonneg_left (ho_le s₂ o') ENNReal.toReal_nonneg)
          ⟨o, Finset.mem_univ o,
            mul_lt_mul_of_pos_left ho_lt (ENNReal.toReal_pos ho (PMF.apply_ne_top _ _))⟩
      rwa [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] at hsum_lt
    have htot_lt :
        policyReturn (prodPMF b₀₁ b₂) P r Z γ π' <
          ∑ s₂' : S₂, (b₂ s₂').toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂' := by
      rw [hdecomp]
      exact Finset.sum_lt_sum (fun s₂' _ ↦
        mul_le_mul_of_nonneg_left (hs₂_le s₂') ENNReal.toReal_nonneg)
        ⟨s₂, Finset.mem_univ s₂,
          mul_lt_mul_of_pos_left hs₂_lt (ENNReal.toReal_pos hs₂ (PMF.apply_ne_top _ _))⟩
    exact absurd (htot_lt.trans_eq' hopt') (lt_irrefl _)
  have hwpos : 0 < ((b₂ s₂).toReal * (Z₂ s₂ o).toReal) * (π' 0 (initObs o) a).toReal :=
    mul_pos (mul_pos (ENNReal.toReal_pos hs₂ (PMF.apply_ne_top _ _))
      (ENNReal.toReal_pos ho (PMF.apply_ne_top _ _)))
      (ENNReal.toReal_pos ha (PMF.apply_ne_top _ _))
  have heq_opt :
      rSafe s₂ a.2 + γ * policyReturn (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z γ tail =
        optValue P₂ rSafe hγ₀.le hγ₁ s₂ :=
    mul_left_cancel₀ hwpos.ne' (by simpa only [mul_assoc] using hterm_eq)
  have hbell : bellmanActionVal P₂ rSafe γ (optValue P₂ rSafe hγ₀.le hγ₁) s₂ a.2 ≤
      optValue P₂ rSafe hγ₀.le hγ₁ s₂ :=
    (bellmanActionVal_le_optBellmanOp _ _ _ _ _ _).trans_eq (by rw [optBellmanOp_optValue])
  rw [bellmanActionVal_def] at hbell
  dsimp only [P, Z, tail] at heq_opt
  have hge_tail :
      ∑ s₂' : S₂, (P₂ s₂ a.2 s₂').toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂' ≤
        policyReturn (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z γ tail := by
    have hmul : γ * ∑ s₂' : S₂, (P₂ s₂ a.2 s₂').toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂' ≤
        γ * policyReturn (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z γ tail := by
      linarith [hbell, heq_opt]
    exact le_of_mul_le_mul_left hmul hγ₀
  exact le_antisymm (hupper_tail s₂ o a) hge_tail

/-- When the gamble risk strictly exceeds the continuation upside (`γ * W < δ * R₁`) and a policy
attains the safe optimal return `∑ s₂, b₀₂(s₂) * optValue P₂ rSafe s₂`, the unobserved coordinate
`S₁` stays in `Safe` at every decision epoch `t : ℕ`. -/
theorem unobserved_safe_always_of_policyReturn_eq
    {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Nonempty A₂] [Finite O]
    (b₀₁ : PMF S₁) (b₀₂ : PMF S₂)
    (P₁ : S₁ → A₁ → PMF S₁) (P₂ : S₂ → A₂ → PMF S₂)
    (r : S₁ × S₂ → A₁ × A₂ → ℝ) (rSafe : S₂ → A₂ → ℝ)
    (Z₂ : S₂ → PMF O) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (a₀ : A₁) (Safe Good Bad : S₁ → Prop)
    (hrSafe : ∀ s₁ s₂ a₂, Safe s₁ → r (s₁, s₂) (a₀, a₂) = rSafe s₂ a₂)
    (hGoodClosed : ∀ s₁ a₁ s₁', Good s₁ → s₁' ∈ (P₁ s₁ a₁).support → Good s₁')
    (hBadClosed : ∀ s₁ a₁ s₁', Bad s₁ → s₁' ∈ (P₁ s₁ a₁).support → Bad s₁')
    {R₁ W δ : ℝ} (hR₁ : 0 ≤ R₁) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hstrict : γ * W < δ * R₁)
    (hrGood : ∀ s₁ s₂ a₁ a₂, Good s₁ → r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + (R₁ + W))
    (hrBad : ∀ s₁ s₂ a₁ a₂, Bad s₁ → r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁)
    (hSafe₀ : ∀ s₁, s₁ ∈ b₀₁.support → Safe s₁)
    (hStaySafe : b₀₁.bind (fun s₁ ↦ P₁ s₁ a₀) = b₀₁)
    (hGamble : ∀ a₁ ≠ a₀,
      ∃ goodSet badSet : Finset S₁,
        Disjoint goodSet badSet ∧
        (∀ s₁ ∈ b₀₁.support, s₁ ∈ goodSet ∨ s₁ ∈ badSet) ∧
        (∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal = 1 / 2) ∧
        (∑ s₁ ∈ badSet, (b₀₁ s₁).toReal = 1 / 2) ∧
        (∀ s₁ ∈ goodSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Good s₁') ∧
          ∀ s₂ a₂, r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + R₁) ∧
        (∀ s₁ ∈ badSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Bad s₁') ∧
          ∀ s₂ a₂, r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁))
    (π : RandHistoryPolicy (A₁ × A₂) O)
    (hopt : policyReturn (prodPMF b₀₁ b₀₂)
      (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)) r (fun s ↦ Z₂ s.2) γ π =
      ∑ s₂ : S₂, (b₀₂ s₂).toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂)
    (t : ℕ) (s : S₁ × S₂)
    (hs : s ∈ (stateDist (prodPMF b₀₁ b₀₂)
      (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)) r (fun s ↦ Z₂ s.2) π t).support) :
    Safe s.1 := by
  let instFintypeO : Fintype O := Fintype.ofFinite O
  let instDecA₁ : DecidableEq A₁ := Classical.decEq A₁
  let P : S₁ × S₂ → A₁ × A₂ → PMF (S₁ × S₂) := fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)
  let Z : S₁ × S₂ → PMF O := fun s ↦ Z₂ s.2
  obtain ⟨s₁_rep, hs₁_rep⟩ : ∃ s₁ : S₁, s₁ ∈ b₀₁.support := b₀₁.support_nonempty
  have hrHistSafe : ∀ s₁ s₁' s₂ a₂, Safe s₁ → Safe s₁' →
      r (s₁, s₂) (a₀, a₂) = r (s₁', s₂) (a₀, a₂) :=
    fun s₁ s₁' s₂ a₂ h₁ h₁' ↦ (hrSafe s₁ s₂ a₂ h₁).trans (hrSafe s₁' s₂ a₂ h₁').symm
  have hgen : ∀ (t : ℕ) (b₂ : PMF S₂) (π' : RandHistoryPolicy (A₁ × A₂) O),
      policyReturn (prodPMF b₀₁ b₂) P r Z γ π' =
        (∑ s₂ : S₂, (b₂ s₂).toReal * optValue P₂ rSafe hγ₀.le hγ₁ s₂) →
      ∀ s : S₁ × S₂, s ∈ (stateDist (prodPMF b₀₁ b₂) P r Z π' t).support → Safe s.1 := by
    intro t
    induction t with
    | zero =>
      intro b₂ π' _ s hs₀
      rw [stateDist_zero, mem_support_prodPMF_iff] at hs₀
      exact hSafe₀ s.1 hs₀.1
    | succ t ih =>
      intro b₂ π' hopt' s hsucc
      have hact0 := unobserved_first_step_safe_act b₀₁ b₂ P₁ P₂ r rSafe Z₂ hγ₀ hγ₁ a₀
        Safe Good Bad hrHistSafe hrSafe hGoodClosed hBadClosed hR₁ hW hδ hstrict hrGood hrBad
        hSafe₀ hStaySafe hGamble π' hopt'
      have hdecomp := unobserved_policyReturn_eq_decomp b₀₁ b₂ P₁ P₂ r rSafe Z₂ hγ₀.le hγ₁ a₀
        Safe hrSafe hSafe₀ hStaySafe s₁_rep hs₁_rep π' hact0
      have htail_opt := unobserved_tail_optimal b₀₁ b₂ P₁ P₂ r rSafe Z₂ hγ₀ hγ₁ a₀
        Safe Good Bad hrHistSafe hrSafe hGoodClosed hBadClosed hR₁ hW hδ hstrict.le
        hrGood hrBad hSafe₀ hStaySafe hGamble s₁_rep π' hdecomp hopt'
      have hstateDist_succ : ∀ (b : PMF (S₁ × S₂)) (π'' : RandHistoryPolicy (A₁ × A₂) O) (k : ℕ),
          stateDist b P r Z π'' (k + 1) =
            b.bind fun s₀ ↦ (Z s₀).bind fun o ↦ (π'' 0 (initObs o)).bind fun a ↦
              stateDist (P s₀ a) P r Z (tailPolicy o a (r s₀ a) π'') k := fun b π'' k ↦ by
        rw [stateDist_def, stateActionPMF_succ]
        simp only [pmf_map_eq_bind_us, PMF.bind_bind, stateDist_def]
      rw [hstateDist_succ, PMF.mem_support_bind_iff] at hsucc
      rcases hsucc with ⟨⟨s₁, s₂⟩, hs₀, ho⟩
      rw [PMF.mem_support_bind_iff] at ho
      rcases ho with ⟨o, ho_supp, ha⟩
      rw [PMF.mem_support_bind_iff] at ha
      rcases ha with ⟨a, ha_supp, hs_sub⟩
      rw [mem_support_prodPMF_iff] at hs₀
      obtain ⟨hs₁_supp, hs₂_supp⟩ := hs₀
      have ha1_eq : a.1 = a₀ := hact0 s₂ o a hs₂_supp ho_supp ha_supp
      have hr_eq : r (s₁, s₂) a = r (s₁_rep, s₂) a := by
        have ha_eq : a = (a₀, a.2) := Prod.ext ha1_eq rfl
        rw [ha_eq]
        exact hrHistSafe s₁ s₁_rep s₂ a.2 (hSafe₀ s₁ hs₁_supp) (hSafe₀ s₁_rep hs₁_rep)
      have hP_eq : P (s₁, s₂) a = prodPMF (P₁ s₁ a₀) (P₂ s₂ a.2) := by
        simp only [P, ha1_eq]
      rw [hr_eq, hP_eq] at hs_sub
      have hbind_dist :
          stateDist (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z
              (tailPolicy o a (r (s₁_rep, s₂) a) π') t =
            b₀₁.bind fun u ↦ stateDist (prodPMF (P₁ u a₀) (P₂ s₂ a.2)) P r Z
              (tailPolicy o a (r (s₁_rep, s₂) a) π') t := by
        rw [← stateDist_bind]
        refine congrArg (fun b ↦ stateDist b P r Z _ t) ?_
        exact (bind_prodPMF_const_right b₀₁ (fun u ↦ P₁ u a₀) (P₂ s₂ a.2) hStaySafe).symm
      have hnext_supp : s ∈ (stateDist (prodPMF b₀₁ (P₂ s₂ a.2)) P r Z
          (tailPolicy o a (r (s₁_rep, s₂) a) π') t).support := by
        rw [hbind_dist, PMF.mem_support_bind_iff]
        exact ⟨s₁, hs₁_supp, hs_sub⟩
      exact ih (P₂ s₂ a.2) (tailPolicy o a (r (s₁_rep, s₂) a) π')
        (htail_opt s₂ o a hs₂_supp ho_supp ha_supp) s hnext_supp
  exact hgen t b₀₂ π hopt s hs

end Papers.arxiv_2407_07310
