module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, "Optimal Sensor and Actuator Selection for
   Factored Markov Decision Processes: Complexity, Approximability and Algorithms", arXiv:2407.07310
   (v3), https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2407_07310.BellmanDecoder
public import Papers.arxiv_2407_07310.SeparatedEvaluation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Unobserved-Coordinate De-Gambling Bounds for Product and Factored MDPs

Eliminates single unobserved gambling coordinates in product MDPs whose observation kernel
depends only on observed coordinates (`Z (s₁, s₂) = Z₂ s₂`) for `arXiv:2407.07310v3`:

1. `evalPolicyReturn_le_of_unobserved_with_slack`: quantifies the exact initial-step gamble penalty
   `(1 / 2) * (δ * R₁ - γ * W)` when `γ * W ≤ δ * R₁`.
2. `evalPolicyReturn_le_of_unobserved` and `optPolicyReturn_le_of_unobserved`: eliminates an
   unobserved gambling coordinate against `optValue P₂ rSafe`.

## Main declarations

* `Papers.arxiv_2407_07310.evalPolicyReturn_le_of_unobserved_with_slack`
* `Papers.arxiv_2407_07310.evalPolicyReturn_le_of_unobserved`
* `Papers.arxiv_2407_07310.optPolicyReturn_le_of_unobserved`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1, Appendix B.2,
  and Appendix C.1):
  elimination of unmeasured and unactuated coordinates in `Lemma \ref{lma1}`, `Example 3`, and
  `Proposition \ref{prop:1}`.

## Formalization notes

None (explicitly includes the `γ * W ≤ δ * R₁` gamble balance hypothesis).
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory

private lemma tendsto_finset_sum_ub {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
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

private lemma unobserved_aggregate_bound {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [Fintype O]
    (b₀₁ : PMF S₁) (b₂ : PMF S₂) (Z₂ : S₂ → PMF O) (a₀ : A₁) (V : S₂ → ℝ) (pen : ℝ)
    (f : S₁ → S₂ → A₁ × A₂ → ℝ)
    (hsafe : ∀ s₂ : S₂, ∀ a : A₁ × A₂, a.1 = a₀ →
      (∑ s₁ : S₁, (b₀₁ s₁).toReal * f s₁ s₂ a) ≤ V s₂)
    (hgam : ∀ s₂ : S₂, ∀ a : A₁ × A₂, a.1 ≠ a₀ →
      (∑ s₁ : S₁, (b₀₁ s₁).toReal * f s₁ s₂ a) ≤ V s₂ - pen)
    (π' : RandHistoryPolicy (A₁ × A₂) O) :
    (∑ s₂ : S₂, (b₂ s₂).toReal * ∑ s₁ : S₁, (b₀₁ s₁).toReal *
        ∑ o : O, (Z₂ s₂ o).toReal *
          ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal * f s₁ s₂ a) ≤
      (∑ s₂ : S₂, (b₂ s₂).toReal * V s₂) -
        pen * (∑ s₂ : S₂, (b₂ s₂).toReal *
          ∑ o : O, (Z₂ s₂ o).toReal *
            ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) := by
  classical
  have hs₂ : ∀ s₂ : S₂,
      (∑ s₁ : S₁, (b₀₁ s₁).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
        ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal * f s₁ s₂ a) ≤
      V s₂ - pen * ∑ o : O, (Z₂ s₂ o).toReal *
        ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal := by
    intro s₂
    rw [sum_swap_coord_obs_act (fun s₁ ↦ (b₀₁ s₁).toReal) (fun o ↦ (Z₂ s₂ o).toReal)
      (fun o a ↦ (π' 0 (initObs o) a).toReal) (fun s₁ a ↦ f s₁ s₂ a)]
    have ho : ∀ o : O,
        (∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal * ∑ s₁ : S₁, (b₀₁ s₁).toReal * f s₁ s₂ a) ≤
        V s₂ - pen * ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal := by
      intro o
      have ha : ∀ a : A₁ × A₂,
          (π' 0 (initObs o) a).toReal * (∑ s₁ : S₁, (b₀₁ s₁).toReal * f s₁ s₂ a) ≤
          (π' 0 (initObs o) a).toReal * V s₂ -
            pen * (if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) := by
        intro a
        by_cases ha1 : a.1 = a₀
        · simp only [ha1, ↓reduceIte, mul_zero, sub_zero]
          exact mul_le_mul_of_nonneg_left (hsafe s₂ a ha1) ENNReal.toReal_nonneg
        · simp only [ha1, ↓reduceIte]
          exact (mul_le_mul_of_nonneg_left (hgam s₂ a ha1)
            (ENNReal.toReal_nonneg : 0 ≤ (π' 0 (initObs o) a).toReal)).trans_eq (by ring)
      calc
        ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal * ∑ s₁ : S₁, (b₀₁ s₁).toReal * f s₁ s₂ a
          ≤ ∑ a : A₁ × A₂, ((π' 0 (initObs o) a).toReal * V s₂ -
              pen * (if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal)) :=
            Finset.sum_le_sum fun a _ ↦ ha a
        _ = V s₂ - pen * ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
              ← Finset.mul_sum]
    calc
      ∑ o : O, (Z₂ s₂ o).toReal * ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
          ∑ s₁ : S₁, (b₀₁ s₁).toReal * f s₁ s₂ a
        ≤ ∑ o : O, (Z₂ s₂ o).toReal * (V s₂ - pen *
            ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) :=
          Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (ho o) ENNReal.toReal_nonneg
      _ = V s₂ - pen * ∑ o : O, (Z₂ s₂ o).toReal *
            ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
            one_mul]
          refine congrArg (V s₂ - ·) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          ring
  calc
    ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ s₁ : S₁, (b₀₁ s₁).toReal *
        ∑ o : O, (Z₂ s₂ o).toReal * ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal * f s₁ s₂ a
      ≤ ∑ s₂ : S₂, (b₂ s₂).toReal * (V s₂ - pen *
          ∑ o : O, (Z₂ s₂ o).toReal *
            ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) :=
        Finset.sum_le_sum fun s₂ _ ↦ mul_le_mul_of_nonneg_left (hs₂ s₂) ENNReal.toReal_nonneg
    _ = (∑ s₂ : S₂, (b₂ s₂).toReal * V s₂) -
          pen * (∑ s₂ : S₂, (b₂ s₂).toReal *
            ∑ o : O, (Z₂ s₂ o).toReal *
              ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        refine congrArg _ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        ring

private lemma regimeTruncatedReturn_le
    {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Nonempty A₂] [Finite O]
    (P₁ : S₁ → A₁ → PMF S₁) (P₂ : S₂ → A₂ → PMF S₂)
    (rHist rEval : S₁ × S₂ → A₁ × A₂ → ℝ) (rSafe : S₂ → A₂ → ℝ)
    (Z₂ : S₂ → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (Regime : S₁ → Prop) (c : ℝ)
    (hClosed : ∀ s₁ a₁ s₁', Regime s₁ → s₁' ∈ (P₁ s₁ a₁).support → Regime s₁')
    (hrBound : ∀ s₁ s₂ a₁ a₂, Regime s₁ → rEval (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + c) :
    ∀ (n : ℕ) (b₁ : PMF S₁) (b₂ : PMF S₂) (π' : RandHistoryPolicy (A₁ × A₂) O),
      (∀ s₁ ∈ b₁.support, Regime s₁) →
      evalTruncatedReturn (prodPMF b₁ b₂) (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2))
        rHist rEval (fun s ↦ Z₂ s.2) γ π' n ≤
        (∑ s₂ : S₂, (b₂ s₂).toReal *
          ((optBellmanOp P₂ rSafe γ (v := ·))^[n] 0 s₂)) +
          ∑ k ∈ Finset.range n, γ ^ k * c := by
  classical
  let instFintypeO : Fintype O := Fintype.ofFinite O
  intro n
  let P : S₁ × S₂ → A₁ × A₂ → PMF (S₁ × S₂) := fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)
  let Z : S₁ × S₂ → PMF O := fun s ↦ Z₂ s.2
  let V₂ : ℕ → S₂ → ℝ := fun k s₂ ↦ (optBellmanOp P₂ rSafe γ)^[k] 0 s₂
  induction n with
  | zero =>
    intro b₁ b₂ π' _
    simp
  | succ n ih =>
    intro b₁ b₂ π' hb₁
    rw [evalTruncatedReturn_succ]
    rw [prodPMF_sum_toReal b₁ b₂ fun s₁ s₂ ↦ ∑ o : O, (Z₂ s₂ o).toReal *
      ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
        (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
          (tailPolicy o a (rHist (s₁, s₂) a) π') n)]
    have hterm : ∀ (s₂ : S₂) (s₁ : S₁),
        (b₁ s₁).toReal * (∑ o : O, (Z₂ s₂ o).toReal *
          ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
            (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
              (tailPolicy o a (rHist (s₁, s₂) a) π') n)) ≤
        (b₁ s₁).toReal * (V₂ (n + 1) s₂ + ∑ k ∈ Finset.range (n + 1), γ ^ k * c) := by
      intro s₂ s₁
      by_cases hs₁ : s₁ ∈ b₁.support
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hrs₁ : Regime s₁ := hb₁ s₁ hs₁
        have ho : ∀ o : O,
            (∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
              (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                (tailPolicy o a (rHist (s₁, s₂) a) π') n)) ≤
            V₂ (n + 1) s₂ + ∑ k ∈ Finset.range (n + 1), γ ^ k * c := by
          intro o
          have ha : ∀ a : A₁ × A₂,
              rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                (tailPolicy o a (rHist (s₁, s₂) a) π') n ≤
              V₂ (n + 1) s₂ + ∑ k ∈ Finset.range (n + 1), γ ^ k * c := by
            intro a
            have hrec := ih (P₁ s₁ a.1) (P₂ s₂ a.2)
              (tailPolicy o a (rHist (s₁, s₂) a) π')
              (fun s₁' hs₁' ↦ hClosed s₁ a.1 s₁' hrs₁ hs₁')
            have hr1 : rEval (s₁, s₂) a ≤ rSafe s₂ a.2 + c :=
              hrBound s₁ s₂ a.1 a.2 hrs₁
            have hbell : bellmanActionVal P₂ rSafe γ (V₂ n) s₂ a.2 ≤ V₂ (n + 1) s₂ := by
              change bellmanActionVal P₂ rSafe γ ((optBellmanOp P₂ rSafe γ)^[n] 0) s₂ a.2 ≤
                (optBellmanOp P₂ rSafe γ)^[n + 1] 0 s₂
              rw [Function.iterate_succ_apply']
              exact bellmanActionVal_le_optBellmanOp P₂ rSafe γ _ s₂ a.2
            have hsum_rng : c + γ * ∑ k ∈ Finset.range n, γ ^ k * c =
                ∑ k ∈ Finset.range (n + 1), γ ^ k * c := by
              rw [Finset.sum_range_succ', pow_zero, one_mul, Finset.mul_sum, add_comm]
              refine congrArg (· + c) (Finset.sum_congr rfl fun k _ ↦ ?_)
              rw [pow_succ']
              ring
            calc
              rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') n
                ≤ (rSafe s₂ a.2 + c) +
                    γ * ((∑ s₂' : S₂, (P₂ s₂ a.2 s₂').toReal * V₂ n s₂') +
                      ∑ k ∈ Finset.range n, γ ^ k * c) := by
                    gcongr
              _ = bellmanActionVal P₂ rSafe γ (V₂ n) s₂ a.2 +
                    (c + γ * ∑ k ∈ Finset.range n, γ ^ k * c) := by
                    rw [bellmanActionVal_def]
                    ring
              _ ≤ V₂ (n + 1) s₂ + ∑ k ∈ Finset.range (n + 1), γ ^ k * c := by
                    rw [hsum_rng]
                    gcongr
          calc
            ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
                (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') n)
              ≤ ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
                  (V₂ (n + 1) s₂ + ∑ k ∈ Finset.range (n + 1), γ ^ k * c) :=
                Finset.sum_le_sum fun a _ ↦
                  mul_le_mul_of_nonneg_left (ha a) ENNReal.toReal_nonneg
            _ = V₂ (n + 1) s₂ + ∑ k ∈ Finset.range (n + 1), γ ^ k * c := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        calc
          ∑ o : O, (Z₂ s₂ o).toReal * ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
              (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                (tailPolicy o a (rHist (s₁, s₂) a) π') n)
            ≤ ∑ o : O, (Z₂ s₂ o).toReal *
                (V₂ (n + 1) s₂ + ∑ k ∈ Finset.range (n + 1), γ ^ k * c) :=
              Finset.sum_le_sum fun o _ ↦
                mul_le_mul_of_nonneg_left (ho o) ENNReal.toReal_nonneg
          _ = V₂ (n + 1) s₂ + ∑ k ∈ Finset.range (n + 1), γ ^ k * c := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      · have hb0 : b₁ s₁ = 0 := Classical.not_not.mp ((PMF.mem_support_iff b₁ s₁).not.mp hs₁)
        simp [hb0]
    calc
      ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ s₁ : S₁, (b₁ s₁).toReal *
          ∑ o : O, (Z₂ s₂ o).toReal * ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
            (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
              (tailPolicy o a (rHist (s₁, s₂) a) π') n)
        ≤ ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ s₁ : S₁, (b₁ s₁).toReal *
            (V₂ (n + 1) s₂ + ∑ k ∈ Finset.range (n + 1), γ ^ k * c) :=
          Finset.sum_le_sum fun s₂ _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s₁ _ ↦ hterm s₂ s₁)
              ENNReal.toReal_nonneg
      _ = (∑ s₂ : S₂, (b₂ s₂).toReal * V₂ (n + 1) s₂) +
            ∑ k ∈ Finset.range (n + 1), γ ^ k * c := by
          simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, mul_add,
            Finset.sum_add_distrib]
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma partition_support_sum {S₁ : Type*} [Fintype S₁]
    (b₀₁ : PMF S₁) (f : S₁ → ℝ) (goodSet badSet : Finset S₁)
    (hdisj : Disjoint goodSet badSet) (hcov : ∀ s₁ ∈ b₀₁.support, s₁ ∈ goodSet ∨ s₁ ∈ badSet) :
    (∑ s₁ : S₁, (b₀₁ s₁).toReal * f s₁) =
      (∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal * f s₁) +
      (∑ s₁ ∈ badSet, (b₀₁ s₁).toReal * f s₁) := by
  classical
  rw [← Finset.sum_union hdisj]
  refine (Finset.sum_subset (Finset.subset_univ _) fun s₁ _ hnot ↦ ?_).symm
  have hb0 : b₀₁ s₁ = 0 := by
    by_contra hne
    exact hnot (Finset.mem_union.mpr (hcov s₁ ((PMF.mem_support_iff _ _).mpr hne)))
  simp [hb0]

private lemma geom_gamble_diff_nonneg {γ R₁ W δ : ℝ}
    (hγ₀ : 0 ≤ γ) (hR₁ : 0 ≤ R₁) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hbal : γ * W ≤ δ * R₁) (m : ℕ) :
    0 ≤ W + ∑ k ∈ Finset.range m, γ ^ k * (δ * R₁ - W) := by
  cases m with
  | zero => simpa using hW
  | succ m =>
    have hid : ∀ j : ℕ, W + ∑ k ∈ Finset.range (j + 1), γ ^ k * (δ * R₁ - W) =
        (∑ k ∈ Finset.range j, γ ^ k * (δ * R₁ - γ * W)) + γ ^ j * (δ * R₁) := fun j ↦ by
      induction j with
      | zero => simp
      | succ k ihk =>
        calc
          W + ∑ x ∈ Finset.range (k + 2), γ ^ x * (δ * R₁ - W)
            = (W + ∑ x ∈ Finset.range (k + 1), γ ^ x * (δ * R₁ - W)) +
                γ ^ (k + 1) * (δ * R₁ - W) := by
              rw [Finset.sum_range_succ, add_assoc]
          _ = ((∑ x ∈ Finset.range k, γ ^ x * (δ * R₁ - γ * W)) + γ ^ k * (δ * R₁)) +
                γ ^ (k + 1) * (δ * R₁ - W) := by
              rw [ihk]
          _ = ((∑ x ∈ Finset.range k, γ ^ x * (δ * R₁ - γ * W)) +
                γ ^ k * (δ * R₁ - γ * W)) + γ ^ (k + 1) * (δ * R₁) := by
              rw [pow_succ']
              ring
          _ = (∑ x ∈ Finset.range (k + 1), γ ^ x * (δ * R₁ - γ * W)) +
                γ ^ (k + 1) * (δ * R₁) := by
              rw [← Finset.sum_range_succ]
    rw [hid m]
    refine add_nonneg ?_ (mul_nonneg (pow_nonneg hγ₀ m) (mul_nonneg hδ hR₁))
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hγ₀ k) (sub_nonneg.mpr hbal)

/-- Single-coordinate de-gambling theorem with separated history/evaluation rewards and explicit
initial-step gamble slack: when coordinate `S₁` is unobserved (`Z (s₁, s₂) = Z₂ s₂`) and starts
from a symmetric unrevealed distribution `b₀₁` with safe action `a₀` and absorbing good/bad regimes
`(Good, Bad)` satisfying `0 ≤ W` and `γ * W ≤ δ * R₁`, any non-safe action on `S₁` incurs at least
`(1 / 2) * (δ * R₁ - γ * W)` expected return loss. -/
theorem evalPolicyReturn_le_of_unobserved_with_slack
    {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [Nonempty A₂] [Fintype O]
    (b₀₁ : PMF S₁) (b₀₂ : PMF S₂)
    (P₁ : S₁ → A₁ → PMF S₁) (P₂ : S₂ → A₂ → PMF S₂)
    (rHist rEval : S₁ × S₂ → A₁ × A₂ → ℝ) (rSafe : S₂ → A₂ → ℝ)
    (Z₂ : S₂ → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (a₀ : A₁) (Safe Good Bad : S₁ → Prop)
    (hrHistSafe : ∀ s₁ s₁' s₂ a₂, Safe s₁ → Safe s₁' →
      rHist (s₁, s₂) (a₀, a₂) = rHist (s₁', s₂) (a₀, a₂))
    (hrSafe : ∀ s₁ s₂ a₂, Safe s₁ → rEval (s₁, s₂) (a₀, a₂) = rSafe s₂ a₂)
    (hGoodClosed : ∀ s₁ a₁ s₁', Good s₁ → s₁' ∈ (P₁ s₁ a₁).support → Good s₁')
    (hBadClosed : ∀ s₁ a₁ s₁', Bad s₁ → s₁' ∈ (P₁ s₁ a₁).support → Bad s₁')
    {R₁ W δ : ℝ} (hR₁ : 0 ≤ R₁) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hbal : γ * W ≤ δ * R₁)
    (hrGood : ∀ s₁ s₂ a₁ a₂, Good s₁ → rEval (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + (R₁ + W))
    (hrBad : ∀ s₁ s₂ a₁ a₂, Bad s₁ → rEval (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁)
    (hSafe₀ : ∀ s₁, s₁ ∈ b₀₁.support → Safe s₁)
    (hStaySafe : b₀₁.bind (fun s₁ ↦ P₁ s₁ a₀) = b₀₁)
    (hGamble : ∀ a₁ ≠ a₀,
      ∃ goodSet badSet : Finset S₁,
        Disjoint goodSet badSet ∧
        (∀ s₁ ∈ b₀₁.support, s₁ ∈ goodSet ∨ s₁ ∈ badSet) ∧
        (∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal = 1 / 2) ∧
        (∑ s₁ ∈ badSet, (b₀₁ s₁).toReal = 1 / 2) ∧
        (∀ s₁ ∈ goodSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Good s₁') ∧
          ∀ s₂ a₂, rEval (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + R₁) ∧
        (∀ s₁ ∈ badSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Bad s₁') ∧
          ∀ s₂ a₂, rEval (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁))
    (π : RandHistoryPolicy (A₁ × A₂) O) :
    evalPolicyReturn (prodPMF b₀₁ b₀₂)
      (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2))
      rHist rEval (fun s ↦ Z₂ s.2) γ π ≤
      (∑ s₂ : S₂, (b₀₂ s₂).toReal * optValue P₂ rSafe hγ₀ hγ₁ s₂) -
        (1 / 2 : ℝ) * (δ * R₁ - γ * W) *
          (∑ s₂ : S₂, (b₀₂ s₂).toReal *
            ∑ o : O, (Z₂ s₂ o).toReal *
              ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π 0 (initObs o) a).toReal) := by
  classical
  let P : S₁ × S₂ → A₁ × A₂ → PMF (S₁ × S₂) := fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2)
  let Z : S₁ × S₂ → PMF O := fun s ↦ Z₂ s.2
  let V₂ : ℕ → S₂ → ℝ := fun n s₂ ↦ (optBellmanOp P₂ rSafe γ)^[n] 0 s₂
  set pen : ℝ := (1 / 2 : ℝ) * (δ * R₁ - γ * W)
  have hslack_nonneg : ∀ (b₂ : PMF S₂) (π' : RandHistoryPolicy (A₁ × A₂) O),
      0 ≤ pen *
        (∑ s₂ : S₂, (b₂ s₂).toReal *
          ∑ o : O, (Z₂ s₂ o).toReal *
            ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) := by
    intro b₂ π'
    refine mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hbal)) ?_
    refine Finset.sum_nonneg fun s₂ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    refine Finset.sum_nonneg fun o _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    refine Finset.sum_nonneg fun a _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  obtain ⟨s₁_rep, hs₁_rep⟩ : ∃ s₁ : S₁, s₁ ∈ b₀₁.support := b₀₁.support_nonempty
  have hmain : ∀ (m : ℕ) (b₂ : PMF S₂) (π' : RandHistoryPolicy (A₁ × A₂) O),
      evalTruncatedReturn (prodPMF b₀₁ b₂) P rHist rEval Z γ π' (m + 1) ≤
        (∑ s₂ : S₂, (b₂ s₂).toReal * V₂ (m + 1) s₂) -
          pen *
            (∑ s₂ : S₂, (b₂ s₂).toReal *
              ∑ o : O, (Z₂ s₂ o).toReal *
                ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) := by
    intro m
    induction m with
    | zero =>
      intro b₂ π'
      rw [evalTruncatedReturn_succ]
      simp only [evalTruncatedReturn_zero, mul_zero, add_zero]
      rw [prodPMF_sum_toReal b₀₁ b₂ fun s₁ s₂ ↦ ∑ o : O, (Z₂ s₂ o).toReal *
        ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal * rEval (s₁, s₂) a]
      refine unobserved_aggregate_bound b₀₁ b₂ Z₂ a₀ (V₂ 1) pen (fun s₁ s₂ a ↦ rEval (s₁, s₂) a)
        ?_ ?_ π'
      · intro s₂ a ha1
        have hs1 : (∑ s₁ : S₁, (b₀₁ s₁).toReal * rEval (s₁, s₂) a) = rSafe s₂ a.2 := by
          have hpt : ∀ s₁ : S₁,
              (b₀₁ s₁).toReal * rEval (s₁, s₂) a = (b₀₁ s₁).toReal * rSafe s₂ a.2 := by
            intro s₁
            by_cases hmem : s₁ ∈ b₀₁.support
            · rw [show a = (a₀, a.2) from Prod.ext ha1 rfl, hrSafe s₁ s₂ a.2 (hSafe₀ s₁ hmem)]
            · have hb0 : b₀₁ s₁ = 0 :=
                Classical.not_not.mp ((PMF.mem_support_iff b₀₁ s₁).not.mp hmem)
              simp [hb0]
          rw [Finset.sum_congr rfl fun s₁ _ ↦ hpt s₁, ← Finset.sum_mul,
            PMF.sum_toReal_eq_one, one_mul]
        rw [hs1]
        have hb0 : bellmanActionVal P₂ rSafe γ 0 s₂ a.2 = rSafe s₂ a.2 := by
          simp [bellmanActionVal_def]
        rw [← hb0]
        exact bellmanActionVal_le_optBellmanOp P₂ rSafe γ 0 s₂ a.2
      · intro s₂ a ha1
        obtain ⟨goodSet, badSet, hdisj, hcov, hgood_sum, hbad_sum, hgood_p, hbad_p⟩ :=
          hGamble a.1 ha1
        have hv : rSafe s₂ a.2 ≤ V₂ 1 s₂ := by
          have hb0 : bellmanActionVal P₂ rSafe γ 0 s₂ a.2 = rSafe s₂ a.2 := by
            simp [bellmanActionVal_def]
          rw [← hb0]
          exact bellmanActionVal_le_optBellmanOp P₂ rSafe γ 0 s₂ a.2
        have hgood_s : (∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal * rEval (s₁, s₂) a) ≤
            (1 / 2 : ℝ) * (V₂ 1 s₂ + R₁) := by
          calc
            ∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal * rEval (s₁, s₂) a
              ≤ ∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal * (rSafe s₂ a.2 + R₁) :=
                Finset.sum_le_sum fun s₁ hs₁ ↦ mul_le_mul_of_nonneg_left
                  ((hgood_p s₁ hs₁).2 s₂ a.2) ENNReal.toReal_nonneg
            _ = (1 / 2 : ℝ) * (rSafe s₂ a.2 + R₁) := by rw [← Finset.sum_mul, hgood_sum]
            _ ≤ (1 / 2 : ℝ) * (V₂ 1 s₂ + R₁) := by gcongr
        have hbad_s : (∑ s₁ ∈ badSet, (b₀₁ s₁).toReal * rEval (s₁, s₂) a) ≤
            (1 / 2 : ℝ) * (V₂ 1 s₂ - (1 + δ) * R₁) := by
          calc
            ∑ s₁ ∈ badSet, (b₀₁ s₁).toReal * rEval (s₁, s₂) a
              ≤ ∑ s₁ ∈ badSet, (b₀₁ s₁).toReal * (rSafe s₂ a.2 - (1 + δ) * R₁) :=
                Finset.sum_le_sum fun s₁ hs₁ ↦ mul_le_mul_of_nonneg_left
                  ((hbad_p s₁ hs₁).2 s₂ a.2) ENNReal.toReal_nonneg
            _ = (1 / 2 : ℝ) * (rSafe s₂ a.2 - (1 + δ) * R₁) := by
                rw [← Finset.sum_mul, hbad_sum]
            _ ≤ (1 / 2 : ℝ) * (V₂ 1 s₂ - (1 + δ) * R₁) := by gcongr
        rw [partition_support_sum b₀₁ (fun s₁ ↦ rEval (s₁, s₂) a) goodSet badSet hdisj hcov]
        have hγW : 0 ≤ γ * W := mul_nonneg hγ₀ hW
        dsimp only [pen]
        linarith
    | succ m ih =>
      intro b₂ π'
      rw [evalTruncatedReturn_succ]
      rw [prodPMF_sum_toReal b₀₁ b₂ fun s₁ s₂ ↦ ∑ o : O, (Z₂ s₂ o).toReal *
        ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
          (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
            (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))]
      have hho : ∀ (s₂ : S₂) (o : O),
          (∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
            ∑ s₁ : S₁, (b₀₁ s₁).toReal *
              (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))) ≤
          V₂ (m + 2) s₂ -
            pen * ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal := by
        intro s₂ o
        have ha : ∀ a : A₁ × A₂,
            (π' 0 (initObs o) a).toReal *
              (∑ s₁ : S₁, (b₀₁ s₁).toReal *
                (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))) ≤
            (π' 0 (initObs o) a).toReal * V₂ (m + 2) s₂ -
              pen * (if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) := by
          intro a
          have hbell : bellmanActionVal P₂ rSafe γ (V₂ (m + 1)) s₂ a.2 ≤ V₂ (m + 2) s₂ := by
            have h2 : V₂ (m + 2) s₂ = optBellmanOp P₂ rSafe γ (V₂ (m + 1)) s₂ :=
              Function.iterate_succ_apply' (optBellmanOp P₂ rSafe γ) (m + 1) 0 ▸ rfl
            rw [h2]
            exact bellmanActionVal_le_optBellmanOp P₂ rSafe γ (V₂ (m + 1)) s₂ a.2
          by_cases ha1 : a.1 = a₀
          · simp only [ha1, ↓reduceIte, mul_zero, sub_zero]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rcases a with ⟨a1, a2⟩
            dsimp only at ha1 ⊢
            subst a1
            let tail₀ := tailPolicy o (a₀, a2) (rHist (s₁_rep, s₂) (a₀, a2)) π'
            have hs1_eq : ∀ s₁ : S₁,
                (b₀₁ s₁).toReal *
                  (rEval (s₁, s₂) (a₀, a2) +
                    γ * evalTruncatedReturn (P (s₁, s₂) (a₀, a2)) P rHist rEval Z γ
                      (tailPolicy o (a₀, a2) (rHist (s₁, s₂) (a₀, a2)) π') (m + 1)) =
                (b₀₁ s₁).toReal *
                  (rSafe s₂ a2 +
                    γ * evalTruncatedReturn (P (s₁, s₂) (a₀, a2)) P rHist rEval Z γ
                      tail₀ (m + 1)) := by
              intro s₁
              by_cases hmem : s₁ ∈ b₀₁.support
              · dsimp only [tail₀]
                rw [hrSafe s₁ s₂ a2 (hSafe₀ s₁ hmem),
                  hrHistSafe s₁ s₁_rep s₂ a2 (hSafe₀ s₁ hmem) (hSafe₀ s₁_rep hs₁_rep)]
              · have hb0 : b₀₁ s₁ = 0 :=
                  Classical.not_not.mp ((PMF.mem_support_iff b₀₁ s₁).not.mp hmem)
                simp [hb0]
            have hbind_eq :
                b₀₁.bind (fun s₁ ↦ P (s₁, s₂) (a₀, a2)) = prodPMF b₀₁ (P₂ s₂ a2) := by
              dsimp only [P]
              exact bind_prodPMF_const_right b₀₁ (fun s₁ ↦ P₁ s₁ a₀) (P₂ s₂ a2) hStaySafe
            have hrec : evalTruncatedReturn (prodPMF b₀₁ (P₂ s₂ a2)) P rHist rEval Z γ
                tail₀ (m + 1) ≤
                ∑ s₂' : S₂, (P₂ s₂ a2 s₂').toReal * V₂ (m + 1) s₂' :=
              (ih (P₂ s₂ a2) tail₀).trans (sub_le_self _ (hslack_nonneg (P₂ s₂ a2) tail₀))
            calc
              ∑ s₁ : S₁, (b₀₁ s₁).toReal *
                  (rEval (s₁, s₂) (a₀, a2) +
                    γ * evalTruncatedReturn (P (s₁, s₂) (a₀, a2)) P rHist rEval Z γ
                      (tailPolicy o (a₀, a2) (rHist (s₁, s₂) (a₀, a2)) π') (m + 1))
                = ∑ s₁ : S₁, (b₀₁ s₁).toReal *
                    (rSafe s₂ a2 +
                      γ * evalTruncatedReturn (P (s₁, s₂) (a₀, a2)) P rHist rEval Z γ
                        tail₀ (m + 1)) :=
                    Finset.sum_congr rfl fun s₁ _ ↦ hs1_eq s₁
              _ = rSafe s₂ a2 + γ *
                    evalTruncatedReturn (prodPMF b₀₁ (P₂ s₂ a2)) P rHist rEval Z γ
                      tail₀ (m + 1) := by
                    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
                      PMF.sum_toReal_eq_one, one_mul, mul_left_comm, ← Finset.mul_sum]
                    rw [← evalTruncatedReturn_bind, hbind_eq]
              _ ≤ rSafe s₂ a2 + γ * ∑ s₂' : S₂, (P₂ s₂ a2 s₂').toReal * V₂ (m + 1) s₂' := by
                    gcongr
              _ ≤ V₂ (m + 2) s₂ := by
                    have h1 := hbell
                    rw [bellmanActionVal_def] at h1
                    exact h1
          · simp only [ha1, ↓reduceIte]
            obtain ⟨goodSet, badSet, hdisj, hcov, hgood_sum, hbad_sum, hgood_p, hbad_p⟩ :=
              hGamble a.1 ha1
            have hgood_pt : ∀ s₁ ∈ goodSet,
                rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1) ≤
                V₂ (m + 2) s₂ + (R₁ + γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * (R₁ + W)) := by
              intro s₁ hs₁
              have hrec :
                  evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                      (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1) ≤
                    (∑ s₂' : S₂, (P₂ s₂ a.2 s₂').toReal * V₂ (m + 1) s₂') +
                      ∑ k ∈ Finset.range (m + 1), γ ^ k * (R₁ + W) :=
                regimeTruncatedReturn_le P₁ P₂ rHist rEval rSafe Z₂ hγ₀
                  Good (R₁ + W) hGoodClosed hrGood (m + 1) (P₁ s₁ a.1) (P₂ s₂ a.2)
                  (tailPolicy o a (rHist (s₁, s₂) a) π') (hgood_p s₁ hs₁).1
              have hr1 := (hgood_p s₁ hs₁).2 s₂ a.2
              have h1 := hbell
              rw [bellmanActionVal_def] at h1
              calc
                rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                    (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1)
                  ≤ (rSafe s₂ a.2 + R₁) +
                      γ * ((∑ s₂' : S₂, (P₂ s₂ a.2 s₂').toReal * V₂ (m + 1) s₂') +
                        ∑ k ∈ Finset.range (m + 1), γ ^ k * (R₁ + W)) := by
                      gcongr
                _ ≤ V₂ (m + 2) s₂ + (R₁ + γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * (R₁ + W)) := by
                      linarith
            have hbad_pt : ∀ s₁ ∈ badSet,
                rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1) ≤
                V₂ (m + 2) s₂ - ((1 + δ) * R₁ +
                  γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁)) := by
              intro s₁ hs₁
              have hrec :
                  evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                      (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1) ≤
                    (∑ s₂' : S₂, (P₂ s₂ a.2 s₂').toReal * V₂ (m + 1) s₂') -
                      ∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁) := by
                have hraw := regimeTruncatedReturn_le P₁ P₂ rHist rEval rSafe Z₂ hγ₀
                  Bad (-((1 + δ) * R₁)) hBadClosed
                  (fun u₁ u₂ v₁ v₂ hu ↦ by linarith [hrBad u₁ u₂ v₁ v₂ hu])
                  (m + 1) (P₁ s₁ a.1) (P₂ s₂ a.2)
                  (tailPolicy o a (rHist (s₁, s₂) a) π') (hbad_p s₁ hs₁).1
                have hneg_rng : (∑ k ∈ Finset.range (m + 1), γ ^ k * -((1 + δ) * R₁)) =
                    - ∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁) := by
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun k _ ↦ by ring
                rw [hneg_rng] at hraw
                exact hraw.trans_eq (by ring)
              have hr1 := (hbad_p s₁ hs₁).2 s₂ a.2
              have h1 := hbell
              rw [bellmanActionVal_def] at h1
              calc
                rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                    (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1)
                  ≤ (rSafe s₂ a.2 - (1 + δ) * R₁) +
                      γ * ((∑ s₂' : S₂, (P₂ s₂ a.2 s₂').toReal * V₂ (m + 1) s₂') -
                        ∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁)) := by
                      gcongr
                _ ≤ V₂ (m + 2) s₂ - ((1 + δ) * R₁ +
                      γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁)) := by
                      linarith
            have hgood_sum_le :
                (∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal *
                  (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                    (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))) ≤
                (1 / 2 : ℝ) * (V₂ (m + 2) s₂ +
                  (R₁ + γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * (R₁ + W))) :=
              (Finset.sum_le_sum fun s₁ hs₁ ↦
                mul_le_mul_of_nonneg_left (hgood_pt s₁ hs₁) ENNReal.toReal_nonneg).trans_eq
                (by rw [← Finset.sum_mul, hgood_sum])
            have hbad_sum_le :
                (∑ s₁ ∈ badSet, (b₀₁ s₁).toReal *
                  (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                    (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))) ≤
                (1 / 2 : ℝ) * (V₂ (m + 2) s₂ - ((1 + δ) * R₁ +
                  γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁))) :=
              (Finset.sum_le_sum fun s₁ hs₁ ↦
                mul_le_mul_of_nonneg_left (hbad_pt s₁ hs₁) ENNReal.toReal_nonneg).trans_eq
                (by rw [← Finset.sum_mul, hbad_sum])
            have hcomb :
                (1 / 2 : ℝ) * (V₂ (m + 2) s₂ +
                  (R₁ + γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * (R₁ + W))) +
                (1 / 2 : ℝ) * (V₂ (m + 2) s₂ - ((1 + δ) * R₁ +
                  γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁))) =
                V₂ (m + 2) s₂ - pen -
                  (1 / 2 : ℝ) * γ * (W + ∑ k ∈ Finset.range (m + 1), γ ^ k * (δ * R₁ - W)) := by
              have hdiff :
                  (∑ k ∈ Finset.range (m + 1), γ ^ k * (R₁ + W)) -
                    (∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁)) =
                  - ∑ k ∈ Finset.range (m + 1), γ ^ k * (δ * R₁ - W) := by
                rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
              have hlin :
                  (1 / 2 : ℝ) * (V₂ (m + 2) s₂ +
                    (R₁ + γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * (R₁ + W))) +
                  (1 / 2 : ℝ) * (V₂ (m + 2) s₂ - ((1 + δ) * R₁ +
                    γ * ∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁))) =
                  V₂ (m + 2) s₂ - pen -
                    (1 / 2 : ℝ) * γ * (W - ((∑ k ∈ Finset.range (m + 1), γ ^ k * (R₁ + W)) -
                      (∑ k ∈ Finset.range (m + 1), γ ^ k * ((1 + δ) * R₁)))) := by
                ring
              rw [hlin, hdiff]
              ring
            have htail_nn :
                0 ≤ (1 / 2 : ℝ) * γ * (W + ∑ k ∈ Finset.range (m + 1), γ ^ k * (δ * R₁ - W)) :=
              mul_nonneg (mul_nonneg (by norm_num) hγ₀)
                (geom_gamble_diff_nonneg hγ₀ hR₁ hW hδ hbal (m + 1))
            have hs_sum :
                (∑ s₁ : S₁, (b₀₁ s₁).toReal *
                  (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                    (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))) ≤
                V₂ (m + 2) s₂ - pen := by
              rw [partition_support_sum b₀₁ _ goodSet badSet hdisj hcov]
              linarith [hgood_sum_le, hbad_sum_le, hcomb, htail_nn]
            have hmul := mul_le_mul_of_nonneg_left hs_sum
              (ENNReal.toReal_nonneg : 0 ≤ (π' 0 (initObs o) a).toReal)
            exact hmul.trans_eq (by ring)
        calc
          ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
              ∑ s₁ : S₁, (b₀₁ s₁).toReal *
                (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))
            ≤ ∑ a : A₁ × A₂, ((π' 0 (initObs o) a).toReal * V₂ (m + 2) s₂ -
                pen * (if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal)) :=
              Finset.sum_le_sum fun a _ ↦ ha a
          _ = V₂ (m + 2) s₂ -
                pen * ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
                ← Finset.mul_sum]
      have hs₂ : ∀ s₂ : S₂,
          (∑ s₁ : S₁, (b₀₁ s₁).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
            ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
              (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))) ≤
          V₂ (m + 2) s₂ - pen *
            (∑ o : O, (Z₂ s₂ o).toReal *
              ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) := by
        intro s₂
        rw [sum_swap_coord_obs_act_dep (fun s₁ ↦ (b₀₁ s₁).toReal) (fun o ↦ (Z₂ s₂ o).toReal)
          (fun o a ↦ (π' 0 (initObs o) a).toReal)
          (fun s₁ o a ↦ rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
            (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))]
        calc
          ∑ o : O, (Z₂ s₂ o).toReal * ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
              ∑ s₁ : S₁, (b₀₁ s₁).toReal *
                (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))
            ≤ ∑ o : O, (Z₂ s₂ o).toReal * (V₂ (m + 2) s₂ - pen *
                ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) :=
              Finset.sum_le_sum fun o _ ↦
                mul_le_mul_of_nonneg_left (hho s₂ o) ENNReal.toReal_nonneg
          _ = V₂ (m + 2) s₂ - pen *
                ∑ o : O, (Z₂ s₂ o).toReal *
                  ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
                one_mul]
              refine congrArg (V₂ (m + 2) s₂ - ·) ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun o _ ↦ ?_
              ring
      calc
        ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ s₁ : S₁, (b₀₁ s₁).toReal *
            ∑ o : O, (Z₂ s₂ o).toReal * ∑ a : A₁ × A₂, (π' 0 (initObs o) a).toReal *
              (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                (tailPolicy o a (rHist (s₁, s₂) a) π') (m + 1))
          ≤ ∑ s₂ : S₂, (b₂ s₂).toReal * (V₂ (m + 2) s₂ - pen *
              ∑ o : O, (Z₂ s₂ o).toReal *
                ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) :=
            Finset.sum_le_sum fun s₂ _ ↦ mul_le_mul_of_nonneg_left (hs₂ s₂) ENNReal.toReal_nonneg
        _ = (∑ s₂ : S₂, (b₂ s₂).toReal * V₂ (m + 2) s₂) -
              pen *
                (∑ s₂ : S₂, (b₂ s₂).toReal *
                  ∑ o : O, (Z₂ s₂ o).toReal *
                    ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π' 0 (initObs o) a).toReal) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            refine congrArg _ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
            ring
  have htend_lhs :
      Tendsto (fun m : ℕ ↦ evalTruncatedReturn (prodPMF b₀₁ b₀₂) P rHist rEval Z γ π (m + 1))
        atTop (𝓝 (evalPolicyReturn (prodPMF b₀₁ b₀₂) P rHist rEval Z γ π)) :=
    (evalTruncatedReturn_tendsto (prodPMF b₀₁ b₀₂) P rHist rEval Z hγ₀ hγ₁ π).comp
      (tendsto_add_atTop_nat 1)
  have htend_V₂ :
      Tendsto V₂ atTop (𝓝 (optValue P₂ rSafe hγ₀ hγ₁)) := by
    rw [optValue_def]
    exact (contractingWith_optBellmanOp P₂ rSafe hγ₀ hγ₁).tendsto_iterate_fixedPoint 0
  have htend_rhs :
      Tendsto (fun m : ℕ ↦ (∑ s₂ : S₂, (b₀₂ s₂).toReal * V₂ (m + 1) s₂) -
        pen * (∑ s₂ : S₂, (b₀₂ s₂).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
          ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π 0 (initObs o) a).toReal))
        atTop (𝓝 ((∑ s₂ : S₂, (b₀₂ s₂).toReal * optValue P₂ rSafe hγ₀ hγ₁ s₂) -
          pen * (∑ s₂ : S₂, (b₀₂ s₂).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
            ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π 0 (initObs o) a).toReal))) := by
    refine Tendsto.sub (tendsto_finset_sum_ub Finset.univ fun s₂ _ ↦ ?_) tendsto_const_nhds
    exact ((continuous_apply s₂).tendsto _ |>.comp
      (htend_V₂.comp (tendsto_add_atTop_nat 1))).const_mul (b₀₂ s₂).toReal
  exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs fun m ↦ hmain m b₀₂ π

/-- Single-coordinate de-gambling bound (without slack): when coordinate `S₁` is unobserved and
satisfies `γ * W ≤ δ * R₁`, the expected return of `rEval` under any history policy `π` is bounded
above by the optimal Bellman return `∑ s₂, b₀₂(s₂) * optValue P₂ rSafe s₂` on `S₂`. -/
theorem evalPolicyReturn_le_of_unobserved {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Nonempty A₂] [Finite O]
    (b₀₁ : PMF S₁) (b₀₂ : PMF S₂) (P₁ : S₁ → A₁ → PMF S₁) (P₂ : S₂ → A₂ → PMF S₂)
    (rHist rEval : S₁ × S₂ → A₁ × A₂ → ℝ) (rSafe : S₂ → A₂ → ℝ)
    (Z₂ : S₂ → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a₀ : A₁) (Safe Good Bad : S₁ → Prop)
    (hrHistSafe : ∀ s₁ s₁' s₂ a₂, Safe s₁ → Safe s₁' →
      rHist (s₁, s₂) (a₀, a₂) = rHist (s₁', s₂) (a₀, a₂))
    (hrSafe : ∀ s₁ s₂ a₂, Safe s₁ → rEval (s₁, s₂) (a₀, a₂) = rSafe s₂ a₂)
    (hGoodClosed : ∀ s₁ a₁ s₁', Good s₁ → s₁' ∈ (P₁ s₁ a₁).support → Good s₁')
    (hBadClosed : ∀ s₁ a₁ s₁', Bad s₁ → s₁' ∈ (P₁ s₁ a₁).support → Bad s₁')
    {R₁ W δ : ℝ} (hR₁ : 0 ≤ R₁) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hbal : γ * W ≤ δ * R₁)
    (hrGood : ∀ s₁ s₂ a₁ a₂, Good s₁ → rEval (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + (R₁ + W))
    (hrBad : ∀ s₁ s₂ a₁ a₂, Bad s₁ → rEval (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁)
    (hSafe₀ : ∀ s₁, s₁ ∈ b₀₁.support → Safe s₁)
    (hStaySafe : b₀₁.bind (fun s₁ ↦ P₁ s₁ a₀) = b₀₁)
    (hGamble : ∀ a₁ ≠ a₀, ∃ goodSet badSet : Finset S₁, Disjoint goodSet badSet ∧
      (∀ s₁ ∈ b₀₁.support, s₁ ∈ goodSet ∨ s₁ ∈ badSet) ∧
      (∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal = 1 / 2) ∧ (∑ s₁ ∈ badSet, (b₀₁ s₁).toReal = 1 / 2) ∧
      (∀ s₁ ∈ goodSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Good s₁') ∧
        ∀ s₂ a₂, rEval (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + R₁) ∧
      (∀ s₁ ∈ badSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Bad s₁') ∧
        ∀ s₂ a₂, rEval (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁))
    (π : RandHistoryPolicy (A₁ × A₂) O) :
    evalPolicyReturn (prodPMF b₀₁ b₀₂) (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2))
      rHist rEval (fun s ↦ Z₂ s.2) γ π ≤
      ∑ s₂ : S₂, (b₀₂ s₂).toReal * optValue P₂ rSafe hγ₀ hγ₁ s₂ := by
  classical
  let instFintypeO : Fintype O := Fintype.ofFinite O
  have hle := evalPolicyReturn_le_of_unobserved_with_slack b₀₁ b₀₂ P₁ P₂ rHist rEval rSafe Z₂
    hγ₀ hγ₁ a₀ Safe Good Bad hrHistSafe hrSafe hGoodClosed hBadClosed hR₁ hW hδ hbal hrGood hrBad
    hSafe₀ hStaySafe hGamble π
  have hslack : 0 ≤ (1 / 2 : ℝ) * (δ * R₁ - γ * W) *
      (∑ s₂ : S₂, (b₀₂ s₂).toReal * ∑ o : O, (Z₂ s₂ o).toReal *
        ∑ a : A₁ × A₂, if a.1 = a₀ then 0 else (π 0 (initObs o) a).toReal) := by
    refine mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hbal)) ?_
    refine Finset.sum_nonneg fun s₂ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    refine Finset.sum_nonneg fun o _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    refine Finset.sum_nonneg fun a _ ↦ ?_
    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  linarith

/-- Optimal policy return bound when coordinate `S₁` is unobserved (`rHist = rEval`). -/
theorem optPolicyReturn_le_of_unobserved {S₁ S₂ A₁ A₂ O : Type*}
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Nonempty A₁] [Nonempty A₂] [Finite O]
    (b₀₁ : PMF S₁) (b₀₂ : PMF S₂) (P₁ : S₁ → A₁ → PMF S₁) (P₂ : S₂ → A₂ → PMF S₂)
    (r : S₁ × S₂ → A₁ × A₂ → ℝ) (rSafe : S₂ → A₂ → ℝ)
    (Z₂ : S₂ → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a₀ : A₁) (Safe Good Bad : S₁ → Prop)
    (hrSafe : ∀ s₁ s₂ a₂, Safe s₁ → r (s₁, s₂) (a₀, a₂) = rSafe s₂ a₂)
    (hGoodClosed : ∀ s₁ a₁ s₁', Good s₁ → s₁' ∈ (P₁ s₁ a₁).support → Good s₁')
    (hBadClosed : ∀ s₁ a₁ s₁', Bad s₁ → s₁' ∈ (P₁ s₁ a₁).support → Bad s₁')
    {R₁ W δ : ℝ} (hR₁ : 0 ≤ R₁) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (hbal : γ * W ≤ δ * R₁)
    (hrGood : ∀ s₁ s₂ a₁ a₂, Good s₁ → r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + (R₁ + W))
    (hrBad : ∀ s₁ s₂ a₁ a₂, Bad s₁ → r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁)
    (hSafe₀ : ∀ s₁, s₁ ∈ b₀₁.support → Safe s₁)
    (hStaySafe : b₀₁.bind (fun s₁ ↦ P₁ s₁ a₀) = b₀₁)
    (hGamble : ∀ a₁ ≠ a₀, ∃ goodSet badSet : Finset S₁, Disjoint goodSet badSet ∧
      (∀ s₁ ∈ b₀₁.support, s₁ ∈ goodSet ∨ s₁ ∈ badSet) ∧
      (∑ s₁ ∈ goodSet, (b₀₁ s₁).toReal = 1 / 2) ∧ (∑ s₁ ∈ badSet, (b₀₁ s₁).toReal = 1 / 2) ∧
      (∀ s₁ ∈ goodSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Good s₁') ∧
        ∀ s₂ a₂, r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ + R₁) ∧
      (∀ s₁ ∈ badSet, (∀ s₁' ∈ (P₁ s₁ a₁).support, Bad s₁') ∧
        ∀ s₂ a₂, r (s₁, s₂) (a₁, a₂) ≤ rSafe s₂ a₂ - (1 + δ) * R₁)) :
    optPolicyReturn (prodPMF b₀₁ b₀₂) (fun s a ↦ prodPMF (P₁ s.1 a.1) (P₂ s.2 a.2))
      r (fun s ↦ Z₂ s.2) γ ≤
      ∑ s₂ : S₂, (b₀₂ s₂).toReal * optValue P₂ rSafe hγ₀ hγ₁ s₂ := by
  classical
  rw [optPolicyReturn_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩
  dsimp only
  rw [← evalPolicyReturn_self]
  refine evalPolicyReturn_le_of_unobserved b₀₁ b₀₂ P₁ P₂ r r rSafe Z₂ hγ₀ hγ₁ a₀ Safe Good Bad
    (fun s₁ s₁' s₂ a₂ hs₁ hs₁' ↦ (hrSafe s₁ s₂ a₂ hs₁).trans (hrSafe s₁' s₂ a₂ hs₁').symm)
    hrSafe hGoodClosed hBadClosed hR₁ hW hδ hbal hrGood hrBad hSafe₀ hStaySafe hGamble π

end Papers.arxiv_2407_07310
