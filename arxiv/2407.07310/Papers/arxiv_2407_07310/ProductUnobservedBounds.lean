module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jayanth Bhargav, Mahsa Ghasemi, Shreyas Sundaram, "Optimal Sensor and Actuator Selection for
   Factored Markov Decision Processes: Complexity, Approximability and Algorithms", arXiv:2407.07310
   (v3), https://arxiv.org/abs/2407.07310. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_07310.SeparatedEvaluation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Coordinate Product De-Gambling Bound for Factored MDPs

Extends single-coordinate unobserved-coordinate de-gambling to an arbitrary finite product `U → S₁`
of independent unobserved coordinates against zero safe reward (`rSafe = 0`) for
`arXiv:2407.07310v3`:

* `evalPolicyReturn_le_of_unobserved_pi`: if every non-safe action on any single coordinate `j₀ ∈ U`
  splits `b₀₁` into `1 / 2` weight entering `Good` (yielding total step reward at most `M`) and
  `1 / 2` weight entering absorbing `Bad` (yielding total step reward at most
  `-(1 + δ) * R₁ + M`), and `2 * M ≤ (1 + δ) * R₁`, then any history-dependent policy has
  `evalPolicyReturn ≤ 0`.

## Main declarations

* `Papers.arxiv_2407_07310.evalPolicyReturn_le_of_unobserved_pi`

## Source correspondence

* `main.tex` (`arXiv:2407.07310v3`, Section 3.1 and Appendix B.2):
  elimination of arbitrary unmeasured / unactuated coordinate sets in `Theorem \ref{thm1}`,
  `Corollary 1`, and `Theorem \ref{thm2}`.

## Formalization notes

None (explicitly requires `2 * M ≤ (1 + δ) * R₁` so multi-coordinate gambles cannot yield positive
expected discounted return).
-/

@[expose] public section

namespace Papers.arxiv_2407_07310

open scoped BigOperators ENNReal NNReal Topology
open Filter

private lemma bind_piPMF_const_right {ι S₁ S₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S₁]
    (b₁ : PMF S₁) (P₁ : S₁ → PMF S₁) (q : PMF S₂)
    (hstay : b₁.bind P₁ = b₁) :
    ((piPMF fun _ : ι ↦ b₁).bind fun s₁ ↦ prodPMF (piPMF fun i : ι ↦ P₁ (s₁ i)) q) =
      prodPMF (piPMF fun _ : ι ↦ b₁) q := by
  classical
  ext ⟨s₁', s₂'⟩
  simp only [prodPMF_apply, PMF.bind_apply, piPMF_apply]
  have hswap :
      (∑' s₁ : ι → S₁, (∏ i : ι, b₁ (s₁ i)) * ((∏ i : ι, P₁ (s₁ i) (s₁' i)) * q s₂')) =
        (∑' s₁ : ι → S₁, ∏ i : ι, (b₁ (s₁ i) * P₁ (s₁ i) (s₁' i))) * q s₂' := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun s₁ ↦ ?_
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [hswap, tsum_fintype, (Fintype.prod_sum fun i x ↦ b₁ x * P₁ x (s₁' i)).symm]
  have hprod : (∏ i : ι, ∑ x : S₁, b₁ x * P₁ x (s₁' i)) = ∏ i : ι, b₁ (s₁' i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := congrArg (fun p : PMF S₁ ↦ p (s₁' i)) hstay
    simpa [PMF.bind_apply] using hi
  rw [hprod]

private lemma piPMF_update_split {ι S₁ : Type*} [Fintype ι] [DecidableEq ι] [Fintype S₁]
    (b : PMF S₁) (j₀ : ι) (goodSet badSet : Finset S₁)
    (hdisj : Disjoint goodSet badSet) (hcov : ∀ u ∈ b.support, u ∈ goodSet ∨ u ∈ badSet)
    (hgood : ∑ u ∈ goodSet, (b u).toReal = 1 / 2)
    (hbad : ∑ u ∈ badSet, (b u).toReal = 1 / 2)
    (f : (ι → S₁) → ℝ)
    (hgfb : ∀ (s₁ : ι → S₁) (u v : S₁),
      (∀ i, i ≠ j₀ → s₁ i ∈ b.support) → u ∈ goodSet → v ∈ badSet →
      f (Function.update s₁ j₀ u) + f (Function.update s₁ j₀ v) ≤ 0) :
    (∑ s₁ : ι → S₁, ((piPMF fun _ : ι ↦ b) s₁).toReal * f s₁) ≤ 0 := by
  classical
  let e : S₁ × ({i : ι // i ≠ j₀} → S₁) ≃ (ι → S₁) :=
    { toFun := fun p i ↦ if hi : i = j₀ then p.1 else p.2 ⟨i, hi⟩
      invFun := fun s₁ ↦ (s₁ j₀, fun i ↦ s₁ i.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi])
      right_inv := fun s₁ ↦ by
        ext i
        by_cases hi : i = j₀
        · subst hi; simp
        · simp [hi] }
  rw [(Fintype.sum_equiv e (fun p ↦ ((piPMF fun _ : ι ↦ b) (e p)).toReal * f (e p))
    (fun s₁ ↦ ((piPMF fun _ : ι ↦ b) s₁).toReal * f s₁) (fun _ ↦ rfl)).symm,
    Fintype.sum_prod_type_right]
  refine Finset.sum_nonpos fun g _ ↦ ?_
  by_cases hg : ∀ i : {i : ι // i ≠ j₀}, g i ∈ b.support
  · let restProb : ℝ := ∏ i : {i : ι // i ≠ j₀}, (b (g i)).toReal
    have hrest_nn : 0 ≤ restProb := Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hterm : ∀ u : S₁,
        ((piPMF fun _ : ι ↦ b) (e (u, g))).toReal * f (e (u, g)) =
          restProb * ((b u).toReal * f (e (u, g))) := fun u ↦ by
      rw [toReal_piPMF_apply]
      have hprod_split :
          (∏ i : ι, (b (e (u, g) i)).toReal) = (b u).toReal * restProb := by
        have hinj : Function.Injective (fun i : {i : ι // i ≠ j₀} ↦ i.1) := Subtype.val_injective
        have huniv : (Finset.univ : Finset ι) =
            insert j₀ (Finset.univ.image fun i : {i : ι // i ≠ j₀} ↦ i.1) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Subtype.exists,
            exists_and_right, exists_eq_right, true_iff]
          simpa using eq_or_ne i j₀
        have hnot_mem : j₀ ∉ Finset.univ.image (fun i : {i : ι // i ≠ j₀} ↦ i.1) := by
          simp
        conv_lhs =>
          rw [huniv, Finset.prod_insert hnot_mem, Finset.prod_image (fun x _ y _ h ↦ hinj h)]
        simp only [e, Equiv.coe_fn_mk, ↓reduceDIte]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [i.2]
      rw [hprod_split]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    refine mul_nonpos_of_nonneg_of_nonpos hrest_nn ?_
    have hpart : (∑ u : S₁, (b u).toReal * f (e (u, g))) =
        (∑ u ∈ goodSet, (b u).toReal * f (e (u, g))) +
        (∑ u ∈ badSet, (b u).toReal * f (e (u, g))) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
      have hb0 : b u = 0 := by
        by_contra hne
        exact hu (Finset.mem_union.mpr (hcov u ((PMF.mem_support_iff _ _).mpr hne)))
      simp [hb0]
    rw [hpart]
    have hex_good : ∃ u₀ : S₁, u₀ ∈ goodSet := by
      by_contra hempty
      have hzero : (∑ u ∈ goodSet, (b u).toReal) = 0 := Finset.sum_eq_zero fun u hu ↦
        absurd ⟨u, hu⟩ hempty
      linarith
    have hex_bad : ∃ v₀ : S₁, v₀ ∈ badSet := by
      by_contra hempty
      have hzero : (∑ v ∈ badSet, (b v).toReal) = 0 := Finset.sum_eq_zero fun v hv ↦
        absurd ⟨v, hv⟩ hempty
      linarith
    rcases hex_good with ⟨u₀, hu₀⟩
    rcases hex_bad with ⟨v₀, hv₀⟩
    set M_g : ℝ := goodSet.sup' ⟨u₀, hu₀⟩ fun u ↦ f (e (u, g))
    set M_b : ℝ := badSet.sup' ⟨v₀, hv₀⟩ fun v ↦ f (e (v, g))
    obtain ⟨u_max, hu_max, hMg_eq⟩ := Finset.exists_mem_eq_sup' ⟨u₀, hu₀⟩ fun u ↦ f (e (u, g))
    obtain ⟨v_max, hv_max, hMb_eq⟩ := Finset.exists_mem_eq_sup' ⟨v₀, hv₀⟩ fun v ↦ f (e (v, g))
    have hgood_le : (∑ u ∈ goodSet, (b u).toReal * f (e (u, g))) ≤ (1 / 2 : ℝ) * M_g := by
      calc
        ∑ u ∈ goodSet, (b u).toReal * f (e (u, g))
          ≤ ∑ u ∈ goodSet, (b u).toReal * M_g := Finset.sum_le_sum fun u hu ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x ↦ f (e (x, g))) hu)
              ENNReal.toReal_nonneg
        _ = (1 / 2 : ℝ) * M_g := by rw [← Finset.sum_mul, hgood]
    have hbad_le : (∑ v ∈ badSet, (b v).toReal * f (e (v, g))) ≤ (1 / 2 : ℝ) * M_b := by
      calc
        ∑ v ∈ badSet, (b v).toReal * f (e (v, g))
          ≤ ∑ v ∈ badSet, (b v).toReal * M_b := Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x ↦ f (e (x, g))) hv)
              ENNReal.toReal_nonneg
        _ = (1 / 2 : ℝ) * M_b := by rw [← Finset.sum_mul, hbad]
    have hsum_le : M_g + M_b ≤ 0 := by
      dsimp only [M_g, M_b]
      rw [hMg_eq, hMb_eq]
      have hupd_u : Function.update (e (u_max, g)) j₀ u_max = e (u_max, g) := by
        ext i
        by_cases hi : i = j₀
        · subst hi; simp [e]
        · simp [Function.update, hi, e]
      have hupd_v : Function.update (e (u_max, g)) j₀ v_max = e (v_max, g) := by
        ext i
        by_cases hi : i = j₀
        · subst hi; simp [e]
        · simp [Function.update, hi, e]
      have hsupp : ∀ i, i ≠ j₀ → e (u_max, g) i ∈ b.support := fun i hi ↦ by
        simp [e, hi, hg ⟨i, hi⟩]
      have hcomb := hgfb (e (u_max, g)) u_max v_max hsupp hu_max hv_max
      rwa [hupd_u, hupd_v] at hcomb
    linarith
  · push Not at hg
    rcases hg with ⟨⟨i₀, hi₀⟩, hi₀_supp⟩
    have hb0 : b (g ⟨i₀, hi₀⟩) = 0 := by simpa [PMF.mem_support_iff] using hi₀_supp
    have hzero : (∑ u : S₁, ((piPMF fun _ : ι ↦ b) (e (u, g))).toReal * f (e (u, g))) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hpi : (piPMF fun _ : ι ↦ b) (e (u, g)) = 0 := by
        rw [piPMF_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [e, hi₀, hb0])
      simp [hpi]
    rw [hzero]

/-- Multi-coordinate de-gambling bound against zero safe reward: for a product `U → S₁` of
identical independent coordinates starting from `piPMF (fun _ ↦ b₀₁)` where every non-safe action
on any single coordinate `j₀` splits `b₀₁` into `1/2` weight entering `Good` (yielding total reward
at most `M`) and `1/2` weight entering absorbing `Bad` (yielding reward at most
`-(1 + δ) * R₁ + M`), and `2 * M ≤ (1 + δ) * R₁`, any policy has `evalPolicyReturn ≤ 0`. -/
theorem evalPolicyReturn_le_of_unobserved_pi
    {U S₁ S₂ A₁ A₂ O : Type*}
    [Fintype U] [DecidableEq U]
    [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂] [Finite O]
    (b₀₁ : PMF S₁) (b₀₂ : PMF S₂)
    (P₁ : S₁ → A₁ → PMF S₁) (P₂ : S₂ → A₂ → PMF S₂)
    (rHist rEval : (U → S₁) × S₂ → (U → A₁) × A₂ → ℝ)
    (Z₂ : S₂ → PMF O) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (a₀ : A₁) (Safe Bad : S₁ → Prop)
    (hrHistSafe : ∀ s₁ s₁' : U → S₁, ∀ s₂ a₂,
      (∀ j, Safe (s₁ j)) → (∀ j, Safe (s₁' j)) →
      rHist (s₁, s₂) (fun _ ↦ a₀, a₂) = rHist (s₁', s₂) (fun _ ↦ a₀, a₂))
    (hrSafe : ∀ s₁ : U → S₁, ∀ s₂ a₂,
      (∀ j, Safe (s₁ j)) → rEval (s₁, s₂) (fun _ ↦ a₀, a₂) = 0)
    (hBadClosed : ∀ s₁ a₁ s₁', Bad s₁ → s₁' ∈ (P₁ s₁ a₁).support → Bad s₁')
    {R₁ M δ : ℝ} (hbal : 2 * M ≤ (1 + δ) * R₁)
    (hrMax : ∀ s a, rEval s a ≤ M)
    (hrBad : ∀ (j : U) (s₁ : U → S₁) (s₂ : S₂) (a : (U → A₁) × A₂),
      Bad (s₁ j) → rEval (s₁, s₂) a ≤ -(1 + δ) * R₁ + M)
    (hSafe₀ : ∀ u, u ∈ b₀₁.support → Safe u)
    (hStaySafe : b₀₁.bind (fun u ↦ P₁ u a₀) = b₀₁)
    (hGamble : ∀ a₁ ≠ a₀,
      ∃ goodSet badSet : Finset S₁,
        Disjoint goodSet badSet ∧
        (∀ u ∈ b₀₁.support, u ∈ goodSet ∨ u ∈ badSet) ∧
        (∑ u ∈ goodSet, (b₀₁ u).toReal = 1 / 2) ∧
        (∑ u ∈ badSet, (b₀₁ u).toReal = 1 / 2) ∧
        (∀ u ∈ badSet, (∀ u' ∈ (P₁ u a₁).support, Bad u') ∧
          ∀ (j : U) (s₁ : U → S₁) (s₂ : S₂) (a : (U → A₁) × A₂),
            s₁ j = u → a.1 j = a₁ → rEval (s₁, s₂) a ≤ -(1 + δ) * R₁ + M))
    (π : RandHistoryPolicy ((U → A₁) × A₂) O) :
    evalPolicyReturn (prodPMF (piPMF fun _ : U ↦ b₀₁) b₀₂)
      (fun s a ↦ prodPMF (piPMF fun j ↦ P₁ (s.1 j) (a.1 j)) (P₂ s.2 a.2))
      rHist rEval (fun s ↦ Z₂ s.2) γ π ≤ 0 := by
  classical
  let instFintypeO : Fintype O := Fintype.ofFinite O
  let S₁' := U → S₁
  let A₁' := U → A₁
  let P : S₁' × S₂ → A₁' × A₂ → PMF (S₁' × S₂) :=
    fun s a ↦ prodPMF (piPMF fun j ↦ P₁ (s.1 j) (a.1 j)) (P₂ s.2 a.2)
  let Z : S₁' × S₂ → PMF O := fun s ↦ Z₂ s.2
  let b₀₁' : PMF S₁' := piPMF fun _ : U ↦ b₀₁
  obtain ⟨u_rep, hu_rep⟩ : ∃ u : S₁, u ∈ b₀₁.support := b₀₁.support_nonempty
  let s₁_rep : S₁' := fun _ ↦ u_rep
  have hs₁_rep : ∀ j, Safe (s₁_rep j) := fun _ ↦ hSafe₀ u_rep hu_rep
  have hgeom_le : ∀ (n : ℕ) (b : PMF (S₁' × S₂)) (π' : RandHistoryPolicy (A₁' × A₂) O) (C : ℝ),
      (∀ s a, rEval s a ≤ C) →
      evalTruncatedReturn b P rHist rEval Z γ π' n ≤ ∑ k ∈ Finset.range n, γ ^ k * C := by
    intro n b π' C hC
    rw [evalTruncatedReturn_def]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ k)
    rw [evalStepReward_def]
    calc
      ∑ sa : (S₁' × S₂) × (A₁' × A₂),
          (stateActionPMF b P rHist Z π' k sa).toReal * rEval sa.1 sa.2
        ≤ ∑ sa : (S₁' × S₂) × (A₁' × A₂),
            (stateActionPMF b P rHist Z π' k sa).toReal * C :=
          Finset.sum_le_sum fun sa _ ↦
            mul_le_mul_of_nonneg_left (hC sa.1 sa.2) ENNReal.toReal_nonneg
      _ = C := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hbad_coord : ∀ (j : U) (n : ℕ) (b₁ : PMF S₁') (b₂ : PMF S₂)
      (π' : RandHistoryPolicy (A₁' × A₂) O),
      (∀ s₁ ∈ b₁.support, Bad (s₁ j)) →
      evalTruncatedReturn (prodPMF b₁ b₂) P rHist rEval Z γ π' n ≤
        ∑ k ∈ Finset.range n, γ ^ k * (-(1 + δ) * R₁ + M) := by
    intro j n
    induction n with
    | zero =>
      intro b₁ b₂ π' _
      simp
    | succ n ih =>
      intro b₁ b₂ π' hb₁
      rw [evalTruncatedReturn_succ]
      simp only [Z]
      rw [prodPMF_sum_toReal b₁ b₂ fun s₁ s₂ ↦ ∑ o : O, (Z₂ s₂ o).toReal *
        ∑ a : A₁' × A₂, (π' 0 (initObs o) a).toReal *
          (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
            (tailPolicy o a (rHist (s₁, s₂) a) π') n)]
      have hterm : ∀ (s₂ : S₂) (s₁ : S₁'),
          (b₁ s₁).toReal * (∑ o : O, (Z₂ s₂ o).toReal *
            ∑ a : A₁' × A₂, (π' 0 (initObs o) a).toReal *
              (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                (tailPolicy o a (rHist (s₁, s₂) a) π') n)) ≤
          (b₁ s₁).toReal * (∑ k ∈ Finset.range (n + 1), γ ^ k * (-(1 + δ) * R₁ + M)) := by
        intro s₂ s₁
        by_cases hs₁ : s₁ ∈ b₁.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hbad_s₁ : Bad (s₁ j) := hb₁ s₁ hs₁
          have ho : ∀ o : O,
              (∑ a : A₁' × A₂, (π' 0 (initObs o) a).toReal *
                (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') n)) ≤
              ∑ k ∈ Finset.range (n + 1), γ ^ k * (-(1 + δ) * R₁ + M) := by
            intro o
            have ha : ∀ a : A₁' × A₂,
                rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') n ≤
                ∑ k ∈ Finset.range (n + 1), γ ^ k * (-(1 + δ) * R₁ + M) := by
              intro a
              have hrec := ih (piPMF fun i ↦ P₁ (s₁ i) (a.1 i)) (P₂ s₂ a.2)
                (tailPolicy o a (rHist (s₁, s₂) a) π')
                (fun s₁' hs₁' ↦ hBadClosed (s₁ j) (a.1 j) (s₁' j) hbad_s₁
                  ((mem_support_piPMF_iff _ s₁').mp hs₁' j))
              have hr1 : rEval (s₁, s₂) a ≤ -(1 + δ) * R₁ + M := hrBad j s₁ s₂ a hbad_s₁
              rw [Finset.sum_range_succ', pow_zero, one_mul]
              calc
                rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                    (tailPolicy o a (rHist (s₁, s₂) a) π') n
                  ≤ (-(1 + δ) * R₁ + M) +
                      γ * ∑ k ∈ Finset.range n, γ ^ k * (-(1 + δ) * R₁ + M) := by
                      gcongr
                _ = (∑ k ∈ Finset.range n, γ ^ (k + 1) * (-(1 + δ) * R₁ + M)) +
                      (-(1 + δ) * R₁ + M) := by
                      rw [Finset.mul_sum]
                      refine (add_comm _ _).trans (congrArg (· + _)
                        (Finset.sum_congr rfl fun k _ ↦ ?_))
                      rw [pow_succ']
                      ring
            calc
              ∑ a : A₁' × A₂, (π' 0 (initObs o) a).toReal *
                  (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                    (tailPolicy o a (rHist (s₁, s₂) a) π') n)
                ≤ ∑ a : A₁' × A₂, (π' 0 (initObs o) a).toReal *
                    ∑ k ∈ Finset.range (n + 1), γ ^ k * (-(1 + δ) * R₁ + M) :=
                  Finset.sum_le_sum fun a _ ↦
                    mul_le_mul_of_nonneg_left (ha a) ENNReal.toReal_nonneg
              _ = ∑ k ∈ Finset.range (n + 1), γ ^ k * (-(1 + δ) * R₁ + M) := by
                  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
          calc
            ∑ o : O, (Z₂ s₂ o).toReal * ∑ a : A₁' × A₂, (π' 0 (initObs o) a).toReal *
                (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                  (tailPolicy o a (rHist (s₁, s₂) a) π') n)
              ≤ ∑ o : O, (Z₂ s₂ o).toReal *
                  ∑ k ∈ Finset.range (n + 1), γ ^ k * (-(1 + δ) * R₁ + M) :=
                Finset.sum_le_sum fun o _ ↦
                  mul_le_mul_of_nonneg_left (ho o) ENNReal.toReal_nonneg
            _ = ∑ k ∈ Finset.range (n + 1), γ ^ k * (-(1 + δ) * R₁ + M) := by
                rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        · have hb0 : b₁ s₁ = 0 := by simpa [PMF.mem_support_iff] using hs₁
          simp [hb0]
      calc
        ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ s₁ : S₁', (b₁ s₁).toReal *
            ∑ o : O, (Z₂ s₂ o).toReal * ∑ a : A₁' × A₂, (π' 0 (initObs o) a).toReal *
              (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
                (tailPolicy o a (rHist (s₁, s₂) a) π') n)
          ≤ ∑ s₂ : S₂, (b₂ s₂).toReal * ∑ s₁ : S₁', (b₁ s₁).toReal *
              ∑ k ∈ Finset.range (n + 1), γ ^ k * (-(1 + δ) * R₁ + M) :=
            Finset.sum_le_sum fun s₂ _ ↦
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s₁ _ ↦ hterm s₂ s₁)
                ENNReal.toReal_nonneg
        _ = ∑ k ∈ Finset.range (n + 1), γ ^ k * (-(1 + δ) * R₁ + M) := by
            simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hmain : ∀ (n : ℕ) (b₂ : PMF S₂) (π' : RandHistoryPolicy (A₁' × A₂) O),
      evalTruncatedReturn (prodPMF b₀₁' b₂) P rHist rEval Z γ π' n ≤ 0 := by
    intro n
    induction n with
    | zero =>
      intro b₂ π'
      simp
    | succ n ih =>
      intro b₂ π'
      rw [evalTruncatedReturn_succ]
      simp only [Z]
      rw [prodPMF_sum_toReal b₀₁' b₂ fun s₁ s₂ ↦ ∑ o : O, (Z₂ s₂ o).toReal *
        ∑ a : A₁' × A₂, (π' 0 (initObs o) a).toReal *
          (rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
            (tailPolicy o a (rHist (s₁, s₂) a) π') n)]
      refine Finset.sum_nonpos fun s₂ _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_
      rw [sum_swap_coord_obs_act_dep (fun s₁ ↦ (b₀₁' s₁).toReal) (fun o ↦ (Z₂ s₂ o).toReal)
        (fun o a ↦ (π' 0 (initObs o) a).toReal)
        (fun s₁ o a ↦ rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
          (tailPolicy o a (rHist (s₁, s₂) a) π') n)]
      refine Finset.sum_nonpos fun o _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_
      refine Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_
      by_cases ha1 : a.1 = fun _ ↦ a₀
      · rcases a with ⟨a1, a2⟩
        dsimp only at ha1 ⊢
        subst a1
        let tail₀ := tailPolicy o (fun _ ↦ a₀, a2) (rHist (s₁_rep, s₂) (fun _ ↦ a₀, a2)) π'
        have hs1_eq : ∀ s₁ : S₁',
            (b₀₁' s₁).toReal *
              (rEval (s₁, s₂) (fun _ ↦ a₀, a2) +
                γ * evalTruncatedReturn (P (s₁, s₂) (fun _ ↦ a₀, a2)) P rHist rEval Z γ
                  (tailPolicy o (fun _ ↦ a₀, a2) (rHist (s₁, s₂) (fun _ ↦ a₀, a2)) π') n) =
            (b₀₁' s₁).toReal *
              (γ * evalTruncatedReturn (P (s₁, s₂) (fun _ ↦ a₀, a2)) P rHist rEval Z γ
                tail₀ n) := by
          intro s₁
          by_cases hmem : s₁ ∈ b₀₁'.support
          · have hsafe1 : ∀ j, Safe (s₁ j) := fun j ↦
              hSafe₀ (s₁ j) ((mem_support_piPMF_iff _ s₁).mp hmem j)
            dsimp only [tail₀]
            rw [hrSafe s₁ s₂ a2 hsafe1,
              hrHistSafe s₁ s₁_rep s₂ a2 hsafe1 hs₁_rep, zero_add]
          · have hb0 : b₀₁' s₁ = 0 := by simpa [PMF.mem_support_iff] using hmem
            simp [hb0]
        have hbind_eq :
            b₀₁'.bind (fun s₁ ↦ P (s₁, s₂) (fun _ ↦ a₀, a2)) = prodPMF b₀₁' (P₂ s₂ a2) := by
          dsimp only [P, b₀₁']
          exact bind_piPMF_const_right b₀₁ (fun u ↦ P₁ u a₀) (P₂ s₂ a2) hStaySafe
        rw [Finset.sum_congr rfl fun s₁ _ ↦ hs1_eq s₁]
        simp_rw [mul_left_comm, ← Finset.mul_sum]
        rw [← evalTruncatedReturn_bind, hbind_eq]
        exact mul_nonpos_of_nonneg_of_nonpos hγ₀ (ih (P₂ s₂ a2) tail₀)
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : U, a.1 j₀ ≠ a₀ := by
          by_contra hall
          push Not at hall
          exact ha1 (funext hall)
        obtain ⟨goodSet, badSet, hdisj, hcov, hgood, hbad, hbad_p⟩ := hGamble (a.1 j₀) hj₀
        refine piPMF_update_split b₀₁ j₀ goodSet badSet hdisj hcov hgood hbad
          (fun s₁ ↦ rEval (s₁, s₂) a + γ * evalTruncatedReturn (P (s₁, s₂) a) P rHist rEval Z γ
            (tailPolicy o a (rHist (s₁, s₂) a) π') n) ?_
        intro s₁ u v _ _ hv_bad
        have hg1 := hrMax (Function.update s₁ j₀ u, s₂) a
        have hg2 := hgeom_le n (P (Function.update s₁ j₀ u, s₂) a)
          (tailPolicy o a (rHist (Function.update s₁ j₀ u, s₂) a) π') M hrMax
        have hb1 := (hbad_p v hv_bad).2 j₀ (Function.update s₁ j₀ v) s₂ a
          (Function.update_self j₀ v s₁) rfl
        have hb2 := hbad_coord j₀ n
          (piPMF fun i ↦ P₁ (Function.update s₁ j₀ v i) (a.1 i)) (P₂ s₂ a.2)
          (tailPolicy o a (rHist (Function.update s₁ j₀ v, s₂) a) π')
          (fun s₁' hs₁' ↦ (hbad_p v hv_bad).1 (s₁' j₀) (by
            have hmem' := (mem_support_piPMF_iff _ s₁').mp hs₁' j₀
            simpa using hmem'))
        have hcomb_sum :
            (M + γ * ∑ k ∈ Finset.range n, γ ^ k * M) +
              ((-(1 + δ) * R₁ + M) + γ * ∑ k ∈ Finset.range n, γ ^ k * (-(1 + δ) * R₁ + M)) =
            ∑ k ∈ Finset.range (n + 1), γ ^ k * (2 * M - (1 + δ) * R₁) := by
          have hadd :
              (∑ k ∈ Finset.range n, γ * (γ ^ k * M)) +
                (∑ k ∈ Finset.range n, γ * (γ ^ k * (-(1 + δ) * R₁ + M))) =
              ∑ k ∈ Finset.range n, γ ^ (k + 1) * (2 * M - (1 + δ) * R₁) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pow_succ']
            ring
          rw [Finset.sum_range_succ', pow_zero, one_mul, Finset.mul_sum, Finset.mul_sum, ← hadd]
          ring
        have hle0 : (∑ k ∈ Finset.range (n + 1), γ ^ k * (2 * M - (1 + δ) * R₁)) ≤ 0 :=
          Finset.sum_nonpos fun k _ ↦
            mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hγ₀ k) (by linarith)
        linarith [show rEval (Function.update s₁ j₀ u, s₂) a +
            γ * evalTruncatedReturn (P (Function.update s₁ j₀ u, s₂) a) P rHist rEval Z γ
              (tailPolicy o a (rHist (Function.update s₁ j₀ u, s₂) a) π') n ≤
            M + γ * ∑ k ∈ Finset.range n, γ ^ k * M from
          add_le_add hg1 (mul_le_mul_of_nonneg_left hg2 hγ₀),
          show rEval (Function.update s₁ j₀ v, s₂) a +
            γ * evalTruncatedReturn (P (Function.update s₁ j₀ v, s₂) a) P rHist rEval Z γ
              (tailPolicy o a (rHist (Function.update s₁ j₀ v, s₂) a) π') n ≤
            (-(1 + δ) * R₁ + M) + γ * ∑ k ∈ Finset.range n, γ ^ k * (-(1 + δ) * R₁ + M) from
          add_le_add hb1 (mul_le_mul_of_nonneg_left hb2 hγ₀)]
  exact le_of_tendsto_of_tendsto'
    (evalTruncatedReturn_tendsto (prodPMF b₀₁' b₀₂) P rHist rEval Z hγ₀ hγ₁ π)
    tendsto_const_nhds fun n ↦ hmain n b₀₂ π

end Papers.arxiv_2407_07310
