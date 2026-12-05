module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Nian Si, Shengbo
   Wang, "Dynamic Programming-Compatible Uncertainty Sets in Robust Markov Decision Processes",
   arXiv:2411.08435v1, https://arxiv.org/abs/2411.08435v1, DOI:
   https://doi.org/10.1287/moor.2024.0760. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RobustMDP.Compatibility
public import PaperLib.Probability.Decision.RobustMDP.History

/-!
# Trajectory Unrolling, Absorbing Values, and Two-Point Distribution Helpers

Shared trajectory-unrolling equations, absorbing-state value evaluations, two-point and point-mass
probability distributions, and affine compactness/convexity/extremum lemmas used in the Appendix G
initial-state dependence proofs (`Papers/arxiv_2411_08435/InitialStateDependence.lean` and
`Papers/arxiv_2411_08435/FiveStateInitialDependence.lean`).

## Main declarations

- History prefixing & shifting: `Papers.arxiv_2411_08435.consHist`,
  `Papers.arxiv_2411_08435.shiftHistPolicy`,
  `Papers.arxiv_2411_08435.isHistPolicy_shiftHistPolicy`,
  `Papers.arxiv_2411_08435.rmdpHistValue_unroll_stateActionReward`,
  `Papers.arxiv_2411_08435.rmdpHistValue_absorbing_const`.
- Two-point & point-mass distributions: `Papers.arxiv_2411_08435.twoPointDist`,
  `Papers.arxiv_2411_08435.pointMassDist`,
  `Papers.arxiv_2411_08435.isProbDist_twoPointDist`,
  `Papers.arxiv_2411_08435.isProbDist_pointMassDist`,
  `Papers.arxiv_2411_08435.sum_twoPointDist_mul`.
- Extremum & affine set helpers: `Papers.arxiv_2411_08435.csInf_image_eq_of_forall_ge`,
  `Papers.arxiv_2411_08435.csSup_image_eq_of_forall_le`,
  `Papers.arxiv_2411_08435.isCompact_image_Icc_affine`,
  `Papers.arxiv_2411_08435.convex_image_Icc_affine`,
  `Papers.arxiv_2411_08435.nominal_image_eq_hist`.

## Source correspondence

Supports `moor_arxiv.tex` Appendix G
(`\label{app:example discussion}`, lines 1127–1234).
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators
open Finset ProbabilityTheory

/-! ### 1. History Prefixing and One-Step Trajectory Unrolling -/

section TrajectoryUnrolling

/-- Prepend an initial state-action pair `x₀` to a length-`n` history `hbar`. -/
def consHist {α : Type*} {n : ℕ} (x₀ : α) (hbar : Fin n → α) : Fin (n + 1) → α :=
  @Fin.cons n (fun _ ↦ α) x₀ hbar

/-- Unfolding formula for `consHist`. -/
lemma consHist_def {α : Type*} {n : ℕ} (x₀ : α) (hbar : Fin n → α) :
    consHist x₀ hbar = @Fin.cons n (fun _ ↦ α) x₀ hbar := by rfl

/-- Evaluation formula for `consHist`. -/
@[simp, grind =] lemma consHist_apply {α : Type*} {n : ℕ} (x₀ : α) (hbar : Fin n → α)
    (i : Fin (n + 1)) : consHist x₀ hbar i = @Fin.cons n (fun _ ↦ α) x₀ hbar i := by rfl

/-- Prefix commute law `Fin.init (consHist x₀ hbar) = consHist x₀ (Fin.init hbar)`. -/
lemma fin_init_consHist {α : Type*} {n : ℕ} (x₀ : α) (hbar : Fin (n + 1) → α) :
    Fin.init (consHist x₀ hbar) = consHist x₀ (Fin.init hbar) := by
  ext i; refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Last entry of `consHist x₀ hbar` on a nonempty suffix. -/
lemma consHist_last {α : Type*} {n : ℕ} (x₀ : α) (hbar : Fin (n + 1) → α) :
    consHist x₀ hbar (Fin.last (n + 1)) = hbar (Fin.last n) := by
  rw [consHist_apply]; rfl

/-- History-dependent policy shifted by one initial step `(s₀, a₀)`. -/
def shiftHistPolicy {S A : Type*} (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (x₀ : S × A) : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ :=
  fun t h ↦ π (t + 1) (consHist x₀ h.1, h.2)

/-- Unfolding formula for `shiftHistPolicy`. -/
lemma shiftHistPolicy_def {S A : Type*} (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (x₀ : S × A) :
    shiftHistPolicy π x₀ = fun t h ↦ π (t + 1) (consHist x₀ h.1, h.2) := by rfl

/-- Evaluation formula for `shiftHistPolicy`. -/
@[simp, grind =] lemma shiftHistPolicy_apply {S A : Type*}
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) (x₀ : S × A)
    (t : ℕ) (h : (Fin t → S × A) × S) (a : A) :
    shiftHistPolicy π x₀ t h a = π (t + 1) (consHist x₀ h.1, h.2) a := by rfl

/-- Shifting a valid history-dependent policy yields a valid history-dependent policy. -/
theorem isHistPolicy_shiftHistPolicy {S A : Type*} [Fintype A]
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π) (x₀ : S × A) :
    IsHistPolicy (shiftHistPolicy π x₀) :=
  fun t h ↦ hπ (t + 1) (consHist x₀ h.1, h.2)

private lemma rmdpTrajLaw_cons_stationary {S A : Type*} [Fintype S] [DecidableEq S]
    (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ) (P : S → A → S → ℝ) (s₀ : S) :
    ∀ (t : ℕ) (x₀ : S × A) (hbar : Fin t → S × A) (s' : S),
      rmdpTrajLaw π (stationaryHistAdversary P) s₀ (t + 1) (consHist x₀ hbar, s') =
        (if x₀.1 = s₀ then π 0 (Fin.elim0, s₀) x₀.2 else 0) *
          ∑ s₁ : S, P s₀ x₀.2 s₁ *
            rmdpTrajLaw (shiftHistPolicy π x₀) (stationaryHistAdversary P) s₁ t (hbar, s')
  | 0, x₀, hbar, s' => by
      have h0 : Fin.init (consHist x₀ hbar) = (Fin.elim0 : Fin 0 → S × A) := Subsingleton.elim _ _
      rw [rmdpTrajLaw_succ, stationaryHistAdversary_apply]
      dsimp only; rw [h0]; change _ * _ * P x₀.1 x₀.2 s' = _
      simp only [rmdpTrajLaw_zero]
      by_cases hx : x₀.1 = s₀
      · rcases x₀ with ⟨_, a₀⟩; dsimp only at hx ⊢; subst hx; simp [consHist]
      · simp [consHist, hx]
  | t + 1, x₀, hbar, s' => by
      rw [rmdpTrajLaw_succ, stationaryHistAdversary_apply]
      dsimp only; rw [fin_init_consHist, consHist_last,
        rmdpTrajLaw_cons_stationary π P s₀ t x₀ (Fin.init hbar)]
      change ((if x₀.1 = s₀ then π 0 (Fin.elim0, s₀) x₀.2 else 0) *
          ∑ s₁ : S, P s₀ x₀.2 s₁ * rmdpTrajLaw (shiftHistPolicy π x₀)
            (stationaryHistAdversary P) s₁ t (Fin.init hbar, (hbar (Fin.last t)).1)) *
          shiftHistPolicy π x₀ t (Fin.init hbar, (hbar (Fin.last t)).1) (hbar (Fin.last t)).2 *
          P (hbar (Fin.last t)).1 (hbar (Fin.last t)).2 s' = _
      rw [mul_assoc, mul_assoc]; congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [rmdpTrajLaw_succ, stationaryHistAdversary_apply]; ring

private def histConsEquiv (S A : Type*) (t : ℕ) :
    ((S × A) × (Fin t → S × A) × S) ≃ (Fin (t + 1) → S × A) × S where
  toFun x := (consHist x.1 x.2.1, x.2.2)
  invFun h := (h.1 0, (Fin.tail h.1, h.2))
  left_inv x := by rcases x with ⟨x₀, hbar, s'⟩; ext <;> simp [consHist]
  right_inv h := by rcases h with ⟨hbar, s'⟩; simp [consHist]

private lemma rmdpStageExp_succ_stationary {S A : Type*} [Fintype S] [Fintype A]
    (r : S → A → S → ℝ) (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : S → A → S → ℝ) (s₀ : S) (t : ℕ) :
    rmdpStageExp (fun h a s' ↦ r h.2 a s') π (stationaryHistAdversary P) s₀ (t + 1) =
      ∑ a₀ : A, π 0 (Fin.elim0, s₀) a₀ *
        ∑ s₁ : S, P s₀ a₀ s₁ *
          rmdpStageExp (fun h a s' ↦ r h.2 a s') (shiftHistPolicy π (s₀, a₀))
            (stationaryHistAdversary P) s₁ t := by
  classical
  rw [rmdpStageExp_apply, ← Equiv.sum_comp (histConsEquiv S A t), Fintype.sum_prod_type]
  simp only [histConsEquiv, Equiv.coe_fn_mk, rmdpTrajStepLaw_apply, stationaryHistAdversary_apply]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ s : S,
      (∑ a₀ : A, ∑ h : (Fin t → S × A) × S, ∑ a : A, ∑ s' : S,
        rmdpTrajLaw π (stationaryHistAdversary P) s₀ (t + 1) (consHist (s, a₀) h.1, h.2) *
          π (t + 1) (consHist (s, a₀) h.1, h.2) a * P h.2 a s' * r h.2 a s') =
      if s = s₀ then ∑ a₀ : A, π 0 (Fin.elim0, s₀) a₀ * ∑ s₁ : S, P s₀ a₀ s₁ *
        rmdpStageExp (fun h a s' ↦ r h.2 a s') (shiftHistPolicy π (s₀, a₀))
          (stationaryHistAdversary P) s₁ t else 0 := fun s ↦ by
    by_cases hs : s = s₀
    · subst hs; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      simp_rw [rmdpTrajLaw_cons_stationary, rmdpStageExp_apply,
        rmdpTrajStepLaw_apply, stationaryHistAdversary_apply]
      simp only [↓reduceIte]
      have hterm : ∀ (h : (Fin t → S × A) × S) (a : A) (s' : S),
          (π 0 (Fin.elim0, s) a₀ * ∑ s₁ : S, P s a₀ s₁ * rmdpTrajLaw
              (shiftHistPolicy π (s, a₀)) (stationaryHistAdversary P) s₁ t h) *
            π (t + 1) (consHist (s, a₀) h.1, h.2) a * P h.2 a s' * r h.2 a s' =
          π 0 (Fin.elim0, s) a₀ * ∑ s₁ : S, P s a₀ s₁ * (rmdpTrajLaw (shiftHistPolicy π (s, a₀))
            (stationaryHistAdversary P) s₁ t h * shiftHistPolicy π (s, a₀) t h a *
            P h.2 a s' * r h.2 a s') := fun h a s' ↦ by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s₁ _ ↦ by dsimp [shiftHistPolicy]; ring
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      have hswap : ∀ (F : (Fin t → S × A) × S → A → S → S → ℝ),
          (∑ h, ∑ a, ∑ s', ∑ s₁, F h a s' s₁) = ∑ s₁, ∑ h, ∑ a, ∑ s', F h a s' s₁ := fun F ↦ by
        calc (∑ h, ∑ a, ∑ s', ∑ s₁, F h a s' s₁)
            = ∑ h, ∑ a, ∑ s₁, ∑ s', F h a s' s₁ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ h, ∑ s₁, ∑ a, ∑ s', F h a s' s₁ :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s₁, ∑ h, ∑ a, ∑ s', F h a s' s₁ := Finset.sum_comm
      rw [hswap (fun h a s' s₁ ↦ P s a₀ s₁ * (rmdpTrajLaw (shiftHistPolicy π (s, a₀))
        (stationaryHistAdversary P) s₁ t h * shiftHistPolicy π (s, a₀) t h a *
        P h.2 a s' * r h.2 a s'))]
      exact Finset.sum_congr rfl fun s₁ _ ↦ by simp_rw [← Finset.mul_sum]
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun a₀ _ ↦ Finset.sum_eq_zero fun h _ ↦
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun s' _ ↦ ?_
      rw [rmdpTrajLaw_cons_stationary]; simp [hs]
  simp_rw [hrow]; simp

private lemma rmdpStageExp_zero_stationary {S A : Type*} [Fintype S] [Fintype A]
    (r : S → A → S → ℝ) (π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ)
    (P : S → A → S → ℝ) (s₀ : S) :
    rmdpStageExp (fun h a s' ↦ r h.2 a s') π (stationaryHistAdversary P) s₀ 0 =
      ∑ a₀ : A, π 0 (Fin.elim0, s₀) a₀ * ∑ s₁ : S, P s₀ a₀ s₁ * r s₀ a₀ s₁ := by
  classical
  rw [rmdpStageExp_apply, Fintype.sum_prod_type, Finset.univ_unique]
  simp only [Finset.sum_singleton, Subsingleton.elim (default : Fin 0 → S × A) Fin.elim0,
    rmdpTrajStepLaw_apply, rmdpTrajLaw_zero, stationaryHistAdversary_apply]
  rw [Finset.sum_eq_single s₀]
  · simp only [↓reduceIte, one_mul]
    exact Finset.sum_congr rfl fun a₀ _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
  · intro s _ hs; simp [hs]
  · intro h; exact False.elim (h (Finset.mem_univ s₀))

/-- One-step Bellman unrolling of `rmdpHistValue` against a stationary transition kernel `P` for
state-action rewards `stateActionReward r₀`. -/
theorem rmdpHistValue_unroll_stateActionReward {S A : Type*} [Fintype S] [Fintype A]
    (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (s₀ : S) :
    rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s₀ =
      ∑ a₀ : A, π 0 (Fin.elim0, s₀) a₀ *
        (r₀ s₀ a₀ + γ * ∑ s₁ : S, P s₀ a₀ s₁ *
          rmdpHistValue (stateActionReward r₀) γ (shiftHistPolicy π (s₀, a₀))
            (stationaryHistAdversary P) s₁) := by
  have hPH : ∀ t hbar, IsMDPTransitionKernel (stationaryHistAdversary P t hbar) := fun _ _ ↦ hP
  have hsum := summable_rmdpHistSeries (stateActionReward r₀) hγ₀ hγ₁ hπ hPH s₀
  rw [rmdpHistValue_eq_tsum (stateActionReward r₀) hγ₀ hγ₁ hπ hPH s₀, hsum.tsum_eq_zero_add,
    pow_zero, one_mul, rmdpStageExp_zero_stationary]
  have h0 : ∑ a₀ : A, π 0 (Fin.elim0, s₀) a₀ *
      ∑ s₁ : S, P s₀ a₀ s₁ * stateActionReward r₀ s₀ a₀ s₁ =
      ∑ a₀ : A, π 0 (Fin.elim0, s₀) a₀ * r₀ s₀ a₀ :=
    Finset.sum_congr rfl fun a₀ _ ↦ congr_arg (_ * ·)
      (sum_stateActionReward_mul (isMDPTransitionKernel_iff_forall_isProbDist.mp hP s₀ a₀)
        r₀ s₀ a₀)
  have hfun : (fun t : ℕ ↦ γ ^ (t + 1) * rmdpStageExp (fun h a s' ↦ stateActionReward r₀ h.2 a s')
        π (stationaryHistAdversary P) s₀ (t + 1)) =
      fun t : ℕ ↦ ∑ a₀ : A, ∑ s₁ : S, (π 0 (Fin.elim0, s₀) a₀ * γ * P s₀ a₀ s₁) *
        (γ ^ t * rmdpStageExp (fun h a s' ↦ stateActionReward r₀ h.2 a s')
          (shiftHistPolicy π (s₀, a₀)) (stationaryHistAdversary P) s₁ t) := by
    ext t; rw [rmdpStageExp_succ_stationary, pow_succ']; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ by ring
  have hsum1 : ∀ (a₀ : A) (s₁ : S), Summable (fun t : ℕ ↦
      (π 0 (Fin.elim0, s₀) a₀ * γ * P s₀ a₀ s₁) *
        (γ ^ t * rmdpStageExp (fun h a s' ↦ stateActionReward r₀ h.2 a s')
          (shiftHistPolicy π (s₀, a₀)) (stationaryHistAdversary P) s₁ t)) := fun a₀ s₁ ↦
    (summable_rmdpHistSeries (stateActionReward r₀) hγ₀ hγ₁
      (isHistPolicy_shiftHistPolicy hπ (s₀, a₀)) hPH s₁).mul_left _
  rw [h0, hfun, Summable.tsum_finsetSum (fun a₀ _ ↦ summable_sum fun s₁ _ ↦ hsum1 a₀ s₁),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [Summable.tsum_finsetSum (fun s₁ _ ↦ hsum1 a₀ s₁)]
  simp_rw [tsum_mul_left, ← rmdpHistValue_eq_tsum (stateActionReward r₀) hγ₀ hγ₁
    (isHistPolicy_shiftHistPolicy hπ (s₀, a₀)) hPH, Finset.mul_sum]
  calc π 0 (Fin.elim0, s₀) a₀ * r₀ s₀ a₀ +
        ∑ s₁ : S, π 0 (Fin.elim0, s₀) a₀ * γ * P s₀ a₀ s₁ *
          rmdpHistValue (stateActionReward r₀) γ (shiftHistPolicy π (s₀, a₀))
            (stationaryHistAdversary P) s₁
      = π 0 (Fin.elim0, s₀) a₀ * r₀ s₀ a₀ +
          ∑ s₁ : S, π 0 (Fin.elim0, s₀) a₀ * (γ * (P s₀ a₀ s₁ *
            rmdpHistValue (stateActionReward r₀) γ (shiftHistPolicy π (s₀, a₀))
              (stationaryHistAdversary P) s₁)) := by
        congr 1; exact Finset.sum_congr rfl fun s₁ _ ↦ by ring
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]

/-- Closed-form discounted value `c / (1 - γ)` at an absorbing state `s₀` with constant reward `c`.
-/
theorem rmdpHistValue_absorbing_const {S A : Type*} [Fintype S] [Fintype A]
    (r₀ : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {π : ∀ t : ℕ, (Fin t → S × A) × S → A → ℝ} (hπ : IsHistPolicy π)
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {s₀ : S} {c : ℝ} (hloop : ∀ a, P s₀ a s₀ = 1) (hr : ∀ a, r₀ s₀ a = c) :
    rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s₀ = c / (1 - γ) := by
  have hP_zero : ∀ a s', s' ≠ s₀ → P s₀ a s' = 0 := fun a s' hne ↦ by
    classical
    have hp := isMDPTransitionKernel_iff_forall_isProbDist.mp hP s₀ a
    have hsum := hp.sum_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), hloop a] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hp.nonneg x).mp (by linarith) s'
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s'⟩)
  have hPH : ∀ t hbar, IsMDPTransitionKernel (stationaryHistAdversary P t hbar) := fun _ _ ↦ hP
  have htraj : ∀ (t : ℕ) (h : (Fin t → S × A) × S), h.2 ≠ s₀ →
      rmdpTrajLaw π (stationaryHistAdversary P) s₀ t h = 0 := by
    intro t; induction t with
    | zero => intro h hne; exact rmdpTrajLaw_zero_of_ne _ _ hne h.1
    | succ t ih =>
      intro h hne; rw [rmdpTrajLaw_succ, stationaryHistAdversary_apply]
      by_cases hprev : (h.1 (Fin.last t)).1 = s₀
      · rw [hprev, hP_zero _ _ hne, mul_zero]
      · rw [ih _ hprev, zero_mul, zero_mul]
  have hstage : ∀ t : ℕ, rmdpStageExp (fun h a s' ↦ stateActionReward r₀ h.2 a s')
      π (stationaryHistAdversary P) s₀ t = c := fun t ↦ by
    rw [rmdpStageExp_apply]
    have hrow : ∀ h : (Fin t → S × A) × S,
        ∑ a : A, ∑ s' : S, rmdpTrajStepLaw π (stationaryHistAdversary P) s₀ t h a s' *
            stateActionReward r₀ h.2 a s' =
        rmdpTrajLaw π (stationaryHistAdversary P) s₀ t h * c := fun h ↦ by
      by_cases hs : h.2 = s₀
      · simp_rw [stateActionReward_apply, hs, hr, ← Finset.sum_mul,
          sum_rmdpTrajStepLaw_eq hπ hPH s₀ t h]
      · simp [rmdpTrajStepLaw_apply, htraj t h hs]
    simp_rw [hrow, ← Finset.sum_mul, (isProbDist_rmdpTrajLaw hπ hPH s₀ t).sum_eq_one, one_mul]
  rw [rmdpHistValue_eq_tsum (stateActionReward r₀) hγ₀ hγ₁ hπ hPH s₀]
  simp_rw [hstage, tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁]; ring

end TrajectoryUnrolling

/-! ### 2. Two-Point Distributions, Point Masses, and Optimization Helpers -/

section DistributionsAndExtremumHelpers

/-- Two-point distribution placing weight `p` on `x` and `1 - p` on `y`. -/
def twoPointDist {S : Type*} [DecidableEq S] (p : ℝ) (x y s' : S) : ℝ :=
  if s' = x then p else if s' = y then 1 - p else 0

/-- Unfolding formula for `twoPointDist`. -/
lemma twoPointDist_def {S : Type*} [DecidableEq S] (p : ℝ) (x y : S) :
    twoPointDist p x y = fun s' ↦ if s' = x then p else if s' = y then 1 - p else 0 := by rfl

/-- Evaluation formula for `twoPointDist`. -/
@[simp, grind =] lemma twoPointDist_apply {S : Type*} [DecidableEq S] (p : ℝ) (x y s' : S) :
    twoPointDist p x y s' = if s' = x then p else if s' = y then 1 - p else 0 := by rfl

/-- Dirac point-mass distribution supported at `x`. -/
def pointMassDist {S : Type*} [DecidableEq S] (x s' : S) : ℝ :=
  if s' = x then 1 else 0

/-- Unfolding formula for `pointMassDist`. -/
lemma pointMassDist_def {S : Type*} [DecidableEq S] (x : S) :
    pointMassDist x = fun s' ↦ if s' = x then 1 else 0 := by rfl

/-- Evaluation formula for `pointMassDist`. -/
@[simp, grind =] lemma pointMassDist_apply {S : Type*} [DecidableEq S] (x s' : S) :
    pointMassDist x s' = if s' = x then 1 else 0 := by rfl

/-- A two-point distribution on distinct states `x ≠ y` with `p ∈ [0, 1]` is a probability
distribution. -/
lemma isProbDist_twoPointDist {S : Type*} [Fintype S] [DecidableEq S] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {x y : S} (hxy : x ≠ y) :
    IsProbDist (twoPointDist p x y) := by
  rw [isProbDist_iff]
  refine ⟨fun s' ↦ by dsimp [twoPointDist]; split_ifs <;> linarith [hp.1, hp.2], ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  have hrest : ∑ z ∈ (Finset.univ.erase x).erase y, twoPointDist p x y z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      simp [twoPointDist, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1,
        (Finset.mem_erase.mp hz).1]
  rw [hrest]; simp [twoPointDist, hxy.symm]

/-- A Dirac point-mass distribution is a probability distribution. -/
lemma isProbDist_pointMassDist {S : Type*} [Fintype S] [DecidableEq S] (x : S) :
    IsProbDist (pointMassDist x) :=
  isProbDist_iff.mpr ⟨fun s' ↦ by dsimp [pointMassDist]; split_ifs <;> norm_num,
    by simp [pointMassDist]⟩

/-- Expectation of `v` under `twoPointDist p x y` for distinct `x ≠ y`. -/
lemma sum_twoPointDist_mul {S : Type*} [Fintype S] [DecidableEq S] (p : ℝ)
    {x y : S} (hxy : x ≠ y) (v : S → ℝ) :
    ∑ s' : S, twoPointDist p x y s' * v s' = p * v x + (1 - p) * v y := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  have hrest : ∑ z ∈ (Finset.univ.erase x).erase y, twoPointDist p x y z * v z = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      simp [twoPointDist, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1,
        (Finset.mem_erase.mp hz).1]
  rw [hrest]; simp [twoPointDist, hxy.symm]

/-- Affine interpolation identity for `twoPointDist p x y`. -/
lemma twoPointDist_affine {S : Type*} [DecidableEq S] (p : ℝ) (x y s' : S) :
    twoPointDist p x y s' =
      twoPointDist 0 x y s' + p * (twoPointDist 1 x y s' - twoPointDist 0 x y s') := by
  dsimp [twoPointDist]; split_ifs <;> ring

/-- Affine interpolation identity for `twoPointDist (1 - p) x y`. -/
lemma twoPointDist_one_sub_affine {S : Type*} [DecidableEq S] (p : ℝ) (x y s' : S) :
    twoPointDist (1 - p) x y s' =
      twoPointDist 1 x y s' + p * (twoPointDist 0 x y s' - twoPointDist 1 x y s') := by
  dsimp [twoPointDist]; split_ifs <;> ring

/-- If `v ≤ f x` on `s` and `v` is attained in `s`, then `sInf (f '' s) = v`. -/
lemma csInf_image_eq_of_forall_ge {α : Type*} {s : Set α} {f : α → ℝ} {v : ℝ}
    (hge : ∀ x ∈ s, v ≤ f x) (hatt : ∃ x ∈ s, f x = v) : sInf (f '' s) = v := by
  obtain ⟨x₀, hx₀, rfl⟩ := hatt
  exact le_antisymm (csInf_le ⟨f x₀, fun _ ⟨y, hy, h⟩ ↦ h ▸ hge y hy⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ hge y hy)

/-- If `f x ≤ v` on `s` and `v` is attained in `s`, then `sSup (f '' s) = v`. -/
lemma csSup_image_eq_of_forall_le {α : Type*} {s : Set α} {f : α → ℝ} {v : ℝ}
    (hle : ∀ x ∈ s, f x ≤ v) (hatt : ∃ x ∈ s, f x = v) : sSup (f '' s) = v := by
  obtain ⟨x₀, hx₀, rfl⟩ := hatt
  exact le_antisymm (csSup_le ⟨f x₀, x₀, hx₀, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ hle y hy)
    (le_csSup ⟨f x₀, fun _ ⟨y, hy, h⟩ ↦ h ▸ hle y hy⟩ ⟨x₀, hx₀, rfl⟩)

/-- Compactness of a 1-parameter affine image of `[0, 1]`. -/
lemma isCompact_image_Icc_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (K : ℝ → E) (haff : ∀ p : ℝ, K p = K 0 + p • (K 1 - K 0)) :
    IsCompact (K '' Set.Icc (0 : ℝ) 1) := by
  have hcont : Continuous K := by
    rw [funext haff]; exact continuous_const.add (continuous_id.smul continuous_const)
  exact isCompact_Icc.image hcont

/-- Convexity of a 1-parameter affine image of `[0, 1]`. -/
lemma convex_image_Icc_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℝ → E) (haff : ∀ p : ℝ, K p = K 0 + p • (K 1 - K 0)) :
    Convex ℝ (K '' Set.Icc (0 : ℝ) 1) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
  refine ⟨a * p₁ + b * p₂, convex_Icc (0 : ℝ) 1 hp₁ hp₂ ha hb hab, ?_⟩
  have hk : a • K 0 + b • K 0 = K 0 := by rw [← add_smul, hab, one_smul]
  rw [haff (a * p₁ + b * p₂), haff p₁, haff p₂, smul_add, smul_add, add_add_add_comm, hk,
    smul_smul, smul_smul, ← add_smul]

/-- Image equivalence rewriting stationary `rmdpNominalValue` into `rmdpHistValue`. -/
lemma nominal_image_eq_hist {S A : Type*} [Fintype S] [Fintype A]
    (r₀ : S → A → ℝ) (γ : ℝ) (π : S → A → ℝ) (s : S) (Ps : Set (S → A → S → ℝ)) :
    (fun P ↦ rmdpNominalValue (stateActionReward r₀) γ π P s) '' Ps =
      (fun P ↦ rmdpHistValue (stateActionReward r₀) γ (stationaryHistPolicy π)
        (stationaryHistAdversary P) s) '' Ps := by
  ext y; simp [rmdpHistValue_stationary]

end DistributionsAndExtremumHelpers

end Papers.arxiv_2411_08435
