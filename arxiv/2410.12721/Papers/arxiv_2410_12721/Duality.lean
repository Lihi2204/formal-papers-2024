module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deven Mithal, Lorenzo Orecchia, "Geometry
   and Duality of Alternating Markov Chains", arXiv:2410.12721,
   https://arxiv.org/abs/2410.12721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12721.Denormalization

/-!
# Alternating Projections and Primal-Dual Entropy Duality

This module formalizes Section 1.2 (Theorem 1.7 and Theorem 1.8) and Section 2.4 of Deven Mithal
and Lorenzo Orecchia, *Geometry and Duality of Alternating Markov Chains* (`arXiv:2410.12721`):

* Log-likelihood trajectory $\ell_t := \nabla H(\pi_t) = \log \pi_t$ (`paper.tex:450-453`).
* **Theorem 1.7 (`thm-alt-proj`, `paper.tex:256-267`, proved at `paper.tex:456-487`)**:
  Characterization of the half-steps $(\pi_t)_{t \ge t_0}$ as alternating $\mathrm{RKL}$-projections
  onto $S_1$ and $S_2$ (derived via Proposition 2.5, `discreteKLDiv_chain_rule_X` and
  `discreteKLDiv_chain_rule_Y`), and of their log-likelihoods $(\ell_t)_{t \ge t_0}$ as alternating
  $B_{H^*}$-Bregman projections onto $\log \widetilde{S}_1$ and $\log \widetilde{S}_2$ (derived via
  Proposition 2.6).
* **Theorem 1.8 (`thm-duality`, `paper.tex:282-294`, proved at `paper.tex:491-499`)**:
  - Pythagorean relation (`eq-pythagorean-brief`, `paper.tex:285`):
    $D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_t) = D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_{t+1}) +
    D_{\mathrm{RKL}}(\pi_{t+1}, \pi_t)$ for all $t \ge t_0$, derived via Proposition 2.4
    (`pythagorean_eq_of_isBregmanProjection_affine`), Lemma 2.7
    (`logDenormalize_S1_eq_affineSubspace`, `logDenormalize_S2_eq_affineSubspace`), and
    Theorem 1.7.
  - Monotonicity of $(D_{\mathrm{KL}}(\pi_t, \pi_{\mathrm{ES}}))_{t \ge t_0}$ (`paper.tex:287`).
  - Equivalent primal-dual entropy decay (`paper.tex:288-293`): for all even $t \ge t_0$,
    $D_{\mathrm{RKL}}(\mu_{\mathrm{ES}}, \mu_t) \ge D_{\mathrm{RKL}}(\mu_{\mathrm{ES}}, \mu_{t+1})
    \ge D_{\mathrm{RKL}}(\nu_{\mathrm{ES}}, \nu_{t+1}) \ge
    D_{\mathrm{RKL}}(\nu_{\mathrm{ES}}, \nu_{t+2}) \ge
    D_{\mathrm{RKL}}(\mu_{\mathrm{ES}}, \mu_{t+2})$.
* Counterexample and repaired theorems for the introductory display parity (`piSeqIntro`,
  `paper.tex:147-150`), and concrete non-vacuity witnesses on a two-state Edwards-Sokal chain.
-/

public section

namespace Papers.arxiv_2410_12721

open Filter Set Finset ProbabilityTheory InformationTheory VariationalAnalysis
open PaperLib.Optimization
open scoped Topology

variable {X Y : Type*}

namespace AlternatingMarkovChain

variable [Fintype X] [DecidableEq X] [Fintype Y] (M : AlternatingMarkovChain X Y)

/-! ### Log-Likelihood Trajectory and Membership in $S_1, S_2$ -/

/-- Log-likelihood $\ell_t := \log \pi_t \in \mathbb{R}^{\mathcal{T}}$ of the product chain
distribution at half-step $t$. -/
noncomputable def ellSeq (π₀ : X × Y → ℝ) (t : ℕ) : EuclideanSpace ℝ M.SupportType :=
  logVec (M.piSeqT π₀ t)

lemma ellSeq_def (π₀ : X × Y → ℝ) (t : ℕ) :
    M.ellSeq π₀ t = logVec (M.piSeqT π₀ t) := by rfl

@[simp]
lemma ellSeq_apply (π₀ : X × Y → ℝ) (t : ℕ) (τ : M.SupportType) :
    M.ellSeq π₀ t τ = Real.log (M.piSeq π₀ t τ.1) := by
  rw [ellSeq_def, logVec_apply, piSeqT_apply]

/-- Log-likelihood $\log \pi_{\mathrm{ES}} \in \mathbb{R}^{\mathcal{T}}$ of the generalized
Edwards-Sokal measure. -/
noncomputable def ellES : EuclideanSpace ℝ M.SupportType :=
  logVec M.piEST

lemma ellES_def : M.ellES = logVec M.piEST := by rfl

@[simp]
lemma ellES_apply (τ : M.SupportType) :
    M.ellES τ = Real.log (M.piES τ.1) := by
  rw [ellES_def, logVec_apply, piEST_apply]

theorem ellES_mem_logDenormalize_S1 : M.ellES ∈ logDenormalize M.S1 := by
  rw [mem_logDenormalize_iff]
  exact ⟨M.piEST, self_subset_denormalize M.S1 M.piEST_mem_S1, rfl⟩

theorem ellES_mem_logDenormalize_S2 : M.ellES ∈ logDenormalize M.S2 := by
  rw [mem_logDenormalize_iff]
  exact ⟨M.piEST, self_subset_denormalize M.S2 M.piEST_mem_S2, rfl⟩

theorem ellSeq_eq_gradient_entropyHEReal {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) :
    M.ellSeq π₀ t =
      gradient (fun z : EuclideanSpace ℝ M.SupportType ↦ (entropyHEReal z).toReal)
        (M.piSeqT π₀ t) :=
  (gradient_entropyHEReal (openSimplex_subset_posOrthant (M.piSeqT_mem_openSimplex hπ₀ ht))).symm

theorem expVec_ellSeq {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) :
    expVec (M.ellSeq π₀ t) = M.piSeqT π₀ t :=
  expVec_logVec (openSimplex_subset_posOrthant (M.piSeqT_mem_openSimplex hπ₀ ht))

theorem piSeqT_succ_mem_S1_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t) :
    M.piSeqT π₀ (t + 1) ∈ M.S1 := by
  have ht1 : M.burnInTime ≤ t + 1 := Nat.le_succ_of_le ht
  rw [mem_S1_iff]
  refine ⟨M.piSeqT_mem_openSimplex hπ₀ ht1, fun τ ↦ ?_⟩
  rw [M.extendFromT_piSeqT hπ₀ ht1, piSeqT_apply, M.piSeq_succ_of_even π₀ hev,
    marginalX_resampleYGivenX M.hP_yx, resampleYGivenX_apply]

theorem piSeqT_succ_mem_S2_of_odd {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hodd : Odd t) :
    M.piSeqT π₀ (t + 1) ∈ M.S2 := by
  have ht1 : M.burnInTime ≤ t + 1 := Nat.le_succ_of_le ht
  rw [mem_S2_iff]
  refine ⟨M.piSeqT_mem_openSimplex hπ₀ ht1, fun τ ↦ ?_⟩
  rw [M.extendFromT_piSeqT hπ₀ ht1, piSeqT_apply, M.piSeq_succ_of_odd π₀ hodd,
    marginalY_resampleXGivenY M.hP_xy, resampleXGivenY_apply]

theorem ellSeq_succ_mem_logDenormalize_S1_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t) :
    M.ellSeq π₀ (t + 1) ∈ logDenormalize M.S1 := by
  rw [mem_logDenormalize_iff]
  exact ⟨M.piSeqT π₀ (t + 1),
    self_subset_denormalize M.S1 (M.piSeqT_succ_mem_S1_of_even hπ₀ ht hev), rfl⟩

theorem ellSeq_succ_mem_logDenormalize_S2_of_odd {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hodd : Odd t) :
    M.ellSeq π₀ (t + 1) ∈ logDenormalize M.S2 := by
  rw [mem_logDenormalize_iff]
  exact ⟨M.piSeqT π₀ (t + 1),
    self_subset_denormalize M.S2 (M.piSeqT_succ_mem_S2_of_odd hπ₀ ht hodd), rfl⟩

/-! ### Chain-Rule Decomposition of $D_{\mathrm{RKL}}$ over $S_1$ and $S_2$ -/

theorem marginalX_extendFromT_pos_of_mem_openSimplex {q : EuclideanSpace ℝ M.SupportType}
    (hq : q ∈ OpenSimplex M.SupportType) (x : X) :
    0 < marginalX (M.extendFromT q) x := by
  have hprob := M.isProbDist_extendFromT_of_mem_openSimplex hq
  have hsupp : suppDist (M.extendFromT q) = M.supportT := by
    ext xy
    by_cases h : xy ∈ M.supportT
    · simp [h, pos_of_mem_openSimplex hq ⟨xy, h⟩]
    · simp [h]
  exact M.marginalX_pos_of_suppDist_eq_supportT hprob.nonneg hsupp x

theorem marginalY_extendFromT_pos_of_mem_openSimplex {q : EuclideanSpace ℝ M.SupportType}
    (hq : q ∈ OpenSimplex M.SupportType) (y : Y) :
    0 < marginalY (M.extendFromT q) y := by
  have hprob := M.isProbDist_extendFromT_of_mem_openSimplex hq
  have hsupp : suppDist (M.extendFromT q) = M.supportT := by
    ext xy
    by_cases h : xy ∈ M.supportT
    · simp [h, pos_of_mem_openSimplex hq ⟨xy, h⟩]
    · simp [h]
  exact M.marginalY_pos_of_suppDist_eq_supportT hprob.nonneg hsupp y

/-- For any $q \in \mathcal{P}(\mathcal{T})$ and $p \in S_1$, the reverse KL divergence decomposes
via the KL chain rule as $D_{\mathrm{RKL}}(p, q) = D_{\mathrm{KL}}(q_{\mathcal{X}},
p_{\mathcal{X}}) + D_{\mathrm{RKL}}(q', q)$, where $q'$ is the $y|x$-resampled distribution. -/
theorem rklDivReal_eq_discreteKLDiv_marginalX_add_rklDivReal_resampleYGivenX
    {q p : EuclideanSpace ℝ M.SupportType} (hq : q ∈ OpenSimplex M.SupportType) (hp : p ∈ M.S1) :
    rklDivReal (⇑p) (⇑q) =
      discreteKLDiv (marginalX (M.extendFromT q)) (marginalX (M.extendFromT p)) +
        rklDivReal (⇑(M.restrictToT (resampleYGivenX M.P_yx (M.extendFromT q)))) (⇑q) := by
  set Q : X × Y → ℝ := M.extendFromT q
  set P : X × Y → ℝ := M.extendFromT p
  set Q' : X × Y → ℝ := resampleYGivenX M.P_yx Q
  have hQ_prob : IsProbDist Q := M.isProbDist_extendFromT_of_mem_openSimplex hq
  have hP_prob : IsProbDist P :=
    M.isProbDist_extendFromT_of_mem_openSimplex (M.S1_subset_openSimplex hp)
  have hQ'_prob : IsProbDist Q' := isProbDist_resampleYGivenX M.hP_yx hQ_prob
  have hμq_pos : ∀ x : X, 0 < marginalX Q x := M.marginalX_extendFromT_pos_of_mem_openSimplex hq
  have hμp_pos : ∀ x : X, 0 < marginalX P x :=
    M.marginalX_extendFromT_pos_of_mem_openSimplex (M.S1_subset_openSimplex hp)
  have hsupp_QP : suppDist Q ⊆ suppDist P := fun xy hxy ↦ by
    rw [mem_suppDist_iff] at hxy ⊢
    by_cases hmem : xy ∈ M.supportT
    · dsimp only [P]
      rw [M.extendFromT_apply_of_mem p hmem]
      exact pos_of_mem_openSimplex (M.S1_subset_openSimplex hp) ⟨xy, hmem⟩
    · exfalso
      dsimp only [Q] at hxy
      rw [M.extendFromT_apply_of_not_mem q hmem] at hxy
      exact lt_irrefl 0 hxy
  have hsupp_QQ' : suppDist Q ⊆ suppDist Q' := fun xy hxy ↦ by
    rw [mem_suppDist_iff] at hxy ⊢
    by_cases hmem : xy ∈ M.supportT
    · simp only [Q', resampleYGivenX_apply]
      exact mul_pos ((M.mem_supportT_iff_P_yx_pos xy.1 xy.2).mp hmem) (hμq_pos xy.1)
    · exfalso
      dsimp only [Q] at hxy
      rw [M.extendFromT_apply_of_not_mem q hmem] at hxy
      exact lt_irrefl 0 hxy
  have hchain_P := discreteKLDiv_chain_rule_X hQ_prob.nonneg hP_prob.nonneg hsupp_QP
  have hchain_Q' := discreteKLDiv_chain_rule_X hQ_prob.nonneg hQ'_prob.nonneg hsupp_QQ'
  have hmarg_Q' : marginalX Q' = marginalX Q := marginalX_resampleYGivenX M.hP_yx Q
  have hcond_eq : ∀ x : X, condYGivenX P x = condYGivenX Q' x := fun x ↦ by
    ext y
    simp only [condYGivenX_apply, hmarg_Q', Q', resampleYGivenX_apply]
    dsimp only [P]
    rw [M.extendFromT_eq_P_yx_mul_marginalX_of_mem_S1 hp x y,
      mul_div_cancel_right₀ _ (hμp_pos x).ne', mul_div_cancel_right₀ _ (hμq_pos x).ne']
  have hcond_kl : condKLDivYGivenX Q P = condKLDivYGivenX Q Q' := by
    rw [condKLDivYGivenX_def, condKLDivYGivenX_def]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hcond_eq x]
  have hQ_rkl_P : rklDivReal (⇑p) (⇑q) = discreteKLDiv Q P := by
    rw [rklDivReal_def, ← M.restrictToT_extendFromT q, ← M.restrictToT_extendFromT p,
      M.discreteKLDiv_restrictToT (fun _ h ↦ M.extendFromT_apply_of_not_mem q h)]
  have hQ_rkl_Q' : rklDivReal (⇑(M.restrictToT Q')) (⇑q) = discreteKLDiv Q Q' := by
    rw [rklDivReal_def, ← M.restrictToT_extendFromT q,
      M.discreteKLDiv_restrictToT (fun _ h ↦ M.extendFromT_apply_of_not_mem q h)]
  rw [hQ_rkl_P, hQ_rkl_Q', hchain_P, hchain_Q', hmarg_Q', discreteKLDiv_self, zero_add, hcond_kl]

/-- Symmetrically, for any $q \in \mathcal{P}(\mathcal{T})$ and $p \in S_2$,
$D_{\mathrm{RKL}}(p, q) = D_{\mathrm{KL}}(q_{\mathcal{Y}}, p_{\mathcal{Y}}) +
D_{\mathrm{RKL}}(q', q)$, where $q'$ is the $x|y$-resampled distribution. -/
theorem rklDivReal_eq_discreteKLDiv_marginalY_add_rklDivReal_resampleXGivenY
    {q p : EuclideanSpace ℝ M.SupportType} (hq : q ∈ OpenSimplex M.SupportType) (hp : p ∈ M.S2) :
    rklDivReal (⇑p) (⇑q) =
      discreteKLDiv (marginalY (M.extendFromT q)) (marginalY (M.extendFromT p)) +
        rklDivReal (⇑(M.restrictToT (resampleXGivenY M.P_xy (M.extendFromT q)))) (⇑q) := by
  set Q : X × Y → ℝ := M.extendFromT q
  set P : X × Y → ℝ := M.extendFromT p
  set Q' : X × Y → ℝ := resampleXGivenY M.P_xy Q
  have hQ_prob : IsProbDist Q := M.isProbDist_extendFromT_of_mem_openSimplex hq
  have hP_prob : IsProbDist P :=
    M.isProbDist_extendFromT_of_mem_openSimplex (M.S2_subset_openSimplex hp)
  have hQ'_prob : IsProbDist Q' := isProbDist_resampleXGivenY M.hP_xy hQ_prob
  have hνq_pos : ∀ y : Y, 0 < marginalY Q y := M.marginalY_extendFromT_pos_of_mem_openSimplex hq
  have hνp_pos : ∀ y : Y, 0 < marginalY P y :=
    M.marginalY_extendFromT_pos_of_mem_openSimplex (M.S2_subset_openSimplex hp)
  have hsupp_QP : suppDist Q ⊆ suppDist P := fun xy hxy ↦ by
    rw [mem_suppDist_iff] at hxy ⊢
    by_cases hmem : xy ∈ M.supportT
    · dsimp only [P]
      rw [M.extendFromT_apply_of_mem p hmem]
      exact pos_of_mem_openSimplex (M.S2_subset_openSimplex hp) ⟨xy, hmem⟩
    · exfalso
      dsimp only [Q] at hxy
      rw [M.extendFromT_apply_of_not_mem q hmem] at hxy
      exact lt_irrefl 0 hxy
  have hsupp_QQ' : suppDist Q ⊆ suppDist Q' := fun xy hxy ↦ by
    rw [mem_suppDist_iff] at hxy ⊢
    by_cases hmem : xy ∈ M.supportT
    · simp only [Q', resampleXGivenY_apply]
      exact mul_pos ((M.mem_supportT_iff_P_xy_pos xy.1 xy.2).mp hmem) (hνq_pos xy.2)
    · exfalso
      dsimp only [Q] at hxy
      rw [M.extendFromT_apply_of_not_mem q hmem] at hxy
      exact lt_irrefl 0 hxy
  have hchain_P := discreteKLDiv_chain_rule_Y hQ_prob.nonneg hP_prob.nonneg hsupp_QP
  have hchain_Q' := discreteKLDiv_chain_rule_Y hQ_prob.nonneg hQ'_prob.nonneg hsupp_QQ'
  have hmarg_Q' : marginalY Q' = marginalY Q := marginalY_resampleXGivenY M.hP_xy Q
  have hcond_eq : ∀ y : Y, condXGivenY P y = condXGivenY Q' y := fun y ↦ by
    ext x
    simp only [condXGivenY_apply, hmarg_Q', Q', resampleXGivenY_apply]
    dsimp only [P]
    rw [M.extendFromT_eq_P_xy_mul_marginalY_of_mem_S2 hp x y,
      mul_div_cancel_right₀ _ (hνp_pos y).ne', mul_div_cancel_right₀ _ (hνq_pos y).ne']
  have hcond_kl : condKLDivXGivenY Q P = condKLDivXGivenY Q Q' := by
    rw [condKLDivXGivenY_def, condKLDivXGivenY_def]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hcond_eq y]
  have hQ_rkl_P : rklDivReal (⇑p) (⇑q) = discreteKLDiv Q P := by
    rw [rklDivReal_def, ← M.restrictToT_extendFromT q, ← M.restrictToT_extendFromT p,
      M.discreteKLDiv_restrictToT (fun _ h ↦ M.extendFromT_apply_of_not_mem q h)]
  have hQ_rkl_Q' : rklDivReal (⇑(M.restrictToT Q')) (⇑q) = discreteKLDiv Q Q' := by
    rw [rklDivReal_def, ← M.restrictToT_extendFromT q,
      M.discreteKLDiv_restrictToT (fun _ h ↦ M.extendFromT_apply_of_not_mem q h)]
  rw [hQ_rkl_P, hQ_rkl_Q', hchain_P, hchain_Q', hmarg_Q', discreteKLDiv_self, zero_add, hcond_kl]

/-! ### Theorem 1.7 (`thm-alt-proj`): Alternating Projection Characterization -/

/-- Chain-rule decomposition at an even half-step $t \ge t_0$: for all $\pi \in S_1$,
$D_{\mathrm{RKL}}(\pi, \pi_t) = D_{\mathrm{KL}}(\mu_t, \pi_{\mathcal{X}}) +
D_{\mathrm{RKL}}(\pi_{t+1}, \pi_t)$. -/
theorem rklDivReal_piSeqT_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t) {p : EuclideanSpace ℝ M.SupportType}
    (hp : p ∈ M.S1) :
    rklDivReal (⇑p) (⇑(M.piSeqT π₀ t)) =
      discreteKLDiv (M.muSeq π₀ t) (marginalX (M.extendFromT p)) +
        rklDivReal (⇑(M.piSeqT π₀ (t + 1))) (⇑(M.piSeqT π₀ t)) := by
  have h := M.rklDivReal_eq_discreteKLDiv_marginalX_add_rklDivReal_resampleYGivenX
    (M.piSeqT_mem_openSimplex hπ₀ ht) hp
  rw [M.extendFromT_piSeqT hπ₀ ht, ← muSeq_def, ← M.piSeq_succ_of_even π₀ hev,
    ← M.piSeqT_def] at h
  exact h

/-- Chain-rule decomposition at an odd half-step $t \ge t_0$: for all $\pi \in S_2$,
$D_{\mathrm{RKL}}(\pi, \pi_t) = D_{\mathrm{KL}}(\nu_t, \pi_{\mathcal{Y}}) +
D_{\mathrm{RKL}}(\pi_{t+1}, \pi_t)$. -/
theorem rklDivReal_piSeqT_of_odd {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hodd : Odd t) {p : EuclideanSpace ℝ M.SupportType}
    (hp : p ∈ M.S2) :
    rklDivReal (⇑p) (⇑(M.piSeqT π₀ t)) =
      discreteKLDiv (M.nuSeq π₀ t) (marginalY (M.extendFromT p)) +
        rklDivReal (⇑(M.piSeqT π₀ (t + 1))) (⇑(M.piSeqT π₀ t)) := by
  have h := M.rklDivReal_eq_discreteKLDiv_marginalY_add_rklDivReal_resampleXGivenY
    (M.piSeqT_mem_openSimplex hπ₀ ht) hp
  rw [M.extendFromT_piSeqT hπ₀ ht, ← nuSeq_def, ← M.piSeq_succ_of_odd π₀ hodd,
    ← M.piSeqT_def] at h
  exact h

/-- For an even half-step $t \ge t_0$, $\pi_{t+1}$ minimizes $D_{\mathrm{RKL}}(\pi, \pi_t)$
over $\pi \in S_1$. -/
theorem rklDivReal_piSeqT_succ_le_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t) {p : EuclideanSpace ℝ M.SupportType}
    (hp : p ∈ M.S1) :
    rklDivReal (⇑(M.piSeqT π₀ (t + 1))) (⇑(M.piSeqT π₀ t)) ≤
      rklDivReal (⇑p) (⇑(M.piSeqT π₀ t)) := by
  rw [M.rklDivReal_piSeqT_of_even hπ₀ ht hev hp]
  have hp_simp := M.S1_subset_openSimplex hp
  have hμt : IsProbDist (M.muSeq π₀ t) := M.isProbDist_muSeq hπ₀ t
  have hμp : IsProbDist (marginalX (M.extendFromT p)) :=
    isProbDist_marginalX (M.isProbDist_extendFromT_of_mem_openSimplex hp_simp)
  have hsupp : suppDist (M.muSeq π₀ t) ⊆ suppDist (marginalX (M.extendFromT p)) := fun x _ ↦
    (mem_suppDist_iff _ x).mpr (M.marginalX_extendFromT_pos_of_mem_openSimplex hp_simp x)
  have hkl : 0 ≤ discreteKLDiv (M.muSeq π₀ t) (marginalX (M.extendFromT p)) :=
    discreteKLDiv_nonneg_of_isProbDist hμt hμp hsupp
  linarith

/-- Uniqueness of the even-step $\mathrm{RKL}$ minimizer over $S_1$. -/
theorem rklDivReal_eq_piSeqT_succ_iff_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t) {p : EuclideanSpace ℝ M.SupportType}
    (hp : p ∈ M.S1) :
    rklDivReal (⇑p) (⇑(M.piSeqT π₀ t)) =
      rklDivReal (⇑(M.piSeqT π₀ (t + 1))) (⇑(M.piSeqT π₀ t)) ↔
      p = M.piSeqT π₀ (t + 1) := by
  rw [M.rklDivReal_piSeqT_of_even hπ₀ ht hev hp, add_eq_right]
  have hp_simp := M.S1_subset_openSimplex hp
  have hμt : IsProbDist (M.muSeq π₀ t) := M.isProbDist_muSeq hπ₀ t
  have hμp : IsProbDist (marginalX (M.extendFromT p)) :=
    isProbDist_marginalX (M.isProbDist_extendFromT_of_mem_openSimplex hp_simp)
  have hsupp : suppDist (M.muSeq π₀ t) ⊆ suppDist (marginalX (M.extendFromT p)) := fun x _ ↦
    (mem_suppDist_iff _ x).mpr (M.marginalX_extendFromT_pos_of_mem_openSimplex hp_simp x)
  rw [discreteKLDiv_eq_zero_iff hμt hμp hsupp]
  constructor
  · intro hμ_eq
    ext τ
    rw [M.eq_P_yx_mul_marginalX_of_mem_S1 hp τ, ← hμ_eq, piSeqT_apply,
      M.piSeq_succ_of_even π₀ hev, resampleYGivenX_apply, muSeq_apply]
  · rintro rfl
    have ht1 : M.burnInTime ≤ t + 1 := Nat.le_succ_of_le ht
    rw [M.extendFromT_piSeqT hπ₀ ht1, ← muSeq_def, M.muSeq_succ_of_even π₀ hev]

/-- For an odd half-step $t \ge t_0$, $\pi_{t+1}$ minimizes $D_{\mathrm{RKL}}(\pi, \pi_t)$
over $\pi \in S_2$. -/
theorem rklDivReal_piSeqT_succ_le_of_odd {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hodd : Odd t) {p : EuclideanSpace ℝ M.SupportType}
    (hp : p ∈ M.S2) :
    rklDivReal (⇑(M.piSeqT π₀ (t + 1))) (⇑(M.piSeqT π₀ t)) ≤
      rklDivReal (⇑p) (⇑(M.piSeqT π₀ t)) := by
  rw [M.rklDivReal_piSeqT_of_odd hπ₀ ht hodd hp]
  have hp_simp := M.S2_subset_openSimplex hp
  have hνt : IsProbDist (M.nuSeq π₀ t) := M.isProbDist_nuSeq hπ₀ t
  have hνp : IsProbDist (marginalY (M.extendFromT p)) :=
    isProbDist_marginalY (M.isProbDist_extendFromT_of_mem_openSimplex hp_simp)
  have hsupp : suppDist (M.nuSeq π₀ t) ⊆ suppDist (marginalY (M.extendFromT p)) := fun y _ ↦
    (mem_suppDist_iff _ y).mpr (M.marginalY_extendFromT_pos_of_mem_openSimplex hp_simp y)
  have hkl : 0 ≤ discreteKLDiv (M.nuSeq π₀ t) (marginalY (M.extendFromT p)) :=
    discreteKLDiv_nonneg_of_isProbDist hνt hνp hsupp
  linarith

/-- Uniqueness of the odd-step $\mathrm{RKL}$ minimizer over $S_2$. -/
theorem rklDivReal_eq_piSeqT_succ_iff_of_odd {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hodd : Odd t) {p : EuclideanSpace ℝ M.SupportType}
    (hp : p ∈ M.S2) :
    rklDivReal (⇑p) (⇑(M.piSeqT π₀ t)) =
      rklDivReal (⇑(M.piSeqT π₀ (t + 1))) (⇑(M.piSeqT π₀ t)) ↔
      p = M.piSeqT π₀ (t + 1) := by
  rw [M.rklDivReal_piSeqT_of_odd hπ₀ ht hodd hp, add_eq_right]
  have hp_simp := M.S2_subset_openSimplex hp
  have hνt : IsProbDist (M.nuSeq π₀ t) := M.isProbDist_nuSeq hπ₀ t
  have hνp : IsProbDist (marginalY (M.extendFromT p)) :=
    isProbDist_marginalY (M.isProbDist_extendFromT_of_mem_openSimplex hp_simp)
  have hsupp : suppDist (M.nuSeq π₀ t) ⊆ suppDist (marginalY (M.extendFromT p)) := fun y _ ↦
    (mem_suppDist_iff _ y).mpr (M.marginalY_extendFromT_pos_of_mem_openSimplex hp_simp y)
  rw [discreteKLDiv_eq_zero_iff hνt hνp hsupp]
  constructor
  · intro hν_eq
    ext τ
    rw [M.eq_P_xy_mul_marginalY_of_mem_S2 hp τ, ← hν_eq, piSeqT_apply,
      M.piSeq_succ_of_odd π₀ hodd, resampleXGivenY_apply, nuSeq_apply]
  · rintro rfl
    have ht1 : M.burnInTime ≤ t + 1 := Nat.le_succ_of_le ht
    rw [M.extendFromT_piSeqT hπ₀ ht1, ← nuSeq_def, M.nuSeq_succ_of_odd π₀ hodd]

/-- Decomposition of $B_{H^*}(\ell, \ell_t)$ for $\ell \in \log \widetilde{S}_1$ and $t \ge t_0$
even. -/
theorem erealBregmanDiv_dualEntropyEReal_ellSeq_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t)
    {ℓ : EuclideanSpace ℝ M.SupportType} (hℓ : ℓ ∈ logDenormalize M.S1) :
    erealBregmanDiv dualEntropyEReal ℓ (M.ellSeq π₀ t) =
      erealBregmanDiv scalarEntropyEReal 1 (totalMass (expVec ℓ)) +
        discreteKLDiv (M.muSeq π₀ t)
          (marginalX (M.extendFromT ((totalMass (expVec ℓ))⁻¹ • expVec ℓ))) +
        erealBregmanDiv dualEntropyEReal (M.ellSeq π₀ (t + 1)) (M.ellSeq π₀ t) := by
  have hπt : M.piSeqT π₀ t ∈ OpenSimplex M.SupportType := M.piSeqT_mem_openSimplex hπ₀ ht
  have hπt1 : M.piSeqT π₀ (t + 1) ∈ OpenSimplex M.SupportType :=
    M.piSeqT_mem_openSimplex hπ₀ (Nat.le_succ_of_le ht)
  have hexp_denorm : expVec ℓ ∈ denormalize M.S1 :=
    (mem_logDenormalize_iff_expVec_mem M.S1_subset_openSimplex).mp hℓ
  have hp_mem : (totalMass (expVec ℓ))⁻¹ • expVec ℓ ∈ M.S1 :=
    ((mem_denormalize_iff_of_subset_openSimplex M.S1_subset_openSimplex).mp hexp_denorm).2
  rw [erealBregmanDiv_dualEntropyEReal_eq_entropyHEReal, M.expVec_ellSeq hπ₀ ht,
    erealBregmanDiv_entropyHEReal_eq_scalar_add_discreteKLDiv
      (openSimplex_subset_posOrthant hπt) (expVec_mem_posOrthant ℓ),
    totalMass_of_mem_openSimplex hπt, inv_one, one_smul, one_mul, ← rklDivReal_def,
    M.rklDivReal_piSeqT_of_even hπ₀ ht hev hp_mem,
    rklDivReal_eq_erealBregmanDiv_dualEntropyEReal hπt1 hπt, ← ellSeq_def, ← ellSeq_def,
    add_assoc]

/-- Decomposition of $B_{H^*}(\ell, \ell_t)$ for $\ell \in \log \widetilde{S}_2$ and $t \ge t_0$
odd. -/
theorem erealBregmanDiv_dualEntropyEReal_ellSeq_of_odd {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hodd : Odd t)
    {ℓ : EuclideanSpace ℝ M.SupportType} (hℓ : ℓ ∈ logDenormalize M.S2) :
    erealBregmanDiv dualEntropyEReal ℓ (M.ellSeq π₀ t) =
      erealBregmanDiv scalarEntropyEReal 1 (totalMass (expVec ℓ)) +
        discreteKLDiv (M.nuSeq π₀ t)
          (marginalY (M.extendFromT ((totalMass (expVec ℓ))⁻¹ • expVec ℓ))) +
        erealBregmanDiv dualEntropyEReal (M.ellSeq π₀ (t + 1)) (M.ellSeq π₀ t) := by
  have hπt : M.piSeqT π₀ t ∈ OpenSimplex M.SupportType := M.piSeqT_mem_openSimplex hπ₀ ht
  have hπt1 : M.piSeqT π₀ (t + 1) ∈ OpenSimplex M.SupportType :=
    M.piSeqT_mem_openSimplex hπ₀ (Nat.le_succ_of_le ht)
  have hexp_denorm : expVec ℓ ∈ denormalize M.S2 :=
    (mem_logDenormalize_iff_expVec_mem M.S2_subset_openSimplex).mp hℓ
  have hp_mem : (totalMass (expVec ℓ))⁻¹ • expVec ℓ ∈ M.S2 :=
    ((mem_denormalize_iff_of_subset_openSimplex M.S2_subset_openSimplex).mp hexp_denorm).2
  rw [erealBregmanDiv_dualEntropyEReal_eq_entropyHEReal, M.expVec_ellSeq hπ₀ ht,
    erealBregmanDiv_entropyHEReal_eq_scalar_add_discreteKLDiv
      (openSimplex_subset_posOrthant hπt) (expVec_mem_posOrthant ℓ),
    totalMass_of_mem_openSimplex hπt, inv_one, one_smul, one_mul, ← rklDivReal_def,
    M.rklDivReal_piSeqT_of_odd hπ₀ ht hodd hp_mem,
    rklDivReal_eq_erealBregmanDiv_dualEntropyEReal hπt1 hπt, ← ellSeq_def, ← ellSeq_def,
    add_assoc]

/-- For an even half-step $t \ge t_0$, the log-likelihood $\ell_{t+1}$ is the $B_{H^*}$-Bregman
projection of $\ell_t$ onto $\log \widetilde{S}_1$. -/
theorem isBregmanProjection_ellSeq_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t) :
    IsBregmanProjection dualEntropyEReal (logDenormalize M.S1)
      (M.ellSeq π₀ t) (M.ellSeq π₀ (t + 1)) := by
  rw [isBregmanProjection_def]
  refine ⟨⟨M.ellSeq_succ_mem_logDenormalize_S1_of_even hπ₀ ht hev,
    by rw [effDom_dualEntropyEReal]; exact mem_univ _⟩, ?_⟩
  rintro ℓ ⟨hℓ, -⟩
  rw [M.erealBregmanDiv_dualEntropyEReal_ellSeq_of_even hπ₀ ht hev hℓ]
  have hmass_pos : 0 < totalMass (expVec ℓ) :=
    totalMass_pos_of_mem_posOrthant (expVec_mem_posOrthant ℓ)
  have hbh : 0 ≤ erealBregmanDiv scalarEntropyEReal 1 (totalMass (expVec ℓ)) :=
    erealBregmanDiv_scalarEntropyEReal_nonneg zero_le_one hmass_pos
  have hexp_denorm : expVec ℓ ∈ denormalize M.S1 :=
    (mem_logDenormalize_iff_expVec_mem M.S1_subset_openSimplex).mp hℓ
  have hp_mem : (totalMass (expVec ℓ))⁻¹ • expVec ℓ ∈ M.S1 :=
    ((mem_denormalize_iff_of_subset_openSimplex M.S1_subset_openSimplex).mp hexp_denorm).2
  have hp_simp := M.S1_subset_openSimplex hp_mem
  have hμt : IsProbDist (M.muSeq π₀ t) := M.isProbDist_muSeq hπ₀ t
  have hμp : IsProbDist (marginalX (M.extendFromT ((totalMass (expVec ℓ))⁻¹ • expVec ℓ))) :=
    isProbDist_marginalX (M.isProbDist_extendFromT_of_mem_openSimplex hp_simp)
  have hsupp : suppDist (M.muSeq π₀ t) ⊆
      suppDist (marginalX (M.extendFromT ((totalMass (expVec ℓ))⁻¹ • expVec ℓ))) := fun x _ ↦
    (mem_suppDist_iff _ x).mpr (M.marginalX_extendFromT_pos_of_mem_openSimplex hp_simp x)
  have hkl : 0 ≤ discreteKLDiv (M.muSeq π₀ t)
      (marginalX (M.extendFromT ((totalMass (expVec ℓ))⁻¹ • expVec ℓ))) :=
    discreteKLDiv_nonneg_of_isProbDist hμt hμp hsupp
  linarith

/-- For an odd half-step $t \ge t_0$, the log-likelihood $\ell_{t+1}$ is the $B_{H^*}$-Bregman
projection of $\ell_t$ onto $\log \widetilde{S}_2$. -/
theorem isBregmanProjection_ellSeq_of_odd {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hodd : Odd t) :
    IsBregmanProjection dualEntropyEReal (logDenormalize M.S2)
      (M.ellSeq π₀ t) (M.ellSeq π₀ (t + 1)) := by
  rw [isBregmanProjection_def]
  refine ⟨⟨M.ellSeq_succ_mem_logDenormalize_S2_of_odd hπ₀ ht hodd,
    by rw [effDom_dualEntropyEReal]; exact mem_univ _⟩, ?_⟩
  rintro ℓ ⟨hℓ, -⟩
  rw [M.erealBregmanDiv_dualEntropyEReal_ellSeq_of_odd hπ₀ ht hodd hℓ]
  have hmass_pos : 0 < totalMass (expVec ℓ) :=
    totalMass_pos_of_mem_posOrthant (expVec_mem_posOrthant ℓ)
  have hbh : 0 ≤ erealBregmanDiv scalarEntropyEReal 1 (totalMass (expVec ℓ)) :=
    erealBregmanDiv_scalarEntropyEReal_nonneg zero_le_one hmass_pos
  have hexp_denorm : expVec ℓ ∈ denormalize M.S2 :=
    (mem_logDenormalize_iff_expVec_mem M.S2_subset_openSimplex).mp hℓ
  have hp_mem : (totalMass (expVec ℓ))⁻¹ • expVec ℓ ∈ M.S2 :=
    ((mem_denormalize_iff_of_subset_openSimplex M.S2_subset_openSimplex).mp hexp_denorm).2
  have hp_simp := M.S2_subset_openSimplex hp_mem
  have hνt : IsProbDist (M.nuSeq π₀ t) := M.isProbDist_nuSeq hπ₀ t
  have hνp : IsProbDist (marginalY (M.extendFromT ((totalMass (expVec ℓ))⁻¹ • expVec ℓ))) :=
    isProbDist_marginalY (M.isProbDist_extendFromT_of_mem_openSimplex hp_simp)
  have hsupp : suppDist (M.nuSeq π₀ t) ⊆
      suppDist (marginalY (M.extendFromT ((totalMass (expVec ℓ))⁻¹ • expVec ℓ))) := fun y _ ↦
    (mem_suppDist_iff _ y).mpr (M.marginalY_extendFromT_pos_of_mem_openSimplex hp_simp y)
  have hkl : 0 ≤ discreteKLDiv (M.nuSeq π₀ t)
      (marginalY (M.extendFromT ((totalMass (expVec ℓ))⁻¹ • expVec ℓ))) :=
    discreteKLDiv_nonneg_of_isProbDist hνt hνp hsupp
  linarith

/-! ### Theorem 1.8 (`thm-duality`): Pythagorean Relation, Monotonicity, and Entropy Decay -/

/-- Dual Bregman Pythagorean equality for all $t \ge t_0$:
$B_{H^*}(\log \pi_{\mathrm{ES}}, \ell_t) =
B_{H^*}(\log \pi_{\mathrm{ES}}, \ell_{t+1}) + B_{H^*}(\ell_{t+1}, \ell_t)$. -/
theorem erealBregmanDiv_dualEntropyEReal_ellES_ellSeq {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) :
    erealBregmanDiv dualEntropyEReal M.ellES (M.ellSeq π₀ t) =
      erealBregmanDiv dualEntropyEReal M.ellES (M.ellSeq π₀ (t + 1)) +
        erealBregmanDiv dualEntropyEReal (M.ellSeq π₀ (t + 1)) (M.ellSeq π₀ t) := by
  have hint_t : M.ellSeq π₀ t ∈ interior {z : EuclideanSpace ℝ M.SupportType |
      dualEntropyEReal z ≠ ⊤} := by
    rw [interior_effDom_dualEntropyEReal]
    exact mem_univ _
  rcases Nat.even_or_odd t with hev | hodd
  · have hproj := M.isBregmanProjection_ellSeq_of_even hπ₀ ht hev
    rw [M.logDenormalize_S1_eq_affineSubspace] at hproj
    have hmem_aff : M.ellES ∈ (M.logS1AffineSubspace : Set (EuclideanSpace ℝ M.SupportType)) := by
      rw [← M.logDenormalize_S1_eq_affineSubspace]
      exact M.ellES_mem_logDenormalize_S1
    have hne : ((M.logS1AffineSubspace : Set (EuclideanSpace ℝ M.SupportType)) ∩
        interior {z : EuclideanSpace ℝ M.SupportType | dualEntropyEReal z ≠ ⊤}).Nonempty := by
      refine ⟨M.ellES, hmem_aff, ?_⟩
      rw [interior_effDom_dualEntropyEReal]
      exact mem_univ _
    exact pythagorean_eq_of_isBregmanProjection_affine inGamma0_dualEntropyEReal
      isLegendre_dualEntropyEReal M.logS1AffineSubspace hne hint_t hproj
      ⟨hmem_aff, (by rw [effDom_dualEntropyEReal]; exact mem_univ _)⟩
  · have hproj := M.isBregmanProjection_ellSeq_of_odd hπ₀ ht hodd
    rw [M.logDenormalize_S2_eq_affineSubspace] at hproj
    have hmem_aff : M.ellES ∈ (M.logS2AffineSubspace : Set (EuclideanSpace ℝ M.SupportType)) := by
      rw [← M.logDenormalize_S2_eq_affineSubspace]
      exact M.ellES_mem_logDenormalize_S2
    have hne : ((M.logS2AffineSubspace : Set (EuclideanSpace ℝ M.SupportType)) ∩
        interior {z : EuclideanSpace ℝ M.SupportType | dualEntropyEReal z ≠ ⊤}).Nonempty := by
      refine ⟨M.ellES, hmem_aff, ?_⟩
      rw [interior_effDom_dualEntropyEReal]
      exact mem_univ _
    exact pythagorean_eq_of_isBregmanProjection_affine inGamma0_dualEntropyEReal
      isLegendre_dualEntropyEReal M.logS2AffineSubspace hne hint_t hproj
      ⟨hmem_aff, (by rw [effDom_dualEntropyEReal]; exact mem_univ _)⟩

/-- Reverse-KL Pythagorean relation on $\mathcal{T}$ for all $t \ge t_0$:
$D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_t) =
D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_{t+1}) + D_{\mathrm{RKL}}(\pi_{t+1}, \pi_t)$. -/
theorem rklDivReal_piEST_piSeqT_pythagorean {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) :
    rklDivReal (⇑M.piEST) (⇑(M.piSeqT π₀ t)) =
      rklDivReal (⇑M.piEST) (⇑(M.piSeqT π₀ (t + 1))) +
        rklDivReal (⇑(M.piSeqT π₀ (t + 1))) (⇑(M.piSeqT π₀ t)) := by
  have hπt : M.piSeqT π₀ t ∈ OpenSimplex M.SupportType := M.piSeqT_mem_openSimplex hπ₀ ht
  have hπt1 : M.piSeqT π₀ (t + 1) ∈ OpenSimplex M.SupportType :=
    M.piSeqT_mem_openSimplex hπ₀ (Nat.le_succ_of_le ht)
  rw [rklDivReal_eq_erealBregmanDiv_dualEntropyEReal M.piEST_mem_openSimplex hπt,
    rklDivReal_eq_erealBregmanDiv_dualEntropyEReal M.piEST_mem_openSimplex hπt1,
    rklDivReal_eq_erealBregmanDiv_dualEntropyEReal hπt1 hπt,
    ← ellES_def, ← ellSeq_def, ← ellSeq_def]
  exact M.erealBregmanDiv_dualEntropyEReal_ellES_ellSeq hπ₀ ht

/-- Reverse-KL Pythagorean relation on $\mathcal{X} \times \mathcal{Y}$ for all $t \ge t_0$:
$D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_t) =
D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_{t+1}) + D_{\mathrm{RKL}}(\pi_{t+1}, \pi_t)$. -/
theorem rklDivReal_piES_piSeq_pythagorean {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) :
    rklDivReal M.piES (M.piSeq π₀ t) =
      rklDivReal M.piES (M.piSeq π₀ (t + 1)) +
        rklDivReal (M.piSeq π₀ (t + 1)) (M.piSeq π₀ t) := by
  have ht1 : M.burnInTime ≤ t + 1 := Nat.le_succ_of_le ht
  rw [← M.rklDivReal_restrictToT (fun _ h ↦ M.piSeq_eq_zero_of_not_mem_supportT hπ₀ ht h),
    ← M.rklDivReal_restrictToT (fun _ h ↦ M.piSeq_eq_zero_of_not_mem_supportT hπ₀ ht1 h),
    ← M.rklDivReal_restrictToT (p := M.piSeq π₀ (t + 1))
      (fun _ h ↦ M.piSeq_eq_zero_of_not_mem_supportT hπ₀ ht h),
    ← M.piEST_def, ← M.piSeqT_def, ← M.piSeqT_def]
  exact M.rklDivReal_piEST_piSeqT_pythagorean hπ₀ ht

/-- One-step monotonicity of the KL divergence along the product chain for $t \ge t_0$:
$D_{\mathrm{KL}}(\pi_{t+1}, \pi_{\mathrm{ES}}) \le D_{\mathrm{KL}}(\pi_t, \pi_{\mathrm{ES}})$. -/
theorem discreteKLDiv_piSeq_piES_le_of_burnInTime_le {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) :
    discreteKLDiv (M.piSeq π₀ (t + 1)) M.piES ≤ discreteKLDiv (M.piSeq π₀ t) M.piES := by
  rw [← rklDivReal_def, ← rklDivReal_def, M.rklDivReal_piES_piSeq_pythagorean hπ₀ ht,
    ← M.rklDivReal_restrictToT (p := M.piSeq π₀ (t + 1))
      (fun _ h ↦ M.piSeq_eq_zero_of_not_mem_supportT hπ₀ ht h),
    ← M.piSeqT_def, ← M.piSeqT_def]
  have hπt : M.piSeqT π₀ t ∈ OpenSimplex M.SupportType := M.piSeqT_mem_openSimplex hπ₀ ht
  have hπt1 : M.piSeqT π₀ (t + 1) ∈ OpenSimplex M.SupportType :=
    M.piSeqT_mem_openSimplex hπ₀ (Nat.le_succ_of_le ht)
  have hstep : 0 ≤ rklDivReal (⇑(M.piSeqT π₀ (t + 1))) (⇑(M.piSeqT π₀ t)) := by
    rw [rklDivReal_eq_erealBregmanDiv_dualEntropyEReal hπt1 hπt]
    exact erealBregmanDiv_nonneg_of_isLegendre inGamma0_dualEntropyEReal isLegendre_dualEntropyEReal
      (by rw [effDom_dualEntropyEReal]; exact mem_univ _)
      (by rw [interior_effDom_dualEntropyEReal]; exact mem_univ _)
  linarith

/-- The sequence $(D_{\mathrm{KL}}(\pi_t, \pi_{\mathrm{ES}}))_{t \ge t_0}$ is monotonically
non-increasing. -/
theorem antitoneOn_discreteKLDiv_piSeq_piES {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀) :
    AntitoneOn (fun t : ℕ ↦ discreteKLDiv (M.piSeq π₀ t) M.piES) (Ici M.burnInTime) := by
  intro s hs t ht hst
  induction hst with
  | refl => exact le_rfl
  | @step m hsm ih =>
    have hm : M.burnInTime ≤ m := le_trans hs hsm
    exact le_trans (M.discreteKLDiv_piSeq_piES_le_of_burnInTime_le hπ₀ hm)
      (ih (mem_Ici.mpr hm))

/-- At an odd step $t + 1$ (after an even step $t \ge t_0$), $\pi_{t+1} \in S_1$ has the same
$y|x$-conditionals as $\pi_{\mathrm{ES}}$, so
$D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_{t+1}) = D_{\mathrm{RKL}}(\mu_{\mathrm{ES}}, \mu_{t+1})$.
-/
theorem rklDivReal_piES_piSeq_succ_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t) :
    rklDivReal M.piES (M.piSeq π₀ (t + 1)) = rklDivReal M.muES (M.muSeq π₀ (t + 1)) := by
  have ht1 : M.burnInTime ≤ t + 1 := Nat.le_succ_of_le ht
  rw [← M.rklDivReal_restrictToT (fun _ h ↦ M.piSeq_eq_zero_of_not_mem_supportT hπ₀ ht1 h),
    ← M.piEST_def, ← M.piSeqT_def]
  have h := M.rklDivReal_eq_discreteKLDiv_marginalX_add_rklDivReal_resampleYGivenX
    (M.piSeqT_mem_openSimplex hπ₀ ht1) M.piEST_mem_S1
  have hfix : resampleYGivenX M.P_yx (M.extendFromT (M.piSeqT π₀ (t + 1))) =
      M.piSeq π₀ (t + 1) := by
    rw [M.extendFromT_piSeqT hπ₀ ht1, M.piSeq_succ_of_even π₀ hev]
    ext ⟨x, y⟩
    rw [resampleYGivenX_apply, marginalX_resampleYGivenX M.hP_yx, resampleYGivenX_apply]
  rw [h, hfix, M.extendFromT_piSeqT hπ₀ ht1, M.extendFromT_piEST, ← muSeq_def, ← muES_def,
    ← M.piSeqT_def, rklDivReal_self, add_zero, rklDivReal_def]

/-- At an even step $t + 2$ (after an odd step $t + 1$ with $t \ge t_0$ even), $\pi_{t+2} \in S_2$
has the same $x|y$-conditionals as $\pi_{\mathrm{ES}}$, so
$D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_{t+2}) = D_{\mathrm{RKL}}(\nu_{\mathrm{ES}}, \nu_{t+2})$.
-/
theorem rklDivReal_piES_piSeq_add_two_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t) :
    rklDivReal M.piES (M.piSeq π₀ (t + 2)) = rklDivReal M.nuES (M.nuSeq π₀ (t + 2)) := by
  have ht1 : M.burnInTime ≤ t + 1 := Nat.le_succ_of_le ht
  have ht2 : M.burnInTime ≤ t + 2 := Nat.le_succ_of_le ht1
  have hodd : Odd (t + 1) := hev.add_one
  rw [← M.rklDivReal_restrictToT (fun _ h ↦ M.piSeq_eq_zero_of_not_mem_supportT hπ₀ ht2 h),
    ← M.piEST_def, ← M.piSeqT_def]
  have h := M.rklDivReal_eq_discreteKLDiv_marginalY_add_rklDivReal_resampleXGivenY
    (M.piSeqT_mem_openSimplex hπ₀ ht2) M.piEST_mem_S2
  have hfix : resampleXGivenY M.P_xy (M.extendFromT (M.piSeqT π₀ (t + 2))) =
      M.piSeq π₀ (t + 2) := by
    rw [M.extendFromT_piSeqT hπ₀ ht2, show t + 2 = (t + 1) + 1 from rfl,
      M.piSeq_succ_of_odd π₀ hodd]
    ext ⟨x, y⟩
    rw [resampleXGivenY_apply, marginalY_resampleXGivenY M.hP_xy, resampleXGivenY_apply]
  rw [h, hfix, M.extendFromT_piSeqT hπ₀ ht2, M.extendFromT_piEST, ← nuSeq_def, ← nuES_def,
    ← M.piSeqT_def, rklDivReal_self, add_zero, rklDivReal_def]

/-- Equivalent primal-dual entropy decay for all even $t \ge t_0$:
$$D_{\mathrm{RKL}}(\mu_{\mathrm{ES}}, \mu_t) \ge
D_{\mathrm{RKL}}(\mu_{\mathrm{ES}}, \mu_{t+1}) \ge
D_{\mathrm{RKL}}(\nu_{\mathrm{ES}}, \nu_{t+1}) \ge
D_{\mathrm{RKL}}(\nu_{\mathrm{ES}}, \nu_{t+2}) \ge
D_{\mathrm{RKL}}(\mu_{\mathrm{ES}}, \mu_{t+2}).$$ -/
theorem rklDivReal_primal_dual_decay_of_even {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime ≤ t) (hev : Even t) :
    rklDivReal M.muES (M.muSeq π₀ (t + 1)) ≤ rklDivReal M.muES (M.muSeq π₀ t) ∧
      rklDivReal M.nuES (M.nuSeq π₀ (t + 1)) ≤ rklDivReal M.muES (M.muSeq π₀ (t + 1)) ∧
      rklDivReal M.nuES (M.nuSeq π₀ (t + 2)) ≤ rklDivReal M.nuES (M.nuSeq π₀ (t + 1)) ∧
      rklDivReal M.muES (M.muSeq π₀ (t + 2)) ≤ rklDivReal M.nuES (M.nuSeq π₀ (t + 2)) := by
  have ht1 : M.burnInTime ≤ t + 1 := Nat.le_succ_of_le ht
  have ht2 : M.burnInTime ≤ t + 2 := Nat.le_succ_of_le ht1
  have hodd : Odd (t + 1) := hev.add_one
  have hev2 : Even (t + 2) := hev.add even_two
  have heq1 : rklDivReal M.muES (M.muSeq π₀ (t + 1)) = rklDivReal M.muES (M.muSeq π₀ t) := by
    rw [M.muSeq_succ_of_even π₀ hev]
  have heq3 : rklDivReal M.nuES (M.nuSeq π₀ (t + 2)) = rklDivReal M.nuES (M.nuSeq π₀ (t + 1)) := by
    rw [show t + 2 = (t + 1) + 1 from rfl, M.nuSeq_succ_of_odd π₀ hodd]
  have hmon1 : rklDivReal M.piES (M.piSeq π₀ (t + 2)) ≤
      rklDivReal M.piES (M.piSeq π₀ (t + 1)) := by
    simpa [rklDivReal_def] using M.discreteKLDiv_piSeq_piES_le_of_burnInTime_le hπ₀ ht1
  have hmon2 : rklDivReal M.piES (M.piSeq π₀ (t + 3)) ≤
      rklDivReal M.piES (M.piSeq π₀ (t + 2)) := by
    simpa [rklDivReal_def] using M.discreteKLDiv_piSeq_piES_le_of_burnInTime_le hπ₀ ht2
  have hstep2 : rklDivReal M.nuES (M.nuSeq π₀ (t + 1)) ≤
      rklDivReal M.muES (M.muSeq π₀ (t + 1)) := by
    rw [← heq3, ← M.rklDivReal_piES_piSeq_add_two_of_even hπ₀ ht hev,
      ← M.rklDivReal_piES_piSeq_succ_of_even hπ₀ ht hev]
    exact hmon1
  have hstep4 : rklDivReal M.muES (M.muSeq π₀ (t + 2)) ≤
      rklDivReal M.nuES (M.nuSeq π₀ (t + 2)) := by
    have heq4 : rklDivReal M.muES (M.muSeq π₀ (t + 2)) =
        rklDivReal M.piES (M.piSeq π₀ (t + 3)) := by
      rw [show t + 3 = (t + 2) + 1 from rfl, M.rklDivReal_piES_piSeq_succ_of_even hπ₀ ht2 hev2,
        M.muSeq_succ_of_even π₀ hev2]
    rw [heq4, ← M.rklDivReal_piES_piSeq_add_two_of_even hπ₀ ht hev]
    exact hmon2
  exact ⟨heq1.le, hstep2, heq3.le, hstep4⟩

/-! ### Introductory Display Parity (`piSeqIntro`, `paper.tex:147-150`) -/

/-- The introductory display evolution `piSeqIntro` is shifted by one half-step relative to
`piSeq`: for all $t \ge 0$, $\pi_{t+1}^{\mathrm{intro}} = \pi_t(\pi_1^{\mathrm{intro}})$. -/
theorem piSeqIntro_succ_eq_piSeq (π₀ : X × Y → ℝ) (t : ℕ) :
    M.piSeqIntro π₀ (t + 1) = M.piSeq (M.piSeqIntro π₀ 1) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases Nat.even_or_odd t with hev | hodd
    · rw [M.piSeqIntro_succ_of_odd π₀ hev.add_one, ih, M.piSeq_succ_of_even _ hev]
    · rw [M.piSeqIntro_succ_of_even π₀ hodd.add_one, ih, M.piSeq_succ_of_odd _ hodd]

/-- Alternating projection characterization for the introductory display parity `piSeqIntro`:
even half-steps $t \ge t_0 + 1$ project onto $S_2$ (resampling $x|y$), and odd half-steps
$t \ge t_0 + 1$ project onto $S_1$ (resampling $y|x$). -/
theorem piSeqIntro_proj_S2_of_even_and_S1_of_odd {π₀ : X × Y → ℝ} (hπ₀ : IsProbDist π₀)
    {t : ℕ} (ht : M.burnInTime + 1 ≤ t) :
    (Even t → M.restrictToT (M.piSeqIntro π₀ (t + 1)) ∈ M.S2 ∧
      ∀ p ∈ M.S2,
        rklDivReal (⇑(M.restrictToT (M.piSeqIntro π₀ (t + 1))))
          (⇑(M.restrictToT (M.piSeqIntro π₀ t))) ≤
        rklDivReal (⇑p) (⇑(M.restrictToT (M.piSeqIntro π₀ t)))) ∧
    (Odd t → M.restrictToT (M.piSeqIntro π₀ (t + 1)) ∈ M.S1 ∧
      ∀ p ∈ M.S1,
        rklDivReal (⇑(M.restrictToT (M.piSeqIntro π₀ (t + 1))))
          (⇑(M.restrictToT (M.piSeqIntro π₀ t))) ≤
        rklDivReal (⇑p) (⇑(M.restrictToT (M.piSeqIntro π₀ t)))) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs : M.burnInTime ≤ s := by omega
  have hπ₁ : IsProbDist (M.piSeqIntro π₀ 1) := M.isProbDist_piSeqIntro hπ₀ 1
  rw [M.piSeqIntro_succ_eq_piSeq π₀ s, M.piSeqIntro_succ_eq_piSeq π₀ (s + 1),
    ← M.piSeqT_def, ← M.piSeqT_def]
  constructor
  · intro hev
    have hs_odd : Odd s := by
      rcases Nat.even_or_odd s with hs_ev | hs_odd
      · exact False.elim ((Nat.not_even_iff_odd.mpr hs_ev.add_one) hev)
      · exact hs_odd
    exact ⟨M.piSeqT_succ_mem_S2_of_odd hπ₁ hs hs_odd,
      fun p hp ↦ M.rklDivReal_piSeqT_succ_le_of_odd hπ₁ hs hs_odd hp⟩
  · intro hodd
    have hs_ev : Even s := by
      rcases Nat.even_or_odd s with hs_ev | hs_odd
      · exact hs_ev
      · exact False.elim ((Nat.not_odd_iff_even.mpr hs_odd.add_one) hodd)
    exact ⟨M.piSeqT_succ_mem_S1_of_even hπ₁ hs hs_ev,
      fun p hp ↦ M.rklDivReal_piSeqT_succ_le_of_even hπ₁ hs hs_ev hp⟩

end AlternatingMarkovChain

/-! ### Concrete Non-Vacuity Witness and Parity Counterexample on $\mathrm{Bool}^2$ -/

/-- Conditional kernel $P[y|x] = P[x|y]$ on $\mathrm{Bool} \times \mathrm{Bool}$ with transition
probability $3/4$ for $x = y$ and $1/4$ for $x \ne y$. -/
noncomputable def pottsBoolKernel : Matrix Bool Bool ℝ :=
  fun x y ↦ if x = y then 3 / 4 else 1 / 4

/-- Symmetric correlated Edwards-Sokal distribution $\pi_{\mathrm{ES}}$ on
$\mathrm{Bool} \times \mathrm{Bool}$ with $\pi_{\mathrm{ES}}(x, y) = 3/8$ for $x = y$ and $1/8$
for $x \ne y$. -/
noncomputable def pottsBoolES (p : Bool × Bool) : ℝ :=
  if p.1 = p.2 then 3 / 8 else 1 / 8

theorem isStochasticMatrix_pottsBoolKernel : IsStochasticMatrix pottsBoolKernel := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ by unfold pottsBoolKernel; split_ifs <;> norm_num, fun x ↦ ?_⟩
  cases x <;> simp [pottsBoolKernel] <;> norm_num

theorem marginalX_pottsBoolES (x : Bool) : marginalX pottsBoolES x = 1 / 2 := by
  cases x <;> simp [marginalX_apply, pottsBoolES] <;> norm_num

theorem marginalY_pottsBoolES (y : Bool) : marginalY pottsBoolES y = 1 / 2 := by
  cases y <;> simp [marginalY_apply, pottsBoolES] <;> norm_num

theorem isProbDist_pottsBoolES : IsProbDist pottsBoolES := by
  rw [isProbDist_iff]
  refine ⟨fun p ↦ by unfold pottsBoolES; split_ifs <;> norm_num, ?_⟩
  simp [Fintype.sum_prod_type, pottsBoolES]
  norm_num

theorem isCompatibleCoupling_pottsBool :
    IsCompatibleCoupling pottsBoolKernel pottsBoolKernel pottsBoolES := by
  rw [isCompatibleCoupling_iff]
  refine ⟨isProbDist_pottsBoolES, ?_, ?_⟩
  · ext ⟨x, y⟩
    cases x <;> cases y <;>
      simp [resampleYGivenX_apply, pottsBoolES, pottsBoolKernel] <;>
      norm_num
  · ext ⟨x, y⟩
    cases x <;> cases y <;>
      simp [resampleXGivenY_apply, pottsBoolES, pottsBoolKernel] <;>
      norm_num

theorem pottsBoolKernel_mul_self_pos (x x' : Bool) :
    0 < (pottsBoolKernel * pottsBoolKernel) x x' := by
  cases x <;> cases x' <;> simp [Matrix.mul_apply, pottsBoolKernel] <;> norm_num

theorem isPrimitive_pottsBoolKernel_mul_self :
    (pottsBoolKernel * pottsBoolKernel).IsPrimitive := by
  refine ⟨fun x x' ↦ (pottsBoolKernel_mul_self_pos x x').le, ⟨1, Nat.zero_lt_one, fun x x' ↦ ?_⟩⟩
  rw [pow_one]
  exact pottsBoolKernel_mul_self_pos x x'

/-- Concrete alternating Markov chain on $\mathrm{Bool} \times \mathrm{Bool}$ realizing the
two-state symmetric Potts / Edwards-Sokal coupling. -/
noncomputable def pottsBoolChain : AlternatingMarkovChain Bool Bool where
  P_yx := pottsBoolKernel
  P_xy := pottsBoolKernel
  hP_yx := isStochasticMatrix_pottsBoolKernel
  hP_xy := isStochasticMatrix_pottsBoolKernel
  hIrreducible := isPrimitive_pottsBoolKernel_mul_self.isIrreducible
  hAperiodic :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
      isPrimitive_pottsBoolKernel_mul_self |>.2
  hCompatible := ⟨pottsBoolES, isCompatibleCoupling_pottsBool⟩
  hFullSupportY := fun π hπ y ↦ by
    rw [isCompatibleCoupling_iff] at hπ
    have hμ : IsProbDist (marginalX π) := isProbDist_marginalX hπ.1
    have hsum : marginalX π true + marginalX π false = 1 := by
      simpa using hμ.sum_eq_one
    have hf : 0 ≤ marginalX π false := hμ.nonneg false
    have ht : 0 ≤ marginalX π true := hμ.nonneg true
    simp only [marginalX_apply, Fintype.sum_bool] at hsum hf ht
    rw [← hπ.2.1]
    cases y <;>
      simp [marginalY_apply, resampleYGivenX_apply, pottsBoolKernel] <;>
      linarith

@[simp]
lemma pottsBoolChain_P_yx : pottsBoolChain.P_yx = pottsBoolKernel := by rfl

@[simp]
lemma pottsBoolChain_P_xy : pottsBoolChain.P_xy = pottsBoolKernel := by rfl

theorem pottsBoolChain_piES : pottsBoolChain.piES = pottsBoolES :=
  (pottsBoolChain.eq_piES_of_isCompatibleCoupling isCompatibleCoupling_pottsBool).symm

theorem pottsBoolChain_muES (x : Bool) : pottsBoolChain.muES x = 1 / 2 := by
  rw [AlternatingMarkovChain.muES_apply, pottsBoolChain_piES, marginalX_pottsBoolES]

theorem pottsBoolChain_nuES (y : Bool) : pottsBoolChain.nuES y = 1 / 2 := by
  rw [AlternatingMarkovChain.nuES_apply, pottsBoolChain_piES, marginalY_pottsBoolES]

theorem pottsBoolChain_supportT : pottsBoolChain.supportT = univ := by
  ext ⟨x, y⟩
  simp only [AlternatingMarkovChain.mem_supportT_iff, pottsBoolChain_piES, mem_univ, iff_true]
  cases x <;> cases y <;> simp [pottsBoolES]

theorem pottsBoolChain_burnInTime_le_three : pottsBoolChain.burnInTime ≤ 3 := by
  refine pottsBoolChain.burnInTime_le_three_of_primalMatrix_pos fun x x' ↦ ?_
  rw [pottsBoolChain.primalMatrix_def]
  exact pottsBoolKernel_mul_self_pos x x'

private lemma pottsBoolChain_piSeq_step_rules (π₀ : Bool × Bool → ℝ) :
    pottsBoolChain.piSeq π₀ 1 = resampleYGivenX pottsBoolKernel π₀ ∧
      pottsBoolChain.piSeq π₀ 2 =
        resampleXGivenY pottsBoolKernel (pottsBoolChain.piSeq π₀ 1) ∧
      pottsBoolChain.piSeq π₀ 3 =
        resampleYGivenX pottsBoolKernel (pottsBoolChain.piSeq π₀ 2) ∧
      pottsBoolChain.piSeq π₀ 4 =
        resampleXGivenY pottsBoolKernel (pottsBoolChain.piSeq π₀ 3) ∧
      pottsBoolChain.piSeq π₀ 5 =
        resampleYGivenX pottsBoolKernel (pottsBoolChain.piSeq π₀ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using pottsBoolChain.piSeq_succ_of_even π₀ Even.zero
  · exact pottsBoolChain.piSeq_succ_of_odd π₀ odd_one
  · exact pottsBoolChain.piSeq_succ_of_even π₀ even_two
  · exact pottsBoolChain.piSeq_succ_of_odd π₀ ⟨1, rfl⟩
  · exact pottsBoolChain.piSeq_succ_of_even π₀ ⟨2, rfl⟩

/-- Under the introductory display parity `piSeqIntro`, at the even half-step $t = 4 \ge t_0$
starting from $\pi_0 = \delta_{(\mathrm{false}, \mathrm{false})}$, the next distribution
$\pi_5^{\mathrm{intro}}$ lies in $S_2$ but not in $S_1$, witnessing the even/odd parity swap. -/
theorem pottsBoolChain_piSeqIntro_even_not_mem_S1 :
    ∃ π₀ : Bool × Bool → ℝ, IsProbDist π₀ ∧
      pottsBoolChain.burnInTime ≤ 4 ∧ Even (4 : ℕ) ∧
      pottsBoolChain.restrictToT (pottsBoolChain.piSeqIntro π₀ (4 + 1)) ∈ pottsBoolChain.S2 ∧
      pottsBoolChain.restrictToT (pottsBoolChain.piSeqIntro π₀ (4 + 1)) ∉ pottsBoolChain.S1 := by
  set π₀ : Bool × Bool → ℝ := Pi.single (false, false) 1
  refine ⟨π₀, isProbDist_pi_single (false, false),
    le_trans pottsBoolChain_burnInTime_le_three (by decide), ⟨2, rfl⟩, ?_, ?_⟩
  · have hproj := (pottsBoolChain.piSeqIntro_proj_S2_of_even_and_S1_of_odd
      (isProbDist_pi_single (false, false)) (t := 4)
      (by linarith [pottsBoolChain_burnInTime_le_three])).1 ⟨2, rfl⟩
    exact hproj.1
  · intro hmem1
    have hmem2 : pottsBoolChain.restrictToT
        (pottsBoolChain.piSeqIntro π₀ 5) ∈ pottsBoolChain.S2 :=
      ((pottsBoolChain.piSeqIntro_proj_S2_of_even_and_S1_of_odd
        (isProbDist_pi_single (false, false)) (t := 4)
        (by linarith [pottsBoolChain_burnInTime_le_three])).1 ⟨2, rfl⟩).1
    have hinter : pottsBoolChain.restrictToT
        (pottsBoolChain.piSeqIntro π₀ 5) ∈
        pottsBoolChain.S1 ∩ pottsBoolChain.S2 := ⟨hmem1, hmem2⟩
    rw [pottsBoolChain.S1_inter_S2_eq_singleton_piEST, mem_singleton_iff] at hinter
    have hval := congr_arg
      (fun v : EuclideanSpace ℝ pottsBoolChain.SupportType ↦
        v ⟨(false, false), by rw [pottsBoolChain_supportT]; trivial⟩) hinter
    simp only [AlternatingMarkovChain.restrictToT_apply, AlternatingMarkovChain.piEST_apply,
      pottsBoolChain_piES] at hval
    have h1 : pottsBoolChain.piSeqIntro π₀ 1 = resampleXGivenY pottsBoolKernel π₀ := by
      simpa using pottsBoolChain.piSeqIntro_succ_of_even π₀ Even.zero
    obtain ⟨hs1, hs2, hs3, hs4, -⟩ :=
      pottsBoolChain_piSeq_step_rules (pottsBoolChain.piSeqIntro π₀ 1)
    rw [pottsBoolChain.piSeqIntro_succ_eq_piSeq π₀ 4, hs4, hs3, hs2, hs1, h1] at hval
    revert hval
    simp [π₀, pottsBoolES, pottsBoolKernel]
    norm_num

/-- Non-vacuity witness on `pottsBoolChain` starting from
$\pi_0 = \delta_{(\mathrm{false}, \mathrm{false})}$: at even step $t = 4 \ge t_0$, the step
progress $D_{\mathrm{RKL}}(\pi_5, \pi_4)$ is strictly positive and
$D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_5) < D_{\mathrm{RKL}}(\pi_{\mathrm{ES}}, \pi_4)$. -/
theorem pottsBoolChain_strict_entropy_decay_witness :
    let π₀ : Bool × Bool → ℝ := Pi.single (false, false) 1
    IsProbDist π₀ ∧
      pottsBoolChain.burnInTime ≤ 4 ∧
      0 < rklDivReal (pottsBoolChain.piSeq π₀ 5) (pottsBoolChain.piSeq π₀ 4) ∧
      rklDivReal pottsBoolChain.piES (pottsBoolChain.piSeq π₀ 5) <
        rklDivReal pottsBoolChain.piES (pottsBoolChain.piSeq π₀ 4) := by
  intro π₀
  have hπ₀ : IsProbDist π₀ := isProbDist_pi_single (false, false)
  have ht : pottsBoolChain.burnInTime ≤ 4 :=
    le_trans pottsBoolChain_burnInTime_le_three (by decide)
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := pottsBoolChain_piSeq_step_rules π₀
  have hne : pottsBoolChain.piSeqT π₀ 5 ≠ pottsBoolChain.piSeqT π₀ 4 := by
    intro heq
    have hval := congr_arg
      (fun v : EuclideanSpace ℝ pottsBoolChain.SupportType ↦
        v ⟨(false, true), by rw [pottsBoolChain_supportT]; trivial⟩) heq
    simp only [AlternatingMarkovChain.piSeqT_apply] at hval
    rw [hs5, hs4, hs3, hs2, hs1] at hval
    revert hval
    simp [π₀, pottsBoolKernel]
    norm_num
  have hπ4 : pottsBoolChain.piSeqT π₀ 4 ∈ OpenSimplex pottsBoolChain.SupportType :=
    pottsBoolChain.piSeqT_mem_openSimplex hπ₀ ht
  have hπ5 : pottsBoolChain.piSeqT π₀ 5 ∈ OpenSimplex pottsBoolChain.SupportType :=
    pottsBoolChain.piSeqT_mem_openSimplex hπ₀ (Nat.le_succ_of_le ht)
  have hposT : 0 < rklDivReal (⇑(pottsBoolChain.piSeqT π₀ 5)) (⇑(pottsBoolChain.piSeqT π₀ 4)) := by
    rw [rklDivReal_eq_erealBregmanDiv_dualEntropyEReal hπ5 hπ4]
    refine (erealBregmanDiv_pos_iff_of_isLegendre inGamma0_dualEntropyEReal
      isLegendre_dualEntropyEReal ((by rw [effDom_dualEntropyEReal]; exact mem_univ _))
      (by rw [interior_effDom_dualEntropyEReal]; exact mem_univ _)).mpr fun hlog ↦ hne ?_
    rw [← expVec_logVec (openSimplex_subset_posOrthant hπ5), hlog,
      expVec_logVec (openSimplex_subset_posOrthant hπ4)]
  have hpos : 0 < rklDivReal (pottsBoolChain.piSeq π₀ 5) (pottsBoolChain.piSeq π₀ 4) := by
    rwa [← pottsBoolChain.rklDivReal_restrictToT (p := pottsBoolChain.piSeq π₀ 5)
      (fun _ h ↦ pottsBoolChain.piSeq_eq_zero_of_not_mem_supportT hπ₀ ht h),
      ← pottsBoolChain.piSeqT_def, ← pottsBoolChain.piSeqT_def]
  have hpyth := pottsBoolChain.rklDivReal_piES_piSeq_pythagorean hπ₀ ht
  refine ⟨hπ₀, ht, hpos, by linarith⟩

end Papers.arxiv_2410_12721
