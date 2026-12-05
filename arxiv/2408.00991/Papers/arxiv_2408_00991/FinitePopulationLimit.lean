module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.FinitePopulationMDP

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-to-Infinite Population Convergence for Mean-Field Control

Empirical disintegration bridges, Hoeffding one-step concentration bounds for the
measure-valued and symmetric finite-population dynamics, and Theorem 1.2 (convergence of optimal
finite-population values and infinite-population optimal stationary policies as `N → ∞` under
Lipschitz kernel and cost assumptions alone, without requiring `β * K < 1`) from Section 1.5 of
Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field
Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38), proved under standard Lean axioms.

## Main declarations

- **Empirical disintegration & step concentration**: `empDisintegration`,
  `empDisintegration_def`, `sum_empiricalPMF_empDisintegration`,
  `meanFieldCost_empDisintegration`, `meanFieldStep_empDisintegration`,
  `sum_empMdpStep_pmfTvDist_le`, `meanFieldStep_eq_uniformFinPMF_bind`,
  `sum_symStepLaw_pmfTvDist_le`, `exists_rep_of_mem_empAdmActions`,
  `measMdpOptCost_le_symStepLaw_bellman`.
- **Section 1.5 mean-field limit (Theorem 1.2)**: `tendsto_sup_abs_measMdpOptCost_sub_infOptCost`,
  `tendsto_sup_abs_symClosedLoopCost_sub_infOptCost`, `thm1_2_opt_val_tendsto`,
  `thm1_2_inf_policy_tendsto`, `thm1_2_inf_policy_sub_opt_tendsto`, `thm1_2_nonvacuity`.

## Source correspondence

Corresponds to `decentralized_mean_field_JMLR_final.tex`:
- Section 1.5 (`\label{limit_problem}`, Theorem 1.2):
  `tendsto_sup_abs_measMdpOptCost_sub_infOptCost`, `thm1_2_opt_val_tendsto`,
  `thm1_2_inf_policy_tendsto`, `thm1_2_inf_policy_sub_opt_tendsto`.
-/

public section

namespace Papers.arxiv_2408_00991

open Filter ProbabilityTheory Set Topology
open scoped BigOperators ENNReal

section EmpiricalDisintegration

/-- Sum of conditional empirical counts over `a : U` equals `1` in `ℝ≥0∞` whenever state `z`
appears in `x`. -/
lemma empDisintegration_sum_eq_one {X U : Type*} [Fintype U] {N : ℕ}
    (x : Fin N → X) (u : Fin N → U) {z : X} (h : ∃ i : Fin N, x i = z) :
    ∑ a : U, (((@Finset.filter (Fin N) (fun i ↦ x i = z)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ≥0∞)⁻¹ *
      ((@Finset.filter (Fin N) (fun i ↦ x i = z ∧ u i = a)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ≥0∞)) = 1 := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun i ↦ x i = z
  have hSne : S.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := h
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hS0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
  have hfil (a : U) :
      Finset.univ.filter (fun i : Fin N ↦ x i = z ∧ u i = a) = S.filter (fun i ↦ u i = a) := by
    ext i; simp [S]
  have hfib : ∑ a : U, (S.filter fun i ↦ u i = a).card = S.card := by
    have hsum := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset U))
      (g := u) (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hsum
  have hcongr : ∑ a : U,
      (((@Finset.filter (Fin N) (fun i ↦ x i = z)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ≥0∞)⁻¹ *
        ((@Finset.filter (Fin N) (fun i ↦ x i = z ∧ u i = a)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ≥0∞)) =
      ∑ a : U, ((S.card : ℝ≥0∞)⁻¹ * ((S.filter fun i ↦ u i = a).card : ℝ≥0∞)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hfil a]
    congr 2
    exact congrArg Finset.card (by congr 1)
  rw [hcongr, ← Finset.mul_sum, ← Nat.cast_sum, hfib]
  exact ENNReal.inv_mul_cancel hS0 (ENNReal.natCast_ne_top S.card)

/-- Empirical disintegration `γ(· | z)` of the joint empirical distribution of `(x, u)` at
state `z`: puts conditional mass `card {i | x i = z ∧ u i = a} / card {i | x i = z}` on `a`
when `∃ i, x i = z`, and `PMF.pure (Classical.arbitrary U)` otherwise. -/
noncomputable def empDisintegration {X U : Type*} [Fintype U] [Nonempty U]
    {N : ℕ} (x : Fin N → X) (u : Fin N → U) (z : X) : PMF U :=
  @dite _ (∃ i : Fin N, x i = z) (Classical.propDecidable _)
    (fun h ↦
      let c : ℕ := (@Finset.filter (Fin N) (fun i ↦ x i = z)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card
      PMF.ofFintype
        (fun a : U ↦ (c : ℝ≥0∞)⁻¹ * (@Finset.filter (Fin N) (fun i ↦ x i = z ∧ u i = a)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card)
        (empDisintegration_sum_eq_one x u h))
    (fun _ ↦ PMF.pure (Classical.arbitrary U))

/-- Unfolding formula for `empDisintegration`. -/
lemma empDisintegration_def {X U : Type*} [Fintype U] [Nonempty U]
    {N : ℕ} (x : Fin N → X) (u : Fin N → U) (z : X) :
    empDisintegration x u z =
      @dite _ (∃ i : Fin N, x i = z) (Classical.propDecidable _)
        (fun h ↦
          let c : ℕ := (@Finset.filter (Fin N) (fun i ↦ x i = z)
            (fun _ ↦ Classical.propDecidable _) Finset.univ).card
          PMF.ofFintype
            (fun a : U ↦ (c : ℝ≥0∞)⁻¹ * (@Finset.filter (Fin N) (fun i ↦ x i = z ∧ u i = a)
              (fun _ ↦ Classical.propDecidable _) Finset.univ).card)
            (empDisintegration_sum_eq_one x u h))
        (fun _ ↦ PMF.pure (Classical.arbitrary U)) := (rfl)

/-- Pointwise real-valued evaluation of `empDisintegration x u z` at a visited state `z`. -/
lemma toReal_empDisintegration_of_exists {X U : Type*} [Fintype U] [Nonempty U]
    {N : ℕ} [DecidableEq X] [DecidableEq U]
    (x : Fin N → X) (u : Fin N → U) {z : X} (h : ∃ i : Fin N, x i = z) (a : U) :
    (empDisintegration x u z a).toReal =
      ((Finset.univ.filter fun i : Fin N ↦ x i = z).card : ℝ)⁻¹ *
        (Finset.univ.filter fun i : Fin N ↦ x i = z ∧ u i = a).card := by
  rw [empDisintegration_def]; split_ifs
  rw [PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  congr 1
  · congr 4
  · congr 3

/-- Disintegration expectation identity: averaging `f z a` against `empiricalPMF x` and
`empDisintegration x u` recovers the empirical average `(1 / N) ∑ i, f (x i) (u i)`. -/
theorem sum_empiricalPMF_empDisintegration {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    {N : ℕ} [NeZero N] (x : Fin N → X) (u : Fin N → U) (f : X → U → ℝ) :
    ∑ z : X, (empiricalPMF x z).toReal *
        ∑ a : U, (empDisintegration x u z a).toReal * f z a =
      (N : ℝ)⁻¹ * ∑ i : Fin N, f (x i) (u i) := by
  classical
  have hz (z : X) : (empiricalPMF x z).toReal *
        ∑ a : U, (empDisintegration x u z a).toReal * f z a =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ x i = z), f (x i) (u i) := by
    by_cases h : ∃ i : Fin N, x i = z
    · let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ x i = z
      have hSne : S.Nonempty := by
        obtain ⟨i₀, hi₀⟩ := h
        exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
      have hinner : ∑ a : U, (empDisintegration x u z a).toReal * f z a =
          (S.card : ℝ)⁻¹ * ∑ i ∈ S, f (x i) (u i) := by
        have hterm (a : U) : (empDisintegration x u z a).toReal * f z a =
            (S.card : ℝ)⁻¹ * ∑ i ∈ S.filter (fun i ↦ u i = a), f (x i) (u i) := by
          rw [toReal_empDisintegration_of_exists x u h a]
          have hfil : Finset.univ.filter (fun i : Fin N ↦ x i = z ∧ u i = a) =
              S.filter (fun i ↦ u i = a) := by ext i; simp [S]
          have hsum : ∑ i ∈ S.filter (fun i ↦ u i = a), f (x i) (u i) =
              ((S.filter (fun i ↦ u i = a)).card : ℝ) * f z a := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun i hi ↦ by
              have hi' := Finset.mem_filter.mp hi
              rw [(Finset.mem_filter.mp hi'.1).2, hi'.2]
          rw [hfil, hsum]; ring
        simp_rw [hterm, ← Finset.mul_sum]; congr 1
        exact Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset U))
          (g := u) (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ f (x i) (u i))
      rw [toReal_empiricalPMF_apply, hinner]
      change (N : ℝ)⁻¹ * (S.card : ℝ) * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, f (x i) (u i)) = _
      rw [mul_assoc, ← mul_assoc (S.card : ℝ), mul_inv_cancel₀ hcard_ne, one_mul]
    · have hcard0 : (Finset.univ.filter (fun i : Fin N ↦ x i = z)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simpa using h
      have hemp0 : Finset.univ.filter (fun i : Fin N ↦ x i = z) = ∅ :=
        Finset.card_eq_zero.mp hcard0
      rw [toReal_empiricalPMF_apply, hcard0, hemp0]; simp
  simp_rw [hz, ← Finset.mul_sum]; congr 1
  simpa using Finset.sum_fiberwise (Finset.univ : Finset (Fin N)) x (fun i ↦ f (x i) (u i))

/-- `meanFieldCost` under `empDisintegration x u` equals `empiricalStageCost` on the joint
empirical distribution of `(x, u)`. -/
theorem meanFieldCost_empDisintegration {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    {N : ℕ} [NeZero N] (c : X → U → PMF X → ℝ) (x : Fin N → X) (u : Fin N → U) :
    meanFieldCost c (empiricalPMF x) (empDisintegration x u) =
      empiricalStageCost c (empiricalPMF x) (empiricalPMF fun i ↦ (x i, u i)) := by
  rw [meanFieldCost_def, empiricalStageCost_empiricalPMF]
  exact sum_empiricalPMF_empDisintegration x u (fun z a ↦ c z a (empiricalPMF x))

/-- `meanFieldStep` under `empDisintegration x u` equals the uniform mixture of the individual
agent transition kernels `T (x i) (u i) (empiricalPMF x)`. -/
theorem meanFieldStep_empDisintegration {X U : Type*} [Finite X] [Fintype U] [Nonempty U]
    {N : ℕ} [NeZero N] (T : X → U → PMF X → PMF X) (x : Fin N → X) (u : Fin N → U) :
    meanFieldStep T (empiricalPMF x) (empDisintegration x u) =
      (uniformFinPMF N).bind (fun i ↦ T (x i) (u i) (empiricalPMF x)) := by
  let _ := Fintype.ofFinite X
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y)).mp ?_
  have hL : (meanFieldStep T (empiricalPMF x) (empDisintegration x u) y).toReal =
      ∑ z : X, (empiricalPMF x z).toReal *
        ∑ a : U, (empDisintegration x u z a).toReal * (T z a (empiricalPMF x) y).toReal := by
    rw [meanFieldStep_def, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun z _ ↦
      ENNReal.mul_ne_top ((empiricalPMF x).apply_ne_top z)
        ((policyStepKernel T (empiricalPMF x) (empDisintegration x u) z).apply_ne_top y))]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.toReal_mul, toReal_policyStepKernel_apply]
  have hR : (((uniformFinPMF N).bind (fun i ↦ T (x i) (u i) (empiricalPMF x))) y).toReal =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (T (x i) (u i) (empiricalPMF x) y).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun i _ ↦
      ENNReal.mul_ne_top ((uniformFinPMF N).apply_ne_top i)
        ((T (x i) (u i) (empiricalPMF x)).apply_ne_top y))]
    simp_rw [ENNReal.toReal_mul, uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum]
  rw [hL, hR]
  exact sum_empiricalPMF_empDisintegration x u (fun z a ↦ (T z a (empiricalPMF x) y).toReal)

/-- One-step empirical TV concentration bound for the measure-valued MDP transition `empMdpStep`
around the mean-field step under `empDisintegration`. -/
theorem sum_empMdpStep_pmfTvDist_le {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (x : Fin N → X) (u : Fin N → U) :
    ∑ μ' : EmpState X N,
        (empMdpStep N T (mkEmpState x) (mkEmpState fun i ↦ (x i, u i)) μ').toReal *
          pmfTvDist μ'.1 (meanFieldStep T (empiricalPMF x) (empDisintegration x u)) ≤
      empConcConst X N := by
  rw [empMdpStep_mkEmpState, sum_map_toReal_mul, vecTeamStep_def,
    meanFieldStep_empDisintegration]
  simpa only [coe_mkEmpState] using
    empDistError_prodPMF_le_empConcConst N (fun i ↦ T (x i) (u i) (empiricalPMF x))

/-- Pushing `uniformFinPMF N` through `i ↦ policyStepKernel T (empiricalPMF x) γ (x i)`
recovers `meanFieldStep T (empiricalPMF x) γ`. -/
lemma meanFieldStep_eq_uniformFinPMF_bind {X U : Type*} {N : ℕ} [NeZero N]
    (T : X → U → PMF X → PMF X) (x : Fin N → X) (γ : X → PMF U) :
    (uniformFinPMF N).bind (fun i ↦ policyStepKernel T (empiricalPMF x) γ (x i)) =
      meanFieldStep T (empiricalPMF x) γ := by
  rw [meanFieldStep_def, empiricalPMF_def, PMF.bind_map]; rfl

/-- One-step empirical TV concentration bound for the symmetric `N`-agent transition `symStepLaw`
around `meanFieldStep`. -/
theorem sum_symStepLaw_pmfTvDist_le {X U : Type*} [Fintype X] (N : ℕ) [NeZero N]
    (T : X → U → PMF X → PMF X) (x : Fin N → X) (γ : X → PMF U) :
    ∑ x' : Fin N → X,
        (symStepLaw N T x γ x').toReal *
          pmfTvDist (empiricalPMF x') (meanFieldStep T (empiricalPMF x) γ) ≤
      empConcConst X N := by
  rw [symStepLaw_def, ← meanFieldStep_eq_uniformFinPMF_bind T x γ]
  exact empDistError_prodPMF_le_empConcConst N
    (fun i ↦ policyStepKernel T (empiricalPMF x) γ (x i))

/-- Any `μ : EmpState X N` and admissible joint action `Θ ∈ empAdmActions U μ` admit state and
action tuple representatives `(x, u)`. -/
lemma exists_rep_of_mem_empAdmActions {X U : Type*} [Fintype X] [Fintype U]
    {N : ℕ} [NeZero N] (μ : EmpState X N) {Θ : EmpState (X × U) N}
    (hΘ : Θ ∈ empAdmActions U μ) :
    ∃ (x : Fin N → X) (u : Fin N → U),
      mkEmpState x = μ ∧ mkEmpState (fun i ↦ (x i, u i)) = Θ := by
  classical
  obtain ⟨x, hx⟩ := mkEmpState_surjective μ
  have himg := empAdmActions_eq_image (U := U) μ (by rw [← hx, coe_mkEmpState])
  rw [himg, @Finset.mem_image _ _ (Classical.decEq _)] at hΘ
  obtain ⟨u, _, hu⟩ := hΘ
  exact ⟨x, u, hx, hu⟩

/-- Averaged Bellman upper bound for `measMdpOptCost` under a symmetric randomized policy
`γ : X → PMF U`. -/
theorem measMdpOptCost_le_symStepLaw_bellman {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    (N : ℕ) [NeZero N] (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : Fin N → X) (γ : X → PMF U) :
    measMdpOptCost N T c β (mkEmpState x) ≤
      meanFieldCost c (empiricalPMF x) γ +
        β * ∑ x' : Fin N → X, (symStepLaw N T x γ x').toReal *
          measMdpOptCost N T c β (mkEmpState x') := by
  let P : PMF (Fin N → U) := prodPMF (fun i ↦ γ (x i))
  have hpt (u : Fin N → U) : measMdpOptCost N T c β (mkEmpState x) ≤
      vecTeamStageCost N c x u + β * ∑ x' : Fin N → X,
        (vecTeamStep N T x u x').toReal * measMdpOptCost N T c β (mkEmpState x') := by
    have hΘ : mkEmpState (fun i ↦ (x i, u i)) ∈ empAdmActions U (mkEmpState x) := by
      rw [mem_empAdmActions_iff, coe_mkEmpState, coe_mkEmpState, empiricalPMF_map]; rfl
    have hb := measMdpOptCost_le_bellman N T c hβ0 hβ1 (mkEmpState x) hΘ
    rwa [coe_mkEmpState, coe_mkEmpState, empiricalStageCost_empiricalPMF, ← vecTeamStageCost_def,
      empMdpStep_mkEmpState, sum_map_toReal_mul] at hb
  have havg : ∑ u : Fin N → U, (P u).toReal * measMdpOptCost N T c β (mkEmpState x) ≤
      ∑ u : Fin N → U, (P u).toReal * (vecTeamStageCost N c x u + β * ∑ x' : Fin N → X,
        (vecTeamStep N T x u x').toReal * measMdpOptCost N T c β (mkEmpState x')) :=
    Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hpt u) ENNReal.toReal_nonneg
  have hlhs : ∑ u : Fin N → U, (P u).toReal * measMdpOptCost N T c β (mkEmpState x) =
      measMdpOptCost N T c β (mkEmpState x) := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one P, one_mul]
  have hcost : ∑ u : Fin N → U, (P u).toReal * vecTeamStageCost N c x u =
      meanFieldCost c (empiricalPMF x) γ := by
    have coord (i : Fin N) : ∑ u : Fin N → U,
        (P u).toReal * c (x i) (u i) (empiricalPMF x) =
        ∑ a : U, (γ (x i) a).toReal * c (x i) a (empiricalPMF x) := by
      have hm := sum_map_toReal_mul P (fun u ↦ u i) (fun a ↦ c (x i) a (empiricalPMF x))
      dsimp only [P] at hm; rw [map_eval_prodPMF] at hm; exact hm.symm
    have hswap : ∑ u : Fin N → U, (P u).toReal * vecTeamStageCost N c x u =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ u : Fin N → U,
          (P u).toReal * c (x i) (u i) (empiricalPMF x) := by
      simp_rw [vecTeamStageCost_def, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hswap]; simp_rw [coord]
    have hemp := sum_map_toReal_mul (uniformFinPMF N) x
      (fun z ↦ ∑ a : U, (γ z a).toReal * c z a (empiricalPMF x))
    rw [← empiricalPMF_def, ← meanFieldCost_def] at hemp; rw [hemp]
    simp_rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
  have hbind : P.bind (vecTeamStep N T x) = symStepLaw N T x γ := by
    ext yVec; rw [PMF.bind_apply, symStepLaw_def, prodPMF_apply, tsum_fintype]; dsimp only [P]
    simp_rw [vecTeamStep_def, prodPMF_apply, policyStepKernel_def, PMF.bind_apply, tsum_fintype,
      ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun i a ↦ γ (x i) a * T (x i) a (empiricalPMF x) (yVec i)).symm
  have hstep : ∑ u : Fin N → U, (P u).toReal * (β * ∑ x' : Fin N → X,
        (vecTeamStep N T x u x').toReal * measMdpOptCost N T c β (mkEmpState x')) =
      β * ∑ x' : Fin N → X, (symStepLaw N T x γ x').toReal *
        measMdpOptCost N T c β (mkEmpState x') := by
    simp_rw [mul_left_comm (P _).toReal β, ← Finset.mul_sum, ← sum_bind_toReal_mul, hbind]
  simp_rw [mul_add, Finset.sum_add_distrib] at havg
  rw [hlhs, hcost, hstep] at havg; exact havg

end EmpiricalDisintegration

section MeanFieldLimit

private lemma abs_infOptCost_sub_le_linear {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β ε : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hε : 0 < ε) :
    ∃ L ≥ 0, ∀ μ μ' : PMF X,
      |infOptCost T c β μ - infOptCost T c β μ'| ≤ (1 - β) * (ε / 2) + L * pmfTvDist μ μ' := by
  let M_c := lipschitzCostBound c K_c
  have hMc : 0 ≤ M_c := lipschitzCostBound_nonneg c K_c
  have hbd : IsBoundedCost c M_c := hc.isBoundedCost_lipschitzCostBound
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_abs_infOptCost_sub_lt hT hc hβ0 hβ1 (mul_pos h1β (half_pos hε))
  refine ⟨(2 * M_c / (1 - β)) / δ, by positivity, fun μ μ' ↦ ?_⟩
  by_cases hlt : pmfTvDist μ μ' < δ
  · exact (hδ μ μ' hlt).le.trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (pmfTvDist_nonneg μ μ')))
  · push Not at hlt
    have hbd_diff : |infOptCost T c β μ - infOptCost T c β μ'| ≤ 2 * M_c / (1 - β) := by
      have hadd := add_le_add (abs_infOptCost_le T hbd hβ0 hβ1 μ)
        (abs_infOptCost_le T hbd hβ0 hβ1 μ')
      rw [← add_div, ← two_mul] at hadd
      exact (abs_sub _ _).trans hadd
    have hdiv : 1 ≤ pmfTvDist μ μ' / δ := (one_le_div hδ_pos).mpr hlt
    have hmul : 2 * M_c / (1 - β) ≤ ((2 * M_c / (1 - β)) / δ) * pmfTvDist μ μ' := by
      calc 2 * M_c / (1 - β) = (2 * M_c / (1 - β)) * 1 := (mul_one _).symm
        _ ≤ (2 * M_c / (1 - β)) * (pmfTvDist μ μ' / δ) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ((2 * M_c / (1 - β)) / δ) * pmfTvDist μ μ' := by ring
    linarith [mul_pos h1β (half_pos hε)]

private lemma sum_toReal_mul_le_of_conc {α : Type*} [Fintype α]
    (p : PMF α) (f d : α → ℝ) {B L M : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a, f a ≤ B + L * d a) (hd : ∑ a, (p a).toReal * d a ≤ M) :
    ∑ a, (p a).toReal * f a ≤ B + L * M := by
  calc ∑ a, (p a).toReal * f a
      ≤ ∑ a, (p a).toReal * (B + L * d a) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = B + L * ∑ a, (p a).toReal * d a := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
          one_mul, mul_left_comm _ L, ← Finset.mul_sum]
    _ ≤ B + L * M := by linarith [mul_le_mul_of_nonneg_left hd hL]

private lemma tendsto_of_bellman_sup_bound {X : Type*} [Fintype X]
    (F : ℕ → ℝ) (hF_nn : ∀ N, 0 ≤ F N) {β : ℝ} (hβ1 : β < 1)
    (hstep : ∀ ε > 0, ∃ L : ℝ, ∀ N : ℕ,
      F N ≤ β * (F N + (1 - β) * (ε / 2) + L * empConcConst X (N + 1))) :
    Tendsto F atTop (𝓝 0) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨L, hL⟩ := hstep ε hε
  have htend_tail : Tendsto (fun N : ℕ ↦ (β / (1 - β)) * L * empConcConst X (N + 1))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_empConcConst_zero X).const_mul ((β / (1 - β)) * L)
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp ((tendsto_order.mp htend_tail).2 (ε / 2) (half_pos hε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h1βF : (1 - β) * F N ≤ β * ((1 - β) * (ε / 2) + L * empConcConst X (N + 1)) := by
    linarith [hL N]
  rw [← le_div_iff₀' h1β] at h1βF
  have hF_le : F N ≤ β * (ε / 2) + (β / (1 - β)) * L * empConcConst X (N + 1) :=
    h1βF.trans_eq (by field_simp [h1β.ne'])
  have hβeps : β * (ε / 2) ≤ ε / 2 := mul_le_of_le_one_left (half_pos hε).le hβ1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF_nn N)]
  linarith [hN₀ N hN]

private lemma tendsto_infOptCost_of_tendsto_pmfTvDist {X U : Type*} [Fintype X] [Fintype U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {μ₀ : PMF X} {μN : ℕ → PMF X}
    (hμ : Tendsto (fun N ↦ pmfTvDist (μN N) μ₀) atTop (𝓝 0)) :
    Tendsto (fun N ↦ infOptCost T c β (μN N)) atTop (𝓝 (infOptCost T c β μ₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_abs_infOptCost_sub_lt hT hc hβ0 hβ1 hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hμ) δ hδ_pos
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hd : pmfTvDist (μN N) μ₀ < δ := by
    have h := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pmfTvDist_nonneg _ _)] at h
  rw [Real.dist_eq]; exact hδ (μN N) μ₀ hd

/-- Uniform convergence of finite-population optimal values `measMdpOptCost (N + 1)` to
`infOptCost` over all `EmpState X (N + 1)` as `N → ∞`, without assuming `β * K < 1`. -/
theorem tendsto_sup_abs_measMdpOptCost_sub_infOptCost {X U : Type*} [Fintype X] [Fintype U]
    [Nonempty U] {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Tendsto (fun N : ℕ ↦
        ⨆ μ : EmpState X (N + 1), |measMdpOptCost (N + 1) T c β μ - infOptCost T c β μ.1|)
      atTop (𝓝 0) := by
  by_cases hX : Nonempty X
  · have hbd : IsBoundedCost c (lipschitzCostBound c K_c) := hc.isBoundedCost_lipschitzCostBound
    obtain ⟨gInf, hgInf⟩ := exists_optimal_stationary_policy hT hc hβ0 hβ1
    refine tendsto_of_bellman_sup_bound (X := X) _ (fun N ↦ ?_) hβ1 fun ε hε ↦ ?_
    · exact (abs_nonneg _).trans (le_ciSup (Finite.bddAbove_range fun ν : EmpState X (N + 1) ↦
        |measMdpOptCost (N + 1) T c β ν - infOptCost T c β ν.1|)
        (mkEmpState fun _ ↦ Classical.arbitrary X))
    · obtain ⟨L, hL0, hLip⟩ := abs_infOptCost_sub_le_linear hT hc hβ0 hβ1 hε
      refine ⟨L, fun N ↦ ?_⟩
      let S := ⨆ μ : EmpState X (N + 1),
        |measMdpOptCost (N + 1) T c β μ - infOptCost T c β μ.1|
      have hne : Nonempty (EmpState X (N + 1)) := ⟨mkEmpState fun _ ↦ Classical.arbitrary X⟩
      have hS_ge (μ : EmpState X (N + 1)) :
          |measMdpOptCost (N + 1) T c β μ - infOptCost T c β μ.1| ≤ S :=
        le_ciSup (Finite.bddAbove_range fun ν : EmpState X (N + 1) ↦
          |measMdpOptCost (N + 1) T c β ν - infOptCost T c β ν.1|) μ
      refine ciSup_le fun μ ↦ abs_le.mpr ⟨?_, ?_⟩
      · let Θ := conGreedy (empAdmActions U) empAdmActions_nonempty (empMdpStep (N + 1) T)
          (fun ν Ψ ↦ empiricalStageCost c ν.1 Ψ.1) hβ0 hβ1 μ
        have hΘ : Θ ∈ empAdmActions U μ := conGreedy_mem _ _ _ _ hβ0 hβ1 μ
        have hbell : empiricalStageCost c μ.1 Θ.1 +
            β * ∑ μ' : EmpState X (N + 1),
              (empMdpStep (N + 1) T μ Θ μ').toReal * measMdpOptCost (N + 1) T c β μ' =
            measMdpOptCost (N + 1) T c β μ := by
          simp_rw [measMdpOptCost_eq_conOptVal (N + 1) T c hβ0 hβ1]
          exact conGreedy_bellman (empAdmActions U) empAdmActions_nonempty
            (empMdpStep (N + 1) T) (fun ν Ψ ↦ empiricalStageCost c ν.1 Ψ.1) hβ0 hβ1 μ
        obtain ⟨x, u, hxm, hΘm⟩ := exists_rep_of_mem_empAdmActions μ hΘ
        have hx1 : empiricalPMF x = μ.1 := by rw [← hxm, coe_mkEmpState]
        have hΘ1 : empiricalPMF (fun i ↦ (x i, u i)) = Θ.1 := by rw [← hΘm, coe_mkEmpState]
        let γ : X → PMF U := empDisintegration x u
        have hcost : meanFieldCost c μ.1 γ = empiricalStageCost c μ.1 Θ.1 := by
          rw [← hx1, ← hΘ1]; exact meanFieldCost_empDisintegration c x u
        have hinf := infOptCost_le_bellman T hbd hβ0 hβ1 μ.1 γ
        rw [hcost] at hinf
        have hconc := sum_empMdpStep_pmfTvDist_le (N + 1) T x u
        rw [hxm, hΘm, hx1] at hconc
        have hsum_diff := sum_toReal_mul_le_of_conc (empMdpStep (N + 1) T μ Θ)
          (fun μ' ↦ infOptCost T c β (meanFieldStep T μ.1 γ) -
            measMdpOptCost (N + 1) T c β μ')
          (fun μ' ↦ pmfTvDist μ'.1 (meanFieldStep T μ.1 γ))
          (B := S + (1 - β) * (ε / 2)) hL0 (fun μ' ↦ by
            have hA := (le_abs_self _).trans (hLip (meanFieldStep T μ.1 γ) μ'.1)
            rw [pmfTvDist_comm] at hA
            have hB := (neg_le_abs _).trans (hS_ge μ'); rw [neg_sub] at hB; linarith) hconc
        have h1 : infOptCost T c β (meanFieldStep T μ.1 γ) =
            ∑ μ' : EmpState X (N + 1), (empMdpStep (N + 1) T μ Θ μ').toReal *
              infOptCost T c β (meanFieldStep T μ.1 γ) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        have hdiff_eq : infOptCost T c β (meanFieldStep T μ.1 γ) -
            ∑ μ' : EmpState X (N + 1),
              (empMdpStep (N + 1) T μ Θ μ').toReal * measMdpOptCost (N + 1) T c β μ' =
            ∑ μ' : EmpState X (N + 1), (empMdpStep (N + 1) T μ Θ μ').toReal *
              (infOptCost T c β (meanFieldStep T μ.1 γ) -
                measMdpOptCost (N + 1) T c β μ') := by
          conv_lhs => rw [h1]
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [← hdiff_eq] at hsum_diff
        linarith [mul_le_mul_of_nonneg_left hsum_diff hβ0]
      · obtain ⟨x, hxm⟩ := mkEmpState_surjective μ
        have hx1 : empiricalPMF x = μ.1 := by rw [← hxm, coe_mkEmpState]
        let γ : X → PMF U := gInf μ.1
        have hpol := infPolicyCost_bellman T hbd hβ0 hβ1 μ.1 gInf
        rw [hgInf μ.1, hgInf (meanFieldStep T μ.1 γ)] at hpol
        have hfin := measMdpOptCost_le_symStepLaw_bellman (N + 1) T c hβ0 hβ1 x γ
        rw [hxm, hx1] at hfin
        have hconc := sum_symStepLaw_pmfTvDist_le (N + 1) T x γ
        rw [hx1] at hconc
        have hsum_diff := sum_toReal_mul_le_of_conc (symStepLaw (N + 1) T x γ)
          (fun x' ↦ measMdpOptCost (N + 1) T c β (mkEmpState x') -
            infOptCost T c β (meanFieldStep T μ.1 γ))
          (fun x' ↦ pmfTvDist (empiricalPMF x') (meanFieldStep T μ.1 γ))
          (B := S + (1 - β) * (ε / 2)) hL0 (fun x' ↦ by
            have hA := (le_abs_self _).trans (hLip (empiricalPMF x') (meanFieldStep T μ.1 γ))
            have hB := (le_abs_self _).trans (hS_ge (mkEmpState x'))
            rw [coe_mkEmpState] at hB; linarith) hconc
        have h1 : infOptCost T c β (meanFieldStep T μ.1 γ) =
            ∑ x' : Fin (N + 1) → X, (symStepLaw (N + 1) T x γ x').toReal *
              infOptCost T c β (meanFieldStep T μ.1 γ) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        have hdiff_eq : (∑ x' : Fin (N + 1) → X, (symStepLaw (N + 1) T x γ x').toReal *
              measMdpOptCost (N + 1) T c β (mkEmpState x')) -
            infOptCost T c β (meanFieldStep T μ.1 γ) =
            ∑ x' : Fin (N + 1) → X, (symStepLaw (N + 1) T x γ x').toReal *
              (measMdpOptCost (N + 1) T c β (mkEmpState x') -
                infOptCost T c β (meanFieldStep T μ.1 γ)) := by
          conv_lhs => rw [h1]
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [← hdiff_eq] at hsum_diff
        linarith [mul_le_mul_of_nonneg_left hsum_diff hβ0]
  · have hemp (N : ℕ) : IsEmpty (EmpState X (N + 1)) :=
      ⟨fun μ ↦ hX ⟨(PMF.support_nonempty μ.1).nonempty.some⟩⟩
    have hzero : (fun N : ℕ ↦
        ⨆ μ : EmpState X (N + 1), |measMdpOptCost (N + 1) T c β μ - infOptCost T c β μ.1|) =
        fun _ ↦ 0 := funext fun N ↦ by
      let _ := hemp N; exact Real.iSup_of_isEmpty _
    rw [hzero]; exact tendsto_const_nhds

/-- Uniform convergence of finite-population closed-loop costs `symClosedLoopCost (N + 1)` under
any optimal stationary infinite-population policy `gInf` to `infOptCost` as `N → ∞`, without
requiring `β * K < 1` or continuity of `gInf`. -/
theorem tendsto_sup_abs_symClosedLoopCost_sub_infOptCost {X U : Type*} [Fintype X] [Fintype U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {gInf : PMF X → X → PMF U}
    (hg : ∀ μ : PMF X, infPolicyCost T c β μ gInf = infOptCost T c β μ) :
    Tendsto (fun N : ℕ ↦ ⨆ x : Fin (N + 1) → X,
        |symClosedLoopCost (N + 1) T c β x gInf - infOptCost T c β (empiricalPMF x)|)
      atTop (𝓝 0) := by
  by_cases hX : Nonempty X
  · let _ : Nonempty U :=
      ⟨(PMF.support_nonempty (gInf (PMF.pure hX.some) hX.some)).nonempty.some⟩
    have hbd : IsBoundedCost c (lipschitzCostBound c K_c) := hc.isBoundedCost_lipschitzCostBound
    refine tendsto_of_bellman_sup_bound (X := X) _ (fun N ↦ ?_) hβ1 fun ε hε ↦ ?_
    · exact (abs_nonneg _).trans (le_ciSup (Finite.bddAbove_range fun y : Fin (N + 1) → X ↦
        |symClosedLoopCost (N + 1) T c β y gInf - infOptCost T c β (empiricalPMF y)|)
        (fun _ ↦ hX.some))
    · obtain ⟨L, hL0, hLip⟩ := abs_infOptCost_sub_le_linear hT hc hβ0 hβ1 hε
      refine ⟨L, fun N ↦ ?_⟩
      let S := ⨆ x : Fin (N + 1) → X,
        |symClosedLoopCost (N + 1) T c β x gInf - infOptCost T c β (empiricalPMF x)|
      have hne : Nonempty (Fin (N + 1) → X) := ⟨fun _ ↦ hX.some⟩
      have hS_ge (x : Fin (N + 1) → X) :
          |symClosedLoopCost (N + 1) T c β x gInf - infOptCost T c β (empiricalPMF x)| ≤ S :=
        le_ciSup (Finite.bddAbove_range fun y : Fin (N + 1) → X ↦
          |symClosedLoopCost (N + 1) T c β y gInf - infOptCost T c β (empiricalPMF y)|) x
      refine ciSup_le fun x ↦ ?_
      let μ := empiricalPMF x; let γ := gInf μ
      have hfin := symClosedLoopCost_bellman (N + 1) T c hβ0 hβ1 x gInf
      have hpol := infPolicyCost_bellman T hbd hβ0 hβ1 μ gInf
      rw [hg μ, hg (meanFieldStep T μ γ)] at hpol
      have h1 : infOptCost T c β (meanFieldStep T μ γ) =
          ∑ x' : Fin (N + 1) → X, (symStepLaw (N + 1) T x γ x').toReal *
            infOptCost T c β (meanFieldStep T μ γ) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hdiff : symClosedLoopCost (N + 1) T c β x gInf - infOptCost T c β μ =
          β * ∑ x' : Fin (N + 1) → X, (symStepLaw (N + 1) T x γ x').toReal *
            (symClosedLoopCost (N + 1) T c β x' gInf -
              infOptCost T c β (meanFieldStep T μ γ)) := by
        rw [hfin, hpol]; dsimp only [μ, γ]; rw [add_sub_add_left_eq_sub, ← mul_sub]; congr 1
        conv_lhs => rw [h1]
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsum_abs : |∑ x' : Fin (N + 1) → X, (symStepLaw (N + 1) T x γ x').toReal *
            (symClosedLoopCost (N + 1) T c β x' gInf -
              infOptCost T c β (meanFieldStep T μ γ))| ≤
          S + (1 - β) * (ε / 2) + L * empConcConst X (N + 1) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp_rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact sum_toReal_mul_le_of_conc (symStepLaw (N + 1) T x γ)
          (fun x' ↦ |symClosedLoopCost (N + 1) T c β x' gInf -
            infOptCost T c β (meanFieldStep T μ γ)|)
          (fun x' ↦ pmfTvDist (empiricalPMF x') (meanFieldStep T μ γ))
          (B := S + (1 - β) * (ε / 2)) hL0 (fun x' ↦ by
            have hA := hLip (empiricalPMF x') (meanFieldStep T μ γ)
            have hB := hS_ge x'
            linarith [abs_sub_le (symClosedLoopCost (N + 1) T c β x' gInf)
              (infOptCost T c β (empiricalPMF x')) (infOptCost T c β (meanFieldStep T μ γ))])
          (sum_symStepLaw_pmfTvDist_le (N + 1) T x γ)
      rw [hdiff, abs_mul, abs_of_nonneg hβ0]
      exact mul_le_mul_of_nonneg_left hsum_abs hβ0
  · have hemp (N : ℕ) : IsEmpty (Fin (N + 1) → X) := ⟨fun x ↦ hX ⟨x 0⟩⟩
    have hzero : (fun N : ℕ ↦ ⨆ x : Fin (N + 1) → X,
        |symClosedLoopCost (N + 1) T c β x gInf - infOptCost T c β (empiricalPMF x)|) =
        fun _ ↦ 0 := funext fun N ↦ by
      let _ := hemp N; exact Real.iSup_of_isEmpty _
    rw [hzero]; exact tendsto_const_nhds

/-- **Theorem 1.2 (i)**: Under Lipschitz continuity of `T` and `c` (`IsLipschitzKernel T K_f`,
`IsLipschitzCost c K_c`) and `0 ≤ β < 1` (without assuming `β * K < 1`), for any sequence
`μN : (N : ℕ) → EmpState X (N + 1)` converging in TV distance to `μ₀`, the finite-population
optimal value `measMdpOptCost (N + 1) T c β (μN N)` converges to `infOptCost T c β μ₀`. -/
theorem thm1_2_opt_val_tendsto {X U : Type*} [Fintype X] [Fintype U] [Nonempty U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ₀ : PMF X) (μN : (N : ℕ) → EmpState X (N + 1))
    (hμ : Tendsto (fun N ↦ pmfTvDist (μN N).1 μ₀) atTop (𝓝 0)) :
    Tendsto (fun N ↦ measMdpOptCost (N + 1) T c β (μN N)) atTop (𝓝 (infOptCost T c β μ₀)) := by
  have h1 : Tendsto (fun N ↦ measMdpOptCost (N + 1) T c β (μN N) -
      infOptCost T c β (μN N).1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by
      rw [Real.norm_eq_abs]
      exact le_ciSup (Finite.bddAbove_range fun μ : EmpState X (N + 1) ↦
        |measMdpOptCost (N + 1) T c β μ - infOptCost T c β μ.1|) (μN N))
      (tendsto_sup_abs_measMdpOptCost_sub_infOptCost hT hc hβ0 hβ1)
  have h2 := tendsto_infOptCost_of_tendsto_pmfTvDist hT hc hβ0 hβ1 hμ
  simpa only [sub_add_cancel, zero_add] using h1.add h2

/-- **Theorem 1.2 (ii)**: Under Lipschitz continuity of `T` and `c` and `0 ≤ β < 1` (without
assuming `β * K < 1`), if `gInf` is any optimal stationary policy for the infinite-population
problem (`∀ μ, infPolicyCost T c β μ gInf = infOptCost T c β μ`) and `empiricalPMF (xN N) → μ₀`
in TV distance, then the finite-population closed-loop cost
`symClosedLoopCost (N + 1) T c β (xN N) gInf` converges to `infOptCost T c β μ₀`. -/
theorem thm1_2_inf_policy_tendsto {X U : Type*} [Fintype X] [Fintype U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {gInf : PMF X → X → PMF U}
    (hg : ∀ μ : PMF X, infPolicyCost T c β μ gInf = infOptCost T c β μ)
    (μ₀ : PMF X) (xN : (N : ℕ) → Fin (N + 1) → X)
    (hx : Tendsto (fun N ↦ pmfTvDist (empiricalPMF (xN N)) μ₀) atTop (𝓝 0)) :
    Tendsto (fun N ↦ symClosedLoopCost (N + 1) T c β (xN N) gInf) atTop
      (𝓝 (infOptCost T c β μ₀)) := by
  have h1 : Tendsto (fun N ↦ symClosedLoopCost (N + 1) T c β (xN N) gInf -
      infOptCost T c β (empiricalPMF (xN N))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by
      rw [Real.norm_eq_abs]
      exact le_ciSup (Finite.bddAbove_range fun x : Fin (N + 1) → X ↦
        |symClosedLoopCost (N + 1) T c β x gInf - infOptCost T c β (empiricalPMF x)|) (xN N))
      (tendsto_sup_abs_symClosedLoopCost_sub_infOptCost hT hc hβ0 hβ1 hg)
  have h2 := tendsto_infOptCost_of_tendsto_pmfTvDist hT hc hβ0 hβ1 hx
  simpa only [sub_add_cancel, zero_add] using h1.add h2

/-- Near-optimality gap vanishes as `N → ∞`: for any optimal infinite-population stationary
policy `gInf` and any sequence `xN : (N : ℕ) → Fin (N + 1) → X`, the suboptimality gap
`symClosedLoopCost (N + 1) T c β (xN N) gInf - measMdpOptCost (N + 1) T c β (mkEmpState (xN N))`
converges to `0`. -/
theorem thm1_2_inf_policy_sub_opt_tendsto {X U : Type*} [Fintype X] [Fintype U]
    {T : X → U → PMF X → PMF X} {c : X → U → PMF X → ℝ} {K_f K_c β : ℝ}
    (hT : IsLipschitzKernel T K_f) (hc : IsLipschitzCost c K_c)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {gInf : PMF X → X → PMF U}
    (hg : ∀ μ : PMF X, infPolicyCost T c β μ gInf = infOptCost T c β μ)
    (xN : (N : ℕ) → Fin (N + 1) → X) :
    Tendsto (fun N ↦ symClosedLoopCost (N + 1) T c β (xN N) gInf -
        measMdpOptCost (N + 1) T c β (mkEmpState (xN N)))
      atTop (𝓝 0) := by
  let _ : Nonempty U :=
    ⟨(PMF.support_nonempty (gInf (empiricalPMF (xN 0)) (xN 0 0))).nonempty.some⟩
  have h1 : Tendsto (fun N ↦ symClosedLoopCost (N + 1) T c β (xN N) gInf -
      infOptCost T c β (empiricalPMF (xN N))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by
      rw [Real.norm_eq_abs]
      exact le_ciSup (Finite.bddAbove_range fun x : Fin (N + 1) → X ↦
        |symClosedLoopCost (N + 1) T c β x gInf - infOptCost T c β (empiricalPMF x)|) (xN N))
      (tendsto_sup_abs_symClosedLoopCost_sub_infOptCost hT hc hβ0 hβ1 hg)
  have h2 : Tendsto (fun N ↦ measMdpOptCost (N + 1) T c β (mkEmpState (xN N)) -
      infOptCost T c β (empiricalPMF (xN N))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by
      rw [Real.norm_eq_abs, ← coe_mkEmpState (xN N)]
      exact le_ciSup (Finite.bddAbove_range fun μ : EmpState X (N + 1) ↦
        |measMdpOptCost (N + 1) T c β μ - infOptCost T c β μ.1|) (mkEmpState (xN N)))
      (tendsto_sup_abs_measMdpOptCost_sub_infOptCost hT hc hβ0 hβ1)
  simpa only [sub_sub_sub_cancel_right, sub_self] using h1.sub h2

/-- Joint non-vacuity witness instantiating `thm1_2_opt_val_tendsto`, `thm1_2_inf_policy_tendsto`,
and `thm1_2_inf_policy_sub_opt_tendsto` on the quadratic transition kernel `ex3T` with linear cost
`c(x, u, μ) = (μ 0).toReal` at `β = 3 / 4`, where
`β * (K_f + mfcDobrushinCoeff ex3T) = 3 / 2 ≥ 1`, and an alternating sequence `xN` converging to
`uniformFin2`. -/
theorem thm1_2_nonvacuity :
    let c₀ : Fin 2 → Unit → PMF (Fin 2) → ℝ := fun _ _ μ ↦ (μ 0).toReal
    let xN : (N : ℕ) → Fin (N + 1) → Fin 2 := fun _ i ↦ if i.val % 2 = 0 then 0 else 1
    let gInf : PMF (Fin 2) → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure ()
    IsLipschitzKernel ex3T 2 ∧ IsLipschitzCost c₀ 1 ∧
      (3 / 4 : ℝ) * (2 + mfcDobrushinCoeff ex3T) ≥ 1 ∧
      Tendsto (fun N ↦ pmfTvDist (empiricalPMF (xN N)) uniformFin2) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ measMdpOptCost (N + 1) ex3T c₀ (3 / 4) (mkEmpState (xN N)))
        atTop (𝓝 (infOptCost ex3T c₀ (3 / 4) uniformFin2)) ∧
      Tendsto (fun N ↦ symClosedLoopCost (N + 1) ex3T c₀ (3 / 4) (xN N) gInf)
        atTop (𝓝 (infOptCost ex3T c₀ (3 / 4) uniformFin2)) ∧
      Tendsto (fun N ↦ symClosedLoopCost (N + 1) ex3T c₀ (3 / 4) (xN N) gInf -
          measMdpOptCost (N + 1) ex3T c₀ (3 / 4) (mkEmpState (xN N)))
        atTop (𝓝 0) := by
  intro c₀ xN gInf
  have hT := ex3T_isLipschitzKernel
  have hc : IsLipschitzCost c₀ 1 := (isLipschitzCost_iff _ _).mpr fun _ _ μ μ' ↦ by
    rw [pmfTvDist_fin_two]; dsimp only [c₀]; linarith
  have hK : (3 / 4 : ℝ) * (2 + mfcDobrushinCoeff ex3T) ≥ 1 := by
    rw [ex3T_mfcDobrushinCoeff_eq_zero]; norm_num
  have hcard (N : ℕ) :
      (Finset.univ.filter fun i : Fin (N + 1) ↦ xN N i = 0).card = N / 2 + 1 := by
    have heq (M : ℕ) : (Finset.univ.filter fun i : Fin (M + 1) ↦ xN M i = 0).card =
        ∑ i : Fin (M + 1), if i.val % 2 = 0 then 1 else 0 := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [xN]; by_cases h : i.val % 2 = 0 <;> simp [h]
    rw [heq]; induction N with
    | zero => simp
    | succ N ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
      by_cases h : (N + 1) % 2 = 0 <;> simp [h] <;> omega
  have hdist_le (N : ℕ) :
      pmfTvDist (empiricalPMF (xN N)) uniformFin2 ≤ 1 / (2 * ((N + 1 : ℕ) : ℝ)) := by
    rw [pmfTvDist_fin_two, toReal_empiricalPMF_apply, toReal_uniformFin2_apply, hcard N]
    have hNpos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hk1 : ((N + 1 : ℕ) : ℝ) ≤ ((2 * (N / 2 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hk2 : ((2 * (N / 2 + 1) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) + 1 :=
      by exact_mod_cast (by omega : 2 * (N / 2 + 1) ≤ N + 1 + 1)
    have hdiff_eq : ((N + 1 : ℕ) : ℝ)⁻¹ * ((N / 2 + 1 : ℕ) : ℝ) - 1 / 2 =
        (((2 * (N / 2 + 1) : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)) / (2 * ((N + 1 : ℕ) : ℝ)) := by
      push_cast at hk1 hk2 ⊢; field_simp [hNpos.ne']
    rw [hdiff_eq, abs_div, abs_of_nonneg (sub_nonneg.mpr hk1),
      abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlim : Tendsto (fun N : ℕ ↦ 1 / (2 * ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hx : Tendsto (fun N ↦ pmfTvDist (empiricalPMF (xN N)) uniformFin2) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ pmfTvDist_nonneg _ _) hdist_le hlim
  have hg : ∀ μ : PMF (Fin 2), infPolicyCost ex3T c₀ (3 / 4) μ gInf =
      infOptCost ex3T c₀ (3 / 4) μ := fun μ ↦ by
    obtain ⟨gStar, hgStar⟩ :=
      exists_optimal_stationary_policy hT hc (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)
    have hpol : ∀ ν : PMF (Fin 2), gInf ν = gStar ν := fun ν ↦ funext fun x ↦ by
      ext u; cases u
      have hp := (gInf ν x).sum_toReal_eq_one; have hq := (gStar ν x).sum_toReal_eq_one
      simp only [Fintype.sum_unique, PUnit.default_eq_unit] at hp hq
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
        (hp.trans hq.symm)
    rw [show gInf = gStar from funext hpol]; exact hgStar μ
  exact ⟨hT, hc, hK, hx,
    thm1_2_opt_val_tendsto hT hc (by norm_num) (by norm_num) uniformFin2
      (fun N ↦ mkEmpState (xN N)) (by simpa only [coe_mkEmpState] using hx),
    thm1_2_inf_policy_tendsto hT hc (by norm_num) (by norm_num) hg uniformFin2 xN hx,
    thm1_2_inf_policy_sub_opt_tendsto hT hc (by norm_num) (by norm_num) hg xN⟩

end MeanFieldLimit

end Papers.arxiv_2408_00991

end
