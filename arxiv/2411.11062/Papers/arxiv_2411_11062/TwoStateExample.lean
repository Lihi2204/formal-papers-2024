module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stachurski, Jingni Yang, Ziyue Yang,
   "Dynamic Programming: From Local Optimality to Global Optimality", arXiv:2411.11062,
   https://arxiv.org/abs/2411.11062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11062.LocalToGlobal

/-!
# Finite-State Discrete Irreducibility and Two-State Counterexample

Formalization of Section 5.4 of Stachurski, Yang, and Yang
(`arXiv:2411.11062v3`):
- Equivalence between strong irreducibility on $b\mathsf{X}$ and discrete irreducibility
  (mutual accessibility of all pairs of states) on finite state spaces.
- Explicit two-state, two-action discounted MDP counterexample (`\mathsf{X} = \{1, 2\}`,
  `\mathsf{A} = \{1, 2\}`, `\beta = 0.9`) possessing exactly two feasible policies `\sigma` and
  `\pi` with `P_\sigma = P_\pi = I_2`, demonstrating that all four irreducibility notions fail and
  that local optimality at a single state (and distributional local optimality) does not imply
  global optimality without irreducibility.

## Main declarations

- `Papers.arxiv_2411_11062.isStronglyIrreducible_iff_isDiscretelyIrreducible`:
  equivalence of strong irreducibility and discrete irreducibility on finite state spaces.
- `Papers.arxiv_2411_11062.twoStateMDP`,
  `Papers.arxiv_2411_11062.twoStatePolicySigma`,
  `Papers.arxiv_2411_11062.twoStatePolicyPi`: the two-state MDP and its two feasible policies.
- `Papers.arxiv_2411_11062.twoState_feasiblePolicy_eq`: classification `\Sigma = \{\sigma, \pi\}`.
- `Papers.arxiv_2411_11062.lifetimeValue_twoStatePolicySigma_zero`,
  `Papers.arxiv_2411_11062.lifetimeValue_twoStatePolicySigma_one`,
  `Papers.arxiv_2411_11062.lifetimeValue_twoStatePolicyPi_zero`,
  `Papers.arxiv_2411_11062.lifetimeValue_twoStatePolicyPi_one`,
  `Papers.arxiv_2411_11062.valueFunction_twoStateMDP_zero`,
  `Papers.arxiv_2411_11062.valueFunction_twoStateMDP_one`: exact value functions
  `v_\sigma = (10, 20)`, `v_\pi = (0, 20)`, and `v^* = (10, 20)`.
- `Papers.arxiv_2411_11062.twoState_counterexample_sharpness`: failure of irreducibility and
  local-to-global sharpness for `\pi`.

## Source correspondence

Corresponds to `opt.tex` (`arXiv:2411.11062v3`), Section 5.4:
- Lemma 5.9: `isStronglyIrreducible_iff_isDiscretelyIrreducible`,
  `StandardMDP.isStronglyIrreducible_kernelPolicy_iff_isDiscretelyIrreducible`.
- Two-state MDP example: `twoStateMDP`, `twoStatePolicySigma`,
  `twoStatePolicyPi`, `twoState_feasiblePolicy_eq`, `kernelPolicy_twoStatePolicySigma`,
  `kernelPolicy_twoStatePolicyPi`, `isOptimalPolicy_twoStatePolicySigma`, and
  `twoState_counterexample_sharpness`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BoundedContinuousFunction ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2411_11062

/-! ### Equivalence of Strong and Discrete Irreducibility on Finite Spaces -/

section FiniteIrreducibility

private lemma BoundedMeasurable.sum_apply_fin {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (F : ι → BoundedMeasurable X) (x : X) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- On a finite measurable space with measurable singletons, a Markov transition kernel is
strongly irreducible if and only if it is discretely irreducible. -/
theorem isStronglyIrreducible_iff_isDiscretelyIrreducible {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (Q : Kernel X X) [IsMarkovKernel Q] :
    IsStronglyIrreducible Q ↔ IsDiscretelyIrreducible Q := by
  classical
  by_cases hX : Nonempty X
  · let _ : Fintype X := Fintype.ofFinite X
    constructor
    · intro hStrong
      have hacc : ∀ a b : X, IsAccessible Q a b := by
        intro a b
        let f : BoundedMeasurable X :=
          BoundedMeasurable.indicator {b} (measurableSet_singleton b)
        have hf_nonneg : 0 ≤ f := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
        have hf_ne : f ≠ 0 := by
          intro hf0
          have hb : f b = 0 := by simp [hf0]
          simp [f, BoundedMeasurable.indicator_apply] at hb
        obtain ⟨m, hm⟩ := (isStronglyIrreducible_iff_dual_pos Q).mp hStrong f hf_nonneg hf_ne
          (BoundedMeasurable.pointEval a)
          (fun _ hg ↦ BoundedMeasurable.pointEval_nonneg a hg)
          (BoundedMeasurable.pointEval_ne_zero a)
        rw [BoundedMeasurable.pointEval_apply,
          markovOp_pow_indicator_apply Q m (measurableSet_singleton b) a] at hm
        rw [isAccessible_iff]
        refine ⟨m, pos_iff_ne_zero.mpr fun h0 ↦ ?_⟩
        simp [Measure.real, h0] at hm
      rw [isDiscretelyIrreducible_def]
      exact fun x y ↦ ⟨hacc x y, hacc y x⟩
    · intro hDisc
      rw [isStronglyIrreducible_iff_dual_pos]
      intro f hf_nonneg hf_ne μ hμ_pos hμ_ne
      have hex_y : ∃ y : X, 0 < f y := by
        by_contra h_all
        push Not at h_all
        apply hf_ne
        ext y
        exact le_antisymm (h_all y) (hf_nonneg y)
      obtain ⟨y_bar, hy_bar⟩ := hex_y
      have hg_expand : ∀ g : BoundedMeasurable X,
          g = ∑ x : X, g x • BoundedMeasurable.indicator {x} (measurableSet_singleton x) := by
        intro g
        ext z
        rw [BoundedMeasurable.sum_apply_fin]
        have hsum :
            (∑ x : X,
              (g x • BoundedMeasurable.indicator {x} (measurableSet_singleton x)) z) =
              ∑ x : X, if z = x then g x else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hzx : z = x <;>
            simp [hzx, BoundedMeasurable.smul_apply, BoundedMeasurable.indicator_apply]
        rw [hsum, Finset.sum_ite_eq]
        simp
      have hex_x : ∃ x : X,
          0 < μ (BoundedMeasurable.indicator {x} (measurableSet_singleton x)) := by
        by_contra h_all
        push Not at h_all
        have h_zero : ∀ x : X,
            μ (BoundedMeasurable.indicator {x} (measurableSet_singleton x)) = 0 := fun x ↦
          le_antisymm (h_all x)
            (hμ_pos _ (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z))
        apply hμ_ne
        ext g
        conv_lhs => rw [hg_expand g]
        rw [map_sum]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [map_smul, smul_eq_mul, h_zero x, mul_zero]
      obtain ⟨x_bar, hx_bar⟩ := hex_x
      obtain ⟨m, hm⟩ :=
        isAccessible_iff.mp ((isDiscretelyIrreducible_def Q).mp hDisc x_bar y_bar).1
      have : IsMarkovKernel (Q ^ m) := isMarkovKernel_pow Q m
      have hm_real : 0 < ((Q ^ m) x_bar).real {y_bar} :=
        ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
      let c : ℝ := f y_bar * ((Q ^ m) x_bar).real {y_bar}
      have hc_pos : 0 < c := mul_pos hy_bar hm_real
      let indX : BoundedMeasurable X :=
        BoundedMeasurable.indicator {x_bar} (measurableSet_singleton x_bar)
      let indY : BoundedMeasurable X :=
        BoundedMeasurable.indicator {y_bar} (measurableSet_singleton y_bar)
      have h_indY_le : f y_bar • indY ≤ f := by
        intro z
        by_cases hzy : z = y_bar
        · subst hzy
          simp [indY, BoundedMeasurable.smul_apply, BoundedMeasurable.indicator_apply]
        · have hfz : 0 ≤ f z := hf_nonneg z
          simp [indY, hzy, BoundedMeasurable.smul_apply, BoundedMeasurable.indicator_apply, hfz]
      have h_pow_mono : (markovOp Q ^ m) (f y_bar • indY) ≤ (markovOp Q ^ m) f := by
        intro z
        rw [markovOp_pow_apply, markovOp_pow_apply]
        exact integral_mono ((f y_bar • indY).integrable _) (f.integrable _) h_indY_le
      have h_low : c • indX ≤ (markovOp Q ^ m) f := by
        intro z
        by_cases hzx : z = x_bar
        · subst hzx
          have h_at_x : ((markovOp Q ^ m) (f y_bar • indY)) z = c := by
            rw [map_smul, BoundedMeasurable.smul_apply,
              markovOp_pow_indicator_apply Q m (measurableSet_singleton y_bar) z]
          have h_lhs : (c • indX) z = c := by
            simp [indX, BoundedMeasurable.smul_apply, BoundedMeasurable.indicator_apply]
          rw [h_lhs, ← h_at_x]
          exact h_pow_mono z
        · have h_rhs_nonneg : 0 ≤ ((markovOp Q ^ m) f) z := by
            rw [markovOp_pow_apply]
            exact integral_nonneg hf_nonneg
          simp [indX, hzx, BoundedMeasurable.smul_apply, BoundedMeasurable.indicator_apply,
            h_rhs_nonneg]
      have hμ_mono : μ (c • indX) ≤ μ ((markovOp Q ^ m) f) := by
        have h0 : 0 ≤ μ ((markovOp Q ^ m) f - c • indX) :=
          hμ_pos _ fun z ↦ sub_nonneg.mpr (h_low z)
        rw [map_sub] at h0
        exact sub_nonneg.mp h0
      rw [map_smul, smul_eq_mul] at hμ_mono
      exact ⟨m, (mul_pos hc_pos hx_bar).trans_le hμ_mono⟩
  · have : IsEmpty X := not_nonempty_iff.mp hX
    constructor
    · intro _
      rw [isDiscretelyIrreducible_def]
      intro x
      exact isEmptyElim x
    · intro _
      rw [isStronglyIrreducible_iff, isIrreducibleCLM_def]
      refine ⟨isPositiveCLM_markovOp Q, fun I _ _ ↦ Or.inl ?_⟩
      ext g
      simp only [Submodule.mem_bot]
      exact ⟨fun _ ↦ BoundedMeasurable.ext fun x ↦ isEmptyElim x, fun hg ↦ hg ▸ I.zero_mem⟩

namespace StandardMDP

/-- On a finite state space with measurable singletons, $P_\sigma$ is strongly irreducible if and
only if $P_\sigma$ is discretely irreducible. -/
theorem isStronglyIrreducible_kernelPolicy_iff_isDiscretelyIrreducible
    {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [Finite X] [MeasurableSingletonClass X]
    (M : StandardMDP X A) (σ : FeasiblePolicy M) :
    IsStronglyIrreducible (M.kernelPolicy σ) ↔ IsDiscretelyIrreducible (M.kernelPolicy σ) :=
  isStronglyIrreducible_iff_isDiscretelyIrreducible (M.kernelPolicy σ)

end StandardMDP

end FiniteIrreducibility

/-! ### Explicit Two-State Counterexample -/

section TwoStateCounterexample

/-- Discrete metric space instance on `Fin 2` compatible with its discrete topology. -/
local instance instMetricSpaceFin2 : MetricSpace (Fin 2) :=
  MetricSpace.ofDistTopology
    (fun x y : Fin 2 ↦ if x = y then 0 else 1)
    (fun _ ↦ by simp)
    (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
        by_cases hxy : x = y
        · exact hxy ▸ hx
        · simp [hxy] at hy
          linarith⟩,
      fun _ ↦ isOpen_discrete s⟩)
    (fun {x y} h ↦ by
      by_contra hne
      simp [hne] at h)

/-- Two-state, two-action discounted MDP counterexample (`0` represents state/action `1` and `1`
represents state/action `2`) with $\beta = 0.9$, $\Gamma(0) = \{0, 1\}$, $\Gamma(1) = \{1\}$,
rewards $r_{00} = 0$, $r_{01} = 1$, $r_{10} = 0$, $r_{11} = 2$, and deterministic absorbing
transitions $P(x, a, \cdot) = \delta_x$. -/
def twoStateMDP : StandardMDP (Fin 2) (Fin 2) where
  β := 9 / 10
  hβ_pos := by norm_num
  hβ_lt := by norm_num
  Γ x := if x = 0 then Set.univ else ({1} : Set (Fin 2))
  hΓ_nonempty x := by fin_cases x <;> simp
  hΓ_compact x := (Set.toFinite _).isCompact
  hΓ_uhc := upperHemicontinuous_iff.mpr fun x ↦ upperHemicontinuousAt_iff.mpr fun t ht ↦ by
    rw [nhds_discrete, Filter.eventually_pure]
    exact ht
  hΓ_lhc := lowerHemicontinuous_iff.mpr fun x ↦ lowerHemicontinuousAt_iff.mpr fun U _ hU ↦ by
    rw [nhds_discrete, Filter.eventually_pure]
    exact hU
  r x a := if a = 0 then 0 else if x = 0 then 1 else 2
  hr_bdd := ⟨2, fun x a _ ↦ by fin_cases x <;> fin_cases a <;> norm_num⟩
  hr_cont := continuous_of_discreteTopology.continuousOn
  P x _ := Measure.dirac x
  hP_prob _ _ _ := inferInstance
  hP_meas _ _ := Measurable.of_discrete
  hP_feller _ := continuous_of_discreteTopology.continuousOn

/-- The optimal stationary policy $\sigma(x) = 1$ (action `2` in 1-based indexing). -/
@[expose] def twoStatePolicySigma : FeasiblePolicy twoStateMDP where
  toFun _ := 1
  measurable' := measurable_const
  mem_Γ x := by fin_cases x <;> simp [twoStateMDP]

/-- The locally optimal but globally suboptimal stationary policy $\pi(x) = x$. -/
@[expose] def twoStatePolicyPi : FeasiblePolicy twoStateMDP where
  toFun x := x
  measurable' := measurable_id
  mem_Γ x := by fin_cases x <;> simp [twoStateMDP]

@[simp, grind =]
lemma twoStatePolicySigma_apply (x : Fin 2) : twoStatePolicySigma x = 1 := rfl

@[simp, grind =]
lemma twoStatePolicyPi_apply (x : Fin 2) : twoStatePolicyPi x = x := rfl

/-- The two feasible policies $\sigma$ and $\pi$ are distinct. -/
theorem twoStatePolicySigma_ne_twoStatePolicyPi :
    twoStatePolicySigma ≠ twoStatePolicyPi := by
  intro h
  have h0 : twoStatePolicySigma 0 = twoStatePolicyPi 0 := by rw [h]
  simp at h0

/-- Exact classification of feasible policies: $\Sigma = \{\sigma, \pi\}$. -/
theorem twoState_feasiblePolicy_eq (s : FeasiblePolicy twoStateMDP) :
    s = twoStatePolicySigma ∨ s = twoStatePolicyPi := by
  have hs1 : s 1 = 1 := by
    simpa [twoStateMDP] using s.mem 1
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, k = s 0 := ⟨s 0, rfl⟩
  fin_cases k
  · right
    ext x
    fin_cases x <;> simp [← hk, hs1]
  · left
    ext x
    fin_cases x <;> simp [← hk, hs1]

/-- The policy $\sigma$ induces the identity transition kernel $I_2$. -/
theorem kernelPolicy_twoStatePolicySigma :
    twoStateMDP.kernelPolicy twoStatePolicySigma = Kernel.id := by
  ext x
  rfl

/-- The policy $\pi$ induces the identity transition kernel $I_2$. -/
theorem kernelPolicy_twoStatePolicyPi :
    twoStateMDP.kernelPolicy twoStatePolicyPi = Kernel.id := by
  ext x
  rfl

private lemma kernel_id_pow_fin2 (n : ℕ) :
    (Kernel.id : Kernel (Fin 2) (Fin 2)) ^ n = Kernel.id := by
  induction n with
  | zero => exact _root_.pow_zero _
  | succ n ih =>
    rw [pow_succ, ih]
    exact Kernel.id_comp Kernel.id

/-- The $2 \times 2$ identity transition kernel is not discretely irreducible. -/
theorem not_isDiscretelyIrreducible_kernel_id :
    ¬ IsDiscretelyIrreducible (Kernel.id : Kernel (Fin 2) (Fin 2)) := by
  intro hDisc
  obtain ⟨m, hm⟩ :=
    isAccessible_iff.mp ((isDiscretelyIrreducible_def _).mp hDisc (0 : Fin 2) (1 : Fin 2)).1
  rw [kernel_id_pow_fin2, Kernel.id_apply] at hm
  simp at hm

/-- The $2 \times 2$ identity transition kernel is not strongly irreducible. -/
theorem not_isStronglyIrreducible_kernel_id :
    ¬ IsStronglyIrreducible (Kernel.id : Kernel (Fin 2) (Fin 2)) := by
  rw [isStronglyIrreducible_iff_isDiscretelyIrreducible]
  exact not_isDiscretelyIrreducible_kernel_id

/-- The $2 \times 2$ identity transition kernel is not open set irreducible. -/
theorem not_isOpenSetIrreducible_kernel_id :
    ¬ IsOpenSetIrreducible (Kernel.id : Kernel (Fin 2) (Fin 2)) := by
  intro hOpen
  obtain ⟨n, hn⟩ :=
    (isReachable_def _ (0 : Fin 2) (1 : Fin 2)).mp
      (isOpenSetIrreducible_iff.mp hOpen 0 1) {1} (isOpen_discrete _) (mem_singleton 1)
  rw [kernel_id_pow_fin2, Kernel.id_apply] at hn
  simp at hn

/-- The $2 \times 2$ identity transition kernel is not weakly irreducible. -/
theorem not_isWeaklyIrreducible_kernel_id :
    ¬ IsWeaklyIrreducible (Kernel.id : Kernel (Fin 2) (Fin 2)) := fun hWeak ↦
  not_isOpenSetIrreducible_kernel_id (isOpenSetIrreducible_of_isWeaklyIrreducible hWeak)

/-- All four irreducibility properties fail for $P_\sigma$. -/
theorem twoStatePolicySigma_not_irreducible :
    ¬ IsDiscretelyIrreducible (twoStateMDP.kernelPolicy twoStatePolicySigma) ∧
    ¬ IsStronglyIrreducible (twoStateMDP.kernelPolicy twoStatePolicySigma) ∧
    ¬ IsWeaklyIrreducible (twoStateMDP.kernelPolicy twoStatePolicySigma) ∧
    ¬ IsOpenSetIrreducible (twoStateMDP.kernelPolicy twoStatePolicySigma) := by
  simp only [isStronglyIrreducible_iff_isDiscretelyIrreducible, kernelPolicy_twoStatePolicySigma]
  exact ⟨not_isDiscretelyIrreducible_kernel_id, not_isDiscretelyIrreducible_kernel_id,
    not_isWeaklyIrreducible_kernel_id, not_isOpenSetIrreducible_kernel_id⟩

/-- All four irreducibility properties fail for $P_\pi$. -/
theorem twoStatePolicyPi_not_irreducible :
    ¬ IsDiscretelyIrreducible (twoStateMDP.kernelPolicy twoStatePolicyPi) ∧
    ¬ IsStronglyIrreducible (twoStateMDP.kernelPolicy twoStatePolicyPi) ∧
    ¬ IsWeaklyIrreducible (twoStateMDP.kernelPolicy twoStatePolicyPi) ∧
    ¬ IsOpenSetIrreducible (twoStateMDP.kernelPolicy twoStatePolicyPi) := by
  simp only [isStronglyIrreducible_iff_isDiscretelyIrreducible, kernelPolicy_twoStatePolicyPi]
  exact ⟨not_isDiscretelyIrreducible_kernel_id, not_isDiscretelyIrreducible_kernel_id,
    not_isWeaklyIrreducible_kernel_id, not_isOpenSetIrreducible_kernel_id⟩

private def vSigmaCandidate : BoundedMeasurable (Fin 2) :=
  BoundedMeasurable.ofBound (fun x : Fin 2 ↦ if x = 0 then 10 else 20)
    Measurable.of_discrete 20 (fun x ↦ by fin_cases x <;> norm_num)

private def vPiCandidate : BoundedMeasurable (Fin 2) :=
  BoundedMeasurable.ofBound (fun x : Fin 2 ↦ if x = 0 then 0 else 20)
    Measurable.of_discrete 20 (fun x ↦ by fin_cases x <;> norm_num)

private lemma lifetimeValue_twoStatePolicySigma_eq :
    twoStateMDP.lifetimeValue twoStatePolicySigma = vSigmaCandidate := by
  symm
  refine twoStateMDP.eq_lifetimeValue_of_fixedPt twoStatePolicySigma ?_
  ext x
  fin_cases x <;>
    simp [twoStateMDP, twoStatePolicySigma, vSigmaCandidate, BoundedMeasurable.ofBound_apply] <;>
    norm_num

private lemma lifetimeValue_twoStatePolicyPi_eq :
    twoStateMDP.lifetimeValue twoStatePolicyPi = vPiCandidate := by
  symm
  refine twoStateMDP.eq_lifetimeValue_of_fixedPt twoStatePolicyPi ?_
  ext x
  fin_cases x <;>
    simp [twoStateMDP, twoStatePolicyPi, vPiCandidate, BoundedMeasurable.ofBound_apply]
  norm_num

/-- Exact lifetime value of $\sigma$ at state `0` (state `1`): $v_\sigma(0) = 10$. -/
theorem lifetimeValue_twoStatePolicySigma_zero :
    twoStateMDP.lifetimeValue twoStatePolicySigma 0 = 10 := by
  rw [lifetimeValue_twoStatePolicySigma_eq]
  simp [vSigmaCandidate, BoundedMeasurable.ofBound_apply]

/-- Exact lifetime value of $\sigma$ at state `1` (state `2`): $v_\sigma(1) = 20$. -/
theorem lifetimeValue_twoStatePolicySigma_one :
    twoStateMDP.lifetimeValue twoStatePolicySigma 1 = 20 := by
  rw [lifetimeValue_twoStatePolicySigma_eq]
  simp [vSigmaCandidate, BoundedMeasurable.ofBound_apply]

/-- Exact lifetime value of $\pi$ at state `0` (state `1`): $v_\pi(0) = 0$. -/
theorem lifetimeValue_twoStatePolicyPi_zero :
    twoStateMDP.lifetimeValue twoStatePolicyPi 0 = 0 := by
  rw [lifetimeValue_twoStatePolicyPi_eq]
  simp [vPiCandidate, BoundedMeasurable.ofBound_apply]

/-- Exact lifetime value of $\pi$ at state `1` (state `2`): $v_\pi(1) = 20$. -/
theorem lifetimeValue_twoStatePolicyPi_one :
    twoStateMDP.lifetimeValue twoStatePolicyPi 1 = 20 := by
  rw [lifetimeValue_twoStatePolicyPi_eq]
  simp [vPiCandidate, BoundedMeasurable.ofBound_apply]

/-- The policy $\sigma$ is globally optimal for `twoStateMDP`. -/
theorem isOptimalPolicy_twoStatePolicySigma :
    twoStateMDP.IsOptimalPolicy twoStatePolicySigma := by
  rw [twoStateMDP.isOptimalPolicy_iff]
  intro x
  refine le_antisymm (twoStateMDP.lifetimeValue_le_valueFunction twoStatePolicySigma x) ?_
  obtain ⟨s_opt, hs_opt⟩ := twoStateMDP.exists_optimalPolicy
  rw [← (twoStateMDP.isOptimalPolicy_iff s_opt).mp hs_opt x]
  rcases twoState_feasiblePolicy_eq s_opt with rfl | rfl
  · exact le_rfl
  · fin_cases x
    · simp only [Fin.zero_eta]
      rw [lifetimeValue_twoStatePolicyPi_zero, lifetimeValue_twoStatePolicySigma_zero]
      norm_num
    · simp only [Fin.mk_one]
      rw [lifetimeValue_twoStatePolicyPi_one, lifetimeValue_twoStatePolicySigma_one]

/-- Optimal value at state `0` (state `1`): $v^*(0) = 10$. -/
theorem valueFunction_twoStateMDP_zero : twoStateMDP.valueFunction 0 = 10 := by
  rw [← (twoStateMDP.isOptimalPolicy_iff twoStatePolicySigma).mp
    isOptimalPolicy_twoStatePolicySigma 0]
  exact lifetimeValue_twoStatePolicySigma_zero

/-- Optimal value at state `1` (state `2`): $v^*(1) = 20$. -/
theorem valueFunction_twoStateMDP_one : twoStateMDP.valueFunction 1 = 20 := by
  rw [← (twoStateMDP.isOptimalPolicy_iff twoStatePolicySigma).mp
    isOptimalPolicy_twoStatePolicySigma 1]
  exact lifetimeValue_twoStatePolicySigma_one

/-- Sharpness of the irreducibility assumptions: $\pi$ is continuous, attains $v_\pi(1) = v^*(1)$
(hence is both pointwise and distributionally locally optimal), yet $v_\pi(0) < v^*(0)$, so $\pi$
is not globally optimal. -/
theorem twoState_counterexample_sharpness :
    Continuous (twoStatePolicyPi : Fin 2 → Fin 2) ∧
    twoStateMDP.lifetimeValue twoStatePolicyPi 1 = twoStateMDP.valueFunction 1 ∧
    twoStateMDP.IsPointwiseLocallyOptimal twoStatePolicyPi ∧
    twoStateMDP.IsDistLocallyOptimal twoStatePolicyPi ∧
    twoStateMDP.lifetimeValue twoStatePolicyPi 0 < twoStateMDP.valueFunction 0 ∧
    ¬ twoStateMDP.IsOptimalPolicy twoStatePolicyPi := by
  have hcont : Continuous (twoStatePolicyPi : Fin 2 → Fin 2) := continuous_of_discreteTopology
  have heq1 : twoStateMDP.lifetimeValue twoStatePolicyPi 1 = twoStateMDP.valueFunction 1 := by
    rw [lifetimeValue_twoStatePolicyPi_one, valueFunction_twoStateMDP_one]
  have hloc1 : twoStateMDP.IsPointwiseLocallyOptimal twoStatePolicyPi :=
    (twoStateMDP.isPointwiseLocallyOptimal_iff_exists_eq_valueFunction twoStatePolicyPi).mpr
      ⟨1, heq1⟩
  have hloc2 : twoStateMDP.IsDistLocallyOptimal twoStatePolicyPi :=
    (twoStateMDP.isPointwiseLocallyOptimal_iff_isDistLocallyOptimal twoStatePolicyPi).mp hloc1
  have hlt0 : twoStateMDP.lifetimeValue twoStatePolicyPi 0 < twoStateMDP.valueFunction 0 := by
    rw [lifetimeValue_twoStatePolicyPi_zero, valueFunction_twoStateMDP_zero]
    norm_num
  have hnot_opt : ¬ twoStateMDP.IsOptimalPolicy twoStatePolicyPi := by
    intro hopt
    have h0 := (twoStateMDP.isOptimalPolicy_iff twoStatePolicyPi).mp hopt 0
    linarith
  exact ⟨hcont, heq1, hloc1, hloc2, hlt0, hnot_opt⟩

end TwoStateCounterexample

end Papers.arxiv_2411_11062
