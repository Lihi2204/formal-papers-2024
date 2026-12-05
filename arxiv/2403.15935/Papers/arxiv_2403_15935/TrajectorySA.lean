module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fnu Hairi, Zifan Zhang, Jia Liu, "Sample
   and Communication Efficient Fully Decentralized MARL Policy Evaluation via a New Approach:
   Local TD update", arXiv:2403.15935, https://arxiv.org/abs/2403.15935. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15935.ConsensusError

/-!
# Trajectory Conditioning and Centered Linear SA Structure (`arXiv:2403.15935`)

This module supplies the Markov conditioning and centered linear stochastic-approximation
foundations used in `SingleAgentTD.lean` to prove Theorem 2 and Lemma 2 unconditionally under
standard Lean axioms:

1. **Finite-prefix integrability and lag-`\tau` Markov conditioning**
   (`extendPrefix`, `integrable_comp_frestrictLe`, `integral_trajectoryLaw_cond`,
   `integral_traj_eval_pair`, `l1_dist_shiftedStateDist_le`).
2. **Centered linear SA representation** (`packVec`, `stepAugMat`, `stepNoiseVec`,
   `centeredIter`): operator and noise norm bounds (Condition 2 of Srikant–Ying 2019), stationary
   expectation identities `\mathbb{E}_d[A_t] = \tilde{\Psi}` and `\mathbb{E}_d[b_t] = 0`, exact
   one-step recursion, and finite-prefix dependence.
3. **Deterministic growth and lag-`\tau` increment bounds** (`centeredIter_step_growth`,
   `centeredIter_lag_bounds`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Preorder
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_15935

/-! ### Finite-Prefix Extension and Trajectory Conditioning -/

section PrefixExtension

variable {N : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- Extend a finite trajectory prefix on `Iic m` to an infinite trajectory by a fallback value. -/
def extendPrefix (m : ℕ) (sa₀ : S × JointAct Act)
    (p : ∀ _ : Finset.Iic m, S × JointAct Act) : ℕ → S × JointAct Act :=
  fun t ↦ if h : t ≤ m then p ⟨t, Finset.mem_Iic.mpr h⟩ else sa₀

/-- `extendPrefix` agrees with `\omega` on all indices `\le m`. -/
theorem extendPrefix_frestrictLe (m : ℕ) (sa₀ : S × JointAct Act)
    (ω : ℕ → S × JointAct Act) {t : ℕ} (ht : t ≤ m) :
    extendPrefix m sa₀ (frestrictLe m ω) t = ω t := by
  simp [extendPrefix, ht, frestrictLe]

/-- Any function factoring through `frestrictLe k` on finite state-action spaces is integrable
against any finite measure. -/
theorem integrable_comp_frestrictLe [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [∀ i, Finite (Act i)] [∀ i, MeasurableSpace (Act i)] [∀ i, DiscreteMeasurableSpace (Act i)]
    {E : Type*} [NormedAddCommGroup E]
    (μ : Measure (ℕ → S × JointAct Act)) [IsFiniteMeasure μ] (k : ℕ)
    (f : (∀ _ : Finset.Iic k, S × JointAct Act) → E) :
    Integrable (fun ω ↦ f (frestrictLe k ω)) μ := by
  have hf : Integrable f (μ.map (frestrictLe k)) := Integrable.of_finite
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_frestrictLe k).aemeasurable).mp hf

end PrefixExtension

section TrajectoryConditioning

variable {N : ℕ} {S : Type*} {Act : Fin N → Type*}
variable [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
variable [∀ i, Fintype (Act i)] [∀ i, MeasurableSpace (Act i)]
variable [∀ i, DiscreteMeasurableSpace (Act i)]

private theorem integrable_of_bounded_measurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hbd : ∃ C : ℝ, ∀ x, |f x| ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hbd
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- Tower-property conditioning on `trajectoryLaw`: for any bounded measurable function of the
prefix up to `m` and the full trajectory, integrating against `trajectoryLaw` equals integrating
its conditional expectation under `Kernel.traj (stateActionPrefixKernel mdp π) m`. -/
theorem integral_trajectoryLaw_cond (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (s₀ : S) (m : ℕ)
    (g : (∀ _ : Finset.Iic m, S × JointAct Act) → (ℕ → S × JointAct Act) → ℝ)
    (hg_meas : Measurable g.uncurry) (hg_bd : ∃ C : ℝ, ∀ p ω, |g p ω| ≤ C) :
    ∫ ω, g (frestrictLe m ω) ω ∂trajectoryLaw mdp π s₀ =
      ∫ ω,
        (∫ ω' : ℕ → S × JointAct Act, g (frestrictLe m ω) ω'
          ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
            (stateActionPrefixKernel mdp π) m (frestrictLe m ω))
        ∂trajectoryLaw mdp π s₀ := by
  let X := fun _ : ℕ ↦ S × JointAct Act
  let κ : (n : ℕ) → Kernel (∀ i : Finset.Iic n, X i) (X (n + 1)) :=
    stateActionPrefixKernel mdp π
  let ν₀ : Measure (∀ i : Finset.Iic 0, X i) :=
    (initStateActionPMF π s₀).toMeasure.map (MeasurableEquiv.piUnique _).symm
  have hlaw : trajectoryLaw mdp π s₀ =
      ((Kernel.traj (X := X) κ 0) ∘ₖ Kernel.const Unit ν₀) () := by
    rw [trajectoryLaw_eq, Kernel.trajMeasure, Measure.comp_eq_comp_const_apply]
  obtain ⟨C, hC⟩ := hg_bd
  have hmeas_diag : Measurable (fun ω : ℕ → S × JointAct Act ↦ g (frestrictLe m ω) ω) :=
    hg_meas.comp ((measurable_frestrictLe (X := X) m).prodMk measurable_id)
  have hint_law : Integrable (fun ω ↦ g (frestrictLe m ω) ω) (trajectoryLaw mdp π s₀) :=
    integrable_of_bounded_measurable _ hmeas_diag ⟨C, fun ω ↦ hC _ _⟩
  let H : (∀ _ : Finset.Iic m, S × JointAct Act) → ℝ :=
    fun p ↦ ∫ ω', g p ω' ∂Kernel.traj (X := X) κ m p
  have hH_bd : ∀ p, |H p| ≤ C := fun p ↦ by
    calc |∫ ω', g p ω' ∂Kernel.traj (X := X) κ m p|
        ≤ ∫ ω', |g p ω'| ∂Kernel.traj (X := X) κ m p := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω' ↦ g p ω')
      _ ≤ ∫ _ω', C ∂Kernel.traj (X := X) κ m p := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const C) (Filter.Eventually.of_forall fun ω' ↦ hC p ω')
      _ = C := by simp
  have hH_meas : Measurable H := measurable_of_finite H
  have hint_H : Integrable (fun ω ↦ H (frestrictLe m ω)) (trajectoryLaw mdp π s₀) :=
    integrable_of_bounded_measurable _ (hH_meas.comp (measurable_frestrictLe (X := X) m))
      ⟨C, fun ω ↦ hH_bd _⟩
  rw [hlaw] at hint_law hint_H ⊢
  rw [Kernel.integral_comp hint_law, Kernel.integral_comp hint_H]
  simp only [Kernel.const_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  have hint_cp : Integrable g.uncurry
      ((Kernel.partialTraj (X := X) κ 0 m x₀) ⊗ₘ (Kernel.traj (X := X) κ m)) :=
    integrable_of_bounded_measurable _ hg_meas ⟨C, fun pq ↦ hC pq.1 pq.2⟩
  rw [← Kernel.integral_traj_partialTraj' (X := X) (κ := κ) (Nat.zero_le m) hint_cp]
  have hH_int_pt : Integrable H (Kernel.partialTraj (X := X) κ 0 m x₀) := Integrable.of_finite
  rw [← Kernel.traj_map_frestrictLe_apply (X := X) (κ := κ) 0 m x₀] at hH_int_pt ⊢
  rw [integral_map (measurable_frestrictLe (X := X) m).aemeasurable hH_int_pt.aestronglyMeasurable]

/-- One-step Markov expectation under `Kernel.traj`: integrating a function of `(ω b, ω (b + 1))`
for `a ≤ b` integrates out `ω (b + 1)` against `stateActionStep mdp π (ω b)`. -/
theorem integral_traj_eval_succ (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) {a b : ℕ} (hab : a ≤ b)
    (x : ∀ _ : Finset.Iic a, S × JointAct Act)
    (f : (S × JointAct Act) → (S × JointAct Act) → ℝ) :
    ∫ ω : ℕ → S × JointAct Act, f (ω b) (ω (b + 1))
        ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
          (stateActionPrefixKernel mdp π) a x =
      ∫ ω : ℕ → S × JointAct Act,
          (∑ sa' : S × JointAct Act, (stateActionStep mdp π (ω b) sa').toReal * f (ω b) sa')
        ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
          (stateActionPrefixKernel mdp π) a x := by
  let X := fun _ : ℕ ↦ S × JointAct Act
  let κ : (n : ℕ) → Kernel (∀ i : Finset.Iic n, X i) (X (n + 1)) :=
    stateActionPrefixKernel mdp π
  let F : (∀ _ : Finset.Iic b, S × JointAct Act) × (S × JointAct Act) → ℝ :=
    fun p ↦ f (p.1 ⟨b, Finset.mem_Iic.mpr le_rfl⟩) p.2
  have hF_int : Integrable F ((Kernel.partialTraj (X := X) κ a b x) ⊗ₘ (κ b)) :=
    Integrable.of_finite
  have hcp := Kernel.partialTraj_compProd_eq_map_traj (X := X) (κ := κ) (x₀ := x) hab
  have h1 : ∫ ω : ℕ → S × JointAct Act, f (ω b) (ω (b + 1)) ∂Kernel.traj (X := X) κ a x =
      ∫ p, ∫ sa', f (p ⟨b, Finset.mem_Iic.mpr le_rfl⟩) sa' ∂κ b p
        ∂Kernel.partialTraj (X := X) κ a b x := by
    rw [← Measure.integral_compProd hF_int, hcp,
      integral_map
        ((measurable_frestrictLe (X := X) b).prodMk (measurable_pi_apply (b + 1))).aemeasurable
        (by rw [← hcp]; exact hF_int.aestronglyMeasurable)]
    rfl
  have hinner : ∀ p : ∀ _ : Finset.Iic b, S × JointAct Act,
      ∫ sa', f (p ⟨b, Finset.mem_Iic.mpr le_rfl⟩) sa' ∂κ b p =
        ∑ sa' : S × JointAct Act,
          (stateActionStep mdp π (p ⟨b, Finset.mem_Iic.mpr le_rfl⟩) sa').toReal *
            f (p ⟨b, Finset.mem_Iic.mpr le_rfl⟩) sa' := fun p ↦ by
    have hint : Integrable (f (p ⟨b, Finset.mem_Iic.mpr le_rfl⟩)) (κ b p) := Integrable.of_finite
    rw [integral_fintype hint]
    refine Finset.sum_congr rfl fun sa' _ ↦ ?_
    rw [Measure.real_def, smul_eq_mul]
    simp only [κ, stateActionPrefixKernel_eq, Kernel.comap_apply, stateActionKernel_eq,
      Kernel.ofPMF_apply_singleton]
  rw [h1]
  simp_rw [hinner]
  let G : (∀ _ : Finset.Iic b, S × JointAct Act) → ℝ := fun p ↦
    ∑ sa' : S × JointAct Act,
      (stateActionStep mdp π (p ⟨b, Finset.mem_Iic.mpr le_rfl⟩) sa').toReal *
        f (p ⟨b, Finset.mem_Iic.mpr le_rfl⟩) sa'
  have hG_int : Integrable G (Kernel.partialTraj (X := X) κ a b x) := Integrable.of_finite
  rw [← Kernel.traj_map_frestrictLe_apply (X := X) (κ := κ) a b x] at hG_int ⊢
  rw [integral_map (measurable_frestrictLe (X := X) b).aemeasurable hG_int.aestronglyMeasurable]
  rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [∀ i, MeasurableSpace (Act i)]
  [∀ i, DiscreteMeasurableSpace (Act i)] in
/-- State distribution at time `m + 1 + k` given `(s_m, a_m)` at time `m`:
`\sum_{u_1} P(u_1 \mid s_m, a_m) (P^\pi)^k_{u_1, u}`. -/
def shiftedStateDist [DecidableEq S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (sa : S × JointAct Act) (k : ℕ) (u : S) : ℝ :=
  ∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal * (stateTransitionMatrix mdp π ^ k) u₁ u

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [∀ i, MeasurableSpace (Act i)]
  [∀ i, DiscreteMeasurableSpace (Act i)] in
/-- Evaluation of `shiftedStateDist`. -/
theorem shiftedStateDist_eq [DecidableEq S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (sa : S × JointAct Act) (k : ℕ) (u : S) :
    shiftedStateDist mdp π sa k u =
      ∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal * (stateTransitionMatrix mdp π ^ k) u₁ u := by
  rfl

/-- Exact expectation of `h (ω (m + 1 + k))` under `Kernel.traj` conditioned on `Iic m`. -/
theorem integral_traj_eval_shift [DecidableEq S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (m : ℕ) (x : ∀ _ : Finset.Iic m, S × JointAct Act)
    (k : ℕ) (h : S × JointAct Act → ℝ) :
    ∫ ω : ℕ → S × JointAct Act, h (ω (m + 1 + k))
        ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
          (stateActionPrefixKernel mdp π) m x =
      ∑ u : S, shiftedStateDist mdp π (x ⟨m, Finset.mem_Iic.mpr le_rfl⟩) k u *
        ∑ a : JointAct Act, (jointPolicy π u a).toReal * h (u, a) := by
  let X := fun _ : ℕ ↦ S × JointAct Act
  let κ : (n : ℕ) → Kernel (∀ i : Finset.Iic n, X i) (X (n + 1)) :=
    stateActionPrefixKernel mdp π
  let sa₀ := x ⟨m, Finset.mem_Iic.mpr le_rfl⟩
  induction k generalizing h with
  | zero =>
    have hmap : (Kernel.traj (X := X) κ m x).map (fun ω ↦ ω (m + 1)) = κ m x := by
      rw [← Kernel.map_apply _ (measurable_pi_apply (m + 1)),
        Kernel.map_traj_succ_self (X := X) (κ := κ)]
    have hint : Integrable h (κ m x) := Integrable.of_finite
    have heq : ∫ ω : ℕ → S × JointAct Act, h (ω (m + 1 + 0)) ∂Kernel.traj (X := X) κ m x =
        ∫ sa', h sa' ∂κ m x := by
      rw [Nat.add_zero, ← hmap,
        integral_map (measurable_pi_apply (m + 1)).aemeasurable
          (by rw [hmap]; exact hint.aestronglyMeasurable)]
    rw [heq, integral_fintype hint, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsh : shiftedStateDist mdp π sa₀ 0 u = (mdp.transition sa₀.1 sa₀.2 u).toReal := by
      simp only [shiftedStateDist, pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single u]
      · simp
      · intro u₁ _ hu₁; simp [hu₁]
      · intro hm; exact absurd (Finset.mem_univ u) hm
    rw [hsh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Measure.real_def, smul_eq_mul]
    simp only [κ, stateActionPrefixKernel_eq, Kernel.comap_apply, stateActionKernel_eq,
      Kernel.ofPMF_apply_singleton, stateActionStep_apply, ENNReal.toReal_mul, sa₀]
    ring
  | succ k ih =>
    have hidx : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
    rw [hidx, integral_traj_eval_succ mdp π (by omega : m ≤ m + 1 + k) x (fun _ sa' ↦ h sa'),
      ih (fun sa ↦ ∑ sa' : S × JointAct Act, (stateActionStep mdp π sa sa').toReal * h sa')]
    have hinner : ∀ u : S,
        ∑ a : JointAct Act, (jointPolicy π u a).toReal *
            (∑ sa' : S × JointAct Act, (stateActionStep mdp π (u, a) sa').toReal * h sa') =
          ∑ v : S, stateTransitionMatrix mdp π u v *
            ∑ a' : JointAct Act, (jointPolicy π v a').toReal * h (v, a') := fun u ↦ by
      simp_rw [Fintype.sum_prod_type, stateActionStep_apply, ENNReal.toReal_mul]
      calc ∑ a : JointAct Act, (jointPolicy π u a).toReal *
              ∑ v : S, ∑ a' : JointAct Act,
                (mdp.transition u a v).toReal * (jointPolicy π v a').toReal * h (v, a')
          = ∑ v : S, (∑ a : JointAct Act,
              (jointPolicy π u a).toReal * (mdp.transition u a v).toReal) *
              ∑ a' : JointAct Act, (jointPolicy π v a').toReal * h (v, a') := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ v : S, stateTransitionMatrix mdp π u v *
              ∑ a' : JointAct Act, (jointPolicy π v a').toReal * h (v, a') := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            congr 1
            rw [stateTransitionMatrix_apply, stateTransitionPMF_apply, ENNReal.toReal_sum]
            · refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul.symm
            · intro a _
              exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    simp_rw [hinner]
    trans ∑ v : S, (∑ u : S, shiftedStateDist mdp π sa₀ k u * stateTransitionMatrix mdp π u v) *
        ∑ a' : JointAct Act, (jointPolicy π v a').toReal * h (v, a')
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1
      simp only [shiftedStateDist, pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      refine Finset.sum_congr rfl fun u _ ↦ by ring

/-- Exact expectation of `g (ω (m + 1 + k)) (ω (m + 1 + k + 1)).1` under `Kernel.traj` conditioned
on `Iic m`. -/
theorem integral_traj_eval_pair [DecidableEq S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (m : ℕ) (x : ∀ _ : Finset.Iic m, S × JointAct Act)
    (k : ℕ) (g : S × JointAct Act → S → ℝ) :
    ∫ ω : ℕ → S × JointAct Act, g (ω (m + 1 + k)) (ω (m + 1 + k + 1)).1
        ∂Kernel.traj (X := fun _ : ℕ ↦ S × JointAct Act)
          (stateActionPrefixKernel mdp π) m x =
      ∑ u : S, shiftedStateDist mdp π (x ⟨m, Finset.mem_Iic.mpr le_rfl⟩) k u *
        ∑ a : JointAct Act, (jointPolicy π u a).toReal *
          ∑ v : S, (mdp.transition u a v).toReal * g (u, a) v := by
  rw [integral_traj_eval_succ mdp π (by omega : m ≤ m + 1 + k) x (fun sa sa' ↦ g sa sa'.1),
    integral_traj_eval_shift mdp π m x k
      (fun sa ↦ ∑ sa' : S × JointAct Act, (stateActionStep mdp π sa sa').toReal * g sa sa'.1)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp_rw [stateActionStep_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
  have hpol : ∑ a' : JointAct Act, (jointPolicy π v a').toReal * g (u, a) v = g (u, a) v := by
    rw [← Finset.sum_mul]
    have hsum1 : ∑ a' : JointAct Act, (jointPolicy π v a').toReal = 1 := by
      rw [← ENNReal.toReal_one, ← (jointPolicy π v).tsum_coe, tsum_fintype,
        ENNReal.toReal_sum (fun a' _ ↦ PMF.apply_ne_top _ _)]
    rw [hsum1, one_mul]
  rw [hpol]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [∀ i, MeasurableSpace (Act i)]
  [∀ i, DiscreteMeasurableSpace (Act i)] in
/-- `\ell_1` mixing error of `shiftedStateDist` against the stationary distribution `d`. -/
theorem l1_dist_shiftedStateDist_le [DecidableEq S] (mdp : NetworkedMultiAgentMDP N S Act)
    (π : LocalPolicy N S Act) (sa : S × JointAct Act) (k : ℕ) (d : S → ℝ) {ε : ℝ}
    (hmix : ∀ u₁ : S, ∑ u : S, |(stateTransitionMatrix mdp π ^ k) u₁ u - d u| ≤ ε) :
    ∑ u : S, |shiftedStateDist mdp π sa k u - d u| ≤ ε := by
  have hsum1 : ∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← (mdp.transition sa.1 sa.2).tsum_coe, tsum_fintype,
      ENNReal.toReal_sum (fun u₁ _ ↦ PMF.apply_ne_top _ _)]
  have hterm : ∀ u : S,
      |shiftedStateDist mdp π sa k u - d u| ≤
        ∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal *
          |(stateTransitionMatrix mdp π ^ k) u₁ u - d u| := fun u ↦ by
    have heq : shiftedStateDist mdp π sa k u - d u =
        ∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal *
          ((stateTransitionMatrix mdp π ^ k) u₁ u - d u) := by
      simp only [shiftedStateDist, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1,
        one_mul]
    rw [heq]
    calc |∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal *
            ((stateTransitionMatrix mdp π ^ k) u₁ u - d u)|
        ≤ ∑ u₁ : S, |(mdp.transition sa.1 sa.2 u₁).toReal *
            ((stateTransitionMatrix mdp π ^ k) u₁ u - d u)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal *
            |(stateTransitionMatrix mdp π ^ k) u₁ u - d u| := by
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc ∑ u : S, |shiftedStateDist mdp π sa k u - d u|
      ≤ ∑ u : S, ∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal *
          |(stateTransitionMatrix mdp π ^ k) u₁ u - d u| :=
        Finset.sum_le_sum fun u _ ↦ hterm u
    _ = ∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal *
          ∑ u : S, |(stateTransitionMatrix mdp π ^ k) u₁ u - d u| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ u₁ : S, (mdp.transition sa.1 sa.2 u₁).toReal * ε :=
        Finset.sum_le_sum fun u₁ _ ↦
          mul_le_mul_of_nonneg_left (hmix u₁) ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul, hsum1, one_mul]

end TrajectoryConditioning

/-! ### Centered Linear Stochastic Approximation Representation -/

section CenteredSA

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- Coordinate evaluation of a finite sum in `EuclideanSpace ℝ (Fin m)`. -/
theorem piLp_sum_ofLp {ι : Type*} {m : ℕ} (t : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ x ∈ t, f x).ofLp i = ∑ x ∈ t, (f x).ofLp i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Pack `(\mu, w) \in \mathbb{R} \times \mathbb{R}^n` into `\mathbb{R}^{n+1}`. -/
def packVec (μ : ℝ) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) μ w.ofLp)

/-- Zero-th coordinate of `packVec`. -/
@[simp]
theorem packVec_zero (μ : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    (packVec μ w).ofLp 0 = μ := by
  rfl

/-- Successor coordinate of `packVec`. -/
@[simp]
theorem packVec_succ (μ : ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (packVec μ w).ofLp i.succ = w.ofLp i := by
  rfl

/-- Squared Euclidean norm of `packVec`. -/
theorem packVec_norm_sq (μ : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖packVec μ w‖ ^ 2 = μ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [packVec, Real.norm_eq_abs]

/-- Euclidean norm of `packVec` as a square root. -/
theorem norm_packVec_eq_sqrt (μ : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖packVec μ w‖ = Real.sqrt (‖w‖ ^ 2 + μ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (packVec μ w)), packVec_norm_sq, add_comm]

/-- Random step matrix `A(s, s')` of Eq. (1426):
`[[-1, 0], [-\phi(s), \phi(s)(\phi(s') - \phi(s))^\top]]`. -/
def stepAugMat (φ : S → EuclideanSpace ℝ (Fin n)) (s s' : S) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (-1) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (-φ s i') (fun j' ↦ φ s i' * (φ s' j' - φ s j')) j)
      i

/-- Centered random noise vector `b(s, a, s')` of Eq. (1429). -/
def stepNoiseVec (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (J : ℝ) (wStar : EuclideanSpace ℝ (Fin n))
    (s : S) (a : JointAct Act) (s' : S) : EuclideanSpace ℝ (Fin (n + 1)) :=
  packVec (avgReward mdp s a - J)
    ((avgReward mdp s a - J + ⟪φ s' - φ s, wStar⟫) • φ s)

/-- Condition 2 matrix norm bound: `\|A(s, s')\|_2 \le 3` under `\|\phi(\cdot)\|_2 \le 1`. -/
theorem matL2Norm_stepAugMat_le (φ : S → EuclideanSpace ℝ (Fin n))
    (hφ : ∀ u : S, ‖φ u‖ ≤ 1) (s s' : S) :
    matL2Norm (stepAugMat φ s s') ≤ 3 := by
  refine matL2Norm_le_of_mulVec _ (by norm_num) fun x ↦ ?_
  let x₀ : ℝ := x.ofLp 0
  let x₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ x.ofLp j.succ)
  have hx_sq : ‖x‖ ^ 2 = x₀ ^ 2 + ‖x₁‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [x₀, x₁, Real.norm_eq_abs]
  have hmul : WithLp.toLp 2 (stepAugMat φ s s' *ᵥ x.ofLp) =
      packVec (-x₀) ((-x₀ + ⟪φ s' - φ s, x₁⟫) • φ s) := by
    ext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [packVec_zero, Matrix.mulVec, dotProduct, stepAugMat, Matrix.of_apply,
        Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul,
        Finset.sum_const_zero, add_zero, neg_mul, one_mul, x₀]
    · simp only [packVec_succ, Matrix.mulVec, dotProduct, stepAugMat, Matrix.of_apply,
        Fin.sum_univ_succ, Fin.cases_succ, Fin.cases_zero, PiLp.smul_apply, smul_eq_mul, x₀]
      have hinner : ⟪φ s' - φ s, x₁⟫ = ∑ j : Fin n, (φ s' j - φ s j) * x.ofLp j.succ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, x₁, mul_comm]
      rw [hinner, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs : |⟪φ s' - φ s, x₁⟫| ≤ 2 * ‖x₁‖ := by
    calc |⟪φ s' - φ s, x₁⟫|
        ≤ ‖φ s' - φ s‖ * ‖x₁‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖φ s'‖ + ‖φ s‖) * ‖x₁‖ :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ (1 + 1) * ‖x₁‖ :=
          mul_le_mul_of_nonneg_right (add_le_add (hφ s') (hφ s)) (norm_nonneg _)
      _ = 2 * ‖x₁‖ := by ring
  have hsq_le : ‖WithLp.toLp 2 (stepAugMat φ s s' *ᵥ x.ofLp)‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
    rw [hmul, packVec_norm_sq, norm_smul, Real.norm_eq_abs]
    have hφ_sq : ‖φ s‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg (φ s)) (hφ s) 2
      simpa using this
    have hterm : (|-x₀ + ⟪φ s' - φ s, x₁⟫| * ‖φ s‖) ^ 2 ≤ 2 * x₀ ^ 2 + 8 * ‖x₁‖ ^ 2 := by
      have habs : |-x₀ + ⟪φ s' - φ s, x₁⟫| ≤ |x₀| + 2 * ‖x₁‖ := by
        calc |-x₀ + ⟪φ s' - φ s, x₁⟫|
            ≤ |-x₀| + |⟪φ s' - φ s, x₁⟫| := abs_add_le _ _
          _ = |x₀| + |⟪φ s' - φ s, x₁⟫| := by rw [abs_neg]
          _ ≤ |x₀| + 2 * ‖x₁‖ := by linarith
      have hsq1 : |-x₀ + ⟪φ s' - φ s, x₁⟫| ^ 2 ≤ (|x₀| + 2 * ‖x₁‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsq2 : (|x₀| + 2 * ‖x₁‖) ^ 2 ≤ 2 * x₀ ^ 2 + 8 * ‖x₁‖ ^ 2 := by
        have h0 : 0 ≤ (|x₀| - 2 * ‖x₁‖) ^ 2 := sq_nonneg _
        nlinarith [sq_abs x₀]
      calc (|-x₀ + ⟪φ s' - φ s, x₁⟫| * ‖φ s‖) ^ 2
          = |-x₀ + ⟪φ s' - φ s, x₁⟫| ^ 2 * ‖φ s‖ ^ 2 := mul_pow _ _ 2
        _ ≤ |-x₀ + ⟪φ s' - φ s, x₁⟫| ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hφ_sq (sq_nonneg _)
        _ ≤ 2 * x₀ ^ 2 + 8 * ‖x₁‖ ^ 2 := by linarith
    nlinarith [hx_sq, hterm]
  have hnn : 0 ≤ 3 * ‖x‖ := by positivity
  nlinarith [norm_nonneg (WithLp.toLp 2 (stepAugMat φ s s' *ᵥ x.ofLp))]

/-- Uniform bound on `avgReward mdp` under `HasBoundedRewards mdp rMax`. -/
theorem abs_avgReward_le (mdp : NetworkedMultiAgentMDP N S Act) {rMax : ℝ}
    (hr : HasBoundedRewards mdp rMax) (s : S) (a : JointAct Act) :
    |avgReward mdp s a| ≤ rMax := by
  obtain ⟨hrMax_pos, hr_bd⟩ := (hasBoundedRewards_iff mdp rMax).mp hr
  rw [avgReward_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  cases N with
  | zero => simpa using hrMax_pos.le
  | succ m =>
    have hN_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    calc ((m + 1 : ℕ) : ℝ)⁻¹ * |∑ i : Fin (m + 1), mdp.reward i s a|
        ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (m + 1), |mdp.reward i s a| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (m + 1), rMax :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hr_bd i s a)
            (inv_nonneg.mpr hN_pos.le)
      _ = rMax := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']

/-- Uniform bound on `expectedAvgReward` under `HasBoundedRewards`. -/
theorem abs_expectedAvgReward_le [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) {rMax : ℝ}
    (hr : HasBoundedRewards mdp rMax) (s : S) :
    |expectedAvgReward mdp π s| ≤ rMax := by
  have hsum1 : ∑ a : JointAct Act, (jointPolicy π s a).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← (jointPolicy π s).tsum_coe, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ _)]
  rw [expectedAvgReward_eq]
  calc |∑ a : JointAct Act, (jointPolicy π s a).toReal * avgReward mdp s a|
      ≤ ∑ a : JointAct Act, |(jointPolicy π s a).toReal * avgReward mdp s a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : JointAct Act, (jointPolicy π s a).toReal * |avgReward mdp s a| := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : JointAct Act, (jointPolicy π s a).toReal * rMax :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (abs_avgReward_le mdp hr s a) ENNReal.toReal_nonneg
    _ = rMax := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Uniform bound on `steadyStateObj` under `HasBoundedRewards`. -/
theorem abs_steadyStateObj_le [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act) {rMax : ℝ}
    (hr : HasBoundedRewards mdp rMax) (d : S → ℝ) (hd_nn : ∀ s, 0 ≤ d s)
    (hd_sum : ∑ s : S, d s = 1) :
    |steadyStateObj mdp π d| ≤ rMax := by
  rw [steadyStateObj_eq]
  calc |∑ s : S, d s * expectedAvgReward mdp π s|
      ≤ ∑ s : S, |d s * expectedAvgReward mdp π s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : S, d s * |expectedAvgReward mdp π s| := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hd_nn s)]
    _ ≤ ∑ s : S, d s * rMax :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (abs_expectedAvgReward_le mdp π hr s) (hd_nn s)
    _ = rMax := by rw [← Finset.sum_mul, hd_sum, one_mul]

/-- Condition 2 noise bound: `\|b(s, a, s')\|_2 \le 4 r_{\max} + 2 \|w^*\|_2`. -/
theorem norm_stepNoiseVec_le [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) {rMax : ℝ} (hr : HasBoundedRewards mdp rMax)
    (hφ : ∀ u : S, ‖φ u‖ ≤ 1) (d : S → ℝ) (hd_nn : ∀ s, 0 ≤ d s) (hd_sum : ∑ s : S, d s = 1)
    (wStar : EuclideanSpace ℝ (Fin n)) (s : S) (a : JointAct Act) (s' : S) :
    ‖stepNoiseVec mdp φ (steadyStateObj mdp π d) wStar s a s'‖ ≤ 4 * rMax + 2 * ‖wStar‖ := by
  let J := steadyStateObj mdp π d
  have hrMax_pos : 0 < rMax := ((hasBoundedRewards_iff mdp rMax).mp hr).1
  have h1 : |avgReward mdp s a - J| ≤ 2 * rMax := by
    calc |avgReward mdp s a - J|
        ≤ |avgReward mdp s a| + |J| := abs_sub _ _
      _ ≤ rMax + rMax :=
          add_le_add (abs_avgReward_le mdp hr s a) (abs_steadyStateObj_le mdp π hr d hd_nn hd_sum)
      _ = 2 * rMax := by ring
  have h2 : |⟪φ s' - φ s, wStar⟫| ≤ 2 * ‖wStar‖ := by
    calc |⟪φ s' - φ s, wStar⟫|
        ≤ ‖φ s' - φ s‖ * ‖wStar‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖φ s'‖ + ‖φ s‖) * ‖wStar‖ :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ (1 + 1) * ‖wStar‖ :=
          mul_le_mul_of_nonneg_right (add_le_add (hφ s') (hφ s)) (norm_nonneg _)
      _ = 2 * ‖wStar‖ := by ring
  have h3 : |avgReward mdp s a - J + ⟪φ s' - φ s, wStar⟫| ≤ 2 * rMax + 2 * ‖wStar‖ :=
    (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsq : ‖stepNoiseVec mdp φ J wStar s a s'‖ ^ 2 ≤ (4 * rMax + 2 * ‖wStar‖) ^ 2 := by
    rw [stepNoiseVec, packVec_norm_sq, norm_smul, Real.norm_eq_abs]
    have h1sq : (avgReward mdp s a - J) ^ 2 ≤ (2 * rMax) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3sq : (|avgReward mdp s a - J + ⟪φ s' - φ s, wStar⟫| * ‖φ s‖) ^ 2 ≤
        (2 * rMax + 2 * ‖wStar‖) ^ 2 := by
      have hmul : |avgReward mdp s a - J + ⟪φ s' - φ s, wStar⟫| * ‖φ s‖ ≤
          2 * rMax + 2 * ‖wStar‖ := by
        calc |avgReward mdp s a - J + ⟪φ s' - φ s, wStar⟫| * ‖φ s‖
            ≤ (2 * rMax + 2 * ‖wStar‖) * 1 :=
              mul_le_mul h3 (hφ s) (norm_nonneg _) (by positivity)
          _ = 2 * rMax + 2 * ‖wStar‖ := mul_one _
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hmul 2
    nlinarith [norm_nonneg wStar]
  have hnn : 0 ≤ 4 * rMax + 2 * ‖wStar‖ := by positivity
  nlinarith [norm_nonneg (stepNoiseVec mdp φ J wStar s a s')]

/-- Stationary expectation of `stepAugMat` equals `augmentedMatrix`. -/
theorem sum_stepAugMat_eq_augmentedMatrix [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (d : S → ℝ) (hd_sum : ∑ s : S, d s = 1) :
    ∑ s : S, d s • ∑ s' : S, stateTransitionMatrix mdp π s s' • stepAugMat φ s s' =
      augmentedMatrix mdp π φ d := by
  classical
  have hrow : ∀ s : S, ∑ s' : S, stateTransitionMatrix mdp π s s' = 1 := fun s ↦ by
    have h := congrFun (mem_rowStochastic.mp (stateTransitionMatrix_mem_rowStochastic mdp π)).2 s
    simpa [Matrix.mulVec, dotProduct] using h
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [stepAugMat, Matrix.of_apply, Fin.cases_zero, augmentedMatrix_zero_zero,
        mul_neg, mul_one, Finset.sum_neg_distrib, hrow, hd_sum]
    · simp [stepAugMat]
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [stepAugMat, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
        augmentedMatrix_succ_zero, ← Finset.sum_mul, hrow, one_mul, mul_neg,
        Finset.sum_neg_distrib]
    · simp only [stepAugMat, Matrix.of_apply, Fin.cases_succ, augmentedMatrix_succ_succ,
        tdMatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Matrix operator norm bound `\|\tilde{\Psi}\|_2 \le 3`. -/
theorem matL2Norm_augmentedMatrix_le [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (hφ : ∀ u : S, ‖φ u‖ ≤ 1)
    (d : S → ℝ) (hd_nn : ∀ s, 0 ≤ d s) (hd_sum : ∑ s : S, d s = 1) :
    matL2Norm (augmentedMatrix mdp π φ d) ≤ 3 := by
  classical
  have hrow : ∀ s : S, ∑ s' : S, stateTransitionMatrix mdp π s s' = 1 := fun s ↦ by
    have h := congrFun (mem_rowStochastic.mp (stateTransitionMatrix_mem_rowStochastic mdp π)).2 s
    simpa [Matrix.mulVec, dotProduct] using h
  rw [← sum_stepAugMat_eq_augmentedMatrix mdp π φ d hd_sum]
  calc matL2Norm (∑ s : S, d s • ∑ s' : S, stateTransitionMatrix mdp π s s' • stepAugMat φ s s')
      ≤ ∑ s : S, matL2Norm (d s • ∑ s' : S, stateTransitionMatrix mdp π s s' • stepAugMat φ s s') :=
        matL2Norm_sum_le _ _
    _ = ∑ s : S,
          d s * matL2Norm (∑ s' : S, stateTransitionMatrix mdp π s s' • stepAugMat φ s s') := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [matL2Norm_smul, abs_of_nonneg (hd_nn s)]
    _ ≤ ∑ s : S, d s * ∑ s' : S, stateTransitionMatrix mdp π s s' * 3 := by
        refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hd_nn s)
        calc matL2Norm (∑ s' : S, stateTransitionMatrix mdp π s s' • stepAugMat φ s s')
            ≤ ∑ s' : S, matL2Norm (stateTransitionMatrix mdp π s s' • stepAugMat φ s s') :=
              matL2Norm_sum_le _ _
          _ ≤ ∑ s' : S, stateTransitionMatrix mdp π s s' * 3 := by
              refine Finset.sum_le_sum fun s' _ ↦ ?_
              rw [matL2Norm_smul, abs_of_nonneg (stateTransitionMatrix_nonneg mdp π s s')]
              exact mul_le_mul_of_nonneg_left (matL2Norm_stepAugMat_le φ hφ s s')
                (stateTransitionMatrix_nonneg mdp π s s')
    _ = 3 := by
        simp_rw [← Finset.sum_mul, hrow, one_mul, ← Finset.sum_mul, hd_sum, one_mul]

/-- Stationary expectation of `stepNoiseVec` equals `0` (`\bar{b} = 0`, Eq. 1434). -/
theorem sum_stepNoiseVec_eq_zero [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Nonempty S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (hA : IsIrreducibleAperiodic mdp π)
    (hφ : IsValidFeatureMap φ) :
    let d := stationaryDist mdp π hA
    ∑ s : S, d s • ∑ a : JointAct Act, (jointPolicy π s a).toReal •
      ∑ s' : S, (mdp.transition s a s').toReal •
        stepNoiseVec mdp φ (steadyStateObj mdp π d) (tdFixedPoint mdp π φ d) s a s' = 0 := by
  classical
  dsimp only
  let d := stationaryDist mdp π hA
  let J := steadyStateObj mdp π d
  let wStar := tdFixedPoint mdp π φ d
  have hsum_trans : ∀ (s : S) (a : JointAct Act), ∑ s' : S, (mdp.transition s a s').toReal = 1 :=
    fun s a ↦ by
      rw [← ENNReal.toReal_one, ← (mdp.transition s a).tsum_coe, tsum_fintype,
        ENNReal.toReal_sum (fun s' _ ↦ PMF.apply_ne_top _ _)]
  have hsum_pol : ∀ s : S, ∑ a : JointAct Act, (jointPolicy π s a).toReal = 1 := fun s ↦ by
    rw [← ENNReal.toReal_one, ← (jointPolicy π s).tsum_coe, tsum_fintype,
      ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ _)]
  ext i
  simp only [PiLp.zero_apply]
  change (∑ s : S, d s • ∑ a : JointAct Act, (jointPolicy π s a).toReal •
    ∑ s' : S, (mdp.transition s a s').toReal • stepNoiseVec mdp φ J wStar s a s').ofLp i = 0
  rw [piLp_sum_ofLp]
  have hcoord : ∀ s : S,
      (d s • ∑ a : JointAct Act, (jointPolicy π s a).toReal •
        ∑ s' : S, (mdp.transition s a s').toReal • stepNoiseVec mdp φ J wStar s a s').ofLp i =
      d s * ∑ a : JointAct Act, (jointPolicy π s a).toReal *
        ∑ s' : S, (mdp.transition s a s').toReal * (stepNoiseVec mdp φ J wStar s a s').ofLp i := by
    intro s
    rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_ofLp]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_ofLp]
    congr 1
  simp_rw [hcoord]
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp only [stepNoiseVec, packVec_zero]
    have h1 : ∀ (s : S) (a : JointAct Act),
        ∑ s' : S, (mdp.transition s a s').toReal * (avgReward mdp s a - J) =
          avgReward mdp s a - J := fun s a ↦ by
      rw [← Finset.sum_mul, hsum_trans s a, one_mul]
    simp_rw [h1]
    have h2 : ∀ s : S,
        ∑ a : JointAct Act, (jointPolicy π s a).toReal * (avgReward mdp s a - J) =
          expectedAvgReward mdp π s - J := fun s ↦ by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_pol s, one_mul]
      rw [expectedAvgReward_eq]
    simp_rw [h2, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, stationaryDist_sum_eq_one mdp π hA, one_mul,
      ← steadyStateObj_eq]
    exact sub_self J
  · simp only [stepNoiseVec, packVec_succ, PiLp.smul_apply, smul_eq_mul]
    have hinner : ∀ (s s' : S),
        ⟪φ s' - φ s, wStar⟫ = ∑ j : Fin n, (φ s' j - φ s j) * wStar.ofLp j := fun s s' ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    have hsplit :
        ∑ s : S, d s * ∑ a : JointAct Act, (jointPolicy π s a).toReal *
            ∑ s' : S, (mdp.transition s a s').toReal *
              ((avgReward mdp s a - J + ⟪φ s' - φ s, wStar⟫) * (φ s).ofLp i') =
          tdVector mdp π φ d i' + (tdMatrix mdp π φ d *ᵥ wStar.ofLp) i' := by
      have hterm1 :
          ∑ s : S, d s * ∑ a : JointAct Act, (jointPolicy π s a).toReal *
              ∑ s' : S, (mdp.transition s a s').toReal *
                ((avgReward mdp s a - J) * (φ s).ofLp i') = tdVector mdp π φ d i' := by
        rw [tdVector_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have ha : ∀ a : JointAct Act,
            ∑ s' : S, (mdp.transition s a s').toReal *
                ((avgReward mdp s a - J) * (φ s).ofLp i') =
              (avgReward mdp s a - J) * (φ s).ofLp i' := fun a ↦ by
          rw [← Finset.sum_mul, hsum_trans s a, one_mul]
        simp_rw [ha]
        have hs :
            ∑ a : JointAct Act, (jointPolicy π s a).toReal *
                ((avgReward mdp s a - J) * (φ s).ofLp i') =
              (expectedAvgReward mdp π s - J) * (φ s).ofLp i' := by
          rw [expectedAvgReward_eq, sub_mul, Finset.sum_mul]
          have hsub :
              ∑ a : JointAct Act, (jointPolicy π s a).toReal *
                  ((avgReward mdp s a - J) * (φ s).ofLp i') =
                (∑ a : JointAct Act,
                    (jointPolicy π s a).toReal * avgReward mdp s a * (φ s).ofLp i') -
                  ∑ a : JointAct Act, (jointPolicy π s a).toReal * (J * (φ s).ofLp i') := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
          have hJ : ∑ a : JointAct Act, (jointPolicy π s a).toReal * (J * (φ s).ofLp i') =
              J * (φ s).ofLp i' := by
            rw [← Finset.sum_mul, hsum_pol s, one_mul]
          rw [hsub, hJ]
        rw [hs]
        ring
      have hterm2 :
          ∑ s : S, d s * ∑ a : JointAct Act, (jointPolicy π s a).toReal *
              ∑ s' : S, (mdp.transition s a s').toReal *
                (⟪φ s' - φ s, wStar⟫ * (φ s).ofLp i') =
            (tdMatrix mdp π φ d *ᵥ wStar.ofLp) i' := by
        have hstep : ∀ s : S,
            ∑ a : JointAct Act, (jointPolicy π s a).toReal *
                ∑ s' : S, (mdp.transition s a s').toReal *
                  (⟪φ s' - φ s, wStar⟫ * (φ s).ofLp i') =
              ∑ s' : S, stateTransitionMatrix mdp π s s' *
                (⟪φ s' - φ s, wStar⟫ * (φ s).ofLp i') := fun s ↦ by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [stateTransitionMatrix_apply, stateTransitionPMF_apply, ENNReal.toReal_sum]
          · simp_rw [ENNReal.toReal_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
          · intro a _
            exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
        simp_rw [hstep, hinner]
        simp only [Matrix.mulVec, dotProduct, tdMatrix_apply]
        trans ∑ s : S, ∑ s' : S, ∑ j : Fin n,
            d s * stateTransitionMatrix mdp π s s' *
              ((φ s).ofLp i' * ((φ s').ofLp j - (φ s).ofLp j)) * wStar.ofLp j
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · trans ∑ j : Fin n, ∑ s : S, ∑ s' : S,
              d s * stateTransitionMatrix mdp π s s' *
                ((φ s).ofLp i' * ((φ s').ofLp j - (φ s).ofLp j)) * wStar.ofLp j
          · trans ∑ s : S, ∑ j : Fin n, ∑ s' : S,
                d s * stateTransitionMatrix mdp π s s' *
                  ((φ s).ofLp i' * ((φ s').ofLp j - (φ s).ofLp j)) * wStar.ofLp j
            · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
      rw [← hterm1, ← hterm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hsplit]
    have hfp := congrFun (tdMatrix_mulVec_tdFixedPoint mdp π φ hA hφ) i'
    simp only [Pi.neg_apply] at hfp
    change tdVector mdp π φ d i' + (tdMatrix mdp π φ d *ᵥ wStar.ofLp) i' = 0
    linarith

/-- Centered single-agent TD(0) iterate `\theta_t = (\mu_t - J_\pi, w_t - w^*) \in \mathbb{R}^{n+1}`
driven by `avgReward mdp`. -/
def centeredIter (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (J : ℝ) (wStar : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × JointAct Act) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  packVec
    (singleAgentMu (avgReward mdp) φ β ω w₀ μ₀ t - J)
    (singleAgentW (avgReward mdp) φ β ω w₀ μ₀ t - wStar)

/-- Base case `t = 0` of `centeredIter`. -/
theorem centeredIter_zero (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (J : ℝ) (wStar : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × JointAct Act) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) :
    centeredIter mdp φ J wStar β ω w₀ μ₀ 0 = packVec (μ₀ - J) (w₀ - wStar) := by
  simp [centeredIter]

/-- Squared Euclidean norm of `centeredIter`. -/
theorem centeredIter_norm_sq (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (J : ℝ) (wStar : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × JointAct Act) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (t : ℕ) :
    ‖centeredIter mdp φ J wStar β ω w₀ μ₀ t‖ ^ 2 =
      ‖singleAgentW (avgReward mdp) φ β ω w₀ μ₀ t - wStar‖ ^ 2 +
        (singleAgentMu (avgReward mdp) φ β ω w₀ μ₀ t - J) ^ 2 := by
  rw [centeredIter, packVec_norm_sq, add_comm]

/-- Exact linear SA recursion `\theta_{t+1} = \theta_t + \beta (A_t \theta_t + b_t)`. -/
theorem centeredIter_succ (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (J : ℝ) (wStar : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (ω : ℕ → S × JointAct Act) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (t : ℕ) :
    let θ := centeredIter mdp φ J wStar β ω w₀ μ₀ t
    let s := (ω t).1
    let a := (ω t).2
    let s' := (ω (t + 1)).1
    centeredIter mdp φ J wStar β ω w₀ μ₀ (t + 1) =
      θ + β • (WithLp.toLp 2 (stepAugMat φ s s' *ᵥ θ.ofLp) +
        stepNoiseVec mdp φ J wStar s a s') := by
  dsimp only
  let w := singleAgentW (avgReward mdp) φ β ω w₀ μ₀ t
  let μ := singleAgentMu (avgReward mdp) φ β ω w₀ μ₀ t
  let s := (ω t).1
  let a := (ω t).2
  let s' := (ω (t + 1)).1
  ext i
  simp only [centeredIter, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp only [packVec_zero, singleAgentMu_succ, stepNoiseVec, Matrix.mulVec, dotProduct,
      stepAugMat, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul,
      Finset.sum_const_zero, add_zero]
    ring
  · simp only [packVec_succ, PiLp.sub_apply, singleAgentW_succ, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, stepNoiseVec, Matrix.mulVec, dotProduct, stepAugMat, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.cases_succ, Fin.cases_zero, packVec_zero]
    have hinner1 : ⟪φ s' - φ s, w - wStar⟫ =
        ∑ j : Fin n, (φ s' j - φ s j) * (w.ofLp j - wStar.ofLp j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    have hsplit : ⟪φ s', w⟫ - ⟪φ s, w⟫ = ⟪φ s' - φ s, w - wStar⟫ + ⟪φ s' - φ s, wStar⟫ := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    have hsum : ∑ j : Fin n, (φ s).ofLp i' * ((φ s').ofLp j - (φ s).ofLp j) *
          (w.ofLp j - wStar.ofLp j) =
        (φ s).ofLp i' * ⟪φ s' - φ s, w - wStar⟫ := by
      rw [hinner1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    change w.ofLp i' + β * (avgReward mdp s a - μ + ⟪φ s', w⟫ - ⟪φ s, w⟫) * (φ s).ofLp i' -
        wStar.ofLp i' =
      (w.ofLp i' - wStar.ofLp i') + β * (-(φ s).ofLp i' * (μ - J) +
        (∑ j : Fin n, (φ s).ofLp i' * ((φ s').ofLp j - (φ s).ofLp j) * (w.ofLp j - wStar.ofLp j)) +
        (avgReward mdp s a - J + ⟪φ s' - φ s, wStar⟫) * (φ s).ofLp i')
    rw [hsum]
    have hrew : avgReward mdp s a - μ + ⟪φ s', w⟫ - ⟪φ s, w⟫ =
        avgReward mdp s a - μ + (⟪φ s' - φ s, w - wStar⟫ + ⟪φ s' - φ s, wStar⟫) := by
      linarith [hsplit]
    rw [hrew]
    ring

/-- `singleAgentW` and `singleAgentMu` at time `t` depend only on `\omega(0), \dots, \omega(t)`. -/
theorem singleAgent_congr_le {A : Type*} (r : S → A → ℝ)
    (φ : S → EuclideanSpace ℝ (Fin n)) (β : ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ)
    {ω₁ ω₂ : ℕ → S × A} {t : ℕ} (h : ∀ j ≤ t, ω₁ j = ω₂ j) :
    singleAgentW r φ β ω₁ w₀ μ₀ t = singleAgentW r φ β ω₂ w₀ μ₀ t ∧
      singleAgentMu r φ β ω₁ w₀ μ₀ t = singleAgentMu r φ β ω₂ w₀ μ₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hw, hμ⟩ := ih fun j hj ↦ h j (hj.trans (Nat.le_succ t))
    have ht : ω₁ t = ω₂ t := h t (Nat.le_succ t)
    have ht1 : ω₁ (t + 1) = ω₂ (t + 1) := h (t + 1) le_rfl
    constructor
    · rw [singleAgentW_succ, singleAgentW_succ, hw, hμ, ht, ht1]
    · rw [singleAgentMu_succ, singleAgentMu_succ, hμ, ht]

/-- `centeredIter` at time `m` depends only on `frestrictLe m ω`. -/
theorem centeredIter_eq_extendPrefix (mdp : NetworkedMultiAgentMDP N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) (J : ℝ) (wStar : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (sa₀ : S × JointAct Act)
    (ω : ℕ → S × JointAct Act) (m : ℕ) :
    centeredIter mdp φ J wStar β ω w₀ μ₀ m =
      centeredIter mdp φ J wStar β (extendPrefix m sa₀ (frestrictLe m ω)) w₀ μ₀ m := by
  have hcongr := singleAgent_congr_le (avgReward mdp) φ β w₀ μ₀ (t := m)
    (ω₁ := ω) (ω₂ := extendPrefix m sa₀ (frestrictLe m ω))
    fun j hj ↦ (extendPrefix_frestrictLe m sa₀ ω hj).symm
  simp [centeredIter, hcongr.1, hcongr.2]

end CenteredSA

/-! ### Deterministic Trajectory Growth and Lag-`\tau` Increment Bounds -/

section DeterministicGrowth

variable {N n : ℕ} {S : Type*} {Act : Fin N → Type*}

/-- One-step deterministic growth: `\|\theta_{k+1}\| + B \le (1 + 3\beta)(\|\theta_k\| + B)`. -/
theorem centeredIter_step_growth [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) {rMax : ℝ} (hr : HasBoundedRewards mdp rMax)
    (hφ : ∀ u : S, ‖φ u‖ ≤ 1) (d : S → ℝ) (hd_nn : ∀ s, 0 ≤ d s) (hd_sum : ∑ s : S, d s = 1)
    (wStar : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hβ : 0 ≤ β)
    (ω : ℕ → S × JointAct Act) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (k : ℕ) :
    let J := steadyStateObj mdp π d
    let B := (4 * rMax + 2 * ‖wStar‖) / 3
    ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (k + 1) - centeredIter mdp φ J wStar β ω w₀ μ₀ k‖ ≤
        3 * β * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ k‖ + B) ∧
      ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (k + 1)‖ + B ≤
        (1 + 3 * β) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ k‖ + B) := by
  dsimp only
  let J := steadyStateObj mdp π d
  let B := (4 * rMax + 2 * ‖wStar‖) / 3
  let θ := centeredIter mdp φ J wStar β ω w₀ μ₀ k
  let s := (ω k).1
  let a := (ω k).2
  let s' := (ω (k + 1)).1
  have hdiff : centeredIter mdp φ J wStar β ω w₀ μ₀ (k + 1) - θ =
      β • (WithLp.toLp 2 (stepAugMat φ s s' *ᵥ θ.ofLp) + stepNoiseVec mdp φ J wStar s a s') := by
    rw [centeredIter_succ]
    abel
  have hA := (norm_toLp_mulVec_le_matL2Norm (stepAugMat φ s s') θ).trans
    (mul_le_mul_of_nonneg_right (matL2Norm_stepAugMat_le φ hφ s s') (norm_nonneg θ))
  have hb := norm_stepNoiseVec_le mdp π φ hr hφ d hd_nn hd_sum wStar s a s'
  have hstep : ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (k + 1) - θ‖ ≤ 3 * β * (‖θ‖ + B) := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
    have htri := norm_add_le (WithLp.toLp 2 (stepAugMat φ s s' *ᵥ θ.ofLp))
      (stepNoiseVec mdp φ J wStar s a s')
    have hsum : ‖WithLp.toLp 2 (stepAugMat φ s s' *ᵥ θ.ofLp) +
        stepNoiseVec mdp φ J wStar s a s'‖ ≤ 3 * (‖θ‖ + B) := by
      dsimp only [B]
      linarith
    calc β * ‖WithLp.toLp 2 (stepAugMat φ s s' *ᵥ θ.ofLp) +
            stepNoiseVec mdp φ J wStar s a s'‖
        ≤ β * (3 * (‖θ‖ + B)) := mul_le_mul_of_nonneg_left hsum hβ
      _ = 3 * β * (‖θ‖ + B) := by ring
  refine ⟨hstep, ?_⟩
  have htri2 : ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (k + 1)‖ ≤
      ‖θ‖ + ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (k + 1) - θ‖ := by
    have heq : centeredIter mdp φ J wStar β ω w₀ μ₀ (k + 1) =
        θ + (centeredIter mdp φ J wStar β ω w₀ μ₀ (k + 1) - θ) := by abel
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  change ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (k + 1)‖ + B ≤ (1 + 3 * β) * (‖θ‖ + B)
  linarith

/-- Multi-step deterministic growth and lag-`\tau` increment bounds for `0 \le \beta` and
`\beta \tau \le 1 / 12`. -/
theorem centeredIter_lag_bounds [Fintype S] [∀ i, Fintype (Act i)]
    (mdp : NetworkedMultiAgentMDP N S Act) (π : LocalPolicy N S Act)
    (φ : S → EuclideanSpace ℝ (Fin n)) {rMax : ℝ} (hr : HasBoundedRewards mdp rMax)
    (hφ : ∀ u : S, ‖φ u‖ ≤ 1) (d : S → ℝ) (hd_nn : ∀ s, 0 ≤ d s) (hd_sum : ∑ s : S, d s = 1)
    (wStar : EuclideanSpace ℝ (Fin n)) (β : ℝ) (hβ : 0 ≤ β) (τ : ℕ)
    (hβτ : β * (τ : ℝ) ≤ 1 / 12)
    (ω : ℕ → S × JointAct Act) (w₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (m : ℕ) :
    let J := steadyStateObj mdp π d
    let B := (4 * rMax + 2 * ‖wStar‖) / 3
    (∀ r ≤ τ, ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r)‖ + B ≤
        (3 / 2 : ℝ) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B)) ∧
      ‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ ≤
        2 * ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ)‖ + B ∧
      ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ) -
          centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ ≤
        9 * β * (τ : ℝ) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ)‖ + B) := by
  dsimp only
  let J := steadyStateObj mdp π d
  let B := (4 * rMax + 2 * ‖wStar‖) / 3
  have hrMax_pos : 0 < rMax := ((hasBoundedRewards_iff mdp rMax).mp hr).1
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hpow_le : ∀ r ≤ τ, (1 + 3 * β) ^ r ≤ 3 / 2 := fun r hrτ ↦ by
    have h1 : (1 + 3 * β) ^ r ≤ (1 + 3 * β) ^ τ :=
      pow_le_pow_right₀ (by linarith) hrτ
    have h2 : (1 + 3 * β) ^ τ ≤ 1 + 6 * β * (τ : ℝ) := by
      have hlin := one_add_two_mul_pow_le (3 / 2 * β) τ (by linarith) (by linarith)
      have heq1 : 1 + 2 * (3 / 2 * β) = 1 + 3 * β := by ring
      have heq2 : 1 + 4 * (3 / 2 * β) * (τ : ℝ) = 1 + 6 * β * (τ : ℝ) := by ring
      rw [heq1, heq2] at hlin
      exact hlin
    linarith
  have hgrow_pow : ∀ r : ℕ,
      ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r)‖ + B ≤
        (1 + 3 * β) ^ r * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      have hstep := (centeredIter_step_growth mdp π φ hr hφ d hd_nn hd_sum wStar β hβ ω w₀ μ₀
        (m + r)).2
      rw [← Nat.add_assoc, pow_succ']
      calc ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r + 1)‖ + B
          ≤ (1 + 3 * β) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r)‖ + B) := hstep
        _ ≤ (1 + 3 * β) * ((1 + 3 * β) ^ r * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 + 3 * β) * (1 + 3 * β) ^ r * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B) := by
            ring
  have hgrow : ∀ r ≤ τ, ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r)‖ + B ≤
      (3 / 2 : ℝ) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B) := fun r hrτ ↦
    (hgrow_pow r).trans (mul_le_mul_of_nonneg_right (hpow_le r hrτ) (by positivity))
  have hdiff_m : ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ) -
      centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ ≤
      (9 / 2 : ℝ) * β * (τ : ℝ) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B) := by
    have htele :
        centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ) -
            centeredIter mdp φ J wStar β ω w₀ μ₀ m =
          ∑ r ∈ Finset.range τ,
            (centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r + 1) -
              centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r)) := by
      have h := Finset.sum_range_sub (fun r ↦ centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r)) τ
      simpa [Nat.add_assoc] using h.symm
    rw [htele]
    calc ‖∑ r ∈ Finset.range τ,
            (centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r + 1) -
              centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r))‖
        ≤ ∑ r ∈ Finset.range τ,
            ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r + 1) -
              centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range τ,
            3 * β * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + r)‖ + B) :=
          Finset.sum_le_sum fun r _ ↦
            (centeredIter_step_growth mdp π φ hr hφ d hd_nn hd_sum wStar β hβ ω w₀ μ₀ (m + r)).1
      _ ≤ ∑ _r ∈ Finset.range τ,
            3 * β * ((3 / 2 : ℝ) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B)) :=
          Finset.sum_le_sum fun r hr ↦
            mul_le_mul_of_nonneg_left (hgrow r (Finset.mem_range.mp hr).le) (by linarith)
      _ = (9 / 2 : ℝ) * β * (τ : ℝ) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hθm_le : ‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ ≤
      2 * ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ)‖ + B := by
    have htri : ‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ ≤
        ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ)‖ +
          ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ) -
            centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ := by
      have heq : centeredIter mdp φ J wStar β ω w₀ μ₀ m =
          centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ) -
            (centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ) -
              centeredIter mdp φ J wStar β ω w₀ μ₀ m) := by abel
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    have hcoef : (9 / 2 : ℝ) * β * (τ : ℝ) ≤ 1 / 2 := by linarith
    have hdiff_half : (9 / 2 : ℝ) * β * (τ : ℝ) *
        (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B) ≤
        (1 / 2 : ℝ) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    linarith
  refine ⟨hgrow, hθm_le, ?_⟩
  have hsum_le : ‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B ≤
      2 * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ)‖ + B) := by linarith
  calc ‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ) -
          centeredIter mdp φ J wStar β ω w₀ μ₀ m‖
      ≤ (9 / 2 : ℝ) * β * (τ : ℝ) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ m‖ + B) := hdiff_m
    _ ≤ (9 / 2 : ℝ) * β * (τ : ℝ) *
          (2 * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ)‖ + B)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 9 * β * (τ : ℝ) * (‖centeredIter mdp φ J wStar β ω w₀ μ₀ (m + τ)‖ + B) := by ring

end DeterministicGrowth

end Papers.arxiv_2403_15935

end
end
