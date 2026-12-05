module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuel Buttaci, Giuseppe Carlo Calafiore,
   "Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual Similarity
   Information", arXiv:2410.05545 (v1), https://arxiv.org/abs/2410.05545. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05545.StochGrad

/-!
# Perturbed Similarity-Based Federated Iterates and Deviation Bounds (Algorithm 1)

Explicit recursive definitions, causal dependence, `L²` integrability, and preliminary deviation
lemmas for Algorithm 1 (`arXiv:2410.05545v1`, Section 3.3, Lemma 1, Lemmas B.1–B.2, and shared
per-step helpers).

## Main declarations
- `perturbedLocalInRound`, `perturbedRoundState`, `perturbedU`, `perturbedLocal`, `perturbedTilde`,
  `perturbedAvg`: explicit recursive definitions of Algorithm 1 under full participation.
- `dependsOnlyOn_perturbed*`, `memLp_two_perturbed*`: causal measurability and `L²` closure API.
- `lemma_our_algorithm_average_perturbed_iterate`, `lemma_our_algorithm_lemma_u_difference`,
  `lemma_our_algorithm_perturbed_iterates_difference`: Lemma 1, Lemma B.1, and Lemma B.2.
- `perturbed_step_L2`, `perturbed_step_noise_ortho_and_var`,
  `integral_norm_sq_perturbedLocal_sub_init_le`, `integral_norm_sq_perturbedAvg_sub_init_le`:
  shared per-step `L²`, orthogonality, variance, and deviation bounds.
-/

public section

namespace Papers.arxiv_2410_05545

open scoped BigOperators RealInnerProductSpace
open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Explicit Recursive Definition of Algorithm 1 (Full Participation) -/

section AlgorithmIterates

variable {D C : ℕ} {Ω Ξ : Type*}

/-- One local round of Algorithm 1 starting from `w0_round` and neighbor averages `u_round`,
updating `w_{t,k+1}^i = w_{t,k}^i - γ g_i(β w_{t,k}^i + (1 - β) u_t^i, ξ_k^i)`. -/
noncomputable def perturbedLocalInRound (β γ : ℝ) (w0_round : Ω → EuclideanSpace ℝ (Fin D))
    (u_round : Fin C → Ω → EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ_round : ℕ → Fin C → Ω → Ξ) : ℕ → Fin C → Ω → EuclideanSpace ℝ (Fin D)
  | 0 => fun _ ω ↦ w0_round ω
  | k + 1 =>
    let prev := perturbedLocalInRound β γ w0_round u_round g ξ_round k
    fun i ω ↦ prev i ω - γ • g i (β • prev i ω + (1 - β) • u_round i ω) (ξ_round k i ω)

@[simp] theorem perturbedLocalInRound_zero (β γ : ℝ) (w0_round : Ω → EuclideanSpace ℝ (Fin D))
    (u_round : Fin C → Ω → EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ_round : ℕ → Fin C → Ω → Ξ) (i : Fin C) (ω : Ω) :
    perturbedLocalInRound β γ w0_round u_round g ξ_round 0 i ω = w0_round ω := by rfl

theorem perturbedLocalInRound_succ (β γ : ℝ) (w0_round : Ω → EuclideanSpace ℝ (Fin D))
    (u_round : Fin C → Ω → EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ_round : ℕ → Fin C → Ω → Ξ) (k : ℕ) (i : Fin C) (ω : Ω) :
    perturbedLocalInRound β γ w0_round u_round g ξ_round (k + 1) i ω =
      perturbedLocalInRound β γ w0_round u_round g ξ_round k i ω -
        γ • g i (β • perturbedLocalInRound β γ w0_round u_round g ξ_round k i ω +
          (1 - β) • u_round i ω) (ξ_round k i ω) := by rfl

section ExplicitIterates

variable (P : Matrix (Fin C) (Fin C) ℝ) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
  (w0 : EuclideanSpace ℝ (Fin D))
  (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
  (ξ : ℕ → ℕ → Fin C → Ω → Ξ)

/-- Joint round-level state `(w̄_{t,0}, u_t)` of Algorithm 1 under full participation
(Algorithm 1 lines 20, 25, 45–46). -/
noncomputable def perturbedRoundState :
    ℕ → (Ω → EuclideanSpace ℝ (Fin D)) × (Fin C → Ω → EuclideanSpace ℝ (Fin D))
  | 0 => (fun _ ↦ w0, fun _ _ ↦ w0)
  | t + 1 =>
    let prev := perturbedRoundState t
    let w_end := perturbedLocalInRound β (γ t) prev.1 prev.2 g (ξ t) E
    (fun ω ↦ ∑ i : Fin C, (∑ j : Fin C, P i j) • w_end i ω,
     fun i ω ↦ (∑ j : Fin C, P i j)⁻¹ • ∑ n : Fin C, P i n • w_end n ω)

/-- Neighbor-averaged reference model `u_t^i` sent to client `i` at round `t`. -/
noncomputable def perturbedU (t : ℕ) (i : Fin C) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  (perturbedRoundState P β γ E w0 g ξ t).2 i ω

/-- Local client iterate `w_{t,k}^i` at round `t`, step `k`, client `i`. -/
noncomputable def perturbedLocal (t k : ℕ) (i : Fin C) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  perturbedLocalInRound β (γ t) (perturbedRoundState P β γ E w0 g ξ t).1
    (perturbedRoundState P β γ E w0 g ξ t).2 g (ξ t) k i ω

/-- Perturbed local iterate `w̃_{t,k}^i = β w_{t,k}^i + (1 - β) u_t^i`
(Eq. `eq:our_algorithm_perturbed_iterate_definition`). -/
noncomputable def perturbedTilde (t k : ℕ) (i : Fin C) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  β • perturbedLocal P β γ E w0 g ξ t k i ω + (1 - β) • perturbedU P β γ E w0 g ξ t i ω

/-- Weighted average iterate `w̄_{t,k} = ∑ i, p_i w_{t,k}^i` where `p_i = ∑ j, P i j`. -/
noncomputable def perturbedAvg (t k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  ∑ i : Fin C, (∑ j : Fin C, P i j) • perturbedLocal P β γ E w0 g ξ t k i ω

@[simp] theorem perturbedRoundState_zero_fst (ω : Ω) :
    (perturbedRoundState P β γ E w0 g ξ 0).1 ω = w0 := by rfl

@[simp] theorem perturbedRoundState_zero_snd (i : Fin C) (ω : Ω) :
    (perturbedRoundState P β γ E w0 g ξ 0).2 i ω = w0 := by rfl

theorem perturbedRoundState_succ_fst (t : ℕ) (ω : Ω) :
    (perturbedRoundState P β γ E w0 g ξ (t + 1)).1 ω =
      ∑ i : Fin C, (∑ j : Fin C, P i j) • perturbedLocal P β γ E w0 g ξ t E i ω := by rfl

theorem perturbedRoundState_succ_snd (t : ℕ) (i : Fin C) (ω : Ω) :
    (perturbedRoundState P β γ E w0 g ξ (t + 1)).2 i ω = (∑ j : Fin C, P i j)⁻¹ •
      ∑ n : Fin C, P i n • perturbedLocal P β γ E w0 g ξ t E n ω := by rfl

@[simp] theorem perturbedU_zero (i : Fin C) (ω : Ω) :
    perturbedU P β γ E w0 g ξ 0 i ω = w0 := by rfl

theorem perturbedU_succ (t : ℕ) (i : Fin C) (ω : Ω) :
    perturbedU P β γ E w0 g ξ (t + 1) i ω = (∑ j : Fin C, P i j)⁻¹ •
      ∑ n : Fin C, P i n • perturbedLocal P β γ E w0 g ξ t E n ω := by rfl

@[simp] theorem perturbedLocal_zero (t : ℕ) (i : Fin C) (ω : Ω) :
    perturbedLocal P β γ E w0 g ξ t 0 i ω =
      (perturbedRoundState P β γ E w0 g ξ t).1 ω := by rfl

theorem perturbedLocal_succ (t k : ℕ) (i : Fin C) (ω : Ω) :
    perturbedLocal P β γ E w0 g ξ t (k + 1) i ω = perturbedLocal P β γ E w0 g ξ t k i ω -
      γ t • g i (perturbedTilde P β γ E w0 g ξ t k i ω) (ξ t k i ω) := by rfl

theorem perturbedTilde_def (t k : ℕ) (i : Fin C) (ω : Ω) :
    perturbedTilde P β γ E w0 g ξ t k i ω =
      β • perturbedLocal P β γ E w0 g ξ t k i ω +
        (1 - β) • perturbedU P β γ E w0 g ξ t i ω := by rfl

theorem perturbedAvg_def (t k : ℕ) (ω : Ω) :
    perturbedAvg P β γ E w0 g ξ t k ω =
      ∑ i : Fin C, (∑ j : Fin C, P i j) • perturbedLocal P β γ E w0 g ξ t k i ω := by rfl

theorem perturbedAvg_succ (t k : ℕ) (ω : Ω) :
    perturbedAvg P β γ E w0 g ξ t (k + 1) ω = perturbedAvg P β γ E w0 g ξ t k ω -
      γ t • ∑ i : Fin C, (∑ j : Fin C, P i j) •
        g i (perturbedTilde P β γ E w0 g ξ t k i ω) (ξ t k i ω) := by
  simp only [perturbedAvg_def, perturbedLocal_succ, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul, mul_comm (γ t)]

theorem perturbedAvg_sub_init (t k : ℕ) (ω : Ω) :
    perturbedAvg P β γ E w0 g ξ t k ω - perturbedAvg P β γ E w0 g ξ t 0 ω =
      -(γ t) • ∑ m ∈ Finset.range k, ∑ i : Fin C, (∑ j : Fin C, P i j) •
        g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [perturbedAvg_succ, Finset.sum_range_succ, smul_add, sub_right_comm, ih]
    simp only [neg_smul]; abel

end ExplicitIterates

theorem perturbedAvg_zero {P : Matrix (Fin C) (Fin C) ℝ}
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (t : ℕ) (ω : Ω) :
    perturbedAvg P β γ E w0 g ξ t 0 ω = (perturbedRoundState P β γ E w0 g ξ t).1 ω := by
  rw [perturbedAvg_def]; simp only [perturbedLocal_zero, ← Finset.sum_smul, hPsum, one_smul]

theorem perturbedAvg_round_zero_zero {P : Matrix (Fin C) (Fin C) ℝ}
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (ω : Ω) :
    perturbedAvg P β γ E w0 g ξ 0 0 ω = w0 := by
  rw [perturbedAvg_zero hPsum, perturbedRoundState_zero_fst]

theorem perturbedAvg_round_succ_zero {P : Matrix (Fin C) (Fin C) ℝ}
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (t : ℕ) (ω : Ω) :
    perturbedAvg P β γ E w0 g ξ (t + 1) 0 ω = perturbedAvg P β γ E w0 g ξ t E ω := by
  rw [perturbedAvg_zero hPsum, perturbedRoundState_succ_fst, perturbedAvg_def]

theorem perturbedLocal_sub_init {P : Matrix (Fin C) (Fin C) ℝ}
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (t k : ℕ) (i : Fin C) (ω : Ω) :
    perturbedLocal P β γ E w0 g ξ t k i ω - perturbedAvg P β γ E w0 g ξ t 0 ω =
      -(γ t) • ∑ m ∈ Finset.range k,
        g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω) := by
  rw [perturbedAvg_zero hPsum]
  induction k with
  | zero => simp [perturbedLocal_zero]
  | succ k ih =>
    rw [perturbedLocal_succ, Finset.sum_range_succ, smul_add, sub_right_comm, ih]
    simp only [neg_smul]; abel

section CausalAndL2

variable [MeasurableSpace Ξ]

private theorem dependsOnlyOn_perturbedLocalInRound {β : ℝ} {γ : ℕ → ℝ} {E : ℕ}
    {w0_round : Ω → EuclideanSpace ℝ (Fin D)}
    {u_round : Fin C → Ω → EuclideanSpace ℝ (Fin D)}
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i))) {ξ : ℕ → ℕ → Fin C → Ω → Ξ} {t : ℕ}
    (hw0 : DependsOnlyOn ξ (pastIndices C E t 0) w0_round)
    (hu : ∀ i, DependsOnlyOn ξ (pastIndices C E t 0) (u_round i)) :
    ∀ k i, DependsOnlyOn ξ (pastIndices C E t k)
      (fun ω ↦ perturbedLocalInRound β (γ t) w0_round u_round g (ξ t) k i ω) := by
  intro k; induction k with
  | zero => intro i; simpa [perturbedLocalInRound_zero] using hw0
  | succ k ih =>
    intro i
    have hprev := (ih i).mono (pastIndices_subset_succ_step C E t k)
    have htilde := (hprev.const_smul β).add
      (((hu i).mono (pastIndices_mono_round C E t t (k + 1) le_rfl)).const_smul (1 - β))
    have hξk : DependsOnlyOn ξ (pastIndices C E t (k + 1)) (ξ t k i) :=
      dependsOnlyOn_coord ξ (mem_pastIndices.mpr (Or.inr ⟨rfl, Nat.lt_succ_self k⟩))
    simpa [perturbedLocalInRound_succ] using
      hprev.sub (((htilde.prodMk hξk).comp (hg_meas i)).const_smul (γ t))

section CausalAPI

variable (P : Matrix (Fin C) (Fin C) ℝ) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
  (w0 : EuclideanSpace ℝ (Fin D))
  {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
  (hg_meas : ∀ i, Measurable (Function.uncurry (g i))) (ξ : ℕ → ℕ → Fin C → Ω → Ξ)
include hg_meas

theorem dependsOnlyOn_perturbedRoundState :
    ∀ t, DependsOnlyOn ξ (pastIndices C E t 0) (perturbedRoundState P β γ E w0 g ξ t).1 ∧
      ∀ i, DependsOnlyOn ξ (pastIndices C E t 0)
        (fun ω ↦ (perturbedRoundState P β γ E w0 g ξ t).2 i ω) := by
  intro t; induction t with
  | zero =>
    exact ⟨(funext (perturbedRoundState_zero_fst P β γ E w0 g ξ)).symm ▸
        dependsOnlyOn_const ξ _ w0,
      fun i ↦ (funext (perturbedRoundState_zero_snd P β γ E w0 g ξ i)).symm ▸
        dependsOnlyOn_const ξ _ w0⟩
  | succ t ih =>
    have hloc : ∀ i, DependsOnlyOn ξ (pastIndices C E (t + 1) 0)
        (fun ω ↦ perturbedLocal P β γ E w0 g ξ t E i ω) := fun i ↦
      ((dependsOnlyOn_perturbedLocalInRound (β := β) (γ := γ) hg_meas ih.1 ih.2 E i).mono
        (pastIndices_subset_succ_round C E t E le_rfl))
    exact ⟨(funext (perturbedRoundState_succ_fst P β γ E w0 g ξ t)).symm ▸
        DependsOnlyOn.finsetSum Finset.univ fun i _ ↦ (hloc i).const_smul _,
      fun i ↦ (funext (perturbedRoundState_succ_snd P β γ E w0 g ξ t i)).symm ▸
        (DependsOnlyOn.finsetSum Finset.univ fun n _ ↦ (hloc n).const_smul (P i n)).const_smul _⟩

theorem dependsOnlyOn_perturbedU (t : ℕ) (i : Fin C) :
    DependsOnlyOn ξ (pastIndices C E t 0) (perturbedU P β γ E w0 g ξ t i) :=
  (dependsOnlyOn_perturbedRoundState P β γ E w0 hg_meas ξ t).2 i

theorem dependsOnlyOn_perturbedLocal (t k : ℕ) (i : Fin C) :
    DependsOnlyOn ξ (pastIndices C E t k) (perturbedLocal P β γ E w0 g ξ t k i) :=
  have hst := dependsOnlyOn_perturbedRoundState P β γ E w0 hg_meas ξ t
  dependsOnlyOn_perturbedLocalInRound hg_meas hst.1 hst.2 k i

theorem dependsOnlyOn_perturbedTilde (t k : ℕ) (i : Fin C) :
    DependsOnlyOn ξ (pastIndices C E t k) (perturbedTilde P β γ E w0 g ξ t k i) :=
  (funext (perturbedTilde_def P β γ E w0 g ξ t k i)).symm ▸
    ((dependsOnlyOn_perturbedLocal P β γ E w0 hg_meas ξ t k i).const_smul β).add
      (((dependsOnlyOn_perturbedU P β γ E w0 hg_meas ξ t i).mono
        (pastIndices_mono_round C E t t k le_rfl)).const_smul (1 - β))

theorem dependsOnlyOn_perturbedAvg (t k : ℕ) :
    DependsOnlyOn ξ (pastIndices C E t k) (perturbedAvg P β γ E w0 g ξ t k) :=
  (funext (perturbedAvg_def P β γ E w0 g ξ t k)).symm ▸
    DependsOnlyOn.finsetSum Finset.univ fun i _ ↦
      (dependsOnlyOn_perturbedLocal P β γ E w0 hg_meas ξ t k i).const_smul _

end CausalAPI

section L2Bounds

variable [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

omit [IsProbabilityMeasure ℙ] in
private theorem memLp_two_perturbedLocal_of_round (P : Matrix (Fin C) (Fin C) ℝ) (β : ℝ)
    (γ : ℕ → ℝ) (E : ℕ) (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t k i, Measurable (ξ t k i)) {t k : ℕ}
    (hw0 : MemLp (perturbedRoundState P β γ E w0 g ξ t).1 2 ℙ)
    (hg_int : ∀ m < k, ∀ i : Fin C, Integrable (fun ω ↦
      ‖g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2) ℙ) :
    ∀ i : Fin C, MemLp (perturbedLocal P β γ E w0 g ξ t k i) 2 ℙ := by
  induction k with
  | zero => intro i; exact (funext (perturbedLocal_zero P β γ E w0 g ξ t i)).symm ▸ hw0
  | succ k ih =>
    intro i
    have hprev := ih (fun m hm j ↦ hg_int m (Nat.lt_succ_of_lt hm) j) i
    have hg_L2 := memLp_two_of_integrable_norm_sq ((hg_meas i).comp
      (((dependsOnlyOn_perturbedTilde P β γ E w0 hg_meas ξ t k i).measurable hξ_meas).prodMk
        (hξ_meas t k i))).aestronglyMeasurable (hg_int k (Nat.lt_succ_self k) i)
    exact (funext (perturbedLocal_succ P β γ E w0 g ξ t k i)).symm ▸
      hprev.sub (hg_L2.const_smul (γ t))

section L2API

variable (P : Matrix (Fin C) (Fin C) ℝ) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
  (w0 : EuclideanSpace ℝ (Fin D))
  {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
  (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
  {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t k i, Measurable (ξ t k i))
include hg_meas hξ_meas

theorem memLp_two_perturbedRoundState {t : ℕ}
    (hg_int : ∀ t' < t, ∀ k' < E, ∀ i : Fin C, Integrable (fun ω ↦
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ) :
    MemLp (perturbedRoundState P β γ E w0 g ξ t).1 2 ℙ ∧
      ∀ i : Fin C, MemLp (fun ω ↦ (perturbedRoundState P β γ E w0 g ξ t).2 i ω) 2 ℙ := by
  induction t with
  | zero =>
    exact ⟨(funext (perturbedRoundState_zero_fst P β γ E w0 g ξ)).symm ▸ memLp_const w0,
      fun i ↦ (funext (perturbedRoundState_zero_snd P β γ E w0 g ξ i)).symm ▸ memLp_const w0⟩
  | succ t ih =>
    have hloc := memLp_two_perturbedLocal_of_round P β γ E w0 hg_meas hξ_meas
      (ih fun t' ht' k' hk' i ↦ hg_int t' (Nat.lt_succ_of_lt ht') k' hk' i).1
      fun m hm i ↦ hg_int t (Nat.lt_succ_self t) m hm i
    exact ⟨(funext (perturbedRoundState_succ_fst P β γ E w0 g ξ t)).symm ▸
        memLp_two_finsetSum Finset.univ fun i _ ↦ (hloc i).const_smul (∑ j : Fin C, P i j),
      fun i ↦ (funext (perturbedRoundState_succ_snd P β γ E w0 g ξ t i)).symm ▸
        (memLp_two_finsetSum Finset.univ fun n _ ↦ (hloc n).const_smul (P i n)).const_smul
          (∑ j : Fin C, P i j)⁻¹⟩

theorem memLp_two_perturbedU {t : ℕ}
    (hg_int : ∀ t' < t, ∀ k' < E, ∀ i : Fin C, Integrable (fun ω ↦
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (i : Fin C) : MemLp (perturbedU P β γ E w0 g ξ t i) 2 ℙ :=
  (memLp_two_perturbedRoundState P β γ E w0 hg_meas hξ_meas hg_int).2 i

theorem memLp_two_perturbedLocal {t k : ℕ}
    (hg_int : ∀ t' k' (i : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k) → Integrable (fun ω ↦
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (i : Fin C) : MemLp (perturbedLocal P β γ E w0 g ξ t k i) 2 ℙ :=
  memLp_two_perturbedLocal_of_round P β γ E w0 hg_meas hξ_meas
    (memLp_two_perturbedRoundState P β γ E w0 hg_meas hξ_meas
      fun t' ht' k' hk' j ↦ hg_int t' k' j (Or.inl ⟨ht', hk'⟩)).1
    (fun m hm j ↦ hg_int t m j (Or.inr ⟨rfl, hm⟩)) i

theorem memLp_two_perturbedTilde {t k : ℕ}
    (hg_int : ∀ t' k' (i : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k) → Integrable (fun ω ↦
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (i : Fin C) : MemLp (perturbedTilde P β γ E w0 g ξ t k i) 2 ℙ :=
  (funext (perturbedTilde_def P β γ E w0 g ξ t k i)).symm ▸
    ((memLp_two_perturbedLocal P β γ E w0 hg_meas hξ_meas hg_int i).const_smul β).add
      ((memLp_two_perturbedU P β γ E w0 hg_meas hξ_meas
        (fun t' ht' k' hk' j ↦ hg_int t' k' j (Or.inl ⟨ht', hk'⟩)) i).const_smul (1 - β))

theorem memLp_two_perturbedAvg {t k : ℕ}
    (hg_int : ∀ t' k' (i : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k) → Integrable (fun ω ↦
      ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ) :
    MemLp (perturbedAvg P β γ E w0 g ξ t k) 2 ℙ :=
  (funext (perturbedAvg_def P β γ E w0 g ξ t k)).symm ▸
    memLp_two_finsetSum Finset.univ fun i _ ↦
      (memLp_two_perturbedLocal P β γ E w0 hg_meas hξ_meas hg_int i).const_smul
        (∑ j : Fin C, P i j)

end L2API

end L2Bounds

end CausalAndL2

end AlgorithmIterates

/-! ### 2. Preliminary Perturbation Lemmas (Lemma 1, Lemma B.1, Lemma B.2) -/

section PreliminaryLemmas

variable {D C : ℕ} {Ω Ξ : Type*}

/-- **Lemma 1** (`lemma:our_algorithm_average_perturbed_iterate`, `main.tex` L258–262,
`appendices/analysis_our_algorithm.tex` L10–21):
`∑ i, p_i w̃_{t,k}^i = β w̄_{t,k} + (1 - β) w̄_{t,0}`. -/
theorem lemma_our_algorithm_average_perturbed_iterate {P : Matrix (Fin C) (Fin C) ℝ}
    (hPsymm : ∀ i j, P i j = P j i) (hp_ne : ∀ i, ∑ j : Fin C, P i j ≠ 0)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    (g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D))
    (ξ : ℕ → ℕ → Fin C → Ω → Ξ) (t k : ℕ) (ω : Ω) :
    ∑ i : Fin C, (∑ j : Fin C, P i j) • perturbedTilde P β γ E w0 g ξ t k i ω =
      β • perturbedAvg P β γ E w0 g ξ t k ω +
        (1 - β) • perturbedAvg P β γ E w0 g ξ t 0 ω := by
  simp only [perturbedTilde_def, smul_add, Finset.sum_add_distrib, smul_comm _ β,
    smul_comm _ (1 - β), ← Finset.smul_sum]
  rw [← perturbedAvg_def]; congr 2
  cases t with
  | zero =>
    simp only [perturbedU_zero, ← Finset.sum_smul, hPsum, one_smul]
    exact (perturbedAvg_round_zero_zero hPsum β γ E w0 g ξ ω).symm
  | succ t =>
    simp_rw [perturbedU_succ, smul_smul, mul_inv_cancel₀ (hp_ne _), one_smul]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    have hsymm : ∀ n : Fin C, (∑ i : Fin C, P i n) = ∑ i : Fin C, P n i := fun n ↦
      Finset.sum_congr rfl fun i _ ↦ hPsymm i n
    simp_rw [hsymm, ← perturbedAvg_def, ← perturbedAvg_round_succ_zero hPsum]

section ExpectedDeviations

variable [MeasurableSpace Ω] [MeasurableSpace Ξ] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- Local deviation bound `𝔼 ‖w_{t,k}^i - w̄_{t,0}‖² ≤ γ_t² k² G²` within one round of
Algorithm 1. -/
theorem integral_norm_sq_perturbedLocal_sub_init_le {P : Matrix (Fin C) (Fin C) ℝ}
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    {t k : ℕ} {G : ℝ} (i : Fin C)
    (hg_int : ∀ t' k' (j : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k) → Integrable
      (fun ω ↦ ‖g j (perturbedTilde P β γ E w0 g ξ t' k' j ω) (ξ t' k' j ω)‖ ^ 2) ℙ)
    (hg_bound : ∀ m < k,
      ∫ ω, ‖g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    ∫ ω, ‖perturbedLocal P β γ E w0 g ξ t k i ω -
        perturbedAvg P β γ E w0 g ξ t 0 ω‖ ^ 2 ∂ℙ ≤ (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 := by
  have hloc := memLp_two_perturbedLocal P β γ E w0 hg_meas hξ_meas hg_int i
  have havg := memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas fun t' k' j h ↦
    h.elim (fun h1 ↦ hg_int t' k' j (Or.inl h1)) (fun ⟨_, hk'⟩ ↦ absurd hk' (Nat.not_lt_zero _))
  have hint_sub : Integrable (fun ω ↦ ‖perturbedLocal P β γ E w0 g ξ t k i ω -
      perturbedAvg P β γ E w0 g ξ t 0 ω‖ ^ 2) ℙ := by
    simpa only [Pi.sub_apply] using integrable_norm_sq_of_memLp_two (hloc.sub havg)
  have hint_m : ∀ m ∈ Finset.range k, Integrable
      (fun ω ↦ ‖g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2) ℙ := fun m hm ↦
    hg_int t m i (Or.inr ⟨rfl, Finset.mem_range.mp hm⟩)
  have hm := integral_mono hint_sub
    ((integrable_finsetSum (Finset.range k) hint_m).const_mul ((γ t) ^ 2 * (k : ℝ))) fun ω ↦ by
      rw [perturbedLocal_sub_init hPsum, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
      have hcs := norm_sq_sum_le_card_mul_sum (Finset.range k)
        (fun m ↦ g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω))
      rw [Finset.card_range] at hcs
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg (γ t))).trans_eq (by ring)
  rw [integral_const_mul, integral_finsetSum _ hint_m] at hm
  have hsum : ∑ m ∈ Finset.range k,
      ∫ ω, ‖g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2 ∂ℙ ≤ (k : ℝ) * G ^ 2 :=
    (Finset.sum_le_sum fun m hm' ↦ hg_bound m (Finset.mem_range.mp hm')).trans_eq (by simp)
  exact (hm.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring)

/-- **Lemma B.1** (`lemma:our_algorithm_lemma_u_difference`,
`appendices/analysis_our_algorithm.tex` L25–58):
`𝔼 ‖u_t^i - u_t^j‖² ≤ 1_{t ≥ 1} 4 γ_{t-1}² E² G²`. -/
theorem lemma_our_algorithm_lemma_u_difference {P : Matrix (Fin C) (Fin C) ℝ}
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1) (β : ℝ) (γ : ℕ → ℝ) (E : ℕ)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    {t : ℕ} {G : ℝ} (i j : Fin C)
    (hg_int : ∀ t' < t, ∀ k' < E, ∀ l : Fin C, Integrable (fun ω ↦
      ‖g l (perturbedTilde P β γ E w0 g ξ t' k' l ω) (ξ t' k' l ω)‖ ^ 2) ℙ)
    (hg_bound : 1 ≤ t → ∀ k' < E, ∀ l : Fin C,
      ∫ ω, ‖g l (perturbedTilde P β γ E w0 g ξ (t - 1) k' l ω)
        (ξ (t - 1) k' l ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    ∫ ω, ‖perturbedU P β γ E w0 g ξ t i ω - perturbedU P β γ E w0 g ξ t j ω‖ ^ 2 ∂ℙ ≤
      if 1 ≤ t then 4 * (γ (t - 1)) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 else 0 := by
  cases t with
  | zero => simp [perturbedU_zero]
  | succ t =>
    simp only [Nat.succ_sub_one, Nat.le_add_left, ↓reduceIte]
    have hg_int_tE : ∀ t' k' (l : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable
        (fun ω ↦ ‖g l (perturbedTilde P β γ E w0 g ξ t' k' l ω) (ξ t' k' l ω)‖ ^ 2) ℙ :=
      fun t' k' l h ↦ h.elim (fun ⟨ht', hk'⟩ ↦ hg_int t' (Nat.lt_succ_of_lt ht') k' hk' l)
        (fun ⟨ht', hk'⟩ ↦ ht' ▸ hg_int t (Nat.lt_succ_self t) k' hk' l)
    have hU_L2 := memLp_two_perturbedU P β γ E w0 hg_meas hξ_meas hg_int
    have hloc_L2 := memLp_two_perturbedLocal P β γ E w0 hg_meas hξ_meas hg_int_tE
    have havg_L2 := memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas fun t' k' l h ↦
      h.elim (fun h1 ↦ hg_int_tE t' k' l (Or.inl h1))
        (fun ⟨_, hk'⟩ ↦ absurd hk' (Nat.not_lt_zero _))
    have hU_dev : ∀ r : Fin C, ∫ ω, ‖perturbedU P β γ E w0 g ξ (t + 1) r ω -
        perturbedAvg P β γ E w0 g ξ t 0 ω‖ ^ 2 ∂ℙ ≤ (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := fun r ↦ by
      let q : Fin C → ℝ := fun l ↦ P r l / (∑ s : Fin C, P r s)
      have hq_nn : ∀ l ∈ (Finset.univ : Finset (Fin C)), 0 ≤ q l := fun l _ ↦
        div_nonneg (hPnonneg r l) (hp_pos r).le
      have hq_sum : ∑ l : Fin C, q l = 1 := by
        simp only [q, ← Finset.sum_div]; exact div_self (hp_pos r).ne'
      simp_rw [fun ω ↦ show perturbedU P β γ E w0 g ξ (t + 1) r ω -
          perturbedAvg P β γ E w0 g ξ t 0 ω = ∑ l : Fin C, q l •
            (perturbedLocal P β γ E w0 g ξ t E l ω - perturbedAvg P β γ E w0 g ξ t 0 ω) by
        rw [perturbedU_succ, Finset.smul_sum]
        simp_rw [smul_smul, ← div_eq_inv_mul, show ∀ l, P r l / ∑ s : Fin C, P r s = q l from
          fun _ ↦ rfl]
        conv_lhs =>
          rhs; rw [← one_smul ℝ (perturbedAvg P β γ E w0 g ξ t 0 ω), ← hq_sum, Finset.sum_smul]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ (smul_sub _ _ _).symm]
      exact integral_convex_sum_norm_sq_le Finset.univ q hq_nn hq_sum
        (fun l _ ↦ (hloc_L2 l).sub havg_L2)
        (fun l _ ↦ integral_norm_sq_perturbedLocal_sub_init_le hPsum β γ E w0 hg_meas hξ_meas l
          hg_int_tE fun m hm ↦ by simpa using hg_bound (Nat.le_add_left 1 t) m hm l)
    exact (integral_norm_sq_sub_le_two_add (hU_L2 i) (hU_L2 j) havg_L2).trans
      (by linarith only [hU_dev i, hU_dev j])

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] [IsProbabilityMeasure ℙ] in
private theorem lemma_B2_algebra {β γt γp E_r G : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγt : 0 < γt) {t : ℕ} :
    let U_bd := if 1 ≤ t then 4 * γp ^ 2 * E_r ^ 2 * G ^ 2 else 0
    2 * (β⁻¹) ^ 2 * (8 * γt ^ 2 * β ^ 2 * E_r ^ 2 * G ^ 2 + 2 * (1 - β) ^ 2 * U_bd) +
      2 * (1 - β⁻¹) ^ 2 * (2 * γt ^ 2 * β ^ 2 * E_r ^ 2 * G ^ 2 + 2 * (1 - β) ^ 2 * U_bd) ≤
      4 * γt ^ 2 * E_r ^ 2 * G ^ 2 *
        (4 + (1 - β) ^ 2 +
          if 1 ≤ t then 8 * γp ^ 2 / γt ^ 2 * (1 - 1 / β) ^ 2 else 0) := by
  intro U_bd
  have hm : 2 * (β⁻¹) ^ 2 * (8 * γt ^ 2 * β ^ 2 * E_r ^ 2 * G ^ 2) +
      2 * (1 - β⁻¹) ^ 2 * (2 * γt ^ 2 * β ^ 2 * E_r ^ 2 * G ^ 2) =
      4 * γt ^ 2 * E_r ^ 2 * G ^ 2 * (4 + (1 - β) ^ 2) := by field_simp [hβ0.ne']; ring
  by_cases ht1 : 1 ≤ t
  · simp only [U_bd, ht1, ↓reduceIte]
    have h1mb : (1 - β) ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
    have hs1 : 2 * (1 - β⁻¹) ^ 2 * (2 * (1 - β) ^ 2 * (4 * γp ^ 2 * E_r ^ 2 * G ^ 2)) ≤
        2 * (1 - β⁻¹) ^ 2 * (2 * 1 * (4 * γp ^ 2 * E_r ^ 2 * G ^ 2)) := by gcongr
    have hs2 : 2 * (β⁻¹) ^ 2 * (2 * (1 - β) ^ 2 * (4 * γp ^ 2 * E_r ^ 2 * G ^ 2)) +
          2 * (1 - β⁻¹) ^ 2 * (2 * 1 * (4 * γp ^ 2 * E_r ^ 2 * G ^ 2)) =
        4 * γt ^ 2 * E_r ^ 2 * G ^ 2 * (8 * γp ^ 2 / γt ^ 2 * (1 - 1 / β) ^ 2) := by
      field_simp [hβ0.ne', hγt.ne']; ring
    rw [mul_add (4 * γt ^ 2 * E_r ^ 2 * G ^ 2) (4 + (1 - β) ^ 2), ← hm]; linarith only [hs1, hs2]
  · simp only [U_bd, ht1, ↓reduceIte, mul_zero, add_zero]; exact hm.le

/-- **Lemma B.2** (`lemma:our_algorithm_perturbed_iterates_difference`,
`appendices/analysis_our_algorithm.tex` L62–106):
Bounds `𝔼 ‖w̄_{t,k} - w̃_{t,k}^i‖²` for `k ≤ E` and `0 < β < 1`. -/
theorem lemma_our_algorithm_perturbed_iterates_difference {P : Matrix (Fin C) (Fin C) ℝ}
    (hPsymm : ∀ i j, P i j = P j i) (hPnonneg : ∀ i j, 0 ≤ P i j)
    (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (γ : ℕ → ℝ) {E t k : ℕ}
    (hγ : 0 < γ t) (hkE : k ≤ E) (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    {G : ℝ} (i : Fin C)
    (hg_int : ∀ t' k' (l : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k) → Integrable
      (fun ω ↦ ‖g l (perturbedTilde P β γ E w0 g ξ t' k' l ω) (ξ t' k' l ω)‖ ^ 2) ℙ)
    (hg_bound_cur : ∀ m < k, ∀ l : Fin C,
      ∫ ω, ‖g l (perturbedTilde P β γ E w0 g ξ t m l ω) (ξ t m l ω)‖ ^ 2 ∂ℙ ≤ G ^ 2)
    (hg_bound_prev : 1 ≤ t → ∀ m < E, ∀ l : Fin C,
      ∫ ω, ‖g l (perturbedTilde P β γ E w0 g ξ (t - 1) m l ω)
        (ξ (t - 1) m l ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    ∫ ω, ‖perturbedAvg P β γ E w0 g ξ t k ω -
        perturbedTilde P β γ E w0 g ξ t k i ω‖ ^ 2 ∂ℙ ≤
      4 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 *
        (4 + (1 - β) ^ 2 +
          if 1 ≤ t then 8 * (γ (t - 1)) ^ 2 / (γ t) ^ 2 * (1 - 1 / β) ^ 2 else 0) := by
  let p : Fin C → ℝ := fun j ↦ ∑ l : Fin C, P j l
  have hp_nn : ∀ j ∈ (Finset.univ : Finset (Fin C)), 0 ≤ p j := fun j _ ↦
    Finset.sum_nonneg fun l _ ↦ hPnonneg j l
  have hg_int_zero : ∀ t' k' (l : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < 0) → Integrable
      (fun ω ↦ ‖g l (perturbedTilde P β γ E w0 g ξ t' k' l ω) (ξ t' k' l ω)‖ ^ 2) ℙ :=
    fun t' k' l h ↦ h.elim (fun h1 ↦ hg_int t' k' l (Or.inl h1))
      (fun ⟨_, hk'⟩ ↦ absurd hk' (Nat.not_lt_zero _))
  have havg0_L2 := memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas hg_int_zero
  have hloc_L2 := memLp_two_perturbedLocal P β γ E w0 hg_meas hξ_meas hg_int
  have htilde_L2 := memLp_two_perturbedTilde P β γ E w0 hg_meas hξ_meas hg_int
  have htilde0_L2 := memLp_two_perturbedTilde P β γ E w0 hg_meas hξ_meas hg_int_zero
  have hU_L2 := memLp_two_perturbedU P β γ E w0 hg_meas hξ_meas
    fun t' ht' k' hk' l ↦ hg_int t' k' l (Or.inl ⟨ht', hk'⟩)
  have hloc_dev : ∀ j : Fin C, ∫ ω, ‖perturbedLocal P β γ E w0 g ξ t k j ω -
      perturbedAvg P β γ E w0 g ξ t 0 ω‖ ^ 2 ∂ℙ ≤ (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := fun j ↦ by
    have hk_sq : (k : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hkE) 2
    exact (integral_norm_sq_perturbedLocal_sub_init_le hPsum β γ E w0 hg_meas hξ_meas j
      hg_int fun m hm ↦ hg_bound_cur m hm j).trans (by gcongr)
  let U_bd : ℝ := if 1 ≤ t then 4 * (γ (t - 1)) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 else 0
  have hU_diff : ∀ j : Fin C,
      ∫ ω, ‖perturbedU P β γ E w0 g ξ t j ω - perturbedU P β γ E w0 g ξ t i ω‖ ^ 2 ∂ℙ ≤
        U_bd := fun j ↦
    lemma_our_algorithm_lemma_u_difference hPnonneg hp_pos hPsum β γ E w0 hg_meas hξ_meas
      j i (fun t' ht' k' hk' l ↦ hg_int t' k' l (Or.inl ⟨ht', hk'⟩)) hg_bound_prev
  have hA_bound : ∀ j : Fin C, ∫ ω, ‖perturbedTilde P β γ E w0 g ξ t k j ω -
        perturbedTilde P β γ E w0 g ξ t k i ω‖ ^ 2 ∂ℙ ≤
      8 * (γ t) ^ 2 * β ^ 2 * (E : ℝ) ^ 2 * G ^ 2 + 2 * (1 - β) ^ 2 * U_bd := fun j ↦ by
    simp_rw [fun ω ↦ show perturbedTilde P β γ E w0 g ξ t k j ω -
        perturbedTilde P β γ E w0 g ξ t k i ω =
        β • (perturbedLocal P β γ E w0 g ξ t k j ω - perturbedLocal P β γ E w0 g ξ t k i ω) +
          (1 - β) • (perturbedU P β γ E w0 g ξ t j ω - perturbedU P β γ E w0 g ξ t i ω) by
      simp only [perturbedTilde_def, smul_sub]; abel]
    have hadd := integral_norm_sq_weighted_add_le β (1 - β)
      ((hloc_L2 j).sub (hloc_L2 i)) ((hU_L2 j).sub (hU_L2 i))
    simp only [Pi.sub_apply] at hadd
    have hpj : ∫ ω, ‖perturbedLocal P β γ E w0 g ξ t k j ω -
        perturbedLocal P β γ E w0 g ξ t k i ω‖ ^ 2 ∂ℙ ≤
        4 * (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 :=
      (integral_norm_sq_sub_le_two_add (hloc_L2 j) (hloc_L2 i) havg0_L2).trans
        (by linarith only [hloc_dev j, hloc_dev i])
    linarith only [hadd, mul_le_mul_of_nonneg_left hpj (by positivity : (0 : ℝ) ≤ 2 * β ^ 2),
      mul_le_mul_of_nonneg_left (hU_diff j) (by positivity : (0 : ℝ) ≤ 2 * (1 - β) ^ 2)]
  have hB_bound : ∀ j : Fin C, ∫ ω, ‖perturbedTilde P β γ E w0 g ξ t 0 j ω -
        perturbedTilde P β γ E w0 g ξ t k i ω‖ ^ 2 ∂ℙ ≤
      2 * (γ t) ^ 2 * β ^ 2 * (E : ℝ) ^ 2 * G ^ 2 + 2 * (1 - β) ^ 2 * U_bd := fun j ↦ by
    simp_rw [fun ω ↦ show perturbedTilde P β γ E w0 g ξ t 0 j ω -
        perturbedTilde P β γ E w0 g ξ t k i ω =
        (-β) • (perturbedLocal P β γ E w0 g ξ t k i ω - perturbedAvg P β γ E w0 g ξ t 0 ω) +
          (1 - β) • (perturbedU P β γ E w0 g ξ t j ω - perturbedU P β γ E w0 g ξ t i ω) by
      have h0 : perturbedLocal P β γ E w0 g ξ t 0 j ω = perturbedAvg P β γ E w0 g ξ t 0 ω := by
        rw [perturbedLocal_zero, perturbedAvg_zero hPsum]
      simp only [perturbedTilde_def, h0, neg_smul, smul_sub]; abel]
    have hadd := integral_norm_sq_weighted_add_le (-β) (1 - β)
      ((hloc_L2 i).sub havg0_L2) ((hU_L2 j).sub (hU_L2 i))
    simp only [Pi.sub_apply] at hadd
    linarith only [hadd, mul_le_mul_of_nonneg_left (hloc_dev i)
      (by positivity : (0 : ℝ) ≤ 2 * (-β) ^ 2),
      mul_le_mul_of_nonneg_left (hU_diff j) (by positivity : (0 : ℝ) ≤ 2 * (1 - β) ^ 2)]
  simp_rw [fun ω ↦ show perturbedAvg P β γ E w0 g ξ t k ω -
      perturbedTilde P β γ E w0 g ξ t k i ω =
      β⁻¹ • ∑ j : Fin C, p j •
        (perturbedTilde P β γ E w0 g ξ t k j ω - perturbedTilde P β γ E w0 g ξ t k i ω) +
      (1 - β⁻¹) • ∑ j : Fin C, p j •
        (perturbedTilde P β γ E w0 g ξ t 0 j ω - perturbedTilde P β γ E w0 g ξ t k i ω) by
    have hL1k := lemma_our_algorithm_average_perturbed_iterate hPsymm (fun j ↦ (hp_pos j).ne')
      hPsum β γ E w0 g ξ t k ω
    have hL10 := lemma_our_algorithm_average_perturbed_iterate hPsymm (fun j ↦ (hp_pos j).ne')
      hPsum β γ E w0 g ξ t 0 ω
    have hL10' : ∑ j : Fin C, p j • perturbedTilde P β γ E w0 g ξ t 0 j ω =
        perturbedAvg P β γ E w0 g ξ t 0 ω := by rw [hL10, ← add_smul]; simp
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      show ∑ j : Fin C, p j = 1 from hPsum, one_smul]
    rw [hL1k, hL10']
    simp only [smul_add, smul_smul, mul_sub, mul_one, inv_mul_cancel₀ hβ0.ne', one_smul]; module]
  have hadd := integral_norm_sq_weighted_add_le β⁻¹ (1 - β⁻¹)
    (memLp_two_finsetSum Finset.univ fun j _ ↦ ((htilde_L2 j).sub (htilde_L2 i)).const_smul (p j))
    (memLp_two_finsetSum Finset.univ fun j _ ↦ ((htilde0_L2 j).sub (htilde_L2 i)).const_smul (p j))
  have hconvA := integral_convex_sum_norm_sq_le Finset.univ p hp_nn hPsum
    (fun j _ ↦ (htilde_L2 j).sub (htilde_L2 i)) (fun j _ ↦ hA_bound j)
  have hconvB := integral_convex_sum_norm_sq_le Finset.univ p hp_nn hPsum
    (fun j _ ↦ (htilde0_L2 j).sub (htilde_L2 i)) (fun j _ ↦ hB_bound j)
  exact (hadd.trans (add_le_add (mul_le_mul_of_nonneg_left hconvA (by positivity))
    (mul_le_mul_of_nonneg_left hconvB (by positivity)))).trans (lemma_B2_algebra hβ0 hβ1 hγ)

end ExpectedDeviations

end PreliminaryLemmas

/-! ### 3. Shared Per-Step Probabilistic and Deviation Helpers -/

section PerturbedStepHelpers

variable {D C : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]

/-- Joint `L²` integrability of average and perturbed iterates across one local step `k < E`. -/
theorem perturbed_step_L2 {P : Matrix (Fin C) (Fin C) ℝ} {β : ℝ} {γ : ℕ → ℝ}
    {E t k : ℕ} (hk : k < E) {w0 : EuclideanSpace ℝ (Fin D)}
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hg_L2 : ∀ t' k' (i : Fin C), (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < E) → Integrable
      (fun ω ↦ ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ) :
    MemLp (perturbedAvg P β γ E w0 g ξ t k) 2 ℙ ∧
      MemLp (perturbedAvg P β γ E w0 g ξ t 0) 2 ℙ ∧
      MemLp (perturbedAvg P β γ E w0 g ξ t (k + 1)) 2 ℙ ∧
      (∀ i : Fin C, MemLp (perturbedTilde P β γ E w0 g ξ t k i) 2 ℙ) :=
  let hk_lt := fun t' k' i (h : (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k)) ↦
    hg_L2 t' k' i (h.imp id fun ⟨ht', hk'⟩ ↦ ⟨ht', hk'.trans hk⟩)
  let hs_lt := fun t' k' i (h : (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < k + 1)) ↦
    hg_L2 t' k' i (h.imp id fun ⟨ht', hk'⟩ ↦ ⟨ht', lt_of_lt_of_le hk' hk⟩)
  let h0_lt := fun t' k' i (h : (t' < t ∧ k' < E) ∨ (t' = t ∧ k' < 0)) ↦
    hg_L2 t' k' i (h.imp id fun ⟨ht', hk'⟩ ↦ ⟨ht', hk'.trans (by omega)⟩)
  ⟨memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas hk_lt,
    memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas h0_lt,
    memLp_two_perturbedAvg P β γ E w0 hg_meas hξ_meas hs_lt,
    fun i ↦ memLp_two_perturbedTilde P β γ E w0 hg_meas hξ_meas hk_lt i⟩

/-- Per-step `L²` integrability, unbiasedness orthogonality against any `pastIndices C E t k`
vector `U`, and variance bound `S σ²` for the weighted stochastic gradient noise of Algorithm 1. -/
theorem perturbed_step_noise_ortho_and_var {L σ : ℝ}
    {P : Matrix (Fin C) (Fin C) ℝ} {β : ℝ} {γ : ℕ → ℝ} {E t k : ℕ}
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    {w0 : EuclideanSpace ℝ (Fin D)}
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ i w, ∫ ω, g i w (ξ t k i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ i w, Integrable (fun ω ↦ g i w (ξ t k i ω)) ℙ)
    (h_var : ∀ i w, ∫ ω, ‖g i w (ξ t k i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ i : Fin C,
      Integrable (fun ω ↦ ‖g i (perturbedTilde P β γ E w0 g ξ t k i ω) (ξ t k i ω)‖ ^ 2) ℙ)
    (hw_L2 : ∀ i : Fin C, MemLp (perturbedTilde P β γ E w0 g ξ t k i) 2 ℙ)
    {U : Ω → EuclideanSpace ℝ (Fin D)}
    (hU_dep : DependsOnlyOn ξ (pastIndices C E t k) U) (hU_L2 : MemLp U 2 ℙ) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    let e_noise : Ω → EuclideanSpace ℝ (Fin D) := fun ω ↦
      ∑ i : Fin C, p i • (g i (perturbedTilde P β γ E w0 g ξ t k i ω) (ξ t k i ω) -
        gradient (f i) (perturbedTilde P β γ E w0 g ξ t k i ω))
    MemLp e_noise 2 ℙ ∧ (∫ ω, ⟪U ω, e_noise ω⟫ ∂ℙ = 0) ∧
      (∫ ω, ‖e_noise ω‖ ^ 2 ∂ℙ ≤ weightSqSum p * σ ^ 2) := by
  intro p e_noise
  have he_i : ∀ i : Fin C, MemLp (fun ω ↦ g i (perturbedTilde P β γ E w0 g ξ t k i ω)
      (ξ t k i ω) - gradient (f i) (perturbedTilde P β γ E w0 g ξ t k i ω)) 2 ℙ := fun i ↦
    (memLp_two_of_integrable_norm_sq ((hg_meas i).comp
      (((dependsOnlyOn_perturbedTilde P β γ E w0 hg_meas ξ t k i).measurable hξ_meas).prodMk
        (hξ_meas t k i))).aestronglyMeasurable (hg_L2 i)).sub
      (memLp_gradient_comp_of_hasLipschitzGrad (hf_sm i) (hw_L2 i))
  have hcross : ∫ ω, ⟪U ω, e_noise ω⟫ ∂ℙ = 0 := by
    simp_rw [fun ω ↦ show ⟪U ω, e_noise ω⟫ = ∑ i : Fin C, p i *
        ⟪U ω, g i (perturbedTilde P β γ E w0 g ξ t k i ω) (ξ t k i ω) -
          gradient (f i) (perturbedTilde P β γ E w0 g ξ t k i ω)⟫ by
      simp only [e_noise, inner_sum, inner_smul_right]]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_inner_of_memLp_two hU_L2 (he_i i)).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hw_dep := dependsOnlyOn_perturbedTilde P β γ E w0 hg_meas ξ t k i
    rw [integral_const_mul, integral_inner_stochGrad_sub_eq_zero (hf_sm i) (hg_meas i)
      (hU_dep.measurable hξ_meas) (hw_dep.measurable hξ_meas) (hξ_meas t k i)
      ((hU_dep.prodMk hw_dep).indepFun_of_notMem hξ_meas hξ_indep
        (notMem_pastIndices_self C E t k i)) hU_L2 (hw_L2 i) (hg_L2 i)
      (h_unbiased i) (h_int_g i), mul_zero]
  exact ⟨memLp_two_finsetSum Finset.univ fun i _ ↦ (he_i i).const_smul (p i), hcross,
    integral_norm_sq_weighted_stochGrad_sub_le hf_sm hg_meas hξ_meas hξ_indep
      (notMem_pastIndices_self C E t k)
      (fun i ↦ dependsOnlyOn_perturbedTilde P β γ E w0 hg_meas ξ t k i)
      hw_L2 hg_L2 h_unbiased h_int_g h_var⟩

omit [MeasurableSpace Ξ] [IsProbabilityMeasure ℙ] in
/-- Global average iterate deviation bound `𝔼 ‖w̄_{t,k} - w̄_{t,0}‖² ≤ γ_t² E² G²` for `k ≤ E`. -/
theorem integral_norm_sq_perturbedAvg_sub_init_le {P : Matrix (Fin C) (Fin C) ℝ}
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    (β : ℝ) (γ : ℕ → ℝ) (E : ℕ) (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} {t k : ℕ} {G : ℝ} (hkE : k ≤ E)
    (havg_L2 : MemLp (perturbedAvg P β γ E w0 g ξ t k) 2 ℙ)
    (havg0_L2 : MemLp (perturbedAvg P β γ E w0 g ξ t 0) 2 ℙ)
    (hg_int : ∀ m < k, ∀ i : Fin C,
      Integrable (fun ω ↦ ‖g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2) ℙ)
    (hg_bound : ∀ m < k, ∀ i : Fin C,
      ∫ ω, ‖g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) :
    ∫ ω, ‖perturbedAvg P β γ E w0 g ξ t k ω - perturbedAvg P β γ E w0 g ξ t 0 ω‖ ^ 2 ∂ℙ ≤
      (γ t) ^ 2 * (E : ℝ) ^ 2 * G ^ 2 := by
  let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
  have hp_nn : ∀ i ∈ (Finset.univ : Finset (Fin C)), 0 ≤ p i := fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hPnonneg i j
  have hint_sub : Integrable (fun ω ↦ ‖perturbedAvg P β γ E w0 g ξ t k ω -
      perturbedAvg P β γ E w0 g ξ t 0 ω‖ ^ 2) ℙ := by
    simpa only [Pi.sub_apply] using integrable_norm_sq_of_memLp_two (havg_L2.sub havg0_L2)
  have hint_m : ∀ m ∈ Finset.range k, Integrable (fun ω ↦ ∑ i : Fin C, p i *
      ‖g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2) ℙ := fun m hm ↦
    integrable_finsetSum Finset.univ fun i _ ↦ (hg_int m (Finset.mem_range.mp hm) i).const_mul _
  have hm := integral_mono hint_sub
    ((integrable_finsetSum _ hint_m).const_mul ((γ t) ^ 2 * (k : ℝ))) fun ω ↦ by
      rw [perturbedAvg_sub_init, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
      have h1 := norm_sq_sum_le_card_mul_sum (Finset.range k)
        (fun m ↦ ∑ i : Fin C, p i • g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω))
      rw [Finset.card_range] at h1
      have h2 := Finset.sum_le_sum fun m (_ : m ∈ Finset.range k) ↦
        norm_sq_convex_sum_le Finset.univ p
          (fun i ↦ g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω)) hp_nn hPsum
      exact (mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)))
        (sq_nonneg (γ t))).trans_eq (by ring)
  rw [integral_const_mul, integral_finsetSum _ hint_m] at hm
  have hsum_le : ∑ m ∈ Finset.range k, ∫ ω, ∑ i : Fin C, p i *
        ‖g i (perturbedTilde P β γ E w0 g ξ t m i ω) (ξ t m i ω)‖ ^ 2 ∂ℙ ≤ (k : ℝ) * G ^ 2 :=
    (Finset.sum_le_sum fun m hm' ↦ integral_weighted_le Finset.univ p hp_nn hPsum
      (fun i _ ↦ hg_int m (Finset.mem_range.mp hm') i)
      (fun i _ ↦ hg_bound m (Finset.mem_range.mp hm') i)).trans_eq (by simp [nsmul_eq_mul])
  have hk_sq : (k : ℝ) ^ 2 ≤ (E : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hkE) 2
  have h1 := hm.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  rw [show (γ t) ^ 2 * (k : ℝ) * ((k : ℝ) * G ^ 2) = (γ t) ^ 2 * (k : ℝ) ^ 2 * G ^ 2 by ring] at h1
  exact h1.trans (by gcongr)

end PerturbedStepHelpers

end Papers.arxiv_2410_05545
