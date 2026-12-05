module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.ConvolutionBounds
public import Papers.arxiv_2405_19553.Verification

/-!
# Source-Note Counterexamples on Genuine Carriers

This module establishes compiling counterexamples on genuine canonical carriers for six
mathematical discrepancies in Holden Lee & Matheau Santana-Gijzen (`arXiv:2405.19553v1`):

1. `counterexample_lemma_2_2_uncentered`: `Lemma \ref{l:2.2}` (`main.tex:1014`,
   `arXiv:2405.19553v1`) does not hold when `f` is uncentered inside `Var(ν_n^N(f))`.
2. `counterexample_theorem_2_1_simplified_unscaled`: `\eqref{simplified 2.1}` (`main.tex:1034`,
   `arXiv:2405.19553v1`) requires the `‖f‖_{L_p(μ_n)}^2` factor on `\bar v_n`.
3. `counterexample_glauber_strict_inequality`: `Proposition \ref{glauber:assumptions}`
   (`main.tex:505`, `arXiv:2405.19553v1`) satisfies strict inequality `<` rather than equality
   `=` for multimodal Glauber dynamics on `Fin 1 → Bool`.
4. `counterexample_wasserstein_second_moment_no_sqrt`: `Section 3.3` (`main.tex:938`,
   `arXiv:2405.19553v1`) last equality `W₂(δ_0, μ_n) = 𝔼_{μ_n}[‖X‖²]` requires the square root
   on `EuclideanSpace ℝ (Fin 1)`.
5. `counterexample_lemma_markov_not_strictAnti`: `Lemma \ref{l:markov}` (`main.tex:1208`,
   `arXiv:2405.19553v1`) strict decrease does not hold on constant observables (where
   `-d/dt Var_π(P_t f)` is identically `0`).
6. `counterexample_hyper_half_step_exponent`: `main.tex:1562` (`arXiv:2405.19553v1`) does not hold
   with `(w*)^{-1/(2p)}` in place of `(w*)^{-1/p}` at `p = 4` on a two-island Poisson-continuized
   Markov mixture on `Fin 2 → Bool`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Finset Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

/-! ### 1. Compiling Counterexamples on Genuine Carriers -/

section SourceCounterexamples

/-- **Counterexample 1 (`Lemma \ref{l:2.2}`, `main.tex:1014`, `arXiv:2405.19553v1`)**:
on a genuine `2`-level (`steps = 1`), `1`-particle (`N = 1`) SMC system over `Fin 1 → Bool` with
`μ_0 = Uniform({F, T})`, `μ_1 = (3/4) δ_F + (1/4) δ_T`, exact density ratio
`\bar g_{0,1}(F) = 3/2, \bar g_{0,1}(T) = 1/2`, invariant kernels `P_0 = P_1 = Kernel.id`, and
observable `f(F) = 2, f(T) = 6` (`μ_1(f) = 3`, `‖f - μ_1(f)‖_{sup} = 3`):
- the actual MSE is `𝔼[(η_1^1(f) - μ_1(f))²] = 5`,
- whereas the uncentered RHS in `main.tex:1014` evaluates to
  `2 Var(ν_1^1(f)) + 2 ‖f - μ_1(f)‖_{sup}² Var(ν_1^1(1)) = 2 · 0 + 2 · 9 · (1/4) = 9/2 < 5`. -/
theorem counterexample_lemma_2_2_uncentered :
    ∃ (μ : Fin 2 → Measure (Fin 1 → Bool)) (_ : ∀ k, IsProbabilityMeasure (μ k))
      (P : Fin 2 → Kernel (Fin 1 → Bool) (Fin 1 → Bool)) (_ : ∀ k, IsMarkovKernel (P k))
      (gBar : Fin 1 → (Fin 1 → Bool) → ℝ) (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
      (hg_nn : ∀ j x, 0 ≤ gBar j x) (f : (Fin 1 → Bool) → ℝ),
      IsBoundedMeasurable f ∧
      (∀ (j : Fin 1) (h : (Fin 1 → Bool) → ℝ), IsBoundedMeasurable h →
        ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
          ∫ x, h x ∂(μ j.succ)) ∧
      (∀ x, |f x - ∫ y, f y ∂(μ 1)| ≤ 3) ∧
      2 * variance (nuN (N := 1) gBar 1 f)
            (smcTrajectory (N := 1) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) +
          2 * (3 : ℝ) ^ 2 * variance (nuN (N := 1) gBar 1 1)
            (smcTrajectory (N := 1) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) <
        ∫ ω, (etaN 1 f ω - ∫ y, f y ∂(μ 1)) ^ 2
          ∂(smcTrajectory (N := 1) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) := by
  let p0 : (Fin 1 → Bool) → ℝ := fun _ ↦ 1 / 2
  let p1 : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 1 / 4 else 3 / 4
  have hp0_nn : ∀ x, 0 ≤ p0 x := fun _ ↦ by norm_num
  have hp1_nn : ∀ x, 0 ≤ p1 x := fun x ↦ by
    rcases Bool.dichotomy (x 0) with h | h <;> (dsimp only [p1]; rw [h]; norm_num)
  have hp0_sum : ∑ x, p0 x = 1 := by
    rw [univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]; norm_num [p0]
  have hp1_sum : ∑ x, p1 x = 1 := by
    rw [univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]; simp [p1]; norm_num
  let μ : Fin 2 → Measure (Fin 1 → Bool) :=
    fun k ↦ match k with | ⟨0, _⟩ => hypercubeMeasure p0 | ⟨1, _⟩ => hypercubeMeasure p1
  have hμ_prob : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by
    fin_cases k
    · exact isProbabilityMeasure_hypercubeMeasure hp0_nn hp0_sum
    · exact isProbabilityMeasure_hypercubeMeasure hp1_nn hp1_sum
  have hμ0_prob : IsProbabilityMeasure (μ 0) := hμ_prob 0
  have hμ1_prob : IsProbabilityMeasure (μ 1) := hμ_prob 1
  let P : Fin 2 → Kernel (Fin 1 → Bool) (Fin 1 → Bool) := fun _ ↦ Kernel.id
  have hP_mk : ∀ k, IsMarkovKernel (P k) := fun _ ↦ inferInstance
  let gBar : Fin 1 → (Fin 1 → Bool) → ℝ := fun _ x ↦ if x 0 then 1 / 2 else 3 / 2
  have hg_bm : ∀ j, IsBoundedMeasurable (gBar j) := fun j ↦ isBoundedMeasurable_of_finite (gBar j)
  have hg_nn : ∀ j x, 0 ≤ gBar j x := fun _ x ↦ by
    rcases Bool.dichotomy (x 0) with h | h <;> (dsimp only [gBar]; rw [h]; norm_num)
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 6 else 2
  have hf_bm : IsBoundedMeasurable f := isBoundedMeasurable_of_finite f
  have hq_step : ∀ (j : Fin 1) (h : (Fin 1 → Bool) → ℝ), IsBoundedMeasurable h →
      ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
        ∫ x, h x ∂(μ j.succ) := by
    intro j h _
    fin_cases j
    change ∫ x, qStep (gBar 0) Kernel.id h x ∂(hypercubeMeasure p0) =
      ∫ x, h x ∂(hypercubeMeasure p1)
    have hq_id : ∀ x, qStep (gBar 0) Kernel.id h x = gBar 0 x * h x := fun x ↦ by
      simp [qStep_apply, Kernel.id_apply]
    simp_rw [hq_id]
    rw [integral_hypercubeMeasure hp0_nn, integral_hypercubeMeasure hp1_nn,
      univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one,
      Finset.sum_pair false_ne_true_fin_one]
    simp [p0, p1, gBar]
    ring
  have hmean1 : ∫ y, f y ∂(μ 1) = 3 := by
    change ∫ y, f y ∂(hypercubeMeasure p1) = 3
    rw [integral_hypercubeMeasure hp1_nn, univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]
    simp [p1, f]; norm_num
  have hMsup : ∀ x, |f x - ∫ y, f y ∂(μ 1)| ≤ 3 := fun x ↦ by
    rw [hmean1]
    rcases Bool.dichotomy (x 0) with h | h <;> (dsimp only [f]; rw [h]; norm_num)
  let traj := smcTrajectory (N := 1) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)
  have htraj_prob : IsProbabilityMeasure traj := inferInstance
  have hmean_nu_f : ∫ ω, nuN (N := 1) gBar 1 f ω ∂traj = 3 := by
    have h := integral_nuN_eq (N := 1) μ P hg_bm hg_nn hq_step (le_rfl : 1 ≤ 1) hf_bm
    simpa [traj, hmean1] using h
  have hsq_nu_f : ∫ ω, (nuN (N := 1) gBar 1 f ω) ^ 2 ∂traj = 9 := by
    have hrec := integral_nuN_sq_succ (N := 1) (μ 0) P hg_bm hg_nn Nat.zero_lt_one hf_bm
    have hqf : qStep (gBar 0) (P 1) f = fun _ ↦ 3 := by
      ext x
      simp only [qStep_apply, P, Kernel.id_apply, integral_dirac]
      rcases Bool.dichotomy (x 0) with h | h <;> (dsimp only [gBar, f]; rw [h]; norm_num)
    have hqf2 : qStep (gBar 0) (P 1) (fun y ↦ f y ^ 2) = fun x ↦ 3 * f x := by
      ext x
      simp only [qStep_apply, P, Kernel.id_apply, integral_dirac]
      rcases Bool.dichotomy (x 0) with h | h <;> (dsimp only [gBar, f]; rw [h]; norm_num)
    have hq1 : qStep (gBar 0) (P 1) 1 = gBar 0 := funext fun x ↦ qStep_one (gBar 0) (P 1) x
    change ∫ ω, (nuN (N := 1) gBar 1 f ω) ^ 2 ∂traj -
        ∫ ω, (nuN (N := 1) gBar 0 (qStep (gBar 0) (P 1) f) ω) ^ 2 ∂traj =
      ((1 : ℝ) / (1 : ℕ)) * ∫ ω,
        (nuN (N := 1) gBar 0 (qStep (gBar 0) (P 1) 1) ω *
          nuN (N := 1) gBar 0 (qStep (gBar 0) (P 1) (fun y ↦ f y ^ 2)) ω -
          (nuN (N := 1) gBar 0 (qStep (gBar 0) (P 1) f) ω) ^ 2) ∂traj at hrec
    rw [hqf, hqf2, hq1] at hrec
    have hnu0_eq : ∀ (h : (Fin 1 → Bool) → ℝ) (ω : ℕ → Fin 1 → Fin 1 → Bool),
        nuN (N := 1) gBar 0 h ω = h (ω 0 0) := fun h ω ↦ by
      simp [nuN_def, phiWeight_zero, etaN_def]
    have hprod_zero : ∀ ω : ℕ → Fin 1 → Fin 1 → Bool,
        nuN (N := 1) gBar 0 (gBar 0) ω * nuN (N := 1) gBar 0 (fun x ↦ 3 * f x) ω -
          (nuN (N := 1) gBar 0 (fun _ ↦ 3) ω) ^ 2 = 0 := fun ω ↦ by
      rw [hnu0_eq, hnu0_eq, hnu0_eq]
      rcases Bool.dichotomy (ω 0 0 0) with h | h <;> (dsimp only [gBar, f]; rw [h]; norm_num)
    have hnu0_3 : ∀ ω : ℕ → Fin 1 → Fin 1 → Bool,
        (nuN (N := 1) gBar 0 (fun _ ↦ 3) ω) ^ 2 = 9 := fun ω ↦ by
      rw [hnu0_eq]; norm_num
    simp_rw [hprod_zero, hnu0_3] at hrec
    rw [integral_zero, mul_zero, integral_const, probReal_univ, one_smul] at hrec
    linarith
  have hvar_nu_f : variance (nuN (N := 1) gBar 1 f) traj = 0 := by
    rw [variance_eq_sub
      (memLp_two_of_isBoundedMeasurable (isBoundedMeasurable_nuN hg_bm 1 hf_bm))]
    simp only [Pi.pow_apply, hsq_nu_f, hmean_nu_f]
    norm_num
  have h1_const : (1 : (Fin 1 → Bool) → ℝ) = fun _ ↦ 1 := rfl
  have hmean_nu_1 : ∫ ω, nuN (N := 1) gBar 1 1 ω ∂traj = 1 := by
    have h := integral_nuN_eq (N := 1) μ P hg_bm hg_nn hq_step (le_rfl : 1 ≤ 1)
      (f := (1 : (Fin 1 → Bool) → ℝ)) (isBoundedMeasurable_const 1)
    change ∫ ω, nuN (N := 1) gBar 1 1 ω ∂traj = ∫ x, (1 : ℝ) ∂(μ 1) at h
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  have hsq_nu_1 : ∫ ω, (nuN (N := 1) gBar 1 1 ω) ^ 2 ∂traj = 5 / 4 := by
    have h1_eq : ∀ ω : ℕ → Fin 1 → Fin 1 → Bool,
        (nuN (N := 1) gBar 1 1 ω) ^ 2 = nuN (N := 1) gBar 0 (fun x ↦ (gBar 0 x) ^ 2) ω := by
      intro ω
      rw [nuN_one, phiWeight_succ gBar Nat.zero_lt_one, phiWeight_zero, one_mul,
        nuN_def, phiWeight_zero, one_mul, etaN_def, etaN_def]
      simp
    simp_rw [h1_eq]
    rw [integral_nuN_zero_eq (μ 0) P hg_nn _ (isBoundedMeasurable_of_finite _)]
    change ∫ x, (gBar 0 x) ^ 2 ∂(hypercubeMeasure p0) = 5 / 4
    rw [integral_hypercubeMeasure hp0_nn, univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]
    simp [p0, gBar]; norm_num
  have hvar_nu_1 : variance (nuN (N := 1) gBar 1 1) traj = 1 / 4 := by
    have hbm1 : IsBoundedMeasurable (nuN (N := 1) gBar 1 (1 : (Fin 1 → Bool) → ℝ)) :=
      isBoundedMeasurable_nuN hg_bm 1 (isBoundedMeasurable_const 1)
    rw [variance_eq_sub (memLp_two_of_isBoundedMeasurable hbm1)]
    simp only [Pi.pow_apply, hsq_nu_1, hmean_nu_1]
    norm_num
  have hmse_eq : ∫ ω, (etaN 1 f ω - ∫ y, f y ∂(μ 1)) ^ 2 ∂traj = 5 := by
    rw [hmean1]
    let hsq : (Fin 1 → Bool) → ℝ := fun x ↦ (f x - 3) ^ 2
    let gInv : (Fin 1 → Bool) → ℝ := fun x ↦ (gBar 0 x)⁻¹
    let F : (ℕ → Fin 1 → Fin 1 → Bool) → ℝ := etaN 0 gInv
    have hhsq_bm : IsBoundedMeasurable hsq := isBoundedMeasurable_of_finite hsq
    have hF_bm : IsBoundedMeasurable F :=
      isBoundedMeasurable_etaN 0 (isBoundedMeasurable_of_finite gInv)
    have hF_dep : ∀ ω, F (truncatePath 0 (Preorder.frestrictLe 0 ω)) = F ω :=
      fun ω ↦ etaN_truncatePath le_rfl gInv ω
    have h0_fin : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
    have hpt : (fun ω : ℕ → Fin 1 → Fin 1 → Bool ↦ (etaN 1 f ω - 3) ^ 2) =
        fun ω ↦ F ω * nuN (N := 1) gBar 1 hsq ω := by
      ext ω
      dsimp only [F, gInv, hsq]
      rw [nuN_def, phiWeight_succ gBar Nat.zero_lt_one, h0_fin, phiWeight_zero, one_mul,
        etaN_def, etaN_def, etaN_def, etaN_def]
      simp only [Nat.cast_one, div_one, Fin.sum_univ_one]
      have hg_pos : gBar 0 (ω 0 0) ≠ 0 := by
        rcases Bool.dichotomy (ω 0 0 0) with h | h <;> (dsimp only [gBar]; rw [h]; norm_num)
      field_simp [hg_pos]
    rw [hpt, integral_prefix_mul_nuN_succ
      (μ 0) P hg_bm hg_nn Nat.zero_lt_one hF_bm hF_dep hhsq_bm]
    have hpt2 : (fun ω : ℕ → Fin 1 → Fin 1 → Bool ↦
        F ω * nuN (N := 1) gBar 0 (qStep (gBar ⟨0, Nat.zero_lt_one⟩) (P 1) hsq) ω) =
        nuN (N := 1) gBar 0 hsq := by
      ext ω
      dsimp only [F, gInv]
      rw [h0_fin, nuN_def, nuN_def, phiWeight_zero, one_mul, etaN_def, etaN_def, etaN_def]
      simp only [Nat.cast_one, div_one, Fin.sum_univ_one, qStep_apply, P, Kernel.id_apply,
        integral_dirac]
      have hg_pos : gBar 0 (ω 0 0) ≠ 0 := by
        rcases Bool.dichotomy (ω 0 0 0) with h | h <;> (dsimp only [gBar]; rw [h]; norm_num)
      field_simp [hg_pos]
    rw [hpt2, integral_nuN_zero_eq (μ 0) P hg_nn _ hhsq_bm]
    change ∫ x, hsq x ∂(hypercubeMeasure p0) = 5
    rw [integral_hypercubeMeasure hp0_nn, univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]
    simp [p0, hsq, f]; norm_num
  refine ⟨μ, hμ_prob, P, hP_mk, gBar, hg_bm, hg_nn, f, hf_bm, hq_step, hMsup, ?_⟩
  change 2 * variance (nuN (N := 1) gBar 1 f) traj +
      2 * (3 : ℝ) ^ 2 * variance (nuN (N := 1) gBar 1 1) traj <
    ∫ ω, (etaN 1 f ω - ∫ y, f y ∂(μ 1)) ^ 2 ∂traj
  rw [hvar_nu_f, hvar_nu_1, hmse_eq]
  norm_num

/-- **Counterexample 2 (`Theorem \ref{t:2.1}`, `\eqref{simplified 2.1}`, `main.tex:1034`,
`arXiv:2405.19553v1`)**:
at `steps = 0`, `N = 1`, `p = 2` on `Fin 1 → Bool` with `μ_0 = Uniform({F, T})`, `P_0 = Kernel.id`,
`c ≡ 0` (`2 \bar c_0(2) = 0 ≤ 1 = N`), and `f(F) = 0, f(T) = 4`:
- `Var(ν_0^1(f)) = Var_{μ_0}(f) = 4`,
- whereas the unscaled simplified RHS in `main.tex:1034` evaluates to
  `(1 / N) * (\bar v_0 + 2 \bar v_0 ‖f‖_{L_2(μ_0)}^2 \hat c_0 / N) = \bar v_0 ≤ 1 < 4`. -/
theorem counterexample_theorem_2_1_simplified_unscaled :
    ∃ (μ : Fin 1 → Measure (Fin 1 → Bool)) (_ : ∀ k, IsProbabilityMeasure (μ k))
      (P : Fin 1 → Kernel (Fin 1 → Bool) (Fin 1 → Bool)) (_ : ∀ k, IsMarkovKernel (P k))
      (gBar : Fin 0 → (Fin 1 → Bool) → ℝ) (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
      (hg_nn : ∀ j x, 0 ≤ gBar j x) (c : ℕ → ℕ → ℝ) (f : (Fin 1 → Bool) → ℝ),
      IsBoundedMeasurable f ∧
      2 * cBar 2 gBar P μ c 0 ≤ (1 : ℝ) ∧
      ((1 : ℝ) / (1 : ℕ)) *
          (vBar 2 gBar P μ 0 +
            2 * vBar 2 gBar P μ 0 * lpNorm 2 (μ 0) f ^ 2 * cHat 2 gBar P μ c 0 / (1 : ℕ)) <
        variance (nuN (N := 1) gBar 0 f)
          (smcTrajectory (N := 1) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) := by
  let p0 : (Fin 1 → Bool) → ℝ := fun _ ↦ 1 / 2
  have hp0_nn : ∀ x, 0 ≤ p0 x := fun _ ↦ by norm_num
  have hp0_sum : ∑ x, p0 x = 1 := by
    rw [univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]; norm_num [p0]
  let μSeq : Fin 1 → Measure (Fin 1 → Bool) := fun _ ↦ hypercubeMeasure p0
  have hμ_prob : ∀ k, IsProbabilityMeasure (μSeq k) :=
    fun _ ↦ isProbabilityMeasure_hypercubeMeasure hp0_nn hp0_sum
  have hμ0_prob : IsProbabilityMeasure (μSeq 0) := hμ_prob 0
  let P : Fin 1 → Kernel (Fin 1 → Bool) (Fin 1 → Bool) := fun _ ↦ Kernel.id
  have hP_mk : ∀ k, IsMarkovKernel (P k) := fun _ ↦ inferInstance
  let gBar : Fin 0 → (Fin 1 → Bool) → ℝ := fun j ↦ Fin.elim0 j
  have hg_bm : ∀ j, IsBoundedMeasurable (gBar j) := fun j ↦ Fin.elim0 j
  have hg_nn : ∀ j x, 0 ≤ gBar j x := fun j ↦ Fin.elim0 j
  let c : ℕ → ℕ → ℝ := fun _ _ ↦ 0
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 4 else 0
  have hf_bm : IsBoundedMeasurable f := isBoundedMeasurable_of_finite f
  have hcHat0 : cHat 2 gBar P μSeq c 0 = 0 := cHat_zero 2 gBar P μSeq c
  have hcBar0 : cBar 2 gBar P μSeq c 0 = 0 := by
    rw [cBar_def]
    refine le_antisymm (Finset.sup'_le _ _ fun m hm ↦ ?_) ?_
    · have hm0 : m = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hm)
      rw [hm0, hcHat0]
    · have hle := cHat_le_cBar 2 gBar P μSeq c (le_rfl : 0 ≤ 0)
      rw [hcHat0, cBar_def] at hle
      exact hle
  have hvHat0_le : vHat 2 gBar P μSeq 0 ≤ 1 := by
    rw [vHat_def]
    refine Real.sSup_le ?_ zero_le_one
    rintro r ⟨h, hh_bm, hh_le1, rfl⟩
    have hr1 : Finset.range (0 + 1) = {0} := rfl
    rw [hr1, Finset.sum_singleton]
    simp only [le_rfl, ↓reduceDIte, qOp_self]
    have h1 := variance_le_lpNorm_sq (le_rfl : (2 : ℝ) ≤ 2) (μSeq 0) hh_bm
    have h2 : lpNorm 2 (μSeq 0) h ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (lpNorm_nonneg 2 (μSeq 0) h) (hh_le1 le_rfl) 2
      simpa using this
    exact h1.trans h2
  have hvBar0_le : vBar 2 gBar P μSeq 0 ≤ 1 := by
    rw [vBar_def]
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    have hm0 : m = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hm)
    rwa [hm0]
  have hvar_f : variance (nuN (N := 1) gBar 0 f)
      (smcTrajectory (N := 1) (μSeq 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) = 4 := by
    rw [variance_nuN_zero (μSeq 0) P hg_nn _ hf_bm,
      variance_eq_sub (memLp_two_of_isBoundedMeasurable hf_bm)]
    simp only [Nat.cast_one, div_one, one_mul, Pi.pow_apply, μSeq]
    rw [integral_hypercubeMeasure hp0_nn, integral_hypercubeMeasure hp0_nn,
      univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one,
      Finset.sum_pair false_ne_true_fin_one]
    simp [p0, f]; norm_num
  refine ⟨μSeq, hμ_prob, P, hP_mk, gBar, hg_bm, hg_nn, c, f, hf_bm,
    by rw [hcBar0]; norm_num, ?_⟩
  rw [hcHat0, hvar_f]
  simp only [Nat.cast_one, div_one, mul_zero, add_zero, one_mul]
  linarith

/-- **Counterexample 3 (`Proposition \ref{glauber:assumptions}`, `main.tex:505`,
`arXiv:2405.19553v1`)**:
for a `2`-mode mixture `p = (1/2) p_0 + (1/2) p_1` on `Fin 1 → Bool` with `p_0 = (3/4, 1/4)`,
`p_1 = (1/4, 3/4)` (`p = (1/2, 1/2)`), and `f(F) = 0, f(T) = 1`, heat-bath Glauber dynamics
satisfies strict inequality `<` rather than equality `=`:
`⟨f, (P - I) f⟩_p = -1/4 < -3/16 = ∑_{i=0}^1 w_i ⟨f, (P_i - I) f⟩_{p_i}`. -/
theorem counterexample_glauber_strict_inequality :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let pComp := witnessCompPMF
    let p : (Fin 1 → Bool) → ℝ := fun x ↦ ∑ i : Fin 2, w i * pComp i x
    let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 1 else 0
    ∫ x, f x * markovDiffGenerator (glauberKernel p) f x ∂(hypercubeMeasure p) <
      ∑ i : Fin 2, w i *
        ∫ x, f x * markovDiffGenerator (glauberKernel (pComp i)) f x
          ∂(hypercubeMeasure (pComp i)) := by
  intro w pComp p f
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by dsimp [w]; norm_num) (witnessCompPMF_nonneg i x)
  have hxF : flipCoord (fun _ : Fin 1 ↦ false) 0 = fun _ ↦ true := by
    ext j; fin_cases j; simpa using flipCoord_apply_same (fun _ : Fin 1 ↦ false) 0
  have hxT : flipCoord (fun _ : Fin 1 ↦ true) 0 = fun _ ↦ false := by
    ext j; fin_cases j; simpa using flipCoord_apply_same (fun _ : Fin 1 ↦ true) 0
  have hLHS : -(∫ x, f x * markovDiffGenerator (glauberKernel p) f x ∂(hypercubeMeasure p)) =
      1 / 4 := by
    rw [neg_inner_glauber_eq_edge_sum hp_nn f, univ_fin_one_bool,
      Finset.sum_pair false_ne_true_fin_one]
    simp only [Nat.cast_one, mul_one, one_div, Fin.sum_univ_one]
    rw [glauberFlipProb_def, glauberFlipProb_def, hxF, hxT]
    dsimp only [p, w, pComp]
    simp only [Fin.sum_univ_two, witnessCompPMF_apply_zero, witnessCompPMF_apply_one, f]
    norm_num
  have hRHS0 : -(∫ x, f x * markovDiffGenerator (glauberKernel (pComp 0)) f x
      ∂(hypercubeMeasure (pComp 0))) = 3 / 16 := by
    rw [neg_inner_glauber_eq_edge_sum (witnessCompPMF_nonneg 0) f, univ_fin_one_bool,
      Finset.sum_pair false_ne_true_fin_one]
    simp only [Nat.cast_one, mul_one, one_div, Fin.sum_univ_one]
    rw [glauberFlipProb_def, glauberFlipProb_def, hxF, hxT]
    simp only [witnessCompPMF_apply_zero, f]
    norm_num
  have hRHS1 : -(∫ x, f x * markovDiffGenerator (glauberKernel (pComp 1)) f x
      ∂(hypercubeMeasure (pComp 1))) = 3 / 16 := by
    rw [neg_inner_glauber_eq_edge_sum (witnessCompPMF_nonneg 1) f, univ_fin_one_bool,
      Finset.sum_pair false_ne_true_fin_one]
    simp only [Nat.cast_one, mul_one, one_div, Fin.sum_univ_one]
    rw [glauberFlipProb_def, glauberFlipProb_def, hxF, hxT]
    simp only [witnessCompPMF_apply_one, f]
    norm_num
  simp only [Fin.sum_univ_two, w]
  linarith

/-- **Counterexample 4 (`Section 3.3`, `main.tex:938`, `arXiv:2405.19553v1`)**:
for `μ_n = δ_{(2)}` on `EuclideanSpace ℝ (Fin 1)`, `W₂(δ_0, μ_n) = 2`, whereas the un-rooted
second moment `𝔼_{μ_n}[‖X‖²] = 4`, so `W₂(δ_0, μ_n) ≠ 𝔼_{μ_n}[‖X‖²]`. -/
theorem counterexample_wasserstein_second_moment_no_sqrt :
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    let μ_n : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac x0
    (TauCeti.wassersteinEDist 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) μ_n).toReal ≠
      ∫ x, ‖x‖ ^ 2 ∂μ_n := by
  intro x0 μ_n
  have hx0_sq : ‖x0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x0]
    norm_num
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) μ_n :=
    integrable_dirac (by simp [hx0_sq])
  rw [wassersteinEDist_two_dirac_zero_eq_sqrt_second_moment μ_n hint]
  have hint_val : ∫ x, ‖x‖ ^ 2 ∂μ_n = 4 := by
    dsimp only [μ_n]
    rw [integral_dirac, hx0_sq]
  rw [hint_val, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

/-- **Counterexample 5 (`Lemma \ref{l:markov}`, `main.tex:1208`, `arXiv:2405.19553v1`)**:
for any reversible Markov semigroup `S` on `(E, μ)` and any constant
observable `f = fun _ ↦ c`, `-d/dt Var_μ(P_t f) = -2 ⟨P_t f, L P_t f⟩_μ = 0` for all `t ≥ 0`,
so strict decrease (`StrictAntiOn ... (Set.Ici 0)`) does not hold without excluding generator
fixed points (`L P_t f = 0`). -/
theorem counterexample_lemma_markov_not_strictAnti {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (S : ReversibleMarkovSemigroup μ) (c : ℝ) :
    ¬ StrictAntiOn
      (fun t ↦ -2 * ∫ x, markovStepOp (S.P t) (fun _ ↦ c) x *
        S.L (markovStepOp (S.P t) (fun _ ↦ c)) x ∂μ)
      (Set.Ici 0) := by
  intro hstrict
  have hzero : ∀ t : ℝ, 0 ≤ t →
      -2 * ∫ x, markovStepOp (S.P t) (fun _ ↦ c) x *
        S.L (markovStepOp (S.P t) (fun _ ↦ c)) x ∂μ = 0 := fun t ht ↦ by
    have : IsMarkovKernel (S.P t) := S.isMarkovKernel ht
    have hPt : markovStepOp (S.P t) (fun _ ↦ c) = fun _ ↦ c := by
      ext x
      rw [markovStepOp_apply, integral_const, probReal_univ, one_smul]
    simp [hPt, S.L_const]
  have hlt := hstrict (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from zero_le_one) zero_lt_one
  dsimp only at hlt
  rw [hzero 0 le_rfl, hzero 1 zero_le_one] at hlt
  exact lt_irrefl 0 hlt

/-- **Counterexample 6 (`main.tex:1562`, `arXiv:2405.19553v1`)**:
for a `2`-mode mixture `π = (1/9) ν_0 + (8/9) ν_1` (`w* = 1/9`) on `Fin 2 → Bool` where `ν_0` is
uniform on `{x | x 0 = false}` and `ν_1` is uniform on `{x | x 0 = true}`, driven by
Poisson-continuized uniform bit-`1` resampling (`L = L_0 = L_1`, exact generator equality in
`Assumption \ref{a}(3)`, and component LSI constant `C* = 4` on each `2`-point mode), at `p = 4`
and `t = 2 log 3 ≥ (C* / 2) log 3`, the mode-`0` indicator `h(x) = if x 0 then 0 else 1`
satisfies `‖P_t h‖_{L^4(π)} = 3^{-1/2}`, whereas `(1 / w*)^{1/(2p)} ‖h‖_{L^2(π)} = 3^{-3/4} <
3^{-1/2}` (showing that `(w*)^{-1/(2p)}` in `main.tex:1562` does not hold in general, matching the
sharp `(1 / w*)^{1/p} = 3^{1/2}` exponent of `mixture_hypercontractivity_half_step`). -/
theorem counterexample_hyper_half_step_exponent :
    ∃ (w : Fin 2 → ℝ) (ν : Fin 2 → Measure (Fin 2 → Bool))
      (_ : ∀ i, IsProbabilityMeasure (ν i))
      (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
      (Scomp : (i : Fin 2) → ReversibleMarkovSemigroup (ν i))
      (Cstar t : ℝ) (h : (Fin 2 → Bool) → ℝ),
      (∀ i, 1 / 9 ≤ w i) ∧ (∑ i : Fin 2, w i = 1) ∧ 0 < Cstar ∧
      (Cstar / 2) * Real.log ((4 - 1) / (4 / 2 - 1)) ≤ t ∧
      (∀ {g : (Fin 2 → Bool) → ℝ}, IsBoundedMeasurable g →
        ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
          ∑ i : Fin 2, w i * ∫ x, g x * (Scomp i).L g x ∂(ν i)) ∧
      (∀ (i : Fin 2) {g : (Fin 2 → Bool) → ℝ}, IsBoundedMeasurable g → (∀ x, 0 ≤ g x) →
        (ν i).entropy (fun x ↦ g x ^ 2) ≤
          2 * Cstar * (-∫ x, g x * (Scomp i).L g x ∂(ν i))) ∧
      IsBoundedMeasurable h ∧ (∀ x, 0 ≤ h x) ∧
      (1 / (1 / 9 : ℝ)) ^ (1 / (2 * (4 : ℝ))) * lpNorm (4 / 2) (mixtureMeasure w ν) h <
        lpNorm 4 (mixtureMeasure w ν) (markovStepOp (S.P t) h) := by
  let x00 : Fin 2 → Bool := ![false, false]
  let x01 : Fin 2 → Bool := ![false, true]
  let x10 : Fin 2 → Bool := ![true, false]
  let x11 : Fin 2 → Bool := ![true, true]
  let p0 : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 then 0 else 1 / 2
  let p1 : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 then 1 / 2 else 0
  let pComp : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ↦ match i with | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1
  let w : Fin 2 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => 1 / 9 | ⟨1, _⟩ => 8 / 9
  have huniv2 : (Finset.univ : Finset (Fin 2 → Bool)) = {x00, x01, x10, x11} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Bool.dichotomy (x 0) with h0 | h0 <;> rcases Bool.dichotomy (x 1) with h1 | h1
    · left; ext j; fin_cases j <;> simp [x00, h0, h1]
    · right; left; ext j; fin_cases j <;> simp [x01, h0, h1]
    · right; right; left; ext j; fin_cases j <;> simp [x10, h0, h1]
    · right; right; right; ext j; fin_cases j <;> simp [x11, h0, h1]
  have hsum4 : ∀ G : (Fin 2 → Bool) → ℝ,
      ∑ x : Fin 2 → Bool, G x = G x00 + G x01 + G x10 + G x11 := fun G ↦ by
    rw [huniv2]
    have hne1 : x00 ∉ ({x01, x10, x11} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ by simpa [x00, x01] using congrFun h 1,
        fun h ↦ by simpa [x00, x10] using congrFun h 0,
        fun h ↦ by simpa [x00, x11] using congrFun h 0⟩
    have hne2 : x01 ∉ ({x10, x11} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by simpa [x01, x10] using congrFun h 0,
        fun h ↦ by simpa [x01, x11] using congrFun h 0⟩
    have hne3 : x10 ≠ x11 := fun h ↦ by simpa [x10, x11] using congrFun h 1
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3]
    ring
  have hpComp_nn : ∀ i x, 0 ≤ pComp i x := fun i x ↦ by
    fin_cases i <;> rcases Bool.dichotomy (x 0) with h | h <;>
      (dsimp only [pComp, p0, p1]; rw [h]; norm_num)
  have hpComp_sum : ∀ i, ∑ x, pComp i x = 1 := fun i ↦ by
    rw [hsum4]
    fin_cases i <;> (simp [pComp, p0, p1, x00, x01, x10, x11]; norm_num)
  let ν : Fin 2 → Measure (Fin 2 → Bool) := fun i ↦ hypercubeMeasure (pComp i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i ↦ isProbabilityMeasure_hypercubeMeasure (hpComp_nn i) (hpComp_sum i)
  have hw_ge : ∀ i, 1 / 9 ≤ w i := fun i ↦ by fin_cases i <;> (dsimp only [w]; norm_num)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by linarith [hw_ge i]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by simp only [Fin.sum_univ_two, w]; norm_num
  have hπ_prob : IsProbabilityMeasure (mixtureMeasure w ν) :=
    isProbabilityMeasure_mixtureMeasure hw_nn hw_sum ν
  let κ : Kernel (Fin 2 → Bool) (Fin 2 → Bool) :=
    Kernel.ofFunOfCountable fun x ↦
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (flipCoord x 1)
  have hκ_mk : IsMarkovKernel κ := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    change (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (flipCoord x 1)) Set.univ = 1
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  have hκ_step : ∀ (g : (Fin 2 → Bool) → ℝ) (x : Fin 2 → Bool),
      markovStepOp κ g x = (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g (flipCoord x 1) := fun g x ↦ by
    rw [markovStepOp_apply]
    change ∫ y, g y ∂(ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (flipCoord x 1)) = _
    rw [integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul,
      integral_dirac, integral_dirac]
  have hκ_rev_pmf : ∀ (q : (Fin 2 → Bool) → ℝ), (∀ x, 0 ≤ q x) →
      (∀ x, q (flipCoord x 1) = q x) → κ.IsReversible (hypercubeMeasure q) := by
    intro q hq_nn hq_inv A B _ _
    classical
    have heval : ∀ (S0 T0 : Set (Fin 2 → Bool)),
        ∫⁻ x in S0, κ x T0 ∂(hypercubeMeasure q) =
          ∑ x : Fin 2 → Bool, if x ∈ S0 then ENNReal.ofReal (q x) * κ x T0 else 0 := by
      intro S0 T0
      rw [← lintegral_indicator (MeasurableSet.of_discrete (s := S0)), hypercubeMeasure_def,
        lintegral_finsetSum_measure]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      by_cases hx : x ∈ S0 <;> simp [hx]
    rw [heval A B, heval B A]
    have hexp : ∀ (S0 T0 : Set (Fin 2 → Bool)) (x : Fin 2 → Bool),
        (if x ∈ S0 then ENNReal.ofReal (q x) * κ x T0 else 0) =
          (if x ∈ S0 ∧ x ∈ T0 then ENNReal.ofReal (q x / 2) else 0) +
            (if x ∈ S0 ∧ flipCoord x 1 ∈ T0 then ENNReal.ofReal (q x / 2) else 0) := by
      intro S0 T0 x
      by_cases hxS : x ∈ S0
      · simp only [hxS, true_and, ↓reduceIte]
        change ENNReal.ofReal (q x) *
          ((ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac x +
            ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (flipCoord x 1)) T0) = _
        simp only [add_apply, smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
          ← ENNReal.ofReal_mul (hq_nn x), show ∀ r : ℝ, r * (1 / 2) = r / 2 from fun _ ↦ by ring]
        congr 1
        · by_cases hxT : x ∈ T0 <;> simp [Measure.dirac_apply, hxT]
        · by_cases hfxT : flipCoord x 1 ∈ T0 <;> simp [Measure.dirac_apply, hfxT]
      · simp [hxS]
    simp_rw [hexp, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]
    · refine Finset.sum_bij (fun x _ ↦ flipCoord x 1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro x _ y _ hxy
        simpa [flipCoord_flipCoord] using congrArg (fun z ↦ flipCoord z 1) hxy
      · intro y _; exact ⟨flipCoord y 1, Finset.mem_univ _, flipCoord_flipCoord y 1⟩
      · intro x _
        rw [flipCoord_flipCoord, hq_inv x]
        by_cases h1 : x ∈ A <;> by_cases h2 : flipCoord x 1 ∈ B <;> simp [h1, h2]
  have hpComp_inv : ∀ i x, pComp i (flipCoord x 1) = pComp i x := fun i x ↦ by
    have hb0 : flipCoord x 1 0 = x 0 := flipCoord_apply_ne x (by decide)
    fin_cases i <;> simp [pComp, p0, p1, hb0]
  let pMix : (Fin 2 → Bool) → ℝ := fun x ↦ ∑ i : Fin 2, w i * pComp i x
  have hpMix_nn : ∀ x, 0 ≤ pMix x := fun x ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (hpComp_nn i x)
  have hpMix_inv : ∀ x, pMix (flipCoord x 1) = pMix x := fun x ↦ by
    dsimp only [pMix]; simp_rw [hpComp_inv]
  have hmix_eq : mixtureMeasure w ν = hypercubeMeasure pMix :=
    mixtureMeasure_hypercubeMeasure hw_nn hpComp_nn
  have hrev_comp : ∀ i, κ.IsReversible (ν i) :=
    fun i ↦ hκ_rev_pmf (pComp i) (hpComp_nn i) (hpComp_inv i)
  have hrev_mix : κ.IsReversible (mixtureMeasure w ν) := by
    rw [hmix_eq]; exact hκ_rev_pmf pMix hpMix_nn hpMix_inv
  let S : ReversibleMarkovSemigroup (mixtureMeasure w ν) :=
    reversibleMarkovSemigroup_poisson hrev_mix
  let Scomp : (i : Fin 2) → ReversibleMarkovSemigroup (ν i) :=
    fun i ↦ reversibleMarkovSemigroup_poisson (hrev_comp i)
  have hdecomp : ∀ {g : (Fin 2 → Bool) → ℝ}, IsBoundedMeasurable g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ i : Fin 2, w i * ∫ x, g x * (Scomp i).L g x ∂(ν i) := by
    intro g hg
    have hL : S.L = markovDiffGenerator κ := reversibleMarkovSemigroup_poisson_L hrev_mix
    have hLi : ∀ i, (Scomp i).L = markovDiffGenerator κ :=
      fun i ↦ reversibleMarkovSemigroup_poisson_L (hrev_comp i)
    simp_rw [hL, hLi]
    exact (integral_mixtureMeasure hw_nn ν
      (hg.mul (isBoundedMeasurable_of_finite (markovDiffGenerator κ g)))).le
  have hlsi : ∀ (i : Fin 2) {g : (Fin 2 → Bool) → ℝ}, IsBoundedMeasurable g → (∀ x, 0 ≤ g x) →
      (ν i).entropy (fun x ↦ g x ^ 2) ≤
        2 * (4 : ℝ) * (-∫ x, g x * (Scomp i).L g x ∂(ν i)) := by
    intro i g _ _
    have hLi : (Scomp i).L = markovDiffGenerator κ :=
      reversibleMarkovSemigroup_poisson_L (hrev_comp i)
    rw [hLi]
    let u : (Fin 1 → Bool) → ℝ := fun _ ↦ 1 / 2
    have hu_pos : ∀ y, 0 < u y := fun _ ↦ by norm_num [u]
    have hu_sum : ∑ y, u y = 1 := by
      rw [univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]; norm_num [u]
    let emb : (Fin 1 → Bool) → (Fin 2 → Bool) :=
      fun y ↦ if i.1 = 0 then ![false, y 0] else ![true, y 0]
    let g1 : (Fin 1 → Bool) → ℝ := fun y ↦ g (emb y)
    have hlsi1 := entropy_sq_le_glauber_fin_one hu_pos hu_sum (p_min := 1 / 2) (by norm_num)
      (fun _ ↦ le_rfl) g1
    have hent_eq : (ν i).entropy (fun x ↦ g x ^ 2) =
        (hypercubeMeasure u).entropy (fun y ↦ g1 y ^ 2) := by
      rw [Measure.entropy_def, Measure.entropy_def]
      have hint_eq : ∀ H : (Fin 2 → Bool) → ℝ,
          ∫ x, H x ∂(ν i) = ∫ y, H (emb y) ∂(hypercubeMeasure u) := fun H ↦ by
        dsimp only [ν]
        rw [integral_hypercubeMeasure (hpComp_nn i),
          integral_hypercubeMeasure (fun y ↦ (hu_pos y).le),
          hsum4, univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]
        fin_cases i
        · simp only [pComp, p0, u, emb, x00, x01, x10, x11, Matrix.cons_val_zero,
            Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
        · simp only [pComp, p1, u, emb, x00, x01, x10, x11, Matrix.cons_val_zero,
            Bool.false_eq_true, ↓reduceIte, one_ne_zero, zero_mul, zero_add]
      rw [hint_eq (fun x ↦ g x ^ 2 * Real.log (g x ^ 2)), hint_eq (fun x ↦ g x ^ 2)]
    have hfx00 : flipCoord x00 1 = x01 := by
      ext j; fin_cases j
      · simpa [x00, x01] using flipCoord_apply_ne x00 (by decide : (0 : Fin 2) ≠ 1)
      · simpa [x00, x01] using flipCoord_apply_same x00 1
    have hfx01 : flipCoord x01 1 = x00 := by
      ext j; fin_cases j
      · simpa [x00, x01] using flipCoord_apply_ne x01 (by decide : (0 : Fin 2) ≠ 1)
      · simpa [x00, x01] using flipCoord_apply_same x01 1
    have hfx10 : flipCoord x10 1 = x11 := by
      ext j; fin_cases j
      · simpa [x10, x11] using flipCoord_apply_ne x10 (by decide : (0 : Fin 2) ≠ 1)
      · simpa [x10, x11] using flipCoord_apply_same x10 1
    have hfx11 : flipCoord x11 1 = x10 := by
      ext j; fin_cases j
      · simpa [x10, x11] using flipCoord_apply_ne x11 (by decide : (0 : Fin 2) ≠ 1)
      · simpa [x10, x11] using flipCoord_apply_same x11 1
    have hfyF : flipCoord (fun _ : Fin 1 ↦ false) 0 = fun _ ↦ true := by
      ext j; fin_cases j; simpa using flipCoord_apply_same (fun _ : Fin 1 ↦ false) 0
    have hfyT : flipCoord (fun _ : Fin 1 ↦ true) 0 = fun _ ↦ false := by
      ext j; fin_cases j; simpa using flipCoord_apply_same (fun _ : Fin 1 ↦ true) 0
    have hdir_eq : -∫ x, g x * markovDiffGenerator κ g x ∂(ν i) =
        -∫ y, g1 y * markovDiffGenerator (glauberKernel u) g1 y ∂(hypercubeMeasure u) := by
      dsimp only [ν]
      rw [integral_hypercubeMeasure (hpComp_nn i),
        neg_inner_glauber_eq_edge_sum (fun y ↦ (hu_pos y).le),
        hsum4, univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]
      simp only [markovDiffGenerator_apply, hκ_step, hfx00, hfx01, hfx10, hfx11,
        Nat.cast_one, mul_one, one_div, Fin.sum_univ_one, glauberFlipProb_def, hfyF, hfyT]
      fin_cases i <;>
        (simp [pComp, p0, p1, u, g1, emb, x00, x01, x10, x11]; ring)
    have hdir_nn : 0 ≤ -∫ y, g1 y * markovDiffGenerator (glauberKernel u) g1 y
        ∂(hypercubeMeasure u) := by
      rw [neg_inner_glauber_eq_edge_sum (fun y ↦ (hu_pos y).le)]
      refine mul_nonneg (by positivity)
        (Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (sq_nonneg _)
            (mul_nonneg (hu_pos y).le (glauberFlipProb_nonneg (fun z ↦ (hu_pos z).le) y j)))
    rw [hent_eq, hdir_eq]
    linarith
  let h : (Fin 2 → Bool) → ℝ := fun x ↦ if x 0 then 0 else 1
  have hh_bm : IsBoundedMeasurable h := isBoundedMeasurable_of_finite h
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ by
    rcases Bool.dichotomy (x 0) with hb | hb <;> simp [h, hb]
  let t : ℝ := 2 * Real.log 3
  have ht_ge : ((4 : ℝ) / 2) * Real.log ((4 - 1) / (4 / 2 - 1)) ≤ t := by
    dsimp only [t]; norm_num
  have ht_nn : 0 ≤ t := mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))
  have hκ_h : markovStepOp κ h = h := by
    ext x
    rw [hκ_step]
    have hb : flipCoord x 1 0 = x 0 := flipCoord_apply_ne x (by decide)
    simp only [h, hb]
    ring
  have hpow_h : ∀ n : ℕ, ∀ x, ∫ y, h y ∂((κ ^ n) x) = h x := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, integral_dirac]
    | succ n ih =>
      intro x
      have hcomp : markovStepOp (κ ^ (n + 1)) h x =
          markovStepOp κ (markovStepOp (κ ^ n) h) x := by
        rw [Kernel.pow_add, pow_one, markovStepOp_comp (κ ^ n) κ hh_bm x]
      have hih_fn : markovStepOp (κ ^ n) h = h := funext fun y ↦ ih y
      rw [← markovStepOp_apply, hcomp, hih_fn, hκ_h]
  have hPt_h : markovStepOp (S.P t) h = h := by
    ext x
    have hSP : S.P = poissonSemigroupKernel κ := reversibleMarkovSemigroup_poisson_P hrev_mix
    rw [hSP, markovStepOp_poissonSemigroupKernel κ ht_nn hh_bm x, poissonSemigroup_apply]
    simp_rw [hpow_h, tsum_mul_right]
    have hsum : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t
    rw [hsum.tsum_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hint_h_pow : ∀ r : ℝ, 0 < r → ∫ x, |h x| ^ r ∂(mixtureMeasure w ν) = 1 / 9 := by
    intro r hr
    rw [hmix_eq, integral_hypercubeMeasure hpMix_nn, hsum4]
    dsimp only [pMix, w, pComp, p0, p1, h]
    simp only [Fin.sum_univ_two, x00, x01, x10, x11, Matrix.cons_val_zero,
      Bool.false_eq_true, ↓reduceIte, abs_one, Real.one_rpow, abs_zero, Real.zero_rpow hr.ne']
    norm_num
  have hnorm2 : lpNorm (4 / 2) (mixtureMeasure w ν) h = 1 / 3 := by
    have h2 : (4 / 2 : ℝ) = 2 := by norm_num
    rw [h2, lpNorm_eq_integral_rpow zero_lt_two _ hh_bm, hint_h_pow 2 zero_lt_two]
    have hsq : (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hnorm4 : lpNorm 4 (mixtureMeasure w ν) h = (3 : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_rpow (by norm_num) _ hh_bm, hint_h_pow 4 (by norm_num)]
    have h9 : (1 / 9 : ℝ) = (3 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h9, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨w, ν, hν_prob, S, Scomp, 4, t, h, hw_ge, hw_sum, by norm_num, ht_ge,
    hdecomp, hlsi, hh_bm, hh_nn, ?_⟩
  rw [hPt_h, hnorm2, hnorm4]
  have hlhs : (1 / (1 / 9 : ℝ)) ^ (1 / (2 * (4 : ℝ))) * (1 / 3 : ℝ) =
      (3 : ℝ) ^ (-3 / 4 : ℝ) := by
    have h9 : (1 / (1 / 9 : ℝ)) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
    have h3 : (1 / 3 : ℝ) = (3 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [h9, h3, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  rw [hlhs]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

end SourceCounterexamples

end Papers.arxiv_2405_19553
