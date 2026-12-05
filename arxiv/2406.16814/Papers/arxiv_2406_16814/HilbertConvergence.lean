module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinian Jin and Yanjun Liu,
"Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems",
arXiv:2406.16814 (v1), https://arxiv.org/abs/2406.16814. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_16814.Basic

/-!
# Convergence Analysis of the Stochastic Heavy-Ball Method on Hilbert Spaces

Stability estimates, convergence rates under a benchmark source condition, and strong mean-square
convergence without source conditions under *a priori* stopping rules for the stochastic heavy-ball
method applied to linear ill-posed systems $A_i x = y_i$ ($i = 1, \dots, p$) on real Hilbert
spaces, proved under standard Lean axioms.

## Main declarations

- **Stability estimates**:
  `Papers.arxiv_2406_16814.shbAuxZ_sub_bound`,
  `Papers.arxiv_2406_16814.shbIter_sub_bound`,
  `Papers.arxiv_2406_16814.shbIter_sub_bound_of_lt_inv`.
- **Source condition, dual energy, and convergence rates**:
  `Papers.arxiv_2406_16814.HasSourceCondition`,
  `Papers.arxiv_2406_16814.shbDualEnergy`,
  `Papers.arxiv_2406_16814.shbDualEnergy_step_bound`,
  `Papers.arxiv_2406_16814.shbAuxZ_dist_step_bound`,
  `Papers.arxiv_2406_16814.exact_shbIter_rate`,
  `Papers.arxiv_2406_16814.noisy_shbIter_rate`,
  `Papers.arxiv_2406_16814.noisy_shbIter_apriori_rate`.
- **Convergence without source conditions**:
  `Papers.arxiv_2406_16814.perturbed_shbIter_rate`,
  `Papers.arxiv_2406_16814.exact_shbIter_init_stability`,
  `Papers.arxiv_2406_16814.tendsto_exact_shbIter_mse`,
  `Papers.arxiv_2406_16814.tendsto_noisy_shbIter_mse`.

## Source correspondence

Formalizes Section 2 (`\label{sect2}`, lines 353–886) of Qinian Jin and Yanjun Liu,
"Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems",
`arXiv:2406.16814v1` (`main-2024.tex`):
- Subsection 2.1 (`\label{IMA.lem1.1}`, eqs. `\label{SHB14}`): auxiliary
  moving-average stability `shbAuxZ_sub_bound` and iterate stability `shbIter_sub_bound`,
  `shbIter_sub_bound_of_lt_inv`.
- Subsection 2.2: benchmark source condition `HasSourceCondition`, dual Lyapunov energy
  `shbDualEnergy`, one-step bounds `shbDualEnergy_step_bound` and `shbAuxZ_dist_step_bound`,
  exact-data rate `exact_shbIter_rate`, and noisy-data *a priori* rate `noisy_shbIter_rate`,
  `noisy_shbIter_apriori_rate`.
- Subsection 2.3: perturbed-initialization rate `perturbed_shbIter_rate`, initial-guess
  contraction `exact_shbIter_init_stability`, exact-data convergence `tendsto_exact_shbIter_mse`,
  and noisy-data regularization convergence `tendsto_noisy_shbIter_mse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16814

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Hilbert-Space Norm, Adjoint, and Integral Helpers -/

section Helpers

private theorem two_inner_sub_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u‖ ^ 2 - ‖v‖ ^ 2 ≤ 2 * ⟪u - v, u⟫_ℝ := by
  have h1 := norm_sub_sq_real u v
  have h2 : ⟪u - v, u⟫_ℝ = ‖u‖ ^ 2 - ⟪u, v⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm v u]
  nlinarith [sq_nonneg ‖u - v‖]

private theorem norm_add_sq_le_two_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_sq_real u v
  have h2 := norm_sub_sq_real u v
  nlinarith [sq_nonneg ‖u - v‖]

private theorem norm_sub_sq_le_two_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u w v : H) : ‖u - v‖ ^ 2 ≤ 2 * ‖u - w‖ ^ 2 + 2 * ‖w - v‖ ^ 2 := by
  have h : u - v = (u - w) + (w - v) := by abel
  rw [h]
  exact norm_add_sq_le_two_mul (u - w) (w - v)

private theorem norm_moving_avg_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (n : ℕ) (u v : H) :
    ‖(((n : ℝ) + 1) / ((n : ℝ) + 2)) • u + (1 / ((n : ℝ) + 2)) • v‖ ^ 2 ≤
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) * ‖u‖ ^ 2 + (1 / ((n : ℝ) + 2)) * ‖v‖ ^ 2 := by
  set a : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
  set b : ℝ := 1 / ((n : ℝ) + 2)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
  have hinner : 2 * ⟪u, v⟫_ℝ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have h := norm_sub_sq_real u v
    nlinarith [sq_nonneg ‖u - v‖]
  have hmul_ab : 0 ≤ a * b := mul_nonneg ha hb
  have h1 : 2 * (a * (b * ⟪u, v⟫_ℝ)) ≤ a * b * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by nlinarith
  have h2 : a ^ 2 * ‖u‖ ^ 2 + a * b * ‖u‖ ^ 2 = a * (a + b) * ‖u‖ ^ 2 := by ring
  have h3 : b ^ 2 * ‖v‖ ^ 2 + a * b * ‖v‖ ^ 2 = b * (a + b) * ‖v‖ ^ 2 := by ring
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  simp only [RCLike.conj_to_real]
  rw [hab, mul_one] at h2 h3
  linarith

private theorem norm_clm_adjoint_apply_sq_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℝ] H₂) (v : H₂) : ‖T.adjoint v‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v‖ ^ 2 := by
  have hle : ‖T.adjoint v‖ ≤ ‖T‖ * ‖v‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (T.adjoint v)) with h0 | hpos
    · rw [← h0]; positivity
    · have hsq : ‖T.adjoint v‖ * ‖T.adjoint v‖ ≤ (‖T‖ * ‖v‖) * ‖T.adjoint v‖ := calc
        ‖T.adjoint v‖ * ‖T.adjoint v‖ = ⟪T.adjoint v, T.adjoint v⟫_ℝ := by
          rw [real_inner_self_eq_norm_mul_norm]
        _ = ⟪T (T.adjoint v), v⟫_ℝ := ContinuousLinearMap.adjoint_inner_right T _ _
        _ ≤ ‖T (T.adjoint v)‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖T.adjoint v‖) * ‖v‖ := by gcongr; exact T.le_opNorm _
        _ = (‖T‖ * ‖v‖) * ‖T.adjoint v‖ := by ring
      exact le_of_mul_le_mul_right hsq hpos
  calc
    ‖T.adjoint v‖ ^ 2 ≤ (‖T‖ * ‖v‖) ^ 2 := by gcongr
    _ = ‖T‖ ^ 2 * ‖v‖ ^ 2 := by ring

private theorem integrable_finset_sum_univ {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Fin p → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i : Fin p, f i ω) μ := by
  have h : ∀ s : Finset (Fin p), Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfn : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; rw [Finset.sum_insert ha]
      rw [hfn]; exact (hf a).add ih
  exact h Finset.univ

private theorem integral_norm_sub_sq_le_two_mul {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u w v : Ω → H}
    (huw : Integrable (fun ω ↦ ‖u ω - w ω‖ ^ 2) μ)
    (hwv : Integrable (fun ω ↦ ‖w ω - v ω‖ ^ 2) μ)
    (huv : Integrable (fun ω ↦ ‖u ω - v ω‖ ^ 2) μ) :
    ∫ ω, ‖u ω - v ω‖ ^ 2 ∂μ ≤
      2 * (∫ ω, ‖u ω - w ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖w ω - v ω‖ ^ 2 ∂μ) := by
  calc
    ∫ ω, ‖u ω - v ω‖ ^ 2 ∂μ
      ≤ ∫ ω, (2 * ‖u ω - w ω‖ ^ 2 + 2 * ‖w ω - v ω‖ ^ 2) ∂μ :=
        integral_mono huv ((huw.const_mul 2).add (hwv.const_mul 2))
          (fun ω ↦ norm_sub_sq_le_two_mul (u ω) (w ω) (v ω))
    _ = 2 * (∫ ω, ‖u ω - w ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖w ω - v ω‖ ^ 2 ∂μ) := by
        rw [integral_add (huw.const_mul 2) (hwv.const_mul 2),
          integral_const_mul, integral_const_mul]

private theorem integral_moving_avg_norm_sq_le {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (n : ℕ) {x1 x0 z1 : Ω → H}
    (havg : ∀ ω, x1 ω = (((n : ℝ) + 1) / ((n : ℝ) + 2)) • x0 ω + (1 / ((n : ℝ) + 2)) • z1 ω)
    (hx1 : Integrable (fun ω ↦ ‖x1 ω‖ ^ 2) μ)
    (hx0 : Integrable (fun ω ↦ ‖x0 ω‖ ^ 2) μ)
    (hz1 : Integrable (fun ω ↦ ‖z1 ω‖ ^ 2) μ) :
    ∫ ω, ‖x1 ω‖ ^ 2 ∂μ ≤
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (∫ ω, ‖x0 ω‖ ^ 2 ∂μ) +
        (1 / ((n : ℝ) + 2)) * (∫ ω, ‖z1 ω‖ ^ 2 ∂μ) := by
  calc
    ∫ ω, ‖x1 ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ((((n : ℝ) + 1) / ((n : ℝ) + 2)) * ‖x0 ω‖ ^ 2 +
          (1 / ((n : ℝ) + 2)) * ‖z1 ω‖ ^ 2) ∂μ :=
        integral_mono hx1 ((hx0.const_mul _).add (hz1.const_mul _)) fun ω ↦ by
          rw [havg ω]; exact norm_moving_avg_sq_le n (x0 ω) (z1 ω)
    _ = (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (∫ ω, ‖x0 ω‖ ^ 2 ∂μ) +
          (1 / ((n : ℝ) + 2)) * (∫ ω, ‖z1 ω‖ ^ 2 ∂μ) := by
        rw [integral_add (hx0.const_mul _) (hz1.const_mul _),
          integral_const_mul, integral_const_mul]

private theorem integrable_shbIter_diff_sq {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : ∀ i : Fin p, X →L[ℝ] Y i) (y₁ y₂ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (x₁ x₂ : X)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    Integrable (fun ω ↦
      ‖shbIter A y₁ η x₁ idx n ω - shbIter A y₂ η x₂ idx n ω‖ ^ 2) μ := by
  have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx n
    (fun σ ↦ ‖shbIterFromPrefix A y₁ η x₁ n σ - shbIterFromPrefix A y₂ η x₂ n σ‖ ^ 2)
  simpa only [shbIter_eq_comp_shbPrefix] using h

private theorem integrable_shbAuxZ_diff_sq {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : ∀ i : Fin p, X →L[ℝ] Y i) (y₁ y₂ : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (x₁ x₂ : X)
    {idx : ℕ → Ω → Fin p} (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    Integrable (fun ω ↦
      ‖shbAuxZ A y₁ η x₁ idx n ω - shbAuxZ A y₂ η x₂ idx n ω‖ ^ 2) μ := by
  have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx n
    (fun σ ↦ ‖shbAuxZFromPrefix A y₁ η x₁ n σ - shbAuxZFromPrefix A y₂ η x₂ n σ‖ ^ 2)
  simpa only [shbAuxZ_eq_comp_shbPrefix] using h

end Helpers

/-! ### Subsection 2.1: Stability Estimates -/

section Stability
variable {p : ℕ} [NeZero p] {Ω X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
  (A : ∀ i : Fin p, X →L[ℝ] Y i) (y yδ : ∀ i : Fin p, Y i) (η δ : Fin p → ℝ) (x₀ : X)
  (idx : ℕ → Ω → Fin p)

omit [NeZero p] in
private theorem shbAuxZ_sub_pointwise_step
    (hη_pos : ∀ i, 0 < η i) (hnoise : ∀ i, ‖yδ i - y i‖ ≤ δ i) (n : ℕ) (ω : Ω) :
    let i := idx n ω
    let dz := fun k ↦ shbAuxZ A yδ η x₀ idx k ω - shbAuxZ A y η x₀ idx k ω
    let dx := fun k ↦ shbIter A yδ η x₀ idx k ω - shbIter A y η x₀ idx k ω
    let res := fun k j ↦ A j (dx k) - (yδ j - y j)
    ‖dz (n + 1)‖ ^ 2 ≤
      ‖dz n‖ ^ 2 -
        ((n : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖res n i‖ ^ 2 +
        (n : ℝ) * η i * ‖res (n - 1) i‖ ^ 2 +
        2 * η i * δ i * ‖res n i‖ := by
  intro i dz dx res
  have hηi : 0 < η i := hη_pos i
  have hdz_succ : dz (n + 1) = dz n - η i • (A i).adjoint (res n i) := by
    simp only [dz, dx, res, i, shbAuxZ_succ, map_sub]
    module
  have hdz_sub_dx : dz n - dx n = (n : ℝ) • (dx n - dx (n - 1)) := by
    have h1 := shbAuxZ_sub_shbIter A yδ η x₀ idx n ω
    have h2 := shbAuxZ_sub_shbIter A y η x₀ idx n ω
    calc
      dz n - dx n =
          (shbAuxZ A yδ η x₀ idx n ω - shbIter A yδ η x₀ idx n ω) -
            (shbAuxZ A y η x₀ idx n ω - shbIter A y η x₀ idx n ω) := by
        dsimp only [dz, dx]; abel_nf
      _ = (n : ℝ) • (shbIter A yδ η x₀ idx n ω - shbIter A yδ η x₀ idx (n - 1) ω) -
            (n : ℝ) • (shbIter A y η x₀ idx n ω - shbIter A y η x₀ idx (n - 1) ω) := by
        rw [h1, h2]
      _ = (n : ℝ) • (dx n - dx (n - 1)) := by
        dsimp only [dx]; rw [← smul_sub]; congr 1; abel_nf
  have hadj_norm := norm_clm_adjoint_apply_sq_le (A i) (res n i)
  have hAi_dz : A i (dz n) = res n i + (yδ i - y i) + (n : ℝ) • (res n i - res (n - 1) i) := by
    have hdz_eq : dz n = dx n + (n : ℝ) • (dx n - dx (n - 1)) := sub_eq_iff_eq_add'.mp hdz_sub_dx
    have hres_diff : res n i - res (n - 1) i = A i (dx n - dx (n - 1)) := by
      simp only [res, dx, map_sub]; module
    calc
      A i (dz n) = A i (dx n) + (n : ℝ) • A i (dx n - dx (n - 1)) := by
        rw [hdz_eq, map_add, map_smul]
      _ = res n i + (yδ i - y i) + (n : ℝ) • (res n i - res (n - 1) i) := by
        rw [← hres_diff]; dsimp only [res]; abel_nf
  have hinner_id : ⟪dz n, (A i).adjoint (res n i)⟫_ℝ =
      ‖res n i‖ ^ 2 + ⟪yδ i - y i, res n i⟫_ℝ +
        (n : ℝ) * ⟪res n i - res (n - 1) i, res n i⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, hAi_dz, inner_add_left, inner_add_left,
      inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
  have hcs : -⟪yδ i - y i, res n i⟫_ℝ ≤ δ i * ‖res n i‖ := by
    calc
      -⟪yδ i - y i, res n i⟫_ℝ ≤ ‖yδ i - y i‖ * ‖res n i‖ :=
        neg_le.mp (neg_le_of_abs_le (abs_real_inner_le_norm (yδ i - y i) (res n i)))
      _ ≤ δ i * ‖res n i‖ := by gcongr; exact hnoise i
  have hpolar : ‖res n i‖ ^ 2 - ‖res (n - 1) i‖ ^ 2 ≤
      2 * ⟪res n i - res (n - 1) i, res n i⟫_ℝ :=
    two_inner_sub_ge (res n i) (res (n - 1) i)
  have hexp : ‖dz (n + 1)‖ ^ 2 =
      ‖dz n‖ ^ 2 - 2 * η i * ⟪dz n, (A i).adjoint (res n i)⟫_ℝ +
        η i ^ 2 * ‖(A i).adjoint (res n i)‖ ^ 2 := by
    rw [hdz_succ, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hexp, hinner_id]
  have hmul_adj : η i ^ 2 * ‖(A i).adjoint (res n i)‖ ^ 2 ≤ η i ^ 2 * (‖A i‖ ^ 2 * ‖res n i‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hadj_norm (sq_nonneg _)
  have hmul_cs : 2 * η i * (-⟪yδ i - y i, res n i⟫_ℝ) ≤ 2 * η i * (δ i * ‖res n i‖) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hmul_polar : (n : ℝ) * η i * (‖res n i‖ ^ 2 - ‖res (n - 1) i‖ ^ 2) ≤
      (n : ℝ) * η i * (2 * ⟪res n i - res (n - 1) i, res n i⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hpolar (by positivity)
  linarith

omit [NeZero p] in
private theorem integrable_shbAuxZ_sub_energy [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hidx : ∀ k, Measurable (idx k)) (n : ℕ) :
    Integrable (fun ω ↦
      ‖shbAuxZ A yδ η x₀ idx n ω - shbAuxZ A y η x₀ idx n ω‖ ^ 2 +
        ((n : ℝ) / (p : ℝ)) *
          ∑ i : Fin p, η i *
            ‖A i (shbIter A yδ η x₀ idx (n - 1) ω - shbIter A y η x₀ idx (n - 1) ω) -
              (yδ i - y i)‖ ^ 2) μ := by
  let F : (Fin n → Fin p) → ℝ := fun σ ↦
    let σ' := shbPrefixTrunc (Nat.sub_le n 1) σ
    ‖shbAuxZFromPrefix A yδ η x₀ n σ - shbAuxZFromPrefix A y η x₀ n σ‖ ^ 2 +
      ((n : ℝ) / (p : ℝ)) *
        ∑ i : Fin p, η i *
          ‖A i (shbIterFromPrefix A yδ η x₀ (n - 1) σ' - shbIterFromPrefix A y η x₀ (n - 1) σ') -
            (yδ i - y i)‖ ^ 2
  have heq : (fun ω ↦
      ‖shbAuxZ A yδ η x₀ idx n ω - shbAuxZ A y η x₀ idx n ω‖ ^ 2 +
        ((n : ℝ) / (p : ℝ)) *
          ∑ i : Fin p, η i *
            ‖A i (shbIter A yδ η x₀ idx (n - 1) ω - shbIter A y η x₀ idx (n - 1) ω) -
              (yδ i - y i)‖ ^ 2) = fun ω ↦ F (shbPrefix idx n ω) := by
    ext ω
    simp only [F, shbAuxZ_eq_comp_shbPrefix, shbIter_eq_comp_shbPrefix, shbPrefixTrunc_shbPrefix]
  rw [heq]
  exact integrable_comp_shbPrefix hidx n F

/-- Stability bound (equation (2.5)) for the moving-average auxiliary sequence `shbAuxZ` under
noisy data $y^\delta$ versus exact data $y$:
$\mathbb{E}[\|z_n^\delta - z_n\|^2] \le \frac{\bar{\eta}}{c_0 p} n \delta^2$. -/
theorem shbAuxZ_sub_bound [MeasurableSpace Ω] {μ : Measure Ω}
    (hidx : IsUniformIIDSeq μ idx) (hη_pos : ∀ i, 0 < η i)
    (hη_lt : ∀ i, η i * ‖A i‖ ^ 2 < 1) (hnoise : ∀ i, ‖yδ i - y i‖ ≤ δ i) (n : ℕ) :
    ∫ ω, ‖shbAuxZ A yδ η x₀ idx n ω - shbAuxZ A y η x₀ idx n ω‖ ^ 2 ∂μ ≤
      (maxStep η / (stepMargin A η * (p : ℝ))) * (n : ℝ) * totalNoise δ ^ 2 := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  have hc0 : 0 < stepMargin A η := stepMargin_pos hη_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let dz : ℕ → Ω → X := fun k ω ↦ shbAuxZ A yδ η x₀ idx k ω - shbAuxZ A y η x₀ idx k ω
  let dx : ℕ → Ω → X := fun k ω ↦ shbIter A yδ η x₀ idx k ω - shbIter A y η x₀ idx k ω
  let res : ℕ → Ω → ∀ i : Fin p, Y i := fun k ω i ↦ A i (dx k ω) - (yδ i - y i)
  let E : ℕ → ℝ := fun k ↦
    ∫ ω, (‖dz k ω‖ ^ 2 +
      ((k : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * ‖res (k - 1) ω i‖ ^ 2) ∂μ
  have hstep : ∀ k : ℕ,
      E (k + 1) ≤ E k + (maxStep η / (stepMargin A η * (p : ℝ))) * totalNoise δ ^ 2 := by
    intro k
    let g : (Fin k → Fin p) → Fin p → ℝ := fun σ i ↦
      let σ' := shbPrefixTrunc (Nat.sub_le k 1) σ
      let dzk := shbAuxZFromPrefix A yδ η x₀ k σ - shbAuxZFromPrefix A y η x₀ k σ
      let dxk := shbIterFromPrefix A yδ η x₀ k σ - shbIterFromPrefix A y η x₀ k σ
      let dxkm1 := shbIterFromPrefix A yδ η x₀ (k - 1) σ' - shbIterFromPrefix A y η x₀ (k - 1) σ'
      let rk := A i dxk - (yδ i - y i)
      let rkm1 := A i dxkm1 - (yδ i - y i)
      ‖dzk‖ ^ 2 - ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖rk‖ ^ 2 +
        (k : ℝ) * η i * ‖rkm1‖ ^ 2 + 2 * η i * δ i * ‖rk‖
    have hpt : ∀ ω, ‖dz (k + 1) ω‖ ^ 2 ≤ g (shbPrefix idx k ω) (idx k ω) := by
      intro ω
      have h := shbAuxZ_sub_pointwise_step A y yδ η δ x₀ idx hη_pos hnoise k ω
      simpa only [g, dz, dx, res, shbAuxZ_eq_comp_shbPrefix, shbIter_eq_comp_shbPrefix,
        shbPrefixTrunc_shbPrefix] using h
    have hint_dz1 := integrable_shbAuxZ_diff_sq (μ := μ) A yδ y η x₀ x₀ hidx.measurable (k + 1)
    have hint_dzk := integrable_shbAuxZ_diff_sq (μ := μ) A yδ y η x₀ x₀ hidx.measurable k
    have hexp_dz1 : ∫ ω, ‖dz (k + 1) ω‖ ^ 2 ∂μ ≤
        (1 / (p : ℝ)) * ∑ i : Fin p, ∫ ω, g (shbPrefix idx k ω) i ∂μ :=
      integral_le_of_le_comp_shbPrefix_idx hidx hint_dz1 g hpt
    have hint_rk : ∀ i : Fin p, Integrable (fun ω ↦ ‖res k ω i‖ ^ 2) μ := fun i ↦ by
      simpa only [res, dx, shbIter_eq_comp_shbPrefix] using
        integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable k
          (fun σ ↦ ‖A i (shbIterFromPrefix A yδ η x₀ k σ -
            shbIterFromPrefix A y η x₀ k σ) - (yδ i - y i)‖ ^ 2)
    have hint_rkm1 : ∀ i : Fin p, Integrable (fun ω ↦ ‖res (k - 1) ω i‖ ^ 2) μ := fun i ↦ by
      simpa only [res, dx, shbIter_eq_comp_shbPrefix] using
        integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable (k - 1)
          (fun σ ↦ ‖A i (shbIterFromPrefix A yδ η x₀ (k - 1) σ -
            shbIterFromPrefix A y η x₀ (k - 1) σ) - (yδ i - y i)‖ ^ 2)
    have hint_rk1 : ∀ i : Fin p, Integrable (fun ω ↦ ‖res k ω i‖) μ := fun i ↦ by
      simpa only [res, dx, shbIter_eq_comp_shbPrefix] using
        integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable k
          (fun σ ↦ ‖A i (shbIterFromPrefix A yδ η x₀ k σ -
            shbIterFromPrefix A y η x₀ k σ) - (yδ i - y i)‖)
    have hg_int : ∀ i : Fin p, ∫ ω, g (shbPrefix idx k ω) i ∂μ =
        (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) -
          ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) +
          (k : ℝ) * η i * (∫ ω, ‖res (k - 1) ω i‖ ^ 2 ∂μ) +
          2 * η i * δ i * (∫ ω, ‖res k ω i‖ ∂μ) := by
      intro i
      have hfn : (fun ω ↦ g (shbPrefix idx k ω) i) =
          fun ω ↦ ‖dz k ω‖ ^ 2 - ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖res k ω i‖ ^ 2 +
            (k : ℝ) * η i * ‖res (k - 1) ω i‖ ^ 2 + 2 * η i * δ i * ‖res k ω i‖ := by
        ext ω
        simp only [g, dz, dx, res, shbAuxZ_eq_comp_shbPrefix, shbIter_eq_comp_shbPrefix,
          shbPrefixTrunc_shbPrefix]
      rw [hfn]
      have h2 := (hint_rk i).const_mul (((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i)
      have h3 := (hint_rkm1 i).const_mul ((k : ℝ) * η i)
      have h4 := (hint_rk1 i).const_mul (2 * η i * δ i)
      have h1 : Integrable (fun ω ↦ ‖dz k ω‖ ^ 2) μ := by dsimp only [dz]; exact hint_dzk
      rw [integral_add (f := fun ω ↦ ‖dz k ω‖ ^ 2 -
            ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖res k ω i‖ ^ 2 +
            (k : ℝ) * η i * ‖res (k - 1) ω i‖ ^ 2)
          (g := fun ω ↦ 2 * η i * δ i * ‖res k ω i‖)
          ((h1.sub h2).add h3) h4,
        integral_add (f := fun ω ↦ ‖dz k ω‖ ^ 2 -
            ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖res k ω i‖ ^ 2)
          (g := fun ω ↦ (k : ℝ) * η i * ‖res (k - 1) ω i‖ ^ 2)
          (h1.sub h2) h3,
        integral_sub (f := fun ω ↦ ‖dz k ω‖ ^ 2)
          (g := fun ω ↦ ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖res k ω i‖ ^ 2)
          h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hE_k : E k = (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
        ((k : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * ∫ ω, ‖res (k - 1) ω i‖ ^ 2 ∂μ := by
      dsimp only [E, dz]
      rw [integral_add hint_dzk ((integrable_finset_sum_univ fun i ↦
            (hint_rkm1 i).const_mul (η i)).const_mul ((k : ℝ) / (p : ℝ))),
        integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hint_rkm1 i).const_mul (η i)]
      simp only [integral_const_mul]
    have hE_k1 : E (k + 1) = (∫ ω, ‖dz (k + 1) ω‖ ^ 2 ∂μ) +
        (((k : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * ∫ ω, ‖res k ω i‖ ^ 2 ∂μ := by
      dsimp only [E, dz]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      rw [integral_add hint_dz1 ((integrable_finset_sum_univ fun i ↦
            (hint_rk i).const_mul (η i)).const_mul (((k : ℝ) + 1) / (p : ℝ))),
        integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hint_rk i).const_mul (η i)]
      simp only [integral_const_mul]
    have hterm_bound : ∀ i : Fin p,
        2 * η i * δ i * (∫ ω, ‖res k ω i‖ ∂μ) -
          ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) ≤
        -((k : ℝ) + 1) * η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) +
          (1 / stepMargin A η) * (η i * δ i ^ 2) := by
      intro i
      have hηi : 0 < η i := hη_pos i
      have hm_le : stepMargin A η ≤ 1 - η i * ‖A i‖ ^ 2 := stepMargin_le A η i
      have hsq_nonneg : 0 ≤ ∫ ω, (stepMargin A η * ‖res k ω i‖ - δ i) ^ 2 ∂μ :=
        integral_nonneg fun ω ↦ sq_nonneg _
      have hint_expand : ∫ ω, (stepMargin A η * ‖res k ω i‖ - δ i) ^ 2 ∂μ =
          stepMargin A η ^ 2 * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) -
            2 * stepMargin A η * δ i * (∫ ω, ‖res k ω i‖ ∂μ) + δ i ^ 2 := by
        have hfn : (fun ω ↦ (stepMargin A η * ‖res k ω i‖ - δ i) ^ 2) =
            fun ω ↦ stepMargin A η ^ 2 * ‖res k ω i‖ ^ 2 -
              2 * stepMargin A η * δ i * ‖res k ω i‖ + δ i ^ 2 := by
          ext ω; ring
        rw [hfn, integral_add (f := fun ω ↦ stepMargin A η ^ 2 * ‖res k ω i‖ ^ 2 -
              2 * stepMargin A η * δ i * ‖res k ω i‖) (g := fun _ ↦ δ i ^ 2)
            (((hint_rk i).const_mul _).sub ((hint_rk1 i).const_mul _)) (integrable_const _),
          integral_sub (f := fun ω ↦ stepMargin A η ^ 2 * ‖res k ω i‖ ^ 2)
            (g := fun ω ↦ 2 * stepMargin A η * δ i * ‖res k ω i‖)
            ((hint_rk i).const_mul _) ((hint_rk1 i).const_mul _),
          integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
          one_mul]
      have hamgm : 2 * δ i * (∫ ω, ‖res k ω i‖ ∂μ) ≤
          stepMargin A η * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) + (1 / stepMargin A η) * δ i ^ 2 := by
        have hmul : stepMargin A η * (2 * δ i * (∫ ω, ‖res k ω i‖ ∂μ)) ≤
            stepMargin A η * (stepMargin A η * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) +
              (1 / stepMargin A η) * δ i ^ 2) := by
          have hcancel : stepMargin A η * ((1 / stepMargin A η) * δ i ^ 2) = δ i ^ 2 := by
            field_simp [hc0.ne']
          linarith [hsq_nonneg, hint_expand]
        exact le_of_mul_le_mul_left hmul hc0
      have hint_rk_nn : 0 ≤ ∫ ω, ‖res k ω i‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
      have h1 : 2 * η i * δ i * (∫ ω, ‖res k ω i‖ ∂μ) ≤
          η i * (stepMargin A η * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) + (1 / stepMargin A η) * δ i ^ 2) := by
        have := mul_le_mul_of_nonneg_left hamgm hηi.le
        linarith
      have h2 : ((k : ℝ) + 1 + stepMargin A η) * (η i * ∫ ω, ‖res k ω i‖ ^ 2 ∂μ) ≤
          ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * (η i * ∫ ω, ‖res k ω i‖ ^ 2 ∂μ) := by
        gcongr; linarith
      linarith
    have hsum_g : ∑ i : Fin p, ∫ ω, g (shbPrefix idx k ω) i ∂μ ≤
        (p : ℝ) * (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
          (k : ℝ) * ∑ i : Fin p, η i * (∫ ω, ‖res (k - 1) ω i‖ ^ 2 ∂μ) -
          ((k : ℝ) + 1) * ∑ i : Fin p, η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) +
          (1 / stepMargin A η) * ∑ i : Fin p, η i * δ i ^ 2 := by
      calc
        ∑ i : Fin p, ∫ ω, g (shbPrefix idx k ω) i ∂μ
          = ∑ i : Fin p, ((∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
              (k : ℝ) * (η i * ∫ ω, ‖res (k - 1) ω i‖ ^ 2 ∂μ) +
              (2 * η i * δ i * (∫ ω, ‖res k ω i‖ ∂μ) -
                ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hg_int i]; ring
        _ ≤ ∑ i : Fin p, ((∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
              (k : ℝ) * (η i * ∫ ω, ‖res (k - 1) ω i‖ ^ 2 ∂μ) +
              (-((k : ℝ) + 1) * η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) +
                (1 / stepMargin A η) * (η i * δ i ^ 2))) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            linarith [hterm_bound i]
        _ = (p : ℝ) * (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
              (k : ℝ) * ∑ i : Fin p, η i * (∫ ω, ‖res (k - 1) ω i‖ ^ 2 ∂μ) -
              ((k : ℝ) + 1) * ∑ i : Fin p, η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) +
              (1 / stepMargin A η) * ∑ i : Fin p, η i * δ i ^ 2 := by
            simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
            ring
    have hnoise_sum : ∑ i : Fin p, η i * δ i ^ 2 ≤ maxStep η * totalNoise δ ^ 2 := by
      rw [sq_totalNoise, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (le_maxStep η i) (sq_nonneg _)
    rw [hE_k1, hE_k]
    have hmul_p : (1 / (p : ℝ)) * ∑ i : Fin p, ∫ ω, g (shbPrefix idx k ω) i ∂μ ≤
        (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
          ((k : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖res (k - 1) ω i‖ ^ 2 ∂μ) -
          (((k : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) +
          (maxStep η / (stepMargin A η * (p : ℝ))) * totalNoise δ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsum_g (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
      have h2 : (1 / (p : ℝ)) * ((1 / stepMargin A η) * ∑ i : Fin p, η i * δ i ^ 2) ≤
          (maxStep η / (stepMargin A η * (p : ℝ))) * totalNoise δ ^ 2 := by
        have h2a := mul_le_mul_of_nonneg_left hnoise_sum
          (by positivity : (0 : ℝ) ≤ (1 / (p : ℝ)) * (1 / stepMargin A η))
        calc
          (1 / (p : ℝ)) * ((1 / stepMargin A η) * ∑ i : Fin p, η i * δ i ^ 2)
            = ((1 / (p : ℝ)) * (1 / stepMargin A η)) * ∑ i : Fin p, η i * δ i ^ 2 := by ring
          _ ≤ ((1 / (p : ℝ)) * (1 / stepMargin A η)) * (maxStep η * totalNoise δ ^ 2) := h2a
          _ = (maxStep η / (stepMargin A η * (p : ℝ))) * totalNoise δ ^ 2 := by ring
      have h3 : (1 / (p : ℝ)) * ((p : ℝ) * (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
          (k : ℝ) * ∑ i : Fin p, η i * (∫ ω, ‖res (k - 1) ω i‖ ^ 2 ∂μ) -
          ((k : ℝ) + 1) * ∑ i : Fin p, η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) +
          (1 / stepMargin A η) * ∑ i : Fin p, η i * δ i ^ 2) =
          (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
            ((k : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖res (k - 1) ω i‖ ^ 2 ∂μ) -
            (((k : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖res k ω i‖ ^ 2 ∂μ) +
            (1 / (p : ℝ)) * ((1 / stepMargin A η) * ∑ i : Fin p, η i * δ i ^ 2) := by
        field_simp [hp_pos.ne']
      linarith
    linarith
  have hE_zero : E 0 = 0 := by dsimp only [E, dz]; simp
  have hE_bound : ∀ k : ℕ,
      E k ≤ (maxStep η / (stepMargin A η * (p : ℝ))) * (k : ℝ) * totalNoise δ ^ 2 := by
    intro k
    induction k with
    | zero => simp [hE_zero]
    | succ k ih =>
      have hk := hstep k
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
  have hdz_le_E : ∫ ω, ‖dz n ω‖ ^ 2 ∂μ ≤ E n := by
    refine integral_mono (integrable_shbAuxZ_diff_sq A yδ y η x₀ x₀ hidx.measurable n)
      (integrable_shbAuxZ_sub_energy A y yδ η x₀ idx hidx.measurable n) fun ω ↦ ?_
    have hnonneg : 0 ≤ ((n : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * ‖res (n - 1) ω i‖ ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη_pos i).le (sq_nonneg _))
    linarith
  exact hdz_le_E.trans (hE_bound n)

/-- Lemma 2.1 (`\label{IMA.lem1.1}`, equation (2.4)): finite-horizon mean-square stability of the
stochastic heavy-ball iterates under noisy data $y^\delta$ versus exact data $y$:
$\mathbb{E}[\|x_n^\delta - x_n\|^2] \le \frac{\bar{\eta}}{c_0 p} n \delta^2$. -/
theorem shbIter_sub_bound [MeasurableSpace Ω] {μ : Measure Ω}
    (hidx : IsUniformIIDSeq μ idx) (hη_pos : ∀ i, 0 < η i)
    (hη_lt : ∀ i, η i * ‖A i‖ ^ 2 < 1) (hnoise : ∀ i, ‖yδ i - y i‖ ≤ δ i) (n : ℕ) :
    ∫ ω, ‖shbIter A yδ η x₀ idx n ω - shbIter A y η x₀ idx n ω‖ ^ 2 ∂μ ≤
      (maxStep η / (stepMargin A η * (p : ℝ))) * (n : ℝ) * totalNoise δ ^ 2 := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  induction n with
  | zero => simp
  | succ n ih =>
    have havg : ∀ ω,
        shbIter A yδ η x₀ idx (n + 1) ω - shbIter A y η x₀ idx (n + 1) ω =
          (((n : ℝ) + 1) / ((n : ℝ) + 2)) •
              (shbIter A yδ η x₀ idx n ω - shbIter A y η x₀ idx n ω) +
            (1 / ((n : ℝ) + 2)) •
              (shbAuxZ A yδ η x₀ idx (n + 1) ω - shbAuxZ A y η x₀ idx (n + 1) ω) := fun ω ↦ by
      rw [shbIter_succ_eq_moving_avg A yδ η x₀ idx n ω,
        shbIter_succ_eq_moving_avg A y η x₀ idx n ω, smul_sub, smul_sub]
      abel_nf
    have hint_mono := integral_moving_avg_norm_sq_le n havg
      (integrable_shbIter_diff_sq (μ := μ) A yδ y η x₀ x₀ hidx.measurable (n + 1))
      (integrable_shbIter_diff_sq (μ := μ) A yδ y η x₀ x₀ hidx.measurable n)
      (integrable_shbAuxZ_diff_sq (μ := μ) A yδ y η x₀ x₀ hidx.measurable (n + 1))
    have hdz1 := shbAuxZ_sub_bound A y yδ η δ x₀ idx hidx hη_pos hη_lt hnoise (n + 1)
    set C : ℝ := (maxStep η / (stepMargin A η * (p : ℝ))) * totalNoise δ ^ 2
    have h1 : ∫ ω, ‖shbIter A yδ η x₀ idx n ω - shbIter A y η x₀ idx n ω‖ ^ 2 ∂μ ≤ C * (n : ℝ) := by
      dsimp only [C]; linarith [ih]
    have h2 : ∫ ω, ‖shbAuxZ A yδ η x₀ idx (n + 1) ω - shbAuxZ A y η x₀ idx (n + 1) ω‖ ^ 2 ∂μ ≤
        C * ((n : ℝ) + 1) := by
      simp only [C, Nat.cast_add, Nat.cast_one] at hdz1 ⊢; linarith
    have ha_nn : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
    have hb_nn : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
    have hcomb : (((n : ℝ) + 1) / ((n : ℝ) + 2)) * (C * (n : ℝ)) +
        (1 / ((n : ℝ) + 2)) * (C * ((n : ℝ) + 1)) ≤ C * ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hC_nn : 0 ≤ C := by
        dsimp only [C]
        have := maxStep_pos hη_pos
        have := stepMargin_pos hη_lt
        positivity
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hres : ∫ ω, ‖shbIter A yδ η x₀ idx (n + 1) ω - shbIter A y η x₀ idx (n + 1) ω‖ ^ 2 ∂μ ≤
        C * ((n : ℝ) + 1) := by
      nlinarith
    calc
      ∫ ω, ‖shbIter A yδ η x₀ idx (n + 1) ω - shbIter A y η x₀ idx (n + 1) ω‖ ^ 2 ∂μ
        ≤ C * ((n : ℝ) + 1) := hres
      _ = (maxStep η / (stepMargin A η * (p : ℝ))) * (((n + 1 : ℕ) : ℝ)) * totalNoise δ ^ 2 := by
          simp only [C, Nat.cast_add, Nat.cast_one]; ring

/-- Corollary of Lemma 2.1 stated directly in terms of the inverse operator norms
$\eta_i < 1 / \|A_i\|^2$ for nonzero operators $A_i$. -/
theorem shbIter_sub_bound_of_lt_inv [MeasurableSpace Ω] {μ : Measure Ω}
    (hidx : IsUniformIIDSeq μ idx) (hA : ∀ i, A i ≠ 0)
    (hη_pos : ∀ i, 0 < η i) (hη_lt : ∀ i, η i < 1 / ‖A i‖ ^ 2)
    (hnoise : ∀ i, ‖yδ i - y i‖ ≤ δ i) (n : ℕ) :
    ∫ ω, ‖shbIter A yδ η x₀ idx n ω - shbIter A y η x₀ idx n ω‖ ^ 2 ∂μ ≤
      (maxStep η / (stepMargin A η * (p : ℝ))) * (n : ℝ) * totalNoise δ ^ 2 :=
  shbIter_sub_bound A y yδ η δ x₀ idx hidx hη_pos
    (fun i ↦ (mul_norm_sq_lt_one_iff_lt_inv (hA i)).mpr (hη_lt i)) hnoise n

end Stability

/-! ### Subsection 2.2: Convergence Rates Under the Benchmark Source Condition -/

section SourceConditionDefs
variable {p : ℕ} {X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]

/-- Benchmark source condition: $x^\dagger - x_0 = A^* \lambda^\dagger$ for a
source element $\lambda^\dagger = (\lambda_1^\dagger, \dots, \lambda_p^\dagger) \in
\bigoplus_{i=1}^p Y_i$. -/
def HasSourceCondition (A : ∀ i : Fin p, X →L[ℝ] Y i) (x₀ xDag : X) (lamDag : PiLp 2 Y) : Prop :=
  xDag - x₀ = (bundledOp A).adjoint lamDag
theorem hasSourceCondition_def (A : ∀ i : Fin p, X →L[ℝ] Y i) (x₀ xDag : X) (lamDag : PiLp 2 Y) :
    HasSourceCondition A x₀ xDag lamDag = (xDag - x₀ = (bundledOp A).adjoint lamDag) := by rfl
@[simp, grind =]
theorem hasSourceCondition_iff {A : ∀ i : Fin p, X →L[ℝ] Y i} {x₀ xDag : X} {lamDag : PiLp 2 Y} :
    HasSourceCondition A x₀ xDag lamDag ↔ xDag - x₀ = (bundledOp A).adjoint lamDag := by rfl

/-- Dual Lyapunov energy $r_n(\omega) := \sum_{i=1}^p \frac{1}{\eta_i} \|u_{n, i}(\omega) -
\lambda_i^\dagger\|^2$ associated with the dual auxiliary sequence `shbDualU`. -/
noncomputable def shbDualEnergy {Ω : Type*} (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (y : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (x₀ : X) (idx : ℕ → Ω → Fin p)
    (lamDag : PiLp 2 Y) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin p, (1 / η i) * ‖shbDualU A y η x₀ idx n ω i - lamDag i‖ ^ 2
theorem shbDualEnergy_def {Ω : Type*} (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (y : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (x₀ : X) (idx : ℕ → Ω → Fin p)
    (lamDag : PiLp 2 Y) (n : ℕ) (ω : Ω) :
    shbDualEnergy A y η x₀ idx lamDag n ω =
      ∑ i : Fin p, (1 / η i) * ‖shbDualU A y η x₀ idx n ω i - lamDag i‖ ^ 2 := by rfl

/-- Initial value $r_0(\omega) = \sum_{i=1}^p \frac{1}{\eta_i} \|\lambda_i^\dagger\|^2$ of the
dual Lyapunov energy. -/
@[simp] theorem shbDualEnergy_zero {Ω : Type*} (A : ∀ i : Fin p, X →L[ℝ] Y i)
    (y : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (x₀ : X) (idx : ℕ → Ω → Fin p)
    (lamDag : PiLp 2 Y) (ω : Ω) :
    shbDualEnergy A y η x₀ idx lamDag 0 ω = ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2 := by
  simp [shbDualEnergy_def]

end SourceConditionDefs

section ConvergenceRates
variable {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
  (A : ∀ i : Fin p, X →L[ℝ] Y i) (y : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (x₀ xDag : X)
  (lamDag : PiLp 2 Y) (idx : ℕ → Ω → Fin p)

private theorem integrable_shbDualEnergy [MeasurableSpace Ω]
    (hidx : ∀ k, Measurable (idx k)) (n : ℕ) {μ : Measure Ω} [IsFiniteMeasure μ] :
    Integrable (shbDualEnergy A y η x₀ idx lamDag n) μ := by
  let F : (Fin n → Fin p) → ℝ := fun σ ↦
    ∑ i : Fin p, (1 / η i) * ‖shbDualUFromPrefix A y η x₀ n σ i - lamDag i‖ ^ 2
  have heq : shbDualEnergy A y η x₀ idx lamDag n = fun ω ↦ F (shbPrefix idx n ω) := by
    ext ω; simp only [F, shbDualEnergy_def, shbDualU_eq_comp_shbPrefix]
  rw [heq]
  exact integrable_comp_shbPrefix hidx n F

/-- Lemma 2.2: one-step expectation inequality for the dual Lyapunov energy
$r_n$ and iterate error $\|x_n - x^\dagger\|^2$ under exact data and the source condition
$x^\dagger - x_0 = A^* \lambda^\dagger$. -/
theorem shbDualEnergy_step_bound [MeasurableSpace Ω] {μ : Measure Ω}
    (hidx : IsUniformIIDSeq μ idx) (hη_ne : ∀ i, η i ≠ 0)
    (hsol : ∀ i, A i xDag = y i) (hsc : HasSourceCondition A x₀ xDag lamDag) (n : ℕ) :
    ∫ ω, (shbDualEnergy A y η x₀ idx lamDag (n + 1) ω +
        (((n : ℝ) + 2) / (p : ℝ)) * ‖shbIter A y η x₀ idx n ω - xDag‖ ^ 2) ∂μ ≤
      ∫ ω, (shbDualEnergy A y η x₀ idx lamDag n ω +
        ((n : ℝ) / (p : ℝ)) * ‖shbIter A y η x₀ idx (n - 1) ω - xDag‖ ^ 2) ∂μ +
        (1 / (p : ℝ)) * ∑ i : Fin p, η i * ∫ ω, ‖A i (shbIter A y η x₀ idx n ω) - y i‖ ^ 2 ∂μ := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  have hp_ne0 : NeZero p := hidx.neZero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let x : ℕ → Ω → X := shbIter A y η x₀ idx
  let u : ℕ → Ω → PiLp 2 Y := shbDualU A y η x₀ idx
  let r : ℕ → Ω → ℝ := shbDualEnergy A y η x₀ idx lamDag
  have hr_succ : ∀ ω, r (n + 1) ω =
      r n ω + η (idx n ω) * ‖A (idx n ω) (x n ω) - y (idx n ω)‖ ^ 2 -
        2 * ⟪(A (idx n ω)).adjoint (u n ω (idx n ω) - lamDag (idx n ω)), x n ω - xDag⟫_ℝ := by
    intro ω
    dsimp only [r]
    rw [shbDualEnergy_def, shbDualEnergy_def]
    have hterm : ∀ i : Fin p,
        (1 / η i) * ‖u (n + 1) ω i - lamDag i‖ ^ 2 =
          (1 / η i) * ‖u n ω i - lamDag i‖ ^ 2 +
            if i = idx n ω then
              η i * ‖A i (x n ω) - y i‖ ^ 2 -
                2 * ⟪(A i).adjoint (u n ω i - lamDag i), x n ω - xDag⟫_ℝ
            else 0 := by
      intro i
      dsimp only [u, x]
      rw [shbDualU_succ_apply]
      split_ifs with hi
      · have hsub_eq : shbDualU A y η x₀ idx n ω i -
            η i • (A i (shbIter A y η x₀ idx n ω) - y i) - lamDag i =
            (shbDualU A y η x₀ idx n ω i - lamDag i) -
              η i • (A i (shbIter A y η x₀ idx n ω) - y i) := by abel
        rw [hsub_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]
        have hres_eq : A i (shbIter A y η x₀ idx n ω) - y i =
            A i (shbIter A y η x₀ idx n ω - xDag) := by
          rw [map_sub, hsol i]
        have hadj_eq : ⟪shbDualU A y η x₀ idx n ω i - lamDag i,
            A i (shbIter A y η x₀ idx n ω) - y i⟫_ℝ =
            ⟪(A i).adjoint (shbDualU A y η x₀ idx n ω i - lamDag i),
              shbIter A y η x₀ idx n ω - xDag⟫_ℝ := by
          rw [hres_eq, ContinuousLinearMap.adjoint_inner_left]
        rw [hadj_eq]
        have hηi := hη_ne i
        field_simp [hηi]
        ring
      · ring
    dsimp only [u, x] at hterm
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  let g : (Fin n → Fin p) → Fin p → ℝ := fun σ i ↦
    let xn := shbIterFromPrefix A y η x₀ n σ
    let un := shbDualUFromPrefix A y η x₀ n σ
    (∑ j : Fin p, (1 / η j) * ‖un j - lamDag j‖ ^ 2) +
      η i * ‖A i xn - y i‖ ^ 2 -
      2 * ⟪(A i).adjoint (un i - lamDag i), xn - xDag⟫_ℝ
  have hr_eq_g : r (n + 1) = fun ω ↦ g (shbPrefix idx n ω) (idx n ω) := by
    ext ω
    rw [hr_succ ω]
    simp only [g, r, u, x, shbDualEnergy_def, shbIter_eq_comp_shbPrefix, shbDualU_eq_comp_shbPrefix]
  have hint_r1 := integrable_shbDualEnergy (μ := μ) A y η x₀ lamDag idx hidx.measurable (n + 1)
  have hint_r0 := integrable_shbDualEnergy (μ := μ) A y η x₀ lamDag idx hidx.measurable n
  have hint_x0 := integrable_norm_shbIter_sub_sq (μ := μ) A y η x₀ xDag hidx.measurable n
  have hint_xm1 := integrable_norm_shbIter_sub_sq (μ := μ) A y η x₀ xDag hidx.measurable (n - 1)
  have hint_res : ∀ i : Fin p, Integrable (fun ω ↦ ‖A i (x n ω) - y i‖ ^ 2) μ := fun i ↦ by
    have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable n
      (fun σ ↦ ‖A i (shbIterFromPrefix A y η x₀ n σ) - y i‖ ^ 2)
    simpa only [x, shbIter_eq_comp_shbPrefix] using h
  have hint_inner : ∀ i : Fin p,
      Integrable (fun ω ↦ ⟪(A i).adjoint (u n ω i - lamDag i), x n ω - xDag⟫_ℝ) μ := fun i ↦ by
    have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable n
      (fun σ ↦ ⟪(A i).adjoint (shbDualUFromPrefix A y η x₀ n σ i - lamDag i),
        shbIterFromPrefix A y η x₀ n σ - xDag⟫_ℝ)
    simpa only [u, x, shbDualU_eq_comp_shbPrefix, shbIter_eq_comp_shbPrefix] using h
  have hexp_r1 : ∫ ω, r (n + 1) ω ∂μ =
      (∫ ω, r n ω ∂μ) +
        (1 / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ) -
        (2 / (p : ℝ)) * ∫ ω, ⟪(bundledOp A).adjoint (u n ω - lamDag), x n ω - xDag⟫_ℝ ∂μ := by
    rw [hr_eq_g, integral_comp_shbPrefix_idx hidx n g]
    have hg_int : ∀ i : Fin p, ∫ ω, g (shbPrefix idx n ω) i ∂μ =
        (∫ ω, r n ω ∂μ) + η i * (∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ) -
          2 * ∫ ω, ⟪(A i).adjoint (u n ω i - lamDag i), x n ω - xDag⟫_ℝ ∂μ := by
      intro i
      have hfn : (fun ω ↦ g (shbPrefix idx n ω) i) =
          fun ω ↦ r n ω + η i * ‖A i (x n ω) - y i‖ ^ 2 -
            2 * ⟪(A i).adjoint (u n ω i - lamDag i), x n ω - xDag⟫_ℝ := by
        ext ω
        simp only [g, r, u, x, shbDualEnergy_def, shbIter_eq_comp_shbPrefix,
          shbDualU_eq_comp_shbPrefix]
      rw [hfn,
        integral_sub (f := fun ω ↦ r n ω + η i * ‖A i (x n ω) - y i‖ ^ 2)
          (g := fun ω ↦ 2 * ⟪(A i).adjoint (u n ω i - lamDag i), x n ω - xDag⟫_ℝ)
          (hint_r0.add ((hint_res i).const_mul (η i))) ((hint_inner i).const_mul 2),
        integral_add hint_r0 ((hint_res i).const_mul (η i)),
        integral_const_mul, integral_const_mul]
    have hadj_sum : ∑ i : Fin p, ∫ ω, ⟪(A i).adjoint (u n ω i - lamDag i), x n ω - xDag⟫_ℝ ∂μ =
        ∫ ω, ⟪(bundledOp A).adjoint (u n ω - lamDag), x n ω - xDag⟫_ℝ ∂μ := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_inner i]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      dsimp only
      rw [map_sub, bundledOp_adjoint_apply, bundledOp_adjoint_apply, ← Finset.sum_sub_distrib,
        sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sub]
    simp_rw [hg_int]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hadj_sum]
    field_simp [hp_pos.ne']
  have hadj_u : ∀ ω, (bundledOp A).adjoint (u n ω - lamDag) =
      (x n ω - xDag) + (n : ℝ) • (x n ω - x (n - 1) ω) := by
    intro ω
    rw [map_sub, bundledOp_adjoint_shbDualU, ← (hasSourceCondition_def A x₀ xDag lamDag).mp hsc]
    dsimp only [x]
    abel_nf
  have hinner_pt : ∀ ω,
      ((n : ℝ) + 2) * ‖x n ω - xDag‖ ^ 2 - (n : ℝ) * ‖x (n - 1) ω - xDag‖ ^ 2 ≤
        2 * ⟪(bundledOp A).adjoint (u n ω - lamDag), x n ω - xDag⟫_ℝ := by
    intro ω
    rw [hadj_u, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    have hdiff : x n ω - x (n - 1) ω = (x n ω - xDag) - (x (n - 1) ω - xDag) := by abel
    rw [hdiff]
    have hp2 := two_inner_sub_ge (x n ω - xDag) (x (n - 1) ω - xDag)
    nlinarith
  have hinner_int :
      ((n : ℝ) + 2) * (∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ) -
        (n : ℝ) * (∫ ω, ‖x (n - 1) ω - xDag‖ ^ 2 ∂μ) ≤
        2 * ∫ ω, ⟪(bundledOp A).adjoint (u n ω - lamDag), x n ω - xDag⟫_ℝ ∂μ := by
    have hint_adj : Integrable
        (fun ω ↦ 2 * ⟪(bundledOp A).adjoint (u n ω - lamDag), x n ω - xDag⟫_ℝ) μ := by
      have hfn : (fun ω ↦ 2 * ⟪(bundledOp A).adjoint (u n ω - lamDag), x n ω - xDag⟫_ℝ) =
          fun ω ↦ ∑ i : Fin p, 2 * ⟪(A i).adjoint (u n ω i - lamDag i), x n ω - xDag⟫_ℝ := by
        ext ω
        rw [map_sub, bundledOp_adjoint_apply, bundledOp_adjoint_apply, ← Finset.sum_sub_distrib,
          sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sub]
      rw [hfn]
      exact integrable_finset_sum_univ fun i ↦ (hint_inner i).const_mul 2
    have hmono := integral_mono
      ((hint_x0.const_mul ((n : ℝ) + 2)).sub (hint_xm1.const_mul (n : ℝ))) hint_adj hinner_pt
    dsimp only [x, Pi.sub_apply] at hmono
    rw [integral_sub (hint_x0.const_mul _) (hint_xm1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  rw [integral_add hint_r1 (hint_x0.const_mul _),
    integral_add hint_r0 (hint_xm1.const_mul _),
    integral_const_mul, integral_const_mul]
  have hdiv_p : (((n : ℝ) + 2) / (p : ℝ)) * (∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ) -
      ((n : ℝ) / (p : ℝ)) * (∫ ω, ‖x (n - 1) ω - xDag‖ ^ 2 ∂μ) ≤
      (2 / (p : ℝ)) * ∫ ω, ⟪(bundledOp A).adjoint (u n ω - lamDag), x n ω - xDag⟫_ℝ ∂μ := by
    have h := mul_le_mul_of_nonneg_left hinner_int (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    calc
      (((n : ℝ) + 2) / (p : ℝ)) * (∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ) -
          ((n : ℝ) / (p : ℝ)) * (∫ ω, ‖x (n - 1) ω - xDag‖ ^ 2 ∂μ)
        = (1 / (p : ℝ)) * (((n : ℝ) + 2) * (∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ) -
            (n : ℝ) * (∫ ω, ‖x (n - 1) ω - xDag‖ ^ 2 ∂μ)) := by ring
      _ ≤ (1 / (p : ℝ)) * (2 * ∫ ω, ⟪(bundledOp A).adjoint (u n ω - lamDag), x n ω - xDag⟫_ℝ ∂μ) :=
            h
      _ = (2 / (p : ℝ)) * ∫ ω, ⟪(bundledOp A).adjoint (u n ω - lamDag), x n ω - xDag⟫_ℝ ∂μ := by
            ring
  dsimp only [r, x] at hexp_r1 hdiv_p
  linarith

/-- Lemma 2.3 (`\label{SHBM:lem2}`, equation (2.15)): one-step Lyapunov contraction for
$\|z_n - x^\dagger\|^2$ and the weighted residual sum $\sum_{i=1}^p \eta_i \|A_i x_n - y_i\|^2$
under exact data. -/
theorem shbAuxZ_dist_step_bound [NeZero p] [MeasurableSpace Ω] {μ : Measure Ω}
    (hidx : IsUniformIIDSeq μ idx) (hη_pos : ∀ i, 0 < η i)
    (hη_lt : ∀ i, η i * ‖A i‖ ^ 2 < 1) (hsol : ∀ i, A i xDag = y i) (n : ℕ) :
    ∫ ω, (‖shbAuxZ A y η x₀ idx (n + 1) ω - xDag‖ ^ 2 +
        (((n : ℝ) + 1) / (p : ℝ)) *
          ∑ i : Fin p, η i * ‖A i (shbIter A y η x₀ idx n ω) - y i‖ ^ 2) ∂μ ≤
      ∫ ω, (‖shbAuxZ A y η x₀ idx n ω - xDag‖ ^ 2 +
        ((n : ℝ) / (p : ℝ)) *
          ∑ i : Fin p, η i * ‖A i (shbIter A y η x₀ idx (n - 1) ω) - y i‖ ^ 2) ∂μ -
        (stepMargin A η / (p : ℝ)) *
          ∑ i : Fin p, η i * ∫ ω, ‖A i (shbIter A y η x₀ idx n ω) - y i‖ ^ 2 ∂μ := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  have hc0 : 0 < stepMargin A η := stepMargin_pos hη_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let x : ℕ → Ω → X := shbIter A y η x₀ idx
  let z : ℕ → Ω → X := shbAuxZ A y η x₀ idx
  have hz_pt : ∀ ω, ‖z (n + 1) ω - xDag‖ ^ 2 ≤
      ‖z n ω - xDag‖ ^ 2 + (n : ℝ) * η (idx n ω) * ‖A (idx n ω) (x (n - 1) ω) - y (idx n ω)‖ ^ 2 -
        ((n : ℝ) + 2 - η (idx n ω) * ‖A (idx n ω)‖ ^ 2) * η (idx n ω) *
          ‖A (idx n ω) (x n ω) - y (idx n ω)‖ ^ 2 := by
    intro ω
    let i := idx n ω
    have hηi : 0 < η i := hη_pos i
    have hz1 : z (n + 1) ω - xDag =
        (z n ω - xDag) - η i • (A i).adjoint (A i (x n ω) - y i) := by
      dsimp only [z, x]; rw [shbAuxZ_succ]; dsimp only [i]; abel
    have hadj_norm := norm_clm_adjoint_apply_sq_le (A i) (A i (x n ω) - y i)
    have hAi_z : A i (z n ω - xDag) =
        (A i (x n ω) - y i) + (n : ℝ) • ((A i (x n ω) - y i) - (A i (x (n - 1) ω) - y i)) := by
      have hz_eq : z n ω = x n ω + (n : ℝ) • (x n ω - x (n - 1) ω) :=
        shbAuxZ_eq_add_smul_sub A y η x₀ idx n ω
      have hsub_eq : z n ω - xDag = (x n ω - xDag) + (n : ℝ) • (x n ω - x (n - 1) ω) := by
        rw [hz_eq]; abel
      rw [hsub_eq, map_add, map_smul, map_sub, map_sub, hsol i]
      congr 1; abel_nf
    have hinner_id : ⟪z n ω - xDag, (A i).adjoint (A i (x n ω) - y i)⟫_ℝ =
        ‖A i (x n ω) - y i‖ ^ 2 +
          (n : ℝ) * ⟪A i (x n ω) - y i, (A i (x n ω) - y i) - (A i (x (n - 1) ω) - y i)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, hAi_z, inner_add_left, inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm ((A i (x n ω) - y i) - _)]
      simp only [RCLike.conj_to_real]
    have hpolar : ‖A i (x n ω) - y i‖ ^ 2 - ‖A i (x (n - 1) ω) - y i‖ ^ 2 ≤
        2 * ⟪A i (x n ω) - y i, (A i (x n ω) - y i) - (A i (x (n - 1) ω) - y i)⟫_ℝ := by
      rw [real_inner_comm]
      exact two_inner_sub_ge (A i (x n ω) - y i) (A i (x (n - 1) ω) - y i)
    rw [hz1, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hinner_id]
    have hmul_adj : η i ^ 2 * ‖(A i).adjoint (A i (x n ω) - y i)‖ ^ 2 ≤
        η i ^ 2 * (‖A i‖ ^ 2 * ‖A i (x n ω) - y i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hadj_norm (sq_nonneg _)
    have hmul_polar : (n : ℝ) * η i *
        (‖A i (x n ω) - y i‖ ^ 2 - ‖A i (x (n - 1) ω) - y i‖ ^ 2) ≤
        (n : ℝ) * η i *
          (2 * ⟪A i (x n ω) - y i, (A i (x n ω) - y i) - (A i (x (n - 1) ω) - y i)⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hpolar (by positivity)
    linarith
  let g : (Fin n → Fin p) → Fin p → ℝ := fun σ i ↦
    let σ' := shbPrefixTrunc (Nat.sub_le n 1) σ
    let zn := shbAuxZFromPrefix A y η x₀ n σ
    let xn := shbIterFromPrefix A y η x₀ n σ
    let xnm1 := shbIterFromPrefix A y η x₀ (n - 1) σ'
    ‖zn - xDag‖ ^ 2 + (n : ℝ) * η i * ‖A i xnm1 - y i‖ ^ 2 -
      ((n : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖A i xn - y i‖ ^ 2
  have hint_z1 := integrable_norm_shbAuxZ_sub_sq (μ := μ) A y η x₀ xDag hidx.measurable (n + 1)
  have hint_z0 := integrable_norm_shbAuxZ_sub_sq (μ := μ) A y η x₀ xDag hidx.measurable n
  have hint_res0 : ∀ i : Fin p, Integrable (fun ω ↦ ‖A i (x n ω) - y i‖ ^ 2) μ := fun i ↦ by
    have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable n
      (fun σ ↦ ‖A i (shbIterFromPrefix A y η x₀ n σ) - y i‖ ^ 2)
    simpa only [x, shbIter_eq_comp_shbPrefix] using h
  have hint_resm1 : ∀ i : Fin p, Integrable (fun ω ↦ ‖A i (x (n - 1) ω) - y i‖ ^ 2) μ := fun i ↦ by
    have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable (n - 1)
      (fun σ ↦ ‖A i (shbIterFromPrefix A y η x₀ (n - 1) σ) - y i‖ ^ 2)
    simpa only [x, shbIter_eq_comp_shbPrefix] using h
  have hexp_z1 : ∫ ω, ‖z (n + 1) ω - xDag‖ ^ 2 ∂μ ≤
      (1 / (p : ℝ)) * ∑ i : Fin p, ∫ ω, g (shbPrefix idx n ω) i ∂μ := by
    refine integral_le_of_le_comp_shbPrefix_idx hidx hint_z1 g fun ω ↦ ?_
    have h := hz_pt ω
    simpa only [g, z, x, shbAuxZ_eq_comp_shbPrefix, shbIter_eq_comp_shbPrefix,
      shbPrefixTrunc_shbPrefix] using h
  have hg_int : ∀ i : Fin p, ∫ ω, g (shbPrefix idx n ω) i ∂μ =
      (∫ ω, ‖z n ω - xDag‖ ^ 2 ∂μ) +
        (n : ℝ) * η i * (∫ ω, ‖A i (x (n - 1) ω) - y i‖ ^ 2 ∂μ) -
        ((n : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * (∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ) := by
    intro i
    have hfn : (fun ω ↦ g (shbPrefix idx n ω) i) =
        fun ω ↦ ‖z n ω - xDag‖ ^ 2 + (n : ℝ) * η i * ‖A i (x (n - 1) ω) - y i‖ ^ 2 -
          ((n : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖A i (x n ω) - y i‖ ^ 2 := by
      ext ω
      simp only [g, z, x, shbAuxZ_eq_comp_shbPrefix, shbIter_eq_comp_shbPrefix,
        shbPrefixTrunc_shbPrefix]
    rw [hfn,
      integral_sub (f := fun ω ↦ ‖z n ω - xDag‖ ^ 2 + (n : ℝ) * η i * ‖A i (x (n - 1) ω) - y i‖ ^ 2)
        (g := fun ω ↦ ((n : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖A i (x n ω) - y i‖ ^ 2)
        (hint_z0.add ((hint_resm1 i).const_mul ((n : ℝ) * η i)))
        ((hint_res0 i).const_mul (((n : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i)),
      integral_add hint_z0 ((hint_resm1 i).const_mul ((n : ℝ) * η i)),
      integral_const_mul, integral_const_mul]
  have hsum_g : ∑ i : Fin p, ∫ ω, g (shbPrefix idx n ω) i ∂μ ≤
      (p : ℝ) * (∫ ω, ‖z n ω - xDag‖ ^ 2 ∂μ) +
        (n : ℝ) * ∑ i : Fin p, η i * (∫ ω, ‖A i (x (n - 1) ω) - y i‖ ^ 2 ∂μ) -
        ((n : ℝ) + 1 + stepMargin A η) * ∑ i : Fin p, η i * (∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ) := by
    calc
      ∑ i : Fin p, ∫ ω, g (shbPrefix idx n ω) i ∂μ
        = ∑ i : Fin p, ((∫ ω, ‖z n ω - xDag‖ ^ 2 ∂μ) +
            (n : ℝ) * (η i * ∫ ω, ‖A i (x (n - 1) ω) - y i‖ ^ 2 ∂μ) -
            ((n : ℝ) + 2 - η i * ‖A i‖ ^ 2) * (η i * ∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hg_int i]; ring
      _ ≤ ∑ i : Fin p, ((∫ ω, ‖z n ω - xDag‖ ^ 2 ∂μ) +
            (n : ℝ) * (η i * ∫ ω, ‖A i (x (n - 1) ω) - y i‖ ^ 2 ∂μ) -
            ((n : ℝ) + 1 + stepMargin A η) * (η i * ∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hm_le : stepMargin A η ≤ 1 - η i * ‖A i‖ ^ 2 := stepMargin_le A η i
          have hnn : 0 ≤ η i * ∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ :=
            mul_nonneg (hη_pos i).le (integral_nonneg fun ω ↦ sq_nonneg _)
          have hmul : ((n : ℝ) + 1 + stepMargin A η) * (η i * ∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ) ≤
              ((n : ℝ) + 2 - η i * ‖A i‖ ^ 2) * (η i * ∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ) := by
            gcongr; linarith
          linarith
      _ = (p : ℝ) * (∫ ω, ‖z n ω - xDag‖ ^ 2 ∂μ) +
            (n : ℝ) * ∑ i : Fin p, η i * (∫ ω, ‖A i (x (n - 1) ω) - y i‖ ^ 2 ∂μ) -
            ((n : ℝ) + 1 + stepMargin A η) *
              ∑ i : Fin p, η i * (∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [integral_add hint_z1 ((integrable_finset_sum_univ fun i ↦
        (hint_res0 i).const_mul (η i)).const_mul (((n : ℝ) + 1) / (p : ℝ))),
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hint_res0 i).const_mul (η i),
    integral_add hint_z0 ((integrable_finset_sum_univ fun i ↦
        (hint_resm1 i).const_mul (η i)).const_mul ((n : ℝ) / (p : ℝ))),
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hint_resm1 i).const_mul (η i)]
  simp only [integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hsum_g (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  have h2 : (1 / (p : ℝ)) * ((p : ℝ) * (∫ ω, ‖z n ω - xDag‖ ^ 2 ∂μ) +
      (n : ℝ) * ∑ i : Fin p, η i * (∫ ω, ‖A i (x (n - 1) ω) - y i‖ ^ 2 ∂μ) -
      ((n : ℝ) + 1 + stepMargin A η) *
        ∑ i : Fin p, η i * (∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ)) =
      (∫ ω, ‖z n ω - xDag‖ ^ 2 ∂μ) +
        ((n : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖A i (x (n - 1) ω) - y i‖ ^ 2 ∂μ) -
        (((n : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ) -
        (stepMargin A η / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖A i (x n ω) - y i‖ ^ 2 ∂μ) := by
    field_simp [hp_pos.ne']; ring
  dsimp only [z, x] at hexp_z1 h1 h2
  linarith

/-- Lemma 2.4: $O(1/n)$ convergence rate of the exact-data stochastic
heavy-ball iterates under the benchmark source condition $x^\dagger - x_0 = A^* \lambda^\dagger$:
$\mathbb{E}[\|x_n - x^\dagger\|^2] \le \frac{p M_0}{c_0 (n + 1)}$. -/
theorem exact_shbIter_rate [NeZero p] [MeasurableSpace Ω] {μ : Measure Ω}
    (hidx : IsUniformIIDSeq μ idx) (hη_pos : ∀ i, 0 < η i)
    (hη_lt : ∀ i, η i * ‖A i‖ ^ 2 < 1) (hsol : ∀ i, A i xDag = y i)
    (hsc : HasSourceCondition A x₀ xDag lamDag) (n : ℕ) :
    ∫ ω, ‖shbIter A y η x₀ idx n ω - xDag‖ ^ 2 ∂μ ≤
      ((p : ℝ) * (‖x₀ - xDag‖ ^ 2 +
        stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2)) /
        (stepMargin A η * ((n : ℝ) + 1)) := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  have hc0 : 0 < stepMargin A η := stepMargin_pos hη_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let x : ℕ → Ω → X := shbIter A y η x₀ idx
  let z : ℕ → Ω → X := shbAuxZ A y η x₀ idx
  let r : ℕ → Ω → ℝ := shbDualEnergy A y η x₀ idx lamDag
  let M₀ : ℝ := ‖x₀ - xDag‖ ^ 2 + stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2
  let V : ℕ → ℝ := fun k ↦
    (∫ ω, (‖z k ω - xDag‖ ^ 2 +
      ((k : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i (x (k - 1) ω) - y i‖ ^ 2) ∂μ) +
      stepMargin A η * ∫ ω, (r k ω + ((k : ℝ) / (p : ℝ)) * ‖x (k - 1) ω - xDag‖ ^ 2) ∂μ
  have hV_step : ∀ k : ℕ,
      (∫ ω, (‖z (k + 1) ω - xDag‖ ^ 2 +
        (((k : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i (x k ω) - y i‖ ^ 2) ∂μ) +
        stepMargin A η * ∫ ω, (r (k + 1) ω + (((k : ℝ) + 2) / (p : ℝ)) * ‖x k ω - xDag‖ ^ 2) ∂μ ≤
      V k := by
    intro k
    have hlem3 := shbAuxZ_dist_step_bound A y η x₀ xDag idx hidx hη_pos hη_lt hsol k
    have hlem2 := shbDualEnergy_step_bound A y η x₀ xDag lamDag idx hidx
      (fun i ↦ (hη_pos i).ne') hsol hsc k
    have hlem2_mul := mul_le_mul_of_nonneg_left hlem2 hc0.le
    have hcancel :
        stepMargin A η * ((1 / (p : ℝ)) * ∑ i : Fin p, η i * ∫ ω, ‖A i (x k ω) - y i‖ ^ 2 ∂μ) =
        (stepMargin A η / (p : ℝ)) * ∑ i : Fin p, η i * ∫ ω, ‖A i (x k ω) - y i‖ ^ 2 ∂μ := by
      ring
    dsimp only [V, z, x, r] at hlem3 hlem2_mul hcancel ⊢
    linarith
  have hV_mono : ∀ k : ℕ, V (k + 1) ≤ V k := by
    intro k
    have hint_r1 := integrable_shbDualEnergy (μ := μ) A y η x₀ lamDag idx hidx.measurable (k + 1)
    have hint_xk := integrable_norm_shbIter_sub_sq (μ := μ) A y η x₀ xDag hidx.measurable k
    have hcmp : ∫ ω, (r (k + 1) ω + (((k : ℝ) + 1) / (p : ℝ)) * ‖x k ω - xDag‖ ^ 2) ∂μ ≤
        ∫ ω, (r (k + 1) ω + (((k : ℝ) + 2) / (p : ℝ)) * ‖x k ω - xDag‖ ^ 2) ∂μ := by
      refine integral_mono (hint_r1.add (hint_xk.const_mul _))
        (hint_r1.add (hint_xk.const_mul _)) fun ω ↦ ?_
      have hnn : 0 ≤ ‖x k ω - xDag‖ ^ 2 := sq_nonneg _
      have hle : ((k : ℝ) + 1) / (p : ℝ) ≤ ((k : ℝ) + 2) / (p : ℝ) := by gcongr; linarith
      nlinarith
    have hmul_cmp := mul_le_mul_of_nonneg_left hcmp hc0.le
    have hk_step := hV_step k
    have hV1 : V (k + 1) =
        (∫ ω, (‖z (k + 1) ω - xDag‖ ^ 2 +
          (((k : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i (x k ω) - y i‖ ^ 2) ∂μ) +
          stepMargin A η *
            ∫ ω, (r (k + 1) ω + (((k : ℝ) + 1) / (p : ℝ)) * ‖x k ω - xDag‖ ^ 2) ∂μ := by
      dsimp only [V]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    linarith
  have hV_zero : V 0 = M₀ := by dsimp only [V, z, r, M₀]; simp
  have hV_le_M₀ : ∀ k : ℕ, V k ≤ M₀ := by
    intro k
    induction k with
    | zero => exact hV_zero.le
    | succ k ih => exact (hV_mono k).trans ih
  have hint_r1 := integrable_shbDualEnergy (μ := μ) A y η x₀ lamDag idx hidx.measurable (n + 1)
  have hint_xn := integrable_norm_shbIter_sub_sq (μ := μ) A y η x₀ xDag hidx.measurable n
  have hnonneg1 : 0 ≤ ∫ ω, (‖z (n + 1) ω - xDag‖ ^ 2 +
      (((n : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i (x n ω) - y i‖ ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ add_nonneg (sq_nonneg _)
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη_pos i).le (sq_nonneg _)))
  have hnonneg2 : 0 ≤ ∫ ω, r (n + 1) ω ∂μ :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (one_div_nonneg.mpr (hη_pos i).le) (sq_nonneg _)
  have hsplit : ∫ ω, (r (n + 1) ω + (((n : ℝ) + 2) / (p : ℝ)) * ‖x n ω - xDag‖ ^ 2) ∂μ =
      (∫ ω, r (n + 1) ω ∂μ) + (((n : ℝ) + 2) / (p : ℝ)) * ∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ := by
    rw [integral_add hint_r1 (hint_xn.const_mul _), integral_const_mul]
  have hbound_n2 :
      stepMargin A η * ((((n : ℝ) + 2) / (p : ℝ)) * ∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ) ≤ M₀ := by
    have h1 := (hV_step n).trans (hV_le_M₀ n)
    rw [hsplit] at h1
    nlinarith
  have hbound_n1 : (stepMargin A η * ((n : ℝ) + 1)) * (∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ) ≤
      (p : ℝ) * M₀ := by
    have hstep1 :
        stepMargin A η * ((((n : ℝ) + 1) / (p : ℝ)) * ∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ) ≤ M₀ := by
      calc
        stepMargin A η * ((((n : ℝ) + 1) / (p : ℝ)) * ∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ)
          ≤ stepMargin A η * ((((n : ℝ) + 2) / (p : ℝ)) * ∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ) := by
              gcongr; linarith
        _ ≤ M₀ := hbound_n2
    have hmul_p := mul_le_mul_of_nonneg_left hstep1 hp_pos.le
    calc
      (stepMargin A η * ((n : ℝ) + 1)) * (∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ)
        = (p : ℝ) *
            (stepMargin A η * ((((n : ℝ) + 1) / (p : ℝ)) * ∫ ω, ‖x n ω - xDag‖ ^ 2 ∂μ)) := by
            field_simp [hp_pos.ne']
      _ ≤ (p : ℝ) * M₀ := hmul_p
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  exact (le_div_iff₀' (mul_pos hc0 hn1_pos)).mpr hbound_n1

/-- Theorem 2.5 (`\label{SHB.thm}`, part 1): combined finite-horizon mean-square error bound for
the noisy stochastic heavy-ball iterates under the benchmark source condition:
$\mathbb{E}[\|x_n^\delta - x^\dagger\|^2] \le \frac{2 p M_0}{c_0 (n + 1)} +
\frac{2 \bar{\eta}}{c_0 p} n \delta^2$. -/
theorem noisy_shbIter_rate [NeZero p] [MeasurableSpace Ω] {μ : Measure Ω}
    (yδ : ∀ i : Fin p, Y i) (δ : Fin p → ℝ)
    (hidx : IsUniformIIDSeq μ idx) (hη_pos : ∀ i, 0 < η i)
    (hη_lt : ∀ i, η i * ‖A i‖ ^ 2 < 1) (hnoise : ∀ i, ‖yδ i - y i‖ ≤ δ i)
    (hsol : ∀ i, A i xDag = y i) (hsc : HasSourceCondition A x₀ xDag lamDag) (n : ℕ) :
    ∫ ω, ‖shbIter A yδ η x₀ idx n ω - xDag‖ ^ 2 ∂μ ≤
      (2 * (p : ℝ) * (‖x₀ - xDag‖ ^ 2 +
        stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2)) /
        (stepMargin A η * ((n : ℝ) + 1)) +
        (2 * maxStep η / (stepMargin A η * (p : ℝ))) * (n : ℝ) * totalNoise δ ^ 2 := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  have hsplit := integral_norm_sub_sq_le_two_mul
    (integrable_shbIter_diff_sq A yδ y η x₀ x₀ hidx.measurable n (μ := μ))
    (integrable_norm_shbIter_sub_sq A y η x₀ xDag hidx.measurable n)
    (integrable_norm_shbIter_sub_sq A yδ η x₀ xDag hidx.measurable n)
  have hstab := shbIter_sub_bound A y yδ η δ x₀ idx hidx hη_pos hη_lt hnoise n
  have hrate := exact_shbIter_rate A y η x₀ xDag lamDag idx hidx hη_pos hη_lt hsol hsc n
  have h1 : 2 * ((maxStep η / (stepMargin A η * (p : ℝ))) * (n : ℝ) * totalNoise δ ^ 2) =
      (2 * maxStep η / (stepMargin A η * (p : ℝ))) * (n : ℝ) * totalNoise δ ^ 2 := by ring
  have h2 : 2 * (((p : ℝ) * (‖x₀ - xDag‖ ^ 2 +
      stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2)) /
      (stepMargin A η * ((n : ℝ) + 1))) =
      (2 * (p : ℝ) * (‖x₀ - xDag‖ ^ 2 +
        stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2)) /
        (stepMargin A η * ((n : ℝ) + 1)) := by ring
  linarith

/-- Theorem 2.5 (`\label{SHB.thm}`, part 2): under the *a priori* stopping rule
$c_1 \delta^{-1} \le (n_\delta + 1) / p \le c_2 \delta^{-1}$ ($0 < c_1 \le c_2$), the noisy
stochastic heavy-ball method achieves the optimal $O(\delta)$ mean-square convergence rate
$\mathbb{E}[\|x_{n_\delta}^\delta - x^\dagger\|^2] \le C \delta$. -/
theorem noisy_shbIter_apriori_rate [NeZero p] [MeasurableSpace Ω] {μ : Measure Ω}
    (yδ : ∀ i : Fin p, Y i) (δ : Fin p → ℝ)
    (hidx : IsUniformIIDSeq μ idx) (hη_pos : ∀ i, 0 < η i)
    (hη_lt : ∀ i, η i * ‖A i‖ ^ 2 < 1) (hnoise : ∀ i, ‖yδ i - y i‖ ≤ δ i)
    (hsol : ∀ i, A i xDag = y i) (hsc : HasSourceCondition A x₀ xDag lamDag)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < totalNoise δ) {nδ : ℕ}
    (hrule : c₁ * (totalNoise δ)⁻¹ ≤ ((nδ : ℝ) + 1) / (p : ℝ) ∧
      ((nδ : ℝ) + 1) / (p : ℝ) ≤ c₂ * (totalNoise δ)⁻¹) :
    ∫ ω, ‖shbIter A yδ η x₀ idx nδ ω - xDag‖ ^ 2 ∂μ ≤
      ((2 * (‖x₀ - xDag‖ ^ 2 +
          stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2)) /
        (stepMargin A η * c₁) +
        (2 * maxStep η * c₂) / stepMargin A η) * totalNoise δ := by
  have hc0 : 0 < stepMargin A η := stepMargin_pos hη_lt
  have hη_max : 0 < maxStep η := maxStep_pos hη_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  set M₀ : ℝ := ‖x₀ - xDag‖ ^ 2 + stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamDag i‖ ^ 2
  have hM₀_nn : 0 ≤ M₀ :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg hc0.le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (one_div_nonneg.mpr (hη_pos i).le) (sq_nonneg _)))
  have hrate :=
    noisy_shbIter_rate A y η x₀ xDag lamDag idx yδ δ hidx hη_pos hη_lt hnoise hsol hsc nδ
  have hterm1 : (2 * (p : ℝ) * M₀) / (stepMargin A η * ((nδ : ℝ) + 1)) ≤
      ((2 * M₀) / (stepMargin A η * c₁)) * totalNoise δ := by
    have hlow : c₁ * (totalNoise δ)⁻¹ ≤ ((nδ : ℝ) + 1) / (p : ℝ) := hrule.1
    have hden_pos : 0 < stepMargin A η * ((nδ : ℝ) + 1) := mul_pos hc0 (by positivity)
    rw [div_le_iff₀ hden_pos]
    have hmul :
        (2 * M₀) / (stepMargin A η * c₁) * totalNoise δ * (stepMargin A η * ((nδ : ℝ) + 1)) =
        (2 * (p : ℝ) * M₀) * ((((nδ : ℝ) + 1) / (p : ℝ)) / (c₁ * (totalNoise δ)⁻¹)) := by
      field_simp [hc0.ne', hc₁.ne', hδ.ne', hp_pos.ne']
    rw [hmul]
    have hratio : 1 ≤ (((nδ : ℝ) + 1) / (p : ℝ)) / (c₁ * (totalNoise δ)⁻¹) :=
      (one_le_div (mul_pos hc₁ (inv_pos.mpr hδ))).mpr hlow
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ)) hM₀_nn]
  have hterm2 : (2 * maxStep η / (stepMargin A η * (p : ℝ))) * (nδ : ℝ) * totalNoise δ ^ 2 ≤
      ((2 * maxStep η * c₂) / stepMargin A η) * totalNoise δ := by
    have hn_le : (nδ : ℝ) / (p : ℝ) ≤ c₂ * (totalNoise δ)⁻¹ :=
      (div_le_div_of_nonneg_right (by linarith) hp_pos.le).trans hrule.2
    calc
      (2 * maxStep η / (stepMargin A η * (p : ℝ))) * (nδ : ℝ) * totalNoise δ ^ 2
        = ((2 * maxStep η) / stepMargin A η) * ((nδ : ℝ) / (p : ℝ)) * totalNoise δ ^ 2 := by ring
      _ ≤ ((2 * maxStep η) / stepMargin A η) * (c₂ * (totalNoise δ)⁻¹) * totalNoise δ ^ 2 := by
          gcongr
      _ = ((2 * maxStep η * c₂) / stepMargin A η) * totalNoise δ := by
          field_simp [hc0.ne', hδ.ne']
  dsimp only [M₀] at hterm1 hrate
  linarith

end ConvergenceRates

/-! ### Subsection 2.3: Strong Convergence Without Source Conditions -/

section ConvergenceNoSource
variable {p : ℕ} {Ω X : Type*} {Y : Fin p → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
  (A : ∀ i : Fin p, X →L[ℝ] Y i) (y : ∀ i : Fin p, Y i) (η : Fin p → ℝ) (x₀ xDag : X)
  (idx : ℕ → Ω → Fin p)

/-- Lemma 2.6: $O(1/n)$ convergence rate for the exact-data stochastic
heavy-ball sequence started at an approximate initial guess $\hat{x}_0$ satisfying
$x^\dagger - \hat{x}_0 = A^* \hat{\lambda}$. -/
theorem perturbed_shbIter_rate [NeZero p] [MeasurableSpace Ω] {μ : Measure Ω}
    (xHat₀ : X) (lamHat : PiLp 2 Y)
    (hidx : IsUniformIIDSeq μ idx) (hη_pos : ∀ i, 0 < η i)
    (hη_lt : ∀ i, η i * ‖A i‖ ^ 2 < 1) (hsol : ∀ i, A i xDag = y i)
    (hsc : HasSourceCondition A xHat₀ xDag lamHat) (n : ℕ) :
    ∫ ω, ‖shbIter A y η xHat₀ idx n ω - xDag‖ ^ 2 ∂μ ≤
      ((p : ℝ) * (‖xHat₀ - xDag‖ ^ 2 +
        stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamHat i‖ ^ 2)) /
        (stepMargin A η * ((n : ℝ) + 1)) :=
  exact_shbIter_rate A y η xHat₀ xDag lamHat idx hidx hη_pos hη_lt hsol hsc n

private theorem exact_shbAuxZ_init_stability [MeasurableSpace Ω] {μ : Measure Ω}
    (xHat₀ : X) (hidx : IsUniformIIDSeq μ idx)
    (hη_pos : ∀ i, 0 < η i) (hη_le : ∀ i, η i * ‖A i‖ ^ 2 ≤ 1) (n : ℕ) :
    ∫ ω, ‖shbAuxZ A y η x₀ idx n ω - shbAuxZ A y η xHat₀ idx n ω‖ ^ 2 ∂μ ≤
      ‖x₀ - xHat₀‖ ^ 2 := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  have hp_ne0 : NeZero p := hidx.neZero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let dz : ℕ → Ω → X := fun k ω ↦ shbAuxZ A y η x₀ idx k ω - shbAuxZ A y η xHat₀ idx k ω
  let dx : ℕ → Ω → X := fun k ω ↦ shbIter A y η x₀ idx k ω - shbIter A y η xHat₀ idx k ω
  let E : ℕ → ℝ := fun k ↦
    ∫ ω, (‖dz k ω‖ ^ 2 +
      ((k : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i (dx (k - 1) ω)‖ ^ 2) ∂μ
  have hdz_pt : ∀ (k : ℕ) (ω : Ω),
      ‖dz (k + 1) ω‖ ^ 2 ≤
        ‖dz k ω‖ ^ 2 + (k : ℝ) * η (idx k ω) * ‖A (idx k ω) (dx (k - 1) ω)‖ ^ 2 -
          ((k : ℝ) + 2 - η (idx k ω) * ‖A (idx k ω)‖ ^ 2) * η (idx k ω) *
            ‖A (idx k ω) (dx k ω)‖ ^ 2 := by
    intro k ω
    let i := idx k ω
    have hηi : 0 < η i := hη_pos i
    have hdz1 : dz (k + 1) ω = dz k ω - η i • (A i).adjoint (A i (dx k ω)) := by
      simp only [dz, dx, i, shbAuxZ_succ, map_sub]
      module
    have hadj_norm := norm_clm_adjoint_apply_sq_le (A i) (A i (dx k ω))
    have hdz_eq : dz k ω = dx k ω + (k : ℝ) • (dx k ω - dx (k - 1) ω) := by
      have h1 := shbAuxZ_eq_add_smul_sub A y η x₀ idx k ω
      have h2 := shbAuxZ_eq_add_smul_sub A y η xHat₀ idx k ω
      simp only [dz, dx, h1, h2]
      module
    have hinner_id : ⟪dz k ω, (A i).adjoint (A i (dx k ω))⟫_ℝ =
        ‖A i (dx k ω)‖ ^ 2 + (k : ℝ) * ⟪A i (dx k ω) - A i (dx (k - 1) ω), A i (dx k ω)⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right, hdz_eq, map_add, map_smul,
        map_sub (A i) (dx k ω), inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]
    have hpolar : ‖A i (dx k ω)‖ ^ 2 - ‖A i (dx (k - 1) ω)‖ ^ 2 ≤
        2 * ⟪A i (dx k ω) - A i (dx (k - 1) ω), A i (dx k ω)⟫_ℝ :=
      two_inner_sub_ge (A i (dx k ω)) (A i (dx (k - 1) ω))
    rw [hdz1, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hinner_id]
    have hmul_adj : η i ^ 2 * ‖(A i).adjoint (A i (dx k ω))‖ ^ 2 ≤
        η i ^ 2 * (‖A i‖ ^ 2 * ‖A i (dx k ω)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hadj_norm (sq_nonneg _)
    have hmul_polar : (k : ℝ) * η i * (‖A i (dx k ω)‖ ^ 2 - ‖A i (dx (k - 1) ω)‖ ^ 2) ≤
        (k : ℝ) * η i * (2 * ⟪A i (dx k ω) - A i (dx (k - 1) ω), A i (dx k ω)⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hpolar (by positivity)
    linarith
  have hE_mono : ∀ k : ℕ, E (k + 1) ≤ E k := by
    intro k
    let g : (Fin k → Fin p) → Fin p → ℝ := fun σ i ↦
      let σ' := shbPrefixTrunc (Nat.sub_le k 1) σ
      let dzk := shbAuxZFromPrefix A y η x₀ k σ - shbAuxZFromPrefix A y η xHat₀ k σ
      let dxk := shbIterFromPrefix A y η x₀ k σ - shbIterFromPrefix A y η xHat₀ k σ
      let dxkm1 :=
        shbIterFromPrefix A y η x₀ (k - 1) σ' - shbIterFromPrefix A y η xHat₀ (k - 1) σ'
      ‖dzk‖ ^ 2 + (k : ℝ) * η i * ‖A i dxkm1‖ ^ 2 -
        ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖A i dxk‖ ^ 2
    have hint_dz1 := integrable_shbAuxZ_diff_sq A y y η x₀ xHat₀ hidx.measurable (k + 1) (μ := μ)
    have hint_dz0 := integrable_shbAuxZ_diff_sq A y y η x₀ xHat₀ hidx.measurable k (μ := μ)
    have hint_dx0 : ∀ i : Fin p, Integrable (fun ω ↦ ‖A i (dx k ω)‖ ^ 2) μ := fun i ↦ by
      have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable k
        (fun σ ↦ ‖A i (shbIterFromPrefix A y η x₀ k σ - shbIterFromPrefix A y η xHat₀ k σ)‖ ^ 2)
      simpa only [dx, shbIter_eq_comp_shbPrefix] using h
    have hint_dxm1 : ∀ i : Fin p, Integrable (fun ω ↦ ‖A i (dx (k - 1) ω)‖ ^ 2) μ := fun i ↦ by
      have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable (k - 1)
        (fun σ ↦ ‖A i (shbIterFromPrefix A y η x₀ (k - 1) σ -
          shbIterFromPrefix A y η xHat₀ (k - 1) σ)‖ ^ 2)
      simpa only [dx, shbIter_eq_comp_shbPrefix] using h
    have hexp_dz1 : ∫ ω, ‖dz (k + 1) ω‖ ^ 2 ∂μ ≤
        (1 / (p : ℝ)) * ∑ i : Fin p, ∫ ω, g (shbPrefix idx k ω) i ∂μ := by
      refine integral_le_of_le_comp_shbPrefix_idx hidx hint_dz1 g fun ω ↦ ?_
      have h := hdz_pt k ω
      simpa only [g, dz, dx, shbAuxZ_eq_comp_shbPrefix, shbIter_eq_comp_shbPrefix,
        shbPrefixTrunc_shbPrefix] using h
    have hg_int : ∀ i : Fin p, ∫ ω, g (shbPrefix idx k ω) i ∂μ =
        (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
          (k : ℝ) * η i * (∫ ω, ‖A i (dx (k - 1) ω)‖ ^ 2 ∂μ) -
          ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * (∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ) := by
      intro i
      have hfn : (fun ω ↦ g (shbPrefix idx k ω) i) =
          fun ω ↦ ‖dz k ω‖ ^ 2 + (k : ℝ) * η i * ‖A i (dx (k - 1) ω)‖ ^ 2 -
            ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖A i (dx k ω)‖ ^ 2 := by
        ext ω
        simp only [g, dz, dx, shbAuxZ_eq_comp_shbPrefix, shbIter_eq_comp_shbPrefix,
          shbPrefixTrunc_shbPrefix]
      rw [hfn,
        integral_sub (f := fun ω ↦ ‖dz k ω‖ ^ 2 + (k : ℝ) * η i * ‖A i (dx (k - 1) ω)‖ ^ 2)
          (g := fun ω ↦ ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i * ‖A i (dx k ω)‖ ^ 2)
          (hint_dz0.add ((hint_dxm1 i).const_mul ((k : ℝ) * η i)))
          ((hint_dx0 i).const_mul (((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * η i)),
        integral_add hint_dz0 ((hint_dxm1 i).const_mul ((k : ℝ) * η i)),
        integral_const_mul, integral_const_mul]
    have hsum_g : ∑ i : Fin p, ∫ ω, g (shbPrefix idx k ω) i ∂μ ≤
        (p : ℝ) * (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
          (k : ℝ) * ∑ i : Fin p, η i * (∫ ω, ‖A i (dx (k - 1) ω)‖ ^ 2 ∂μ) -
          ((k : ℝ) + 1) * ∑ i : Fin p, η i * (∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ) := by
      calc
        ∑ i : Fin p, ∫ ω, g (shbPrefix idx k ω) i ∂μ
          = ∑ i : Fin p, ((∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
              (k : ℝ) * (η i * ∫ ω, ‖A i (dx (k - 1) ω)‖ ^ 2 ∂μ) -
              ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * (η i * ∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hg_int i]; ring
        _ ≤ ∑ i : Fin p, ((∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
              (k : ℝ) * (η i * ∫ ω, ‖A i (dx (k - 1) ω)‖ ^ 2 ∂μ) -
              ((k : ℝ) + 1) * (η i * ∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hnn : 0 ≤ η i * ∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ :=
              mul_nonneg (hη_pos i).le (integral_nonneg fun ω ↦ sq_nonneg _)
            have hmul : ((k : ℝ) + 1) * (η i * ∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ) ≤
                ((k : ℝ) + 2 - η i * ‖A i‖ ^ 2) * (η i * ∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ) := by
              gcongr; linarith [hη_le i]
            linarith
        _ = (p : ℝ) * (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
              (k : ℝ) * ∑ i : Fin p, η i * (∫ ω, ‖A i (dx (k - 1) ω)‖ ^ 2 ∂μ) -
              ((k : ℝ) + 1) * ∑ i : Fin p, η i * (∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hE_k : E k = (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
        ((k : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * ∫ ω, ‖A i (dx (k - 1) ω)‖ ^ 2 ∂μ := by
      dsimp only [E]
      rw [integral_add (f := fun ω ↦ ‖dz k ω‖ ^ 2)
          (g := fun ω ↦ ((k : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i (dx (k - 1) ω)‖ ^ 2)
          hint_dz0 ((integrable_finset_sum_univ fun i ↦
            (hint_dxm1 i).const_mul (η i)).const_mul ((k : ℝ) / (p : ℝ))),
        integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hint_dxm1 i).const_mul (η i)]
      simp only [integral_const_mul]
    have hE_k1 : E (k + 1) = (∫ ω, ‖dz (k + 1) ω‖ ^ 2 ∂μ) +
        (((k : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * ∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ := by
      dsimp only [E]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      rw [integral_add (f := fun ω ↦ ‖dz (k + 1) ω‖ ^ 2)
          (g := fun ω ↦ (((k : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i (dx k ω)‖ ^ 2)
          hint_dz1 ((integrable_finset_sum_univ fun i ↦
            (hint_dx0 i).const_mul (η i)).const_mul (((k : ℝ) + 1) / (p : ℝ))),
        integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hint_dx0 i).const_mul (η i)]
      simp only [integral_const_mul]
    rw [hE_k1, hE_k]
    have h1 := mul_le_mul_of_nonneg_left hsum_g (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    have h2 : (1 / (p : ℝ)) * ((p : ℝ) * (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
        (k : ℝ) * ∑ i : Fin p, η i * (∫ ω, ‖A i (dx (k - 1) ω)‖ ^ 2 ∂μ) -
        ((k : ℝ) + 1) * ∑ i : Fin p, η i * (∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ)) =
        (∫ ω, ‖dz k ω‖ ^ 2 ∂μ) +
          ((k : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖A i (dx (k - 1) ω)‖ ^ 2 ∂μ) -
          (((k : ℝ) + 1) / (p : ℝ)) * ∑ i : Fin p, η i * (∫ ω, ‖A i (dx k ω)‖ ^ 2 ∂μ) := by
      field_simp [hp_pos.ne']
    linarith
  have hE_zero : E 0 = ‖x₀ - xHat₀‖ ^ 2 := by dsimp only [E, dz]; simp
  have hE_le : ∀ k : ℕ, E k ≤ ‖x₀ - xHat₀‖ ^ 2 := by
    intro k
    induction k with
    | zero => exact hE_zero.le
    | succ k ih => exact (hE_mono k).trans ih
  have hint_E : Integrable (fun ω ↦
      ‖dz n ω‖ ^ 2 + ((n : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i (dx (n - 1) ω)‖ ^ 2) μ := by
    refine (integrable_shbAuxZ_diff_sq A y y η x₀ xHat₀ hidx.measurable n (μ := μ)).add
      ((integrable_finset_sum_univ fun i ↦ ?_).const_mul _)
    have h := integrable_comp_shbPrefix (μ := μ) (E := ℝ) hidx.measurable (n - 1)
      (fun σ ↦ ‖A i (shbIterFromPrefix A y η x₀ (n - 1) σ -
        shbIterFromPrefix A y η xHat₀ (n - 1) σ)‖ ^ 2)
    simpa only [dx, shbIter_eq_comp_shbPrefix] using h.const_mul (η i)
  have hdz_le_E : ∫ ω, ‖dz n ω‖ ^ 2 ∂μ ≤ E n := by
    refine integral_mono (integrable_shbAuxZ_diff_sq A y y η x₀ xHat₀ hidx.measurable n (μ := μ))
      hint_E fun ω ↦ ?_
    have hnn : 0 ≤ ((n : ℝ) / (p : ℝ)) * ∑ i : Fin p, η i * ‖A i (dx (n - 1) ω)‖ ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη_pos i).le (sq_nonneg _))
    linarith
  exact hdz_le_E.trans (hE_le n)

/-- Lemma 2.7 (`\label{IMA.lem1.3}`, equation (2.23)): non-expansiveness in mean square of the
exact-data stochastic heavy-ball iterates with respect to the initial guess:
$\mathbb{E}[\|x_n - \hat{x}_n\|^2] \le \|x_0 - \hat{x}_0\|^2$. -/
theorem exact_shbIter_init_stability [MeasurableSpace Ω] {μ : Measure Ω}
    (xHat₀ : X) (hidx : IsUniformIIDSeq μ idx)
    (hη_pos : ∀ i, 0 < η i) (hη_le : ∀ i, η i * ‖A i‖ ^ 2 ≤ 1) (n : ℕ) :
    ∫ ω, ‖shbIter A y η x₀ idx n ω - shbIter A y η xHat₀ idx n ω‖ ^ 2 ∂μ ≤
      ‖x₀ - xHat₀‖ ^ 2 := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  induction n with
  | zero => simp
  | succ n ih =>
    have havg : ∀ ω,
        shbIter A y η x₀ idx (n + 1) ω - shbIter A y η xHat₀ idx (n + 1) ω =
          (((n : ℝ) + 1) / ((n : ℝ) + 2)) •
              (shbIter A y η x₀ idx n ω - shbIter A y η xHat₀ idx n ω) +
            (1 / ((n : ℝ) + 2)) •
              (shbAuxZ A y η x₀ idx (n + 1) ω - shbAuxZ A y η xHat₀ idx (n + 1) ω) := fun ω ↦ by
      rw [shbIter_succ_eq_moving_avg A y η x₀ idx n ω,
        shbIter_succ_eq_moving_avg A y η xHat₀ idx n ω, smul_sub, smul_sub]
      abel_nf
    have hint_mono := integral_moving_avg_norm_sq_le n havg
      (integrable_shbIter_diff_sq A y y η x₀ xHat₀ hidx.measurable (n + 1) (μ := μ))
      (integrable_shbIter_diff_sq A y y η x₀ xHat₀ hidx.measurable n (μ := μ))
      (integrable_shbAuxZ_diff_sq A y y η x₀ xHat₀ hidx.measurable (n + 1) (μ := μ))
    have hdz1 := exact_shbAuxZ_init_stability A y η x₀ idx xHat₀ hidx hη_pos hη_le (n + 1)
    have ha_nn : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
    have hb_nn : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
    have hab : (((n : ℝ) + 1) / ((n : ℝ) + 2)) * ‖x₀ - xHat₀‖ ^ 2 +
        (1 / ((n : ℝ) + 2)) * ‖x₀ - xHat₀‖ ^ 2 = ‖x₀ - xHat₀‖ ^ 2 := by
      have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hne]; ring
    nlinarith

/-- Theorem 2.8: strong mean-square convergence
$\lim_{n \to \infty} \mathbb{E}[\|x_n - x^\dagger\|^2] = 0$ of the exact-data stochastic
heavy-ball method to the $x_0$-minimal norm solution $x^\dagger$ without any source condition. -/
theorem tendsto_exact_shbIter_mse [MeasurableSpace Ω] {μ : Measure Ω}
    (hidx : IsUniformIIDSeq μ idx) (hη_pos : ∀ i, 0 < η i)
    (hη_lt : ∀ i, η i * ‖A i‖ ^ 2 < 1) (hDag : IsMinimalNormSolution A y x₀ xDag) :
    Tendsto (fun n ↦ ∫ ω, ‖shbIter A y η x₀ idx n ω - xDag‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  have hp_ne0 : NeZero p := hidx.neZero
  have hc0 : 0 < stepMargin A η := stepMargin_pos hη_lt
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₁ : ℝ := √(ε / 4)
  have hε₁_pos : 0 < ε₁ := Real.sqrt_pos.mpr (by positivity)
  have hε₁_sq : ε₁ ^ 2 = ε / 4 := Real.sq_sqrt (by positivity)
  obtain ⟨xHat₀, lamHat, hxHat₀_dist, hxHat₀_sc⟩ := hDag.exists_approx_adjoint_range hε₁_pos
  have hsc : HasSourceCondition A xHat₀ xDag lamHat :=
    (hasSourceCondition_def A xHat₀ xDag lamHat).mpr hxHat₀_sc
  set C : ℝ := ((p : ℝ) * (‖xHat₀ - xDag‖ ^ 2 +
    stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamHat i‖ ^ 2)) / stepMargin A η
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    refine div_nonneg (mul_nonneg (Nat.cast_nonneg p) (add_nonneg (sq_nonneg _)
      (mul_nonneg hc0.le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (one_div_nonneg.mpr (hη_pos i).le) (sq_nonneg _))))) hc0.le
  have htend_inv : Tendsto (fun n : ℕ ↦ 2 * (C / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ 2 * C * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (2 * C * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
    simpa [div_eq_mul_inv, mul_assoc] using h2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_inv) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmse_nn : 0 ≤ ∫ ω, ‖shbIter A y η x₀ idx n ω - xDag‖ ^ 2 ∂μ :=
    integral_nonneg fun ω ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hmse_nn]
  have hsplit := integral_norm_sub_sq_le_two_mul
    (integrable_shbIter_diff_sq A y y η x₀ xHat₀ hidx.measurable n (μ := μ))
    (integrable_norm_shbIter_sub_sq A y η xHat₀ xDag hidx.measurable n)
    (integrable_norm_shbIter_sub_sq A y η x₀ xDag hidx.measurable n)
  have hstab : ∫ ω, ‖shbIter A y η x₀ idx n ω - shbIter A y η xHat₀ idx n ω‖ ^ 2 ∂μ ≤ ε₁ ^ 2 := by
    have h := exact_shbIter_init_stability A y η x₀ idx xHat₀ hidx hη_pos
      (fun i ↦ (hη_lt i).le) n
    have hsq : ‖x₀ - xHat₀‖ ^ 2 ≤ ε₁ ^ 2 := by gcongr
    exact h.trans hsq
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have hpert : ∫ ω, ‖shbIter A y η xHat₀ idx n ω - xDag‖ ^ 2 ∂μ ≤ C / ((n : ℝ) + 1) := by
    have h := perturbed_shbIter_rate A y η xDag idx xHat₀ lamHat hidx hη_pos hη_lt hDag.solves
      hsc n
    have heq : ((p : ℝ) * (‖xHat₀ - xDag‖ ^ 2 +
        stepMargin A η * ∑ i : Fin p, (1 / η i) * ‖lamHat i‖ ^ 2)) /
        (stepMargin A η * ((n : ℝ) + 1)) = C / ((n : ℝ) + 1) := by
      dsimp only [C]; field_simp [hc0.ne', hn1_pos.ne']
    rwa [heq] at h
  have hN_n := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg zero_le_two (div_nonneg hC_nn hn1_pos.le))]
    at hN_n
  linarith

/-- Theorem 2.9: regularization convergence of the noisy stochastic heavy-ball
method along any filter `l` as $n(t) \to \infty$ and $\delta(t)^2 n(t) \to 0$:
$\mathbb{E}[\|x_{n(t)}^{\delta(t)} - x^\dagger\|^2] \to 0$. -/
theorem tendsto_noisy_shbIter_mse {ι : Type*} {l : Filter ι} [MeasurableSpace Ω] {μ : Measure Ω}
    (hidx : IsUniformIIDSeq μ idx) (hη_pos : ∀ i, 0 < η i)
    (hη_lt : ∀ i, η i * ‖A i‖ ^ 2 < 1) (hDag : IsMinimalNormSolution A y x₀ xDag)
    (yδ : ι → ∀ i : Fin p, Y i) (δ : ι → Fin p → ℝ)
    (hnoise : ∀ t i, ‖yδ t i - y i‖ ≤ δ t i)
    (n : ι → ℕ) (hn : Tendsto n l atTop)
    (hδn : Tendsto (fun t ↦ totalNoise (δ t) ^ 2 * (n t : ℝ)) l (𝓝 0)) :
    Tendsto (fun t ↦ ∫ ω, ‖shbIter A (yδ t) η x₀ idx (n t) ω - xDag‖ ^ 2 ∂μ) l (𝓝 0) := by
  have hprob : IsProbabilityMeasure μ := hidx.isProbabilityMeasure
  have hp_ne0 : NeZero p := hidx.neZero
  let K : ℝ := 2 * maxStep η / (stepMargin A η * (p : ℝ))
  have hub : ∀ t : ι,
      ∫ ω, ‖shbIter A (yδ t) η x₀ idx (n t) ω - xDag‖ ^ 2 ∂μ ≤
        K * (totalNoise (δ t) ^ 2 * (n t : ℝ)) +
          2 * ∫ ω, ‖shbIter A y η x₀ idx (n t) ω - xDag‖ ^ 2 ∂μ := by
    intro t
    have hsplit := integral_norm_sub_sq_le_two_mul
      (integrable_shbIter_diff_sq A (yδ t) y η x₀ x₀ hidx.measurable (n t) (μ := μ))
      (integrable_norm_shbIter_sub_sq A y η x₀ xDag hidx.measurable (n t))
      (integrable_norm_shbIter_sub_sq A (yδ t) η x₀ xDag hidx.measurable (n t))
    have hstab := shbIter_sub_bound A y (yδ t) η (δ t) x₀ idx hidx hη_pos hη_lt (hnoise t) (n t)
    have hstab_eq :
        2 * (maxStep η / (stepMargin A η * (p : ℝ)) * (n t : ℝ) * totalNoise (δ t) ^ 2) =
          K * (totalNoise (δ t) ^ 2 * (n t : ℝ)) := by
      dsimp only [K]; ring
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun t ↦ integral_nonneg fun ω ↦ sq_nonneg _) hub
  have h1 := (tendsto_const_nhds (x := K)).mul hδn
  have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul
    ((tendsto_exact_shbIter_mse A y η x₀ xDag idx hidx hη_pos hη_lt hDag).comp hn)
  simpa only [mul_zero, add_zero, Function.comp_def] using h1.add h2

end ConvergenceNoSource

end Papers.arxiv_2406_16814
