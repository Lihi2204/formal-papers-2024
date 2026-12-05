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

public import Papers.arxiv_2410_05545.FedProxNonConvex
public import Papers.arxiv_2410_05545.FedProxStronglyConvex
public import Papers.arxiv_2410_05545.PerturbedFedNonConvex
public import Papers.arxiv_2410_05545.PerturbedFedStronglyConvex
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Section 5 Theoretical Comparisons, Complexity Bounds, and Joint Witness

Formalization of Section 5 theoretical discussions of Emanuel Buttaci and Giuseppe Carlo
Calafiore, *"Aiding Global Convergence in Federated Learning via Local Perturbation and Mutual
Similarity Information"* (`arXiv:2410.05545v1`, `main.tex` L373–400), together with a concrete
intended-domain joint non-vacuity witness on a noisy, heterogeneous 2-client 2D network, proved
under standard Lean axioms.

## Main declarations
- `contractionRateComparison_le`, `contractionRateComparison_strict`,
  `contractionRateComparison_eq_fedavg`: Section 5 strongly convex contraction rate comparison
  between Algorithm 1, FedAvg, and FedProx (`eq:contraction_rate_upper_bound_comparison`).
- `fedProxEpsRounds`, `fedProx_nonconvex_eps_complexity`, `perturbedEpsRounds`,
  `perturbed_nonconvex_eps_complexity`: Section 5 nonconvex `ε`-accuracy round complexity bounds.
- `joint_convergence_witness_noisy_heterogeneous`: concrete noisy (`σ = 1`), heterogeneous
  (`0 < Γ`) 2-client 2D network (`C = 2, D = 2, E = 1, T = 1`) jointly verifying and
  instantiating Theorems 1–4 with strict contraction dominance.
-/

public section

namespace Papers.arxiv_2410_05545

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Finset PaperLib.Optimization.FirstOrder

/-! ### 1. Section 5 Strongly Convex Contraction Rate Comparison -/

section ContractionComparison

/-- **Section 5 contraction rate comparison** (`main.tex` L382–385,
`eq:contraction_rate_upper_bound_comparison`): for `0 < β ≤ 1`, `0 ≤ α`, `0 < μ ≤ L`, and
`t : ℕ`, Algorithm 1 contracts at least as fast as FedAvg, which contracts at least as fast as
FedProx: `(1 - μ / ((β + 2) L))^t ≤ (1 - μ / (3 L))^t ≤ (1 - μ / (3 (α + L)))^t`. -/
theorem contractionRateComparison_le {β α μ L : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hα : 0 ≤ α)
    (hμ0 : 0 < μ) (hμL : μ ≤ L) (t : ℕ) :
    (1 - μ / ((β + 2) * L)) ^ t ≤ (1 - μ / (3 * L)) ^ t ∧
      (1 - μ / (3 * L)) ^ t ≤ (1 - μ / (3 * (α + L))) ^ t := by
  have hL0 : 0 < L := lt_of_lt_of_le hμ0 hμL
  have hden1 : 0 < (β + 2) * L := by positivity
  have hden2 : (β + 2) * L ≤ 3 * L := by nlinarith only [hβ1, hL0]
  have hden3 : 3 * L ≤ 3 * (α + L) := by nlinarith only [hα]
  have hbase1 : 0 ≤ 1 - μ / ((β + 2) * L) := by
    have hdiv : μ / ((β + 2) * L) ≤ 1 :=
      (div_le_one hden1).mpr (by nlinarith only [hβ0, hL0, hμL])
    linarith only [hdiv]
  have h12 : 1 - μ / ((β + 2) * L) ≤ 1 - μ / (3 * L) := by
    have hdiv := div_le_div_of_nonneg_left hμ0.le hden1 hden2
    linarith only [hdiv]
  have h23 : 1 - μ / (3 * L) ≤ 1 - μ / (3 * (α + L)) := by
    have hdiv := div_le_div_of_nonneg_left hμ0.le (by positivity : 0 < 3 * L) hden3
    linarith only [hdiv]
  have hbase2 : 0 ≤ 1 - μ / (3 * L) := hbase1.trans h12
  exact ⟨pow_le_pow_left₀ hbase1 h12 t, pow_le_pow_left₀ hbase2 h23 t⟩

/-- **Strict contraction rate comparison** (`main.tex` L386): for `0 < β < 1`, `0 < α`,
`0 < μ ≤ L`, and `1 ≤ t`, Algorithm 1 strictly outperforms FedAvg, which strictly outperforms
FedProx in per-round contraction factor. -/
theorem contractionRateComparison_strict {β α μ L : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα : 0 < α) (hμ0 : 0 < μ) (hμL : μ ≤ L) {t : ℕ} (ht : 1 ≤ t) :
    (1 - μ / ((β + 2) * L)) ^ t < (1 - μ / (3 * L)) ^ t ∧
      (1 - μ / (3 * L)) ^ t < (1 - μ / (3 * (α + L))) ^ t := by
  have hL0 : 0 < L := lt_of_lt_of_le hμ0 hμL
  have hden1 : 0 < (β + 2) * L := by positivity
  have hden2 : (β + 2) * L < 3 * L := by nlinarith only [hβ1, hL0]
  have hden3 : 3 * L < 3 * (α + L) := by nlinarith only [hα]
  have hbase1 : 0 ≤ 1 - μ / ((β + 2) * L) := by
    have hdiv : μ / ((β + 2) * L) ≤ 1 :=
      (div_le_one hden1).mpr (by nlinarith only [hβ0, hL0, hμL])
    linarith only [hdiv]
  have h12 : 1 - μ / ((β + 2) * L) < 1 - μ / (3 * L) := by
    have hdiv := div_lt_div_of_pos_left hμ0 hden1 hden2
    linarith only [hdiv]
  have h23 : 1 - μ / (3 * L) < 1 - μ / (3 * (α + L)) := by
    have hdiv := div_lt_div_of_pos_left hμ0 (by positivity : 0 < 3 * L) hden3
    linarith only [hdiv]
  have hbase2 : 0 ≤ 1 - μ / (3 * L) := hbase1.trans h12.le
  have ht0 : t ≠ 0 := by omega
  exact ⟨pow_lt_pow_left₀ h12 hbase1 ht0, pow_lt_pow_left₀ h23 hbase2 ht0⟩

/-- **FedAvg base case** (`main.tex` L386): when `β = 1` and `α = 0`, all three contraction
factors coincide with `(1 - μ / (3 L))^t`. -/
theorem contractionRateComparison_eq_fedavg {β α μ L : ℝ} (hβ : β = 1) (hα : α = 0)
    (t : ℕ) :
    (1 - μ / ((β + 2) * L)) ^ t = (1 - μ / (3 * L)) ^ t ∧
      (1 - μ / (3 * (α + L))) ^ t = (1 - μ / (3 * L)) ^ t := by
  subst hβ hα
  exact ⟨by norm_num, by norm_num⟩

end ContractionComparison

/-! ### 2. Section 5 Nonconvex `ε`-Accuracy Iteration Complexity -/

section NonconvexComplexity

variable {Ω Ξ : Type*}

/-- Explicit round threshold `T_ε` for FedProx to achieve `ε`-accuracy in the nonconvex regime
(`main.tex` L393, `sec:nonconvex_scenario_discussion`), matching the 5 positive complexity
contributions scaled by `25` from splitting `ε = 5 * (ε / 5)`. -/
noncomputable def fedProxEpsRounds (α L Δ S σ G ε : ℝ) (E : ℕ) : ℝ :=
  let Lα := α + L
  25 * (64 * Lα ^ 2 * Δ ^ 2 / ((E : ℝ) * ε ^ 2) +
    L ^ 2 * S ^ 2 * σ ^ 4 / (Lα ^ 2 * (E : ℝ) * ε ^ 2) +
    α ^ 2 * (E : ℝ) ^ 3 * G ^ 4 / (Lα ^ 2 * ε ^ 2) +
    2 * L ^ 2 * (E : ℝ) * G ^ 2 / (Lα ^ 2 * ε) +
    (α ^ 2 * L * Real.sqrt (E : ℝ) * G ^ 2 / (16 * Lα ^ 3)) ^ ((2 : ℝ) / 3) /
      ε ^ ((2 : ℝ) / 3))

theorem fedProxEpsRounds_def (α L Δ S σ G ε : ℝ) (E : ℕ) :
    fedProxEpsRounds α L Δ S σ G ε E =
      let Lα := α + L
      25 * (64 * Lα ^ 2 * Δ ^ 2 / ((E : ℝ) * ε ^ 2) +
        L ^ 2 * S ^ 2 * σ ^ 4 / (Lα ^ 2 * (E : ℝ) * ε ^ 2) +
        α ^ 2 * (E : ℝ) ^ 3 * G ^ 4 / (Lα ^ 2 * ε ^ 2) +
        2 * L ^ 2 * (E : ℝ) * G ^ 2 / (Lα ^ 2 * ε) +
        (α ^ 2 * L * Real.sqrt (E : ℝ) * G ^ 2 / (16 * Lα ^ 3)) ^ ((2 : ℝ) / 3) /
          ε ^ ((2 : ℝ) / 3)) := by rfl

/-- Explicit round threshold `T_ε` for Algorithm 1 to achieve `ε`-accuracy in the nonconvex
regime (`main.tex` L397, `sec:nonconvex_scenario_discussion`), matching the 3 positive complexity
contributions scaled by `9` from splitting `ε = 3 * (ε / 3)`. -/
noncomputable def perturbedEpsRounds (β L Δ S σ G ε : ℝ) (E : ℕ) : ℝ :=
  let A_coeff := 4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2
  9 * (16 * L ^ 2 * Δ ^ 2 / ((E : ℝ) * ε ^ 2) +
    S ^ 2 * σ ^ 4 / (4 * (E : ℝ) * ε ^ 2) +
    (E : ℝ) * G ^ 2 * A_coeff / ε)

theorem perturbedEpsRounds_def (β L Δ S σ G ε : ℝ) (E : ℕ) :
    perturbedEpsRounds β L Δ S σ G ε E =
      let A_coeff := 4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2
      9 * (16 * L ^ 2 * Δ ^ 2 / ((E : ℝ) * ε ^ 2) +
        S ^ 2 * σ ^ 4 / (4 * (E : ℝ) * ε ^ 2) +
        (E : ℝ) * G ^ 2 * A_coeff / ε) := by rfl

private theorem div_sqrt_le_of_sq_div_le {k c T ε : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hε : 0 < ε) (hle : k ^ 2 * (c ^ 2 / ε ^ 2) ≤ T) :
    (1 / Real.sqrt T) * c ≤ ε / k := by
  have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hsq : (k * c) ^ 2 ≤ (ε * Real.sqrt T) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ε)
    have h1 : k ^ 2 * (c ^ 2 / ε ^ 2) * ε ^ 2 = (k * c) ^ 2 := by
      field_simp [hε.ne']
    have h2 : T * ε ^ 2 = (ε * Real.sqrt T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT.le]; ring
    linarith only [hmul, h1, h2]
  have hle' : k * c ≤ ε * Real.sqrt T :=
    (abs_le_of_sq_le_sq' hsq (mul_nonneg hε.le hsqT.le)).2
  rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hsqT hk]
  linarith only [hle']

private theorem div_le_of_mul_div_le {k c T ε : ℝ} (hk : 1 ≤ k) (hc : 0 ≤ c) (hT : 0 < T)
    (hε : 0 < ε) (hle : k ^ 2 * (c / ε) ≤ T) : c / T ≤ ε / k := by
  have h1 : k * (c / ε) ≤ T := by
    have hk_le : k ≤ k ^ 2 := by nlinarith only [hk]
    have hmul := mul_le_mul_of_nonneg_right hk_le (div_nonneg hc hε.le)
    exact hmul.trans hle
  have hk0 : 0 < k := by linarith only [hk]
  rw [div_le_div_iff₀ hT hk0]
  have hmul := mul_le_mul_of_nonneg_right h1 hε.le
  rw [mul_assoc, div_mul_cancel₀ _ hε.ne'] at hmul
  linarith only [hmul]

private theorem div_rpow_three_halves_le {c T ε : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (hε : 0 < ε)
    (hle : 25 * (c ^ ((2 : ℝ) / 3) / ε ^ ((2 : ℝ) / 3)) ≤ T) :
    c / (T ^ ((3 : ℝ) / 2)) ≤ ε / 5 := by
  have h5_le : (5 : ℝ) ^ ((2 : ℝ) / 3) ≤ 25 := by
    have h1 : (5 : ℝ) ^ ((2 : ℝ) / 3) ≤ (5 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h1
    linarith only [h1]
  have hbase_nn : 0 ≤ 5 * c / ε := by positivity
  have hrhs_nn : 0 ≤ c ^ ((2 : ℝ) / 3) / ε ^ ((2 : ℝ) / 3) := by positivity
  have hpow23 : (5 * c / ε) ^ ((2 : ℝ) / 3) ≤ T := by
    rw [show 5 * c / ε = 5 * (c / ε) by ring, Real.mul_rpow (by norm_num) (div_nonneg hc hε.le),
      Real.div_rpow hc hε.le]
    exact (mul_le_mul_of_nonneg_right h5_le hrhs_nn).trans hle
  have hpow32 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hpow23
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [← Real.rpow_mul hbase_nn, show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num, Real.rpow_one]
    at hpow32
  have hT32 : 0 < T ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hT _
  rw [div_le_div_iff₀ hT32 (by norm_num : (0 : ℝ) < 5)]
  have hmul := mul_le_mul_of_nonneg_right hpow32 hε.le
  rw [div_mul_cancel₀ _ hε.ne'] at hmul
  linarith only [hmul]

/-- **Section 5 nonconvex `ε`-accuracy complexity for FedProx** (`main.tex` L393):
whenever `T ≥ 1` and `(T : ℝ) ≥ fedProxEpsRounds α L Δ S σ G ε E`, Theorem 2 yields expected
squared gradient norm `≤ ε`. -/
theorem fedProx_nonconvex_eps_complexity [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {D C : ℕ} {α L G σ f_inf ε : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hε : 0 < ε) {T E : ℕ} (hT : 1 ≤ T) (hE : 1 ≤ E)
    {p : Fin C → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin C, p i = 1)
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_inf : ∀ w, f_inf ≤ globalObj p f w) (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ t' < T, ∀ k' < E, ∀ i w, ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ t' < T, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ)
    (h_var : ∀ t' < T, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' < T, ∀ k' < E, ∀ i, Integrable (fun ω ↦ ‖g i (fedProxLocal p α
      (fun _ ↦ (2 * (α + L) * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ t' k' i ω)
      (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' < T, ∀ k' < E, ∀ i, ∫ ω, ‖g i (fedProxLocal p α
      (fun _ ↦ (2 * (α + L) * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ t' k' i ω)
      (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2)
    (hT_ge : fedProxEpsRounds α L (globalObj p f w0 - f_inf) (weightSqSum p) σ G ε E ≤ (T : ℝ)) :
    let Lα := α + L
    let γ : ℕ → ℝ := fun _ ↦ (2 * Lα * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹
    ∫ z : Ω × (Fin T × Fin E),
        ‖gradient (globalObj p f) (fedProxAvg p α γ E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
        ∂(ℙ.prod (uniformPairMeasure T E)) ≤ ε := by
  intro Lα γ
  have hthm := theorem_convergence_fedprox_nonconvex hα hL hT hE hp hsum hf_sm hf_inf w0
    hg_meas hξ_meas hξ_indep h_unbiased h_int_g h_var hg_L2 hG
  dsimp only at hthm
  set Δ := globalObj p f w0 - f_inf
  set S := weightSqSum p
  have hLα : 0 < Lα := add_pos hα hL
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE32 : ((E : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (E : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((E : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hE_pos.le,
      show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have h5sq : (5 : ℝ) ^ 2 = 25 := by norm_num
  set c1 := 8 * Lα * Δ / Real.sqrt (E : ℝ)
  set c2 := L * S * σ ^ 2 / (Lα * Real.sqrt (E : ℝ))
  set c3 := α * ((E : ℝ) ^ ((3 : ℝ) / 2)) * G ^ 2 / Lα
  set c4 := 2 * L ^ 2 * (E : ℝ) * G ^ 2 / Lα ^ 2
  set c5 := α ^ 2 * L * Real.sqrt (E : ℝ) * G ^ 2 / (16 * Lα ^ 3)
  have hc4_nn : 0 ≤ c4 := by dsimp only [c4]; positivity
  have hc5_nn : 0 ≤ c5 := by dsimp only [c5]; positivity
  have ht1_eq : c1 ^ 2 / ε ^ 2 = 64 * Lα ^ 2 * Δ ^ 2 / ((E : ℝ) * ε ^ 2) := by
    dsimp only [c1]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hE_pos.le]; ring
  have ht2_eq : c2 ^ 2 / ε ^ 2 = L ^ 2 * S ^ 2 * σ ^ 4 / (Lα ^ 2 * (E : ℝ) * ε ^ 2) := by
    dsimp only [c2]; rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hE_pos.le, div_div]; ring
  have ht3_eq : c3 ^ 2 / ε ^ 2 = α ^ 2 * (E : ℝ) ^ 3 * G ^ 4 / (Lα ^ 2 * ε ^ 2) := by
    dsimp only [c3]; rw [div_pow, mul_pow, mul_pow, hE32, div_div]; ring
  have ht4_eq : c4 / ε = 2 * L ^ 2 * (E : ℝ) * G ^ 2 / (Lα ^ 2 * ε) := by
    dsimp only [c4]; rw [div_div]
  have h1_nn : 0 ≤ 64 * Lα ^ 2 * Δ ^ 2 / ((E : ℝ) * ε ^ 2) := by positivity
  have h2_nn : 0 ≤ L ^ 2 * S ^ 2 * σ ^ 4 / (Lα ^ 2 * (E : ℝ) * ε ^ 2) := by positivity
  have h3_nn : 0 ≤ α ^ 2 * (E : ℝ) ^ 3 * G ^ 4 / (Lα ^ 2 * ε ^ 2) := by positivity
  have h4_nn : 0 ≤ 2 * L ^ 2 * (E : ℝ) * G ^ 2 / (Lα ^ 2 * ε) := by positivity
  have h5_nn : 0 ≤ c5 ^ ((2 : ℝ) / 3) / ε ^ ((2 : ℝ) / 3) := by positivity
  rw [fedProxEpsRounds_def] at hT_ge
  dsimp only [Lα] at hT_ge ⊢
  have hb1 : (1 / Real.sqrt (T : ℝ)) * c1 ≤ ε / 5 :=
    div_sqrt_le_of_sq_div_le (by norm_num) hT_pos hε
      (by rw [h5sq, ht1_eq]; linarith only [hT_ge, h2_nn, h3_nn, h4_nn, h5_nn])
  have hb2 : (1 / Real.sqrt (T : ℝ)) * c2 ≤ ε / 5 :=
    div_sqrt_le_of_sq_div_le (by norm_num) hT_pos hε
      (by rw [h5sq, ht2_eq]; linarith only [hT_ge, h1_nn, h3_nn, h4_nn, h5_nn])
  have hb3 : (1 / Real.sqrt (T : ℝ)) * c3 ≤ ε / 5 :=
    div_sqrt_le_of_sq_div_le (by norm_num) hT_pos hε
      (by rw [h5sq, ht3_eq]; linarith only [hT_ge, h1_nn, h2_nn, h4_nn, h5_nn])
  have hb4 : c4 / (T : ℝ) ≤ ε / 5 :=
    div_le_of_mul_div_le (by norm_num) hc4_nn hT_pos hε
      (by rw [h5sq, ht4_eq]; linarith only [hT_ge, h1_nn, h2_nn, h3_nn, h5_nn])
  have hb5 : c5 / ((T : ℝ) ^ ((3 : ℝ) / 2)) ≤ ε / 5 :=
    div_rpow_three_halves_le hc5_nn hT_pos hε
      (by linarith only [hT_ge, h1_nn, h2_nn, h3_nn, h4_nn])
  have heq : (1 / Real.sqrt (T : ℝ)) * (c1 + c2 + c3) +
      2 * L ^ 2 * (E : ℝ) * G ^ 2 / (Lα ^ 2 * (T : ℝ)) +
      α ^ 2 * L * Real.sqrt (E : ℝ) * G ^ 2 / (16 * Lα ^ 3 * ((T : ℝ) ^ ((3 : ℝ) / 2))) =
      (1 / Real.sqrt (T : ℝ)) * c1 + (1 / Real.sqrt (T : ℝ)) * c2 +
        (1 / Real.sqrt (T : ℝ)) * c3 + c4 / (T : ℝ) + c5 / ((T : ℝ) ^ ((3 : ℝ) / 2)) := by
    dsimp only [c4, c5]; rw [div_div, div_div]; ring
  rw [heq] at hthm
  linarith only [hthm, hb1, hb2, hb3, hb4, hb5]

/-- **Section 5 nonconvex `ε`-accuracy complexity for Algorithm 1** (`main.tex` L397):
whenever `T ≥ 1` and `(T : ℝ) ≥ perturbedEpsRounds β L Δ S σ G ε E`, Theorem 4 yields expected
squared gradient norm `≤ ε`. -/
theorem perturbed_nonconvex_eps_complexity [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {D C : ℕ}
    {P : Matrix (Fin C) (Fin C) ℝ} (hPsymm : ∀ i j, P i j = P j i)
    (hPnonneg : ∀ i j, 0 ≤ P i j) (hp_pos : ∀ i, 0 < ∑ j : Fin C, P i j)
    (hPsum : ∑ i : Fin C, ∑ j : Fin C, P i j = 1)
    {β L G σ f_inf ε : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hL : 0 < L) (hε : 0 < ε)
    {T E : ℕ} (hT : 1 ≤ T) (hE : 1 ≤ E)
    {f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)))
    (hf_inf : ∀ w, f_inf ≤ globalObj (fun i ↦ ∑ j : Fin C, P i j) f w)
    (w0 : EuclideanSpace ℝ (Fin D))
    {g : Fin C → EuclideanSpace ℝ (Fin D) → Ξ → EuclideanSpace ℝ (Fin D)}
    (hg_meas : ∀ i, Measurable (Function.uncurry (g i)))
    {ξ : ℕ → ℕ → Fin C → Ω → Ξ} (hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i))
    (hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ)
    (h_unbiased : ∀ t' < T, ∀ k' < E, ∀ i w, ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w)
    (h_int_g : ∀ t' < T, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ)
    (h_var : ∀ t' < T, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ ≤ σ ^ 2)
    (hg_L2 : ∀ t' < T, ∀ k' < E, ∀ i : Fin C, Integrable (fun ω ↦
      ‖g i (perturbedTilde P β (fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ
        t' k' i ω) (ξ t' k' i ω)‖ ^ 2) ℙ)
    (hG : ∀ t' < T, ∀ k' < E, ∀ i : Fin C, ∫ ω,
      ‖g i (perturbedTilde P β (fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹) E w0 g ξ
        t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2)
    (hT_ge : perturbedEpsRounds β L (globalObj (fun i ↦ ∑ j : Fin C, P i j) f w0 - f_inf)
      (weightSqSum (fun i ↦ ∑ j : Fin C, P i j)) σ G ε E ≤ (T : ℝ)) :
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    let γ : ℕ → ℝ := fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹
    ∫ z : Ω × (Fin T × Fin E),
        ‖gradient (globalObj p f) (perturbedAvg P β γ E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
        ∂(ℙ.prod (uniformPairMeasure T E)) ≤ ε := by
  intro p γ
  have hthm := theorem_convergence_our_algorithm_nonconvex hPsymm hPnonneg hp_pos hPsum hβ0 hβ1
    hL hT hE hf_sm hf_inf w0 hg_meas hξ_meas hξ_indep h_unbiased h_int_g h_var hg_L2 hG
  dsimp only at hthm
  set Δ := globalObj p f w0 - f_inf
  set S := weightSqSum p
  set A_coeff := 4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_nn : 0 ≤ A_coeff := by dsimp only [A_coeff]; positivity
  set c1 := 4 * L * Δ / Real.sqrt (E : ℝ)
  set c2 := S * σ ^ 2 / (2 * Real.sqrt (E : ℝ))
  set c3 := (E : ℝ) * G ^ 2 * A_coeff
  have hc3_nn : 0 ≤ c3 := by dsimp only [c3]; positivity
  have h3sq : (3 : ℝ) ^ 2 = 9 := by norm_num
  have ht1_eq : c1 ^ 2 / ε ^ 2 = 16 * L ^ 2 * Δ ^ 2 / ((E : ℝ) * ε ^ 2) := by
    dsimp only [c1]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hE_pos.le]; ring
  have ht2_eq : c2 ^ 2 / ε ^ 2 = S ^ 2 * σ ^ 4 / (4 * (E : ℝ) * ε ^ 2) := by
    dsimp only [c2]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hE_pos.le]
    ring
  have ht3_eq : c3 / ε = (E : ℝ) * G ^ 2 * A_coeff / ε := by dsimp only [c3]
  have h1_nn : 0 ≤ 16 * L ^ 2 * Δ ^ 2 / ((E : ℝ) * ε ^ 2) := by positivity
  have h2_nn : 0 ≤ S ^ 2 * σ ^ 4 / (4 * (E : ℝ) * ε ^ 2) := by positivity
  have h3_nn : 0 ≤ (E : ℝ) * G ^ 2 * A_coeff / ε := by positivity
  rw [perturbedEpsRounds_def] at hT_ge
  dsimp only at hT_ge
  have hb1 : (1 / Real.sqrt (T : ℝ)) * c1 ≤ ε / 3 :=
    div_sqrt_le_of_sq_div_le (by norm_num) hT_pos hε
      (by rw [h3sq, ht1_eq]; linarith only [hT_ge, h2_nn, h3_nn])
  have hb2 : (1 / Real.sqrt (T : ℝ)) * c2 ≤ ε / 3 :=
    div_sqrt_le_of_sq_div_le (by norm_num) hT_pos hε
      (by rw [h3sq, ht2_eq]; linarith only [hT_ge, h1_nn, h3_nn])
  have hb3 : c3 / (T : ℝ) ≤ ε / 3 :=
    div_le_of_mul_div_le (by norm_num) hc3_nn hT_pos hε
      (by rw [h3sq, ht3_eq]; linarith only [hT_ge, h1_nn, h2_nn])
  have heq : (1 / Real.sqrt (T : ℝ)) * (c1 + c2) + ((E : ℝ) * G ^ 2 / (T : ℝ)) * A_coeff =
      (1 / Real.sqrt (T : ℝ)) * c1 + (1 / Real.sqrt (T : ℝ)) * c2 + c3 / (T : ℝ) := by
    dsimp only [c3]; ring
  rw [heq] at hthm
  linarith only [hthm, hb1, hb2, hb3]

end NonconvexComplexity

/-! ### 3. Concrete Intended-Domain Joint Non-Vacuity Witness -/

section JointWitness

private theorem witness_hasGradientAt_half_norm_sq {D : ℕ}
    (w : EuclideanSpace ℝ (Fin D)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin D) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) w w := by
  have h := (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin D))).hasFDerivAt w
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  simpa only [one_div, inv_mul_eq_div, id_eq] using h

private theorem witness_hasGradientAt_norm_sq_sub {D : ℕ}
    (a w : EuclideanSpace ℝ (Fin D)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x - a‖ ^ 2) ((2 : ℝ) • (w - a)) w := by
  have hhalf := (witness_hasGradientAt_half_norm_sq (w - a)).hasFDerivAt
  have h0 := HasFDerivAt.add hhalf hhalf
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin D) ↦ x - a)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) w :=
    (hasFDerivAt_id w).sub_const a
  have hcomp := h0.comp w hsub
  have heq : (fun x : EuclideanSpace ℝ (Fin D) ↦
      (1 / 2 : ℝ) * ‖x - a‖ ^ 2 + (1 / 2 : ℝ) * ‖x - a‖ ^ 2) =
      (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x - a‖ ^ 2) := funext fun x ↦ by ring
  change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin D) ↦
      (1 / 2 : ℝ) * ‖x - a‖ ^ 2 + (1 / 2 : ℝ) * ‖x - a‖ ^ 2) _ w at hcomp
  rw [heq] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  rw [ContinuousLinearMap.comp_id, ← map_add,
    show (w - a) + (w - a) = (2 : ℝ) • (w - a) by module] at hcomp
  exact hcomp

private theorem witness_fairCoin_isProbability :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure Bool) := by
  constructor
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem witness_pi_singleton (ω : Fin 2 → Bool) :
    let μB : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    (Measure.pi (fun _ : Fin 2 ↦ μB)) {ω} = (4 : ℝ≥0∞)⁻¹ := by
  intro μB
  have hμB : IsProbabilityMeasure μB := witness_fairCoin_isProbability
  rw [Measure.pi_singleton]
  have hterm : ∀ i : Fin 2, μB {ω i} = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
    simp [μB]
  simp only [Fin.prod_univ_two, hterm]
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]

private theorem witness_xi_iIndepFun :
    let μB : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let ℙ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μB)
    let ξ : ℕ → ℕ → Fin 2 → (Fin 2 → Bool) → Bool := fun t k i ω ↦
      if t = 0 ∧ k = 0 then ω i else false
    iIndepFun (fun idx : ℕ × ℕ × Fin 2 ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ := by
  intro μB ℙ ξ
  have hμB : IsProbabilityMeasure μB := witness_fairCoin_isProbability
  have hℙ : IsProbabilityMeasure ℙ := inferInstance
  have hpi : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → Bool) ↦ ω i) ℙ :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ μB) (X := fun _ (b : Bool) ↦ b)
      fun _ ↦ aemeasurable_id
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hfalse : ∃ idx ∈ S, ¬(idx.1 = 0 ∧ idx.2.1 = 0) ∧ false ∉ sets idx
  · rcases hfalse with ⟨idx0, hidx0, hne0, hnotmem⟩
    have hpre0 : (ξ idx0.1 idx0.2.1 idx0.2.2) ⁻¹' sets idx0 = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      dsimp only [ξ]
      split_ifs
      exact hnotmem
    have hinter0 : (⋂ idx ∈ S, (ξ idx.1 idx.2.1 idx.2.2) ⁻¹' sets idx) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have := Set.mem_iInter₂.mp hω idx0 hidx0
        rw [hpre0] at this
        exact this
    rw [hinter0, measure_empty]
    symm
    exact Finset.prod_eq_zero hidx0 (by rw [hpre0, measure_empty])
  · push Not at hfalse
    let S₀ : Finset (Fin 2) := Finset.univ.filter fun i ↦ (0, 0, i) ∈ S
    have hinter : (⋂ idx ∈ S, (ξ idx.1 idx.2.1 idx.2.2) ⁻¹' sets idx) =
        ⋂ i ∈ S₀, (fun ω : Fin 2 → Bool ↦ ω i) ⁻¹' sets (0, 0, i) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, S₀, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h i hi
        simpa [ξ] using h (0, 0, i) hi
      · intro h idx hidx
        by_cases h0 : idx.1 = 0 ∧ idx.2.1 = 0
        · rcases idx with ⟨t, k, i⟩
          dsimp only at h0
          rcases h0 with ⟨rfl, rfl⟩
          simpa [ξ] using h i hidx
        · dsimp only [ξ]
          split_ifs
          exact hfalse idx hidx (fun h1 h2 ↦ h0 ⟨h1, h2⟩)
    rw [hinter, ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi
      S₀ (fun i hi ↦ hsets (0, 0, i) (Finset.mem_filter.mp hi).2)]
    symm
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun idx ↦ idx.1 = 0 ∧ idx.2.1 = 0)]
    have hone : ∏ idx ∈ S.filter (fun idx ↦ ¬(idx.1 = 0 ∧ idx.2.1 = 0)),
        ℙ ((ξ idx.1 idx.2.1 idx.2.2) ⁻¹' sets idx) = 1 :=
      Finset.prod_eq_one fun idx hidx ↦ by
        have hmem := Finset.mem_filter.mp hidx
        have hpre : (ξ idx.1 idx.2.1 idx.2.2) ⁻¹' sets idx = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          dsimp only [ξ]
          split_ifs with h'
          · exact absurd h' hmem.2
          · exact hfalse idx hmem.1 (fun h1 h2 ↦ hmem.2 ⟨h1, h2⟩)
        rw [hpre, measure_univ]
    rw [hone, mul_one]
    refine Finset.prod_bij (fun (idx : ℕ × ℕ × Fin 2) _ ↦ idx.2.2)
      (fun idx hidx ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun i hi ↦ ?_) (fun idx hidx ↦ ?_)
    · have h := Finset.mem_filter.mp hidx
      rcases idx with ⟨t, k, i⟩
      dsimp only at h ⊢
      rcases h.2 with ⟨rfl, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩
    · have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      rcases a with ⟨ta, ka, ia⟩
      rcases b with ⟨tb, kb, ib⟩
      dsimp only at ha' hb' hab
      rcases ha' with ⟨rfl, rfl⟩
      rcases hb' with ⟨rfl, rfl⟩
      rw [hab]
    · exact ⟨(0, 0, i), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ⟨rfl, rfl⟩⟩, rfl⟩
    · have h := (Finset.mem_filter.mp hidx).2
      rcases idx with ⟨t, k, i⟩
      dsimp only at h ⊢
      rcases h with ⟨rfl, rfl⟩
      simp [ξ]

private theorem witness_integral_sign_eq_zero (i : Fin 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    let μB : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let ℙ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μB)
    ∫ ω : Fin 2 → Bool, (if ω i then (1 : ℝ) else (-1 : ℝ)) • v ∂ℙ = 0 := by
  intro μB ℙ
  have hμB : IsProbabilityMeasure μB := witness_fairCoin_isProbability
  have hℙ : IsProbabilityMeasure ℙ := inferInstance
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hreal : ∀ ω : Fin 2 → Bool, ℙ.real {ω} = (1 / 4 : ℝ) := fun ω ↦ by
    rw [Measure.real, witness_pi_singleton ω, ENNReal.toReal_inv]
    norm_num
  simp_rw [hreal, ← Finset.smul_sum]
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p j ↦ if j = 0 then p.1 else p.2
      invFun := fun ω ↦ (ω 0, ω 1)
      left_inv := fun ⟨a, b⟩ ↦ rfl
      right_inv := fun ω ↦ funext fun j ↦ by fin_cases j <;> rfl }
  have hsum_eq : ∑ ω : Fin 2 → Bool, (if ω i then (1 : ℝ) else (-1 : ℝ)) • v = 0 := by
    rw [← Fintype.sum_equiv e (fun p : Bool × Bool ↦ (if e p i then (1 : ℝ) else (-1 : ℝ)) • v)
      (fun ω : Fin 2 → Bool ↦ (if ω i then (1 : ℝ) else (-1 : ℝ)) • v) fun _ ↦ rfl]
    rw [Fintype.sum_prod_type]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> simp [e]
  rw [hsum_eq, smul_zero]

/-- **Concrete intended-domain joint non-vacuity witness** for `arXiv:2410.05545v1`:
constructs an explicit noisy (`σ = 1`, independent Bernoulli coin draws on `Fin 2 → Bool`),
statistically heterogeneous (`0 < Γ`), `2`-strongly convex / `2`-smooth (`μ = 1 < L = 2`)
2-client 2D network (`C = 2, D = 2, E = 1, T = 1`) with similarity graph weights `P, p` from
Definitions 1–2, jointly verifying all hypotheses of Theorems 1, 2, 3, and 4 and instantiating
all four theorems together with strict contraction dominance. -/
theorem joint_convergence_witness_noisy_heterogeneous :
    let C : ℕ := 2
    let D : ℕ := 2
    let E : ℕ := 1
    let T : ℕ := 1
    let α : ℝ := 1
    let β : ℝ := 1 / 2
    let μ : ℝ := 1
    let L : ℝ := 2
    let σ : ℝ := 1
    let G : ℝ := 3
    let f_inf : ℝ := 0
    let w0 : EuclideanSpace ℝ (Fin D) := 0
    let m : Fin C → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let P : Matrix (Fin C) (Fin C) ℝ := similarityWeights m
    let p : Fin C → ℝ := fun i ↦ ∑ j : Fin C, P i j
    let f : Fin C → EuclideanSpace ℝ (Fin D) → ℝ := fun i w ↦
      if i = 0 then (1 / 2 : ℝ) * ‖w‖ ^ 2
      else ‖w - EuclideanSpace.single (0 : Fin D) (1 : ℝ)‖ ^ 2
    let μB : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let ℙ : Measure (Fin C → Bool) := Measure.pi (fun _ : Fin C ↦ μB)
    let ξ : ℕ → ℕ → Fin C → (Fin C → Bool) → Bool := fun t k i ω ↦
      if t = 0 ∧ k = 0 then ω i else false
    let g : Fin C → EuclideanSpace ℝ (Fin D) → Bool → EuclideanSpace ℝ (Fin D) :=
      fun i w b ↦ gradient (f i) w +
        (if b then (1 : ℝ) else (-1 : ℝ)) • EuclideanSpace.single (0 : Fin D) (1 : ℝ)
    let γ_fp_sc : ℕ → ℝ := fun _ ↦ (2 * (E : ℝ) * (α + L))⁻¹
    let γ_fp_nc : ℕ → ℝ := fun _ ↦ (2 * (α + L) * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹
    let γ_oa_sc : ℕ → ℝ := fun _ ↦ (2 * L * (E : ℝ))⁻¹
    let γ_oa_nc : ℕ → ℝ := fun _ ↦ (2 * L * Real.sqrt ((T : ℝ) * (E : ℝ)))⁻¹
    let A_coeff : ℝ := 4 + (1 - β) ^ 2 + 8 * (1 - 1 / β) ^ 2
    let S : ℝ := weightSqSum p
    (p = aggregationWeights m) ∧
    (∀ i, ‖m i‖ = 1) ∧
    (∀ i j, P i j = P j i) ∧
    (∀ i j, 0 ≤ P i j) ∧
    (∀ i, 0 < p i) ∧
    (∑ i : Fin C, p i = 1) ∧
    (∀ i, TauCeti.HasLipschitzGrad L (f i) (gradient (f i))) ∧
    (∀ i, StrongConvexOn Set.univ μ (f i)) ∧
    (∀ w, f_inf ≤ globalObj p f w) ∧
    IsProbabilityMeasure ℙ ∧
    (∀ i, Measurable (Function.uncurry (g i))) ∧
    (∀ t' k' i, Measurable (ξ t' k' i)) ∧
    iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ ∧
    (∀ t' < T, ∀ k' < E, ∀ i w, ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w) ∧
    (∀ t' < T, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ) ∧
    (∀ t' < T, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ = σ ^ 2) ∧
    (∀ t' < T, ∀ k' < E, ∀ i,
      Integrable (fun ω ↦ ‖g i (fedProxLocal p α γ_fp_sc E w0 g ξ t' k' i ω)
        (ξ t' k' i ω)‖ ^ 2) ℙ) ∧
    (∀ t' < T, ∀ k' < E, ∀ i,
      ∫ ω, ‖g i (fedProxLocal p α γ_fp_sc E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) ∧
    (∀ t' < T, ∀ k' < E, ∀ i,
      Integrable (fun ω ↦ ‖g i (fedProxLocal p α γ_fp_nc E w0 g ξ t' k' i ω)
        (ξ t' k' i ω)‖ ^ 2) ℙ) ∧
    (∀ t' < T, ∀ k' < E, ∀ i,
      ∫ ω, ‖g i (fedProxLocal p α γ_fp_nc E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) ∧
    (∀ t' < T, ∀ k' < E, ∀ i,
      Integrable (fun ω ↦ ‖g i (perturbedTilde P β γ_oa_sc E w0 g ξ t' k' i ω)
        (ξ t' k' i ω)‖ ^ 2) ℙ) ∧
    (∀ t' < T, ∀ k' < E, ∀ i,
      ∫ ω, ‖g i (perturbedTilde P β γ_oa_sc E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) ∧
    (∀ t' < T, ∀ k' < E, ∀ i,
      Integrable (fun ω ↦ ‖g i (perturbedTilde P β γ_oa_nc E w0 g ξ t' k' i ω)
        (ξ t' k' i ω)‖ ^ 2) ℙ) ∧
    (∀ t' < T, ∀ k' < E, ∀ i,
      ∫ ω, ‖g i (perturbedTilde P β γ_oa_nc E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2) ∧
    (∀ (hp_nn : ∀ i, 0 ≤ p i) (hPsum : ∑ i : Fin C, p i = 1)
       (hf_sc_i : ∀ i, StrongConvexOn Set.univ μ (f i)),
      let wstar := uniqueMinimizer (show 0 < μ by norm_num)
        (strongConvexOn_globalObj hp_nn hPsum hf_sc_i)
      let wstar_i := fun i ↦ uniqueMinimizer (show 0 < μ by norm_num) (hf_sc_i i)
      let Γ := statisticalHeterogeneity p f wstar wstar_i
      let Δ_sc := globalObj p f w0 - globalObj p f wstar
      let Δ_nc := globalObj p f w0 - f_inf
      0 < Γ ∧
      ((1 - μ / ((β + 2) * L)) ^ 1 < (1 - μ / (3 * L)) ^ 1 ∧
        (1 - μ / (3 * L)) ^ 1 < (1 - μ / (3 * (α + L))) ^ 1) ∧
      ((∫ ω, globalObj p f (fedProxAvg p α γ_fp_sc E w0 g ξ 1 0 ω) ∂ℙ) - globalObj p f wstar ≤
        (L * Δ_sc / μ) * (1 - μ / (3 * (L + α))) ^ 1 +
          (L / (α + L)) * (S * σ ^ 2 / (4 * μ) + 3 * L * Γ / (2 * μ) +
            2 * (E : ℝ) ^ 2 * G ^ 2 / μ)) ∧
      (∫ z : (Fin C → Bool) × (Fin T × Fin E),
          ‖gradient (globalObj p f)
            (fedProxAvg p α γ_fp_nc E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
          ∂(ℙ.prod (uniformPairMeasure T E)) ≤
        (1 / Real.sqrt (T : ℝ)) * (8 * (α + L) * Δ_nc / Real.sqrt (E : ℝ) +
          L * S * σ ^ 2 / ((α + L) * Real.sqrt (E : ℝ)) +
          α * ((E : ℝ) ^ ((3 : ℝ) / 2)) * G ^ 2 / (α + L)) +
        2 * L ^ 2 * (E : ℝ) * G ^ 2 / ((α + L) ^ 2 * (T : ℝ)) +
        α ^ 2 * L * Real.sqrt (E : ℝ) * G ^ 2 /
          (16 * (α + L) ^ 3 * ((T : ℝ) ^ ((3 : ℝ) / 2)))) ∧
      ((∫ ω, globalObj p f (perturbedAvg P β γ_oa_sc E w0 g ξ 1 0 ω) ∂ℙ) - globalObj p f wstar ≤
        (L * Δ_sc / μ) * (1 - μ / ((β + 2) * L)) ^ 1 +
          S * σ ^ 2 / (4 * μ) + 3 * L * Γ / (2 * μ) +
          2 * A_coeff * (E : ℝ) ^ 2 * G ^ 2 / μ +
          β * (1 - β) * (E : ℝ) * G ^ 2 / (8 * L)) ∧
      (∫ z : (Fin C → Bool) × (Fin T × Fin E),
          ‖gradient (globalObj p f)
            (perturbedAvg P β γ_oa_nc E w0 g ξ z.2.1.val z.2.2.val z.1)‖ ^ 2
          ∂(ℙ.prod (uniformPairMeasure T E)) ≤
        (1 / Real.sqrt (T : ℝ)) *
            (4 * L * Δ_nc / Real.sqrt (E : ℝ) + S * σ ^ 2 / (2 * Real.sqrt (E : ℝ))) +
          ((E : ℝ) * G ^ 2 / (T : ℝ)) * A_coeff)) := by
  intro C D E T α β μ L σ G f_inf w0 m P p f μB ℙ ξ g γ_fp_sc γ_fp_nc γ_oa_sc γ_oa_nc
    A_coeff S
  have hp_eq : p = aggregationWeights m := funext fun i ↦ (aggregationWeights_def m i).symm
  have hm_norm : ∀ i : Fin 2, ‖m i‖ = 1 := fun i ↦ by
    simp [m]
  have hm_dist : ∀ i n : Fin 2, i ≠ n → m i ≠ m n := fun i n hne h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h
    dsimp only [m] at h0
    simp [EuclideanSpace.single, hne] at h0
  have hm_opp : ∀ i : Fin 2, ∃ n : Fin 2, n ≠ i ∧ m n ≠ -m i := fun i ↦ by
    fin_cases i
    · refine ⟨1, by decide, fun h ↦ ?_⟩
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      dsimp only [m] at h1
      simp [EuclideanSpace.single] at h1
    · refine ⟨0, by decide, fun h ↦ ?_⟩
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      dsimp only [m] at h0
      simp [EuclideanSpace.single] at h0
  obtain ⟨hPsymm, hPnonneg, hp_pos, hPsum⟩ :=
    similarityWeights_properties (by norm_num : (0 : ℕ) < 2) hm_norm hm_dist hm_opp
  have hp_nn : ∀ i : Fin 2, 0 ≤ p i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hPnonneg i j
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hf_grad : ∀ (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)),
      HasGradientAt (f i) (if i = 0 then w else (2 : ℝ) • (w - e0)) w := fun i w ↦ by
    fin_cases i
    · simpa [f] using witness_hasGradientAt_half_norm_sq w
    · simpa [f, e0] using witness_hasGradientAt_norm_sq_sub e0 w
  have hf_grad_eq : ∀ (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)),
      gradient (f i) w = if i = 0 then w else (2 : ℝ) • (w - e0) := fun i w ↦
    (hf_grad i w).gradient
  have hf_sm : ∀ i : Fin 2, TauCeti.HasLipschitzGrad L (f i) (gradient (f i)) := fun i ↦
    (hasLipschitzGrad_gradient_iff (by norm_num : (0 : ℝ) ≤ L)).mpr
      ⟨fun w ↦ (hf_grad i w).differentiableAt, fun v w ↦ by
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hi with rfl | rfl
        · simp only [hf_grad_eq, ↓reduceIte, L]
          linarith only [norm_nonneg (w - v)]
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [hf_grad_eq, h10, ↓reduceIte, ← smul_sub, L]
          rw [show (w - e0) - (v - e0) = w - v by abel, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]⟩
  have hf_sc : ∀ i : Fin 2, StrongConvexOn Set.univ μ (f i) := fun i ↦ by
    refine (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (m := μ)
      (fun x _ ↦ (hf_grad_eq i x) ▸ hf_grad i x)).mpr fun x _ y _ ↦ ?_
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [hf_grad_eq, ↓reduceIte, μ, one_mul, real_inner_self_eq_norm_sq, le_refl]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [hf_grad_eq, h10, ↓reduceIte, ← smul_sub,
        show (y - e0) - (x - e0) = y - x by abel, real_inner_smul_left,
        real_inner_self_eq_norm_sq, μ, one_mul]
      linarith only [sq_nonneg ‖y - x‖]
  have hf_inf : ∀ w, f_inf ≤ globalObj p f w := fun w ↦ by
    rw [globalObj_def]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nn i) ?_
    fin_cases i <;> simp [f]
  have hμB : IsProbabilityMeasure μB := witness_fairCoin_isProbability
  have hℙ : IsProbabilityMeasure ℙ := inferInstance
  have hg_meas : ∀ i : Fin 2, Measurable (Function.uncurry (g i)) := fun i ↦ by
    have hgrad : Measurable (gradient (f i)) := (hf_sm i).continuous_grad.measurable
    have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × Bool ↦ gradient (f i) q.1) :=
      hgrad.comp measurable_fst
    have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × Bool ↦
        (if q.2 then (1 : ℝ) else (-1 : ℝ)) • e0) :=
      (measurable_of_countable (fun b : Bool ↦
        (if b then (1 : ℝ) else (-1 : ℝ)) • e0)).comp measurable_snd
    exact h1.add h2
  have hξ_meas : ∀ t' k' i, Measurable (ξ t' k' i) := fun t' k' i ↦ by
    by_cases h0 : t' = 0 ∧ k' = 0
    · have heq : ξ t' k' i = fun ω ↦ ω i := funext fun ω ↦ by
        dsimp only [ξ]; split_ifs; rfl
      rw [heq]; exact measurable_pi_apply i
    · have heq : ξ t' k' i = fun _ ↦ false := funext fun ω ↦ by
        dsimp only [ξ]; split_ifs; rfl
      rw [heq]; exact measurable_const
  have hξ_indep : iIndepFun (fun idx : ℕ × ℕ × Fin C ↦ ξ idx.1 idx.2.1 idx.2.2) ℙ :=
    witness_xi_iIndepFun
  have h_unbiased : ∀ t' < T, ∀ k' < E, ∀ i w,
      ∫ ω, g i w (ξ t' k' i ω) ∂ℙ = gradient (f i) w := fun t' ht' k' hk' i w ↦ by
    have ht0 : t' = 0 := by omega
    have hk0 : k' = 0 := by omega
    subst ht0 hk0
    have heq : (fun ω ↦ g i w (ξ 0 0 i ω)) =
        (fun ω ↦ gradient (f i) w + (if ω i then (1 : ℝ) else (-1 : ℝ)) • e0) :=
      funext fun ω ↦ by simp [g, ξ, e0]
    rw [heq, integral_add (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, witness_integral_sign_eq_zero i e0, add_zero]
  have h_int_g : ∀ t' < T, ∀ k' < E, ∀ i w, Integrable (fun ω ↦ g i w (ξ t' k' i ω)) ℙ :=
    fun _ _ _ _ _ _ ↦ Integrable.of_finite
  have he0_norm' : ‖EuclideanSpace.single (0 : Fin D) (1 : ℝ)‖ = 1 := by simp
  have h_var : ∀ t' < T, ∀ k' < E, ∀ i w,
      ∫ ω, ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2 ∂ℙ = σ ^ 2 :=
    fun t' ht' k' hk' i w ↦ by
    have hpt : (fun ω ↦ ‖g i w (ξ t' k' i ω) - gradient (f i) w‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω
      dsimp only [g]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he0_norm', mul_one, sq_abs]
      split_ifs <;> norm_num
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, mul_one]
    norm_num [σ]
  have hG_at_zero : ∀ (i : Fin 2) (b : Bool), ‖g i w0 b‖ ^ 2 ≤ G ^ 2 := fun i b ↦ by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hg0 : g 0 w0 b = (if b then (1 : ℝ) else (-1 : ℝ)) •
          EuclideanSpace.single (0 : Fin D) (1 : ℝ) := by
        simp [g, w0, hf_grad_eq]
      rw [hg0, norm_smul, Real.norm_eq_abs, he0_norm', mul_one, sq_abs]
      split_ifs <;> norm_num [G]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hg1 : g 1 w0 b = (if b then (-1 : ℝ) else (-3 : ℝ)) •
          EuclideanSpace.single (0 : Fin D) (1 : ℝ) := by
        dsimp only [g, w0]
        rw [hf_grad_eq 1 0]
        simp only [h10, ↓reduceIte, zero_sub, smul_neg]
        change -(2 • e0) + (if b = true then (1 : ℝ) else -1) • e0 =
          (if b = true then (-1 : ℝ) else (-3 : ℝ)) • e0
        split_ifs <;> module
      rw [hg1, norm_smul, Real.norm_eq_abs, he0_norm', mul_one, sq_abs]
      split_ifs <;> norm_num [G]
  have hG_fp : ∀ (γ : ℕ → ℝ) (t' : ℕ) (_ : t' < T) (k' : ℕ) (_ : k' < E) (i : Fin 2),
      ∫ ω, ‖g i (fedProxLocal p α γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2 :=
    fun γ t' ht' k' hk' i ↦ by
    have ht0 : t' = 0 := by omega
    have hk0 : k' = 0 := by omega
    subst ht0 hk0
    simp_rw [fedProxLocal_zero, fedProxRoundInit_zero]
    calc
      ∫ ω, ‖g i w0 (ξ 0 0 i ω)‖ ^ 2 ∂ℙ
        ≤ ∫ _ : Fin C → Bool, G ^ 2 ∂ℙ :=
          integral_mono Integrable.of_finite (integrable_const (G ^ 2))
            fun ω ↦ hG_at_zero i (ξ 0 0 i ω)
      _ = G ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hG_oa : ∀ (γ : ℕ → ℝ) (t' : ℕ) (_ : t' < T) (k' : ℕ) (_ : k' < E) (i : Fin 2),
      ∫ ω, ‖g i (perturbedTilde P β γ E w0 g ξ t' k' i ω) (ξ t' k' i ω)‖ ^ 2 ∂ℙ ≤ G ^ 2 :=
    fun γ t' ht' k' hk' i ↦ by
    have ht0 : t' = 0 := by omega
    have hk0 : k' = 0 := by omega
    subst ht0 hk0
    have htilde0 : ∀ ω, perturbedTilde P β γ E w0 g ξ 0 0 i ω = w0 := fun ω ↦ by
      rw [perturbedTilde_def, perturbedLocal_zero, perturbedRoundState_zero_fst, perturbedU_zero,
        ← add_smul]
      simp [w0]
    simp_rw [htilde0]
    calc
      ∫ ω, ‖g i w0 (ξ 0 0 i ω)‖ ^ 2 ∂ℙ
        ≤ ∫ _ : Fin C → Bool, G ^ 2 ∂ℙ :=
          integral_mono Integrable.of_finite (integrable_const (G ^ 2))
            fun ω ↦ hG_at_zero i (ξ 0 0 i ω)
      _ = G ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  refine ⟨hp_eq, hm_norm, hPsymm, hPnonneg, hp_pos, hPsum, hf_sm, hf_sc, hf_inf, hℙ,
    hg_meas, hξ_meas, hξ_indep, h_unbiased, h_int_g, h_var,
    fun _ _ _ _ _ ↦ Integrable.of_finite, hG_fp γ_fp_sc,
    fun _ _ _ _ _ ↦ Integrable.of_finite, hG_fp γ_fp_nc,
    fun _ _ _ _ _ ↦ Integrable.of_finite, hG_oa γ_oa_sc,
    fun _ _ _ _ _ ↦ Integrable.of_finite, hG_oa γ_oa_nc, ?_⟩
  intro hp_nn' hPsum' hf_sc_i wstar wstar_i Γ Δ_sc Δ_nc
  have hΓ_pos : 0 < Γ := by
    have hmin_0 : wstar_i 0 = 0 := by
      have hm := uniqueMinimizer_isMinOn (show 0 < μ by norm_num) (hf_sc_i 0) (Set.mem_univ 0)
      have h0 : f 0 0 = 0 := by simp [f]
      have hle : f 0 (wstar_i 0) ≤ 0 := h0 ▸ hm
      have hsq : ‖wstar_i 0‖ ^ 2 ≤ 0 := by
        have : f 0 (wstar_i 0) = (1 / 2 : ℝ) * ‖wstar_i 0‖ ^ 2 := by simp [f]
        linarith only [hle, this]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (wstar_i 0)])
    have hmin_1 : wstar_i 1 = e0 := by
      have hm := uniqueMinimizer_isMinOn (show 0 < μ by norm_num) (hf_sc_i 1) (Set.mem_univ e0)
      have h1 : f 1 e0 = 0 := by simp [f, e0]
      have hle : f 1 (wstar_i 1) ≤ 0 := h1 ▸ hm
      have hsq : ‖wstar_i 1 - e0‖ ^ 2 ≤ 0 := by
        have : f 1 (wstar_i 1) = ‖wstar_i 1 - e0‖ ^ 2 := by simp [f, e0]
        linarith only [hle, this]
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (wstar_i 1 - e0)]))
    have hf01 : f 0 (wstar_i 0) = 0 ∧ f 1 (wstar_i 1) = 0 := by
      rw [hmin_0, hmin_1]
      simp [f, e0]
    have hsum_min : ∑ i : Fin 2, p i * f i (wstar_i i) = 0 := by
      rw [Fin.sum_univ_two, hf01.1, hf01.2]
      ring
    have hpos_obj : 0 < globalObj p f wstar := by
      rw [globalObj_def, Fin.sum_univ_two]
      have hp0 : 0 < p 0 := hp_pos 0
      have hp1 : 0 < p 1 := hp_pos 1
      by_cases hw : wstar = 0
      · have hf0nn : 0 ≤ f 0 wstar := by simp [f]
        have hf1pos : 0 < f 1 wstar := by
          rw [hw]
          simp [f, e0, he0_norm]
        nlinarith only [hp0, hp1, hf0nn, hf1pos]
      · have hf0pos : 0 < f 0 wstar := by
          have hn : 0 < ‖wstar‖ := norm_pos_iff.mpr hw
          have : f 0 wstar = (1 / 2 : ℝ) * ‖wstar‖ ^ 2 := by simp [f]
          linarith only [sq_pos_of_pos hn, this]
        have hf1nn : 0 ≤ f 1 wstar := by simp [f]
        nlinarith only [hp0, hp1, hf0pos, hf1nn]
    dsimp only [Γ]
    rw [statisticalHeterogeneity_def, hsum_min, sub_zero]
    exact hpos_obj
  have hdom := contractionRateComparison_strict (by norm_num : (0 : ℝ) < β)
    (by norm_num : β < 1) (by norm_num : (0 : ℝ) < α) (by norm_num : (0 : ℝ) < μ)
    (by norm_num : μ ≤ L) (le_rfl : 1 ≤ 1)
  have hthm1 := theorem_convergence_fedprox_strongly_convex (by norm_num : (0 : ℕ) < D)
    (by norm_num : (0 : ℝ) < α) (by norm_num : (0 : ℝ) < L) (by norm_num : (0 : ℝ) < μ)
    (le_rfl : 1 ≤ E) hp_nn' hPsum' hf_sm hf_sc_i w0 hg_meas hξ_meas hξ_indep 1
    h_unbiased h_int_g (fun t' ht' k' hk' i w ↦ (h_var t' ht' k' hk' i w).le)
    (fun _ _ _ _ _ ↦ Integrable.of_finite) (hG_fp γ_fp_sc)
  have hthm2 := theorem_convergence_fedprox_nonconvex
    (by norm_num : (0 : ℝ) < α) (by norm_num : (0 : ℝ) < L) (le_rfl : 1 ≤ T) (le_rfl : 1 ≤ E)
    hp_nn' hPsum' hf_sm hf_inf w0 hg_meas hξ_meas hξ_indep
    h_unbiased h_int_g (fun t' ht' k' hk' i w ↦ (h_var t' ht' k' hk' i w).le)
    (fun _ _ _ _ _ ↦ Integrable.of_finite) (hG_fp γ_fp_nc)
  have hthm3 := theorem_convergence_our_algorithm_strongly_convex (by norm_num : (0 : ℕ) < D)
    hPsymm hPnonneg hp_pos hPsum (by norm_num : (0 : ℝ) < β) (by norm_num : β < 1)
    (by norm_num : (0 : ℝ) < L) (by norm_num : (0 : ℝ) < μ) (le_rfl : 1 ≤ E) hf_sm hf_sc_i w0
    hg_meas hξ_meas hξ_indep 1
    h_unbiased h_int_g (fun t' ht' k' hk' i w ↦ (h_var t' ht' k' hk' i w).le)
    (fun _ _ _ _ _ ↦ Integrable.of_finite) (hG_oa γ_oa_sc)
  have hthm4 := theorem_convergence_our_algorithm_nonconvex
    hPsymm hPnonneg hp_pos hPsum (by norm_num : (0 : ℝ) < β) (by norm_num : β < 1)
    (by norm_num : (0 : ℝ) < L) (le_rfl : 1 ≤ T) (le_rfl : 1 ≤ E) hf_sm hf_inf w0
    hg_meas hξ_meas hξ_indep
    h_unbiased h_int_g (fun t' ht' k' hk' i w ↦ (h_var t' ht' k' hk' i w).le)
    (fun _ _ _ _ _ ↦ Integrable.of_finite) (hG_oa γ_oa_nc)
  exact ⟨hΓ_pos, hdom, hthm1, hthm2, hthm3, hthm4⟩

end JointWitness

end Papers.arxiv_2410_05545
