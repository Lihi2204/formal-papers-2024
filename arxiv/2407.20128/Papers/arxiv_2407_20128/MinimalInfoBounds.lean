module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20128.Defs
public import Papers.arxiv_2407_20128.MinimalInfoDrift

import Papers.arxiv_2407_20128.LyapunovBasic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-!
# Minimal-Information Unrolled Drift, Nash Gap Bounds, and Boundary Lower Bounds

Formalizes the finite-sample Nash gap bounds conditioned on $\delta$-goodness and the
probability-simplex boundary control lemmas from Faizal, Ozdaglar, and Wainwright
(`arXiv:2407.20128`, Sections `\label{SecMinPoly}`, and `\label{SecLemUpperBound}`):

1. Repaired `\label{LemDriftPartial}(a,b)` (`lemDriftPartial_const`, `lemDriftPartial_invPoly`).
2. Parameter feasibility from $\varepsilon \le 4 \Vert R \Vert^2$ (`tauChoice_le_quarter_eps`,
   `timescaleSep_le_r`, `tauChoice_hc_bd`, `alpha_betaChoice_le`, `betaChoice_le_r_div_sixty`).
3. Repaired `\label{LemNGBoundPartial}(a,b)` (`lemNGBoundPartial_const`,
   `lemNGBoundPartial_invPoly`), proved for any $\beta_0 \in (0, \beta(\varepsilon, r, \delta)]$.
4. Boundary-distance lemmas `\label{LemUpperBound_general}(a,b)`,
   `\label{LemUpperBoundFull}(a,b)`, and `\label{LemUpperBound}(a,b)` with explicit
   $\nu$-dependent parameters `rChoice ν` and `xiChoice ν`.
-/

noncomputable section

open scoped BigOperators MeasureTheory Matrix Matrix.Norms.L2Operator ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_20128

public section

/-! ### 1. Unrolled Total Drift Bounds (`LemDriftPartial`) -/

section DriftPartial

variable {ι : Type*} {A : ι → Type*}

private lemma integral_nashGap_le_totLyap [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ δ : ℝ} (hτ0 : 0 < τ) (hδ : 0 < δ) {α β : ℕ → ℝ}
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    {K : ℕ} (hgood : IsDeltaGood δ K π)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ) :
    ∫ ω, nashGap R (π K ω) ∂μ ≤ ∫ ω, totLyap R τ (π K ω) (q K ω) ∂μ := by
  obtain ⟨_, _, _, hprob, _, _, _⟩ := (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
  obtain ⟨hT_int, _, _⟩ :=
    integrable_totLyap_of_isAlgPartialProcess hR hτ0 hδ hproc hgood hint0 K le_rfl
  refine integral_mono (integrable_nashGap_of_process hR hτ0 hproc K) hT_int fun ω ↦ ?_
  rw [totLyap_def]
  exact (nashGap_le_stratLyap hR hτ0.le (hprob K ω)).trans
    (le_add_of_nonneg_right (qLyap_nonneg R (π K ω) (q K ω)))

/-- Repaired `\label{LemDriftPartial}(a)`: expected Nash gap after `K` constant-stepsize
iterations along a $\delta$-good trajectory. -/
theorem lemDriftPartial_const [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) (hRpos : 0 < ‖R‖) {τ r δ β₀ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : r ∈ Set.Ioo 0 (1 / 2)) (hδ : 0 < δ)
    (hc_le : timescaleSep R r τ ≤ r)
    (hc_bd : 8 * δ * (timescaleSep R r τ) ^ 2 ≤ τ * (Fintype.card ι : ℝ) * (maxActions A : ℝ))
    (hβ0 : 0 < β₀) (hβ1 : β₀ ≤ 1) (hα1 : β₀ / timescaleSep R r τ ≤ 1)
    (hα_bd : β₀ / timescaleSep R r τ ≤ r * δ / ((maxActions A : ℝ) * (Fintype.card ι : ℝ)))
    {α β : ℕ → ℝ} (hβ_seq : ∀ k, β (k + 1) = β₀)
    (hα_seq : ∀ k, α (k + 1) = β₀ / timescaleSep R r τ)
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    {K : ℕ} (hgood : IsDeltaGood δ K π)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ) :
    ∫ ω, nashGap R (π K ω) ∂μ ≤
      (1 - β₀ * (1 - 2 * r)) ^ K * (∫ ω, totLyap R τ (π 0 ω) (q 0 ω) ∂μ) +
        2 * (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) / (1 - 2 * r) +
        5 * (Fintype.card ι : ℝ) ^ 2 * (maxActions A : ℝ) * ‖R‖ ^ 2 * β₀ /
          ((1 - 2 * r) * (timescaleSep R r τ) ^ 2 * δ) := by
  let N : ℝ := (Fintype.card ι : ℝ); let Amax : ℝ := (maxActions A : ℝ)
  let c : ℝ := timescaleSep R r τ; let γ : ℝ := 1 - 2 * r
  let C₁ : ℝ := 2 * N * τ * Real.log Amax; let C₂ : ℝ := 5 * N ^ 2 * Amax * ‖R‖ ^ 2 / (δ * c ^ 2)
  have hγ0 : 0 < γ := by dsimp [γ]; linarith only [hr.2]
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith only [hr.1]
  have hβγ : β₀ * γ ≤ 1 :=
    (mul_le_mul hβ1 hγ1 hγ0.le zero_le_one).trans_eq (mul_one 1)
  have hAmax_pos : 1 ≤ (maxActions A : ℝ) := by exact_mod_cast (maxActions_pos (A := A))
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]; exact mul_nonneg (by positivity) (Real.log_nonneg hAmax_pos)
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hc_pos : 0 < c := by
    dsimp [c]; rw [timescaleSep_def]
    exact div_pos (mul_pos (mul_pos hr.1 (by linarith only [hr.2])) (pow_pos hτ0 3))
      (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
  let T : ℕ → ℝ := fun k ↦ ∫ ω, totLyap R τ (π k ω) (q k ω) ∂μ
  have hstep : ∀ k < K, T (k + 1) ≤ (1 - β₀ * γ) * T k + β₀ * C₁ + β₀ ^ 2 * C₂ := by
    intro k hk
    have hdr := integral_totLyap_succ_totalDrift_le hR hτ0 hτ1 hr hδ hproc hgood hint0 hk hRpos
      hc_le (by rw [hα_seq k, hβ_seq k]) ⟨hβ_seq k ▸ hβ0.le, hβ_seq k ▸ hβ1⟩
      (hα_seq k ▸ hα1) (hα_seq k ▸ hα_bd) hc_bd
    rw [hβ_seq k, hα_seq k] at hdr
    refine hdr.trans_eq ?_
    dsimp only [T, γ, C₁, C₂, c, N, Amax]
    field_simp [hc_pos.ne']
  have hunroll := scalar_const_drift_unroll (T := T) hγ0 hβ0 hβγ hC₁ hC₂ hstep
  refine (integral_nashGap_le_totLyap hR hτ0 hδ hproc hgood hint0).trans (hunroll.trans_eq ?_)
  dsimp only [T, γ, C₁, C₂, c, N, Amax]
  dsimp only [γ] at hγ0; dsimp only [c] at hc_pos
  field_simp [hγ0.ne', hδ.ne', hc_pos.ne']

/-- Repaired `\label{LemDriftPartial}(b)`: expected Nash gap after `K` inverse-polynomial
stepsize iterations along a $\delta$-good trajectory, fixing the printed exponent
`(1 + k₀)^(1 - η)` and offset `k₀ ≥ (2 η / ((1 - 2 r) β₀))^(1 / (1 - η))`. -/
theorem lemDriftPartial_invPoly [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) (hRpos : 0 < ‖R‖) {τ r δ β₀ η : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : r ∈ Set.Ioo 0 (1 / 2)) (hδ : 0 < δ)
    (hc_le : timescaleSep R r τ ≤ r)
    (hc_bd : 8 * δ * (timescaleSep R r τ) ^ 2 ≤ τ * (Fintype.card ι : ℝ) * (maxActions A : ℝ))
    (hβ0 : 0 < β₀) (hβ1 : β₀ ≤ 1) (hα1 : β₀ / timescaleSep R r τ ≤ 1)
    (hα_bd : β₀ / timescaleSep R r τ ≤ r * δ / ((maxActions A : ℝ) * (Fintype.card ι : ℝ)))
    (hη : η ∈ Set.Ioo 0 1) {k₀ : ℕ}
    (hk₀ : (2 * η / ((1 - 2 * r) * β₀)) ^ (1 / (1 - η)) ≤ (k₀ : ℝ))
    {α β : ℕ → ℝ} (hβ_seq : ∀ k, β (k + 1) = β₀ / ((k + 1 + k₀ : ℝ) ^ η))
    (hα_seq : ∀ k, α (k + 1) = (β₀ / ((k + 1 + k₀ : ℝ) ^ η)) / timescaleSep R r τ)
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    {K : ℕ} (hgood : IsDeltaGood δ K π)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ) :
    ∫ ω, nashGap R (π K ω) ∂μ ≤
      Real.exp (-((1 - 2 * r) * β₀ / (1 - η)) *
          ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η))) *
        (∫ ω, totLyap R τ (π 0 ω) (q 0 ω) ∂μ) +
        2 * (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) / (1 - 2 * r) +
        10 * (Fintype.card ι : ℝ) ^ 2 * (maxActions A : ℝ) * ‖R‖ ^ 2 * β₀ /
          ((1 - 2 * r) * (timescaleSep R r τ) ^ 2 * δ * ((K + k₀ : ℝ) ^ η)) := by
  let N : ℝ := (Fintype.card ι : ℝ); let Amax : ℝ := (maxActions A : ℝ)
  let c : ℝ := timescaleSep R r τ; let γ : ℝ := 1 - 2 * r; let θ : ℝ := γ / 2
  let C₁ : ℝ := 2 * N * τ * Real.log Amax; let C₂ : ℝ := 5 * N ^ 2 * Amax * ‖R‖ ^ 2 / (δ * c ^ 2)
  let C₃ : ℝ := 2 / γ
  have hγ0 : 0 < γ := by dsimp [γ]; linarith only [hr.2]
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith only [hr.1]
  have hθ0 : 0 < θ := by dsimp [θ]; linarith only [hγ0]
  have hC₃0 : 0 < C₃ := by dsimp [C₃]; positivity
  have hAmax_pos : 1 ≤ (maxActions A : ℝ) := by exact_mod_cast (maxActions_pos (A := A))
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]; exact mul_nonneg (by positivity) (Real.log_nonneg hAmax_pos)
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let T : ℕ → ℝ := fun k ↦ ∫ ω, totLyap R τ (π k ω) (q k ω) ∂μ
  have hT0 : 0 ≤ T 0 := by
    obtain ⟨_, _, _, hprob, _, _, _⟩ := (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
    exact integral_nonneg fun ω ↦ totLyap_nonneg hR hτ0 (hprob 0 ω) (q 0 ω)
  have hb_le : ∀ m : ℕ, β₀ / ((m + 1 + k₀ : ℝ) ^ η) ≤ β₀ := fun m ↦
    div_le_self hβ0.le (Real.one_le_rpow
      (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m,
        show (0 : ℝ) ≤ k₀ from Nat.cast_nonneg k₀]) hη.1.le)
  have hb_nn : ∀ m : ℕ, 0 ≤ β₀ / ((m + 1 + k₀ : ℝ) ^ η) := fun m ↦ by positivity
  have hb1 : β₀ / ((1 + k₀ : ℝ) ^ η) ≤ C₃ := by
    have h1_C₃ : (1 : ℝ) ≤ C₃ := by dsimp [C₃]; rw [le_div_iff₀ hγ0]; linarith only [hγ1]
    simpa only [Nat.cast_zero, zero_add] using (hb_le 0).trans (hβ1.trans h1_C₃)
  have hgap : 1 / C₃ + θ ≤ γ := by dsimp [C₃, θ]; field_simp [hγ0.ne']; linarith
  have hk₀' : (η / (θ * β₀)) ^ (1 / (1 - η)) ≤ (1 + k₀ : ℝ) := by
    rw [show η / (θ * β₀) = 2 * η / ((1 - 2 * r) * β₀) by
      dsimp [θ, γ]; rw [div_mul_eq_mul_div, div_div_eq_mul_div]; congr 1; ring]
    exact hk₀.trans (by linarith)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [timescaleSep_def]
    exact div_pos (mul_pos (mul_pos hr.1 (by linarith only [hr.2])) (pow_pos hτ0 3))
      (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
  have hstep_bd : ∀ m < K, γ * (β₀ / ((m + 1 + k₀ : ℝ) ^ η)) ≤ 1 := fun m _ ↦
    (mul_le_mul hγ1 ((hb_le m).trans hβ1) (hb_nn m) zero_le_one).trans_eq (mul_one 1)
  have hstep : ∀ m < K,
      T (m + 1) ≤ (1 - γ * (β₀ / ((m + 1 + k₀ : ℝ) ^ η))) * T m +
        (β₀ / ((m + 1 + k₀ : ℝ) ^ η)) * C₁ + (β₀ / ((m + 1 + k₀ : ℝ) ^ η)) ^ 2 * C₂ := by
    intro m hm
    have hα_m1 : α (m + 1) ≤ 1 := by
      rw [hα_seq m]; exact (div_le_div_of_nonneg_right (hb_le m) hc_pos.le).trans hα1
    have hα_mbd : α (m + 1) ≤ r * δ / (Amax * N) := by
      rw [hα_seq m]; exact (div_le_div_of_nonneg_right (hb_le m) hc_pos.le).trans hα_bd
    have hdr := integral_totLyap_succ_totalDrift_le hR hτ0 hτ1 hr hδ hproc hgood hint0 hm hRpos
      hc_le (by rw [hα_seq m, hβ_seq m])
      ⟨hβ_seq m ▸ hb_nn m, hβ_seq m ▸ ((hb_le m).trans hβ1)⟩ hα_m1 hα_mbd hc_bd
    rw [hβ_seq m, hα_seq m] at hdr
    refine hdr.trans_eq ?_
    dsimp only [T, γ, C₁, C₂, c, N, Amax]
    field_simp [hc_pos.ne']
  have hunroll := scalar_invPoly_drift_unroll_gen (T := T) hη hβ0 hγ0 hθ0 hC₁ hC₂ hC₃0 hT0 hb1 hgap
    hk₀' hstep_bd hstep
  refine (integral_nashGap_le_totLyap hR hτ0 hδ hproc hgood hint0).trans (hunroll.trans_eq ?_)
  have hmid_eq : C₁ / γ = 2 * (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) / (1 - 2 * r) :=
    rfl
  have hlast_eq : C₃ * C₂ * (β₀ / ((K + k₀ : ℝ) ^ η)) =
      10 * (Fintype.card ι : ℝ) ^ 2 * (maxActions A : ℝ) * ‖R‖ ^ 2 * β₀ /
        ((1 - 2 * r) * (timescaleSep R r τ) ^ 2 * δ * ((K + k₀ : ℝ) ^ η)) := by
    dsimp only [C₂, C₃, γ, c, N, Amax]
    rw [div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  dsimp only [T, γ]
  rw [hmid_eq, hlast_eq]

end DriftPartial

/-! ### 2. Feasibility and Conditional Complexity (`LemNGBoundPartial`) -/

section NGBoundPartial

variable {ι : Type*} {A : ι → Type*}

lemma log_maxActions_ge_log_two [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    (hAmax : 2 ≤ maxActions A) : Real.log 2 ≤ Real.log (maxActions A : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hAmax)

lemma tauChoice_pos [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)] (hAmax : 2 ≤ maxActions A)
    {r ε : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (hε : 0 < ε) :
    0 < tauChoice (Fintype.card ι) (maxActions A) r ε := by
  rw [tauChoice_def]
  have hlog : 0 < Real.log (maxActions A : ℝ) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_maxActions_ge_log_two hAmax)
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h12r : 0 < 1 - 2 * r := by linarith only [hr.2]
  positivity

lemma tauChoice_le_quarter_eps [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    (hAmax : 2 ≤ maxActions A) {r ε : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (hε : 0 < ε) :
    tauChoice (Fintype.card ι) (maxActions A) r ε ≤ ε / 4 := by
  rw [tauChoice_def]
  have hN : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have h6log : (4 : ℝ) ≤ 6 * (Fintype.card ι : ℝ) * Real.log (maxActions A : ℝ) := by
    have hlog2 := Real.log_two_gt_d9
    nlinarith [log_maxActions_ge_log_two (A := A) hAmax]
  have h12r : 1 - 2 * r ≤ 1 := by linarith only [hr.1]
  rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
  nlinarith

lemma timescaleSep_le_r_quarter [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {r ε : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεR : ε ≤ 4 * ‖R‖ ^ 2) :
    timescaleSep R r (tauChoice (Fintype.card ι) (maxActions A) r ε) ≤ r / 4 := by
  let τ := tauChoice (Fintype.card ι) (maxActions A) r ε
  have hτ0 : 0 < τ := tauChoice_pos hAmax hr hε
  have hτq : τ ≤ ε / 4 := tauChoice_le_quarter_eps hAmax hr hε
  have hτ1 : τ ≤ 1 := hτq.trans (by linarith)
  have hτR : τ ≤ ‖R‖ ^ 2 := hτq.trans (by linarith)
  have hτ3 : τ ^ 3 ≤ ‖R‖ ^ 2 := by
    have hτ_sq : τ ^ 2 ≤ 1 := by nlinarith
    have hp : τ ^ 3 ≤ τ := by
      have : τ ^ 3 = τ * τ ^ 2 := by ring
      nlinarith
    exact hp.trans hτR
  rw [timescaleSep_def]
  have hden : 0 < 4 * ‖R‖ ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
  have hr0 : 0 < r := hr.1
  have h1r_pos : 0 < 1 - r := by linarith [hr.2]
  have h1r : r * (1 - r) ≤ r := by nlinarith
  have hmul : r * (1 - r) * τ ^ 3 * 4 ≤ r * (1 - r) * ‖R‖ ^ 2 * 4 := by
    nlinarith [mul_nonneg hr0.le h1r_pos.le]
  exact hmul.trans (by nlinarith [sq_nonneg ‖R‖])

lemma tauChoice_hc_bd [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {r ε δ : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεR : ε ≤ 4 * ‖R‖ ^ 2) (hδ : δ ∈ Set.Ioc 0 1) :
    8 * δ * (timescaleSep R r (tauChoice (Fintype.card ι) (maxActions A) r ε)) ^ 2 ≤
      tauChoice (Fintype.card ι) (maxActions A) r ε *
        (Fintype.card ι : ℝ) * (maxActions A : ℝ) := by
  let τ := tauChoice (Fintype.card ι) (maxActions A) r ε
  have hτ0 : 0 < τ := tauChoice_pos hAmax hr hε
  have hτq : τ ≤ ε / 4 := tauChoice_le_quarter_eps hAmax hr hε
  have hτ1 : τ ≤ 1 := hτq.trans (by linarith)
  have hτR : τ ≤ ‖R‖ ^ 2 := hτq.trans (by linarith)
  have hr0 : 0 < r := hr.1
  have h1r_pos : 0 < 1 - r := by linarith [hr.2]
  have hc_pos : 0 ≤ timescaleSep R r τ := by
    rw [timescaleSep_def]; positivity
  have hcr : timescaleSep R r τ ≤ r :=
    (timescaleSep_le_r_quarter R hRpos hAmax hr hε hε1 hεR).trans (by linarith [hr.1])
  have hc2 : (timescaleSep R r τ) ^ 2 ≤ r * (r * (1 - r) * τ ^ 3 / (4 * ‖R‖ ^ 2)) := by
    rw [sq, ← timescaleSep_def]
    exact mul_le_mul_of_nonneg_right hcr hc_pos
  have hc2' : 8 * δ * (timescaleSep R r τ) ^ 2 ≤ 2 * τ := by
    have hr_sq : r ^ 2 * (1 - r) ≤ 1 / 4 := by nlinarith [hr.1, hr.2]
    have hterm : r * (r * (1 - r) * τ ^ 3 / (4 * ‖R‖ ^ 2)) ≤ τ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
        (by norm_num : (0 : ℝ) < 4)]
      have h5 : τ ^ 3 ≤ τ * ‖R‖ ^ 2 := by
        have hsq : τ ^ 2 ≤ 1 := by nlinarith
        have hcube : τ ^ 3 ≤ τ := by
          have : τ ^ 3 = τ * τ ^ 2 := by ring
          nlinarith
        have : τ ^ 3 * 1 ≤ τ * ‖R‖ ^ 2 := by nlinarith [hτR]
        nlinarith [sq_nonneg ‖R‖]
      have hlhs : r * (r * (1 - r) * τ ^ 3) * 4 = (4 * (r ^ 2 * (1 - r))) * τ ^ 3 := by ring
      rw [hlhs]
      calc (4 * (r ^ 2 * (1 - r))) * τ ^ 3
          ≤ 1 * (τ * ‖R‖ ^ 2) := mul_le_mul (by linarith) h5 (by positivity) (by positivity)
        _ ≤ τ * (4 * ‖R‖ ^ 2) := by nlinarith [sq_nonneg ‖R‖]
    have h2 : δ * (timescaleSep R r τ) ^ 2 ≤ 1 * (τ / 4) :=
      mul_le_mul hδ.2 (hc2.trans hterm) (sq_nonneg _) zero_le_one
    linarith
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hA2 : (2 : ℝ) ≤ (maxActions A : ℝ) := by exact_mod_cast hAmax
  have hNA : (2 : ℝ) ≤ (Fintype.card ι : ℝ) * (maxActions A : ℝ) := by nlinarith
  exact hc2'.trans (by nlinarith [hτ0, hNA])

lemma alpha_betaChoice_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {r ε δ : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεR : ε ≤ 4 * ‖R‖ ^ 2) (hδ : δ ∈ Set.Ioc 0 1) :
    betaChoice R (Fintype.card ι) (maxActions A) ε r δ /
        timescaleSep R r (tauChoice (Fintype.card ι) (maxActions A) r ε) ≤
      r * δ / ((maxActions A : ℝ) * (Fintype.card ι : ℝ)) := by
  let τ := tauChoice (Fintype.card ι) (maxActions A) r ε
  let c := timescaleSep R r τ
  have hτ0 : 0 < τ := tauChoice_pos hAmax hr hε
  have hc_pos : 0 < c := by
    dsimp [c]; rw [timescaleSep_def]
    exact div_pos (mul_pos (mul_pos hr.1 (by linarith only [hr.2])) (pow_pos hτ0 3))
      (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
  have hc_le : c ≤ r / 4 := timescaleSep_le_r_quarter R hRpos hAmax hr hε hε1 hεR
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hA2 : (2 : ℝ) ≤ (maxActions A : ℝ) := by exact_mod_cast hAmax
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := by linarith
  have hδ0 : 0 < δ := hδ.1
  rw [betaChoice_def]
  change (1 - 2 * r) * c ^ 2 * δ * ε /
      (15 * (maxActions A : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2) / c ≤
    r * δ / ((maxActions A : ℝ) * (Fintype.card ι : ℝ))
  have hsimp : (1 - 2 * r) * c ^ 2 * δ * ε /
      (15 * (maxActions A : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2) / c =
      (1 - 2 * r) * c * δ * ε /
        (15 * (maxActions A : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2) := by
    field_simp [hc_pos.ne']
  rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
  have h12r : 0 < 1 - 2 * r := by linarith only [hr.2]
  have hr0 : 0 < r := hr.1
  have hnum : (1 - 2 * r) * c * δ * ε ≤ r * δ * ‖R‖ ^ 2 := by
    have h1 : (1 - 2 * r) * c ≤ r / 4 := by nlinarith [hr.1, hc_pos]
    have h2 : (1 - 2 * r) * c * δ ≤ (r / 4) * δ := mul_le_mul_of_nonneg_right h1 hδ.1.le
    exact (mul_le_mul h2 hεR hε.le (by positivity)).trans_eq (by ring)
  have h1AN : (1 : ℝ) ≤ 15 * (maxActions A : ℝ) * (Fintype.card ι : ℝ) := by nlinarith
  have hden : (maxActions A : ℝ) * (Fintype.card ι : ℝ) ≤
      15 * (maxActions A : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 2 := by
    calc (maxActions A : ℝ) * (Fintype.card ι : ℝ)
        ≤ (15 * (maxActions A : ℝ) * (Fintype.card ι : ℝ)) *
            ((maxActions A : ℝ) * (Fintype.card ι : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h1AN
      _ = 15 * (maxActions A : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 2 := by ring
  exact (mul_le_mul hnum hden (by positivity) (by positivity)).trans_eq (by ring)

lemma betaChoice_pos [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {r ε δ : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < betaChoice R (Fintype.card ι) (maxActions A) ε r δ := by
  have hτ0 : 0 < tauChoice (Fintype.card ι) (maxActions A) r ε := tauChoice_pos hAmax hr hε
  have hc_pos : 0 < timescaleSep R r (tauChoice (Fintype.card ι) (maxActions A) r ε) := by
    rw [timescaleSep_def]
    exact div_pos (mul_pos (mul_pos hr.1 (by linarith only [hr.2])) (pow_pos hτ0 3))
      (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
  rw [betaChoice_def]
  have h12r : 0 < 1 - 2 * r := by linarith only [hr.2]
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

lemma betaChoice_le_r_div_sixty [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {r ε δ : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεR : ε ≤ 4 * ‖R‖ ^ 2) (hδ : δ ∈ Set.Ioc 0 1) :
    betaChoice R (Fintype.card ι) (maxActions A) ε r δ ≤ r / 60 := by
  let τ := tauChoice (Fintype.card ι) (maxActions A) r ε
  let c := timescaleSep R r τ
  have hτ0 : 0 < τ := tauChoice_pos hAmax hr hε
  have hc_pos : 0 < c := by
    dsimp [c]; rw [timescaleSep_def]
    exact div_pos (mul_pos (mul_pos hr.1 (by linarith only [hr.2])) (pow_pos hτ0 3))
      (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
  have hc_le : c ≤ r / 4 := timescaleSep_le_r_quarter R hRpos hAmax hr hε hε1 hεR
  have hc1 : c ≤ 1 := hc_le.trans (by linarith [hr.2])
  have hc2 : c ^ 2 ≤ r / 4 := by nlinarith [hc_pos.le, hc_le, hc1]
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hA2 : (2 : ℝ) ≤ (maxActions A : ℝ) := by exact_mod_cast hAmax
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := by linarith
  rw [betaChoice_def, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 60)]
  have h12r : 0 < 1 - 2 * r := by linarith only [hr.2]
  have hr0 : 0 < r := hr.1
  have hδ0 : 0 < δ := hδ.1
  have hnum : (1 - 2 * r) * c ^ 2 * δ * ε ≤ r * ‖R‖ ^ 2 := by
    have h1 : (1 - 2 * r) * c ^ 2 * δ ≤ r / 4 :=
      (mul_le_mul (mul_le_mul (by linarith [hr.1]) hc2 (sq_nonneg c) zero_le_one)
        hδ.2 hδ.1.le (by positivity)).trans_eq (by ring)
    exact (mul_le_mul h1 hεR hε.le (by positivity)).trans_eq (by ring)
  have hden : (60 : ℝ) ≤ 15 * (maxActions A : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 2 := by
    have hA_sq : (4 : ℝ) ≤ (maxActions A : ℝ) ^ 2 := by nlinarith
    have hN_sq : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by nlinarith
    nlinarith
  calc (1 - 2 * r) * c ^ 2 * δ * ε * 60
      ≤ (r * ‖R‖ ^ 2) * 60 := mul_le_mul_of_nonneg_right hnum (by norm_num)
    _ = r * (60 * ‖R‖ ^ 2) := by ring
    _ ≤ r * (15 * (maxActions A : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ‖R‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hden (sq_nonneg ‖R‖)).trans_eq (by ring)) hr.1.le

/-- Repaired `\label{LemNGBoundPartial}(a)`: iteration complexity for constant stepsizes
$\beta_0 \in (0, \beta(\varepsilon, r, \delta)]$ along $\delta$-good trajectories. -/
theorem lemNGBoundPartial_const [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {r ε δ β₀ : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεR : ε ≤ 4 * ‖R‖ ^ 2) (hδ : δ ∈ Set.Ioc 0 1)
    (hβ : β₀ ∈ Set.Ioc 0 (betaChoice R (Fintype.card ι) (maxActions A) ε r δ))
    {α β : ℕ → ℝ} (hβ_seq : ∀ k, β (k + 1) = β₀)
    (hα_seq : ∀ k, α (k + 1) = β₀ /
      timescaleSep R r (tauChoice (Fintype.card ι) (maxActions A) r ε))
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R
      (tauChoice (Fintype.card ι) (maxActions A) r ε) α β π q act)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ)
    {K : ℕ} (hgood : IsDeltaGood δ K π)
    (hK : max 0 (Real.log (ε / (3 * ∫ ω, totLyap R
          (tauChoice (Fintype.card ι) (maxActions A) r ε) (π 0 ω) (q 0 ω) ∂μ)) /
        Real.log (1 - β₀ * (1 - 2 * r))) ≤ (K : ℝ)) :
    ∫ ω, nashGap R (π K ω) ∂μ ≤ ε := by
  let τ := tauChoice (Fintype.card ι) (maxActions A) r ε
  let c := timescaleSep R r τ
  let N : ℝ := (Fintype.card ι : ℝ); let Amax : ℝ := (maxActions A : ℝ)
  have hτ0 : 0 < τ := tauChoice_pos hAmax hr hε0
  have hτ1 : τ ≤ 1 := (tauChoice_le_quarter_eps hAmax hr hε0).trans (by linarith)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [timescaleSep_def]
    exact div_pos (mul_pos (mul_pos hr.1 (by linarith only [hr.2])) (pow_pos hτ0 3))
      (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
  have hc_le : c ≤ r := (timescaleSep_le_r_quarter R hRpos hAmax hr hε0 hε1 hεR).trans
    (by linarith [hr.1])
  have hc_bd := tauChoice_hc_bd R hRpos hAmax hr hε0 hε1 hεR hδ
  have hβ120 : β₀ ≤ r / 60 := hβ.2.trans (betaChoice_le_r_div_sixty R hRpos hAmax hr hε0 hε1 hεR hδ)
  have hβ1 : β₀ ≤ 1 := hβ120.trans (by linarith [hr.2])
  have hα_bd : β₀ / c ≤ r * δ / (Amax * N) :=
    (div_le_div_of_nonneg_right hβ.2 hc_pos.le).trans
      (alpha_betaChoice_le R hRpos hAmax hr hε0 hε1 hεR hδ)
  have hN1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := ι)
  have hA2 : (2 : ℝ) ≤ Amax := by dsimp [Amax]; exact_mod_cast hAmax
  have hNpos : 0 < N := by linarith
  have hApos : 0 < Amax := by linarith
  have h12r : 0 < 1 - 2 * r := by linarith only [hr.2]
  have hδ0 : 0 < δ := hδ.1
  have hα1 : β₀ / c ≤ 1 := hα_bd.trans <| by
    rw [div_le_one (mul_pos hApos hNpos)]
    nlinarith [hr.2, hδ.2]
  have hdr := lemDriftPartial_const hR hRpos hτ0 hτ1 hr hδ.1 hc_le hc_bd hβ.1 hβ1 hα1 hα_bd
    hβ_seq hα_seq hproc hgood hint0
  have h2 : 2 * N * τ * Real.log Amax / (1 - 2 * r) = ε / 3 := by
    have hN0 : (Fintype.card ι : ℝ) ≠ 0 := hNpos.ne'
    have hL0 : Real.log (maxActions A : ℝ) ≠ 0 :=
      (lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_maxActions_ge_log_two hAmax)).ne'
    dsimp only [τ, N, Amax]; rw [tauChoice_def]; field_simp [hN0, hL0, h12r.ne']; ring
  have h3 : 5 * N ^ 2 * Amax * ‖R‖ ^ 2 * β₀ / ((1 - 2 * r) * c ^ 2 * δ) ≤ ε / 3 := by
    have hden0 : 0 < (1 - 2 * r) * c ^ 2 * δ := by positivity
    have hmul := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ.2 (by positivity : 0 ≤ 5 * N ^ 2 * Amax * ‖R‖ ^ 2)) hden0.le
    refine hmul.trans ?_
    have heq : 5 * N ^ 2 * Amax * ‖R‖ ^ 2 *
        betaChoice R (Fintype.card ι) (maxActions A) ε r δ / ((1 - 2 * r) * c ^ 2 * δ) =
        ε / (3 * Amax) := by
      rw [betaChoice_def]
      field_simp [h12r.ne', hc_pos.ne', hδ0.ne', hRpos.ne', hNpos.ne', hApos.ne']
      ring
    rw [heq]; exact div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith)
  set T₁ : ℝ := ∫ ω, totLyap R τ (π 0 ω) (q 0 ω) ∂μ
  have hT₁_nn : 0 ≤ T₁ := by
    obtain ⟨_, _, _, hprob, _, _, _⟩ := (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
    exact integral_nonneg fun ω ↦ totLyap_nonneg hR hτ0 (hprob 0 ω) (q 0 ω)
  have hγ_pos : 0 < β₀ * (1 - 2 * r) := mul_pos hβ.1 h12r
  have hγ_lt1 : β₀ * (1 - 2 * r) < 1 := by nlinarith [hβ120, hr.1, hr.2]
  have h1 : (1 - β₀ * (1 - 2 * r)) ^ K * T₁ ≤ ε / 3 := by
    by_cases hT : 3 * T₁ ≤ ε
    · exact (mul_le_of_le_one_left hT₁_nn
        (pow_le_one₀ (by linarith only [hγ_lt1]) (by linarith only [hγ_pos]))).trans
        (by linarith)
    · push Not at hT
      have hT_pos : 0 < T₁ := by linarith
      have hlog_num : Real.log (ε / (3 * T₁)) < 0 :=
        Real.log_neg (by positivity) ((div_lt_one (by positivity)).mpr hT)
      have hlog_den : Real.log (1 - β₀ * (1 - 2 * r)) < 0 :=
        Real.log_neg (by linarith only [hγ_lt1]) (by linarith only [hγ_pos])
      have hK' : Real.log (ε / (3 * T₁)) / Real.log (1 - β₀ * (1 - 2 * r)) ≤ (K : ℝ) :=
        (le_max_right _ _).trans hK
      have hmul : (K : ℝ) * Real.log (1 - β₀ * (1 - 2 * r)) ≤ Real.log (ε / (3 * T₁)) := by
        have := mul_le_mul_of_nonpos_right hK' hlog_den.le
        rwa [div_mul_cancel₀ _ hlog_den.ne] at this
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hγ_lt1]),
        Real.exp_log (by positivity)] at hexp
      calc (1 - β₀ * (1 - 2 * r)) ^ K * T₁ ≤ (ε / (3 * T₁)) * T₁ :=
            mul_le_mul_of_nonneg_right hexp hT₁_nn
        _ = ε / 3 := by field_simp [hT_pos.ne']
  dsimp only [N, Amax, c] at h2 h3
  linarith only [hdr, h1, h2, h3]

/-- Repaired `\label{LemNGBoundPartial}(b)`: iteration complexity for inverse-polynomial stepsizes
`β_k = β₀ / (k + k₀)^η` along $\delta$-good trajectories, with `(1 + k₀)^(1 - η)` and
`k₀ ≥ (2 η / ((1 - 2 r) β₀))^(1 / (1 - η))`. -/
theorem lemNGBoundPartial_invPoly [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hR : IsZeroSumPolymatrixGame R) (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {r ε δ β₀ η : ℝ} (hr : r ∈ Set.Ioo 0 (1 / 2)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεR : ε ≤ 4 * ‖R‖ ^ 2) (hδ : δ ∈ Set.Ioc 0 1)
    (hβ : β₀ ∈ Set.Ioc 0 (betaChoice R (Fintype.card ι) (maxActions A) ε r δ))
    (hη : η ∈ Set.Ioo 0 1) {k₀ : ℕ}
    (hk₀ : (2 * η / ((1 - 2 * r) * β₀)) ^ (1 / (1 - η)) ≤ (k₀ : ℝ))
    {α β : ℕ → ℝ} (hβ_seq : ∀ k, β (k + 1) = β₀ / ((k + 1 + k₀ : ℝ) ^ η))
    (hα_seq : ∀ k, α (k + 1) = (β₀ / ((k + 1 + k₀ : ℝ) ^ η)) /
      timescaleSep R r (tauChoice (Fintype.card ι) (maxActions A) r ε))
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R
      (tauChoice (Fintype.card ι) (maxActions A) r ε) α β π q act)
    (hint0 : Integrable (fun ω ↦ qLyap R (π 0 ω) (q 0 ω)) μ)
    {K : ℕ} (hgood : IsDeltaGood δ K π)
    (hK : ((1 - η) / ((1 - 2 * r) * β₀) * max 0 (Real.log (3 * (∫ ω, totLyap R
          (tauChoice (Fintype.card ι) (maxActions A) r ε) (π 0 ω) (q 0 ω) ∂μ) / ε)) +
        (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ) - 1 ≤ (K : ℝ)) :
    ∫ ω, nashGap R (π K ω) ∂μ ≤ ε := by
  let τ := tauChoice (Fintype.card ι) (maxActions A) r ε
  let c := timescaleSep R r τ
  let N : ℝ := (Fintype.card ι : ℝ); let Amax : ℝ := (maxActions A : ℝ)
  have hτ0 : 0 < τ := tauChoice_pos hAmax hr hε0
  have hτ1 : τ ≤ 1 := (tauChoice_le_quarter_eps hAmax hr hε0).trans (by linarith)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [timescaleSep_def]
    exact div_pos (mul_pos (mul_pos hr.1 (by linarith only [hr.2])) (pow_pos hτ0 3))
      (mul_pos (by norm_num) (sq_pos_of_pos hRpos))
  have hc_le : c ≤ r := (timescaleSep_le_r_quarter R hRpos hAmax hr hε0 hε1 hεR).trans
    (by linarith [hr.1])
  have hc_bd := tauChoice_hc_bd R hRpos hAmax hr hε0 hε1 hεR hδ
  have hβ120 : β₀ ≤ r / 60 := hβ.2.trans (betaChoice_le_r_div_sixty R hRpos hAmax hr hε0 hε1 hεR hδ)
  have hβ1 : β₀ ≤ 1 := hβ120.trans (by linarith [hr.2])
  have hα_bd : β₀ / c ≤ r * δ / (Amax * N) :=
    (div_le_div_of_nonneg_right hβ.2 hc_pos.le).trans
      (alpha_betaChoice_le R hRpos hAmax hr hε0 hε1 hεR hδ)
  have hN1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := ι)
  have hA2 : (2 : ℝ) ≤ Amax := by dsimp [Amax]; exact_mod_cast hAmax
  have hNpos : 0 < N := by linarith
  have hApos : 0 < Amax := by linarith
  have h12r : 0 < 1 - 2 * r := by linarith only [hr.2]
  have hδ0 : 0 < δ := hδ.1
  have hα1 : β₀ / c ≤ 1 := hα_bd.trans <| by
    rw [div_le_one (mul_pos hApos hNpos)]
    nlinarith [hr.2, hδ.2]
  have hdr := lemDriftPartial_invPoly hR hRpos hτ0 hτ1 hr hδ.1 hc_le hc_bd hβ.1 hβ1 hα1 hα_bd
    hη hk₀ hβ_seq hα_seq hproc hgood hint0
  have hk₀_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by
    have hpos : (0 : ℝ) < (2 * η / ((1 - 2 * r) * β₀)) ^ (1 / (1 - η)) :=
      Real.rpow_pos_of_pos (div_pos (mul_pos zero_lt_two hη.1) (mul_pos h12r hβ.1)) _
    exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp (hpos.trans_le hk₀)))
  have hKk₀_pos : 0 < (K + k₀ : ℝ) := by linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
  have hKk₀_ge1 : (1 : ℝ) ≤ ((K + k₀ : ℝ) ^ η) :=
    Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]) hη.1.le
  have hKk₀_rpow_pos : 0 < (K + k₀ : ℝ) ^ η := Real.rpow_pos_of_pos hKk₀_pos η
  have h2 : 2 * N * τ * Real.log Amax / (1 - 2 * r) = ε / 3 := by
    have hN0 : (Fintype.card ι : ℝ) ≠ 0 := hNpos.ne'
    have hL0 : Real.log (maxActions A : ℝ) ≠ 0 :=
      (lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_maxActions_ge_log_two hAmax)).ne'
    dsimp only [τ, N, Amax]; rw [tauChoice_def]; field_simp [hN0, hL0, h12r.ne']; ring
  have h3 : 10 * N ^ 2 * Amax * ‖R‖ ^ 2 * β₀ / ((1 - 2 * r) * c ^ 2 * δ * ((K + k₀ : ℝ) ^ η)) ≤
      ε / 3 := by
    have hden0 : 0 < (1 - 2 * r) * c ^ 2 * δ * ((K + k₀ : ℝ) ^ η) := by positivity
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ.2 (by positivity : 0 ≤ 10 * N ^ 2 * Amax * ‖R‖ ^ 2)) hden0.le
    refine h1.trans ?_
    have heq : 10 * N ^ 2 * Amax * ‖R‖ ^ 2 *
        betaChoice R (Fintype.card ι) (maxActions A) ε r δ /
          ((1 - 2 * r) * c ^ 2 * δ * ((K + k₀ : ℝ) ^ η)) =
        (2 * ε / (3 * Amax)) / ((K + k₀ : ℝ) ^ η) := by
      rw [betaChoice_def]
      field_simp [h12r.ne', hc_pos.ne', hδ0.ne', hRpos.ne', hNpos.ne', hApos.ne',
        hKk₀_rpow_pos.ne']
      ring
    rw [heq]
    have hnum : 2 * ε / (3 * Amax) ≤ ε / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]; nlinarith
    exact (div_le_self (by positivity) hKk₀_ge1).trans hnum
  set T₁ : ℝ := ∫ ω, totLyap R τ (π 0 ω) (q 0 ω) ∂μ
  have hT₁_nn : 0 ≤ T₁ := by
    obtain ⟨_, _, _, hprob, _, _, _⟩ := (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
    exact integral_nonneg fun ω ↦ totLyap_nonneg hR hτ0 (hprob 0 ω) (q 0 ω)
  have h1mη : 0 < 1 - η := by linarith only [hη.2]
  have h1 : Real.exp (-((1 - 2 * r) * β₀ / (1 - η)) *
      ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η))) * T₁ ≤ ε / 3 := by
    by_cases hT : 3 * T₁ ≤ ε
    · have hbase : (1 + k₀ : ℝ) ≤ (K + k₀ + 1 : ℝ) := by
        linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K]
      have hpow : (1 + k₀ : ℝ) ^ (1 - η) ≤ (K + k₀ + 1 : ℝ) ^ (1 - η) :=
        Real.rpow_le_rpow (by positivity) hbase h1mη.le
      have hexp : Real.exp (-((1 - 2 * r) * β₀ / (1 - η)) *
          ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg
          (mul_nonneg h12r.le hβ.1.le) h1mη.le)) (sub_nonneg.mpr hpow)
      exact (mul_le_of_le_one_left hT₁_nn hexp).trans (by linarith)
    · push Not at hT
      have hT_pos : 0 < T₁ := by linarith
      have hlog_pos : 0 < Real.log (3 * T₁ / ε) := Real.log_pos ((one_lt_div hε0).mpr hT)
      have hmax : max 0 (Real.log (3 * T₁ / ε)) = Real.log (3 * T₁ / ε) :=
        max_eq_right hlog_pos.le
      have hβ0 : 0 < β₀ := hβ.1
      have hK' : ((1 - η) / ((1 - 2 * r) * β₀) * Real.log (3 * T₁ / ε) +
          (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) ≤ (K + k₀ + 1 : ℝ) := by
        rw [hmax] at hK; linarith
      have hbase_pos : 0 < (1 - η) / ((1 - 2 * r) * β₀) * Real.log (3 * T₁ / ε) +
          (1 + k₀ : ℝ) ^ (1 - η) := by positivity
      have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hbase_pos _).le hK' h1mη.le
      rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel h1mη.ne', Real.rpow_one] at hpow
      have hmul : Real.log (3 * T₁ / ε) ≤
          ((1 - 2 * r) * β₀ / (1 - η)) * ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) := by
        have hm := mul_le_mul_of_nonneg_left (show (1 - η) / ((1 - 2 * r) * β₀) *
            Real.log (3 * T₁ / ε) ≤ (K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η) by
            linarith only [hpow]) (div_nonneg (mul_nonneg h12r.le hβ0.le) h1mη.le)
        rwa [show ((1 - 2 * r) * β₀ / (1 - η)) *
            ((1 - η) / ((1 - 2 * r) * β₀) * Real.log (3 * T₁ / ε)) = Real.log (3 * T₁ / ε) by
            field_simp [h1mη.ne', h12r.ne', hβ0.ne']] at hm
      have hexp : Real.exp (-((1 - 2 * r) * β₀ / (1 - η)) *
          ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η))) ≤ ε / (3 * T₁) := by
        have h1 := Real.exp_le_exp.mpr (by linarith only [hmul] :
          -((1 - 2 * r) * β₀ / (1 - η)) * ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) ≤
            -Real.log (3 * T₁ / ε))
        rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1
      calc Real.exp (-((1 - 2 * r) * β₀ / (1 - η)) *
            ((K + k₀ + 1 : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η))) * T₁ ≤ (ε / (3 * T₁)) * T₁ :=
            mul_le_mul_of_nonneg_right hexp hT₁_nn
        _ = ε / 3 := by field_simp [hT_pos.ne']
  dsimp only [N, Amax, c] at h2 h3
  linarith only [hdr, h1, h2, h3]

end NGBoundPartial

/-! ### 3. Boundary Control (`LemUpperBound_general`, `LemUpperBoundFull`, `LemUpperBound`) -/

section BoundaryControl

variable {ι : Type*} {A : ι → Type*}

lemma algPartialStrategyStep_ge [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ β' : ℝ} (hβ0 : 0 ≤ β') (_hβ1 : β' ≤ 1)
    {π : ∀ i, A i → ℝ} (q : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    (1 - β') * π i a ≤ algPartialStrategyStep τ β' π q i a := by
  rw [algPartialStrategyStep_apply]
  have hpos := mul_nonneg hβ0 (regBestResp_pos τ (q i) a).le
  linarith

private lemma prod_one_sub_pi_lower [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    {τ : ℝ} {α β : ℕ → ℝ} {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    {k : ℕ} (hβ_step : ∀ j < k, β (j + 1) ∈ Set.Icc 0 1) (ω : Ω) (i : ι) (a : A i) :
    (maxActions A : ℝ)⁻¹ * ∏ j ∈ Finset.range k, (1 - β (j + 1)) ≤ π k ω i a := by
  obtain ⟨_, _, _, _, hπ_step, _, _⟩ := (isAlgPartialProcess_iff μ ℱ R τ α β π q act).mp hproc
  induction k with
  | zero => simpa using hinit ω i a
  | succ k ih =>
    have hstep := hβ_step k (Nat.lt_succ_self k)
    have h1 := algPartialStrategyStep_ge (τ := τ) hstep.1 hstep.2 (q k ω) i a (π := π k ω)
    rw [← hπ_step k ω] at h1
    have h2 := mul_le_mul_of_nonneg_left (ih fun j hj ↦ hβ_step j (Nat.lt_succ_of_lt hj))
      (sub_nonneg.mpr hstep.2)
    calc (maxActions A : ℝ)⁻¹ * ∏ j ∈ Finset.range (k + 1), (1 - β (j + 1))
        = (1 - β (k + 1)) * ((maxActions A : ℝ)⁻¹ * ∏ j ∈ Finset.range k, (1 - β (j + 1))) := by
          rw [Finset.prod_range_succ]; ring
      _ ≤ (1 - β (k + 1)) * π k ω i a := h2
      _ ≤ π (k + 1) ω i a := h1

/-- `\label{LemUpperBound_general}(a)`: constant-stepsize sufficient condition for `δ`-goodness. -/
theorem lemUpperBound_general_const [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    {τ δ β₀ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hβ0 : β₀ ∈ Set.Ioo 0 1)
    {α β : ℕ → ℝ} (hβ_seq : ∀ j, β (j + 1) = β₀)
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    {K : ℕ} (hK : (K : ℝ) ≤ Real.log ((maxActions A : ℝ) * δ) / Real.log (1 - β₀)) :
    IsDeltaGood δ K π := by
  rw [isDeltaGood_iff]; intro k hk ω i a
  have hk_le : (k : ℝ) ≤ Real.log ((maxActions A : ℝ) * δ) / Real.log (1 - β₀) :=
    (Nat.cast_le.mpr hk.le).trans hK
  have hlog_neg : Real.log (1 - β₀) < 0 := Real.log_neg (by linarith [hβ0.2]) (by linarith [hβ0.1])
  have hmul : Real.log ((maxActions A : ℝ) * δ) ≤ (k : ℝ) * Real.log (1 - β₀) := by
    have := mul_le_mul_of_nonpos_right hk_le hlog_neg.le
    rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
  have hexp := Real.exp_le_exp.mpr hmul
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
  rw [Real.exp_log (mul_pos hApos hδ.1), Real.exp_nat_mul,
    Real.exp_log (by linarith [hβ0.2])] at hexp
  have hprod := prod_one_sub_pi_lower hproc hinit
    (fun j _ ↦ by rw [hβ_seq j]; exact ⟨hβ0.1.le, hβ0.2.le⟩) ω i a (k := k)
  simp_rw [hβ_seq, Finset.prod_const, Finset.card_range] at hprod
  have hδ' : δ ≤ (maxActions A : ℝ)⁻¹ * (1 - β₀) ^ k := by
    rw [← div_eq_inv_mul, le_div_iff₀ hApos]; linarith
  exact hδ'.trans hprod

private lemma sum_Ico_rpow_inv_le {η : ℝ} (hη : η ∈ Set.Ioo 0 1) {k : ℕ} (hk1 : 1 ≤ k)
    (k₀ : ℕ) :
    ∑ m ∈ Finset.Ico 1 k, ((m + 1 + k₀ : ℝ) ^ η)⁻¹ ≤
      ((k + k₀ : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η) := by
  have h1mη : 0 < 1 - η := by linarith [hη.2]
  by_cases hk : k ≤ 1
  · obtain rfl : k = 1 := by omega
    simp
  · push Not at hk
    have hterm (m : ℕ) (hm : m ∈ Finset.Ico 1 k) :
        ((m + 1 + k₀ : ℝ) ^ η)⁻¹ ≤
          ((m + 1 + k₀ : ℝ) ^ (1 - η) - (m + k₀ : ℝ) ^ (1 - η)) / (1 - η) := by
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      let a : ℝ := (m + k₀ : ℝ); let b : ℝ := a + 1
      have ha : 0 < a := by dsimp [a]; positivity
      have hdiff : ∀ x ∈ Set.Icc a b,
          HasDerivAt (fun t : ℝ ↦ t ^ (1 - η) / (1 - η)) (x ^ (-η)) x := fun x hx ↦
        ((Real.hasDerivAt_rpow_const (p := 1 - η)
          (Or.inl (lt_of_lt_of_le ha hx.1).ne')).div_const (1 - η)).congr_deriv
            (by rw [show 1 - η - 1 = -η by ring, mul_div_cancel_left₀ _ h1mη.ne'])
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t : ℝ ↦ t ^ (1 - η) / (1 - η)) (fun x ↦ x ^ (-η)) (by dsimp [b]; linarith)
        (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ hdiff x (Ioo_subset_Icc_self hx))
      rw [show b - a = 1 by dsimp [b]; ring, div_one] at hslope
      have hb_pos : 0 < b := by dsimp [b]; linarith
      have hmono : b ^ (-η) ≤ ξ ^ (-η) := by
        rw [Real.rpow_neg hb_pos.le, Real.rpow_neg (ha.trans hξ.1).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (ha.trans hξ.1) η)
          (Real.rpow_le_rpow (ha.trans hξ.1).le hξ.2.le hη.1.le)
      rw [Real.rpow_neg hb_pos.le] at hmono
      have hb_eq : b = (m + 1 + k₀ : ℝ) := by dsimp [b, a]; ring
      have ha_eq : a = (m + k₀ : ℝ) := rfl
      rw [hb_eq, ha_eq, ← sub_div] at hslope
      rw [hb_eq] at hmono
      linarith only [hslope, hmono]
    have htel : ∀ n : ℕ, 1 ≤ n →
        ∑ m ∈ Finset.Ico 1 n,
            (((m + 1 + k₀ : ℝ) ^ (1 - η) - (m + k₀ : ℝ) ^ (1 - η)) / (1 - η)) =
          ((n + k₀ : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le hn with h1 | hgt
        · obtain rfl : n = 0 := by omega
          simp
        · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
          push_cast; ring
    exact (Finset.sum_le_sum hterm).trans_eq (htel k hk.le)

private lemma log_one_sub_ge_neg_mul {ξ β₁ x : ℝ} (hξ : 1 < ξ) (hβ₁ : β₁ < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ β₁) (hbd : ξ * β₁ ≤ ξ - 1) :
    -(ξ * x) ≤ Real.log (1 - x) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · have hx_lt1 : x < 1 := hx1.trans_lt hβ₁
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := fun t ht ↦ by
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hx_lt1]
      exact ((Real.hasDerivAt_log ht1).comp t
        ((hasDerivAt_const t 1).sub (hasDerivAt_id t))).congr_deriv (by ring)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.log (1 - s))
      (fun t ↦ -(1 - t)⁻¹) hx_pos (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hdiff t (Ioo_subset_Icc_self ht))
    rw [sub_zero, sub_zero, Real.log_one, sub_zero, eq_div_iff hx_pos.ne'] at hslope
    have hcx : (1 - x) ≤ (1 - c) := by linarith [hc.2]
    have h1x : 1 ≤ ξ * (1 - x) := by nlinarith
    have hderiv_ge : -ξ ≤ -(1 - c)⁻¹ := by
      have hinv : (1 - c)⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ (by linarith [hx_lt1]) hcx
      have hinv2 : (1 - x)⁻¹ ≤ ξ := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith [hx_lt1])]; linarith [h1x]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hderiv_ge hx_pos.le]

private lemma log_one_sub_ge_of_endpoint {β₁ x : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ β₁) :
    x / β₁ * Real.log (1 - β₁) ≤ Real.log (1 - x) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  rcases hx1.eq_or_lt with rfl | hx_lt
  · simp [div_self hβ₁0.ne']
  · let ξm : ℝ := -Real.log (1 - β₁) / β₁
    let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + ξm * t
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g β₁ = 0 := by
      dsimp [g, ξm]; rw [div_mul_cancel₀ _ hβ₁0.ne']; ring
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) β₁,
        HasDerivAt g (-(1 - t)⁻¹ + ξm) t := fun t ht ↦ by
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hβ₁1]
      exact (((Real.hasDerivAt_log ht1).comp t
        ((hasDerivAt_const t 1).sub (hasDerivAt_id t))).congr_deriv (by ring)).add
        ((hasDerivAt_id t).const_mul ξm |>.congr_deriv (by ring))
    have hgx_nn : 0 ≤ g x := by
      by_contra hlt
      push Not at hlt
      obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ -(1 - t)⁻¹ + ξm) hx_pos
        (fun t ht ↦ (hdiff t ⟨ht.1, ht.2.trans hx1⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ hdiff t ⟨ht.1.le, ht.2.le.trans hx1⟩)
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ -(1 - t)⁻¹ + ξm) hx_lt
        (fun t ht ↦ (hdiff t ⟨hx0.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ hdiff t ⟨hx0.trans ht.1.le, ht.2.le⟩)
      rw [hg0, sub_zero, sub_zero] at hs₁
      rw [hg1, zero_sub] at hs₂
      have h1 : -(1 - c₁)⁻¹ + ξm < 0 := hs₁.symm ▸ div_neg_of_neg_of_pos hlt hx_pos
      have h2 : 0 < -(1 - c₂)⁻¹ + ξm :=
        hs₂.symm ▸ div_pos (neg_pos.mpr hlt) (sub_pos.mpr hx_lt)
      have hinv : (1 - c₁)⁻¹ < (1 - c₂)⁻¹ :=
        inv_strictAnti₀ (by linarith [hc₂.2, hβ₁1]) (by linarith [hc₁.2, hc₂.1])
      linarith
    have heq : x / β₁ * Real.log (1 - β₁) = -(ξm * x) := by dsimp [ξm]; ring
    dsimp [g] at hgx_nn; linarith

/-- Repaired `\label{LemUpperBound_general}(b)`: inverse-polynomial sufficient condition for
`δ`-goodness under the exact source condition `-(ξ * β₁) ≤ Real.log (1 - β₁)`
(`β₁ = β₀ / (1 + k₀)^η`), fixing `log (e / (A_max * δ))` to `log (1 / (e * A_max * δ))`. -/
theorem lemUpperBound_general_invPoly [Fintype ι] [Nonempty ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    {τ δ β₀ η ξ : ℝ} {k₀ : ℕ} (hδ : δ ∈ Set.Ioo 0 1) (hβ0 : β₀ ∈ Set.Ioo 0 (1 / 2))
    (hη : η ∈ Set.Ioo 0 1) (hξ : 1 < ξ)
    (hξ_log : -(ξ * (β₀ / ((1 + k₀ : ℝ) ^ η))) ≤ Real.log (1 - β₀ / ((1 + k₀ : ℝ) ^ η)))
    {α β : ℕ → ℝ} (hβ_seq : ∀ j, β (j + 1) = β₀ / ((j + 1 + k₀ : ℝ) ^ η))
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R τ α β π q act)
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    {K : ℕ} (hK : ((K + k₀ : ℝ) ^ (1 - η)) ≤
      ((1 - η) / (ξ * β₀)) * Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) +
        (1 + k₀ : ℝ) ^ (1 - η)) :
    IsDeltaGood δ K π := by
  rw [isDeltaGood_iff]; intro k hk ω i a
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
  have h1mη : 0 < 1 - η := by linarith [hη.2]
  have hK1 : 1 ≤ K := by omega
  have hpow_ge : (1 + k₀ : ℝ) ^ (1 - η) ≤ (K + k₀ : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : 1 + k₀ ≤ K + k₀)) h1mη.le
  have hlog_nn : 0 ≤ Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) := by
    have hmul : 0 ≤ ((1 - η) / (ξ * β₀)) *
        Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) := by linarith only [hpow_ge, hK]
    have hcoef_pos : 0 < (1 - η) / (ξ * β₀) := div_pos h1mη (mul_pos (zero_lt_one.trans hξ) hβ0.1)
    exact nonneg_of_mul_nonneg_right hmul hcoef_pos
  have hAδ : (maxActions A : ℝ) * δ ≤ 1 := by
    have hden_pos : 0 < Real.exp 1 * (maxActions A : ℝ) * δ :=
      mul_pos (mul_pos (Real.exp_pos 1) hApos) hδ.1
    have h1le : 1 ≤ 1 / (Real.exp 1 * (maxActions A : ℝ) * δ) := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ))) :=
          Real.exp_le_exp.mpr hlog_nn
        _ = 1 / (Real.exp 1 * (maxActions A : ℝ) * δ) :=
          Real.exp_log (div_pos one_pos hden_pos)
    rw [le_div_iff₀ hden_pos, one_mul] at h1le
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [mul_pos hApos hδ.1]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hδ_le : δ ≤ (maxActions A : ℝ)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hApos]; linarith
    exact hδ_le.trans (hinit ω i a)
  · let β₁ : ℝ := β₀ / ((1 + k₀ : ℝ) ^ η)
    have hβ₁_pos : 0 < β₁ := div_pos hβ0.1 (Real.rpow_pos_of_pos (by positivity) _)
    have hβ₁_half : β₁ < 1 / 2 :=
      (div_le_self hβ0.1.le (Real.one_le_rpow
        (by linarith [show (0 : ℝ) ≤ k₀ from Nat.cast_nonneg k₀]) hη.1.le)).trans_lt hβ0.2
    have hβ₁_lt1 : β₁ < 1 := hβ₁_half.trans (by norm_num)
    let ξm : ℝ := -Real.log (1 - β₁) / β₁
    have hξm_gt1 : 1 < ξm := by
      dsimp [ξm]; rw [one_lt_div hβ₁_pos]
      have hlt := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - β₁) (by linarith)
      linarith
    have hξm_pos : 0 < ξm := zero_lt_one.trans hξm_gt1
    have hξm_le : ξm ≤ ξ := by
      dsimp [ξm]; rw [div_le_iff₀ hβ₁_pos]; linarith only [hξ_log]
    have hξm_prod : ξm * β₁ ≤ 1 := by
      have heq : ξm * β₁ = Real.log ((1 - β₁)⁻¹) := by
        dsimp [ξm]; rw [div_mul_cancel₀ _ hβ₁_pos.ne', Real.log_inv]
      rw [heq]
      have hinv_lt : (1 - β₁)⁻¹ < Real.exp 1 := by
        have hlt2 : (1 - β₁)⁻¹ < 2 := by
          rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
        linarith [Real.exp_one_gt_d9]
      exact (Real.log_le_log (inv_pos.mpr (by linarith)) hinv_lt.le).trans_eq (Real.log_exp 1)
    have hK_ξm : (k + k₀ : ℝ) ^ (1 - η) ≤
        ((1 - η) / (ξm * β₀)) * Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) +
          (1 + k₀ : ℝ) ^ (1 - η) := by
      have hK_k : (k + k₀ : ℝ) ^ (1 - η) ≤
          ((1 - η) / (ξ * β₀)) * Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) +
            (1 + k₀ : ℝ) ^ (1 - η) :=
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + k₀ ≤ K + k₀))
          h1mη.le).trans hK
      have hdiv_le : (1 - η) / (ξ * β₀) ≤ (1 - η) / (ξm * β₀) :=
        div_le_div_of_nonneg_left h1mη.le (mul_pos hξm_pos hβ0.1)
          (mul_le_mul_of_nonneg_right hξm_le hβ0.1.le)
      linarith [mul_le_mul_of_nonneg_right hdiv_le hlog_nn]
    have hb_le : ∀ j : ℕ, β₀ / ((j + 1 + k₀ : ℝ) ^ η) ≤ β₁ := fun j ↦
      div_le_div_of_nonneg_left hβ0.1.le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity)
          (by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]) hη.1.le)
    have hlog_step : ∀ j ∈ Finset.range k,
        -(ξm * (β₀ / ((j + 1 + k₀ : ℝ) ^ η))) ≤
          Real.log (1 - β₀ / ((j + 1 + k₀ : ℝ) ^ η)) := fun j _ ↦ by
      have h1 := log_one_sub_ge_of_endpoint hβ₁_pos hβ₁_lt1
        (div_nonneg hβ0.1.le (by positivity)) (hb_le j)
      have heq : -(ξm * (β₀ / ((j + 1 + k₀ : ℝ) ^ η))) =
          (β₀ / ((j + 1 + k₀ : ℝ) ^ η)) / β₁ * Real.log (1 - β₁) := by dsimp [ξm]; ring
      linarith
    have hprod_ge : Real.exp (∑ j ∈ Finset.range k, -(ξm * (β₀ / ((j + 1 + k₀ : ℝ) ^ η)))) ≤
        ∏ j ∈ Finset.range k, (1 - β₀ / ((j + 1 + k₀ : ℝ) ^ η)) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j hj ↦ ?_
      have hpos1 : 0 < 1 - β₀ / ((j + 1 + k₀ : ℝ) ^ η) := by
        have := (hb_le j).trans_lt hβ₁_lt1; linarith
      exact (Real.exp_le_exp.mpr (hlog_step j hj)).trans_eq (Real.exp_log hpos1)
    have hsum_split : ∑ j ∈ Finset.range k, ξm * (β₀ / ((j + 1 + k₀ : ℝ) ^ η)) =
        ξm * β₁ + ξm * β₀ * ∑ m ∈ Finset.Ico 1 k, ((m + 1 + k₀ : ℝ) ^ η)⁻¹ := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk_pos]
      simp only [Nat.cast_zero, zero_add]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hsum_bd : ∑ j ∈ Finset.range k, ξm * (β₀ / ((j + 1 + k₀ : ℝ) ^ η)) ≤
        1 + Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) := by
      rw [hsum_split]
      have hξβ : 0 ≤ ξm * β₀ := mul_nonneg hξm_pos.le hβ0.1.le
      have hico := mul_le_mul_of_nonneg_left (sum_Ico_rpow_inv_le hη hk_pos k₀) hξβ
      have hm : ξm * β₀ * (((k + k₀ : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η)) ≤
          Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) := by
        have hdiff : (k + k₀ : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η) ≤
            ((1 - η) / (ξm * β₀)) * Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) := by
          linarith only [hK_ξm]
        calc ξm * β₀ * (((k + k₀ : ℝ) ^ (1 - η) - (1 + k₀ : ℝ) ^ (1 - η)) / (1 - η))
            ≤ ξm * β₀ * ((((1 - η) / (ξm * β₀)) *
                Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ))) / (1 - η)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff h1mη.le) hξβ
          _ = Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) := by
              field_simp [h1mη.ne', hξm_pos.ne', hβ0.1.ne']
      linarith only [hξm_prod, hico, hm]
    have hexp_ge : (maxActions A : ℝ) * δ ≤
        Real.exp (∑ j ∈ Finset.range k, -(ξm * (β₀ / ((j + 1 + k₀ : ℝ) ^ η)))) := by
      have heq : Real.exp (-(1 + Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)))) =
          (maxActions A : ℝ) * δ := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          Real.exp_log (div_pos one_pos (mul_pos (mul_pos (Real.exp_pos 1) hApos) hδ.1)),
          inv_div, div_one, mul_assoc (Real.exp 1), ← mul_assoc,
          inv_mul_cancel₀ (Real.exp_pos 1).ne', one_mul]
      rw [← heq, Real.exp_le_exp, Finset.sum_neg_distrib]
      linarith only [hsum_bd]
    have hprod := prod_one_sub_pi_lower hproc hinit (fun j _ ↦ by
      rw [hβ_seq j]
      exact ⟨div_nonneg hβ0.1.le (by positivity), (hb_le j).trans hβ₁_lt1.le⟩) ω i a (k := k)
    simp_rw [hβ_seq] at hprod
    have hδ_le : δ ≤ (maxActions A : ℝ)⁻¹ *
        ∏ j ∈ Finset.range k, (1 - β₀ / ((j + 1 + k₀ : ℝ) ^ η)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hApos]
      exact ((le_of_eq (mul_comm _ _)).trans hexp_ge).trans hprod_ge
    exact hδ_le.trans hprod

/-- Explicit `r(ν)` choice for `\label{LemUpperBound}` avoiding `r ↔ T₁` circularity. -/
def rChoice (ν : ℝ) : ℝ := min (1 / 8) (ν / (8 * (1 + ν)))

/-- Unfolding formula for `rChoice`. -/
lemma rChoice_def (ν : ℝ) : rChoice ν = min (1 / 8) (ν / (8 * (1 + ν))) := by rfl

/-- Explicit `ξ(ν)` ratio choice for `\label{LemUpperBound}`. -/
def xiChoice (ν : ℝ) : ℝ := 1 + min (1 / 2) (ν / 4)

/-- Unfolding formula for `xiChoice`. -/
lemma xiChoice_def (ν : ℝ) : xiChoice ν = 1 + min (1 / 2) (ν / 4) := by rfl

lemma rChoice_mem {ν : ℝ} (hν : 0 < ν) : rChoice ν ∈ Set.Ioo 0 (1 / 2) := by
  refine ⟨lt_min (by norm_num) (div_pos hν (by linarith)), ?_⟩
  exact (min_le_left _ _).trans_lt (by norm_num)

lemma xiChoice_mem {ν : ℝ} (hν : 0 < ν) :
    xiChoice ν ∈ Set.Ioo 1 (Real.sqrt (1 + ν)) ∧
      (xiChoice ν) ^ 2 ≤ (1 - 2 * rChoice ν) * (1 + ν) := by
  let t : ℝ := min (1 / 2) (ν / 4)
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hν (by norm_num))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have htν : t ≤ ν / 4 := min_le_right _ _
  have hsq : (1 + t) ^ 2 ≤ (1 - 2 * rChoice ν) * (1 + ν) := by
    have hr : 2 * rChoice ν ≤ ν / (4 * (1 + ν)) := by
      dsimp [rChoice]
      have hmin := mul_le_mul_of_nonneg_left (min_le_right (1 / 8 : ℝ) (ν / (8 * (1 + ν))))
        zero_le_two
      have heq_r : 2 * (ν / (8 * (1 + ν))) = ν / (4 * (1 + ν)) := by
        field_simp [(by linarith : 1 + ν ≠ 0)]; ring
      linarith
    have hr1 : 1 + ν - ν / 4 ≤ (1 - 2 * rChoice ν) * (1 + ν) := by
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith : 1 - ν / (4 * (1 + ν)) ≤ 1 - 2 * rChoice ν) (by linarith : 0 ≤ 1 + ν)
      have heq : (1 - ν / (4 * (1 + ν))) * (1 + ν) = 1 + ν - ν / 4 := by
        field_simp [(by linarith : 1 + ν ≠ 0)]
      linarith
    have hsq1 : (1 + t) ^ 2 ≤ 1 + 2 * t + t ^ 2 := by nlinarith
    have hsq2 : 2 * t + t ^ 2 ≤ 3 * ν / 4 := by nlinarith
    linarith
  have hxi_lt : xiChoice ν < Real.sqrt (1 + ν) := by
    rw [Real.lt_sqrt (by dsimp [xiChoice, t]; linarith)]
    have h12 : 0 < 2 * rChoice ν * (1 + ν) := by
      have := (rChoice_mem hν).1; positivity
    dsimp [xiChoice, t] at hsq ⊢; linarith
  exact ⟨⟨by dsimp [xiChoice, t]; linarith, hxi_lt⟩, hsq⟩

private lemma rChoice_div_sixty_le_xiChoice {ν : ℝ} (hν : 0 < ν) :
    rChoice ν / 60 ≤ (xiChoice ν - 1) / xiChoice ν := by
  let t : ℝ := min (1 / 2) (ν / 4)
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hν (by norm_num))
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht_ge : (2 / 3 : ℝ) * t ≤ t / (1 + t) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have heq : (xiChoice ν - 1) / xiChoice ν = t / (1 + t) := by dsimp [xiChoice, t]; ring
  rw [heq]
  have h1 : rChoice ν / 60 ≤ 1 / 480 := by
    have := min_le_left (1 / 8 : ℝ) (ν / (8 * (1 + ν))); dsimp [rChoice]; linarith
  have h2 : rChoice ν / 60 ≤ ν / 480 := by
    have : rChoice ν ≤ ν / 8 := by
      dsimp [rChoice]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hν.le (by norm_num) (by linarith))
    linarith
  have hlo : rChoice ν / 60 ≤ (2 / 3 : ℝ) * t := by
    rw [show (2 / 3 : ℝ) * t = min (1 / 3) (ν / 6) by
      dsimp [t]; rw [mul_min_of_nonneg _ _ (by norm_num)]; norm_num
      rw [show (2 : ℝ) / 3 * (ν / 4) = ν / 6 by ring]]
    exact le_min (h1.trans (by norm_num)) (h2.trans (by linarith))
  exact hlo.trans ht_ge

private lemma lemUpperBoundFull_const_aux [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν T₁ β₀ r ξ c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2)
    (hν : 0 < ν) (hT₁ : 3 * T₁ > ε)
    (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hξ : 1 < ξ) (hc : 1 < c)
    (hc_ratio : c / (1 - 2 * r) ≤ (1 + ν) / ξ) (hr_c : r / 60 ≤ (c - 1) / c)
    (hβ₀ : β₀ ∈ Set.Ioc 0 (betaChoice R (Fintype.card ι) (maxActions A) ε r
      ((ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ))))
    {α β : ℕ → ℝ} (hβ_seq : ∀ j, β (j + 1) = β₀)
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R
      (tauChoice (Fintype.card ι) (maxActions A) r ε) α β π q act)
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    {K : ℕ} (hK : (K : ℝ) ≤ ξ *
      (Real.log (ε / (3 * T₁)) / Real.log (1 - (1 - 2 * r) * β₀))) :
    IsDeltaGood ((ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ)) K π := by
  let δ := (ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ)
  have h12r : 0 < 1 - 2 * r := by linarith only [hr.2]
  have hT₁_pos : 0 < T₁ := by linarith
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
  have hA2 : (2 : ℝ) ≤ (maxActions A : ℝ) := by exact_mod_cast hAmax
  have hratio_pos : 0 < ε / (3 * T₁) := by positivity
  have hratio_lt1 : ε / (3 * T₁) < 1 := (div_lt_one (by positivity)).mpr hT₁
  have h1pν_pos : 0 < 1 + ν := by linarith
  have hrpow_lt1 : (ε / (3 * T₁)) ^ (1 + ν) < 1 :=
    Real.rpow_lt_one hratio_pos.le hratio_lt1 h1pν_pos
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [δ]; positivity, by
    have : δ ≤ 1 / 2 := by
      dsimp [δ]; rw [div_le_div_iff₀ hApos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hrpow_lt1, hA2]
    linarith⟩
  have hβ_pos : 0 < β₀ := hβ₀.1
  have hβ_hi : β₀ ≤ r / 60 := hβ₀.2.trans (betaChoice_le_r_div_sixty R hRpos hAmax hr hε0
    hε1.le hεR ⟨hδ_mem.1, hδ_mem.2.le⟩)
  have hβ_mem : β₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ_pos, hβ_hi.trans_lt (by linarith [hr.2])⟩
  have hxi0 : 0 < ξ := zero_lt_one.trans hξ
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlog_ratio : Real.log (1 - β₀) / Real.log (1 - (1 - 2 * r) * β₀) ≤ (1 + ν) / ξ := by
    have hγ : 1 - 2 * r ∈ Set.Ioo (0 : ℝ) 1 := ⟨h12r, by linarith [hr.1]⟩
    have h1m_neg : Real.log (1 - (1 - 2 * r) * β₀) < 0 :=
      Real.log_neg (by nlinarith [hβ_mem.2, hγ.2]) (by nlinarith [hγ.1, hβ_pos])
    have hneg_pos : 0 < -Real.log (1 - (1 - 2 * r) * β₀) := neg_pos.mpr h1m_neg
    have hlog1 : -(c * β₀) ≤ Real.log (1 - β₀) := by
      have hbd : c * β₀ ≤ c - 1 := by
        have := mul_le_mul_of_nonneg_left (hβ_hi.trans hr_c) hc0.le
        rwa [mul_div_cancel₀ _ hc0.ne'] at this
      exact log_one_sub_ge_neg_mul hc hβ_mem.2 hβ_pos.le le_rfl hbd
    have hlog2 : Real.log (1 - (1 - 2 * r) * β₀) ≤ -((1 - 2 * r) * β₀) := by
      linarith [Real.log_le_sub_one_of_pos
        (by nlinarith [hβ_mem.2, hγ.2] : 0 < 1 - (1 - 2 * r) * β₀)]
    have hdiv1 : Real.log (1 - β₀) / Real.log (1 - (1 - 2 * r) * β₀) ≤ c / (1 - 2 * r) := by
      rw [← neg_div_neg_eq, div_le_iff₀ hneg_pos]
      have h1 : -Real.log (1 - β₀) ≤ c * β₀ := by linarith [hlog1]
      have h2 : (1 - 2 * r) * β₀ ≤ -Real.log (1 - (1 - 2 * r) * β₀) := by linarith [hlog2]
      have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hc0.le h12r.le)
      have heq : c / (1 - 2 * r) * ((1 - 2 * r) * β₀) = c * β₀ := by field_simp [h12r.ne']
      linarith
    exact hdiv1.trans hc_ratio
  have hlog_neg : Real.log (ε / (3 * T₁)) < 0 := Real.log_neg hratio_pos hratio_lt1
  have hK_le : (K : ℝ) ≤ Real.log ((maxActions A : ℝ) * δ) / Real.log (1 - β₀) := by
    have hlog_bd : Real.log (ε / (3 * T₁)) / Real.log (1 - β₀) ≥
        (ξ / (1 + ν)) * (Real.log (ε / (3 * T₁)) / Real.log (1 - (1 - 2 * r) * β₀)) := by
      have h1m_neg : Real.log (1 - β₀) < 0 :=
        Real.log_neg (by linarith [hβ_mem.2]) (by linarith [hβ_pos])
      have h2m_neg : Real.log (1 - (1 - 2 * r) * β₀) < 0 :=
        Real.log_neg (by nlinarith [hr.1, hr.2, hβ_mem.2]) (by nlinarith [h12r, hβ_pos])
      have hln1 : 0 < -Real.log (1 - β₀) := neg_pos.mpr h1m_neg
      have hln2 : 0 < -Real.log (1 - (1 - 2 * r) * β₀) := neg_pos.mpr h2m_neg
      have hrat : (-Real.log (1 - β₀)) / (-Real.log (1 - (1 - 2 * r) * β₀)) ≤ (1 + ν) / ξ := by
        rwa [neg_div_neg_eq]
      have hinv : ξ / (1 + ν) ≤ (-Real.log (1 - (1 - 2 * r) * β₀)) / (-Real.log (1 - β₀)) := by
        rw [div_le_div_iff₀ (by linarith) hln1]
        rw [div_le_div_iff₀ hln2 hxi0] at hrat
        nlinarith
      have hpos_num : 0 < -Real.log (ε / (3 * T₁)) := neg_pos.mpr hlog_neg
      have hm := mul_le_mul_of_nonneg_right hinv (div_nonneg hpos_num.le hln2.le)
      have hl : (ξ / (1 + ν)) *
            ((-Real.log (ε / (3 * T₁))) / (-Real.log (1 - (1 - 2 * r) * β₀))) =
          (ξ / (1 + ν)) * (Real.log (ε / (3 * T₁)) / Real.log (1 - (1 - 2 * r) * β₀)) := by
        rw [neg_div_neg_eq]
      have hrr : ((-Real.log (1 - (1 - 2 * r) * β₀)) / (-Real.log (1 - β₀))) *
            ((-Real.log (ε / (3 * T₁))) / (-Real.log (1 - (1 - 2 * r) * β₀))) =
          Real.log (ε / (3 * T₁)) / Real.log (1 - β₀) := by
        rw [mul_comm, div_mul_div_cancel₀ hln2.ne', neg_div_neg_eq]
      linarith
    have hlogA : Real.log ((maxActions A : ℝ) * δ) = (1 + ν) * Real.log (ε / (3 * T₁)) := by
      dsimp [δ]; rw [mul_div_cancel₀ _ hApos.ne', Real.log_rpow hratio_pos]
    rw [hlogA, mul_div_assoc]
    have hgoal : (1 + ν) * (Real.log (ε / (3 * T₁)) / Real.log (1 - β₀)) ≥
        ξ * (Real.log (ε / (3 * T₁)) / Real.log (1 - (1 - 2 * r) * β₀)) := by
      have := mul_le_mul_of_nonneg_left hlog_bd (by linarith : 0 ≤ 1 + ν)
      rwa [show (1 + ν) * ((ξ / (1 + ν)) *
          (Real.log (ε / (3 * T₁)) / Real.log (1 - (1 - 2 * r) * β₀))) =
          ξ * (Real.log (ε / (3 * T₁)) / Real.log (1 - (1 - 2 * r) * β₀)) by
          field_simp [(by linarith : 1 + ν ≠ 0)]] at this
    exact hK.trans hgoal
  exact lemUpperBound_general_const hδ_mem hβ_mem hβ_seq hproc hinit hK_le

/-- Explicit `(rChoice ν, xiChoice ν)` instantiation of `\label{LemUpperBoundFull}(a)`. -/
theorem lemUpperBoundFull_const_of_choice [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν T₁ β₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2)
    (hν : 0 < ν) (hT₁ : 3 * T₁ > ε)
    (hβ₀ : β₀ ∈ Set.Ioc 0 (betaChoice R (Fintype.card ι) (maxActions A) ε (rChoice ν)
      ((ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ))))
    {α β : ℕ → ℝ} (hβ_seq : ∀ j, β (j + 1) = β₀)
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R
      (tauChoice (Fintype.card ι) (maxActions A) (rChoice ν) ε) α β π q act)
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    {K : ℕ} (hK : (K : ℝ) ≤ xiChoice ν *
      (Real.log (ε / (3 * T₁)) / Real.log (1 - (1 - 2 * rChoice ν) * β₀))) :
    IsDeltaGood ((ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ)) K π := by
  have hr := rChoice_mem hν
  have hxi_gt1 : 1 < xiChoice ν := (xiChoice_mem hν).1.1
  have h12r : 0 < 1 - 2 * rChoice ν := by linarith only [hr.2]
  have hratio : xiChoice ν / (1 - 2 * rChoice ν) ≤ (1 + ν) / xiChoice ν := by
    rw [div_le_div_iff₀ h12r (zero_lt_one.trans hxi_gt1), ← sq]
    exact (xiChoice_mem hν).2.trans_eq (mul_comm _ _)
  exact lemUpperBoundFull_const_aux hRpos hAmax hε0 hε1 hεR hν hT₁ hr hxi_gt1 hxi_gt1
    hratio (rChoice_div_sixty_le_xiChoice hν) hβ₀ hβ_seq hproc hinit hK

/-- Full universally quantified `\label{LemUpperBoundFull}(a)`: for any `ξ ∈ (1, 1 + ν)`, there
exists `r ∈ (0, 1 / 2)` such that `IsDeltaGood δ_const K π` holds up to the amplified constant-
stepsize threshold for any $\beta_0 \in (0, \beta(\varepsilon, r, \delta_{\mathrm{const}})]$. -/
theorem lemUpperBoundFull_const [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν T₁ ξ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2)
    (hν : 0 < ν) (hT₁ : 3 * T₁ > ε) (hξ : ξ ∈ Set.Ioo 1 (1 + ν))
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a) :
    ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      let δ := (ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ)
      let τ := tauChoice (Fintype.card ι) (maxActions A) r ε
      ∀ {β₀ : ℝ}, β₀ ∈ Set.Ioc 0 (betaChoice R (Fintype.card ι) (maxActions A) ε r δ) →
        ∀ {α β : ℕ → ℝ}, (∀ j, β (j + 1) = β₀) → IsAlgPartialProcess μ ℱ R τ α β π q act →
          ∀ {K : ℕ}, (K : ℝ) ≤ ξ * (Real.log (ε / (3 * T₁)) / Real.log (1 - (1 - 2 * r) * β₀)) →
            IsDeltaGood δ K π := by
  let M : ℝ := (1 + ν) / ξ
  have hM : 1 < M := (one_lt_div (zero_lt_one.trans hξ.1)).mpr hξ.2
  let c : ℝ := (1 + M) / 2
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hcM : c < M := by dsimp [c]; linarith
  let r : ℝ := min (1 / 4) (min ((M - c) / (2 * M)) ((c - 1) / c))
  have hr_pos : 0 < r := lt_min (by norm_num) (lt_min (div_pos (by linarith) (by linarith))
    (div_pos (by linarith) (by linarith)))
  have hr_lt : r < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_1 : r ≤ (M - c) / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hr_2 : r ≤ (c - 1) / c := (min_le_right _ _).trans (min_le_right _ _)
  have hc_ratio : c / (1 - 2 * r) ≤ M := by
    rw [div_le_iff₀ (by linarith)]
    rw [le_div_iff₀ (by linarith : 0 < 2 * M)] at hr_1
    linarith
  have hr_c : r / 60 ≤ (c - 1) / c := by linarith
  refine ⟨r, ⟨hr_pos, hr_lt⟩, fun {_} hβ₀ {_ _} hβ_seq hproc {_} hK ↦
    lemUpperBoundFull_const_aux hRpos hAmax hε0 hε1 hεR hν hT₁ ⟨hr_pos, hr_lt⟩ hξ.1 hc1
      hc_ratio hr_c hβ₀ hβ_seq hproc hinit hK⟩

private lemma lemUpperBoundFull_invPoly_aux [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν η T₁ β₀ r ξ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2)
    (hν : 0 < ν) (hη : η ∈ Set.Ioo 0 1) (hT₁ : 3 * T₁ > ε)
    (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hξ : 1 < ξ)
    (hξ_sq : ξ ^ 2 ≤ (1 - 2 * r) * (1 + ν)) (hr_ξ : r / 60 ≤ (ξ - 1) / ξ)
    (hβ₀ : β₀ ∈ Set.Ioc 0 (betaChoice R (Fintype.card ι) (maxActions A) ε r
      ((ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ)))))
    {k₀ : ℕ} {α β : ℕ → ℝ} (hβ_seq : ∀ j, β (j + 1) = β₀ / ((j + 1 + k₀ : ℝ) ^ η))
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R
      (tauChoice (Fintype.card ι) (maxActions A) r ε) α β π q act)
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    {K : ℕ} (hK : (K : ℝ) ≤ (ξ / (1 - 2 * r) * ((1 - η) / β₀) *
        Real.log (3 * T₁ / ε) + (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ)) :
    IsDeltaGood ((ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ))) K π := by
  let δ := (ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ))
  have h12r : 0 < 1 - 2 * r := by linarith only [hr.2]
  have hT₁_pos : 0 < T₁ := by linarith
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
  have hA2 : (2 : ℝ) ≤ (maxActions A : ℝ) := by exact_mod_cast hAmax
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have heA : (2 : ℝ) ≤ Real.exp 1 * (maxActions A : ℝ) := by nlinarith
  have heApos : 0 < Real.exp 1 * (maxActions A : ℝ) := mul_pos (Real.exp_pos 1) hApos
  have hratio_pos : 0 < ε / (3 * T₁) := by positivity
  have hratio_lt1 : ε / (3 * T₁) < 1 := (div_lt_one (by positivity)).mpr hT₁
  have h1pν_pos : 0 < 1 + ν := by linarith
  have hrpow_lt1 : (ε / (3 * T₁)) ^ (1 + ν) < 1 :=
    Real.rpow_lt_one hratio_pos.le hratio_lt1 h1pν_pos
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [δ]; positivity, by
    have : δ ≤ 1 / 2 := by
      dsimp [δ]; rw [div_le_div_iff₀ heApos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hrpow_lt1, heA]
    linarith⟩
  have hβ_pos : 0 < β₀ := hβ₀.1
  have hβ_hi : β₀ ≤ r / 60 := hβ₀.2.trans (betaChoice_le_r_div_sixty R hRpos hAmax hr hε0
    hε1.le hεR ⟨hδ_mem.1, hδ_mem.2.le⟩)
  have hβ_mem : β₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hβ_pos, hβ_hi.trans_lt (by linarith [hr.2])⟩
  have h1kη : 1 ≤ (1 + k₀ : ℝ) ^ η :=
    Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ k₀ from Nat.cast_nonneg k₀]) hη.1.le
  have hβ₁_lt1 : β₀ / ((1 + k₀ : ℝ) ^ η) < 1 :=
    (div_le_self hβ_pos.le h1kη).trans_lt (hβ_mem.2.trans (by norm_num))
  have hξ_bd : ξ * (β₀ / ((1 + k₀ : ℝ) ^ η)) ≤ ξ - 1 := by
    have h1 := div_le_self hβ_pos.le h1kη
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (hβ_hi.trans hr_ξ)) (by linarith : 0 ≤ ξ)
    rwa [mul_div_cancel₀ _ (by linarith : ξ ≠ 0)] at h2
  have hξ_log : -(ξ * (β₀ / ((1 + k₀ : ℝ) ^ η))) ≤ Real.log (1 - β₀ / ((1 + k₀ : ℝ) ^ η)) :=
    log_one_sub_ge_neg_mul hξ hβ₁_lt1 (div_nonneg hβ_pos.le (by positivity)) le_rfl hξ_bd
  refine lemUpperBound_general_invPoly hδ_mem hβ_mem hη hξ hξ_log hβ_seq hproc hinit ?_
  have hk_le : (K + k₀ : ℝ) ≤ (ξ / (1 - 2 * r) * ((1 - η) / β₀) * Real.log (3 * T₁ / ε) +
      (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) := by linarith only [hK]
  have h1mη : 0 < 1 - η := by linarith [hη.2]
  have hlog_pos : 0 < Real.log (3 * T₁ / ε) := Real.log_pos ((one_lt_div hε0).mpr hT₁)
  have hbase_pos : 0 < ξ / (1 - 2 * r) * ((1 - η) / β₀) * Real.log (3 * T₁ / ε) +
      (1 + k₀ : ℝ) ^ (1 - η) := by positivity
  have hpow := Real.rpow_le_rpow (by positivity) hk_le h1mη.le
  rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel h1mη.ne', Real.rpow_one] at hpow
  have hinv_ratio_pos : 0 < 3 * T₁ / ε := by positivity
  have hlog_ge : (1 + ν) * Real.log (3 * T₁ / ε) ≤
      Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) := by
    have heq : 1 / (Real.exp 1 * (maxActions A : ℝ) * δ) = (3 * T₁ / ε) ^ (1 + ν) := by
      dsimp [δ]
      rw [mul_div_cancel₀ _ heApos.ne', one_div, ← Real.inv_rpow hratio_pos.le, inv_div]
    rw [heq, Real.log_rpow hinv_ratio_pos]
  have hcoef_le : ξ / (1 - 2 * r) ≤ (1 + ν) / ξ := by
    rw [div_le_div_iff₀ h12r (by linarith), ← sq]
    exact hξ_sq.trans_eq (mul_comm _ _)
  have hfirst : ξ / (1 - 2 * r) * ((1 - η) / β₀) * Real.log (3 * T₁ / ε) ≤
      (1 - η) / (ξ * β₀) * Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) := by
    have hm1 : ξ / (1 - 2 * r) * (((1 - η) / β₀) * Real.log (3 * T₁ / ε)) ≤
        ((1 + ν) / ξ) * (((1 - η) / β₀) * Real.log (3 * T₁ / ε)) :=
      mul_le_mul_of_nonneg_right hcoef_le (by positivity)
    have hm2 : ((1 + ν) / ξ) * (((1 - η) / β₀) * Real.log (3 * T₁ / ε)) =
        ((1 - η) / (ξ * β₀)) * ((1 + ν) * Real.log (3 * T₁ / ε)) := by ring
    have hm3 : ((1 - η) / (ξ * β₀)) * ((1 + ν) * Real.log (3 * T₁ / ε)) ≤
        ((1 - η) / (ξ * β₀)) * Real.log (1 / (Real.exp 1 * (maxActions A : ℝ) * δ)) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    linarith
  linarith only [hpow, hfirst]

/-- Explicit `(rChoice ν, xiChoice ν)` instantiation of repaired `\label{LemUpperBoundFull}(b)`. -/
theorem lemUpperBoundFull_invPoly_of_choice [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν η T₁ β₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2)
    (hν : 0 < ν) (hη : η ∈ Set.Ioo 0 1) (hT₁ : 3 * T₁ > ε)
    (hβ₀ : β₀ ∈ Set.Ioc 0 (betaChoice R (Fintype.card ι) (maxActions A) ε (rChoice ν)
      ((ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ)))))
    {k₀ : ℕ} {α β : ℕ → ℝ} (hβ_seq : ∀ j, β (j + 1) = β₀ / ((j + 1 + k₀ : ℝ) ^ η))
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hproc : IsAlgPartialProcess μ ℱ R
      (tauChoice (Fintype.card ι) (maxActions A) (rChoice ν) ε) α β π q act)
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a)
    {K : ℕ} (hK : (K : ℝ) ≤ (xiChoice ν / (1 - 2 * rChoice ν) * ((1 - η) / β₀) *
        Real.log (3 * T₁ / ε) + (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ)) :
    IsDeltaGood ((ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ))) K π :=
  lemUpperBoundFull_invPoly_aux hRpos hAmax hε0 hε1 hεR hν hη hT₁ (rChoice_mem hν)
    (xiChoice_mem hν).1.1 (xiChoice_mem hν).2 (rChoice_div_sixty_le_xiChoice hν)
    hβ₀ hβ_seq hproc hinit hK

/-- Full universally quantified repaired `\label{LemUpperBoundFull}(b)`: for any
`ξ ∈ (1, √(1 + ν))`, there exists `r ∈ (0, 1 / 2)` such that `IsDeltaGood δ_inv K π` holds with
`δ_inv = (ε / (3 * T₁))^(1 + ν) / (e * A_max)` up to the amplified inverse-polynomial threshold
for any $\beta_0 \in (0, \beta(\varepsilon, r, \delta_{\mathrm{inv}})]$. -/
theorem lemUpperBoundFull_invPoly [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν η T₁ ξ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2)
    (hν : 0 < ν) (hη : η ∈ Set.Ioo 0 1) (hT₁ : 3 * T₁ > ε)
    (hξ : ξ ∈ Set.Ioo 1 (Real.sqrt (1 + ν)))
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a) :
    ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      let δ := (ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ))
      let τ := tauChoice (Fintype.card ι) (maxActions A) r ε
      ∀ {β₀ : ℝ}, β₀ ∈ Set.Ioc 0 (betaChoice R (Fintype.card ι) (maxActions A) ε r δ) →
        ∀ {k₀ : ℕ} {α β : ℕ → ℝ}, (∀ j, β (j + 1) = β₀ / ((j + 1 + k₀ : ℝ) ^ η)) →
          IsAlgPartialProcess μ ℱ R τ α β π q act → ∀ {K : ℕ},
            (K : ℝ) ≤ (ξ / (1 - 2 * r) * ((1 - η) / β₀) * Real.log (3 * T₁ / ε) +
              (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ) →
              IsDeltaGood δ K π := by
  have hξ_sq_lt : ξ ^ 2 < 1 + ν := by
    have h := (Real.lt_sqrt (by linarith [hξ.1] : 0 ≤ ξ)).mp hξ.2
    linarith
  let r : ℝ := min (1 / 4) (min ((1 + ν - ξ ^ 2) / (2 * (1 + ν))) ((ξ - 1) / ξ))
  have hr_pos : 0 < r := lt_min (by norm_num) (lt_min (div_pos (by linarith) (by linarith))
    (div_pos (by linarith [hξ.1]) (by linarith [hξ.1])))
  have hr_lt : r < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_1 : r ≤ (1 + ν - ξ ^ 2) / (2 * (1 + ν)) := (min_le_right _ _).trans (min_le_left _ _)
  have hr_2 : r ≤ (ξ - 1) / ξ := (min_le_right _ _).trans (min_le_right _ _)
  have hξ_sq : ξ ^ 2 ≤ (1 - 2 * r) * (1 + ν) := by
    rw [le_div_iff₀ (by linarith : 0 < 2 * (1 + ν))] at hr_1
    linarith
  have hr_ξ : r / 60 ≤ (ξ - 1) / ξ := by linarith
  refine ⟨r, ⟨hr_pos, hr_lt⟩, fun {_} hβ₀ {_ _ _} hβ_seq hproc {_} hK ↦
    lemUpperBoundFull_invPoly_aux hRpos hAmax hε0 hε1 hεR hν hη hT₁ ⟨hr_pos, hr_lt⟩ hξ.1
      hξ_sq hr_ξ hβ₀ hβ_seq hproc hinit hK⟩

/-- Combined repaired statement of `\label{LemUpperBound}(a,b)` with `rChoice ν`, `xiChoice ν`,
and `δ_inv = (ε / (3 * T₁))^(1 + ν) / (e * A_max)`. -/
theorem lemUpperBound [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hRpos : 0 < ‖R‖) (hAmax : 2 ≤ maxActions A)
    {ε ν T₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hεR : ε ≤ 4 * ‖R‖ ^ 2)
    (hν : 0 < ν) (hT₁ : 3 * T₁ > ε)
    {π q : ℕ → Ω → (∀ i, A i → ℝ)} {act : ℕ → Ω → (∀ i, A i)}
    (hinit : ∀ ω i (a : A i), (maxActions A : ℝ)⁻¹ ≤ π 0 ω i a) :
    let δ_const := (ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ)
    let δ_inv := (ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ))
    let r := rChoice ν
    let τ := tauChoice (Fintype.card ι) (maxActions A) r ε
    let β₀_const := betaChoice R (Fintype.card ι) (maxActions A) ε r δ_const
    let β₀_inv := betaChoice R (Fintype.card ι) (maxActions A) ε r δ_inv
    (∀ {α β : ℕ → ℝ}, (∀ j, β (j + 1) = β₀_const) →
        IsAlgPartialProcess μ ℱ R τ α β π q act → ∀ {K : ℕ},
        (K : ℝ) ≤ xiChoice ν * (Real.log (ε / (3 * T₁)) / Real.log (1 - (1 - 2 * r) * β₀_const)) →
        IsDeltaGood δ_const K π) ∧
      (∀ {η : ℝ}, η ∈ Set.Ioo 0 1 → ∀ {k₀ : ℕ} {α β : ℕ → ℝ},
          (∀ j, β (j + 1) = β₀_inv / ((j + 1 + k₀ : ℝ) ^ η)) →
          IsAlgPartialProcess μ ℱ R τ α β π q act → ∀ {K : ℕ},
          (K : ℝ) ≤ (xiChoice ν / (1 - 2 * r) * ((1 - η) / β₀_inv) *
            Real.log (3 * T₁ / ε) + (1 + k₀ : ℝ) ^ (1 - η)) ^ (1 / (1 - η)) - (k₀ : ℝ) →
          IsDeltaGood δ_inv K π) := by
  have hT₁_pos : 0 < T₁ := by linarith
  have hApos : (0 : ℝ) < (maxActions A : ℝ) := Nat.cast_pos.mpr (maxActions_pos (A := A))
  have hδc_pos : 0 < (ε / (3 * T₁)) ^ (1 + ν) / (maxActions A : ℝ) := by positivity
  have hδi_pos : 0 < (ε / (3 * T₁)) ^ (1 + ν) / (Real.exp 1 * (maxActions A : ℝ)) := by
    positivity
  have hβc := Set.right_mem_Ioc.mpr (betaChoice_pos R hRpos hAmax (rChoice_mem hν) hε0 hδc_pos)
  have hβi := Set.right_mem_Ioc.mpr (betaChoice_pos R hRpos hAmax (rChoice_mem hν) hε0 hδi_pos)
  exact ⟨fun {α β} hβ_seq hproc {K} hK ↦
      lemUpperBoundFull_const_of_choice hRpos hAmax hε0 hε1 hεR hν hT₁ hβc hβ_seq hproc hinit hK,
    fun {η} hη {k₀ α β} hβ_seq hproc {K} hK ↦
      lemUpperBoundFull_invPoly_of_choice hRpos hAmax hε0 hε1 hεR hν hη hT₁ hβi hβ_seq hproc
        hinit hK⟩

end BoundaryControl

end

end Papers.arxiv_2407_20128

end
