module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.BattyChillTomilovScale.PolynomialDecay
public import Papers.arxiv_2405_18619.AbstractSystem.Resolvent

/-!
# Strong Stability and Polynomial Decay at `η = 0` for the Abstract Fractional System

Establishes strong stability and Batty–Chill–Tomilov polynomial decay for the abstract fractional
damped system `\eqref{abstract}` when `η = 0` (`Section 4.1`, `Theorem 4.1` / `\label{TBC}` and
`Proposition 4.2` / `\eqref{eta}` of Ammari, Komornik, Sepúlveda, and Vera,
`arXiv:2405.18619v1`), proved under standard Lean axioms.

Because `0 ∈ σ(𝒜)` on nontrivial Hilbert spaces
(`zero_notMem_resolventSet_fractionalDampedGenerator_eta_zero`), with `iℝ \ {0} ⊆ ρ(𝒜)`,
`‖R(iω, 𝒜)‖ = O(|ω|⁻¹)` as `ω → 0`, and `‖R(iω, 𝒜)‖ = O(|ω|^{1 - α})` as `|ω| → ∞`
(`resolvent_bound_imag_eta_zero`), we have `max 1 (1 - α) = 1`. Applying the Batty–Chill–Tomilov
theorem (`battyChillTomilov_operator_norm`, `battyChillTomilov_of_mem_domain_and_range`, and
`ContractionSemigroup.isStronglyStable_of_resolvent_imag_ne_zero_of_ker_eq_bot`) yields:

1. Strong stability (`isStronglyStable_fractionalDampedSemigroup_eta_zero`,
   `tendsto_fractionalDampedSemigroup_eta_zero`).
2. Operator-norm decay `‖S(t) (R(1, 𝒜) - I) R(1, 𝒜)‖ ≤ C (1 + t)⁻¹` (`t ≥ 0`) and `≤ C t⁻¹`
   (`t > 0`) (`operator_norm_decay_fractionalDampedSemigroup_eta_zero`).
3. Vector decay `‖S(t) (𝒜 w)‖ ≤ C (1 + t)⁻¹ (‖w‖ + ‖𝒜 w‖ + ‖𝒜² w‖)` for `t ≥ 0` and
   `≤ (C / √t) (‖w‖ + ‖𝒜 w‖ + ‖𝒜² w‖)` for `t > 0` on `w ∈ D(𝒜²)`
   (`polynomial_decay_fractionalDampedSemigroup_eta_zero_of_mem_domain_and_range`), together with
   the corresponding quantitative energy decay
   (`energy_decay_fractionalDampedSemigroup_eta_zero_of_mem_domain_and_range`).
4. Concrete nontrivial witness on `V = H = ℂ` at `α = 1 / 2`, `η = 0`
   (`fractionalDampedOscillator_eta_zero_stronglyStable_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_18619

open Complex Filter MeasureTheory Set
open scoped NNReal Topology InnerProductSpace

open TauCeti.Semigroups

section EtaZeroHelpers

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma resolvent_bounds_complexGenerator_eta_zero
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    (LinearPMap.ker ((fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
        hdensej).toStronglyContinuousSemigroup.complexGenerator
        (fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
          hdensej)) = ⊥) ∧
      (∀ ω : ℝ, ω ≠ 0 →
        ((ω : ℂ) * Complex.I) ∈ ((fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl
          hdenseL hdensej).toStronglyContinuousSemigroup.complexGenerator
          (fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
            hdensej)).resolventSet) ∧
      (∃ δ > 0, ∃ K₀ : ℝ, ∀ ω : ℝ, 0 < |ω| → |ω| ≤ δ →
        ‖LinearPMap.resolvent ((fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl
            hdenseL hdensej).toStronglyContinuousSemigroup.complexGenerator
            (fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
              hdensej)) ((ω : ℂ) * Complex.I)‖ ≤ K₀ * |ω| ^ (-(1 : ℝ))) ∧
      (∃ R > 0, ∃ K₁ : ℝ, ∀ ω : ℝ, R ≤ |ω| →
        ‖LinearPMap.resolvent ((fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl
            hdenseL hdensej).toStronglyContinuousSemigroup.complexGenerator
            (fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
              hdensej)) ((ω : ℂ) * Complex.I)‖ ≤ K₁ * |ω| ^ (1 - α)) := by
  have hgen := fractionalDampedSemigroup_complexGenerator hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
    hdensej
  have hker := ker_fractionalDampedGenerator_eq_bot hj hL_symm hα0 hα1 le_rfl
  obtain ⟨h_imag, ⟨K₀, _, hlow⟩, ⟨K₁, _, hhigh⟩⟩ :=
    resolvent_bound_imag_eta_zero hj hL_symm hL_surj hα0 hα1 hc₀ hcoerc
  rw [← hgen] at hker h_imag hlow hhigh
  exact ⟨hker, h_imag, ⟨1, zero_lt_one, K₀, hlow⟩, ⟨1, zero_lt_one, K₁, hhigh⟩⟩

private lemma inv_one_add_le_inv_sqrt {t : ℝ} (ht : 0 < t) :
    (1 + t)⁻¹ ≤ (Real.sqrt t)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqrt_le : Real.sqrt t ≤ 1 + t := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [Real.sq_sqrt ht.le]
    nlinarith [sq_nonneg t]
  exact inv_anti₀ hsqrt_pos hsqrt_le

end EtaZeroHelpers

/-! ### Section 1: Strong stability at `η = 0` -/

section StrongStability

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Strong stability at `η = 0`** (`Section 4.1`): under Poincaré coercivity and density of
`L.domain` and `range j`, `fractionalDampedSemigroup` at `η = 0` is strongly stable. -/
theorem isStronglyStable_fractionalDampedSemigroup_eta_zero
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
      hdensej).toStronglyContinuousSemigroup.IsStronglyStable := by
  set C := fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL hdensej
  have hS := fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
    hdensej
  obtain ⟨hker, h_imag, hlow, hhigh⟩ :=
    resolvent_bounds_complexGenerator_eta_zero hj hL_symm hL_surj hα0 hα1 hc₀ hcoerc hdenseL
      hdensej
  exact ContractionSemigroup.isStronglyStable_of_resolvent_imag_ne_zero_of_ker_eq_bot
    C hS (β := 1) (γ := 1 - α) le_rfl hker h_imag hlow hhigh

/-- **Orbitwise strong stability at `η = 0`**: for every initial state
`U₀ : FractionalDampedSpace V H α hα0 hα1`, `‖S(t) U₀‖ → 0` as `t → ∞`. -/
theorem tendsto_fractionalDampedSemigroup_eta_zero
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j)
    (U₀ : FractionalDampedSpace V H α hα0 hα1) :
    Tendsto (fun t : ℝ ↦
      (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
        hdensej).toStronglyContinuousSemigroup.realOperator t U₀) atTop (𝓝 0) :=
  (isStronglyStable_fractionalDampedSemigroup_eta_zero hj hL_symm hL_surj hα0 hα1 hc₀ hcoerc
    hdenseL hdensej) U₀

end StrongStability

/-! ### Section 2: Batty–Chill–Tomilov polynomial and energy decay at `η = 0` -/

section PolynomialAndEnergyDecay

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Batty–Chill–Tomilov operator-norm decay at `η = 0`**: since `β = 1` and `γ = 1 - α < 1`,
`max β γ = 1` and `‖S(t) (R(1, 𝒜) - I) R(1, 𝒜)‖ ≤ C (1 + t)⁻¹` (`t ≥ 0`), `≤ C t⁻¹` (`t > 0`). -/
theorem operator_norm_decay_fractionalDampedSemigroup_eta_zero
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    (∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖((fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
            hdensej).toStronglyContinuousSemigroup.realOperator t).comp
          (((LinearPMap.resolvent (fractionalDampedGenerator hj L hα0 hα1 0) 1 - 1) ∘L
            LinearPMap.resolvent (fractionalDampedGenerator hj L hα0 hα1 0) 1).restrictScalars
            ℝ)‖ ≤
        C * (1 + t)⁻¹) ∧
    (∃ C > 0, ∀ t : ℝ, 0 < t →
      ‖((fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
            hdensej).toStronglyContinuousSemigroup.realOperator t).comp
          (((LinearPMap.resolvent (fractionalDampedGenerator hj L hα0 hα1 0) 1 - 1) ∘L
            LinearPMap.resolvent (fractionalDampedGenerator hj L hα0 hα1 0) 1).restrictScalars
            ℝ)‖ ≤
        C * t⁻¹) := by
  set Csg := fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL hdensej
  set S := Csg.toStronglyContinuousSemigroup
  have hS := fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
    hdensej
  have hgen := fractionalDampedSemigroup_complexGenerator hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
    hdensej
  obtain ⟨_, h_imag, hlow, hhigh⟩ :=
    resolvent_bounds_complexGenerator_eta_zero hj hL_symm hL_surj hα0 hα1 hc₀ hcoerc hdenseL
      hdensej
  have hmax : max (1 : ℝ) (1 - α) = 1 := max_eq_left (by linarith)
  have hbct := S.battyChillTomilov_operator_norm hS Csg.hasGrowthBound (β := 1) (γ := 1 - α)
    le_rfl h_imag hlow hhigh
  rw [hgen, hmax, div_one] at hbct
  rcases hbct with ⟨⟨C₁, hC₁_pos, hC₁⟩, ⟨C₂, hC₂_pos, hC₂⟩⟩
  refine ⟨⟨C₁, hC₁_pos, fun t ht ↦ ?_⟩, ⟨C₂, hC₂_pos, fun t ht ↦ ?_⟩⟩
  · exact (hC₁ t ht).trans_eq (by rw [Real.rpow_neg_one])
  · exact (hC₂ t ht).trans_eq (by rw [Real.rpow_neg_one])

/-- **Theorem 4.1 / Proposition 4.2 specialization at `η = 0` (`D(𝒜) ∩ range 𝒜` vector decay)**:
there exists `C > 0` such that for every `w ∈ D(𝒜)` with `𝒜 w ∈ D(𝒜)`,
`‖S(t) (𝒜 w)‖ ≤ C (1 + t)⁻¹ (‖w‖ + ‖𝒜 w‖ + ‖𝒜² w‖)` (`t ≥ 0`) and
`‖S(t) (𝒜 w)‖ ≤ (C / √t) (‖w‖ + ‖𝒜 w‖ + ‖𝒜² w‖)` (`t > 0`). -/
theorem polynomial_decay_fractionalDampedSemigroup_eta_zero_of_mem_domain_and_range
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    ∃ C > 0,
      (∀ (t : ℝ), 0 ≤ t →
        ∀ (w : (fractionalDampedGenerator hj L hα0 hα1 0).domain)
          (hz : fractionalDampedGenerator hj L hα0 hα1 0 w ∈
            (fractionalDampedGenerator hj L hα0 hα1 0).domain),
          ‖(fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
              hdensej).toStronglyContinuousSemigroup.realOperator t
              (fractionalDampedGenerator hj L hα0 hα1 0 w)‖ ≤
            C * (1 + t)⁻¹ *
              (‖(w : FractionalDampedSpace V H α hα0 hα1)‖ +
                ‖fractionalDampedGenerator hj L hα0 hα1 0 w‖ +
                ‖fractionalDampedGenerator hj L hα0 hα1 0
                  ⟨fractionalDampedGenerator hj L hα0 hα1 0 w, hz⟩‖)) ∧
      (∀ (t : ℝ), 0 < t →
        ∀ (w : (fractionalDampedGenerator hj L hα0 hα1 0).domain)
          (hz : fractionalDampedGenerator hj L hα0 hα1 0 w ∈
            (fractionalDampedGenerator hj L hα0 hα1 0).domain),
          ‖(fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
              hdensej).toStronglyContinuousSemigroup.realOperator t
              (fractionalDampedGenerator hj L hα0 hα1 0 w)‖ ≤
            (C / Real.sqrt t) *
              (‖(w : FractionalDampedSpace V H α hα0 hα1)‖ +
                ‖fractionalDampedGenerator hj L hα0 hα1 0 w‖ +
                ‖fractionalDampedGenerator hj L hα0 hα1 0
                  ⟨fractionalDampedGenerator hj L hα0 hα1 0 w, hz⟩‖)) := by
  set Csg := fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL hdensej
  set S := Csg.toStronglyContinuousSemigroup
  have hS := fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
    hdensej
  have hgen := fractionalDampedSemigroup_complexGenerator hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
    hdensej
  obtain ⟨_, h_imag, hlow, hhigh⟩ :=
    resolvent_bounds_complexGenerator_eta_zero hj hL_symm hL_surj hα0 hα1 hc₀ hcoerc hdenseL
      hdensej
  have hmax : max (1 : ℝ) (1 - α) = 1 := max_eq_left (by linarith)
  have hbct := S.battyChillTomilov_of_mem_domain_and_range hS Csg.hasGrowthBound (β := 1)
    (γ := 1 - α) le_rfl h_imag hlow hhigh
  rw [hgen, hmax, div_one] at hbct
  rcases hbct with ⟨C, hC_pos, hnonneg, _⟩
  have hnonneg' : ∀ (t : ℝ), 0 ≤ t →
      ∀ (w : (fractionalDampedGenerator hj L hα0 hα1 0).domain)
        (hz : fractionalDampedGenerator hj L hα0 hα1 0 w ∈
          (fractionalDampedGenerator hj L hα0 hα1 0).domain),
        ‖S.realOperator t (fractionalDampedGenerator hj L hα0 hα1 0 w)‖ ≤
          C * (1 + t)⁻¹ *
            (‖(w : FractionalDampedSpace V H α hα0 hα1)‖ +
              ‖fractionalDampedGenerator hj L hα0 hα1 0 w‖ +
              ‖fractionalDampedGenerator hj L hα0 hα1 0
                ⟨fractionalDampedGenerator hj L hα0 hα1 0 w, hz⟩‖) := by
    intro t ht w hz
    exact (hnonneg t ht w hz).trans_eq (by rw [Real.rpow_neg_one])
  refine ⟨C, hC_pos, hnonneg', fun t ht w hz ↦ (hnonneg' t ht.le w hz).trans ?_⟩
  have hrate : C * (1 + t)⁻¹ ≤ C / Real.sqrt t :=
    (mul_le_mul_of_nonneg_left (inv_one_add_le_inv_sqrt ht) hC_pos.le).trans_eq
      (div_eq_mul_inv C _).symm
  exact mul_le_mul_of_nonneg_right hrate (by positivity)

/-- **Quantitative energy decay at `η = 0` on `D(𝒜) ∩ range 𝒜`**: there exists `C > 0` such that
for every `w ∈ D(𝒜)` with `𝒜 w ∈ D(𝒜)`,
`(1 / 2) * ‖S(t) (𝒜 w)‖² ≤ (C / (1 + t)²) * (‖w‖ + ‖𝒜 w‖ + ‖𝒜² w‖)²` (`t ≥ 0`) and
`(1 / 2) * ‖S(t) (𝒜 w)‖² ≤ (C / t) * (‖w‖ + ‖𝒜 w‖ + ‖𝒜² w‖)²` (`t > 0`). -/
theorem energy_decay_fractionalDampedSemigroup_eta_zero_of_mem_domain_and_range
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    ∃ C > 0,
      (∀ (t : ℝ), 0 ≤ t →
        ∀ (w : (fractionalDampedGenerator hj L hα0 hα1 0).domain)
          (hz : fractionalDampedGenerator hj L hα0 hα1 0 w ∈
            (fractionalDampedGenerator hj L hα0 hα1 0).domain),
          (1 / 2 : ℝ) * ‖(fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
              hdensej).toStronglyContinuousSemigroup.realOperator t
              (fractionalDampedGenerator hj L hα0 hα1 0 w)‖ ^ 2 ≤
            (C / (1 + t) ^ 2) *
              (‖(w : FractionalDampedSpace V H α hα0 hα1)‖ +
                ‖fractionalDampedGenerator hj L hα0 hα1 0 w‖ +
                ‖fractionalDampedGenerator hj L hα0 hα1 0
                  ⟨fractionalDampedGenerator hj L hα0 hα1 0 w, hz⟩‖) ^ 2) ∧
      (∀ (t : ℝ), 0 < t →
        ∀ (w : (fractionalDampedGenerator hj L hα0 hα1 0).domain)
          (hz : fractionalDampedGenerator hj L hα0 hα1 0 w ∈
            (fractionalDampedGenerator hj L hα0 hα1 0).domain),
          (1 / 2 : ℝ) * ‖(fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
              hdensej).toStronglyContinuousSemigroup.realOperator t
              (fractionalDampedGenerator hj L hα0 hα1 0 w)‖ ^ 2 ≤
            (C / t) *
              (‖(w : FractionalDampedSpace V H α hα0 hα1)‖ +
                ‖fractionalDampedGenerator hj L hα0 hα1 0 w‖ +
                ‖fractionalDampedGenerator hj L hα0 hα1 0
                  ⟨fractionalDampedGenerator hj L hα0 hα1 0 w, hz⟩‖) ^ 2) := by
  obtain ⟨C₁, hC₁_pos, hnonneg, hpos⟩ :=
    polynomial_decay_fractionalDampedSemigroup_eta_zero_of_mem_domain_and_range hj hL_symm hL_surj
      hα0 hα1 hc₀ hcoerc hdenseL hdensej
  refine ⟨(1 / 2 : ℝ) * C₁ ^ 2, by positivity, fun t ht w hz ↦ ?_, fun t ht w hz ↦ ?_⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnonneg t ht w hz) 2
    rw [mul_pow, mul_pow, inv_pow] at hsq
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (hpos t ht w hz) 2
    rw [mul_pow, div_pow, Real.sq_sqrt ht.le] at hsq
    exact (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

end PolynomialAndEnergyDecay

/-! ### Section 3: Concrete nontrivial witness on `ℂ` at `α = 1 / 2`, `η = 0` -/

section Witnesses

/-- **Concrete nontrivial witness at `η = 0`**: for the fractional oscillator
`z'' + z + ∂_t^{1/2, 0} z = 0` on `V = H = ℂ` (`j = id`, `L = id`, `α = 1 / 2`, `η = 0`), the
generated semigroup is strongly stable, satisfies the `O((1 + t)⁻¹)` (`t ≥ 0`) and `O(t^{-1/2})`
(`t > 0`) decay estimates on `D(𝒜) ∩ range 𝒜` (with a genuine nonzero element `𝒜 w ∈ D(𝒜)`). -/
theorem fractionalDampedOscillator_eta_zero_stronglyStable_witness :
    let hj : Function.Injective (ContinuousLinearMap.id ℂ ℂ) := fun _ _ h ↦ h
    let L : ℂ →ₗ.[ℂ] ℂ := (LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤
    let hL_symm : ∀ (u : L.domain) (w : ℂ),
        ⟪ContinuousLinearMap.id ℂ ℂ w, L u⟫_ℂ = ⟪w, (u : ℂ)⟫_ℂ := fun _ _ ↦ rfl
    let hL_surj : Function.Surjective L := fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hα1 : (1 / 2 : ℝ) < 1 := by norm_num
    let hdenseL : Dense (L.domain : Set ℂ) := dense_univ
    let hdensej : DenseRange (ContinuousLinearMap.id ℂ ℂ) := fun x ↦ subset_closure ⟨x, rfl⟩
    let 𝒜 := fractionalDampedGenerator hj L hα0 hα1 0
    let S := (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
      hdensej).toStronglyContinuousSemigroup
    S.IsStronglyStable ∧
      (∃ C > 0,
        (∀ (t : ℝ), 0 ≤ t →
          ∀ (w : 𝒜.domain) (hz : 𝒜 w ∈ 𝒜.domain),
            ‖S.realOperator t (𝒜 w)‖ ≤
              C * (1 + t)⁻¹ *
                (‖(w : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ + ‖𝒜 w‖ +
                  ‖𝒜 ⟨𝒜 w, hz⟩‖)) ∧
        (∀ (t : ℝ), 0 < t →
          ∀ (w : 𝒜.domain) (hz : 𝒜 w ∈ 𝒜.domain),
            ‖S.realOperator t (𝒜 w)‖ ≤
              (C / Real.sqrt t) *
                (‖(w : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ + ‖𝒜 w‖ +
                  ‖𝒜 ⟨𝒜 w, hz⟩‖))) ∧
      (∃ w : 𝒜.domain, 𝒜 w ∈ 𝒜.domain ∧ 𝒜 w ≠ 0) := by
  intro hj L hL_symm hL_surj hα0 hα1 hdenseL hdensej 𝒜 S
  refine ⟨isStronglyStable_fractionalDampedSemigroup_eta_zero hj hL_symm hL_surj hα0 hα1
      (c₀ := 1) zero_lt_one (fun u ↦ by simp) hdenseL hdensej,
    polynomial_decay_fractionalDampedSemigroup_eta_zero_of_mem_domain_and_range hj hL_symm hL_surj
      hα0 hα1 (c₀ := 1) zero_lt_one (fun u ↦ by simp) hdenseL hdensej, ?_⟩
  set Csg := fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL hdensej
  have hS := fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
    hdensej
  have hgen := fractionalDampedSemigroup_complexGenerator hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
    hdensej
  have h1_mem : (1 : ℂ) ∈ 𝒜.resolventSet := by
    dsimp only [𝒜]; rw [← hgen]
    exact S.mem_resolventSet_complexGenerator hS Csg.hasGrowthBound (by simp)
  let x₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1 := ⟨1, 0, 0⟩
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ one_ne_zero (congrArg FractionalDampedSpace.pos h)
  let w₀ : 𝒜.domain := ⟨𝒜.resolvent 1 x₀, LinearPMap.resolvent_mem_domain h1_mem x₀⟩
  let w : 𝒜.domain := ⟨𝒜.resolvent 1 w₀, LinearPMap.resolvent_mem_domain h1_mem w₀⟩
  have hw₀_eq : (w₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1) - 𝒜 w₀ = x₀ := by
    simpa [w₀] using LinearPMap.smul_sub_apply_resolvent h1_mem x₀
  have hw_eq : (w : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1) - 𝒜 w = w₀ := by
    simpa [w] using LinearPMap.smul_sub_apply_resolvent h1_mem w₀
  have hAw_eq : 𝒜 w = (w : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1) - w₀ := by
    rw [← hw_eq]; abel
  have hz : 𝒜 w ∈ 𝒜.domain := by
    rw [hAw_eq]; exact 𝒜.domain.sub_mem w.2 w₀.2
  refine ⟨w, hz, fun hAw0 ↦ ?_⟩
  have hw_ker : (w : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1) ∈ LinearPMap.ker 𝒜 :=
    LinearPMap.mem_ker_iff.mpr ⟨w, rfl, hAw0⟩
  rw [ker_fractionalDampedGenerator_eq_bot hj hL_symm hα0 hα1 le_rfl, Submodule.mem_bot] at hw_ker
  have hw₀_zero : (w₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1) = 0 := by
    rw [← hw_eq, hw_ker, hAw0, sub_zero]
  have hw₀_sub0 : w₀ = 0 := Subtype.ext hw₀_zero
  apply hx₀_ne
  rw [← hw₀_eq, hw₀_zero, hw₀_sub0, LinearPMap.map_zero, sub_zero]

end Witnesses

end Papers.arxiv_2405_18619

end
