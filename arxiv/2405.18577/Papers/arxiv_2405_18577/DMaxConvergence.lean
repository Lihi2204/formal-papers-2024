module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18577.DMaxCore

/-!
# Convergence of Single-Loop SMAG for DMax Optimization (Theorem 1)

Non-asymptotic and asymptotic `O(ε⁻⁴)` convergence guarantees for Algorithm 1 (`\label{algo:1}` in
`SLDC_arxiv_v3.tex`), built cleanly atop `DMaxCore`:

1. **Detailed Theorem 1**:
   `thm1_full` using the repaired smoothness constant `smagLFRepaired`, and `thm1_full_paperLF`
   confirming exact equivalence with the literal paper formula `smagLFPaper` since the `L_F`
   step-size branch is never active.
2. **Asymptotic Theorem 1**:
   `thm1`, proving explicit constants `τ, C_η, C_T` with `η₁ = C_η ε²`, `η₀ = τ η₁`, and
   `T ≥ C_T ε⁻⁴` yielding `IsNearlyEpsCritical` for both `x_ϕ^{\bar t}` and `x_ψ^{\bar t}`.

## Main declarations

- `thm1_full`, `thm1_full_paperLF`, `thm1`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- Detailed convergence Theorem `\label{thm:1_full}` (L993--1199): `thm1_full`, `thm1_full_paperLF`.
- Asymptotic convergence Theorem `\label{thm:1}` (L583--586): `thm1`.

## Formalization Notes

Proposition 1 uses `min δ_ψ δ_ϕ` in `L_F`, which is refuted in
`Papers/arxiv_2405_18577/ErrataCounterexamples.lean`; `thm1_full_paperLF` proves that the branch
`1 / (2 * L_F * τ)` is inactive under `η₁ ≤ min {γ^2 (γ⁻¹ - δ_ϕ)/2, γ^2 (γ⁻¹ - δ_ψ)/2}`, so
both the repaired and literal `thm:1_full` bounds hold.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### Theorem 1 (`thm:1_full` and `thm:1`) -/

section Theorem1

private lemma inv_min_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b)⁻¹ = max a⁻¹ b⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h)]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h)]

private lemma min_div_two_eq (a b : ℝ) : min (a / 2) (b / 2) = min a b / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (by norm_num))]

private lemma min_one_sq_div_sq {γ : ℝ} (hγ : 0 < γ) :
    min 1 (γ ^ 2) / γ ^ 2 = min 1 (γ⁻¹ ^ 2) := by
  rcases le_total 1 (γ ^ 2) with h1 | h1
  · have hinv : γ⁻¹ ^ 2 ≤ 1 := by rw [inv_pow]; exact inv_le_one_of_one_le₀ h1
    rw [min_eq_left h1, min_eq_right hinv, div_eq_mul_inv, inv_pow, one_mul]
  · have hinv : 1 ≤ γ⁻¹ ^ 2 := by rw [inv_pow]; exact (one_le_inv₀ (sq_pos_of_pos hγ)).2 h1
    rw [min_eq_right h1, min_eq_left hinv, div_self (sq_pos_of_pos hγ).ne']

private lemma beta_eq_mul_min {η₁ α τ : ℝ} (hη₁ : 0 ≤ η₁) :
    min (η₁ * α / 2) (τ * η₁ / 2) = η₁ * min α τ / 2 := by
  rw [show η₁ * α / 2 = η₁ * (α / 2) by ring, show τ * η₁ / 2 = η₁ * (τ / 2) by ring,
    ← mul_min_of_nonneg _ _ hη₁, min_div_two_eq, mul_div_assoc]

private lemma smagAlpha_bounds {γ : ℝ≥0} {δ_ϕ δ_ψ μ_ϕ μ_ψ : ℝ}
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ)) :
    let α := smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ
    2 * α ≤ (γ : ℝ)⁻¹ - δ_ϕ ∧ 2 * α ≤ (γ : ℝ)⁻¹ - δ_ψ ∧ α ≤ μ_ϕ ∧ α ≤ μ_ψ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hc_ϕ : 0 < (γ : ℝ)⁻¹ - δ_ϕ := by
    rw [show (γ : ℝ)⁻¹ - δ_ϕ = (1 - δ_ϕ * (γ : ℝ)) / (γ : ℝ) by field_simp [hγ'.ne']]
    exact div_pos hγϕ hγ'
  have hc_ψ : 0 < (γ : ℝ)⁻¹ - δ_ψ := by
    rw [show (γ : ℝ)⁻¹ - δ_ψ = (1 - δ_ψ * (γ : ℝ)) / (γ : ℝ) by field_simp [hγ'.ne']]
    exact div_pos hγψ hγ'
  dsimp only
  have h1 : smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ ≤ ((γ : ℝ)⁻¹ - δ_ϕ) / 4 := by
    rw [smagAlpha_def]
    exact min_le_left _ _
  have h2 : smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ ≤ ((γ : ℝ)⁻¹ - δ_ψ) / 4 := by
    rw [smagAlpha_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h3 : smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ ≤ μ_ϕ := by
    rw [smagAlpha_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ ≤ μ_ψ := by
    rw [smagAlpha_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨by linarith only [h1, hc_ϕ], by linarith only [h2, hc_ψ], h3, h4⟩

private lemma smagTau_bounds {γ : ℝ≥0} {α μ_ϕ μ_ψ L_ϕyx L_ψzx : ℝ} :
    let τ := smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx
    τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4 ∧
      (0 < L_ϕyx → τ ≤ μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx)) ∧
      (0 < L_ψzx → τ ≤ μ_ψ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ψzx)) := by
  dsimp only
  refine ⟨?_, fun hL ↦ ?_, fun hL ↦ ?_⟩
  · rw [smagTau_def]
    exact min_le_left _ _
  · have h : smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx ≤
        if L_ϕyx ≤ 0 then (γ : ℝ) ^ 2 * α ^ 2 / 4
        else μ_ϕ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ϕyx) := by
      rw [smagTau_def]
      exact (min_le_right _ _).trans (min_le_left _ _)
    split_ifs at h with hle
    · linarith only [hL, hle]
    · exact h
  · have h : smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx ≤
        if L_ψzx ≤ 0 then (γ : ℝ) ^ 2 * α ^ 2 / 4
        else μ_ψ ^ (3 / 2 : ℝ) * (γ : ℝ) ^ 2 * α ^ (3 / 2 : ℝ) / (4 * L_ψzx) := by
      rw [smagTau_def]
      exact (min_le_right _ _).trans (min_le_right _ _)
    split_ifs at h with hle
    · linarith only [hL, hle]
    · exact h

private lemma dmax_noise_bound {γ : ℝ≥0} {α τ νbar η₀ η₁ M ε : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hτ : 0 < τ) (hν : 0 < νbar) (hη₁ : 0 < η₁)
    (hη₀ : η₀ = τ * η₁) (hε : 0 < ε)
    (hη₁_noise : M ≠ 0 → η₁ ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) *
      ε ^ 2) :
    48 * η₀ * η₁ * M ^ 2 / (νbar * min (η₁ * α / 2) (η₀ / 2) * (γ : ℝ) ^ 2 * α) ≤
      min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  by_cases hM0 : M = 0
  · simp only [hM0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
    positivity
  · have h_beta : min (η₁ * α / 2) (η₀ / 2) = η₁ * min α τ / 2 := by
      rw [hη₀]
      exact beta_eq_mul_min hη₁.le
    have h_eq : 48 * η₀ * η₁ * M ^ 2 / (νbar * min (η₁ * α / 2) (η₀ / 2) * (γ : ℝ) ^ 2 * α) =
        (96 * τ * M ^ 2 / (νbar * min α τ * (γ : ℝ) ^ 2 * α)) * η₁ := by
      rw [h_beta, hη₀]
      field_simp [hη₁.ne', hν.ne', (lt_min hα hτ).ne', hγ'.ne', hα.ne']
      ring
    rw [h_eq]
    have hmul := mul_le_mul_of_nonneg_left (hη₁_noise hM0)
      (by positivity : 0 ≤ 96 * τ * M ^ 2 / (νbar * min α τ * (γ : ℝ) ^ 2 * α))
    refine hmul.trans_eq ?_
    have hid : 96 * τ * M ^ 2 / (νbar * min α τ * (γ : ℝ) ^ 2 * α) *
        (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2) =
        (min 1 ((γ : ℝ) ^ 2) / (γ : ℝ) ^ 2) * (ε ^ 2 / 8) := by
      field_simp [hν.ne', (lt_min hα hτ).ne', hγ'.ne', hα.ne', hτ.ne', hM0]
      ring
    rw [hid, min_one_sq_div_sq hγ']

/-- **Theorem 1 (detailed quantitative version)** (`\label{thm:1_full}` in `SLDC_arxiv_v3.tex`,
L993--1016) with repaired `L_F = smagLFRepaired γ δ_ϕ δ_ψ`. -/
theorem thm1_full {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    {ε : ℝ} (hε : 0 < ε)
    (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z} (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z)
    {T : ℕ} (hT_pos : 1 ≤ T)
    (hT :
      let α := smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ
      let τ := smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx
      let νbar := smagNu γ α τ
      let L_F := smagLFRepaired γ δ_ϕ δ_ψ
      let η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
      let η₀ := τ * η₁
      let P₀ := smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ
      let F₀ := moreauApprox γ (dmaxPhi ϕ Y) (dmaxPhi ψ Z) x₀
      smagT γ δ_ϕ δ_ψ α τ νbar L_F F₀ F_star P₀ M ε ≤ (T : ℝ)) :
    let α := smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ
    let τ := smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx
    let νbar := smagNu γ α τ
    let L_F := smagLFRepaired γ δ_ϕ δ_ψ
    let η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
    let η₀ := τ * η₁
    let Φ := dmaxPhi ϕ Y
    let Ψ := dmaxPhi ψ Z
    let pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
    let pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
    let μbar := P.prod (unifFinMeasure T)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      (∫ p : Ω × Fin T,
          (‖(s (p.2.1 + 1) p.1).xPhi - pΦ (s p.2.1 p.1).x‖ ^ 2 +
            ‖(s (p.2.1 + 1) p.1).xPsi - pΨ (s p.2.1 p.1).x‖ ^ 2 +
            ‖moreauApproxGrad γ Φ Ψ (s p.2.1 p.1).x‖ ^ 2) ∂μbar) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      IsNearlyEpsCritical μbar Φ Ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPhi) ∧
      IsNearlyEpsCritical μbar Φ Ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPsi) := by
  dsimp only
  set α := smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ
  set τ := smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx
  set νbar := smagNu γ α τ
  set L_F := smagLFRepaired γ δ_ϕ δ_ψ
  set η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
  set η₀ := τ * η₁
  set P₀ := smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ
  set F₀ := moreauApprox γ (dmaxPhi ϕ Y) (dmaxPhi ψ Z) x₀
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hα_pos : 0 < α := smagAlpha_pos hγ hγϕ hγψ hAss.hμ_ϕ_pos hAss.hμ_ψ_pos
  obtain ⟨hα_phi, hα_psi, hα_muPhi, hα_muPsi⟩ := smagAlpha_bounds hγ hγϕ hγψ
  have hc_ϕ : 0 < (γ : ℝ)⁻¹ - δ_ϕ := by linarith only [hα_pos, hα_phi]
  have hc_ψ : 0 < (γ : ℝ)⁻¹ - δ_ψ := by linarith only [hα_pos, hα_psi]
  have hτ_pos : 0 < τ := smagTau_pos hγ hα_pos hAss.hμ_ϕ_pos hAss.hμ_ψ_pos
  obtain ⟨hτ_bd, hτ_phi, hτ_psi⟩ :=
    smagTau_bounds (γ := γ) (α := α) (μ_ϕ := μ_ϕ) (μ_ψ := μ_ψ) (L_ϕyx := L_ϕyx) (L_ψzx := L_ψzx)
  have hν_pos : 0 < νbar := lt_min zero_lt_one (by positivity)
  have hLF_pos : 0 < L_F := smagLFRepaired_pos hγ hγϕ hγψ
  have hη₁_eq := smagEta1_eq_of_le_repaired (M := M) (ε := ε) (ν := νbar) hγ hAss.hδ_ϕ_nn
    hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi hτ_pos hτ_bd hLF_pos le_rfl
  have hη₁_pos : 0 < η₁ := by
    change 0 < smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
    rw [hη₁_eq]
    dsimp only
    refine lt_min (by positivity) (lt_min (by positivity) ?_)
    split_ifs <;> positivity
  have hη₁_phi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2 := by
    change smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε ≤ _
    rw [hη₁_eq]
    exact min_le_left _ _
  have hη₁_psi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2 := by
    change smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε ≤ _
    rw [hη₁_eq]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hη₁_noise :
      M ≠ 0 → η₁ ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2 :=
    fun hM0 ↦ by
      change smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε ≤ _
      rw [hη₁_eq]
      dsimp only
      simp only [hM0, ↓reduceIte]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have h_noise :
      48 * η₀ * η₁ * M ^ 2 / (νbar * min (η₁ * α / 2) (η₀ / 2) * (γ : ℝ) ^ 2 * α) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) :=
    dmax_noise_bound hγ hα_pos hτ_pos hν_pos hη₁_pos rfl hε hη₁_noise
  have h_init :
      (F₀ - F_star + P₀) / (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) := by
    have hT_eq := smagT_eq_of_le_repaired (F₀ := F₀) (F_star := F_star) (P₀ := P₀) (M := M)
      (ε := ε) (ν := νbar) hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi hτ_pos
      hτ_bd hLF_pos le_rfl
    have h_inv_eta1 : η₁⁻¹ =
        max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)))
          (max (2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ)))
            (if M = 0 then 0
             else 768 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α * ε ^ 2))) := by
      change (smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε)⁻¹ = _
      rw [hη₁_eq]
      dsimp only
      set a := (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2
      set b := (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2
      have ha_pos : 0 < a := by positivity
      have hb_pos : 0 < b := by positivity
      have ha_inv : a⁻¹ = 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ)) := by
        dsimp only [a]; field_simp [hγ'.ne', hc_ϕ.ne']
      have hb_inv : b⁻¹ = 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ)) := by
        dsimp only [b]; field_simp [hγ'.ne', hc_ψ.ne']
      by_cases hM0 : M = 0
      · simp only [hM0, ↓reduceIte]
        rw [min_left_comm a b a, min_self a, min_comm b a, inv_min_of_pos ha_pos hb_pos,
          ha_inv, hb_inv, max_eq_left (by positivity : 0 ≤ 2 / ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ)))]
      · simp only [hM0, ↓reduceIte]
        set d := min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2
        have hd_pos : 0 < d := by positivity
        rw [inv_min_of_pos ha_pos (lt_min hb_pos hd_pos), inv_min_of_pos hb_pos hd_pos,
          ha_inv, hb_inv]
        have hd_inv : d⁻¹ =
            768 * τ * M ^ 2 / (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α * ε ^ 2) := by
          dsimp only [d]
          field_simp [hγ'.ne', (lt_min hα_pos hτ_pos).ne', hν_pos.ne', hα_pos.ne', hτ_pos.ne',
            hM0, hε.ne']
        rw [hd_inv]
    have hT_rewrite :
        (16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) * η₁⁻¹ ≤
          (T : ℝ) := by
      have heq := hT_eq
      dsimp only at heq
      rw [← h_inv_eta1] at heq
      exact heq ▸ hT
    have h_beta_eq : min (η₁ * α / 2) (η₀ / 2) = η₁ * min α τ / 2 := by
      change min (η₁ * α / 2) (τ * η₁ / 2) = _
      exact beta_eq_mul_min hη₁_pos.le
    have hT_real : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
    have hβ_pos : 0 < min (η₁ * α / 2) (η₀ / 2) := by
      rw [h_beta_eq]
      exact div_pos (mul_pos hη₁_pos (lt_min hα_pos hτ_pos)) two_pos
    rw [div_le_iff₀ (mul_pos (mul_pos hν_pos hβ_pos) hT_real)]
    have hmul := mul_le_mul_of_nonneg_left hT_rewrite
      (by positivity : 0 ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16)
    have hid :
        min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16 *
          ((16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) *
            η₁⁻¹) = F₀ - F_star + P₀ := by
      field_simp [(lt_min zero_lt_one (sq_pos_of_pos (inv_pos.2 hγ'))).ne',
        (lt_min hα_pos hτ_pos).ne', hν_pos.ne', hε.ne', hη₁_pos.ne']
    have hid2 : min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) * (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) =
        (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16) * (T : ℝ) := by
      rw [h_beta_eq]
      ring
    calc F₀ - F_star + P₀
        = min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16 *
            ((16 * (F₀ - F_star + P₀) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2)) *
              η₁⁻¹) := hid.symm
      _ ≤ min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * ε ^ 2 * η₁ / 16 * (T : ℝ) := hmul
      _ = min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) *
            (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) := hid2.symm
  exact dmax_telescoping_core hAss hγ hγϕ hγψ hα_pos hα_phi hα_psi hα_muPhi hα_muPsi
    hτ_pos hτ_bd hτ_phi hτ_psi hη₁_pos hη₁_phi hη₁_psi rfl hε x₀ xPhi₀ xPsi₀ hy₀ hz₀ hT_pos
    h_noise h_init

/-- Literal-`L_F` invariance of Theorem 1 (`\label{thm:1_full}`, `SLDC_arxiv_v3.tex` L998--1016):
replacing `smagLFRepaired` with the literal paper formula `smagLFPaper γ δ_ϕ δ_ψ =
2 / (γ - γ^2 * min δ_ψ δ_ϕ)` yields the exact same `η₁` and `T` threshold and the same
convergence guarantee. -/
theorem thm1_full_paperLF {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    {ε : ℝ} (hε : 0 < ε)
    (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z} (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z)
    {T : ℕ} (hT_pos : 1 ≤ T)
    (hT :
      let α := smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ
      let τ := smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx
      let νbar := smagNu γ α τ
      let L_F := smagLFPaper γ δ_ϕ δ_ψ
      let η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
      let η₀ := τ * η₁
      let P₀ := smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ
      let F₀ := moreauApprox γ (dmaxPhi ϕ Y) (dmaxPhi ψ Z) x₀
      smagT γ δ_ϕ δ_ψ α τ νbar L_F F₀ F_star P₀ M ε ≤ (T : ℝ)) :
    let α := smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ
    let τ := smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx
    let νbar := smagNu γ α τ
    let L_F := smagLFPaper γ δ_ϕ δ_ψ
    let η₁ := smagEta1 γ δ_ϕ δ_ψ α τ νbar L_F M ε
    let η₀ := τ * η₁
    let Φ := dmaxPhi ϕ Y
    let Ψ := dmaxPhi ψ Z
    let pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
    let pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
    let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
    let μbar := P.prod (unifFinMeasure T)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ((∫ ω, ‖(s (t + 1) ω).xPhi - pΦ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖(s (t + 1) ω).xPsi - pΨ (s t ω).x‖ ^ 2 ∂P) +
          (∫ ω, ‖moreauApproxGrad γ Φ Ψ (s t ω).x‖ ^ 2 ∂P))) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      (∫ p : Ω × Fin T,
          (‖(s (p.2.1 + 1) p.1).xPhi - pΦ (s p.2.1 p.1).x‖ ^ 2 +
            ‖(s (p.2.1 + 1) p.1).xPsi - pΨ (s p.2.1 p.1).x‖ ^ 2 +
            ‖moreauApproxGrad γ Φ Ψ (s p.2.1 p.1).x‖ ^ 2) ∂μbar) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
      IsNearlyEpsCritical μbar Φ Ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPhi) ∧
      IsNearlyEpsCritical μbar Φ Ψ ε (fun p ↦ (s (p.2.1 + 1) p.1).xPsi) := by
  dsimp only
  set α := smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ
  set τ := smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx
  set νbar := smagNu γ α τ
  have hα_pos : 0 < α := smagAlpha_pos hγ hγϕ hγψ hAss.hμ_ϕ_pos hAss.hμ_ψ_pos
  obtain ⟨hα_phi, hα_psi, -, -⟩ := smagAlpha_bounds hγ hγϕ hγψ
  have hτ_pos : 0 < τ := smagTau_pos hγ hα_pos hAss.hμ_ϕ_pos hAss.hμ_ψ_pos
  have hτ_bd : τ ≤ (γ : ℝ) ^ 2 * α ^ 2 / 4 :=
    (smagTau_bounds (γ := γ) (α := α) (μ_ϕ := μ_ϕ) (μ_ψ := μ_ψ)
      (L_ϕyx := L_ϕyx) (L_ψzx := L_ψzx)).1
  have hLF_rep_pos : 0 < smagLFRepaired γ δ_ϕ δ_ψ := smagLFRepaired_pos hγ hγϕ hγψ
  obtain ⟨hLF_pap_pos, hLF_pap_le⟩ := smagLFPaper_pos_and_le_repaired hγ hγϕ hγψ
  have h_eta_eq :
      smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFPaper γ δ_ϕ δ_ψ) M ε =
        smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFRepaired γ δ_ϕ δ_ψ) M ε := by
    rw [smagEta1_eq_of_le_repaired hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi
        hτ_pos hτ_bd hLF_pap_pos hLF_pap_le,
      smagEta1_eq_of_le_repaired hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi
        hτ_pos hτ_bd hLF_rep_pos le_rfl]
  have h_T_eq :
      smagT γ δ_ϕ δ_ψ α τ νbar (smagLFPaper γ δ_ϕ δ_ψ)
          (moreauApprox γ (dmaxPhi ϕ Y) (dmaxPhi ψ Z) x₀) F_star
          (smagP0 ϕ ψ Y Z γ (τ * smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFPaper γ δ_ϕ δ_ψ) M ε)
            (smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFPaper γ δ_ϕ δ_ψ) M ε)
            α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ) M ε =
        smagT γ δ_ϕ δ_ψ α τ νbar (smagLFRepaired γ δ_ϕ δ_ψ)
          (moreauApprox γ (dmaxPhi ϕ Y) (dmaxPhi ψ Z) x₀) F_star
          (smagP0 ϕ ψ Y Z γ (τ * smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFRepaired γ δ_ϕ δ_ψ) M ε)
            (smagEta1 γ δ_ϕ δ_ψ α τ νbar (smagLFRepaired γ δ_ϕ δ_ψ) M ε)
            α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ) M ε := by
    rw [h_eta_eq,
      smagT_eq_of_le_repaired hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi
        hτ_pos hτ_bd hLF_pap_pos hLF_pap_le,
      smagT_eq_of_le_repaired hγ hAss.hδ_ϕ_nn hAss.hδ_ψ_nn hγϕ hγψ hα_pos.le hα_phi hα_psi
        hτ_pos hτ_bd hLF_rep_pos le_rfl]
  rw [h_eta_eq]
  dsimp only at hT
  rw [h_T_eq] at hT
  exact thm1_full hAss hγ hγϕ hγψ hε x₀ xPhi₀ xPsi₀ hy₀ hz₀ hT_pos hT

private lemma dmax_p0_branch_bound {Hₓ H_b Ξ Ω : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ] [MeasurableSpace H_b]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Ξ} {ξ : ℕ → Ω → Ξ}
    (hξ_law : HasLaw (ξ 0) ν P)
    {B : Set H_b} {M : ℝ} (gX : Hₓ → H_b → Ξ → Hₓ)
    (h_meas : Measurable (fun p : (Hₓ × H_b) × Ξ ↦ gX p.1.1 p.1.2 p.2))
    (h_int : ∀ x, ∀ b ∈ B, Integrable (fun η ↦ ‖gX x b η‖ ^ 2) ν)
    (h_bd : ∀ x, ∀ b ∈ B, ∫ η, ‖gX x b η‖ ^ 2 ∂ν ≤ M ^ 2)
    {γ : ℝ≥0} (hγ : 0 < γ) {η₁ ηCap : ℝ} (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ ηCap)
    (x₀ u₀ uStar : Hₓ) {b₀ : H_b} (hb₀ : b₀ ∈ B) :
    (∫ ω, ‖(u₀ - η₁ • (gX u₀ b₀ (ξ 0 ω) + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar‖ ^ 2 ∂P) ≤
      2 * ‖u₀ - uStar‖ ^ 2 + 4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw hξ_law
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hg0_meas : Measurable (fun η ↦ gX u₀ b₀ η) :=
    h_meas.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  let gfn : Ξ → ℝ := fun η ↦
    ‖(u₀ - η₁ • (gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar‖ ^ 2
  have hcont : Continuous
      (fun z : Hₓ ↦ ‖(u₀ - η₁ • (z + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar‖ ^ 2) :=
    ((continuous_const.sub (continuous_const.smul
      (continuous_id.add continuous_const))).sub continuous_const).norm.pow 2
  have hgfn_meas : Measurable gfn := hcont.measurable.comp hg0_meas
  have h_eq :
      (∫ ω, ‖(u₀ - η₁ • (gX u₀ b₀ (ξ 0 ω) + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar‖ ^ 2 ∂P) =
        ∫ η, gfn η ∂ν := by
    rw [← hξ_law.map_eq]
    exact (integral_map hξ_law.aemeasurable hgfn_meas.aestronglyMeasurable).symm
  have hpt : ∀ η, gfn η ≤ 2 * ‖u₀ - uStar‖ ^ 2 + 4 * η₁ ^ 2 * ‖gX u₀ b₀ η‖ ^ 2 +
      4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2 := fun η ↦ by
    dsimp only [gfn]
    have hrew : (u₀ - η₁ • (gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))) - uStar =
        (u₀ - uStar) - η₁ • (gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀)) := by abel
    rw [hrew]
    have htri1 := norm_sub_le (u₀ - uStar) (η₁ • (gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀)))
    have h1 : ‖(u₀ - uStar) - η₁ • (gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))‖ ^ 2 ≤
        2 * ‖u₀ - uStar‖ ^ 2 +
          2 * ‖η₁ • (gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))‖ ^ 2 := by
      nlinarith only [htri1,
        sq_nonneg (‖u₀ - uStar‖ - ‖η₁ • (gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))‖),
        norm_nonneg ((u₀ - uStar) - η₁ • (gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀)))]
    have htri2 := norm_add_le (gX u₀ b₀ η) ((γ : ℝ)⁻¹ • (u₀ - x₀))
    have h2 : ‖gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀)‖ ^ 2 ≤
        2 * ‖gX u₀ b₀ η‖ ^ 2 + 2 * ‖(γ : ℝ)⁻¹ • (u₀ - x₀)‖ ^ 2 := by
      nlinarith only [htri2, sq_nonneg (‖gX u₀ b₀ η‖ - ‖(γ : ℝ)⁻¹ • (u₀ - x₀)‖),
        norm_nonneg (gX u₀ b₀ η + (γ : ℝ)⁻¹ • (u₀ - x₀))]
    rw [norm_smul, Real.norm_of_nonneg hη₁_pos.le, mul_pow] at h1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le), mul_pow] at h2
    nlinarith only [h1, h2, sq_nonneg η₁]
  have h_int1 : Integrable (fun _ : Ξ ↦ 2 * ‖u₀ - uStar‖ ^ 2) ν := integrable_const _
  have h_int2 : Integrable (fun η ↦ 4 * η₁ ^ 2 * ‖gX u₀ b₀ η‖ ^ 2) ν :=
    (h_int u₀ b₀ hb₀).const_mul _
  have h_int12 : Integrable (fun η ↦ 2 * ‖u₀ - uStar‖ ^ 2 +
      4 * η₁ ^ 2 * ‖gX u₀ b₀ η‖ ^ 2) ν := h_int1.add h_int2
  have h_int3 : Integrable
      (fun _ : Ξ ↦ 4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2) ν := integrable_const _
  have hrhs_int : Integrable (fun η ↦ 2 * ‖u₀ - uStar‖ ^ 2 + 4 * η₁ ^ 2 * ‖gX u₀ b₀ η‖ ^ 2 +
      4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2) ν := h_int12.add h_int3
  have hgfn_int : Integrable gfn ν := hrhs_int.mono' hgfn_meas.aestronglyMeasurable
    (Eventually.of_forall fun η ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt η)
  have hmono := integral_mono hgfn_int hrhs_int hpt
  have hrhs_split : ∫ η, (2 * ‖u₀ - uStar‖ ^ 2 + 4 * η₁ ^ 2 * ‖gX u₀ b₀ η‖ ^ 2 +
        4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2) ∂ν =
      2 * ‖u₀ - uStar‖ ^ 2 + 4 * η₁ ^ 2 * (∫ η, ‖gX u₀ b₀ η‖ ^ 2 ∂ν) +
        4 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2 := by
    rw [integral_add h_int12 h_int3, integral_add h_int1 h_int2,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  have hbd_M := h_bd u₀ b₀ hb₀
  have hη_sq : η₁ ^ 2 ≤ ηCap ^ 2 := pow_le_pow_left₀ hη₁_pos.le hη₁_le 2
  have h_nonneg : 0 ≤ M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖u₀ - x₀‖ ^ 2 := by positivity
  rw [h_eq]
  nlinarith only [hmono, hrhs_split, hbd_M, hη_sq, h_nonneg]

/-- **Theorem 1 (asymptotic `O(ε⁻⁴)` complexity)** (`\label{thm:1}` in `SLDC_arxiv_v3.tex`,
L583--586): with `η₁ = C_η ε²` and `η₀ = τ η₁` (`0 < ε ≤ 1`), after `T ≥ C_T ε⁻⁴` iterations,
both `x_ϕ^{\bar t}` and `x_ψ^{\bar t}` are nearly `ε`-critical points of Problem `(1)`. -/
theorem thm1 {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hγψ : 0 < 1 - δ_ψ * (γ : ℝ))
    (x₀ xPhi₀ xPsi₀ : Hₓ) {y₀ : Hᵧ} {z₀ : H_z} (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Z) :
    ∃ τ C_η C_T : ℝ, 0 < τ ∧ 0 < C_η ∧ 1 ≤ C_T ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let η₁ := C_η * ε ^ 2
        let η₀ := τ * η₁
        ∀ T : ℕ, C_T * ε ^ (-4 : ℤ) ≤ (T : ℝ) →
          let s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
          let μbar := P.prod (unifFinMeasure T)
          1 ≤ T ∧
            (∫ p : Ω × Fin T,
                (‖(s (p.2.1 + 1) p.1).xPhi -
                    TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ
                      (s p.2.1 p.1).x‖ ^ 2 +
                  ‖(s (p.2.1 + 1) p.1).xPsi -
                    TauCeti.proximalMap (fun z ↦ (dmaxPhi ψ Z z : EReal)) γ
                      (s p.2.1 p.1).x‖ ^ 2 +
                  ‖moreauApproxGrad γ (dmaxPhi ϕ Y) (dmaxPhi ψ Z) (s p.2.1 p.1).x‖ ^ 2)
                ∂μbar) ≤
              min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 4) ∧
            IsNearlyEpsCritical μbar (dmaxPhi ϕ Y) (dmaxPhi ψ Z) ε
              (fun p ↦ (s (p.2.1 + 1) p.1).xPhi) ∧
            IsNearlyEpsCritical μbar (dmaxPhi ϕ Y) (dmaxPhi ψ Z) ε
              (fun p ↦ (s (p.2.1 + 1) p.1).xPsi) := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hAss.hξ_law 0)
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set α := smagAlpha γ δ_ϕ δ_ψ μ_ϕ μ_ψ
  set τ := smagTau γ α μ_ϕ μ_ψ L_ϕyx L_ψzx
  set νbar := smagNu γ α τ
  have hα_pos : 0 < α := smagAlpha_pos hγ hγϕ hγψ hAss.hμ_ϕ_pos hAss.hμ_ψ_pos
  obtain ⟨hα_phi, hα_psi, hα_muPhi, hα_muPsi⟩ := smagAlpha_bounds hγ hγϕ hγψ
  have hτ_pos : 0 < τ := smagTau_pos hγ hα_pos hAss.hμ_ϕ_pos hAss.hμ_ψ_pos
  obtain ⟨hτ_bd, hτ_phi, hτ_psi⟩ :=
    smagTau_bounds (γ := γ) (α := α) (μ_ϕ := μ_ϕ) (μ_ψ := μ_ψ) (L_ϕyx := L_ϕyx) (L_ψzx := L_ψzx)
  have hc_ϕ : 0 < (γ : ℝ)⁻¹ - δ_ϕ := by linarith only [hα_pos, hα_phi]
  have hc_ψ : 0 < (γ : ℝ)⁻¹ - δ_ψ := by linarith only [hα_pos, hα_psi]
  have hν_pos : 0 < νbar := lt_min zero_lt_one (by positivity)
  set ηCap : ℝ := min ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    ((γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2)
  have hηCap_pos : 0 < ηCap := lt_min (by positivity) (by positivity)
  set C_η : ℝ := if M = 0 then ηCap
    else min ηCap (min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2))
  have hC_η_pos : 0 < C_η := by
    dsimp only [C_η]
    split_ifs with hM0
    · exact hηCap_pos
    · exact lt_min hηCap_pos (by positivity)
  have hC_η_le : C_η ≤ ηCap := by
    dsimp only [C_η]
    split_ifs with hM0
    · exact le_rfl
    · exact min_le_left _ _
  set Φ := dmaxPhi ϕ Y
  set Ψ := dmaxPhi ψ Z
  set pΦ := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ
  set pΨ := TauCeti.proximalMap (fun z ↦ (Ψ z : EReal)) γ
  set yStar := fun x ↦ uniqueArgmax Y (ϕ x) y₀
  set zStar := fun x ↦ uniqueArgmax Z (ψ x) z₀
  obtain ⟨R_Y, hR_Y⟩ := hAss.hY_comp.isBounded.subset_closedBall (0 : Hᵧ)
  obtain ⟨R_Z, hR_Z⟩ := hAss.hZ_comp.isBounded.subset_closedBall (0 : H_z)
  set diamY2 : ℝ := 4 * (max R_Y 0) ^ 2
  set diamZ2 : ℝ := 4 * (max R_Z 0) ^ 2
  set P0_max : ℝ := (2 * τ / ((γ : ℝ) ^ 2 * α)) *
    ((2 * ‖xPhi₀ - pΦ x₀‖ ^ 2 + 4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPhi₀ - x₀‖ ^ 2)) +
      diamY2 +
      (2 * ‖xPsi₀ - pΨ x₀‖ ^ 2 + 4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPsi₀ - x₀‖ ^ 2)) +
      diamZ2)
  set F₀ := moreauApprox γ Φ Ψ x₀
  set C_T : ℝ := max 1 (16 * (F₀ - F_star + P0_max) /
    (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η))
  refine ⟨τ, C_η, C_T, hτ_pos, hC_η_pos, le_max_left _ _, fun ε hε hε1 T hT_bd ↦ ?_⟩
  have hε_neg4 : 1 ≤ ε ^ (-4 : ℤ) := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    exact (one_le_inv₀ (pow_pos hε 4)).2 (pow_le_one₀ hε.le hε1)
  have hT_real : 1 ≤ (T : ℝ) :=
    (le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε_neg4 zero_le_one)
      (mul_le_mul_of_nonneg_right (le_max_left 1 _) (by positivity))).trans hT_bd
  have hT_pos : 1 ≤ T := by exact_mod_cast hT_real
  set η₁ := C_η * ε ^ 2
  set η₀ := τ * η₁
  have hε_sq_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hη₁_pos : 0 < η₁ := mul_pos hC_η_pos (sq_pos_of_pos hε)
  have hη₁_le_cap : η₁ ≤ ηCap :=
    (mul_le_mul_of_nonneg_right hC_η_le (sq_nonneg ε)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε_sq_le1 hηCap_pos.le)
  have hη₁_phi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2 := hη₁_le_cap.trans (min_le_left _ _)
  have hη₁_psi : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ψ) / 2 := hη₁_le_cap.trans (min_le_right _ _)
  have hη₁_noise :
      M ≠ 0 → η₁ ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) * ε ^ 2 :=
    fun hM0 ↦ by
      have hC_le : C_η ≤ min 1 ((γ : ℝ) ^ 2) * min α τ * νbar * α / (768 * τ * M ^ 2) := by
        dsimp only [C_η]
        split_ifs with h0
        · exact absurd h0 hM0
        · exact min_le_right _ _
      exact mul_le_mul_of_nonneg_right hC_le (sq_nonneg ε)
  have h_noise := dmax_noise_bound hγ hα_pos hτ_pos hν_pos hη₁_pos rfl hε hη₁_noise
  set s := smagIter Y Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ
  have hP0_le_max :
      smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ ≤ P0_max := by
    have hs1 := integrable_smagIter_sq hAss hγ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ hz₀ 1
    have h_phi_b := dmax_p0_branch_bound (hAss.hξ_law 0) gPhiX hAss.h_meas_gPhiX
      hAss.h_int_gPhiX hAss.h_bd_gPhiX hγ hη₁_pos hη₁_le_cap x₀ xPhi₀ (pΦ x₀) hy₀
    have h_psi_b := dmax_p0_branch_bound (hAss.hξ_law 0) gPsiX hAss.h_meas_gPsiX
      hAss.h_int_gPsiX hAss.h_bd_gPsiX hγ hη₁_pos hη₁_le_cap x₀ xPsi₀ (pΨ x₀) hz₀
    have h_phi_eq : (∫ ω, ‖(s 1 ω).xPhi - pΦ (s 0 ω).x‖ ^ 2 ∂P) =
        ∫ ω, ‖(xPhi₀ - η₁ • (gPhiX xPhi₀ y₀ (ξ 0 ω) + (γ : ℝ)⁻¹ • (xPhi₀ - x₀))) - pΦ x₀‖ ^ 2
          ∂P := rfl
    have h_psi_eq : (∫ ω, ‖(s 1 ω).xPsi - pΨ (s 0 ω).x‖ ^ 2 ∂P) =
        ∫ ω, ‖(xPsi₀ - η₁ • (gPsiX xPsi₀ z₀ (ξ 0 ω) + (γ : ℝ)⁻¹ • (xPsi₀ - x₀))) - pΨ x₀‖ ^ 2
          ∂P := rfl
    have hy1_bd : (∫ ω, ‖(s 1 ω).y - yStar (pΦ (s 0 ω).x)‖ ^ 2 ∂P) ≤ diamY2 := by
      have hpt : ∀ ω, ‖(s 1 ω).y - yStar (pΦ (s 0 ω).x)‖ ^ 2 ≤ diamY2 := fun ω ↦ by
        have hy_mem : (s 1 ω).y ∈ Y := smagIter_y_mem hAss.hY_ne hAss.hY_comp.isClosed
          hAss.hY_conv Z γ η₀ η₁ x₀ xPhi₀ xPsi₀ hy₀ z₀ gPhiX gPhiY gPsiX gPsiZ ξ 1 ω
        have hyS_mem : yStar (pΦ (s 0 ω).x) ∈ Y :=
          uniqueArgmax_mem (existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hAss.hY_ne
            hAss.hY_comp.isClosed hAss.hμ_ϕ_pos hAss.hϕ_sc hAss.hϕ_derivY (pΦ (s 0 ω).x))
        have h1 : ‖(s 1 ω).y‖ ≤ max R_Y 0 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using
            (hR_Y hy_mem).trans (le_max_left R_Y 0)
        have h2 : ‖yStar (pΦ (s 0 ω).x)‖ ≤ max R_Y 0 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using
            (hR_Y hyS_mem).trans (le_max_left R_Y 0)
        have htri : ‖(s 1 ω).y - yStar (pΦ (s 0 ω).x)‖ ≤ 2 * max R_Y 0 :=
          (norm_sub_le _ _).trans (by linarith only [h1, h2])
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith only [hsq, show (2 * max R_Y 0) ^ 2 = diamY2 by dsimp only [diamY2]; ring]
      have hy_int : Integrable (fun ω ↦ ‖(s 1 ω).y - yStar (pΦ (s 0 ω).x)‖ ^ 2) P := by
        have hm : AEStronglyMeasurable
            (fun ω ↦ ‖(s 1 ω).y - yStar (pΦ (s 0 ω).x)‖ ^ 2) P := by
          have heq : (fun ω ↦ ‖(s 1 ω).y - yStar (pΦ (s 0 ω).x)‖ ^ 2) =
              fun ω ↦ ‖(s 1 ω).y - yStar (pΦ x₀)‖ ^ 2 := funext fun ω ↦ rfl
          rw [heq]
          exact ((hs1.2.2.2.2.2.2.2.1.sub aemeasurable_const).norm.pow_const
            2).aestronglyMeasurable
        exact (integrable_const diamY2).mono' hm (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hpt ω)
      have hm := integral_mono hy_int (integrable_const diamY2) hpt
      rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
    have hz1_bd : (∫ ω, ‖(s 1 ω).z - zStar (pΨ (s 0 ω).x)‖ ^ 2 ∂P) ≤ diamZ2 := by
      have hpt : ∀ ω, ‖(s 1 ω).z - zStar (pΨ (s 0 ω).x)‖ ^ 2 ≤ diamZ2 := fun ω ↦ by
        have hz_mem : (s 1 ω).z ∈ Z := smagIter_z_mem Y hAss.hZ_ne hAss.hZ_comp.isClosed
          hAss.hZ_conv γ η₀ η₁ x₀ xPhi₀ xPsi₀ y₀ hz₀ gPhiX gPhiY gPsiX gPsiZ ξ 1 ω
        have hzS_mem : zStar (pΨ (s 0 ω).x) ∈ Z :=
          uniqueArgmax_mem (existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hAss.hZ_ne
            hAss.hZ_comp.isClosed hAss.hμ_ψ_pos hAss.hψ_sc hAss.hψ_derivZ (pΨ (s 0 ω).x))
        have h1 : ‖(s 1 ω).z‖ ≤ max R_Z 0 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using
            (hR_Z hz_mem).trans (le_max_left R_Z 0)
        have h2 : ‖zStar (pΨ (s 0 ω).x)‖ ≤ max R_Z 0 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using
            (hR_Z hzS_mem).trans (le_max_left R_Z 0)
        have htri : ‖(s 1 ω).z - zStar (pΨ (s 0 ω).x)‖ ≤ 2 * max R_Z 0 :=
          (norm_sub_le _ _).trans (by linarith only [h1, h2])
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith only [hsq, show (2 * max R_Z 0) ^ 2 = diamZ2 by dsimp only [diamZ2]; ring]
      have hz_int : Integrable (fun ω ↦ ‖(s 1 ω).z - zStar (pΨ (s 0 ω).x)‖ ^ 2) P := by
        have hm : AEStronglyMeasurable
            (fun ω ↦ ‖(s 1 ω).z - zStar (pΨ (s 0 ω).x)‖ ^ 2) P := by
          have heq : (fun ω ↦ ‖(s 1 ω).z - zStar (pΨ (s 0 ω).x)‖ ^ 2) =
              fun ω ↦ ‖(s 1 ω).z - zStar (pΨ x₀)‖ ^ 2 := funext fun ω ↦ rfl
          rw [heq]
          exact ((hs1.2.2.2.2.2.2.2.2.1.sub aemeasurable_const).norm.pow_const
            2).aestronglyMeasurable
        exact (integrable_const diamZ2).mono' hm (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hpt ω)
      have hm := integral_mono hz_int (integrable_const diamZ2) hpt
      rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
    rw [smagP0_def]
    have hcoeff_eq : 2 * η₀ / (η₁ * (γ : ℝ) ^ 2 * α) = 2 * τ / ((γ : ℝ) ^ 2 * α) := by
      change 2 * (τ * η₁) / (η₁ * (γ : ℝ) ^ 2 * α) = _
      field_simp [hη₁_pos.ne', hγ'.ne', hα_pos.ne']
    rw [hcoeff_eq]
    have h_sum_le :
        (∫ ω, ‖(s 1 ω).xPhi - pΦ (s 0 ω).x‖ ^ 2 ∂P) +
            (∫ ω, ‖(s 1 ω).y - yStar (pΦ (s 0 ω).x)‖ ^ 2 ∂P) +
            (∫ ω, ‖(s 1 ω).xPsi - pΨ (s 0 ω).x‖ ^ 2 ∂P) +
            (∫ ω, ‖(s 1 ω).z - zStar (pΨ (s 0 ω).x)‖ ^ 2 ∂P) ≤
          (2 * ‖xPhi₀ - pΦ x₀‖ ^ 2 + 4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPhi₀ - x₀‖ ^ 2)) +
            diamY2 +
            (2 * ‖xPsi₀ - pΨ x₀‖ ^ 2 + 4 * ηCap ^ 2 * (M ^ 2 + (γ : ℝ)⁻¹ ^ 2 * ‖xPsi₀ - x₀‖ ^ 2)) +
            diamZ2 := by
      linarith only [h_phi_eq, h_phi_b, h_psi_eq, h_psi_b, hy1_bd, hz1_bd]
    exact mul_le_mul_of_nonneg_left h_sum_le (by positivity)
  have h_init :
      (F₀ - F_star + smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ) /
        (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) ≤
        min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) := by
    have h_beta_eq : min (η₁ * α / 2) (η₀ / 2) = η₁ * min α τ / 2 := by
      change min (η₁ * α / 2) (τ * η₁ / 2) = _
      exact beta_eq_mul_min hη₁_pos.le
    have hβ_pos : 0 < min (η₁ * α / 2) (η₀ / 2) := by
      rw [h_beta_eq]
      exact div_pos (mul_pos hη₁_pos (lt_min hα_pos hτ_pos)) two_pos
    have hCT_ge : 16 * (F₀ - F_star + P0_max) /
        (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η) ≤ C_T := le_max_right _ _
    have hT_ge_exp : (16 * (F₀ - F_star + P0_max) /
        (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) * ε ^ (-4 : ℤ) ≤ (T : ℝ) :=
      (mul_le_mul_of_nonneg_right hCT_ge (by positivity)).trans hT_bd
    have h_num_le : F₀ - F_star +
        smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ ≤
        F₀ - F_star + P0_max := by linarith only [hP0_le_max]
    rw [div_le_iff₀ (mul_pos (mul_pos hν_pos hβ_pos) (zero_lt_one.trans_le hT_real))]
    have hden_pos : 0 < min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hT_ge_exp hden_pos.le
    have hε4 : ε ^ 4 * ε ^ (-4 : ℤ) = 1 := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_pos hε 4).ne']
    have hid1 : (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) *
        ((16 * (F₀ - F_star + P0_max) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) *
          ε ^ (-4 : ℤ)) = F₀ - F_star + P0_max := by
      calc (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) *
            ((16 * (F₀ - F_star + P0_max) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) *
              ε ^ (-4 : ℤ))
          = (F₀ - F_star + P0_max) *
              ((min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η /
                  (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) *
                (ε ^ 4 * ε ^ (-4 : ℤ))) := by ring
        _ = F₀ - F_star + P0_max := by
            rw [div_self (by positivity : min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η ≠ 0),
              hε4, mul_one, mul_one]
    have hid2 : min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) * (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) =
        (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) * (T : ℝ) := by
      rw [h_beta_eq]
      change min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) *
          (νbar * ((C_η * ε ^ 2) * min α τ / 2) * (T : ℝ)) = _
      ring
    calc F₀ - F_star +
          smagP0 ϕ ψ Y Z γ η₀ η₁ α x₀ xPhi₀ xPsi₀ y₀ z₀ gPhiX gPhiY gPsiX gPsiZ P ξ
        ≤ F₀ - F_star + P0_max := h_num_le
      _ = (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) *
            ((16 * (F₀ - F_star + P0_max) / (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η)) *
              ε ^ (-4 : ℤ)) := hid1.symm
      _ ≤ (min 1 ((γ : ℝ)⁻¹ ^ 2) * min α τ * νbar * C_η * ε ^ 4 / 16) * (T : ℝ) := hmul
      _ = min 1 ((γ : ℝ)⁻¹ ^ 2) * (ε ^ 2 / 8) * (νbar * min (η₁ * α / 2) (η₀ / 2) * (T : ℝ)) :=
          hid2.symm
  have hcore := dmax_telescoping_core hAss hγ hγϕ hγψ hα_pos hα_phi hα_psi hα_muPhi hα_muPsi
    hτ_pos hτ_bd hτ_phi hτ_psi hη₁_pos hη₁_phi hη₁_psi rfl hε x₀ xPhi₀ xPsi₀ hy₀ hz₀ hT_pos
    h_noise h_init
  exact ⟨hT_pos, hcore.2.1, hcore.2.2.1, hcore.2.2.2⟩

end Theorem1

end Papers.arxiv_2405_18577

end
