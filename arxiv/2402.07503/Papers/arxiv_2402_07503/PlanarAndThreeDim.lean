module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2402_07503.Classification
public import Papers.arxiv_2402_07503.LowDimensions
public import Papers.arxiv_2402_07503.MomentCore
public import Papers.arxiv_2402_07503.PrelimSDE

/-!
# Planar Classification (Theorem 3.11) and 3D Non-Uniqueness Family (Example 3.12)

This module formalizes Sections 3.3 and 3.4 of Michał Barski and Rafał Łochowski,
*Affine term structure models driven by independent Lévy processes* (`arXiv:2402.07503v1`),
building on `Classification` and `LowDimensions` under standard Lean axioms plus the two
allowlisted affine-process pillars imported via `PrelimSDE`:

1. **1D power-law martingale identification
   (`isGaussian_or_alphaStable_of_levyMartingaleLaplaceExponent_eq_pow`)**.
2. **Theorem 3.11 (`\label{tw d=2 independent coord.}`)**:
   `thm3_11_planar_single_power_iff`, `thm3_11_planar_single_power_sde_iff`,
   `thm3_11_planar_two_powers_iff`, `thm3_11_planar_two_powers_sde_iff`, and sharpness witness
   `thm3_11_eq_index_counterexample`.
3. **Example 3.12 (`\label{krokodyl}`)**:
   `ex3_12_Q`, `ex3_12_nu`, `ex3_12_G`, `ex3_12_three_dim_family_sde`, and `ex3_12_map_eq`.

## Source correspondence & errata

Corresponds to `CIR_independent_new12022024.tex`
(`arXiv:2402.07503v1`, lines `1193–1318`, `1840–1975`). See `README.md#formalization-notes`
regarding Theorem 3.11 Part I(a) canonical normalization and Part II strict index ordering
(`thm3_11_eq_index_counterexample`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open ProbabilityTheory (CBIParams IsLevyMeasure IsMartingaleProblemSolution
  alphaStableLevyMeasure atsTestDomain cbiGenerator discountedBondProcess isLevyMeasure_zero
  isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure)
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_07503

/-- Identification of a 1D spectrally positive Lévy-martingale Laplace exponent of power-law form
`c * b ^ α` (`α ∈ (1, 2]`, `c > 0`): Gaussian `(2 * c, 0)` when `α = 2`, and `α`-stable
`(0, alphaStableLevyMeasure α (c / canonicalStableConst α))` when `α < 2`. -/
theorem isGaussian_or_alphaStable_of_levyMartingaleLaplaceExponent_eq_pow
    {q α c : ℝ} {ν : Measure ℝ} (hq : 0 ≤ q) (hν : IsPosMartingaleJumpMeasure ν)
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hc : 0 < c)
    (heq : ∀ b ≥ 0, levyMartingaleLaplaceExponent q ν b = c * b ^ α) :
    (α = 2 → q = 2 * c ∧ ν = 0) ∧
      (α < 2 → q = 0 ∧ ν = alphaStableLevyMeasure α (c / canonicalStableConst α)) := by
  have hsum : ∀ b ≥ 0, (1 / 2 : ℝ) * q * b ^ 2 + jumpLaplaceExponent ν b =
      ∑ _ : Fin 1, c * b ^ α := fun b hb ↦ by
    rw [Fin.sum_univ_one, ← levyMartingaleLaplaceExponent_def, heq b hb]
  have hdecomp := levy_measure_decomposition_of_power_sum hν le_rfl
    (fun i j hij ↦ by fin_cases i; fin_cases j; exact (lt_irrefl 0 hij).elim)
    (fun _ ↦ ⟨hα1, hα2⟩) (fun _ ↦ hc) hsum
  rcases hdecomp with ⟨hq0, hIoo, _, hν_eq⟩ | ⟨h2, _, _, _, hν_eq⟩
  · have hlt : α < 2 := (hIoo 0).2
    exact ⟨fun h2 ↦ absurd h2 hlt.ne,
      fun _ ↦ ⟨by linarith, by simpa [Fin.sum_univ_one] using hν_eq⟩⟩
  · have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by ext i; fin_cases i; simp
    exact ⟨fun _ ↦ ⟨by linarith, by simpa [herase] using hν_eq⟩,
      fun hlt ↦ absurd h2 hlt.ne⟩

private lemma nonneg_of_pos_Ioi_continuousOn {G : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG_cont : ContinuousOn G (Ici 0)) (hG_pos : ∀ x > 0, ∀ i : Fin 2, 0 < G x i) :
    ∀ x ≥ 0, ∀ i : Fin 2, 0 ≤ G x i := fun x hx i ↦ by
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact ge_of_tendsto
      ((((PiLp.continuous_apply 2 _ i).comp_continuousOn hG_cont) 0
        (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
      (eventually_of_mem self_mem_nhdsWithin fun u hu ↦ (hG_pos u hu i).le)
  · exact (hG_pos x hx_pos i).le

private lemma levyMartingaleLaplaceExponent_eq_pow_of_dichotomy
    {q α c : ℝ} {ρ : Measure ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (hc : 0 < c)
    (h : (α = 2 ∧ q = 2 * c ∧ ρ = 0) ∨
      (α < 2 ∧ q = 0 ∧ ρ = alphaStableLevyMeasure α (c / canonicalStableConst α))) :
    ∀ b ≥ 0, levyMartingaleLaplaceExponent q ρ b = c * b ^ α := fun b hb ↦ by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hlt, rfl, rfl⟩
  · simp [levyMartingaleLaplaceExponent_def]
  · rw [levyMartingaleLaplaceExponent_def,
      jumpLaplaceExponent_alphaStableLevyMeasure hα1 hlt
        (div_pos hc (canonicalStableConst_pos hα1 hα2)) hb,
      div_mul_cancel₀ _ (canonicalStableConst_pos hα1 hα2).ne']; ring

private lemma isGeneratingPair_and_laplace_to_sde.{u} {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b₀ : ℝ} (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : Fin d ↦ fun ω ↦ Z 1 ω i) P₀)
    (hinfVar : ∀ i : Fin d,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
      0 < Q i i ∨ ¬ IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioo (-1) 1) νCoord)
    (hF_cont : ContinuousOn F (Ici 0)) (hb₀ : 0 ≤ b₀) (hF_eq : ∀ ⦃x : ℝ⦄, 0 ≤ x → F x = a * x + b₀)
    (hG_cont : ContinuousOn G (Ici 0)) {P : Prop} :
    (GeneratesAffineShortRateSDE.{u} Q ν F G ∧ P) ↔ (IsGeneratingPair Q ν G ∧ P) := by
  rw [generatesAffineShortRateSDE_iff_hasCBILevySDECoefficients.{u}
    hZ.posSemidef_Q hZ.isLevyMeasure_ν hZ.integrableOn_largeJumps hF_cont hG_cont]
  refine ⟨fun ⟨hc, hP⟩ ↦ ⟨hc.generatingPair, hP⟩, fun ⟨hPair, hP⟩ ↦ ⟨?_, hP⟩⟩
  have hG0 := G_zero_eq_zero_of_infinite_variation hZ hIndep hPair hinfVar
  exact ⟨hPair, hF_cont, a, b₀, hF_eq, by simpa [hG0] using hb₀⟩

private lemma planar_diag_v_laplace {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} {νCoord : Fin 2 → Measure ℝ}
    (hQ_diag : ∀ i j : Fin 2, i ≠ j → Q i j = 0) (hν_levy : IsLevyMeasure ν)
    (hν_mom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hν_sum : ν = ∑ i : Fin 2, (νCoord i).map (EuclideanSpace.single i))
    (hν_pm : ∀ i : Fin 2, IsPosMartingaleJumpMeasure (νCoord i))
    (hno_coord : ∀ i : Fin 2, νCoord i (Iio 0) = 0)
    {g₁ g₂ b : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hb : 0 ≤ b) :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![g₁, g₂]
    (1 / 2 : ℝ) * (g₁ ^ 2 * Q 0 0 + g₂ ^ 2 * Q 1 1) * b ^ 2 +
        jumpLaplaceExponent (projectedJumpMeasure ν v) b =
      levyMartingaleLaplaceExponent (Q 0 0) (νCoord 0) (g₁ * b) +
        levyMartingaleLaplaceExponent (Q 1 1) (νCoord 1) (g₂ * b) := by
  intro v
  have hv_nn : ∀ i : Fin 2, 0 ≤ v i := fun i ↦ by fin_cases i <;> simp [v, hg₁, hg₂]
  have hno_v := projectedJumpMeasure_Iio_zero_of_independent_coords hν_sum hno_coord hv_nn
  have h1 : multivariateLevyLaplace Q ν (b • v) =
      (1 / 2 : ℝ) * (g₁ ^ 2 * Q 0 0 + g₂ ^ 2 * Q 1 1) * b ^ 2 +
        jumpLaplaceExponent (projectedJumpMeasure ν v) b := by
    rw [multivariateLevyLaplace_smul_eq_jumpLaplaceExponent Q hν_levy hν_mom hno_v hb,
      diag_quad_eq hQ_diag v, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have h2 : multivariateLevyLaplace Q ν (b • v) =
      levyMartingaleLaplaceExponent (Q 0 0) (νCoord 0) (g₁ * b) +
        levyMartingaleLaplaceExponent (Q 1 1) (νCoord 1) (g₂ * b) := by
    rw [multivariateLevyLaplace_of_independent_coords hQ_diag hν_sum hν_pm hb hv_nn,
      Fin.sum_univ_two]; simp [v, mul_comm]
  exact h1.symm.trans h2

/-- **Theorem 3.11, Part I (`\label{tw d=2 independent coord.}`), generating-pair form:**
for a 2D Lévy martingale `Z` with independent infinite-variation regularly varying coordinates
of indices `2 ≥ α 0 ≥ α 1 > 1` and continuous `G` positive on `(0, ∞)` with
`G₂ / G₁ ∈ C¹(0, ∞)`, `(G, (Q, ν))` is a generating pair with `multivariateLevyLaplace Q ν
(b • G x) = η₁ * x * b ^ (α 0)` if and only if either (Ia) `G x = c₀ x^{1 / α₁} (g₁, g₂)` with
`g₁ Z₁ + g₂ Z₂` canonical `α₁`-stable, or (Ib) `α 0 = α 1`, both `Z₁, Z₂` are `α₁`-stable
with positive scales `c₁, c₂`, and `c₁ G₁(x)^{α₁} + c₂ G₂(x)^{α₁} = η₁ x`. -/
theorem thm3_11_planar_single_power_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    {G : ℝ → EuclideanSpace ℝ (Fin 2)} {α : Fin 2 → ℝ} {η₁ : ℝ}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : Fin 2 ↦ fun ω ↦ Z 1 ω i) P₀)
    (hno_coord : ∀ i : Fin 2,
      ((ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)) (Iio 0) = 0)
    (hinfVar : ∀ i : Fin 2,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
      0 < Q i i ∨ ¬ IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioo (-1) 1) νCoord)
    (hrv : ∀ i : Fin 2,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
      Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent (Q i i) νCoord) (α i))
    (hα₂ : 1 < α 1) (hα₁₂ : α 1 ≤ α 0) (hα₁ : α 0 ≤ 2)
    (hG_cont : ContinuousOn G (Ici 0)) (hG_pos : ∀ x > 0, ∀ i : Fin 2, 0 < G x i)
    (h_ratio_c1 : ContDiffOn ℝ 1 (fun x ↦ G x 1 / G x 0) (Ioi 0)) (hη₁ : 0 < η₁) :
    let νCoord : Fin 2 → Measure ℝ :=
      fun i ↦ (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
    (IsGeneratingPair Q ν G ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
        multivariateLevyLaplace Q ν (b • G x) = η₁ * x * b ^ (α 0)) ↔
      ((∃ g₁ > 0, ∃ g₂ > 0,
          let c₀ := (η₁ / canonicalStableConst (α 0)) ^ ((α 0)⁻¹)
          let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![g₁, g₂]
          ((α 0 = 2 ∧ g₁ ^ 2 * Q 0 0 + g₂ ^ 2 * Q 1 1 = 1 ∧ projectedJumpMeasure ν v = 0) ∨
           (α 0 < 2 ∧ g₁ ^ 2 * Q 0 0 + g₂ ^ 2 * Q 1 1 = 0 ∧
              projectedJumpMeasure ν v = alphaStableLevyMeasure (α 0) 1)) ∧
          ∀ x ≥ 0, G x 0 = c₀ * x ^ ((α 0)⁻¹) * g₁ ∧ G x 1 = c₀ * x ^ ((α 0)⁻¹) * g₂) ∨
        (α 0 = α 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0,
          ((α 0 = 2 ∧ Q 0 0 = 2 * c₁ ∧ νCoord 0 = 0 ∧ Q 1 1 = 2 * c₂ ∧ νCoord 1 = 0) ∨
           (α 0 < 2 ∧ Q 0 0 = 0 ∧ νCoord 0 = alphaStableLevyMeasure (α 0)
                (c₁ / canonicalStableConst (α 0)) ∧
              Q 1 1 = 0 ∧ νCoord 1 = alphaStableLevyMeasure (α 0)
                (c₂ / canonicalStableConst (α 0)))) ∧
          ∀ x ≥ 0, c₁ * (G x 0) ^ (α 0) + c₂ * (G x 1) ^ (α 0) = η₁ * x)) := by
  intro νCoord
  obtain ⟨⟨hQ_diag, hQ_nn⟩, hν_sum, hν_coord⟩ := independent_coords_triplet_decomp hZ hIndep
  have hν_pm : ∀ i : Fin 2, IsPosMartingaleJumpMeasure (νCoord i) := fun i ↦
    isPosMartingaleJumpMeasure_coord (hν_coord i).1 (hν_coord i).2 (hno_coord i)
  have hG_nn := nonneg_of_pos_Ioi_continuousOn hG_cont hG_pos
  have hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0 := fun x hx ↦
    projectedJumpMeasure_Iio_zero_of_independent_coords hν_sum hno_coord (hG_nn x hx)
  have hα₁_gt1 : 1 < α 0 := hα₂.trans_le hα₁₂
  have hml : ∀ x ≥ 0, ∀ b ≥ 0, multivariateLevyLaplace Q ν (b • G x) =
      levyMartingaleLaplaceExponent (Q 0 0) (νCoord 0) (b * G x 0) +
        levyMartingaleLaplaceExponent (Q 1 1) (νCoord 1) (b * G x 1) := fun x hx b hb ↦ by
    rw [multivariateLevyLaplace_of_independent_coords hQ_diag hν_sum hν_pm hb (hG_nn x hx),
      Fin.sum_univ_two]
  constructor
  · rintro ⟨hPair, hlap⟩
    have hG0 := G_zero_eq_zero_of_infinite_variation hZ hIndep hPair hinfVar
    have hlow := (planar_generating_pair_single_power_iff (hQ_nn 0) (hQ_nn 1)
      (hν_pm 0) (hν_pm 1) (hrv 0) (hrv 1) hα₂ hα₁₂ hα₁
      (by simp [hG0]) (by simp [hG0]) (fun x hx ↦ hG_pos x hx 0) (fun x hx ↦ hG_pos x hx 1)
      h_ratio_c1 hη₁).mp fun x hx b hb ↦ by rw [← hml x hx b hb, hlap hx hb]
    rcases hlow with ⟨g₁, hg₁, g₂, hg₂, hsum, hG_form⟩ |
        ⟨hα_eq, c₁, hc₁, c₂, hc₂, hc_eq, hd_eq, hG_form⟩
    · left; let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![g₁, g₂]
      have hno_v := projectedJumpMeasure_Iio_zero_of_independent_coords (g := v)
        hν_sum hno_coord fun i ↦ by fin_cases i <;> simp [v, hg₁.le, hg₂.le]
      let qv : ℝ := g₁ ^ 2 * Q 0 0 + g₂ ^ 2 * Q 1 1
      have hqv_nn : 0 ≤ qv := add_nonneg (mul_nonneg (sq_nonneg _) (hQ_nn 0))
        (mul_nonneg (sq_nonneg _) (hQ_nn 1))
      have hid := isGaussian_or_alphaStable_of_levyMartingaleLaplaceExponent_eq_pow hqv_nn
        (isPosMartingaleJumpMeasure_projectedJumpMeasure hZ.isLevyMeasure_ν
          hZ.integrableOn_largeJumps hno_v)
        hα₁_gt1 hα₁ (canonicalStableConst_pos hα₁_gt1 hα₁) fun b hb ↦ by
          rw [levyMartingaleLaplaceExponent_def,
            planar_diag_v_laplace hQ_diag hZ.isLevyMeasure_ν hZ.integrableOn_largeJumps hν_sum
              hν_pm hno_coord hg₁.le hg₂.le hb, hsum b hb]
      refine ⟨g₁, hg₁, g₂, hg₂, ?_, hG_form⟩
      rcases hα₁.eq_or_lt with h2 | hlt
      · left; obtain ⟨hq, hρ⟩ := hid.1 h2
        exact ⟨h2, by rw [h2, canonicalStableConst_two] at hq; linarith, hρ⟩
      · right; obtain ⟨hq, hρ⟩ := hid.2 hlt
        rw [div_self (canonicalStableConst_pos hα₁_gt1 hα₁).ne'] at hρ; exact ⟨hlt, hq, hρ⟩
    · right
      have hid1 := isGaussian_or_alphaStable_of_levyMartingaleLaplaceExponent_eq_pow
        (hQ_nn 0) (hν_pm 0) hα₁_gt1 hα₁ hc₁ hc_eq
      have hid2 := isGaussian_or_alphaStable_of_levyMartingaleLaplaceExponent_eq_pow
        (hQ_nn 1) (hν_pm 1) hα₁_gt1 hα₁ hc₂ hd_eq
      refine ⟨hα_eq, c₁, hc₁, c₂, hc₂, ?_, hG_form⟩
      rcases hα₁.eq_or_lt with h2 | hlt
      · exact Or.inl ⟨h2, (hid1.1 h2).1, (hid1.1 h2).2, (hid2.1 h2).1, (hid2.1 h2).2⟩
      · exact Or.inr ⟨hlt, (hid1.2 hlt).1, (hid1.2 hlt).2, (hid2.2 hlt).1, (hid2.2 hlt).2⟩
  · intro hrhs
    have hG0 : ∀ i : Fin 2, G 0 i = 0 := fun i ↦ by
      rcases hrhs with ⟨g₁, _, g₂, _, _, hG_eq⟩ | ⟨_, c₁, hc₁, c₂, hc₂, _, hG_eq⟩
      · obtain ⟨h0, h1⟩ := hG_eq 0 le_rfl
        have hr0 : (0 : ℝ) ^ ((α 0)⁻¹) = 0 :=
          Real.zero_rpow (inv_pos.mpr (zero_lt_one.trans hα₁_gt1)).ne'
        fin_cases i <;> simp [h0, h1, hr0]
      · have h0 := hG_eq 0 le_rfl; rw [mul_zero] at h0
        have ht0 : c₁ * (G 0 0) ^ (α 0) = 0 := le_antisymm
          (by have : 0 ≤ c₂ * (G 0 1) ^ (α 0) :=
                mul_nonneg hc₂.le (Real.rpow_nonneg (hG_nn 0 le_rfl 1) _); linarith)
          (mul_nonneg hc₁.le (Real.rpow_nonneg (hG_nn 0 le_rfl 0) _))
        have ht1 : c₂ * (G 0 1) ^ (α 0) = 0 := by linarith
        fin_cases i
        · exact Real.rpow_eq_zero (hG_nn 0 le_rfl 0) (zero_lt_one.trans hα₁_gt1).ne' |>.mp
            ((mul_eq_zero.mp ht0).resolve_left hc₁.ne')
        · exact Real.rpow_eq_zero (hG_nn 0 le_rfl 1) (zero_lt_one.trans hα₁_gt1).ne' |>.mp
            ((mul_eq_zero.mp ht1).resolve_left hc₂.ne')
    have hG0_vec : G 0 = 0 := by ext i; exact hG0 i
    have hlow_rhs : (∃ g₁ > 0, ∃ g₂ > 0,
        let c₀ := (η₁ / canonicalStableConst (α 0)) ^ ((α 0)⁻¹)
        (∀ b ≥ 0, levyMartingaleLaplaceExponent (Q 0 0) (νCoord 0) (g₁ * b) +
            levyMartingaleLaplaceExponent (Q 1 1) (νCoord 1) (g₂ * b) =
            canonicalStableConst (α 0) * b ^ (α 0)) ∧
          ∀ x ≥ 0, G x 0 = c₀ * x ^ ((α 0)⁻¹) * g₁ ∧ G x 1 = c₀ * x ^ ((α 0)⁻¹) * g₂) ∨
        (α 0 = α 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0,
          (∀ b ≥ 0, levyMartingaleLaplaceExponent (Q 0 0) (νCoord 0) b = c₁ * b ^ (α 0)) ∧
          (∀ b ≥ 0, levyMartingaleLaplaceExponent (Q 1 1) (νCoord 1) b = c₂ * b ^ (α 0)) ∧
          ∀ x ≥ 0, c₁ * (G x 0) ^ (α 0) + c₂ * (G x 1) ^ (α 0) = η₁ * x) := by
      rcases hrhs with ⟨g₁, hg₁, g₂, hg₂, hstab, hG_eq⟩ |
          ⟨hα_eq, c₁, hc₁, c₂, hc₂, hstab, hG_eq⟩
      · refine Or.inl ⟨g₁, hg₁, g₂, hg₂, fun b hb ↦ ?_, hG_eq⟩
        rw [← planar_diag_v_laplace hQ_diag hZ.isLevyMeasure_ν hZ.integrableOn_largeJumps
          hν_sum hν_pm hno_coord hg₁.le hg₂.le hb]
        rcases hstab with ⟨h2, hq, hρ⟩ | ⟨hlt, hq, hρ⟩
        · rw [h2, hρ, jumpLaplaceExponent_zero_measure, add_zero, canonicalStableConst_two,
            Real.rpow_two]; linear_combination (1 / 2 * b ^ 2) * hq
        · rw [hρ, jumpLaplaceExponent_alphaStableLevyMeasure hα₁_gt1 hlt one_pos hb]
          linear_combination (1 / 2 * b ^ 2) * hq
      · refine Or.inr ⟨hα_eq, c₁, hc₁, c₂, hc₂,
          levyMartingaleLaplaceExponent_eq_pow_of_dichotomy hα₁_gt1 hα₁ hc₁ (hstab.imp
            (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)),
          levyMartingaleLaplaceExponent_eq_pow_of_dichotomy hα₁_gt1 hα₁ hc₂ (hstab.imp
            (fun h ↦ ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩) (fun h ↦ ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)), hG_eq⟩
    have hlap : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
        multivariateLevyLaplace Q ν (b • G x) = η₁ * x * b ^ (α 0) := fun x hx b hb ↦ by
      rw [hml x hx b hb]
      exact (planar_generating_pair_single_power_iff (hQ_nn 0) (hQ_nn 1) (hν_pm 0) (hν_pm 1)
        (hrv 0) (hrv 1) hα₂ hα₁₂ hα₁ (hG0 0) (hG0 1)
        (fun u hu ↦ hG_pos u hu 0) (fun u hu ↦ hG_pos u hu 1) h_ratio_c1 hη₁).mpr
        hlow_rhs x hx b hb
    let P : AgParams := ⟨1, le_rfl, 0, 0, le_rfl, fun _ ↦ α 0, fun _ ↦ η₁,
      fun _ ↦ ⟨hα₁_gt1, hα₁⟩,
      fun i j hij ↦ by fin_cases i; fin_cases j; exact (lt_irrefl 0 hij).elim, fun _ ↦ hη₁⟩
    exact ⟨isGeneratingPair_of_laplace_agParams P hZ.posSemidef_Q hZ.isLevyMeasure_ν
      hZ.integrableOn_largeJumps hG_cont hno (by simp [hG0_vec])
      (fun x hx b hb ↦ by rw [hlap hx hb]; simp [P]; ring), hlap⟩

/-- **Theorem 3.11, Part I, SDE form:**
under the planar hypotheses of `thm3_11_planar_single_power_iff` together with continuous affine
drift `F x = a * x + b₀` (`b₀ ≥ 0`), `GeneratesAffineShortRateSDE.{u} Q ν F G` together with
`multivariateLevyLaplace Q ν (b • G x) = η₁ * x * b ^ (α 0)` is equivalent to `(Ia) ∨ (Ib)`. -/
theorem thm3_11_planar_single_power_sde_iff.{u} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin 2)} {α : Fin 2 → ℝ} {a b₀ η₁ : ℝ}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : Fin 2 ↦ fun ω ↦ Z 1 ω i) P₀)
    (hno_coord : ∀ i : Fin 2,
      ((ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)) (Iio 0) = 0)
    (hinfVar : ∀ i : Fin 2,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
      0 < Q i i ∨ ¬ IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioo (-1) 1) νCoord)
    (hrv : ∀ i : Fin 2,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
      Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent (Q i i) νCoord) (α i))
    (hα₂ : 1 < α 1) (hα₁₂ : α 1 ≤ α 0) (hα₁ : α 0 ≤ 2)
    (hF_cont : ContinuousOn F (Ici 0)) (hb₀ : 0 ≤ b₀) (hF_eq : ∀ ⦃x : ℝ⦄, 0 ≤ x → F x = a * x + b₀)
    (hG_cont : ContinuousOn G (Ici 0)) (hG_pos : ∀ x > 0, ∀ i : Fin 2, 0 < G x i)
    (h_ratio_c1 : ContDiffOn ℝ 1 (fun x ↦ G x 1 / G x 0) (Ioi 0)) (hη₁ : 0 < η₁) :
    let νCoord : Fin 2 → Measure ℝ :=
      fun i ↦ (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
    (GeneratesAffineShortRateSDE.{u} Q ν F G ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
        multivariateLevyLaplace Q ν (b • G x) = η₁ * x * b ^ (α 0)) ↔
      ((∃ g₁ > 0, ∃ g₂ > 0,
          let c₀ := (η₁ / canonicalStableConst (α 0)) ^ ((α 0)⁻¹)
          let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![g₁, g₂]
          ((α 0 = 2 ∧ g₁ ^ 2 * Q 0 0 + g₂ ^ 2 * Q 1 1 = 1 ∧ projectedJumpMeasure ν v = 0) ∨
           (α 0 < 2 ∧ g₁ ^ 2 * Q 0 0 + g₂ ^ 2 * Q 1 1 = 0 ∧
              projectedJumpMeasure ν v = alphaStableLevyMeasure (α 0) 1)) ∧
          ∀ x ≥ 0, G x 0 = c₀ * x ^ ((α 0)⁻¹) * g₁ ∧ G x 1 = c₀ * x ^ ((α 0)⁻¹) * g₂) ∨
        (α 0 = α 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0,
          ((α 0 = 2 ∧ Q 0 0 = 2 * c₁ ∧ νCoord 0 = 0 ∧ Q 1 1 = 2 * c₂ ∧ νCoord 1 = 0) ∨
           (α 0 < 2 ∧ Q 0 0 = 0 ∧ νCoord 0 = alphaStableLevyMeasure (α 0)
                (c₁ / canonicalStableConst (α 0)) ∧
              Q 1 1 = 0 ∧ νCoord 1 = alphaStableLevyMeasure (α 0)
                (c₂ / canonicalStableConst (α 0)))) ∧
          ∀ x ≥ 0, c₁ * (G x 0) ^ (α 0) + c₂ * (G x 1) ^ (α 0) = η₁ * x)) :=
  (isGeneratingPair_and_laplace_to_sde.{u} hZ hIndep hinfVar hF_cont hb₀ hF_eq hG_cont).trans
    (thm3_11_planar_single_power_iff hZ hIndep hno_coord hinfVar hrv hα₂ hα₁₂ hα₁
      hG_cont hG_pos h_ratio_c1 hη₁)

/-- **Theorem 3.11, Part II (`\label{tw d=2 independent coord.}`), generating-pair form:**
under strict index ordering `2 ≥ α 0 > α 1 > 1` and `η₁, η₂ > 0`, `(G, (Q, ν))` is a generating
pair with `multivariateLevyLaplace Q ν (b • G x) = x * (η₁ * b ^ (α 0) + η₂ * b ^ (α 1))` if and
only if `Z₁` is `α₁`-stable with scale `c₁ > 0`, `Z₂` is `α₂`-stable with scale `d₂ > 0`,
`G x 0 = (η₁ * x / c₁) ^ (α₁⁻¹)`, and `G x 1 = (η₂ * x / d₂) ^ (α₂⁻¹)`. -/
theorem thm3_11_planar_two_powers_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    {G : ℝ → EuclideanSpace ℝ (Fin 2)} {α : Fin 2 → ℝ} {η₁ η₂ : ℝ}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : Fin 2 ↦ fun ω ↦ Z 1 ω i) P₀)
    (hno_coord : ∀ i : Fin 2,
      ((ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)) (Iio 0) = 0)
    (hinfVar : ∀ i : Fin 2,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
      0 < Q i i ∨ ¬ IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioo (-1) 1) νCoord)
    (hrv : ∀ i : Fin 2,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
      Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent (Q i i) νCoord) (α i))
    (hα₂ : 1 < α 1) (hα₁₂ : α 1 < α 0) (hα₁ : α 0 ≤ 2)
    (hG_cont : ContinuousOn G (Ici 0)) (hG_pos : ∀ x > 0, ∀ i : Fin 2, 0 < G x i)
    (h_ratio_c1 : ContDiffOn ℝ 1 (fun x ↦ G x 1 / G x 0) (Ioi 0))
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    let νCoord : Fin 2 → Measure ℝ :=
      fun i ↦ (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
    (IsGeneratingPair Q ν G ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
        multivariateLevyLaplace Q ν (b • G x) = x * (η₁ * b ^ (α 0) + η₂ * b ^ (α 1))) ↔
      (∃ c₁ > 0, ∃ d₂ > 0,
        ((α 0 = 2 ∧ Q 0 0 = 2 * c₁ ∧ νCoord 0 = 0) ∨
         (α 0 < 2 ∧ Q 0 0 = 0 ∧
            νCoord 0 = alphaStableLevyMeasure (α 0) (c₁ / canonicalStableConst (α 0)))) ∧
        Q 1 1 = 0 ∧
        νCoord 1 = alphaStableLevyMeasure (α 1) (d₂ / canonicalStableConst (α 1)) ∧
        ∀ x ≥ 0, G x 0 = (η₁ * x / c₁) ^ ((α 0)⁻¹) ∧ G x 1 = (η₂ * x / d₂) ^ ((α 1)⁻¹)) := by
  intro νCoord
  obtain ⟨⟨hQ_diag, hQ_nn⟩, hν_sum, hν_coord⟩ := independent_coords_triplet_decomp hZ hIndep
  have hν_pm : ∀ i : Fin 2, IsPosMartingaleJumpMeasure (νCoord i) := fun i ↦
    isPosMartingaleJumpMeasure_coord (hν_coord i).1 (hν_coord i).2 (hno_coord i)
  have hG_nn := nonneg_of_pos_Ioi_continuousOn hG_cont hG_pos
  have hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0 := fun x hx ↦
    projectedJumpMeasure_Iio_zero_of_independent_coords hν_sum hno_coord (hG_nn x hx)
  have hα₁_gt1 : 1 < α 0 := hα₂.trans hα₁₂
  have hα₂_lt2 : α 1 < 2 := hα₁₂.trans_le hα₁
  have hml : ∀ x ≥ 0, ∀ b ≥ 0, multivariateLevyLaplace Q ν (b • G x) =
      levyMartingaleLaplaceExponent (Q 0 0) (νCoord 0) (b * G x 0) +
        levyMartingaleLaplaceExponent (Q 1 1) (νCoord 1) (b * G x 1) := fun x hx b hb ↦ by
    rw [multivariateLevyLaplace_of_independent_coords hQ_diag hν_sum hν_pm hb (hG_nn x hx),
      Fin.sum_univ_two]
  constructor
  · rintro ⟨hPair, hlap⟩
    have hG0 := G_zero_eq_zero_of_infinite_variation hZ hIndep hPair hinfVar
    obtain ⟨c₁, hc₁, d₂, hd₂, hc₁_eq, hd₂_eq, hG_eq⟩ :=
      (planar_generating_pair_two_powers_iff (hQ_nn 0) (hQ_nn 1) (hν_pm 0) (hν_pm 1)
        (hrv 0) (hrv 1) hα₂ hα₁₂ hα₁ (by simp [hG0]) (by simp [hG0])
        (fun x hx ↦ hG_pos x hx 0) (fun x hx ↦ hG_pos x hx 1) h_ratio_c1 hη₁ hη₂).mp
        fun x hx b hb ↦ by rw [← hml x hx b hb, hlap hx hb]
    have hid1 := isGaussian_or_alphaStable_of_levyMartingaleLaplaceExponent_eq_pow
      (hQ_nn 0) (hν_pm 0) hα₁_gt1 hα₁ hc₁ hc₁_eq
    have hid2 := isGaussian_or_alphaStable_of_levyMartingaleLaplaceExponent_eq_pow
      (hQ_nn 1) (hν_pm 1) hα₂ hα₂_lt2.le hd₂ hd₂_eq
    obtain ⟨hq1, hν1⟩ := hid2.2 hα₂_lt2
    refine ⟨c₁, hc₁, d₂, hd₂, ?_, hq1, hν1, hG_eq⟩
    rcases hα₁.eq_or_lt with h2 | hlt
    · exact Or.inl ⟨h2, (hid1.1 h2).1, (hid1.1 h2).2⟩
    · exact Or.inr ⟨hlt, (hid1.2 hlt).1, (hid1.2 hlt).2⟩
  · rintro ⟨c₁, hc₁, d₂, hd₂, hstab1, hq1, hν1, hG_eq⟩
    have hG0 : ∀ i : Fin 2, G 0 i = 0 := fun i ↦ by
      obtain ⟨h0, h1⟩ := hG_eq 0 le_rfl
      fin_cases i
      · simp [h0, Real.zero_rpow (inv_pos.mpr (zero_lt_one.trans hα₁_gt1)).ne']
      · simp [h1, Real.zero_rpow (inv_pos.mpr (zero_lt_one.trans hα₂)).ne']
    have hG0_vec : G 0 = 0 := by ext i; exact hG0 i
    have hlap : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
        multivariateLevyLaplace Q ν (b • G x) = x * (η₁ * b ^ (α 0) + η₂ * b ^ (α 1)) :=
      fun x hx b hb ↦ by
        rw [hml x hx b hb]
        exact (planar_generating_pair_two_powers_iff (hQ_nn 0) (hQ_nn 1) (hν_pm 0) (hν_pm 1)
          (hrv 0) (hrv 1) hα₂ hα₁₂ hα₁ (hG0 0) (hG0 1)
          (fun u hu ↦ hG_pos u hu 0) (fun u hu ↦ hG_pos u hu 1) h_ratio_c1 hη₁ hη₂).mpr
          ⟨c₁, hc₁, d₂, hd₂,
            levyMartingaleLaplaceExponent_eq_pow_of_dichotomy hα₁_gt1 hα₁ hc₁ hstab1,
            levyMartingaleLaplaceExponent_eq_pow_of_dichotomy hα₂ hα₂_lt2.le hd₂
              (Or.inr ⟨hα₂_lt2, hq1, hν1⟩), hG_eq⟩ x hx b hb
    let P : AgParams := ⟨2, Nat.one_le_ofNat, 0, 0, le_rfl, ![α 0, α 1], ![η₁, η₂],
      fun k ↦ by fin_cases k <;> simp [hα₁_gt1, hα₁, hα₂, hα₂_lt2.le],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · exact hα₁₂
        · exact absurd hij (not_lt_of_gt (by decide : (0 : Fin 2) < 1))
        · exact absurd hij (lt_irrefl _),
      fun k ↦ by fin_cases k <;> simp [hη₁, hη₂]⟩
    exact ⟨isGeneratingPair_of_laplace_agParams P hZ.posSemidef_Q hZ.isLevyMeasure_ν
      hZ.integrableOn_largeJumps hG_cont hno (by simp [hG0_vec])
      (fun x hx b hb ↦ by rw [hlap hx hb]; simp [P, Fin.sum_univ_two]), hlap⟩

/-- **Theorem 3.11, Part II, SDE form:**
under the planar hypotheses of `thm3_11_planar_two_powers_iff` together with continuous affine
drift `F x = a * x + b₀` (`b₀ ≥ 0`), `GeneratesAffineShortRateSDE.{u} Q ν F G` together with the
two-power Laplace identity characterizes the singleton `𝔸₂` form. -/
theorem thm3_11_planar_two_powers_sde_iff.{u} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin 2))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin 2)} {α : Fin 2 → ℝ} {a b₀ η₁ η₂ : ℝ}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : Fin 2 ↦ fun ω ↦ Z 1 ω i) P₀)
    (hno_coord : ∀ i : Fin 2,
      ((ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)) (Iio 0) = 0)
    (hinfVar : ∀ i : Fin 2,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
      0 < Q i i ∨ ¬ IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioo (-1) 1) νCoord)
    (hrv : ∀ i : Fin 2,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
      Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent (Q i i) νCoord) (α i))
    (hα₂ : 1 < α 1) (hα₁₂ : α 1 < α 0) (hα₁ : α 0 ≤ 2)
    (hF_cont : ContinuousOn F (Ici 0)) (hb₀ : 0 ≤ b₀) (hF_eq : ∀ ⦃x : ℝ⦄, 0 ≤ x → F x = a * x + b₀)
    (hG_cont : ContinuousOn G (Ici 0)) (hG_pos : ∀ x > 0, ∀ i : Fin 2, 0 < G x i)
    (h_ratio_c1 : ContDiffOn ℝ 1 (fun x ↦ G x 1 / G x 0) (Ioi 0))
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    let νCoord : Fin 2 → Measure ℝ :=
      fun i ↦ (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
    (GeneratesAffineShortRateSDE.{u} Q ν F G ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
        multivariateLevyLaplace Q ν (b • G x) = x * (η₁ * b ^ (α 0) + η₂ * b ^ (α 1))) ↔
      (∃ c₁ > 0, ∃ d₂ > 0,
        ((α 0 = 2 ∧ Q 0 0 = 2 * c₁ ∧ νCoord 0 = 0) ∨
         (α 0 < 2 ∧ Q 0 0 = 0 ∧
            νCoord 0 = alphaStableLevyMeasure (α 0) (c₁ / canonicalStableConst (α 0)))) ∧
        Q 1 1 = 0 ∧
        νCoord 1 = alphaStableLevyMeasure (α 1) (d₂ / canonicalStableConst (α 1)) ∧
        ∀ x ≥ 0, G x 0 = (η₁ * x / c₁) ^ ((α 0)⁻¹) ∧ G x 1 = (η₂ * x / d₂) ^ ((α 1)⁻¹)) :=
  (isGeneratingPair_and_laplace_to_sde.{u} hZ hIndep hinfVar hF_cont hb₀ hF_eq hG_cont).trans
    (thm3_11_planar_two_powers_iff hZ hIndep hno_coord hinfVar hrv hα₂ hα₁₂ hα₁
      hG_cont hG_pos h_ratio_c1 hη₁ hη₂)

/-- Sharpness witness for strict index inequality `α₁ > α₂` in Theorem 3.11 Part II:
a 2D standard Brownian motion (`Q = 1`, `ν = 0`, `α 0 = α 1 = 2`) satisfies all regularity and
independence hypotheses of Theorem 3.11, yet no continuous nonnegative `G` vanishing at `0` can
generate a two-power Laplace exponent `x * (η₁ * b ^ β₁ + η₂ * b ^ β₂)` with `β₂ < β₁` and
`η₁, η₂ > 0`. -/
theorem thm3_11_eq_index_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P₀ : Measure Ω)
      (Q : Matrix (Fin 2) (Fin 2) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (α : Fin 2 → ℝ),
      IsMultivariateLevyMartingale ℱ P₀ Q ν Z ∧
      ProbabilityTheory.iIndepFun (fun i : Fin 2 ↦ fun ω ↦ Z 1 ω i) P₀ ∧
      (∀ i : Fin 2, α i = 2 ∧
        let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 2) ↦ y i).restrict ({0}ᶜ)
        νCoord (Iio 0) = 0 ∧ 0 < Q i i ∧
        Asymptotics.IsRegularlyVaryingAtZero
          (levyMartingaleLaplaceExponent (Q i i) νCoord) (α i)) ∧
      ∀ {β₁ β₂ η₁ η₂ : ℝ} {G : ℝ → EuclideanSpace ℝ (Fin 2)},
        β₂ < β₁ → 0 < η₁ → 0 < η₂ →
        ContinuousOn G (Ici 0) → G 0 = 0 → (∀ x ≥ 0, ∀ i : Fin 2, 0 ≤ G x i) →
        ¬ ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
          multivariateLevyLaplace Q ν (b • G x) = x * (η₁ * b ^ β₁ + η₂ * b ^ β₂) := by
  obtain ⟨Ω, mΩ, ℱ, P₀, Z, hZ, hIndep⟩ := exists_stdBrownian_multivariateLevyMartingale 2
  refine ⟨Ω, mΩ, ℱ, P₀, 1, 0, Z, fun _ ↦ 2, hZ, hIndep, fun i ↦ ?_, ?_⟩
  · simp only [Measure.map_zero, Measure.restrict_zero, FunLike.coe_zero, Pi.zero_apply,
      Matrix.one_apply_eq, zero_lt_one, true_and]
    exact generating_laplace_eq_zero_profile.1
  · intro β₁ β₂ η₁ η₂ G hβ₁₂ hη₁ hη₂ hG_cont hG0 hG_nn hlap
    refine not_planar_generating_pair_two_powers_of_eq_index
      (q₁ := (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) (q₂ := (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
      (ν₁ := 0) (ν₂ := 0) (α := 2) (β₁ := β₁) (β₂ := β₂) (η₁ := η₁) (η₂ := η₂)
      (G₁ := fun x ↦ G x 0) (G₂ := fun x ↦ G x 1)
      generating_laplace_eq_zero_profile.1 generating_laplace_eq_zero_profile.1
      ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hG_cont)
      ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hG_cont)
      (by simp [hG0]) (by simp [hG0]) (fun x hx ↦ hG_nn x hx 0) (fun x hx ↦ hG_nn x hx 1)
      hβ₁₂ hη₁ hη₂ fun x hx b hb ↦ ?_
    have h0 := hlap hx hb
    rw [multivariateLevyLaplace_of_independent_coords (Q := 1) (ν := 0)
        (νCoord := fun _ ↦ 0) (fun i j hij ↦ Matrix.one_apply_ne hij)
        (by simp) (fun _ ↦ isPosMartingaleJumpMeasure_zero) hb (hG_nn x hx),
      Fin.sum_univ_two] at h0; exact h0

/-- 3D Gaussian covariance matrix for Example 3.12 (`\eqref{krokodyl}`): diagonal entries
`(2 * γ₁, 0, 2 * γ₃)` when `α₁ = 2` and `0` when `α₁ < 2`. -/
def ex3_12_Q (α₁ γ₁ γ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if α₁ = 2 then Matrix.diagonal ![2 * γ₁, 0, 2 * γ₃] else 0

theorem ex3_12_Q_def (α₁ γ₁ γ₃ : ℝ) :
    ex3_12_Q α₁ γ₁ γ₃ = if α₁ = 2 then Matrix.diagonal ![2 * γ₁, 0, 2 * γ₃] else 0 := by rfl

private def ex3_12_nuCoord (α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde : ℝ) : Fin 3 → Measure ℝ :=
  ![if α₁ = 2 then 0 else alphaStableLevyMeasure α₁ (γ₁ / canonicalStableConst α₁),
    alphaStableLevyMeasure α₂ (γ₂ / canonicalStableConst α₂),
    (if α₁ = 2 then 0 else alphaStableLevyMeasure α₁ (γ₃ / canonicalStableConst α₁)) +
      alphaStableLevyMeasure α₂ (γ₃Tilde / canonicalStableConst α₂)]

/-- 3D independent-coordinate Lévy measure for Example 3.12 (`\eqref{krokodyl}`): coordinate `0`
is `α₁`-stable (`J₁(b) = γ₁ b^{α₁}`), coordinate `1` is `α₂`-stable (`J₂(b) = γ₂ b^{α₂}`), and
coordinate `2` is the sum of `α₁`- and `α₂`-stable processes (`J₃(b) = γ₃ b^{α₁} + γ̃₃ b^{α₂}`). -/
def ex3_12_nu (α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde : ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ∑ i : Fin 3, (ex3_12_nuCoord α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde i).map (EuclideanSpace.single i)

theorem ex3_12_nu_def (α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde : ℝ) :
    ex3_12_nu α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde = ∑ i : Fin 3,
      (![if α₁ = 2 then 0 else alphaStableLevyMeasure α₁ (γ₁ / canonicalStableConst α₁),
        alphaStableLevyMeasure α₂ (γ₂ / canonicalStableConst α₂),
        (if α₁ = 2 then 0 else alphaStableLevyMeasure α₁ (γ₃ / canonicalStableConst α₁)) +
          alphaStableLevyMeasure α₂ (γ₃Tilde / canonicalStableConst α₂)] i).map
        (EuclideanSpace.single i) := by rfl

/-- Concrete 3D diffusion-profile family `θ ↦ ex3_12_G α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde θ` in
Example 3.12 (`\eqref{G1}`, `\eqref{G2}`, `\eqref{war nieuj}`), taking
`G₃(x) = θ * min((η₁ / γ₃ * x)^{1/α₁}, (η₂ / γ̃₃ * x)^{1/α₂})`. -/
def ex3_12_G (α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde θ x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let G₃ : ℝ → ℝ := fun y ↦ θ * min ((η₁ / γ₃ * y) ^ α₁⁻¹) ((η₂ / γ₃Tilde * y) ^ α₂⁻¹)
  WithLp.toLp 2 ![threeDimG₁ α₁ η₁ γ₁ γ₃ G₃ x, threeDimG₂ α₂ η₂ γ₂ γ₃Tilde G₃ x, G₃ x]

theorem ex3_12_G_def (α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde θ x : ℝ) :
    ex3_12_G α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde θ x =
      let G₃ : ℝ → ℝ := fun y ↦ θ * min ((η₁ / γ₃ * y) ^ α₁⁻¹) ((η₂ / γ₃Tilde * y) ^ α₂⁻¹)
      WithLp.toLp 2
        ![threeDimG₁ α₁ η₁ γ₁ γ₃ G₃ x, threeDimG₂ α₂ η₂ γ₂ γ₃Tilde G₃ x, G₃ x] := by rfl

@[simp, grind =]
theorem ex3_12_G_apply (α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde θ x : ℝ) (i : Fin 3) :
    ex3_12_G α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde θ x i =
      let G₃ : ℝ → ℝ := fun y ↦ θ * min ((η₁ / γ₃ * y) ^ α₁⁻¹) ((η₂ / γ₃Tilde * y) ^ α₂⁻¹)
      ![threeDimG₁ α₁ η₁ γ₁ γ₃ G₃ x, threeDimG₂ α₂ η₂ γ₂ γ₃Tilde G₃ x, G₃ x] i := by
  rw [ex3_12_G_def]

private abbrev ex3_12_P {a b α₁ α₂ η₁ η₂ : ℝ} (hb : 0 ≤ b) (hα₂ : 1 < α₂) (hα₁₂ : α₂ < α₁)
    (hα₁ : α₁ ≤ 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) : AgParams :=
  ⟨2, Nat.one_le_ofNat, a, b, hb, ![α₁, α₂], ![η₁, η₂],
    fun k ↦ by fin_cases k <;> simp [hα₂.trans hα₁₂, hα₁, hα₂, (hα₁₂.trans_le hα₁).le],
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact hα₁₂
      · exact absurd hij (not_lt_of_gt (by decide : (0 : Fin 2) < 1))
      · exact absurd hij (lt_irrefl _),
    fun k ↦ by fin_cases k <;> simp [hη₁, hη₂]⟩

private lemma ex3_12_summary.{u} (a : ℝ) {b α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde : ℝ}
    (hb : 0 ≤ b) (hα₂ : 1 < α₂) (hα₁₂ : α₂ < α₁) (hα₁ : α₁ ≤ 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃) (hγ₃Tilde : 0 < γ₃Tilde) :
    let Q₃ := ex3_12_Q α₁ γ₁ γ₃; let ν₃ := ex3_12_nu α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde
    let F : ℝ → ℝ := fun x ↦ a * x + b; let G := ex3_12_G α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde
    let P₂ := ex3_12_P hb hα₂ hα₁₂ hα₁ hη₁ hη₂ (a := a)
    (∀ θ ∈ Icc (0 : ℝ) 1,
      ContinuousOn (G θ) (Ici 0) ∧ G θ 0 = 0 ∧ (∀ x ≥ 0, ∀ i : Fin 3, 0 ≤ G θ x i) ∧
      IsGeneratingPair Q₃ ν₃ (G θ) ∧ HasCBILevySDECoefficients Q₃ ν₃ F (G θ) ∧
      GeneratesAffineShortRateSDE.{u} Q₃ ν₃ F (G θ) ∧
      (∀ hc : HasCBILevySDECoefficients Q₃ ν₃ F (G θ), hc.toCBIParams = P₂.toCBIParams) ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃u : ℝ⦄, 0 ≤ u →
        multivariateLevyLaplace Q₃ ν₃ (u • G θ x) = x * (η₁ * u ^ α₁ + η₂ * u ^ α₂)) ∧
      (∀ ⦃f : ℝ → ℝ⦄, f ∈ atsTestDomain → ∀ ⦃x : ℝ⦄, 0 ≤ x →
        sdeGenerator Q₃ ν₃ F (G θ) f x = cbiGenerator P₂.toCBIParams f x)) ∧
    (∀ x ≥ 0, G 0 x 2 = 0) ∧ (∀ θ ∈ Ioc (0 : ℝ) 1, ∀ x > 0, 0 < G θ x 2) ∧
    ∀ θ₁ ∈ Icc (0 : ℝ) 1, ∀ θ₂ ∈ Icc (0 : ℝ) 1, θ₁ ≠ θ₂ → G θ₁ 1 2 ≠ G θ₂ 1 2 := by
  intro Q₃ ν₃ F G P₂
  have hα₁_gt1 : 1 < α₁ := hα₂.trans hα₁₂
  have hα₁_pos : 0 < α₁ := zero_lt_one.trans hα₁_gt1
  have hα₂_pos : 0 < α₂ := zero_lt_one.trans hα₂
  have hα₂_lt2 : α₂ < 2 := hα₁₂.trans_le hα₁
  have hc₁_pos : 0 < canonicalStableConst α₁ := canonicalStableConst_pos hα₁_gt1 hα₁
  have hc₂_pos : 0 < canonicalStableConst α₂ := canonicalStableConst_pos hα₂ hα₂_lt2.le
  have hQ_pos : Q₃.PosSemidef := by
    change (ex3_12_Q α₁ γ₁ γ₃).PosSemidef; rw [ex3_12_Q_def]; split_ifs
    · rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp [hγ₁.le, hγ₃.le]
    · exact Matrix.PosSemidef.zero
  have hQ_diag : ∀ i j : Fin 3, i ≠ j → Q₃ i j = 0 := fun i j hij ↦ by
    change ex3_12_Q α₁ γ₁ γ₃ i j = 0; rw [ex3_12_Q_def]; split_ifs
    · exact Matrix.diagonal_apply_ne _ hij
    · simp
  let ρ := ex3_12_nuCoord α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde
  have hν_sum : ν₃ = ∑ i : Fin 3, (ρ i).map (EuclideanSpace.single i) := by
    change ex3_12_nu α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde = _; rw [ex3_12_nu_def]; rfl
  have hρ_sp : ∀ i : Fin 3, IsLevyMeasure (ρ i) ∧
      IntegrableOn (fun v : ℝ ↦ ‖v‖) {v | 1 < ‖v‖} (ρ i) ∧
      IsPosMartingaleJumpMeasure (ρ i) := fun i ↦ by
    have mk_st : ∀ {α σ : ℝ}, 1 < α → α < 2 → 0 < σ →
        IsLevyMeasure (alphaStableLevyMeasure α σ) ∧
        IntegrableOn (fun v : ℝ ↦ ‖v‖) {v | 1 < ‖v‖} (alphaStableLevyMeasure α σ) ∧
        IsPosMartingaleJumpMeasure (alphaStableLevyMeasure α σ) := fun h1 h2 hs ↦
      ⟨(isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure (zero_lt_one.trans h1) h2 hs).1,
        integrableOn_largeJumps_alphaStable h1 h2 hs,
        (isNontrivialPosJumpMeasure_alphaStableLevyMeasure h1 h2 hs).isPosMartingaleJumpMeasure⟩
    have s2 := mk_st hα₂ hα₂_lt2 (div_pos hγ₂ hc₂_pos)
    have s3b := mk_st hα₂ hα₂_lt2 (div_pos hγ₃Tilde hc₂_pos)
    fin_cases i
    · dsimp [ρ, ex3_12_nuCoord]; split_ifs with h2
      · exact ⟨isLevyMeasure_zero, by simp [IntegrableOn], isPosMartingaleJumpMeasure_zero⟩
      · exact mk_st hα₁_gt1 (lt_of_le_of_ne hα₁ h2) (div_pos hγ₁ hc₁_pos)
    · exact s2
    · dsimp [ρ, ex3_12_nuCoord]; split_ifs with h2
      · simpa using s3b
      · have s3a := mk_st hα₁_gt1 (lt_of_le_of_ne hα₁ h2) (div_pos hγ₃ hc₁_pos)
        exact ⟨s3a.1.add s3b.1, s3a.2.1.add_measure s3b.2.1, s3a.2.2.add s3b.2.2⟩
  have hν_levy : IsLevyMeasure ν₃ := by
    rw [hν_sum, Fin.sum_univ_three]
    exact ((isLevyMeasure_map_single 0 (hρ_sp 0).1).add
      (isLevyMeasure_map_single 1 (hρ_sp 1).1)).add (isLevyMeasure_map_single 2 (hρ_sp 2).1)
  have hν_mom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) {y | 1 < ‖y‖} ν₃ := by
    rw [hν_sum, Fin.sum_univ_three]
    exact ((integrableOn_largeJumps_map_single 0 (hρ_sp 0).2.1).add_measure
      (integrableOn_largeJumps_map_single 1 (hρ_sp 1).2.1)).add_measure
      (integrableOn_largeJumps_map_single 2 (hρ_sp 2).2.1)
  have hJ_eval : ∀ u ≥ 0,
      levyMartingaleLaplaceExponent (Q₃ 0 0) (ρ 0) u = γ₁ * u ^ α₁ ∧
      levyMartingaleLaplaceExponent (Q₃ 1 1) (ρ 1) u = γ₂ * u ^ α₂ ∧
      levyMartingaleLaplaceExponent (Q₃ 2 2) (ρ 2) u = γ₃ * u ^ α₁ + γ₃Tilde * u ^ α₂ :=
    fun u hu ↦ by
      have hQ0 : Q₃ 0 0 = if α₁ = 2 then 2 * γ₁ else 0 := by
        change ex3_12_Q α₁ γ₁ γ₃ 0 0 = _; rw [ex3_12_Q_def]; split_ifs <;> simp
      have hQ1 : Q₃ 1 1 = 0 := by
        change ex3_12_Q α₁ γ₁ γ₃ 1 1 = _; rw [ex3_12_Q_def]; split_ifs <;> simp
      have hQ2 : Q₃ 2 2 = if α₁ = 2 then 2 * γ₃ else 0 := by
        change ex3_12_Q α₁ γ₁ γ₃ 2 2 = _; rw [ex3_12_Q_def]; split_ifs <;> simp
      refine ⟨?_, ?_, ?_⟩
      · rw [levyMartingaleLaplaceExponent_def, hQ0]; dsimp [ρ, ex3_12_nuCoord]; split_ifs with h2
        · simp [h2]
        · rw [jumpLaplaceExponent_alphaStableLevyMeasure hα₁_gt1 (lt_of_le_of_ne hα₁ h2)
            (div_pos hγ₁ hc₁_pos) hu, div_mul_cancel₀ _ hc₁_pos.ne']; ring
      · rw [levyMartingaleLaplaceExponent_def, hQ1]; dsimp [ρ, ex3_12_nuCoord]
        rw [jumpLaplaceExponent_alphaStableLevyMeasure hα₂ hα₂_lt2 (div_pos hγ₂ hc₂_pos) hu,
          div_mul_cancel₀ _ hc₂_pos.ne']; ring
      · rw [levyMartingaleLaplaceExponent_def, hQ2]; dsimp [ρ, ex3_12_nuCoord]; split_ifs with h2
        · rw [zero_add, jumpLaplaceExponent_alphaStableLevyMeasure hα₂ hα₂_lt2
              (div_pos hγ₃Tilde hc₂_pos) hu, div_mul_cancel₀ _ hc₂_pos.ne', h2, Real.rpow_two]
          ring
        · have hlt := lt_of_le_of_ne hα₁ h2
          rw [jumpLaplaceExponent_add (isNontrivialPosJumpMeasure_alphaStableLevyMeasure
                hα₁_gt1 hlt (div_pos hγ₃ hc₁_pos)).isPosMartingaleJumpMeasure
              (isNontrivialPosJumpMeasure_alphaStableLevyMeasure hα₂ hα₂_lt2
                (div_pos hγ₃Tilde hc₂_pos)).isPosMartingaleJumpMeasure hu,
            jumpLaplaceExponent_alphaStableLevyMeasure hα₁_gt1 hlt (div_pos hγ₃ hc₁_pos) hu,
            jumpLaplaceExponent_alphaStableLevyMeasure hα₂ hα₂_lt2 (div_pos hγ₃Tilde hc₂_pos) hu,
            div_mul_cancel₀ _ hc₁_pos.ne', div_mul_cancel₀ _ hc₂_pos.ne']; ring
  let M_cap : ℝ → ℝ := fun x ↦ min ((η₁ / γ₃ * x) ^ α₁⁻¹) ((η₂ / γ₃Tilde * x) ^ α₂⁻¹)
  have hM_cap_cont : ContinuousOn M_cap (Ici 0) :=
    ((continuousOn_id.const_mul _).rpow_const fun _ _ ↦ Or.inr (inv_pos.mpr hα₁_pos).le).inf
      ((continuousOn_id.const_mul _).rpow_const fun _ _ ↦ Or.inr (inv_pos.mpr hα₂_pos).le)
  have hM_cap_pos : ∀ x > 0, 0 < M_cap x := fun x hx ↦
    lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨fun θ hθ ↦ ?_, fun x _ ↦ by simp [G],
    fun θ hθ x hx ↦ by
      dsimp [G]; rw [ex3_12_G_apply]; exact mul_pos hθ.1 (hM_cap_pos x hx),
    fun θ₁ _ θ₂ _ hne h_eq ↦ ?_⟩
  · let G₃ : ℝ → ℝ := fun y ↦ θ * M_cap y
    have hbounds : ∀ x ≥ 0, G₃ x ∈ Icc 0 (M_cap x) := fun x _ ↦
      have hM_nn : 0 ≤ M_cap x :=
        le_min (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
      ⟨mul_nonneg hθ.1 hM_nn, mul_le_of_le_one_left hM_nn hθ.2⟩
    obtain ⟨⟨hz1, hz2, hz3⟩, hnn, hcont_imp, hid⟩ :=
      three_dim_generating_pair_eq hα₂ hα₁₂ hη₁ hη₂ hγ₁ hγ₂ hγ₃ hγ₃Tilde hbounds
    have hG₃_cont : ContinuousOn G₃ (Ici 0) := hM_cap_cont.const_mul θ
    obtain ⟨hc1, hc2⟩ := hcont_imp hG₃_cont
    have hg0 : ∀ x, G θ x 0 = threeDimG₁ α₁ η₁ γ₁ γ₃ G₃ x := fun x ↦ by
      dsimp [G]; rw [ex3_12_G_apply]; rfl
    have hg1 : ∀ x, G θ x 1 = threeDimG₂ α₂ η₂ γ₂ γ₃Tilde G₃ x := fun x ↦ by
      dsimp [G]; rw [ex3_12_G_apply]; rfl
    have hg2 : ∀ x, G θ x 2 = G₃ x := fun x ↦ by dsimp [G]; rw [ex3_12_G_apply]; rfl
    have hG_cont : ContinuousOn (G θ) (Ici 0) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i ↦ by fin_cases i <;> [exact hc1; exact hc2; exact hG₃_cont])
    have hG_zero : G θ 0 = 0 := by
      ext i; fin_cases i
      · exact (hg0 0).trans hz1
      · exact (hg1 0).trans hz2
      · exact (hg2 0).trans hz3
    have hG_nn : ∀ x ≥ 0, ∀ i : Fin 3, 0 ≤ G θ x i := fun x hx i ↦ by
      fin_cases i
      · exact (hg0 x) ▸ (hnn x hx).1
      · exact (hg1 x) ▸ (hnn x hx).2.1
      · exact (hg2 x) ▸ (hnn x hx).2.2
    have hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν₃ (G θ x) (Iio 0) = 0 := fun x hx ↦
      projectedJumpMeasure_Iio_zero_of_independent_coords hν_sum (fun i ↦ le_antisymm
        ((measure_mono Iio_subset_Iic_self).trans_eq (hρ_sp i).2.2.1) bot_le) (hG_nn x hx)
    have hlap : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃u : ℝ⦄, 0 ≤ u →
        multivariateLevyLaplace Q₃ ν₃ (u • G θ x) = x * (η₁ * u ^ α₁ + η₂ * u ^ α₂) :=
      fun x hx u hu ↦ by
        rw [multivariateLevyLaplace_of_independent_coords hQ_diag hν_sum (fun i ↦ (hρ_sp i).2.2) hu
            (hG_nn x hx), Fin.sum_univ_three, hg0 x, hg1 x, hg2 x,
          (hJ_eval (u * threeDimG₁ α₁ η₁ γ₁ γ₃ G₃ x) (mul_nonneg hu (hnn x hx).1)).1,
          (hJ_eval (u * threeDimG₂ α₂ η₂ γ₂ γ₃Tilde G₃ x) (mul_nonneg hu (hnn x hx).2.1)).2.1,
          (hJ_eval (u * G₃ x) (mul_nonneg hu (hnn x hx).2.2)).2.2]
        exact hid x hx u hu
    obtain ⟨hc_can, _, hto_can, _, hrest⟩ := prop3_3_canonical_representation.{u} P₂
    have hP₂_sum : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃u : ℝ⦄, 0 ≤ u →
        multivariateLevyLaplace Q₃ ν₃ (u • G θ x) =
          x * ∑ k : Fin P₂.g, P₂.η k * u ^ (P₂.α k) := fun x hx u hu ↦ by
      rw [hlap hx hu, Fin.sum_univ_two]; rfl
    obtain ⟨hc, _, hto, hsde_eq⟩ := hrest hQ_pos hν_levy hν_mom
      (Continuous.continuousOn (by fun_prop)) hG_cont hno (fun _ _ ↦ rfl) hP₂_sum
    refine ⟨hG_cont, hG_zero, hG_nn, hc.generatingPair, hc, gen_of_coeff.{u} hc, hto, hlap,
      fun f hf x hx ↦ ?_⟩
    rw [hsde_eq hf hx, ← hto_can hc_can]
    exact (hc_can.cbiGenerator_toCBIParams_eq_sdeGenerator hf hx).symm
  · dsimp [G] at h_eq; rw [ex3_12_G_apply, ex3_12_G_apply] at h_eq
    exact hne (mul_right_cancel₀ (hM_cap_pos 1 one_pos).ne' h_eq)

/-- **Example 3.12 (`\label{krokodyl}`):**
for any `2 ≥ α₁ > α₂ > 1`, `η₁, η₂ > 0`, `γ₁, γ₂, γ₃, γ̃₃ > 0`, `a ∈ ℝ`, and `b ≥ 0`, the
continuous family `θ ∈ [0, 1] ↦ G θ` (`ex3_12_G`) with the 3D triplet `(ex3_12_Q, ex3_12_nu)`
satisfies `IsGeneratingPair`, `HasCBILevySDECoefficients`, `GeneratesAffineShortRateSDE.{u}`,
and `hc.toCBIParams = P₂.toCBIParams` for the canonical `𝔸₂(a, b; α₁, α₂; η₁, η₂)` model, with
`G 0 x 2 = 0` (`θ = 0`), `0 < G θ x 2` (`θ ∈ (0, 1]`, `x > 0`), and distinct profiles for distinct
`θ₁ ≠ θ₂`. -/
theorem ex3_12_three_dim_family_sde.{u} {a b α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde : ℝ}
    (hb : 0 ≤ b) (hα₂ : 1 < α₂) (hα₁₂ : α₂ < α₁) (hα₁ : α₁ ≤ 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃) (hγ₃Tilde : 0 < γ₃Tilde) :
    let Q₃ := ex3_12_Q α₁ γ₁ γ₃; let ν₃ := ex3_12_nu α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde
    let F : ℝ → ℝ := fun x ↦ a * x + b
    let P₂ : AgParams :=
      ⟨2, Nat.one_le_ofNat, a, b, hb, ![α₁, α₂], ![η₁, η₂],
        fun k ↦ by fin_cases k <;> simp [hα₂.trans hα₁₂, hα₁, hα₂, (hα₁₂.trans_le hα₁).le],
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          · exact absurd hij (lt_irrefl _)
          · exact hα₁₂
          · exact absurd hij (not_lt_of_gt (by decide : (0 : Fin 2) < 1))
          · exact absurd hij (lt_irrefl _),
        fun k ↦ by fin_cases k <;> simp [hη₁, hη₂]⟩
    ∃ G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ θ ∈ Icc (0 : ℝ) 1,
        ContinuousOn (G θ) (Ici 0) ∧ G θ 0 = 0 ∧ (∀ x ≥ 0, ∀ i : Fin 3, 0 ≤ G θ x i) ∧
        IsGeneratingPair Q₃ ν₃ (G θ) ∧ HasCBILevySDECoefficients Q₃ ν₃ F (G θ) ∧
        GeneratesAffineShortRateSDE.{u} Q₃ ν₃ F (G θ) ∧
        (∀ hc : HasCBILevySDECoefficients Q₃ ν₃ F (G θ), hc.toCBIParams = P₂.toCBIParams) ∧
        (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃u : ℝ⦄, 0 ≤ u →
          multivariateLevyLaplace Q₃ ν₃ (u • G θ x) = x * (η₁ * u ^ α₁ + η₂ * u ^ α₂)) ∧
        (∀ ⦃f : ℝ → ℝ⦄, f ∈ atsTestDomain → ∀ ⦃x : ℝ⦄, 0 ≤ x →
          sdeGenerator Q₃ ν₃ F (G θ) f x = cbiGenerator P₂.toCBIParams f x)) ∧
      (∀ x ≥ 0, G 0 x 2 = 0) ∧ (∀ θ ∈ Ioc (0 : ℝ) 1, ∀ x > 0, 0 < G θ x 2) ∧
      ∀ θ₁ ∈ Icc (0 : ℝ) 1, ∀ θ₂ ∈ Icc (0 : ℝ) 1, θ₁ ≠ θ₂ → G θ₁ 1 2 ≠ G θ₂ 1 2 :=
  ⟨ex3_12_G α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde,
    ex3_12_summary.{u} a hb hα₂ hα₁₂ hα₁ hη₁ hη₂ hγ₁ hγ₂ hγ₃ hγ₃Tilde⟩

/-- Marginal transition law equality across the 3D Example 3.12 family (`ex3_12_map_eq`):
any two martingale-bond weak solutions of the 3D SDE `(ex3_12_Q, ex3_12_nu, F, ex3_12_G ... θᵢ)`
for `θ₁, θ₂ ∈ [0, 1]` have identical 1D marginal transition distributions. -/
theorem ex3_12_map_eq {a b α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde θ₁ θ₂ : ℝ}
    (hb : 0 ≤ b) (hα₂ : 1 < α₂) (hα₁₂ : α₂ < α₁) (hα₁ : α₁ ≤ 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃) (hγ₃Tilde : 0 < γ₃Tilde)
    (hθ₁ : θ₁ ∈ Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) 1)
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {ℱ₁ : Filtration ℝ≥0 mΩ₁}
    {P₁ : ℝ → Measure Ω₁} {R₁ : ℝ≥0 → Ω₁ → ℝ} {A₁ B₁ : ℝ → ℝ}
    (hsol₁ : IsAutonomousLevyMartingaleSDESolution (ex3_12_Q α₁ γ₁ γ₃)
      (ex3_12_nu α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde) (fun x ↦ a * x + b)
      (ex3_12_G α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde θ₁) ℱ₁ P₁ R₁)
    (hA₁ : ContDiffOn ℝ 1 A₁ (Ici 0)) (hB₁ : ContDiffOn ℝ 1 B₁ (Ici 0))
    (hA₁0 : A₁ 0 = 0) (hB₁0 : B₁ 0 = 0)
    (hmart₁ : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (discountedBondProcess R₁ A₁ B₁ T) ℱ₁ (P₁ x))
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {P₂' : ℝ → Measure Ω₂} {R₂ : ℝ≥0 → Ω₂ → ℝ} {A₂ B₂ : ℝ → ℝ}
    (hsol₂ : IsAutonomousLevyMartingaleSDESolution (ex3_12_Q α₁ γ₁ γ₃)
      (ex3_12_nu α₁ α₂ γ₁ γ₂ γ₃ γ₃Tilde) (fun x ↦ a * x + b)
      (ex3_12_G α₁ α₂ η₁ η₂ γ₁ γ₂ γ₃ γ₃Tilde θ₂) ℱ₂ P₂' R₂)
    (hA₂ : ContDiffOn ℝ 1 A₂ (Ici 0)) (hB₂ : ContDiffOn ℝ 1 B₂ (Ici 0))
    (hA₂0 : A₂ 0 = 0) (hB₂0 : B₂ 0 = 0)
    (hmart₂ : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (discountedBondProcess R₂ A₂ B₂ T) ℱ₂ (P₂' x))
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) : (P₁ x).map (R₁ t) = (P₂' x).map (R₂ t) := by
  have hsum := (ex3_12_summary.{0} a hb hα₂ hα₁₂ hα₁ hη₁ hη₂ hγ₁ hγ₂ hγ₃ hγ₃Tilde).1
  obtain ⟨_, _, _, _, hc₁, _, hto₁, _⟩ := hsum θ₁ hθ₁
  obtain ⟨_, _, _, _, hc₂, _, hto₂, _⟩ := hsum θ₂ hθ₂
  have h1 := isConservativeCBIFamily_toCBIParams_of_martingale_bonds
    hc₁ hsol₁ hA₁ hB₁ hA₁0 hB₁0 hmart₁
  have h2 := isConservativeCBIFamily_toCBIParams_of_martingale_bonds
    hc₂ hsol₂ hA₂ hB₂ hA₂0 hB₂0 hmart₂
  rw [hto₁ hc₁] at h1; rw [hto₂ hc₂] at h2; exact h1.map_eq h2 hx t

end Papers.arxiv_2402_07503
